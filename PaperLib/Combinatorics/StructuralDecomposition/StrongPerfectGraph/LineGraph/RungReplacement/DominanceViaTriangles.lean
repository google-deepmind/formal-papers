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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungReplacementTheorem
import Mathlib.Tactic.TypeStar

/-!
# Dominance read on triangles

This file shows that a vertex misses at most one vertex of a clique with at least three vertices
exactly when it has two neighbours in every triangle of that clique. This links dominance to the
prism statements about triangles.

## Main results

* `isDominantFor_iff_triangles`: dominance is having two neighbours in every triangle of each clique
* `subsingleton_diff_iff_triangles`: missing at most one clique vertex is having two neighbours in
  each triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- When `N` has at least three vertices, `y` misses at most one vertex of `N` exactly when it has
at least two neighbours in every triangle of `N`. -/
theorem subsingleton_diff_iff_triangles {G : SimpleGraph V} {N : Set V} {y : V}
    (h3 : 3 ≤ N.ncard) :
    (N \ G.neighborSet y).Subsingleton ↔
      ∀ x ∈ N, ∀ z ∈ N, ∀ w ∈ N, x ≠ z → x ≠ w → z ≠ w →
        2 ≤ (({x, z, w} : Set V) ∩ G.neighborSet y).ncard := by
  constructor
  · intro h x hx z hz w hw hxz hxw hzw
    have key : ∀ u v : V, u ∈ N → v ∈ N → u ≠ v → ¬ G.Adj y u → ¬ G.Adj y v → False := by
      intro u v hu hv huv hnu hnv
      exact huv (h ⟨hu, hnu⟩ ⟨hv, hnv⟩)
    refine (Set.one_lt_ncard (Set.toFinite _)).mpr ?_
    by_cases hax : G.Adj y x
    · by_cases haz : G.Adj y z
      · exact ⟨x, ⟨by simp, hax⟩, z, ⟨by simp, haz⟩, hxz⟩
      · by_cases haw : G.Adj y w
        · exact ⟨x, ⟨by simp, hax⟩, w, ⟨by simp, haw⟩, hxw⟩
        · exact (key z w hz hw hzw haz haw).elim
    · by_cases haz : G.Adj y z
      · by_cases haw : G.Adj y w
        · exact ⟨z, ⟨by simp, haz⟩, w, ⟨by simp, haw⟩, hzw⟩
        · exact (key x w hx hw hxw hax haw).elim
      · exact (key x z hx hz hxz hax haz).elim
  · intro htri u hu v hv
    by_contra huv
    obtain ⟨w, hwN, hw⟩ : (N \ ({u, v} : Set V)).Nonempty := by
      rw [Set.sdiff_nonempty]
      intro hcon
      have hle := Set.ncard_le_ncard hcon (Set.toFinite _)
      rw [Set.ncard_pair huv] at hle
      omega
    have hwu : u ≠ w := by
      intro hcon
      exact hw (by rw [← hcon]; exact Or.inl rfl)
    have hwv : v ≠ w := by
      intro hcon
      exact hw (by rw [← hcon]; exact Or.inr rfl)
    have h2 := htri u hu.1 v hv.1 w hwN huv hwu hwv
    have hsub : ({u, v, w} : Set V) ∩ G.neighborSet y ⊆ {w} := by
      rintro t ⟨ht, htn⟩
      rcases ht with rfl | rfl | rfl
      · exact absurd htn hu.2
      · exact absurd htn hv.2
      · rfl
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    omega

/-- The clique `N_c` of a branch-vertex `c` has at least three vertices. -/
theorem three_le_nset_ncard [Finite V] {W : Type*} [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W)
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) (c : W) (hc : c ∈ branchVertices H) :
    3 ≤ (vertexStar G H K φ c).ncard := by
  classical
  have hcard : 3 ≤ (H.neighborSet c).ncard := mem_branchVertices_iff.mp hc
  obtain ⟨w₁, hw₁⟩ : (H.neighborSet c).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hd1 : (H.neighborSet c \ {w₁}).ncard = (H.neighborSet c).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hw₁
  obtain ⟨w₂, hw₂⟩ : (H.neighborSet c \ {w₁}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hd2 : ((H.neighborSet c \ {w₁}) \ {w₂}).ncard = (H.neighborSet c \ {w₁}).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hw₂
  obtain ⟨w₃, hw₃⟩ : ((H.neighborSet c \ {w₁}) \ {w₂}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have he₁ : s(c, w₁) ∈ H.edgeSet := hw₁
  have he₂ : s(c, w₂) ∈ H.edgeSet := hw₂.1
  have he₃ : s(c, w₃) ∈ H.edgeSet := hw₃.1.1
  have hn12 : w₁ ≠ w₂ := fun h => hw₂.2 (by rw [← h]; rfl)
  have hn13 : w₁ ≠ w₃ := fun h => hw₃.1.2 (by rw [← h]; rfl)
  have hn23 : w₂ ≠ w₃ := fun h => hw₃.2 (by rw [← h]; rfl)
  set x₁ : V := (↑(φ ⟨s(c, w₁), he₁⟩) : V) with hx₁
  set x₂ : V := (↑(φ ⟨s(c, w₂), he₂⟩) : V) with hx₂
  set x₃ : V := (↑(φ ⟨s(c, w₃), he₃⟩) : V) with hx₃
  have hne : ∀ (u v : W) (hu : s(c, u) ∈ H.edgeSet) (hv : s(c, v) ∈ H.edgeSet), u ≠ v →
      (↑(φ ⟨s(c, u), hu⟩) : V) ≠ (↑(φ ⟨s(c, v), hv⟩) : V) := by
    intro u v hu hv huv hcon
    exact huv (Sym2.congr_right.mp
      (phi_inj φ hu hv hcon))
  have hsub : ({x₁, x₂, x₃} : Set V) ⊆ vertexStar G H K φ c := by
    rintro t (rfl | rfl | rfl)
    · exact ⟨_, he₁, ⟨he₁, by simp⟩, rfl⟩
    · exact ⟨_, he₂, ⟨he₂, by simp⟩, rfl⟩
    · exact ⟨_, he₃, ⟨he₃, by simp⟩, rfl⟩
  have h3card : ({x₁, x₂, x₃} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨x₁, x₂, x₃, hne _ _ he₁ he₂ hn12, hne _ _ he₁ he₃ hn13,
      hne _ _ he₂ he₃ hn23, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- A vertex is dominant for the end cliques of two branch-vertices exactly when it has at least two
neighbours in every triangle inside each of the two cliques. -/
theorem isDominantFor_iff_triangles [Finite V] {W : Type*} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K) {c₁ c₂ : W}
    (hc₁ : c₁ ∈ branchVertices H) (hc₂ : c₂ ∈ branchVertices H) (y : V) :
    IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y ↔
      ((∀ x ∈ vertexStar G H K φ c₁, ∀ z ∈ vertexStar G H K φ c₁, ∀ w ∈ vertexStar G H K φ c₁,
          x ≠ z → x ≠ w → z ≠ w → 2 ≤ (({x, z, w} : Set V) ∩ G.neighborSet y).ncard) ∧
       (∀ x ∈ vertexStar G H K φ c₂, ∀ z ∈ vertexStar G H K φ c₂, ∀ w ∈ vertexStar G H K φ c₂,
          x ≠ z → x ≠ w → z ≠ w → 2 ≤ (({x, z, w} : Set V) ∩ G.neighborSet y).ncard)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(subsingleton_diff_iff_triangles (three_le_nset_ncard G H K φ c₁ hc₁)).mp h1,
      (subsingleton_diff_iff_triangles (three_le_nset_ncard G H K φ c₂ hc₂)).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(subsingleton_diff_iff_triangles (three_le_nset_ncard G H K φ c₁ hc₁)).mpr h1,
      (subsingleton_diff_iff_triangles (three_le_nset_ncard G H K φ c₂ hc₂)).mpr h2⟩

/-!
### Dominance survives a single swap in one clique

Let `b₁b₂` and `c₁c₂` be different edges of `J`. After the rung of `Bb₁b₂` is replaced, `Bc₁c₂` is
still a branch of `H'`, and every `y ∈ Y` is still `Bc₁c₂`-dominant for `L(H')`. Since the replaced
rung meets at most one of the cliques at `c₁` and `c₂`, exactly one of them changes, by swapping a
single vertex: `N' = (N \ {t}) ∪ {t'}`, where `t` is the vertex of `N` on the replaced rung and `t'`
is the corresponding end of the new rung. If neither clique changes, there is nothing to prove.

So the main step is the statement below: a single-vertex swap in one of the two cliques keeps
dominance. It follows from `two_le_neighbours_of_rung_replacement` through the triangle form of
dominance. The hypothesis `hprism` gives the prisms of `L(H)` and `L(H')` that come from three
tracks of `J` between `c₁` and `c₂`.
-/

section DominanceSwap

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

private theorem dominance_after_single_swap [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (N₁ N₂ : Set V)
    (t t' : V) (ht : t ∈ N₁) (h3 : 3 ≤ (N₁ \ {t}).ncard) (h3N₂ : 3 ≤ N₂.ncard)
    (hprism : ∀ x ∈ N₁ \ {t}, ∀ z ∈ N₁ \ {t}, x ≠ z →
      ∃ (b : Fin 3 → V) (P₁ P₂ P₃ P₁' : List V),
        b 0 ∈ N₂ ∧ b 1 ∈ N₂ ∧ b 2 ∈ N₂ ∧ b 0 ≠ b 1 ∧ b 0 ≠ b 2 ∧ b 1 ≠ b 2 ∧
        FormPrism G ![t, x, z] b P₁ P₂ P₃ ∧
        Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃) ∧
        2 ≤ pathLength P₁ ∧ 2 ≤ pathLength P₂ ∧ 2 ≤ pathLength P₃ ∧
        IsPathFrom G P₁' t' (b 0) ∧ FormPrism G ![t', x, z] b P₁' P₂ P₃)
    (y : V) (hy : IsDominantFor G N₁ N₂ y) :
    ((((N₁ \ {t}) ∪ {t'}) \ G.neighborSet y).Subsingleton) := by
  classical
  have hsub1 : N₁ \ {t} ⊆ N₁ := Set.sdiff_subset
  have h3N₁ : 3 ≤ N₁.ncard := le_trans h3 (Set.ncard_le_ncard hsub1 (Set.toFinite _))
  have htri₁ := (subsingleton_diff_iff_triangles (G := G) (N := N₁) (y := y) h3N₁).mp hy.1
  have htri₂ := (subsingleton_diff_iff_triangles (G := G) (N := N₂) (y := y) h3N₂).mp hy.2
  -- the new triangles, i.e. those through `t'`
  have key : ∀ x ∈ N₁ \ {t}, ∀ z ∈ N₁ \ {t}, x ≠ z →
      2 ≤ (({t', x, z} : Set V) ∩ G.neighborSet y).ncard := by
    intro x hx z hz hxz
    obtain ⟨b, P₁, P₂, P₃, P₁', hb0, hb1, hb2, hb01, hb02, hb12, hpr, he1, he2, he3,
      hl1, hl2, hl3, hP₁', hpr'⟩ := hprism x hx z hz hxz
    have hmaj : MajorForPrism G ![t, x, z] b y := by
      constructor
      · have := htri₁ t ht x hx.1 z hz.1 (fun hcon => hx.2 (by rw [← hcon]; rfl))
          (fun hcon => hz.2 (by rw [← hcon]; rfl)) hxz
        simpa using this
      · have := htri₂ (b 0) hb0 (b 1) hb1 (b 2) hb2 hb01 hb02 hb12
        simpa using this
    have h74 := two_le_neighbours_of_rung_replacement G hG ![t, x, z] b P₁ P₂ P₃ hpr
      he2 he3 hl2 hl3 t' P₁' (by simpa using hpr') y hmaj
    simpa using h74
  -- assemble via the triangle reading of dominance
  have h3' : 3 ≤ ((N₁ \ {t}) ∪ {t'}).ncard :=
    le_trans h3 (Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _))
  refine (subsingleton_diff_iff_triangles (G := G) (N := (N₁ \ {t}) ∪ {t'}) (y := y) h3').mpr ?_
  intro x hx z hz w hw hxz hxw hzw
  by_cases hxt : x = t'
  · subst hxt
    have hz' : z ∈ N₁ \ {t} := hz.resolve_right (fun h => hxz (Set.mem_singleton_iff.mp h).symm)
    have hw' : w ∈ N₁ \ {t} := hw.resolve_right (fun h => hxw (Set.mem_singleton_iff.mp h).symm)
    exact key z hz' w hw' hzw
  · by_cases hzt : z = t'
    · subst hzt
      have hx' : x ∈ N₁ \ {t} := hx.resolve_right (fun h => hxt (by simpa using h))
      have hw' : w ∈ N₁ \ {t} := hw.resolve_right (fun h => hzw (Set.mem_singleton_iff.mp h).symm)
      have hset : ({x, z, w} : Set V) = {z, x, w} := Set.insert_comm x z {w}
      rw [hset]
      exact key x hx' w hw' hxw
    · by_cases hwt : w = t'
      · subst hwt
        have hx' : x ∈ N₁ \ {t} := hx.resolve_right (fun h => hxt (by simpa using h))
        have hz' : z ∈ N₁ \ {t} := hz.resolve_right (fun h => hzt (by simpa using h))
        have hset : ({x, z, w} : Set V) = {w, x, z} := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset]
        exact key x hx' z hz' hxz
      · -- no `t'` in the triangle: it is an old triangle of `N₁`
        have hx' : x ∈ N₁ := (hx.resolve_right (fun h => hxt (by simpa using h))).1
        have hz' : z ∈ N₁ := (hz.resolve_right (fun h => hzt (by simpa using h))).1
        have hw' : w ∈ N₁ := (hw.resolve_right (fun h => hwt (by simpa using h))).1
        exact htri₁ x hx' z hz' w hw' hxz hxw hzw

end DominanceSwap

end PaperLib.PerfectGraph
