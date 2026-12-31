/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RetainedEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.WordRepresentable.Orientation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The even prism on nine vertices

This file studies a graph `G` with nine vertices that is an even prism. Each path of the prism has
three vertices. So every vertex of `G` has a level and a path number, both in `Fin 3`. The levels
`0` and `2` are the two triangles. The other edges join the vertices of level `1` to the vertices of
levels `0` and `2` with the same path number. The file shows three facts.

* The graph `G` is the line graph of a bipartite graph. One side of the bipartite graph has a vertex
  for the triangle of level `0`, and a vertex for each pair of vertices of levels `1` and `2` on one
  path. The other side is the same with the levels `0` and `2` exchanged. A vertex of `G` is in one
  of these cliques on each side, and two vertices are adjacent exactly when they share a clique.
* Every path of every prism in `G` has length two. The triangles of `G` are the levels `0` and `2`.
  So the inner vertices of the paths have level `1`, and no two vertices of level `1` are adjacent.
* Every path of every prism in the complement of `G` has length one. Let `x` be an inner vertex of a
  path, and let `a`, `b` and `a'`, `b'` be the ends of the other two paths. Then `x, a, b'` and
  `x, a', b` are triangles of `G`, so `a` and `a'` are in the same triangle of `G`. But `a` and `a'`
  are adjacent in the complement of `G`.

## Main results

* `IsNineVertexEvenPrism.isLineGraphOfBipartite`: the line graph
* `IsNineVertexEvenPrism.pathLength_eq_two`: the paths of a prism in `G`
* `IsNineVertexEvenPrism.pathLength_eq_one_of_compl`: the paths of a prism in the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}

/-- If the paths of a prism have even length and the graph has nine vertices, then each path has
three vertices. -/
private theorem length_eq_three (hcard : Nat.card V = 9) (h : IsEvenPrism G a b R)
    (i : Fin 3) : (R i).length = 3 := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hinj : Function.Injective fun x : Σ i, Fin (R i).length => (R x.1)[x.2] := by
    rintro ⟨i, k⟩ ⟨j, l⟩ (hkl : (R i)[k] = (R j)[l])
    obtain rfl : i = j := h.eq_of_mem (hkl ▸ List.getElem_mem _) (List.getElem_mem l.isLt)
    exact congrArg _ (Fin.ext ((h.isPathFrom i).nodup.getElem_inj_iff.mp hkl))
  have hsum := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_three, hcard] at hsum
  simp only [Fintype.card_fin] at hsum
  have h3 : ∀ j, 3 ≤ (R j).length := by
    intro j
    obtain ⟨k, hk⟩ := h.even j
    have := h.two_le_length j
    unfold pathLength at hk
    omega
  have h0 := h3 0
  have h1 := h3 1
  have h2 := h3 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- In an even prism on nine vertices, each vertex has a level and a path number. Two vertices are
adjacent exactly when they have the same level `0` or `2` and different path numbers, or have the
same path number and exactly one of them has level `1`. -/
private theorem exists_coordinates (hG : IsNineVertexEvenPrism G) :
    ∃ level path : V → Fin 3, (∀ x y, level x = level y → path x = path y → x = y) ∧
      ∀ x y, G.Adj x y ↔ (level x = level y ∧ level x ≠ 1 ∧ path x ≠ path y) ∨
        (path x = path y ∧ (level x = 1 ↔ level y ≠ 1)) := by
  obtain ⟨⟨a, b, R, h, hcover⟩, hcard⟩ := hG
  have hlen := length_eq_three hcard h
  have hc : ∀ i, ∃ c, R i = [a i, c, b i] := by
    intro i
    obtain ⟨x, y, z, hi⟩ := List.length_eq_three.mp (hlen i)
    have hx := (h.isPathFrom i).head?_eq
    have hz := (h.isPathFrom i).getLast?_eq
    rw [hi] at hx hz
    obtain rfl : x = a i := by simpa using hx
    obtain rfl : z = b i := by simpa using hz
    exact ⟨y, hi⟩
  choose c hc using hc
  -- The vertex `v l i` is the vertex of level `l` on the path number `i`.
  let v : Fin 3 → Fin 3 → V := ![a, c, b]
  have hmem : ∀ l i, v l i ∈ R i := fun l i => by
    rw [hc i]
    fin_cases l <;> simp [v]
  have hpath : ∀ i, G.Adj (a i) (c i) ∧ G.Adj (c i) (b i) ∧ ¬ G.Adj (a i) (b i) := by
    intro i
    have hp := (h.isPathFrom i).isPathList
    rw [hc i] at hp
    exact ⟨(hp.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (by simp),
      (hp.adj_iff (i := 1) (j := 2) (by simp) (by simp)).mpr (by simp),
      fun h => by simpa using (hp.adj_iff (i := 0) (j := 2) (by simp) (by simp)).mp h⟩
  have hva : ∀ l i, v l i = a i ↔ l = 0 := by
    intro l i
    fin_cases l
    exacts [iff_of_true rfl rfl, iff_of_false (hpath i).1.ne' (by decide),
      iff_of_false (h.ne i).symm (by decide)]
  have hvb : ∀ l i, v l i = b i ↔ l = 2 := by
    intro l i
    fin_cases l
    exacts [iff_of_false (h.ne i) (by decide), iff_of_false (hpath i).2.1.ne (by decide),
      iff_of_true rfl rfl]
  have hadj : ∀ l m i j, G.Adj (v l i) (v m j) ↔
      (l = m ∧ l ≠ 1 ∧ i ≠ j) ∨ (i = j ∧ (l = 1 ↔ m ≠ 1)) := by
    intro l m i j
    by_cases hij : i = j
    · subst hij
      have := hpath i
      fin_cases l <;> fin_cases m <;> simp_all [v, G.adj_comm]
    · rw [h.adj_iff hij (hmem l i) (hmem m j), hva, hva, hvb, hvb]
      omega
  have hv : ∀ x, ∃ l i, x = v l i := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    rw [hc i] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    exacts [⟨0, i, rfl⟩, ⟨1, i, rfl⟩, ⟨2, i, rfl⟩]
  choose level path hv using hv
  exact ⟨level, path, fun x y hl hp => (hv x).trans (by rw [hl, hp, ← hv]),
    fun x y => by rw [← hadj, ← hv, ← hv]⟩

/-- An even prism on nine vertices is the line graph of a bipartite graph. -/
theorem IsNineVertexEvenPrism.isLineGraphOfBipartite (hG : IsNineVertexEvenPrism G) :
    IsLineGraphOfBipartite G := by
  obtain ⟨level, path, hinj, hadj⟩ := exists_coordinates hG
  -- `side` gives the numbers of the two cliques of a vertex. The number of a triangle is `0`.
  let side : Fin 3 → Fin 3 → Fin 4 × Fin 4 := fun l i =>
    (if l = 0 then 0 else i.succ, if l = 2 then 0 else i.succ)
  have hside : ∀ l i m j, side l i = side m j → l = m ∧ i = j := by decide
  have hsideAdj : ∀ l i m j, ((⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4))).Adj
      (side l i) (side m j) ↔ (l = m ∧ l ≠ 1 ∧ i ≠ j) ∨ (i = j ∧ (l = 1 ↔ m ≠ 1)) := by
    simp only [SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
    decide
  let φ : G ↪g (⊤ : SimpleGraph (Fin 4)) □ (⊤ : SimpleGraph (Fin 4)) :=
    { toFun := fun x => side (level x) (path x)
      inj' := fun x y h => hinj x y (hside _ _ _ _ h).1 (hside _ _ _ _ h).2
      map_rel_iff' := fun {x y} => (hsideAdj _ _ _ _).trans (hadj x y).symm }
  exact isLineGraphOfBipartite_of_embedding (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)
    (φ.trans (SimpleGraph.completeBipartiteGraphLineGraphIso _ _).symm.toEmbedding)

/-- An even prism on nine vertices has three levels. The vertices of a triangle have the same level,
and this is not the middle level `1`. Two different vertices off the middle level are adjacent
exactly when they have the same level. Two vertices of the middle level are not adjacent. -/
private theorem exists_level (hG : IsNineVertexEvenPrism G) : ∃ level : V → Fin 3,
    (∀ {x y z}, G.Adj x y → G.Adj x z → G.Adj y z → level x = level y ∧ level x ≠ 1) ∧
    (∀ {x y}, x ≠ y → level x ≠ 1 → level y ≠ 1 → (G.Adj x y ↔ level x = level y)) ∧
    ∀ {x y}, level x = 1 → level y = 1 → ¬ G.Adj x y := by
  obtain ⟨level, path, hinj, hadj⟩ := exists_coordinates hG
  refine ⟨level, fun {x y z} hxy hxz hyz => ?_, fun {x y} hne hx hy => ?_, fun {x y} hx hy => ?_⟩
  · rw [hadj] at hxy hxz hyz
    omega
  · have : ¬ (level x = level y ∧ path x = path y) := fun h => hne (hinj x y h.1 h.2)
    rw [hadj]
    omega
  · rw [hadj]
    omega

/-- In an even prism on nine vertices, every path of every prism has length two. -/
theorem IsNineVertexEvenPrism.pathLength_eq_two (hG : IsNineVertexEvenPrism G)
    (h : IsPrism G a b R) (i : Fin 3) : pathLength (R i) = 2 := by
  obtain ⟨level, htri, hadj, hmid⟩ := exists_level hG
  have hlevel : ∀ c : Fin 3 → V, (∀ {i j}, i ≠ j → G.Adj (c i) (c j)) →
      ∀ i j, i ≠ j → level (c i) = level (c j) ∧ level (c i) ≠ 1 := by
    intro c hc i j hij
    obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    exact htri (hc hij) (hc hmi.symm) (hc hmj.symm)
  have ha := hlevel a h.adj_a
  have hb := hlevel b h.adj_b
  -- The two triangles of the prism are on different levels.
  have hab : ∀ i j, level (a i) ≠ level (b j) := by
    intro i j he
    obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    have him := (hadj (h.a_ne_b i m) (ha i m hmi.symm).2 (hb m j hmj).2).mpr
      (he.trans (hb j m hmj.symm).1)
    exact h.ne m (h.eq_a_of_adj hmi (h.b_mem m) him.symm).symm
  obtain ⟨j, hji⟩ := exists_ne i
  have haj := (ha j i hji).2
  have hbj := (hb j i hji).2
  -- So the inner vertices of the path are on the middle level.
  have hinner : ∀ x ∈ interior (R i), level x = 1 := by
    intro x hx
    obtain ⟨hxR, hxa, hxb⟩ := (h.isPathFrom i).mem_interior_iff.mp hx
    have hne : ∀ y ∈ R j, x ≠ y := fun y hy he => h.disjoint hji.symm hxR (he ▸ hy)
    by_contra hx1
    have hcases : level x = level (a j) ∨ level x = level (b j) := by
      have := hab j j
      omega
    rcases hcases with he | he
    · exact hxa (h.eq_a_of_adj hji.symm hxR ((hadj (hne _ (h.a_mem j)) hx1 haj).mpr he))
    · exact hxb (h.eq_b_of_adj hji.symm hxR ((hadj (hne _ (h.b_mem j)) hx1 hbj).mpr he))
  have hnadj : ¬ G.Adj (a i) (b i) := fun hadj' =>
    hab i i ((hadj (h.ne i) (ha i j hji.symm).2 (hb i j hji.symm).2).mp hadj')
  obtain ⟨x, hx, -⟩ := (h.isPathFrom i).exists_interior_adj_head
    ((h.isPathFrom i).three_le_length_of_not_adj (h.ne i) hnadj)
  exact (h.isPathFrom i).isPathList.pathLength_eq_two_of_isolated_interior hx fun y hy =>
    hmid (hinner x hx) (hinner y hy)

/-- If the complement of `G` is an even prism on nine vertices, then every path of every prism in
`G` has length one. -/
theorem IsNineVertexEvenPrism.pathLength_eq_one_of_compl
    (hG : IsNineVertexEvenPrism Gᶜ) (h : IsPrism G a b R) (k : Fin 3) : pathLength (R k) = 1 := by
  obtain ⟨level, htri, hadj, -⟩ := exists_level hG
  by_contra hk
  have h2 := h.two_le_length k
  obtain ⟨x, hx, -⟩ := (h.isPathFrom k).exists_interior_adj_head (by unfold pathLength at hk; omega)
  obtain ⟨hxR, hxa, hxb⟩ := (h.isPathFrom k).mem_interior_iff.mp hx
  -- For `i ≠ k` the vertex `x` is on the level of `a i`, and this is not the middle level.
  have key : ∀ i j, i ≠ k → j ≠ k → i ≠ j → level x = level (a i) ∧ level x ≠ 1 := by
    intro i j hi hj hij
    refine htri ⟨fun he => h.disjoint hi.symm hxR (he ▸ h.a_mem i), fun hxi => ?_⟩
      ⟨fun he => h.disjoint hj.symm hxR (he ▸ h.b_mem j), fun hxj => ?_⟩
      ⟨h.a_ne_b i j, fun hadj' => h.ne i (h.eq_b_of_adj hij (h.a_mem i) hadj')⟩
    exacts [hxa (h.eq_a_of_adj hi.symm hxR hxi), hxb (h.eq_b_of_adj hj.symm hxR hxj)]
  obtain ⟨i, j, hij, hi, hj⟩ := (by decide : ∀ k : Fin 3, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k) k
  obtain ⟨hxi, hx1⟩ := key i j hi hj hij
  have hxj := (key j i hj hi hij.symm).1
  exact ((hadj (h.adj_a hij).ne (hxi ▸ hx1) (hxj ▸ hx1)).mpr (hxi.symm.trans hxj)).2 (h.adj_a hij)

end PaperLib.PerfectGraph
