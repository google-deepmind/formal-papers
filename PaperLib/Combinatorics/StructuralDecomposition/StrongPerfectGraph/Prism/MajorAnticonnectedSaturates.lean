/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.AntipathOnHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleWithAntipath
import Mathlib.Tactic.TypeStar

/-!
# Anticonnected sets of major vertices of a prism

Let `Y` be an anticonnected set of major vertices for a prism in a Berge graph, where the paths of
the prism have length at least two. This file shows that at least two vertices of each triangle are
complete to `Y`.

Suppose this fails for the triangle `a`. Take a minimal anticonnected subset of `Y` with two
vertices in one triangle that are not complete to it, say in the triangle `a` again. It is the
vertex set of an antipath `q`. By minimality, one vertex `a i` misses only the first vertex of `q`,
one vertex `a j` misses only the last one, and the third vertex `a k` is complete to `q`. The same
holds for the triangle `b` if two of its vertices are not complete to `q`. In any case some `b l` is
complete to `q`, so `a i`, `q`, `a j` and `b l` form an antihole, and `q` has an odd number of
vertices. Now the theorem on antipaths and holes applies to the hole through `R i` and `R j`. It
says that `b i` and `b j` both miss an inner vertex of `q`, or both ends of `q`. So they are not
complete to `q`, and one of them misses only the first vertex of `q`. This is a contradiction.

## Main results

* `IsPrism.saturatesPrism`: two vertices of each triangle are complete to an anticonnected set of
  major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {q : List V}
  {y₁ y₂ : V}

/-- Let `q` be an antipath from `y₁` to `y₂`, and let every vertex of `q` see one of any two of the
vertices `c 0`, `c 1`, `c 2`. Suppose that at most one of these three vertices is complete to `q`,
but at least two are complete to `q` without `y₁`, and at least two are complete to `q` without
`y₂`. Then one of them misses only `y₁`, another one misses only `y₂`, and the third one is complete
to `q`. -/
private theorem exists_misses_ends {c : Fin 3 → V} (hq : IsAntipathFrom G q y₁ y₂)
    (hmaj : ∀ y ∈ q, ∀ i j, i ≠ j → G.Adj (c i) y ∨ G.Adj (c j) y)
    (hmin : ∀ z, z = y₁ ∨ z = y₂ → ∀ i j, i ≠ j →
      VertexComplete G (c i) ({y | y ∈ q} \ {z}) ∨ VertexComplete G (c j) ({y | y ∈ q} \ {z}))
    {i j : Fin 3} (hij : i ≠ j) (hi : ¬ VertexComplete G (c i) {y | y ∈ q})
    (hj : ¬ VertexComplete G (c j) {y | y ∈ q}) :
    ∃ i j, i ≠ j ∧ (∀ y ∈ q, (¬ G.Adj (c i) y ↔ y = y₁)) ∧ (∀ y ∈ q, (¬ G.Adj (c j) y ↔ y = y₂)) ∧
      ∀ k, k ≠ i → k ≠ j → VertexComplete G (c k) {y | y ∈ q} := by
  obtain ⟨h₁, h₂⟩ := hq.ends_mem
  -- a vertex that is not complete to `q`, but to `q` without `z`, misses only `z`
  have hmiss : ∀ {l z}, ¬ VertexComplete G (c l) {y | y ∈ q} →
      VertexComplete G (c l) ({y | y ∈ q} \ {z}) → ∀ y ∈ q, (¬ G.Adj (c l) y ↔ y = z) := by
    intro l z hl hz y hy
    have key : ∀ y ∈ q, ¬ G.Adj (c l) y → y = z := fun y hy hn => by_contra fun hyz => hn (hz y
      ⟨hy, hyz⟩)
    obtain ⟨w, hw, hn⟩ := not_vertexComplete_iff.mp hl
    exact ⟨key y hy, fun he => he ▸ key w hw hn ▸ hn⟩
  wlog hi₁ : VertexComplete G (c i) ({y | y ∈ q} \ {y₁}) generalizing i j
  · exact this hij.symm hj hi ((hmin y₁ (Or.inl rfl) i j hij).resolve_left hi₁)
  have hi' := hmiss hi hi₁
  have hne : y₁ ≠ y₂ := by
    rintro rfl
    obtain rfl := hq.eq_singleton_of_self
    obtain ⟨w, hw, hn⟩ := not_vertexComplete_iff.mp hj
    obtain rfl := List.mem_singleton.mp hw
    exact (hmaj w h₁ i j hij).elim ((hi' w h₁).mpr rfl) hn
  have hj' := hmiss hj ((hmin y₂ (Or.inr rfl) i j hij).resolve_left fun hc =>
    (hi' y₁ h₁).mpr rfl (hc y₁ ⟨h₁, hne⟩))
  refine ⟨i, j, hij, hi', hj', fun k hki hkj y hy => ?_⟩
  by_cases hy₂ : y = y₂
  · exact (hmin y₁ (Or.inl rfl) k j hkj).elim (fun hc => hc y ⟨hy, fun he => hne (he ▸ hy₂)⟩)
      fun hc => absurd (hc y ⟨hy, fun he => hne (he ▸ hy₂)⟩) ((hj' y hy).mpr hy₂)
  · exact (hmin y₂ (Or.inr rfl) k i hki).elim (fun hc => hc y ⟨hy, hy₂⟩)
      fun hc => absurd (hc y₁ ⟨h₁, hne⟩) ((hi' y₁ h₁).mpr rfl)

namespace IsPrism

/-- If the path `R i` of a prism has length at least two, then `b i` is not adjacent to any vertex
of the triangle `a`. -/
private theorem not_adj_b_a (h : IsPrism G a b R) (hR : ∀ i, 1 < pathLength (R i)) (i j : Fin 3) :
    ¬ G.Adj (b i) (a j) := by
  intro hadj
  by_cases hij : i = j
  · subst hij
    exact (h.isPathFrom i).not_adj_of_two_le_pathLength (hR i) hadj.symm
  · exact h.ne i (h.eq_a_of_adj hij (h.b_mem i) hadj).symm

/-- Let `a i-q-a j` be an antipath of even length at least four such that the third vertex `a k` of
the triangle is complete to `q`. Then neither `b i` nor `b j` is complete to `q` without one of its
ends. The paths `R i` and `R j` form a hole, and `b i` and `b j` are not adjacent to `a i` or `a j`.
-/
private theorem not_completeToEither (h : IsPrism G a b R) (hG : IsBerge G) [Finite V]
    (hR : ∀ i, 1 < pathLength (R i)) {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j)
    (hQ : IsAntipathFrom G (a i :: (q ++ [a j])) (a i) (a j))
    (h4 : 4 ≤ pathLength (a i :: (q ++ [a j]))) (heven : Even (pathLength (a i :: (q ++ [a j]))))
    (hak : VertexComplete G (a k) {x | x ∈ q}) :
    ¬ CompleteToEither G q (b i) ∧ ¬ CompleteToEither G q (b j) := by
  have hij : i ≠ j := fun h => hQ.ends_ne (by omega) (congrArg a h)
  have hi := hR i
  have hj := hR j
  rw [pathLength] at hi hj
  have hC : IsHoleList G ((R i).reverse ++ R j) := (h.isPathFrom i).reverse.isHoleList_append
    (h.isPathFrom j) (fun x hx => h.disjoint hij (List.mem_reverse.mp hx))
    (fun x hx y hy => h.adj_iff hij (List.mem_reverse.mp hx) hy)
    (by rw [List.length_reverse]; omega)
  have hends := (unique_complete_vertex_of_antipath_on_hole hG hC
    (by rw [List.length_append, List.length_reverse]; omega) (u := a i) (v := a j)
    (by simp [h.a_mem i]) (by simp [h.a_mem j]) (h.adj_a hij) hQ h4 heven (z := a k)
    (fun x hx => ?_) fun w hw hwi hwj hadj => ?_).2
  · exact ⟨fun hc => (hends (b i) (by simp [h.b_mem i]) (h.a_ne_b i i).symm (h.a_ne_b j i).symm
        hc).elim (h.not_adj_b_a hR i i) (h.not_adj_b_a hR i j),
      fun hc => (hends (b j) (by simp [h.b_mem j]) (h.a_ne_b i j).symm (h.a_ne_b j j).symm
        hc).elim (h.not_adj_b_a hR j i) (h.not_adj_b_a hR j j)⟩
  · rcases mem_cons_append_singleton.mp hx with rfl | hx | rfl
    exacts [h.adj_a hki, hak x hx, h.adj_a hkj]
  · rcases List.mem_append.mp hw with hw | hw
    · exact hwi (h.eq_a_of_adj hki.symm (List.mem_reverse.mp hw) hadj.symm)
    · exact hwj (h.eq_a_of_adj hkj.symm hw hadj.symm)

/-- Let `q` be an antipath of major vertices for a prism, and suppose that `q` is minimal such that
two vertices of one triangle are not complete to `q`. Then these are not two vertices of the
triangle `a`. -/
private theorem false_of_minimal_antipath [Finite V] (h : IsPrism G a b R) (hG : IsBerge G)
    (hR : ∀ i, 1 < pathLength (R i)) (hq : IsAntipathFrom G q y₁ y₂)
    (hqR : ∀ y ∈ q, ∀ i, y ∉ R i) (hmaj : ∀ y ∈ q, MajorForPrism G a b y)
    (hmin : ∀ z, z = y₁ ∨ z = y₂ → ∀ i j, i ≠ j →
      (VertexComplete G (a i) ({y | y ∈ q} \ {z}) ∨ VertexComplete G (a j) ({y | y ∈ q} \ {z})) ∧
        (VertexComplete G (b i) ({y | y ∈ q} \ {z}) ∨
          VertexComplete G (b j) ({y | y ∈ q} \ {z}))) {i j : Fin 3} (hij : i ≠ j)
    (hi : ¬ VertexComplete G (a i) {y | y ∈ q}) (hj : ¬ VertexComplete G (a j) {y | y ∈ q}) :
    False := by
  have hb := fun {i j} => exists_misses_ends (c := b) (i := i) (j := j) hq
    (fun y hy i j hij => (mem_or_mem_of_nontrivial (hmaj y hy).2 hij).imp .symm .symm)
    fun z hz i j hij => (hmin z hz i j hij).2
  obtain ⟨i, j, hij, hi, hj, hk⟩ := exists_misses_ends (c := a) hq
    (fun y hy i j hij => (mem_or_mem_of_nontrivial (hmaj y hy).1 hij).imp .symm .symm)
    (fun z hz i j hij => (hmin z hz i j hij).1) hij hi hj
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  obtain ⟨h₁, h₂⟩ := hq.ends_mem
  have hne : y₁ ≠ y₂ := by
    rintro rfl
    exact (mem_or_mem_of_nontrivial (hmaj y₁ h₁).1 hij).elim
      (fun hadj => (hi y₁ h₁).mpr rfl hadj.symm) fun hadj => (hj y₁ h₁).mpr rfl hadj.symm
  -- the antipath `a i-q-a j` has even length, since some vertex `b l` is complete to `q`
  have hQ : IsAntipathFrom G (a i :: (q ++ [a j])) (a i) (a j) := by
    refine IsAntipathFrom.cons (hq.concat
      (fun he => hqR y₂ h₂ j (he ▸ h.a_mem j)) hj) (fun he => hqR y₁ h₁ i (he ▸ h.a_mem i))
      fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hi x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact iff_of_false (fun hn => hn (h.adj_a hij)) fun he => hqR y₁ h₁ j (he ▸ h.a_mem j)
  obtain ⟨l, hl⟩ : ∃ l, VertexComplete G (b l) {y | y ∈ q} := by
    by_contra! hno
    obtain ⟨i', j', -, -, -, hk'⟩ := hb (i := 0) (j := 1) (by decide) (hno 0) (hno 1)
    obtain ⟨k', hki', hkj'⟩ := Fin.exists_ne_and_ne_of_two_lt i' j' (by decide)
    exact hno k' (hk' k' hki' hkj')
  have heven := even_pathLength_of_witness hG (h.adj_a hij) hl (h.not_adj_b_a hR l i)
    (h.not_adj_b_a hR l j) hQ
    (by simp [interior_cons_append_singleton])
  have h4 : 4 ≤ pathLength (a i :: (q ++ [a j])) := by
    have h2 := hq.two_le_length_of_ends_ne hne
    rw [pathLength_cons_append_singleton, Nat.even_iff] at heven
    rw [pathLength_cons_append_singleton]
    omega
  obtain ⟨hbi, hbj⟩ := h.not_completeToEither hG hR hki hkj hQ h4 heven (hk k hki hkj)
  -- so `b i` and `b j` are not complete to `q`, and one of them misses only `y₁`
  have hcomplete : ∀ {l}, VertexComplete G (b l) {y | y ∈ q} → CompleteToEither G q (b l) :=
    fun hc => Or.inl fun x hx => hc x (List.mem_of_mem_dropLast hx)
  obtain ⟨i', j', -, hi', -, hk'⟩ := hb hij (hbi ∘ hcomplete) (hbj ∘ hcomplete)
  have hc : CompleteToEither G q (b i') := Or.inr fun x hx => by
    obtain ⟨hx, hx₁⟩ := hq.mem_tail_iff.mp hx
    exact not_not.mp fun hn => hx₁ ((hi' x hx).mp hn)
  obtain rfl | rfl | rfl : i' = i ∨ i' = j ∨ i' = k := by omega
  · exact hbi hc
  · exact hbj hc
  · obtain rfl | rfl | rfl : j' = i ∨ j' = j ∨ j' = i' := by omega
    exacts [hbj (hcomplete (hk' j hkj.symm hij.symm)), hbi (hcomplete (hk' i hki.symm hij)),
      hbi (hcomplete (hk' i hki.symm hki.symm))]

/-- Let `Y` be an anticonnected set outside a prism of a Berge graph, where the three paths of the
prism have length at least two. If every vertex of `Y` is adjacent to at least two vertices of each
triangle, then at least two vertices of each triangle are complete to `Y`. This is statement 7.3 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem saturatesPrism [Finite V] (h : IsPrism G a b R) (hG : IsBerge G)
    (hR : ∀ i, 1 < pathLength (R i)) {Y : Set V} (hY : AnticonnectedSet G Y)
    (hYR : ∀ y ∈ Y, ∀ i, y ∉ R i) (hmaj : ∀ y ∈ Y, MajorForPrism G a b y) :
    SaturatesPrism a b {v | VertexComplete G v Y} := by
  by_contra hsat
  -- take a minimal antipath in `Y` that is not seen completely by two vertices of a triangle
  obtain ⟨q, y₁, y₂, hq, hqY, ⟨u, v, ⟨i, j, hij, huv⟩, hu, hv⟩, hmin⟩ := exists_minimal_antipath
    (R := fun u v => ∃ i j, i ≠ j ∧ ((u = a i ∧ v = a j) ∨ (u = b i ∧ v = b j)))
    (by
      rintro _ _ ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [h.adj_a hij, h.adj_b hij]) hY <| by
    have key : ∀ c : Fin 3 → V, ¬ {i | c i ∈ {v | VertexComplete G v Y}}.Nontrivial →
        ∃ i j, i ≠ j ∧ ¬ VertexComplete G (c i) Y ∧ ¬ VertexComplete G (c j) Y := by
      intro c hc
      by_contra! hno
      have h01 := hno 0 1 (by decide)
      have h02 := hno 0 2 (by decide)
      have h12 := hno 1 2 (by decide)
      by_cases h0 : VertexComplete G (c 0) Y
      · by_cases h1 : VertexComplete G (c 1) Y
        exacts [hc ⟨0, h0, 1, h1, by decide⟩, hc ⟨0, h0, 2, h12 h1, by decide⟩]
      · exact hc ⟨1, h01 h0, 2, h02 h0, by decide⟩
    rcases not_and_or.mp hsat with ha | hb
    · obtain ⟨i, j, hij, hi, hj⟩ := key a ha
      exact ⟨a i, a j, ⟨i, j, hij, Or.inl ⟨rfl, rfl⟩⟩, hi, hj⟩
    · obtain ⟨i, j, hij, hi, hj⟩ := key b hb
      exact ⟨b i, b j, ⟨i, j, hij, Or.inr ⟨rfl, rfl⟩⟩, hi, hj⟩
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.false_of_minimal_antipath hG hR hq (fun y hy => hYR y (hqY hy))
      (fun y hy => hmaj y (hqY hy)) (fun z hz i j hij =>
        ⟨hmin z hz _ _ ⟨i, j, hij, Or.inl ⟨rfl, rfl⟩⟩,
          hmin z hz _ _ ⟨i, j, hij, Or.inr ⟨rfl, rfl⟩⟩⟩)
      hij hu hv
  · exact h.swap.false_of_minimal_antipath hG (by simpa using hR) hq
      (fun y hy i => by simpa using hYR y (hqY hy) i) (fun y hy => (hmaj y (hqY hy)).symm)
      (fun z hz i j hij =>
        ⟨hmin z hz _ _ ⟨i, j, hij, Or.inr ⟨rfl, rfl⟩⟩,
          hmin z hz _ _ ⟨i, j, hij, Or.inl ⟨rfl, rfl⟩⟩⟩)
      hij hu hv

end IsPrism

end PaperLib.PerfectGraph
