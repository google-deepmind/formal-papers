/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# Basic facts on prisms

The three paths of a prism are disjoint, and the ends `a i` and `b i` form two disjoint triangles.
The definition of a prism does not change when the two triangles are exchanged or when the three
paths are permuted. A set of vertices of a prism is local exactly when any two of its vertices on
different paths are adjacent.

## Main results

* `isPrism_of_paths`: building a prism from its three paths
* `IsPrism.disjoint`: the paths are disjoint
* `IsPrism.swap`, `IsPrism.perm`: the symmetries of a prism
* `IsPrism.localForPrism_iff`: local sets in terms of pairs of vertices
* `IsEvenPrism.isLongPrism`: even prisms are long

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}

/-- Let `Pᵢ` be a path from `aᵢ` to `bᵢ ≠ aᵢ`, for three values of `i`. Suppose that for any two of
the paths the only edges between them join their `a`-ends or their `b`-ends, and that these edges
are present. Then the three paths form a prism. -/
theorem isPrism_of_paths {a₀ a₁ a₂ b₀ b₁ b₂ : V} {P₀ P₁ P₂ : List V}
    (h₀ : a₀ ≠ b₀) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (hP₀ : IsPathFrom G P₀ a₀ b₀)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (h₀₁ : JoinedAtEnds G P₀ a₀ b₀ P₁ a₁ b₁)
    (h₀₂ : JoinedAtEnds G P₀ a₀ b₀ P₂ a₂ b₂)
    (h₁₂ : JoinedAtEnds G P₁ a₁ b₁ P₂ a₂ b₂) :
    IsPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] ![P₀, P₁, P₂] where
  isPathFrom i := by
    fin_cases i
    exacts [hP₀, hP₁, hP₂]
  ne i := by
    fin_cases i
    exacts [h₀, h₁, h₂]
  adj_iff {i j} hij u v hu hv := by
    wlog hlt : i < j generalizing i j u v
    · rw [G.adj_comm, this hij.symm v u hv hu (by omega), and_comm, and_comm (a := v = _)]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hlt (by decide)
      | exact h₀₁ u hu v hv
      | exact h₀₂ u hu v hv
      | exact h₁₂ u hu v hv

namespace IsPrism

/-- The vertex `a i` lies on the path `R i`. -/
theorem a_mem (h : IsPrism G a b R) (i : Fin 3) : a i ∈ R i :=
  (h.isPathFrom i).ends_mem.1

/-- The vertex `b i` lies on the path `R i`. -/
theorem b_mem (h : IsPrism G a b R) (i : Fin 3) : b i ∈ R i :=
  (h.isPathFrom i).ends_mem.2

/-- Distinct vertices `a i` and `a j` are adjacent. -/
theorem adj_a (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) : G.Adj (a i) (a j) :=
  (h.adj_iff hij (h.a_mem i) (h.a_mem j)).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Distinct vertices `b i` and `b j` are adjacent. -/
theorem adj_b (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) : G.Adj (b i) (b j) :=
  (h.adj_iff hij (h.b_mem i) (h.b_mem j)).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Exchanging the two triangles of a prism and reversing its paths gives a prism. -/
theorem swap (h : IsPrism G a b R) : IsPrism G b a (fun i => (R i).reverse) where
  isPathFrom i := (h.isPathFrom i).reverse
  ne i := (h.ne i).symm
  adj_iff hij _ _ hu hv :=
    (h.adj_iff hij (List.mem_reverse.mp hu) (List.mem_reverse.mp hv)).trans or_comm

/-- Permuting the paths of a prism gives a prism. -/
theorem perm (h : IsPrism G a b R) (σ : Equiv.Perm (Fin 3)) :
    IsPrism G (fun i => a (σ i)) (fun i => b (σ i)) (fun i => R (σ i)) where
  isPathFrom i := h.isPathFrom (σ i)
  ne i := h.ne (σ i)
  adj_iff hij := h.adj_iff (σ.injective.ne hij)

/-- No vertex `a i` is a vertex `b j`. For `i ≠ j`, the third path of the prism would otherwise have
only one vertex. -/
theorem a_ne_b (h : IsPrism G a b R) (i j : Fin 3) : a i ≠ b j := by
  rcases eq_or_ne i j with rfl | hij
  · exact h.ne i
  obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  intro he
  rcases (h.adj_iff hmi (h.b_mem m) (h.a_mem i)).mp (he ▸ h.adj_b hmj) with ⟨h', -⟩ | ⟨-, h'⟩
  exacts [h.ne m h'.symm, h.ne i h']

/-- Only the vertex `a j` of the triangle `a` lies on the path `R j`. -/
private theorem a_notMem (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) : a i ∉ R j := by
  obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  intro hi
  rcases (h.adj_iff hmj (h.a_mem m) hi).mp (h.adj_a hmi) with ⟨-, h'⟩ | ⟨h', -⟩
  exacts [(h.adj_a hij).ne h', h.ne m h']

/-- The paths of a prism are disjoint. -/
theorem disjoint (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) {x : V} (hx : x ∈ R i) :
    x ∉ R j := by
  intro hxj
  obtain ⟨y, hy, hxy⟩ := (h.isPathFrom i).isPathList.exists_adj_mem
    ((h.isPathFrom i).two_le_length_of_ends_ne (h.ne i)) hx
  rcases (h.adj_iff hij hy hxj).mp hxy.symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h.a_notMem hij.symm hx
  · exact h.swap.a_notMem hij.symm (List.mem_reverse.mpr hx)

/-- A path of a prism that contains `a i` or `b i` is the path `R i`. -/
theorem eq_of_mem (h : IsPrism G a b R) {i j : Fin 3} {x : V} (hi : x ∈ R i) (hj : x ∈ R j) :
    i = j :=
  by_contra fun hij => h.disjoint hij hi hj

/-- If a vertex of `R i` is adjacent to `a j` for some `j ≠ i`, then it is `a i`. -/
theorem eq_a_of_adj (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) {y : V} (hy : y ∈ R i)
    (hadj : G.Adj y (a j)) : y = a i :=
  ((h.adj_iff hij hy (h.a_mem j)).mp hadj).elim And.left fun hc => absurd hc.2 (h.a_ne_b j j)

/-- If a vertex of `R i` is adjacent to `b j` for some `j ≠ i`, then it is `b i`. -/
theorem eq_b_of_adj (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) {y : V} (hy : y ∈ R i)
    (hadj : G.Adj y (b j)) : y = b i :=
  ((h.adj_iff hij hy (h.b_mem j)).mp hadj).elim (fun hc => absurd hc.2.symm (h.a_ne_b j j)) And.left

/-- Every path of a prism has at least two vertices. -/
theorem two_le_length (h : IsPrism G a b R) (i : Fin 3) : 2 ≤ (R i).length :=
  (h.isPathFrom i).two_le_length_of_ends_ne (h.ne i)

/-- A path of even length in a prism has length at least two, since its ends are distinct. -/
theorem one_lt_pathLength_of_even (h : IsPrism G a b R) {i : Fin 3}
    (hi : Even (pathLength (R i))) : 1 < pathLength (R i) := by
  have := h.two_le_length i
  obtain ⟨k, hk⟩ := hi
  unfold pathLength at hk ⊢
  omega

/-- A set of vertices of a prism is local exactly when any two of its vertices on different paths
are adjacent. -/
theorem localForPrism_iff (h : IsPrism G a b R) {X : Set V} (hX : ∀ x ∈ X, ∃ i, x ∈ R i) :
    LocalForPrism a b R X ↔
      ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ X, x ∈ R i → ∀ y ∈ X, y ∈ R j → G.Adj x y := by
  constructor
  · rintro (⟨k, hk⟩ | ha | hb) i j hij x hx hxi y hy hyj
    · exact absurd ((h.eq_of_mem hxi (hk hx)).trans (h.eq_of_mem (hk hy) hyj)) hij
    · obtain ⟨k, rfl⟩ := ha hx
      obtain ⟨l, rfl⟩ := ha hy
      rw [h.eq_of_mem (h.a_mem k) hxi, h.eq_of_mem (h.a_mem l) hyj]
      exact h.adj_a hij
    · obtain ⟨k, rfl⟩ := hb hx
      obtain ⟨l, rfl⟩ := hb hy
      rw [h.eq_of_mem (h.b_mem k) hxi, h.eq_of_mem (h.b_mem l) hyj]
      exact h.adj_b hij
  · intro hadj
    refine or_iff_not_imp_left.mpr fun hone => ?_
    simp only [not_exists, Set.not_subset] at hone
    -- two vertices of `X` on different paths are in the same triangle, and so are all the others
    obtain ⟨z, hz, -⟩ := hone 0
    obtain ⟨i, hi⟩ := hX z hz
    obtain ⟨y, hy, hyi⟩ := hone i
    obtain ⟨j, hj⟩ := hX y hy
    have hij : i ≠ j := fun he => hyi (he ▸ hj)
    have key : ∀ x ∈ X, ∃ k, x ∈ R k ∧ (k ≠ i ∨ k ≠ j) := fun x hx =>
      (hX x hx).imp fun k hk => ⟨hk, by omega⟩
    rcases (h.adj_iff hij hi hj).mp (hadj hij z hz hi y hy hj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl fun x hx => ?_
      obtain ⟨k, hk, hki | hkj⟩ := key x hx
      · exact ⟨k, (h.eq_a_of_adj hki hk (hadj hki x hx hk _ hz hi)).symm⟩
      · exact ⟨k, (h.eq_a_of_adj hkj hk (hadj hkj x hx hk _ hy hj)).symm⟩
    · refine Or.inr fun x hx => ?_
      obtain ⟨k, hk, hki | hkj⟩ := key x hx
      · exact ⟨k, (h.eq_b_of_adj hki hk (hadj hki x hx hk _ hz hi)).symm⟩
      · exact ⟨k, (h.eq_b_of_adj hkj hk (hadj hkj x hx hk _ hy hj)).symm⟩

end IsPrism

/-- An even prism is long, since its paths have positive even length. -/
theorem IsEvenPrism.isLongPrism (h : IsEvenPrism G a b R) : IsLongPrism G a b R :=
  ⟨h.toIsPrism, 0, h.one_lt_pathLength_of_even (h.even 0)⟩

end PaperLib.PerfectGraph
