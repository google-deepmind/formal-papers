/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexPosition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TypeStar

/-!
# Linking an anticonnected set onto a triangle

Let an anticonnected set `X` in a Berge graph be linked onto a triangle by three paths, each of
which has exactly one `X`-complete vertex. Then two of the paths have length zero, or one has length
zero and the other two have length one. In the second case every `X`-complete vertex sees one of the
two triangle vertices on the paths of length one.

## Main results

* `short_paths_of_set_linked_onto_triangle`: the paths are short
* `adj_or_adj_of_vertexComplete_of_two_paths`: if one of the three paths is a single vertex, then
  every `X`-complete vertex sees the triangle vertex on one of the other two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.8)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {X : Set V}

/-- Let `P₁.reverse ++ P₂` be an odd path from `b₁` to `b₂` with `X`-complete ends and no
`X`-complete edge, and let `P₁` be a path from `a₁` to `b₁`. Suppose an `X`-complete vertex `z` sees
only `a₁` on `P₁`, and sees the first vertex `a₂` of `P₂`. If `P₂` has length at least one, then
`P₁` has length at most one. -/
private theorem pathLength_le_one_of_append [Finite V] (hG : IsBerge G) (hX : AnticonnectedSet G X)
    {a₁ a₂ b₁ b₂ z : V} {P₁ P₂ : List V} (hQ : IsPathFrom G (P₁.reverse ++ P₂) b₁ b₂)
    (hodd : Odd (pathLength (P₁.reverse ++ P₂))) (hb₁ : VertexComplete G b₁ X)
    (hb₂ : VertexComplete G b₂ X)
    (hnoedge : ¬ ∃ u ∈ P₁.reverse ++ P₂, ∃ v ∈ P₁.reverse ++ P₂, EdgeComplete G X u v)
    (he₁ : IsPathFrom G P₁ a₁ b₁) (he₂ : IsPathFrom G P₂ a₂ b₂) (h₂ : 1 ≤ pathLength P₂)
    (hz : VertexComplete G z X) (hz₁ : ∀ x ∈ P₁, (G.Adj z x ↔ x = a₁)) (hz₂ : G.Adj z a₂) :
    pathLength P₁ ≤ 1 := by
  by_contra! hlen
  have hlen₁ := he₁.isPathList.length_eq_pathLength_add_one
  obtain ⟨ha₁P, hb₁P⟩ := he₁.ends_mem
  obtain ⟨ha₂P, hb₂P⟩ := he₂.ends_mem
  have hab₁ : a₁ ≠ b₁ := he₁.ends_ne (by omega)
  have hdisj : ∀ x ∈ P₁, x ∉ P₂ := fun x hx hx' =>
    (List.nodup_append.mp hQ.nodup).2.2 x (List.mem_reverse.mpr hx) x hx' rfl
  have hint : ∀ x ∈ P₁ ++ P₂, x ≠ b₁ → x ≠ b₂ → x ∈ interior (P₁.reverse ++ P₂) :=
    fun x hx h₁ h₂ => hQ.mem_interior_iff.mpr ⟨by simpa using hx, h₁, h₂⟩
  have hP₁ : 1 < P₁.reverse.length := by rw [List.length_reverse]; omega
  rcases adj_first_two_or_only_penultimate hG hX hQ hodd hb₁ hb₂ hnoedge
      (by rw [List.length_append]; omega) hz with (h | h) | h
  · exact hab₁ ((hz₁ b₁ hb₁P).mp h).symm
  · rw [List.getElem_append_left hP₁, List.getElem_reverse, hz₁ _ (List.getElem_mem _),
      ← he₁.getElem_zero, he₁.nodup.getElem_inj_iff] at h
    omega
  · have h₁ : a₁ = _ := h.subset ⟨hint a₁ (by simp [ha₁P]) hab₁ fun h => hdisj a₁ ha₁P (h ▸ hb₂P),
      (hz₁ a₁ ha₁P).mpr rfl⟩
    have h₂ : a₂ = _ := h.subset ⟨hint a₂ (by simp [ha₂P]) (fun h => hdisj b₁ hb₁P (h ▸ ha₂P))
      (he₂.ends_ne h₂), hz₂⟩
    exact hdisj a₁ ha₁P (h₁.trans h₂.symm ▸ ha₂P)

/-- Statement 2.8 for a linkage in which the lengths of `P i` and `P j` have the same parity. -/
private theorem short_paths_of_same_parity [Finite V] (hG : IsBerge G) (hX : AnticonnectedSet G X)
    {a b : Fin 3 → V} {P : Fin 3 → List V} (h : SetLinkedOntoTriangle G X a P)
    (hP : ∀ i, IsPathFrom G (P i) (a i) (b i))
    (hb : ∀ i, ∀ x ∈ P i, (VertexComplete G x X ↔ x = b i)) {i j : Fin 3} (hij : i ≠ j)
    (hpar : pathLength (P i) % 2 = pathLength (P j) % 2) :
    {i | pathLength (P i) = 0}.Nontrivial ∨
      ∃ k, pathLength (P k) = 0 ∧ (∀ l ≠ k, pathLength (P l) = 1) ∧
        ∀ v, VertexComplete G v X → ∃ l ≠ k, G.Adj v (a l) := by
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  have hends l := (hP l).ends_mem
  have hbX l := (hb l _ (hends l).2).mpr rfl
  have hQ : IsPathFrom G ((P i).reverse ++ P j) (b i) (b j) :=
    (hP i).reverse.append (hP j) (fun x hx => h.disjoint hij (List.mem_reverse.mp hx))
      fun x hx y hy => h.adj_iff hij (List.mem_reverse.mp hx) hy
  have hmemQ : ∀ {x}, x ∈ (P i).reverse ++ P j ↔ x ∈ P i ∨ x ∈ P j := by simp
  by_cases hbb : G.Adj (b i) (b j)
  · -- if `b i` and `b j` are adjacent, then both paths have length zero
    obtain ⟨hbi, hbj⟩ := (h.adj_iff hij (hends i).2 (hends j).2).mp hbb
    refine Or.inl ⟨i, ?_, j, ?_, hij⟩
    · simp [(hbi ▸ hP i).eq_singleton_of_self, pathLength]
    · simp [(hbj ▸ hP j).eq_singleton_of_self, pathLength]
  have hnoedge := no_completeEdge_of_not_adj (l := (P i).reverse ++ P j) (fun x hx hxX =>
    (hmemQ.mp hx).imp (fun hx => (hb i x hx).mp hxX) fun hx => (hb j x hx).mp hxX) hbb
  have hodd : Odd (pathLength ((P i).reverse ++ P j)) := by
    have := (hP i).isPathList.length_eq_pathLength_add_one
    have := (hP j).isPathList.length_eq_pathLength_add_one
    rw [pathLength.eq_1, List.length_append, List.length_reverse, Nat.odd_iff]
    omega
  -- `b k` sees the path from `b i` to `b j`, so it is `a k`
  have hsees : ∀ {v}, VertexComplete G v X → ∃ x ∈ interior ((P i).reverse ++ P j), G.Adj v x :=
    exists_interior_adj_of_vertexComplete hG hX hQ hodd (hbX i) (hbX j) hnoedge
  have hbk : b k = a k := by
    obtain ⟨x, hx, hbx⟩ := hsees (hbX k)
    exact (hmemQ.mp (interior_subset hx)).elim
      (fun hx => ((h.adj_iff hki (hends k).2 hx).mp hbx).1)
      fun hx => ((h.adj_iff hkj (hends k).2 hx).mp hbx).1
  have hk : pathLength (P k) = 0 := by simp [(hbk ▸ hP k).eq_singleton_of_self, pathLength]
  rcases Nat.eq_zero_or_pos (pathLength (P i)) with hi | hi
  · exact Or.inl ⟨i, hi, k, hk, hki.symm⟩
  rcases Nat.eq_zero_or_pos (pathLength (P j)) with hj | hj
  · exact Or.inl ⟨j, hj, k, hk, hkj.symm⟩
  have hbk_adj {l} (hkl : k ≠ l) : ∀ x ∈ P l, (G.Adj (b k) x ↔ x = a l) := fun x hx => by
    rw [h.adj_iff hkl (hends k).2 hx, and_iff_right hbk]
  have hi1 := pathLength_le_one_of_append hG hX hQ hodd (hbX i) (hbX j) hnoedge (hP i) (hP j) hj
    (hbX k) (hbk_adj hki) ((hbk_adj hkj _ (hends j).1).mpr rfl)
  have hrev : ((P i).reverse ++ P j).reverse = (P j).reverse ++ P i := by simp
  have hj1 := pathLength_le_one_of_append hG hX (hrev ▸ hQ.reverse)
    (by rwa [← hrev, pathLength_reverse]) (hbX j) (hbX i)
    (by simpa only [← hrev, List.mem_reverse] using hnoedge) (hP j) (hP i) hi (hbX k)
    (hbk_adj hkj) ((hbk_adj hki _ (hends i).1).mpr rfl)
  refine Or.inr ⟨k, hk, fun l hl => ?_, fun v hv => ?_⟩
  · rcases (by omega : l = i ∨ l = j) with rfl | rfl <;> omega
  · obtain ⟨x, hx, hvx⟩ := hsees hv
    obtain ⟨hxQ, hxi, hxj⟩ := hQ.mem_interior_iff.mp hx
    rcases hmemQ.mp hxQ with hx | hx
    · exact ⟨i, hki.symm,
        ((hP i).eq_or_eq_of_pathLength_one (by omega) x hx).resolve_right hxi ▸ hvx⟩
    · exact ⟨j, hkj.symm,
        ((hP j).eq_or_eq_of_pathLength_one (by omega) x hx).resolve_right hxj ▸ hvx⟩

/-- Let `G` be Berge and `X` anticonnected, and let `X` be linked onto the triangle `a 0, a 1, a 2`
by the paths `P 0, P 1, P 2`. Let `P i` go from `a i` to `b i`, and let `b i` be the only
`X`-complete vertex of `P i`. Then at least two of the paths have length zero, or one path `P k` has
length zero and the other two have length one. In the second case, every `X`-complete vertex is
adjacent to some `a l` with `l ≠ k`. This is statement 2.8 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem short_paths_of_set_linked_onto_triangle [Finite V] (hG : IsBerge G)
    (hX : AnticonnectedSet G X) {a b : Fin 3 → V} {P : Fin 3 → List V}
    (h : SetLinkedOntoTriangle G X a P) (hP : ∀ i, IsPathFrom G (P i) (a i) (b i))
    (hb : ∀ i, ∀ x ∈ P i, (VertexComplete G x X ↔ x = b i)) :
    {i | pathLength (P i) = 0}.Nontrivial ∨
      ∃ k, pathLength (P k) = 0 ∧ (∀ l ≠ k, pathLength (P l) = 1) ∧
        ∀ v, VertexComplete G v X → ∃ l ≠ k, G.Adj v (a l) := by
  -- two of the three paths have lengths of the same parity
  obtain ⟨i, j, hij, hpar⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => Fin.ofNat 2 (pathLength (P i))) (by simp)
  exact short_paths_of_same_parity hG hX h hP hb hij (congrArg Fin.val hpar)

/-- Let `G` be Berge and `X` anticonnected. Let `P` be a path from `a₀` to `b₀` and `R` a path from
`a₂` to `b₂`, and let `a₁` be an `X`-complete vertex, such that `P`, `R` and `a₁` are disjoint and,
apart from edges at `b₀`, the only edges between them are those of the triangle `a₀a₁a₂`. If `a₀`
and `a₂` are not `X`-complete, but `P` has an `X`-complete vertex other than `b₀` and `R` has an
`X`-complete vertex, then every `X`-complete vertex is adjacent to `a₀` or `a₂`. -/
theorem adj_or_adj_of_vertexComplete_of_two_paths [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} (hX : AnticonnectedSet G X) {a₀ a₁ a₂ b₀ b₂ : V} {P R : List V}
    (hP : IsPathFrom G P a₀ b₀) (hR : IsPathFrom G R a₂ b₂) (hPR : ∀ x ∈ P, x ∉ R)
    (ha₁P : a₁ ∉ P) (h₁₀ : ∀ x ∈ P, x ≠ b₀ → (G.Adj a₁ x ↔ x = a₀)) (h₁₂ : SeesOnly G R a₂ a₁)
    (h₀₂ : ∀ x ∈ P, x ≠ b₀ → ∀ y ∈ R, (G.Adj x y ↔ x = a₀ ∧ y = a₂))
    (ha₀X : ¬ VertexComplete G a₀ X) (ha₁X : VertexComplete G a₁ X)
    (ha₂X : ¬ VertexComplete G a₂ X) (hPX : ∃ x ∈ P, x ≠ b₀ ∧ VertexComplete G x X)
    (hRX : ∃ y ∈ R, VertexComplete G y X) {v : V} (hv : VertexComplete G v X) :
    G.Adj v a₀ ∨ G.Adj v a₂ := by
  -- cut `P` and `R` at their first `X`-complete vertices
  obtain ⟨P', c₀, hPP, hb₀, hP', hu₁⟩ := hP.exists_prefix_to_first_of_ne hPX
  obtain ⟨R', c₂, hRR, hR', hu₃⟩ := hR.exists_prefix_to_first hRX
  have hc₀X : VertexComplete G c₀ X := (hu₁ c₀ hP'.ends_mem.2).mpr rfl
  have hc₂X : VertexComplete G c₂ X := (hu₃ c₂ hR'.ends_mem.2).mpr rfl
  have hm0 : pathLength P' ≠ 0 :=
    Nat.one_le_iff_ne_zero.mp (hP'.one_le_pathLength_of_ends_ne fun he => ha₀X (he ▸ hc₀X))
  have hk0 : pathLength R' ≠ 0 :=
    Nat.one_le_iff_ne_zero.mp (hR'.one_le_pathLength_of_ends_ne fun he => ha₂X (he ▸ hc₂X))
  have hsub : ∀ y ∈ P', y ∈ P ∧ y ≠ b₀ := fun y hy =>
    ⟨hPP.subset hy, ne_of_mem_of_not_mem hy hb₀⟩
  have haP := hsub a₀ hP'.ends_mem.1
  have haR := hR.ends_mem.1
  have hlink : SetLinkedOntoTriangle G X ![a₀, a₁, a₂] ![P', [a₁], R'] := by
    refine isTriangleLinkage_of_paths hP'.isPathList (isPathList_singleton G a₁) hR'.isPathList
      (fun y hy hy' => ha₁P (List.mem_singleton.mp hy' ▸ (hsub y hy).1))
      (fun y hy hy' => hPR y (hsub y hy).1 (hRR.subset hy'))
      (fun y hy hy' => h₁₂.notMem (List.mem_singleton.mp hy ▸ hRR.subset hy'))
      (Or.inl hP'.head?_eq) (Or.inl rfl) (Or.inl hR'.head?_eq)
      ((h₁₀ a₀ haP.1 haP.2).mpr rfl).symm ((h₀₂ a₀ haP.1 haP.2 a₂ haR).mpr ⟨rfl, rfl⟩)
      ((h₁₂.adj_iff a₂ haR).mpr rfl) (fun y hy z hz hyz => ?_)
      (fun y hy z hz => (h₀₂ y (hsub y hy).1 (hsub y hy).2 z (hRR.subset hz)).mp)
      (fun y hy z hz hyz => ?_)
      ⟨c₀, hP'.ends_mem.2, hc₀X⟩
      ⟨a₁, List.mem_singleton_self a₁, ha₁X⟩
      ⟨c₂, hR'.ends_mem.2, hc₂X⟩
    · obtain rfl := List.mem_singleton.mp hz
      exact ⟨(h₁₀ y (hsub y hy).1 (hsub y hy).2).mp hyz.symm, rfl⟩
    · obtain rfl := List.mem_singleton.mp hy
      exact ⟨rfl, (h₁₂.adj_iff z (hRR.subset hz)).mp hyz⟩
  -- the first and the last path have positive length, so the second path is the one of length zero
  rcases short_paths_of_set_linked_onto_triangle hG hX hlink (b := ![c₀, a₁, c₂])
      (fun i => by
        fin_cases i
        exacts [hP', ⟨isPathList_singleton G a₁, rfl, rfl⟩, hR'])
      (fun i => by
        fin_cases i
        exacts [hu₁, fun x hx => iff_of_true (List.mem_singleton.mp hx ▸ ha₁X)
          (List.mem_singleton.mp hx), hu₃]) with h | ⟨i, hi, -, h⟩
  · rcases fin3_cases_of_nontrivial h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    exacts [absurd h hm0, absurd h hm0, absurd h hk0]
  · obtain ⟨j, hj, hvj⟩ := h v hv
    fin_cases i
    · exact absurd hi hm0
    · fin_cases j
      exacts [Or.inl hvj, absurd rfl hj, Or.inr hvj]
    · exact absurd hi hk0

end PaperLib.PerfectGraph
