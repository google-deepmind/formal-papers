/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar

/-!
# An even attachment path and the third strip

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set outside the hyperprism whose attachments are not local, and let
`x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j` be attachments of `F`. Suppose `F` is the vertex set of a
path `f` such that `x_A`, `f` and `x_B` form a path in which `x_A` sees only the first vertex of `f`
and `x_B` sees only the last. This file treats the case where `f` has an even number of vertices,
and looks at a rung of the third strip. It shows that exactly one of its ends is seen by the
matching end of `f`, since otherwise a hole of the wrong parity appears.

## Main results

* `adj_first_xor_adj_last_of_even_path`: exactly one end is seen

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A path outside the hyperprism is vertex-disjoint from every rung. -/
private theorem outside_rung
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    {f R : List V} {a b : V} {k : Fin 3}
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hR : IsRungFrom G A B C k R a b) : ∀ z ∈ f, z ∉ R := by
  intro z hzf hzR
  exact hfout z hzf (rung_subset_hyperVerts hR z hzR)

/-- In an even attachment path with ends in `A 0` and `B 1`, at least one end sees the matching end
of any `2`-rung. -/
private theorem adj_first_or_adj_last_zero_one_two
    {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (hG : IsBerge G)
    (hH : IsHyperprism G A B C)
    (f : List V) (f₁ fn xA xB : V)
    (hf : IsPathFrom G f f₁ fn)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hEven : Even f.length)
    (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAonly : ∀ z ∈ f, ∀ a ∈ A 2, G.Adj z a → z = f₁)
    (hBonly : ∀ z ∈ f, ∀ b ∈ B 2, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {R : List V} {a b : V} (hR : IsRungFrom G A B C 2 R a b) :
    G.Adj f₁ a ∨ G.Adj fn b := by
  have ⟨haA, hbB, hRpath, _⟩ := hR
  have hRrev : IsPathFrom G R.reverse b a := isPathFrom_reverse hRpath
  have hdisjFull : ∀ z ∈ xA :: (f ++ [xB]), z ∉ R.reverse := by
    intro z hz hzR
    rw [List.mem_reverse] at hzR
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hzf | rfl
    · exact notMem_strip_of_isHyperprism hH (by decide : (0 : Fin 3) ≠ 2)
        (Or.inl (Or.inl hxAA)) (rung_mem_S hR z hzR)
    · exact outside_rung hfout hR z hzf hzR
    · exact notMem_strip_of_isHyperprism hH (by decide : (1 : Fin 3) ≠ 2)
        (Or.inl (Or.inr hxBB)) (rung_mem_S hR z hzR)
  have hxABne : xA ≠ xB := by
    intro h
    exact Set.disjoint_left.mp (hH.2.1 0 1) hxAA (h.symm ▸ hxBB)
  have hxA_cross : ∀ y ∈ R, G.Adj xA y ↔ y = a := by
    intro y hy
    constructor
    · intro hadj
      rcases adj_cross_of_isHyperprism hH (by decide : (0 : Fin 3) ≠ 2) (Or.inl (Or.inl hxAA))
          (rung_mem_S hR y hy) hadj with h | h
      · exact rung_eq_A hH hR hy h.2
      · exact absurd h.1 (Set.disjoint_left.mp (hH.2.1 0 0) hxAA)
    · rintro rfl
      exact complete_A hH (by decide : (0 : Fin 3) ≠ 2) hxAA haA
  have hxB_cross : ∀ y ∈ R, G.Adj xB y ↔ y = b := by
    intro y hy
    constructor
    · intro hadj
      rcases adj_cross_of_isHyperprism hH (by decide : (1 : Fin 3) ≠ 2) (Or.inl (Or.inr hxBB))
          (rung_mem_S hR y hy) hadj with h | h
      · exact (Set.disjoint_left.mp (hH.2.1 1 1) h.1 hxBB).elim
      · exact rung_eq_B hH hR hy h.2
    · rintro rfl
      exact complete_B hH (by decide : (1 : Fin 3) ≠ 2) hxBB hbB
  by_contra hneither
  simp only [not_or] at hneither
  have f_cross : ∀ z ∈ f, ∀ y ∈ R, ¬ G.Adj z y := by
    intro z hzf y hy hadj
    rcases rung_mem_S hR y hy with (hyA | hyB) | hyC
    · exact hneither.1 (hAonly z hzf y hyA hadj ▸ rung_eq_A hH hR hy hyA ▸ hadj)
    · exact hneither.2 (hBonly z hzf y hyB hadj ▸ rung_eq_B hH hR hy hyB ▸ hadj)
    · exact hCnone z hzf 2 y hyC hadj
  have hcrossFull : ∀ z ∈ xA :: (f ++ [xB]), ∀ y ∈ R.reverse,
      G.Adj z y ↔ (z = xB ∧ y = b) ∨ (z = xA ∧ y = a) := by
    intro z hz y hy
    rw [List.mem_reverse] at hy
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hzf | rfl
    · rw [hxA_cross y hy]
      exact ⟨fun hya => Or.inr ⟨rfl, hya⟩, fun hor => hor.elim (fun h => (hxABne h.1).elim) (·.2)⟩
    · refine iff_of_false (f_cross z hzf y hy) ?_
      rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact hfout z hzf (mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inr hxBB)⟩)
      · exact hfout z hzf (mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inl hxAA)⟩)
    · rw [hxB_cross y hy]
      exact ⟨fun hyb => Or.inl ⟨rfl, hyb⟩,
        fun hor => hor.elim (·.2) (fun h => (hxABne h.1.symm).elim)⟩
  have hhole := glue_hole hfull hRrev hdisjFull hcrossFull (by
    have hfpos := path_length_pos hf.1
    have hRlen := rung_two_le_length hH hR
    simp only [List.length_cons, List.length_append, List.length_nil, List.length_reverse]
    omega)
  have hevenHole := hG.even_of_isHoleList hhole
  have hRevLen : R.reverse.length = pathLength R + 1 := by
    rw [List.length_reverse]
    exact length_eq_pathLength_add_one hRpath.1
  rw [holeLength, List.length_append, hRevLen, Nat.even_iff] at hevenHole
  rw [Nat.even_iff] at hEven
  have hReven := rung_even hG hH hR
  rw [Nat.even_iff] at hReven
  simp only [List.length_cons, List.length_append, List.length_nil] at hevenHole
  omega

/-- In an even attachment path with ends in `A 0` and `B 1`, the two ends cannot both see the
matching ends of a `2`-rung. -/
private theorem not_adj_first_and_adj_last_zero_one_two
    {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (hG : IsBerge G)
    (hH : IsHyperprism G A B C)
    (f : List V) (f₁ fn : V)
    (hf : IsPathFrom G f f₁ fn)
    (hEven : Even f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAonly : ∀ z ∈ f, ∀ a ∈ A 2, G.Adj z a → z = f₁)
    (hBonly : ∀ z ∈ f, ∀ b ∈ B 2, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {R : List V} {a b : V} (hR : IsRungFrom G A B C 2 R a b) :
    ¬ (G.Adj f₁ a ∧ G.Adj fn b) := by
  rintro ⟨hfa, hfb⟩
  have ⟨_, _, hRpath, _⟩ := hR
  have hRrev : IsPathFrom G R.reverse b a := isPathFrom_reverse hRpath
  have hdisjf : ∀ z ∈ f, z ∉ R.reverse := by
    intro z hz hzR
    rw [List.mem_reverse] at hzR
    exact outside_rung hfout hR z hz hzR
  have hflen2 : 2 ≤ f.length := by
    have hpos := path_length_pos hf.1
    rw [Nat.even_iff] at hEven
    omega
  have hcrossShort : ∀ z ∈ f, ∀ y ∈ R.reverse,
      G.Adj z y ↔ (z = fn ∧ y = b) ∨ (z = f₁ ∧ y = a) := by
    intro z hzf y hy
    rw [List.mem_reverse] at hy
    constructor
    · intro hadj
      rcases rung_mem_S hR y hy with (hyA | hyB) | hyC
      · exact Or.inr ⟨hAonly z hzf y hyA hadj, rung_eq_A hH hR hy hyA⟩
      · exact Or.inl ⟨hBonly z hzf y hyB hadj, rung_eq_B hH hR hy hyB⟩
      · exact absurd hadj (hCnone z hzf 2 y hyC)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hfb
      · exact hfa
  have hhole := glue_hole hf hRrev hdisjf hcrossShort (by
    have hRlen := rung_two_le_length hH hR
    rw [List.length_reverse]
    omega)
  have hevenHole := hG.even_of_isHoleList hhole
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  rw [holeLength, List.length_append, List.length_reverse, hRlen, Nat.even_iff] at hevenHole
  rw [Nat.even_iff] at hEven
  have hReven := rung_even hG hH hR
  rw [Nat.even_iff] at hReven
  omega

/-- For an even attachment path with ends in `A 0` and `B 1` and a `2`-rung from `a` to `b`,
exactly one of `f₁ a` and `fₙ b` is an edge. -/
private theorem third_rung_xor
    {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (hG : IsBerge G)
    (hH : IsHyperprism G A B C)
    (f : List V) (f₁ fn xA xB : V)
    (hf : IsPathFrom G f f₁ fn)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hEven : Even f.length)
    (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAonly : ∀ z ∈ f, ∀ a ∈ A 2, G.Adj z a → z = f₁)
    (hBonly : ∀ z ∈ f, ∀ b ∈ B 2, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {R : List V} {a b : V} (hR : IsRungFrom G A B C 2 R a b) :
    (G.Adj f₁ a ∨ G.Adj fn b) ∧ ¬ (G.Adj f₁ a ∧ G.Adj fn b) :=
  ⟨adj_first_or_adj_last_zero_one_two G A B C hG hH f f₁ fn xA xB hf hfull hEven hxAA hxBB
      hfout hAonly hBonly hCnone hR,
    not_adj_first_and_adj_last_zero_one_two G A B C hG hH f f₁ fn hf hEven hfout hAonly hBonly
      hCnone hR⟩

/-- Let `f` be a path from `f₁` to `fₙ` with an even number of vertices outside a hyperprism of a
Berge graph, joined as above to `x_A ∈ Aᵢ` and `x_B ∈ Bⱼ`. Let `k` be the third index, and suppose
only `f₁` sees `Aₖ`, only `fₙ` sees `Bₖ`, and `f` sees no `C`-set. Then for every `k`-rung from `a`
to `b`, exactly one of `f₁ a` and `fₙ b` is an edge. -/
theorem adj_first_xor_adj_last_of_even_path
    {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (hG : IsBerge G)
    (hH : IsHyperprism G A B C)
    (f : List V) (f₁ fn xA xB : V)
    (hf : IsPathFrom G f f₁ fn)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hEven : Even f.length)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hxAA : xA ∈ A i) (hxBB : xB ∈ B j)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAonly : ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁)
    (hBonly : ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {R : List V} {a b : V} (hR : IsRungFrom G A B C k R a b) :
    (G.Adj f₁ a ∨ G.Adj fn b) ∧ ¬ (G.Adj f₁ a ∧ G.Adj fn b) := by
  have perm_of_three : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by decide
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm_of_three i j k hij hik hjk
  have hH' := isHyperprism_perm hG hH σ
  have hfout' : ∀ z ∈ f,
      z ∉ hyperVerts (fun m => A (σ m)) (fun m => B (σ m)) (fun m => C (σ m)) := by
    intro z hz hmem
    exact hfout z hz (by rwa [hyperVerts_perm] at hmem)
  have hR' : IsRungFrom G (fun m => A (σ m)) (fun m => B (σ m))
      (fun m => C (σ m)) 2 R a b := by
    simpa only [IsRungFrom, hσ2] using hR
  exact third_rung_xor G (fun m => A (σ m)) (fun m => B (σ m)) (fun m => C (σ m))
    hG hH' f f₁ fn xA xB hf hfull hEven (by simpa only [hσ0] using hxAA)
    (by simpa only [hσ1] using hxBB) hfout'
    (by simpa only [hσ2] using hAonly) (by simpa only [hσ2] using hBonly)
    (fun z hz m c hc => hCnone z hz (σ m) c hc) hR'

end PaperLib.PerfectGraph
