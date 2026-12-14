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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import Mathlib.Tactic.TypeStar

/-!
# Odd holes through an odd attachment path

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `f` be a path outside the hyperprism with an odd number of vertices. Every cycle made of `f` and
one rung then has odd length, so in a Berge graph it cannot be a hole. This file draws the
consequences used in the odd case: which ends of the rungs the ends of `f` must see.

## Main results

* `adj_first_iff_adj_last_of_odd_path`: the ends of `f` see matching ends of every rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-- Let `P` from `u₀` to `u₁` and `Q` from `w₀` to `w₁` be disjoint paths in a Berge graph, whose
only edges between them are `u₁w₀` and `u₀w₁`, with at least four vertices in all. Then they have an
even number of vertices in all, since they form a hole. -/
theorem even_length_add_of_glued_paths (hG : IsBerge G) {P Q : List V} {u₀ u₁ w₀ w₁ : V}
    (hP : IsPathFrom G P u₀ u₁) (hQ : IsPathFrom G Q w₀ w₁)
    (hdisj : ∀ x ∈ P, x ∉ Q)
    (hcross : ∀ x ∈ P, ∀ y ∈ Q, (G.Adj x y ↔ (x = u₁ ∧ y = w₀) ∨ (x = u₀ ∧ y = w₁)))
    (hlen : 4 ≤ P.length + Q.length) : Even (P.length + Q.length) := by
  have h := hG.even_of_isHoleList (glue_hole hP hQ hdisj hcross hlen)
  simpa only [holeLength, List.length_append] using h

/-- In a hyperprism of a Berge graph there is no edge from any `A`-set to any `B`-set. -/
theorem not_adj_A_B_of_isHyperprism (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {m m' : Fin 3} {a b : V} (ha : a ∈ A m) (hb : b ∈ B m') : ¬ G.Adj a b := by
  by_cases h : m = m'
  · subst h
    exact no_edge_A_B hG hH m ha hb
  · intro hadj
    rcases adj_cross_of_isHyperprism hH h (Or.inl (Or.inl ha)) (Or.inl (Or.inr hb)) hadj
        with hh | hh
    · exact Set.disjoint_left.mp (hH.2.1 m' m') hh.2 hb
    · exact Set.disjoint_left.mp (hH.2.1 m m) ha hh.1

/-- Let `f` be an odd path from `f₁` to `fₙ` outside the hyperprism, joined to `x_A ∈ Aᵢ` and `x_B ∈
Bⱼ` with `i ≠ j` as above, and seeing no `C`-set. If `R` is an `i`-rung from `x_A` to `b₀`, then
some vertex of `f` is adjacent to `b₀`. -/
theorem exists_adj_B_end_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f R : List V} {f₁ fn xA xB b₀ : V}
    (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    {i j : Fin 3} (hij : i ≠ j) (hxAA : xA ∈ A i) (hxBB : xB ∈ B j)
    (hR : IsRungFrom G A B C i R xA b₀)
    (hxAf₁ : G.Adj xA f₁) (hfnxB : G.Adj fn xB)
    (hleft : ∀ z ∈ f, G.Adj xA z → z = f₁)
    (hright : ∀ z ∈ f, G.Adj xB z → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c) :
    ∃ z ∈ f, G.Adj z b₀ := by
  have ⟨_, hb₀B, hRpath, _⟩ := hR
  by_contra hcon
  push Not at hcon
  have hxBnf : xB ∉ f := fun h =>
    hfout xB h (mem_hyperVerts_iff.mpr ⟨j, Or.inl (Or.inr hxBB)⟩)
  have hP : IsPathFrom G (f ++ [xB]) f₁ xB :=
    isPathFrom_concat hf hfnxB.symm hxBnf (fun x hx hxn hadj => hxn (hright x hx hadj))
  have hQ : IsPathFrom G R.reverse b₀ xA := isPathFrom_reverse hRpath
  have hdisj : ∀ x ∈ f ++ [xB], x ∉ R.reverse := by
    intro x hx hxR
    rw [List.mem_reverse] at hxR
    rcases List.mem_append.mp hx with hxf | hxb
    · exact hfout x hxf (rung_subset_hyperVerts hR x hxR)
    · rw [List.mem_singleton.mp hxb] at hxR
      exact notMem_strip_of_isHyperprism hH (Ne.symm hij) (Or.inl (Or.inr hxBB))
        (rung_mem_S hR xB hxR)
  have hcross : ∀ x ∈ f ++ [xB], ∀ y ∈ R.reverse,
      (G.Adj x y ↔ (x = xB ∧ y = b₀) ∨ (x = f₁ ∧ y = xA)) := by
    intro x hx y hy
    rw [List.mem_reverse] at hy
    have hyS := rung_mem_S hR y hy
    rcases List.mem_append.mp hx with hxf | hxb
    · have hxnB : x ≠ xB := fun h => hxBnf (h ▸ hxf)
      constructor
      · intro hadj
        rcases hyS with (hyA | hyB) | hyC
        · have hya : y = xA := rung_eq_A hH hR hy hyA
          exact Or.inr ⟨hleft x hxf (hya ▸ hadj.symm), hya⟩
        · have hyb : y = b₀ := rung_eq_B hH hR hy hyB
          exact absurd (hyb ▸ hadj) (hcon x hxf)
        · exact absurd hadj (hCnone x hxf i y hyC)
      · rintro (⟨h, -⟩ | ⟨rfl, rfl⟩)
        · exact absurd h hxnB
        · exact hxAf₁.symm
    · rw [List.mem_singleton.mp hxb]
      constructor
      · intro hadj
        rcases adj_cross_of_isHyperprism hH (Ne.symm hij) (Or.inl (Or.inr hxBB)) hyS hadj
            with hh | hh
        · exact absurd hxBB (Set.disjoint_left.mp (hH.2.1 j j) hh.1)
        · exact Or.inl ⟨rfl, rung_eq_B hH hR hy hh.2⟩
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact complete_B hH (Ne.symm hij) hxBB hb₀B
        · exact absurd h.symm (fun hh => hxBnf (hh ▸ mem_of_head?_eq_some hf.2.1))
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  have hRev := rung_even hG hH hR
  have hR2 : 2 ≤ R.length := rung_two_le_length hH hR
  have hflen : 0 < f.length := path_length_pos hf.1
  have := even_length_add_of_glued_paths hG hP hQ hdisj hcross (by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega)
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
  rw [Nat.even_iff] at this hRev
  rw [Nat.odd_iff] at hodd
  omega

/-- In the same setting, if `R` is a `j`-rung from `a₁` to `x_B`, then some vertex of `f` is
adjacent to `a₁`. -/
theorem exists_adj_A_end_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f R : List V} {f₁ fn xA xB a₁ : V}
    (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    {i j : Fin 3} (hij : i ≠ j) (hxAA : xA ∈ A i) (hxBB : xB ∈ B j)
    (hR : IsRungFrom G A B C j R a₁ xB)
    (hxAf₁ : G.Adj xA f₁) (hfnxB : G.Adj fn xB)
    (hleft : ∀ z ∈ f, G.Adj xA z → z = f₁)
    (hright : ∀ z ∈ f, G.Adj xB z → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c) :
    ∃ z ∈ f, G.Adj z a₁ := by
  have ⟨ha₁A, _, hRpath, _⟩ := hR
  by_contra hcon
  push Not at hcon
  have hxAnf : xA ∉ f := fun h =>
    hfout xA h (mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl hxAA)⟩)
  have hfrev : IsPathFrom G f.reverse fn f₁ := isPathFrom_reverse hf
  have hP : IsPathFrom G (f.reverse ++ [xA]) fn xA := by
    refine isPathFrom_concat hfrev hxAf₁ (fun h => hxAnf (List.mem_reverse.mp h)) ?_
    intro x hx hxn hadj
    rw [List.mem_reverse] at hx
    exact hxn (hleft x hx hadj)
  have hdisj : ∀ x ∈ f.reverse ++ [xA], x ∉ R := by
    intro x hx hxR
    rcases List.mem_append.mp hx with hxf | hxa
    · rw [List.mem_reverse] at hxf
      exact hfout x hxf (rung_subset_hyperVerts hR x hxR)
    · rw [List.mem_singleton.mp hxa] at hxR
      exact notMem_strip_of_isHyperprism hH hij (Or.inl (Or.inl hxAA)) (rung_mem_S hR xA hxR)
  have hcross : ∀ x ∈ f.reverse ++ [xA], ∀ y ∈ R,
      (G.Adj x y ↔ (x = xA ∧ y = a₁) ∨ (x = fn ∧ y = xB)) := by
    intro x hx y hy
    have hyS := rung_mem_S hR y hy
    rcases List.mem_append.mp hx with hxf | hxa
    · rw [List.mem_reverse] at hxf
      have hxnA : x ≠ xA := fun h => hxAnf (h ▸ hxf)
      constructor
      · intro hadj
        rcases hyS with (hyA | hyB) | hyC
        · have hya : y = a₁ := rung_eq_A hH hR hy hyA
          exact absurd (hya ▸ hadj) (hcon x hxf)
        · have hyb : y = xB := rung_eq_B hH hR hy hyB
          exact Or.inr ⟨hright x hxf (hyb ▸ hadj.symm), hyb⟩
        · exact absurd hadj (hCnone x hxf j y hyC)
      · rintro (⟨h, -⟩ | ⟨rfl, rfl⟩)
        · exact absurd h hxnA
        · exact hfnxB
    · rw [List.mem_singleton.mp hxa]
      constructor
      · intro hadj
        rcases adj_cross_of_isHyperprism hH hij (Or.inl (Or.inl hxAA)) hyS hadj with hh | hh
        · exact Or.inl ⟨rfl, rung_eq_A hH hR hy hh.2⟩
        · exact absurd hh.1 (Set.disjoint_left.mp (hH.2.1 i i) hxAA)
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact complete_A hH hij hxAA ha₁A
        · exact absurd h.symm (fun hh => hxAnf (hh ▸ mem_of_getLast?_eq_some hf.2.2))
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  have hRev := rung_even hG hH hR
  have hR2 : 2 ≤ R.length := rung_two_le_length hH hR
  have hflen : 0 < f.length := path_length_pos hf.1
  have := even_length_add_of_glued_paths hG hP hRpath hdisj hcross (by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega)
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
  rw [Nat.even_iff] at this hRev
  rw [Nat.odd_iff] at hodd
  omega

/-- Let `f` be an odd path from `f₁` to `fₙ` with at least two vertices outside a hyperprism of a
Berge graph. It cannot happen that `f₁` is the only vertex of `f` seeing some `b₀ ∈ Bᵢ` and `fₙ` is
the only vertex seeing some `x_B ∈ Bⱼ` with `i ≠ j`, since this closes an odd hole. -/
theorem false_of_odd_path_seeing_two_B (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn b₀ xB : V}
    (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length) (h2 : 2 ≤ f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    {i j : Fin 3} (hij : i ≠ j) (hb₀ : b₀ ∈ B i) (hxBB : xB ∈ B j)
    (hf₁b₀ : G.Adj f₁ b₀) (hfnxB : G.Adj fn xB)
    (hb₀only : ∀ z ∈ f, G.Adj z b₀ → z = f₁)
    (hxBonly : ∀ z ∈ f, G.Adj z xB → z = fn) : False := by
  have ⟨_, _, _, _, _, hBB, _, _, _, _⟩ := hH
  have hbne : xB ≠ b₀ := fun h => Set.disjoint_left.mp (hBB j i hij.symm) (h ▸ hxBB) hb₀
  have hQ : IsPathFrom G [xB, b₀] xB b₀ :=
    ⟨isPathList_pair (complete_B hH hij.symm hxBB hb₀), rfl, rfl⟩
  have hxBnf : xB ∉ f := fun h =>
    hfout xB h (mem_hyperVerts_iff.mpr ⟨j, Or.inl (Or.inr hxBB)⟩)
  have hb₀nf : b₀ ∉ f := fun h =>
    hfout b₀ h (mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inr hb₀)⟩)
  have hdisj : ∀ x ∈ f, x ∉ [xB, b₀] := by
    intro x hx hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hxBnf hx
    · exact hb₀nf hx
  have hcross : ∀ x ∈ f, ∀ y ∈ [xB, b₀],
      (G.Adj x y ↔ (x = fn ∧ y = xB) ∨ (x = f₁ ∧ y = b₀)) := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · constructor
      · intro hadj
        exact Or.inl ⟨hxBonly x hx hadj, rfl⟩
      · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
        · exact hfnxB
        · exact absurd h hbne
    · constructor
      · intro hadj
        exact Or.inr ⟨hb₀only x hx hadj, rfl⟩
      · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
        · exact absurd h.symm hbne
        · exact hf₁b₀
  have := even_length_add_of_glued_paths hG hf hQ hdisj hcross (by
    simp only [List.length_cons, List.length_nil]
    omega)
  simp only [List.length_cons, List.length_nil] at this
  rw [Nat.even_iff] at this
  rw [Nat.odd_iff] at hodd
  omega

/-- Forward implication of `adj_first_iff_adj_last_of_odd_path`: if `f₁` sees `a`, then `fₙ`
sees `b`. -/
private theorem adj_last_of_adj_first_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁)
    (hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {m : Fin 3} {R : List V} {a b : V} (hR : IsRungFrom G A B C m R a b)
    {t : Fin 3} (htm : t ≠ m) {b' : V} (hb' : b' ∈ B t)
    (hfnb' : G.Adj fn b') (hfa : G.Adj f₁ a) : G.Adj fn b := by
  have ⟨_, hbB, hRpath, _⟩ := hR
  have hf₁f : f₁ ∈ f := mem_of_head?_eq_some hf.2.1
  have hb'nf : b' ∉ f := fun h =>
    hfout b' h (mem_hyperVerts_iff.mpr ⟨t, Or.inl (Or.inr hb')⟩)
  by_contra hnb
  have hP : IsPathFrom G (f ++ [b']) f₁ b' :=
    isPathFrom_concat hf hfnb'.symm hb'nf
      (fun x hx hxn hadj => hxn (hBuniq t x hx b' hb' hadj.symm))
  have hdisj : ∀ x ∈ f ++ [b'], x ∉ R.reverse := by
    intro x hx hxR
    rw [List.mem_reverse] at hxR
    rcases List.mem_append.mp hx with hxf | hxb
    · exact hfout x hxf (rung_subset_hyperVerts hR x hxR)
    · rw [List.mem_singleton.mp hxb] at hxR
      exact notMem_strip_of_isHyperprism hH htm (Or.inl (Or.inr hb')) (rung_mem_S hR b' hxR)
  have hcross : ∀ x ∈ f ++ [b'], ∀ y ∈ R.reverse,
      (G.Adj x y ↔ (x = b' ∧ y = b) ∨ (x = f₁ ∧ y = a)) := by
    intro x hx y hy
    rw [List.mem_reverse] at hy
    have hyS := rung_mem_S hR y hy
    rcases List.mem_append.mp hx with hxf | hxb
    · have hxnb' : x ≠ b' := fun h => hb'nf (h ▸ hxf)
      constructor
      · intro hadj
        rcases hyS with (hyA | hyB) | hyC
        · exact Or.inr ⟨hAuniq m x hxf y hyA hadj, rung_eq_A hH hR hy hyA⟩
        · have hyb : y = b := rung_eq_B hH hR hy hyB
          have hxfn : x = fn := hBuniq m x hxf y hyB hadj
          exact absurd (hxfn ▸ hyb ▸ hadj) hnb
        · exact absurd hadj (hCnone x hxf m y hyC)
      · rintro (⟨h, -⟩ | ⟨rfl, rfl⟩)
        · exact absurd h hxnb'
        · exact hfa
    · rw [List.mem_singleton.mp hxb]
      constructor
      · intro hadj
        rcases adj_cross_of_isHyperprism hH htm (Or.inl (Or.inr hb')) hyS hadj with hh | hh
        · exact absurd hb' (Set.disjoint_left.mp (hH.2.1 t t) hh.1)
        · exact Or.inl ⟨rfl, rung_eq_B hH hR hy hh.2⟩
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact complete_B hH htm hb' hbB
        · exact absurd (h ▸ hf₁f) hb'nf
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  have hRev := rung_even hG hH hR
  have hR2 : 2 ≤ R.length := rung_two_le_length hH hR
  have hflen : 0 < f.length := path_length_pos hf.1
  have := even_length_add_of_glued_paths hG hP (isPathFrom_reverse hRpath) hdisj hcross (by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega)
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
  rw [Nat.even_iff] at this hRev
  rw [Nat.odd_iff] at hodd
  omega

/-- Backward implication of `adj_first_iff_adj_last_of_odd_path`: if `fₙ` sees `b`, then `f₁`
sees `a`. -/
private theorem adj_first_of_adj_last_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁)
    (hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {m : Fin 3} {R : List V} {a b : V} (hR : IsRungFrom G A B C m R a b)
    {t : Fin 3} (htm : t ≠ m) {a' : V} (ha' : a' ∈ A t)
    (hf₁a' : G.Adj f₁ a') (hfb : G.Adj fn b) : G.Adj f₁ a := by
  have ⟨haA, _, hRpath, _⟩ := hR
  have hfnf : fn ∈ f := mem_of_getLast?_eq_some hf.2.2
  have ha'nf : a' ∉ f := fun h =>
    hfout a' h (mem_hyperVerts_iff.mpr ⟨t, Or.inl (Or.inl ha')⟩)
  by_contra hna
  have hfrev : IsPathFrom G f.reverse fn f₁ := isPathFrom_reverse hf
  have hP : IsPathFrom G (f.reverse ++ [a']) fn a' := by
    refine isPathFrom_concat hfrev hf₁a'.symm (fun h => ha'nf (List.mem_reverse.mp h)) ?_
    intro x hx hxn hadj
    rw [List.mem_reverse] at hx
    exact hxn (hAuniq t x hx a' ha' hadj.symm)
  have hdisj : ∀ x ∈ f.reverse ++ [a'], x ∉ R := by
    intro x hx hxR
    rcases List.mem_append.mp hx with hxf | hxa
    · rw [List.mem_reverse] at hxf
      exact hfout x hxf (rung_subset_hyperVerts hR x hxR)
    · rw [List.mem_singleton.mp hxa] at hxR
      exact notMem_strip_of_isHyperprism hH htm (Or.inl (Or.inl ha')) (rung_mem_S hR a' hxR)
  have hcross : ∀ x ∈ f.reverse ++ [a'], ∀ y ∈ R,
      (G.Adj x y ↔ (x = a' ∧ y = a) ∨ (x = fn ∧ y = b)) := by
    intro x hx y hy
    have hyS := rung_mem_S hR y hy
    rcases List.mem_append.mp hx with hxf | hxa
    · rw [List.mem_reverse] at hxf
      have hxna' : x ≠ a' := fun h => ha'nf (h ▸ hxf)
      constructor
      · intro hadj
        rcases hyS with (hyA | hyB) | hyC
        · have hya : y = a := rung_eq_A hH hR hy hyA
          have hxf₁ : x = f₁ := hAuniq m x hxf y hyA hadj
          exact absurd (hxf₁ ▸ hya ▸ hadj) hna
        · exact Or.inr ⟨hBuniq m x hxf y hyB hadj, rung_eq_B hH hR hy hyB⟩
        · exact absurd hadj (hCnone x hxf m y hyC)
      · rintro (⟨h, -⟩ | ⟨rfl, rfl⟩)
        · exact absurd h hxna'
        · exact hfb
    · rw [List.mem_singleton.mp hxa]
      constructor
      · intro hadj
        rcases adj_cross_of_isHyperprism hH htm (Or.inl (Or.inl ha')) hyS hadj with hh | hh
        · exact Or.inl ⟨rfl, rung_eq_A hH hR hy hh.2⟩
        · exact absurd ha' (Set.disjoint_left.mp (hH.2.1 t t) · hh.1)
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact complete_A hH htm ha' haA
        · exact absurd (h ▸ hfnf) ha'nf
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  have hRev := rung_even hG hH hR
  have hR2 : 2 ≤ R.length := rung_two_le_length hH hR
  have hflen : 0 < f.length := path_length_pos hf.1
  have := even_length_add_of_glued_paths hG hP hRpath hdisj hcross (by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega)
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at this
  rw [Nat.even_iff] at this hRev
  rw [Nat.odd_iff] at hodd
  omega

/-- Let `f` be an odd path from `f₁` to `fₙ` outside a hyperprism of a Berge graph, where only `f₁`
sees the `A`-sets, only `fₙ` sees the `B`-sets, and `f` sees no `C`-set. Suppose `f₁` and `fₙ` see
the two ends of a rung of some strip. Then for every rung from `a` to `b` in another strip, `f₁`
sees `a` exactly when `fₙ` sees `b`. -/
theorem adj_first_iff_adj_last_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁)
    (hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    {m : Fin 3} {R : List V} {a b : V} (hR : IsRungFrom G A B C m R a b)
    {t : Fin 3} (htm : t ≠ m) {a' b' : V} (ha' : a' ∈ A t) (hb' : b' ∈ B t)
    (hf₁a' : G.Adj f₁ a') (hfnb' : G.Adj fn b') :
    (G.Adj f₁ a ↔ G.Adj fn b) :=
  ⟨adj_last_of_adj_first_of_odd_path hG hH hf hodd hfout hAuniq hBuniq hCnone hR htm hb' hfnb',
   adj_first_of_adj_last_of_odd_path hG hH hf hodd hfout hAuniq hBuniq hCnone hR htm ha' hf₁a'⟩

end PaperLib.PerfectGraph
