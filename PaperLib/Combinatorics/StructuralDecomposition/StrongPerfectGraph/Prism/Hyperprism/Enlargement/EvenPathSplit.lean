/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.RungSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# The halves of the strips for an even attachment path

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `f` be an even path outside the hyperprism from `f₁` to `fₙ`. Let `P i` be the neighbours of
`f₁` in `Aᵢ` and let `B i \ Q i` be the neighbours of `fₙ` in `Bᵢ`. This file shows that `P i` is
complete to `A i \ P i`, and similarly for `Q i`. A nonadjacent pair would close an odd hole through
`f` and a rung.

## Main results

* `complete_P_of_even_path`: the `A`-halves are complete to each other
* `complete_Q_of_even_path`: the `B`-halves are complete to each other

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The cross edges between `aa :: a' :: f` and the reversed rung `R.reverse` are precisely
`(fn, b'')` and `(aa, a'')`. -/
private theorem cross_edges_of_even_path_split
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    {i j : Fin 3} (hji : j ≠ i)
    {f : List V} {f₁ fn a' a'' aa b'' : V} {R : List V}
    (hf : IsPathFrom G f f₁ fn)
    (hR : IsRungFrom G A B C i R a'' b'')
    (ha' : a' ∈ P i) (ha'' : a'' ∈ A i \ P i) (hb'' : b'' ∉ Q i)
    (haa : aa ∈ A j \ P j) (hnadj : ¬ G.Adj a' a'')
    (hfnb'' : G.Adj fn b'')
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (k : Fin 3) (z : V), z ∈ f → ∀ a ∈ A k, G.Adj z a → z = f₁ ∧ a ∈ P k)
    (hBedges : ∀ (k : Fin 3) (z : V), z ∈ f → ∀ b ∈ B k, G.Adj z b → z = fn ∧ b ∉ Q k)
    (hCnone : ∀ z ∈ f, ∀ (k : Fin 3) (c : V), c ∈ C k → ¬ G.Adj z c) :
    ∀ x ∈ aa :: (a' :: f), ∀ y ∈ R.reverse,
      G.Adj x y ↔ (x = fn ∧ y = b'') ∨ (x = aa ∧ y = a'') := by
  have ⟨_, hAB, hAC, hBC, _, _, _, _, _, _⟩ := hH
  have ⟨_, hb''B, hRpath, _⟩ := hR
  have ha'A : a' ∈ A i := hs.P_subset_A i ha'
  have hfnmem : fn ∈ f := mem_of_getLast?_eq_some hf.2.2
  have ha'nf : a' ∉ f := fun h =>
    hfout a' h (mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl ha'A)⟩)
  have haanf : aa ∉ f := fun h =>
    hfout aa h (mem_hyperVerts_iff.mpr ⟨j, Or.inl (Or.inl haa.1)⟩)
  have haaNotS : aa ∉ A i ∪ B i ∪ C i :=
    notMem_strip_of_isHyperprism hH hji (Or.inl (Or.inl haa.1))
  have haa_ne_a' : aa ≠ a' := fun h => haaNotS (h ▸ Or.inl (Or.inl ha'A))
  intro x hx y hy
  rw [List.mem_reverse] at hy
  have hyS := rung_mem_S hR y hy
  rcases List.mem_cons.mp hx with rfl | hx
  · constructor
    · intro hadj
      rcases adj_cross_of_isHyperprism hH hji (Or.inl (Or.inl haa.1)) hyS hadj with h | h
      · exact Or.inr ⟨rfl, rung_eq_A hH hR hy h.2⟩
      · exact absurd h.1 (Set.disjoint_left.mp (hAB j j) haa.1)
    · rintro (⟨hxfn, -⟩ | ⟨-, rfl⟩)
      · exact absurd (hxfn ▸ hfnmem) haanf
      · exact complete_A hH hji haa.1 ha''.1
  rcases List.mem_cons.mp hx with rfl | hx
  · have hnadj' : ¬ G.Adj x y := by
      rcases hyS with (hyA | hyB) | hyC
      · rw [rung_eq_A hH hR hy hyA]
        exact hnadj
      · refine no_edge_prime_dprime hH hs i (Or.inl ha') (Or.inr ⟨hyB, ?_⟩)
        rw [rung_eq_B hH hR hy hyB]
        exact hb''
      · have hyint : y ∈ interior R := by
          rw [mem_interior_iff_of_pathFrom hRpath]
          refine ⟨hy, ?_, ?_⟩
          · intro h
            exact Set.disjoint_left.mp (hAC i i) ha''.1 (h ▸ hyC)
          · intro h
            exact Set.disjoint_left.mp (hBC i i) hb''B (h ▸ hyC)
        exact no_edge_prime_dprime hH hs i (Or.inl ha')
          (Or.inl ⟨R, a'', b'', hR, ha''.2, hb'', hyint⟩)
    refine iff_of_false hnadj' ?_
    rintro (⟨hxfn, -⟩ | ⟨hxaa, -⟩)
    · exact ha'nf (hxfn ▸ hfnmem)
    · exact haa_ne_a' hxaa.symm
  · have hxnotaa : x ≠ aa := fun h => haanf (h ▸ hx)
    constructor
    · intro hadj
      rcases hyS with (hyA | hyB) | hyC
      · have h2 := (hAedges i x hx y hyA hadj).2
        rw [rung_eq_A hH hR hy hyA] at h2
        exact absurd h2 ha''.2
      · exact Or.inl ⟨(hBedges i x hx y hyB hadj).1, rung_eq_B hH hR hy hyB⟩
      · exact absurd hadj (hCnone x hx i y hyC)
    · rintro (⟨rfl, rfl⟩ | ⟨hx1, -⟩)
      · exact hfnb''
      · exact absurd hx1 hxnotaa

/-- Let `f` be a path from `f₁` to `fₙ` with an even number of vertices outside a hyperprism of a
Berge graph, split by `P` and `Q`. Suppose `f₁` sees exactly `P i` in each `Aᵢ`, `fₙ` sees exactly
`B i \ Q i` in each `Bᵢ`, `f` has no other neighbours in the hyperprism, and for each `i` some other
`A j \ P j` is nonempty. Then `P i` is complete to `A i \ P i` for every `i`. -/
theorem complete_P_of_even_path
    {V : Type*} (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hDoubleSupport : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (A j \ P j).Nonempty)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn)
    (heven : Even f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ a ∈ A i,
      G.Adj z a → z = f₁ ∧ a ∈ P i)
    (hBedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ b ∈ B i,
      G.Adj z b → z = fn ∧ b ∉ Q i)
    (hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a)
    (hQadj : ∀ (i : Fin 3), ∀ b ∈ B i, b ∉ Q i → G.Adj fn b)
    (hCnone : ∀ z ∈ f, ∀ (i : Fin 3) (c : V), c ∈ C i → ¬ G.Adj z c) :
    ∀ i : Fin 3, G.IsCompleteBetween (P i) (A i \ P i) := by
  intro i a' ha' a'' ha''
  by_contra hnadj
  obtain ⟨R, b'', hR, hb''⟩ := exists_rung_dprime_of_notMem_P hH hs ha''.1 ha''.2
  obtain ⟨j, hji, aa, haa⟩ := hDoubleSupport i
  have ⟨_, hb''B, hRpath, _⟩ := hR
  have ha'A : a' ∈ A i := hs.P_subset_A i ha'
  have hf₁a' : G.Adj f₁ a' := hPadj i a' ha'
  have hfnb'' : G.Adj fn b'' := hQadj i b'' hb''B hb''
  have ha'nf : a' ∉ f := fun h =>
    hfout a' h (mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl ha'A)⟩)
  have haanf : aa ∉ f := fun h =>
    hfout aa h (mem_hyperVerts_iff.mpr ⟨j, Or.inl (Or.inl haa.1)⟩)
  have haaNotS : aa ∉ A i ∪ B i ∪ C i :=
    notMem_strip_of_isHyperprism hH hji (Or.inl (Or.inl haa.1))
  have haa_ne_a' : aa ≠ a' := fun h => haaNotS (h ▸ Or.inl (Or.inl ha'A))
  have hP1 : IsPathFrom G (a' :: f) a' fn := by
    refine isPathFrom_cons hf hf₁a'.symm ha'nf ?_
    intro x hx hxf₁ hadj
    exact hxf₁ (hAedges i x hx a' ha'A hadj.symm).1
  have haaa' : G.Adj aa a' := complete_A hH hji haa.1 ha'A
  have hP2 : IsPathFrom G (aa :: (a' :: f)) aa fn := by
    refine isPathFrom_cons hP1 haaa' ?_ ?_
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact haa_ne_a' h
      · exact haanf h
    · intro x hx hxa' hadj
      rcases List.mem_cons.mp hx with h | hx
      · exact hxa' h
      · exact haa.2 (hAedges j x hx aa haa.1 hadj.symm).2
  have hRrev : IsPathFrom G R.reverse b'' a'' := isPathFrom_reverse hRpath
  have hdisj : ∀ x ∈ aa :: (a' :: f), x ∉ R.reverse := by
    intro x hx hxR
    rw [List.mem_reverse] at hxR
    rcases List.mem_cons.mp hx with rfl | hx
    · exact haaNotS (rung_mem_S hR x hxR)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha''.2 (rung_eq_A hH hR hxR ha'A ▸ ha')
    · exact hfout x hx (rung_subset_hyperVerts hR x hxR)
  have hcross := cross_edges_of_even_path_split hH hs hji hf hR ha' ha'' hb'' haa hnadj hfnb''
    hfout hAedges hBedges hCnone
  have hflen : 0 < f.length := path_length_pos hf.1
  have hRlen2 : 2 ≤ R.length := rung_two_le_length hH hR
  have hlen : 4 ≤ (aa :: (a' :: f)).length + R.reverse.length := by
    simp only [List.length_cons, List.length_reverse]
    omega
  have hhole := glue_hole hP2 hRrev hdisj hcross hlen
  have hev := hG.even_of_isHoleList hhole
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  have hReven := rung_even hG hH hR
  rw [holeLength, List.length_append, List.length_reverse] at hev
  simp only [List.length_cons] at hev
  rw [Nat.even_iff] at hev heven hReven
  omega

/-- In the same setting, if for each `i` some other `Q j` is nonempty, then `Q i` is complete to `B
i \ Q i` for every `i`. This is `complete_P_of_even_path` with `A` and `B` exchanged and `f`
reversed. -/
theorem complete_Q_of_even_path
    {V : Type*} (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hPrimeSupport : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (Q j).Nonempty)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn)
    (heven : Even f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ a ∈ A i,
      G.Adj z a → z = f₁ ∧ a ∈ P i)
    (hBedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ b ∈ B i,
      G.Adj z b → z = fn ∧ b ∉ Q i)
    (hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a)
    (hQadj : ∀ (i : Fin 3), ∀ b ∈ B i, b ∉ Q i → G.Adj fn b)
    (hCnone : ∀ z ∈ f, ∀ (i : Fin 3) (c : V), c ∈ C i → ¬ G.Adj z c) :
    ∀ i : Fin 3, G.IsCompleteBetween (Q i) (B i \ Q i) := by
  have hswap : IsRungSplit G B A C (fun k => B k \ Q k) (fun k => A k \ P k) := by
    refine ⟨fun m => Set.sdiff_subset, fun m => Set.sdiff_subset, ?_⟩
    intro m p a b hp
    obtain ⟨haB, hbA, hppath, hpint⟩ := hp
    have hrev : IsRungFrom G A B C m p.reverse b a := by
      refine ⟨hbA, haB, isPathFrom_reverse hppath, ?_⟩
      intro w hw
      exact hpint w (mem_interior_reverse.mp hw)
    rcases hs.dich m p.reverse b a hrev with ⟨hbP, haQ⟩ | ⟨hbP, haQ⟩
    · exact Or.inr ⟨fun h => h.2 haQ, fun h => h.2 hbP⟩
    · exact Or.inl ⟨⟨haB, haQ⟩, ⟨hbA, hbP⟩⟩
  have hDS : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (B j \ (B j \ Q j)).Nonempty := by
    intro i
    obtain ⟨j, hji, q, hq⟩ := hPrimeSupport i
    exact ⟨j, hji, q, hs.Q_subset_B j hq, fun h => h.2 hq⟩
  have key := complete_P_of_even_path G B A C (fun k => B k \ Q k) (fun k => A k \ P k) hG
    (isHyperprism_swap hH) hswap hDS
    (isPathFrom_reverse hf)
    (by simpa only [List.length_reverse] using heven)
    (by
      intro z hz hmem
      rw [List.mem_reverse] at hz
      exact hfout z hz (by rwa [hyperVerts_swap] at hmem))
    (by
      intro k z hz a ha hadj
      rw [List.mem_reverse] at hz
      obtain ⟨h1, h2⟩ := hBedges k z hz a ha hadj
      exact ⟨h1, ha, h2⟩)
    (by
      intro k z hz b hb hadj
      rw [List.mem_reverse] at hz
      obtain ⟨h1, h2⟩ := hAedges k z hz b hb hadj
      exact ⟨h1, fun h => h.2 h2⟩)
    (fun k a ha => hQadj k a ha.1 ha.2)
    (by
      intro k b hb hbn
      refine hPadj k b ?_
      by_contra hcon
      exact hbn ⟨hb, hcon⟩)
    (by
      intro z hz
      rw [List.mem_reverse] at hz
      exact hCnone z hz)
  intro i b' hb' b'' hb''
  have hb'B : b' ∈ B i := hs.Q_subset_B i hb'
  exact (key i hb'' ⟨hb'B, fun h => h.2 hb'⟩).symm

end PaperLib.PerfectGraph
