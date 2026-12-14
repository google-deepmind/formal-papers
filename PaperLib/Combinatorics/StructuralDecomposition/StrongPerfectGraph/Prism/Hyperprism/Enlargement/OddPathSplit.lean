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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OddPathHoles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# The halves of the strips for an odd attachment path

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `f` be an odd path outside the hyperprism from `f₁` to `fₙ`, where `P i` is the set of
neighbours of `f₁` in `Aᵢ` and `Q i` the set of neighbours of `fₙ` in `Bᵢ`. This file shows that `P
i` is complete to `A i \ P i` and `Q i` is complete to `B i \ Q i`. A nonadjacent pair would close
an odd hole.

## Main results

* `complete_split_of_odd_path`: the halves are complete to each other

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}

/-- Cross edges between `a' :: (f ++ [b])` and `R.reverse ++ [a]` are precisely `(b, b'')` and
`(a', a)`. -/
private theorem cross_edges_of_odd_path_split_P
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    {i t s : Fin 3} (htne : t ≠ i) (hsne : s ≠ i)
    {f R : List V} {f₁ fn a' a'' a b b'' : V}
    (hR : IsRungFrom G A B C i R a'' b'')
    (ha' : a' ∈ P i) (ha'' : a'' ∈ A i \ P i) (hb''Q : b'' ∉ Q i)
    (ha : a ∈ A t \ P t) (hb : b ∈ Q s) (hnadj : ¬ G.Adj a' a'')
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (k : Fin 3), ∀ z ∈ f, ∀ x ∈ A k, G.Adj z x → z = f₁ ∧ x ∈ P k)
    (hBedges : ∀ (k : Fin 3), ∀ z ∈ f, ∀ y ∈ B k, G.Adj z y → z = fn ∧ y ∈ Q k)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c) :
    ∀ x ∈ a' :: (f ++ [b]), ∀ y ∈ R.reverse ++ [a],
      (G.Adj x y ↔ (x = b ∧ y = b'') ∨ (x = a' ∧ y = a)) := by
  have ⟨_, hAB, hAC, hBC, _, _, _, _, _, _⟩ := hH
  have ⟨_, hb''B, hRpath, _⟩ := hR
  have ha'A : a' ∈ A i := hs.P_subset_A i ha'
  have hbB : b ∈ B s := hs.Q_subset_B s hb
  have ha'nf : a' ∉ f := fun h => hfout a' h (mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl ha'A)⟩)
  have hbnf : b ∉ f := fun h => hfout b h (mem_hyperVerts_iff.mpr ⟨s, Or.inl (Or.inr hbB)⟩)
  have hanR : a ∉ R := fun h =>
    notMem_strip_of_isHyperprism hH htne (Or.inl (Or.inl ha.1)) (rung_mem_S hR a h)
  have hint : ∀ y ∈ R, y ∈ C i → y ∈ otherRungInteriors G A B C P Q i := by
    intro y hy hyC
    refine ⟨R, a'', b'', hR, ha''.2, hb''Q, (mem_interior_iff_of_pathFrom hRpath).mpr ⟨hy, ?_, ?_⟩⟩
    · exact fun h => Set.disjoint_left.mp (hAC i i) (h ▸ ha''.1) hyC
    · exact fun h => Set.disjoint_left.mp (hBC i i) (h ▸ hb''B) hyC
  intro x hx y hy
  have hycase : (y ∈ R ∧ y ≠ a) ∨ y = a := by
    rcases List.mem_append.mp hy with hyR | hya
    · rw [List.mem_reverse] at hyR
      exact Or.inl ⟨hyR, fun h => hanR (h ▸ hyR)⟩
    · exact Or.inr (List.mem_singleton.mp hya)
  rcases mem_cons_append_singleton.mp hx with rfl | hxf | rfl
  · rcases hycase with ⟨hyR, hyna⟩ | rfl
    · have hyS := rung_mem_S hR y hyR
      constructor
      · intro hadj
        exfalso
        rcases hyS with (hyA | hyB) | hyC
        · exact hnadj (rung_eq_A hH hR hyR hyA ▸ hadj)
        · exact not_adj_A_B_of_isHyperprism hG hH ha'A hyB hadj
        · exact no_edge_prime_dprime hH hs i (Or.inl ha') (Or.inl (hint y hyR hyC)) hadj
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd (h ▸ ha'A) (fun hh => Set.disjoint_left.mp (hAB i s) hh hbB)
        · exact absurd h hyna
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => complete_A hH (Ne.symm htne) ha'A ha.1⟩
  · rcases hycase with ⟨hyR, -⟩ | rfl
    · have hyS := rung_mem_S hR y hyR
      constructor
      · intro hadj
        exfalso
        rcases hyS with (hyA | hyB) | hyC
        · exact ha''.2 ((rung_eq_A hH hR hyR hyA) ▸ (hAedges i x hxf y hyA hadj).2)
        · exact hb''Q ((rung_eq_B hH hR hyR hyB) ▸ (hBedges i x hxf y hyB hadj).2)
        · exact hCnone x hxf i y hyC hadj
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact absurd hxf hbnf
        · exact absurd hxf ha'nf
    · constructor
      · intro hadj
        exact absurd (hAedges t x hxf _ ha.1 hadj).2 ha.2
      · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
        · exact absurd h.symm (fun hh => Set.disjoint_left.mp (hAB t i) (hh ▸ ha.1) hb''B)
        · exact absurd hxf ha'nf
  · rcases hycase with ⟨hyR, -⟩ | rfl
    · have hyS := rung_mem_S hR y hyR
      constructor
      · intro hadj
        rcases id hyS with (hyA | hyB) | hyC
        · exact absurd hadj (fun hh => not_adj_A_B_of_isHyperprism hG hH hyA hbB hh.symm)
        · exact Or.inl ⟨rfl, rung_eq_B hH hR hyR hyB⟩
        · exfalso
          rcases adj_cross_of_isHyperprism hH hsne (Or.inl (Or.inr hbB)) hyS hadj with hh | hh
          · exact Set.disjoint_left.mp (hAB s s) hh.1 hbB
          · exact Set.disjoint_left.mp (hBC i i) hh.2 hyC
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact complete_B hH hsne hbB hb''B
        · exact absurd (h ▸ hbB) (fun hh => Set.disjoint_left.mp (hAB i s) ha'A hh)
    · constructor
      · intro hadj
        exact absurd hadj (fun hh => not_adj_A_B_of_isHyperprism hG hH ha.1 hbB hh.symm)
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h.symm (fun hh => Set.disjoint_left.mp (hAB t i) (hh ▸ ha.1) hb''B)
        · exact absurd (h ▸ hbB) (fun hh => Set.disjoint_left.mp (hAB i s) ha'A hh)

/-- In an odd attachment path split by `P` and `Q`, each `P i` is complete to `A i \ P i`. -/
private theorem complete_P_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hAsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (A j \ P j).Nonempty)
    (hQsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (Q j).Nonempty)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (i : Fin 3), ∀ z ∈ f, ∀ a ∈ A i, G.Adj z a → z = f₁ ∧ a ∈ P i)
    (hBedges : ∀ (i : Fin 3), ∀ z ∈ f, ∀ b ∈ B i, G.Adj z b → z = fn ∧ b ∈ Q i)
    (hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a)
    (hQadj : ∀ (i : Fin 3), ∀ b ∈ Q i, G.Adj fn b)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c) :
    ∀ i : Fin 3, G.IsCompleteBetween (P i) (A i \ P i) := by
  have ⟨_, hAB, _, _, hAA, _, _, _, _, _⟩ := hH
  have hflen : 0 < f.length := path_length_pos hf.1
  intro i a' ha' a'' ha''
  by_contra hnadj
  obtain ⟨R, b'', hR, hb''Q⟩ := exists_rung_dprime_of_notMem_P hH hs ha''.1 ha''.2
  have ⟨ha''A, _, hRpath, _⟩ := hR
  obtain ⟨t, htne, a, ha⟩ := hAsupp i
  obtain ⟨s, hsne, b, hb⟩ := hQsupp i
  have ha'A : a' ∈ A i := hs.P_subset_A i ha'
  have hbB : b ∈ B s := hs.Q_subset_B s hb
  have ha'nf : a' ∉ f := fun h => hfout a' h (mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl ha'A)⟩)
  have hbnf : b ∉ f := fun h => hfout b h (mem_hyperVerts_iff.mpr ⟨s, Or.inl (Or.inr hbB)⟩)
  have hanf : a ∉ f := fun h => hfout a h (mem_hyperVerts_iff.mpr ⟨t, Or.inl (Or.inl ha.1)⟩)
  have hP₁ : IsPathFrom G (a' :: (f ++ [b])) a' b := by
    refine isPathFrom_cons_concat hf (hPadj i a' ha').symm (hQadj s b hb).symm
      (not_adj_A_B_of_isHyperprism hG hH ha'A hbB) ?_ ha'nf hbnf ?_ ?_
    · exact fun h => Set.disjoint_left.mp (hAB i s) ha'A (h ▸ hbB)
    · exact fun x hx hxn hadj => hxn (hAedges i x hx a' ha'A hadj.symm).1
    · exact fun x hx hxn hadj => hxn (hBedges s x hx b hbB hadj.symm).1
  have hanR : a ∉ R := fun h =>
    notMem_strip_of_isHyperprism hH htne (Or.inl (Or.inl ha.1)) (rung_mem_S hR a h)
  have hQ₁ : IsPathFrom G (R.reverse ++ [a]) b'' a := by
    refine isPathFrom_concat (isPathFrom_reverse hRpath)
      (complete_A hH htne ha.1 ha''A) (fun h => hanR (List.mem_reverse.mp h)) ?_
    intro x hx hxn hadj
    rw [List.mem_reverse] at hx
    rcases adj_cross_of_isHyperprism hH htne (Or.inl (Or.inl ha.1)) (rung_mem_S hR x hx) hadj
        with hh | hh
    · exact hxn (rung_eq_A hH hR hx hh.2)
    · exact Set.disjoint_left.mp (hAB t t) ha.1 hh.1
  have hdisj : ∀ x ∈ a' :: (f ++ [b]), x ∉ R.reverse ++ [a] := by
    intro x hx hmem
    rcases List.mem_append.mp hmem with hxR | hxa
    · rw [List.mem_reverse] at hxR
      rcases mem_cons_append_singleton.mp hx with rfl | hxf | rfl
      · exact ha''.2 (rung_eq_A hH hR hxR ha'A ▸ ha')
      · exact hfout x hxf (rung_subset_hyperVerts hR x hxR)
      · exact notMem_strip_of_isHyperprism hH hsne (Or.inl (Or.inr hbB)) (rung_mem_S hR x hxR)
    · rw [List.mem_singleton.mp hxa] at hx
      rcases mem_cons_append_singleton.mp hx with h | hxf | h
      · exact Set.disjoint_left.mp (hAA i t (Ne.symm htne)) ha'A (h ▸ ha.1)
      · exact hanf hxf
      · exact Set.disjoint_left.mp (hAB t s) ha.1 (h ▸ hbB)
  have hcross := cross_edges_of_odd_path_split_P hG hH hs htne hsne hR ha' ha'' hb''Q ha hb hnadj
    hfout hAedges hBedges hCnone
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  have hRev := rung_even hG hH hR
  have hR2 : 2 ≤ R.length := rung_two_le_length hH hR
  have := even_length_add_of_glued_paths hG hP₁ hQ₁ hdisj hcross (by
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]
    omega)
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil] at this
  rw [Nat.even_iff] at this hRev
  rw [Nat.odd_iff] at hodd
  omega

/-- By swapping `A` and `B` and reversing `f`, each `Q i` is complete to `B i \ Q i`. -/
private theorem complete_Q_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hBsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (B j \ Q j).Nonempty)
    (hPsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (P j).Nonempty)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (i : Fin 3), ∀ z ∈ f, ∀ a ∈ A i, G.Adj z a → z = f₁ ∧ a ∈ P i)
    (hBedges : ∀ (i : Fin 3), ∀ z ∈ f, ∀ b ∈ B i, G.Adj z b → z = fn ∧ b ∈ Q i)
    (hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a)
    (hQadj : ∀ (i : Fin 3), ∀ b ∈ Q i, G.Adj fn b)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c) :
    ∀ i : Fin 3, G.IsCompleteBetween (Q i) (B i \ Q i) := by
  have hswap : IsRungSplit G B A C Q P := by
    refine ⟨hs.Q_subset_B, hs.P_subset_A, ?_⟩
    intro m p a b hp
    obtain ⟨haB, hbA, hppath, hpint⟩ := hp
    have hrev : IsRungFrom G A B C m p.reverse b a :=
      ⟨hbA, haB, isPathFrom_reverse hppath, fun w hw => hpint w (mem_interior_reverse.mp hw)⟩
    rcases hs.dich m p.reverse b a hrev with ⟨hbP, haQ⟩ | ⟨hbP, haQ⟩
    · exact Or.inl ⟨haQ, hbP⟩
    · exact Or.inr ⟨haQ, hbP⟩
  exact complete_P_of_odd_path hG (isHyperprism_swap hH) hswap hBsupp hPsupp
    (isPathFrom_reverse hf) (by simpa only [List.length_reverse] using hodd)
    (fun z hz hmem => hfout z (List.mem_reverse.mp hz) (by rwa [hyperVerts_swap] at hmem))
    (fun i z hz => hBedges i z (List.mem_reverse.mp hz))
    (fun i z hz => hAedges i z (List.mem_reverse.mp hz))
    hQadj hPadj (fun z hz => hCnone z (List.mem_reverse.mp hz))

/-- Let `f` be a path from `f₁` to `fₙ` with an odd number of vertices outside a hyperprism of a
Berge graph, split by `P` and `Q`. Suppose `f₁` sees exactly `P i` in each `Aᵢ`, `fₙ` sees exactly
`Q i` in each `Bᵢ`, `f` sees no `C`-set, and for each `i` the needed halves of the other strips are
nonempty. Then `P i` is complete to `A i \ P i` and `Q i` is complete to `B i \ Q i` for every `i`.
-/
theorem complete_split_of_odd_path (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hAsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (A j \ P j).Nonempty)
    (hBsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (B j \ Q j).Nonempty)
    (hPsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (P j).Nonempty)
    (hQsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (Q j).Nonempty)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAedges : ∀ (i : Fin 3), ∀ z ∈ f, ∀ a ∈ A i, G.Adj z a → z = f₁ ∧ a ∈ P i)
    (hBedges : ∀ (i : Fin 3), ∀ z ∈ f, ∀ b ∈ B i, G.Adj z b → z = fn ∧ b ∈ Q i)
    (hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a)
    (hQadj : ∀ (i : Fin 3), ∀ b ∈ Q i, G.Adj fn b)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c) :
    (∀ i : Fin 3, G.IsCompleteBetween (P i) (A i \ P i)) ∧
      (∀ i : Fin 3, G.IsCompleteBetween (Q i) (B i \ Q i)) :=
  ⟨complete_P_of_odd_path hG hH hs hAsupp hQsupp hf hodd hfout hAedges hBedges hPadj hQadj hCnone,
   complete_Q_of_odd_path hG hH hs hBsupp hPsupp hf hodd hfout hAedges hBedges hPadj hQadj hCnone⟩

end PaperLib.PerfectGraph
