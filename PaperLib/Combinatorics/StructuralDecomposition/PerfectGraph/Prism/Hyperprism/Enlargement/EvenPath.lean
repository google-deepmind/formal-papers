/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Enlargement.EvenPathRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Enlargement.EvenPathSplit
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Enlargement.OneEndedExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Enlargement.PathMinimality
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Enlargement.Regroup
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An even attachment path gives a bigger hyperprism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set outside the hyperprism whose attachments are not local, and let
`x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j` be attachments of `F`. Suppose `F` is the vertex set of a
path `f` such that `x_A`, `f` and `x_B` form a path in which `x_A` sees only the first vertex of `f`
and `x_B` sees only the last. This file treats the case where `f` has an even number of vertices. It
splits each strip in two according to the neighbours of the ends of `f`, regroups the pieces, and
adds `f`, which gives a bigger hyperprism.

## Main results

* `biggerHyperprism_of_even_attachment_path`: the bigger hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Given an attachment path `f` from `f₁` to `fn` outside the hyperprism, any `a ∈ A r` adjacent
only to `f₁` and `b ∈ B s` (`r ≠ s`) adjacent only to `fn` extend `f` to an induced path from `a`
to `b`. -/
private theorem isPathFrom_cons_concat_endpoints {V : Type*} {G : SimpleGraph V}
    {A B C : Fin 3 → Set V} (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    {r s : Fin 3} (hrs : r ≠ s) {a b : V} (ha : a ∈ A r) (hb : b ∈ B s)
    (hf₁a : G.Adj f₁ a) (hfnb : G.Adj fn b)
    (hAonly : ∀ z ∈ f, G.Adj a z → z = f₁)
    (hBonly : ∀ z ∈ f, G.Adj b z → z = fn) :
    IsPathFrom G (a :: (f ++ [b])) a b := by
  obtain ⟨-, hABdisj, -, -, -, -, -, -, -, -⟩ := id hH
  have hab : ¬ G.Adj a b := by
    intro hadj
    rcases adj_cross_of_isHyperprism hH hrs (Or.inl (Or.inl ha)) (Or.inl (Or.inr hb)) hadj with
      h | h
    · exact Set.disjoint_left.mp (hABdisj s s) h.2 hb
    · exact Set.disjoint_left.mp (hABdisj r r) ha h.1
  have hanf : a ∉ f := fun hm => hfout a hm (mem_hyperVerts_iff.mpr ⟨r, Or.inl (Or.inl ha)⟩)
  have hbnf : b ∉ f := fun hm => hfout b hm (mem_hyperVerts_iff.mpr ⟨s, Or.inl (Or.inr hb)⟩)
  exact isPathFrom_cons_concat hf hf₁a.symm hfnb.symm hab
    (fun h => Set.disjoint_left.mp (hABdisj r s) ha (h ▸ hb)) hanf hbnf
    (fun z hz hne hadj => hne (hAonly z hz hadj))
    (fun z hz hne hadj => hne (hBonly z hz hadj))

/-- When `fn` is complete to `B 1 ∪ B 2` and `xA ∈ A 0` attaches only to `f₁`, no vertex of `f`
has a neighbour in `A 1` or `A 2`. -/
private theorem not_adj_A_of_complete_B12 {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {xA xB b₂ : V} (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1) (hb₂ : b₂ ∈ B 2)
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn)
    (h2 : 2 ≤ f.length) (hFeq : F = {v : V | v ∈ f}) (heven : Even f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hfull₂ : IsPathFrom G (xA :: (f ++ [b₂])) xA b₂)
    (hBuniq : ∀ (k : Fin 3), k ≠ 0 → ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (k : Fin 3) (c : V), c ∈ C k → ¬ G.Adj z c)
    (hcomplete : ∀ b ∈ B 1 ∪ B 2, G.Adj fn b) :
    ∀ (k : Fin 3), k ≠ 0 → ∀ z ∈ f, ∀ a ∈ A k, ¬ G.Adj z a := by
  intro k hk z hz a ha hadj
  have hk12 : k = 1 ∨ k = 2 := by
    rcases fin3_cases k with h | h | h
    · exact absurd h hk
    · exact Or.inl h
    · exact Or.inr h
  have hfnb₂ : G.Adj fn b₂ := hcomplete b₂ (Or.inr hb₂)
  have hfnxB : G.Adj fn xB := hcomplete xB (Or.inl hxBB)
  have hfirst : z = f₁ := by
    rcases hk12 with rfl | rfl
    · exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 2) (k := 1) (by decide) hb₂ hfnb₂ z hz a ha
        hadj
    · exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 1) (k := 2) (by decide) hxBB hfnxB z hz a ha
        hadj
  subst z
  obtain ⟨R, b, hR⟩ := exists_rung_from_A hH k ha
  have hxor : (G.Adj f₁ a ∨ G.Adj fn b) ∧ ¬ (G.Adj f₁ a ∧ G.Adj fn b) := by
    rcases hk12 with rfl | rfl
    · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA b₂ hf hfull₂ heven
        (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
        hxAA hb₂ hfout (eq_first_of_adj_A hH hF hf h2 hFeq (j := 2) (k := 1) (by decide) hb₂ hfnb₂)
        (hBuniq 1 (by decide)) hCnone hR
    · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA xB hf hfull heven
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
        hxAA hxBB hfout
        (eq_first_of_adj_A hH hF hf h2 hFeq (j := 1) (k := 2) (by decide) hxBB hfnxB)
        (hBuniq 2 (by decide)) hCnone hR
  have hfnb : G.Adj fn b := by
    apply hcomplete b
    rcases hk12 with rfl | rfl
    · exact Or.inl hR.2.1
    · exact Or.inr hR.2.1
  exact hxor.2 ⟨hadj, hfnb⟩

/-- If the last path vertex is complete to `B 1 ∪ B 2`, add it to `B 0` and put the preceding
path vertices into `C 0`. -/
private theorem evenDirectAtZero
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) → x ∉ C k)
    (xA xB : V) (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1)
    (f : List V) (hfne : f ≠ []) (hfF : ∀ v ∈ f, v ∈ F)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hleft : ∀ v ∈ f, G.Adj xA v ↔ f.head? = some v)
    (hright : ∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v)
    (hFeq : F = {v : V | v ∈ f}) (heven : Even f.length)
    (hcomplete : ∀ b ∈ B 1 ∪ B 2, G.Adj (f.getLast hfne) b) :
    BiggerHyperprism G A B C := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hNonempty, -, -, -, -, -, -, -, -, -⟩ := id hH
  obtain ⟨⟨-, hFdisj, -⟩, -⟩ := id hF
  obtain ⟨f₁, fn, hf, hxAf₁, -⟩ := exists_ends_of_attachment_path hfne hfull hleft hright
  have hfnEq : fn = f.getLast hfne := by
    have h := hf.2.2
    rw [List.getLast?_eq_some_getLast hfne] at h
    exact (Option.some.inj h).symm
  have hcompFn : ∀ b ∈ B 1 ∪ B 2, G.Adj fn b := fun b hb => hfnEq.symm ▸ hcomplete b hb
  have h2 : 2 ≤ f.length := by
    have hpos := List.length_pos_of_ne_nil hfne
    rcases heven with ⟨d, hd⟩
    omega
  have hfout : ∀ z ∈ f, z ∉ hyperVerts A B C := fun z hz => hFdisj (hfF z hz)
  have hCnone := not_adj_C_of_attachments_avoid_C hfF hNoC
  have hBuniq : ∀ (k : Fin 3), k ≠ 0 → ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn :=
    fun _ hk => eq_last_of_adj_B hH hF hf h2 hFeq hk.symm hxAA hxAf₁.symm
  obtain ⟨b₂, hb₂⟩ := (hNonempty 2).2.1
  have hxAother : ∀ z ∈ f, G.Adj xA z → z = f₁ := by
    intro z hz hadj
    have hh := (hleft z hz).mp hadj
    rw [hf.2.1] at hh
    exact (Option.some.inj hh).symm
  have hfull₂ : IsPathFrom G (xA :: (f ++ [b₂])) xA b₂ :=
    isPathFrom_cons_concat_endpoints hH hf hfout (by decide : (0 : Fin 3) ≠ 2) hxAA hb₂
      hxAf₁.symm (hcompFn b₂ (Or.inr hb₂)) hxAother
      (fun z hz hadj => hBuniq 2 (by decide) z hz b₂ hb₂ hadj.symm)
  have hAanti := not_adj_A_of_complete_B12 G A B C F hG hH hF hxAA hxBB hb₂ hf h2 hFeq heven
    hfout hfull hfull₂ hBuniq hCnone hcompFn
  have hcrossSwap : ∀ z ∈ f.reverse, ∀ (k : Fin 3), k ≠ 0 →
      ∀ y ∈ B k ∪ A k ∪ C k, G.Adj z y → z = fn ∧ y ∈ B k := by
    intro z hz k hk y hy hadj
    rw [List.mem_reverse] at hz
    rcases hy with (hyB | hyA) | hyC
    · exact ⟨hBuniq k hk z hz y hyB hadj, hyB⟩
    · exact absurd hadj (hAanti k hk z hz y hyA)
    · exact absurd hadj (hCnone z hz k y hyC)
  have hnewRung :
      let B' := fun k : Fin 3 => if k = 0 then B k ∪ {fn} else B k
      let C' := fun k : Fin 3 => if k = 0 then C k ∪ {z : V | z ∈ f.reverse ∧ z ≠ fn} else C k
      ∃ q : List V, IsRungOfHyperprism G B' A C' 0 q ∧ ∀ z ∈ f.reverse, z ∈ q := by
    dsimp only
    have hq : IsPathFrom G (f.reverse ++ [xA]) fn xA := by
      refine isPathFrom_concat (isPathFrom_reverse hf) hxAf₁
        (fun hx => hfout xA (List.mem_reverse.mp hx)
          (mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inl hxAA)⟩))
        (fun z hz hzf₁ hadj => hzf₁ (hxAother z (List.mem_reverse.mp hz) hadj))
    refine ⟨f.reverse ++ [xA], ⟨fn, xA, ?_, hxAA, hq, ?_⟩, fun z hz => List.mem_append_left [xA] hz⟩
    · simp only [↓reduceIte, Set.mem_union, Set.mem_singleton_iff, or_true]
    · intro z hz
      rw [mem_interior_iff_of_pathFrom hq] at hz
      rcases List.mem_append.mp hz.1 with hzf | hzx
      · exact Or.inr ⟨hzf, hz.2.1⟩
      · exact absurd (List.mem_singleton.mp hzx) hz.2.2
  have hbigSwap := biggerHyperprism_of_path_extension G B A C (isHyperprism_swap hH) f.reverse fn
    (List.mem_reverse.mpr (mem_of_getLast?_eq_some hf.2.2))
    (fun z hz hmem => hfout z (List.mem_reverse.mp hz) (by rwa [hyperVerts_swap] at hmem))
    (fun k hk b hb => by
      apply hcompFn b
      rcases fin3_cases k with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact Or.inl hb
      · exact Or.inr hb)
    hcrossSwap hnewRung
  exact biggerHyperprism_swap hbigSwap

/-- Builds the rung split `(P, Q)` from the even attachment path `f` and its witness rung `RBad`. -/
private theorem isRungSplit_of_even_path {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn xA xB b₂ aBad : V} {kBad : Fin 3}
    (hf : IsPathFrom G f f₁ fn) (heven : Even f.length)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1) (hb₂ : b₂ ∈ B 2)
    (hkBad : kBad ≠ 0) (haBad : aBad ∈ A kBad)
    (hf₁aBad : G.Adj f₁ aBad) (hfnxB : G.Adj fn xB) (hfnb₂ : G.Adj fn b₂)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hfullTo₂ : IsPathFrom G (xA :: (f ++ [b₂])) xA b₂)
    (hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁)
    (hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (k : Fin 3) (c : V), c ∈ C k → ¬ G.Adj z c) :
    IsRungSplit G A B C (fun k => {a ∈ A k | G.Adj f₁ a}) (fun k => {b ∈ B k | ¬ G.Adj fn b}) := by
  refine ⟨fun _ _ ha => ha.1, fun _ _ hb => hb.1, ?_⟩
  intro k R a b hR
  have hfullBetween : ∀ {r s : Fin 3} {u v : V}, r ≠ s →
      u ∈ A r → v ∈ B s → G.Adj f₁ u → G.Adj fn v → IsPathFrom G (u :: (f ++ [v])) u v :=
    fun hrs hu hv hf₁u hfnv => isPathFrom_cons_concat_endpoints hH hf hfout hrs hu hv hf₁u hfnv
      (fun z hz hadj => hAuniq _ z hz _ hu hadj.symm)
      (fun z hz hadj => hBuniq _ z hz _ hv hadj.symm)
  have hxor : (G.Adj f₁ a ∨ G.Adj fn b) ∧ ¬ (G.Adj f₁ a ∧ G.Adj fn b) := by
    rcases fin3_cases k with rfl | rfl | rfl
    · rcases fin3_cases kBad with rfl | rfl | rfl
      · exact absurd rfl hkBad
      · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn aBad b₂ hf
          (hfullBetween (by decide : (1 : Fin 3) ≠ 2) haBad hb₂ hf₁aBad hfnb₂)
          heven (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 0) haBad hb₂ hfout (hAuniq 0) (hBuniq 0) hCnone hR
      · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn aBad xB hf
          (hfullBetween (by decide : (2 : Fin 3) ≠ 1) haBad hxBB hf₁aBad hfnxB)
          heven (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0)
          (by decide : (1 : Fin 3) ≠ 0) haBad hxBB hfout (hAuniq 0) (hBuniq 0) hCnone hR
    · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA b₂ hf hfullTo₂ heven
        (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
        hxAA hb₂ hfout (hAuniq 1) (hBuniq 1) hCnone hR
    · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA xB hf hfull heven
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
        hxAA hxBB hfout (hAuniq 2) (hBuniq 2) hCnone hR
  rcases hxor.1 with ha | hb
  · exact Or.inl ⟨⟨hR.1, ha⟩, ⟨hR.2.1, fun hnb => hxor.2 ⟨ha, hnb⟩⟩⟩
  · exact Or.inr ⟨fun ha => hxor.2 ⟨ha.2, hb⟩, fun hbQ => hbQ.2 hb⟩

/-- Produces the nonemptiness witnesses for `A \ P`, `Q`, `P 0`, `P 1 ∪ P 2`, and the complement
union from the rung split `hs`. -/
private theorem supports_of_even_path_split {V : Type*} {G : SimpleGraph V}
    {A B C : Fin 3 → Set V} (hH : IsHyperprism G A B C)
    {f₁ fn xA xB b₂ aBad bBad : V} {kBad : Fin 3}
    (hs : IsRungSplit G A B C (fun k => {a ∈ A k | G.Adj f₁ a})
      (fun k => {b ∈ B k | ¬ G.Adj fn b}))
    (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1) (hb₂ : b₂ ∈ B 2)
    (hkBad : kBad ≠ 0) (haBad : aBad ∈ A kBad) (hbBadK : bBad ∈ B kBad)
    (hxAf₁ : G.Adj xA f₁) (hfnxB : G.Adj fn xB) (hfnb₂ : G.Adj fn b₂)
    (hf₁aBad : G.Adj f₁ aBad) (hfnbBad : ¬ G.Adj fn bBad) :
    let P : Fin 3 → Set V := fun k => {a ∈ A k | G.Adj f₁ a}
    let Q : Fin 3 → Set V := fun k => {b ∈ B k | ¬ G.Adj fn b}
    (∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (A j \ P j).Nonempty) ∧
    (∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (Q j).Nonempty) ∧
    (P 0).Nonempty ∧ (P 1 ∪ P 2).Nonempty ∧
    ((A 0 \ P 0) ∪ (A 1 \ P 1) ∪ (A 2 \ P 2)).Nonempty := by
  intro P Q
  have hxAP : xA ∈ P 0 := ⟨hxAA, hxAf₁.symm⟩
  have haBadP : aBad ∈ P kBad := ⟨haBad, hf₁aBad⟩
  have hbBadQ : bBad ∈ Q kBad := ⟨hbBadK, hfnbBad⟩
  obtain ⟨R₀, b₀, hR₀⟩ := exists_rung_from_A hH 0 hxAA
  have hb₀Q : b₀ ∈ Q 0 := (hs.dich 0 R₀ xA b₀ hR₀).elim And.right (fun h => absurd hxAP h.1)
  obtain ⟨R₁, a₁, hR₁⟩ := exists_rung_from_B hH 1 hxBB
  have ha₁D : a₁ ∈ A 1 \ P 1 :=
    (hs.dich 1 R₁ a₁ xB hR₁).elim (fun h => absurd hfnxB h.2.2) (fun h => ⟨hR₁.1, h.1⟩)
  obtain ⟨R₂, a₂, hR₂⟩ := exists_rung_from_B hH 2 hb₂
  have ha₂D : a₂ ∈ A 2 \ P 2 :=
    (hs.dich 2 R₂ a₂ b₂ hR₂).elim (fun h => absurd hfnb₂ h.2.2) (fun h => ⟨hR₂.1, h.1⟩)
  refine ⟨fun i => ?_, fun i => ?_, ⟨xA, hxAP⟩, ⟨aBad, ?_⟩, ⟨a₁, Or.inl (Or.inr ha₁D)⟩⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    exacts [⟨1, by decide, a₁, ha₁D⟩, ⟨2, by decide, a₂, ha₂D⟩, ⟨1, by decide, a₁, ha₁D⟩]
  · by_cases hi : i = 0
    · subst i; exact ⟨kBad, hkBad, bBad, hbBadQ⟩
    · exact ⟨0, Ne.symm hi, b₀, hb₀Q⟩
  · rcases fin3_cases kBad with rfl | rfl | rfl
    · exact absurd rfl hkBad
    · exact Or.inl haBadP
    · exact Or.inr haBadP

/-- Regroups the split hyperprism, swaps rows `0` and `2`, and appends `f` to produce a bigger
hyperprism. -/
private theorem biggerHyperprism_of_regroup_even_path {V : Type*}
    (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hPA : ∀ i : Fin 3, G.IsCompleteBetween (P i) (A i \ P i))
    (hQB : ∀ i : Fin 3, G.IsCompleteBetween (Q i) (B i \ Q i))
    (hP0 : (P 0).Nonempty) (hP12 : (P 1 ∪ P 2).Nonempty)
    (hD : ((A 0 \ P 0) ∪ (A 1 \ P 1) ∪ (A 2 \ P 2)).Nonempty)
    {f : List V} {f₁ fn b₂ : V} (hf : IsPathFrom G f f₁ fn)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hb₂ : b₂ ∈ B 2) (hfnb₂ : G.Adj fn b₂) (hbNotQ : b₂ ∉ Q 2)
    (hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a)
    (hAedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ a ∈ A i, G.Adj z a → z = f₁ ∧ a ∈ P i)
    (hBedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ b ∈ B i, G.Adj z b → z = fn ∧ b ∉ Q i)
    (hBuniq₂ : ∀ z ∈ f, G.Adj z b₂ → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (i : Fin 3) (c : V), c ∈ C i → ¬ G.Adj z c) :
    BiggerHyperprism G A B C := by
  let Areg := regroupA A P
  let Breg := regroupB B Q
  let Creg := regroupC G A B C P Q
  have hHreg : IsHyperprism G Areg Breg Creg :=
    isHyperprism_regroup G A B C P Q hG hH hs hPA hQB hP0 hP12 hD
  have hf₁CompleteReg : ∀ (r : Fin 3), r ≠ 2 → ∀ a ∈ Areg r, G.Adj f₁ a := by
    intro r hr a ha
    rcases fin3_cases r with rfl | rfl | rfl
    · simp only [Areg, regroupA, ↓reduceIte] at ha
      exact hPadj 0 a ha
    · simp only [Areg, regroupA, one_ne_zero, ↓reduceIte, Set.mem_union] at ha
      exact ha.elim (hPadj 1 a) (hPadj 2 a)
    · exact absurd rfl hr
  have hcrossReg : ∀ z ∈ f, ∀ (r : Fin 3), r ≠ 2 →
      ∀ y ∈ Areg r ∪ Breg r ∪ Creg r, G.Adj z y → z = f₁ ∧ y ∈ Areg r := by
    intro z hz r hr y hy hadj
    rcases fin3_cases r with rfl | rfl | rfl
    · simp only [Areg, Breg, Creg, regroupA, regroupB, regroupC, ↓reduceIte,
        Set.mem_union] at hy ⊢
      rcases hy with (hyA | hyB) | hyC
      · exact hAedges 0 z hz y (hs.PA 0 hyA) hadj
      · exact absurd hyB (hBedges 0 z hz y (hs.QB 0 hyB) hadj).2
      · exact absurd hadj (hCnone z hz 0 y (primeRungInteriors_subset 0 hyC))
    · simp only [Areg, Breg, Creg, regroupA, regroupB, regroupC, one_ne_zero,
        ↓reduceIte, Set.mem_union] at hy ⊢
      rcases hy with ((hyA | hyA) | (hyB | hyB)) | (hyC | hyC)
      · have hh := hAedges 1 z hz y (hs.PA 1 hyA) hadj; exact ⟨hh.1, Or.inl hh.2⟩
      · have hh := hAedges 2 z hz y (hs.PA 2 hyA) hadj; exact ⟨hh.1, Or.inr hh.2⟩
      · exact absurd hyB (hBedges 1 z hz y (hs.QB 1 hyB) hadj).2
      · exact absurd hyB (hBedges 2 z hz y (hs.QB 2 hyB) hadj).2
      · exact absurd hadj (hCnone z hz 1 y (primeRungInteriors_subset 1 hyC))
      · exact absurd hadj (hCnone z hz 2 y (primeRungInteriors_subset 2 hyC))
    · exact absurd rfl hr
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hσ0 : σ 0 = 2 := by decide
  have hσ1 : σ 1 = 1 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hHperm := isHyperprism_perm hG hHreg σ
  have hb₂Reg : b₂ ∈ Breg 2 := by
    simp only [Breg, regroupB, Fin.reduceEq, ↓reduceIte, Set.mem_union, Set.mem_sdiff]
    exact Or.inr ⟨hb₂, hbNotQ⟩
  have hb₂nf : b₂ ∉ f := fun hm => hfout b₂ hm (mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inr hb₂)⟩)
  have hq : IsPathFrom G (f ++ [b₂]) f₁ b₂ :=
    isPathFrom_concat hf hfnb₂.symm hb₂nf (fun z hz hne hadj => hne (hBuniq₂ z hz hadj.symm))
  have hnewRung :
      let Ap := fun r : Fin 3 => if r = 0 then Areg (σ r) ∪ {f₁} else Areg (σ r)
      let Cp' := fun r : Fin 3 =>
        if r = 0 then Creg (σ r) ∪ {z : V | z ∈ f ∧ z ≠ f₁} else Creg (σ r)
      ∃ q : List V, IsRungOfHyperprism G Ap (fun r => Breg (σ r)) Cp' 0 q ∧
        ∀ z ∈ f, z ∈ q := by
    dsimp only
    refine ⟨f ++ [b₂], ⟨f₁, b₂, ?_, by dsimp only; rw [hσ0]; exact hb₂Reg, hq, ?_⟩,
      fun z hz => List.mem_append_left [b₂] hz⟩
    · simp only [↓reduceIte, Set.mem_union, Set.mem_singleton_iff, or_true]
    · intro z hz
      rw [mem_interior_iff_of_pathFrom hq] at hz
      rcases List.mem_append.mp hz.1 with h | h
      · exact Or.inr ⟨h, hz.2.1⟩
      · exact absurd (List.mem_singleton.mp h) hz.2.2
  have hbigPerm := biggerHyperprism_of_path_extension G (fun r => Areg (σ r))
    (fun r => Breg (σ r)) (fun r => Creg (σ r)) hHperm f f₁ (mem_of_head?_eq_some hf.2.1)
    (fun z hz hmem => hfout z hz (by rwa [hyperVerts_perm, hyperVerts_regroup hH hs] at hmem))
    (fun r hr a ha => by
      rcases fin3_cases r with rfl | rfl | rfl
      · exact absurd rfl hr
      · rw [hσ1] at ha; exact hf₁CompleteReg 1 (by decide) a ha
      · rw [hσ2] at ha; exact hf₁CompleteReg 0 (by decide) a ha)
    (fun z hz r hr y hy hadj => by
      rcases fin3_cases r with rfl | rfl | rfl
      · exact absurd rfl hr
      · rw [hσ1] at hy ⊢; exact hcrossReg z hz 1 (by decide) y hy hadj
      · rw [hσ2] at hy ⊢; exact hcrossReg z hz 0 (by decide) y hy hadj)
    hnewRung
  obtain ⟨Anew, Bnew, Cnew, hHnew, hstrict⟩ := biggerHyperprism_perm hbigPerm
  exact ⟨Anew, Bnew, Cnew, hHnew, by rwa [hyperVerts_regroup hH hs] at hstrict⟩

/-- The normalized even case after choosing the orientation in which the last path
vertex sees a vertex of `B 2`. -/
private theorem evenOrientedAtZero
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) → x ∉ C k)
    (xA xB : V) (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1)
    (f : List V) (hfne : f ≠ []) (hfF : ∀ v ∈ f, v ∈ F)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hleft : ∀ v ∈ f, G.Adj xA v ↔ f.head? = some v)
    (hright : ∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v)
    (hFeq : F = {v : V | v ∈ f}) (heven : Even f.length)
    (b₂ : V) (hb₂ : b₂ ∈ B 2) (hfnb₂ : G.Adj (f.getLast hfne) b₂) :
    BiggerHyperprism G A B C := by
  have := Fintype.ofFinite V
  classical
  by_cases hcomplete : ∀ b ∈ B 1 ∪ B 2, G.Adj (f.getLast hfne) b
  · exact evenDirectAtZero G A B C F hG hH hF hNoC xA xB hxAA hxBB f hfne
      hfF hfull hleft hright hFeq heven hcomplete
  · obtain ⟨⟨-, hFdisj, -⟩, -⟩ := id hF
    obtain ⟨f₁, fn, hf, hxAf₁, hxBfn⟩ := exists_ends_of_attachment_path hfne hfull hleft hright
    have hfnEq : fn = f.getLast hfne := by
      have h := hf.2.2
      rw [List.getLast?_eq_some_getLast hfne] at h
      exact (Option.some.inj h).symm
    have h2 : 2 ≤ f.length := by
      have hpos := List.length_pos_of_ne_nil hfne
      rcases heven with ⟨d, hd⟩
      omega
    have hfout : ∀ z ∈ f, z ∉ hyperVerts A B C := fun z hz => hFdisj (hfF z hz)
    have hCnone := not_adj_C_of_attachments_avoid_C hfF hNoC
    have hfnxB : G.Adj fn xB := hxBfn.symm
    have hfnb₂' : G.Adj fn b₂ := hfnEq.symm ▸ hfnb₂
    have hBuniqOther : ∀ (k : Fin 3), k ≠ 0 → ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn :=
      fun _ hk => eq_last_of_adj_B hH hF hf h2 hFeq hk.symm hxAA hxAf₁.symm
    have hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁ := by
      intro k
      rcases fin3_cases k with rfl | rfl | rfl
      · exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 2) (k := 0) (by decide) hb₂ hfnb₂'
      · exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 2) (k := 1) (by decide) hb₂ hfnb₂'
      · exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 1) (k := 2) (by decide) hxBB hfnxB
    have hfullTo₂ : IsPathFrom G (xA :: (f ++ [b₂])) xA b₂ :=
      isPathFrom_cons_concat_endpoints hH hf hfout (by decide : (0 : Fin 3) ≠ 2) hxAA hb₂
        hxAf₁.symm hfnb₂' (fun z hz hadj => hAuniq 0 z hz xA hxAA hadj.symm)
        (fun z hz hadj => hBuniqOther 2 (by decide) z hz b₂ hb₂ hadj.symm)
    push Not at hcomplete
    obtain ⟨bBad, hbBad, hfnbBad⟩ := hcomplete
    have hfnbBad' : ¬ G.Adj fn bBad := hfnEq.symm ▸ hfnbBad
    obtain ⟨kBad, hkBad, hbBadK⟩ : ∃ k : Fin 3, k ≠ 0 ∧ bBad ∈ B k :=
      hbBad.elim (fun h => ⟨1, by decide, h⟩) (fun h => ⟨2, by decide, h⟩)
    obtain ⟨RBad, aBad, hRBad⟩ := exists_rung_from_B hH kBad hbBadK
    have hf₁aBad : G.Adj f₁ aBad := by
      have hxor : (G.Adj f₁ aBad ∨ G.Adj fn bBad) ∧ ¬ (G.Adj f₁ aBad ∧ G.Adj fn bBad) := by
        rcases fin3_cases kBad with rfl | rfl | rfl
        · exact absurd rfl hkBad
        · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA b₂ hf hfullTo₂ heven
            (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
            (by decide : (2 : Fin 3) ≠ 1) hxAA hb₂ hfout (hAuniq 1)
            (hBuniqOther 1 (by decide)) hCnone hRBad
        · exact adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA xB hf hfull heven
            (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
            (by decide : (1 : Fin 3) ≠ 2) hxAA hxBB hfout (hAuniq 2)
            (hBuniqOther 2 (by decide)) hCnone hRBad
      exact hxor.1.resolve_right hfnbBad'
    have hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn := fun k => by
      by_cases hk : k = 0
      · subst k; exact eq_last_of_adj_B hH hF hf h2 hFeq hkBad hRBad.1 hf₁aBad
      · exact hBuniqOther k hk
    let P : Fin 3 → Set V := fun k => {a ∈ A k | G.Adj f₁ a}
    let Q : Fin 3 → Set V := fun k => {b ∈ B k | ¬ G.Adj fn b}
    have hs : IsRungSplit G A B C P Q := isRungSplit_of_even_path G A B C hG hH hf heven hfout
      hxAA hxBB hb₂ hkBad hRBad.1 hf₁aBad hfnxB hfnb₂' hfull hfullTo₂ hAuniq hBuniq hCnone
    obtain ⟨hDoubleSupport, hPrimeSupport, hP0, hP12, hD⟩ :=
      supports_of_even_path_split hH hs hxAA hxBB hb₂ hkBad hRBad.1 hbBadK hxAf₁ hfnxB hfnb₂'
        hf₁aBad hfnbBad'
    have hAedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ a ∈ A i, G.Adj z a → z = f₁ ∧ a ∈ P i :=
      fun i z hz a ha hadj => let hz1 := hAuniq i z hz a ha hadj; ⟨hz1, ha, hz1 ▸ hadj⟩
    have hBedges : ∀ (i : Fin 3) (z : V), z ∈ f → ∀ b ∈ B i, G.Adj z b → z = fn ∧ b ∉ Q i :=
      fun i z hz b hb hadj =>
        let hzn := hBuniq i z hz b hb hadj; ⟨hzn, fun hbQ => hbQ.2 (hzn ▸ hadj)⟩
    have hPadj : ∀ (i : Fin 3), ∀ a ∈ P i, G.Adj f₁ a := fun _ _ ha => ha.2
    have hQadj : ∀ (i : Fin 3), ∀ b ∈ B i, b ∉ Q i → G.Adj fn b :=
      fun _ _ hb hbn => by by_contra hcon; exact hbn ⟨hb, hcon⟩
    have hPA := complete_P_of_even_path G A B C P Q hG hH hs hDoubleSupport hf heven hfout
      hAedges hBedges hPadj hQadj hCnone
    have hQB := complete_Q_of_even_path G A B C P Q hG hH hs hPrimeSupport hf heven hfout
      hAedges hBedges hPadj hQadj hCnone
    exact biggerHyperprism_of_regroup_even_path G A B C P Q hG hH hs hPA hQB hP0 hP12 hD hf
      hfout hb₂ hfnb₂' (fun h => h.2 hfnb₂') hPadj hAedges hBedges
      (fun z hz hadj => hBuniq 2 z hz b₂ hb₂ hadj) hCnone

/-- The even attachment-path construction with its two attachment indices normalized to
zero and one. -/
private theorem evenAtZeroOne
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) → x ∉ C k)
    (xA xB : V) (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1)
    (f : List V) (hfne : f ≠ []) (hfF : ∀ v ∈ f, v ∈ F)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hleft : ∀ v ∈ f, G.Adj xA v ↔ f.head? = some v)
    (hright : ∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v)
    (hFeq : F = {v : V | v ∈ f}) (heven : Even f.length) :
    BiggerHyperprism G A B C := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨-, hFdisj, -⟩, -⟩ := id hF
  obtain ⟨f₁, fn, hf, hxAf₁, hxBfn⟩ := exists_ends_of_attachment_path hfne hfull hleft hright
  have h2 : 2 ≤ f.length := by
    have hpos := List.length_pos_of_ne_nil hfne
    rcases heven with ⟨d, hd⟩
    omega
  have hfout : ∀ z ∈ f, z ∉ hyperVerts A B C := fun z hz => hFdisj (hfF z hz)
  have hCnone := not_adj_C_of_attachments_avoid_C hfF hNoC
  obtain ⟨R₂, a₂, b₂, hR₂⟩ := exists_isRungFrom hH 2
  have hxor := adj_first_xor_adj_last_of_even_path G A B C hG hH f f₁ fn xA xB hf hfull heven
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    hxAA hxBB hfout
    (eq_first_of_adj_A hH hF hf h2 hFeq (j := 1) (k := 2) (by decide) hxBB hxBfn.symm)
    (eq_last_of_adj_B hH hF hf h2 hFeq (i := 0) (k := 2) (by decide) hxAA hxAf₁.symm)
    hCnone hR₂
  rcases hxor.1 with hf₁a₂ | hfnb₂
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 0 := by decide
    have hσ2 : σ 2 = 2 := by decide
    have hH' := isHyperprism_perm hG (isHyperprism_swap hH) σ
    have hF' := minimalNonlocalConnectedSet_perm σ (minimalNonlocalConnectedSet_swap hF)
    have hNoC' : ∀ (k : Fin 3) (x : V),
        x ∈ attachments G F
          (hyperVerts (fun r => B (σ r)) (fun r => A (σ r)) (fun r => C (σ r))) →
        x ∉ C (σ k) := fun k x hx => hNoC (σ k) x (by rwa [hyperVerts_perm, hyperVerts_swap] at hx)
    have hrevne : f.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hfne
    have hfullrev : IsPathFrom G (xB :: (f.reverse ++ [xA])) xB xA := by
      have hr := isPathFrom_reverse hfull
      simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton,
        List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append,
        List.append_assoc] using hr
    have hleftrev : ∀ v ∈ f.reverse, G.Adj xB v ↔ f.reverse.head? = some v := fun v hv => by
      rw [List.head?_reverse]
      exact hright v (List.mem_reverse.mp hv)
    have hrightrev : ∀ v ∈ f.reverse, G.Adj xA v ↔ f.reverse.getLast? = some v := fun v hv => by
      rw [List.getLast?_reverse]
      exact hleft v (List.mem_reverse.mp hv)
    have hFeqrev : F = {v : V | v ∈ f.reverse} := by
      rw [hFeq]; ext v; exact List.mem_reverse.symm
    have hlastRev : f.reverse.getLast hrevne = f₁ := by
      have hh := hf.2.1
      rw [← List.getLast?_reverse, List.getLast?_eq_some_getLast hrevne] at hh
      exact Option.some.inj hh
    have hbig := evenOrientedAtZero G (fun r => B (σ r)) (fun r => A (σ r))
      (fun r => C (σ r)) F hG hH' hF' hNoC' xB xA
      (by rw [hσ0]; exact hxBB) (by rw [hσ1]; exact hxAA) f.reverse hrevne
      (fun v hv => hfF v (List.mem_reverse.mp hv)) hfullrev hleftrev hrightrev hFeqrev
      (by rwa [List.length_reverse]) a₂ (by rw [hσ2]; exact hR₂.1) (by rw [hlastRev]; exact hf₁a₂)
    exact biggerHyperprism_swap (biggerHyperprism_perm hbig)
  · have hfnEq : fn = f.getLast hfne := by
      have h := hf.2.2
      rw [List.getLast?_eq_some_getLast hfne] at h
      exact (Option.some.inj h).symm
    exact evenOrientedAtZero G A B C F hG hH hF hNoC xA xB hxAA hxBB f hfne
      hfF hfull hleft hright hFeq heven b₂ hR₂.2.1 (by rw [← hfnEq]; exact hfnb₂)

/-- Let `G` be Berge with a hyperprism, and let `F` be a minimal connected set with nonlocal
attachments, none of them in a `C`-set. Let `x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j`, and let `f` be a
path with vertex set `F` and an even number of vertices such that `x_A`, `f`, `x_B` form a path
where `x_A` sees only the first vertex of `f` and `x_B` only the last. Then there is a bigger
hyperprism. -/
theorem biggerHyperprism_of_even_attachment_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ x ∈ attachments G F (hyperVerts A B C), ∀ k : Fin 3, x ∉ C k)
    (i j : Fin 3) (hij : i ≠ j) (xA xB : V)
    (hxAA : xA ∈ A i)
    (hxBB : xB ∈ B j)
    (hPath : ∃ f : List V,
      f ≠ [] ∧ (∀ v ∈ f, v ∈ F) ∧
      IsPathFrom G (xA :: (f ++ [xB])) xA xB ∧
      (∀ v ∈ f, G.Adj xA v ↔ f.head? = some v) ∧
      (∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) ∧
      F = {v : V | v ∈ f} ∧ Even f.length) :
    BiggerHyperprism G A B C := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨f, hfne, hfF, hfull, hleft, hright, hFeq, heven⟩ := hPath
  have hex : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl
    all_goals try { exact absurd rfl hij }
    all_goals decide
  obtain ⟨σ, hσ0, hσ1⟩ := hex
  have hH' := isHyperprism_perm hG hH σ
  have hF' := minimalNonlocalConnectedSet_perm σ hF
  have hNoC' : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F
        (hyperVerts (fun r => A (σ r)) (fun r => B (σ r)) (fun r => C (σ r))) →
      x ∉ C (σ k) := fun k x hx => hNoC x (by rwa [hyperVerts_perm] at hx) (σ k)
  have hbig := evenAtZeroOne G (fun r => A (σ r)) (fun r => B (σ r))
    (fun r => C (σ r)) F hG hH' hF' hNoC' xA xB
    (by rw [hσ0]; exact hxAA) (by rw [hσ1]; exact hxBB) f hfne hfF hfull
    hleft hright hFeq heven
  exact biggerHyperprism_perm hbig

end PaperLib.PerfectGraph
