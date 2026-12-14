/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.MajorVertex.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OddPathHoles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.OddPathSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.PathMinimality
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.Regroup
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An odd attachment path gives a two-ended extension

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set outside the hyperprism whose attachments are not local, and let
`x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j` be attachments of `F`. Suppose `F` is the vertex set of a
path `f` such that `x_A`, `f` and `x_B` form a path in which `x_A` sees only the first vertex of `f`
and `x_B` sees only the last. This file treats the case where `f` has an odd number of vertices. It
splits and regroups the strips so that the vertex set is unchanged, and then finds a path that can
be added to the first strip at both ends.

## Main results

* `exists_two_ended_extension_of_odd_path`: the regrouped hyperprism and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Any subset of a local set is local for the hyperprism. -/
private theorem local_mono
    {V : Type*} {A B C : Fin 3 → Set V} {X Y : Set V}
    (hXY : X ⊆ Y) (hY : LocalForHyperprism A B C Y) : LocalForHyperprism A B C X := by
  rcases hY with h | h | h | h | h
  · exact Or.inl (hXY.trans h)
  · exact Or.inr (Or.inl (hXY.trans h))
  · exact Or.inr (Or.inr (Or.inl (hXY.trans h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hXY.trans h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY.trans h))))

/-- Package a hyperprism with the same vertex set and an outside path `f` from `f₁` to `fₙ` as a
two-ended extension where `f` itself becomes the new row-zero rung. -/
private theorem package_two_ended_extension
    {V : Type*}
    (G : SimpleGraph V) (A B C A₀ B₀ C₀ : Fin 3 → Set V)
    {f : List V} {f₁ fn : V}
    (hH₀ : IsHyperprism G A₀ B₀ C₀)
    (hverts : hyperVerts A₀ B₀ C₀ = hyperVerts A B C)
    (hf : IsPathFrom G f f₁ fn) (hne : f₁ ≠ fn)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hu : ∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A₀ k, G.Adj f₁ a)
    (hv : ∀ (k : Fin 3), k ≠ 0 → ∀ b ∈ B₀ k, G.Adj fn b)
    (hcr : ∀ z ∈ f, ∀ (k : Fin 3), k ≠ 0 → ∀ y ∈ A₀ k ∪ B₀ k ∪ C₀ k, G.Adj z y →
      (z = f₁ ∧ y ∈ A₀ k) ∨ (z = fn ∧ y ∈ B₀ k)) :
    ∃ (A' B' C' : Fin 3 → Set V) (p : List V) (u v : V),
      IsHyperprism G A' B' C' ∧
      hyperVerts A' B' C' = hyperVerts A B C ∧
      u ∈ p ∧ v ∈ p ∧ u ≠ v ∧ p.Nodup ∧
      (∀ z ∈ p, z ∉ hyperVerts A' B' C') ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A' k, G.Adj u a) ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ b ∈ B' k, G.Adj v b) ∧
      (∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
        ∀ y ∈ A' k ∪ B' k ∪ C' k, G.Adj z y →
          (z = u ∧ y ∈ A' k) ∨ (z = v ∧ y ∈ B' k)) ∧
      (let A'' := fun k : Fin 3 => if k = 0 then A' k ∪ {u} else A' k
       let B'' := fun k : Fin 3 => if k = 0 then B' k ∪ {v} else B' k
       let C'' := fun k : Fin 3 => if k = 0 then
         C' k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C' k
       ∃ q : List V, IsRungOfHyperprism G A'' B'' C'' 0 q ∧ ∀ z ∈ p, z ∈ q) := by
  refine ⟨A₀, B₀, C₀, f, f₁, fn, hH₀, hverts, mem_of_head?_eq_some hf.2.1,
    mem_of_getLast?_eq_some hf.2.2, hne, hf.1.nodup, ?_, hu, hv, hcr, ?_⟩
  · intro z hz
    rw [hverts]
    exact hfout z hz
  · dsimp only
    refine ⟨f, ⟨f₁, fn, ?_, ?_, hf, ?_⟩, fun z hz => hz⟩
    · simp only [↓reduceIte, Set.mem_union]; exact Or.inr rfl
    · simp only [↓reduceIte, Set.mem_union]; exact Or.inr rfl
    · intro w hw
      rw [mem_interior_iff_of_pathFrom hf] at hw
      simp only [↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
      exact Or.inr ⟨hw.1, hw.2.1, hw.2.2⟩

/-- In a Berge graph with no nondegenerate `K₄` appearance and no balanced skew partition, an odd
attachment path with neighbours in `A 0`, `A 1`, `B 0`, and `B 1` has at least two vertices. -/
private theorem two_le_length_of_odd_attachment_path
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn xA xB b₀ a₁ za zb : V} {R₀ R₁ : List V}
    (hf : IsPathFrom G f f₁ fn)
    (hR₀ : IsRungFrom G A B C 0 R₀ xA b₀) (hR₁ : IsRungFrom G A B C 1 R₁ a₁ xB)
    (hxAf₁ : G.Adj xA f₁) (hxBfn : G.Adj xB fn)
    (hzaf : za ∈ f) (hzaa : G.Adj za a₁) (hzbf : zb ∈ f) (hzbb : G.Adj zb b₀) :
    2 ≤ f.length := by
  have ⟨_, _, _, _, hAA, hBB, _, _, _, _⟩ := hH
  have hxAA : xA ∈ A 0 := hR₀.1
  have hb₀ : b₀ ∈ B 0 := hR₀.2.1
  have ha₁ : a₁ ∈ A 1 := hR₁.1
  have hxBB : xB ∈ B 1 := hR₁.2.1
  by_contra hcon
  have hlen1 : f.length = 1 := by
    have := path_length_pos hf.1
    omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen1
  have hcf₁ : c = f₁ := by
    simpa only [List.head?_cons, Option.some.injEq] using hf.2.1
  have hcfn : c = fn := by
    simpa only [List.getLast?_singleton, Option.some.injEq] using hf.2.2
  have hzac : za = c := List.mem_singleton.mp hzaf
  have hzbc : zb = c := List.mem_singleton.mp hzbf
  obtain ⟨R₂, a₂, b₂, hR₂⟩ := exists_isRungFrom hH 2
  let aa : Fin 3 → V := ![xA, a₁, a₂]
  let bb : Fin 3 → V := ![b₀, xB, b₂]
  let RR : Fin 3 → List V := ![R₀, R₁, R₂]
  have hRall : ∀ i : Fin 3, IsRungFrom G A B C i (RR i) (aa i) (bb i) := by
    intro i
    fin_cases i
    · exact hR₀
    · exact hR₁
    · exact hR₂
  have hprism : IsEvenPrism G aa bb (RR 0) (RR 1) (RR 2) := rungs_isEvenPrism hG hH hRall
  have hxAne : xA ≠ a₁ := fun h => Set.disjoint_left.mp (hAA 0 1 (by decide)) hxAA (h ▸ ha₁)
  have hb₀ne : b₀ ≠ xB := fun h => Set.disjoint_left.mp (hBB 0 1 (by decide)) hb₀ (h ▸ hxBB)
  have hmajor : MajorForPrism G aa bb c := by
    constructor
    · have hsub : ({xA, a₁} : Set V) ⊆ ({aa 0, aa 1, aa 2} : Set V) ∩ G.neighborSet c := by
        rintro x (rfl | rfl)
        · exact ⟨Or.inl rfl, hcf₁ ▸ hxAf₁.symm⟩
        · exact ⟨Or.inr (Or.inl rfl), hzac ▸ hzaa⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair hxAne] at this
    · have hsub : ({b₀, xB} : Set V) ⊆ ({bb 0, bb 1, bb 2} : Set V) ∩ G.neighborSet c := by
        rintro x (rfl | rfl)
        · exact ⟨Or.inl rfl, hzbc ▸ hzbb⟩
        · exact ⟨Or.inr (Or.inl rfl), hcfn ▸ hxBfn.symm⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair hb₀ne] at this
  exact hNoBalanced
    (balancedSkewPartition_of_major_evenPrism G hG hK4 aa bb (RR 0) (RR 1) (RR 2) c hprism hmajor)

/-- Minimality and odd-path parity force `f₁` to see `a₁ ∈ A 1` and `fₙ` to see `b₀ ∈ B 0`. -/
private theorem adj_first_and_last_of_odd_path
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C : Fin 3 → Set V} {F : Set V}
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hF : MinimalNonlocalConnectedSet G A B C F)
    {f : List V} {f₁ fn xB b₀ a₁ za zb : V}
    (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length) (h2 : 2 ≤ f.length)
    (hFeq : F = {v : V | v ∈ f}) (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (ha₁ : a₁ ∈ A 1) (hb₀ : b₀ ∈ B 0) (hxBB : xB ∈ B 1)
    (hxBfn : G.Adj xB fn) (hright' : ∀ z ∈ f, G.Adj xB z → z = fn)
    (hzaf : za ∈ f) (hzaa : G.Adj za a₁) (hzbf : zb ∈ f) (hzbb : G.Adj zb b₀) :
    G.Adj f₁ a₁ ∧ G.Adj fn b₀ := by
  have hf₁ne : f₁ ≠ fn := isPathFrom_ends_ne hf (by simp only [pathLength]; omega)
  have hpairF₁ : ∀ w w' : V, w ∈ f → G.Adj w a₁ → w' ∈ f → G.Adj w' b₀ → w = f₁ ∨ w' = f₁ := by
    intro w w' hw hwa hw' hw'b
    by_contra hcon
    push Not at hcon
    refine not_local_pair hH (by decide : (1 : Fin 3) ≠ 0)
      ha₁ hb₀ (local_mono ?_ (local_attachments_diff_first hF hf h2 hFeq))
    rintro y (rfl | rfl)
    · exact ⟨mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inl ha₁)⟩, w,
        ⟨hFeq.symm ▸ hw, Set.notMem_singleton_iff.mpr hcon.1⟩, hwa.symm⟩
    · exact ⟨mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inr hb₀)⟩, w',
        ⟨hFeq.symm ▸ hw', Set.notMem_singleton_iff.mpr hcon.2⟩, hw'b.symm⟩
  have hpairFn : ∀ w w' : V, w ∈ f → G.Adj w a₁ → w' ∈ f → G.Adj w' b₀ → w = fn ∨ w' = fn := by
    intro w w' hw hwa hw' hw'b
    by_contra hcon
    push Not at hcon
    refine not_local_pair hH (by decide : (1 : Fin 3) ≠ 0)
      ha₁ hb₀ (local_mono ?_ (local_attachments_diff_last hF hf h2 hFeq))
    rintro y (rfl | rfl)
    · exact ⟨mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inl ha₁)⟩, w,
        ⟨hFeq.symm ▸ hw, Set.notMem_singleton_iff.mpr hcon.1⟩, hwa.symm⟩
    · exact ⟨mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inr hb₀)⟩, w',
        ⟨hFeq.symm ▸ hw', Set.notMem_singleton_iff.mpr hcon.2⟩, hw'b.symm⟩
  rcases hpairF₁ za zb hzaf hzaa hzbf hzbb with hza | hzb
  · rcases hpairFn za zb hzaf hzaa hzbf hzbb with hza' | hzb'
    · exact absurd (hza ▸ hza' : f₁ = fn) hf₁ne
    · exact ⟨hza ▸ hzaa, hzb' ▸ hzbb⟩
  · exfalso
    rcases hpairFn za zb hzaf hzaa hzbf hzbb with hza' | hzb'
    · have hb₀only : ∀ z ∈ f, G.Adj z b₀ → z = f₁ := by
        intro z hz hadj
        by_contra hzne
        refine not_local_pair hH (by decide : (1 : Fin 3) ≠ 0)
          ha₁ hb₀ (local_mono ?_ (local_attachments_diff_first hF hf h2 hFeq))
        rintro y (rfl | rfl)
        · exact ⟨mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inl ha₁)⟩, za,
            ⟨hFeq.symm ▸ hzaf, Set.notMem_singleton_iff.mpr (hza' ▸ hf₁ne.symm)⟩, hzaa.symm⟩
        · exact ⟨mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inr hb₀)⟩, z,
            ⟨hFeq.symm ▸ hz, Set.notMem_singleton_iff.mpr hzne⟩, hadj.symm⟩
      exact false_of_odd_path_seeing_two_B hG hH hf hodd h2 hfout (by decide : (0 : Fin 3) ≠ 1)
        hb₀ hxBB (hzb ▸ hzbb) hxBfn.symm hb₀only (fun z hz hadj => hright' z hz hadj.symm)
    · exact absurd (hzb ▸ hzb' : f₁ = fn) hf₁ne

/-- Each regrouped row lies inside the union of the corresponding original sets. -/
private theorem regroup_subsets_union3
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hs : IsRungSplit G A B C P Q) (r : Fin 3) :
    regroupA A P r ⊆ A 0 ∪ A 1 ∪ A 2 ∧
    regroupB B Q r ⊆ B 0 ∪ B 1 ∪ B 2 ∧
    regroupC G A B C P Q r ⊆ C 0 ∪ C 1 ∪ C 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases fin3_cases r with rfl | rfl | rfl
    · simp only [regroupA, ↓reduceIte] at hx
      exact mem_union3_of 0 (hs.P_subset_A 0 hx)
    · simp only [regroupA, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
      rcases hx with hh | hh
      · exact mem_union3_of 1 (hs.P_subset_A 1 hh)
      · exact mem_union3_of 2 (hs.P_subset_A 2 hh)
    · simp only [regroupA, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hx
      rcases hx with (hh | hh) | hh
      · exact mem_union3_of 0 hh.1
      · exact mem_union3_of 1 hh.1
      · exact mem_union3_of 2 hh.1
  · intro x hx
    rcases fin3_cases r with rfl | rfl | rfl
    · simp only [regroupB, ↓reduceIte] at hx
      exact mem_union3_of 0 (hs.Q_subset_B 0 hx)
    · simp only [regroupB, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
      rcases hx with hh | hh
      · exact mem_union3_of 1 (hs.Q_subset_B 1 hh)
      · exact mem_union3_of 2 (hs.Q_subset_B 2 hh)
    · simp only [regroupB, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hx
      rcases hx with (hh | hh) | hh
      · exact mem_union3_of 0 hh.1
      · exact mem_union3_of 1 hh.1
      · exact mem_union3_of 2 hh.1
  · intro x hx
    rcases fin3_cases r with rfl | rfl | rfl
    · simp only [regroupC, ↓reduceIte] at hx
      exact mem_union3_of 0 (primeRungInteriors_subset 0 hx)
    · simp only [regroupC, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
      rcases hx with hh | hh
      · exact mem_union3_of 1 (primeRungInteriors_subset 1 hh)
      · exact mem_union3_of 2 (primeRungInteriors_subset 2 hh)
    · simp only [regroupC, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hx
      rcases hx with (hh | hh) | hh
      · exact mem_union3_of 0 (otherRungInteriors_subset 0 hh)
      · exact mem_union3_of 1 (otherRungInteriors_subset 1 hh)
      · exact mem_union3_of 2 (otherRungInteriors_subset 2 hh)

/-- When no strip has the other two `A`-sets completely seen by `f₁`, splitting and regrouping
yields two-ended extension data. -/
private theorem two_ended_extension_of_regroup
    {V : Type*}
    {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {f : List V} {f₁ fn xA a₁ b₀ xB : V}
    (hf : IsPathFrom G f f₁ fn) (hodd : Odd f.length) (hf₁ne : f₁ ≠ fn)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁)
    (hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn)
    (hCnone : ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c)
    (hxnor : ∀ (m : Fin 3) (R : List V) (a b : V),
      IsRungFrom G A B C m R a b → (G.Adj f₁ a ↔ G.Adj fn b))
    (hxAP : xA ∈ {a ∈ A 0 | G.Adj f₁ a}) (ha₁P : a₁ ∈ {a ∈ A 1 | G.Adj f₁ a})
    (hb₀Q : b₀ ∈ {b ∈ B 0 | G.Adj fn b}) (hxBQ : xB ∈ {b ∈ B 1 | G.Adj fn b})
    (hAsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (A j \ {a ∈ A j | G.Adj f₁ a}).Nonempty) :
    ∃ (A₀ B₀ C₀ : Fin 3 → Set V) (p : List V) (u v : V),
      IsHyperprism G A₀ B₀ C₀ ∧
      hyperVerts A₀ B₀ C₀ = hyperVerts A B C ∧
      u ∈ p ∧ v ∈ p ∧ u ≠ v ∧ p.Nodup ∧
      (∀ z ∈ p, z ∉ hyperVerts A₀ B₀ C₀) ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A₀ k, G.Adj u a) ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ b ∈ B₀ k, G.Adj v b) ∧
      (∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
        ∀ y ∈ A₀ k ∪ B₀ k ∪ C₀ k, G.Adj z y →
          (z = u ∧ y ∈ A₀ k) ∨ (z = v ∧ y ∈ B₀ k)) ∧
      (let A' := fun k : Fin 3 => if k = 0 then A₀ k ∪ {u} else A₀ k
       let B' := fun k : Fin 3 => if k = 0 then B₀ k ∪ {v} else B₀ k
       let C' := fun k : Fin 3 => if k = 0 then
         C₀ k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C₀ k
       ∃ q : List V, IsRungOfHyperprism G A' B' C' 0 q ∧ ∀ z ∈ p, z ∈ q) := by
  let P : Fin 3 → Set V := fun k => {a ∈ A k | G.Adj f₁ a}
  let Q : Fin 3 → Set V := fun k => {b ∈ B k | G.Adj fn b}
  have hs : IsRungSplit G A B C P Q := by
    refine ⟨fun _ _ ha => ha.1, fun _ _ hb => hb.1, ?_⟩
    intro m R a b hR
    by_cases hadj : G.Adj f₁ a
    · exact Or.inl ⟨⟨hR.1, hadj⟩, ⟨hR.2.1, (hxnor m R a b hR).mp hadj⟩⟩
    · exact Or.inr ⟨fun h => hadj h.2, fun h => hadj ((hxnor m R a b hR).mpr h.2)⟩
  have hPsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (P j).Nonempty := fun i => by
    by_cases hi : i = 0
    · exact ⟨1, by subst hi; decide, a₁, ha₁P⟩
    · exact ⟨0, Ne.symm hi, xA, hxAP⟩
  have hQsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (Q j).Nonempty := fun i => by
    by_cases hi : i = 0
    · exact ⟨1, by subst hi; decide, xB, hxBQ⟩
    · exact ⟨0, Ne.symm hi, b₀, hb₀Q⟩
  have hBsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (B j \ Q j).Nonempty := fun i => by
    obtain ⟨j, hj, a, ha, hna⟩ := hAsupp i
    obtain ⟨R, b, hR⟩ := exists_rung_from_A hH j ha
    exact ⟨j, hj, b, hR.2.1, fun hbQ => hna ⟨ha, (hxnor j R a b hR).mpr hbQ.2⟩⟩
  obtain ⟨hPA, hQB⟩ := complete_split_of_odd_path hG hH hs hAsupp hBsupp hPsupp hQsupp hf hodd
    hfout (fun i z hz a ha hadj => let h := hAuniq i z hz a ha hadj; ⟨h, ha, h ▸ hadj⟩)
    (fun i z hz b hb hadj => let h := hBuniq i z hz b hb hadj; ⟨h, hb, h ▸ hadj⟩)
    (fun _ _ ha => ha.2) (fun _ _ hb => hb.2) hCnone
  have hD : ((A 0 \ P 0) ∪ (A 1 \ P 1) ∪ (A 2 \ P 2)).Nonempty := by
    obtain ⟨j, -, a, ha⟩ := hAsupp 0
    exact ⟨a, mem_union3_of (f := fun k => A k \ P k) j ha⟩
  have hHreg := isHyperprism_regroup G A B C P Q hG hH hs hPA hQB ⟨xA, hxAP⟩ ⟨a₁, Or.inl ha₁P⟩ hD
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  refine package_two_ended_extension G A B C
    (fun k => regroupA A P (σ k)) (fun k => regroupB B Q (σ k))
    (fun k => regroupC G A B C P Q (σ k))
    (isHyperprism_perm hG hHreg σ)
    (by rw [hyperVerts_perm]; exact hyperVerts_regroup hH hs) hf hf₁ne hfout ?_ ?_ ?_
  · intro k hk a ha
    fin_cases k
    · exact absurd rfl hk
    · simp only [regroupA] at ha
      exact ha.elim (·.2) (·.2)
    · simp only [regroupA] at ha
      exact ha.2
  · intro k hk b hb
    fin_cases k
    · exact absurd rfl hk
    · simp only [regroupB] at hb
      exact hb.elim (·.2) (·.2)
    · simp only [regroupB] at hb
      exact hb.2
  · intro z hz k _ y hy hadj
    obtain ⟨hsubA, hsubB, hsubC⟩ := regroup_subsets_union3 hs (σ k)
    rcases hy with (hyD | hyE) | hyK
    · obtain ⟨m, hm⟩ := mem_union3.mp (hsubA hyD)
      exact Or.inl ⟨hAuniq m z hz y hm hadj, hyD⟩
    · obtain ⟨m, hm⟩ := mem_union3.mp (hsubB hyE)
      exact Or.inr ⟨hBuniq m z hz y hm hadj, hyE⟩
    · obtain ⟨m, hm⟩ := mem_union3.mp (hsubC hyK)
      exact absurd hadj (hCnone z hz m y hm)

/-- Let `G` be Berge with no nondegenerate appearance of `K₄` and no balanced skew partition, and
let `F` be a minimal connected set with nonlocal attachments, none in a `C`-set. Let `f` be a path
with vertex set `F` and an odd number of vertices, joining `x_A ∈ A₀` and `x_B ∈ B₁` as above. Then
there are a hyperprism with the same vertex set and a path `p` with vertices `u ≠ v` that satisfy
the hypotheses of `biggerHyperprism_of_two_ended_extension`. -/
theorem exists_two_ended_extension_of_odd_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C : Fin 3 → Set V) (F : Set V)
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hNoC : ∀ (k : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) → x ∉ C k)
    {xA xB : V} (hxAA : xA ∈ A 0) (hxBB : xB ∈ B 1)
    (f : List V) (hfne : f ≠ []) (hfF : ∀ v ∈ f, v ∈ F)
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hleft : ∀ v ∈ f, G.Adj xA v ↔ f.head? = some v)
    (hright : ∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v)
    (hFeq : F = {v : V | v ∈ f}) (hodd : Odd f.length) :
    ∃ (A₀ B₀ C₀ : Fin 3 → Set V) (p : List V) (u v : V),
      IsHyperprism G A₀ B₀ C₀ ∧
      hyperVerts A₀ B₀ C₀ = hyperVerts A B C ∧
      u ∈ p ∧ v ∈ p ∧ u ≠ v ∧ p.Nodup ∧
      (∀ z ∈ p, z ∉ hyperVerts A₀ B₀ C₀) ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A₀ k, G.Adj u a) ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ b ∈ B₀ k, G.Adj v b) ∧
      (∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
        ∀ y ∈ A₀ k ∪ B₀ k ∪ C₀ k, G.Adj z y →
          (z = u ∧ y ∈ A₀ k) ∨ (z = v ∧ y ∈ B₀ k)) ∧
      (let A' := fun k : Fin 3 => if k = 0 then A₀ k ∪ {u} else A₀ k
       let B' := fun k : Fin 3 => if k = 0 then B₀ k ∪ {v} else B₀ k
       let C' := fun k : Fin 3 => if k = 0 then
         C₀ k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C₀ k
       ∃ q : List V, IsRungOfHyperprism G A' B' C' 0 q ∧ ∀ z ∈ p, z ∈ q) := by
  have ⟨⟨_, hFdisj, _⟩, _⟩ := hF
  obtain ⟨f₁, fn, hf, hxAf₁, hxBfn⟩ := exists_ends_of_attachment_path hfne hfull hleft hright
  have hfout : ∀ z ∈ f, z ∉ hyperVerts A B C := fun z hz => hFdisj (hfF z hz)
  have hCnone := not_adj_C_of_attachments_avoid_C hfF hNoC
  have hleft' : ∀ z ∈ f, G.Adj xA z → z = f₁ := fun z hz hadj => by
    have h := (hleft z hz).mp hadj
    rw [hf.2.1] at h
    exact (Option.some_injective _ h).symm
  have hright' : ∀ z ∈ f, G.Adj xB z → z = fn := fun z hz hadj => by
    have h := (hright z hz).mp hadj
    rw [hf.2.2] at h
    exact (Option.some_injective _ h).symm
  obtain ⟨R₀, b₀, hR₀⟩ := exists_rung_from_A hH 0 hxAA
  obtain ⟨R₁, a₁, hR₁⟩ := exists_rung_from_B hH 1 hxBB
  have hb₀ : b₀ ∈ B 0 := hR₀.2.1
  have ha₁ : a₁ ∈ A 1 := hR₁.1
  obtain ⟨zb, hzbf, hzbb⟩ := exists_adj_B_end_of_odd_path hG hH hf hodd hfout
    (by decide : (0 : Fin 3) ≠ 1) hxAA hxBB hR₀ hxAf₁ hxBfn.symm hleft' hright' hCnone
  obtain ⟨za, hzaf, hzaa⟩ := exists_adj_A_end_of_odd_path hG hH hf hodd hfout
    (by decide : (0 : Fin 3) ≠ 1) hxAA hxBB hR₁ hxAf₁ hxBfn.symm hleft' hright' hCnone
  have h2 := two_le_length_of_odd_attachment_path hG hK4 hNoBalanced hH hf hR₀ hR₁ hxAf₁ hxBfn
    hzaf hzaa hzbf hzbb
  have hf₁ne : f₁ ≠ fn := isPathFrom_ends_ne hf (by simp only [pathLength]; omega)
  obtain ⟨hf₁a₁, hfnb₀⟩ := adj_first_and_last_of_odd_path hG hH hF hf hodd h2 hFeq hfout ha₁ hb₀
    hxBB hxBfn hright' hzaf hzaa hzbf hzbb
  have hf₁xA : G.Adj f₁ xA := hxAf₁.symm
  have hfnxB : G.Adj fn xB := hxBfn.symm
  have hAuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁ := fun k => by
    by_cases hk : k = 1
    · subst hk
      exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 0) (k := 1) (by decide) hb₀ hfnb₀
    · exact eq_first_of_adj_A hH hF hf h2 hFeq (j := 1) (k := k) hk hxBB hfnxB
  have hBuniq : ∀ (k : Fin 3), ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn := fun k => by
    by_cases hk : k = 0
    · subst hk
      exact eq_last_of_adj_B hH hF hf h2 hFeq (i := 1) (k := 0) (by decide) ha₁ hf₁a₁
    · exact eq_last_of_adj_B hH hF hf h2 hFeq (i := 0) (k := k) (Ne.symm hk) hxAA hf₁xA
  have hxnor : ∀ (m : Fin 3) (R : List V) (a b : V),
      IsRungFrom G A B C m R a b → (G.Adj f₁ a ↔ G.Adj fn b) := fun m R a b hR => by
    by_cases hm : m = 0
    · exact adj_first_iff_adj_last_of_odd_path hG hH hf hodd hfout hAuniq hBuniq hCnone hR
        (by subst hm; decide) ha₁ hxBB hf₁a₁ hfnxB
    · exact adj_first_iff_adj_last_of_odd_path hG hH hf hodd hfout hAuniq hBuniq hCnone hR
        (Ne.symm hm) hxAA hb₀ hf₁xA hfnb₀
  by_cases hcase : ∃ r : Fin 3, ∀ k : Fin 3, k ≠ r → A k ⊆ {a ∈ A k | G.Adj f₁ a}
  · obtain ⟨r, hr⟩ := hcase
    have hrQ : ∀ k : Fin 3, k ≠ r → B k ⊆ {b ∈ B k | G.Adj fn b} := fun k hk b hb => by
      obtain ⟨R, a, hR⟩ := exists_rung_from_B hH k hb
      exact ⟨hb, (hxnor k R a b hR).mp (hr k hk hR.1).2⟩
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 r
    have hσ0 : σ 0 = r := Equiv.swap_apply_left 0 r
    have hσne : ∀ k : Fin 3, k ≠ 0 → σ k ≠ r := fun k hk h => hk (σ.injective (h.trans hσ0.symm))
    refine package_two_ended_extension G A B C
      (fun k => A (σ k)) (fun k => B (σ k)) (fun k => C (σ k))
      (isHyperprism_perm hG hH σ) (hyperVerts_perm A B C σ) hf hf₁ne hfout
      (fun k hk a ha => (hr (σ k) (hσne k hk) ha).2)
      (fun k hk b hb => (hrQ (σ k) (hσne k hk) hb).2) ?_
    intro z hz k _ y hy hadj
    rcases hy with (hyA | hyB) | hyC
    · exact Or.inl ⟨hAuniq (σ k) z hz y hyA hadj, hyA⟩
    · exact Or.inr ⟨hBuniq (σ k) z hz y hyB hadj, hyB⟩
    · exact absurd hadj (hCnone z hz (σ k) y hyC)
  · push Not at hcase
    have hAsupp : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (A j \ {a ∈ A j | G.Adj f₁ a}).Nonempty := by
      intro i
      obtain ⟨j, hj, hsub⟩ := hcase i
      obtain ⟨a, ha, hna⟩ := Set.not_subset.mp hsub
      exact ⟨j, hj, a, ha, hna⟩
    exact two_ended_extension_of_regroup hG hH hf hodd hf₁ne hfout hAuniq hBuniq hCnone hxnor
      ⟨hxAA, hf₁xA⟩ ⟨ha₁, hf₁a₁⟩ ⟨hb₀, hfnb₀⟩ ⟨hxBB, hfnxB⟩ hAsupp

end PaperLib.PerfectGraph
