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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.MajorVertex.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Enlargement.InteriorPrismCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar

/-!
# An interior attachment gives a path extension

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file treats a minimal connected set with nonlocal attachments, one of which lies in some `Cᵢ`.
After permuting the strips, and possibly exchanging `A` and `B`, it finds a path that can be added
to the first strip as in the one-ended extension.

## Main definitions

* `PathExtensionData`: a path that can be added to the first strip

## Main results

* `exists_pathExtensionData_of_interior_attachment`: the path, after relabelling

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-- There are a path `p` outside the hyperprism and a vertex `u ∈ p` complete to `A₁ ∪ A₂`, such
that the only edges from `p` to `S₁ ∪ S₂` go from `u` to the `A`-sets, and after adding `u` to `A₀`
and the rest of `p` to `C₀` some new rung contains `p`. -/
@[expose] def PathExtensionData (G : SimpleGraph V) (A B C : Fin 3 → Set V) : Prop :=
  ∃ (p : List V) (u : V),
    u ∈ p ∧ p.Nodup ∧
    (∀ z ∈ p, z ∉ hyperVerts A B C) ∧
    (∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A k, G.Adj u a) ∧
    (∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
      ∀ y ∈ A k ∪ B k ∪ C k, G.Adj z y → z = u ∧ y ∈ A k) ∧
    (let A' := fun k : Fin 3 => if k = 0 then A k ∪ {u} else A k
     let C' := fun k : Fin 3 =>
       if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
     ∃ q : List V, IsRungOfHyperprism G A' B C' 0 q ∧ ∀ z ∈ p, z ∈ q)

/-- When an interior attachment lies in `C 0` and another attachment lies in strip `1`, we get
path-extension data for `(A, B, C)` or `(B, A, C)`. -/
private theorem pathExtensionData_zero_one [Finite V] {F : Set V}
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {x₁ x₂ : V}
    (hx₁ : x₁ ∈ attachments G F (hyperVerts A B C)) (hx₁C : x₁ ∈ C 0)
    (hx₂ : x₂ ∈ attachments G F (hyperVerts A B C)) (hx₂S : x₂ ∈ A 1 ∪ B 1 ∪ C 1) :
    PathExtensionData G A B C ∨ PathExtensionData G B A C := by
  have ⟨⟨hFconn, hFdisj, _⟩, _⟩ := hF
  obtain ⟨P0, α0, β0, hP0, hx₁P0⟩ := exists_isRungFrom_mem hH 0 (Or.inr hx₁C)
  obtain ⟨P1, α1, β1, hP1, hx₂P1⟩ := exists_isRungFrom_mem hH 1 hx₂S
  obtain ⟨P2, α2, β2, hP2⟩ := exists_isRungFrom hH 2
  set R : Fin 3 → List V := ![P0, P1, P2]
  set a : Fin 3 → V := ![α0, α1, α2]
  set b : Fin 3 → V := ![β0, β1, β2]
  have hR : ∀ i : Fin 3, IsRungFrom G A B C i (R i) (a i) (b i) := by
    intro i
    fin_cases i
    · exact hP0
    · exact hP1
    · exact hP2
  have hx₁int : x₁ ∈ interior (R 0) := mem_interior_of_mem_C hH hP0 hx₁P0 hx₁C
  have hFout : F ⊆ (prismVerts R)ᶜ := by
    intro v hv hvK
    refine hFdisj hv ?_
    rcases mem_prismVerts.mp hvK with h | h | h
    · exact rung_subset_hyperVerts (hR 0) v h
    · exact rung_subset_hyperVerts (hR 1) v h
    · exact rung_subset_hyperVerts (hR 2) v h
  have hEven : IsEvenPrism G a b (R 0) (R 1) (R 2) := rungs_isEvenPrism hG hH hR
  have hmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v := by
    intro v _ hv
    exact hNoBalanced (balancedSkewPartition_of_major_evenPrism G hG hK4 a b
      (R 0) (R 1) (R 2) v hEven hv)
  have hx₁K : IsAttachment G F (prismVerts R) x₁ :=
    ⟨mem_prismVerts.mpr (Or.inl hx₁P0), hx₁.2⟩
  have hx₂K : IsAttachment G F (prismVerts R) x₂ :=
    ⟨mem_prismVerts.mpr (Or.inr (Or.inl hx₂P1)), hx₂.2⟩
  have hx₂R0 : x₂ ∉ R 0 :=
    rung_disj hH (by decide : (1 : Fin 3) ≠ 0) (hR 1) (hR 0) x₂ hx₂P1
  obtain ⟨f, f₁, fn, hf, hfF, hcase⟩ :=
    exists_path_of_interior_attachment G hG hK4 a b R (prismVerts R) F
      (rungs_formPrism hH hR) rfl hFout hFconn hmaj x₁ x₂ hx₁K hx₁int hx₂K hx₂R0
  rcases hcase with hAcase | hBcase
  · exact Or.inl (exists_path_extension_of_attachmentAForm hG hK4 hNoBalanced hH hF hR hx₁.2 hx₁int
      hf hfF hAcase)
  · refine Or.inr (exists_path_extension_of_attachmentAForm hG hK4 hNoBalanced
      (isHyperprism_swap hH) (minimalNonlocalConnectedSet_swap hF)
      (R := fun i => (R i).reverse) (a := b) (b := a) ?_ hx₁.2 ?_ hf hfF ?_)
    · intro i
      obtain ⟨haA, hbB, hRpath, hRint⟩ := hR i
      exact ⟨hbB, haA, isPathFrom_reverse hRpath, fun w hw => hRint w (mem_interior_reverse.mp hw)⟩
    · exact mem_interior_reverse.mpr hx₁int
    · obtain ⟨hb1, hb2, ⟨y, hyR, hyne, hfny⟩, honly⟩ := hBcase
      refine ⟨hb1, hb2, ⟨y, List.mem_reverse.mpr hyR, hyne, hfny⟩, ?_⟩
      intro x hx k hk hkne hadj
      have hk' : k ∈ prismVerts R := by
        rcases mem_prismVerts.mp hk with h | h | h
        · exact mem_prismVerts.mpr (Or.inl (List.mem_reverse.mp h))
        · exact mem_prismVerts.mpr (Or.inr (Or.inl (List.mem_reverse.mp h)))
        · exact mem_prismVerts.mpr (Or.inr (Or.inr (List.mem_reverse.mp h)))
      rcases honly x hx k hk' hkne hadj with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, List.mem_reverse.mpr h.2⟩

/-- Let `G` be Berge with no nondegenerate appearance of `K₄` and no balanced skew partition. If a
minimal connected set with nonlocal attachments has an attachment in some `Cᵢ`, then for some
permutation of the strips, applied to `(A, B, C)` or to `(B, A, C)`, there is a path as in
`PathExtensionData`. -/
theorem exists_pathExtensionData_of_interior_attachment [Finite V] {F : Set V}
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    (hInterior : ∃ (i : Fin 3) (x : V),
      x ∈ attachments G F (hyperVerts A B C) ∧ x ∈ C i) :
    (∃ σ : Equiv.Perm (Fin 3),
      PathExtensionData G (fun k => A (σ k)) (fun k => B (σ k)) (fun k => C (σ k))) ∨
    (∃ σ : Equiv.Perm (Fin 3),
      PathExtensionData G (fun k => B (σ k)) (fun k => A (σ k)) (fun k => C (σ k))) := by
  have ⟨⟨_, _, hFnonloc⟩, _⟩ := hF
  obtain ⟨i, x₁, hx₁att, hx₁C⟩ := hInterior
  have hnotS : ¬ (attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i) := by
    intro h
    refine hFnonloc ?_
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨x₂, hx₂att, hx₂S⟩ := Set.not_subset.mp hnotS
  obtain ⟨j, hj⟩ := mem_hyperVerts_iff.mp hx₂att.1
  have hji : j ≠ i := by rintro rfl; exact hx₂S hj
  have hperm : ∀ i j : Fin 3, j ≠ i → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, hσ0, hσ1⟩ := hperm i j hji
  have hH' := isHyperprism_perm hG hH σ
  have hF' := minimalNonlocalConnectedSet_perm σ hF
  have hVerts : hyperVerts (fun k => A (σ k)) (fun k => B (σ k)) (fun k => C (σ k))
      = hyperVerts A B C := hyperVerts_perm A B C σ
  have hx₁att' : x₁ ∈ attachments G F
      (hyperVerts (fun k => A (σ k)) (fun k => B (σ k)) (fun k => C (σ k))) := by
    rw [hVerts]; exact hx₁att
  have hx₂att' : x₂ ∈ attachments G F
      (hyperVerts (fun k => A (σ k)) (fun k => B (σ k)) (fun k => C (σ k))) := by
    rw [hVerts]; exact hx₂att
  have hx₁C' : x₁ ∈ (fun k => C (σ k)) 0 := by dsimp only; rw [hσ0]; exact hx₁C
  have hx₂S' : x₂ ∈ (fun k => A (σ k)) 1 ∪ (fun k => B (σ k)) 1 ∪ (fun k => C (σ k)) 1 := by
    dsimp only; rw [hσ1]; exact hj
  rcases pathExtensionData_zero_one hG hK4 hNoBalanced hH' hF' hx₁att' hx₁C' hx₂att' hx₂S' with
    h | h
  · exact Or.inl ⟨σ, h⟩
  · exact Or.inr ⟨σ, h⟩

end PaperLib.PerfectGraph
