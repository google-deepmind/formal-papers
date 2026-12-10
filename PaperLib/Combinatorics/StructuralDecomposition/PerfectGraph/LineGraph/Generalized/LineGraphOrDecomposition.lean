/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.ComponentAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.DisjointStripEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.IntersectingStripEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.MajorSaturation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.MaximalStripSystem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.NoMajorVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.SelectedStrip
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.EnlargementRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.FromAppearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.SelectedStripSeparation
import Mathlib.Tactic.TypeStar

/-!
# Berge graphs containing a large line graph

This file proves the main result about appearances of line graphs. If `L(J)` appears in a Berge
graph `G` for a 3-connected `J`, and no `J`-enlargement has a nondegenerate appearance, then `G` is
a line graph or it has a proper 2-join or a balanced skew partition. It is the line graph case of
the decomposition theorem for Berge graphs.

## Main results

* `lineGraph_or_proper2Join_or_balancedSkewPartition`: under the stated appearance conditions, a
  Berge graph is a line graph of a bipartite graph or has a proper 2-join or a balanced skew
  partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every neighbour outside a component of `Set.univ \ A` lies in `A`. -/
private theorem mem_of_adj_not_mem_component_sdiff {V : Type*} (G : SimpleGraph V) (A F : Set V)
    (hF : IsComponent G (Set.univ \ A) F) {f x : V} (hf : f ∈ F) (hxF : x ∉ F)
    (hfx : G.Adj f x) : x ∈ A := by
  by_contra hxA
  have hxZ : x ∈ Set.univ \ A := ⟨Set.mem_univ x, hxA⟩
  have hconn : ConnectedSet G (F ∪ {x}) :=
    connectedSet_union_singleton hF.2.1 ⟨f, hf, hfx.symm⟩
  have hsub : F ∪ {x} ⊆ Set.univ \ A :=
    Set.union_subset hF.1 (Set.singleton_subset_iff.mpr hxZ)
  have heq : F ∪ {x} = F := hF.2.2 (F ∪ {x}) Set.subset_union_left hsub hconn
  exact hxF (heq ▸ Set.mem_union_right F (Set.mem_singleton x))

/-- When `G` has no balanced skew partition and every component outside a strip system attaches
locally, each nonempty outside component attaches nonempty-wise inside a unique strip and inside no
end set. -/
private theorem unique_strip_of_local_outside {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hS : IsJStripSystem G J S N)
    (hnotBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hLocal : ∀ F : Set V, IsComponent G (Set.univ \ stripSystemVertices J S) F →
      LocalForStripSystem J S N (attachments G F (stripSystemVertices J S))) :
    ∀ F : Set V, IsComponent G (Set.univ \ stripSystemVertices J S) F → F.Nonempty →
      ∃! T : Set V,
        IsStripOfStripSystem J S T ∧
          (attachments G F (stripSystemVertices J S)).Nonempty ∧
          attachments G F (stripSystemVertices J S) ⊆ T ∧
          ∀ v : U, ¬ attachments G F (stripSystemVertices J S) ⊆ N v := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  intro F hF hFne
  have hZdisj : Disjoint (Set.univ \ stripSystemVertices J S) (stripSystemVertices J S) :=
    Set.disjoint_left.2 fun _ hxZ hxS => hxZ.2 hxS
  have hOutside : ∀ f ∈ F, ∀ x : V, x ∉ F → G.Adj f x → x ∈ stripSystemVertices J S :=
    fun _ hf _ hxF hfx =>
      mem_of_adj_not_mem_component_sdiff G (stripSystemVertices J S) F hF hf hxF hfx
  have hnotN : ∀ v : U, ¬ attachments G F (stripSystemVertices J S) ⊆ N v := fun v hattach =>
    hnotBalanced (not_attachments_subset_N G hG J hJ S N hS
      (Set.univ \ stripSystemVertices J S) hZdisj F hF hFne hOutside v hattach)
  rcases hLocal F hF with ⟨v, hNv⟩ | ⟨u, v, huv, hstrip⟩
  · exact False.elim (hnotN v hNv)
  · have hattne : (attachments G F (stripSystemVertices J S)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro heq
      exact hnotN u (by rw [heq]; exact Set.empty_subset _)
    refine ⟨S u v, ⟨⟨u, v, huv, rfl⟩, hattne, hstrip, hnotN⟩, ?_⟩
    intro T hT
    rcases hT.1 with ⟨w, x, hwx, rfl⟩
    obtain ⟨a, ha⟩ := hattne
    exact strip_eq_of_mem_strips hS hwx huv (hT.2.2.1 ha) (hstrip ha)

/-- The union of the covering rungs of a strip system equals the appearance vertex set `K₀`. -/
private theorem iUnion_rungs_eq_of_cover {V U : Type*} {n : ℕ}
    (G : SimpleGraph V) (J : SimpleGraph U) (H₀ : SimpleGraph (Fin n)) (K₀ : Set V)
    (S₀ : U → U → Set V) (N₀ : U → Set V) (R₀ : U → U → List V)
    (hS₀K₀ : stripSystemVertices J S₀ = K₀)
    (hForms₀ : FormsLineGraph G J S₀ N₀ R₀ H₀)
    (hCover : ∀ u v : U, J.Adj u v → ∀ x ∈ S₀ u v, x ∈ R₀ u v) :
    ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₀ u v} = K₀ := by
  rw [← hS₀K₀]
  ext x
  rw [mem_stripSystemVertices_iff]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, huv, hx⟩
    rcases hForms₀.1 u v huv with ⟨-, _, _, _, hsub, -, -⟩
    exact ⟨u, v, huv, hsub x hx⟩
  · rintro ⟨u, v, huv, hx⟩
    exact ⟨u, v, huv, hCover u v huv x hx⟩

/-- A maximal strip system in a Berge graph without balanced skew partitions or forbidden
enlargements has no major vertices. -/
private theorem majorForStripSystem_eq_empty_of_maximal {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (n : ℕ) (H₀ : SimpleGraph (Fin n)) (K₀ : Set V)
    (happ : IsAppearance G J H₀ K₀)
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J')
    (S₀ : U → U → Set V) (N₀ : U → Set V) (R₀ : U → U → List V)
    (hS₀ : IsJStripSystem G J S₀ N₀)
    (hS₀nondeg : NondegenerateAppearance J H₀ → NondegenerateStripSystem G J S₀ N₀)
    (hR₀K₀ : ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₀ u v} = K₀)
    (S : U → U → Set V) (N : U → Set V)
    (hS : IsJStripSystem G J S N)
    (hEnlarges : Enlarges J S₀ N₀ S N)
    (hMaximal : MaximalStripSystem G J S N)
    (hOldRungs : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R₀ u v))
    (hForms : FormsLineGraph G J S N R₀ H₀)
    (hnotBalanced : ¬ AdmitsBalancedSkewPartition G) :
    {y : V | MajorForStripSystem G J S N y} = ∅ ∧
    ∀ F : Set V, IsComponent G (Set.univ \ stripSystemVertices J S) F →
      LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨hNoOvershadowed, hLocalWithMajor⟩ :=
    not_overshadowed_and_local_of_maximal G hG J hJ n H₀ S₀ N₀ hS₀ hS₀nondeg
      S N hS hMaximal hEnlarges hnotBalanced hnoenl hdeg
  have hNoOvershadowed' :
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) →
      ¬ ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
          IsAppearance G J H K ∧ IsOvershadowedAppearance G H K φ := fun hK => by
    rintro ⟨m, H, K, φ, hAppearance, hOvershadowed⟩
    exact hNoOvershadowed hK m H K φ hAppearance hOvershadowed
  have hYempty : {y : V | MajorForStripSystem G J S N y} = ∅ :=
    majorForStripSystem_eq_empty G hG J hJ S N hS hnotBalanced hLocalWithMajor (fun _ Y' hY' =>
      saturatesStripSystem_of_major_anticomponent
        G hG J hJ n H₀ K₀ happ R₀ hR₀K₀ S N hS
        hOldRungs hnotBalanced hdeg hNoOvershadowed' _ rfl Y' hY' _ rfl)
      n H₀ hdeg R₀ hForms
  refine ⟨hYempty, fun F hF => hLocalWithMajor F ?_⟩
  rw [hYempty, Set.union_empty, Set.compl_eq_univ_sdiff]
  exact hF

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let `L(J)` appear in `G` through `H₀`, where `J` is 3-connected and no
`J`-enlargement has a nondegenerate appearance in `G`. Suppose also that if the appearance is
degenerate then `H₀` and `J` are `K₃,₃` and no `J`-enlargement appears in `Gᶜ`. Then `G` is
isomorphic to `L(H₀)`, or `H₀` is not `K₃,₃` and `G` admits a proper 2-join, or `G` admits a
balanced skew partition.

See M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
Math. 164 (2006) 51–229. -/
theorem lineGraph_or_proper2Join_or_balancedSkewPartition [Finite V] {U : Type*} [Finite U] (G :
    SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (n : ℕ) (H₀ : SimpleGraph (Fin n)) (K₀ : Set V)
    (happ : IsAppearance G J H₀ K₀)
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J') :
    Nonempty (G ≃g H₀.lineGraph) ∨
    (¬ Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ AdmitsProper2Join G) ∨
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  by_contra hgoal
  push Not at hgoal
  obtain ⟨hnotLine, hnotTwoJoin, hnotBalanced⟩ := hgoal
  obtain ⟨S₀, N₀, R₀, hS₀, hS₀K₀, hForms₀, hCover, _, hS₀nondeg⟩ :=
    exists_stripSystem_of_appearance G J H₀ K₀ happ
  have hR₀K₀ : ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₀ u v} = K₀ :=
    iUnion_rungs_eq_of_cover G J H₀ K₀ S₀ N₀ R₀ hS₀K₀ hForms₀ hCover
  obtain ⟨S, N, hS, hEnlarges, hMaximal⟩ := exists_maximal_enlargement hS₀
  have hOldRungs : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R₀ u v) := fun u v huv =>
    isUVRung_of_enlarges_of_threeConnected hJ hS₀ hS hEnlarges (hForms₀.1 u v huv)
  have hForms : FormsLineGraph G J S N R₀ H₀ :=
    formsLineGraph_of_enlarges hJ hS₀ hS hEnlarges hForms₀
  obtain ⟨-, hLocal⟩ :=
    majorForStripSystem_eq_empty_of_maximal G hG J hJ hnoenl n H₀ K₀ happ hdeg
      S₀ N₀ R₀ hS₀ hS₀nondeg hR₀K₀ S N hS hEnlarges hMaximal hOldRungs hForms hnotBalanced
  let Z : Set V := Set.univ \ stripSystemVertices J S
  have hZeq : Z = (stripSystemVertices J S)ᶜ := (Set.compl_eq_univ_sdiff _).symm
  have hLocalUnique :=
    unique_strip_of_local_outside G hG J hJ S N hS hnotBalanced hLocal
  have hEndgame :=
    lineGraph_xor_selected_strip
      G J H₀ K₀ S₀ S N₀ N R₀ hS₀K₀ hForms₀ hCover hS hEnlarges hOldRungs (fun F hF hFne => by
        obtain ⟨_, ⟨⟨u, v, huv, rfl⟩, hattne, hstrip, -⟩, -⟩ := hLocalUnique F hF hFne
        exact ⟨u, v, huv, hattne, hstrip⟩)
  rcases hEndgame with hline | ⟨⟨b₁, b₂, hb₁b₂, hselected⟩, _⟩
  · exact hnotLine.false hline.some
  · by_cases hEnds : Disjoint (N b₁ ∩ S b₁ b₂) (N b₂ ∩ S b₁ b₂)
    · obtain ⟨hjoin, hnotK33⟩ :=
        proper2Join_of_disjoint_strip_ends
          G J hJ S N hS Z hZeq hLocalUnique b₁ b₂ hb₁b₂ hselected S₀ N₀ R₀ H₀
          hS₀ hForms₀ (hOldRungs b₁ b₂ hb₁b₂) hEnds
      exact hnotTwoJoin ⟨fun e => hnotK33 ⟨e⟩⟩ ⟨_, _, hjoin⟩
    · have hIntersects : (N b₁ ∩ S b₁ b₂ ∩ (N b₂ ∩ S b₁ b₂)).Nonempty :=
        Set.not_disjoint_iff.mp hEnds
      obtain ⟨hcover, hdisj, hA₁ne, hA₁sub, _, _,
        hB₁ne, hB₁sub, _, hB₂ne, hB₂sub, _,
        hcross, _, _, _, _, hAcard, hBmiddle, _⟩ :=
        separation_of_selected_strip
          G J hJ S N hS Z hZeq hLocalUnique b₁ b₂ hb₁b₂ hselected
      exact hnotBalanced
        (admitsBalancedSkewPartition_of_intersecting_ends
          G hG _ _ _ _ _ _ ⟨hcover, hdisj⟩ ⟨hA₁ne, hA₁sub⟩
          ⟨hB₁ne, hB₁sub⟩ ⟨hB₂ne, hB₂sub⟩ hcross hAcard hBmiddle (by
            simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hIntersects))

end PaperLib.PerfectGraph
