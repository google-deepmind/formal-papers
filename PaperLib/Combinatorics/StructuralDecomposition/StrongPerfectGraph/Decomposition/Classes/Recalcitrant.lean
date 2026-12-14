/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.K4AppearanceOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.NineVertexLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.ThreeOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Outcomes
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs lie in `F₅`

A graph is recalcitrant if it is Berge, neither it nor its complement is a line graph of a bipartite
graph, it is not a double split graph, and neither it nor its complement admits a proper 2-join, a
proper homogeneous pair or a balanced skew partition. This file shows that every recalcitrant graph
lies in `F₅`, that is, neither it nor its complement has an appearance of `K₄` or a long prism. It
follows from the theorems on long prisms and on appearances of `K₄`.

## Main results

* `recalcitrant_inF5`: recalcitrant graphs are in `F₅`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ## Proper homogeneous pairs are complement-invariant

A proper homogeneous pair of `G` is also one of the complement of `G`. -/

section HomogeneousPair

variable {V : Type*} {G : SimpleGraph V}

private theorem isProperHomogeneousPair_compl {A B : Set V} (h : IsProperHomogeneousPair G A B) :
    IsProperHomogeneousPair Gᶜ A B := by
  obtain ⟨hdisj, hAne, hBne, hUA, hUB, h11, h12, h21, h22⟩ := h
  -- Being `S`-complete in `Ḡ` is being outside `S` and `S`-anticomplete in `G`.
  have hVC : ∀ (S : Set V) (v : V),
      VertexComplete Gᶜ v S ↔ (v ∉ S ∧ VertexAnticomplete G v S) := by
    intro S v
    constructor
    · intro hv
      exact ⟨fun hvS => ((SimpleGraph.compl_adj G v v).mp (hv v hvS)).1 rfl,
             fun x hx hadj => ((SimpleGraph.compl_adj G v x).mp (hv x hx)).2 hadj⟩
    · rintro ⟨hvS, hv⟩ x hx
      exact (SimpleGraph.compl_adj G v x).mpr ⟨by rintro rfl; exact hvS hx, hv x hx⟩
  -- Being outside `S` and `S`-anticomplete in `Ḡ` is being `S`-complete in `G`.
  have hVA2 : ∀ (S : Set V) (v : V),
      (v ∉ S ∧ VertexAnticomplete Gᶜ v S) ↔ VertexComplete G v S := by
    intro S v
    constructor
    · rintro ⟨hvS, hv⟩ x hx
      by_contra hadj
      exact hv x hx ((SimpleGraph.compl_adj G v x).mpr ⟨by rintro rfl; exact hvS hx, hadj⟩)
    · intro hv
      refine ⟨fun hvS => G.irrefl (hv v hvS), fun x hx hadj => ?_⟩
      exact ((SimpleGraph.compl_adj G v x).mp hadj).2 (hv x hx)
  have hVAc : ∀ (S : Set V) (v : V), VertexComplete G v S → VertexAnticomplete Gᶜ v S :=
    fun S v hv x hx hadj => ((SimpleGraph.compl_adj G v x).mp hadj).2 (hv x hx)
  -- A vertex complete to `A` (resp. `B`) lies outside `A ∪ B`.
  have houtA : ∀ v : V, VertexComplete G v A → v ∉ A ∪ B := by
    intro v hv
    have hmem : v ∈ ({w : V | VertexComplete G w A} ∪
        {w : V | w ∉ A ∧ VertexAnticomplete G w A}) := Or.inl hv
    rw [hUA] at hmem
    exact hmem
  have houtB : ∀ v : V, VertexComplete G v B → v ∉ A ∪ B := by
    intro v hv
    have hmem : v ∈ ({w : V | VertexComplete G w B} ∪
        {w : V | w ∉ B ∧ VertexAnticomplete G w B}) := Or.inl hv
    rw [hUB] at hmem
    exact hmem
  -- A vertex anticomplete to both `A` and `B` also lies outside `A ∪ B`: a vertex of `A`
  -- has a neighbour in `B` and vice versa, which is what the two union clauses say.
  have hout : ∀ v : V, VertexAnticomplete G v A → VertexAnticomplete G v B → v ∉ A ∪ B := by
    intro v hvA hvB hmem
    rcases hmem with hA | hB
    · have h' : v ∈ ({w : V | VertexComplete G w B} ∪
          {w : V | w ∉ B ∧ VertexAnticomplete G w B}) :=
        Or.inr ⟨Set.disjoint_left.mp hdisj hA, hvB⟩
      rw [hUB] at h'
      exact h' (Or.inl hA)
    · have h' : v ∈ ({w : V | VertexComplete G w A} ∪
          {w : V | w ∉ A ∧ VertexAnticomplete G w A}) :=
        Or.inr ⟨Set.disjoint_right.mp hdisj hB, hvA⟩
      rw [hUA] at h'
      exact h' (Or.inr hB)
  refine ⟨hdisj, hAne, hBne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : {v : V | VertexComplete Gᶜ v A}
        = {v : V | v ∉ A ∧ VertexAnticomplete G v A} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVC A v
    have e2 : {v : V | v ∉ A ∧ VertexAnticomplete Gᶜ v A}
        = {v : V | VertexComplete G v A} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVA2 A v
    rw [e1, e2, Set.union_comm]
    exact hUA
  · have e1 : {v : V | VertexComplete Gᶜ v B}
        = {v : V | v ∉ B ∧ VertexAnticomplete G v B} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVC B v
    have e2 : {v : V | v ∉ B ∧ VertexAnticomplete Gᶜ v B}
        = {v : V | VertexComplete G v B} := by
      ext v; simp only [Set.mem_ofPred_eq]; exact hVA2 B v
    rw [e1, e2, Set.union_comm]
    exact hUB
  · obtain ⟨w, hwA, hwB⟩ := h22
    have hw := hout w hwA hwB
    exact ⟨w, (hVC A w).mpr ⟨fun hc => hw (Or.inl hc), hwA⟩,
              (hVC B w).mpr ⟨fun hc => hw (Or.inr hc), hwB⟩⟩
  · obtain ⟨w, hwA, hwB⟩ := h21
    have hw := houtB w hwB
    exact ⟨w, (hVC A w).mpr ⟨fun hc => hw (Or.inl hc), hwA⟩, hVAc B w hwB⟩
  · obtain ⟨w, hwA, hwB⟩ := h12
    have hw := houtA w hwA
    exact ⟨w, hVAc A w hwA, (hVC B w).mpr ⟨fun hc => hw (Or.inr hc), hwB⟩⟩
  · obtain ⟨w, hwA, hwB⟩ := h11
    exact ⟨w, hVAc A w hwA, hVAc B w hwB⟩

private theorem admitsProperHomogeneousPair_of_compl (h : AdmitsProperHomogeneousPair Gᶜ) :
    AdmitsProperHomogeneousPair G := by
  obtain ⟨A, B, hAB⟩ := h
  have h' := isProperHomogeneousPair_compl hAB
  rw [compl_compl] at h'
  exact ⟨A, B, h'⟩

end HomogeneousPair

/-! ## No long prism -/

section NoLongPrism

variable {V : Type*}

/-- A Berge graph `G` has no long prism if `G` is not the line graph of a bipartite graph, if
neither `G` nor its complement has an appearance of `K₄` or a proper 2-join, and if `G` has no
proper homogeneous pair and no balanced skew partition. -/
private theorem no_long_prism [Finite V] (G : SimpleGraph V) (hBerge : IsBerge G)
    (hlg : ¬ IsLineGraphOfBipartite G)
    (hK4G : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hK4Gc : ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)))
    (h2j : ¬ AdmitsProper2Join G) (h2jc : ¬ AdmitsProper2Join Gᶜ)
    (hphp : ¬ AdmitsProperHomogeneousPair G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsLongPrism G a b P₁ P₂ P₃ := by
  rintro ⟨a, b, P₁, P₂, P₃, hform, hlong⟩
  by_cases heven : Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃)
  · -- An even prism.
    have hK4' : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
          NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
      rintro ⟨n, H, K', happ, -⟩
      exact hK4G ⟨n, H, K', happ⟩
    rcases evenPrism_or_proper2Join_or_balancedSkewPartition G hBerge hK4'
        ⟨a, b, P₁, P₂, P₃, hform, heven⟩ with h9 | h2 | hb
    · exact hlg (ninePrism_isLineGraphOfBipartite G h9)
    · exact h2j h2
    · exact hbsp hb
  · -- A long odd prism.
    rcases proper2Join_or_balancedSkewPartition_or_homogeneousPair_of_longOddPrism G hBerge
        hK4G hK4Gc
        ⟨a, b, P₁, P₂, P₃, ⟨hform, hlong⟩, ⟨hform, heven⟩⟩ with (h | h) | h | h
    · exact h2j h
    · exact h2jc h
    · exact hbsp h
    · exact hphp h

end NoLongPrism

/-! ## Recalcitrant graphs are in `F₅` -/

section Main

variable {V : Type*}

/-- Every recalcitrant graph lies in `F₅`. -/
theorem recalcitrant_inF5 [Finite V] (G : SimpleGraph V) (hG : Recalcitrant G) : InF5 G := by
  obtain ⟨hBerge, ⟨hlgG, hlgGc, hdsG⟩, ⟨h2jG, h2jGc⟩, hphpG, hbspG⟩ := hG
  have hBergeC : IsBerge Gᶜ := hBerge.compl
  have hdsGc : ¬ IsDoubleSplitGraph Gᶜ := by
    intro hc
    have := isDoubleSplitGraph_compl hc
    rw [compl_compl] at this
    exact hdsG this
  have hbspGc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun hc =>
    hbspG (admitsBalancedSkewPartition_compl.mp hc)
  have hphpGc : ¬ AdmitsProperHomogeneousPair Gᶜ := fun hc =>
    hphpG (admitsProperHomogeneousPair_of_compl hc)
  have hK4G : ¬ Appears G (⊤ : SimpleGraph (Fin 4)) := by
    intro happ
    rcases lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance G hBerge happ with
      (h | h) | h | (h | h) | h
    · exact hlgG h
    · exact hlgGc h
    · exact hdsG h
    · exact h2jG h
    · exact h2jGc h
    · exact hbspG h
  have hK4Gc : ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)) := by
    intro happ
    rcases lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance Gᶜ hBergeC happ with
      (h | h) | h | (h | h) | h
    · exact hlgGc h
    · rw [compl_compl] at h; exact hlgG h
    · exact hdsGc h
    · exact h2jGc h
    · rw [compl_compl] at h; exact h2jG h
    · exact hbspGc h
  have hK4Gcc : ¬ Appears Gᶜᶜ (⊤ : SimpleGraph (Fin 4)) := by
    rw [compl_compl]; exact hK4G
  have h2jGcc : ¬ AdmitsProper2Join Gᶜᶜ := by rw [compl_compl]; exact h2jG
  have hlong := no_long_prism G hBerge hlgG hK4G hK4Gc h2jG h2jGc hphpG hbspG
  refine ⟨⟨⟨hBerge, ?_⟩, ?_⟩, hlong, ?_⟩
  · -- `F₃`: no `L(H)` inside `G` or inside `Ḡ`, for `H` a bipartite subdivision of `K₄`.
    intro n H hsub
    constructor
    · rintro ⟨K, ⟨e⟩⟩
      exact hK4G ⟨n, H, K, hsub, ⟨e.symm⟩⟩
    · rintro ⟨K, ⟨e⟩⟩
      exact hK4Gc ⟨n, H, K, hsub, ⟨e.symm⟩⟩
  · -- `F₄`: an even prism is long, and `G` has no long prism.
    rintro ⟨a, b, R₁, R₂, R₃, he⟩
    exact hlong ⟨a, b, R₁, R₂, R₃, isLongPrism_of_isEvenPrism he⟩
  · exact no_long_prism Gᶜ hBergeC hlgGc hK4Gc hK4Gcc h2jGc h2jGcc hphpGc hbspGc

end Main

end PaperLib.PerfectGraph
