/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.DegenerateCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.EndSetChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# No major vertices for a maximal strip system

Let `S` be a maximal `J`-strip system in a Berge graph with no balanced skew partition. Suppose the
components outside the strip system and the major vertices attach locally, and the major vertices
saturate the strip system. This file shows that there are no major vertices at all. Otherwise a
crossing path and the saturation give a balanced skew partition or a degenerate appearance, which
the hypotheses rule out.

## Main results

* `majorForStripSystem_eq_empty`: no major vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Some vertex of `S b₁ b₂` lies in neither `X₁` nor `X₂`. -/
private theorem exists_mem_strip_not_mem_X {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hstrip : IsJStripSystem G J S N) {Y : Set V}
    (hdef_Y : Y = {y : V | MajorForStripSystem G J S N y}) (hYempty : ¬Y = ∅) {y₀ : V}
    (hy₀Y : y₀ ∈ Y) {Y' : Set V} (hY'comp : IsComponent Gᶜ Y Y') {X : Set V}
    (hdef_X : X = {x : V | VertexComplete G x Y'}) {VSN : Set V}
    (hdef_VSN : VSN = stripSystemVertices J S) (hsatX : SaturatesStripSystem J S N (X ∩ VSN))
    {b₁ b₂ : U} (hb₁b₂ : J.Adj b₁ b₂) (hselected : S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X)
    {e₁ : U} (hgood₁ : N b₁ \ stripSystemNuv S N b₁ e₁ ⊆ X ∩ VSN)
    (he₁ : (∀ (w : U), J.Adj b₁ w → stripSystemNuv S N b₁ w ⊆ X ∩ VSN) → e₁ = b₂) {e₂ : U}
    (hgood₂ : N b₂ \ stripSystemNuv S N b₂ e₂ ⊆ X ∩ VSN)
    (he₂ : (∀ (w : U), J.Adj b₂ w → stripSystemNuv S N b₂ w ⊆ X ∩ VSN) → e₂ = b₁) {X₁ : Set V}
    (hdef_X₁ : X₁ = N b₁ \ stripSystemNuv S N b₁ e₁) {X₂ : Set V}
    (hdef_X₂ : X₂ = (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁) (hX₁good : X₁ ⊆ X ∩ VSN)
    (hX₂good : X₂ ⊆ X ∩ VSN) (hX₁N : X₁ ⊆ N b₁) (hX₂N : X₂ ⊆ N b₂) (hX₁ne : X₁.Nonempty) :
    ∃ (x : V), x ∈ S b₁ b₂ \ (X₁ ∪ X₂) := by
  subst hdef_Y
  set Y : Set V := {y : V | MajorForStripSystem G J S N y} with hdef_Y
  subst hdef_X
  set X : Set V := {x : V | VertexComplete G x Y'} with hdef_X
  subst hdef_VSN
  set VSN : Set V := stripSystemVertices J S with hdef_VSN
  subst hdef_X₁
  set X₁ : Set V := N b₁ \ stripSystemNuv S N b₁ e₁ with hdef_X₁
  subst hdef_X₂
  set X₂ : Set V := (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁ with hdef_X₂
  by_cases hcentralX : S b₁ b₂ ⊆ X
  · have hVSNX : VSN ⊆ X := by simpa [VSN] using hselected hcentralX
    have hall₁ : ∀ w : U, J.Adj b₁ w → stripSystemNuv S N b₁ w ⊆ X ∩ VSN := by
      intro w hbw z hz
      exact ⟨hVSNX (strip_subset_vertices hbw
          hz.2),
        strip_subset_vertices hbw hz.2⟩
    have hall₂ : ∀ w : U, J.Adj b₂ w → stripSystemNuv S N b₂ w ⊆ X ∩ VSN := by
      intro w hbw z hz
      exact ⟨hVSNX (strip_subset_vertices hbw
          hz.2),
        strip_subset_vertices hbw hz.2⟩
    have heq₁ : e₁ = b₂ := he₁ hall₁
    have heq₂ : e₂ = b₁ := he₂ hall₂
    obtain ⟨z, hzS⟩ := strip_nonempty hstrip
        hb₁b₂
    refine ⟨z, hzS, ?_⟩
    rintro (hz₁ | hz₂)
    · exact hz₁.2 (by simpa [heq₁] using ⟨hz₁.1, hzS⟩)
    · have hzN₂ : z ∈ N b₂ := hz₂.1.1
      have hzSrev : z ∈ S b₂ b₁ := by
        rw [← IsJStripSystem.symm hstrip _ _ hb₁b₂]
        exact hzS
      exact hz₂.1.2 (by simpa [heq₂] using ⟨hzN₂, hzSrev⟩)
  · obtain ⟨z, hzS, hzX⟩ := Set.not_subset.mp hcentralX
    refine ⟨z, hzS, ?_⟩
    rintro (hz₁ | hz₂)
    · exact hzX (hX₁good hz₁).1
    · exact hzX (hX₂good hz₂).1

/-- The subgraph induced on `D` is connected. -/
private theorem preconnected_induce_D {V U : Type*} [Finite V] [Finite U] {G : SimpleGraph V}
    (hG : IsBerge G) {J : SimpleGraph U} (hJ : IsKConnected J 3) {S : U → U → Set V} {N : U → Set V}
    (hstrip : IsJStripSystem G J S N) (hnoSkew : ¬AdmitsBalancedSkewPartition G) {n : ℕ}
    {H₀ : SimpleGraph (Fin n)}
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ ¬∃ (m : ℕ) (J' :
      SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J') {R : U → U → List V}
    (hOldRungs : FormsLineGraph G J S N R H₀) {Y : Set V}
    (hdef_Y : Y = {y : V | MajorForStripSystem G J S N y}) (hYempty : ¬Y = ∅) {y₀ : V}
    (hy₀Y : y₀ ∈ Y) {Y' : Set V} (hY'comp : IsComponent Gᶜ Y Y') {X : Set V}
    (hdef_X : X = {x : V | VertexComplete G x Y'}) {VSN : Set V}
    (hdef_VSN : VSN = stripSystemVertices J S) (hsatX : SaturatesStripSystem J S N (X ∩ VSN))
    {b₁ b₂ : U} (hb₁b₂ : J.Adj b₁ b₂) (hselected : S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X)
    {e₁ : U} (hgood₁ : N b₁ \ stripSystemNuv S N b₁ e₁ ⊆ X ∩ VSN)
    (he₁ : (∀ (w : U), J.Adj b₁ w → stripSystemNuv S N b₁ w ⊆ X ∩ VSN) → e₁ = b₂) {e₂ : U}
    (hgood₂ : N b₂ \ stripSystemNuv S N b₂ e₂ ⊆ X ∩ VSN)
    (he₂ : (∀ (w : U), J.Adj b₂ w → stripSystemNuv S N b₂ w ⊆ X ∩ VSN) → e₂ = b₁) {X₁ : Set V}
    (hdef_X₁ : X₁ = N b₁ \ stripSystemNuv S N b₁ e₁) {X₂ : Set V}
    (hdef_X₂ : X₂ = (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁) (hX₁good : X₁ ⊆ X ∩ VSN)
    (hX₂good : X₂ ⊆ X ∩ VSN) (hX₁N : X₁ ⊆ N b₁) (hX₂N : X₂ ⊆ N b₂) (hX₁ne : X₁.Nonempty)
    (hcentralMiss : (S b₁ b₂ \ (X₁ ∪ X₂)).Nonempty) {X₀ : Set V} (hdef_X₀ : X₀ = X \ VSN)
    {B : Set V} (hdef_B : B = Y' ∪ X₀ ∪ X₁ ∪ X₂) {D : Set V} (hdef_D : D = Bᶜ) (hY'subY : Y' ⊆ Y)
    (hY'disjVSN : Disjoint Y' VSN) (hYsubB : Y ⊆ B)
    (hBminusComplete : ∀ z ∈ B \ Y', VertexComplete G z Y')
    (hY'anti : Gᶜ.IsAntiCompleteBetween Y' (B \ Y')) (hBsplit : B = Y' ∪ B \ Y')
    (hY'compB : IsAnticomponent G B Y') (hBnotanti : ¬AnticonnectedSet G B) :
    (SimpleGraph.induce D G).Preconnected := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  subst hdef_Y
  set Y : Set V := {y : V | MajorForStripSystem G J S N y} with hdef_Y
  subst hdef_X
  set X : Set V := {x : V | VertexComplete G x Y'} with hdef_X
  subst hdef_VSN
  set VSN : Set V := stripSystemVertices J S with hdef_VSN
  subst hdef_X₁
  set X₁ : Set V := N b₁ \ stripSystemNuv S N b₁ e₁ with hdef_X₁
  subst hdef_X₂
  set X₂ : Set V := (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁ with hdef_X₂
  subst hdef_X₀
  set X₀ : Set V := X \ VSN with hdef_X₀
  subst hdef_B
  set B : Set V := Y' ∪ X₀ ∪ X₁ ∪ X₂ with hdef_B
  subst hdef_D
  set D : Set V := Bᶜ with hdef_D
  by_contra hDnot
  have hskew : IsSkewPartition G D B := by
    refine ⟨?_, ?_, hDnot, hBnotanti⟩
    · simp [D]
    · simpa [D] using (disjoint_compl_left : Disjoint Bᶜ B)
  have hcoverX : X ∩ VSN ⊆ X₁ ∪ X₂ := by
    intro z hz
    by_contra hz12
    have hzD : z ∈ D := by
      simp only [D, Set.mem_compl_iff]
      intro hzB
      rcases hzB with ((hzY' | hzX₀) | hzX₁) | hzX₂
      · exact (Set.disjoint_left.mp hY'disjVSN hzY') hz.2
      · exact hzX₀.2 hz.2
      · exact hz12 (Or.inl hzX₁)
      · exact hz12 (Or.inr hzX₂)
    have hloose : IsLooseSkewPartition G D B :=
      ⟨hskew, Or.inr ⟨z, hzD, Y', hY'compB, hz.1⟩⟩
    exact hnoSkew (balancedSkewPartition_of_loose G hG ⟨D, B, hloose⟩)
  have hinside :
      (X ∩ VSN) ∩
          (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) ⊆
        N b₁ ∪ N b₂ := by
    intro z hz
    rcases hcoverX ⟨hz.1.1, hz.1.2⟩ with hz₁ | hz₂
    · exact Or.inl (hX₁N hz₁)
    · exact Or.inr (hX₂N hz₂)
  obtain ⟨hK₄, hdegH₀⟩ :=
    degenerateAppearance_of_saturation_in_two_ends
      G J hJ S N hstrip (X ∩ VSN) hsatX b₁ b₂ hb₁b₂ n H₀ R hOldRungs hinside
  obtain ⟨-, hK₃₃, -⟩ := hdeg hdegH₀
  have hcard4 : Fintype.card U = 4 := by
    obtain ⟨e⟩ := hK₄
    simpa using Fintype.card_congr e.toEquiv
  have hcard6 : Fintype.card U = 6 := by
    obtain ⟨e⟩ := hK₃₃
    simpa using Fintype.card_congr e.toEquiv
  omega

/-- A vertex of `S b₁ b₂` and a vertex of the system outside `S b₁ b₂`, both outside `X₁ ∪ X₂`, do
not form a local pair. -/
private theorem not_local_of_mem_strip_of_not_mem_strip {V U : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hstrip : IsJStripSystem G J S N)
    {Y : Set V} (hdef_Y : Y = {y : V | MajorForStripSystem G J S N y}) (hYempty : ¬Y = ∅) {y₀ : V}
    (hy₀Y : y₀ ∈ Y) {Y' : Set V} (hY'comp : IsComponent Gᶜ Y Y') {X : Set V}
    (hdef_X : X = {x : V | VertexComplete G x Y'}) {VSN : Set V}
    (hdef_VSN : VSN = stripSystemVertices J S) (hsatX : SaturatesStripSystem J S N (X ∩ VSN))
    {b₁ b₂ : U} (hb₁b₂ : J.Adj b₁ b₂) (hselected : S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X)
    {e₁ : U} (hb₁e₁ : J.Adj b₁ e₁) (hgood₁ : N b₁ \ stripSystemNuv S N b₁ e₁ ⊆ X ∩ VSN)
    (he₁ : (∀ (w : U), J.Adj b₁ w → stripSystemNuv S N b₁ w ⊆ X ∩ VSN) → e₁ = b₂) {e₂ : U}
    (hb₂e₂ : J.Adj b₂ e₂) (hgood₂ : N b₂ \ stripSystemNuv S N b₂ e₂ ⊆ X ∩ VSN)
    (he₂ : (∀ (w : U), J.Adj b₂ w → stripSystemNuv S N b₂ w ⊆ X ∩ VSN) → e₂ = b₁) {X₁ : Set V}
    (hdef_X₁ : X₁ = N b₁ \ stripSystemNuv S N b₁ e₁) {X₂ : Set V}
    (hdef_X₂ : X₂ = (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁) (hX₁good : X₁ ⊆ X ∩ VSN)
    (hX₂good : X₂ ⊆ X ∩ VSN) (hX₁N : X₁ ⊆ N b₁) (hX₂N : X₂ ⊆ N b₂) (hX₁ne : X₁.Nonempty)
    (hcentralMiss : (S b₁ b₂ \ (X₁ ∪ X₂)).Nonempty) {X₀ : Set V} (hdef_X₀ : X₀ = X \ VSN)
    {B : Set V} (hdef_B : B = Y' ∪ X₀ ∪ X₁ ∪ X₂) {D : Set V} (hdef_D : D = Bᶜ) (hY'subY : Y' ⊆ Y)
    (hY'disjVSN : Disjoint Y' VSN) (hYsubB : Y ⊆ B)
    (hBminusComplete : ∀ z ∈ B \ Y', VertexComplete G z Y')
    (hY'anti : Gᶜ.IsAntiCompleteBetween Y' (B \ Y')) (hBsplit : B = Y' ∪ B \ Y')
    (hY'compB : IsAnticomponent G B Y') (hBnotanti : ¬AnticonnectedSet G B)
    (hDconn : ConnectedSet G D) :
    ∀ a ∈ S b₁ b₂, ∀ b ∈ VSN, b ∉ S b₁ b₂ → a ∉ X₁ ∪ X₂ → b ∉ X₁ ∪ X₂ →
      ¬LocalForStripSystem J S N {a, b} := by
  subst hdef_Y
  set Y : Set V := {y : V | MajorForStripSystem G J S N y} with hdef_Y
  subst hdef_X
  set X : Set V := {x : V | VertexComplete G x Y'} with hdef_X
  subst hdef_VSN
  set VSN : Set V := stripSystemVertices J S with hdef_VSN
  subst hdef_X₁
  set X₁ : Set V := N b₁ \ stripSystemNuv S N b₁ e₁ with hdef_X₁
  subst hdef_X₂
  set X₂ : Set V := (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁ with hdef_X₂
  subst hdef_X₀
  set X₀ : Set V := X \ VSN with hdef_X₀
  subst hdef_B
  set B : Set V := Y' ∪ X₀ ∪ X₁ ∪ X₂ with hdef_B
  subst hdef_D
  set D : Set V := Bᶜ with hdef_D
  intro a haS b hbVS hbS ha12 hb12
  rintro (⟨w, hw⟩ | ⟨c, d, hcd, hcdsub⟩)
  · have haN : a ∈ N w := hw (by simp)
    have hbN : b ∈ N w := hw (by simp)
    have hwends : w = b₁ ∨ w = b₂ := by
      by_contra h
      push Not at h
      have : a ∈ S b₁ b₂ ∩ N w := ⟨haS, haN⟩
      rw [strip_inter_N_eq_empty
        hstrip hb₁b₂ h.1 h.2] at this
      exact this
    rcases hwends with hwb₁ | hwb₂
    · have haN₁ : a ∈ N b₁ := by simpa [hwb₁] using haN
      have hbN₁ : b ∈ N b₁ := by simpa [hwb₁] using hbN
      have haE : a ∈ stripSystemNuv S N b₁ e₁ := by
        refine ⟨haN₁, ?_⟩
        by_contra hnot
        exact ha12 (Or.inl ⟨haN₁, fun haNuv => hnot haNuv.2⟩)
      have haC : a ∈ stripSystemNuv S N b₁ b₂ := ⟨haN₁, haS⟩
      have heq : e₁ = b₂ :=
        eq_of_mem_stripSystemNuv hstrip hb₁e₁ hb₁b₂ haE
            haC
      have hbE : b ∈ stripSystemNuv S N b₁ e₁ := by
        refine ⟨hbN₁, ?_⟩
        by_contra hnot
        exact hb12 (Or.inl ⟨hbN₁, fun hbNuv => hnot hbNuv.2⟩)
      exact hbS (by simpa [heq] using hbE.2)
    · have haN₂ : a ∈ N b₂ := by simpa [hwb₂] using haN
      have hbN₂ : b ∈ N b₂ := by simpa [hwb₂] using hbN
      have haE : a ∈ stripSystemNuv S N b₂ e₂ := by
        refine ⟨haN₂, ?_⟩
        by_contra hnot
        have haFirst : a ∈ N b₂ \ stripSystemNuv S N b₂ e₂ :=
          ⟨haN₂, fun haNuv => hnot haNuv.2⟩
        exact ha12 (Or.inr ⟨haFirst, fun h => ha12 (Or.inl h)⟩)
      have haC : a ∈ stripSystemNuv S N b₂ b₁ := by
        refine ⟨haN₂, ?_⟩
        rw [← IsJStripSystem.symm hstrip _ _ hb₁b₂]
        exact haS
      have heq : e₂ = b₁ :=
        eq_of_mem_stripSystemNuv
          hstrip hb₂e₂ hb₁b₂.symm haE haC
      have hbE : b ∈ stripSystemNuv S N b₂ e₂ := by
        refine ⟨hbN₂, ?_⟩
        by_contra hnot
        have hbFirst : b ∈ N b₂ \ stripSystemNuv S N b₂ e₂ :=
          ⟨hbN₂, fun hbNuv => hnot hbNuv.2⟩
        exact hb12 (Or.inr ⟨hbFirst, fun h => hb12 (Or.inl h)⟩)
      exact hbS (by
        have hmem : b ∈ S b₂ b₁ := by simpa [heq] using hbE.2
        rw [IsJStripSystem.symm hstrip _ _ hb₁b₂]
        exact hmem)
  · have haCD : a ∈ S c d := hcdsub (by simp)
    have hbCD : b ∈ S c d := hcdsub (by simp)
    have heq := strip_eq_of_mem_strips
      hstrip hcd hb₁b₂ haCD haS
    apply hbS
    rw [← heq]
    exact hbCD

/-- The two ends `a` and `b` of the path are not adjacent. -/
private theorem not_adj_path_ends {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hstrip : IsJStripSystem G J S N) {Y : Set V}
    (hdef_Y : Y = {y : V | MajorForStripSystem G J S N y}) (hYempty : ¬Y = ∅) {y₀ : V}
    (hy₀Y : y₀ ∈ Y) {Y' : Set V} (hY'comp : IsComponent Gᶜ Y Y') {X : Set V}
    (hdef_X : X = {x : V | VertexComplete G x Y'}) {VSN : Set V}
    (hdef_VSN : VSN = stripSystemVertices J S) (hsatX : SaturatesStripSystem J S N (X ∩ VSN))
    {b₁ b₂ : U} (hb₁b₂ : J.Adj b₁ b₂) (hselected : S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X)
    {e₁ : U} (hgood₁ : N b₁ \ stripSystemNuv S N b₁ e₁ ⊆ X ∩ VSN)
    (he₁ : (∀ (w : U), J.Adj b₁ w → stripSystemNuv S N b₁ w ⊆ X ∩ VSN) → e₁ = b₂) {e₂ : U}
    (hgood₂ : N b₂ \ stripSystemNuv S N b₂ e₂ ⊆ X ∩ VSN)
    (he₂ : (∀ (w : U), J.Adj b₂ w → stripSystemNuv S N b₂ w ⊆ X ∩ VSN) → e₂ = b₁) {X₁ : Set V}
    (hdef_X₁ : X₁ = N b₁ \ stripSystemNuv S N b₁ e₁) {X₂ : Set V}
    (hdef_X₂ : X₂ = (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁) (hX₁good : X₁ ⊆ X ∩ VSN)
    (hX₂good : X₂ ⊆ X ∩ VSN) (hX₁N : X₁ ⊆ N b₁) (hX₂N : X₂ ⊆ N b₂) (hX₁ne : X₁.Nonempty)
    {X₀ : Set V} (hdef_X₀ : X₀ = X \ VSN) {B : Set V} (hdef_B : B = Y' ∪ X₀ ∪ X₁ ∪ X₂) {D : Set V}
    (hdef_D : D = Bᶜ) (hY'subY : Y' ⊆ Y) (hY'disjVSN : Disjoint Y' VSN) (hYsubB : Y ⊆ B)
    (hBminusComplete : ∀ z ∈ B \ Y', VertexComplete G z Y')
    (hY'anti : Gᶜ.IsAntiCompleteBetween Y' (B \ Y')) (hBsplit : B = Y' ∪ B \ Y')
    (hY'compB : IsAnticomponent G B Y') (hBnotanti : ¬AnticonnectedSet G B)
    (hDconn : ConnectedSet G D)
    (hnotLocalPair : ∀ a ∈ S b₁ b₂, ∀ b ∈ VSN, b ∉ S b₁ b₂ → a ∉ X₁ ∪ X₂ →
      b ∉ X₁ ∪ X₂ → ¬LocalForStripSystem J S N {a, b}) {u : V} (hu12 : u ∉ X₁ ∪ X₂) {c d : U}
    {v : V} (hedgeNe : s(c, d) ≠ s(b₁, b₂)) (hvVSN : v ∈ VSN) (hv12 : v ∉ X₁ ∪ X₂) (huD : u ∈ D)
    (hvD : v ∈ D) {P : List V} {a b : V} (hP : IsPathFrom G P a b) (haS : a ∈ S b₁ b₂)
    (hbS : b ∈ VSN \ S b₁ b₂) (hPD : ∀ z ∈ P, z ∈ D)
    (hPclean : ∀ z ∈ interior P, z ∉ S b₁ b₂ ∧ z ∉ VSN \ S b₁ b₂) (ha12 : a ∉ X₁ ∪ X₂)
    (hb12 : b ∉ X₁ ∪ X₂) (hpairNotLocal : ¬LocalForStripSystem J S N {a, b}) (hab : a ≠ b) :
    G.Adj a b → False := by
  subst hdef_Y
  set Y : Set V := {y : V | MajorForStripSystem G J S N y} with hdef_Y
  subst hdef_X
  set X : Set V := {x : V | VertexComplete G x Y'} with hdef_X
  subst hdef_VSN
  set VSN : Set V := stripSystemVertices J S with hdef_VSN
  subst hdef_X₁
  set X₁ : Set V := N b₁ \ stripSystemNuv S N b₁ e₁ with hdef_X₁
  subst hdef_X₂
  set X₂ : Set V := (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁ with hdef_X₂
  subst hdef_X₀
  set X₀ : Set V := X \ VSN with hdef_X₀
  subst hdef_B
  set B : Set V := Y' ∪ X₀ ∪ X₁ ∪ X₂ with hdef_B
  subst hdef_D
  set D : Set V := Bᶜ with hdef_D
  intro hadj
  have hEdges : s(b₁, b₂) ≠ s(c, d) := hedgeNe.symm
  obtain ⟨c', d', hc'd', hbStrip⟩ :=
    mem_stripSystemVertices_iff.mp hbS.1
  have hne' : s(b₁, b₂) ≠ s(c', d') := by
    intro heq
    have hset : S b₁ b₂ = S c' d' := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact IsJStripSystem.symm hstrip _ _ hb₁b₂
    apply hbS.2
    rw [hset]
    exact hbStrip
  obtain ⟨w, -, -, haN, hbN⟩ :=
    (adj_iff_of_ne_edges
      hstrip hb₁b₂ hc'd' hne' haS hbStrip).mp hadj
  exact hpairNotLocal (Or.inl ⟨w, by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact haN
    · exact hbN⟩)

/-- Basic containment and anticomponent properties of the separator `B = Y' ∪ X₀ ∪ X₁ ∪ X₂`. -/
private theorem major_separator_properties {V U : Type*} [Finite V] {G : SimpleGraph V}
    {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} {Y' X₁ X₂ : Set V} {y₀ : V}
    (hy₀Y' : y₀ ∈ Y')
    (hY'comp : IsAnticomponent G {y : V | MajorForStripSystem G J S N y} Y')
    (hX₁good : X₁ ⊆ {x : V | VertexComplete G x Y'} ∩ stripSystemVertices J S)
    (hX₂good : X₂ ⊆ {x : V | VertexComplete G x Y'} ∩ stripSystemVertices J S)
    (hX₁ne : X₁.Nonempty) :
    let Y : Set V := {y : V | MajorForStripSystem G J S N y}
    let X : Set V := {x : V | VertexComplete G x Y'}
    let VSN : Set V := stripSystemVertices J S
    let B : Set V := Y' ∪ (X \ VSN) ∪ X₁ ∪ X₂
    Y' ⊆ Y ∧ Disjoint Y' VSN ∧ Y ⊆ B ∧ (∀ z ∈ B \ Y', VertexComplete G z Y') ∧
      Gᶜ.IsAntiCompleteBetween Y' (B \ Y') ∧ B = Y' ∪ (B \ Y') ∧
      IsAnticomponent G B Y' ∧ ¬ AnticonnectedSet G B := by
  let Y : Set V := {y : V | MajorForStripSystem G J S N y}
  let X : Set V := {x : V | VertexComplete G x Y'}
  let VSN : Set V := stripSystemVertices J S
  let B : Set V := Y' ∪ (X \ VSN) ∪ X₁ ∪ X₂
  have hY'subY : Y' ⊆ Y := hY'comp.1
  have hY'disjVSN : Disjoint Y' VSN :=
    Set.disjoint_left.mpr fun _ hzY' hzS => (hY'subY hzY').1 hzS
  have hYsubB : Y ⊆ B := by
    intro z hzY
    by_cases hzY' : z ∈ Y'
    · exact Or.inl (Or.inl (Or.inl hzY'))
    · exact Or.inl (Or.inl (Or.inr
        ⟨vertexComplete_of_notMem_anticomponent hY'comp hzY hzY', hzY.1⟩))
  have hBminusComplete : ∀ z ∈ B \ Y', VertexComplete G z Y' := by
    intro z hz
    rcases hz.1 with ((hzY' | hzX₀) | hzX₁) | hzX₂
    · exact (hz.2 hzY').elim
    · exact hzX₀.1
    · exact (hX₁good hzX₁).1
    · exact (hX₂good hzX₂).1
  have hY'anti : Gᶜ.IsAntiCompleteBetween Y' (B \ Y') := fun _ hy z hz hadj =>
    hadj.2 (hBminusComplete z hz _ hy).symm
  have hBsplit : B = Y' ∪ (B \ Y') := by
    ext z
    constructor
    · intro hzB
      by_cases hzY' : z ∈ Y'
      · exact Or.inl hzY'
      · exact Or.inr ⟨hzB, hzY'⟩
    · rintro (hzY' | hzB)
      · exact Or.inl (Or.inl (Or.inl hzY'))
      · exact hzB.1
  have hY'compB : IsAnticomponent G B Y' :=
    isComponent_of_split (G := Gᶜ) (A := B) (S := Y') (C := Y') (T := B \ Y')
      (isComponent_self hY'comp.2.1) ⟨y₀, hy₀Y'⟩ hBsplit hY'anti
  have hBnotanti : ¬ AnticonnectedSet G B := by
    intro hBanti
    have heq : B = Y' := hY'compB.2.2 B hY'compB.1 subset_rfl hBanti
    obtain ⟨z, hzX₁⟩ := hX₁ne
    have hzY' : z ∈ Y' := heq ▸ (Or.inl (Or.inr hzX₁) : z ∈ B)
    exact (Set.disjoint_left.mp hY'disjVSN hzY') (hX₁good hzX₁).2
  exact ⟨hY'subY, hY'disjVSN, hYsubB, hBminusComplete, hY'anti, hBsplit, hY'compB, hBnotanti⟩

/-- There exists a vertex `v` in a strip disjoint from `S b₁ b₂` that lies in `D = Bᶜ` and outside
`X₁ ∪ X₂`. -/
private theorem exists_vertex_outside_selected_strip {V U : Type*} [Finite U] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {S : U → U → Set V} {N : U → Set V}
    (hstrip : IsJStripSystem G J S N) {b₁ b₂ : U} (hb₁b₂ : J.Adj b₁ b₂)
    {Y' X₀ X₁ X₂ : Set V}
    (hY'disjVSN : Disjoint Y' (stripSystemVertices J S))
    (hX₀disj : ∀ z ∈ X₀, z ∉ stripSystemVertices J S)
    (hX₁N : X₁ ⊆ N b₁) (hX₂N : X₂ ⊆ N b₂) :
    ∃ (c d : U) (v : V), s(c, d) ≠ s(b₁, b₂) ∧ v ∉ S b₁ b₂ ∧
      v ∈ stripSystemVertices J S ∧ v ∉ X₁ ∪ X₂ ∧ v ∈ (Y' ∪ X₀ ∪ X₁ ∪ X₂)ᶜ := by
  obtain ⟨c, d, hcd, hc₁, hc₂, hd₁, hd₂⟩ := exists_edge_avoiding_edge hJ
  obtain ⟨v, hvS⟩ := strip_nonempty hstrip hcd
  have hedgeNe : s(c, d) ≠ s(b₁, b₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hc₁ h
    · exact hc₂ h
  have hvCentral : v ∉ S b₁ b₂ := fun hv => hedgeNe (edge_eq_of_mem_strips hstrip hcd hb₁b₂ hvS hv)
  have hvVSN : v ∈ stripSystemVertices J S := strip_subset_vertices hcd hvS
  have hvN₁ : v ∉ N b₁ := fun hvN => by
    have : v ∈ S c d ∩ N b₁ := ⟨hvS, hvN⟩
    rw [strip_inter_N_eq_empty hstrip hcd hc₁.symm hd₁.symm] at this; exact this
  have hvN₂ : v ∉ N b₂ := fun hvN => by
    have : v ∈ S c d ∩ N b₂ := ⟨hvS, hvN⟩
    rw [strip_inter_N_eq_empty hstrip hcd hc₂.symm hd₂.symm] at this; exact this
  have hv12 : v ∉ X₁ ∪ X₂ := fun h => h.elim (fun h1 => hvN₁ (hX₁N h1)) (fun h2 => hvN₂ (hX₂N h2))
  have hvD : v ∈ (Y' ∪ X₀ ∪ X₁ ∪ X₂)ᶜ := by
    rintro (((hvY' | hvX₀) | hvX₁) | hvX₂)
    · exact (Set.disjoint_left.mp hY'disjVSN hvY') hvVSN
    · exact hX₀disj v hvX₀ hvVSN
    · exact hv12 (Or.inl hvX₁)
    · exact hv12 (Or.inr hvX₂)
  exact ⟨c, d, v, hedgeNe, hvCentral, hvVSN, hv12, hvD⟩

/-- A clean path `P` of length at least `3` inside `D` connecting a nonlocal pair `(a, b)`
contradicts the locality hypothesis for components outside `VSN ∪ Y`. -/
private theorem false_of_nonlocal_clean_path {V U : Type*} [Finite V] {G : SimpleGraph V}
    {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} {b₁ b₂ : U} (hb₁b₂ : J.Adj b₁ b₂)
    {B : Set V} (hYsubB : {y : V | MajorForStripSystem G J S N y} ⊆ B)
    (hlocal : ∀ F : Set V,
      IsComponent G ((stripSystemVertices J S ∪ {y : V | MajorForStripSystem G J S N y})ᶜ) F →
      LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)))
    {P : List V} {a b : V} (hP : IsPathFrom G P a b) (hP3 : 3 ≤ P.length)
    (haS : a ∈ S b₁ b₂) (hbS : b ∈ stripSystemVertices J S \ S b₁ b₂)
    (hPD : ∀ z ∈ P, z ∈ Bᶜ)
    (hPclean : ∀ z ∈ interior P, z ∉ S b₁ b₂ ∧ z ∉ stripSystemVertices J S \ S b₁ b₂)
    (hpairNotLocal : ¬ LocalForStripSystem J S N ({a, b} : Set V)) : False := by
  let Y : Set V := {y : V | MajorForStripSystem G J S N y}
  let VSN : Set V := stripSystemVertices J S
  let F : Set V := {z : V | z ∈ interior P}
  have hFconn : ConnectedSet G F := by simpa [F] using connectedSet_interior hP.isPathList
  have hFsub : F ⊆ (VSN ∪ Y)ᶜ := by
    intro z hz
    have hzClean := hPclean z hz
    have hzD := hPD z (interior_subset hz)
    rintro (hzVS | hzY)
    · exact hzClean.2 ⟨hzVS, hzClean.1⟩
    · exact hzD (hYsubB hzY)
  have hIntAt : ∀ (i : ℕ) (hi : i < P.length), 0 < i → i < P.length - 1 → P[i]'hi ∈ F := by
    intro i hi h0 hlt
    exact (mem_interior_iff_of_pathFrom hP).mpr ⟨List.getElem_mem hi,
      by rw [← getElem_zero_of_head? hP.head?_eq (by omega)]
         exact path_ne_of_ne_index hP.isPathList hi (by omega) (by omega),
      by rw [← getElem_last_of_getLast? hP.getLast?_eq (by omega)]
         exact path_ne_of_ne_index hP.isPathList hi (by omega) (by omega)⟩
  have hfmem : P[1]'(by omega) ∈ F := hIntAt 1 (by omega) (by omega) (by omega)
  have hbInt : P[P.length - 2]'(by omega) ∈ F :=
    hIntAt (P.length - 2) (by omega) (by omega) (by omega)
  obtain ⟨C, hC, hfC⟩ := exists_isComponent_mem G (VSN ∪ Y)ᶜ (hFsub hfmem)
  have hFC : F ⊆ C := subset_component hFconn hFsub hC hfmem hfC
  have haAtt : a ∈ attachments G C VSN := by
    refine ⟨strip_subset_vertices hb₁b₂ haS, P[1]'(by omega), hFC hfmem, ?_⟩
    have h := path_adj_succ hP.isPathList (i := 0) (by omega)
    rwa [getElem_zero_of_head? hP.head?_eq (by omega)] at h
  have hbAtt : b ∈ attachments G C VSN := by
    refine ⟨hbS.1, P[P.length - 2]'(by omega), hFC hbInt, ?_⟩
    have h := path_adj_succ hP.isPathList (i := P.length - 2) (by omega)
    have hidx : P.length - 2 + 1 = P.length - 1 := by omega
    have h' : G.Adj (P[P.length - 2]'(by omega)) (P[P.length - 1]'(by omega)) := by
      simpa only [hidx] using h
    rw [getElem_last_of_getLast? hP.getLast?_eq (by omega)] at h'
    exact h'.symm
  have hlocalC := hlocal C (by simpa [Y, VSN] using hC)
  exact hpairNotLocal (by
    rcases hlocalC with ⟨w, hw⟩ | ⟨c', d', hcd', hsub⟩
    · exact Or.inl ⟨w, fun z hz => hz.elim (fun h => h ▸ hw haAtt) (fun h => h ▸ hw hbAtt)⟩
    · exact Or.inr ⟨c', d', hcd', fun z hz =>
        hz.elim (fun h => h ▸ hsub haAtt) (fun h => h ▸ hsub hbAtt)⟩)

/-- Let `G` be Berge with no balanced skew partition, and let `(S, N)` be a maximal `J`-strip system
with `J` 3-connected whose rungs `R` form `L(H₀)`. Suppose every component outside the strip system
and its major vertices has local attachments, and for every anticomponent `Y'` of the set of major
vertices, the vertices complete to `Y'` saturate the strip system. Suppose also that if `L(H₀)` is
degenerate, then `H₀` and `J` are `K₃,₃` and no `J`-enlargement appears in `Gᶜ`. Then no vertex is
major for the strip system. -/
theorem majorForStripSystem_eq_empty
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V)
    (hstrip : IsJStripSystem G J S N)
    (hnoSkew : ¬ AdmitsBalancedSkewPartition G)
    (hlocal : ∀ F : Set V,
      IsComponent G
        ((stripSystemVertices J S ∪
          {y : V | MajorForStripSystem G J S N y})ᶜ) F →
      LocalForStripSystem J S N (attachments G F (stripSystemVertices J S)))
    (hsaturates :
      {y : V | MajorForStripSystem G J S N y}.Nonempty →
      ∀ Y' : Set V,
        IsAnticomponent G {y : V | MajorForStripSystem G J S N y} Y' →
        SaturatesStripSystem J S N
          ({x : V | VertexComplete G x Y'} ∩ stripSystemVertices J S))
    (n : ℕ) (H₀ : SimpleGraph (Fin n))
    (hdeg : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
        IsJEnlargement J J' ∧ Appears Gᶜ J')
    (R : U → U → List V)
    (hOldRungs : FormsLineGraph G J S N R H₀) :
    {y : V | MajorForStripSystem G J S N y} = ∅ := by
  classical
  let Y : Set V := {y : V | MajorForStripSystem G J S N y}
  by_contra hYempty
  obtain ⟨y₀, hy₀Y⟩ := Set.ne_empty_iff_nonempty.mp hYempty
  obtain ⟨Y', hY'comp, hy₀Y'⟩ := exists_isComponent_mem Gᶜ Y hy₀Y
  have hsat := hsaturates (⟨y₀, hy₀Y⟩ : Y.Nonempty) Y' hY'comp
  let X : Set V := {x : V | VertexComplete G x Y'}
  let VSN : Set V := stripSystemVertices J S
  have hsatX : SaturatesStripSystem J S N (X ∩ VSN) := by simpa [X, VSN] using hsat
  obtain ⟨b₁, b₂, hb₁b₂, hselected⟩ := exists_selected_edge (S := S) hJ X
  obtain ⟨e₁, hb₁e₁, hgood₁, he₁⟩ := exists_exceptional_end hstrip (X ∩ VSN) hsatX hb₁b₂
  obtain ⟨e₂, hb₂e₂, hgood₂, he₂⟩ := exists_exceptional_end hstrip (X ∩ VSN) hsatX hb₁b₂.symm
  let X₁ : Set V := N b₁ \ stripSystemNuv S N b₁ e₁
  let X₂ : Set V := (N b₂ \ stripSystemNuv S N b₂ e₂) \ X₁
  have hX₁good : X₁ ⊆ X ∩ VSN := by simpa [X₁] using hgood₁
  have hX₂good : X₂ ⊆ X ∩ VSN := fun z hz => hgood₂ hz.1
  have hX₁N : X₁ ⊆ N b₁ := fun _ hz => hz.1
  have hX₂N : X₂ ⊆ N b₂ := fun _ hz => hz.1.1
  have hX₁ne : X₁.Nonempty := by simpa [X₁] using end_set_nonempty hJ hstrip hb₁e₁
  have hcentralMiss : (S b₁ b₂ \ (X₁ ∪ X₂)).Nonempty :=
    exists_mem_strip_not_mem_X hstrip rfl hYempty hy₀Y hY'comp rfl rfl hsatX hb₁b₂ hselected hgood₁
      he₁ hgood₂ he₂ rfl rfl hX₁good hX₂good hX₁N hX₂N hX₁ne
  let X₀ : Set V := X \ VSN
  let B : Set V := Y' ∪ X₀ ∪ X₁ ∪ X₂
  let D : Set V := Bᶜ
  obtain ⟨hY'subY, hY'disjVSN, hYsubB, hBminusComplete, hY'anti, hBsplit, hY'compB, hBnotanti⟩ :=
    major_separator_properties hy₀Y' hY'comp hX₁good hX₂good hX₁ne
  have hDconn : ConnectedSet G D :=
    preconnected_induce_D hG hJ hstrip hnoSkew hdeg hOldRungs rfl hYempty hy₀Y hY'comp rfl rfl hsatX
      hb₁b₂ hselected hgood₁ he₁ hgood₂ he₂ rfl rfl hX₁good hX₂good hX₁N hX₂N hX₁ne hcentralMiss rfl
      rfl rfl hY'subY hY'disjVSN hYsubB hBminusComplete hY'anti hBsplit hY'compB hBnotanti
  have hnotLocalPair : ∀ a ∈ S b₁ b₂, ∀ b ∈ VSN, b ∉ S b₁ b₂ →
      a ∉ X₁ ∪ X₂ → b ∉ X₁ ∪ X₂ → ¬ LocalForStripSystem J S N ({a, b} : Set V) :=
    not_local_of_mem_strip_of_not_mem_strip hstrip rfl hYempty hy₀Y hY'comp rfl rfl hsatX hb₁b₂
      hselected hb₁e₁ hgood₁ he₁ hb₂e₂ hgood₂ he₂ rfl rfl hX₁good hX₂good hX₁N hX₂N hX₁ne
      hcentralMiss rfl rfl rfl hY'subY hY'disjVSN hYsubB hBminusComplete hY'anti hBsplit hY'compB
      hBnotanti hDconn
  obtain ⟨u, huS, hu12⟩ := hcentralMiss
  obtain ⟨c, d, v, hedgeNe, hvCentral, hvVSN, hv12, hvD⟩ :=
    exists_vertex_outside_selected_strip (X₀ := X \ VSN) hJ hstrip hb₁b₂ hY'disjVSN
      (fun _ hz => hz.2) hX₁N hX₂N
  have huD : u ∈ D := by
    simp only [D, Set.mem_compl_iff]
    rintro (((huY' | huX₀) | huX₁) | huX₂)
    · exact (Set.disjoint_left.mp hY'disjVSN huY') (strip_subset_vertices hb₁b₂ huS)
    · exact huX₀.2 (strip_subset_vertices hb₁b₂ huS)
    · exact hu12 (Or.inl huX₁)
    · exact hu12 (Or.inr huX₂)
  obtain ⟨P, a, b, hP, haS, hbS, hPD, hPclean⟩ :=
    exists_clean_path (A := S b₁ b₂) (B := VSN \ S b₁ b₂)
      hDconn huD huS hvD ⟨hvVSN, hvCentral⟩
      (Set.disjoint_sdiff_right : Disjoint (S b₁ b₂) (VSN \ S b₁ b₂))
  have ha12 : a ∉ X₁ ∪ X₂ := fun h => hPD a (List.mem_of_mem_head? hP.head?_eq)
    (h.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr)
  have hb12 : b ∉ X₁ ∪ X₂ := fun h => hPD b (List.mem_of_mem_getLast? hP.getLast?_eq)
    (h.elim (fun h1 => Or.inl (Or.inr h1)) Or.inr)
  have hpairNotLocal := hnotLocalPair a haS b hbS.1 hbS.2 ha12 hb12
  have hab : a ≠ b := fun h => hbS.2 (h ▸ haS)
  have habNonadj : ¬ G.Adj a b :=
    not_adj_path_ends hstrip rfl hYempty hy₀Y hY'comp rfl rfl hsatX hb₁b₂ hselected hgood₁ he₁
      hgood₂ he₂ rfl rfl hX₁good hX₂good hX₁N hX₂N hX₁ne rfl rfl rfl hY'subY hY'disjVSN hYsubB
      hBminusComplete hY'anti hBsplit hY'compB hBnotanti hDconn hnotLocalPair hu12 hedgeNe hvVSN
      hv12 huD hvD hP haS hbS hPD hPclean ha12 hb12 hpairNotLocal hab
  exact false_of_nonlocal_clean_path hb₁b₂ hYsubB hlocal hP
    (three_le_length_of_not_adj hP hab habNonadj) haS hbS hPD hPclean hpairNotLocal

end PaperLib.PerfectGraph
