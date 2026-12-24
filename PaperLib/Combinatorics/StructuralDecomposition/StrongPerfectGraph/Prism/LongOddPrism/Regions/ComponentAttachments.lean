/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.MajorOrBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Regions.VertexClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# Attachments of components around a staircase

Fix a strongly maximal staircase with strip `S`, let `A₀` and `B₀` be the left and right stars, let
`N` be the vertices complete to `A ∪ B`, and let `H` be the rest of the graph. A component of `H`
either has no attachment in `S`, or all its attachments lie in `S` and meet both `A ∪ C` and `B ∪
C`. The component containing the interior of the banister has no attachment in `S`. A component with
no attachment in `S` attaches to both `A₀` and `B₀`.

## Main results

* `component_attachments_dichotomy`: the two kinds of components
* `banister_component_no_strip_attachment`: the banister component misses the strip
* `component_attaches_both_stars`: such components see both star classes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Stated one-sidedly with the strip written `(A, C, B)`; the mirror case
`X ⊆ B ∪ B₀` is obtained by applying it to the reversed staircase. -/
private theorem noOneSidedComponent {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hskew : ¬ AdmitsBalancedSkewPartition H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀)
    (hNVS : ∀ v ∈ A ∪ B ∪ C, ¬ VertexComplete H v (A ∪ B))
    (F : Set V) (hFne : F.Nonempty)
    (hFVS : ∀ f ∈ F, f ∉ A ∪ B ∪ C)
    (hFls : ∀ f ∈ F, ¬ IsLeftStar H A C B f)
    (hFrs : ∀ f ∈ F, ¬ IsRightStar H A C B f)
    (hFN : ∀ f ∈ F, ¬ VertexComplete H f (A ∪ B))
    (hout : ∀ v : V, v ∉ F → (∃ f ∈ F, H.Adj v f) →
      v ∈ A ∨ IsLeftStar H A C B v ∨ VertexComplete H v (A ∪ B)) :
    False := by
  classical
  have hK : IsStaircase H A C B a₀ R₀ b₀ := hstairs.1.1
  have hsc : StepConnected H A C B := hK.stepConnected
  have hban : IsBanister H A C B a₀ R₀ b₀ := hK.isBanister
  have hls : IsLeftStar H A C B a₀ := hban.isLeftStar
  have hrs : IsRightStar H A C B b₀ := hban.isRightStar
  obtain ⟨⟨hAB, hAC, hBC⟩, ⟨hAne, hBne⟩, -, -, -⟩ := id hsc
  obtain ⟨aw, haw⟩ := hAne
  have hXAdisj : Disjoint ({v : V | IsLeftStar H A C B v} ∪
      {v : V | VertexComplete H v (A ∪ B)}) A := by
    refine Set.disjoint_left.mpr ?_
    rintro v (hv | hv) hvA
    · exact hv.notMem (Or.inl (Or.inl hvA))
    · exact H.irrefl (hv v (Or.inl hvA))
  have hXFdisj : Disjoint ({v : V | IsLeftStar H A C B v} ∪
      {v : V | VertexComplete H v (A ∪ B)}) F := by
    refine Set.disjoint_left.mpr ?_
    rintro v (hv | hv) hvF
    · exact hFls v hvF hv
    · exact hFN v hvF hv
  have hAFdisj : Disjoint A F :=
    Set.disjoint_left.mpr fun v hv hvF => hFVS v hvF (Or.inl (Or.inl hv))
  have hb₀R : b₀ ∈ (({v : V | IsLeftStar H A C B v} ∪
      {v : V | VertexComplete H v (A ∪ B)}) ∪ A ∪ F)ᶜ := by
    rintro (((hv | hv) | hv) | hv)
    · exact hrs.anticomplete aw (Or.inl haw) (hv.complete aw haw)
    · exact hrs.anticomplete aw (Or.inl haw) (hv aw (Or.inl haw))
    · exact hrs.notMem (Or.inl (Or.inl hv))
    · exact hFrs b₀ hv hrs
  have hdBCA : Disjoint (B ∪ C) A := by
    refine Set.disjoint_left.mpr ?_
    rintro v (hv | hv) hvA
    · exact (Set.disjoint_left.mp hAB hvA) hv
    · exact (Set.disjoint_left.mp hAC hvA) hv
  have ha₀not : a₀ ∉ (B ∪ C) ∪ A := by
    rintro ((hv | hv) | hv)
    · exact hls.notMem (Or.inl (Or.inr hv))
    · exact hls.notMem (Or.inr hv)
    · exact hls.notMem (Or.inl (Or.inl hv))
  have hbal1 := balanced_of_complete_anticomplete_vertex H hBerge (B ∪ C) A a₀
    ha₀not hls.complete hls.anticomplete
  have hFsub : F ⊆ ((B ∪ C) ∪ A)ᶜ := by
    intro f hf hc
    rcases hc with (h | h) | h
    · exact hFVS f hf (Or.inl (Or.inr h))
    · exact hFVS f hf (Or.inr h)
    · exact hFVS f hf (Or.inl (Or.inl h))
  have hFanti : H.IsAntiCompleteBetween (B ∪ C) F := by
    intro w hw f hf hadj
    have hwVS : w ∈ A ∪ B ∪ C := by
      rcases hw with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hwF : w ∉ F := fun h => hFVS w h hwVS
    rcases hout w hwF ⟨f, hf, hadj⟩ with h | h | h
    · rcases hw with hb | hc
      · exact (Set.disjoint_left.mp hAB h) hb
      · exact (Set.disjoint_left.mp hAC h) hc
    · exact h.notMem hwVS
    · exact hNVS w hwVS h
  have hbal2 := (balanced_transfer H hBerge (B ∪ C) A hbal1 F hFsub).1
    (StepConnected.connectedSet_union_right_middle hsc)
    (exists_far_neighbour_of_mem_left hsc) hFanti
  refine hskew (balancedSkewPartition_of_four_sets H hBerge
    ({v : V | IsLeftStar H A C B v} ∪ {v : V | VertexComplete H v (A ∪ B)}) A F
    (({v : V | IsLeftStar H A C B v} ∪ {v : V | VertexComplete H v (A ∪ B)}) ∪ A ∪ F)ᶜ
    (Set.union_compl_self _) hXAdisj hXFdisj ?_ hAFdisj ?_ ?_
    ⟨a₀, Or.inl hls⟩ ⟨aw, haw⟩ hFne ⟨b₀, hb₀R⟩ ?_ ?_ (Or.inr (Or.inr hbal2)))
  · exact Set.disjoint_left.mpr fun v hv hv' => hv' (Or.inl (Or.inl hv))
  · exact Set.disjoint_left.mpr fun v hv hv' => hv' (Or.inl (Or.inr hv))
  · exact Set.disjoint_left.mpr fun v hv hv' => hv' (Or.inr hv)
  · -- no edges between `F` and the rest
    intro f hf r hr hadj
    have hrF : r ∉ F := fun h => hr (Or.inr h)
    rcases hout r hrF ⟨f, hf, hadj.symm⟩ with h | h | h
    · exact hr (Or.inl (Or.inr h))
    · exact hr (Or.inl (Or.inl (Or.inl h)))
    · exact hr (Or.inl (Or.inl (Or.inr h)))
  · -- `A₀ ∪ N` is complete to `A`
    rintro x (hx | hx) y hy
    · exact hx.complete y hy
    · exact hx y (Or.inl hy)

private theorem noOneSidedComponent' {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hskew : ¬ AdmitsBalancedSkewPartition H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀)
    (hNVS : ∀ v ∈ A ∪ B ∪ C, ¬ VertexComplete H v (A ∪ B))
    (F : Set V) (hFne : F.Nonempty)
    (hFVS : ∀ f ∈ F, f ∉ A ∪ B ∪ C)
    (hFls : ∀ f ∈ F, ¬ IsLeftStar H A C B f)
    (hFrs : ∀ f ∈ F, ¬ IsRightStar H A C B f)
    (hFN : ∀ f ∈ F, ¬ VertexComplete H f (A ∪ B))
    (hout : ∀ v : V, v ∉ F → (∃ f ∈ F, H.Adj v f) →
      v ∈ B ∨ IsRightStar H A C B v ∨ VertexComplete H v (A ∪ B)) :
    False := by
  classical
  refine noOneSidedComponent H hBerge hskew B C A b₀ a₀ R₀.reverse
    (stronglyMaximalStaircase_swap.mp hstairs) ?_ F hFne ?_ ?_ ?_ ?_ ?_
  · intro v hv hc
    rw [Set.union_comm B A] at hv hc
    exact hNVS v hv hc
  · intro f hf hc
    rw [Set.union_comm B A] at hc
    exact hFVS f hf hc
  · exact fun f hf hc => hFrs f hf (isRightStar_swap.mpr hc)
  · exact fun f hf hc => hFls f hf (isLeftStar_swap.mpr hc)
  · intro f hf hc
    rw [Set.union_comm B A] at hc
    exact hFN f hf hc
  · intro v hvF hadj
    rcases hout v hvF hadj with hv | hv | hv
    · exact Or.inl hv
    · exact Or.inr (Or.inl (isRightStar_swap.mp hv))
    · refine Or.inr (Or.inr ?_)
      rw [Set.union_comm B A]
      exact hv

private theorem starDisjoint {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker H A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hmax : MaximalStaircase H A C B a₀ R₀ b₀) (hAne : A.Nonempty)
    (F : Set V)
    (hFVS : ∀ f ∈ F, f ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet H F)
    (hFls : ∀ f ∈ F, ¬ IsLeftStar H A C B f)
    (hFrs : ∀ f ∈ F, ¬ IsRightStar H A C B f)
    (hFmaj : ∀ f ∈ F, ¬ MajorForStaircase H A C B R₀ f)
    (hatt : (attachments H F (B ∪ C)).Nonempty)
    (w : V) (hw : IsLeftStar H A C B w) (hwF : ∃ f ∈ F, H.Adj w f) :
    False := by
  classical
  obtain ⟨aw, haw⟩ := hAne
  obtain ⟨x, hxBC, f₀, hf₀, hadj₀⟩ := hatt
  have hF'VS : ∀ f ∈ F ∪ ({w} : Set V), f ∉ A ∪ B ∪ C := by
    rintro f (hf | rfl)
    · exact hFVS f hf
    · exact hw.notMem
  have hF'conn : ConnectedSet H (F ∪ ({w} : Set V)) :=
    connectedSet_union_singleton hFconn hwF
  have hF'att : (attachments H (F ∪ ({w} : Set V)) (B ∪ C)).Nonempty :=
    ⟨x, hxBC, f₀, Or.inl hf₀, hadj₀⟩
  rcases major_or_banister_of_leftStar_attachment H hBerge hK4 heven h1breaker A C B a₀ b₀
      R₀
      hmax (F ∪ ({w} : Set V)) (fun f hf => hF'VS f hf) hF'conn ⟨w, Or.inr rfl, hw⟩ hF'att with
    ⟨v, hvF', hvmaj⟩ | ⟨u, v, R, hR, hban⟩
  · -- A major vertex cannot lie in `F`, and a left star is not major.
    rcases hvF' with hv | rfl
    · exact hFmaj v hv hvmaj
    · obtain ⟨-, -, ⟨y, hyB, hadjy⟩, -⟩ := hvmaj
      exact hw.anticomplete y (Or.inl hyB) hadjy
  · -- Both ends of the banister are stars, so both equal `w`, which is impossible.
    obtain ⟨hRpath, -, hlsu, hrsv, -⟩ := hban
    have huR : u ∈ R := List.mem_of_mem_head? hRpath.2.1
    have hvR : v ∈ R := List.mem_of_mem_getLast? hRpath.2.2
    have huw : u = w := by
      rcases hR u huR with h | h
      · exact absurd hlsu (hFls u h)
      · exact h
    have hvw : v = w := by
      rcases hR v hvR with h | h
      · exact absurd hrsv (hFrs v h)
      · exact h
    have hlsw : IsLeftStar H A C B w := huw ▸ hlsu
    have hrsw : IsRightStar H A C B w := hvw ▸ hrsv
    exact hrsw.anticomplete aw (Or.inl haw) (hlsw.complete aw haw)

/-- A vertex outside a component `F` of `H₀` with a neighbour in `F` lies in the strip, a star
class, or the `A ∪ B`-complete class. -/
private theorem outside_neighbour_class {V : Type*}
    {H : SimpleGraph V} {A C B F : Set V}
    (hFcomp : IsComponent H
      (Set.univ \ (A ∪ B ∪ C ∪ {v : V | IsLeftStar H A C B v} ∪
        {v : V | IsRightStar H A C B v} ∪ {v : V | VertexComplete H v (A ∪ B)})) F)
    {v : V} (hvF : v ∉ F) (hadj : ∃ f ∈ F, H.Adj v f) :
    v ∈ A ∪ B ∪ C ∨ IsLeftStar H A C B v ∨ IsRightStar H A C B v ∨
      VertexComplete H v (A ∪ B) := by
  by_cases h1 : v ∈ A ∪ B ∪ C
  · exact Or.inl h1
  by_cases h2 : IsLeftStar H A C B v
  · exact Or.inr (Or.inl h2)
  by_cases h3 : IsRightStar H A C B v
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : VertexComplete H v (A ∪ B)
  · exact Or.inr (Or.inr (Or.inr h4))
  exfalso
  obtain ⟨f, hf, hvf⟩ := hadj
  have hvH₀ : v ∈ Set.univ \ (A ∪ B ∪ C ∪ {u : V | IsLeftStar H A C B u} ∪
      {u : V | IsRightStar H A C B u} ∪ {u : V | VertexComplete H u (A ∪ B)}) := by
    refine ⟨trivial, ?_⟩
    rintro (((h | h) | h) | h)
    exacts [h1 h, h2 h, h3 h, h4 h]
  exact component_no_outside_neighbour hFcomp hvH₀ hvF f hf hvf

/-- Mirror version of `starDisjoint`: a component attaching to `A ∪ C` has no right-star neighbour.
-/
private theorem starDisjoint_right {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker H A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hmax : MaximalStaircase H A C B a₀ R₀ b₀) (hBne : B.Nonempty)
    (F : Set V)
    (hFVS : ∀ f ∈ F, f ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet H F)
    (hFls : ∀ f ∈ F, ¬ IsLeftStar H A C B f)
    (hFrs : ∀ f ∈ F, ¬ IsRightStar H A C B f)
    (hFmaj : ∀ f ∈ F, ¬ MajorForStaircase H A C B R₀ f)
    (hatt : (attachments H F (A ∪ C)).Nonempty)
    (w : V) (hw : IsRightStar H A C B w) (hwF : ∃ f ∈ F, H.Adj w f) :
    False := by
  refine starDisjoint H hBerge hK4 heven h1breaker B C A b₀ a₀ R₀.reverse
    (maximalStaircase_swap.mp hmax) hBne F ?_ hFconn ?_ ?_ ?_
    hatt w (isRightStar_swap.mp hw) hwF
  · intro f hf hc
    rw [Set.union_comm B A] at hc
    exact hFVS f hf hc
  · exact fun f hf hc => hFrs f hf (isRightStar_swap.mpr hc)
  · exact fun f hf hc => hFls f hf (isLeftStar_swap.mpr hc)
  · exact fun f hf hc => hFmaj f hf (majorForStaircase_swap.mpr hc)

/-- Assume the graph is Berge, with no appearance of `K₄`, no even prism, no 1-breaker, no 3-breaker
and no balanced skew partition, and the staircase is strongly maximal. For a component `F` of `H`
with attachment set `X` in `S ∪ A₀ ∪ B₀`, either `X` misses `S`, or `X` lies in `S` and meets both
`A ∪ C` and `B ∪ C`. -/
theorem component_attachments_dichotomy
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker H A' C' B' F Q)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker H A' C' B' a₀' R₀' b₀' x)
    (hskew : ¬ AdmitsBalancedSkewPartition H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    ∀ F : Set V, F.Nonempty → IsComponent H H₀ F →
      (attachments H F (VS ∪ A₀ ∪ B₀) ∩ VS).Nonempty →
      attachments H F (VS ∪ A₀ ∪ B₀) ⊆ VS ∧
        (attachments H F (VS ∪ A₀ ∪ B₀) ∩ (A ∪ C)).Nonempty ∧
        (attachments H F (VS ∪ A₀ ∪ B₀) ∩ (B ∪ C)).Nonempty := by
  classical
  intro VS A₀ B₀ N H₀ F hFne hFcomp hmeet
  have hK : IsStaircase H A C B a₀ R₀ b₀ := hstairs.1.1
  have hsc : StepConnected H A C B := hK.stepConnected
  obtain ⟨-, ⟨-, -, hNVSd⟩, -, -, -, hH₀, -⟩ :=
    vertex_classes_of_stronglyMaximalStaircase
      H hBerge hK4 heven h1breaker h3breaker A C B a₀ b₀ R₀ hstairs
  have hFH₀ : ∀ f ∈ F, f ∈ H₀ := fun f hf => hFcomp.1 hf
  have hFVS : ∀ f ∈ F, f ∉ A ∪ B ∪ C :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inl (Or.inl (Or.inl hc)))
  have hFls : ∀ f ∈ F, ¬ IsLeftStar H A C B f :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inl (Or.inl (Or.inr hc)))
  have hFrs : ∀ f ∈ F, ¬ IsRightStar H A C B f :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inl (Or.inr hc))
  have hFN : ∀ f ∈ F, ¬ VertexComplete H f (A ∪ B) :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inr hc)
  have hFmaj : ∀ f ∈ F, ¬ MajorForStaircase H A C B R₀ f := by
    intro f hf
    obtain ⟨-, -, -, -, hmaj⟩ := hH₀ f (hFH₀ f hf)
    exact hmaj
  have hFconn : ConnectedSet H F := hFcomp.2.1
  have hNVSall : ∀ v ∈ A ∪ B ∪ C, ¬ VertexComplete H v (A ∪ B) :=
    fun v hv hc => (Set.disjoint_left.mp hNVSd hc) hv
  have step2 := starDisjoint H hBerge hK4 heven h1breaker A C B a₀ b₀ R₀ hstairs.1
    hsc.nonempty.1 F hFVS hFconn hFls hFrs hFmaj
  have step1 := starDisjoint_right H hBerge hK4 heven h1breaker A C B a₀ b₀ R₀ hstairs.1
    hsc.nonempty.2 F hFVS hFconn hFls hFrs hFmaj
  -- If `F` attaches to `A ∪ C`, it must also attach to `B ∪ C`.
  have hAC : (attachments H F (A ∪ C)).Nonempty → (attachments H F (B ∪ C)).Nonempty := by
    intro hattAC
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hemp : ∀ v : V, v ∈ B ∪ C → (∃ f ∈ F, H.Adj v f) → False := fun v hv ha => by
      have hx : v ∈ attachments H F (B ∪ C) := ⟨hv, ha⟩
      rwa [hno] at hx
    refine noOneSidedComponent H hBerge hskew A C B a₀ b₀ R₀ hstairs hNVSall F hFne hFVS
      hFls hFrs hFN ?_
    intro v hvF hadj
    rcases outside_neighbour_class hFcomp hvF hadj with hv | hv | hv | hv
    · rcases hv with (hv | hv) | hv
      · exact Or.inl hv
      · exact (hemp v (Or.inl hv) hadj).elim
      · exact (hemp v (Or.inr hv) hadj).elim
    · exact Or.inr (Or.inl hv)
    · exact (step1 hattAC v hv hadj).elim
    · exact Or.inr (Or.inr hv)
  -- Symmetrically, if `F` attaches to `B ∪ C`, it must also attach to `A ∪ C`.
  have hBC : (attachments H F (B ∪ C)).Nonempty → (attachments H F (A ∪ C)).Nonempty := by
    intro hattBC
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hemp : ∀ v : V, v ∈ A ∪ C → (∃ f ∈ F, H.Adj v f) → False := fun v hv ha => by
      have hx : v ∈ attachments H F (A ∪ C) := ⟨hv, ha⟩
      rwa [hno] at hx
    refine noOneSidedComponent' H hBerge hskew A C B a₀ b₀ R₀ hstairs hNVSall F hFne hFVS
      hFls hFrs hFN ?_
    intro v hvF hadj
    rcases outside_neighbour_class hFcomp hvF hadj with hv | hv | hv | hv
    · rcases hv with (hv | hv) | hv
      · exact (hemp v (Or.inl hv) hadj).elim
      · exact Or.inl hv
      · exact (hemp v (Or.inr hv) hadj).elim
    · exact (step2 hattBC v hv hadj).elim
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  obtain ⟨x, ⟨-, hxF⟩, hxVS⟩ := hmeet
  have hboth : (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty := by
    rcases hxVS with (hx | hx) | hx
    · have h1 : (attachments H F (A ∪ C)).Nonempty := ⟨x, Or.inl hx, hxF⟩
      exact ⟨h1, hAC h1⟩
    · have h2 : (attachments H F (B ∪ C)).Nonempty := ⟨x, Or.inl hx, hxF⟩
      exact ⟨hBC h2, h2⟩
    · exact ⟨⟨x, Or.inr hx, hxF⟩, ⟨x, Or.inr hx, hxF⟩⟩
  obtain ⟨hAC', hBC'⟩ := hboth
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hvK, hvadj⟩
    rcases hvK with (hvVS | hvA₀) | hvB₀
    · exact hvVS
    · exact (step2 hBC' v hvA₀ hvadj).elim
    · exact (step1 hAC' v hvB₀ hvadj).elim
  · obtain ⟨y, hyAC, hyadj⟩ := hAC'
    have hyVS : y ∈ A ∪ B ∪ C := hyAC.elim (fun h => Or.inl (Or.inl h)) Or.inr
    exact ⟨y, ⟨Or.inl (Or.inl hyVS), hyadj⟩, hyAC⟩
  · obtain ⟨y, hyBC, hyadj⟩ := hBC'
    have hyVS : y ∈ A ∪ B ∪ C := hyBC.elim (fun h => Or.inl (Or.inr h)) Or.inr
    exact ⟨y, ⟨Or.inl (Or.inl hyVS), hyadj⟩, hyBC⟩

/-- Under the same hypotheses, the component of `H` containing the interior of the banister has no
attachment in the strip. -/
theorem banister_component_no_strip_attachment
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker H A' C' B' F Q)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker H A' C' B' a₀' R₀' b₀' x)
    (hskew : ¬ AdmitsBalancedSkewPartition H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    ∀ F : Set V, IsComponent H H₀ F → ({v : V | v ∈ interior R₀} ∩ F).Nonempty →
      attachments H F VS = ∅ := by
  classical
  intro VS A₀ B₀ N H₀ F hFcomp hmeetInt
  obtain ⟨z, hzint, hzF⟩ := hmeetInt
  have hFne : F.Nonempty := ⟨z, hzF⟩
  have hK : IsStaircase H A C B a₀ R₀ b₀ := hstairs.1.1
  have hban : IsBanister H A C B a₀ R₀ b₀ := hK.isBanister
  have hpath : IsPathFrom H R₀ a₀ b₀ := hban.isPathFrom
  have hlen3 : 3 ≤ pathLength R₀ := hK.three_le_length
  have hlen : 4 ≤ R₀.length := by
    have h := length_eq_pathLength_add_one hpath.1
    omega
  -- The interior of `R₀` lies inside `H₀`.
  obtain ⟨-, -, -, -, -, -, hintsub⟩ :=
    vertex_classes_of_stronglyMaximalStaircase
      H hBerge hK4 heven h1breaker h3breaker A C B a₀ b₀ R₀ hstairs
  have hintconn : ConnectedSet H {v : V | v ∈ interior R₀} :=
    connectedSet_interior hpath.isPathList
  have heq : F ∪ {v : V | v ∈ interior R₀} = F :=
    hFcomp.2.2 (F ∪ {v : V | v ∈ interior R₀}) Set.subset_union_left
      (Set.union_subset hFcomp.1 hintsub)
      (connectedSet_union hFcomp.2.1 hintconn (Or.inl ⟨z, hzF, hzint⟩))
  have hsub : {v : V | v ∈ interior R₀} ⊆ F := by
    intro v hv
    have hmem : v ∈ F ∪ {u : V | u ∈ interior R₀} := Or.inr hv
    rwa [heq] at hmem
  have h1int : (R₀[1]'(by omega)) ∈ interior R₀ :=
    getElem_mem_interior hpath.1 (by omega) (by omega) (by omega)
  have h0 : (R₀[0]'(by omega)) = a₀ := getElem_zero_of_head? hpath.2.1 (by omega)
  have hadj : H.Adj a₀ (R₀[1]'(by omega)) := by
    have h := path_adj_succ hpath.1 (i := 0) (by omega)
    rwa [h0] at h
  -- If `F` attached to the strip, the dichotomy would place the left star `a₀` in the strip.
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨x, hxVS, hxadj⟩
  obtain ⟨hXsub, -, -⟩ := component_attachments_dichotomy H hBerge hK4 heven h1breaker h3breaker
    hskew A C B a₀ b₀ R₀ hstairs F hFne hFcomp ⟨x, ⟨Or.inl (Or.inl hxVS), hxadj⟩, hxVS⟩
  have ha₀X : a₀ ∈ attachments H F (VS ∪ A₀ ∪ B₀) :=
    ⟨Or.inl (Or.inr hban.isLeftStar), (R₀[1]'(by omega)), hsub h1int, hadj⟩
  exact hban.isLeftStar.notMem (hXsub ha₀X)

/-- Under the same hypotheses, a component of `H` with no attachment in the strip attaches to both
`A₀` and `B₀`. -/
theorem component_attaches_both_stars
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker H A' C' B' F Q)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker H A' C' B' a₀' R₀' b₀' x)
    (hskew : ¬ AdmitsBalancedSkewPartition H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    ∀ F : Set V, F.Nonempty → IsComponent H H₀ F → attachments H F VS = ∅ →
      (attachments H F A₀).Nonempty ∧ (attachments H F B₀).Nonempty := by
  classical
  intro VS A₀ B₀ N H₀ F hFne hFcomp hnoatt
  obtain ⟨-, ⟨-, -, hNVSd⟩, -, -, -, -, -⟩ :=
    vertex_classes_of_stronglyMaximalStaircase
      H hBerge hK4 heven h1breaker h3breaker A C B a₀ b₀ R₀ hstairs
  have hFH₀ : ∀ f ∈ F, f ∈ H₀ := fun f hf => hFcomp.1 hf
  have hFVS : ∀ f ∈ F, f ∉ A ∪ B ∪ C :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inl (Or.inl (Or.inl hc)))
  have hFls : ∀ f ∈ F, ¬ IsLeftStar H A C B f :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inl (Or.inl (Or.inr hc)))
  have hFrs : ∀ f ∈ F, ¬ IsRightStar H A C B f :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inl (Or.inr hc))
  have hFN : ∀ f ∈ F, ¬ VertexComplete H f (A ∪ B) :=
    fun f hf hc => (hFH₀ f hf).2 (Or.inr hc)
  have hNVSall : ∀ v ∈ A ∪ B ∪ C, ¬ VertexComplete H v (A ∪ B) :=
    fun v hv hc => (Set.disjoint_left.mp hNVSd hc) hv
  have hnoVS : ∀ v : V, v ∈ A ∪ B ∪ C → (∃ f ∈ F, H.Adj v f) → False := fun v hv ha => by
    have hx : v ∈ attachments H F VS := ⟨hv, ha⟩
    rwa [hnoatt] at hx
  constructor
  · -- Missing `A₀` forces all outside neighbours into `B ∪ B₀ ∪ N`.
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hnoA₀ : ∀ v : V, IsLeftStar H A C B v → (∃ f ∈ F, H.Adj v f) → False := fun v hv ha => by
      have hx : v ∈ attachments H F A₀ := ⟨hv, ha⟩
      rwa [hno] at hx
    refine noOneSidedComponent' H hBerge hskew A C B a₀ b₀ R₀ hstairs hNVSall F hFne hFVS
      hFls hFrs hFN ?_
    intro v hvF hadj
    rcases outside_neighbour_class hFcomp hvF hadj with hv | hv | hv | hv
    · exact (hnoVS v hv hadj).elim
    · exact (hnoA₀ v hv hadj).elim
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · -- Symmetrically, missing `B₀` forces all outside neighbours into `A ∪ A₀ ∪ N`.
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hnoB₀ : ∀ v : V, IsRightStar H A C B v → (∃ f ∈ F, H.Adj v f) → False := fun v hv ha => by
      have hx : v ∈ attachments H F B₀ := ⟨hv, ha⟩
      rwa [hno] at hx
    refine noOneSidedComponent H hBerge hskew A C B a₀ b₀ R₀ hstairs hNVSall F hFne hFVS
      hFls hFrs hFN ?_
    intro v hvF hadj
    rcases outside_neighbour_class hFcomp hvF hadj with hv | hv | hv | hv
    · exact (hnoVS v hv hadj).elim
    · exact Or.inr (Or.inl hv)
    · exact (hnoB₀ v hv hadj).elim
    · exact Or.inr (Or.inr hv)

end PaperLib.PerfectGraph
