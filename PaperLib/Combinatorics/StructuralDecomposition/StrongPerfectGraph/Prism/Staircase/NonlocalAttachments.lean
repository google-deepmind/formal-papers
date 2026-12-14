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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrismOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CompleteFirstVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.MinimalNonlocalPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Connected sets with nonlocal attachments

Let `F` be a connected set outside a maximal staircase whose attachments are not local. Then `F`
contains a major vertex, or a banister with no edges to the old banister, or a path from a star to a
vertex with a neighbour on the old banister away from that star's end.

## Main results

* `major_or_banister_or_star_path_of_not_local`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Swapping `A` and `B` and reversing `R₀` preserves `LocalForStaircase`. -/
private theorem localForStaircase_swap (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (X : Set V) :
    LocalForStaircase A C B a₀ R₀ b₀ X ↔
      LocalForStaircase B C A b₀ R₀.reverse a₀ X := by
  simp only [LocalForStaircase, List.mem_reverse]
  constructor
  · rintro (h | h | h | h)
    · refine Or.inl (fun x hx => ?_)
      rcases h hx with (hxA | hxB) | hxC
      · exact Or.inl (Or.inr hxA)
      · exact Or.inl (Or.inl hxB)
      · exact Or.inr hxC
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · rintro (h | h | h | h)
    · refine Or.inl (fun x hx => ?_)
      rcases h hx with (hxB | hxA) | hxC
      · exact Or.inl (Or.inr hxB)
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr hxC
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

/-- Swapping `A` and `B` and reversing `R₀` transfers the nonlocal attachment outcomes back. -/
private theorem nonlocal_outcome_swap
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V) (F : Set V)
    (h :
      (∃ w ∈ F, MajorForStaircase G B C A R₀.reverse w) ∨
      (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G B C A u R v ∧
        G.IsAntiCompleteBetween {w : V | w ∈ R} {w : V | w ∈ R₀.reverse}) ∨
      (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsPathFrom G R u v ∧
        ((IsLeftStar G B C A u ∧ (∃ x ∈ R₀.reverse, x ≠ b₀ ∧ G.Adj v x) ∧
            G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (B ∪ A ∪ C)) ∨
          (IsRightStar G B C A u ∧ (∃ x ∈ R₀.reverse, x ≠ a₀ ∧ G.Adj v x) ∧
            G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (B ∪ A ∪ C))))) :
    (∃ w ∈ F, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v ∧
      G.IsAntiCompleteBetween {w : V | w ∈ R} {w : V | w ∈ R₀}) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsPathFrom G R u v ∧
      ((IsLeftStar G A C B u ∧ (∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)) ∨
        (IsRightStar G A C B u ∧ (∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)))) := by
  rcases h with hmajor | hbanister | hpath
  · obtain ⟨w, hwF, hw⟩ := hmajor
    exact Or.inl ⟨w, hwF,
      majorForStaircase_swap.mpr hw⟩
  · obtain ⟨u, v, R, hRF, hban, hanti⟩ := hbanister
    refine Or.inr (Or.inl ⟨v, u, R.reverse, ?_, ?_, ?_⟩)
    · intro w hw
      exact hRF w (List.mem_reverse.mp hw)
    · obtain ⟨hR, hout, hleft, hright, hinterior⟩ := hban
      refine ⟨isPathFrom_reverse hR, ?_,
        isLeftStar_swap.mpr hright,
        isRightStar_swap.mpr hleft, ?_⟩
      · intro w hw
        have hw' := hout w (List.mem_reverse.mp hw)
        intro hwABC
        apply hw'
        rcases hwABC with (hwA | hwB) | hwC
        · exact Or.inl (Or.inr hwA)
        · exact Or.inl (Or.inl hwB)
        · exact Or.inr hwC
      · intro w hw
        have hw' := hinterior
          (mem_interior_reverse.mp hw)
        intro _ hx
        apply hw'
        rcases hx with (hxA | hxB) | hxC
        · exact Or.inl (Or.inr hxA)
        · exact Or.inl (Or.inl hxB)
        · exact Or.inr hxC
    · intro _ hx _ hy
      exact hanti (List.mem_reverse.mp hx) (List.mem_reverse.mpr hy)
  · obtain ⟨u, v, R, hRF, hR, hstars⟩ := hpath
    refine Or.inr (Or.inr ⟨u, v, R, hRF, hR, ?_⟩)
    rcases hstars with ⟨hleft, ⟨x, hxR, hxb₀, hvx⟩, hanti⟩ |
      ⟨hright, ⟨x, hxR, hxa₀, hvx⟩, hanti⟩
    · refine Or.inr ⟨
        isRightStar_swap.mpr hleft,
        ⟨x, List.mem_reverse.mp hxR, hxb₀, hvx⟩, ?_⟩
      intro _ hw _ hy
      apply hanti hw
      rcases hy with (hyA | hyB) | hyC
      · exact Or.inl (Or.inr hyA)
      · exact Or.inl (Or.inl hyB)
      · exact Or.inr hyC
    · refine Or.inl ⟨
        isLeftStar_swap.mpr hright,
        ⟨x, List.mem_reverse.mp hxR, hxa₀, hvx⟩, ?_⟩
      intro _ hw _ hy
      apply hanti hw
      rcases hy with (hyA | hyB) | hyC
      · exact Or.inl (Or.inr hyA)
      · exact Or.inl (Or.inl hyB)
      · exact Or.inr hyC

/-- The singleton case of `major_or_banister_or_star_path_of_not_local`. -/
private theorem major_or_banister_or_star_path_of_singleton [Finite V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V) (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F F' : Set V) (f : List V) (f₁ fk : V)
    (hFsub : F' ⊆ F) (hFoutside : F' ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hF'nonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G F' (staircaseVertices A C B R₀)))
    (hFvertices : {w : V | w ∈ f} = F') (hpath : IsPathFrom G f f₁ fk) (hlength : ¬ 2 ≤ f.length) :
    (∃ w ∈ F, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v ∧
      G.IsAntiCompleteBetween {w : V | w ∈ R} {w : V | w ∈ R₀}) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsPathFrom G R u v ∧
      ((IsLeftStar G A C B u ∧ (∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)) ∨
        (IsRightStar G A C B u ∧ (∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)))) := by
  have hlenPos : 0 < f.length := List.length_pos_of_ne_nil hpath.ne_nil
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : f.length = 1)
  have hFsingle : F' = ({x} : Set V) := by simpa using hFvertices.symm
  have hxF' : x ∈ F' := by rw [hFsingle]; exact Set.mem_singleton x
  have hxF : x ∈ F := hFsub hxF'
  rcases staircase_vertex_cases G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK x (hFoutside hxF') with
      hminor | hmajor | hstars
  · exfalso
    apply hF'nonlocal
    have hatt : attachments G F' (staircaseVertices A C B R₀) =
        G.neighborSet x ∩ staircaseVertices A C B R₀ := by
      ext z
      refine ⟨fun ⟨hzK, y, hyF, hzy⟩ => ?_, fun ⟨hxz, hzK⟩ => ⟨hzK, x, hxF', hxz.symm⟩⟩
      rw [hFsingle] at hyF
      exact ⟨((hyF : y = x) ▸ hzy).symm, hzK⟩
    rw [hatt]
    exact hminor.1.2
  · exact Or.inl ⟨x, hxF, hmajor.1⟩
  · refine Or.inr (Or.inr ⟨x, x, [x], fun w hw => (List.mem_singleton.mp hw) ▸ hxF,
      ⟨isPathList_singleton G x, rfl, rfl⟩, ?_⟩)
    rcases hstars with ⟨hleft, hr⟩ | ⟨hright, hr⟩
    · exact Or.inl ⟨hleft, hr, by simp [SimpleGraph.IsAntiCompleteBetween]⟩
    · exact Or.inr ⟨hright, hr, by simp [SimpleGraph.IsAntiCompleteBetween]⟩

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be maximal, and let `F` be a connected set outside it whose attachments in the staircase
are not local. Then `F` contains a major vertex, or a banister `u-R-v` with no edges to `R₀`, or a
path `u-R-v` with no vertex other than `u` attached to the strip, where `u` is a left star and `v`
has a neighbour in `R₀ \ a₀`, or `u` is a right star and `v` has a neighbour in `R₀ \ b₀`. This is
statement 12.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem major_or_banister_or_star_path_of_not_local [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (hFK : F ⊆ (staircaseVertices A C B R₀)ᶜ) (hFconn : ConnectedSet G F)
    (hFloc : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G F (staircaseVertices A C B R₀))) :
    (∃ w ∈ F, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v ∧
      G.IsAntiCompleteBetween {w : V | w ∈ R} {w : V | w ∈ R₀}) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsPathFrom G R u v ∧
      ((IsLeftStar G A C B u ∧ (∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)) ∨
        (IsRightStar G A C B u ∧ (∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)))) := by
  classical
  obtain ⟨F', f, f₁, fk, hFsub, hFoutside, hF'conn, hF'nonlocal, hminimal,
      hFvertices, hpath, hpackage⟩ :=
    exists_minimal_nonlocal_path G A C B a₀ b₀ R₀ F hK.1 hFK hFconn hFloc
  by_cases hlength : 2 ≤ f.length
  · rcases hpackage with hleft | hright
    · rcases hleft with ⟨hleftAttach, hleftUnique, hrungAttach, hrungUnique⟩
      by_cases hcomplete : VertexComplete G f₁ A
      · exact major_or_banister_or_star_path_of_complete_first_vertex
          G A C B a₀ b₀ R₀ F F' f f₁ fk hG hK4 hprism hK hFsub hFoutside hminimal hFvertices
          hpath hlength hleftUnique hrungAttach hrungUnique hcomplete
      · exact outcome_of_nonlocal_path_not_left_complete
          G A C B a₀ b₀ R₀ F F' f f₁ fk hG hK4 hprism hK hFsub hFoutside hF'conn hminimal
          hFvertices hpath hleftAttach hleftUnique hrungAttach hcomplete
    · rcases hright with ⟨hrightAttach, hrightUnique, hrungAttach, hrungUnique⟩
      have hvertices : staircaseVertices B C A R₀.reverse = staircaseVertices A C B R₀ :=
        staircaseVertices_swap_ends A C B R₀
      have houtsideSwap : F' ⊆ (staircaseVertices B C A R₀.reverse)ᶜ := hvertices ▸ hFoutside
      have hminimalSwap : ∀ D : Set V, D ⊂ F' → ConnectedSet G D →
          LocalForStaircase B C A b₀ R₀.reverse a₀
            (attachments G D (staircaseVertices B C A R₀.reverse)) := fun D hDF hDconn => by
        rw [hvertices]
        exact (localForStaircase_swap A C B a₀ b₀ R₀ _).mp (hminimal D hDF hDconn)
      have hrungAttach' : ∃ r ∈ R₀.reverse, r ≠ b₀ ∧ G.Adj fk r := by
        simpa only [List.mem_reverse] using hrungAttach
      have hrungUnique' : ∀ x ∈ F', (∃ r ∈ R₀.reverse, r ≠ b₀ ∧ G.Adj x r) → x = fk := by
        simpa only [List.mem_reverse] using hrungUnique
      by_cases hcomplete : VertexComplete G f₁ B
      · exact nonlocal_outcome_swap G A C B a₀ b₀ R₀ F
          (major_or_banister_or_star_path_of_complete_first_vertex
            G B C A b₀ a₀ R₀.reverse F F' f f₁ fk hG hK4 hprism (maximalStaircase_swap.mp hK)
            hFsub houtsideSwap hminimalSwap hFvertices hpath hlength hrightUnique hrungAttach'
            hrungUnique' hcomplete)
      · exact nonlocal_outcome_swap G A C B a₀ b₀ R₀ F
          (outcome_of_nonlocal_path_not_left_complete
            G B C A b₀ a₀ R₀.reverse F F' f f₁ fk hG hK4 hprism (maximalStaircase_swap.mp hK)
            hFsub houtsideSwap hF'conn hminimalSwap hFvertices hpath hrightAttach hrightUnique
            hrungAttach' hcomplete)
  · exact major_or_banister_or_star_path_of_singleton G hG hK4 hprism hbreaker A C B a₀ b₀ R₀ hK
      F F' f f₁ fk hFsub hFoutside hF'nonlocal hFvertices.symm hpath hlength

end PaperLib.PerfectGraph
