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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry

/-!
# A minimal path with nonlocal attachments to a staircase

The attachments of a set `F` in a staircase are not local exactly when `F` crosses from one of the
two sides. Crossing from the side of `A` means that `F` has a neighbour in `A ∪ C` and a neighbour
on the banister other than `a₀`. A minimal connected set that crosses is a path. If it crosses from
the side of `A`, then only its first vertex has a neighbour in `A ∪ C`, and only its last vertex has
a neighbour on the banister other than `a₀`.

## Main definitions

* `CrossesFrom`: the set has a neighbour in `A ∪ C` and one on the banister other than `a₀`
* `MinimalCrossingPath`: the minimal path

## Main results

* `IsStaircase.not_localForStaircase_iff`: attachments that are not local
* `IsStaircase.exists_minimalCrossingPath`: a minimal path in one of the two orientations

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}

/-- The set `F` crosses from the side of `A`. Some vertex of `F` has a neighbour in `A ∪ C`, and
some vertex of `F` has a neighbour on `R₀` other than `a₀`. -/
@[expose] def CrossesFrom (G : SimpleGraph V) (A C : Set V) (a₀ : V) (R₀ : List V) (F : Set V) :
    Prop :=
  (∃ x ∈ F, ∃ u ∈ A ∪ C, G.Adj x u) ∧ ∃ x ∈ F, ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r

/-- Reversing the banister does not change crossing. -/
private theorem crossesFrom_reverse {F : Set V} :
    CrossesFrom G A C a₀ R₀.reverse F ↔ CrossesFrom G A C a₀ R₀ F := by
  simp only [CrossesFrom, List.mem_reverse]

/-- The set `F` crosses from the side of `A` if and only if its attachments in the staircase meet
`A ∪ C` and contain a vertex of `R₀` other than `a₀`. -/
private theorem crossesFrom_iff_attachments {F S : Set V} (hS : A ∪ C ∪ {v | v ∈ R₀} ⊆ S) :
    CrossesFrom G A C a₀ R₀ F ↔ (∃ u ∈ attachments G F S, u ∈ A ∪ C) ∧
      ∃ r ∈ attachments G F S, r ∈ R₀ ∧ r ≠ a₀ :=
  ⟨fun ⟨⟨x, hx, u, hu, hxu⟩, y, hy, r, hr, hra, hyr⟩ =>
    ⟨⟨u, ⟨hS (Or.inl hu), x, hx, hxu.symm⟩, hu⟩, r, ⟨hS (Or.inr hr), y, hy, hyr.symm⟩, hr, hra⟩,
    fun ⟨⟨u, ⟨_, x, hx, hux⟩, hu⟩, r, ⟨_, y, hy, hry⟩, hr, hra⟩ =>
    ⟨⟨x, hx, u, hu, hux.symm⟩, y, hy, r, hr, hra, hry.symm⟩⟩

/-- The attachments of `F` in the staircase are not local if and only if `F` crosses from the side
of `A` or from the side of `B`. -/
theorem IsStaircase.not_localForStaircase_iff (hK : IsStaircase G A C B a₀ R₀ b₀) {F : Set V} :
    ¬ LocalForStaircase A C B a₀ R₀ b₀ (attachments G F (staircaseVertices A C B R₀)) ↔
      CrossesFrom G A C a₀ R₀ F ∨ CrossesFrom G B C b₀ R₀ F := by
  have hban := hK.isBanister
  have hne := hban.ends_ne hK.stepConnected.left_nonempty
  have ha := hban.first_mem
  have hb := hban.last_mem
  have hR := hban.notMem
  have hd := hK.stepConnected.toDisjointStrip
  have hX : attachments G F (staircaseVertices A C B R₀) ⊆ staircaseVertices A C B R₀ :=
    fun _ h => h.1
  rw [crossesFrom_iff_attachments (S := staircaseVertices A C B R₀), crossesFrom_iff_attachments
    (S := staircaseVertices A C B R₀)]
  · generalize attachments G F (staircaseVertices A C B R₀) = X at hX ⊢
    simp only [LocalForStaircase, staircaseVertices, Set.subset_def, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, disjointStrip_iff, Set.disjoint_left]
      at hX hR hd ⊢
    grind
  all_goals grind [staircaseVertices]

/-- The path `f` from `f₁` to `f_k` lies outside the staircase and crosses from the side of `A`, and
no connected proper subset of its vertices crosses from either side. The vertex `f₁` is the only one
with a neighbour in `A ∪ C`, and `f_k` is the only one with a neighbour on `R₀` other than `a₀`. -/
structure MinimalCrossingPath (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (f : List V) (f₁ fk : V) : Prop where
  /-- The path goes from `f₁` to `f_k`. -/
  isPathFrom : IsPathFrom G f f₁ fk
  /-- The path avoids the staircase. -/
  notMem : ∀ x ∈ f, x ∉ staircaseVertices A C B R₀
  /-- Only `f₁` has a neighbour in `A ∪ C`. -/
  adj_left_iff : ∀ x ∈ f, (∃ u ∈ A ∪ C, G.Adj x u) ↔ x = f₁
  /-- Only `f_k` has a neighbour on the banister other than `a₀`. -/
  adj_banister_iff : ∀ x ∈ f, (∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) ↔ x = fk
  /-- A connected set of vertices of the path that crosses is the whole path. -/
  minimal : ∀ D ⊆ {x | x ∈ f}, ConnectedSet G D →
    CrossesFrom G A C a₀ R₀ D ∨ CrossesFrom G B C b₀ R₀ D → ∀ x ∈ f, x ∈ D

/-- If a minimal connected set crosses from the side of `A`, then it is the vertex set of a path as
in `MinimalCrossingPath`. -/
private theorem exists_path_of_crossesFrom {F D : Set V} (hF : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hDF : D ⊆ F) (hD : Minimal (fun D => ConnectedSet G D ∧
      (CrossesFrom G A C a₀ R₀ D ∨ CrossesFrom G B C b₀ R₀ D)) D)
    (h : CrossesFrom G A C a₀ R₀ D) :
    ∃ (f : List V) (f₁ fk : V), (∀ x ∈ f, x ∈ F) ∧
      MinimalCrossingPath G A C B a₀ R₀ b₀ f f₁ fk := by
  obtain ⟨⟨x, hx, hxA⟩, y, hy, hyR⟩ := h
  obtain ⟨p, hp, hpD⟩ := hD.prop.1.exists_isPathFrom hx hy
  obtain ⟨f, f₁, fk, hf, hfp, hL, hR⟩ :=
    hp.exists_subpath_between (L := fun x => ∃ u ∈ A ∪ C, G.Adj x u)
      (R := fun x => ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) hxA hyR
  have hfD : {x | x ∈ f} ⊆ D := fun z hz => hpD z (hfp z hz)
  obtain ⟨hf₁, hfk⟩ := hf.ends_mem
  have hDf : D ⊆ {x | x ∈ f} := hD.le_of_le ⟨hf.isPathList.connectedSet_setOf_mem,
    Or.inl ⟨⟨f₁, hf₁, (hL f₁ hf₁).2 rfl⟩, fk, hfk, (hR fk hfk).2 rfl⟩⟩ hfD
  exact ⟨f, f₁, fk, fun z hz => hDF (hfD hz), hf, fun z hz => hF (hDF (hfD hz)), hL, hR,
    fun E hE hEconn hEcross z hz => hD.le_of_le ⟨hEconn, hEcross⟩ (hE.trans hfD) (hfD hz)⟩

/-- Let `F` be a connected set outside a staircase whose attachments are not local. Then `F`
contains a path as in `MinimalCrossingPath`, possibly after exchanging the two sides of the
staircase. -/
theorem IsStaircase.exists_minimalCrossingPath [Finite V] (hK : IsStaircase G A C B a₀ R₀ b₀)
    {F : Set V} (hF : F ⊆ (staircaseVertices A C B R₀)ᶜ) (hFconn : ConnectedSet G F)
    (hFloc : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G F (staircaseVertices A C B R₀))) :
    ∃ (f : List V) (f₁ fk : V), (∀ x ∈ f, x ∈ F) ∧
      (MinimalCrossingPath G A C B a₀ R₀ b₀ f f₁ fk ∨
        MinimalCrossingPath G B C A b₀ R₀.reverse a₀ f f₁ fk) := by
  obtain ⟨D, hDF, hD⟩ := exists_minimal_le_of_wellFoundedLT
    (fun D : Set V => ConnectedSet G D ∧
      (CrossesFrom G A C a₀ R₀ D ∨ CrossesFrom G B C b₀ R₀ D)) F
    ⟨hFconn, hK.not_localForStaircase_iff.mp hFloc⟩
  rcases hD.prop.2 with h | h
  · obtain ⟨f, f₁, fk, hfF, hf⟩ := exists_path_of_crossesFrom hF hDF hD h
    exact ⟨f, f₁, fk, hfF, Or.inl hf⟩
  · rw [← staircaseVertices_swap_ends] at hF
    obtain ⟨f, f₁, fk, hfF, hf⟩ := exists_path_of_crossesFrom (b₀ := a₀) hF hDF
      (by simpa only [crossesFrom_reverse, or_comm] using hD) (crossesFrom_reverse.mpr h)
    exact ⟨f, f₁, fk, hfF, Or.inr hf⟩

/-! ### Examples -/

/-- In the complete graph on `0, 1, 2, 3`, the vertex `2` sees `0` and the end `3` of the banister
`1-3`. So the path with the only vertex `2` is a minimal crossing path. -/
example : CrossesFrom (⊤ : SimpleGraph (Fin 4)) {0} ∅ 1 [1, 3] {2} ∧
    MinimalCrossingPath (⊤ : SimpleGraph (Fin 4)) {0} ∅ ∅ 1 [1, 3] 3 [2] 2 2 := by
  refine ⟨by unfold CrossesFrom; decide, isPathFrom_singleton _ 2,
    by unfold staircaseVertices; decide, by decide, by decide, ?_⟩
  rintro D hD - (⟨⟨y, hy, -⟩, -⟩ | ⟨⟨y, hy, -⟩, -⟩) x hx <;>
    exact List.mem_singleton.mp hx ▸ List.mem_singleton.mp (hD hy) ▸ hy

end PaperLib.PerfectGraph
