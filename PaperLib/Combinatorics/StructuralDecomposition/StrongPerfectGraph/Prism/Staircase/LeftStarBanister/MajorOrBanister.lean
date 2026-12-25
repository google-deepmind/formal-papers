/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.AvoidedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterFromPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.LeftStarPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle

/-!
# A major vertex or a banister in a set with a left-star

Let `F` be a connected set outside the strip of a maximal staircase that contains a left-star and
has a neighbour in `B ∪ C`. Then `F` contains a major vertex or a banister. Here `F` may meet the
banister of the staircase.

If not, then `F` contains a path `f₁-⋯-f_k` from a left-star to the only vertex with a neighbour in
`B ∪ C`, with no right-star. A connected part of the path that avoids `f₁` and `R₀` contains no
star, so by statement 12.2 its attachments to the staircase are local. This gives the following
steps.

1. The path avoids `R₀`, and no vertex after `f₁` has a neighbour on `R₀` other than `b₀`.
2. Some step `a₁-R₁-b₁, a₂-R₂-b₂` has a neighbour of `f_k` in `R₁ \ {a₁}`, and no vertex after `f₁`
   has a neighbour on `R₂`.
3. The vertex `b₀` sees a vertex of the path before `f_k`. If it saw only `f_k`, then the path would
   be a banister. If it saw none, then `f₁` would link onto the triangle `{b₁, b₂, b₀}`.
4. The path up to the first neighbour of `b₀`, followed by `b₀`, is a banister. It forms a prism
   with `R₁` and `R₂`. The rest of the path sees two paths of this prism and not `R₂`, so it sees
   `a₁` and `b₀`. This contradicts that its attachments are local.

## Main results

* `major_or_banister_of_leftStar`: a major vertex or a banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ f : List V} {f₁ fk : V}

/-- The setting of the proof by contradiction. The graph is Berge with no appearance of `K₄`, no
even prism and no 1-breaker, the staircase is maximal, and the path `f` from the left-star `f₁`
contains no major vertex and no banister. -/
private structure Setting (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (f : List V) (f₁ fk : V) : Prop
    extends MaximalStaircase G A C B a₀ R₀ b₀, OneBreakerFree G where
  path : LeftStarPath G A C B f f₁ fk
  not_major : ∀ x ∈ f, ¬ MajorForStaircase G A C B R₀ x
  not_isBanister : ∀ u v R, (∀ w ∈ R, w ∈ f) → ¬ IsBanister G A C B u R v

namespace Setting

private theorem ends_mem (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) : f₁ ∈ f ∧ fk ∈ f :=
  h.path.isPathFrom.ends_mem

private theorem isLeftStar (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) : IsLeftStar G A C B f₁ :=
  (h.path.isLeftStar_iff f₁ h.ends_mem.1).2 rfl

private theorem ends_ne (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) : f₁ ≠ fk := by
  obtain ⟨y, hy, hfy⟩ := (h.path.adj_right_iff fk h.ends_mem.2).2 rfl
  exact fun he => h.isLeftStar.anticomplete y hy (he ▸ hfy)

private theorem right_notMem (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) : b₀ ∉ f :=
  fun hb => h.path.not_isRightStar b₀ hb h.isBanister.isRightStar

/-- A connected part of the path without `f₁` and off `R₀` does not cross. -/
private theorem not_crossesFrom [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) {D : Set V}
    (hD : D ⊆ {x | x ∈ f} \ {f₁}) (hDconn : ConnectedSet G D) (hDR : ∀ x ∈ D, x ∉ R₀) :
    ¬ CrossesFrom G A C a₀ R₀ D ∧ ¬ CrossesFrom G B C b₀ R₀ D := by
  rw [← not_or, ← h.not_localForStaircase_iff]
  intro hloc
  have hno : ∀ u ∈ D, ¬ IsLeftStar G A C B u := fun u hu hstar =>
    (hD hu).2 ((h.path.isLeftStar_iff u (hD hu).1).1 hstar)
  rcases major_or_banister_or_starPath_of_not_local h.toOneBreakerFree h.toMaximalStaircase
      (fun x hx => not_or.mpr ⟨hDR x hx, h.path.notMem x (hD hx).1⟩) hDconn hloc with
    ⟨x, hx, hmaj⟩ | ⟨u, v, R, hR, hban, -⟩ | ⟨u, v, R, hR, hstar | hstar⟩
  · exact h.not_major x (hD hx).1 hmaj
  · exact hno u (hR u hban.first_mem) hban.isLeftStar
  · exact hno u (hR u hstar.isPathFrom.ends_mem.1) hstar.isLeftStar
  · exact h.path.not_isRightStar u (hD (hR u hstar.isPathFrom.ends_mem.1)).1
      (isRightStar_swap.mpr hstar.isLeftStar)

/-- The path avoids `R₀`, and no vertex other than `f₁` has a neighbour on `R₀` other than `b₀`. -/
private theorem off_banister [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) :
    (∀ x ∈ f, x ∉ R₀) ∧ ∀ x ∈ f, x ≠ f₁ → ∀ r ∈ R₀, G.Adj x r → r = b₀ := by
  have hf := h.path.isPathFrom
  have hban := h.isBanister
  -- Otherwise take the last vertex `f[k]` that breaks this.
  suffices hno : ¬ ∃ x ∈ f, x ∈ R₀ ∨ x ≠ f₁ ∧ ∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj x r by
    push Not at hno
    exact ⟨fun x hx => (hno x hx).1, fun x hx hxf r hr hxr =>
      by_contra fun hrb => (hno x hx).2 hxf r hr hrb hxr⟩
  intro hex
  obtain ⟨k, hkmax⟩ := exists_isGreatest_positions hex
  have hk := lt_length_of_mem_positions hkmax.1
  obtain ⟨hsuf, hQ⟩ := hf.drop_of_isGreatest hkmax
  obtain ⟨hkmem, hfkmem⟩ := hsuf.ends_mem
  obtain ⟨y, hy, hfy⟩ := (h.path.adj_right_iff fk h.ends_mem.2).2 rfl
  by_cases hkR : f[k] ∈ R₀
  · -- The next vertex sees `f[k] ≠ b₀`, so it also breaks this.
    have hkb : f[k] ≠ b₀ := fun he => h.right_notMem (he ▸ List.getElem_mem hk)
    have hne : f[k] ≠ fk := fun he =>
      ((hban.adj_iff (hy.imp_left Or.inr) (he ▸ hkR)).1 hfy.symm).elim
        (fun hA => hy.elim (h.stepConnected.disjoint_left_right.notMem_of_mem_left hA.1)
          (h.stepConnected.disjoint_left_middle.notMem_of_mem_left hA.1))
        fun hB => hkb (he.trans hB.2)
    have hk1 := hf.succ_lt_of_getElem_ne hk hne
    have hadj : G.Adj f[k] f[k + 1] := (hf.adj_iff (by omega) hk1).2 (Or.inl rfl)
    have hmem : f[k + 1] ∈ f.drop k :=
      mem_drop_iff_exists_le_getElem.mpr ⟨k + 1, hk1, by omega, rfl⟩
    refine hadj.ne ((hQ _ hmem).1 (Or.inr ⟨fun he => ?_, _, hkR, hkb, hadj.symm⟩)).symm
    exact hf.notMem_drop_head (Nat.succ_pos k)
      (he ▸ mem_drop_iff_exists_le_getElem.mpr ⟨k + 1, hk1, le_rfl, rfl⟩)
  · -- The path from `f[k]` on crosses.
    obtain ⟨hkf, r, hr, hrb, hkr⟩ := ((hQ _ hkmem).2 rfl).resolve_left hkR
    refine (h.not_crossesFrom (D := {x | x ∈ f.drop k}) (fun x hx => ⟨List.mem_of_mem_drop hx, ?_⟩)
      hsuf.isPathList.connectedSet_setOf_mem
      fun x hx hxR => hkR ((hQ x hx).1 (Or.inl hxR) ▸ hxR)).2
      ⟨⟨fk, hfkmem, y, hy, hfy⟩, _, hkmem, r, hr, hrb, hkr⟩
    rintro rfl
    exact hf.notMem_drop_head (hf.pos_of_getElem_ne hk hkf) hx

private theorem notMem_staircase [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) :
    ∀ x ∈ f, x ∉ staircaseVertices A C B R₀ :=
  fun x hx => not_or.mpr ⟨h.off_banister.1 x hx, h.path.notMem x hx⟩

/-- A connected part of the path without `f₁` does not see both `b₀` and `A ∪ C`. -/
private theorem not_adj_left [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) {D : Set V}
    (hD : D ⊆ {x | x ∈ f} \ {f₁}) (hDconn : ConnectedSet G D) (hb₀ : ∃ x ∈ D, G.Adj b₀ x) :
    ∀ x ∈ D, ∀ y ∈ A ∪ C, ¬ G.Adj x y := by
  intro x hx y hy hxy
  obtain ⟨z, hz, hbz⟩ := hb₀
  have hban := h.isBanister
  exact (h.not_crossesFrom hD hDconn fun x hx => h.off_banister.1 x (hD hx).1).1
    ⟨⟨x, hx, y, hy, hxy⟩, z, hz, b₀, hban.last_mem,
      (hban.ends_ne h.stepConnected.left_nonempty).symm, hbz.symm⟩

/-- There is a step `a₁-R₁-b₁, a₂-R₂-b₂` such that `f_k` has a neighbour in `R₁ \ {a₁}`, and no
vertex of the path other than `f₁` has a neighbour on `R₂`. -/
private theorem exists_step [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) :
    ∃ (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V), IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧
      (∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj fk y) ∧ ∀ x ∈ f, x ≠ f₁ → ∀ y ∈ R₂, ¬ G.Adj x y := by
  have hfk := h.ends_mem.2
  have hnotB : ¬ VertexComplete G fk B := fun hB =>
    (isRightStar_or_major_of_vertexComplete h.toOneBreakerFree h.toMaximalStaircase
      (h.notMem_staircase fk hfk) hB).elim (h.path.not_isRightStar fk hfk) (h.not_major fk hfk)
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hy, hb₂⟩ :=
    h.stepConnected.exists_step_adj_right ((h.path.adj_right_iff fk hfk).2 rfl) hnotB
  refine ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hy, fun x hx hxf y hyR hxy => ?_⟩
  have hR₂ := hstep.rung₂
  have hno : ∀ x ∈ f, ¬ G.Adj x b₂ := fun x hx hxb =>
    hb₂ ((h.path.adj_right_iff x hx).1 ⟨b₂, Or.inl hR₂.right_mem, hxb⟩ ▸ hxb)
  have hyb : y ≠ b₂ := fun he => hno x hx (he ▸ hxy)
  have hconn := h.path.isPathFrom.connectedSet_sdiff_first
  rcases (h.isBanister.isPrism hstep).exists_adj_or_adj_ends (m := 0) (i := 1) (j := 2)
      h.toEvenPrismFree (F := {x | x ∈ f} \ {f₁})
      (fun x hx => hstep.notMem_prism (h.notMem_staircase x hx.1)) hconn (by decide)
      ⟨fk, ⟨hfk, h.ends_ne.symm⟩, hy⟩ ⟨x, ⟨hx, hxf⟩, y, hyR, hyb, hxy⟩ with
    ⟨z, hz, r, hr, hzr⟩ | ⟨-, hends⟩
  · obtain rfl := h.off_banister.2 z hz.1 hz.2 r hr hzr
    have hyAC : y ∈ A ∪ C := (hR₂.mem_strip y hyR).elim
      (fun hyAB => hyAB.elim Or.inl fun hyB => absurd (hR₂.eq_right y hyR hyB) hyb) Or.inr
    exact h.not_adj_left subset_rfl hconn ⟨z, hz, hzr.symm⟩ x ⟨hx, hxf⟩ y hyAC hxy
  · obtain ⟨z, hz, hzb⟩ := (hends 2 (by decide)).2
    exact hno z hz.1 hzb

/-- If `b₀` has no neighbour in the path, then `f₁` has a neighbour on `R₀` other than `a₀`, because
the whole path crosses. -/
private theorem exists_adj_banister [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk)
    (hno : ∀ x ∈ f, ¬ G.Adj b₀ x) : ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj f₁ r := by
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hy, hR₂no⟩ := h.exists_step
  have hR₂ := hstep.rung₂
  have hban := h.isBanister
  have hf₁ := h.isLeftStar
  obtain ⟨hf₁f, hfkf⟩ := h.ends_mem
  have hconn := h.path.isPathFrom.isPathList.connectedSet_setOf_mem
  obtain ⟨x, hx, r, hr, hxr⟩ : ∃ x ∈ f, ∃ r ∈ R₀, G.Adj x r := by
    refine ((hban.isPrism hstep).exists_adj_or_adj_ends (m := 0) (i := 1) (j := 2)
      h.toEvenPrismFree (fun x hx => hstep.notMem_prism (h.notMem_staircase x hx))
      hconn (by decide) ⟨fk, hfkf, hy⟩ ⟨f₁, hf₁f, a₂, hR₂.first_mem, hR₂.ends_ne hban.disjoint,
        hf₁.complete a₂ hR₂.left_mem⟩).resolve_right fun ⟨_, hends⟩ => ?_
    obtain ⟨x, hx, hxb⟩ := (hends 2 (by decide)).2
    exact hR₂no x hx (fun he => hf₁.anticomplete b₂ (Or.inl hR₂.right_mem) (he ▸ hxb)) b₂
      hR₂.last_mem hxb
  rcases major_or_banister_or_starPath_of_not_local h.toOneBreakerFree h.toMaximalStaircase
      (F := {x | x ∈ f}) h.notMem_staircase hconn (h.not_localForStaircase_iff.mpr (Or.inr
        ⟨⟨fk, hfkf, (h.path.adj_right_iff fk hfkf).2 rfl⟩, x, hx, r, hr,
          fun he => hno x hx (he ▸ hxr.symm), hxr⟩)) with
    ⟨x, hx, hmaj⟩ | ⟨u, v, R, hR, hban, -⟩ | ⟨u, v, R, hR, hstar | hstar⟩
  · exact absurd hmaj (h.not_major x hx)
  · exact absurd hban (h.not_isBanister u v R hR)
  · obtain ⟨r, hr, hra, hvr⟩ := hstar.exists_adj_banister
    have hvf := hR v hstar.isPathFrom.ends_mem.2
    have hv : v = f₁ := by_contra fun hvf₁ =>
      hno v hvf (h.off_banister.2 v hvf hvf₁ r hr hvr ▸ hvr.symm)
    exact ⟨r, hr, hra, hv ▸ hvr⟩
  · exact absurd (isRightStar_swap.mpr hstar.isLeftStar)
      (h.path.not_isRightStar u (hR u hstar.isPathFrom.ends_mem.1))

/-- The vertex `b₀` has a neighbour in the path. Otherwise `f₁` can be linked onto the triangle
`{b₁, b₂, b₀}`, through the rest of the path and `R₁`, through `R₂`, and through `R₀`. But `f₁` sees
neither `b₁` nor `b₂`. -/
private theorem exists_adj_right [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) :
    ∃ x ∈ f, G.Adj b₀ x := by
  by_contra! hno
  obtain ⟨r, hr, hra, hfr⟩ := h.exists_adj_banister hno
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, ⟨y, hy, hya, hfy⟩, hR₂no⟩ := h.exists_step
  have hR₁ := hstep.rung₁
  have hR₂ := hstep.rung₂
  have hban := h.isBanister
  have hf₁ := h.isLeftStar
  have hprism := hban.isPrism hstep
  have hf2 := h.path.isPathFrom.two_le_length_of_ends_ne h.ends_ne
  have hf₂ : G.Adj f₁ f[1] := h.path.isPathFrom.adj_second hf2
  have hS₁ : ∀ x ∈ ({x | x ∈ f} \ {f₁}) ∪ ({x | x ∈ R₁} \ {a₁}), ∀ z ∈ {z | z ∈ R₀} \ {a₀},
      G.Adj x z → x = b₁ ∧ z = b₀ := by
    rintro x (⟨hx, hxf⟩ | ⟨hx, hxa⟩) z ⟨hz, hza⟩ hxz
    · exact absurd (h.off_banister.2 x hx hxf z hz hxz ▸ hxz.symm) (hno x hx)
    · exact (((hban.adj_rung_iff hR₁).symm x hx z hz).1 hxz).resolve_left fun h => hza h.2
  have key := adj_two_of_connectedSets h.isBerge (v := f₁) (a₁ := b₁) (a₂ := b₂) (a₃ := b₀)
    (h.path.isPathFrom.connectedSet_sdiff_first.union hR₁.isPathFrom.connectedSet_sdiff_first
      (Or.inr ⟨fk, ⟨h.ends_mem.2, h.ends_ne.symm⟩, y, ⟨hy, hya⟩, hfy⟩))
    hR₂.isPathFrom.isPathList.connectedSet_setOf_mem
    hban.isPathFrom.connectedSet_sdiff_first
    (Or.inr ⟨hR₁.last_mem, (hR₁.ends_ne hban.disjoint).symm⟩) hR₂.last_mem
    ⟨hban.last_mem, (hban.ends_ne ⟨a₁, hR₁.left_mem⟩).symm⟩
    (hprism.adj_b (i := 1) (j := 2) (by decide)) (hprism.adj_b (i := 1) (j := 0) (by decide))
    (hprism.adj_b (i := 2) (j := 0) (by decide))
    (Set.disjoint_left.mpr ?_) (Set.disjoint_left.mpr ?_) (Set.disjoint_left.mpr ?_) ?_ hS₁ ?_
    ⟨f[1], Or.inl ⟨List.getElem_mem _, hf₂.ne'⟩, hf₂⟩ ⟨a₂, hR₂.first_mem,
      hf₁.complete a₂ hR₂.left_mem⟩ ⟨r, ⟨hr, hra⟩, hfr⟩
  · have hb₁ := hf₁.anticomplete b₁ (Or.inl hR₁.right_mem)
    have hb₂ := hf₁.anticomplete b₂ (Or.inl hR₂.right_mem)
    rcases key with h | h | h
    exacts [hb₁ h.1, hb₁ h.1, hb₂ h.1]
  · rintro x (⟨hx, -⟩ | ⟨hx, -⟩) hx₂
    exacts [h.path.notMem x hx (hR₂.mem_strip x hx₂), hstep.disjoint x hx hx₂]
  · rintro x (⟨hx, -⟩ | ⟨hx, -⟩) ⟨hx₀, -⟩
    exacts [h.off_banister.1 x hx hx₀, hban.notMem x hx₀ (hR₁.mem_strip x hx)]
  · exact fun x hx ⟨hx₀, _⟩ => hban.notMem x hx₀ (hR₂.mem_strip x hx)
  · rintro x (⟨hx, hxf⟩ | ⟨hx, hxa⟩) z hz hxz
    exacts [absurd hxz (hR₂no x hx hxf z hz),
      ((hstep.adj_iff x hx z hz).1 hxz).resolve_left fun h => hxa h.1]
  · exact fun x hx z ⟨hz, hza⟩ hxz =>
      (((hban.adj_rung_iff hR₂).symm x hx z hz).1 hxz).resolve_left fun h => hza h.2

/-- The first neighbour of `b₀` in the path is not `f_k`. -/
private theorem exists_adj_right_ne [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) :
    ∃ x ∈ f, x ≠ fk ∧ G.Adj b₀ x := by
  by_contra! hno
  obtain ⟨x, hx, hbx⟩ := h.exists_adj_right
  obtain rfl : x = fk := by_contra fun hxk => hno x hx hxk hbx
  have hA := h.not_adj_left subset_rfl h.path.isPathFrom.connectedSet_sdiff_first
    ⟨x, ⟨hx, h.ends_ne.symm⟩, hbx⟩
  refine h.not_isBanister f₁ x f (fun _ hw => hw) (h.isBanister_of_adj_b₀ h.isBerge
    h.not_isEvenPrism h.path.isPathFrom h.ends_ne h.notMem_staircase h.isLeftStar.complete
    (fun z hz y hy hzy => by_contra fun hzf => hA z ⟨hz, hzf⟩ y hy hzy)
    (fun z hz y hy hzy => (h.path.adj_right_iff z hz).1 ⟨y, hy, hzy⟩) ?_
    fun z hz => ⟨fun hbz => by_contra fun hzx => hno z hz hzx hbz, fun hzx => hzx ▸ hbx⟩)
  obtain ⟨y, hy | hy, hxy⟩ := (h.path.adj_right_iff x hx).2 rfl
  exacts [⟨y, hy, hxy⟩, absurd hxy (hA x ⟨hx, h.ends_ne.symm⟩ y (Or.inr hy))]

/-- The setting is contradictory. -/
private theorem false [Finite V] (h : Setting G A C B a₀ R₀ b₀ f f₁ fk) : False := by
  have hf := h.path.isPathFrom
  have hstar := h.isBanister.isRightStar
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hy, hR₂no⟩ := h.exists_step
  -- The path up to the first neighbour `f[k]` of `b₀`.
  obtain ⟨x, hx, hxk, hbx⟩ := h.exists_adj_right_ne
  obtain ⟨k, hkmin⟩ := exists_isLeast_positions ⟨x, hx, hbx⟩
  have hk := lt_length_of_mem_positions hkmin.1
  obtain ⟨hL, hLb⟩ := hf.take_of_isLeast hkmin
  have hk1 : k + 1 < f.length := by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have := hf.succ_lt_of_getElem_ne ht hxk
    have := hkmin.2 ⟨ht, hbx⟩
    omega
  obtain ⟨hf₁L, hkL⟩ := hL.ends_mem
  have hLf : ∀ z ∈ f.take (k + 1), z ∈ f := fun z hz => List.mem_of_mem_take hz
  have hQ : IsPathFrom G (f.take (k + 1) ++ [b₀]) f₁ b₀ := hL.concat ((hLb _ hkL).2 rfl)
    (fun hb => h.right_notMem (hLf b₀ hb)) fun z hz hzk hbz => hzk ((hLb z hz).1 hbz)
  have hban : IsBanister G A C B f₁ (f.take (k + 1) ++ [b₀]) b₀ := by
    refine hQ.isBanister (fun he => h.right_notMem (he ▸ h.ends_mem.1)) ?_
      h.isLeftStar.complete hstar.complete ?_ ?_ <;>
      simp only [List.mem_append, List.mem_singleton]
    · rintro z (hz | rfl)
      exacts [h.path.notMem z (hLf z hz), hstar.notMem]
    · rintro z (hz | rfl) y hy hzy
      · by_contra hzf
        have hkf : f[k] ≠ f₁ := fun he => hzf (by
          have := (he ▸ hL).eq_singleton_of_self
          simpa [this] using hz)
        exact h.not_adj_left (D := {x | x ∈ f.take (k + 1)} \ {f₁}) (fun w hw => ⟨hLf w hw.1, hw.2⟩)
          hL.connectedSet_sdiff_first ⟨_, ⟨hkL, hkf⟩, (hLb _ hkL).2 rfl⟩ z ⟨hz, hzf⟩ y hy hzy
      · exact absurd hzy (hstar.anticomplete y hy)
    · rintro z (hz | rfl) y hy hzy
      · exact absurd ((h.path.adj_right_iff z (hLf z hz)).1 ⟨y, hy, hzy⟩ ▸ hz)
          (hf.notMem_take_last hk1)
      · rfl
  -- The rest `D` of the path, and the prism of the new banister and the step.
  have hsuf := hf.drop hk1
  obtain ⟨hsuc, hfkD⟩ := hsuf.ends_mem
  have hDf : {z | z ∈ f.drop (k + 1)} ⊆ {z | z ∈ f} \ {f₁} := fun z hz =>
    ⟨List.mem_of_mem_drop hz, fun he => hf.notMem_drop_head (Nat.succ_pos k) (he ▸ hz)⟩
  have hDconn := hsuf.isPathList.connectedSet_setOf_mem
  have hDQ : ∀ z ∈ f.drop (k + 1), z ∉ f.take (k + 1) ++ [b₀] := by
    intro z hz hzQ
    rcases List.mem_append.mp hzQ with hzL | hzb
    · exact List.disjoint_take_drop hf.nodup le_rfl hzL hz
    · exact h.right_notMem (List.mem_singleton.mp hzb ▸ (hDf hz).1)
  rcases (hban.isPrism hstep).exists_adj_or_adj_ends (m := 2) (i := 1) (j := 0)
      h.toEvenPrismFree (fun z hz => hstep.notMem_prism (not_or.mpr ⟨hDQ z hz,
        h.path.notMem z (hDf hz).1⟩)) hDconn (by decide) ⟨fk, hfkD, hy⟩
      ⟨f[k + 1], hsuc, f[k], List.mem_append_left _ hkL,
        fun he : f[k] = b₀ => h.right_notMem (he ▸ List.getElem_mem hk),
        (hf.isPathList.adj_succ hk1).symm⟩ with
    ⟨z, hz, y, hy, hzy⟩ | ⟨-, hends⟩
  · exact hR₂no z (hDf hz).1 (hDf hz).2 y hy hzy
  · obtain ⟨z, hz, hza⟩ := (hends 1 (by decide)).1
    obtain ⟨w, hw, hwb⟩ := (hends 0 (by decide)).2
    exact h.not_adj_left hDf hDconn ⟨w, hw, hwb.symm⟩ z hz a₁ (Or.inl hstep.rung₁.left_mem) hza

end Setting

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be maximal, and let `F` be a connected set outside `A ∪ B ∪ C` that contains a left-star
and has a neighbour in `B ∪ C`. Then `F` contains a major vertex or a banister. This is statement
12.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem major_or_banister_of_leftStar [Finite V] (hG : OneBreakerFree G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) {F : Set V} (hF : ∀ x ∈ F, x ∉ A ∪ B ∪ C)
    (hFconn : ConnectedSet G F) (hstar : ∃ u ∈ F, IsLeftStar G A C B u)
    (hadj : ∃ x ∈ F, ∃ y ∈ B ∪ C, G.Adj x y) :
    (∃ w ∈ F, MajorForStaircase G A C B R₀ w) ∨
      ∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v := by
  by_contra! hcon
  obtain ⟨hmaj, hban⟩ := hcon
  rcases exists_banister_or_leftStarPath hK.stepConnected.left_nonempty
    hK.stepConnected.right_nonempty hF hFconn hstar hadj with
    ⟨u, v, R, hR, hR'⟩ | ⟨f, f₁, fk, hfF, hf | hf⟩
  · exact hban u v R hR hR'
  · exact Setting.false ⟨hK, hG, hf, fun x hx => hmaj x (hfF x hx),
      fun u v R hR => hban u v R fun w hw => hfF w (hR w hw)⟩
  · exact Setting.false ⟨maximalStaircase_swap.mp hK, hG, hf,
      fun x hx hx' => hmaj x (hfF x hx) (majorForStaircase_swap.mpr hx'),
      fun u v R hR hR' => hban v u R.reverse
        (fun w hw => hfF w (hR w (List.mem_reverse.mp hw))) hR'.swap⟩

end PaperLib.PerfectGraph
