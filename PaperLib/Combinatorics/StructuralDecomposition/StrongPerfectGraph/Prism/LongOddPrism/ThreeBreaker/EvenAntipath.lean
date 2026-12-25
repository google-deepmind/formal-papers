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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.EvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.MixedParity

/-!
# Even antipaths through one side

The setting is that of `ThreeBreakerContext`. If the skew partition is not balanced, then any two
adjacent vertices `u` and `v` of `A ∪ C` are joined by an even antipath with interior in
`X ∪ Y ∪ B`. Each of them misses a vertex of `B`, and `a₀` misses all of `B`. So there is an
antipath from `u` to `v` whose interior consists of at most two vertices of `B` and perhaps `a₀`.

## Main results

* `ThreeBreakerContext.exists_even_antipath`: the even antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}

namespace ThreeBreakerContext

/-- Suppose the skew partition does not lead to a balanced one. If `s` and `t` are vertices of
`A ∪ C` and `b ∈ B`, then `a₀-s-t-b` is not a path. Otherwise `a₀` and `b` are also joined by an
even path with interior in `A ∪ C`. -/
private theorem not_isPathList_four [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hskew : IsSkewPartition G (breakerSide G A C B x)ᶜ (breakerSide G A C B x))
    (hno : ¬ AdmitsBalancedSkewPartition G) {s t b : V} (hs : s ∈ A ∪ C) (ht : t ∈ A ∪ C)
    (hb : b ∈ B) : ¬ IsPathList G [a₀, s, t, b] := by
  intro h
  have hP : IsPathFrom G [a₀, s, t, b] a₀ b := ⟨h, rfl, rfl⟩
  obtain ⟨p, hp, hint, heven⟩ := c.exists_even_path (Or.inl c.a₀_mem_breakerCompleteSet) (Or.inr hb)
    (c.isBanister.isLeftStar.anticomplete b (Or.inl hb))
    fun h => c.isBanister.isLeftStar.notMem (h ▸ Or.inl (Or.inr hb))
  exact hno (isLoose_and_balanced_of_mixed_parity G c.isBerge _ _ hskew (Or.inl
    ⟨a₀, b, _, p, Or.inr (Or.inl c.a₀_mem_breakerCompleteSet), Or.inr (Or.inr hb), hP,
      List.forall_mem_cons.mpr ⟨c.notMem_breakerSide s hs,
        List.forall_mem_singleton.mpr (c.notMem_breakerSide t ht)⟩,
      (by decide : Odd 3), hp, fun z hz => c.notMem_breakerSide z (hint z hz), heven⟩)).2

/-- Let `u` and `v` be adjacent vertices of `A ∪ C` that see `a₀`. Let `b` and `b'` be vertices of
`B` such that `u` misses `b` and sees `b'`, and `v` misses `b'` and sees `b`. Then `u-b-a₀-b'-v` is
an antipath. The vertices `b` and `b'` are adjacent, since otherwise `b₀` closes the antipath
`u-b-b'-v` to an antihole of odd length. -/
private theorem isAntipathFrom_five (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) {u v b b' : V}
    (hu : u ∈ A ∪ C) (hv : v ∈ A ∪ C) (hb : b ∈ B) (hb' : b' ∈ B) (huv : G.Adj u v)
    (hua : G.Adj u a₀) (hva : G.Adj v a₀) (hub : ¬ G.Adj u b) (hub' : G.Adj u b')
    (hvb : G.Adj v b) (hvb' : ¬ G.Adj v b') : IsAntipathFrom G [u, b, a₀, b', v] u v := by
  have hS : ∀ z ∈ A ∪ C, z ∈ A ∪ B ∪ C := fun z hz => hz.imp_left Or.inl
  have hne : ∀ z ∈ A ∪ C, ∀ y ∈ B, z ≠ y := fun z hz y hy h =>
    c.notMem_breakerSide z hz (h ▸ Or.inr (Or.inr hy))
  have ha₀ : ∀ y ∈ B, ¬ G.Adj a₀ y ∧ a₀ ≠ y := fun y hy =>
    ⟨c.isBanister.isLeftStar.anticomplete y (Or.inl hy),
      fun h => c.isBanister.isLeftStar.notMem (h ▸ Or.inl (Or.inr hy))⟩
  have hbb' : b ≠ b' := fun h => hub (h ▸ hub')
  have hvb'' := hne v hv b' hb'
  have h₀ : IsAntipathFrom G [b', v] b' v := isPathFrom_pair ⟨hvb''.symm, fun h => hvb' h.symm⟩
  by_cases hadj : G.Adj b b'
  · have h₁ : IsAntipathFrom G [a₀, b', v] a₀ v :=
      h₀.cons (ha₀ b' hb').2 (by simp [(ha₀ b' hb').1, hva.symm, hvb''])
    have h₂ : IsAntipathFrom G [b, a₀, b', v] b v := h₁.cons (ha₀ b hb).2.symm
      (by simp [hadj, hvb.symm, (ha₀ b' hb').2.symm, hva.ne, G.adj_comm b a₀, (ha₀ b hb).1])
    exact h₂.cons (hne u hu b hb)
      (by simp [hub, hua, hub', huv, (ha₀ b hb).2, hbb'.symm, hvb.ne])
  · have h₁ : IsAntipathFrom G [b, b', v] b v :=
      h₀.cons hbb' (by simp [hadj, hvb.symm, hvb''])
    have h₂ : IsAntipathFrom G [u, b, b', v] u v := h₁.cons (hne u hu b hb)
      (by simp [hub, hub', huv, hbb'.symm, hvb.ne])
    have hb₀ := c.isBanister.isRightStar
    exact absurd (even_pathLength_of_witness c.isBerge huv hb₀.complete (hb₀.anticomplete u hu)
      (hb₀.anticomplete v hv) h₂ (by simp [interior, hb, hb'])) (by decide : ¬ Even 3)

/-- If the complement of `X ∪ Y ∪ B` and this set form a skew partition and `G` has no balanced skew
partition, then any two adjacent vertices `u` and `v` of `A ∪ C` are joined by an even antipath with
interior in `X ∪ Y ∪ B`. If `u` and `v` both miss some vertex of `B`, or if both miss `a₀`, then
this vertex gives an antipath of length two. -/
theorem exists_even_antipath [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hskew : IsSkewPartition G (breakerSide G A C B x)ᶜ (breakerSide G A C B x))
    (hno : ¬ AdmitsBalancedSkewPartition G) {u v : V} (hu : u ∈ A ∪ C) (hv : v ∈ A ∪ C)
    (huv : G.Adj u v) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ (∀ z ∈ interior q, z ∈ breakerSide G A C B x) ∧
      Even (pathLength q) := by
  have hB : ∀ z ∈ A ∪ C, ∃ b ∈ B, ¬ G.Adj z b := fun z hz => not_vertexComplete_iff.mp fun h =>
    c.stepConnected.notMem_of_vertexComplete_right h (hz.imp_left Or.inl)
  have hBW : ∀ b ∈ B, b ∈ breakerSide G A C B x := fun b hb => Or.inr (Or.inr hb)
  have ha₀W : a₀ ∈ breakerSide G A C B x := Or.inr (Or.inl c.a₀_mem_breakerCompleteSet)
  have hne : ∀ z ∈ A ∪ C, ∀ w ∈ breakerSide G A C B x, z ≠ w := fun z hz w hw h =>
    c.notMem_breakerSide z hz (h ▸ hw)
  have ha₀ := c.isBanister.isLeftStar
  have ha₀B : ∀ b ∈ B, ¬ G.Adj a₀ b := fun b hb => ha₀.anticomplete b (Or.inl hb)
  have ha₀b : ∀ b ∈ B, a₀ ≠ b := fun b hb h => ha₀.notMem (h ▸ Or.inl (Or.inr hb))
  by_cases htwo : ∃ w ∈ breakerSide G A C B x, ¬ G.Adj u w ∧ ¬ G.Adj v w
  · obtain ⟨w, hw, huw, hvw⟩ := htwo
    exact ⟨[u, w, v], ⟨isPathList_of_two_edges huv.ne ⟨hne u hu w hw, huw⟩
      ⟨(hne v hv w hw).symm, fun h => hvw h.symm⟩ fun h => h.2 huv, rfl, rfl⟩,
      List.forall_mem_singleton.mpr hw, (by decide : Even 2)⟩
  push Not at htwo
  obtain ⟨b, hb, hub⟩ := hB u hu
  obtain ⟨b', hb', hvb'⟩ := hB v hv
  have hvb := htwo b (hBW b hb) hub
  have hub' : G.Adj u b' := by_contra fun h => hvb' (htwo b' (hBW b' hb') h)
  by_cases hua : G.Adj u a₀
  · by_cases hva : G.Adj v a₀
    · exact ⟨_, c.isAntipathFrom_five hu hv hb hb' huv hua hva hub hub' hvb hvb',
        by simp [interior, hBW b hb, hBW b' hb', ha₀W], (by decide : Even 4)⟩
    · exact absurd (isPathList_four_iff.mpr ⟨hua.symm, huv, hvb, fun h => hva h.symm, ha₀B b hb,
        hub⟩) (c.not_isPathList_four hskew hno hu hv hb)
  · have hva := htwo a₀ ha₀W hua
    exact absurd (isPathList_four_iff.mpr ⟨hva.symm, huv.symm, hub', fun h => hua h.symm, ha₀B b'
      hb', hvb'⟩) (c.not_isPathList_four hskew hno hv hu hb')

end ThreeBreakerContext

end PaperLib.PerfectGraph
