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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OneBreakerFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# A 1-breaker gives a balanced skew partition

If a Berge graph with no appearance of `K₄` and no even prism has a 1-breaker, then it admits a
balanced skew partition. The proof chooses the 1-breaker with `|F| + |Q|` as large as possible and
assumes there is no balanced skew partition. Then an anticomponent of the vertices that see `F`
gives a vertex `v` outside `Q` that is complete to `A ∪ B` and misses the two stars. A shortest
antipath from `v` through `Q` to a vertex that misses part of `A ∪ B` gives the contradiction.

## Main results

* `balancedSkewPartition_of_oneBreaker`: a 1-breaker gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.5)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B F : Set V} {u w v qk : V} {pq : List V}

/-- A vertex that misses only `z` on the list `pq` is complete to the other vertices of `pq`. -/
private theorem vertexComplete_sdiff_singleton {x z : V}
    (h : ∀ y ∈ pq, (¬ G.Adj x y ↔ y = z)) : VertexComplete G x ({y | y ∈ pq} \ {z}) :=
  fun y hy => by_contra fun hxy => hy.2 ((h y hy.1).mp hxy)

/-- Let `v-⋯-qk` be an antipath of odd length on which the right-star `w` misses only
`v`. If `a ∈ A` is complete to the antipath and `b ∈ B` misses only `qk`, then `a` and `b` are
adjacent. Otherwise the antipath closes up through `b-a-w` to an odd antihole. -/
private theorem adj_of_odd_antipath (hG : IsBerge G)
    (hw : IsRightStar G A C B w) (hpq : IsAntipathFrom G pq v qk) (hodd : Odd (pathLength pq))
    (hwpq : ∀ x ∈ pq, (¬ G.Adj w x ↔ x = v)) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hapq : ∀ x ∈ pq, G.Adj a x)
    (hbpq : ∀ x ∈ pq, (¬ G.Adj b x ↔ x = qk)) : G.Adj a b := by
  obtain ⟨hv, hqk⟩ := hpq.ends_mem
  by_contra hab
  exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_adjacent_missing_ends hG hpq
    (Y := {x | x ∈ pq}) (fun _ h => h) (vertexComplete_sdiff_singleton hwpq)
    (vertexComplete_sdiff_singleton hbpq) ((hwpq v hv).mpr rfl) ((hbpq qk hqk).mpr rfl)
    (hw.complete b hb) hapq
    (fun h => hw.anticomplete a (Or.inl ha) h.symm) hab)

/-- Let `F` link the stars `u` and `w` of a strip, and let the step `a₁-R₁-b₁`, `a₂-R₂-b₂` have the
edge `a₁b₁`. If a vertex `v` sees `a₁` and `b₂` and misses `u` and `w`, then no vertex of `F` sees
both `u` and `w`. The stars `u` and `w` are not adjacent, since otherwise `v-a₁-u-w-b₂-v` is a hole
of length five. So a common neighbour `f` would give the hole `f-u-a₁-b₁-w-f` of length five. -/
private theorem not_adj_of_adj_of_mem (hG : IsBerge G) (hF : IsStarLink G A C B F u w)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V} (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hab : G.Adj a₁ b₁) (hva : G.Adj v a₁) (hvb : G.Adj v b₂) (hvu : ¬ G.Adj u v)
    (hvw : ¬ G.Adj w v) {f : V} (hf : f ∈ F) (hfu : G.Adj u f) : ¬ G.Adj w f := by
  intro hfw
  have hAB := hF.stepConnected.disjoint_left_right
  have ha₁ := hstep.rung₁.left_mem
  have hb₁ := hstep.rung₁.right_mem
  have hb₂ := hstep.rung₂.right_mem
  have ha₁S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl ha₁)
  have hb₁S : b₁ ∈ A ∪ B ∪ C := Or.inl (Or.inr hb₁)
  have hu := hF.isLeftStar
  have hw := hF.isRightStar
  have huw : ¬ G.Adj u w := fun huw => false_of_induced_five_cycle hG
    hva (hu.complete a₁ ha₁).symm huw (hw.complete b₂ hb₂) hvb.symm (fun h => hvu h.symm)
    (fun h => hvw h.symm) (fun h => hw.anticomplete a₁ (Or.inl ha₁) h.symm)
    (hstep.not_adj_left_right hAB) (hu.anticomplete b₂ (Or.inl hb₂))
  exact false_of_induced_five_cycle hG
    hfu.symm (hu.complete a₁ ha₁) hab (hw.complete b₁ hb₁).symm hfw (hF.anticomplete hf ha₁S)
    (hF.anticomplete hf hb₁S) (hu.anticomplete b₁ (Or.inl hb₁)) huw
    fun h => hw.anticomplete a₁ (Or.inl ha₁) h.symm

/-- Let `F` link the stars `u` and `w` of a strip, let `F'` be a connected subset of `F`, and let
`v-⋯-qk` be an antipath of odd length off the strip on which `u` and `w` miss only `v`.
Suppose `a ∈ A` and `b ∈ B` are complete to the antipath and `b' ∈ B` misses only `qk`. If `v` and
`u` see `F'`, then so does `w`. Otherwise take the first vertex `z` of the antipath `v-⋯-qk-b'` that
misses `F'`. Then `w-v-⋯-z` or `b-u-v-⋯-z` is an antipath of odd length whose ends are anticomplete
to `F'` and whose interior sees `F'` and `a`, which the theorem of Roussel and Rubio forbids in the
complement. -/
private theorem exists_adj_right_of_antipath [Finite V] (hG : IsBerge G)
    (hF : IsStarLink G A C B F u w) {F' : Set V} (hF'F : F' ⊆ F) (hF' : ConnectedSet G F')
    (hpq : IsAntipathFrom G pq v qk) (hodd : Odd (pathLength pq))
    (hpqS : ∀ x ∈ pq, x ∉ A ∪ B ∪ C) (huv : u ≠ v) (hwv : w ≠ v)
    (hupq : ∀ x ∈ pq, (¬ G.Adj u x ↔ x = v)) (hwpq : ∀ x ∈ pq, (¬ G.Adj w x ↔ x = v))
    {a b b' : V} (ha : a ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hapq : ∀ x ∈ pq, G.Adj a x)
    (hbpq : ∀ x ∈ pq, G.Adj b x) (hb'pq : ∀ x ∈ pq, (¬ G.Adj b' x ↔ x = qk))
    (hvF' : ∃ f ∈ F', G.Adj v f) (huF' : ∃ f ∈ F', G.Adj u f) : ∃ f ∈ F', G.Adj w f := by
  by_contra! hwF'
  have hpqF : ∀ x ∈ pq, x ∉ F := fun x hx hxF =>
    hF.anticomplete hxF (Or.inl (Or.inl ha)) (hapq x hx).symm
  have hbS : b ∈ A ∪ B ∪ C := Or.inl (Or.inr hb)
  have hb'S : b' ∈ A ∪ B ∪ C := Or.inl (Or.inr hb')
  have hb'F : ∀ f ∈ F', ¬ G.Adj b' f := fun f hf h => hF.anticomplete (hF'F hf) hb'S h.symm
  have hcompl : ∀ {y}, y ∉ F → (∀ f ∈ F', ¬ G.Adj y f) → VertexComplete Gᶜ y F' :=
    fun hy h f hf => (SimpleGraph.compl_adj G _ f).mpr ⟨fun hyf => hy (hyf ▸ hF'F hf), h f hf⟩
  have hSF' : ∀ y ∈ A ∪ B ∪ C, VertexComplete Gᶜ y F' := fun y hy =>
    hcompl (fun h => hF.notMem y h hy) fun f hf h => hF.anticomplete (hF'F hf) hy h.symm
  -- the antipath `v-⋯-qk-b'`
  have hext : IsAntipathFrom G (pq ++ [b']) v b' := hpq.concat
    (fun h => hpqS qk hpq.ends_mem.2 (h ▸ hb'S)) hb'pq
  -- let `z` be its first vertex that misses `F'`, and let `L` be the part up to `z`
  obtain ⟨k, hkmin⟩ := exists_isLeast_positions (l := pq ++ [b'])
    (p := fun y => ∀ f ∈ F', ¬ G.Adj y f) ⟨b', by simp, hb'F⟩
  have hk := lt_length_of_mem_positions hkmin.1
  obtain ⟨hL, hLz⟩ := hext.take_of_isLeast hkmin
  set z := (pq ++ [b'])[k] with hz
  set L := (pq ++ [b']).take (k + 1) with hLdef
  have hzL := hL.ends_mem.2
  have hmem : ∀ x ∈ L, x ∈ pq ∨ x = b' := fun x hx => by
    simpa using List.mem_of_mem_take hx
  have hk0 : 0 < k := hext.pos_of_getElem_ne hk fun h =>
    let ⟨f, hf, hvf⟩ := hvF'; (hLz z hzL).mpr rfl f hf (hz ▸ h ▸ hvf)
  have hkpq : k < pq.length + 1 := by simpa using hk
  have hlen : L.length = k + 1 := by grind
  have hzC : VertexComplete Gᶜ z F' := hcompl
    ((hmem z hzL).elim (hpqF z) fun h hzF => hF.notMem z hzF (h ▸ hb'S)) ((hLz z hzL).mpr rfl)
  -- An antipath to `z` whose interior sees `F'` and `a` has even length.
  have key : ∀ {s : V} {p : List V}, IsAntipathFrom G p s z → 2 ≤ pathLength p →
      VertexComplete Gᶜ s F' → (∀ x ∈ interior p, (∃ f ∈ F', G.Adj x f) ∧ G.Adj a x) →
      Even (pathLength p) := fun hp h2 hs hint =>
    even_pathLength_of_no_interior_adj hG.compl hp h2 hF'.anticonnectedSet_compl
      (fun x hx h => let ⟨f, hf, hxf⟩ := (hint x hx).1; (h f hf).2 hxf) hs hzC
      (hSF' a (Or.inl (Or.inl ha))) fun x hx h => h.2 (hint x hx).2
  have hint : ∀ x ∈ L, x ≠ z → (∃ f ∈ F', G.Adj x f) ∧ G.Adj a x := fun x hx hxz => by
    have hxF' : ∃ f ∈ F', G.Adj x f := by_contra fun h =>
      hxz ((hLz x hx).mp fun f hf hxf => h ⟨f, hf, hxf⟩)
    refine ⟨hxF', hapq x ((hmem x hx).resolve_right ?_)⟩
    rintro rfl
    exact hxz ((hLz x hx).mp hb'F)
  have hv := hpq.ends_mem.1
  rcases Nat.even_or_odd k with hkeven | hkodd
  · -- The antipath `w-v-⋯-z` has odd length `k + 1`.
    have hp : IsAntipathFrom G (w :: L) w z := IsAntipathFrom.cons hL hwv fun x hx => by
      rcases hmem x hx with hx | rfl
      · exact hwpq x hx
      · exact iff_of_false (not_not_intro (hF.isRightStar.complete x hb'))
          fun h => hpqS v hv (h ▸ hb'S)
    have hplen : pathLength (w :: L) = k + 1 := by rw [pathLength_cons, hlen]
    refine Nat.not_even_iff_odd.mpr hkeven.add_one (hplen ▸ key hp (by omega)
      (hcompl hF.swap.left_notMem hwF') fun x hx => ?_)
    obtain ⟨hxL, hxw, hxz⟩ := hp.mem_interior_iff.mp hx
    exact hint x ((List.mem_cons.mp hxL).resolve_left hxw) hxz
  · -- The part of the antipath up to `z` lies in `pq`, so `b-u-v-⋯-z` has odd length `k + 2`.
    have hLpq : ∀ x ∈ L, x ∈ pq := fun x hx => by
      rw [hLdef, List.take_append_of_le_length
        (by rw [pathLength] at hodd; rw [Nat.odd_iff] at hodd hkodd; omega)] at hx
      exact List.mem_of_mem_take hx
    have hub : ¬ G.Adj b u := fun h => hF.isLeftStar.anticomplete b (Or.inl hb) h.symm
    have hp : IsAntipathFrom G (b :: u :: L) b z := IsAntipathFrom.cons
      (IsAntipathFrom.cons hL huv fun x hx => hupq x (hLpq x hx))
      (fun h => hF.isLeftStar.notMem (h ▸ hbS)) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact iff_of_true hub rfl
        · have hbx := hbpq x (hLpq x hx)
          exact iff_of_false (not_not_intro hbx) fun h => hub (h ▸ hbx)
    have hplen : pathLength (b :: u :: L) = k + 2 := by
      rw [pathLength_cons, List.length_cons, hlen]
    refine Nat.not_even_iff_odd.mpr (hkodd.add_even even_two) (hplen ▸ key hp (by omega)
      (hSF' b hbS) fun x hx => ?_)
    obtain ⟨hxL, hxb, hxz⟩ := hp.mem_interior_iff.mp hx
    rcases List.mem_cons.mp ((List.mem_cons.mp hxL).resolve_left hxb) with rfl | hxL
    exacts [⟨huF', (hF.isLeftStar.complete a ha).symm⟩, hint x hxL hxz]

/-- Let `F` link the stars `u` and `w` of a strip in a Berge graph, and let `v-⋯-qk` be an antipath
on which `u` and `w` miss only `v`, whose vertices see `F`. Suppose `qk ≠ v` is the only
vertex of the antipath that is not complete to `A ∪ B`, and `qk` sees `A`. This is impossible. The
antipath has odd length. So for some step `a₁-R₁-b₁`, `a₂-R₂-b₂` the vertex `qk`
sees `a₁` and `b₂`, and misses `a₂` and `b₁`. No vertex of `F` sees both stars, so some connected
subset of `F` that sees `v` sees exactly one of them, against `exists_adj_right_of_antipath`. -/
private theorem false_of_antipath [Finite V] (hG : IsBerge G) (hF : IsStarLink G A C B F u w)
    (hpq : IsAntipathFrom G pq v qk) (hvk : v ≠ qk)
    (hpqnbr : ∀ x ∈ pq, ∃ f ∈ F, G.Adj x f) (huv : u ≠ v) (hwv : w ≠ v)
    (hupq : ∀ x ∈ pq, (¬ G.Adj u x ↔ x = v)) (hwpq : ∀ x ∈ pq, (¬ G.Adj w x ↔ x = v))
    (hqk : ∀ x ∈ pq, ((∃ y ∈ A ∪ B, ¬ G.Adj x y) ↔ x = qk))
    (hqkA : ∃ a ∈ A, G.Adj qk a) : False := by
  obtain ⟨hv, hqkpq⟩ := hpq.ends_mem
  have hpqS : ∀ x ∈ pq, x ∉ A ∪ B ∪ C := fun x hx => hF.notMem_strip_of_adj (hpqnbr x hx)
  have hAB := hF.stepConnected.disjoint_left_right
  have hsee : ∀ y ∈ A ∪ B, G.Adj qk y → ∀ x ∈ pq, G.Adj y x := fun y hy hqky x hx =>
    by_contra fun h => h ((hqk x hx).mp ⟨y, hy, fun h' => h h'.symm⟩ ▸ hqky.symm)
  have hmiss : ∀ y ∈ A ∪ B, ¬ G.Adj qk y → ∀ x ∈ pq, (¬ G.Adj y x ↔ x = qk) := fun y hy hqky x hx =>
    ⟨fun h => (hqk x hx).mp ⟨y, hy, fun h' => h h'.symm⟩, fun h h' => hqky (h ▸ h'.symm)⟩
  obtain ⟨y, hy, hqky⟩ := (hqk qk hqkpq).mpr rfl
  have hoddstar : ∀ {s}, (∀ x ∈ pq, (¬ G.Adj s x ↔ x = v)) → ¬ G.Adj s y →
      Odd (pathLength pq) := fun hs hsy =>
    odd_pathLength_of_nonadjacent_missing_ends hG hpq (Y := {x | x ∈ pq}) (fun _ h => h) hvk
      (vertexComplete_sdiff_singleton hs) (vertexComplete_sdiff_singleton (hmiss y hy hqky))
      ((hs v hv).mpr rfl) (fun h => hqky h.symm) hsy
  have hodd : Odd (pathLength pq) := hy.elim
    (fun hyA => hoddstar hwpq (hF.isRightStar.anticomplete y (Or.inl hyA)))
    fun hyB => hoddstar hupq (hF.isLeftStar.anticomplete y (Or.inl hyB))
  have hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj qk a → ¬ G.Adj qk b → G.Adj a b := fun a ha b hb ha' hb' =>
    adj_of_odd_antipath hG hF.isRightStar hpq hodd hwpq ha hb
      (hsee a (Or.inl ha) ha') (hmiss b (Or.inr hb) hb')
  have hadj' : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj qk a → G.Adj qk b → G.Adj a b := fun a ha b hb ha' hb' =>
    (adj_of_odd_antipath hG hF.swap.isRightStar hpq hodd
      hupq hb ha (hsee b (Or.inr hb) hb') (hmiss a (Or.inl ha) ha')).symm
  have hqkA' : ∃ a ∈ A, ¬ G.Adj qk a := by
    rcases hy with hyA | hyB
    · exact ⟨y, hyA, hqky⟩
    · obtain ⟨a, ha, hya⟩ := hF.swap.stepConnected.exists_not_adj_right hyB
      exact ⟨a, ha, fun h => hya (hadj a ha y hyB h hqky).symm⟩
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hqka₁, hqka₂⟩ :=
    hF.stepConnected.exists_step_left (p := G.Adj qk) hqkA hqkA'
  have ha₁ := hstep.rung₁.left_mem
  have hb₁ := hstep.rung₁.right_mem
  have ha₂ := hstep.rung₂.left_mem
  have hb₂ := hstep.rung₂.right_mem
  have hqkb₂ : G.Adj qk b₂ := by_contra fun h =>
    hstep.not_adj_left_right hAB (hadj a₁ ha₁ b₂ hb₂ hqka₁ h)
  have hqkb₁ : ¬ G.Adj qk b₁ := fun h =>
    hstep.symm.not_adj_left_right hAB (hadj' a₂ ha₂ b₁ hb₁ hqka₂ h)
  have hcommon : ∀ f ∈ F, G.Adj u f → ¬ G.Adj w f := fun f hf =>
    not_adj_of_adj_of_mem hG hF hstep (hadj a₁ ha₁ b₁ hb₁ hqka₁ hqkb₁)
      (hsee a₁ (Or.inl ha₁) hqka₁ v hv).symm (hsee b₂ (Or.inr hb₂) hqkb₂ v hv).symm
      ((hupq v hv).mpr rfl) ((hwpq v hv).mpr rfl) hf
  -- A path in `F` from a neighbour of `v`, up to its first vertex that sees `u` or `w`.
  obtain ⟨f₀, hf₀, hvf₀⟩ := hpqnbr v hv
  obtain ⟨f, x, y, hfpath, hfF, hfv, hfy⟩ := hF.connectedSet.exists_path_between
    (L := fun f => G.Adj v f) (R := fun f => G.Adj u f ∨ G.Adj w f) ⟨f₀, hf₀, hvf₀⟩
    (hF.exists_adj_left.imp fun _ h => h.imp_right Or.inl)
  obtain ⟨hx, hy⟩ := hfpath.ends_mem
  have hvF' : ∃ f' ∈ {z | z ∈ f}, G.Adj v f' := ⟨x, hx, (hfv x hx).mpr rfl⟩
  have hF' := hfpath.isPathList.connectedSet_setOf_mem
  rcases (hfy y hy).mpr rfl with huy | hwy
  · obtain ⟨z, hz, hwz⟩ := exists_adj_right_of_antipath hG hF (F' := {z | z ∈ f}) hfF hF'
      hpq hodd hpqS huv hwv hupq hwpq ha₁ hb₂ hb₁ (hsee a₁ (Or.inl ha₁) hqka₁)
      (hsee b₂ (Or.inr hb₂) hqkb₂) (hmiss b₁ (Or.inr hb₁) hqkb₁) hvF' ⟨y, hy, huy⟩
    exact hcommon y (hfF y hy) huy ((hfy z hz).mp (Or.inr hwz) ▸ hwz)
  · obtain ⟨z, hz, huz⟩ := exists_adj_right_of_antipath hG hF.swap (F' := {z | z ∈ f}) hfF hF'
      hpq hodd (Set.union_comm A B ▸ hpqS) hwv huv hwpq hupq hb₂ ha₁ ha₂
      (hsee b₂ (Or.inr hb₂) hqkb₂)
      (hsee a₁ (Or.inl ha₁) hqka₁) (hmiss a₂ (Or.inl ha₂) hqka₂) hvF' ⟨y, hy, hwy⟩
    exact hcommon y (hfF y hy) ((hfy z hz).mp (Or.inl huz) ▸ huz) hwy

/-- Let `G` be Berge with no appearance of `K₄` and no even prism. If `G` has a 1-breaker, then `G`
admits a balanced skew partition. This is statement 11.5 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem balancedSkewPartition_of_oneBreaker [Finite V] (G : SimpleGraph V) (hG : EvenPrismFree G)
    (hbreaker : ∃ A C B F Q : Set V, IsOneBreaker G A C B F Q) :
    AdmitsBalancedSkewPartition G := by
  by_contra hno
  obtain ⟨A, C, B, F₀, Q₀, h₀⟩ := hbreaker
  obtain ⟨⟨F, Q⟩, h, hmax⟩ := exists_max_nat (fun P : Set V × Set V => IsOneBreaker G A C B P.1 P.2)
    (fun P => P.1.ncard + P.2.ncard) (Nat.card V + Nat.card V)
    (fun P _ => Nat.add_le_add (Set.ncard_le_card P.1) (Set.ncard_le_card P.2)) ⟨(F₀, Q₀), h₀⟩
  replace hmax : ∀ F' Q', IsOneBreaker G A C B F' Q' → F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard :=
    fun F' Q' => hmax (F', Q')
  have h' := h.swap hG
  obtain ⟨u, w, hF, huQ⟩ := h.exists_isStarLink
  have hwQ := h.vertexComplete_of_isRightStar hG hF.isRightStar hF.exists_adj_right
  have hstrip := fun x => h.exists_adj_strip_of_maximal hmax (x := x)
  have hQF : ∀ q ∈ Q, q ∉ F := fun q hq hqF => h.notMem q hq (Or.inr hqF)
  -- A vertex `v` outside `Q` in the anticomponent of a vertex `q₀` of `Q` that misses part of `Q`.
  obtain ⟨a, ha, q₀, hq₀, haq₀⟩ := h.exists_not_adj_left
  obtain ⟨N₁, hN₁, hq₀N₁⟩ := exists_isComponent_mem Gᶜ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f}
    (v := q₀) ⟨hQF q₀ hq₀, h.exists_adj_link q₀ hq₀⟩
  obtain ⟨s, hs, hsL⟩ := hF.exists_isLeftStar_mem_anticomponent hG.isBerge
    (noNondegenerateK4Appearance_of_not_appears hG.not_appears) hno hstrip hN₁ ⟨q₀, hq₀N₁⟩
  obtain ⟨q', -, hq', v, hvN₁, hvQ, hq'v⟩ := (hN₁.connectedSet.reachableIn subset_rfl hq₀N₁
    hs).exists_adj_of_mem_of_notMem hq₀ fun hsQ => h.not_isLeftStar s hsQ hsL
  have hvmiss : ¬ VertexComplete G v Q := fun hc => hq'v.2 (hc q' hq').symm
  obtain ⟨hvF, hvnbr⟩ := hN₁.subset hvN₁
  have hvS := hstrip v hvF hvnbr
  have hvR : ¬ IsRightStar G A C B v := fun hs =>
    hvmiss (h.vertexComplete_of_isRightStar hG hs hvnbr)
  have hvL : ¬ IsLeftStar G A C B v := fun hs =>
    hvmiss (h'.vertexComplete_of_isRightStar hG (isLeftStar_swap.mp hs) hvnbr)
  have hvu := h.not_adj_of_isLeftStar_of_maximal hmax hvF hvQ hvnbr hvmiss hvL hF.isLeftStar
    hF.exists_adj_left huQ
  have hvw := h'.not_adj_of_isLeftStar_of_maximal
    (fun F' Q' hb => hmax F' Q' (hb.swap hG)) hvF hvQ hvnbr
    hvmiss (fun hs => hvR (isRightStar_swap.mpr hs)) hF.swap.isLeftStar hF.exists_adj_right hwQ
  have huv : u ≠ v := fun h => hvL (h ▸ hF.isLeftStar)
  have hwv : w ≠ v := fun h => hvR (h ▸ hF.isRightStar)
  have hvB := hF.vertexComplete_right_of_not_isLeftStar hG.isBerge hG.not_appears hvnbr hvS hvL
    hwv.symm fun h => hvw h.symm
  have hvA := hF.swap.vertexComplete_right_of_not_isLeftStar hG.isBerge hG.not_appears
    hvnbr (Set.union_comm A B ▸ hvS) (fun hs => hvR (isRightStar_swap.mpr hs)) huv.symm
    fun h => hvu h.symm
  -- A shortest antipath from `v` through `Q` to a vertex that misses part of `A ∪ B`.
  obtain ⟨pq, x, qk, hpq, hpqQ, hx, hqk⟩ := ConnectedSet.exists_path_between (G := Gᶜ)
    (h.anticonnectedSet.union_singleton hvmiss) (L := (· = v))
    (R := fun x => ∃ y ∈ A ∪ B, ¬ G.Adj x y) ⟨v, Or.inr rfl, rfl⟩
    ⟨q₀, Or.inl hq₀, a, Or.inl ha, fun h => haq₀ h.symm⟩
  obtain ⟨hxpq, hqkpq⟩ := hpq.ends_mem
  obtain rfl : x = v := (hx x hxpq).mpr rfl
  have hvk : x ≠ qk := by
    rintro rfl
    obtain ⟨y, hy, hxy⟩ := (hqk x hxpq).mpr rfl
    exact hxy (hy.elim (hvA y) (hvB y))
  have hqkQ : qk ∈ Q := (hpqQ qk hqkpq).resolve_right hvk.symm
  have hstar : ∀ {s}, VertexComplete G s Q → ¬ G.Adj s x → ∀ y ∈ pq, (¬ G.Adj s y ↔ y = x) :=
    fun hsQ hsx y hy =>
      ⟨fun h => (hpqQ y hy).resolve_left fun hyQ => h (hsQ y hyQ), fun h => h ▸ hsx⟩
  have hqkS := h.exists_adj_strip qk hqkQ
  exact false_of_antipath hG.isBerge hF hpq hvk
    (fun y hy => (hpqQ y hy).elim (fun hyQ => h.exists_adj_link y hyQ) fun h => h ▸ hvnbr) huv hwv
    (hstar huQ hvu) (hstar hwQ hvw) hqk
    (hF.swap.exists_adj_right_of_not_isLeftStar hG.isBerge
      (noNondegenerateK4Appearance_of_not_appears hG.not_appears)
      (h.exists_adj_link qk hqkQ) (Set.union_comm A B ▸ hqkS) (h'.not_isLeftStar qk hqkQ))

end PaperLib.PerfectGraph
