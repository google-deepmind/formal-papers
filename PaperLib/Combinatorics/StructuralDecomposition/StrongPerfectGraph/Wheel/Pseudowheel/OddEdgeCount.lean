/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar

/-!
# An odd number of complete edges

Let `X` and `Y` be anticonnected sets complete to each other, and let `P` be an even path such that
`p₁` is `X`-complete, `pₙ` is not, and `pₙ` is the only `Y`-complete vertex of `P`. Suppose that
some `Y`-complete vertex is adjacent to neither of the two vertices before `pₙ`. Then `P` has an odd
number of `X`-complete edges, or it has length two. The proof looks at the last `X`-complete vertex
of `P`.

## Main results

* `odd_completeEdges_or_short_antipath`: the number of complete edges is odd or the path has length
  two (statement 18.2)

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

/-- Let `P` be a path such that `p₁` is `X`-complete and `pₙ` is the only `Y`-complete vertex. If
the last `X`-complete vertex of `P` is at an odd position `m`, and is not `pₙ`, then the number of
`X`-complete edges is odd. If it is even, then `p₁` and `p_m` are the only `X`-complete vertices and
there is no `X`-complete edge, so `m = 3`. Then `p₂` and `p₃` are joined by an odd antipath through
`X` and by an antipath through `Y`, which is even because of `pₙ`. The two form an odd antihole. -/
private theorem odd_ncard_of_odd_last (hG : InF5 G) (hX : AnticonnectedSet G X)
    (hY : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y) (hP : IsPathFrom G P p₁ pₙ)
    (hp₁ : VertexComplete G p₁ X) (hpₙ : ∀ v ∈ P, VertexComplete G v Y ↔ v = pₙ) {m : ℕ}
    (hm : IsGreatest (positions P (VertexComplete G · X)) m) (hmn : m < P.length - 1)
    (hodd : Odd m) : Odd (listCompleteEdges G X P).ncard := by
  obtain ⟨⟨hm', hmX⟩, hmax⟩ := hm
  have hn := getElem_last_of_getLast? hP.getLast?_eq hP.isPathList.length_pos
  have hq := hP.take_succ hm'
  have hqlen : pathLength (P.take (m + 1)) = m := by
    rw [pathLength, List.length_take_of_le hm', Nat.succ_sub_one]
  rw [listCompleteEdges_eq_take_of_last hmax]
  rcases (completeEdge_parity G hG.isBerge X hX P).1 _ p₁ P[m]
    (Or.inl hP.isPathList) (fun x hx => List.mem_of_mem_take hx) hq hp₁ hmX with hpar | honly
  · rwa [Nat.odd_iff, hpar, ← Nat.odd_iff, hqlen]
  rcases complete_edge_or_short_of_odd_path hG hq (hqlen.symm ▸ hodd) hX hp₁ hmX with
    ⟨u, hu, v, hv, hE⟩ | ⟨c, d, hcd, Q, hQ, hQodd, hQX⟩
  · have hne : (listCompleteEdges G X (P.take (m + 1))).Nonempty :=
      ⟨s(u, v), u, hu, v, hv, rfl, hE⟩
    rw [hne.subset_singleton_iff.mp (listCompleteEdges_subset_singleton fun w hw =>
      honly w (List.mem_of_mem_take hw)), Set.ncard_singleton]
    exact odd_one
  obtain rfl : m = 3 := by rw [← hqlen, hcd]; rfl
  have hc : P[1] = c := List.getElem_take.symm.trans
    (List.getElem_of_eq hcd (i := 1) (by rw [hcd]; simp))
  have hd : P[2] = d := List.getElem_take.symm.trans
    (List.getElem_of_eq hcd (i := 2) (by rw [hcd]; simp))
  subst hc hd
  have hne : ∀ (k : ℕ) (hk : k < P.length - 1), P[k] ≠ pₙ := fun k hk => by
    rw [← hn]
    exact hP.isPathList.ne_of_ne_index _ _ (by omega)
  have hnadj : ∀ (k : ℕ) (hk : k < P.length - 2), ¬ G.Adj pₙ P[k] := fun k hk => by
    rw [← hn]
    exact hP.isPathList.not_adj_of_gap _ _ (by omega) (by omega)
  have hnY : ∀ (k : ℕ) (hk : k < P.length - 1), ¬ VertexComplete G P[k] Y := fun k hk hc =>
    hne k hk ((hpₙ _ (List.getElem_mem _)).mp hc)
  have hadj := hP.isPathList.adj_succ (i := 1) (by omega)
  obtain ⟨R, hR, hRY⟩ := hY.exists_antipath_interior_in (hnY 1 (by omega)) (hnY 2 (by omega))
  have hReven := even_pathLength_of_witness hG.isBerge hadj
    ((hpₙ pₙ hP.ends_mem.2).mpr rfl) (hnadj 1 (by omega)) (hnadj 2 (by omega)) hR hRY
  exact absurd ((Nat.even_add.mp (even_add_pathLength_of_two_antipaths hG.isBerge hXY hadj hR hRY hQ
    hQX)).mp hReven) (Nat.not_even_iff_odd.mpr hQodd)

/-- Let `G` be in `F₅`, and let `X` and `Y` be anticonnected sets complete to each other. Let `P` be
an even path from `p₁` to `pₙ` such that `p₁` is `X`-complete, `pₙ` is not, and `pₙ` is the only
`Y`-complete vertex of `P`. Suppose that some `Y`-complete vertex `v` is not adjacent to the two
vertices before `pₙ`. Then `P` has an odd number of `X`-complete edges, or it has length two and
there is an odd antipath from its middle vertex to `pₙ` with interior in `X`. This is statement 18.2
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_completeEdges_or_short_antipath (hG : InF5 G) (hX : AnticonnectedSet G X)
    (hY : AnticonnectedSet G Y) (hXY : G.IsCompleteBetween X Y) (hP : IsPathFrom G P p₁ pₙ)
    (heven : Even (pathLength P)) (hp₁ : VertexComplete G p₁ X) (hpₙX : ¬ VertexComplete G pₙ X)
    (hpₙ : ∀ v ∈ P, VertexComplete G v Y ↔ v = pₙ) {v : V} (hv : VertexComplete G v Y)
    (hvP : ∀ (i : ℕ) (hi : i < P.length), P.length ≤ i + 3 → i + 1 < P.length → ¬ G.Adj v P[i]) :
    Odd (listCompleteEdges G X P).ncard ∨
      ∃ c, P = [p₁, c, pₙ] ∧ ∃ Q, IsAntipathFrom G Q c pₙ ∧ Odd (pathLength Q) ∧
        ∀ w ∈ interior Q, w ∈ X := by
  have hpos := hP.isPathList.length_pos
  have h0 := getElem_zero_of_head? hP.head?_eq hpos
  have hn := getElem_last_of_getLast? hP.getLast?_eq hpos
  obtain ⟨m, ⟨hm, hmX⟩, hmax⟩ := exists_isGreatest_positions (p := (VertexComplete G · X))
    ⟨p₁, hP.ends_mem.1, hp₁⟩
  have hmn : m < P.length - 1 := by
    refine lt_of_le_of_ne (by omega) fun he => hpₙX ?_
    subst he
    exact hn ▸ hmX
  rcases Nat.even_or_odd m with hmeven | hmodd
  swap
  · exact Or.inl (odd_ncard_of_odd_last hG hX hY hXY hP hp₁ hpₙ ⟨⟨hm, hmX⟩, hmax⟩ hmn hmodd)
  right
  have hS := hP.drop hm
  have hSlen : pathLength (P.drop m) = P.length - 1 - m := by
    rw [pathLength, List.length_drop, Nat.sub_right_comm]
  rw [pathLength, Nat.even_iff] at heven
  rw [Nat.even_iff] at hmeven
  obtain ⟨h2, c, hc, Q, R, ⟨hQ, hQX⟩, ⟨hR, hRY⟩, hxor⟩ :=
    length_two_and_antipaths_of_even_path hG hX hY hXY hS
      (by rw [hSlen, Nat.even_iff]; omega) (by omega) (fun u hu => by
        obtain ⟨k, hk, hmk, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hu
        refine ⟨fun hc => getElem_congr_idx (le_antisymm (hmax ⟨hk, hc⟩) hmk), fun he => ?_⟩
        rw [he]
        exact hmX)
      fun u hu => hpₙ u (List.mem_of_mem_drop hu)
  rw [hSlen] at h2
  have hc' : P[m + 1] = c := List.getElem_drop.symm.trans
    (List.getElem_of_eq hc (i := 1) (by rw [hc]; simp))
  subst hc'
  have hadj := hP.isPathList.adj_succ (i := m) (by omega)
  have hvm := hvP m hm (by omega) (by omega)
  have hvm' := hvP (m + 1) (by omega) (by omega) (by omega)
  have hQodd : Odd (pathLength Q) := by
    refine hxor.or.resolve_right (Nat.not_odd_iff_even.mpr ?_)
    exact even_pathLength_of_witness hG.isBerge hadj hv hvm hvm' hR hRY
  -- If `m > 0`, then `p₁` shows that the antipath through `X` is even.
  obtain rfl : m = 0 := by
    by_contra hm0
    subst h0 hn
    have hadj' : G.Adj P[m + 1] P[P.length - 1] := by
      simpa only [show P.length - 1 = m + 1 + 1 by omega] using
        hP.isPathList.adj_succ (i := m + 1) (by omega)
    exact Nat.not_even_iff_odd.mpr hQodd (even_pathLength_of_witness hG.isBerge hadj' hp₁
      (hP.isPathList.not_adj_of_gap _ _ (by omega) (by omega))
      (hP.isPathList.not_adj_of_gap _ _ (by omega) (by omega)) hQ hQX)
  exact ⟨_, by simpa [h0] using hc, Q, hQ, hQodd, hQX⟩

end PaperLib.PerfectGraph
