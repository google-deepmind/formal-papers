/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.CompleteSegmentVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.HatCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.LeapCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.LeastNeighbourHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.OddPathFromEnd
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.OddPathKite
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.ThreeRimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts about the minimal segment

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. This
file proves that the segment exists, that `n` is even, that `x_{t+1}` has a neighbour among `u₁, …,
uₙ₋₁`, and that none of these is `X_t`-complete. The last result then gives a contradiction from a
hat or a leap on a hole through `z`, `y` and `x_{t+1}`.

## Main results

* `exists_isMinimalTailSegment`: the segment exists
* `even_length_of_isMinimalTailSegment`: `n` is even
* `exists_mem_dropLast_adj_next_term`: `x_{t+1}` sees the segment
* `not_complete_of_mem_segment_dropLast`: no early vertex is `X_t`-complete
* `false_of_next_term_adj_segment`: the final contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- By maximality of `A_t`, the first vertex `R[k]` of the tail suffix with a neighbour in `A_t`
must be `X_t`-complete. -/
private theorem min_tail_segment_last_complete [Finite V] {G : SimpleGraph V} {z y : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {R : List V} (hframe : IsFrame G z A₀)
    (hA₀sub : A₀ ⊆ wheelSystemA G z A₀ x t)
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hPlist : IsPathList G (z :: y :: R))
    {k : ℕ} (hklt : k < R.length) {vk : V} (hvkq : R[k]? = some vk)
    (hvknbr : ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj vk a)
    (hkmin : ∀ m < k, ¬ (∃ v, R[m]? = some v ∧ ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj v a)) :
    VertexComplete G vk (wheelSystemX x t) := by
  have hvk : R[k]'hklt = vk := by
    rw [List.getElem?_eq_getElem hklt] at hvkq
    exact Option.some_injective _ hvkq
  have hznadj : ¬ G.Adj z vk := by
    rw [← hvk]
    exact path_not_adj_of_gap (p := z :: y :: R) hPlist (i := 0) (j := k + 1 + 1)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (by omega) (by omega)
  by_contra hnc
  obtain ⟨a, haA, hadja⟩ := hvknbr
  have hunA : vk ∈ wheelSystemA G z A₀ x t := by
    refine mem_wheelSystemA_of_witness
      (B := wheelSystemA G z A₀ x t ∪ {vk}) (hA₀sub.trans Set.subset_union_left)
      (connectedSet_union_singleton (connectedSet_wheelSystemA hframe.nonempty) ⟨a, haA, hadja⟩)
      ?_ ?_ (Or.inr rfl)
    · rintro v (hv | hv)
      · exact wheelSystemA_no_nbr hv
      · rw [Set.mem_singleton_iff] at hv
        subst hv
        exact hznadj
    · rintro v (hv | hv)
      · exact wheelSystemA_no_complete hv
      · rw [Set.mem_singleton_iff] at hv
        subst hv
        exact hnc
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine hcon vk (Or.inl hunA) ?_
    rw [← hvk]
    exact path_adj_succ (p := z :: y :: R) hPlist (i := 1)
      (hi := by simp only [List.length_cons]; omega)
  · refine hkmin (k - 1) (by omega) ⟨R[k - 1]'(by omega),
      List.getElem?_eq_getElem (by omega), vk, hunA, ?_⟩
    have he : R[(k - 1) + 1]'(by omega) = vk := by
      have h : R[(k - 1) + 1]? = some vk := by
        rw [show (k - 1) + 1 = k by omega]; exact hvkq
      rw [List.getElem?_eq_getElem (by omega)] at h
      exact Option.some_injective _ h
    rw [← he]
    exact path_adj_succ (p := z :: y :: R) hPlist (i := (k - 1) + 1 + 1)
      (hi := by simp only [List.length_cons]; omega)

/-- Every vertex in `R.take (k + 1)` with `k ≤ R.length - 2` is not `Y`-complete because it is
an internal vertex of the tail `z :: y :: R`. -/
private theorem min_tail_segment_not_complete_Y {G : SimpleGraph V} {C : List V}
    {Y : Set V}
    {z y w : V} {x : ℕ → V} {R : List V}
    (hT : IsTail G C Y z (x 0) (x 1) (z :: y :: R))
    (hpath : IsPathFrom G (z :: y :: R) z w)
    (hRlastq : R[R.length - 1]? = some w) (hR2 : 2 ≤ R.length)
    {k : ℕ} (hkle : k ≤ R.length - 2) :
    ∀ v ∈ R.take (k + 1), ¬ VertexComplete G v Y := by
  have hPnodup : (z :: y :: R).Nodup := path_nodup hpath.1
  have hzR : z ∉ R := fun hmem =>
    (List.nodup_cons.mp hPnodup).1 (List.mem_cons_of_mem _ hmem)
  have hRnodup : R.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hPnodup).2).2
  intro v hv
  obtain ⟨j, hjlt, hjeq⟩ := List.getElem_of_mem hv
  rw [List.length_take] at hjlt
  have hjR : j < R.length := by omega
  have hjlt' : j < R.length - 1 := by omega
  have hvj : R[j]'hjR = v := by
    rw [← hjeq]
    exact List.getElem_take.symm
  have hvT : v ∈ (z :: y :: R) := by
    rw [← hvj]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hjR))
  have hvz : v ≠ z := by
    rw [← hvj]
    intro hcontra
    exact hzR (hcontra ▸ List.getElem_mem hjR)
  have hvw : v ≠ w := by
    rw [← hvj]
    intro hcontra
    have hwj : R[R.length - 1]'(by omega) = w := by
      rw [List.getElem?_eq_getElem (show R.length - 1 < R.length by omega)] at hRlastq
      exact Option.some_injective _ hRlastq
    have : R[j]'hjR = R[R.length - 1]'(show R.length - 1 < R.length by omega) := by
      rw [hcontra, hwj]
    have := (List.Nodup.getElem_inj_iff hRnodup).mp this
    omega
  exact (tail_notYComplete_of_mem hT hpath hvT hvz hvw).2

/-- The remainder `R` of a tail `z :: y :: R` has length at least `2` and its second-to-last vertex
has a neighbour in `wheelSystemA G z A₀ x t`. -/
private theorem exists_tail_nbr_in_wheelSystemA {G : SimpleGraph V}
    {z y w : V} {x : ℕ → V} {R : List V} {A₀ : Set V} {t : ℕ}
    (hRne : R ≠ []) (hpath : IsPathFrom G (z :: y :: R) z w)
    (hwA : w ∈ wheelSystemA G z A₀ x t)
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)})) :
    R[R.length - 1]? = some w ∧ 2 ≤ R.length ∧
      ∃ v, R[R.length - 2]? = some v ∧ ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj v a := by
  have hPlist : IsPathList G (z :: y :: R) := hpath.1
  have hL1 : 0 < R.length := List.length_pos_of_ne_nil hRne
  have hRlastq : R[R.length - 1]? = some w := by
    have h1 : (z :: y :: R).getLast? = some w := hpath.2.2
    rw [List.getLast?_eq_getElem?] at h1
    have hlen : (z :: y :: R).length - 1 = (R.length - 1) + 1 + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen] at h1
    simpa only [List.getElem?_cons_succ] using h1
  have hR2 : 2 ≤ R.length := by
    by_contra hlt
    have hLen1 : R.length = 1 := by omega
    have hw0' : R[0]'(by omega) = w := by
      have h := hRlastq
      rw [hLen1] at h
      simp only [Nat.sub_self] at h
      rw [List.getElem?_eq_getElem (by omega)] at h
      exact Option.some_injective _ h
    refine hcon w (Or.inl hwA) ?_
    rw [← hw0']
    exact path_adj_succ (p := z :: y :: R) hPlist (i := 1)
      (hi := by simp only [List.length_cons]; omega)
  refine ⟨hRlastq, hR2, R[R.length - 2]'(by omega), List.getElem?_eq_getElem (by omega), w, hwA,
    ?_⟩
  have he : R[(R.length - 2) + 1]'(by omega) = w := by
    have h : R[(R.length - 2) + 1]? = some w := by
      rw [show (R.length - 2) + 1 = R.length - 1 by omega]; exact hRlastq
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  rw [← he]
  exact path_adj_succ (p := z :: y :: R) hPlist (i := (R.length - 2) + 1 + 1)
    (hi := by simp only [List.length_cons]; omega)

/-- Let `(C, Y)` be an optimal wheel, `T` a tail for it that starts `z-y`, and `x` a wheel system
with hub `Y ∪ {y}` and height `t + 1`. If `y` has no neighbour in `A_t ∪ {x_{t+1}}`, then a minimal
segment of the tail after `y` exists. The tail ends on the rim in `A₀ ⊆ A_t`, and the last vertex of
the segment is `X_t`-complete by the maximality of `A_t`. -/
theorem exists_isMinimalTailSegment [Finite V] {G : SimpleGraph V} {C : List V} {Y :
    Set V}
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)})) :
    ∃ u : List V, IsMinimalTailSegment G z A₀ x t Y T y u := by
  have := Fintype.ofFinite V
  classical
  subst hTshape
  have hw := tail_isWheel hT
  have hC : IsHoleList G C := wheel_isHoleList hw
  have hlen5 : 5 ≤ C.length := by have := wheel_six_le_length hw; omega
  have hzC : z ∈ C := tail_mem_rim hT
  have hnb := tail_rimNeighbours hT
  obtain ⟨-, -, hc1⟩ := tail_complete_triple hT
  obtain ⟨y', R', hTeq0, hRne', -, -, hy1', -, -, -, -, -, -, -⟩ := tail_snd_spec hT
  obtain ⟨hyy, hRR⟩ : y = y' ∧ R = R' := by
    simpa only [List.cons.injEq, true_and] using hTeq0
  have hy1 : G.Adj y (x 1) := by rw [hyy]; exact hy1'
  have hRne : R ≠ [] := by rw [hRR]; exact hRne'
  have ht1 : 1 ≤ t := by
    by_contra hlt
    have ht0 : t = 0 := by omega
    subst ht0
    exact hhub.not_vertexComplete_last (vertexComplete_union_singleton hc1 hy1.symm)
  have hframe : IsFrame G z A₀ := by
    rw [hA₀]; exact isFrame_rim_minus hC hzC hnb
  have hnoXt : ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x t) := by
    intro v hv hvc
    rw [hA₀] at hv
    refine no_pair_complete_rim_minus hC hlen5 hzC hnb v hv ?_
    intro a ha
    refine hvc a (wheelSystemX_mono x ht1 ?_)
    rw [wheelSystemX_one]
    exact ha
  have hA₀sub : A₀ ⊆ wheelSystemA G z A₀ x t := A₀_subset_wheelSystemA hframe hnoXt
  obtain ⟨w, hpath, hwC, hwz, hw0, hw1⟩ := tail_exists_end hT
  have hwA : w ∈ wheelSystemA G z A₀ x t := by
    refine hA₀sub ?_
    rw [hA₀]
    exact mem_rim_minus.mpr ⟨hwC, hwz, hw0, hw1⟩
  have hPlist : IsPathList G (z :: y :: R) := hpath.1
  obtain ⟨hRlastq, hR2, hwit⟩ := exists_tail_nbr_in_wheelSystemA hRne hpath hwA hcon
  have hQex : ∃ k, ∃ v, R[k]? = some v ∧
      ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj v a := ⟨R.length - 2, hwit⟩
  obtain ⟨k, hk, hkmin⟩ :
      ∃ k, (∃ v, R[k]? = some v ∧ ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj v a) ∧
        ∀ m < k, ¬ (∃ v, R[m]? = some v ∧ ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj v a) :=
    ⟨Nat.find hQex, Nat.find_spec hQex, fun m hm => Nat.find_min hQex hm⟩
  have hkle : k ≤ R.length - 2 := by
    by_contra hgt
    push Not at hgt
    exact hkmin (R.length - 2) hgt hwit
  have hklt : k < R.length := by omega
  obtain ⟨vk, hvkq, hvknbr⟩ := hk
  refine ⟨R.take (k + 1), ⟨R.drop (k + 1), by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro hnil
    have h := congrArg List.length hnil
    rw [List.length_take] at h
    simp only [List.length_nil] at h
    omega
  · intro un hun
    have hlast : (R.take (k + 1)).getLast? = R[k]? := by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [List.getElem?_take, ite_eq_left (Nat.lt_succ_self k)]
    rw [hlast, hvkq] at hun
    have hune : un = vk := by
      simpa only [Option.mem_def, Option.some.injEq] using hun.symm
    subst hune
    exact ⟨hvknbr, min_tail_segment_last_complete hframe hA₀sub hcon hPlist hklt hvkq hvknbr hkmin⟩
  · have hdl : (R.take (k + 1)).dropLast = R.take k := by
      rw [List.dropLast_eq_take, List.length_take, List.take_take, Nat.min_eq_left (by omega)]
      congr 1
      omega
    rw [hdl]
    intro v hv a haA hadj
    obtain ⟨j, hjlt, hjeq⟩ := List.getElem_of_mem hv
    rw [List.length_take] at hjlt
    have hjR : j < R.length := by omega
    have hvj : R[j]'hjR = v := by rw [← hjeq]; exact List.getElem_take.symm
    exact hkmin j (by omega) ⟨v, by rw [List.getElem?_eq_getElem hjR, hvj], a, haA, hadj⟩
  · exact min_tail_segment_not_complete_Y hT hpath hRlastq hR2 hkle

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If
there is no kite, then `n` is even. The path `z-y-u₁-⋯-uₙ` followed by a path through `A_t` has
`Y`-complete ends and no other `Y`-complete vertex. Length three would make `u₁` a kite, and the
result on odd paths with complete ends excludes the other odd lengths. -/
theorem even_length_of_isMinimalTailSegment [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C : List
    V} {Y : Set V}
    (hopt : OptimalWheel G C Y) (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u) :
    Even u.length := by
  have := Fintype.ofFinite V
  classical
  let A := wheelSystemA G z A₀ x t
  let B : Set V := {w | VertexComplete G w Y}
  have ⟨_, hune, hulast, _, hunotY⟩ := hu
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, hA₀sub, -, hAconn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      a, ha, -, -, -, -, -, -, haY, -⟩ := hcons
  let un := u.getLast hune
  have hun : u.getLast? = some un := List.getLast?_eq_some_getLast hune
  have hunmem : un ∈ u := mem_of_getLast?_eq_some hun
  have hundata := hulast un (by simp [hun])
  have hunY : un ∉ B := hunotY un hunmem
  have hAB : (A ∩ B).Nonempty := ⟨a, hA₀sub ha, haY⟩
  obtain ⟨p, ⟨_, hpY⟩, P, hP, hPpos, hPsub, hPunique⟩ :=
    exists_path_to_first_target G A B un hAconn hundata.1 hAB hunY
  have hPunion : ∀ w ∈ P, w ∈ (A ∪ {un} : Set V) := by
    intro w hw
    by_cases hwu : w = un
    · exact Or.inr (by simp [hwu])
    · exact Or.inl (hPsub w hw hwu)
  have hPnc : ∀ w ∈ P, w ≠ p → ¬ VertexComplete G w Y := fun w hw hwp hwY =>
    hwp ((hPunique w hw).mp hwY)
  have hPodd : Odd (pathLength P) :=
    odd_pathLength_from_segment_end
      hG hopt hT hTshape hA₀ hhub hu hun hP hPunion hpY hPnc
  let Q := [z, y] ++ u ++ P.tail
  have hQnotOdd : ¬ Odd (pathLength Q) := by
    simpa [Q] using
      (not_odd_of_path_from_segment_end
        hG hopt hnokite hT hTshape hA₀ hhub hcon hu hun hP hPsub hpY hPnc hPpos)
  have hQeven : Even (pathLength Q) := Nat.not_odd_iff_even.mp hQnotOdd
  have hPlen : 0 < P.length := path_length_pos hP.1
  have hQlen : pathLength Q = 1 + u.length + pathLength P := by
    simp only [Q, List.length_append, List.length_cons, List.length_nil,
      List.length_tail, pathLength]
    omega
  rw [Nat.even_iff]
  have hQmod := Nat.even_iff.mp hQeven
  have hPmod := Nat.odd_iff.mp hPodd
  omega

/-- A vertex anticomplete to a connected set `A` cannot lie in `A` when `A` contains another
vertex. -/
private theorem notMem_of_vertexAnticomplete_connectedSet {G : SimpleGraph V} {A : Set V}
    (hAconn : ConnectedSet G A) {w : V} (hwanti : VertexAnticomplete G w A)
    (hex : ∃ c ∈ A, c ≠ w) : w ∉ A := by
  intro hwA
  obtain ⟨c, hcA, hcw⟩ := hex
  obtain ⟨P, hP, hPmem⟩ := exists_isPathFrom_of_connected hAconn hwA hcA
  have hPpos : 0 < P.length := path_length_pos hP.1
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have hP1 : P.length = 1 := by omega
    obtain ⟨d, rfl⟩ : ∃ d, P = [d] := by
      cases P with
      | nil => simp at hP1
      | cons d l =>
        cases l with
        | nil => exact ⟨d, rfl⟩
        | cons e l => simp at hP1
    have hdw : d = w := Option.some_injective _ hP.2.1
    have hdc : d = c := Option.some_injective _ hP.2.2
    exact hcw (hdc.symm.trans hdw)
  have hadj := path_adj_succ hP.1 (i := 0) (hi := by omega)
  have hw0 : P[0]'hPpos = w := getElem_zero_of_head? hP.2.1 hPpos
  rw [hw0] at hadj
  exact hwanti _ (hPmem _ (List.getElem_mem (show 1 < P.length by omega))) hadj

/-- Prepending `z` onto a path `N` from `q` to `un` through `A` yields an induced path `z :: N`
of length at least `3`. -/
private theorem cons_path_isPathFrom_of_tail {G : SimpleGraph V}
    {A : Set V} {z y q un : V} {u N : List V}
    (hpath : IsPathList G (z :: y :: u)) (hun : u.getLast? = some un)
    (hN : IsPathFrom G N q un) (hNmem : ∀ w ∈ N, w = q ∨ w = un ∨ w ∈ A)
    (hzq : G.Adj z q) (hqz_ne : q ≠ z) (hqu : q ≠ un)
    (hzu : ∀ w ∈ u, ¬ G.Adj z w) (hzA : VertexAnticomplete G z A) (hzNotA : z ∉ A) :
    2 ≤ N.length ∧ IsPathFrom G (z :: N) z un := by
  have hunmem : un ∈ u := mem_of_getLast?_eq_some hun
  have hNpos : 0 < N.length := path_length_pos hN.1
  have hN2 : 2 ≤ N.length := by
    by_contra hlt
    have hN1 : N.length = 1 := by omega
    obtain ⟨d, rfl⟩ : ∃ d, N = [d] := by
      cases N with
      | nil => simp at hN1
      | cons d l =>
        cases l with
        | nil => exact ⟨d, rfl⟩
        | cons e l => simp at hN1
    have hdq : d = q := Option.some_injective _ hN.2.1
    have hdu : d = un := Option.some_injective _ hN.2.2
    exact hqu (hdq.symm.trans hdu)
  have hzpath : IsPathFrom G [z] z z := by simp [IsPathFrom, IsPathList]
  have hzNotN : z ∉ N := by
    intro hzN
    rcases hNmem z hzN with hzq' | hzu' | hzA'
    · exact hqz_ne hzq'.symm
    · exact (List.nodup_cons.mp (path_nodup hpath)).1
        (List.mem_cons_of_mem y (hzu' ▸ hunmem))
    · exact hzNotA hzA'
  have hzcross : ∀ zz ∈ [z], ∀ w ∈ N, (G.Adj zz w ↔ (zz = z ∧ w = q)) := by
    intro zz hzz w hw
    simp only [List.mem_singleton] at hzz
    subst zz
    constructor
    · intro hzw
      rcases hNmem w hw with rfl | rfl | hwA
      · exact ⟨rfl, rfl⟩
      · exact absurd hzw (hzu w hunmem)
      · exact absurd hzw (hzA w hwA)
    · rintro ⟨-, rfl⟩
      exact hzq
  exact ⟨hN2, by simpa using glue_path hzpath hN (by simpa using hzNotN) hzcross⟩

/-- Gluing `z` onto a path `N` from `q` to `un` through `A` forms an odd path `z :: N` when
combining it with `z :: y :: u` produces a hole in a Berge graph and `u.length` is even. -/
private theorem odd_pathLength_cons_of_tail_hole {G : SimpleGraph V} (hBerge : IsBerge G)
    {A : Set V} {z y q un : V} {u N : List V}
    (hpath : IsPathList G (z :: y :: u)) (hune : u ≠ []) (hun : u.getLast? = some un)
    (hlen : Even u.length)
    (hN : IsPathFrom G N q un) (hNmem : ∀ w ∈ N, w = q ∨ w = un ∨ w ∈ A)
    (hzq : G.Adj z q) (hqz_ne : q ≠ z) (hqu : q ≠ un) (hqy : q ≠ y)
    (hzu : ∀ w ∈ u, ¬ G.Adj z w) (hzA : VertexAnticomplete G z A) (hzNotA : z ∉ A)
    (hycon : VertexAnticomplete G y (A ∪ {q}))
    (hdropA : ∀ w ∈ u.dropLast, VertexAnticomplete G w A)
    (hdropNotA : ∀ w ∈ u.dropLast, w ∉ A)
    (hno : ∀ w ∈ u.dropLast, ¬ G.Adj q w) :
    IsPathFrom G (z :: N) z un ∧ Odd (pathLength (z :: N)) ∧
      ∀ w ∈ interior (z :: N), w = q ∨ w ∈ A := by
  have hNne : N ≠ [] := path_ne_nil hN.1
  obtain ⟨hN2, hZN⟩ :=
    cons_path_isPathFrom_of_tail hpath hun hN hNmem hzq hqz_ne hqu hzu hzA hzNotA
  have htail : IsPathFrom G (z :: y :: u) z un := by
    refine ⟨hpath, by simp, ?_⟩
    rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil hune, hun]
  have hunLast : u.getLast hune = un := by
    apply Option.some_injective
    rw [← List.getLast?_eq_some_getLast hune, hun]
  have hUnodup : u.Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hpath)).2).2
  have htailInt : ∀ w ∈ interior (z :: y :: u), w = y ∨ w ∈ u.dropLast := by
    intro w hw
    have hwi := (mem_interior_iff_of_pathFrom htail).mp hw
    simp only [List.mem_cons] at hwi
    rcases hwi.1 with hwz | hwy | hwu
    · exact absurd hwz hwi.2.1
    · exact Or.inl hwy
    · refine Or.inr ((mem_dropLast_iff hUnodup hune).2 ⟨hwu, ?_⟩)
      rw [hunLast]
      exact hwi.2.2
  have hNlast : N.getLast hNne = un := by
    apply Option.some_injective
    rw [← List.getLast?_eq_some_getLast hNne, hN.2.2]
  have hZNInt : ∀ w ∈ interior (z :: N), w = q ∨ w ∈ A := by
    intro w hw
    have hwDrop : w ∈ N.dropLast := by simpa [interior] using hw
    have hwd := (mem_dropLast_iff (path_nodup hN.1) hNne).mp hwDrop
    rw [hNlast] at hwd
    rcases hNmem w hwd.1 with h | h | h
    · exact Or.inl h
    · exact absurd h hwd.2
    · exact Or.inr h
  have hdisj : ∀ w ∈ interior (z :: y :: u), w ∉ interior (z :: N) := by
    intro w hwT hwZ
    rcases htailInt w hwT with hwy | hwU
    · subst w
      rcases hZNInt y hwZ with hyq | hyA
      · exact hqy hyq.symm
      · exact hzA y hyA (path_adj_succ hpath (i := 0) (hi := by simp))
    · rcases hZNInt w hwZ with hwq | hwA
      · subst w
        exact hzu q (List.mem_of_mem_dropLast hwU) hzq
      · exact hdropNotA w hwU hwA
  have hanti : ∀ w ∈ interior (z :: y :: u), ∀ c ∈ interior (z :: N), ¬ G.Adj w c := by
    intro w hwT c hcZ
    rcases htailInt w hwT with hwy | hwU
    · subst w
      rcases hZNInt c hcZ with hcq | hcA
      · subst c; exact hycon q (Or.inr rfl)
      · exact hycon c (Or.inl hcA)
    · rcases hZNInt c hcZ with rfl | hcA
      · exact fun hwq => hno w hwU hwq.symm
      · exact hdropA w hwU c hcA
  have htail3 : 3 ≤ (z :: y :: u).length := by
    have : 0 < u.length := List.length_pos_of_ne_nil hune
    simp only [List.length_cons]
    omega
  have hZN3 : 3 ≤ (z :: N).length := by simp only [List.length_cons]; omega
  obtain ⟨hhole, hholeLen⟩ := odd_hole_of_two_paths htail hZN htail3 hZN3 hdisj hanti
  have hholeEven := hBerge.even_of_isHoleList hhole
  rw [hholeLen] at hholeEven
  have htailLen : pathLength (z :: y :: u) = u.length + 1 := by simp [pathLength]
  have hZNLen : pathLength (z :: N) = pathLength N + 1 := by
    simp only [pathLength, List.length_cons]; omega
  have hZNodd : Odd (pathLength (z :: N)) := by
    rw [hZNLen, Nat.odd_iff]
    have hhmod := Nat.even_iff.mp hholeEven
    have humod := Nat.even_iff.mp hlen
    rw [htailLen, hZNLen] at hhmod
    omega
  exact ⟨hZN, hZNodd, hZNInt⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If `n`
is even, then `x_{t+1}` is adjacent to one of `u₁, …, uₙ₋₁`. Otherwise a path from `x_{t+1}` to `uₙ`
closes a hole through `z` and `y`, and the odd path from `z` through `x_{t+1}` contradicts the
result that complete vertices see the interior. -/
theorem exists_mem_dropLast_adj_next_term [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C : List V}
    {Y : Set V}
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u) (hlen : Even u.length) :
    ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v := by
  have := Fintype.ofFinite V
  classical
  by_contra hno
  push Not at hno
  let A := wheelSystemA G z A₀ x t
  let X := wheelSystemX x t
  let q := x (t + 1)
  have ⟨_, hune, hulast, hudrop, _⟩ := hu
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, hframe, hA₀sub, -, hAconn, hzA, hAnoX, hxNbr,
      -, hXanti, -, -, hqX, hqYy, hqXnc, hzXq,
      -, -, hyX, -, hpath, hzu, -⟩ := hcons
  let un := u.getLast hune
  have hun : u.getLast? = some un := List.getLast?_eq_some_getLast hune
  have hunmem : un ∈ u := mem_of_getLast?_eq_some hun
  have hundata := hulast un (by simp [hun])
  have hunX : VertexComplete G un X := hundata.2
  have hzq : G.Adj z q := hzXq q (Or.inr rfl)
  have hqu : q ≠ un := fun heq => hzu un hunmem (by rw [← heq]; exact hzq)
  have hqz_ne : q ≠ z := (hhub.isWheelSystem.notMem_and_ne (t + 1) (by omega)).2
  have hqy : q ≠ y := fun h => hqYy (Or.inr h)
  have hzNotA : z ∉ A := by
    obtain ⟨c, hc⟩ := hframe.nonempty
    refine notMem_of_vertexAnticomplete_connectedSet hAconn hzA ⟨c, hA₀sub hc, ?_⟩
    intro hcz
    exact hframe.notMem (hcz ▸ hc)
  have hdropNotA : ∀ w ∈ u.dropLast, w ∉ A := by
    intro w hw
    refine notMem_of_vertexAnticomplete_connectedSet hAconn (hudrop w hw) ?_
    obtain ⟨c, hcA, hqc⟩ := hxNbr (t + 1) le_rfl
    exact ⟨c, hcA, fun hcw => hno w hw (hcw ▸ hqc)⟩
  obtain ⟨N, hN, hNmem⟩ :=
    exists_path_mem_of_interior_in hAconn (hxNbr (t + 1) le_rfl) hundata.1
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨hZN, hZNodd, hZNInt⟩ :=
    odd_pathLength_cons_of_tail_hole hBerge hpath hune hun hlen hN hNmem hzq hqz_ne hqu hqy
      hzu hzA hzNotA hcon hudrop hdropNotA hno
  have hzX : VertexComplete G z X := fun w hw => hzXq w (Or.inl hw)
  have hZNoutside : ∀ w ∈ z :: N, w ∉ X := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwN
    · exact fun hzmem => G.irrefl (hzX w hzmem)
    · rcases hNmem w hwN with rfl | rfl | hwA
      · exact hqX
      · exact fun humem => G.irrefl (hunX un humem)
      · exact fun hwX => hzA w hwA (hzX w hwX)
  have hcompleteEnds : ∀ w ∈ z :: N, VertexComplete G w X → w = z ∨ w = un := by
    intro w hw hwc
    rcases List.mem_cons.mp hw with rfl | hwN
    · exact Or.inl rfl
    · rcases hNmem w hwN with rfl | rfl | hwA
      · exact absurd hwc hqXnc
      · exact Or.inr rfl
      · exact absurd hwc (hAnoX w hwA)
  have hnoedge : ¬ ∃ a ∈ z :: N, ∃ b ∈ z :: N, EdgeComplete G X a b := by
    rintro ⟨a, haP, b, hbP, habE⟩
    rcases hcompleteEnds a haP habE.2.1 with rfl | rfl <;>
      rcases hcompleteEnds b hbP habE.2.2 with rfl | rfl
    · exact G.irrefl habE.1
    · exact hzu un hunmem habE.1
    · exact hzu un hunmem habE.1.symm
    · exact G.irrefl habE.1
  obtain ⟨w, hwint, hyw⟩ :=
    exists_interior_adj_of_vertexComplete G hBerge X hXanti (z :: N) z un
      hZN hZNoutside hZNodd hzX hunX hnoedge y hyX
  rcases hZNInt w hwint with rfl | hwA
  · exact hcon q (Or.inr rfl) hyw
  · exact hcon w (Or.inl hwA) hyw

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. If `n`
is even and there is no kite, then none of `u₁, …, uₙ₋₁` is `X_t`-complete. Otherwise the short
paths from the earlier step make `x_{t+1}` adjacent to two adjacent rim vertices of opposite wheel
parity and to `z`, which is impossible for an optimal wheel. -/
theorem not_complete_of_mem_segment_dropLast [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C :
    List V}
    {Y : Set V}
    (hopt : OptimalWheel G C Y) (hnokite : ¬ ∃ v : V, IsKite G C Y v)
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u) (hlen : Even u.length) :
    ∀ v ∈ u.dropLast, ¬ VertexComplete G v (wheelSystemX x t) := by
  have := Fintype.ofFinite V
  classical
  intro v hv hvc
  obtain ⟨-, -, -, -, a, ha, b, hb, hab, haC, hbC, habAdj, haY, hbY,
      -, -, -, -, -, -, -, -, -, -,
      hqnc, -, -, -, hqa, hqb, hqz⟩ :=
    short_paths_of_complete_segment_vertex
      hG hopt hT hTshape hA₀ hhub hcon hu hlen
      (exists_mem_dropLast_adj_next_term hG hT hTshape hA₀ hhub hcon hu hlen)
      ⟨v, hv, hvc⟩
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨ht, -, -, -, -, -, -, -, -, -, -, -, -, hqYy, -⟩ := hcons
  have hws := hhub.isWheelSystem
  have hqA₀ : x (t + 1) ∉ A₀ := (hws.notMem_and_ne (t + 1) (by omega)).1
  have hqz_ne : x (t + 1) ≠ z := (hws.notMem_and_ne (t + 1) (by omega)).2
  have hq0 : x (t + 1) ≠ x 0 := fun heq => by
    have he := hws.inj (t + 1) (by omega) 0 (by omega) heq
    omega
  have hq1 : x (t + 1) ≠ x 1 := fun heq => by
    have he := hws.inj (t + 1) (by omega) 1 (by omega) heq
    omega
  have hqC : x (t + 1) ∉ C := by
    intro hmem
    apply hqA₀
    rw [hA₀]
    exact ⟨hmem, by simp [hq0, hqz_ne, hq1]⟩
  have hqY : x (t + 1) ∉ Y := fun hmem => hqYy (Or.inl hmem)
  have haOutside : a ∉ ({x 0, z, x 1} : Set V) := by
    have h := ha
    rw [hA₀] at h
    intro hmem
    apply h.2
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm,
      or_comm] using hmem
  have hbOutside : b ∉ ({x 0, z, x 1} : Set V) := by
    have h := hb
    rw [hA₀] at h
    intro hmem
    apply h.2
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc, or_left_comm,
      or_comm] using hmem
  have hw := tail_isWheel hT
  have hhole := wheel_isHoleList hw
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have heven := even_cycCount_of_wheel hBerge hw
  have hopp : OppositeWheelParity G C Y a b :=
    ⟨hab, haC, hbC, not_sameWheelParity_of_edgeComplete hhole heven haC hbC ⟨habAdj, haY, hbY⟩⟩
  exact false_of_adj_opposite_pair_and_tail_start
    hG.1.1 hopt hnokite hqC hqY hqnc hab haC hbC habAdj haY hbY hopp
    (tail_mem_rim hT) hqa hqb hqz haOutside hbOutside (tail_rimNeighbours hT)

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose `n` is even, `x_{t+1}` is adjacent to one of `u₁, …, uₙ₋₁`, and none of these is
`X_t`-complete. Then we get a contradiction. The least such neighbour gives a hole through `z`, `y`
and `x_{t+1}` of length at least six. A leap in `X_t` for this hole is impossible, and a hat leads
to a set that catches a triangle with no reflection. -/
theorem false_of_next_term_adj_segment [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C : List V} {Y
    : Set V}
    (hopt : OptimalWheel G C Y)
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u) (hlen : Even u.length)
    (hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v)
    (hXt : ∀ v ∈ u.dropLast, ¬ VertexComplete G v (wheelSystemX x t)) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨k, hk, hkadj, hkmin, hH⟩ :=
    exists_least_neighbour_hole hG hT hTshape hA₀ hhub hcon hu hlen hadj hXt
  let H := [z, y] ++ u.take (k + 1) ++ [x (t + 1)]
  have ⟨hHhole, hHlen, hHout, hHcomp⟩ :
      IsHoleList G H ∧ 6 ≤ holeLength H ∧ (∀ w ∈ H, w ∉ wheelSystemX x t) ∧
        (∀ w ∈ H, VertexComplete G w (wheelSystemX x t) ↔ w = z ∨ w = y) := hH
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, -, -, -, -, -, -, -, hXanti, -, -, -, -, -, -, -, -, -, -, hpath, -⟩ := hcons
  have hzmem : z ∈ H := by simp [H]
  have hymem : y ∈ H := by simp [H]
  have hzy : G.Adj z y := path_adj_succ hpath (i := 0) (hi := by simp)
  have hzcomp : VertexComplete G z (wheelSystemX x t) := (hHcomp z hzmem).2 (Or.inl rfl)
  have hycomp : VertexComplete G y (wheelSystemX x t) := (hHcomp y hymem).2 (Or.inr rfl)
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hhatOrLeap :=
    hat_or_leap_of_complete_edge G hBerge (wheelSystemX x t)
      hXanti H hHhole hHout (Nat.le_of_succ_le hHlen) z y hzmem hymem hzy hzcomp hycomp
      (fun w hw hwc => (hHcomp w hw).mp hwc)
  rcases hhatOrLeap with hhat | hleap
  · obtain ⟨h, hhX, hhat⟩ := hhat
    exact false_of_hat_on_least_hole
      hG hT hTshape hA₀ hhub hcon hu hk hkmin hH h hhX hhat
  · exact no_leap_on_least_hole
      hG hopt hT hTshape hA₀ hhub hcon hu hlen hadj hk hH hleap

end PaperLib.PerfectGraph
