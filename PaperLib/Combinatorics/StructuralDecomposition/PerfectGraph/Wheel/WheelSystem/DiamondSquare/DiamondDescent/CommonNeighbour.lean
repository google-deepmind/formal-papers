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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# The common neighbour of the top two terms

In the descent for diamonds, let `q ∈ A_{t−2}` be adjacent to both `x_t` and `x_{t−1}`. This file
shows that `q` has a neighbour in `A_{t−3}`. Then, by the maximality of `A_{t−3}`, `q` is
`X_{t−3}`-complete and not adjacent to `x_{t−2}`.

## Main results

* `exists_adj_mem_wheelSystemA_of_common_neighbour`: `q` has a neighbour in `A_{t−3}`
* `vertexComplete_of_common_neighbour`: `q` is `X_{t−3}`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- `Ḡ`-anticonnectedness is `G`-connectedness. -/
private theorem anticonnected_compl {G : SimpleGraph V} {S : Set V} (h : ConnectedSet G S) :
    AnticonnectedSet Gᶜ S := by
  unfold AnticonnectedSet
  rwa [compl_compl]

omit [Fintype V] [DecidableEq V] in
/-- Being `Ḡ`-complete to `S` means being distinct from and nonadjacent to every vertex
of `S`. -/
private theorem vertexComplete_compl_iff {G : SimpleGraph V} {v : V} {S : Set V} :
    VertexComplete Gᶜ v S ↔ ∀ s ∈ S, v ≠ s ∧ ¬ G.Adj v s := by
  constructor
  · intro h s hs
    have h2 := h s hs
    rw [SimpleGraph.compl_adj] at h2
    exact h2
  · intro h s hs
    rw [SimpleGraph.compl_adj]
    exact h s hs

omit [DecidableEq V] [Fintype V] in
/-- Extending the antipath `Q` by `z` and `x_t` yields an antipath of length at least four whose
ends are `Ḡ`-complete to `S`, so `Q` has even length. -/
private theorem even_pathLength_antipath_common_neighbour [Finite V] {G : SimpleGraph V}
    (hF5 : InF5 G) {z q : V} {x : ℕ → V} {t : ℕ} {S : Set V} {Q : List V}
    (hScon : ConnectedSet G S) (hzS : z ∉ S) (hxtS_mem : x t ∉ S)
    (hzNadjS : ∀ s ∈ S, ¬ G.Adj z s) (hxtS : ∀ s ∈ S, ¬ G.Adj (x t) s)
    (hzt : G.Adj z (x t)) (hnonadj : ¬ G.Adj (x t) (x (t - 1))) (hxt_ne1 : x t ≠ x (t - 1))
    (hzq : ¬ G.Adj z q) (hqnez : q ≠ z)
    (hQp : IsPathFrom Gᶜ Q q (x (t - 1))) (hQlen2 : 2 ≤ pathLength Q)
    (hzQ : z ∉ Q) (hxtQ : x t ∉ Q) (hQnotS : ∀ w ∈ Q, w ∉ S)
    (hzadjQ : ∀ w ∈ Q, w ≠ q → G.Adj z w)
    (hxtadjQ : ∀ w ∈ Q, w ≠ x (t - 1) → G.Adj (x t) w)
    (hnbrS : ∀ w ∈ Q, ∃ s ∈ S, G.Adj w s) :
    Even (pathLength Q) := by
  classical
  have := Fintype.ofFinite V
  have hQnlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQp.1
  have hP : IsPathFrom Gᶜ (z :: (Q ++ [x t])) z (x t) := by
    refine isPathFrom_cons_concat hQp ?_ ?_ ?_ ?_ hzQ hxtQ ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨fun h => hqnez h.symm, hzq⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hxt_ne1, hnonadj⟩
    · rw [SimpleGraph.compl_adj]; rintro ⟨-, hnadj⟩; exact hnadj hzt
    · exact fun h => G.irrefl (h ▸ hzt)
    · intro w hw hwq; rw [SimpleGraph.compl_adj]; rintro ⟨-, hnadj⟩; exact hnadj (hzadjQ w hw hwq)
    · intro w hw hw1; rw [SimpleGraph.compl_adj]; rintro ⟨-, hnadj⟩; exact hnadj (hxtadjQ w hw hw1)
  have hPlen : pathLength (z :: (Q ++ [x t])) = Q.length + 1 :=
    pathLength_cons_append_singleton z (x t) Q
  have hPeven : Even (pathLength (z :: (Q ++ [x t]))) := by
    rcases Nat.even_or_odd (pathLength (z :: (Q ++ [x t]))) with hev | hodd
    · exact hev
    exfalso
    have hXP : S ⊆ {v : V | v ∈ z :: (Q ++ [x t])}ᶜ := fun s hs hmem => by
      simp only [Set.mem_ofPred_eq, mem_cons_append_singleton] at hmem
      rcases hmem with h | h | h
      · exact hzS (h ▸ hs)
      · exact hQnotS s h hs
      · exact hxtS_mem (h ▸ hs)
    have hzC : VertexComplete Gᶜ z S :=
      vertexComplete_compl_iff.mpr fun s hs => ⟨fun h => hzS (h ▸ hs), hzNadjS s hs⟩
    have hxtC : VertexComplete Gᶜ (x t) S :=
      vertexComplete_compl_iff.mpr fun s hs => ⟨fun h => hxtS_mem (h ▸ hs), hxtS s hs⟩
    have hends : ∀ w ∈ z :: (Q ++ [x t]), VertexComplete Gᶜ w S → w = z ∨ w = x t := by
      intro w hw hwC
      rcases mem_cons_append_singleton.mp hw with h | h | h
      · exact Or.inl h
      · exfalso
        obtain ⟨s, hs, hadj⟩ := hnbrS w h
        exact (vertexComplete_compl_iff.mp hwC s hs).2 hadj
      · exact Or.inr h
    rcases complete_edge_or_short_of_odd_path Gᶜ (inF5_compl.mpr hF5)
        (z :: (Q ++ [x t])) z (x t) hP hodd S hXP (anticonnected_compl hScon) hzC hxtC
      with ⟨u, hu, v, hv, hadj, huC, hvC⟩ | h2
    · rcases hends u hu huC with rfl | rfl <;> rcases hends v hv hvC with hv' | hv'
      · exact Gᶜ.irrefl (hv' ▸ hadj)
      · rw [hv', SimpleGraph.compl_adj] at hadj; exact hadj.2 hzt
      · rw [hv', SimpleGraph.compl_adj] at hadj; exact hadj.2 hzt.symm
      · exact Gᶜ.irrefl (hv' ▸ hadj)
    · omega
  obtain ⟨k, hk⟩ := hPeven
  exact ⟨k - 1, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Once the antipath `Q` from `q` to `x_{t−1}` has even length, `x_t :: Q.reverse` is an odd
antipath from `x_t` to `q`; if `q` had no neighbour in `A_{t−3}`, `z` would be adjacent in `Gᶜ` to
an internal vertex of `x_t :: Q.reverse`, contradicting `hzadjQ`. -/
private theorem exists_adj_wheelSystemA_of_even_antipath [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {z q : V} {A₀ : Set V} (hframe : IsFrame G z A₀)
    {x : ℕ → V} {t : ℕ} {Q : List V}
    (hqt : G.Adj q (x t)) (hnonadj : ¬ G.Adj (x t) (x (t - 1))) (hxt_ne1 : x t ≠ x (t - 1))
    (hxA3t : x t ∉ wheelSystemA G z A₀ x (t - 3))
    (hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3))
    (hzA3 : z ∉ wheelSystemA G z A₀ x (t - 3))
    (hzNadjA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj z a)
    (hxtA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a)
    (hQp : IsPathFrom Gᶜ Q q (x (t - 1))) (hQeven : Even (pathLength Q))
    (hxtQ : x t ∉ Q) (hQnotA3 : ∀ w ∈ Q, w ∉ wheelSystemA G z A₀ x (t - 3))
    (hzadjQ : ∀ w ∈ Q, w ≠ q → G.Adj z w)
    (hxtadjQ : ∀ w ∈ Q, w ≠ x (t - 1) → G.Adj (x t) w)
    (hnbrA3 : ∀ w ∈ Q, w ≠ q → ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj w a) :
    ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b := by
  classical
  have := Fintype.ofFinite V
  by_contra hqno
  push Not at hqno
  have hQnlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQp.1
  have hP2 : IsPathFrom Gᶜ (x t :: Q.reverse) (x t) q := by
    refine isPathFrom_cons (isPathFrom_reverse hQp) ?_ (by simpa using hxtQ) ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hxt_ne1, hnonadj⟩
    · intro w hw hw1
      rw [SimpleGraph.compl_adj]
      rintro ⟨-, hnadj⟩
      exact hnadj (hxtadjQ w (by simpa using hw) hw1)
  have hP2mem : ∀ w ∈ x t :: Q.reverse, w = x t ∨ w ∈ Q := fun w hw => by
    rcases List.mem_cons.mp hw with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hP2len : pathLength (x t :: Q.reverse) = Q.length := by rw [pathLength_cons]; simp
  have hP2odd : Odd (pathLength (x t :: Q.reverse)) := by
    obtain ⟨k, hk⟩ := hQeven
    exact ⟨k, by omega⟩
  have hxtC3 : VertexComplete Gᶜ (x t) (wheelSystemA G z A₀ x (t - 3)) :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hxA3t (h ▸ ha), hxtA3 a ha⟩
  have hqC3 : VertexComplete Gᶜ q (wheelSystemA G z A₀ x (t - 3)) :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hqA3 (h ▸ ha), hqno a ha⟩
  have hzC3 : VertexComplete Gᶜ z (wheelSystemA G z A₀ x (t - 3)) :=
    vertexComplete_compl_iff.mpr fun a ha => ⟨fun h => hzA3 (h ▸ ha), hzNadjA3 a ha⟩
  have hends2 : ∀ w ∈ x t :: Q.reverse,
      VertexComplete Gᶜ w (wheelSystemA G z A₀ x (t - 3)) → w = x t ∨ w = q := by
    intro w hw hwC
    rcases hP2mem w hw with h | h
    · exact Or.inl h
    by_cases hwq : w = q
    · exact Or.inr hwq
    · exfalso
      obtain ⟨a, ha, hadj⟩ := hnbrA3 w h hwq
      exact (vertexComplete_compl_iff.mp hwC a ha).2 hadj
  have hnoedge : ¬ ∃ u ∈ x t :: Q.reverse, ∃ v ∈ x t :: Q.reverse,
      EdgeComplete Gᶜ (wheelSystemA G z A₀ x (t - 3)) u v := by
    rintro ⟨u, hu, v, hv, hadj, huC, hvC⟩
    rcases hends2 u hu huC with rfl | rfl <;> rcases hends2 v hv hvC with hv' | hv'
    · exact Gᶜ.irrefl (hv' ▸ hadj)
    · rw [hv', SimpleGraph.compl_adj] at hadj; exact hadj.2 hqt.symm
    · rw [hv', SimpleGraph.compl_adj] at hadj; exact hadj.2 hqt
    · exact Gᶜ.irrefl (hv' ▸ hadj)
  have hpX : ∀ w ∈ x t :: Q.reverse, w ∉ wheelSystemA G z A₀ x (t - 3) := fun w hw => by
    rcases hP2mem w hw with h | h
    · exact h ▸ hxA3t
    · exact hQnotA3 w h
  obtain ⟨w, hwint, hzw⟩ :=
    exists_interior_adj_of_vertexComplete Gᶜ hBerge.compl
      (wheelSystemA G z A₀ x (t - 3))
      (anticonnected_compl (connectedSet_wheelSystemA hframe.nonempty))
      (x t :: Q.reverse) (x t) q hP2 hpX hP2odd hxtC3 hqC3 hnoedge z hzC3
  obtain ⟨hwmem, hwxt, hwq⟩ := (mem_interior_iff_of_pathFrom hP2).mp hwint
  rcases hP2mem w hwmem with h | h
  · exact hwxt h
  · rw [SimpleGraph.compl_adj] at hzw
    exact hzw.2 (hzadjQ w h hwq)

omit [DecidableEq V] [Fintype V] in
omit [DecidableEq V] [Fintype V] in
/-- For `q ∈ A_{t-2}` adjacent to `x_{t-1}`, there is an antipath from `q` to `x_{t-1}` of
length at least 2 whose interior lies in `X_{t-2}`. -/
private theorem exists_antipath_q_to_prev [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {q : V} (hqA : q ∈ wheelSystemA G z A₀ x (t - 2)) (hqt1 : G.Adj q (x (t - 1))) :
    ∃ Q : List V, IsAntipathFrom G Q q (x (t - 1)) ∧
      (∀ w ∈ interior Q, w ∈ wheelSystemX x (t - 2)) ∧ 2 ≤ pathLength Q := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, hinj, _, _, _, hcond3, _⟩ := hws
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hqX2 : q ∉ wheelSystemX x (t - 2) := by
    rintro ⟨j, hj, rfl⟩; exact hxA2 j (by omega) hqA
  have hx1X2 : x (t - 1) ∉ wheelSystemX x (t - 2) := by
    rintro ⟨j, hj, hje⟩; have := hinj (t - 1) (by omega) j (by omega) hje; omega
  have hqnn : ∃ w ∈ wheelSystemX x (t - 2), ¬ G.Adj q w := by
    by_contra hcon; push Not at hcon; exact wheelSystemA_no_complete hqA fun w hw => hcon w hw
  have hx1nn : ∃ w ∈ wheelSystemX x (t - 2), ¬ G.Adj (x (t - 1)) w := by
    by_contra hcon; push Not at hcon
    have h := hcond3 (t - 1) (by omega) (by omega)
    have he : t - 1 - 1 = t - 2 := by omega
    rw [he] at h
    exact h fun w hw => hcon w hw
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in
    (anticonnected_wheelSystemX hws (t - 2) (by omega)) hqX2 hx1X2 hqnn hx1nn
  have hQp : IsPathFrom Gᶜ Q q (x (t - 1)) := hQ
  have hqnex1 : q ≠ x (t - 1) := fun h => hxA2 (t - 1) (by omega) (h ▸ hqA)
  have hQlen0 : pathLength Q ≠ 0 := by
    intro h0
    have hpos : 0 < Q.length := path_length_pos hQp.1
    have hlen1 : Q.length = 1 := by have := pathLength.eq_1 Q; omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
    subst ha
    have h0' : a = q := by simpa using hQp.2.1
    have h1' : a = x (t - 1) := by simpa using hQp.2.2
    exact hqnex1 (h0'.symm.trans h1')
  have hQlen1 : pathLength Q ≠ 1 := by
    intro h1
    have hadj := isPathFrom_ends_adj_of_length_one hQp h1
    rw [SimpleGraph.compl_adj] at hadj
    exact hadj.2 hqt1
  exact ⟨Q, hQ, hQint, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥
4`. Let `q ∈ A_{t−2}` be adjacent to `x_t` and `x_{t−1}`. Let `S` be a connected set with `A_{t−3} ⊆
S ⊆ A_{t−2}` such that `q` has a neighbour in `S` and `x_t` has none. If `x_{t−1}` has a neighbour
in `A_{t−3}`, then so does `q`. -/
theorem exists_adj_mem_wheelSystemA_of_common_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7
    G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hqA : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1)))
    {S : Set V} (hScon : ConnectedSet G S)
    (hSsub : S ⊆ wheelSystemA G z A₀ x (t - 2))
    (hA3S : wheelSystemA G z A₀ x (t - 3) ⊆ S)
    (hqS : ∃ s ∈ S, G.Adj q s)
    (hxtS : ∀ s ∈ S, ¬ G.Adj (x t) s)
    (hnbr1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a) :
    ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  obtain ⟨hws, -, -, -, -, -, _, hXc, -⟩ := id hd
  have ⟨_, hinj, _, _, _, _, hzadj⟩ := hws
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) := z_notMem_wheelSystemA_of_le hws (by omega)
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hxA3 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 3) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hzS : z ∉ S := fun h => hzA2 (hSsub h)
  have hxS : ∀ j ≤ t, x j ∉ S := fun j hj h => hxA2 j hj (hSsub h)
  have hzNadjS : ∀ s ∈ S, ¬ G.Adj z s := fun s hs => wheelSystemA_no_nbr (hSsub hs)
  have hqnotS : q ∉ S := fun h => hxtS q h hqt.symm
  have hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hqnotS (hA3S h)
  have hzA3 : z ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hzS (hA3S h)
  have hzNadjA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj z a := fun a ha =>
    hzNadjS a (hA3S ha)
  have hxtA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a := fun a ha =>
    hxtS a (hA3S ha)
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA
  have hqnez : q ≠ z := fun h => hzA2 (h ▸ hqA)
  have hxt_ne1 : x t ≠ x (t - 1) := fun h => by
    have := hinj t le_rfl (t - 1) (by omega) h; omega
  obtain ⟨Q, hQ, hQint, hQlen2⟩ := exists_antipath_q_to_prev hws ht hqA hqt1
  have hQp : IsPathFrom Gᶜ Q q (x (t - 1)) := hQ
  have hQmem : ∀ w ∈ Q, w = q ∨ w = x (t - 1) ∨ w ∈ wheelSystemX x (t - 2) := by
    intro w hw
    by_cases h1 : w = q
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint w ((mem_interior_iff_of_pathFrom hQp).mpr ⟨hw, h1, h2⟩)))
  have hzadjQ : ∀ w ∈ Q, w ≠ q → G.Adj z w := by
    intro w hw hwq
    rcases hQmem w hw with h | h | ⟨j, hj, hje⟩
    · exact absurd h hwq
    · exact h ▸ hzadj (t - 1) (by omega)
    · exact hje ▸ hzadj j (by omega)
  have hxtadjQ : ∀ w ∈ Q, w ≠ x (t - 1) → G.Adj (x t) w := by
    intro w hw hw1
    rcases hQmem w hw with h | h | h
    · exact h ▸ hqt.symm
    · exact absurd h hw1
    · exact hXc w h
  have hQnotS : ∀ w ∈ Q, w ∉ S := by
    intro w hw
    rcases hQmem w hw with h | h | ⟨j, hj, hje⟩
    · exact h ▸ hqnotS
    · exact h ▸ hxS (t - 1) (by omega)
    · exact hje ▸ hxS j (by omega)
  have hQnotA3 : ∀ w ∈ Q, w ∉ wheelSystemA G z A₀ x (t - 3) := fun w hw hmem =>
    hQnotS w hw (hA3S hmem)
  have hzQ : z ∉ Q := fun hmem => by
    rcases hQmem z hmem with h | h | ⟨j, hj, hje⟩
    · exact hqnez h.symm
    · exact G.irrefl (h ▸ hzadj (t - 1) (by omega))
    · exact G.irrefl (hje ▸ hzadj j (by omega))
  have hxtQ : x t ∉ Q := fun hmem => by
    rcases hQmem (x t) hmem with h | h | ⟨j, hj, hje⟩
    · exact hxA2 t le_rfl (h ▸ hqA)
    · exact hxt_ne1 h
    · have := hinj t le_rfl j (by omega) hje; omega
  have hnbrA3 : ∀ w ∈ Q, w ≠ q → ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj w a := by
    intro w hw hwq
    rcases hQmem w hw with h | h | ⟨j, hj, hje⟩
    · exact absurd h hwq
    · subst h; exact hnbr1
    · subst hje
      exact exists_nbr_wheelSystemA hframe hws (i := j) (k := t - 3)
        (by omega) (by omega) (by omega)
  have hnbrS : ∀ w ∈ Q, ∃ s ∈ S, G.Adj w s := by
    intro w hw
    by_cases hwq : w = q
    · subst hwq; exact hqS
    · obtain ⟨a, ha, hadj⟩ := hnbrA3 w hw hwq; exact ⟨a, hA3S ha, hadj⟩
  have hQeven : Even (pathLength Q) := even_pathLength_antipath_common_neighbour hF5 hScon hzS
    (hxS t le_rfl) hzNadjS hxtS (hzadj t le_rfl) hnonadj hxt_ne1 hzq hqnez hQp hQlen2
    hzQ hxtQ hQnotS hzadjQ hxtadjQ hnbrS
  exact exists_adj_wheelSystemA_of_even_antipath hBerge hframe hqt hnonadj hxt_ne1
    (hxA3 t le_rfl) hqA3 hzA3 hzNadjA3 hxtA3 hQp hQeven hxtQ hQnotA3 hzadjQ hxtadjQ hnbrA3

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`. If `q ∈ A_{t−2} \ A_{t−3}` has a neighbour in
`A_{t−3}`, then `q` is `X_{t−3}`-complete and not adjacent to `x_{t−2}`. -/
theorem vertexComplete_of_common_neighbour [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hqA : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqA3 : q ∉ wheelSystemA G z A₀ x (t - 3))
    (hnbr : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b) :
    VertexComplete G q (wheelSystemX x (t - 3)) ∧ ¬ G.Adj q (x (t - 2)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, -, -, -, -, -, ht3, -, -⟩ := id hd
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA
  have hcomp : VertexComplete G q (wheelSystemX x (t - 3)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega) hzq hqA3 hnbr
  refine ⟨hcomp, ?_⟩
  intro hadj
  refine wheelSystemA_no_complete hqA ?_
  rintro w ⟨j, hj, rfl⟩
  rcases Nat.lt_or_ge j (t - 2) with hlt | hge
  · exact hcomp (x j) (mem_wheelSystemX.2 ⟨j, by omega, rfl⟩)
  · have hje : j = t - 2 := by omega
    subst hje
    exact hadj

end PaperLib.PerfectGraph
