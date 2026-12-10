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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.NextTermNotComplete
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No leap on the least hole

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. The
hole `z-y-u₁-⋯-uₖ-x_{t+1}-z` through the first neighbour `uₖ` of `x_{t+1}` has no leap in `X_t` at
the edge `zy`, in either direction.

## Main results

* `no_leap_on_least_hole`: no leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A rotation of a list with no repeated vertex is determined by its first vertex. -/
private theorem rotate_index_eq {V : Type*} {H : List V} (hnd : H.Nodup)
    {i j : ℕ} (hj : j < H.length) {w : V}
    (hhead : (H.rotate i).head? = some w) (hjw : H[j]'hj = w) :
    H.rotate i = H.rotate j := by
  have hpos : 0 < H.length := by omega
  have hmod : i % H.length < H.length := Nat.mod_lt _ hpos
  have hg : (H.rotate i).head? = H[(0 + i) % H.length]? := by
    rw [List.head?_eq_getElem?, List.getElem?_rotate hpos]
  rw [hg, Nat.zero_add, List.getElem?_eq_getElem hmod] at hhead
  have heq : H[i % H.length]'hmod = w := Option.some.inj hhead
  have hij : i % H.length = j := hnd.getElem_inj_iff.mp (heq.trans hjw.symm)
  rw [← List.rotate_mod H i, hij]

/-- Positions `2,…,k+3` of a cycle of length `k+4` are cyclically consecutive exactly when
they are consecutive: the wrap-around edge of the cycle has been cut away. -/
private theorem arc_adj_iff {k i j : ℕ} (hi : i < k + 2) (hj : j < k + 2) :
    ((j + 2 = (i + 2 + 1) % (k + 4) ∨ i + 2 = (j + 2 + 1) % (k + 4))
      ↔ (i + 1 = j ∨ j + 1 = i)) := by
  have e1 : (i + 2 + 1) % (k + 4) = if i + 3 = k + 4 then 0 else i + 3 := by
    split_ifs with h
    · rw [show i + 2 + 1 = k + 4 by omega, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have e2 : (j + 2 + 1) % (k + 4) = if j + 3 = k + 4 then 0 else j + 3 := by
    split_ifs with h
    · rw [show j + 2 + 1 = k + 4 by omega, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2]
  clear e1 e2
  split_ifs with h1 h2 h2 <;>
    (try simp only [false_or, or_false, false_iff]) <;> omega

/-- Dropping the first two vertices of a hole `z :: y :: M` leaves an induced path `M`. -/
private theorem isPathList_hole_tail {V : Type*} {G : SimpleGraph V} {z y : V} {M : List V}
    {k : ℕ} (hhole : IsHoleList G (z :: y :: M)) (hMlen : M.length = k + 2) :
    IsPathList G M := by
  obtain ⟨-, hnd', hadj'⟩ := hhole
  have hMnd : M.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
  refine ⟨fun h => by rw [h] at hMlen; simp at hMlen, hMnd, ?_⟩
  intro i j hi hj
  rw [hMlen] at hi hj
  have hlenH : (z :: y :: M).length = k + 4 := by simp only [List.length_cons, hMlen]
  have e := hadj' (i + 2) (j + 2) (by rw [hlenH]; omega) (by rw [hlenH]; omega)
  simp only [List.getElem_cons_succ, hlenH] at e
  rw [e]
  exact arc_adj_iff hi hj

/-- A forward leap `(a, b)` for `z :: y :: M` at `zy` contradicts the odd-path theorem for `Y`. -/
private theorem false_of_forward_leap_on_least_hole {V : Type*} [Finite V] {G : SimpleGraph V}
    (hF5 : InF5 G) {Y : Set V} {z y a b : V} {M : List V} {k : ℕ}
    (hnd : (z :: y :: M).Nodup) (hMpath : IsPathList G M) (hMlen : M.length = k + 2)
    (hk2 : 2 ≤ k) (hkeven : Even k)
    (hMnotY : ∀ w ∈ M, w ∉ Y) (hMnotYC : ∀ w ∈ M, ¬ VertexComplete G w Y)
    (hYanti : AnticonnectedSet G Y) (haY : VertexComplete G a Y) (hbY : VertexComplete G b Y)
    (haz : a ≠ z) (hay : a ≠ y) (hbz : b ≠ z) (hby : b ≠ y) (haM : a ∉ M) (hbM : b ∉ M)
    (hleap : IsLeapForHole G (z :: y :: M) z y a b) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, i, hhd, -, hpl, -, hab, hnab, hAdjA, hAdjB⟩ := hleap
  have hrot : (z :: y :: M).rotate i = (z :: y :: M).rotate 1 :=
    rotate_index_eq hnd (j := 1) (by simp) hhd (by simp)
  rw [hrot] at hAdjA hAdjB
  have hProt : (z :: y :: M).rotate 1 = y :: (M ++ [z]) := by rw [List.rotate_cons_succ]; simp
  rw [hProt] at hAdjA hAdjB
  have hPlen : (y :: (M ++ [z])).length = k + 4 := by simp [hMlen]
  have hbridge : ∀ (c w : V), c ≠ z → c ≠ y → ((G.deleteEdges {s(z, y)}).Adj c w ↔ G.Adj c w) := by
    intro c w hcz hcy
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hcz h1
    · exact hcy h1
  have hPmid : ∀ (m : ℕ) (hm : m < M.length) (h2 : m + 1 < (y :: (M ++ [z])).length),
      (y :: (M ++ [z]))[m + 1]'h2 = M[m]'hm := fun m hm _ => by
    simp only [List.getElem_cons_succ]; exact List.getElem_append_left hm
  have hM0lt : (0 : ℕ) < M.length := by omega
  have hMklt : k + 1 < M.length := by omega
  have hAM : G.Adj a (M[0]'hM0lt) := by
    have hi1 : (0 : ℕ) + 1 < (y :: (M ++ [z])).length := by omega
    have h := (hAdjA (0 + 1) hi1).mpr (Or.inr (Or.inl rfl))
    rw [hPmid 0 hM0lt hi1] at h
    exact (hbridge a _ haz hay).mp h
  have hAother : ∀ w ∈ M, w ≠ (M[0]'hM0lt) → ¬ G.Adj a w := by
    intro w hw hw0 hcontra
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    have hi1 : m + 1 < (y :: (M ++ [z])).length := by omega
    have h := (hAdjA (m + 1) hi1).mp
      (by rw [hPmid m hm hi1]; exact (hbridge a _ haz hay).mpr hcontra)
    rw [hPlen] at h
    have hm0 : m = 0 := by omega
    subst hm0; exact hw0 rfl
  have hBM : G.Adj b (M[k + 1]'hMklt) := by
    have hi1 : (k + 1) + 1 < (y :: (M ++ [z])).length := by omega
    have h := (hAdjB ((k + 1) + 1) hi1).mpr (Or.inr (Or.inl (by omega)))
    rw [hPmid (k + 1) hMklt hi1] at h
    exact (hbridge b _ hbz hby).mp h
  have hBother : ∀ w ∈ M, w ≠ (M[k + 1]'hMklt) → ¬ G.Adj b w := by
    intro w hw hwk hcontra
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    have hi1 : m + 1 < (y :: (M ++ [z])).length := by omega
    have h := (hAdjB (m + 1) hi1).mp
      (by rw [hPmid m hm hi1]; exact (hbridge b _ hbz hby).mpr hcontra)
    rw [hPlen] at h
    have hmk : m = k + 1 := by omega
    subst hmk; exact hwk rfl
  have hnab' : ¬ G.Adj a b := fun h => hnab ((hbridge a b haz hay).mpr h)
  have hMfrom : IsPathFrom G M (M[0]'hM0lt) (M[k + 1]'hMklt) :=
    ⟨hMpath, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hM0lt],
      by rw [List.getLast?_eq_getElem?, show M.length - 1 = k + 1 by omega,
        List.getElem?_eq_getElem hMklt]⟩
  have hP' : IsPathFrom G (a :: (M ++ [b])) a b :=
    isPathFrom_cons_concat hMfrom hAM hBM hnab' hab haM hbM hAother hBother
  have hP'len : pathLength (a :: (M ++ [b])) = k + 3 := by
    rw [pathLength_cons_append_singleton, hMlen]
  have hP'odd : Odd (pathLength (a :: (M ++ [b]))) := by
    rw [hP'len]; obtain ⟨m, hm⟩ := hkeven; exact ⟨m + 1, by omega⟩
  have hYP : Y ⊆ {v : V | v ∈ (a :: (M ++ [b]))}ᶜ := by
    intro w hw hmem
    simp only [Set.mem_ofPred_eq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact G.irrefl (haY w hw)
    · rcases List.mem_append.mp hm with hm' | hm'
      · exact hMnotY w hm' hw
      · rw [List.mem_singleton] at hm'; subst hm'; exact G.irrefl (hbY w hw)
  rcases complete_edge_or_short_of_odd_path G hF5 (a :: (M ++ [b])) a b hP' hP'odd Y hYP hYanti
      haY hbY with ⟨w1, hw1, w2, hw2, hedge⟩ | ⟨hl3, -⟩
  · have hclass : ∀ w ∈ (a :: (M ++ [b])), VertexComplete G w Y → w = a ∨ w = b := by
      intro w hw hwc
      rcases List.mem_cons.mp hw with rfl | hm
      · exact Or.inl rfl
      · rcases List.mem_append.mp hm with hm' | hm'
        · exact absurd hwc (hMnotYC w hm')
        · exact Or.inr (List.mem_singleton.mp hm')
    rcases hclass w1 hw1 hedge.2.1 with rfl | rfl <;>
      rcases hclass w2 hw2 hedge.2.2 with rfl | rfl
    · exact G.irrefl hedge.1
    · exact hnab' hedge.1
    · exact hnab' hedge.1.symm
    · exact G.irrefl hedge.1
  · rw [hP'len] at hl3; omega

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Let
`uₖ` be the first of `u₁, …, uₙ₋₁` adjacent to `x_{t+1}`, and suppose `H = z-y-u₁-⋯-uₖ-x_{t+1}-z` is
a hole of length at least six off `X_t` whose only `X_t`-complete vertices are `z` and `y`. Then
there are no `a, b ∈ X_t` that form a leap for `H` at `zy` or at `yz`. -/
theorem no_leap_on_least_hole
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hopt : OptimalWheel G C Y)
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hlen : Even u.length)
    (hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v)
    {k : ℕ} (hk : k < u.dropLast.length)
    (hH :
      let H := [z, y] ++ u.take (k + 1) ++ [x (t + 1)]
      IsHoleList G H ∧
      6 ≤ holeLength H ∧
      (∀ w ∈ H, w ∉ wheelSystemX x t) ∧
      (∀ w ∈ H, VertexComplete G w (wheelSystemX x t) ↔ w = z ∨ w = y)) :
    let H := [z, y] ++ u.take (k + 1) ++
        [x (t + 1)]
    ¬ ∃ a ∈ wheelSystemX x t, ∃ b ∈ wheelSystemX x t,
      IsLeapForHole G H z y a b ∨ IsLeapForHole G H y z a b := by
  have := Fintype.ofFinite V
  classical
  dsimp only
  obtain ⟨hhole, hlen6, hnotX, hXcomp⟩ := hH
  have hHeq : [z, y] ++ u.take (k + 1) ++ [x (t + 1)]
      = z :: y :: (u.take (k + 1) ++ [x (t + 1)]) := by simp
  rw [hHeq] at hhole hlen6 hnotX hXcomp ⊢
  set M : List V := u.take (k + 1) ++ [x (t + 1)] with hMdef
  have hdl : u.dropLast.length = u.length - 1 := List.length_dropLast
  have hMlen : M.length = k + 2 := by
    rw [hMdef]; simp only [List.length_append, List.length_take, List.length_singleton]; omega
  have hk2 : 2 ≤ k := by simp only [holeLength, List.length_cons, hMlen] at hlen6; omega
  have ⟨⟨⟨hF5, _⟩, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hkeven : Even k := by
    obtain ⟨m, hm⟩ := hBerge.even_of_isHoleList hhole
    simp only [holeLength, List.length_cons, hMlen] at hm
    exact ⟨m - 2, by omega⟩
  have hnd : (z :: y :: M).Nodup := hole_nodup hhole
  have hyM : y ∉ M := (List.nodup_cons.mp ((List.nodup_cons.mp hnd).2)).1
  have hzM : z ∉ M := fun hz => (List.nodup_cons.mp hnd).1 (by simp [hz])
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXY, -, -, -, -, -, -⟩ := hcons
  have hMpath : IsPathList G M := isPathList_hole_tail hhole hMlen
  have hMnotY : ∀ w ∈ M, w ∉ Y := fun w hw hwY => by
    rcases (hXcomp w (by simp [hw])).mp (fun v hv => (hXY hv hwY).symm) with rfl | rfl
    · exact hzM hw
    · exact hyM hw
  have ⟨_, _, _, _, huNotY⟩ := hu
  have hMnotYC : ∀ w ∈ M, ¬ VertexComplete G w Y := by
    intro w hw
    rw [hMdef] at hw
    rcases List.mem_append.mp hw with h | h
    · exact huNotY w (List.mem_of_mem_take h)
    · rw [List.mem_singleton.mp h]
      exact not_vertexComplete_next_term hG hopt hT hTshape hA₀ hhub hcon hu hlen hadj
  rintro ⟨a, haX, b, hbX, hleap⟩
  have haH : a ∉ (z :: y :: M) := fun h => hnotX a h haX
  have hbH : b ∉ (z :: y :: M) := fun h => hnotX b h hbX
  rcases hleap with hleap | hleap
  · exact false_of_forward_leap_on_least_hole hF5 hnd hMpath hMlen hk2 hkeven hMnotY hMnotYC
      (wheel_hub_anticonnected (tail_isWheel hT)) (hXY haX) (hXY hbX)
      (by rintro rfl; exact haH (by simp)) (by rintro rfl; exact haH (by simp))
      (by rintro rfl; exact hbH (by simp)) (by rintro rfl; exact hbH (by simp))
      (fun h => haH (by simp [h])) (fun h => hbH (by simp [h])) hleap
  · obtain ⟨-, i, hhd, hlst, -⟩ := hleap
    have hrot : (z :: y :: M).rotate i = (z :: y :: M).rotate 0 :=
      rotate_index_eq hnd (j := 0) (by simp) hhd (by simp)
    rw [hrot, List.rotate_zero] at hlst
    have hlenH : (z :: y :: M).length = k + 4 := by simp only [List.length_cons, hMlen]
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (z :: y :: M).length - 1 < (z :: y :: M).length by omega)]
      at hlst
    have hy1 : (z :: y :: M)[1]'(by omega) = y := by simp
    have hidx := hnd.getElem_inj_iff.mp ((Option.some.inj hlst).trans hy1.symm)
    omega

end PaperLib.PerfectGraph
