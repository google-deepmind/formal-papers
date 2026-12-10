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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Reindexing wheel systems

This file collects tools for the descent for polished diamonds. Several outcomes are found by
deleting or moving terms of the wheel system, and these lemmas check that the new sequence is a
square, a diamond or a polished diamond. It also finds a middle vertex between `q` and `x_{t−1}`,
builds a square with a one-vertex hub, and shows that a certain antipath is odd.

## Main results

* `exists_ySquare_reindex`: a reindexed square
* `exists_polishedYDiamond_shift`: a shifted polished diamond
* `exists_middle_vertex`: the middle vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### tiny path helpers -/

omit [Fintype V] [DecidableEq V] in
private theorem one_le_pathLength_of_ne {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (huv : u ≠ v) : 1 ≤ pathLength p := by
  by_contra h
  have hpos : 0 < p.length := path_length_pos hp.1
  have hlen1 : p.length = 1 := by
    have := pathLength.eq_1 p; omega
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
  have e1 : a = u := by simpa using hp.2.1
  have e2 : a = v := by simpa using hp.2.2
  exact huv (e1 ▸ e2)

omit [DecidableEq V] [Fintype V] in
private theorem two_le_pathLength_of_nonadj [Finite V] {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ pathLength p := by
  classical
  have := Fintype.ofFinite V
  have h1 := one_le_pathLength_of_ne hp huv
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · exact absurd (isPathFrom_ends_adj_of_length_one hp h.symm) hnadj
  · omega

omit [Fintype V] [DecidableEq V] in
/-- Adjacent vertices of the complement are not adjacent in `G`. -/
theorem not_adj_of_adj_compl {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) :
    ¬ G.Adj u v := by
  rw [SimpleGraph.compl_adj] at h; exact h.2

omit [Fintype V] [DecidableEq V] in
/-- If `a ≠ c`, `a` and `b` are adjacent, `b` and `c` are adjacent, and `a` and `c` are not, then
`a-b-c` is a path from `a` to `c`. -/
theorem isPathFrom_triple {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) (hne : a ≠ c) :
    IsPathFrom G [a, b, c] a c := by
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  refine ⟨⟨by simp, ?_, ?_⟩, rfl, rfl⟩
  · simp [hab.ne, hne, hbc.ne]
  · intro i j hi hj
    have hi' : i < 3 := by simpa using hi
    have hj' : j < 3 := by simpa using hj
    interval_cases i <;> interval_cases j <;>
      simp_all [SimpleGraph.irrefl, hab.symm, hbc.symm]

/-! ### shared reindexing helpers -/

omit [Fintype V] [DecidableEq V] in
/-- If two sequences agree up to `m`, their sets `X_j` agree for all `j ≤ m`. -/
private theorem wheelSystemX_eq_of_eq_le {x x' : ℕ → V} {m : ℕ}
    (hlo : ∀ i, i ≤ m → x' i = x i) :
    ∀ j, j ≤ m → wheelSystemX x' j = wheelSystemX x j := by
  intro j hj
  ext v
  simp only [wheelSystemX, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, hlo k (by omega)⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (hlo k (by omega)).symm⟩

omit [Fintype V] [DecidableEq V] in
/-- If two sequences agree up to `m`, their sets `A_j` agree for all `j ≤ m`. -/
private theorem wheelSystemA_eq_of_eq_le {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x x' : ℕ → V} {m : ℕ} (hlo : ∀ i, i ≤ m → x' i = x i) :
    ∀ j, j ≤ m → wheelSystemA G z A₀ x' j = wheelSystemA G z A₀ x j := by
  intro j hj
  unfold wheelSystemA
  rw [wheelSystemX_eq_of_eq_le hlo j hj]

omit [Fintype V] [DecidableEq V] in
/-- If `x'` agrees with `x` up to `t - 3` and `x' (t - 2) = x (t - 1)`, then `X'_{t-2}` is
`X_{t-3} ∪ {x_{t-1}}`. -/
private theorem wheelSystemX_eq_union_next {x x' : ℕ → V} {t : ℕ} (ht : 4 ≤ t)
    (hlo : ∀ i, i ≤ t - 3 → x' i = x i) (hmid : x' (t - 2) = x (t - 1)) :
    wheelSystemX x' (t - 2) = wheelSystemX x (t - 3) ∪ {x (t - 1)} := by
  ext v
  simp only [wheelSystemX, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_or_ge k (t - 2) with h | h
    · exact Or.inl ⟨k, by omega, hlo k (by omega)⟩
    · have hk2 : k = t - 2 := by omega
      exact Or.inr (by rw [hk2, hmid])
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, by omega, (hlo k hk).symm⟩
    · exact ⟨t - 2, le_rfl, hmid.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Properties of the witness set `A_{t-3} ∪ {q}` used when reindexing `x_{t-1}` into slot `t - 2`.
-/
private theorem witness_union_singleton_props [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x x' : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t)
    (ht : 4 ≤ t) (hX'2 : wheelSystemX x' (t - 2) = wheelSystemX x (t - 3) ∪ {x (t - 1)})
    {q : V} (hzq : ¬ G.Adj z q) (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA3 : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b) :
    A₀ ⊆ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V) ∧
    ConnectedSet G (wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V)) ∧
    (∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V), ¬ G.Adj z v) ∧
    (∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V),
      ¬ VertexComplete G v (wheelSystemX x' (t - 2))) := by
  classical
  have := Fintype.ofFinite V
  have hA₀sub : A₀ ⊆ wheelSystemA G z A₀ x (t - 3) :=
    subset_wheelSystemA_of_one_le hframe hws (by omega)
  have hAconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  refine ⟨hA₀sub.trans Set.subset_union_left, connectedSet_union_singleton hAconn hqA3, ?_, ?_⟩
  · rintro v (hv | hv)
    · exact wheelSystemA_no_nbr hv
    · rw [Set.mem_singleton_iff] at hv; subst hv; exact hzq
  · rintro v (hv | hv) hcon
    · exact wheelSystemA_no_complete hv
        (fun w hw => hcon w (by rw [hX'2]; exact Or.inl hw))
    · rw [Set.mem_singleton_iff] at hv; subst hv
      exact hqx1 (hcon (x (t - 1)) (by rw [hX'2]; exact Or.inr rfl))

/-! ### the reindexed square `x₀,…,x_{t−3},x_{t−1},x_t` -/

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a wheel system with `t ≥ 4`, where `Y` is nonempty and anticonnected, avoids
`z` and every term, and `x₀, …, x_{t−1}` are `Y`-complete while `x_t` is not. Suppose `x_t` is
adjacent to `x_{t−1}` and has no neighbour in `A_{t−3}`. Let `q` be a nonneighbour of `z` that is
adjacent to `x_t`, not adjacent to `x_{t−1}`, and has a neighbour in `A_{t−3}`. If `x_{t−1}` has a
neighbour in `A_{t−3}` and neither `x_{t−1}` nor `x_t` is `X_{t−3}`-complete, then there is a
`Y`-square of height `t − 1`. -/
theorem exists_ySquare_reindex [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : z ∉ Y) (hxY : ∀ i ≤ t, x i ∉ Y)
    (hVC : ∀ i < t, VertexComplete G (x i) Y) (hnVC : ¬ VertexComplete G (x t) Y)
    (hadjt : G.Adj (x t) (x (t - 1)))
    (hnoA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a)
    {q : V} (hzq : ¬ G.Adj z q) (hqxt : G.Adj q (x t))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA3 : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b)
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hxtX3 : ¬ VertexComplete G (x t) (wheelSystemX x (t - 3))) :
    ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, hout, ⟨hnb0, hnb1, hA₀nc⟩, hcond2, hcond3, hzadj⟩ := id hws
  let x' : ℕ → V := fun i => x (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t)
  have hlo : ∀ i, i ≤ t - 3 → x' i = x i := fun i hi => by dsimp only [x']; rw [ite_eq_left hi]
  have hmid : x' (t - 2) = x (t - 1) := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hhi : x' (t - 1) = x t := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hbd : ∀ i, i ≤ t - 1 →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t) ≤ t := fun i hi => by
    split_ifs <;> omega
  have hbd' : ∀ i, i < t - 1 →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t) < t := fun i hi => by
    split_ifs <;> omega
  have hinj' : ∀ j ≤ t - 1, ∀ k ≤ t - 1, x' j = x' k → j = k := by
    intro j hj k hk h
    have h2 := hinj _ (hbd j hj) _ (hbd k hk) h
    split_ifs at h2 <;> omega
  have hXeq := wheelSystemX_eq_of_eq_le hlo
  have hAeq := wheelSystemA_eq_of_eq_le (G := G) (z := z) (A₀ := A₀) hlo
  have hX'2 := wheelSystemX_eq_union_next ht hlo hmid
  have hA₀sub := subset_wheelSystemA_of_one_le hframe hws (show 1 ≤ t - 3 by omega)
  have hAconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  obtain ⟨hBA₀, hBconn, hBz, hBX⟩ := witness_union_singleton_props hframe hws ht hX'2 hzq hqx1 hqA3
  have hqA'2 : q ∈ wheelSystemA G z A₀ x' (t - 2) :=
    mem_wheelSystemA_of_witness hBA₀ hBconn hBz hBX (Or.inr rfl)
  have hws' : IsWheelSystem G z A₀ x' (t - 1) := by
    refine ⟨by omega, hinj', fun j hj => hout _ (hbd j hj),
      ⟨by rw [hlo 0 (by omega)]; exact hnb0, by rw [hlo 1 (by omega)]; exact hnb1,
        by rw [hlo 0 (by omega), hlo 1 (by omega)]; exact hA₀nc⟩, ?_, ?_,
      fun j hj => hzadj _ (hbd j hj)⟩
    · intro i hi2 hit
      rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
      · obtain ⟨B, hB0, hBc, hBn, hBzz, hBnc⟩ := hcond2 i hi2 (by omega)
        exact ⟨B, hB0, hBc, by rw [hlo i (by omega)]; exact hBn, hBzz,
          fun v hv => by rw [hXeq (i - 1) (by omega)]; exact hBnc v hv⟩
      · rcases Nat.eq_or_lt_of_le hbig with rfl | hGt
        · exact ⟨wheelSystemA G z A₀ x (t - 3), hA₀sub, hAconn, by rw [hmid]; exact hx1A3,
            fun v hv => wheelSystemA_no_nbr hv, fun v hv => by
              rw [show t - 2 - 1 = t - 3 by omega, hXeq (t - 3) le_rfl]
              exact wheelSystemA_no_complete hv⟩
        · have hii : i = t - 1 := by omega
          exact ⟨wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V), hBA₀, hBconn,
            ⟨q, Or.inr rfl, by rw [hii, hhi]; exact hqxt.symm⟩, hBz,
            fun v hv => by rw [show i - 1 = t - 2 by omega]; exact hBX v hv⟩
    · intro i hi1 hit
      rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
      · rw [hlo i (by omega), hXeq (i - 1) (by omega)]; exact hcond3 i hi1 (by omega)
      · rcases Nat.eq_or_lt_of_le hbig with rfl | hGt
        · rw [hmid, show t - 2 - 1 = t - 3 by omega, hXeq (t - 3) le_rfl]; exact hx1X3
        · rw [show i = t - 1 by omega, hhi, show t - 1 - 1 = t - 2 by omega]
          exact fun hcon => hxtX3 (fun w hw => hcon w (by rw [hX'2]; exact Or.inl hw))
  have e1 : t - 1 - 1 = t - 2 := by omega
  have e2 : t - 1 - 2 = t - 3 := by omega
  exact ⟨x', hws', hYne, hYanti, ⟨hzY, fun i hi => hxY _ (hbd i hi)⟩,
    fun i hi => hVC _ (hbd' i hi), by rw [hhi]; exact hnVC, by omega,
    by rw [e1, hhi, hmid]; exact hadjt,
    by rw [e2, hAeq (t - 3) le_rfl, hhi]; exact hnoA3,
    by rw [e1, e2, hAeq (t - 3) le_rfl, hhi]; exact ⟨q, hqA'2, hqxt, hqA3⟩⟩

/-! ### the reindexed polished diamond `x₀,…,x_{t−3},x_{t−1},x_{t−2},x_t` -/

omit [DecidableEq V] [Fintype V] in
/-- Swapping `x_{t-2}` and `x_{t-1}` yields a wheel system of height `t`. -/
private theorem isWheelSystem_reindex_polished [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {q : V} (hqxt : G.Adj q (x t)) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    {x' : ℕ → V}
    (hx' : ∀ i, x' i = x (if i ≤ t - 3 then i else if i = t - 2 then t - 1
      else if i = t - 1 then t - 2 else t))
    (hX'2 : wheelSystemX x' (t - 2) = wheelSystemX x (t - 3) ∪ {x (t - 1)})
    (hX'1 : wheelSystemX x' (t - 1) = wheelSystemX x (t - 1))
    (hBX : ∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V),
      ¬ VertexComplete G v (wheelSystemX x' (t - 2))) :
    IsWheelSystem G z A₀ x' t := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, hout, ⟨hnb0, hnb1, hA₀nc⟩, hcond2, hcond3, hzadj⟩ := id hws
  have hlo : ∀ i, i ≤ t - 3 → x' i = x i := fun i hi => by rw [hx' i, ite_eq_left hi]
  have hmid : x' (t - 2) = x (t - 1) := by
    rw [hx' (t - 2), ite_eq_right (by omega), ite_eq_left rfl]
  have hmid2 : x' (t - 1) = x (t - 2) := by
    rw [hx' (t - 1), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hhi : x' t = x t := by
    rw [hx' t, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hbd : ∀ i, i ≤ t →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t - 2 else t) ≤ t := fun i hi => by split_ifs <;> omega
  have hinj' : ∀ j ≤ t, ∀ k ≤ t, x' j = x' k → j = k := by
    intro j hj k hk h
    rw [hx' j, hx' k] at h
    have h2 := hinj _ (hbd j hj) _ (hbd k hk) h
    split_ifs at h2 <;> omega
  have hXeq := wheelSystemX_eq_of_eq_le hlo
  have hA₀sub := subset_wheelSystemA_of_one_le hframe hws (show 1 ≤ t - 3 by omega)
  have hAconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA1conn : ConnectedSet G (wheelSystemA G z A₀ x (t - 1)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hA₀sub1 := subset_wheelSystemA_of_one_le hframe hws (show 1 ≤ t - 1 by omega)
  have hx2A3 := exists_nbr_wheelSystemA hframe hws (show t - 2 ≤ t by omega)
    (show 1 ≤ t - 3 by omega) (by omega)
  refine ⟨by omega, hinj', fun j hj => by rw [hx' j]; exact hout _ (hbd j hj),
    ⟨by rw [hlo 0 (by omega)]; exact hnb0, by rw [hlo 1 (by omega)]; exact hnb1,
      by rw [hlo 0 (by omega), hlo 1 (by omega)]; exact hA₀nc⟩, ?_, ?_,
    fun j hj => by rw [hx' j]; exact hzadj _ (hbd j hj)⟩
  · intro i hi2 hit
    rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
    · obtain ⟨B, hB0, hBc, hBn, hBzz, hBnc⟩ := hcond2 i hi2 (by omega)
      exact ⟨B, hB0, hBc, by rw [hlo i (by omega)]; exact hBn, hBzz,
        fun v hv => by rw [hXeq (i - 1) (by omega)]; exact hBnc v hv⟩
    · rcases Nat.eq_or_lt_of_le hbig with rfl | hGt
      · exact ⟨wheelSystemA G z A₀ x (t - 3), hA₀sub, hAconn, by rw [hmid]; exact hx1A3,
          fun v hv => wheelSystemA_no_nbr hv, fun v hv => by
            rw [show t - 2 - 1 = t - 3 by omega, hXeq (t - 3) le_rfl]
            exact wheelSystemA_no_complete hv⟩
      · rcases Nat.lt_or_ge i t with hlt | hge
        · exact ⟨wheelSystemA G z A₀ x (t - 3), hA₀sub, hAconn,
            by rw [show i = t - 1 by omega, hmid2]; exact hx2A3,
            fun v hv => wheelSystemA_no_nbr hv,
            fun v hv => by rw [show i - 1 = t - 2 by omega]; exact hBX v (Or.inl hv)⟩
        · exact ⟨wheelSystemA G z A₀ x (t - 1), hA₀sub1, hA1conn,
            ⟨q, hqA1, by rw [show i = t by omega, hhi]; exact hqxt.symm⟩,
            fun v hv => wheelSystemA_no_nbr hv,
            fun v hv => by
              rw [show i - 1 = t - 1 by omega, hX'1]; exact wheelSystemA_no_complete hv⟩
  · intro i hi1 hit
    rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
    · rw [hlo i (by omega), hXeq (i - 1) (by omega)]; exact hcond3 i hi1 (by omega)
    · rcases Nat.eq_or_lt_of_le hbig with rfl | hGt
      · rw [hmid, show t - 2 - 1 = t - 3 by omega, hXeq (t - 3) le_rfl]; exact hx1X3
      · rcases Nat.lt_or_ge i t with hlt | hge
        · rw [show i = t - 1 by omega, hmid2, show t - 1 - 1 = t - 2 by omega]
          intro hcon
          refine hcond3 (t - 2) (by omega) (by omega) ?_
          rw [show t - 2 - 1 = t - 3 by omega]
          exact fun w hw => hcon w (by rw [hX'2]; exact Or.inl hw)
        · rw [show i = t by omega, hhi, hX'1]; exact hcond3 t (by omega) le_rfl

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the reindexed square, suppose also `q ∈ A_{t−1}` and that `x_t` is
`X_{t−3}`-complete instead. Then there is a polished `Y`-diamond of height `t`. -/
theorem exists_polishedYDiamond_reindex [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : z ∉ Y) (hxY : ∀ i ≤ t, x i ∉ Y)
    (hVC : ∀ i < t, VertexComplete G (x i) Y) (hnVC : ¬ VertexComplete G (x t) Y)
    (hadjt : G.Adj (x t) (x (t - 1)))
    (hnoA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a)
    {q : V} (hzq : ¬ G.Adj z q) (hqxt : G.Adj q (x t))
    (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA3 : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b)
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3))) :
    ∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y := by
  classical
  have := Fintype.ofFinite V
  let x' : ℕ → V := fun i => x (if i ≤ t - 3 then i else if i = t - 2 then t - 1
    else if i = t - 1 then t - 2 else t)
  have hlo : ∀ i, i ≤ t - 3 → x' i = x i := fun i hi => by dsimp only [x']; rw [ite_eq_left hi]
  have hmid : x' (t - 2) = x (t - 1) := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hmid2 : x' (t - 1) = x (t - 2) := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hhi : x' t = x t := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hbd : ∀ i, i ≤ t →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t - 2 else t) ≤ t := fun i hi => by split_ifs <;> omega
  have hbd' : ∀ i, i < t →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t - 2 else t) < t := fun i hi => by split_ifs <;> omega
  have hbd1 : ∀ i, i ≤ t - 1 →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t - 2 else t) ≤ t - 1 := fun i hi => by split_ifs <;> omega
  have hXeq := wheelSystemX_eq_of_eq_le hlo
  have hAeq := wheelSystemA_eq_of_eq_le (G := G) (z := z) (A₀ := A₀) hlo
  have hX'2 := wheelSystemX_eq_union_next ht hlo hmid
  have hX'1 : wheelSystemX x' (t - 1) = wheelSystemX x (t - 1) := by
    ext v
    simp only [wheelSystemX, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨_, hbd1 k (by omega), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (t - 2) with h | h
      · exact ⟨k, by omega, (hlo k (by omega)).symm⟩
      · rcases Nat.eq_or_lt_of_le h with rfl | hGt
        · exact ⟨t - 1, le_rfl, hmid2.symm⟩
        · exact ⟨t - 2, by omega, by rw [hmid, show k = t - 1 by omega]⟩
  obtain ⟨hBA₀, hBconn, hBz, hBX⟩ := witness_union_singleton_props hframe hws ht hX'2 hzq hqx1 hqA3
  have hqA'2 : q ∈ wheelSystemA G z A₀ x' (t - 2) :=
    mem_wheelSystemA_of_witness hBA₀ hBconn hBz hBX (Or.inr rfl)
  have hx2A3 := exists_nbr_wheelSystemA hframe hws (show t - 2 ≤ t by omega)
    (show 1 ≤ t - 3 by omega) (by omega)
  have hws' := isWheelSystem_reindex_polished hframe hws ht hqxt hqA1 hx1A3 hx1X3
    (fun _ => rfl) hX'2 hX'1 hBX
  refine ⟨x', ⟨hws', hYne, hYanti, ⟨hzY, fun i hi => hxY _ (hbd i hi)⟩,
    fun i hi => hVC _ (hbd' i hi), by rw [hhi]; exact hnVC, by omega, ?_,
    ⟨q, hqA'2, by rw [hhi]; exact hqxt.symm⟩⟩, by omega, ?_,
    by rw [hAeq (t - 3) le_rfl, hhi]; exact hnoA3,
    by rw [hAeq (t - 3) le_rfl, hmid2]; exact hx2A3,
    ⟨q, hqA'2, by rw [hhi]; exact hqxt,
      by rw [hmid2]; exact hqX2 (x (t - 2)) (self_mem_wheelSystemX x (by omega)),
      by rw [hAeq (t - 3) le_rfl]; exact hqA3⟩⟩
  · rw [hX'2, hhi]
    rintro w (hw | hw)
    · exact hxtX3 w hw
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact hadjt
  · rw [hmid2, hXeq (t - 3) le_rfl]
    have h := hws.not_vertexComplete (t - 2) (by omega) (by omega)
    rwa [show t - 2 - 1 = t - 3 by omega] at h

/-! ### the reindexed diamond `x₀,…,x_{t−2},x_t` -/

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a wheel system with `t ≥ 4`, and let `Y'` be nonempty and anticonnected,
avoiding `z` and every term, with `x₀, …, x_{t−2}` but not `x_t` complete to `Y'`. Suppose `x_t` is
not `X_{t−2}`-complete but is `X_{t−3}`-complete, and has neighbours in `A_{t−2}` and `A_{t−3}`.
Then there is a `Y'`-diamond of height `t − 1`. -/
theorem exists_yDiamond_drop [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y' : Set V}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hYne : Y'.Nonempty) (hYanti : AnticonnectedSet G Y')
    (hzY : z ∉ Y') (hxY : ∀ i ≤ t, x i ∉ Y')
    (hVC : ∀ i, i ≤ t - 2 → VertexComplete G (x i) Y')
    (hnVC : ¬ VertexComplete G (x t) Y')
    (hxtX2 : ¬ VertexComplete G (x t) (wheelSystemX x (t - 2)))
    (hxtA2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) a)
    (hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3)))
    (hxtA3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a) :
    ∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y' := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, hout, ⟨hnb0, hnb1, hA₀nc⟩, hcond2, hcond3, hzadj⟩ := id hws
  obtain ⟨x', hx'⟩ : ∃ x' : ℕ → V, ∀ i, x' i = x (if i ≤ t - 2 then i else t) :=
    ⟨_, fun _ => rfl⟩
  have hlo : ∀ i, i ≤ t - 2 → x' i = x i := by
    intro i hi; rw [hx' i, ite_eq_left hi]
  have hhi : x' (t - 1) = x t := by
    rw [hx' (t - 1), ite_eq_right (by omega)]
  have hbd : ∀ i, i ≤ t - 1 → (if i ≤ t - 2 then i else t) ≤ t := by
    intro i hi; split_ifs <;> omega
  have hbd' : ∀ i, i < t - 1 → (if i ≤ t - 2 then i else t) ≤ t - 2 := by
    intro i hi; split_ifs <;> omega
  have hinj' : ∀ j ≤ t - 1, ∀ k ≤ t - 1, x' j = x' k → j = k := by
    intro j hj k hk h
    rw [hx' j, hx' k] at h
    have h2 := hinj _ (hbd j hj) _ (hbd k hk) h
    split_ifs at h2 <;> omega
  have hXeq := wheelSystemX_eq_of_eq_le hlo
  have hAeq := wheelSystemA_eq_of_eq_le (G := G) (z := z) (A₀ := A₀) hlo
  have hws' : IsWheelSystem G z A₀ x' (t - 1) := by
    refine ⟨by omega, hinj', ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro j hj; rw [hx' j]; exact hout _ (hbd j hj)
    · rw [hlo 0 (by omega)]; exact hnb0
    · rw [hlo 1 (by omega)]; exact hnb1
    · rw [hlo 0 (by omega), hlo 1 (by omega)]; exact hA₀nc
    · intro i hi2 hit
      rcases Nat.lt_or_ge i (t - 1) with hsmall | hbig
      · obtain ⟨B, hB0, hBc, hBn, hBzz, hBnc⟩ := hcond2 i hi2 (by omega)
        refine ⟨B, hB0, hBc, ?_, hBzz, ?_⟩
        · rw [hlo i (by omega)]; exact hBn
        · intro v hv; rw [hXeq (i - 1) (by omega)]; exact hBnc v hv
      · have hii : i = t - 1 := by omega
        refine ⟨wheelSystemA G z A₀ x (t - 2),
          subset_wheelSystemA_of_one_le hframe hws (by omega),
          connectedSet_wheelSystemA hframe.nonempty, ?_,
          fun v hv => wheelSystemA_no_nbr hv, ?_⟩
        · rw [hii, hhi]; exact hxtA2
        · intro v hv
          rw [show i - 1 = t - 2 from by omega, hXeq (t - 2) le_rfl]
          exact wheelSystemA_no_complete hv
    · intro i hi1 hit
      rcases Nat.lt_or_ge i (t - 1) with hsmall | hbig
      · rw [hlo i (by omega), hXeq (i - 1) (by omega)]
        exact hcond3 i hi1 (by omega)
      · have hii : i = t - 1 := by omega
        rw [hii, hhi, show t - 1 - 1 = t - 2 from by omega, hXeq (t - 2) le_rfl]
        exact hxtX2
    · intro j hj; rw [hx' j]; exact hzadj _ (hbd j hj)
  refine ⟨x', hws', hYne, hYanti, ⟨hzY, ?_⟩, ?_, ?_, by omega, ?_, ?_⟩
  · intro i hi; rw [hx' i]; exact hxY _ (hbd i hi)
  · intro i hi; rw [hx' i]; exact hVC _ (hbd' i hi)
  · rw [hhi]; exact hnVC
  · rw [hhi, show t - 1 - 2 = t - 3 from by omega, hXeq (t - 3) (by omega)]
    exact hxtX3
  · rw [hhi, show t - 1 - 2 = t - 3 from by omega, hAeq (t - 3) (by omega)]
    exact hxtA3

/-! ### the reindexed polished diamond `x₀,…,x_{t−3},x_{t−1},x_t,x_{t+1}` -/

omit [DecidableEq V] [Fintype V] in
/-- Shifting `x_{t-1}, x_t, x_{t+1}` down by one index in `x` preserves the wheel-system
structure up to index `t`. -/
private theorem isWheelSystem_shift [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x x' : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x (t + 1))
    (ht : 4 ≤ t) (hnadj : ¬ G.Adj (x (t + 1)) (x t))
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hxtA3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a)
    (hxtX3 : ¬ VertexComplete G (x t) (wheelSystemX x (t - 3)))
    {q : V} (hqxt1 : G.Adj q (x (t + 1)))
    (hlo : ∀ i, i ≤ t - 3 → x' i = x i) (hm1 : x' (t - 2) = x (t - 1))
    (hm2 : x' (t - 1) = x t) (hhi : x' t = x (t + 1))
    (hbd : ∀ i, i ≤ t →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t else t + 1) ≤ t + 1)
    (hx'def : ∀ i, x' i = x (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t else t + 1))
    (hX'2 : wheelSystemX x' (t - 2) = wheelSystemX x (t - 3) ∪ {x (t - 1)})
    (hX'1 : wheelSystemX x' (t - 1) = wheelSystemX x (t - 3) ∪ {x (t - 1), x t})
    (hBA₀ : A₀ ⊆ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V))
    (hBconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V)))
    (hBz : ∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V), ¬ G.Adj z v)
    (hBX2 : ∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V),
      ¬ VertexComplete G v (wheelSystemX x' (t - 2)))
    (hBX1 : ∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V),
      ¬ VertexComplete G v (wheelSystemX x' (t - 1))) :
    IsWheelSystem G z A₀ x' t := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, hout, ⟨hnb0, hnb1, hA₀nc⟩, hcond2, hcond3, hzadj⟩ := id hws
  have hinj' : ∀ j ≤ t, ∀ k ≤ t, x' j = x' k → j = k := by
    intro j hj k hk h
    rw [hx'def j, hx'def k] at h
    have h2 := hinj _ (hbd j hj) _ (hbd k hk) h
    split_ifs at h2 <;> omega
  have hXeq := wheelSystemX_eq_of_eq_le hlo
  have hA₀sub := subset_wheelSystemA_of_one_le hframe hws (show 1 ≤ t - 3 by omega)
  have hAconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  refine ⟨by omega, hinj', fun j hj => by rw [hx'def j]; exact hout _ (hbd j hj),
    ⟨by rw [hlo 0 (by omega)]; exact hnb0, by rw [hlo 1 (by omega)]; exact hnb1,
      by rw [hlo 0 (by omega), hlo 1 (by omega)]; exact hA₀nc⟩, ?_, ?_,
    fun j hj => by rw [hx'def j]; exact hzadj _ (hbd j hj)⟩
  · intro i hi2 hit
    rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
    · obtain ⟨B, hB0, hBc, hBn, hBzz, hBnc⟩ := hcond2 i hi2 (by omega)
      exact ⟨B, hB0, hBc, by rw [hlo i (by omega)]; exact hBn, hBzz,
        fun v hv => by rw [hXeq (i - 1) (by omega)]; exact hBnc v hv⟩
    · rcases Nat.eq_or_lt_of_le hbig with rfl | hGt
      · exact ⟨wheelSystemA G z A₀ x (t - 3), hA₀sub, hAconn, by rw [hm1]; exact hx1A3,
          fun v hv => wheelSystemA_no_nbr hv, fun v hv => by
            rw [show t - 2 - 1 = t - 3 by omega, hXeq (t - 3) le_rfl]
            exact wheelSystemA_no_complete hv⟩
      · rcases Nat.lt_or_ge i t with hlt | hge
        · exact ⟨wheelSystemA G z A₀ x (t - 3), hA₀sub, hAconn,
            by rw [show i = t - 1 by omega, hm2]; exact hxtA3,
            fun v hv => wheelSystemA_no_nbr hv,
            fun v hv => by rw [show i - 1 = t - 2 by omega]; exact hBX2 v (Or.inl hv)⟩
        · exact ⟨wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V), hBA₀, hBconn,
            ⟨q, Or.inr rfl, by rw [show i = t by omega, hhi]; exact hqxt1.symm⟩, hBz,
            fun v hv => by rw [show i - 1 = t - 1 by omega]; exact hBX1 v hv⟩
  · intro i hi1 hit
    rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
    · rw [hlo i (by omega), hXeq (i - 1) (by omega)]; exact hcond3 i hi1 (by omega)
    · rcases Nat.eq_or_lt_of_le hbig with rfl | hGt
      · rw [hm1, show t - 2 - 1 = t - 3 by omega, hXeq (t - 3) le_rfl]; exact hx1X3
      · rcases Nat.lt_or_ge i t with hlt | hge
        · rw [show i = t - 1 by omega, hm2, show t - 1 - 1 = t - 2 by omega]
          exact fun hcon => hxtX3 (fun w hw => hcon w (by rw [hX'2]; exact Or.inl hw))
        · rw [show i = t by omega, hhi]
          exact fun hcon => hnadj (hcon (x t) (by rw [hX'1]; exact Or.inr (Or.inr rfl)))

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_{t+1}` be a wheel system with `t ≥ 4`, where `Y` is nonempty and anticonnected,
avoids `z` and every term, and `x₀, …, x_t` are `Y`-complete while `x_{t+1}` is not. Suppose
`x_{t+1}` is `X_{t−1}`-complete, not adjacent to `x_t`, and has no neighbour in `A_{t−3}`, while
`x_{t−1}` and `x_t` have neighbours in `A_{t−3}` and are not `X_{t−3}`-complete. Let `q` be a
nonneighbour of `z` adjacent to `x_{t+1}` and `x_t`, not adjacent to `x_{t−1}`, and with a neighbour
in `A_{t−3}`. Then there is a polished `Y`-diamond of height `t`. -/
theorem exists_polishedYDiamond_shift [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 4 ≤ t)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hzY : z ∉ Y) (hxY : ∀ i ≤ t + 1, x i ∉ Y)
    (hVC : ∀ i < t + 1, VertexComplete G (x i) Y)
    (hnVC : ¬ VertexComplete G (x (t + 1)) Y)
    (hxt1X1 : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hnadj : ¬ G.Adj (x (t + 1)) (x t))
    (hxt1noA3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t + 1)) a)
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hxtA3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a)
    (hxtX3 : ¬ VertexComplete G (x t) (wheelSystemX x (t - 3)))
    {q : V} (hzq : ¬ G.Adj z q) (hqxt1 : G.Adj q (x (t + 1))) (hqxt : G.Adj q (x t))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA3 : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b) :
    ∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y := by
  classical
  have := Fintype.ofFinite V
  let x' : ℕ → V := fun i => x (if i ≤ t - 3 then i else if i = t - 2 then t - 1
    else if i = t - 1 then t else t + 1)
  have hlo : ∀ i, i ≤ t - 3 → x' i = x i := fun i hi => by dsimp only [x']; rw [ite_eq_left hi]
  have hm1 : x' (t - 2) = x (t - 1) := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hm2 : x' (t - 1) = x t := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hhi : x' t = x (t + 1) := by
    dsimp only [x']; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hbd : ∀ i, i ≤ t →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t else t + 1) ≤ t + 1 := fun i hi => by split_ifs <;> omega
  have hbd' : ∀ i, i < t →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1
        else if i = t - 1 then t else t + 1) < t + 1 := fun i hi => by split_ifs <;> omega
  have hXeq := wheelSystemX_eq_of_eq_le hlo
  have hAeq := wheelSystemA_eq_of_eq_le (G := G) (z := z) (A₀ := A₀) hlo
  have hX'2 := wheelSystemX_eq_union_next ht hlo hm1
  have hX'1 : wheelSystemX x' (t - 1) = wheelSystemX x (t - 3) ∪ {x (t - 1), x t} := by
    ext v
    simp only [wheelSystemX, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (t - 2) with h | h
      · exact Or.inl ⟨k, by omega, hlo k (by omega)⟩
      · rcases Nat.eq_or_lt_of_le h with rfl | hGt
        · exact Or.inr (Or.inl hm1)
        · exact Or.inr (Or.inr (by rw [show k = t - 1 from by omega, hm2]))
    · rintro (⟨k, hk, rfl⟩ | rfl | rfl)
      · exact ⟨k, by omega, (hlo k hk).symm⟩
      · exact ⟨t - 2, by omega, hm1.symm⟩
      · exact ⟨t - 1, le_rfl, hm2.symm⟩
  obtain ⟨hBA₀, hBconn, hBz, hBX2⟩ := witness_union_singleton_props hframe
    (wheelSystem_truncate hws (by omega) (by omega)) ht hX'2 hzq hqx1 hqA3
  have hBX1 : ∀ v ∈ wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V),
      ¬ VertexComplete G v (wheelSystemX x' (t - 1)) := by
    rintro v (hv | hv) hcon
    · exact wheelSystemA_no_complete hv (fun w hw => hcon w (by rw [hX'1]; exact Or.inl hw))
    · rw [Set.mem_singleton_iff] at hv; subst hv
      exact hqx1 (hcon (x (t - 1)) (by rw [hX'1]; exact Or.inr (Or.inl rfl)))
  have hqA'2 : q ∈ wheelSystemA G z A₀ x' (t - 2) :=
    mem_wheelSystemA_of_witness hBA₀ hBconn hBz hBX2 (Or.inr rfl)
  have hws' : IsWheelSystem G z A₀ x' t :=
    isWheelSystem_shift hframe hws ht hnadj hx1A3 hx1X3 hxtA3 hxtX3 hqxt1 hlo hm1 hm2 hhi hbd
      (fun _ => rfl) hX'2 hX'1 hBA₀ hBconn hBz hBX2 hBX1
  refine ⟨x', ⟨hws', hYne, hYanti, ⟨hzY, fun i hi => hxY _ (hbd i hi)⟩,
    fun i hi => hVC _ (hbd' i hi), by rw [hhi]; exact hnVC, by omega, ?_,
    ⟨q, hqA'2, by rw [hhi]; exact hqxt1.symm⟩⟩, by omega,
    by rw [hm2, hXeq (t - 3) le_rfl]; exact hxtX3,
    by rw [hAeq (t - 3) le_rfl, hhi]; exact hxt1noA3,
    by rw [hAeq (t - 3) le_rfl, hm2]; exact hxtA3,
    ⟨q, hqA'2, by rw [hhi]; exact hqxt1, by rw [hm2]; exact hqxt,
      by rw [hAeq (t - 3) le_rfl]; exact hqA3⟩⟩
  rw [hX'2, hhi]
  rintro w (hw | hw)
  · exact hxt1X1 w (wheelSystemX_mono x (by omega) hw)
  · rw [Set.mem_singleton_iff] at hw; subst hw
    exact hxt1X1 (x (t - 1)) (self_mem_wheelSystemX x le_rfl)

/-! ### Attaching chain into `A₃` -/

omit [Fintype V] [DecidableEq V] in
/-- Given a connected set `A2` containing `A3`, a vertex `q ∉ A2` with a neighbour in `A2`, and a
vertex `a ∈ A3`, there is a path in `A2` starting at a neighbour of `q` and ending in `A3` whose
remaining vertices are not adjacent to `q`. -/
theorem exists_attach_chain {G : SimpleGraph V} {A2 A3 : Set V} {q : V}
    (hA2conn : ConnectedSet G A2) (hqA2 : q ∉ A2)
    (hA3sub : A3 ⊆ A2) {a : V} (ha : a ∈ A3)
    (hqb : ∃ b ∈ A2, G.Adj q b) :
    ∃ (v : V) (L : List V) (w : V), (v :: L).getLast? = some w ∧
      (∀ y ∈ v :: L, y ∈ A2) ∧ List.IsChain G.Adj (v :: L) ∧
      G.Adj q v ∧ w ∈ A3 ∧ (∀ y ∈ L, ¬ G.Adj q y) := by
  have hconn : ConnectedSet G (A2 ∪ ({q} : Set V)) :=
    connectedSet_union_singleton hA2conn hqb
  obtain ⟨P, hP, hPmem⟩ := exists_isPathFrom_of_connected hconn
    (show q ∈ A2 ∪ ({q} : Set V) from Or.inr rfl)
    (show a ∈ A2 ∪ ({q} : Set V) from Or.inl (hA3sub ha))
  have hnodup : P.Nodup := path_nodup hP.1
  have hpos : 0 < P.length := path_length_pos hP.1
  obtain ⟨L, hPeq⟩ : ∃ L, P = q :: L := by
    cases P with
    | nil => simp at hpos
    | cons b c =>
      have hb : b = q := by simpa using hP.2.1
      exact ⟨c, by rw [hb]⟩
  subst hPeq
  have hnd := List.nodup_cons.mp hnodup
  have hLne : L ≠ [] := by
    intro hnil
    subst hnil
    have hqa : q = a := by simpa using hP.2.2
    exact hqA2 (hA3sub (hqa ▸ ha))
  obtain ⟨v, L', rfl⟩ : ∃ v L', L = v :: L' := by
    cases L with
    | nil => exact absurd rfl hLne
    | cons b c => exact ⟨b, c, rfl⟩
  have hne2 : (v :: L') ≠ [] := by simp
  have hlastP : (q :: v :: L').getLast (by simp) = (v :: L').getLast hne2 :=
    List.getLast_cons hne2
  have hlast : (q :: v :: L').getLast? = some a := hP.2.2
  rw [List.getLast?_eq_some_getLast (by simp), hlastP] at hlast
  have hwa : (v :: L').getLast hne2 = a := by simpa using hlast
  refine ⟨v, L', (v :: L').getLast hne2, List.getLast?_eq_some_getLast hne2, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro y hy
    have hyP : y ∈ q :: v :: L' := List.mem_cons_of_mem _ hy
    have hyq : y ≠ q := by
      intro h; subst h; exact hnd.1 hy
    rcases hPmem y hyP with h | h
    · exact h
    · exact absurd h hyq
  · exact (isChain_of_isPathList hP.1).of_cons
  · have h := path_adj_succ hP.1 (i := 0) (by simp)
    simpa using h
  · rw [hwa]; exact ha
  · intro y hy
    have hyP : y ∈ q :: v :: L' := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
    obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hyP
    have hj0 : j ≠ 0 := by
      intro h
      subst h
      simp only [List.getElem_cons_zero] at hjy
      exact hnd.1 (hjy ▸ List.mem_cons_of_mem _ hy)
    have hj1 : j ≠ 1 := by
      intro h
      subst h
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hjy
      exact (List.nodup_cons.mp hnd.2).1 (hjy ▸ hy)
    intro hadj
    have h0 : (0 : ℕ) < (q :: v :: L').length := by simp
    have hq0 : (q :: v :: L')[0]'h0 = q := rfl
    have hcon := (path_adj_iff hP.1 h0 hj).mp (by rw [hq0, hjy]; exact hadj)
    omega

/-! ### Middle vertex between `q` and `x_{t−1}` -/

omit [DecidableEq V] [Fintype V] in
/-- A path from `q` to `x (t - 1)` through `S ⊆ A_{t-2}` closes into a hole with `x (t + 1)` and
therefore has even length. -/
private theorem exists_even_path_q_to_prev [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 4 ≤ t)
    (hxt1X1 : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hxt1noA2 : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x (t + 1)) a)
    {q : V} (hqxt1 : G.Adj q (x (t + 1))) (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)))
    {S : Set V} (hScon : ConnectedSet G S) (hSsub : S ⊆ wheelSystemA G z A₀ x (t - 2))
    (hqS : ∃ b ∈ S, G.Adj q b) (hx1S : ∃ a ∈ S, G.Adj (x (t - 1)) a) :
    ∃ R : List V, IsPathFrom G R q (x (t - 1)) ∧
      (∀ y ∈ R, y = q ∨ y = x (t - 1) ∨ y ∈ S) ∧
      (∀ y ∈ interior R, y ∈ S) ∧ Even (pathLength R) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, -, -, -, -, -⟩ := id hws
  obtain ⟨R, hR, hRmem⟩ := exists_path_mem_of_interior_in hScon hqS hx1S
  have hRint : ∀ y ∈ interior R, y ∈ S := by
    intro y hy
    obtain ⟨hyR, hy1, hy2⟩ := (mem_interior_iff_of_pathFrom hR).mp hy
    rcases hRmem y hyR with h | h | h
    · exact absurd h hy1
    · exact absurd h hy2
    · exact h
  have hRlen : 2 ≤ pathLength R :=
    two_le_pathLength_of_nonadj hR (fun h => hx1nc (h ▸ hqX2)) hqx1
  have hxt1notR : x (t + 1) ∉ R := by
    intro hm
    rcases hRmem _ hm with h | h | h
    · exact G.irrefl (h ▸ hqxt1)
    · have := hinj (t + 1) le_rfl (t - 1) (by omega) h; omega
    · exact x_notMem_wheelSystemA hws (show t + 1 ≤ t + 1 from le_rfl) (hSsub h)
  have hhole : IsHoleList G (x (t + 1) :: R) :=
    isHoleList_of_path_add_vertex hR hRlen hqxt1.symm
      (hxt1X1 (x (t - 1)) (self_mem_wheelSystemX x le_rfl)) hxt1notR
      (fun y hy => hxt1noA2 y (hSsub (hRint y hy)))
  have hReven : Even (pathLength R) := by
    have hev := hBerge.even_of_isHoleList hhole
    rw [holeLength_cons _ (path_ne_nil hR.1)] at hev
    obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
  exact ⟨R, hR, hRmem, hRint, hReven⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇` and `x₀, …, x_{t+1}` a wheel system with `t ≥ 4`, where `x_{t+1}` is
`X_{t−1}`-complete and has no neighbour in `A_{t−2}`. Let `q` be a nonneighbour of `z` adjacent to
`x_{t+1}`, `X_{t−2}`-complete and not adjacent to `x_{t−1}`. Let `S ⊆ A_{t−2}` be connected and
contain neighbours of `q` and of `x_{t−1}`. Then some vertex of `S` is adjacent to both `q` and
`x_{t−1}`. -/
theorem exists_middle_vertex [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 4 ≤ t)
    (hxt1X1 : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hxt1noA2 : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x (t + 1)) a)
    {q : V} (hzq : ¬ G.Adj z q) (hqxt1 : G.Adj q (x (t + 1)))
    (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    {S : Set V} (hScon : ConnectedSet G S)
    (hSsub : S ⊆ wheelSystemA G z A₀ x (t - 2))
    (hqS : ∃ b ∈ S, G.Adj q b) (hx1S : ∃ a ∈ S, G.Adj (x (t - 1)) a) :
    ∃ r ∈ S, G.Adj q r ∧ G.Adj r (x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, hout, -, _, hcond3, hzadj⟩ := id hws
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)) := by
    have h := hcond3 (t - 1) (by omega) (by omega)
    rwa [show t - 1 - 1 = t - 2 from by omega] at h
  have hqne_z : q ≠ z := fun h => hqx1 (by rw [h]; exact hzadj (t - 1) (by omega))
  obtain ⟨R, hR, hRmem, hRint, hReven⟩ := exists_even_path_q_to_prev hBerge hws ht hxt1X1 hxt1noA2
    hqxt1 hqX2 hqx1 hx1nc hScon hSsub hqS hx1S
  have hznotR : z ∉ R := by
    intro hm
    rcases hRmem _ hm with h | h | h
    · exact hqne_z h.symm
    · exact (hout (t - 1) (by omega)).2 h.symm
    · exact z_notMem_wheelSystemA_of_le hws (show t - 2 ≤ t + 1 by omega) (hSsub h)
  have hPz : IsPathFrom G (R ++ [z]) q z := by
    refine isPathFrom_concat hR (hzadj (t - 1) (by omega)) hznotR ?_
    intro y hy hyne
    rcases hRmem y hy with h | h | h
    · rw [h]; exact hzq
    · exact absurd h hyne
    · exact wheelSystemA_no_nbr (hSsub h)
  have hPzlen : pathLength (R ++ [z]) = pathLength R + 1 := by
    have hpos : 0 < R.length := path_length_pos hR.1
    simp only [pathLength, List.length_append, List.length_singleton]; omega
  have hXsub : wheelSystemX x (t - 2) ⊆ {v : V | v ∈ R ++ [z]}ᶜ := by
    rintro y ⟨j, hj, rfl⟩ hmem
    rcases List.mem_append.mp hmem with h | h
    · rcases hRmem _ h with e | e | e
      · exact G.irrefl (e ▸ hqX2 (x j) ⟨j, hj, rfl⟩)
      · have := hinj j (by omega) (t - 1) (by omega) e; omega
      · exact x_notMem_wheelSystemA hws (show j ≤ t + 1 by omega) (hSsub e)
    · rw [List.mem_singleton] at h; exact (hout j (by omega)).2 h
  have hclass : ∀ y ∈ R ++ [z], VertexComplete G y (wheelSystemX x (t - 2)) →
      y = q ∨ y = z := by
    intro y hy hyc
    rcases List.mem_append.mp hy with h | h
    · rcases hRmem y h with e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hyc) hx1nc
      · exact absurd hyc (wheelSystemA_no_complete (hSsub e))
    · rw [List.mem_singleton] at h; exact Or.inr h
  rcases complete_edge_or_short_of_odd_path G hF5 (R ++ [z]) q z hPz
      (by rw [hPzlen]; exact Even.add_one hReven) (wheelSystemX x (t - 2)) hXsub
      (anticonnected_wheelSystemX hws (t - 2) (by omega)) hqX2
      (by rintro w ⟨j, hj, rfl⟩; exact hzadj j (by omega)) with halt1 | halt2
  · exfalso
    obtain ⟨u, hu, v, hv, hadj, huc, hvc⟩ := halt1
    rcases hclass u hu huc with rfl | rfl <;> rcases hclass v hv hvc with hv' | hv'
    · exact G.irrefl (hv' ▸ hadj)
    · exact hzq (hv' ▸ hadj).symm
    · exact hzq (hv' ▸ hadj)
    · exact G.irrefl (hv' ▸ hadj)
  obtain ⟨hlen3, -, -, -, -⟩ := halt2
  have hRlen3 : R.length = 3 := by
    rw [hPzlen] at hlen3
    have := pathLength.eq_1 R; have hpos : 0 < R.length := path_length_pos hR.1; omega
  obtain ⟨a0, r, a2, hReq0⟩ := length_eq_three hRlen3
  have ha0 : a0 = q := by rw [hReq0] at hR; simpa using hR.2.1
  have ha2 : a2 = x (t - 1) := by rw [hReq0] at hR; simpa using hR.2.2
  have hReq : R = [q, r, x (t - 1)] := by rw [hReq0, ha0, ha2]
  have hR' : IsPathFrom G [q, r, x (t - 1)] q (x (t - 1)) := by rw [← hReq]; exact hR
  have hqr : G.Adj q r := by simpa using path_adj_succ hR'.1 (i := 0) (by simp)
  have hrx1 : G.Adj r (x (t - 1)) := by simpa using path_adj_succ hR'.1 (i := 1) (by simp)
  exact ⟨r, hRint r (by rw [hReq]; simp [interior]), hqr, hrx1⟩

/-! ### Parity of an antipath to a middle vertex -/

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and `x₀, …, x_{t+1}` a wheel system with `t ≥ 4`. Let `q` be a nonneighbour of
`z` that is `X_{t−2}`-complete and not adjacent to `x_{t−1}`, and let `r ∈ A_{t−2}` be adjacent to
`q` and `x_{t−1}`. Then every antipath `Q` from `x_{t−1}` to `r` with interior in `X_{t−2}` is odd,
and its vertices are `x_{t−1}`, `r` or members of `X_{t−2}`. -/
theorem odd_antipath_to_middle_vertex [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 4 ≤ t)
    {q : V} (hzq : ¬ G.Adj z q)
    (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    {r : V} (hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2))
    (hqr : G.Adj q r)
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) r)
    (hQint : ∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2)) :
    Odd (pathLength Q) ∧
      (∀ y ∈ Q, y = x (t - 1) ∨ y = r ∨ y ∈ wheelSystemX x (t - 2)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, _, hout, -, _, hcond3, hzadj⟩ := id hws
  have hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)) := by
    have h := hcond3 (t - 1) (by omega) (by omega)
    rwa [show t - 1 - 1 = t - 2 from by omega] at h
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h =>
    wheelSystemA_no_complete h hqX2
  have hqne_z : q ≠ z := fun h => hqx1 (by rw [h]; exact hzadj (t - 1) (by omega))
  have hqnex1 : q ≠ x (t - 1) := fun h => hx1nc (h ▸ hqX2)
  have hx1notA2 : x (t - 1) ∉ wheelSystemA G z A₀ x (t - 2) :=
    x_notMem_wheelSystemA hws (show t - 1 ≤ t + 1 by omega)
  have hzX2 : VertexComplete G z (wheelSystemX x (t - 2)) := by
    rintro w ⟨j, hj, rfl⟩; exact hzadj j (by omega)
  have hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = r ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = r
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint y ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hy, h1, h2⟩)))
  refine ⟨?_, hQmem⟩
  have hqnotQ : q ∉ Q := by
    intro hy
    rcases hQmem q hy with h | h | h
    · exact hqnex1 h
    · exact hqnotA2 (by rw [h]; exact hrA2)
    · exact G.irrefl (hqX2 q h)
  have hznotr : z ≠ r := fun h =>
    z_notMem_wheelSystemA_of_le hws (show t - 2 ≤ t + 1 by omega) (h.symm ▸ hrA2)
  have hznotQ : z ∉ Q := by
    intro hy
    rcases hQmem z hy with h | h | h
    · exact (hout (t - 1) (by omega)).2 h.symm
    · exact hznotr h
    · exact G.irrefl (hzX2 z h)
  have hQlen1 : 1 ≤ pathLength Q :=
    one_le_pathLength_of_ne (G := Gᶜ) hQ (fun h => hx1notA2 (by rw [h]; exact hrA2))
  have hantihole : IsAntiholeList G (z :: q :: Q) := by
    refine isHoleList_of_path_add_two_vertices (G := Gᶜ) hQ hQlen1 ?_ ?_ ?_
      hqnotQ hznotQ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnex1, hqx1⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hznotr, wheelSystemA_no_nbr hrA2⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hqne_z, fun h => hzq h.symm⟩
    · intro h; exact not_adj_of_adj_compl h hqr
    · intro h; exact not_adj_of_adj_compl h (hzadj (t - 1) (by omega))
    · intro y hy h; exact not_adj_of_adj_compl h (hqX2 y (hQint y hy))
    · intro y hy h; exact not_adj_of_adj_compl h (hzX2 y (hQint y hy))
  have hev := hBerge.even_of_isHoleList_compl hantihole
  rw [holeLength_cons_cons q z (path_ne_nil hQ.1)] at hev
  obtain ⟨k, hk⟩ := hev
  exact ⟨k - 2, by omega⟩

/-! ### Singleton square from a middle vertex -/

omit [DecidableEq V] [Fintype V] in
/-- Avoiding a 5-hole through `z, x_{t-1}, r, q, x_{t-2}` forces `x_{t-2}` and `x_{t-1}` to be
adjacent. -/
private theorem adj_prev_of_middle_vertex [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 4 ≤ t)
    {q r : V} (hzq : ¬ G.Adj z q) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1))) (hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2))
    (hqr : G.Adj q r) (hrx1 : G.Adj r (x (t - 1))) (hrx2 : ¬ G.Adj r (x (t - 2))) :
    G.Adj (x (t - 2)) (x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, hinj, hout, -, _, hcond3, hzadj⟩ := id hws
  have hqne_z : q ≠ z := fun h => hqx1 (by rw [h]; exact hzadj (t - 1) (by omega))
  have hqnex1 : q ≠ x (t - 1) := by
    intro h
    have hnc := hcond3 (t - 1) (by omega) (by omega)
    rw [show t - 1 - 1 = t - 2 from by omega] at hnc
    exact hnc (h ▸ hqX2)
  have hznotr : z ≠ r := fun h =>
    z_notMem_wheelSystemA_of_le hws (show t - 2 ≤ t + 1 by omega) (h.symm ▸ hrA2)
  by_contra hnadj
  have hpath : IsPathFrom G [x (t - 1), r, q] (x (t - 1)) q :=
    isPathFrom_triple hrx1.symm hqr.symm (fun h => hqx1 h.symm) (fun h => hqnex1 h.symm)
  have hznotp : z ∉ [x (t - 1), r, q] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not
    exact ⟨fun h => (hout (t - 1) (by omega)).2 h.symm, hznotr, hqne_z.symm⟩
  have hx2notp : x (t - 2) ∉ [x (t - 1), r, q] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hinj (t - 2) (by omega) (t - 1) (by omega) h; omega
    · exact x_notMem_wheelSystemA hws (show t - 2 ≤ t + 1 by omega) (by rw [h]; exact hrA2)
    · exact x_notMem_wheelSystemA hws (show t - 2 ≤ t + 1 by omega)
        (show x (t - 2) ∈ wheelSystemA G z A₀ x (t - 1) by rw [h]; exact hqA1)
  have hhole5 : IsHoleList G (x (t - 2) :: z :: [x (t - 1), r, q]) := by
    refine isHoleList_of_path_add_two_vertices hpath (by norm_num [pathLength])
      (hzadj (t - 1) (by omega)) (hqX2 (x (t - 2)) (self_mem_wheelSystemX x le_rfl)).symm
      (hzadj (t - 2) (by omega)) hznotp hx2notp hzq hnadj ?_ ?_
    · intro y hy
      have hyr : y = r := by simpa [interior] using hy
      rw [hyr]; exact wheelSystemA_no_nbr hrA2
    · intro y hy
      have hyr : y = r := by simpa [interior] using hy
      rw [hyr]; exact fun h => hrx2 h.symm
  have hev := hBerge.even_of_isHoleList hhole5
  rw [holeLength_cons_cons z (x (t - 2)) (by simp)] at hev
  rw [show pathLength [x (t - 1), r, q] = 2 from rfl] at hev
  obtain ⟨k, hk⟩ := hev; omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇` and `x₀, …, x_{t+1}` a wheel system with `t ≥ 4`. Let `q ∈ A_{t−1}` be a
nonneighbour of `z` that is `X_{t−2}`-complete and not adjacent to `x_{t−1}`, and suppose `x_{t−1}`
has no neighbour in `A_{t−3}`. If `r ∈ A_{t−2}` is adjacent to `q` and `x_{t−1}`, then `x₀, …,
x_{t−1}` is a `{q}`-square of height `t − 1`. -/
theorem isYSquare_singleton_of_middle_vertex [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x (t + 1)) (ht : 4 ≤ t)
    {q : V} (hzq : ¬ G.Adj z q) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hno3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a)
    {r : V} (hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2))
    (hqr : G.Adj q r) (hrx1 : G.Adj r (x (t - 1))) :
    IsYSquare G z A₀ x (t - 1) ({q} : Set V) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hws_t : IsWheelSystem G z A₀ x t := wheelSystem_truncate hws (by omega) (by omega)
  have hqne_z : q ≠ z := fun h => hqx1 (by rw [h]; exact hws.adj (t - 1) (by omega))
  have hrnotA3 : r ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hno3 r h hrx1.symm
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_to_wheelSystemA hws_t ht hrA2
  obtain ⟨hQodd, hQmem⟩ :=
    odd_antipath_to_middle_vertex hBerge hws ht hzq hqX2 hqx1 hrA2 hqr hQ hQint
  have hQnotA3 : ∀ w ∈ Q, w ∉ wheelSystemA G z A₀ x (t - 3) := by
    intro w hw
    rcases hQmem w hw with rfl | rfl | ⟨j, hj, rfl⟩
    · exact x_notMem_wheelSystemA hws (show t - 1 ≤ t + 1 by omega)
    · exact hrnotA3
    · exact x_notMem_wheelSystemA hws (show j ≤ t + 1 by omega)
  have hrA3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj r a := by
    rcases exists_adj_end_of_odd_antipath hBerge (connectedSet_wheelSystemA hframe.nonempty)
        (z_notMem_wheelSystemA_of_le hws (by omega)) (fun a ha => wheelSystemA_no_nbr ha)
        hQ hQodd hrx1.symm hQnotA3
        (fun w hw => by
          obtain ⟨j, hj, rfl⟩ := hQint w hw
          exact exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega))
        (fun w hw => by obtain ⟨j, hj, rfl⟩ := hQint w hw; exact hws.adj j (by omega)) with
      ⟨a, ha, hadj⟩ | hc
    · exact absurd hadj (hno3 a ha)
    · exact hc
  have hrX3 : VertexComplete G r (wheelSystemX x (t - 3)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega)
      (wheelSystemA_no_nbr hrA2) hrnotA3 hrA3
  have hrx2 : ¬ G.Adj r (x (t - 2)) := by
    intro hadj
    refine wheelSystemA_no_complete hrA2 ?_
    rintro w ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j (t - 2) with h | h
    · exact hrX3 (x j) ⟨j, by omega, rfl⟩
    · rw [show j = t - 2 from by omega]; exact hadj
  have hx2x1 : G.Adj (x (t - 2)) (x (t - 1)) :=
    adj_prev_of_middle_vertex hBerge hws ht hzq hqA1 hqX2 hqx1 hrA2 hqr hrx1 hrx2
  refine ⟨wheelSystem_truncate hws (by omega) (by omega),
    ⟨q, rfl⟩, connectedSet_singleton Gᶜ q, ⟨?_, ?_⟩, ?_, ?_,
    by omega, ?_, ?_, ?_⟩
  · intro h; rw [Set.mem_singleton_iff] at h; exact hqne_z h.symm
  · intro i hi h
    rw [Set.mem_singleton_iff] at h
    exact x_notMem_wheelSystemA hws (show i ≤ t + 1 by omega)
      (show x i ∈ wheelSystemA G z A₀ x (t - 1) by rw [h]; exact hqA1)
  · intro i hi y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact (hqX2 (x i) ⟨i, by omega, rfl⟩).symm
  · intro hcc; exact hqx1 (hcc q rfl).symm
  · rw [show t - 1 - 1 = t - 2 from by omega]; exact hx2x1.symm
  · rw [show t - 1 - 2 = t - 3 from by omega]; exact hno3
  · rw [show t - 1 - 1 = t - 2 from by omega, show t - 1 - 2 = t - 3 from by omega]
    exact ⟨r, hrA2, hrx1, hrA3⟩

end PaperLib.PerfectGraph
end
