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
# Descent for squares

This file shows that a `Y`-square of height `t ≥ 4` can be replaced by a diamond or square of height
`t − 1`, or by a polished diamond of height `t`. The new hub `Y'` either equals `Y` or is a set to
which `z` is not complete.

## Main results

* `exists_smaller_of_ySquare`: the smaller system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.4)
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
private theorem not_adj_of_adj_compl {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) :
    ¬ G.Adj u v := by
  rw [SimpleGraph.compl_adj] at h; exact h.2

omit [Fintype V] [DecidableEq V] in
private theorem isPathFrom_triple {G : SimpleGraph V} {a b c : V}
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

/-! ### Shared reindexing helpers -/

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
  intro j hj; unfold wheelSystemA; rw [wheelSystemX_eq_of_eq_le hlo j hj]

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
    · exact Or.inr (by rw [show k = t - 2 by omega, hmid])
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
  have hA₀sub := subset_wheelSystemA_of_one_le hframe hws (show 1 ≤ t - 3 by omega)
  have hAconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  refine ⟨hA₀sub.trans Set.subset_union_left, connectedSet_union_singleton hAconn hqA3, ?_, ?_⟩
  · rintro v (hv | hv)
    · exact wheelSystemA_no_nbr hv
    · rw [Set.mem_singleton_iff] at hv; subst hv; exact hzq
  · rintro v (hv | hv) hcon
    · exact wheelSystemA_no_complete hv (fun w hw => hcon w (by rw [hX'2]; exact Or.inl hw))
    · rw [Set.mem_singleton_iff] at hv; subst hv
      exact hqx1 (hcon (x (t - 1)) (by rw [hX'2]; exact Or.inr rfl))

/-! ### The reindexed square `x₀, …, x_{t−3}, x_{t−1}, x_t` -/

omit [DecidableEq V] [Fintype V] in
/-- Dropping `x_{t-2}` from a `Y`-square yields a `Y`-square of height `t - 1`. -/
private theorem square_reindex [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hsq : IsYSquare G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hzq : ¬ G.Adj z q) (hqxt : G.Adj q (x t))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA3 : ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q b)
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hxtX3 : ¬ VertexComplete G (x t) (wheelSystemX x (t - 3))) :
    ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, _, hadjt, hnoA2, -⟩ := id hsq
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
        · exact ⟨wheelSystemA G z A₀ x (t - 3) ∪ ({q} : Set V), hBA₀, hBconn,
            ⟨q, Or.inr rfl, by rw [show i = t - 1 by omega, hhi]; exact hqxt.symm⟩, hBz,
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
    by rw [e2, hAeq (t - 3) le_rfl, hhi]
       exact fun a ha => hnoA2 a (wheelSystemA_mono (by omega) ha),
    by rw [e1, e2, hAeq (t - 3) le_rfl, hhi]; exact ⟨q, hqA'2, hqxt, hqA3⟩⟩

/-! ### The reindexed polished diamond `x₀, …, x_{t−3}, x_{t−1}, x_{t−2}, x_t` -/

omit [DecidableEq V] [Fintype V] in
/-- Swapping `x_{t-2}` and `x_{t-1}` yields a wheel system of height `t`. -/
private theorem isWheelSystem_polished_reindex [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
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
/-- Swapping `x_{t-2}` and `x_{t-1}` in a `Y`-square yields a polished `Y`-diamond of height `t`
when `x_t` is `X_{t-3}`-complete. -/
private theorem polished_reindex [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hsq : IsYSquare G z A₀ x t Y) (ht : 4 ≤ t)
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
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, _, hadjt, hnoA2, -⟩ := id hsq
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
  have hws' := isWheelSystem_polished_reindex hframe hws ht hqxt hqA1 hx1A3 hx1X3
    (fun _ => rfl) hX'2 hX'1 hBX
  refine ⟨x', ⟨hws', hYne, hYanti, ⟨hzY, fun i hi => hxY _ (hbd i hi)⟩,
    fun i hi => hVC _ (hbd' i hi), by rw [hhi]; exact hnVC, by omega, ?_,
    ⟨q, hqA'2, by rw [hhi]; exact hqxt.symm⟩⟩, by omega, ?_,
    by rw [hAeq (t - 3) le_rfl, hhi]; exact fun a ha => hnoA2 a (wheelSystemA_mono (by omega) ha),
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

/-! ### Helper steps for the square descent -/

omit [DecidableEq V] [Fintype V] in
/-- A path between `q` and `x_{t-1}` with interior in `A_{t-2}` has length two, yielding a common
neighbour `r ∈ A_{t-2}`. -/
private theorem exists_middle_vertex_sq [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hadjt : G.Adj (x t) (x (t - 1)))
    (hnoA2 : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x t) a)
    {q : V} (hzq : ¬ G.Adj z q) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqxt : G.Adj q (x t)) (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA2 : ∃ b ∈ wheelSystemA G z A₀ x (t - 2), G.Adj q b) :
    ∃ r ∈ wheelSystemA G z A₀ x (t - 2), G.Adj q r ∧ G.Adj r (x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hnoA2 q h hqxt.symm
  have hqne_z : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA1)
  have hx1notA2 : x (t - 1) ∉ wheelSystemA G z A₀ x (t - 2) := x_notMem_wheelSystemA hws (by omega)
  have hx1A2 : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x (t - 1)) a :=
    exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  obtain ⟨R, hR, hRmem⟩ := exists_path_mem_of_interior_in
    (connectedSet_wheelSystemA hframe.nonempty) hqA2 hx1A2
  have hRint : ∀ y ∈ interior R, y ∈ wheelSystemA G z A₀ x (t - 2) := by
    intro y hy
    obtain ⟨hyR, hy1, hy2⟩ := (mem_interior_iff_of_pathFrom hR).mp hy
    rcases hRmem y hyR with h | h | h
    · exact absurd h hy1
    · exact absurd h hy2
    · exact h
  have hqnex1 : q ≠ x (t - 1) := fun h =>
    x_notMem_wheelSystemA hws (show t - 1 ≤ t by omega) (h ▸ hqA1)
  have hRlen : 2 ≤ pathLength R := two_le_pathLength_of_nonadj hR hqnex1 hqx1
  have hxtnotR : x t ∉ R := by
    intro hm
    rcases hRmem _ hm with h | h | h
    · exact x_notMem_wheelSystemA hws le_rfl (h ▸ hqA1)
    · have := hws.inj t le_rfl (t - 1) (by omega) h; omega
    · exact x_notMem_wheelSystemA hws le_rfl h
  have hhole : IsHoleList G (x t :: R) :=
    isHoleList_of_path_add_vertex hR hRlen hqxt.symm hadjt hxtnotR
      (fun y hy => hnoA2 y (hRint y hy))
  have hReven : Even (pathLength R) := by
    have hev := hBerge.even_of_isHoleList hhole
    rw [holeLength_cons _ (path_ne_nil hR.1)] at hev
    obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
  have hznotR : z ∉ R := by
    intro hm
    rcases hRmem _ hm with h | h | h
    · exact hqne_z h.symm
    · exact (hws.notMem_and_ne (t - 1) (by omega)).2 h.symm
    · exact z_notMem_wheelSystemA_of_le hws (by omega) h
  have hPz : IsPathFrom G (R ++ [z]) q z := by
    refine isPathFrom_concat hR (hws.adj (t - 1) (by omega)) hznotR ?_
    intro y hy hyne
    rcases hRmem y hy with h | h | h
    · rw [h]; exact hzq
    · exact absurd h hyne
    · exact wheelSystemA_no_nbr h
  have hPzlen : pathLength (R ++ [z]) = pathLength R + 1 := by
    have hpos : 0 < R.length := path_length_pos hR.1
    simp only [pathLength, List.length_append, List.length_singleton]; omega
  have hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)) := by
    have h := hws.not_vertexComplete (t - 1) (by omega) (by omega)
    rwa [show t - 1 - 1 = t - 2 from by omega] at h
  have hXsub : wheelSystemX x (t - 2) ⊆ {v : V | v ∈ R ++ [z]}ᶜ := by
    rintro y ⟨j, hj, rfl⟩ hmem
    rcases List.mem_append.mp hmem with h | h
    · rcases hRmem _ h with e | e | e
      · exact G.irrefl (e ▸ hqX2 (x j) ⟨j, hj, rfl⟩)
      · have := hws.inj j (by omega) (t - 1) (by omega) e; omega
      · exact x_notMem_wheelSystemA hws (show j ≤ t by omega) e
    · rw [List.mem_singleton] at h; exact (hws.notMem_and_ne j (by omega)).2 h
  have hclass : ∀ y ∈ R ++ [z], VertexComplete G y (wheelSystemX x (t - 2)) → y = q ∨ y = z := by
    intro y hy hyc
    rcases List.mem_append.mp hy with h | h
    · rcases hRmem y h with e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hyc) hx1nc
      · exact absurd hyc (wheelSystemA_no_complete e)
    · rw [List.mem_singleton] at h; exact Or.inr h
  rcases complete_edge_or_short_of_odd_path G hF5 (R ++ [z]) q z hPz
      (by rw [hPzlen]; exact Even.add_one hReven) (wheelSystemX x (t - 2)) hXsub
      (anticonnected_wheelSystemX hws (t - 2) (by omega)) hqX2
      (by rintro w ⟨j, hj, rfl⟩; exact hws.adj j (by omega)) with halt1 | halt2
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

omit [DecidableEq V] [Fintype V] in
/-- Avoiding a 5-hole through `z, x_{t-1}, r, q, x_{t-2}` forces `x_{t-2}` and `x_{t-1}` to be
adjacent. -/
private theorem adj_prev_of_middle_vertex_sq [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {q r : V} (hzq : ¬ G.Adj z q) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1))) (hrA2 : r ∈ wheelSystemA G z A₀ x (t - 2))
    (hqr : G.Adj q r) (hrx1 : G.Adj r (x (t - 1))) (hrx2 : ¬ G.Adj r (x (t - 2))) :
    G.Adj (x (t - 2)) (x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  have hqne_z : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA1)
  have hqnex1 : q ≠ x (t - 1) := fun h =>
    x_notMem_wheelSystemA hws (show t - 1 ≤ t by omega) (h ▸ hqA1)
  have hznotr : z ≠ r := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h.symm ▸ hrA2)
  by_contra hnadj
  have hpath : IsPathFrom G [x (t - 1), r, q] (x (t - 1)) q :=
    isPathFrom_triple hrx1.symm hqr.symm (fun h => hqx1 h.symm) (fun h => hqnex1 h.symm)
  have hznotp : z ∉ [x (t - 1), r, q] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not
    exact ⟨fun h => (hws.notMem_and_ne (t - 1) (by omega)).2 h.symm, hznotr, hqne_z.symm⟩
  have hx2notp : x (t - 2) ∉ [x (t - 1), r, q] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push Not
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hws.inj (t - 2) (by omega) (t - 1) (by omega) h; omega
    · exact x_notMem_wheelSystemA hws (by omega) (h ▸ hrA2)
    · exact x_notMem_wheelSystemA hws (by omega) (h ▸ hqA1)
  have hhole5 : IsHoleList G (x (t - 2) :: z :: [x (t - 1), r, q]) := by
    refine isHoleList_of_path_add_two_vertices hpath (by norm_num [pathLength])
      (hws.adj (t - 1) (by omega)) (hqX2 (x (t - 2)) (self_mem_wheelSystemX x le_rfl)).symm
      (hws.adj (t - 2) (by omega)) hznotp hx2notp hzq hnadj ?_ ?_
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
/-- If `x_{t-1}` has no neighbour in `A_{t-3}`, then `x₀, …, x_{t-1}` is a `{q}`-square of height
`t - 1`. -/
private theorem isYSquare_singleton_of_no_adj_sub_three [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hadjt : G.Adj (x t) (x (t - 1)))
    (hnoA2 : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x t) a)
    {q : V} (hzq : ¬ G.Adj z q) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqxt : G.Adj q (x t)) (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA2 : ∃ b ∈ wheelSystemA G z A₀ x (t - 2), G.Adj q b)
    (hno3 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a) :
    IsYSquare G z A₀ x (t - 1) ({q} : Set V) := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hnoA2 q h hqxt.symm
  have hqne_z : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA1)
  have hqnex1 : q ≠ x (t - 1) := fun h =>
    x_notMem_wheelSystemA hws (show t - 1 ≤ t by omega) (h ▸ hqA1)
  have hzX2 : VertexComplete G z (wheelSystemX x (t - 2)) := by
    rintro w ⟨j, hj, rfl⟩; exact hws.adj j (by omega)
  obtain ⟨r, hrA2, hqr, hrx1⟩ :=
    exists_middle_vertex_sq hG hframe hws ht hadjt hnoA2 hzq hqA1 hqxt hqX2 hqx1 hqA2
  have hrnotA3 : r ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hno3 r h hrx1.symm
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_to_wheelSystemA hws ht hrA2
  have hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = r ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = r
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint y ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hy, h1, h2⟩)))
  have hqnotQ : q ∉ Q := by
    intro hy
    rcases hQmem q hy with h | h | h
    · exact hqnex1 h
    · exact hqnotA2 (h ▸ hrA2)
    · exact G.irrefl (hqX2 q h)
  have hznotr : z ≠ r := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h.symm ▸ hrA2)
  have hznotQ : z ∉ Q := by
    intro hy
    rcases hQmem z hy with h | h | h
    · exact (hws.notMem_and_ne (t - 1) (by omega)).2 h.symm
    · exact hznotr h
    · exact G.irrefl (hzX2 z h)
  have hQlen1 : 1 ≤ pathLength Q := one_le_pathLength_of_ne (G := Gᶜ) hQ
    (fun h => x_notMem_wheelSystemA hws (by omega) (h ▸ hrA2))
  have hantihole : IsAntiholeList G (z :: q :: Q) := by
    refine isHoleList_of_path_add_two_vertices (G := Gᶜ) hQ hQlen1 ?_ ?_ ?_
      hqnotQ hznotQ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnex1, hqx1⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hznotr, wheelSystemA_no_nbr hrA2⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hqne_z, fun h => hzq h.symm⟩
    · intro h; exact not_adj_of_adj_compl h hqr
    · intro h; exact not_adj_of_adj_compl h (hws.adj (t - 1) (by omega))
    · intro y hy h; exact not_adj_of_adj_compl h (hqX2 y (hQint y hy))
    · intro y hy h; exact not_adj_of_adj_compl h (hzX2 y (hQint y hy))
  have hQodd : Odd (pathLength Q) := by
    have hev := hBerge.even_of_isHoleList_compl hantihole
    rw [holeLength_cons_cons q z (path_ne_nil hQ.1)] at hev
    obtain ⟨k, hk⟩ := hev; exact ⟨k - 2, by omega⟩
  have hQnotA3 : ∀ w ∈ Q, w ∉ wheelSystemA G z A₀ x (t - 3) := by
    intro w hw
    rcases hQmem w hw with rfl | rfl | ⟨j, hj, rfl⟩
    · exact x_notMem_wheelSystemA hws (by omega)
    · exact hrnotA3
    · exact x_notMem_wheelSystemA hws (show j ≤ t by omega)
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
    vertexComplete_of_nbr_of_notMem hframe hws (by omega) (wheelSystemA_no_nbr hrA2) hrnotA3 hrA3
  have hrx2 : ¬ G.Adj r (x (t - 2)) := by
    intro hadj
    refine wheelSystemA_no_complete hrA2 ?_
    rintro w ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j (t - 2) with h | h
    · exact hrX3 (x j) ⟨j, by omega, rfl⟩
    · rw [show j = t - 2 by omega]; exact hadj
  have hx2x1 := adj_prev_of_middle_vertex_sq hBerge hws ht hzq hqA1 hqX2 hqx1 hrA2 hqr hrx1 hrx2
  refine ⟨wheelSystem_truncate hws (by omega) (by omega),
    ⟨q, rfl⟩, connectedSet_singleton Gᶜ q, ⟨?_, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · intro h; rw [Set.mem_singleton_iff] at h; exact hqne_z h.symm
  · intro i hi h
    rw [Set.mem_singleton_iff] at h
    exact x_notMem_wheelSystemA hws (show i ≤ t by omega) (h ▸ hqA1)
  · intro i hi y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact (hqX2 (x i) ⟨i, by omega, rfl⟩).symm
  · intro hcc; exact hqx1 (hcc q rfl).symm
  · rw [show t - 1 - 1 = t - 2 from by omega]; exact hx2x1.symm
  · rw [show t - 1 - 2 = t - 3 from by omega]; exact hno3
  · rw [show t - 1 - 1 = t - 2 from by omega, show t - 1 - 2 = t - 3 from by omega]
    exact ⟨r, hrA2, hrx1, hrA3⟩

omit [DecidableEq V] [Fintype V] in
/-- If `q` has no neighbour in `A_{t-3}`, an antipath from `x t` to `x_{t-1}` extended by `q`
forces the antipath to have odd length. -/
private theorem odd_antipath_of_no_adj_A3 [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hnoA2 : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x t) a)
    {q : V} (hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2)) (hqxt : G.Adj q (x t))
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hnoq' : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj q a)
    {S : List V} (hSmem : ∀ w ∈ S, w ∈ wheelSystemX x t)
    (hP : IsAntipathFrom G (S ++ [q]) (x t) q)
    (hPlen : pathLength (S ++ [q]) = pathLength S + 1) :
    Odd (pathLength S) := by
  classical
  have := Fintype.ofFinite V
  by_contra hnotodd
  have hPodd : Odd (pathLength (S ++ [q])) := by
    rw [hPlen]; exact Even.add_one (Nat.not_odd_iff_even.mp hnotodd)
  have hPnotA3 : ∀ w ∈ S ++ [q], w ∉ wheelSystemA G z A₀ x (t - 3) := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨j, hj, rfl⟩ := hSmem w h; exact x_notMem_wheelSystemA hws hj
    · rw [List.mem_singleton] at h; subst h
      exact fun hc => hqnotA2 (wheelSystemA_mono (by omega) hc)
  have hPintA3 : ∀ w ∈ interior (S ++ [q]),
      ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj w a := by
    intro w hw
    obtain ⟨hwP, hw1, hw2⟩ := (mem_interior_iff_of_pathFrom hP).mp hw
    rcases List.mem_append.mp hwP with h | h
    · obtain ⟨j, hj, rfl⟩ := hSmem w h
      rcases Nat.lt_or_ge j (t - 1) with hlt | hge
      · exact exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
      · rcases Nat.eq_or_lt_of_le hge with rfl | hGt
        · exact hx1A3
        · exact absurd (congrArg x (show j = t by omega)) hw1
    · rw [List.mem_singleton] at h; exact absurd h hw2
  have hPintz : ∀ w ∈ interior (S ++ [q]), G.Adj z w := by
    intro w hw
    obtain ⟨hwP, _, hw2⟩ := (mem_interior_iff_of_pathFrom hP).mp hw
    rcases List.mem_append.mp hwP with h | h
    · obtain ⟨j, hj, rfl⟩ := hSmem w h; exact hws.adj j hj
    · rw [List.mem_singleton] at h; exact absurd h hw2
  rcases exists_adj_end_of_odd_antipath hBerge (connectedSet_wheelSystemA hframe.nonempty)
      (z_notMem_wheelSystemA_of_le hws (by omega)) (fun a ha => wheelSystemA_no_nbr ha)
      hP hPodd hqxt.symm hPnotA3 hPintA3 hPintz with ⟨a, ha, hadj⟩ | ⟨a, ha, hadj⟩
  · exact hnoA2 a (wheelSystemA_mono (by omega) ha) hadj
  · exact hnoq' a ha hadj

omit [DecidableEq V] [Fintype V] in
/-- When `x_{t-1}` has a neighbour in `A_{t-3}`, `q` also has a neighbour in `A_{t-3}`. -/
private theorem exists_adj_q_wheelSystemA_sub_three [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    (hadjt : G.Adj (x t) (x (t - 1)))
    (hnoA2 : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x t) a)
    {q : V} (hzq : ¬ G.Adj z q) (hqA1 : q ∈ wheelSystemA G z A₀ x (t - 1))
    (hqxt : G.Adj q (x t)) (hqX2 : VertexComplete G q (wheelSystemX x (t - 2)))
    (hqx1 : ¬ G.Adj q (x (t - 1)))
    (hqA2 : ∃ b ∈ wheelSystemA G z A₀ x (t - 2), G.Adj q b)
    (hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a) :
    ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hnoA2 q h hqxt.symm
  have hqne_z : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA1)
  have hqnex1 : q ≠ x (t - 1) := fun h =>
    x_notMem_wheelSystemA hws (show t - 1 ≤ t by omega) (h ▸ hqA1)
  by_contra hnoq'
  push Not at hnoq'
  obtain ⟨S, hS, hSmem⟩ := exists_isAntipathFrom_of_anticonnected
    (anticonnected_wheelSystemX hws t le_rfl)
    (self_mem_wheelSystemX x (le_refl t)) (self_mem_wheelSystemX x (show t - 1 ≤ t by omega))
  have hxtnex1 : x t ≠ x (t - 1) := fun h => by
    have := hws.inj t le_rfl (t - 1) (by omega) h; omega
  have hSlen : 2 ≤ pathLength S :=
    two_le_pathLength_of_nonadj (G := Gᶜ) hS hxtnex1 (fun h => not_adj_of_adj_compl h hadjt)
  have hqnotS : q ∉ S := fun h => by
    obtain ⟨j, hj, hq⟩ := hSmem q h
    exact x_notMem_wheelSystemA hws (show j ≤ t by omega) (hq ▸ hqA1)
  have hP : IsAntipathFrom G (S ++ [q]) (x t) q := by
    refine isPathFrom_concat (G := Gᶜ) hS ?_ hqnotS ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnex1, hqx1⟩
    · intro y hy hyne hc
      obtain ⟨j, hj, rfl⟩ := hSmem y hy
      refine not_adj_of_adj_compl hc ?_
      rcases Nat.lt_or_ge j (t - 1) with h | h
      · exact hqX2 (x j) ⟨j, by omega, rfl⟩
      · rcases Nat.eq_or_lt_of_le h with rfl | hGt
        · exact absurd rfl hyne
        · rw [show j = t by omega]; exact hqxt
  have hPlen : pathLength (S ++ [q]) = pathLength S + 1 := by
    have hpos : 0 < S.length := path_length_pos hS.1
    simp only [pathLength, List.length_append, List.length_singleton]; omega
  have hSodd : Odd (pathLength S) :=
    odd_antipath_of_no_adj_A3 hBerge hframe hws ht hnoA2 hqnotA2 hqxt hx1A3 hnoq' hSmem hP hPlen
  have hznotP : z ∉ S ++ [q] := by
    intro hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨j, hj, he⟩ := hSmem z h; exact G.irrefl (he ▸ hws.adj j hj)
    · rw [List.mem_singleton] at h; exact hqne_z h.symm
  have hP' : IsAntipathFrom G ((S ++ [q]) ++ [z]) (x t) z := by
    refine isPathFrom_concat (G := Gᶜ) hP ?_ hznotP ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨fun h => hqne_z h.symm, hzq⟩
    · intro y hy hyne hc
      refine not_adj_of_adj_compl hc ?_
      rcases List.mem_append.mp hy with h | h
      · obtain ⟨j, hj, rfl⟩ := hSmem y h; exact hws.adj j hj
      · rw [List.mem_singleton] at h; exact absurd h hyne
  have hP'len : pathLength ((S ++ [q]) ++ [z]) = pathLength S + 2 := by
    have hpos : 0 < S.length := path_length_pos hS.1
    simp only [pathLength, List.length_append, List.length_singleton]; omega
  have hP'odd : Odd (pathLength ((S ++ [q]) ++ [z])) := by
    rw [hP'len]; obtain ⟨k, hk⟩ := hSodd; exact ⟨k + 1, by omega⟩
  have hP'notA2 : ∀ w ∈ (S ++ [q]) ++ [z], w ∉ wheelSystemA G z A₀ x (t - 2) := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · rcases List.mem_append.mp h with h' | h'
      · obtain ⟨j, hj, rfl⟩ := hSmem w h'; exact x_notMem_wheelSystemA hws hj
      · rw [List.mem_singleton] at h'; subst h'; exact hqnotA2
    · rw [List.mem_singleton] at h; subst h; exact z_notMem_wheelSystemA_of_le hws (by omega)
  have hP'intA2 : ∀ w ∈ interior ((S ++ [q]) ++ [z]),
      ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj w a := by
    intro w hw
    obtain ⟨hwP, hw1, hw2⟩ := (mem_interior_iff_of_pathFrom hP').mp hw
    rcases List.mem_append.mp hwP with h | h
    · rcases List.mem_append.mp h with h' | h'
      · obtain ⟨j, hj, rfl⟩ := hSmem w h'
        rcases Nat.lt_or_ge j t with hlt | hge
        · exact exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
        · exact absurd (congrArg x (show j = t by omega)) hw1
      · rw [List.mem_singleton] at h'; subst h'; exact hqA2
    · rw [List.mem_singleton] at h; exact absurd h hw2
  have hlen3 := antipath_length_three_of_odd hF5 (connectedSet_wheelSystemA hframe.nonempty)
    hP' hP'odd (hws.adj t le_rfl).symm hP'notA2 hnoA2 (fun a ha => wheelSystemA_no_nbr ha) hP'intA2
  rw [hP'len] at hlen3
  obtain ⟨k, hk⟩ := hSodd; omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, let `Y` be a nonempty anticonnected set avoiding
`A₀ ∪ {z}`, and let `x₀, …, x_t` be a `Y`-square with `t ≥ 4`. Then there is a nonempty
anticonnected set `Y'` avoiding `A₀ ∪ {z}`, with `Y' = Y` or `z` not `Y'`-complete, such that there
is a `Y'`-diamond or `Y'`-square of height `t − 1` or a polished `Y'`-diamond of height `t`. This is
statement 20.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_smaller_of_ySquare [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) (hYsub : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z)
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (x : ℕ → V) (t : ℕ) (hsq : IsYSquare G z A₀ x t Y) (ht : 4 ≤ t) :
    ∃ Y' : Set V, Y'.Nonempty ∧ AnticonnectedSet G Y' ∧
      (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) ∧
      (Y = Y' ∨ ¬ VertexComplete G z Y') ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  have key : ∀ Y' : Set V, Y'.Nonempty → AnticonnectedSet G Y' →
      (∀ y ∈ Y', y ∉ A₀ ∧ y ≠ z) → (Y = Y' ∨ ¬ VertexComplete G z Y') →
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) → False :=
    fun Y' h1 h2 h3 h4 h5 => hcon ⟨Y', h1, h2, h3, h4, h5⟩
  obtain ⟨hws, _, _, _, _, _, _, hadjt, hnoA2, q, hqA1, hqxt, bq, hbqA2, hqbq⟩ := id hsq
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA1
  have hqnotA2 : q ∉ wheelSystemA G z A₀ x (t - 2) := fun h => hnoA2 q h hqxt.symm
  have hqX2 : VertexComplete G q (wheelSystemX x (t - 2)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega) hzq hqnotA2 ⟨bq, hbqA2, hqbq⟩
  have hqx1 : ¬ G.Adj q (x (t - 1)) := by
    intro hadj
    refine wheelSystemA_no_complete hqA1 ?_
    rintro w ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j (t - 1) with h | h
    · exact hqX2 (x j) ⟨j, by omega, rfl⟩
    · rw [show j = t - 1 by omega]; exact hadj
  have hqne_z : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA1)
  have hqA₀ : q ∉ A₀ := by
    intro h
    have ⟨_, _, hA₀nc⟩ := hws.start
    refine hA₀nc q h ?_
    rintro w (rfl | hw)
    · exact hqX2 (x 0) ⟨0, by omega, rfl⟩
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact hqX2 (x 1) ⟨1, by omega, rfl⟩
  have hQanti : AnticonnectedSet G ({q} : Set V) := connectedSet_singleton Gᶜ q
  have hQsub : ∀ y ∈ ({q} : Set V), y ∉ A₀ ∧ y ≠ z := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hqA₀, hqne_z⟩
  have hQzn : ¬ VertexComplete G z ({q} : Set V) := fun h => hzq (h q rfl)
  have hQne : ({q} : Set V).Nonempty := ⟨q, rfl⟩
  have hx1A3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a := by
    by_contra hno3'
    push Not at hno3'
    exact key {q} hQne hQanti hQsub (Or.inr hQzn) (Or.inr (Or.inl
      ⟨x, isYSquare_singleton_of_no_adj_sub_three hG hframe hws ht hadjt hnoA2 hzq hqA1 hqxt hqX2
        hqx1 ⟨bq, hbqA2, hqbq⟩ hno3'⟩))
  have hqA3 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj q a :=
    exists_adj_q_wheelSystemA_sub_three hG hframe hws ht hadjt hnoA2 hzq hqA1 hqxt hqX2 hqx1
      ⟨bq, hbqA2, hqbq⟩ hx1A3
  have hx1X3 : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)) := by
    intro hcomp
    refine key {q} hQne hQanti hQsub (Or.inr hQzn) (Or.inl ⟨x, ?_⟩)
    refine ⟨wheelSystem_truncate hws (by omega) (by omega),
      hQne, hQanti, ⟨?_, ?_⟩, ?_, ?_, by omega, ?_, ?_⟩
    · intro h; rw [Set.mem_singleton_iff] at h; exact hqne_z h.symm
    · intro i hi h
      rw [Set.mem_singleton_iff] at h
      exact x_notMem_wheelSystemA hws (show i ≤ t by omega) (h ▸ hqA1)
    · intro i hi y hy
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact (hqX2 (x i) ⟨i, by omega, rfl⟩).symm
    · intro hcc; exact hqx1 (hcc q rfl).symm
    · rw [show t - 1 - 2 = t - 3 from by omega]; exact hcomp
    · rw [show t - 1 - 2 = t - 3 from by omega]; exact hx1A3
  by_cases hxtX3 : VertexComplete G (x t) (wheelSystemX x (t - 3))
  · obtain ⟨x', hx'⟩ :=
      polished_reindex hframe hsq ht hzq hqxt hqA1 hqX2 hqx1 hqA3 hx1A3 hx1X3 hxtX3
    exact key Y hYne hYanti hYsub (Or.inl rfl) (Or.inr (Or.inr ⟨x', hx'⟩))
  · obtain ⟨x', hx'⟩ :=
      square_reindex hframe hsq ht hzq hqxt hqx1 hqA3 hx1A3 hx1X3 hxtX3
    exact key Y hYne hYanti hYsub (Or.inl rfl) (Or.inr (Or.inl ⟨x', hx'⟩))

end PaperLib.PerfectGraph
