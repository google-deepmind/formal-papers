/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Toric.SemiFanoBlowup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Number-12 Identity and Dual Edge Chain for Smooth Complete Planar Toric Fans

This module establishes the classical Poonen–Rodriguez-Villegas number-12 identity and the
associated closed dual edge chain for smooth (unimodular) complete planar toric fans on
`intCastVec : (Fin 2 → ℤ) →+ (Fin 2 → ℝ)`, built directly on `IsSmoothPlanarFanRays` and
`divisorSelfInt` (`PaperLib.Geometry.Toric.SemiFanoBlowup`). All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Toric.smoothPairDual`: the unique integral covector pairing to `-1` with a
  unimodular pair `(u, v)` in `ℤ²`.
* `PaperLib.Toric.smoothConeDual`: the integral dual functional `m_i ∈ ℤ²` of the `i`-th maximal
  cone `(r i, r (cyclicNext i))` of a smooth complete planar fan.

## Main results

* `PaperLib.Toric.dot_smoothPairDual_left`, `PaperLib.Toric.dot_smoothPairDual_right`,
  `PaperLib.Toric.smoothPairDual_eq_of_dot_neg_one`,
  `PaperLib.Toric.finTwoDet_smoothPairDual_consecutive`: pairing, uniqueness, and consecutive
  determinant identity for `smoothPairDual`.
* `PaperLib.Toric.IsSmoothPlanarFanRays.dot_smoothConeDual_left`,
  `PaperLib.Toric.IsSmoothPlanarFanRays.dot_smoothConeDual_right`,
  `PaperLib.Toric.IsSmoothPlanarFanRays.det_smoothConeDual_prev_self`: dual edge determinant
  identity
  `finTwoDet (smoothConeDual r (cyclicPrev i)) (smoothConeDual r i) = 2 + divisorSelfInt r i`.
* `PaperLib.Toric.IsSmoothPlanarFanRays.sum_three_add_divisorSelfInt_eq_twelve`: the
  Poonen–Rodriguez-Villegas number-12 identity `∑ i : Fin c, (3 + divisorSelfInt r i) = 12`.
* `PaperLib.Toric.IsSmoothPlanarFanRays.sum_two_add_divisorSelfInt_eq_twelve_sub_card`,
  `PaperLib.Toric.IsSmoothPlanarFanRays.sum_det_smoothConeDual_eq`: closed dual edge chain
  determinant identity
  `∑ i, finTwoDet (smoothConeDual r (cyclicPrev i)) (smoothConeDual r i) = 12 - c`.
* `PaperLib.Toric.sum_three_add_divisorSelfInt_stdProjPlane`,
  `PaperLib.Toric.sum_three_add_divisorSelfInt_hirzebruchRays`: concrete verification on `ℙ²` and
  all Hirzebruch fans `𝔽_a`.

## References

* B. Poonen and F. Rodriguez-Villegas, *Lattice Polygons and the Number 12*, Amer. Math. Monthly
  **107** (2000), 238–250 (DOI: `10.1080/00029890.2000.12005186`).
* V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys **33** (1978), 97–154
  (DOI: `10.1070/rm1978v033n02abeh002305`).
* W. Castryck, *Moving Out the Edges of a Lattice Polygon*, Discrete Comput. Geom. **47** (2012),
  496–518 (DOI: `10.1007/s00454-011-9376-2`).
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, AMS, 2011 (DOI: `10.1090/gsm/124`).
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies **131**, Princeton
  Univ. Press, 1993 (DOI: `10.1515/9781400882526`).
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015
  (DOI: `10.1007/978-1-4939-2969-6`).
* Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes, *LDP polygons and the
  number 12 revisited*, arXiv:2309.02339 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Toric

open TauCeti.Toric

/-! ### 1. Integral dual functionals of smooth planar cones -/

section SmoothConeDual

/-- The unique integer covector `m ∈ ℤ²` satisfying `⟨m, u⟩ = -1` and `⟨m, v⟩ = -1` whenever
`finTwoDet u v = 1`: explicitly `m = (u 1 - v 1, v 0 - u 0)`. -/
@[expose] def smoothPairDual (u v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![u 1 - v 1, v 0 - u 0]

/-- Definitional unfolding of `smoothPairDual`. -/
theorem smoothPairDual_def (u v : Fin 2 → ℤ) :
    smoothPairDual u v = ![u 1 - v 1, v 0 - u 0] := rfl

/-- First coordinate of `smoothPairDual u v`. -/
@[simp, grind =] theorem smoothPairDual_zero (u v : Fin 2 → ℤ) :
    smoothPairDual u v 0 = u 1 - v 1 := rfl

/-- Second coordinate of `smoothPairDual u v`. -/
@[simp, grind =] theorem smoothPairDual_one (u v : Fin 2 → ℤ) :
    smoothPairDual u v 1 = v 0 - u 0 := rfl

/-- Pairing `smoothPairDual u v` with `u` yields `-finTwoDet u v`. -/
theorem dot_smoothPairDual_left (u v : Fin 2 → ℤ) :
    smoothPairDual u v 0 * u 0 + smoothPairDual u v 1 * u 1 = -finTwoDet u v := by
  simp only [smoothPairDual_zero, smoothPairDual_one, finTwoDet_apply]; ring

/-- Pairing `smoothPairDual u v` with `v` yields `-finTwoDet u v`. -/
theorem dot_smoothPairDual_right (u v : Fin 2 → ℤ) :
    smoothPairDual u v 0 * v 0 + smoothPairDual u v 1 * v 1 = -finTwoDet u v := by
  simp only [smoothPairDual_zero, smoothPairDual_one, finTwoDet_apply]; ring

/-- Uniqueness of `smoothPairDual u v`: any covector pairing to `-1` with both `u` and `v` when
`finTwoDet u v = 1` equals `smoothPairDual u v`. -/
theorem smoothPairDual_eq_of_dot_neg_one {u v m : Fin 2 → ℤ} (hdet : finTwoDet u v = 1)
    (hu : m 0 * u 0 + m 1 * u 1 = -1) (hv : m 0 * v 0 + m 1 * v 1 = -1) :
    m = smoothPairDual u v := by
  rw [finTwoDet_apply] at hdet
  ext k; fin_cases k
  · change m 0 = u 1 - v 1
    linear_combination v 1 * hu - u 1 * hv + m 0 * hdet.symm
  · change m 1 = v 0 - u 0
    linear_combination -v 0 * hu + u 0 * hv + m 1 * hdet.symm

/-- Determinant of two consecutive smooth dual functionals sharing ray `v`: if
`finTwoDet u v = 1` and `finTwoDet v w = 1`, then
`finTwoDet (smoothPairDual u v) (smoothPairDual v w) = 2 - finTwoDet u w`. -/
theorem finTwoDet_smoothPairDual_consecutive {u v w : Fin 2 → ℤ}
    (huv : finTwoDet u v = 1) (hvw : finTwoDet v w = 1) :
    finTwoDet (smoothPairDual u v) (smoothPairDual v w) = 2 - finTwoDet u w := by
  rw [finTwoDet_apply] at huv hvw ⊢
  simp only [smoothPairDual_zero, smoothPairDual_one, finTwoDet_apply]
  linear_combination huv + hvw

/-- The integral dual functional `m_i ∈ ℤ²` of the `i`-th maximal cone `(r i, r (cyclicNext i))`
of a smooth planar fan ray system. -/
@[expose] def smoothConeDual {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) : Fin 2 → ℤ :=
  smoothPairDual (r i) (r (cyclicNext i))

/-- Definitional unfolding of `smoothConeDual`. -/
theorem smoothConeDual_def {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) :
    smoothConeDual r i = smoothPairDual (r i) (r (cyclicNext i)) := rfl

/-- Pairing `smoothConeDual r i` with `r i` equals `-1` on a smooth planar fan. -/
theorem IsSmoothPlanarFanRays.dot_smoothConeDual_left {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i : Fin c) :
    smoothConeDual r i 0 * r i 0 + smoothConeDual r i 1 * r i 1 = -1 := by
  rw [smoothConeDual_def, dot_smoothPairDual_left, h.det_eq_one i]

/-- Pairing `smoothConeDual r i` with `r (cyclicNext i)` equals `-1` on a smooth planar fan. -/
theorem IsSmoothPlanarFanRays.dot_smoothConeDual_right {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i : Fin c) :
    smoothConeDual r i 0 * r (cyclicNext i) 0 +
      smoothConeDual r i 1 * r (cyclicNext i) 1 = -1 := by
  rw [smoothConeDual_def, dot_smoothPairDual_right, h.det_eq_one i]

/-- Dual edge determinant identity at ray `i` of a smooth complete planar fan:
`finTwoDet (smoothConeDual r (cyclicPrev i)) (smoothConeDual r i) = 2 + divisorSelfInt r i`.
In the notation `v_l + v_r = a_τ v` (`a_τ = -divisorSelfInt r i`), the right-hand side is
`2 - a_τ`. -/
theorem IsSmoothPlanarFanRays.det_smoothConeDual_prev_self {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i : Fin c) :
    finTwoDet (smoothConeDual r (cyclicPrev i)) (smoothConeDual r i) =
      2 + divisorSelfInt r i := by
  have hprev : finTwoDet (r (cyclicPrev i)) (r i) = 1 := by
    have h1 := h.det_eq_one (cyclicPrev i)
    rwa [cyclicNext_cyclicPrev] at h1
  rw [smoothConeDual_def, smoothConeDual_def, cyclicNext_cyclicPrev,
    finTwoDet_smoothPairDual_consecutive hprev (h.det_eq_one i), divisorSelfInt_apply]
  ring

end SmoothConeDual

/-! ### 2. Smooth planar fan contraction and the number-12 identity -/

section SmoothFanTwelve

private lemma finTwoDet_eq_of_smooth_three {r : Fin 3 → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) :
    r 0 + r 1 + r 2 = 0 := by
  have h01 : finTwoDet (r 0) (r 1) = 1 := h.det_eq_one 0
  have h12 : finTwoDet (r 1) (r 2) = 1 := h.det_eq_one 1
  have h20 : finTwoDet (r 2) (r 0) = 1 := h.det_eq_one 2
  have hexp := finTwoDet_basis_eq h01 (w := r 2)
  rw [finTwoDet_swap (r 1) (r 2), h12, finTwoDet_swap (r 2) (r 0), h20] at hexp
  ext k
  have hk := congrFun hexp k
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_smul, one_smul] at hk ⊢
  linarith

private lemma sum_three_add_divisorSelfInt_three {r : Fin 3 → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) :
    ∑ i : Fin 3, (3 + divisorSelfInt r i) = 12 := by
  have hsum := finTwoDet_eq_of_smooth_three h
  have hd0 : divisorSelfInt r 0 = 1 :=
    h.divisorSelfInt_eq_of_relation 0 1 (by
      change r 2 + (1 : ℤ) • r 0 + r 1 = 0
      simpa [one_smul, add_assoc, add_comm, add_left_comm] using hsum)
  have hd1 : divisorSelfInt r 1 = 1 :=
    h.divisorSelfInt_eq_of_relation 1 1 (by
      change r 0 + (1 : ℤ) • r 1 + r 2 = 0
      simpa [one_smul, add_assoc] using hsum)
  have hd2 : divisorSelfInt r 2 = 1 :=
    h.divisorSelfInt_eq_of_relation 2 1 (by
      change r 1 + (1 : ℤ) • r 2 + r 0 = 0
      simpa [one_smul, add_assoc, add_comm, add_left_comm] using hsum)
  rw [Fin.sum_univ_three, hd0, hd1, hd2]; norm_num

/-- Deleting a ray `k` with `divisorSelfInt r k = -1` (i.e. `r (cyclicPrev k) + r (cyclicNext k) =
r k`) from a smooth complete planar fan with `c + 1` rays (`3 ≤ c`) produces a smooth complete
planar fan with `c` rays. -/
private def deleteSmoothRay {c : ℕ} (r : Fin (c + 1) → (Fin 2 → ℤ)) (k : Fin (c + 1)) :
    Fin c → (Fin 2 → ℤ) :=
  fun j ↦ r (k.succAbove j)

private lemma val_succAbove_eq {c : ℕ} (k : Fin (c + 1)) (j : Fin c) :
    (k.succAbove j).val = if j.val < k.val then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

private lemma cyclicNext_succAbove_eq {c : ℕ} (hc : 3 ≤ c) (k : Fin (c + 1)) (j : Fin c) :
    (k.succAbove (cyclicNext j) = cyclicNext (k.succAbove j) ∧ k.succAbove j ≠ cyclicPrev k) ∨
      (k.succAbove j = cyclicPrev k ∧ k.succAbove (cyclicNext j) = cyclicNext k) := by
  have hk_lt : k.val < c + 1 := k.isLt
  have hj_lt : j.val < c := j.isLt
  by_cases hprev : k.succAbove j = cyclicPrev k
  · right
    refine ⟨hprev, ?_⟩
    apply Fin.ext
    have hprev_val : (k.succAbove j).val = (k.val + (c + 1) - 1) % (c + 1) :=
      congrArg Fin.val hprev
    rw [val_succAbove_eq] at hprev_val
    rw [val_succAbove_eq, cyclicNext_val, cyclicNext_val]
    by_cases hk0 : k.val = 0
    · have hmod_prev : (k.val + (c + 1) - 1) % (c + 1) = c := by
        rw [hk0, zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_prev] at hprev_val
      have hj_val : j.val = c - 1 := by split_ifs at hprev_val <;> omega
      have hmod_nextj : (j.val + 1) % c = 0 := by
        rw [hj_val, show c - 1 + 1 = c by omega, Nat.mod_self]
      rw [hmod_nextj, hk0, ite_eq_right (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]
    · have hmod_prev : (k.val + (c + 1) - 1) % (c + 1) = k.val - 1 := by
        rw [show k.val + (c + 1) - 1 = k.val - 1 + (c + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod_prev] at hprev_val
      have hj_val : j.val = k.val - 1 := by split_ifs at hprev_val <;> omega
      by_cases hkc : k.val = c
      · have hmod_nextj : (j.val + 1) % c = 0 := by
          rw [hj_val, hkc, show c - 1 + 1 = c by omega, Nat.mod_self]
        rw [hmod_nextj, hkc, ite_eq_left (by omega), Nat.mod_self]
      · have hmod_nextj : (j.val + 1) % c = k.val := by
          rw [hj_val, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_nextj, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  · left
    refine ⟨?_, hprev⟩
    apply Fin.ext
    have hprev_ne : (k.succAbove j).val ≠ (k.val + (c + 1) - 1) % (c + 1) :=
      fun heq ↦ hprev (Fin.ext heq)
    rw [val_succAbove_eq] at hprev_ne
    rw [val_succAbove_eq, cyclicNext_val, cyclicNext_val, val_succAbove_eq]
    by_cases hjlt : j.val < k.val
    · have hjk1 : j.val + 1 < k.val := by
        have hk0 : k.val ≠ 0 := by omega
        have hmod : (k.val + (c + 1) - 1) % (c + 1) = k.val - 1 := by
          rw [show k.val + (c + 1) - 1 = k.val - 1 + (c + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left hjlt, hmod] at hprev_ne
        omega
      rw [ite_eq_left hjlt, Nat.mod_eq_of_lt (by omega : j.val + 1 < c), ite_eq_left hjk1,
        Nat.mod_eq_of_lt (by omega : j.val + 1 < c + 1)]
    · rw [ite_eq_right hjlt]
      by_cases hjlast : j.val + 1 < c
      · rw [Nat.mod_eq_of_lt hjlast, ite_eq_right (by omega),
          Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < c + 1)]
      · have hjc : j.val = c - 1 := by omega
        rw [show j.val + 1 = c by omega, Nat.mod_self, Nat.mod_self]
        have hkpos : 0 < k.val := by
          by_contra hk0
          have hk0' : k.val = 0 := by omega
          rw [ite_eq_right hjlt, hk0', show 0 + (c + 1) - 1 = c by omega,
            Nat.mod_eq_of_lt (by omega : c < c + 1)] at hprev_ne
          omega
        rw [ite_eq_left hkpos]

private lemma cyclicPrev_succAbove_eq {c : ℕ} (hc : 3 ≤ c) (k : Fin (c + 1)) (j : Fin c) :
    (k.succAbove (cyclicPrev j) = cyclicPrev (k.succAbove j) ∧ k.succAbove j ≠ cyclicNext k) ∨
      (k.succAbove j = cyclicNext k ∧ k.succAbove (cyclicPrev j) = cyclicPrev k) := by
  rcases cyclicNext_succAbove_eq hc k (cyclicPrev j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [cyclicNext_cyclicPrev] at h1
    refine ⟨by rw [h1, cyclicPrev_cyclicNext], fun hne ↦ ?_⟩
    rw [hne] at h1
    exact k.succAbove_ne (cyclicPrev j) (cyclicNext_injective h1.symm)
  · right
    rw [cyclicNext_cyclicPrev] at h2
    exact ⟨h2, h1⟩

private lemma isSmoothPlanarFanRays_deleteSmoothRay {c : ℕ} (hc : 3 ≤ c)
    {r : Fin (c + 1) → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (k : Fin (c + 1))
    (hk : divisorSelfInt r k = -1) :
    IsSmoothPlanarFanRays (deleteSmoothRay r k) := by
  -- Step 1: Extract the linear relation `r (k - 1) + r (k + 1) = r k` and adjacent determinants.
  have hrel : r (cyclicPrev k) + r (cyclicNext k) = r k := by
    have h1 := h.prev_add_next_eq_neg_selfInt_smul k
    rw [hk] at h1; simpa using h1
  have hdet_pn : finTwoDet (r (cyclicPrev k)) (r (cyclicNext k)) = 1 := by
    have h1 := divisorSelfInt_apply r k
    rw [hk] at h1; linarith
  have hdet_pk : finTwoDet (r (cyclicPrev k)) (r k) = 1 := by
    have h1 := h.det_eq_one (cyclicPrev k)
    rwa [cyclicNext_cyclicPrev] at h1
  -- Step 2: Identify the merged cone `Cone(r (k - 1), r (k + 1))` as the join/union of the two
  -- adjacent maximal cones meeting at `r k`.
  have hcone_union : planarTwoRayCone (intCastVec (r (cyclicPrev k)))
      (intCastVec (r (cyclicNext k))) =
      planarCyclicMaxCone r (cyclicPrev k) ⊔ planarCyclicMaxCone r k := by
    have hrk_mem : intCastVec (r k) ∈ planarTwoRayCone (intCastVec (r (cyclicPrev k)))
        (intCastVec (r (cyclicNext k))) := by
      rw [mem_planarTwoRayCone_iff_exists]
      exact ⟨1, 1, zero_le_one, zero_le_one, by rw [one_smul, one_smul, ← map_add, hrel]⟩
    apply le_antisymm
    · rw [planarTwoRayCone_le_iff]
      exact ⟨(le_sup_left : planarCyclicMaxCone r (cyclicPrev k) ≤ _)
          (fst_mem_planarTwoRayCone _ _),
        (le_sup_right : planarCyclicMaxCone r k ≤ _) (snd_mem_planarTwoRayCone _ _)⟩
    · refine sup_le ?_ ?_
      · rw [planarCyclicMaxCone_def, cyclicNext_cyclicPrev, planarTwoRayCone_le_iff]
        exact ⟨fst_mem_planarTwoRayCone _ _, hrk_mem⟩
      · rw [planarCyclicMaxCone_def, planarTwoRayCone_le_iff]
        exact ⟨hrk_mem, snd_mem_planarTwoRayCone _ _⟩
  have hcone_eq (j : Fin c) :
      (planarCyclicMaxCone (deleteSmoothRay r k) j = planarCyclicMaxCone r (k.succAbove j) ∧
        k.succAbove j ≠ cyclicPrev k) ∨
      (k.succAbove j = cyclicPrev k ∧
        planarCyclicMaxCone (deleteSmoothRay r k) j =
          planarTwoRayCone (intCastVec (r (cyclicPrev k))) (intCastVec (r (cyclicNext k)))) := by
    rcases cyclicNext_succAbove_eq hc k j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨by simp only [planarCyclicMaxCone_def, deleteSmoothRay, h1], h2⟩
    · right
      exact ⟨h1, by simp only [planarCyclicMaxCone_def, deleteSmoothRay, h1, h2]⟩
  have hdet_del : ∀ j : Fin c,
      finTwoDet (deleteSmoothRay r k j) (deleteSmoothRay r k (cyclicNext j)) = 1 := by
    intro j
    rcases cyclicNext_succAbove_eq hc k j with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp only [deleteSmoothRay, h1]; exact h.det_eq_one (k.succAbove j)
    · simp only [deleteSmoothRay, h1, h2]; exact hdet_pn
  have hmem_union (x : Fin 2 → ℝ) :
      x ∈ planarTwoRayCone (intCastVec (r (cyclicPrev k))) (intCastVec (r (cyclicNext k))) ↔
        x ∈ planarCyclicMaxCone r (cyclicPrev k) ∨ x ∈ planarCyclicMaxCone r k := by
    have hdetR_pn : 0 < finTwoDet (intCastVec (r (cyclicPrev k)))
        (intCastVec (r (cyclicNext k))) := by
      rw [finTwoDet_intCastVec, hdet_pn]; norm_num
    have hdetR_pk : 0 < finTwoDet (intCastVec (r (cyclicPrev k))) (intCastVec (r k)) := by
      rw [finTwoDet_intCastVec, hdet_pk]; norm_num
    have hdetR_kn : 0 < finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) := by
      rw [finTwoDet_intCastVec, h.det_eq_one k]; norm_num
    rw [mem_planarTwoRayCone_iff_det hdetR_pn, planarCyclicMaxCone_def, cyclicNext_cyclicPrev,
      mem_planarTwoRayCone_iff_det hdetR_pk, planarCyclicMaxCone_def,
      mem_planarTwoRayCone_iff_det hdetR_kn]
    have hdet_x : finTwoDet (intCastVec (r k)) x =
        finTwoDet (intCastVec (r (cyclicPrev k))) x +
          finTwoDet (intCastVec (r (cyclicNext k))) x := by
      rw [← hrel, map_add, finTwoDet_add_left]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx : 0 ≤ finTwoDet (intCastVec (r k)) x
      · right; exact ⟨hx, h2⟩
      · left; exact ⟨h1, by rw [finTwoDet_swap]; linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hsw1 : finTwoDet (intCastVec (r k)) x = -finTwoDet x (intCastVec (r k)) :=
          finTwoDet_swap x (intCastVec (r k))
        have hsw2 : finTwoDet x (intCastVec (r (cyclicNext k))) =
            -finTwoDet (intCastVec (r (cyclicNext k))) x :=
          finTwoDet_swap (intCastVec (r (cyclicNext k))) x
        exact ⟨h1, by linarith⟩
      · have hsw2 : finTwoDet (intCastVec (r (cyclicNext k))) x =
            -finTwoDet x (intCastVec (r (cyclicNext k))) :=
          finTwoDet_swap x (intCastVec (r (cyclicNext k)))
        exact ⟨by linarith, h2⟩
  -- Step 3: Verify completeness and nonadjacent cone disjointness for `deleteSmoothRay r k`.
  have hcyc : IsCyclicPlanarFanRays (deleteSmoothRay r k) := by
    refine isCyclicPlanarFanRays_of_nonadjacent_disjoint hc
      (fun j ↦ h.1.isPrimitive (k.succAbove j))
      (fun j ↦ by rw [hdet_del j]; norm_num) ?_ ?_
    · intro x
      have hcov : ∀ y : Fin 2 → ℝ, ∃ i : Fin (c + 1), y ∈ planarCyclicMaxCone r i :=
        (isCyclicPlanarFanRays_iff.mp h.isCyclicPlanarFanRays).2.2.2.2.1
      obtain ⟨i, hi⟩ := hcov x
      by_cases hik : i = k
      · subst hik
        have hpk_ne : cyclicPrev i ≠ i := fun heq ↦
          cyclicNext_ne_self (by omega) (cyclicPrev i) (by rw [cyclicNext_cyclicPrev, heq])
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hpk_ne
        refine ⟨j, ?_⟩
        rcases hcone_eq j with ⟨_, hne⟩ | ⟨_, hce⟩
        · exact absurd hj hne
        · rw [hce, hmem_union]; exact Or.inr hi
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik
        refine ⟨j, ?_⟩
        rcases hcone_eq j with ⟨hce, _⟩ | ⟨heq, hce⟩
        · rw [hce, hj]; exact hi
        · rw [hce, hmem_union]; left; rwa [← heq, hj]
    · intro i j hji hjn hin
      have hsub_bot {A B C : PointedCone ℝ (Fin 2 → ℝ)}
          (h1 : A ⊓ C = ⊥) (h2 : B ⊓ C = ⊥)
          (hU : ∀ x, x ∈ A ⊔ B → x ∈ A ∨ x ∈ B) : (A ⊔ B) ⊓ C = ⊥ := by
        apply le_antisymm _ bot_le; intro x ⟨hx1, hx2⟩
        rcases hU x hx1 with hxa | hxb
        · exact h1 ▸ ⟨hxa, hx2⟩
        · exact h2 ▸ ⟨hxb, hx2⟩
      have hmem_sup : ∀ x,
          x ∈ planarCyclicMaxCone r (cyclicPrev k) ⊔ planarCyclicMaxCone r k →
          x ∈ planarCyclicMaxCone r (cyclicPrev k) ∨ x ∈ planarCyclicMaxCone r k := by
        intro x hx; rw [← hcone_union] at hx; exact (hmem_union x).1 hx
      have hmix : ∀ {p q : Fin c}, q ≠ p → q ≠ cyclicNext p → p ≠ cyclicNext q →
          k.succAbove p = cyclicPrev k → k.succAbove q ≠ cyclicPrev k →
          planarTwoRayCone (intCastVec (r (cyclicPrev k))) (intCastVec (r (cyclicNext k))) ⊓
            planarCyclicMaxCone r (k.succAbove q) = ⊥ := by
        intro p q hqp hqn hpn hp_p hq_np
        have h_ne_q : k.succAbove q ≠ k := k.succAbove_ne q
        have h_ne_pq : k.succAbove q ≠ k.succAbove p :=
          fun heq ↦ hqp (k.succAbove_right_injective heq)
        rw [hcone_union]
        have h1 : planarCyclicMaxCone r (cyclicPrev k) ⊓ planarCyclicMaxCone r (k.succAbove q) =
            ⊥ := by
          refine h.1.nonadjacent_inf_eq_bot (by rw [← hp_p]; exact h_ne_pq)
            (by rw [cyclicNext_cyclicPrev]; exact h_ne_q) ?_
          intro heq
          rcases cyclicNext_succAbove_eq hc k q with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hpn (k.succAbove_right_injective (hp_p.trans (heq.trans h1.symm)))
          · exact hq_np h1
        have h2 : planarCyclicMaxCone r k ⊓ planarCyclicMaxCone r (k.succAbove q) = ⊥ := by
          refine h.1.nonadjacent_inf_eq_bot h_ne_q ?_ (by intro heq; exact hq_np (by
            have := congrArg cyclicPrev heq; simpa using this.symm))
          intro heq
          rcases cyclicNext_succAbove_eq hc k p with ⟨_, hne⟩ | ⟨_, h2'⟩
          · exact hne hp_p
          · exact hqn (k.succAbove_right_injective (heq.trans h2'.symm))
        exact hsub_bot h1 h2 hmem_sup
      rcases hcone_eq i with ⟨hi_eq, hi_np⟩ | ⟨hi_p, hi_eq⟩ <;>
      rcases hcone_eq j with ⟨hj_eq, hj_np⟩ | ⟨hj_p, hj_eq⟩
      · rw [hi_eq, hj_eq]
        refine h.1.nonadjacent_inf_eq_bot (fun heq ↦ hji (k.succAbove_right_injective heq)) ?_ ?_
        · intro heq
          rcases cyclicNext_succAbove_eq hc k i with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hjn (k.succAbove_right_injective (heq.trans h1.symm))
          · exact hi_np h1
        · intro heq
          rcases cyclicNext_succAbove_eq hc k j with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hin (k.succAbove_right_injective (heq.trans h1.symm))
          · exact hj_np h1
      · rw [hi_eq, hj_eq, inf_comm]
        exact hmix hji.symm hin hjn hj_p hi_np
      · rw [hi_eq, hj_eq]
        exact hmix hji hjn hin hi_p hj_np
      · exact absurd (k.succAbove_right_injective (hj_p.trans hi_p.symm)) hji
  exact ⟨hcyc, hdet_del⟩

private lemma sum_ite_succAbove_eq {c : ℕ} (k : Fin (c + 1)) {a : Fin (c + 1)} (ha : a ≠ k) :
    (∑ j : Fin c, if k.succAbove j = a then (1 : ℤ) else 0) = 1 := by
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq ha
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hne
    exact ite_eq_right fun heq ↦ hne (k.succAbove_right_injective (heq.trans hj₀.symm))
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

private lemma sum_three_add_divisorSelfInt_deleteSmoothRay {c : ℕ} (hc : 3 ≤ c)
    {r : Fin (c + 1) → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (k : Fin (c + 1))
    (hk : divisorSelfInt r k = -1) :
    ∑ j : Fin c, (3 + divisorSelfInt (deleteSmoothRay r k) j) =
      ∑ i : Fin (c + 1), (3 + divisorSelfInt r i) := by
  have hrel : r (cyclicPrev k) + r (cyclicNext k) = r k := by
    have h1 := h.prev_add_next_eq_neg_selfInt_smul k
    rw [hk] at h1; simpa using h1
  have hself (j : Fin c) :
      divisorSelfInt (deleteSmoothRay r k) j =
        divisorSelfInt r (k.succAbove j) +
          (if k.succAbove j = cyclicPrev k then 1 else 0) +
          (if k.succAbove j = cyclicNext k then 1 else 0) := by
    have hpk_ne_nk : cyclicPrev k ≠ cyclicNext k := by
      intro heq
      have hdet1 := h.det_eq_one k
      have hdet2 : finTwoDet (r (cyclicPrev k)) (r k) = 1 := by
        have := h.det_eq_one (cyclicPrev k); rwa [cyclicNext_cyclicPrev] at this
      rw [heq, finTwoDet_swap, hdet1] at hdet2; omega
    rcases cyclicPrev_succAbove_eq hc k j with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
    rcases cyclicNext_succAbove_eq hc k j with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
    · simp only [divisorSelfInt_apply, deleteSmoothRay, hp1, hn1, ite_eq_right hn2,
        ite_eq_right hp2, add_zero]
    · simp only [divisorSelfInt_apply, deleteSmoothRay, hp1, hn1, hn2, ite_eq_right hpk_ne_nk,
        add_zero, ↓reduceIte]
      have hrel' : r (cyclicNext k) = r k - r (cyclicPrev k) := by
        ext t; have ht := congrFun hrel t; simp at ht ⊢; linarith
      rw [hrel', show r k - r (cyclicPrev k) = r k + (-1 : ℤ) • r (cyclicPrev k) by
          ext t; simp; ring,
        finTwoDet_add_right, finTwoDet_smul_right]
      have h1 : finTwoDet (r (cyclicPrev (cyclicPrev k))) (r (cyclicPrev k)) = 1 := by
        have := h.det_eq_one (cyclicPrev (cyclicPrev k)); rwa [cyclicNext_cyclicPrev] at this
      have h2 : cyclicNext (cyclicPrev k) = k := cyclicNext_cyclicPrev k
      rw [h1, h2]; ring
    · simp only [divisorSelfInt_apply, deleteSmoothRay, hp1, hp2, hn1,
        ite_eq_right hpk_ne_nk.symm, add_zero, ↓reduceIte]
      have hrel' : r (cyclicPrev k) = r k - r (cyclicNext k) := by
        ext t; have ht := congrFun hrel t; simp at ht ⊢; linarith
      rw [hrel', show r k - r (cyclicNext k) = r k + (-1 : ℤ) • r (cyclicNext k) by
          ext t; simp; ring,
        finTwoDet_add_left, finTwoDet_smul_left]
      have h1 : finTwoDet (r (cyclicNext k)) (r (cyclicNext (cyclicNext k))) = 1 :=
        h.det_eq_one (cyclicNext k)
      have h2 : cyclicPrev (cyclicNext k) = k := cyclicPrev_cyclicNext k
      rw [h1, h2]; ring
    · exact absurd (hn1.symm.trans hp1) hpk_ne_nk
  have hpk_ne : cyclicPrev k ≠ k := fun heq ↦
    cyclicNext_ne_self (by omega) (cyclicPrev k) (by rw [cyclicNext_cyclicPrev, heq])
  have hnk_ne : cyclicNext k ≠ k := cyclicNext_ne_self (by omega) k
  have hsum_ite_p : (∑ j : Fin c, if k.succAbove j = cyclicPrev k then (1 : ℤ) else 0) = 1 :=
    sum_ite_succAbove_eq k hpk_ne
  have hsum_ite_n : (∑ j : Fin c, if k.succAbove j = cyclicNext k then (1 : ℤ) else 0) = 1 :=
    sum_ite_succAbove_eq k hnk_ne
  have hsplit : ∑ i : Fin (c + 1), (3 + divisorSelfInt r i) =
      (3 + divisorSelfInt r k) + ∑ j : Fin c, (3 + divisorSelfInt r (k.succAbove j)) :=
    Fin.sum_univ_succAbove _ k
  calc ∑ j : Fin c, (3 + divisorSelfInt (deleteSmoothRay r k) j)
      = ∑ j : Fin c, ((3 + divisorSelfInt r (k.succAbove j)) +
          (if k.succAbove j = cyclicPrev k then 1 else 0) +
          (if k.succAbove j = cyclicNext k then 1 else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hself j]; ring
    _ = (∑ j : Fin c, (3 + divisorSelfInt r (k.succAbove j))) + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ite_p, hsum_ite_n]
    _ = ∑ i : Fin (c + 1), (3 + divisorSelfInt r i) := by rw [hsplit, hk]; ring

private lemma cyclicPrev_reach {c : ℕ} (hc : 1 ≤ c) (a b : Fin c) :
    ∃ k : ℕ, cyclicPrev^[k] a = b := by
  refine ⟨(a.val + c - b.val) % c, ?_⟩
  have hiter : ∀ t : ℕ, ∀ x : Fin c, (cyclicPrev^[t] x).val = (x.val + t * (c - 1)) % c := by
    intro t
    induction t with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', cyclicPrev_val, ih]
      have h1 : (x.val + t * (c - 1)) % c + c - 1 =
          ((x.val + t * (c - 1)) % c) + (c - 1) := by omega
      rw [h1, Nat.mod_add_mod, show x.val + t * (c - 1) + (c - 1) =
        x.val + (t + 1) * (c - 1) by ring]
  apply Fin.ext
  rw [hiter]
  have h1 : (a.val + (a.val + c - b.val) % c * (c - 1)) % c =
      (a.val + (a.val + c - b.val) * (c - 1)) % c := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1]
  have h3 : a.val + (a.val + c - b.val) * (c - 1) = b.val + (a.val + c - b.val - 1) * c := by
    have := a.isLt; have := b.isLt
    zify [show b.val ≤ a.val + c by omega, hc, show 1 ≤ a.val + c - b.val by omega]
    ring
  rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

private lemma cyclicNext_reach {c : ℕ} (a b : Fin c) :
    ∃ k : ℕ, cyclicNext^[k] a = b := by
  refine ⟨(b.val + c - a.val) % c, ?_⟩
  have hiter : ∀ t : ℕ, ∀ x : Fin c, (cyclicNext^[t] x).val = (x.val + t) % c := by
    intro t
    induction t with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', cyclicNext_val, ih, Nat.mod_add_mod, add_assoc]
  apply Fin.ext
  rw [hiter, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + (b.val + c - a.val) = b.val + c := by have := a.isLt; omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

/-- On a finite cycle `(Fin c, step)` where `step` is transitive and `φ : Fin c → ℤ` vanishes at
`i₀` yet takes a positive value somewhere, there exists a global maximizer `m` whose
`step`-successor has strictly smaller value. -/
private lemma exists_max_step_lt {c : ℕ} (step : Fin c → Fin c)
    (hreach : ∀ a b : Fin c, ∃ k : ℕ, step^[k] a = b)
    (φ : Fin c → ℤ) (i₀ : Fin c) (hi₀ : φ i₀ = 0)
    (hpos : ∃ j : Fin c, 0 < φ j) :
    ∃ m : Fin c, (∀ j : Fin c, φ j ≤ φ m) ∧ φ (step m) < φ m := by
  have hfin_ne : (Finset.univ : Finset (Fin c)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨m₀, _, hm₀_max⟩ := Finset.exists_max_image Finset.univ φ hfin_ne
  obtain ⟨j₀, hj₀⟩ := hpos
  have hm₀_pos : 0 < φ m₀ := lt_of_lt_of_le hj₀ (hm₀_max j₀ (Finset.mem_univ _))
  by_contra hall
  push Not at hall
  have hstep_eq : ∀ k : ℕ, φ (step^[k] m₀) = φ m₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hle : φ (step^[k] m₀) ≤ φ (step (step^[k] m₀)) :=
        hall _ fun j ↦ by rw [ih]; exact hm₀_max j (Finset.mem_univ j)
      rw [ih] at hle
      exact le_antisymm (hm₀_max _ (Finset.mem_univ _)) hle
  obtain ⟨k, hk⟩ := hreach m₀ i₀
  have heq := hstep_eq k
  rw [hk, hi₀] at heq
  omega

/-- Every smooth complete planar fan with `c ≥ 4` rays either contains a `(-1)`-ray
(`divisorSelfInt r k = -1`) or contains an opposite-ray pair `r (i + 2) = -r i`. -/
private lemma exists_neg_one_or_four_opposite {c : ℕ} (hc : 4 ≤ c)
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) :
    (∃ k : Fin c, divisorSelfInt r k = -1) ∨
      (∃ i : Fin c, r (cyclicNext (cyclicNext i)) = -r i) := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨hno1, hnoop⟩
  -- Step 1: Rule out self-intersection `0`, since `r (k - 1) + r (k + 1) = 0` gives opposite rays.
  have hd_ne_zero : ∀ k : Fin c, divisorSelfInt r k ≠ 0 := by
    intro k hk0
    have hrel := h.prev_add_next_eq_neg_selfInt_smul k
    rw [hk0, neg_zero, zero_smul] at hrel
    refine hnoop (cyclicPrev k) ?_
    rw [cyclicNext_cyclicPrev]
    ext t
    have ht := congrFun hrel t
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at ht ⊢
    linarith
  -- Step 2: Using extremal determinants `det(r i₀, r j)` and `-det(r i₀, r j)`, show every ray
  -- has self-intersection `1`.
  have hd_eq_one : ∀ i0 : Fin c, divisorSelfInt r (cyclicNext i0) = 1 := by
    intro i0
    let f : Fin c → ℤ := fun i ↦ finTwoDet (r i0) (r i)
    have hfi0 : f i0 = 0 := finTwoDet_self (r i0)
    have hpos_m : ∃ j : Fin c, 0 < f j :=
      ⟨cyclicNext i0, by dsimp only [f]; rw [h.det_eq_one i0]; norm_num⟩
    have hpos_n : ∃ j : Fin c, 0 < -f j := by
      refine ⟨cyclicPrev i0, ?_⟩
      dsimp only [f]
      have hprev : finTwoDet (r (cyclicPrev i0)) (r i0) = 1 := by
        have := h.det_eq_one (cyclicPrev i0); rwa [cyclicNext_cyclicPrev] at this
      rw [finTwoDet_swap (r (cyclicPrev i0)) (r i0), hprev]
      norm_num
    obtain ⟨m, hm_max, hm_prev_lt⟩ :=
      exists_max_step_lt cyclicPrev (cyclicPrev_reach (by omega)) f i0 hfi0 hpos_m
    obtain ⟨n, hn_max, hn_next_lt⟩ :=
      exists_max_step_lt cyclicNext cyclicNext_reach (fun i ↦ -f i) i0
        (by simp [hfi0]) hpos_n
    let M : ℤ := f m
    let N : ℤ := -f n
    have hM_ge : 1 ≤ M := by
      have h1 := hm_max (cyclicNext i0)
      dsimp only [M, f] at h1 ⊢
      rw [h.det_eq_one i0] at h1; exact h1
    have hN_ge : 1 ≤ N := by
      have h1 := hn_max (cyclicPrev i0)
      dsimp only [N, f] at h1 ⊢
      have hprev : finTwoDet (r (cyclicPrev i0)) (r i0) = 1 := by
        have := h.det_eq_one (cyclicPrev i0); rwa [cyclicNext_cyclicPrev] at this
      rw [finTwoDet_swap (r (cyclicPrev i0)) (r i0), hprev] at h1
      linarith
    have hm_rel : f (cyclicPrev m) + f (cyclicNext m) = (-divisorSelfInt r m) * M := by
      have hrel := h.prev_add_next_eq_neg_selfInt_smul m
      have hdet := congrArg (finTwoDet (r i0)) hrel
      rw [finTwoDet_add_right, finTwoDet_smul_right] at hdet
      simpa only [f, M] using hdet
    have hdm_ge : 1 ≤ divisorSelfInt r m := by
      have hm_next_le : f (cyclicNext m) ≤ M := hm_max (cyclicNext m)
      have hle1 : -divisorSelfInt r m ≤ 1 := by
        nlinarith [show (-divisorSelfInt r m) * M < 2 * M by linarith]
      have hne1 : divisorSelfInt r m ≠ -1 := hno1 m
      have hne0 : divisorSelfInt r m ≠ 0 := hd_ne_zero m
      omega
    have hm_prev_nonneg : 0 ≤ f (cyclicPrev m) := by
      by_contra hneg
      push Not at hneg
      have hdetR : 0 < finTwoDet (intCastVec (r (cyclicPrev m))) (intCastVec (r m)) := by
        rw [finTwoDet_intCastVec]
        have h1 := h.det_eq_one (cyclicPrev m)
        rw [cyclicNext_cyclicPrev] at h1
        rw [h1]; norm_num
      have hmem : intCastVec (r i0) ∈ planarCyclicMaxCone r (cyclicPrev m) := by
        rw [planarCyclicMaxCone_def, cyclicNext_cyclicPrev, mem_planarTwoRayCone_iff_det hdetR,
          finTwoDet_intCastVec, finTwoDet_intCastVec]
        refine ⟨?_, ?_⟩
        · rw [finTwoDet_swap (r i0) (r (cyclicPrev m))]
          exact_mod_cast (by linarith : (0 : ℤ) ≤ -f (cyclicPrev m))
        · exact_mod_cast (by linarith : (0 : ℤ) ≤ M)
      by_cases h1 : i0 = cyclicPrev m
      · rw [← h1, hfi0] at hneg; omega
      · by_cases h2 : i0 = m
        · have hm_pos : 0 < f m := hM_ge
          rw [← h2, hfi0] at hm_pos; omega
        · exact h.1.notMem_cone_of_ne h1 (by rwa [cyclicNext_cyclicPrev]) hmem
    have hn_rel : (-f (cyclicPrev n)) + (-f (cyclicNext n)) = (-divisorSelfInt r n) * N := by
      have hrel := h.prev_add_next_eq_neg_selfInt_smul n
      have hdet := congrArg (finTwoDet (r i0)) hrel
      rw [finTwoDet_add_right, finTwoDet_smul_right] at hdet
      change f (cyclicPrev n) + f (cyclicNext n) = (-divisorSelfInt r n) * f n at hdet
      have hfn : f n = -N := by dsimp only [N]; ring
      rw [hfn] at hdet; linarith
    have hdn_ge : 1 ≤ divisorSelfInt r n := by
      have hn_prev_le : -f (cyclicPrev n) ≤ N := hn_max (cyclicPrev n)
      have hle1 : -divisorSelfInt r n ≤ 1 := by
        nlinarith [show (-divisorSelfInt r n) * N < 2 * N by linarith]
      have hne1 : divisorSelfInt r n ≠ -1 := hno1 n
      have hne0 : divisorSelfInt r n ≠ 0 := hd_ne_zero n
      omega
    have hn_next_nonneg : 0 ≤ -f (cyclicNext n) := by
      by_contra hneg
      push Not at hneg
      have hdetR : 0 < finTwoDet (intCastVec (r n)) (intCastVec (r (cyclicNext n))) := by
        rw [finTwoDet_intCastVec, h.det_eq_one n]; norm_num
      have hmem : intCastVec (r i0) ∈ planarCyclicMaxCone r n := by
        rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetR,
          finTwoDet_intCastVec, finTwoDet_intCastVec]
        refine ⟨?_, ?_⟩
        · rw [finTwoDet_swap (r i0) (r n)]
          exact_mod_cast (by linarith : (0 : ℤ) ≤ N)
        · exact_mod_cast (by linarith : (0 : ℤ) ≤ f (cyclicNext n))
      by_cases h1 : i0 = n
      · have hn_pos : 0 < -f n := hN_ge
        rw [← h1, hfi0] at hn_pos; omega
      · by_cases h2 : i0 = cyclicNext n
        · rw [← h2, hfi0] at hneg; omega
        · exact h.1.notMem_cone_of_ne h1 h2 hmem
    have hm_next_ge : -N ≤ f (cyclicNext m) := by
      have h1 := hn_max (cyclicNext m); dsimp only [N] at h1 ⊢; linarith
    have hn_prev_ge : -M ≤ -f (cyclicPrev n) := by
      have h1 := hm_max (cyclicPrev n); dsimp only [M] at h1 ⊢; linarith
    have hMN : M = N := le_antisymm (by nlinarith) (by nlinarith)
    have hm_prev_zero : f (cyclicPrev m) = 0 := by nlinarith [hMN]
    have hdm_eq_one : divisorSelfInt r m = 1 := by nlinarith [hMN]
    have hpm_eq_i0 : cyclicPrev m = i0 := by
      have hdet_pm_m : finTwoDet (r (cyclicPrev m)) (r m) = 1 := by
        have := h.det_eq_one (cyclicPrev m); rwa [cyclicNext_cyclicPrev] at this
      have hexp := finTwoDet_basis_eq hdet_pm_m (w := r i0)
      have hm_prev_zero' : finTwoDet (r i0) (r (cyclicPrev m)) = 0 := hm_prev_zero
      rw [finTwoDet_swap (r i0) (r (cyclicPrev m)), hm_prev_zero', neg_zero, zero_smul,
        add_zero] at hexp
      have hprim_i0 := h.1.isPrimitive i0
      have hprim_pm := h.1.isPrimitive (cyclicPrev m)
      have hreq : r i0 = r (cyclicPrev m) :=
        hprim_i0.eq_of_pos_zsmul_eq hprim_pm zero_lt_one (by linarith : (0 : ℤ) < M)
          (by simpa [one_smul, M] using hexp)
      exact (h.1.injective hreq).symm
    have hm_eq_next : m = cyclicNext i0 := by rw [← hpm_eq_i0, cyclicNext_cyclicPrev]
    rwa [← hm_eq_next]
  -- Step 3: All self-intersections `1` force `r (i₀ + 2) = r (i₀ - 1)`, contradicting `c ≥ 4`.
  have hd_all : ∀ i : Fin c, divisorSelfInt r i = 1 := fun i ↦ by
    have := hd_eq_one (cyclicPrev i); rwa [cyclicNext_cyclicPrev] at this
  let i0 : Fin c := ⟨0, by omega⟩
  have h1 := h.prev_add_next_eq_neg_selfInt_smul i0
  have h2 := h.prev_add_next_eq_neg_selfInt_smul (cyclicNext i0)
  rw [hd_all i0] at h1
  rw [hd_all (cyclicNext i0), cyclicPrev_cyclicNext] at h2
  have heq_r : r (cyclicNext (cyclicNext i0)) = r (cyclicPrev i0) := by
    ext t
    have ht1 := congrFun h1 t
    have ht2 := congrFun h2 t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht1 ht2
    linarith
  have heq_idx : cyclicNext (cyclicNext i0) = cyclicPrev i0 := h.1.injective heq_r
  have h3 := congrArg Fin.val (congrArg cyclicNext heq_idx)
  rw [cyclicNext_cyclicPrev] at h3
  simp only [cyclicNext_val, i0] at h3
  rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < c), Nat.mod_eq_of_lt (by omega : 1 + 1 < c),
    Nat.mod_eq_of_lt (by omega : 2 + 1 < c)] at h3
  omega

private lemma sum_three_add_divisorSelfInt_four_opposite {r : Fin 4 → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) {i : Fin 4} (hi : r (cyclicNext (cyclicNext i)) = -r i) :
    ∑ k : Fin 4, (3 + divisorSelfInt r k) = 12 := by
  let i1 := cyclicNext i
  let i2 := cyclicNext i1
  let i3 := cyclicNext i2
  have hi3_next : cyclicNext i3 = i := by
    ext; simp only [i3, i2, i1, cyclicNext_val]; omega
  have hprev_i : cyclicPrev i = i3 := by rw [← hi3_next, cyclicPrev_cyclicNext]
  have hprev_i1 : cyclicPrev i1 = i := cyclicPrev_cyclicNext i
  have hprev_i2 : cyclicPrev i2 = i1 := cyclicPrev_cyclicNext i1
  have hprev_i3 : cyclicPrev i3 = i2 := cyclicPrev_cyclicNext i2
  have hd1 : divisorSelfInt r i1 = 0 := by
    rw [divisorSelfInt_apply, hprev_i1]
    change -finTwoDet (r i) (r i2) = 0
    rw [show i2 = cyclicNext (cyclicNext i) from rfl, hi, finTwoDet_neg_right, finTwoDet_self,
      neg_zero, neg_zero]
  have hd3 : divisorSelfInt r i3 = 0 := by
    rw [divisorSelfInt_apply, hprev_i3, hi3_next]
    rw [show i2 = cyclicNext (cyclicNext i) from rfl, hi, finTwoDet_neg_left, finTwoDet_self,
      neg_zero, neg_zero]
  have hsum_02 : divisorSelfInt r i + divisorSelfInt r i2 = 0 := by
    have hrel0 := h.prev_add_next_eq_neg_selfInt_smul i
    have hrel2 := h.prev_add_next_eq_neg_selfInt_smul i2
    rw [hprev_i] at hrel0
    rw [hprev_i2] at hrel2
    change r i3 + r i1 = (-divisorSelfInt r i) • r i at hrel0
    change r i1 + r i3 = (-divisorSelfInt r i2) • r i2 at hrel2
    rw [show i2 = cyclicNext (cyclicNext i) from rfl, hi, smul_neg, neg_smul, neg_neg] at hrel2
    have hsmul_eq : (-divisorSelfInt r i) • r i = divisorSelfInt r i2 • r i := by
      calc (-divisorSelfInt r i) • r i = r i3 + r i1 := hrel0.symm
        _ = r i1 + r i3 := add_comm _ _
        _ = divisorSelfInt r i2 • r i := hrel2
    have hdet := congrArg (fun z ↦ finTwoDet z (r i1)) hsmul_eq
    rw [finTwoDet_smul_left, finTwoDet_smul_left, show i1 = cyclicNext i from rfl,
      h.det_eq_one i, mul_one, mul_one] at hdet
    linarith
  have hsum_eq : ∑ k : Fin 4, (3 + divisorSelfInt r k) =
      (3 + divisorSelfInt r i) + (3 + divisorSelfInt r i1) +
        (3 + divisorSelfInt r i2) + (3 + divisorSelfInt r i3) := by
    have hcyc4 : ∀ a : Fin 4, ∀ f : Fin 4 → ℤ,
        ∑ k : Fin 4, f k =
          f a + f (cyclicNext a) + f (cyclicNext (cyclicNext a)) +
            f (cyclicNext (cyclicNext (cyclicNext a))) := by
      intro a f
      rw [Fin.sum_univ_four]
      have h0 : cyclicNext (0 : Fin 4) = 1 := Fin.ext (by simp [cyclicNext_val])
      have h1 : cyclicNext (1 : Fin 4) = 2 := Fin.ext (by simp [cyclicNext_val])
      have h2 : cyclicNext (2 : Fin 4) = 3 := Fin.ext (by simp [cyclicNext_val])
      have h3 : cyclicNext (3 : Fin 4) = 0 := Fin.ext (by simp [cyclicNext_val])
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
      · rw [h0, h1, h2]
      · rw [h1, h2, h3]; ring
      · rw [h2, h3, h0]; ring
      · rw [h3, h0, h1]; ring
    exact hcyc4 i (fun k ↦ 3 + divisorSelfInt r k)
  linarith

/-- If a smooth complete planar fan with `c ≥ 5` rays has two rays `i` and `i + 2` satisfying
`r (i + 2) = -r i`, then there exists a `(-1)`-ray. -/
private lemma exists_neg_one_of_five_le_and_opposite {c : ℕ} (hc : 5 ≤ c)
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r)
    {i0 : Fin c} (hi0 : r (cyclicNext (cyclicNext i0)) = -r i0) :
    ∃ k : Fin c, divisorSelfInt r k = -1 := by
  by_contra hno1
  push Not at hno1
  -- Step 1: Classify the sign and zero set of `g j = det(r j, r i₀)` relative to the opposite pair
  -- `r i₀`, `r (i₀ + 2) = -r i₀`.
  let g : Fin c → ℤ := fun j ↦ finTwoDet (r j) (r i0)
  have hgi0 : g i0 = 0 := finTwoDet_self (r i0)
  have hgi1 : g (cyclicNext i0) = -1 := by
    dsimp only [g]; rw [finTwoDet_swap, h.det_eq_one i0]
  have hgi2 : g (cyclicNext (cyclicNext i0)) = 0 := by
    dsimp only [g]; rw [hi0, finTwoDet_neg_left, finTwoDet_self, neg_zero]
  have hneg_unique : ∀ j : Fin c, g j < 0 → j = cyclicNext i0 := by
    intro j hj
    have hdet01 : 0 < finTwoDet (intCastVec (r i0)) (intCastVec (r (cyclicNext i0))) := by
      rw [finTwoDet_intCastVec, h.det_eq_one i0]; norm_num
    have hdet12 : 0 < finTwoDet (intCastVec (r (cyclicNext i0)))
        (intCastVec (r (cyclicNext (cyclicNext i0)))) := by
      rw [finTwoDet_intCastVec, h.det_eq_one (cyclicNext i0)]; norm_num
    by_cases hsign : 0 ≤ finTwoDet (r j) (r (cyclicNext i0))
    · have hmem : intCastVec (r j) ∈ planarCyclicMaxCone r i0 := by
        rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdet01,
          finTwoDet_intCastVec, finTwoDet_intCastVec]
        refine ⟨?_, Int.cast_nonneg hsign⟩
        rw [finTwoDet_swap (r j) (r i0)]
        exact_mod_cast (by linarith : (0 : ℤ) ≤ -g j)
      by_contra hne
      have hne0 : j ≠ i0 := fun heq ↦ by rw [heq, hgi0] at hj; omega
      exact h.1.notMem_cone_of_ne hne0 hne hmem
    · push Not at hsign
      have hmem : intCastVec (r j) ∈ planarCyclicMaxCone r (cyclicNext i0) := by
        rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdet12,
          finTwoDet_intCastVec, finTwoDet_intCastVec]
        refine ⟨?_, ?_⟩
        · rw [finTwoDet_swap (r j) (r (cyclicNext i0))]
          exact_mod_cast (by linarith : (0 : ℤ) ≤ -finTwoDet (r j) (r (cyclicNext i0)))
        · rw [hi0, finTwoDet_neg_right]
          exact_mod_cast (by linarith : (0 : ℤ) ≤ -g j)
      by_contra hne
      have hne2 : j ≠ cyclicNext (cyclicNext i0) := fun heq ↦ by rw [heq, hgi2] at hj; omega
      exact h.1.notMem_cone_of_ne hne hne2 hmem
  have hzero_cases : ∀ j : Fin c, g j = 0 → j = i0 ∨ j = cyclicNext (cyclicNext i0) := by
    intro j hj
    have hdet01 : finTwoDet (r i0) (r (cyclicNext i0)) = 1 := h.det_eq_one i0
    have hexp := finTwoDet_basis_eq hdet01 (w := r j)
    have hj' : finTwoDet (r j) (r i0) = 0 := hj
    rw [finTwoDet_swap (r j) (r i0), hj', neg_zero, zero_smul, add_zero] at hexp
    let t : ℤ := finTwoDet (r j) (r (cyclicNext i0))
    have ht : r j = t • r i0 := hexp
    have hprim_j := h.1.isPrimitive j
    have hprim_0 := h.1.isPrimitive i0
    rcases lt_trichotomy t 0 with hlt | heq0 | hgt
    · have hreq : r j = -r i0 := by
        have hneg : r j = (-t) • (-r i0) := by rw [ht, smul_neg, neg_smul, neg_neg]
        exact hprim_j.eq_of_pos_zsmul_eq hprim_0.neg zero_lt_one (neg_pos.mpr hlt)
          (by simpa [one_smul] using hneg)
      exact Or.inr (h.1.injective (hreq.trans hi0.symm))
    · rw [heq0, zero_smul] at ht; exact (hprim_j.ne_zero ht).elim
    · have hreq : r j = r i0 :=
        hprim_j.eq_of_pos_zsmul_eq hprim_0 zero_lt_one hgt (by simpa [one_smul] using ht)
      exact Or.inl (h.1.injective hreq)
  -- Step 2: Take a maximizer `m` of `g` with `g (m - 1) < g m`; assuming no `(-1)`-ray forces
  -- `m - 1 = i₀ + 2` and `m + 1 = i₀`, contradicting `c ≥ 5`.
  have hpos_g : ∃ j : Fin c, 0 < g j := by
    refine ⟨cyclicPrev i0, ?_⟩
    have := h.det_eq_one (cyclicPrev i0)
    rw [cyclicNext_cyclicPrev] at this
    dsimp only [g]; rw [this]; norm_num
  obtain ⟨m, hm_max, hm_prev_lt⟩ :=
    exists_max_step_lt cyclicPrev (cyclicPrev_reach (by omega)) g i0 hgi0 hpos_g
  let M : ℤ := g m
  have hM_ge : 1 ≤ M := by
    have h1 := hm_max (cyclicPrev i0)
    have hprev : g (cyclicPrev i0) = 1 := by
      have := h.det_eq_one (cyclicPrev i0); rwa [cyclicNext_cyclicPrev] at this
    linarith
  have hgm_pos : 0 < g m := hM_ge
  have hm_rel : g (cyclicPrev m) + g (cyclicNext m) = (-divisorSelfInt r m) * M := by
    have hrel := h.prev_add_next_eq_neg_selfInt_smul m
    have hdet := congrArg (fun z ↦ finTwoDet z (r i0)) hrel
    rw [finTwoDet_add_left, finTwoDet_smul_left] at hdet
    simpa only [g, M] using hdet
  have hdm_nonneg : 0 ≤ divisorSelfInt r m := by
    have hm_next_le : g (cyclicNext m) ≤ M := hm_max (cyclicNext m)
    have hle1 : -divisorSelfInt r m ≤ 1 := by
      nlinarith [show (-divisorSelfInt r m) * M < 2 * M by linarith]
    have hne1 : divisorSelfInt r m ≠ -1 := hno1 m
    omega
  have hm_prev_nn : 0 ≤ g (cyclicPrev m) := by
    by_contra hlt; push Not at hlt
    have heq := hneg_unique _ hlt
    have hm2 : m = cyclicNext (cyclicNext i0) := by
      rw [← cyclicNext_cyclicPrev m, heq]
    rw [hm2, hgi2] at hgm_pos; omega
  have hm_next_nn : 0 ≤ g (cyclicNext m) := by
    by_contra hlt; push Not at hlt
    have heq := hneg_unique _ hlt
    have hm0 : m = i0 := by
      rw [← cyclicPrev_cyclicNext m, heq, cyclicPrev_cyclicNext]
    rw [hm0, hgi0] at hgm_pos; omega
  have hsum_le : g (cyclicPrev m) + g (cyclicNext m) ≤ 0 := by nlinarith
  have hm_prev_zero : g (cyclicPrev m) = 0 := by linarith
  have hm_next_zero : g (cyclicNext m) = 0 := by linarith
  have hpm_eq : cyclicPrev m = cyclicNext (cyclicNext i0) := by
    rcases hzero_cases _ hm_prev_zero with h1 | h2
    · have hm1 : m = cyclicNext i0 := by rw [← cyclicNext_cyclicPrev m, h1]
      rw [hm1, hgi1] at hgm_pos; omega
    · exact h2
  have hnm_eq : cyclicNext m = i0 := by
    rcases hzero_cases _ hm_next_zero with h1 | h2
    · exact h1
    · have hm1 : m = cyclicNext i0 := by
        rw [← cyclicPrev_cyclicNext m, h2, cyclicPrev_cyclicNext]
      rw [hm1, hgi1] at hgm_pos; omega
  have hstep : cyclicNext (cyclicNext (cyclicNext (cyclicNext i0))) = i0 := by
    rw [← hpm_eq, cyclicNext_cyclicPrev, hnm_eq]
  have hval := congrArg Fin.val hstep
  simp only [cyclicNext_val] at hval
  have h4 : (((((i0.val + 1) % c + 1) % c + 1) % c + 1) % c) = (i0.val + 4) % c := by
    simp only [Nat.mod_add_mod]
  rw [h4] at hval
  have hi0_lt := i0.isLt
  by_cases hlt : i0.val + 4 < c
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show i0.val + 4 = (i0.val + 4 - c) + c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- **The number-12 theorem for smooth complete planar toric fans** (Poonen–Rodriguez-Villegas,
Subsection 8.1): for every smooth complete planar fan ray system `r : Fin c → (Fin 2 → ℤ)`,
`∑ i : Fin c, (3 + divisorSelfInt r i) = 12`.
Equivalently, writing `a_i = -divisorSelfInt r i` for the unique integer satisfying
`r (cyclicPrev i) + r (cyclicNext i) = a_i • r i`, one has `∑ i : Fin c, (3 - a_i) = 12`. -/
theorem IsSmoothPlanarFanRays.sum_three_add_divisorSelfInt_eq_twelve {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) :
    ∑ i : Fin c, (3 + divisorSelfInt r i) = 12 := by
  induction c with
  | zero => have := h.1.1; omega
  | succ c ih =>
    rcases lt_or_eq_of_le (show 3 ≤ c + 1 from h.1.1) with hgt | heq
    · rcases eq_or_lt_of_le (show 4 ≤ c + 1 by omega) with hc4 | hc5
      · rcases exists_neg_one_or_four_opposite (by omega) h with ⟨k, hk⟩ | ⟨i, hi⟩
        · rw [← sum_three_add_divisorSelfInt_deleteSmoothRay (by omega) h k hk]
          exact ih (isSmoothPlanarFanRays_deleteSmoothRay (by omega) h k hk)
        · obtain rfl : c = 3 := by omega
          exact sum_three_add_divisorSelfInt_four_opposite h hi
      · have hex : ∃ k : Fin (c + 1), divisorSelfInt r k = -1 := by
          rcases exists_neg_one_or_four_opposite (by omega) h with h1 | ⟨i, hi⟩
          · exact h1
          · exact exists_neg_one_of_five_le_and_opposite (by omega) h hi
        obtain ⟨k, hk⟩ := hex
        rw [← sum_three_add_divisorSelfInt_deleteSmoothRay (by omega) h k hk]
        exact ih (isSmoothPlanarFanRays_deleteSmoothRay (by omega) h k hk)
    · obtain rfl : c = 2 := by omega
      exact sum_three_add_divisorSelfInt_three h

/-- Equivalent form of the number-12 identity:
`∑ i : Fin c, (2 + divisorSelfInt r i) = 12 - (c : ℤ)`. -/
theorem IsSmoothPlanarFanRays.sum_two_add_divisorSelfInt_eq_twelve_sub_card {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) :
    ∑ i : Fin c, (2 + divisorSelfInt r i) = 12 - (c : ℤ) := by
  have h12 := IsSmoothPlanarFanRays.sum_three_add_divisorSelfInt_eq_twelve h
  have hsplit : ∑ i : Fin c, (3 + divisorSelfInt r i) =
      (c : ℤ) + ∑ i : Fin c, (2 + divisorSelfInt r i) := by
    have : ∀ i : Fin c, 3 + divisorSelfInt r i = 1 + (2 + divisorSelfInt r i) := fun _ ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  linarith

/-- **Closed dual edge chain determinant identity** for smooth complete planar toric fans:
`∑ i : Fin c, finTwoDet (smoothConeDual r (cyclicPrev i)) (smoothConeDual r i) = 12 - (c : ℤ)`. -/
theorem IsSmoothPlanarFanRays.sum_det_smoothConeDual_eq {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) :
    ∑ i : Fin c, finTwoDet (smoothConeDual r (cyclicPrev i)) (smoothConeDual r i) =
      12 - (c : ℤ) := by
  simp_rw [IsSmoothPlanarFanRays.det_smoothConeDual_prev_self h]
  exact IsSmoothPlanarFanRays.sum_two_add_divisorSelfInt_eq_twelve_sub_card h

/-- Concrete verification of the number-12 identity on `ℙ²` (`3` rays, self-intersections
`(1, 1, 1)`). -/
theorem sum_three_add_divisorSelfInt_stdProjPlane :
    ∑ i : Fin 3, (3 + divisorSelfInt stdProjPlaneRays i) = 12 :=
  IsSmoothPlanarFanRays.sum_three_add_divisorSelfInt_eq_twelve
    isSemiFanoPlanarFanRays_stdProjPlane.isSmoothPlanarFanRays

/-- Concrete verification of the number-12 identity on every Hirzebruch fan `𝔽_a` (`4` rays,
self-intersections `(0, -a, 0, a)`). -/
theorem sum_three_add_divisorSelfInt_hirzebruchRays (a : ℤ) :
    ∑ i : Fin 4, (3 + divisorSelfInt (hirzebruchRays a) i) = 12 :=
  IsSmoothPlanarFanRays.sum_three_add_divisorSelfInt_eq_twelve
    (isSmoothPlanarFanRays_hirzebruchRays a)

end SmoothFanTwelve

end PaperLib.Toric
