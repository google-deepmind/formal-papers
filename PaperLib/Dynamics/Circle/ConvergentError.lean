/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.Ostrowski
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Data.Nat.Fib.Basic
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Continued-Fraction Convergent Errors, Sharp Nearest-Integer Bridges, and Denominator Growth

This module bridges `Dynamics.cfIter`, `Dynamics.cfPartQuot`, `Dynamics.cfPartQuotNat`, and
`Dynamics.convDen` (`PaperLib.Dynamics.Circle.Ostrowski`) to `Real.partialQuotient`,
`Real.convergent`, `Real.distInt`, `TauCeti.BadlyApproximable`, and Lagrange's best-approximation
bounds, establishing linear-form error recurrences, sharp nearest-integer bridges with boundary
counterexamples at `2 - √2`, Fibonacci and geometric denominator growth bounds, and irrational
fractional-part helpers.

## Main declarations

- `PaperLib.Dynamics.convNum`, `PaperLib.Dynamics.convNumPred`,
  `PaperLib.Dynamics.convNum_eq_num_convergent`,
  `PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient`,
  `PaperLib.Dynamics.convNumPred_mul_convDen_sub`:
  convergent numerators, partial-quotient bridge, and unimodular determinant.
- `PaperLib.Dynamics.badlyApproximable_iff_exists_cfPartQuot_bound`,
  `PaperLib.Dynamics.badlyApproximable_iff_exists_int_cfPartQuot_bound`,
  `PaperLib.Dynamics.exists_cfPartQuotNat_bound_of_badlyApproximable`,
  `PaperLib.Real.distInt_eq_abs_sub_int_of_le_half`, `PaperLib.Irrational.distInt_pos`:
  bad approximability and nearest-integer helpers.
- `PaperLib.Dynamics.cfApproxDist`, `PaperLib.Dynamics.cfApproxDistPred`,
  `PaperLib.Dynamics.cfApproxDist_eq_one_div`,
  `PaperLib.Dynamics.cfApproxDist_eq_neg_one_pow_mul`,
  `PaperLib.Dynamics.cfApproxDist_succ_add_mul_eq`,
  `PaperLib.Dynamics.one_div_convDen_add_lt_cfApproxDist`,
  `PaperLib.Dynamics.cfApproxDist_lt_one_div_convDen`,
  `PaperLib.Dynamics.cfApproxDist_le_distInt_of_lt`: unconditional linear-form error API.
- `PaperLib.Dynamics.distInt_convDen_eq_cfApproxDist`,
  `PaperLib.Dynamics.distInt_convDen_succ_lt`,
  `PaperLib.Dynamics.one_div_add_le_distInt_convDen`,
  `PaperLib.Dynamics.distInt_convDen_succ_add_mul_eq`,
  `PaperLib.Dynamics.twoSubSqrtTwo`: sharp `Real.distInt` bridge and boundary counterexample
  witness.
- `PaperLib.Dynamics.convDen_mono`, `PaperLib.Dynamics.two_pow_mul_convDen_le`,
  `PaperLib.Dynamics.fib_mul_convDen_le`, `PaperLib.Dynamics.convDen_add_le_pow_mul`,
  `PaperLib.Dynamics.convDen_lt_add_of_two_le`,
  `PaperLib.Dynamics.convDen_add_mul_strictMono`, `PaperLib.Dynamics.fract_intCast_mul_ne_of_ne`:
  denominator growth estimates and irrational fractional-part helpers.

## References

* J. Beck, W. W. L. Chen, *Generalization of a density theorem of Khinchin and diophantine
  approximation*, arXiv:2104.09089 (2021) (source licensed under CC BY 4.0).
-/

public section

open GenContFract
open GenContFract (of)

namespace PaperLib.Real

open _root_.Real

/-- If `|y - m| ≤ 1 / 2` for an integer `m : ℤ`, then `Real.distInt y = |y - m|`. -/
theorem distInt_eq_abs_sub_int_of_le_half {y : ℝ} {m : ℤ} (h : |y - m| ≤ 1 / 2) :
    distInt y = |y - m| := by
  refine le_antisymm (distInt_le_abs_sub_int y m) ?_
  obtain ⟨n, hn⟩ := exists_int_distInt_eq y
  rw [hn]
  rcases eq_or_ne n m with rfl | hne
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(n - m : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have htri : |(n : ℝ) - m| ≤ |y - m| + |y - n| := by
      rw [show (n : ℝ) - m = (y - m) - (y - n) by ring]; exact abs_sub _ _
    push_cast at h1; linarith

end PaperLib.Real

namespace PaperLib.Irrational

/-- Every irrational real number has strictly positive nearest-integer distance. -/
theorem distInt_pos {α : ℝ} (hα : Irrational α) : 0 < _root_.Real.distInt α :=
  (_root_.Real.distInt_nonneg α).lt_of_ne' fun h0 ↦
    let ⟨m, hm⟩ := _root_.Real.distInt_eq_zero_iff.mp h0; hα.ne_int m hm

end PaperLib.Irrational

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Bridges to `Real.partialQuotient`, `Real.convergent`, and `TauCeti.BadlyApproximable` -/

/-- For irrational `α : ℝ` and every `k : ℕ`, the `(k + 1)`-st natural partial quotient
`cfPartQuotNat α (k + 1)` equals `α.partialQuotient k`. -/
theorem cfPartQuotNat_succ_eq_partialQuotient {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfPartQuotNat α (k + 1) = α.partialQuotient k := by
  have hpd : (of α).partDens.get? k = some (cfPartQuot α (k + 1) : ℝ) :=
    partDen_eq_s_b (genContFract_of_s_get? hα k)
  rw [Real.partialQuotient_def, hpd]
  have h1 := one_le_cfPartQuot_succ hα k
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ cfPartQuot α (k + 1))
  rw [cfPartQuotNat_def, hn]; simp

/-- Continuant numerator `p_k(α) ∈ ℤ` of `α : ℝ`, satisfying `p_0 = a_0`, `p_1 = a_1 * a_0 + 1`,
and `p_{k+2} = a_{k+2} * p_{k+1} + p_k`. -/
@[expose] noncomputable def convNum (α : ℝ) : ℕ → ℤ
  | 0 => cfPartQuot α 0
  | 1 => cfPartQuot α 1 * cfPartQuot α 0 + 1
  | k + 2 => cfPartQuot α (k + 2) * convNum α (k + 1) + convNum α k

/-- Base value `p_0(α) = a_0(α) = ⌊α⌋` of the continuant numerator sequence. -/
@[simp, grind =]
theorem convNum_zero (α : ℝ) : convNum α 0 = cfPartQuot α 0 := rfl

/-- First value `p_1(α) = a_1(α) * a_0(α) + 1` of the continuant numerator sequence. -/
@[simp, grind =]
theorem convNum_one (α : ℝ) : convNum α 1 = cfPartQuot α 1 * cfPartQuot α 0 + 1 := rfl

/-- Two-step recurrence `p_{k+2}(α) = a_{k+2}(α) * p_{k+1}(α) + p_k(α)` for `convNum α`. -/
@[simp, grind =]
theorem convNum_add_two (α : ℝ) (k : ℕ) :
    convNum α (k + 2) = cfPartQuot α (k + 2) * convNum α (k + 1) + convNum α k := rfl

/-- Shifted continuant numerator `p_{k-1}(α) ∈ ℤ` of `α : ℝ`, with `p_{-1}(α) = 1` at `k = 0`. -/
@[expose] noncomputable def convNumPred (α : ℝ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => convNum α k

/-- Base value `p_{-1}(α) = 1` of the shifted continuant numerator sequence. -/
@[simp, grind =]
theorem convNumPred_zero (α : ℝ) : convNumPred α 0 = 1 := rfl

/-- Shift identity `convNumPred α (k + 1) = convNum α k`. -/
@[simp, grind =]
theorem convNumPred_succ (α : ℝ) (k : ℕ) : convNumPred α (k + 1) = convNum α k := rfl

/-- One-step numerator recurrence `p_{k+1}(α) = a_{k+1}(α) * p_k(α) + p_{k-1}(α)` for all `α : ℝ`
and `k : ℕ`. -/
theorem convNum_succ_eq (α : ℝ) (k : ℕ) :
    convNum α (k + 1) = cfPartQuot α (k + 1) * convNum α k + convNumPred α k := by
  cases k <;> rfl

/-- For irrational `α : ℝ` and every `k : ℕ`, `(GenContFract.of α).nums k` equals
`(convNum α k : ℝ)`. -/
theorem genContFract_of_nums_eq_convNum {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (of α).nums k = (convNum α k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [zeroth_num_eq_h, of_h_eq_floor]
    · rw [first_num_eq (genContFract_of_s_get? hα 0), of_h_eq_floor, convNum_one, cfPartQuot_zero]
      push_cast; ring
    · rw [nums_recurrence (genContFract_of_s_get? hα (k + 1)) (ih k (by omega))
          (ih (k + 1) (by omega)), convNum_add_two]
      dsimp only; push_cast; ring

/-- For irrational `α : ℝ` and every `k : ℕ`, `convNum α k` equals the reduced numerator
`(α.convergent k).num`. -/
theorem convNum_eq_num_convergent {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convNum α k = (α.convergent k).num := by
  have h := (genContFract_of_nums_eq_convNum hα k).symm.trans (Real.num_convergent α k).symm
  exact_mod_cast h

/-- Unimodular determinant identity `p_{k-1} * q_k - q_{k-1} * p_k = (-1)^k` for irrational `α` and
all `k : ℕ`. -/
theorem convNumPred_mul_convDen_sub {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convNumPred α k * (convDen α k : ℤ) - (convDenPred α k : ℤ) * convNum α k = (-1) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [convNumPred_succ, convDenPred_succ, convNum_eq_num_convergent hα k,
      convNum_eq_num_convergent hα (k + 1), ← den_convergent_eq_convDen hα k,
      ← den_convergent_eq_convDen hα (k + 1)]
    exact Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt k)

/-- Unshifted unimodular determinant identity `p_{k-1} * q_k - q_{k-1} * p_k = (-1)^k` for
irrational `α` and `1 ≤ k`. -/
theorem convNum_sub_mul_convDen {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    convNum α (k - 1) * (convDen α k : ℤ) - (convDen α (k - 1) : ℤ) * convNum α k = (-1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using convNumPred_mul_convDen_sub hα (m + 1)

/-- For `0 < α < 1` and every `k : ℕ`, the `(k + 1)`-st complete quotient of `α` equals the `k`-th
complete quotient of `1 / α`. -/
theorem cfIter_succ_eq_one_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    cfIter α (k + 1) = cfIter (1 / α) k := by
  rw [cfIter_succ_eq_cfIter_inv_fract, Int.fract_eq_self.mpr ⟨hα0.le, hα1⟩, one_div]

/-- For `0 < α < 1` and every `k : ℕ`, the `(k + 1)`-st integer partial quotient of `α` equals the
`k`-th integer partial quotient of `1 / α`. -/
theorem cfPartQuot_succ_eq_one_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    cfPartQuot α (k + 1) = cfPartQuot (1 / α) k := by
  rw [cfPartQuot_def, cfPartQuot_def, cfIter_succ_eq_one_div hα0 hα1 k]

/-- Characterization of `TauCeti.BadlyApproximable α` via a uniform upper bound on
`cfPartQuot α k` for `1 ≤ k`. -/
theorem badlyApproximable_iff_exists_cfPartQuot_bound {α : ℝ} :
    TauCeti.BadlyApproximable α ↔ Irrational α ∧ ∃ A : ℕ, ∀ k : ℕ, 1 ≤ k → cfPartQuot α k ≤ A := by
  rw [TauCeti.badlyApproximable_iff_hasBoundedPartialQuotients, Real.hasBoundedPartialQuotients_iff]
  refine and_congr_right fun hα ↦ ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun k hk ↦ ?_⟩, fun ⟨A, hA⟩ ↦ ⟨A, fun k ↦ ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 := one_le_cfPartQuot_succ hα m
    have hle : cfPartQuotNat α (m + 1) ≤ M := (cfPartQuotNat_succ_eq_partialQuotient hα m) ▸ hM m
    rw [cfPartQuotNat_def] at hle; omega
  · rw [← cfPartQuotNat_succ_eq_partialQuotient hα k, cfPartQuotNat_def]
    have := hA (k + 1) (Nat.succ_le_succ (Nat.zero_le k)); omega

/-- Characterization of `TauCeti.BadlyApproximable α` via a uniform integer upper bound on
`cfPartQuot α k` for all `k : ℕ`. -/
theorem badlyApproximable_iff_exists_int_cfPartQuot_bound {α : ℝ} :
    TauCeti.BadlyApproximable α ↔ Irrational α ∧ ∃ A : ℤ, ∀ k : ℕ, cfPartQuot α k ≤ A := by
  rw [badlyApproximable_iff_exists_cfPartQuot_bound]
  refine and_congr_right fun _ ↦ ⟨fun ⟨A, hA⟩ ↦ ⟨max (A : ℤ) (cfPartQuot α 0), fun k ↦ ?_⟩,
    fun ⟨A, hA⟩ ↦ ⟨A.toNat, fun k hk ↦ (hA k).trans (Int.self_le_toNat A)⟩⟩
  cases k with
  | zero => exact le_max_right _ _
  | succ m => exact (hA (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).trans (le_max_left _ _)

/-- Every badly approximable real number has uniformly bounded natural partial quotients
`cfPartQuotNat α k` for `1 ≤ k`. -/
theorem exists_cfPartQuotNat_bound_of_badlyApproximable {α : ℝ}
    (h : TauCeti.BadlyApproximable α) :
    ∃ A : ℕ, ∀ k : ℕ, 1 ≤ k → cfPartQuotNat α k ≤ A := by
  obtain ⟨_, A, hA⟩ := badlyApproximable_iff_exists_cfPartQuot_bound.mp h
  exact ⟨A, fun k hk ↦ by rw [cfPartQuotNat_def]; have := hA k hk; omega⟩

/-! ### Alternating ordering of convergents -/

private lemma of_convs_eq_convergent_real (α : ℝ) (n : ℕ) :
    (of α).convs n = (α.convergent n : ℝ) := Real.convs_eq_convergent α n

private lemma contsAux_b_eq_convDenPred {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ((of α).contsAux k).b = (convDenPred α k : ℝ) := by
  cases k with
  | zero => simp [zeroth_contAux_eq_one_zero]
  | succ k =>
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, genContFract_of_dens_eq_convDen hα k,
      convDenPred_succ]

private lemma intFractPair_stream_eq {α : ℝ} (hα : Irrational α) (k : ℕ) :
    IntFractPair.stream α k = some (IntFractPair.of (cfIter α k)) := by
  induction k with
  | zero => exact IntFractPair.stream_zero α
  | succ k ih =>
    have hfr_ne : (IntFractPair.of (cfIter α k)).fr ≠ 0 := fun h0 ↦ by
      obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
      exact irrational_cfIter hα k ⟨m, by simpa using hm⟩
    exact IntFractPair.stream_succ_of_some ih hfr_ne

private lemma cfIter_mul_convDen_add_pos {α : ℝ} (hα : Irrational α) (k : ℕ) :
    0 < cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := by
  have h1 : 0 < cfIter α (k + 1) := zero_lt_one.trans (one_lt_cfIter_succ hα k)
  have h2 : (0 : ℝ) < convDen α k := by exact_mod_cast one_le_convDen hα k
  positivity

private lemma cfPartQuotNat_succ_cast {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ((cfPartQuotNat α (k + 1) : ℕ) : ℝ) = (cfPartQuot α (k + 1) : ℝ) := by
  rw [cfPartQuotNat_def, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hα k])]

private lemma convDen_mul_sub_convNum_eq {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (convDen α k : ℝ) * α - (convNum α k : ℝ) =
      (-1 : ℝ) ^ k / (cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ)) := by
  have hsub := sub_convs_eq (intFractPair_stream_eq hα k)
  have hfr_ne : (IntFractPair.of (cfIter α k)).fr ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
    exact irrational_cfIter hα k ⟨m, by simpa using hm⟩
  simp only [hfr_ne, ↓reduceIte] at hsub
  have hB : ((of α).contsAux (k + 1)).b = (convDen α k : ℝ) := by
    rw [contsAux_b_eq_convDenPred hα (k + 1), convDenPred_succ]
  have hq_pos : (0 : ℝ) < convDen α k := by exact_mod_cast one_le_convDen hα k
  have hlin : (convDen α k : ℝ) * α - (convNum α k : ℝ) =
      (convDen α k : ℝ) * (α - (of α).convs k) := by
    rw [conv_eq_num_div_den, genContFract_of_nums_eq_convNum hα k,
      genContFract_of_dens_eq_convDen hα k, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
  rw [hlin, hsub, hB, contsAux_b_eq_convDenPred hα k]
  change (convDen α k : ℝ) *
      ((-1 : ℝ) ^ k /
        ((convDen α k : ℝ) * (cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ)))) = _
  have hden_pos := cfIter_mul_convDen_add_pos hα k
  field_simp

/-- For irrational `α` and every `k : ℕ`, the `(2k)`-th convergent is strictly below `α`. -/
theorem convergent_two_mul_lt_self {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (α.convergent (2 * k) : ℝ) < α := by
  have h := convDen_mul_sub_convNum_eq hα (2 * k)
  rw [pow_mul, neg_one_sq, one_pow] at h
  have hq : (0 : ℝ) < convDen α (2 * k) := by exact_mod_cast one_le_convDen hα (2 * k)
  have hpos : 0 < (convDen α (2 * k) : ℝ) * α - (convNum α (2 * k) : ℝ) :=
    h ▸ div_pos one_pos (cfIter_mul_convDen_add_pos hα (2 * k))
  rw [← of_convs_eq_convergent_real, conv_eq_num_div_den, genContFract_of_nums_eq_convNum hα,
    genContFract_of_dens_eq_convDen hα, div_lt_iff₀ hq]
  linarith

/-- For irrational `α` and every `k : ℕ`, `α` is strictly below the `(2k + 1)`-st convergent. -/
theorem lt_convergent_two_mul_add_one {α : ℝ} (hα : Irrational α) (k : ℕ) :
    α < (α.convergent (2 * k + 1) : ℝ) := by
  have h := convDen_mul_sub_convNum_eq hα (2 * k + 1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div] at h
  have hq : (0 : ℝ) < convDen α (2 * k + 1) := by exact_mod_cast one_le_convDen hα (2 * k + 1)
  have hneg : (convDen α (2 * k + 1) : ℝ) * α - (convNum α (2 * k + 1) : ℝ) < 0 :=
    h ▸ neg_neg_of_pos (div_pos one_pos (cfIter_mul_convDen_add_pos hα (2 * k + 1)))
  rw [← of_convs_eq_convergent_real, conv_eq_num_div_den, genContFract_of_nums_eq_convNum hα,
    genContFract_of_dens_eq_convDen hα, lt_div_iff₀ hq]
  linarith

private lemma convergent_add_two_sub {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent (n + 2) : ℝ) - (α.convergent n : ℝ) =
      (-1 : ℝ) ^ n * (cfPartQuot α (n + 2) : ℝ) /
        ((convDen α n : ℝ) * (convDen α (n + 2) : ℝ)) := by
  have hqn : (0 : ℝ) < convDen α n := by exact_mod_cast one_le_convDen hα n
  have hqn2 : (0 : ℝ) < convDen α (n + 2) := by exact_mod_cast one_le_convDen hα (n + 2)
  have hdet : (convNum α n : ℝ) * (convDen α (n + 1) : ℝ) -
      (convDen α n : ℝ) * (convNum α (n + 1) : ℝ) = (-1 : ℝ) ^ (n + 1) := by
    exact_mod_cast convNumPred_mul_convDen_sub hα (n + 1)
  have hnum2 : (convNum α (n + 2) : ℝ) =
      (cfPartQuot α (n + 2) : ℝ) * (convNum α (n + 1) : ℝ) + (convNum α n : ℝ) := by
    rw [convNum_add_two]; push_cast; ring
  have hden2 : (convDen α (n + 2) : ℝ) =
      (cfPartQuot α (n + 2) : ℝ) * (convDen α (n + 1) : ℝ) + (convDen α n : ℝ) := by
    rw [convDen_add_two]; push_cast; rw [cfPartQuotNat_succ_cast hα (n + 1)]
  rw [← of_convs_eq_convergent_real, ← of_convs_eq_convergent_real, conv_eq_num_div_den,
    conv_eq_num_div_den, genContFract_of_nums_eq_convNum hα, genContFract_of_nums_eq_convNum hα,
    genContFract_of_dens_eq_convDen hα, genContFract_of_dens_eq_convDen hα,
    div_sub_div _ _ hqn2.ne' hqn.ne',
    div_eq_div_iff (mul_ne_zero hqn2.ne' hqn.ne') (mul_ne_zero hqn.ne' hqn2.ne')]
  rw [pow_succ] at hdet
  linear_combination (cfPartQuot α (n + 2) : ℝ) * (-hdet) * (convDen α n : ℝ) *
      (convDen α (n + 2) : ℝ) +
    (convDen α n : ℝ) * (convDen α n : ℝ) * (convDen α (n + 2) : ℝ) * hnum2 -
    (convNum α n : ℝ) * (convDen α n : ℝ) * (convDen α (n + 2) : ℝ) * hden2

/-- Strict step increase of even convergents: `p_{2k}/q_{2k} < p_{2k+2}/q_{2k+2}` for irrational
`α` and all `k : ℕ`. -/
theorem convergent_two_mul_lt_succ {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (α.convergent (2 * k) : ℝ) < (α.convergent (2 * (k + 1)) : ℝ) := by
  have hsub := convergent_add_two_sub hα (2 * k)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at hsub
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  have ha : (0 : ℝ) < cfPartQuot α (2 * k + 2) := by
    exact_mod_cast (by linarith [one_le_cfPartQuot_succ hα (2 * k + 1)] :
      0 < cfPartQuot α (2 * k + 2))
  have hq0 : (0 : ℝ) < convDen α (2 * k) := by exact_mod_cast one_le_convDen hα (2 * k)
  have hq2 : (0 : ℝ) < convDen α (2 * k + 2) := by exact_mod_cast one_le_convDen hα (2 * k + 2)
  linarith [div_pos ha (mul_pos hq0 hq2)]

/-- Strict monotonicity of even convergents: if `j < k`, then `p_{2j}/q_{2j} < p_{2k}/q_{2k}`. -/
theorem convergent_two_mul_lt_of_lt {α : ℝ} (hα : Irrational α) {j k : ℕ} (hjk : j < k) :
    (α.convergent (2 * j) : ℝ) < (α.convergent (2 * k) : ℝ) :=
  strictMono_nat_of_lt_succ (f := fun n ↦ (α.convergent (2 * n) : ℝ))
    (convergent_two_mul_lt_succ hα) hjk

/-- Strict step decrease of odd convergents: `p_{2k+3}/q_{2k+3} < p_{2k+1}/q_{2k+1}` for
irrational `α` and all `k : ℕ`. -/
theorem convergent_two_mul_add_three_lt {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (α.convergent (2 * k + 3) : ℝ) < (α.convergent (2 * k + 1) : ℝ) := by
  have hsub := convergent_add_two_sub hα (2 * k + 1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_div] at hsub
  have ha : (0 : ℝ) < cfPartQuot α (2 * k + 3) := by
    exact_mod_cast (by linarith [one_le_cfPartQuot_succ hα (2 * k + 2)] :
      0 < cfPartQuot α (2 * k + 3))
  have hq1 : (0 : ℝ) < convDen α (2 * k + 1) := by exact_mod_cast one_le_convDen hα (2 * k + 1)
  have hq3 : (0 : ℝ) < convDen α (2 * k + 3) := by exact_mod_cast one_le_convDen hα (2 * k + 3)
  linarith [div_pos ha (mul_pos hq1 hq3)]

/-- Strict antitonicity of odd convergents: if `j < k`, then
`p_{2k+1}/q_{2k+1} < p_{2j+1}/q_{2j+1}`. -/
theorem convergent_two_mul_add_one_lt_of_lt {α : ℝ} (hα : Irrational α) {j k : ℕ} (hjk : j < k) :
    (α.convergent (2 * k + 1) : ℝ) < (α.convergent (2 * j + 1) : ℝ) :=
  strictAnti_nat_of_succ_lt (f := fun n ↦ (α.convergent (2 * n + 1) : ℝ))
    (fun n ↦ by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
        convergent_two_mul_add_three_lt hα n)
    hjk

/-! ### Continued-fraction linear-form error `cfApproxDist` -/

/-- The `k`-th continued-fraction linear-form error `D_k(α) = |q_k(α) * α - p_k(α)|`. -/
@[expose] noncomputable def cfApproxDist (α : ℝ) (k : ℕ) : ℝ :=
  |(convDen α k : ℝ) * α - (convNum α k : ℝ)|

/-- Definitional formula for `cfApproxDist α k`. -/
theorem cfApproxDist_def (α : ℝ) (k : ℕ) :
    cfApproxDist α k = |(convDen α k : ℝ) * α - (convNum α k : ℝ)| := rfl

/-- At `k = 0`, `cfApproxDist α 0 = Int.fract α`. -/
@[simp, grind =]
theorem cfApproxDist_zero (α : ℝ) : cfApproxDist α 0 = Int.fract α := by
  rw [cfApproxDist_def, convDen_zero, convNum_zero, cfPartQuot_zero, Nat.cast_one, one_mul,
    ← Int.fract, abs_of_nonneg (Int.fract_nonneg α)]

/-- Nonnegativity of `cfApproxDist α k`. -/
theorem cfApproxDist_nonneg (α : ℝ) (k : ℕ) : 0 ≤ cfApproxDist α k := abs_nonneg _

/-- Shifted linear-form error `D_{k-1}(α)`, with `D_{-1}(α) = 1` at `k = 0`. -/
@[expose] noncomputable def cfApproxDistPred (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => cfApproxDist α k

/-- Base value `D_{-1}(α) = 1` of the shifted linear-form error sequence. -/
@[simp, grind =]
theorem cfApproxDistPred_zero (α : ℝ) : cfApproxDistPred α 0 = 1 := rfl

/-- Shift identity `cfApproxDistPred α (k + 1) = cfApproxDist α k`. -/
@[simp, grind =]
theorem cfApproxDistPred_succ (α : ℝ) (k : ℕ) : cfApproxDistPred α (k + 1) = cfApproxDist α k := rfl

/-- Identification of `cfApproxDist α k` with
`|((α.convergent k).den : ℝ) * α - (α.convergent k).num|` for irrational `α`. -/
theorem cfApproxDist_eq_abs_convergent {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α k = |((α.convergent k).den : ℝ) * α - (α.convergent k).num| := by
  rw [cfApproxDist_def, den_convergent_eq_convDen hα k, convNum_eq_num_convergent hα k]

/-- Exact reciprocal formula `D_k(α) = 1 / (α_{k+1} * q_k + q_{k-1})` for irrational `α` and all
`k : ℕ`. -/
theorem cfApproxDist_eq_one_div {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α k = 1 / (cfIter α (k + 1) * (convDen α k : ℝ) + (convDenPred α k : ℝ)) := by
  rw [cfApproxDist_def, convDen_mul_sub_convNum_eq hα k, abs_div, abs_neg_one_pow,
    abs_of_pos (cfIter_mul_convDen_add_pos hα k)]

/-- Exact sign formula `D_k(α) = (-1)^k * (q_k * α - p_k)` for irrational `α` and all `k : ℕ`. -/
theorem cfApproxDist_eq_neg_one_pow_mul {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α k = (-1 : ℝ) ^ k * ((convDen α k : ℝ) * α - (convNum α k : ℝ)) := by
  rw [cfApproxDist_eq_one_div hα k, convDen_mul_sub_convNum_eq hα k, ← mul_div_assoc, ← mul_pow]
  norm_num

/-- Strict positivity `0 < cfApproxDist α k` for irrational `α` and all `k : ℕ`. -/
theorem cfApproxDist_pos {α : ℝ} (hα : Irrational α) (k : ℕ) : 0 < cfApproxDist α k :=
  (cfApproxDist_eq_one_div hα k) ▸ div_pos one_pos (cfIter_mul_convDen_add_pos hα k)

/-- Unconditional lower bound `1 / (q_{k+1} + q_k) < D_k(α)` for irrational `α` and all `k : ℕ`. -/
theorem one_div_convDen_add_lt_cfApproxDist {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 / ((convDen α (k + 1) : ℝ) + (convDen α k : ℝ)) < cfApproxDist α k := by
  have hlt := Real.one_div_lt_abs_sub_convergent hα k
  have hqk : (0 : ℝ) < convDen α k := by exact_mod_cast one_le_convDen hα k
  have hqk1 : (0 : ℝ) < convDen α (k + 1) := by exact_mod_cast one_le_convDen hα (k + 1)
  rw [den_convergent_eq_convDen hα k, den_convergent_eq_convDen hα (k + 1)] at hlt
  have herr : cfApproxDist α k = (convDen α k : ℝ) * |α - α.convergent k| := by
    rw [cfApproxDist_eq_abs_convergent hα k, den_convergent_eq_convDen hα k, Rat.cast_def,
      show (convDen α k : ℝ) * α - (α.convergent k).num =
        (convDen α k : ℝ) * (α - (α.convergent k).num / (convDen α k : ℝ)) by
          rw [mul_sub, mul_div_cancel₀ _ hqk.ne'],
      abs_mul, abs_of_pos hqk, den_convergent_eq_convDen hα k]
  rw [herr]
  calc 1 / ((convDen α (k + 1) : ℝ) + (convDen α k : ℝ))
      = (convDen α k : ℝ) * (1 / ((convDen α k : ℝ) *
          ((convDen α k : ℝ) + (convDen α (k + 1) : ℝ)))) := by field_simp; ring
    _ < (convDen α k : ℝ) * |α - α.convergent k| := mul_lt_mul_of_pos_left hlt hqk

/-- Unconditional upper bound `D_k(α) < 1 / q_{k+1}` for irrational `α` and all `k : ℕ`. -/
theorem cfApproxDist_lt_one_div_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α k < 1 / (convDen α (k + 1) : ℝ) := by
  rw [cfApproxDist_eq_one_div hα k]
  have hq_pos : (0 : ℝ) < convDen α k := by exact_mod_cast one_le_convDen hα k
  have hq1_pos : (0 : ℝ) < convDen α (k + 1) := by exact_mod_cast one_le_convDen hα (k + 1)
  have hfloor_lt : (cfPartQuot α (k + 1) : ℝ) < cfIter α (k + 1) :=
    (Int.floor_le _).lt_of_ne fun heq ↦
      irrational_cfIter hα (k + 1) ⟨⌊cfIter α (k + 1)⌋, by simpa using heq⟩
  have hden : (convDen α (k + 1) : ℝ) =
      (cfPartQuot α (k + 1) : ℝ) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := by
    rw [convDen_succ_eq]; push_cast; rw [cfPartQuotNat_succ_cast hα k]
  refine one_div_lt_one_div_of_lt hq1_pos ?_
  rw [hden]; nlinarith

/-- Unconditional strict decrease `D_{k+1}(α) < D_k(α)` for irrational `α` and all `k : ℕ`. -/
theorem cfApproxDist_succ_lt {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α (k + 1) < cfApproxDist α k := by
  rw [cfApproxDist_eq_abs_convergent hα (k + 1), cfApproxDist_eq_abs_convergent hα k]
  exact Real.abs_den_convergent_succ_mul_sub_num_lt (hα.not_of_terminatedAt k)

/-- Unconditional linear-form error recurrence `D_{k+1}(α) + a_{k+1}(α) * D_k(α) = D_{k-1}(α)` for
irrational `α` and all `k : ℕ`. -/
theorem cfApproxDist_succ_add_mul_eq {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α (k + 1) + (cfPartQuotNat α (k + 1) : ℝ) * cfApproxDist α k =
      cfApproxDistPred α k := by
  have hden : (convDen α (k + 1) : ℝ) =
      (cfPartQuot α (k + 1) : ℝ) * (convDen α k : ℝ) + (convDenPred α k : ℝ) := by
    rw [convDen_succ_eq]; push_cast; rw [cfPartQuotNat_succ_cast hα k]
  have hnum : (convNum α (k + 1) : ℝ) =
      (cfPartQuot α (k + 1) : ℝ) * (convNum α k : ℝ) + (convNumPred α k : ℝ) := by
    rw [convNum_succ_eq]; push_cast; rfl
  rw [cfApproxDist_eq_neg_one_pow_mul hα (k + 1), cfApproxDist_eq_neg_one_pow_mul hα k,
    cfPartQuotNat_succ_cast hα k, hden, hnum, pow_succ]
  cases k with
  | zero =>
    simp only [cfApproxDistPred_zero, convDenPred_zero, convNumPred_zero, pow_zero, Nat.cast_zero,
      Int.cast_one]
    ring
  | succ k =>
    rw [cfApproxDistPred_succ, cfApproxDist_eq_neg_one_pow_mul hα k, convDenPred_succ,
      convNumPred_succ, pow_succ]
    ring

/-- Unconditional shifted recurrence `D_{k+2}(α) + a_{k+2}(α) * D_{k+1}(α) = D_k(α)` for irrational
`α` and all `k : ℕ`. -/
theorem cfApproxDist_add_two_add_mul_eq {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α (k + 2) + (cfPartQuotNat α (k + 2) : ℝ) * cfApproxDist α (k + 1) =
      cfApproxDist α k := cfApproxDist_succ_add_mul_eq hα (k + 1)

/-- Lagrange best-approximation lower bound: for irrational `α`, every `k : ℕ`, and every
`1 ≤ q < q_{k+1}(α)`, one has `D_k(α) ≤ Real.distInt (q * α)`. -/
theorem cfApproxDist_le_distInt_of_lt {α : ℝ} (hα : Irrational α) (k : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q < convDen α (k + 1)) :
    cfApproxDist α k ≤ Real.distInt ((q : ℝ) * α) := by
  rw [cfApproxDist_eq_abs_convergent hα k]
  exact Real.abs_den_convergent_mul_sub_num_le_distInt (hα.not_of_terminatedAt k) hq1
    (by rwa [den_convergent_eq_convDen hα (k + 1)])

/-- For every `α : ℝ` and `k : ℕ`, `Real.distInt (q_k(α) * α) ≤ D_k(α)`. -/
theorem distInt_convDen_le_cfApproxDist (α : ℝ) (k : ℕ) :
    Real.distInt ((convDen α k : ℝ) * α) ≤ cfApproxDist α k :=
  Real.distInt_le_abs_sub_int ((convDen α k : ℝ) * α) (convNum α k)

/-! ### Sharp bridge from `cfApproxDist` to `Real.distInt` -/

/-- Sharp identification `Real.distInt (q_k(α) * α) = D_k(α)` for irrational `α` whenever
`2 ≤ q_{k+1}(α)`. -/
theorem distInt_convDen_eq_cfApproxDist {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) :
    Real.distInt ((convDen α k : ℝ) * α) = cfApproxDist α k := by
  have hlt : cfApproxDist α k < 1 / 2 :=
    (cfApproxDist_lt_one_div_convDen hα k).trans_le
      (one_div_le_one_div_of_le two_pos (by exact_mod_cast hq))
  exact PaperLib.Real.distInt_eq_abs_sub_int_of_le_half hlt.le

/-- For irrational `α` and every `k : ℕ`, `2 ≤ q_{k+2}(α)`. -/
theorem two_le_convDen_add_two {α : ℝ} (hα : Irrational α) (k : ℕ) :
    2 ≤ convDen α (k + 2) := by
  rw [convDen_add_two]
  have hq0 := one_le_convDen hα k
  have hmul : 1 ≤ cfPartQuotNat α (k + 2) * convDen α (k + 1) :=
    Nat.mul_pos (one_le_cfPartQuotNat_succ hα (k + 1)) (one_le_convDen hα (k + 1))
  omega

/-- For irrational `α` and every `k : ℕ`, `Real.distInt (q_{k+1}(α) * α) = D_{k+1}(α)`. -/
theorem distInt_convDen_succ_eq_cfApproxDist {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Real.distInt ((convDen α (k + 1) : ℝ) * α) = cfApproxDist α (k + 1) :=
  distInt_convDen_eq_cfApproxDist hα (two_le_convDen_add_two hα k)

/-- For irrational `α` and every `1 ≤ k`, `Real.distInt (q_k(α) * α) = D_k(α)`. -/
theorem distInt_convDen_eq_cfApproxDist_of_one_le {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hk : 1 ≤ k) :
    Real.distInt ((convDen α k : ℝ) * α) = cfApproxDist α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact distInt_convDen_succ_eq_cfApproxDist hα m

/-- If `α` is irrational with `2 ≤ cfPartQuot α 1`, then `Real.distInt (q_k(α) * α) = D_k(α)`
for every `k : ℕ` (including `k = 0`). -/
theorem distInt_convDen_eq_cfApproxDist_of_two_le_cfPartQuot_one {α : ℝ} (hα : Irrational α)
    (ha1 : 2 ≤ cfPartQuot α 1) (k : ℕ) :
    Real.distInt ((convDen α k : ℝ) * α) = cfApproxDist α k := by
  cases k with
  | zero => exact distInt_convDen_eq_cfApproxDist hα (by rw [convDen_one, cfPartQuotNat_def]; omega)
  | succ k => exact distInt_convDen_succ_eq_cfApproxDist hα k

/-- Unconditional nearest-integer best-approximation bound: for irrational `α`, every `k : ℕ`, and
every `1 ≤ q < q_{k+1}(α)`, `Real.distInt (q_k(α) * α) ≤ Real.distInt (q * α)`. -/
theorem distInt_convDen_le_of_lt {α : ℝ} (hα : Irrational α) (k : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q < convDen α (k + 1)) :
    Real.distInt ((convDen α k : ℝ) * α) ≤ Real.distInt ((q : ℝ) * α) :=
  (distInt_convDen_le_cfApproxDist α k).trans (cfApproxDist_le_distInt_of_lt hα k hq1 hq2)

/-- Unconditional non-strict decrease `Real.distInt (q_{k+1}(α) * α) ≤ Real.distInt (q_k(α) * α)`
for irrational `α` and all `k : ℕ`. -/
theorem distInt_convDen_succ_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Real.distInt ((convDen α (k + 1) : ℝ) * α) ≤ Real.distInt ((convDen α k : ℝ) * α) := by
  cases k with
  | zero =>
    by_cases hq1 : convDen α 1 = 1
    · rw [convDen_zero, hq1]
    · have hq2 : 2 ≤ convDen α 1 := by have := one_le_convDen hα 1; omega
      rw [distInt_convDen_succ_eq_cfApproxDist hα 0, distInt_convDen_eq_cfApproxDist hα hq2]
      exact (cfApproxDist_succ_lt hα 0).le
  | succ k =>
    rw [distInt_convDen_succ_eq_cfApproxDist hα (k + 1), distInt_convDen_succ_eq_cfApproxDist hα k]
    exact (cfApproxDist_succ_lt hα (k + 1)).le

/-- Sharp strict decrease `Real.distInt (q_{k+1}(α) * α) < Real.distInt (q_k(α) * α)` for
irrational `α` whenever `2 ≤ q_{k+1}(α)`. -/
theorem distInt_convDen_succ_lt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) :
    Real.distInt ((convDen α (k + 1) : ℝ) * α) < Real.distInt ((convDen α k : ℝ) * α) := by
  rw [distInt_convDen_succ_eq_cfApproxDist hα k, distInt_convDen_eq_cfApproxDist hα hq]
  exact cfApproxDist_succ_lt hα k

/-- Unconditional upper bound `Real.distInt (q_k(α) * α) < 1 / q_{k+1}(α)` for irrational `α` and
all `k : ℕ`. -/
theorem distInt_convDen_lt_one_div {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Real.distInt ((convDen α k : ℝ) * α) < 1 / (convDen α (k + 1) : ℝ) :=
  (distInt_convDen_le_cfApproxDist α k).trans_lt (cfApproxDist_lt_one_div_convDen hα k)

/-- Sharp lower bound `1 / (q_{k+1}(α) + q_k(α)) ≤ Real.distInt (q_k(α) * α)` for irrational `α`
whenever `2 ≤ q_{k+1}(α)`. -/
theorem one_div_add_le_distInt_convDen {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) :
    1 / ((convDen α (k + 1) : ℝ) + (convDen α k : ℝ)) ≤
      Real.distInt ((convDen α k : ℝ) * α) :=
  (distInt_convDen_eq_cfApproxDist hα hq) ▸ (one_div_convDen_add_lt_cfApproxDist hα k).le

/-- Sharp nearest-integer recurrence
`Real.distInt (q_{k+1} α) + a_{k+1} * Real.distInt (q_k α) = Real.distInt (q_{k-1} α)` for
irrational `α` with `1 ≤ k` and `2 ≤ q_k(α)`. -/
theorem distInt_convDen_succ_add_mul_eq {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k)
    (hq : 2 ≤ convDen α k) :
    Real.distInt ((convDen α (k + 1) : ℝ) * α) +
        (cfPartQuotNat α (k + 1) : ℝ) * Real.distInt ((convDen α k : ℝ) * α) =
      Real.distInt ((convDen α (k - 1) : ℝ) * α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, distInt_convDen_succ_eq_cfApproxDist hα (m + 1),
    distInt_convDen_succ_eq_cfApproxDist hα m, distInt_convDen_eq_cfApproxDist hα hq]
  exact cfApproxDist_add_two_add_mul_eq hα m

/-- Shifted nearest-integer recurrence
`Real.distInt (q_{k+2} α) + a_{k+2} * Real.distInt (q_{k+1} α) = Real.distInt (q_k α)` for
irrational `α` whenever `2 ≤ q_{k+1}(α)`. -/
theorem distInt_convDen_add_two_add_mul_eq {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) :
    Real.distInt ((convDen α (k + 2) : ℝ) * α) +
        (cfPartQuotNat α (k + 2) : ℝ) * Real.distInt ((convDen α (k + 1) : ℝ) * α) =
      Real.distInt ((convDen α k : ℝ) * α) := by
  rw [distInt_convDen_succ_eq_cfApproxDist hα (k + 1), distInt_convDen_succ_eq_cfApproxDist hα k,
    distInt_convDen_eq_cfApproxDist hα hq]
  exact cfApproxDist_add_two_add_mul_eq hα k

/-! ### Sharpness counterexample witness `twoSubSqrtTwo = 2 - √2` -/

/-- Boundary counterexample parameter `2 - √2 ∈ (1 / 2, 1)`, having continued fraction expansion
`[0; 1, 1, 2, 2, …]` with `a₁ = 1`, `a₂ = 1`, and `q₀ = q₁ = 1`. -/
@[expose] noncomputable def twoSubSqrtTwo : ℝ := 2 - √2

/-- Definitional formula for `twoSubSqrtTwo`. -/
theorem twoSubSqrtTwo_def : twoSubSqrtTwo = 2 - √2 := rfl

private lemma sqrt_two_gt_seven_fifths : (7 / 5 : ℝ) < √2 :=
  Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 / 5) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private lemma sqrt_two_lt_three_halves : √2 < (3 / 2 : ℝ) :=
  Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- `2 - √2` is irrational. -/
theorem irrational_twoSubSqrtTwo : Irrational twoSubSqrtTwo := by
  rw [twoSubSqrtTwo_def]
  simpa [sub_eq_add_neg] using irrational_sqrt_two.neg.intCast_add 2

/-- `1 / 2 < 2 - √2`. -/
theorem half_lt_twoSubSqrtTwo : (1 / 2 : ℝ) < twoSubSqrtTwo := by
  rw [twoSubSqrtTwo_def]; linarith [sqrt_two_lt_three_halves]

/-- `2 - √2 < 1`. -/
theorem twoSubSqrtTwo_lt_one : twoSubSqrtTwo < 1 := by
  rw [twoSubSqrtTwo_def]; linarith [sqrt_two_gt_seven_fifths]

/-- The `0`-th partial quotient of `2 - √2` is `0`. -/
@[grind =]
theorem cfPartQuot_twoSubSqrtTwo_zero : cfPartQuot twoSubSqrtTwo 0 = 0 := by
  rw [cfPartQuot_zero, Int.floor_eq_iff]
  exact ⟨by push_cast; linarith [half_lt_twoSubSqrtTwo], by simpa using twoSubSqrtTwo_lt_one⟩

/-- The `1`-st partial quotient of `2 - √2` is `1`. -/
@[simp, grind =]
theorem cfPartQuot_twoSubSqrtTwo_one : cfPartQuot twoSubSqrtTwo 1 = 1 := by
  have hlo := half_lt_twoSubSqrtTwo
  have hhi := twoSubSqrtTwo_lt_one
  rw [cfPartQuot_def, cfIter_succ, cfIter_zero,
    Int.fract_eq_self.mpr ⟨by linarith, hhi⟩, Int.floor_eq_iff]
  refine ⟨by push_cast; exact (one_le_inv₀ (by linarith)).mpr hhi.le, ?_⟩
  push_cast
  rw [show (1 : ℝ) + 1 = 2 by norm_num, inv_lt_comm₀ (by linarith) two_pos]
  simpa [one_div] using hlo

/-- `2 - √2` is badly approximable. -/
theorem badlyApproximable_twoSubSqrtTwo : TauCeti.BadlyApproximable twoSubSqrtTwo := by
  rw [twoSubSqrtTwo_def, show (2 : ℝ) - √2 = -√2 + ((2 : ℚ) : ℝ) by norm_num; ring,
    TauCeti.badlyApproximable_add_ratCast_iff, TauCeti.badlyApproximable_neg_iff]
  exact TauCeti.badlyApproximable_sqrt_two

private lemma convDen_twoSubSqrtTwo_one : convDen twoSubSqrtTwo 1 = 1 := by
  rw [convDen_one, cfPartQuotNat_def, cfPartQuot_twoSubSqrtTwo_one]; rfl

private lemma distInt_twoSubSqrtTwo : Real.distInt twoSubSqrtTwo = √2 - 1 := by
  have habs : |twoSubSqrtTwo - (1 : ℤ)| = √2 - 1 := by
    rw [twoSubSqrtTwo_def, Int.cast_one, show (2 - √2) - 1 = -(√2 - 1) by ring, abs_neg,
      abs_of_nonneg (by linarith [sqrt_two_gt_seven_fifths])]
  rw [PaperLib.Real.distInt_eq_abs_sub_int_of_le_half (m := 1), habs]
  rw [habs]; linarith [sqrt_two_lt_three_halves]

/-- Boundary counterexample at `k = 0`: strict decrease `‖q₁ α‖ < ‖q₀ α‖` fails for `α = 2 - √2`
because `q₀ = q₁ = 1`. -/
theorem not_distInt_convDen_one_lt_zero_twoSubSqrtTwo :
    ¬ Real.distInt ((convDen twoSubSqrtTwo 1 : ℝ) * twoSubSqrtTwo) <
      Real.distInt ((convDen twoSubSqrtTwo 0 : ℝ) * twoSubSqrtTwo) := by
  rw [convDen_twoSubSqrtTwo_one, convDen_zero]; exact lt_irrefl _

/-- Boundary counterexample at `k = 0`: the lower bound `1 / (q₁ + q₀) ≤ ‖q₀ α‖` fails for
`α = 2 - √2` because `1 / (1 + 1) = 1 / 2 > √2 - 1 = ‖q₀ α‖`. -/
theorem not_one_div_add_le_distInt_convDen_zero_twoSubSqrtTwo :
    ¬ 1 / ((convDen twoSubSqrtTwo 1 : ℝ) + (convDen twoSubSqrtTwo 0 : ℝ)) ≤
      Real.distInt ((convDen twoSubSqrtTwo 0 : ℝ) * twoSubSqrtTwo) := by
  rw [convDen_twoSubSqrtTwo_one, convDen_zero, Nat.cast_one, one_mul, distInt_twoSubSqrtTwo]
  linarith [sqrt_two_lt_three_halves]

/-- Boundary counterexample at `k = 1`: the recurrence
`‖q₂ α‖ + a₂ ‖q₁ α‖ = ‖q₀ α‖` fails for `α = 2 - √2` because the LHS equals `D₀(α) = 2 - √2` while
the RHS equals `‖α‖ = √2 - 1`. -/
theorem not_distInt_convDen_two_add_mul_eq_zero_twoSubSqrtTwo :
    ¬ Real.distInt ((convDen twoSubSqrtTwo 2 : ℝ) * twoSubSqrtTwo) +
        (cfPartQuotNat twoSubSqrtTwo 2 : ℝ) *
          Real.distInt ((convDen twoSubSqrtTwo 1 : ℝ) * twoSubSqrtTwo) =
      Real.distInt ((convDen twoSubSqrtTwo 0 : ℝ) * twoSubSqrtTwo) := by
  have hrec := cfApproxDist_add_two_add_mul_eq irrational_twoSubSqrtTwo 0
  rw [distInt_convDen_succ_eq_cfApproxDist irrational_twoSubSqrtTwo 1,
    distInt_convDen_succ_eq_cfApproxDist irrational_twoSubSqrtTwo 0, hrec,
    cfApproxDist_zero, convDen_zero, Nat.cast_one, one_mul, distInt_twoSubSqrtTwo,
    Int.fract_eq_self.mpr ⟨by linarith [half_lt_twoSubSqrtTwo], twoSubSqrtTwo_lt_one⟩,
    twoSubSqrtTwo_def]
  linarith [sqrt_two_lt_three_halves]

/-! ### Denominator growth bounds -/

/-- Monotonicity `q_k(α) ≤ q_{k+1}(α)` for irrational `α` and all `k : ℕ`. -/
theorem convDen_le_succ {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convDen α k ≤ convDen α (k + 1) := by
  rw [convDen_succ_eq]
  have hmul : convDen α k ≤ cfPartQuotNat α (k + 1) * convDen α k := by
    simpa using Nat.mul_le_mul_right (convDen α k) (one_le_cfPartQuotNat_succ hα k)
  omega

/-- Monotonicity of the continuant denominator sequence `k ↦ q_k(α)` for irrational `α`. -/
theorem convDen_mono {α : ℝ} (hα : Irrational α) : Monotone (convDen α) :=
  monotone_nat_of_le_succ (convDen_le_succ hα)

/-- Predecessor bound `q_{k-1}(α) ≤ q_k(α)` for irrational `α` and all `k : ℕ`. -/
theorem convDenPred_le_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convDenPred α k ≤ convDen α k := by
  cases k with
  | zero => simp
  | succ k => exact convDen_le_succ hα k

/-- Two-step doubling bound `2 * q_k(α) ≤ q_{k+2}(α)` for irrational `α` and all `k : ℕ`. -/
theorem two_mul_convDen_le_add_two {α : ℝ} (hα : Irrational α) (k : ℕ) :
    2 * convDen α k ≤ convDen α (k + 2) := by
  rw [convDen_add_two]
  have hle := convDen_le_succ hα k
  have hmul : convDen α (k + 1) ≤ cfPartQuotNat α (k + 2) * convDen α (k + 1) := by
    simpa using Nat.mul_le_mul_right (convDen α (k + 1)) (one_le_cfPartQuotNat_succ hα (k + 1))
  omega

/-- Iterated doubling bound `2^m * q_k(α) ≤ q_{k + 2m}(α)` for irrational `α` and all `k, m : ℕ`. -/
theorem two_pow_mul_convDen_le {α : ℝ} (hα : Irrational α) (k m : ℕ) :
    2 ^ m * convDen α k ≤ convDen α (k + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 2 ^ (m + 1) * convDen α k = 2 * (2 ^ m * convDen α k) := by ring
      _ ≤ 2 * convDen α (k + 2 * m) := Nat.mul_le_mul_left 2 ih
      _ ≤ convDen α (k + 2 * m + 2) := two_mul_convDen_le_add_two hα (k + 2 * m)
      _ = convDen α (k + 2 * (m + 1)) := by ring_nf

private lemma fib_mul_convDen_add_fib_mul_pred_le {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∀ n : ℕ, Nat.fib (n + 1) * convDen α k + Nat.fib n * convDenPred α k ≤ convDen α (k + n)
  | 0 => by simp
  | 1 => by
    simp only [Nat.fib_one, one_mul]
    rw [convDen_succ_eq]
    exact Nat.add_le_add_right
      (by simpa using Nat.mul_le_mul_right (convDen α k) (one_le_cfPartQuotNat_succ hα k)) _
  | n + 2 => by
    have ih1 := fib_mul_convDen_add_fib_mul_pred_le hα k (n + 1)
    have ih0 := fib_mul_convDen_add_fib_mul_pred_le hα k n
    have hstep : convDen α (k + n + 1) + convDen α (k + n) ≤ convDen α (k + (n + 2)) := by
      rw [show k + (n + 2) = (k + n) + 2 by omega, convDen_add_two]
      have hmul : convDen α (k + n + 1) ≤
          cfPartQuotNat α (k + n + 2) * convDen α (k + n + 1) := by
        simpa using Nat.mul_le_mul_right _ (one_le_cfPartQuotNat_succ hα (k + n + 1))
      omega
    have hfib1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have hfib0 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [show k + (n + 1) = k + n + 1 by omega] at ih1
    calc Nat.fib (n + 3) * convDen α k + Nat.fib (n + 2) * convDenPred α k
        = (Nat.fib (n + 2) * convDen α k + Nat.fib (n + 1) * convDenPred α k) +
            (Nat.fib (n + 1) * convDen α k + Nat.fib n * convDenPred α k) := by
          rw [hfib1, hfib0]; ring
      _ ≤ convDen α (k + n + 1) + convDen α (k + n) := Nat.add_le_add ih1 ih0
      _ ≤ convDen α (k + (n + 2)) := hstep

/-- Fibonacci denominator growth lower bound `F_{n+1} * q_k(α) ≤ q_{k+n}(α)` for irrational `α`
and all `k, n : ℕ`. -/
theorem fib_mul_convDen_le {α : ℝ} (hα : Irrational α) (k n : ℕ) :
    Nat.fib (n + 1) * convDen α k ≤ convDen α (k + n) :=
  (Nat.le_add_right _ _).trans (fib_mul_convDen_add_fib_mul_pred_le hα k n)

/-- Fibonacci lower bound `F_{n+1} ≤ q_n(α)` for irrational `α` and all `n : ℕ`. -/
theorem fib_succ_le_convDen {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Nat.fib (n + 1) ≤ convDen α n := by
  simpa using fib_mul_convDen_le hα 0 n

/-- One-step upper bound `q_{k+1}(α) ≤ (A + 1) * q_k(α)` when `a_{k+1}(α) ≤ A`. -/
theorem convDen_succ_le_mul_of_le {α : ℝ} (hα : Irrational α) {A k : ℕ}
    (hA : cfPartQuotNat α (k + 1) ≤ A) :
    convDen α (k + 1) ≤ (A + 1) * convDen α k := by
  rw [convDen_succ_eq]
  calc cfPartQuotNat α (k + 1) * convDen α k + convDenPred α k
      ≤ A * convDen α k + convDen α k :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (convDenPred_le_convDen hα k)
    _ = (A + 1) * convDen α k := by ring

/-- Multi-step geometric upper bound `q_{k + m}(α) ≤ (A + 1)^m * q_k(α)` when `a_j(α) ≤ A` for
all `1 ≤ j`. -/
theorem convDen_add_le_pow_mul {α : ℝ} (hα : Irrational α) {A : ℕ}
    (hA : ∀ j : ℕ, 1 ≤ j → cfPartQuotNat α j ≤ A) (k m : ℕ) :
    convDen α (k + m) ≤ (A + 1) ^ m * convDen α k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc convDen α (k + (m + 1)) = convDen α (k + m + 1) := by ring_nf
      _ ≤ (A + 1) * convDen α (k + m) :=
          convDen_succ_le_mul_of_le hα (hA (k + m + 1) (Nat.succ_le_succ (Nat.zero_le _)))
      _ ≤ (A + 1) * ((A + 1) ^ m * convDen α k) := Nat.mul_le_mul_left (A + 1) ih
      _ = (A + 1) ^ (m + 1) * convDen α k := by ring

/-- Strict two-step increase `q_k(α) < q_{k+2}(α)` for irrational `α` and all `k : ℕ`. -/
theorem convDen_lt_add_two {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convDen α k < convDen α (k + 2) := by
  have := one_le_convDen hα k; have := two_mul_convDen_le_add_two hα k; omega

/-- Strict growth `q_k(α) < q_{k+m}(α)` for irrational `α` and every step `2 ≤ m`. -/
theorem convDen_lt_add_of_two_le {α : ℝ} (hα : Irrational α) (k : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    convDen α k < convDen α (k + m) :=
  (convDen_lt_add_two hα k).trans_le (convDen_mono hα (by omega))

/-- Strict monotonicity of any constant-stride subsequence `u ↦ q_{k + s * u}(α)` with stride
`2 ≤ s` for irrational `α`. -/
theorem convDen_add_mul_strictMono {α : ℝ} (hα : Irrational α) (k : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    StrictMono (fun u : ℕ ↦ convDen α (k + s * u)) :=
  strictMono_nat_of_lt_succ fun u ↦ by
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact convDen_lt_add_of_two_le hα (k + s * u) hs

/-! ### Irrational fractional-part distinctness and reflection helpers -/

/-- For irrational `α`, distinct integer multiples `q₁ ≠ q₂` have distinct fractional parts
`{q₁ α} ≠ {q₂ α}`. -/
theorem fract_intCast_mul_ne_of_ne {α : ℝ} (hα : Irrational α) {q₁ q₂ : ℤ} (hne : q₁ ≠ q₂) :
    Int.fract ((q₁ : ℝ) * α) ≠ Int.fract ((q₂ : ℝ) * α) := by
  intro heq
  rw [Int.fract, Int.fract] at heq
  exact (hα.intCast_mul (sub_ne_zero.mpr hne)).ne_int (⌊(q₁ : ℝ) * α⌋ - ⌊(q₂ : ℝ) * α⌋)
    (by push_cast; linarith)

/-- For `0 < α < 1`, the fractional part of `-α` is `1 - α`. -/
theorem fract_neg_eq_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Int.fract (-α) = 1 - α := by
  have hself : Int.fract α = α := Int.fract_eq_self.mpr ⟨hα0.le, hα1⟩
  rw [Int.fract_neg (hself.symm ▸ hα0.ne'), hself]

/-- For irrational `α` and any nonzero integer `q ≠ 0`, `0 < Int.fract (q * α)`. -/
theorem fract_intCast_mul_pos_of_irrational {α : ℝ} (hα : Irrational α) {q : ℤ} (hq : q ≠ 0) :
    0 < Int.fract ((q : ℝ) * α) :=
  (Int.fract_nonneg _).lt_of_ne' fun h0 ↦ by
    have hne := fract_intCast_mul_ne_of_ne hα hq
    rw [Int.cast_zero, zero_mul, Int.fract_zero] at hne
    exact hne h0

/-- For irrational `α ∈ (0, 1)` and any integer `q ≠ -1`, `Int.fract (q * α) ≠ 1 - α`. -/
theorem fract_intCast_mul_ne_one_sub_of_irrational {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) {q : ℤ} (hq : q ≠ -1) :
    Int.fract ((q : ℝ) * α) ≠ 1 - α := by
  rw [← fract_neg_eq_one_sub hα0 hα1]
  simpa using fract_intCast_mul_ne_of_ne hα hq

end PaperLib.Dynamics
