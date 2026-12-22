/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange

/-!
# Intermediate Continued-Fraction Approximations (Fatou–Khinchin–Lang Theorem)

This module proves, under standard Lean axioms, the Fatou–Khinchin–Lang characterization of
rational approximations satisfying `|ξ - p / q| < 1 / q ^ 2`, identifying every reduced fraction
in that quadratic range as either a regular continued-fraction convergent or an extreme
intermediate fraction `(p_k ± p_{k-1}) / (q_k ± q_{k-1})`, together with unreduced rational
quotient variants and explicit witnesses establishing sharpness of the strict `< 1 / (2 q ^ 2)`
and `< 1 / q ^ 2` thresholds and the necessity of the `0`-th index extreme sum `(⌊ξ⌋ + 1) / 1`.

## Main results

- `Real.exists_intermediate_of_den_convergent_lt_of_abs_sub_lt_inv_sq`: denominator-window
  specialization for `(ξ.convergent k).den < q < (ξ.convergent (k + 1)).den`, forcing
  `(p, q) = (p_{k+1} - p_k, q_{k+1} - q_k)` or `(p_k + p_{k-1}, q_k + q_{k-1})` (`1 ≤ k`).
- `Real.exists_convergent_or_intermediate_of_abs_sub_lt_inv_sq`: reduced-pair `(p, q) ∈ ℤ × ℕ`
  Fatou–Khinchin–Lang theorem under `1 ≤ q`, `Nat.Coprime p.natAbs q`, and
  `|ξ - p / q| < 1 / q ^ 2`.
- `Real.exists_rat_convergent_or_intermediate_of_abs_sub_lt_inv_sq`: reduced `ℚ` quotient form
  under `|ξ - r| < 1 / r.den ^ 2`.
- `Real.exists_rat_convergent_or_intermediate_of_abs_sub_div_lt_inv_sq`: unreduced `(u, v) ∈ ℤ × ℕ`
  quotient form under `1 ≤ v` and `|ξ - u / v| < 1 / v ^ 2`.
- `Real.not_legendre_le_half_witness`, `Real.not_fatou_khinchin_lang_le_witness`,
  `Real.not_fatou_khinchin_lang_one_le_index_witness`, `Real.intermediate_sqrt_two_four_three`:
  sharpness witnesses at `ξ = 1 / 2`, `ξ = 1 / 4`, `ξ = 1 / 3`, and `ξ = √2`.

## References

- P. Fatou, *Sur l'approximation des incommensurables et les séries trigonométriques*,
  C. R. Acad. Sci. Paris **139** (1904), 1019–1021.
- A. Ya. Khinchin, *Continued Fractions*, University of Chicago Press, Chicago, 1964,
  Theorem 15.
- S. Lang, *Introduction to Diophantine Approximations*, 2nd ed., Springer, New York, 1995,
  Chapter I, Theorem 5.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, Oxford, 2008, Theorem 184.
* Han Wu, Guangwu Xu, *Qin's Algorithm, Continued Fractions and 2-dimensional Lattices*,
  arXiv:2310.09103 (2023) (source licensed under CC BY 4.0).
-/

public section

open GenContFract
open GenContFract (of)

namespace Real

/-! ### Auxiliary unimodular and continuant bounds -/

private lemma convergent_eq_of_terminatedAt_aux {ξ : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (ht : (of ξ).TerminatedAt k) : ξ.convergent m = ξ.convergent k := by
  apply Rat.cast_injective (α := ℝ)
  rw [← convs_eq_convergent, ← convs_eq_convergent]
  exact convs_stable_of_terminated hkm ht

private lemma neg_one_pow_mul_convergent_err_aux {ξ : ℝ} {j : ℕ}
    (ht : ¬(of ξ).TerminatedAt j) :
    (-1 : ℝ) ^ j * (((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num) =
      |((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num| ∧
      ((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num ≠ 0 := by
  have hne : IntFractPair.stream ξ (j + 1) ≠ none :=
    (not_congr of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none).mp ht
  obtain ⟨ifp', h1⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨ifp, hs, hfr, -⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp h1
  have hsub := sub_convs_eq hs
  simp only [hfr, ↓reduceIte] at hsub
  have hB : ((of ξ).contsAux (j + 1)).b = ((ξ.convergent j).den : ℝ) := by
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, den_convergent]
  have hpB : 0 ≤ ((of ξ).contsAux j).b := zero_le_of_contsAux_b
  have hden_pos : (0 : ℝ) < (ξ.convergent j).den := by exact_mod_cast (ξ.convergent j).pos
  have hlin : ((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num =
      ((ξ.convergent j).den : ℝ) * (ξ - (of ξ).convs j) := by
    rw [convs_eq_convergent, Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
  have hfr_pos : 0 < ifp.fr := (IntFractPair.nth_stream_fr_nonneg hs).lt_of_ne' hfr
  have hD_pos : 0 < ((of ξ).contsAux (j + 1)).b *
      (ifp.fr⁻¹ * ((of ξ).contsAux (j + 1)).b + ((of ξ).contsAux j).b) := by
    rw [hB]; positivity
  set c : ℝ := ((ξ.convergent j).den : ℝ) /
    (((of ξ).contsAux (j + 1)).b *
      (ifp.fr⁻¹ * ((of ξ).contsAux (j + 1)).b + ((of ξ).contsAux j).b))
  have hc_pos : 0 < c := div_pos hden_pos hD_pos
  have herr : ((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num = (-1 : ℝ) ^ j * c := by
    rw [hlin, hsub]; simp only [c]; ring
  refine ⟨?_, ?_⟩
  · rw [herr, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hc_pos]
  · rw [herr]
    exact mul_ne_zero (pow_ne_zero j (by norm_num)) hc_pos.ne'

private lemma unimodular_decomp {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k)
    (p : ℤ) (q : ℕ) :
    ∃ α β : ℤ,
      (q : ℤ) = α * (ξ.convergent k).den + β * (ξ.convergent (k + 1)).den ∧
      p = α * (ξ.convergent k).num + β * (ξ.convergent (k + 1)).num := by
  let pk : ℤ := (ξ.convergent k).num
  let qk : ℤ := ((ξ.convergent k).den : ℤ)
  let pk1 : ℤ := (ξ.convergent (k + 1)).num
  let qk1 : ℤ := ((ξ.convergent (k + 1)).den : ℤ)
  let s : ℤ := (-1) ^ (k + 1)
  have hdet : pk * qk1 - qk * pk1 = s := num_convergent_mul_den_sub ht
  have hs2 : s * s = 1 := by simp only [s, ← mul_pow]; norm_num
  let α : ℤ := s * (p * qk1 - (q : ℤ) * pk1)
  let β : ℤ := s * (pk * (q : ℤ) - qk * p)
  refine ⟨α, β, ?_, ?_⟩
  · calc (q : ℤ) = (q : ℤ) * (s * s) := by rw [hs2, mul_one]
      _ = (q : ℤ) * (s * (pk * qk1 - qk * pk1)) := by rw [← hdet]
      _ = α * qk + β * qk1 := by dsimp [α, β]; ring
  · calc p = p * (s * s) := by rw [hs2, mul_one]
      _ = p * (s * (pk * qk1 - qk * pk1)) := by rw [← hdet]
      _ = α * pk + β * pk1 := by dsimp [α, β]; ring

private lemma unimodular_decomp_abs {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k)
    (ht1 : ¬(of ξ).TerminatedAt (k + 1)) (p : ℤ) (q : ℕ) :
    ∃ α β : ℤ,
      (q : ℤ) = α * (ξ.convergent k).den + β * (ξ.convergent (k + 1)).den ∧
      p = α * (ξ.convergent k).num + β * (ξ.convergent (k + 1)).num ∧
      (α * β < 0 →
        |(q : ℝ) * ξ - p| =
          |(α : ℝ)| * |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| +
            |(β : ℝ)| * |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|) := by
  obtain ⟨α, β, hq_eq, hp_eq⟩ := unimodular_decomp ht p q
  have herr0 := (neg_one_pow_mul_convergent_err_aux ht).1
  have herr1 := (neg_one_pow_mul_convergent_err_aux ht1).1
  refine ⟨α, β, hq_eq, hp_eq, fun hneg ↦ ?_⟩
  set rk : ℝ := |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num|
  set rk1 : ℝ := |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|
  have hqR : (q : ℝ) = α * (ξ.convergent k).den + β * (ξ.convergent (k + 1)).den :=
    by exact_mod_cast hq_eq
  have hpR : (p : ℝ) = α * (ξ.convergent k).num + β * (ξ.convergent (k + 1)).num :=
    by exact_mod_cast hp_eq
  have hlin : (-1 : ℝ) ^ k * ((q : ℝ) * ξ - p) = (α : ℝ) * rk - (β : ℝ) * rk1 := by
    rw [pow_succ] at herr1
    calc (-1 : ℝ) ^ k * ((q : ℝ) * ξ - p)
        = (α : ℝ) * ((-1 : ℝ) ^ k * (((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num)) -
            (β : ℝ) * ((-1 : ℝ) ^ k * -1 *
              (((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num)) := by
          rw [hqR, hpR]; ring
      _ = (α : ℝ) * rk - (β : ℝ) * rk1 := by rw [herr0, herr1]
  have hrk_pos : 0 ≤ rk := abs_nonneg _
  have hrk1_pos : 0 ≤ rk1 := abs_nonneg _
  rw [← one_mul (|(q : ℝ) * ξ - p|), ← abs_neg_one_pow k, ← abs_mul, hlin]
  rcases Int.mul_neg_iff.mp hneg with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · have hαR : (0 : ℝ) < α := by exact_mod_cast hα
    have hβR : (β : ℝ) < 0 := by exact_mod_cast hβ
    have hnonneg : 0 ≤ (α : ℝ) * rk - (β : ℝ) * rk1 := by nlinarith
    rw [abs_of_nonneg hnonneg, abs_of_pos hαR, abs_of_neg hβR]; ring
  · have hαR : (α : ℝ) < 0 := by exact_mod_cast hα
    have hβR : (0 : ℝ) < β := by exact_mod_cast hβ
    have hnonpos : (α : ℝ) * rk - (β : ℝ) * rk1 ≤ 0 := by nlinarith
    rw [abs_of_nonpos hnonpos, abs_of_neg hαR, abs_of_pos hβR]; ring

private lemma unimodular_decomp_term {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k)
    (ht1 : (of ξ).TerminatedAt (k + 1)) (p : ℤ) (q : ℕ) :
    ∃ α β : ℤ,
      (q : ℤ) = α * (ξ.convergent k).den + β * (ξ.convergent (k + 1)).den ∧
      p = α * (ξ.convergent k).num + β * (ξ.convergent (k + 1)).num ∧
      |(q : ℝ) * ξ - p| =
        |(α : ℝ)| * |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| := by
  obtain ⟨α, β, hq_eq, hp_eq⟩ := unimodular_decomp ht p q
  have hξ : ξ = ξ.convergent (k + 1) := by
    rw [← convs_eq_convergent]; exact of_correctness_of_terminatedAt ht1
  have hden1 : ((ξ.convergent (k + 1)).den : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ξ.convergent (k + 1)).pos.ne'
  have hzero1 : ((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num = 0 := by
    rw [show ((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num =
        ((ξ.convergent (k + 1)).den : ℝ) * (ξ - ξ.convergent (k + 1)) by
      rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden1], sub_eq_zero.mpr hξ, mul_zero]
  have hqR : (q : ℝ) = α * (ξ.convergent k).den + β * (ξ.convergent (k + 1)).den :=
    by exact_mod_cast hq_eq
  have hpR : (p : ℝ) = α * (ξ.convergent k).num + β * (ξ.convergent (k + 1)).num :=
    by exact_mod_cast hp_eq
  refine ⟨α, β, hq_eq, hp_eq, ?_⟩
  calc |(q : ℝ) * ξ - p|
      = |(α : ℝ) * (((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num) +
          (β : ℝ) * (((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num)| := by
        rw [hqR, hpR]; ring_nf
    _ = |(α : ℝ) * (((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num)| := by
        rw [hzero1, mul_zero, add_zero]
    _ = |(α : ℝ)| * |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| := abs_mul _ _

private lemma den_convergent_succ_eq_partDen_mul_add {ξ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ht : ¬(of ξ).TerminatedAt k) :
    ∃ a : ℕ, 1 ≤ a ∧
      ((ξ.convergent (k + 1)).den : ℤ) =
        (a : ℤ) * (ξ.convergent k).den + (ξ.convergent (k - 1)).den ∧
      (ξ.convergent (k + 1)).num =
        (a : ℤ) * (ξ.convergent k).num + (ξ.convergent (k - 1)).num := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp ht
  have ha1 : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hs)
  obtain ⟨aZ, haZ⟩ := exists_int_eq_of_partDen (partDen_eq_s_b hs)
  have hb1 : (1 : ℝ) ≤ gp.b := of_one_le_get?_partDen (partDen_eq_s_b hs)
  have haZ1 : 1 ≤ aZ := by exact_mod_cast haZ ▸ hb1
  have haN : 1 ≤ aZ.toNat := by omega
  have haCast : (aZ.toNat : ℝ) = gp.b := by
    have hEq : ((aZ.toNat : ℤ) : ℝ) = gp.b := by
      rw [Int.toNat_of_nonneg (by omega), ← haZ]
    exact_mod_cast hEq
  have hden := dens_recurrence hs rfl rfl
  have hnum := nums_recurrence hs rfl rfl
  rw [ha1, one_mul, ← haCast, ← den_convergent, ← den_convergent, ← den_convergent] at hden
  rw [ha1, one_mul, ← haCast, ← num_convergent, ← num_convergent, ← num_convergent] at hnum
  refine ⟨aZ.toNat, haN, ?_, ?_⟩
  · exact_mod_cast hden
  · exact_mod_cast hnum

/-- **Fatou–Khinchin–Lang window lemma**: if `(GenContFract.of ξ)` has not terminated at `k`,
`(ξ.convergent k).den < q < (ξ.convergent (k + 1)).den`, `Nat.Coprime p.natAbs q`, and
`|ξ - p / q| < 1 / q ^ 2`, then `(p, q)` is either the lower extreme difference
`(p_{k+1} - p_k, q_{k+1} - q_k)` or (when `1 ≤ k`) the upper extreme sum
`(p_k + p_{k-1}, q_k + q_{k-1})`. -/
theorem exists_intermediate_of_den_convergent_lt_of_abs_sub_lt_inv_sq {ξ : ℝ} {k : ℕ} {p : ℤ}
    {q : ℕ} (ht : ¬(of ξ).TerminatedAt k)
    (hql : (ξ.convergent k).den < q) (hqu : q < (ξ.convergent (k + 1)).den)
    (hcop : Nat.Coprime p.natAbs q)
    (herr : |ξ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2) :
    (p = (ξ.convergent (k + 1)).num - (ξ.convergent k).num ∧
      q = (ξ.convergent (k + 1)).den - (ξ.convergent k).den) ∨
    (1 ≤ k ∧
      p = (ξ.convergent k).num + (ξ.convergent (k - 1)).num ∧
      q = (ξ.convergent k).den + (ξ.convergent (k - 1)).den) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (ξ.convergent k).pos.trans hql
  have hq_lt1 : (q : ℝ) * |((q : ℝ) * ξ - p)| < 1 := by
    have hmul : (q : ℝ) ^ 2 * |ξ - (p : ℝ) / q| < 1 := by
      calc (q : ℝ) ^ 2 * |ξ - (p : ℝ) / q|
          < (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) := mul_lt_mul_of_pos_left herr (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have heq : (q : ℝ) * |((q : ℝ) * ξ - p)| = (q : ℝ) ^ 2 * |ξ - (p : ℝ) / q| := by
      rw [show (q : ℝ) * ξ - p = (q : ℝ) * (ξ - (p : ℝ) / q) by field_simp,
        abs_mul, abs_of_pos hq_pos, sq, mul_assoc]
    linarith
  have hid := den_convergent_mul_abs_err_add_eq_one ht
  set rk : ℝ := |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num|
  set rk1 : ℝ := |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|
  have hrk_pos : 0 < rk := abs_pos.mpr (neg_one_pow_mul_convergent_err_aux ht).2
  have hrk1_nonneg : 0 ≤ rk1 := abs_nonneg _
  have hqk_pos : (0 : ℤ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
  have hqk1_pos : (0 : ℤ) < (ξ.convergent (k + 1)).den :=
    by exact_mod_cast (ξ.convergent (k + 1)).pos
  have hqlZ : ((ξ.convergent k).den : ℤ) < q := by exact_mod_cast hql
  have hquZ : (q : ℤ) < (ξ.convergent (k + 1)).den := by exact_mod_cast hqu
  have hdecomp : ∃ α β : ℤ,
      (q : ℤ) = α * (ξ.convergent k).den + β * (ξ.convergent (k + 1)).den ∧
      p = α * (ξ.convergent k).num + β * (ξ.convergent (k + 1)).num ∧
      (α * β < 0 → |(q : ℝ) * ξ - p| = |(α : ℝ)| * rk + |(β : ℝ)| * rk1) := by
    by_cases ht1 : (of ξ).TerminatedAt (k + 1)
    · obtain ⟨α, β, hq_eq, hp_eq, habs⟩ := unimodular_decomp_term ht ht1 p q
      have hden1 : ((ξ.convergent (k + 1)).den : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ξ.convergent (k + 1)).pos.ne'
      have hξ : ξ = ξ.convergent (k + 1) := by
        rw [← convs_eq_convergent]; exact of_correctness_of_terminatedAt ht1
      have hrk1_zero : rk1 = 0 := by
        change |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| = 0
        rw [show ((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num =
            ((ξ.convergent (k + 1)).den : ℝ) * (ξ - ξ.convergent (k + 1)) by
          rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden1],
          sub_eq_zero.mpr hξ, mul_zero, abs_zero]
      exact ⟨α, β, hq_eq, hp_eq, fun _ ↦ by rw [habs, hrk1_zero, mul_zero, add_zero]⟩
    · exact unimodular_decomp_abs ht ht1 p q
  obtain ⟨α, β, hq_eq, hp_eq, habs⟩ := hdecomp
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp only [zero_mul, add_zero] at hq_eq hp_eq
    have hα_pos : 0 < α := by nlinarith
    have hα_nat_dvd_q : α.natAbs ∣ q := by
      have h : (α.natAbs : ℤ) ∣ (q : ℤ) := by
        rw [hq_eq, Int.natAbs_of_nonneg hα_pos.le]
        exact dvd_mul_right α _
      exact Int.natCast_dvd_natCast.mp h
    have hα_nat_dvd_p : α.natAbs ∣ p.natAbs := by
      rw [← Int.natCast_dvd, hp_eq, Int.natAbs_of_nonneg hα_pos.le]
      exact dvd_mul_right α _
    have hα_dvd1 : α.natAbs ∣ 1 := hcop ▸ Nat.dvd_gcd hα_nat_dvd_p hα_nat_dvd_q
    have hα1 : α = 1 := by
      have := Nat.eq_one_of_dvd_one hα_dvd1
      omega
    rw [hα1, one_mul] at hq_eq
    omega
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add] at hq_eq
    have hβ_pos : 1 ≤ β := by nlinarith
    nlinarith
  -- Step 1: Rule out same-sign coefficients `(α, β)` using `q_k < q < q_{k+1}`.
  have hαβ : α * β < 0 := by
    by_contra hnonneg
    push Not at hnonneg
    rcases Int.mul_nonneg_iff.mp hnonneg with ⟨hα_nn, hβ_nn⟩ | ⟨hα_np, hβ_np⟩
    · have hα_pos : 1 ≤ α := by omega
      have hβ_pos : 1 ≤ β := by omega
      nlinarith
    · have hα_neg : α ≤ -1 := by omega
      nlinarith
  have herr_abs := habs hαβ
  rw [herr_abs] at hq_lt1
  -- Step 2: Eliminate `α > 0, β < 0` via the continuant identity `q_{k+1} r_k + q_k r_{k+1} = 1`.
  rcases Int.mul_neg_iff.mp hαβ with ⟨hα_pos, hβ_neg⟩ | ⟨hα_neg, hβ_pos⟩
  · exfalso
    set B : ℤ := -β
    have hB_pos : 1 ≤ B := by omega
    have hα_abs : |(α : ℝ)| = α := abs_of_pos (by exact_mod_cast hα_pos)
    have hβ_abs : |(β : ℝ)| = B := by
      rw [show (β : ℝ) = -(B : ℝ) by push_cast [B]; ring, abs_neg,
        abs_of_pos (by exact_mod_cast hB_pos)]
    rw [hα_abs, hβ_abs] at hq_lt1
    have hlt_mulZ : B * (ξ.convergent (k + 1)).den < α * (ξ.convergent k).den := by
      rw [show B = -β from rfl]
      linarith
    have hlt_mulR : (B : ℝ) * (ξ.convergent (k + 1)).den <
        (α : ℝ) * (ξ.convergent k).den := by exact_mod_cast hlt_mulZ
    have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
    have hqkR : ((ξ.convergent k).den : ℝ) < q := by exact_mod_cast hql
    have hαR : (1 : ℝ) ≤ α := by exact_mod_cast hα_pos
    have hstep1 : ((ξ.convergent k).den : ℝ) * ((α : ℝ) * rk) < (q : ℝ) * ((α : ℝ) * rk) :=
      mul_lt_mul_of_pos_right hqkR (mul_pos (by linarith) hrk_pos)
    have hstep2 : (B : ℝ) * ((ξ.convergent (k + 1)).den : ℝ) * rk <
        ((ξ.convergent k).den : ℝ) * ((α : ℝ) * rk) := by
      nlinarith
    have htail_nn : 0 ≤ (B : ℝ) * ((q : ℝ) - (ξ.convergent k).den) * rk1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hrk1_nonneg
    have hid' : (B : ℝ) * ((ξ.convergent (k + 1)).den : ℝ) * rk + (B : ℝ) * (q : ℝ) * rk1 =
        (B : ℝ) + (B : ℝ) * ((q : ℝ) - (ξ.convergent k).den) * rk1 := by
      linear_combination (B : ℝ) * hid
    linarith
  -- Step 3: With `α = -A < 0` and `β > 0`, eliminate `β ≥ 2` and classify `β = 1`.
  · set A : ℤ := -α
    have hA_pos : 1 ≤ A := by omega
    have hα_abs : |(α : ℝ)| = A := by
      rw [show (α : ℝ) = -(A : ℝ) by push_cast [A]; ring, abs_neg,
        abs_of_pos (by exact_mod_cast hA_pos)]
    have hβ_abs : |(β : ℝ)| = β := abs_of_pos (by exact_mod_cast hβ_pos)
    rw [hα_abs, hβ_abs] at hq_lt1
    have hq_diff : (q : ℤ) = β * (ξ.convergent (k + 1)).den - A * (ξ.convergent k).den := by
      rw [hq_eq]; dsimp [A]; ring
    have hp_diff : p = β * (ξ.convergent (k + 1)).num - A * (ξ.convergent k).num := by
      rw [hp_eq]; dsimp [A]; ring
    rcases le_or_gt 2 β with hβ2 | hβ1
    · exfalso
      have hqkR : ((ξ.convergent k).den : ℝ) < q := by exact_mod_cast hql
      have hqk1R : (q : ℝ) < (ξ.convergent (k + 1)).den := by exact_mod_cast hqu
      have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA_pos
      have hβR : (2 : ℝ) ≤ β := by exact_mod_cast hβ2
      have hAqk : (A : ℝ) * (ξ.convergent k).den =
          (β : ℝ) * (ξ.convergent (k + 1)).den - q := by exact_mod_cast (by linarith :
        A * ((ξ.convergent k).den : ℤ) = β * (ξ.convergent (k + 1)).den - q)
      have hqrk_lt1 : (q : ℝ) * rk < 1 := by
        have h1 : (q : ℝ) * rk < ((ξ.convergent (k + 1)).den : ℝ) * rk :=
          mul_lt_mul_of_pos_right hqk1R hrk_pos
        have h2 : ((ξ.convergent (k + 1)).den : ℝ) * rk ≤ 1 := by nlinarith
        linarith
      have hstep1 : ((ξ.convergent k).den : ℝ) * ((A : ℝ) * rk) < (q : ℝ) * ((A : ℝ) * rk) :=
        mul_lt_mul_of_pos_right hqkR (mul_pos (by linarith) hrk_pos)
      have hid_mul : ((ξ.convergent k).den : ℝ) * ((A : ℝ) * rk) + (β : ℝ) * (q : ℝ) * rk1 =
          (β : ℝ) - (q : ℝ) * rk + (β : ℝ) * ((q : ℝ) - (ξ.convergent k).den) * rk1 := by
        calc ((ξ.convergent k).den : ℝ) * ((A : ℝ) * rk) + (β : ℝ) * (q : ℝ) * rk1
            = ((β : ℝ) * (ξ.convergent (k + 1)).den - q) * rk + (β : ℝ) * (q : ℝ) * rk1 := by
              rw [← mul_assoc, mul_comm ((ξ.convergent k).den : ℝ) (A : ℝ), hAqk]
          _ = (β : ℝ) * (((ξ.convergent (k + 1)).den : ℝ) * rk +
                ((ξ.convergent k).den : ℝ) * rk1) - (q : ℝ) * rk +
                (β : ℝ) * ((q : ℝ) - (ξ.convergent k).den) * rk1 := by ring
          _ = (β : ℝ) - (q : ℝ) * rk + (β : ℝ) * ((q : ℝ) - (ξ.convergent k).den) * rk1 := by
              rw [hid, mul_one]
      have hnonneg_tail : 0 ≤ (β : ℝ) * ((q : ℝ) - (ξ.convergent k).den) * rk1 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hrk1_nonneg
      linarith
    · have hβ_eq1 : β = 1 := by omega
      rw [hβ_eq1, one_mul] at hq_diff hp_diff
      rcases eq_or_lt_of_le hA_pos with hA_eq1 | hA2
      · left
        rw [← hA_eq1, one_mul] at hq_diff hp_diff
        refine ⟨hp_diff, ?_⟩
        omega
      · -- Step 4: When `β = 1` and `A ≥ 2`, expand `q_{k+1} = b q_k + q_{k-1}` to get `A = b - 1`.
        rcases eq_or_ne k 0 with rfl | hk_ne0
        · exfalso
          have hden0 : (ξ.convergent 0).den = 1 := by simp [convergent_zero]
          have hq1_eq : (q : ℤ) = (ξ.convergent 1).den - A := by
            simpa [hden0] using hq_diff
          have hAq_ge : ((ξ.convergent 1).den : ℤ) ≤ A * q := by
            have hdiff_id : A * (q : ℤ) - (ξ.convergent 1).den =
                (A - 2) * ((ξ.convergent 1).den - A - 2) + ((ξ.convergent 1).den - 4) := by
              rw [hq1_eq]; ring
            have h1 : 0 ≤ (A - 2) * (((ξ.convergent 1).den : ℤ) - A - 2) := by
              rw [hden0] at hql
              exact mul_nonneg (by omega) (by omega)
            rw [hden0] at hql
            linarith
          have hAqR : ((ξ.convergent 1).den : ℝ) ≤ (A : ℝ) * q := by exact_mod_cast hAq_ge
          have hqkR : ((ξ.convergent 0).den : ℝ) < q := by exact_mod_cast hql
          have hstep1 : ((ξ.convergent 1).den : ℝ) * rk ≤ (q : ℝ) * ((A : ℝ) * rk) := by
            rw [← mul_assoc, mul_comm (q : ℝ) (A : ℝ)]
            exact mul_le_mul_of_nonneg_right hAqR hrk_pos.le
          have hstep2 : ((ξ.convergent 0).den : ℝ) * rk1 ≤ (q : ℝ) * ((β : ℝ) * rk1) := by
            rw [hβ_eq1]; simp only [Int.cast_one, one_mul]
            exact mul_le_mul_of_nonneg_right hqkR.le hrk1_nonneg
          linarith
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne0
          obtain ⟨b, _, hq_rec, hp_rec⟩ := den_convergent_succ_eq_partDen_mul_add hk1 ht
          have hq_prev_nonneg : (0 : ℤ) ≤ (ξ.convergent (k - 1)).den := Nat.cast_nonneg _
          have hq_prev_le : ((ξ.convergent (k - 1)).den : ℤ) ≤ (ξ.convergent k).den := by
            exact_mod_cast monotone_den_convergent ξ (Nat.sub_le k 1)
          have hq_expr : (q : ℤ) = ((b : ℤ) - A) * (ξ.convergent k).den +
              ((ξ.convergent (k - 1)).den : ℤ) := by
            rw [hq_diff, hq_rec]; ring
          have hbA_ge1 : 1 ≤ (b : ℤ) - A := by
            by_contra hle
            have hle0 : (b : ℤ) - A ≤ 0 := by omega
            have hmul_np : ((b : ℤ) - A) * ((ξ.convergent k).den : ℤ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hle0 hqk_pos.le
            linarith
          rcases eq_or_lt_of_le hbA_ge1 with hbA1 | hbA2
          · have hA_eq : A = (b : ℤ) - 1 := by omega
            rw [← hbA1, one_mul] at hq_expr
            right
            refine ⟨hk1, ?_, by exact_mod_cast hq_expr⟩
            rw [hp_diff, hp_rec, hA_eq]; ring
          · exfalso
            have hAq_ge : ((ξ.convergent (k + 1)).den : ℤ) ≤ A * q := by
              have hdiff_id : A * (q : ℤ) - (ξ.convergent (k + 1)).den =
                  ((A - 2) * ((b : ℤ) - A - 2) + ((b : ℤ) - 4)) * (ξ.convergent k).den +
                    (A - 1) * ((ξ.convergent (k - 1)).den : ℤ) := by
                rw [hq_expr, hq_rec]; ring
              have h1 : 0 ≤ (A - 2) * ((b : ℤ) - A - 2) :=
                mul_nonneg (by omega) (by omega)
              have h3 : 0 ≤ (A - 1) * ((ξ.convergent (k - 1)).den : ℤ) :=
                mul_nonneg (by omega) hq_prev_nonneg
              have h4 : 0 ≤ ((A - 2) * ((b : ℤ) - A - 2) + ((b : ℤ) - 4)) *
                  ((ξ.convergent k).den : ℤ) :=
                mul_nonneg (by linarith) hqk_pos.le
              linarith
            have hAqR : ((ξ.convergent (k + 1)).den : ℝ) ≤ (A : ℝ) * q := by
              exact_mod_cast hAq_ge
            have hqkR : ((ξ.convergent k).den : ℝ) < q := by exact_mod_cast hql
            have hstep1 : ((ξ.convergent (k + 1)).den : ℝ) * rk ≤ (q : ℝ) * ((A : ℝ) * rk) := by
              rw [← mul_assoc, mul_comm (q : ℝ) (A : ℝ)]
              exact mul_le_mul_of_nonneg_right hAqR hrk_pos.le
            have hstep2 : ((ξ.convergent k).den : ℝ) * rk1 ≤ (q : ℝ) * ((β : ℝ) * rk1) := by
              rw [hβ_eq1]; simp only [Int.cast_one, one_mul]
              exact mul_le_mul_of_nonneg_right hqkR.le hrk1_nonneg
            linarith

/-- **Fatou–Khinchin–Lang theorem** (reduced integer-pair form): if `1 ≤ q`,
`Nat.Coprime p.natAbs q`, and `|ξ - p / q| < 1 / q ^ 2`, then `(p, q)` is either a regular
continued-fraction convergent `(p_k(ξ), q_k(ξ))`, the `0`-th intermediate sum `(⌊ξ⌋ + 1, 1)`,
or an extreme intermediate fraction `(p_{k+1}(ξ) - p_k(ξ), q_{k+1}(ξ) - q_k(ξ))` or
`(p_k(ξ) + p_{k-1}(ξ), q_k(ξ) + q_{k-1}(ξ))` (`1 ≤ k`) for some non-terminated step `k`. -/
theorem exists_convergent_or_intermediate_of_abs_sub_lt_inv_sq {ξ : ℝ} {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (herr : |ξ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2) :
    (∃ k : ℕ, p = (ξ.convergent k).num ∧ q = (ξ.convergent k).den) ∨
    (p = (ξ.convergent 0).num + 1 ∧ q = 1) ∨
    (∃ k : ℕ, ¬(of ξ).TerminatedAt k ∧
      ((p = (ξ.convergent (k + 1)).num - (ξ.convergent k).num ∧
        q = (ξ.convergent (k + 1)).den - (ξ.convergent k).den) ∨
      (1 ≤ k ∧
        p = (ξ.convergent k).num + (ξ.convergent (k - 1)).num ∧
        q = (ξ.convergent k).den + (ξ.convergent (k - 1)).den))) := by
  classical
  -- Step 1: Handle `q = 1`, where `|ξ - p| < 1` leaves only `⌊ξ⌋` and `⌊ξ⌋ + 1`.
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [Nat.cast_one, div_one, one_pow] at herr
    have hfl := Int.floor_le ξ
    have hlt := Int.lt_floor_add_one ξ
    rcases le_or_gt p ⌊ξ⌋ with hp_le | hp_gt
    · have hp_eq : p = ⌊ξ⌋ := by
        by_contra hne
        have hp_le1 : (p : ℝ) ≤ ⌊ξ⌋ - 1 := by exact_mod_cast (show p ≤ ⌊ξ⌋ - 1 by omega)
        rw [abs_of_nonneg (by linarith)] at herr
        linarith
      exact Or.inl ⟨0, by simp [convergent_zero, hp_eq]⟩
    · have hp_eq : p = ⌊ξ⌋ + 1 := by
        by_contra hne
        have hp_ge2 : (⌊ξ⌋ : ℝ) + 2 ≤ p := by exact_mod_cast (show ⌊ξ⌋ + 2 ≤ p by omega)
        rw [abs_of_nonpos (by linarith)] at herr
        linarith
      exact Or.inr (Or.inl ⟨by simp [convergent_zero, hp_eq], rfl⟩)
  -- Step 2: For `q ≥ 2`, either some convergent denominator exceeds `q` (bracket + window lemma),
  -- or all convergent denominators stay `≤ q` and the continued fraction terminates.
  · by_cases hex : ∃ m : ℕ, q < (ξ.convergent m).den
    · let m := Nat.find hex
      have hm_spec : q < (ξ.convergent m).den := Nat.find_spec hex
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
        rw [hm0, convergent_zero] at hm_spec; simp at hm_spec; omega
      obtain ⟨k, hmk⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne0
      rw [hmk] at hm_spec
      have hk_le : (ξ.convergent k).den ≤ q := not_lt.mp (Nat.find_min hex (by omega : k < m))
      have htk : ¬(of ξ).TerminatedAt k := fun ht ↦ by
        rw [convergent_eq_of_terminatedAt_aux k.le_succ ht] at hm_spec
        exact hm_spec.not_ge hk_le
      rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
      · refine Or.inl ⟨k, ?_, hk_eq.symm⟩
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
        have hqR_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        have hp_err : |((ξ.convergent k).den : ℝ) * ξ - p| < 1 / 2 := by
          have h1 : |((q : ℝ) * ξ - p)| < 1 / (q : ℝ) := by
            calc |((q : ℝ) * ξ - p)|
                = (q : ℝ) * |ξ - (p : ℝ) / q| := by
                  rw [show (q : ℝ) * ξ - p = (q : ℝ) * (ξ - (p : ℝ) / q) by field_simp,
                    abs_mul, abs_of_pos hq_pos]
              _ < (q : ℝ) * (1 / (q : ℝ) ^ 2) := mul_lt_mul_of_pos_left herr hq_pos
              _ = 1 / (q : ℝ) := by field_simp
          have h2 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hqR_ge2
          have hlin : (q : ℝ) * ξ - p = ((ξ.convergent k).den : ℝ) * ξ - p := by rw [hk_eq]
          rw [← hlin]; linarith
        have hid := den_convergent_mul_abs_err_add_eq_one htk
        have hqk1_ge3 : (3 : ℝ) ≤ (ξ.convergent (k + 1)).den := by
          exact_mod_cast (by omega : 3 ≤ (ξ.convergent (k + 1)).den)
        have hrk1_nonneg :
            0 ≤ |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| :=
          abs_nonneg _
        have hpk_err : |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| < 1 / 2 := by
          nlinarith
        have hdiff : |((p - (ξ.convergent k).num : ℤ) : ℝ)| < 1 := by
          calc |((p - (ξ.convergent k).num : ℤ) : ℝ)|
              = |(((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num) -
                  (((ξ.convergent k).den : ℝ) * ξ - p)| := by push_cast; ring_nf
            _ ≤ |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| +
                  |((ξ.convergent k).den : ℝ) * ξ - p| := abs_sub _ _
            _ < 1 := by linarith
        exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))
      · exact Or.inr (Or.inr ⟨k, htk,
          exists_intermediate_of_den_convergent_lt_of_abs_sub_lt_inv_sq
            htk hk_lt hm_spec hcop herr⟩)
    · push Not at hex
      set M := max q 5 + 1
      have hterm : (of ξ).TerminatedAt (M - 1) := by
        by_contra hnot
        have hfibR : (Nat.fib (M + 1) : ℝ) ≤ (of ξ).dens M :=
          succ_nth_fib_le_of_nth_den (Or.inr hnot)
        rw [← den_convergent] at hfibR
        have hfib : Nat.fib (M + 1) ≤ (ξ.convergent M).den := by exact_mod_cast hfibR
        have hM_le_fib : M ≤ Nat.fib M := Nat.le_fib_self (by omega)
        have hfib_mono : Nat.fib M ≤ Nat.fib (M + 1) := Nat.fib_le_fib_succ
        have hden_le : (ξ.convergent M).den ≤ q := hex M
        omega
      set N := M - 1
      have hξ : ξ = ξ.convergent N := by
        rw [← convs_eq_convergent]; exact of_correctness_of_terminatedAt hterm
      have hrat : (p : ℚ) / q = ξ.convergent N := by
        by_contra hne
        set r := ξ.convergent N
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
        have hr_pos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
        have hnum_ne : (r.num : ℤ) * q - p * r.den ≠ 0 := by
          intro hz
          apply hne
          have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hrQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
          rw [← Rat.num_div_den r, div_eq_div_iff hqQ hrQ]
          exact_mod_cast (by linarith : p * (r.den : ℤ) = r.num * q)
        have hnum_abs : (1 : ℝ) ≤ |((r.num : ℝ) * q - p * r.den)| := by
          exact_mod_cast Int.one_le_abs hnum_ne
        have hsub_eq : ξ - (p : ℝ) / q =
            (((r.num : ℤ) * q - p * r.den : ℤ) : ℝ) / ((q : ℝ) * r.den) := by
          rw [hξ, Rat.cast_def]; push_cast; field_simp
        have hlb : 1 / ((q : ℝ) * r.den) ≤ |ξ - (p : ℝ) / q| := by
          rw [hsub_eq, abs_div, abs_of_pos (mul_pos hq_pos hr_pos)]
          push_cast
          exact div_le_div_of_nonneg_right hnum_abs (mul_pos hq_pos hr_pos).le
        have hr_le_q : (r.den : ℝ) ≤ q := by exact_mod_cast hex N
        have hinv_le : 1 / (q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * r.den) := by
          rw [sq]
          exact one_div_le_one_div_of_le (mul_pos hq_pos hr_pos) (by gcongr)
        linarith
      have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
      have hnum_eq : p = ((p : ℚ) / q).num := by
        simpa using (Rat.num_div_eq_of_coprime hqZ hcop).symm
      have hden_eq : q = ((p : ℚ) / q).den := by
        simpa using (Rat.den_div_eq_of_coprime hqZ hcop).symm
      exact Or.inl ⟨N, hnum_eq.trans (congrArg Rat.num hrat), hden_eq.trans (congrArg Rat.den hrat)⟩

/-- **Fatou–Khinchin–Lang theorem** (reduced `ℚ` quotient form): every rational `r : ℚ` with
`|ξ - r| < 1 / r.den ^ 2` equals either a regular continued-fraction convergent `ξ.convergent k`,
the `0`-th intermediate sum `(ξ.convergent 0).num + 1`, or an extreme intermediate fraction
`(p_{k+1} - p_k) / (q_{k+1} - q_k)` or `(p_k + p_{k-1}) / (q_k + q_{k-1})` (`1 ≤ k`) for some
non-terminated step `k`. -/
theorem exists_rat_convergent_or_intermediate_of_abs_sub_lt_inv_sq {ξ : ℝ} {r : ℚ}
    (herr : |ξ - r| < 1 / (r.den : ℝ) ^ 2) :
    (∃ k : ℕ, r = ξ.convergent k) ∨
    (r = ((ξ.convergent 0).num + 1 : ℤ)) ∨
    (∃ k : ℕ, ¬(of ξ).TerminatedAt k ∧
      (r = (((ξ.convergent (k + 1)).num - (ξ.convergent k).num : ℤ) : ℚ) /
          (((ξ.convergent (k + 1)).den : ℤ) - (ξ.convergent k).den) ∨
        (1 ≤ k ∧
          r = (((ξ.convergent k).num + (ξ.convergent (k - 1)).num : ℤ) : ℚ) /
            (((ξ.convergent k).den : ℤ) + (ξ.convergent (k - 1)).den)))) := by
  have hcast : |ξ - (r.num : ℝ) / r.den| < 1 / (r.den : ℝ) ^ 2 := by
    simpa [Rat.cast_def] using herr
  rcases exists_convergent_or_intermediate_of_abs_sub_lt_inv_sq r.pos r.reduced hcast with
    ⟨k, hp, hq⟩ | ⟨hp, hq⟩ | ⟨k, htk, ⟨hp, hq⟩ | ⟨hk1, hp, hq⟩⟩
  · exact Or.inl ⟨k, by rw [← Rat.num_div_den r, hp, hq, Rat.num_div_den]⟩
  · exact Or.inr (Or.inl <| by rw [← Rat.num_div_den r, hp, hq]; simp)
  · have hle : (ξ.convergent k).den ≤ (ξ.convergent (k + 1)).den :=
      monotone_den_convergent ξ k.le_succ
    refine Or.inr (Or.inr ⟨k, htk, Or.inl ?_⟩)
    rw [← Rat.num_div_den r, hp, hq]
    push_cast [hle]
    rfl
  · refine Or.inr (Or.inr ⟨k, htk, Or.inr ⟨hk1, ?_⟩⟩)
    rw [← Rat.num_div_den r, hp, hq]
    push_cast
    rfl

/-- **Fatou–Khinchin–Lang theorem** (unreduced `(u, v) ∈ ℤ × ℕ` quotient form): if `1 ≤ v` and
`|ξ - u / v| < 1 / v ^ 2`, then `(u : ℚ) / v` equals either a convergent `ξ.convergent k`,
`(ξ.convergent 0).num + 1`, or an extreme intermediate fraction
`(p_{k+1} - p_k) / (q_{k+1} - q_k)` or `(p_k + p_{k-1}) / (q_k + q_{k-1})` (`1 ≤ k`) for some
non-terminated step `k`. -/
theorem exists_rat_convergent_or_intermediate_of_abs_sub_div_lt_inv_sq {ξ : ℝ} {u : ℤ} {v : ℕ}
    (hv : 1 ≤ v) (herr : |ξ - (u : ℝ) / v| < 1 / (v : ℝ) ^ 2) :
    (∃ k : ℕ, (u : ℚ) / v = ξ.convergent k) ∨
    ((u : ℚ) / v = ((ξ.convergent 0).num + 1 : ℤ)) ∨
    (∃ k : ℕ, ¬(of ξ).TerminatedAt k ∧
      ((u : ℚ) / v = (((ξ.convergent (k + 1)).num - (ξ.convergent k).num : ℤ) : ℚ) /
          (((ξ.convergent (k + 1)).den : ℤ) - (ξ.convergent k).den) ∨
        (1 ≤ k ∧
          (u : ℚ) / v = (((ξ.convergent k).num + (ξ.convergent (k - 1)).num : ℤ) : ℚ) /
            (((ξ.convergent k).den : ℤ) + (ξ.convergent (k - 1)).den)))) := by
  set r : ℚ := (u : ℚ) / v
  have hdvd : r.den ∣ v := by
    simpa [r, div_eq_mul_inv, Rat.inv_natCast_den_of_pos hv] using
      Rat.mul_den_dvd (u : ℚ) (v : ℚ)⁻¹
  have hden_le : (r.den : ℝ) ≤ v := by exact_mod_cast Nat.le_of_dvd hv hdvd
  have herr_r : |ξ - r| < 1 / (r.den : ℝ) ^ 2 := by
    have hcast : (r : ℝ) = (u : ℝ) / v := by simp [r]
    rw [hcast]
    refine herr.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith
  exact exists_rat_convergent_or_intermediate_of_abs_sub_lt_inv_sq herr_r

/-! ### Sharpness and irrational benchmark witnesses -/

private lemma convergent_one_div_nat {n : ℕ} (hn : 2 ≤ n) :
    ((1 / (n : ℝ)).convergent 0 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → (1 / (n : ℝ)).convergent k = 1 / (n : ℚ)) := by
  set ξ : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1n_lt : ξ < 1 := by
    dsimp [ξ]; rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 1 < n)
  have hfl0 : ⌊ξ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [ξ], by norm_num; exact h1n_lt⟩
  have hfr0 : Int.fract ξ = ξ := by simp [Int.fract, hfl0]
  have hs0 : IntFractPair.stream ξ 0 = some ⟨0, ξ⟩ := by
    simp [IntFractPair.stream, IntFractPair.of, hfl0, hfr0]
  have hs1 : IntFractPair.stream ξ 1 = some ⟨n, 0⟩ := by
    have hne : ξ ≠ 0 := by dsimp [ξ]; positivity
    rw [IntFractPair.stream_succ_of_some hs0 hne]
    have hinv : ξ⁻¹ = (n : ℝ) := by dsimp [ξ]; simp
    simp [IntFractPair.of, hinv, Int.fract_natCast]
  have hs2 : IntFractPair.stream ξ 2 = none :=
    IntFractPair.stream_eq_none_of_fr_eq_zero hs1 rfl
  have ht1 : (of ξ).TerminatedAt 1 :=
    of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hs2
  have hconv0 : ξ.convergent 0 = 0 := by simp [convergent_zero, hfl0]
  have hconv1 : ξ.convergent 1 = 1 / (n : ℚ) :=
    Rat.cast_injective (α := ℝ) <| by
      rw [← convs_eq_convergent, ← of_correctness_of_terminatedAt ht1]
      simp [ξ]
  refine ⟨hconv0, fun k hk ↦ (convergent_eq_of_terminatedAt_aux hk ht1).trans hconv1⟩

/-- Sharpness of Legendre's `< 1 / (2 v ^ 2)` bound: at `ξ = 1 / 2`, `u = 1`, `v = 1`, one has
`|1 / 2 - 1 / 1| ≤ 1 / (2 * 1 ^ 2)` while `1` is not a regular continued-fraction convergent of
`1 / 2` (whose convergents are `0` and `1 / 2`). -/
theorem not_legendre_le_half_witness :
    let ξ : ℝ := 1 / 2
    let u : ℤ := 1
    let v : ℕ := 1
    |ξ - (u : ℝ) / v| ≤ 1 / (2 * (v : ℝ) ^ 2) ∧ ∀ k : ℕ, (u : ℚ) / v ≠ ξ.convergent k := by
  intro ξ u v
  obtain ⟨hconv0, hconv_ge1⟩ := convergent_one_div_nat (n := 2) (by decide)
  refine ⟨by norm_num [ξ, u, v], fun k h ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show ξ = 1 / ((2 : ℕ) : ℝ) by norm_num [ξ], hconv0] at h; norm_num [u, v] at h
  · rw [show ξ = 1 / ((2 : ℕ) : ℝ) by norm_num [ξ],
      hconv_ge1 k (Nat.pos_of_ne_zero hk0)] at h
    norm_num [u, v] at h

/-- Sharpness of the Fatou–Khinchin–Lang `< 1 / v ^ 2` bound: at `ξ = 1 / 4`, `u = 1`, `v = 2`,
one has `|1 / 4 - 1 / 2| = 1 / 2 ^ 2`, yet `1 / 2` is neither a convergent of `1 / 4` nor any
adjacent intermediate fraction `(p_j ± p_{j-1}) / (q_j ± q_{j-1})` (including `(1, 0)` as the
`(-1)`-st pair). -/
theorem not_fatou_khinchin_lang_le_witness :
    let ξ : ℝ := 1 / 4
    let u : ℤ := 1
    let v : ℕ := 2
    |ξ - (u : ℝ) / v| ≤ 1 / (v : ℝ) ^ 2 ∧
      (∀ k : ℕ, (u : ℚ) / v ≠ ξ.convergent k) ∧
      (u : ℚ) / v ≠ ((ξ.convergent 0).num + 1 : ℤ) ∧
      (u : ℚ) / v ≠ ((ξ.convergent 0).num - 1 : ℤ) ∧
      (∀ k : ℕ, 1 ≤ k →
        (u : ℚ) / v ≠ (((ξ.convergent k).num + (ξ.convergent (k - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent k).den : ℤ) + (ξ.convergent (k - 1)).den) ∧
        (u : ℚ) / v ≠ (((ξ.convergent k).num - (ξ.convergent (k - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent k).den : ℤ) - (ξ.convergent (k - 1)).den)) := by
  intro ξ u v
  obtain ⟨hconv0, hconv_ge1⟩ := convergent_one_div_nat (n := 4) (by decide)
  have hc0 : ξ.convergent 0 = 0 := by simpa [ξ] using hconv0
  have hc1 : ∀ k : ℕ, 1 ≤ k → ξ.convergent k = 1 / 4 := by
    intro k hk; simpa [ξ] using hconv_ge1 k hk
  refine ⟨by norm_num [ξ, u, v], fun k h ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [hc0] at h; norm_num [u, v] at h
    · rw [hc1 k (Nat.pos_of_ne_zero hk0)] at h; norm_num [u, v] at h
  · simp [hc0, u, v]
  · simp [hc0, u, v]; norm_num
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp only [Nat.sub_self, hc0, hc1 1 le_rfl]; norm_num [u, v]
    · simp only [hc1 k hk, hc1 (k - 1) (by omega)]; norm_num [u, v]

/-- Necessity of the `0`-th intermediate term `(⌊ξ⌋ + 1) / 1` (the `j = 0` case with
`(-1)`-st pair `(1, 0)`): at `ξ = 1 / 3`, `(u, v) = (1, 1)` satisfies `|1 / 3 - 1 / 1| < 1 / 1^2`,
and equals `⌊1 / 3⌋ + 1`, whereas it is neither a convergent nor `(p_k ± p_{k-1}) / (q_k ± q_{k-1})`
for any `1 ≤ k`. -/
theorem not_fatou_khinchin_lang_one_le_index_witness :
    let ξ : ℝ := 1 / 3
    let u : ℤ := 1
    let v : ℕ := 1
    |ξ - (u : ℝ) / v| < 1 / (v : ℝ) ^ 2 ∧
      (∀ k : ℕ, (u : ℚ) / v ≠ ξ.convergent k) ∧
      (∀ k : ℕ, 1 ≤ k →
        (u : ℚ) / v ≠ (((ξ.convergent k).num + (ξ.convergent (k - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent k).den : ℤ) + (ξ.convergent (k - 1)).den) ∧
        (u : ℚ) / v ≠ (((ξ.convergent k).num - (ξ.convergent (k - 1)).num : ℤ) : ℚ) /
          (((ξ.convergent k).den : ℤ) - (ξ.convergent (k - 1)).den)) := by
  intro ξ u v
  obtain ⟨hconv0, hconv_ge1⟩ := convergent_one_div_nat (n := 3) (by decide)
  have hc0 : ξ.convergent 0 = 0 := by simpa [ξ] using hconv0
  have hc1 : ∀ k : ℕ, 1 ≤ k → ξ.convergent k = 1 / 3 := by
    intro k hk; simpa [ξ] using hconv_ge1 k hk
  refine ⟨by norm_num [ξ, u, v], fun k h ↦ ?_, fun k hk ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [hc0] at h; norm_num [u, v] at h
    · rw [hc1 k (Nat.pos_of_ne_zero hk0)] at h; norm_num [u, v] at h
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp only [Nat.sub_self, hc0, hc1 1 le_rfl]; norm_num [u, v]
    · simp only [hc1 k hk, hc1 (k - 1) (by omega)]; norm_num [u, v]

/-- Irrational intermediate-fraction benchmark: at `ξ = √2`, `(4, 3)` satisfies
`|√2 - 4 / 3| < 1 / 3 ^ 2` and realizes `(p_1 + p_0, q_1 + q_0) = (3 + 1, 2 + 1)` rather than a
regular continued-fraction convergent. -/
theorem intermediate_sqrt_two_four_three :
    |√2 - (4 : ℝ) / 3| < 1 / (3 : ℝ) ^ 2 ∧
      (4 : ℤ) = (Real.convergent √2 1).num + (Real.convergent √2 0).num ∧
      (3 : ℕ) = (Real.convergent √2 1).den + (Real.convergent √2 0).den := by
  have hlo : (7 / 5 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hhi : √2 < (13 / 9 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 13 / 9)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hfl1 : ⌊√2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hs0 : IntFractPair.stream √2 0 = some ⟨1, √2 - 1⟩ := by
    simp [IntFractPair.stream, IntFractPair.of, Int.fract, hfl1]
  have hs1 : IntFractPair.stream √2 1 = some ⟨2, √2 - 1⟩ := by
    have hfr0 : √2 - 1 ≠ 0 := by linarith
    have hinv : (√2 - 1)⁻¹ = √2 + 1 := by
      have hmul : (√2 - 1) * (√2 + 1) = 1 := by nlinarith [Real.sq_sqrt zero_le_two]
      exact inv_eq_of_mul_eq_one_right hmul
    have hfl2 : ⌊√2 + 1⌋ = 2 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [IntFractPair.stream_succ_of_some hs0 hfr0]
    simp [IntFractPair.of, hinv, Int.fract, hfl2]; ring
  have hconv0 : (√2).convergent 0 = 1 := by simp [convergent_zero, hfl1]
  have hs_head : (of √2).s.get? 0 = some ⟨1, 2⟩ := by
    have h1 := get?_of_eq_some_of_succ_get?_intFractPair_stream hs1
    simpa using h1
  have hconv1 : (√2).convergent 1 = 3 / 2 := by
    have hnum1 : (((√2).convergent 1).num : ℝ) = 3 := by
      rw [num_convergent, first_num_eq hs_head, of_h_eq_floor, hfl1]
      norm_num
    have hden1 : (((√2).convergent 1).den : ℝ) = 2 := by
      rw [den_convergent, first_den_eq hs_head]
    rw [← (Rat.cast_injective (α := ℝ)).eq_iff, Rat.cast_def, hnum1, hden1]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [hconv0, hconv1]; norm_num
  · rw [hconv0, hconv1]; norm_num

end Real
