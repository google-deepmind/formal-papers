module

public import PaperLib.Probability.Concentration.OrliczMomentExpansion

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Integer-Cleared Shifted-Polynomial Certificates for Orlicz Discriminant Positivity

This module implements the shifted-polynomial verification layer for the Leskelä–Zhukov (2026,
*Electronic Communications in Probability*, Theorem 1.1) sharp variance-proxy constant $\log 2$:

- Expanding `orliczExpWeight x - orliczCenterCoeff m * u^m` and `u * (u^m - 1)^2` in powers of
  the shifted variable $v = x^2 / \log 2 - 1 \ge 0$ using $\log 2 > \frac{9}{13}$ reduces the
  even-gap nonnegativity and quadratic discriminant inequalities for intermediate indices
  $1 \le k \le 6$ ($m = k + 1 \in \{2, \dots, 7\}$) to pure integer convolution checks.
- It also supplies the explicit quadratic shifted lower bound on `orliczExpWeight x - (1/3) u^2`
  for $u \ge 1$ used in the initial index $k = 0$.

## Main declarations

- `ProbabilityTheory.orliczExpWeight_sub_center_two_ge`: explicit shifted-polynomial lower bound
  on `orliczExpWeight x - (1 / 3) * (x ^ 2 / Real.log 2) ^ 2` for `1 ≤ x ^ 2 / Real.log 2`.
- `ProbabilityTheory.orliczDiscriminant_one_to_six`: quadratic discriminant inequality for
  `1 ≤ k ≤ 6` on `1 ≤ x ^ 2 / Real.log 2`.

## References

* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real Set

namespace ProbabilityTheory

private lemma log_two_gt_nine_thirteenths : (9 / 13 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma sum_mul_sum_eq_sum_range (A B : ℕ) (f g : ℕ → ℝ) (v : ℝ) :
    (∑ i ∈ Finset.range (A + 1), f i * v ^ i) *
        (∑ j ∈ Finset.range (B + 1), g j * v ^ j) =
      ∑ r ∈ Finset.range (A + B + 1),
        (∑ i ∈ Finset.range (r + 1),
          (if i ≤ A then f i else 0) * (if r - i ≤ B then g (r - i) else 0)) * v ^ r := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  have hlin : ∑ r ∈ Finset.range (A + B + 1),
      (∑ i ∈ Finset.range (r + 1),
        (if i ≤ A then f i else 0) * (if r - i ≤ B then g (r - i) else 0)) * v ^ r =
      ∑ p ∈ (Finset.range (A + B + 1)).sigma (fun r ↦ Finset.range (r + 1)),
        (if p.2 ≤ A then f p.2 else 0) * (if p.1 - p.2 ≤ B then g (p.1 - p.2) else 0) *
          v ^ p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul _ _ _
  rw [hlin]
  let S := (Finset.range (A + B + 1)).sigma (fun r ↦ Finset.range (r + 1))
  have hS_split : ∑ p ∈ S,
      (if p.2 ≤ A then f p.2 else 0) * (if p.1 - p.2 ≤ B then g (p.1 - p.2) else 0) * v ^ p.1 =
      ∑ p ∈ S.filter (fun p ↦ p.2 ≤ A ∧ p.1 - p.2 ≤ B), f p.2 * g (p.1 - p.2) * v ^ p.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.2 ≤ A ∧ p.1 - p.2 ≤ B)]
    have hzero : ∑ p ∈ S.filter (fun p ↦ ¬ (p.2 ≤ A ∧ p.1 - p.2 ≤ B)),
        (if p.2 ≤ A then f p.2 else 0) * (if p.1 - p.2 ≤ B then g (p.1 - p.2) else 0) *
          v ^ p.1 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hnot := (Finset.mem_filter.mp hp).2
        by_cases hA : p.2 ≤ A <;> by_cases hB : p.1 - p.2 ≤ B
        · exact (hnot ⟨hA, hB⟩).elim
        · simp [hB]
        · simp [hA]
        · simp [hA, hB]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hok := (Finset.mem_filter.mp hp).2
    simp [hok.1, hok.2]
  rw [hS_split]
  symm
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
  · intro p1 _ p2 _ heq
    have h2 : p1.1 = p2.1 := by simpa using congrArg Sigma.snd heq
    have h1 : p1.1 + p1.2 = p2.1 + p2.2 := by simpa using congrArg Sigma.fst heq
    ext <;> omega
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hA, hB⟩
    rcases Finset.mem_sigma.mp hqS with ⟨_, hqr⟩
    rw [Finset.mem_range] at hqr
    refine ⟨(q.2, q.1 - q.2), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    rcases q with ⟨q1, q2⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
    dsimp only at hA hB hqr ⊢
    omega
  · intro p _
    simp only [Nat.add_sub_cancel_left]
    rw [pow_add]
    ring

private def vDen (M m : ℕ) : ℕ :=
  18 * 13 ^ M * M.factorial * (2 * m).factorial

private def vCoeffZ (M m r : ℕ) : ℤ :=
  (∑ j ∈ Finset.range (M + 1),
    if r ≤ j then
      if j = 0 then ((5 * 13 ^ M * M.factorial * (2 * m).factorial : ℕ) : ℤ)
      else ((9 ^ j * 13 ^ (M + 1 - j) * (M.factorial / j.factorial) *
        (2 * m).factorial * Nat.choose j r : ℕ) : ℤ)
    else 0) -
  if r ≤ m then
    ((18 * 13 ^ M * M.factorial * (2 ^ m * m.factorial) * Nat.choose m r : ℕ) : ℤ)
  else 0

private def uSubOneCoeffZ (m j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ m then (Nat.choose m j : ℤ) else 0

private def sqCoeffZ (m r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r + 1), uSubOneCoeffZ m i * uSubOneCoeffZ m (r - i)

private def bCoeffZ (m r : ℕ) : ℤ :=
  sqCoeffZ m r + if r = 0 then 0 else sqCoeffZ m (r - 1)

private def convZ (m M r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r + 1),
    (if i ≤ M then vCoeffZ M m i else 0) *
      (if r - i ≤ M + 1 then vCoeffZ (M + 1) (m + 1) (r - i) else 0)

private def checkVPolyZ (m M dNum dDen : ℕ) : Bool :=
  (List.range (M + 1)).all (fun r ↦ decide (0 ≤ vCoeffZ M m r)) &&
  (List.range (M + 2)).all (fun s ↦ decide (0 ≤ vCoeffZ (M + 1) (m + 1) s)) &&
  (List.range (2 * m + 2)).all (fun r ↦
    decide (bCoeffZ m r * ((dDen * 2 ^ (2 * m + 1) * m.factorial * (m + 1).factorial *
      vDen M m * vDen (M + 1) (m + 1) : ℕ) : ℤ) ≤
      ((dNum * ((2 * m + 1).factorial ^ 2) : ℕ) : ℤ) * convZ m M r))

private noncomputable def loCoeff913 (j : ℕ) : ℝ :=
  if j = 0 then 5 / 18 else (9 : ℝ) ^ (j - 1) / (13 ^ (j - 1) * 2 * (j.factorial : ℝ))

private lemma loCoeff913_le (j : ℕ) : loCoeff913 j ≤ orliczPolyCoeff j := by
  have hL9 : (9 / 13 : ℝ) ≤ Real.log 2 := log_two_gt_nine_thirteenths.le
  rcases j with _ | j
  · simp only [loCoeff913, ↓reduceIte, orliczPolyCoeff_zero]
    have hinv : 1 / (2 * Real.log 2) ≤ 1 / (2 * (9 / 13 : ℝ)) := by gcongr
    linarith [show (5 / 18 : ℝ) = 1 - 1 / (2 * (9 / 13 : ℝ)) by norm_num]
  · simp only [loCoeff913, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, orliczPolyCoeff_succ]
    have hdiv : (9 : ℝ) ^ j / (13 ^ j * 2 * ((j + 1).factorial : ℝ)) =
        (9 / 13 : ℝ) ^ j / (2 * ((j + 1).factorial : ℝ)) := by
      rw [div_pow]; ring
    rw [hdiv]
    gcongr

private lemma orlicz_sub_center_ge_vSum (x : ℝ)
    (M m : ℕ) (hm : m ≤ M) :
    ∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) *
        (x ^ 2 / Real.log 2 - 1) ^ r ≤
      orliczExpWeight x - (orliczCenterCoeff m : ℝ) * (x ^ 2 / Real.log 2) ^ m := by
  set v := x ^ 2 / Real.log 2 - 1
  have huv : x ^ 2 / Real.log 2 = v + 1 := by ring
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu0 : 0 ≤ x ^ 2 / Real.log 2 := div_nonneg (sq_nonneg x) hLpos.le
  have hpoly : ∑ j ∈ Finset.range (M + 1), loCoeff913 j * (v + 1) ^ j ≤ orliczExpWeight x := by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (orliczExpWeight_ge_poly x M)
    rw [← huv]
    exact mul_le_mul_of_nonneg_right (loCoeff913_le j) (pow_nonneg hu0 j)
  have hexpand : ∀ k ≤ M, (v + 1) ^ k =
      ∑ r ∈ Finset.range (M + 1), (if r ≤ k then (Nat.choose k r : ℝ) else 0) * v ^ r := by
    intro k hk
    rw [add_pow]
    simp_rw [one_pow, mul_one]
    have hfilt : Finset.filter (fun r ↦ r ≤ k) (Finset.range (M + 1)) = Finset.range (k + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  have hsum_j : ∑ j ∈ Finset.range (M + 1), loCoeff913 j * (v + 1) ^ j =
      ∑ r ∈ Finset.range (M + 1),
        (∑ j ∈ Finset.range (M + 1),
          if r ≤ j then loCoeff913 j * (Nat.choose j r : ℝ) else 0) * v ^ r := by
    calc ∑ j ∈ Finset.range (M + 1), loCoeff913 j * (v + 1) ^ j
        = ∑ j ∈ Finset.range (M + 1), loCoeff913 j *
            ∑ r ∈ Finset.range (M + 1), (if r ≤ j then (Nat.choose j r : ℝ) else 0) * v ^ r := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hexpand j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      _ = ∑ j ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
            ((if r ≤ j then loCoeff913 j * (Nat.choose j r : ℝ) else 0) * v ^ r) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      _ = ∑ r ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            ((if r ≤ j then loCoeff913 j * (Nat.choose j r : ℝ) else 0) * v ^ r) :=
          Finset.sum_comm
      _ = ∑ r ∈ Finset.range (M + 1),
            (∑ j ∈ Finset.range (M + 1),
              if r ≤ j then loCoeff913 j * (Nat.choose j r : ℝ) else 0) * v ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
  have hcenter : (orliczCenterCoeff m : ℝ) * (v + 1) ^ m =
      ∑ r ∈ Finset.range (M + 1),
        (if r ≤ m then (orliczCenterCoeff m : ℝ) * (Nat.choose m r : ℝ) else 0) * v ^ r := by
    rw [hexpand m hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  have hden_pos : (0 : ℝ) < (vDen M m : ℝ) := by unfold vDen; positivity
  have hterm_eq : ∀ j ∈ Finset.range (M + 1), ∀ r : ℕ,
      (vDen M m : ℝ) * (if r ≤ j then loCoeff913 j * (Nat.choose j r : ℝ) else 0) =
        if r ≤ j then
          if j = 0 then ((5 * 13 ^ M * M.factorial * (2 * m).factorial : ℕ) : ℝ)
          else ((9 ^ j * 13 ^ (M + 1 - j) * (M.factorial / j.factorial) *
            (2 * m).factorial * Nat.choose j r : ℕ) : ℝ)
        else 0 := by
    intro j hj r
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j'
    · by_cases hr : r ≤ 0
      · have hr0 : r = 0 := by omega
        subst hr0
        simp only [le_refl, ↓reduceIte, loCoeff913, Nat.choose_self, Nat.cast_one, mul_one, vDen]
        push_cast; ring
      · simp [hr]
    · by_cases hr : r ≤ j' + 1
      · simp only [hr, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, loCoeff913,
          Nat.add_sub_cancel, vDen]
        have hnat_eq :
            18 * 13 ^ M * M.factorial * (2 * m).factorial * 9 ^ j' * (j' + 1).choose r =
              9 ^ (j' + 1) * 13 ^ (M + 1 - (j' + 1)) * (M.factorial / (j' + 1).factorial) *
                (2 * m).factorial * (j' + 1).choose r * (13 ^ j' * 2 * (j' + 1).factorial) := by
          have hfacN : (M.factorial / (j' + 1).factorial) * (j' + 1).factorial = M.factorial :=
            Nat.div_mul_cancel (Nat.factorial_dvd_factorial hjM)
          have h13N : 13 ^ (M + 1 - (j' + 1)) * 13 ^ j' = 13 ^ M := by
            rw [← pow_add, show M + 1 - (j' + 1) + j' = M by omega]
          have h9N : 9 ^ (j' + 1) = 9 ^ j' * 9 := pow_succ 9 j'
          calc 18 * 13 ^ M * M.factorial * (2 * m).factorial * 9 ^ j' * (j' + 1).choose r
              = 9 * 2 * (13 ^ (M + 1 - (j' + 1)) * 13 ^ j') *
                  ((M.factorial / (j' + 1).factorial) * (j' + 1).factorial) *
                  (2 * m).factorial * 9 ^ j' * (j' + 1).choose r := by rw [h13N, hfacN]
            _ = 9 ^ (j' + 1) * 13 ^ (M + 1 - (j' + 1)) * (M.factorial / (j' + 1).factorial) *
                  (2 * m).factorial * (j' + 1).choose r *
                  (13 ^ j' * 2 * (j' + 1).factorial) := by
                rw [h9N]; ring
        have hreal_eq : ((18 * 13 ^ M * M.factorial * (2 * m).factorial * 9 ^ j' *
              (j' + 1).choose r : ℕ) : ℝ) =
            ((9 ^ (j' + 1) * 13 ^ (M + 1 - (j' + 1)) * (M.factorial / (j' + 1).factorial) *
              (2 * m).factorial * (j' + 1).choose r *
              (13 ^ j' * 2 * (j' + 1).factorial) : ℕ) : ℝ) := by
          exact_mod_cast hnat_eq
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hreal_eq ⊢
        have hden : (13 : ℝ) ^ j' * 2 * ((j' + 1).factorial : ℝ) ≠ 0 := by positivity
        rw [show ((18 : ℝ) * 13 ^ M * ↑M.factorial * ↑(2 * m).factorial) *
              (9 ^ j' / (13 ^ j' * 2 * ↑(j' + 1).factorial) * ↑((j' + 1).choose r)) =
            (18 * 13 ^ M * ↑M.factorial * ↑(2 * m).factorial * 9 ^ j' * ↑((j' + 1).choose r)) /
              (13 ^ j' * 2 * ↑(j' + 1).factorial) by ring, div_eq_iff hden]
        exact hreal_eq
      · simp [hr]
  have hcen_eq : ∀ r : ℕ,
      (vDen M m : ℝ) *
          (if r ≤ m then (orliczCenterCoeff m : ℝ) * (Nat.choose m r : ℝ) else 0) =
        if r ≤ m then
          ((18 * 13 ^ M * M.factorial * (2 ^ m * m.factorial) * Nat.choose m r : ℕ) : ℝ)
        else 0 := by
    intro r
    split_ifs with hr
    · rw [orliczCenterCoeff_eq, vDen]
      have h2m : (((2 * m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h2m]
    · simp
  have hcoeff_eq : ∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r =
      ∑ j ∈ Finset.range (M + 1), loCoeff913 j * (v + 1) ^ j -
        (orliczCenterCoeff m : ℝ) * (v + 1) ^ m := by
    rw [hsum_j, hcenter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sub_mul]
    congr 1
    rw [div_eq_iff hden_pos.ne']
    have hv_real : (vCoeffZ M m r : ℝ) =
        (∑ j ∈ Finset.range (M + 1), (vDen M m : ℝ) *
          (if r ≤ j then loCoeff913 j * (Nat.choose j r : ℝ) else 0)) -
        (vDen M m : ℝ) *
          (if r ≤ m then (orliczCenterCoeff m : ℝ) * (Nat.choose m r : ℝ) else 0) := by
      simp only [vCoeffZ, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_natCast,
        Int.cast_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ (hterm_eq j hj r).symm
      · exact (hcen_eq r).symm
    rw [hv_real, ← Finset.mul_sum, ← mul_sub]
    ring
  rw [← huv] at hpoly hcoeff_eq
  linarith

private lemma v_mul_uSubOne_sq_eq (v : ℝ) (m : ℕ) :
    (v + 1) * ((v + 1) ^ m - 1) ^ 2 =
      ∑ r ∈ Finset.range (2 * m + 2), (bCoeffZ m r : ℝ) * v ^ r := by
  have hu1 : (v + 1) ^ m - 1 =
      ∑ j ∈ Finset.range (m + 1), (uSubOneCoeffZ m j : ℝ) * v ^ j := by
    rw [add_pow]
    simp_rw [one_pow, mul_one, mul_comm (v ^ _)]
    rw [Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hsub : (∑ x ∈ Finset.range m, (Nat.choose m (x + 1) : ℝ) * v ^ (x + 1)) + 1 - 1 =
        ∑ x ∈ Finset.range m, (Nat.choose m (x + 1) : ℝ) * v ^ (x + 1) := by ring
    rw [hsub]
    symm
    rw [Finset.sum_range_succ']
    simp only [uSubOneCoeffZ, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, Int.cast_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
    simp [hjm]
  have hsq : ((v + 1) ^ m - 1) ^ 2 =
      ∑ r ∈ Finset.range (2 * m + 1), (sqCoeffZ m r : ℝ) * v ^ r := by
    rw [hu1, sq, sum_mul_sum_eq_sum_range m m
      (fun i ↦ (uSubOneCoeffZ m i : ℝ)) (fun j ↦ (uSubOneCoeffZ m j : ℝ)) v,
      show m + m + 1 = 2 * m + 1 by omega]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    simp only [sqCoeffZ, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases him : i ≤ m <;> by_cases hrm : r - i ≤ m
    · simp [him, hrm]
    · simp [him, hrm, uSubOneCoeffZ]
    · simp [him, hrm, uSubOneCoeffZ]
    · simp [him, uSubOneCoeffZ]
  rw [hsq]
  have h1v : v + 1 = ∑ i ∈ Finset.range (1 + 1), (1 : ℝ) * v ^ i := by
    simp [Finset.sum_range_succ]; ring
  rw [h1v, sum_mul_sum_eq_sum_range 1 (2 * m) (fun _ ↦ (1 : ℝ))
    (fun j ↦ (sqCoeffZ m j : ℝ)) v, show 1 + 2 * m + 1 = 2 * m + 2 by omega]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  simp only [bCoeffZ, Int.cast_add, Int.cast_ite, Int.cast_zero]
  rcases r with _ | r
  · simp
  · rcases r with _ | r'
    · rcases m with _ | m'
      · simp [Finset.sum_range_succ, sqCoeffZ, uSubOneCoeffZ]
      · have hsq0 : sqCoeffZ (m' + 1) 0 = 0 := by simp [sqCoeffZ, uSubOneCoeffZ]
        simp [Finset.sum_range_succ, hsq0, add_comm]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hr_rest : ∀ x ∈ Finset.range (r' + 1),
          (if x + 1 + 1 ≤ 1 then (1 : ℝ) else 0) *
            (if r' + 2 - (x + 1 + 1) ≤ 2 * m then
              (sqCoeffZ m (r' + 2 - (x + 1 + 1)) : ℝ) else 0) = 0 := fun x _ ↦ by
        have : ¬ x + 1 + 1 ≤ 1 := by omega
        simp [this]
      rw [show r' + 1 + 1 = r' + 2 by omega, Finset.sum_eq_zero hr_rest, zero_add]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsq_zero : ∀ j > 2 * m, sqCoeffZ m j = 0 := fun j hj ↦
        Finset.sum_eq_zero fun i _ ↦ by
          simp only [uSubOneCoeffZ]
          split_ifs <;> omega
      by_cases h1 : r' + 2 ≤ 2 * m <;> by_cases h2 : r' + 1 ≤ 2 * m
      · simp [h1, h2, add_comm]
      · simp [h1, h2, hsq_zero (r' + 1) (by omega)]
      · simp [h1, h2, hsq_zero (r' + 2) (by omega), add_comm]
      · simp [h1, h2, hsq_zero (r' + 2) (by omega), hsq_zero (r' + 1) (by omega)]

private lemma orliczDiscriminant_of_checkVPolyZ {x : ℝ} (h1u : 1 ≤ x ^ 2 / Real.log 2)
    {k m M dNum dDen : ℕ} (hm : m ≤ M) (hdPos : 0 < dDen)
    (hd : (dNum : ℝ) / (dDen : ℝ) = 4 * orliczSplitRem k * orliczSplitWeight (k + 1))
    (hchk : checkVPolyZ m M dNum dDen = true) :
    0 ≤ orliczEvenGap x m ∧ 0 ≤ orliczEvenGap x (m + 1) ∧
      orliczOddGap x m ^ 2 ≤
        4 * orliczSplitRem k * orliczSplitWeight (k + 1) *
          orliczEvenGap x m * orliczEvenGap x (m + 1) := by
  simp only [checkVPolyZ, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hv1, hv2⟩, hconv⟩
  set v := x ^ 2 / Real.log 2 - 1
  have hv0 : 0 ≤ v := sub_nonneg.mpr h1u
  have h1 := orlicz_sub_center_ge_vSum x M m hm
  have h2 := orlicz_sub_center_ge_vSum x (M + 1) (m + 1) (by omega)
  have hd1_pos : (0 : ℝ) < (vDen M m : ℝ) := by unfold vDen; positivity
  have hd2_pos : (0 : ℝ) < (vDen (M + 1) (m + 1) : ℝ) := by unfold vDen; positivity
  have hv1' : ∀ r < M + 1, (0 : ℝ) ≤ (vCoeffZ M m r : ℝ) := fun r hr ↦
    by exact_mod_cast hv1 r hr
  have hv2' : ∀ s < M + 2, (0 : ℝ) ≤ (vCoeffZ (M + 1) (m + 1) s : ℝ) := fun s hs ↦
    by exact_mod_cast hv2 s hs
  have hp1_nn : 0 ≤ ∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r :=
    Finset.sum_nonneg fun r hr ↦
      mul_nonneg (div_nonneg (hv1' r (Finset.mem_range.mp hr)) hd1_pos.le) (pow_nonneg hv0 r)
  have hp2_nn : 0 ≤ ∑ s ∈ Finset.range (M + 2),
      ((vCoeffZ (M + 1) (m + 1) s : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) * v ^ s :=
    Finset.sum_nonneg fun s hs ↦
      mul_nonneg (div_nonneg (hv2' s (Finset.mem_range.mp hs)) hd2_pos.le) (pow_nonneg hv0 s)
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsc1_pos : 0 < Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by positivity
  have hsc2_pos : 0 < Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) := by
    positivity
  have ha1 : (Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
      ∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r ≤
      orliczEvenGap x m := by
    rw [orliczEvenGap_eq_scale]
    exact mul_le_mul_of_nonneg_left h1 hsc1_pos.le
  have ha2 : (Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) *
      ∑ s ∈ Finset.range (M + 2),
        ((vCoeffZ (M + 1) (m + 1) s : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) * v ^ s ≤
      orliczEvenGap x (m + 1) := by
    rw [orliczEvenGap_eq_scale]
    exact mul_le_mul_of_nonneg_left h2 hsc2_pos.le
  have ha1_nn : 0 ≤ orliczEvenGap x m := le_trans (mul_nonneg hsc1_pos.le hp1_nn) ha1
  have ha2_nn : 0 ≤ orliczEvenGap x (m + 1) := le_trans (mul_nonneg hsc2_pos.le hp2_nn) ha2
  refine ⟨ha1_nn, ha2_nn, ?_⟩
  have hprod : (∑ r ∈ Finset.range (2 * m + 2),
        ((convZ m M r : ℝ) / ((vDen M m : ℝ) * (vDen (M + 1) (m + 1) : ℝ))) * v ^ r) ≤
      (∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r) *
        (∑ s ∈ Finset.range (M + 2),
          ((vCoeffZ (M + 1) (m + 1) s : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) * v ^ s) := by
    rw [sum_mul_sum_eq_sum_range M (M + 1)
      (fun i ↦ (vCoeffZ M m i : ℝ) / (vDen M m : ℝ))
      (fun j ↦ (vCoeffZ (M + 1) (m + 1) j : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) v]
    refine le_trans (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (le_of_eq ?_)
      (pow_nonneg hv0 r)) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun r _ _ ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_) (pow_nonneg hv0 r))
    · simp only [convZ, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero,
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    · split_ifs with hi
      · exact div_nonneg (hv1' i (by omega)) hd1_pos.le
      · exact le_rfl
    · split_ifs with hj
      · exact div_nonneg (hv2' (r - i) (by omega)) hd2_pos.le
      · exact le_rfl
  have hb_eq : orliczOddGap x m ^ 2 =
      Real.log 2 ^ (2 * m + 1) *
        ∑ r ∈ Finset.range (2 * m + 2),
          ((bCoeffZ m r : ℝ) / (((2 * m + 1).factorial : ℝ) ^ 2)) * v ^ r := by
    have hxpow : x ^ (2 * m) = Real.log 2 ^ m * (v + 1) ^ m := by
      have : x ^ 2 / Real.log 2 = v + 1 := by ring
      rw [pow_mul, ← this, ← mul_pow, mul_div_cancel₀ _ hLpos.ne']
    have hxsq : x ^ 2 = Real.log 2 * (v + 1) := by
      have : x ^ 2 / Real.log 2 = v + 1 := by ring
      rw [← this, mul_div_cancel₀ _ hLpos.ne']
    rw [orliczOddGap_eq, div_pow, mul_pow, hxsq, hxpow]
    have hmul : (Real.log 2 * (v + 1)) * (Real.log 2 ^ m * (v + 1) ^ m - Real.log 2 ^ m) ^ 2 /
        (((2 * m + 1).factorial : ℝ) ^ 2) =
        Real.log 2 ^ (2 * m + 1) *
          (((v + 1) * ((v + 1) ^ m - 1) ^ 2) / (((2 * m + 1).factorial : ℝ) ^ 2)) := by
      ring
    rw [hmul, v_mul_uSubOne_sq_eq v m]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hb_eq, ← hd]
  have hconv_sum : ∑ r ∈ Finset.range (2 * m + 2),
      ((bCoeffZ m r : ℝ) / (((2 * m + 1).factorial : ℝ) ^ 2)) * v ^ r ≤
      (((dNum : ℝ) / (dDen : ℝ)) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
        ∑ r ∈ Finset.range (2 * m + 2),
          ((convZ m M r : ℝ) / ((vDen M m : ℝ) * (vDen (M + 1) (m + 1) : ℝ))) * v ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hq_int : (bCoeffZ m r : ℝ) * ((dDen * 2 ^ (2 * m + 1) * m.factorial *
        (m + 1).factorial * vDen M m * vDen (M + 1) (m + 1) : ℕ) : ℝ) ≤
        ((dNum * ((2 * m + 1).factorial ^ 2) : ℕ) : ℝ) * (convZ m M r : ℝ) := by
      exact_mod_cast hconv r (Finset.mem_range.mp hr)
    have hr_real : (bCoeffZ m r : ℝ) / (((2 * m + 1).factorial : ℝ) ^ 2) ≤
        (((dNum : ℝ) / (dDen : ℝ)) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          ((convZ m M r : ℝ) / ((vDen M m : ℝ) * (vDen (M + 1) (m + 1) : ℝ))) := by
      rw [div_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at hq_int
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr_real (pow_nonneg hv0 r)
  have hd_nn : 0 ≤ (dNum : ℝ) / (dDen : ℝ) := by positivity
  have ha_mul := mul_le_mul ha1 ha2 (mul_nonneg hsc2_pos.le hp2_nn) ha1_nn
  have ha_combine : ((dNum : ℝ) / (dDen : ℝ)) * (orliczEvenGap x m * orliczEvenGap x (m + 1)) ≥
      Real.log 2 ^ (2 * m + 1) *
        ((((dNum : ℝ) / (dDen : ℝ)) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          ∑ r ∈ Finset.range (2 * m + 2),
            ((convZ m M r : ℝ) / ((vDen M m : ℝ) * (vDen (M + 1) (m + 1) : ℝ))) * v ^ r) := by
    have hmul_sum : Real.log 2 ^ (2 * m + 1) *
        ((((dNum : ℝ) / (dDen : ℝ)) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          ∑ r ∈ Finset.range (2 * m + 2),
            ((convZ m M r : ℝ) / ((vDen M m : ℝ) * (vDen (M + 1) (m + 1) : ℝ))) * v ^ r) ≤
        ((dNum : ℝ) / (dDen : ℝ)) * ((Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) *
          ∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r) *
          (Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) *
          ∑ s ∈ Finset.range (M + 2),
            ((vCoeffZ (M + 1) (m + 1) s : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) * v ^ s)) := by
      have hid : Real.log 2 ^ (2 * m + 1) *
          (((dNum : ℝ) / (dDen : ℝ)) /
            ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) =
          ((dNum : ℝ) / (dDen : ℝ)) * ((Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
            (Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)))) := by
        rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add, pow_add]; ring
      have hfactor : ((dNum : ℝ) / (dDen : ℝ)) *
          ((Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) *
            ∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r) *
            (Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) *
            ∑ s ∈ Finset.range (M + 2),
              ((vCoeffZ (M + 1) (m + 1) s : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) * v ^ s)) =
          (((dNum : ℝ) / (dDen : ℝ)) * ((Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
            (Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))))) *
          ((∑ r ∈ Finset.range (M + 1), ((vCoeffZ M m r : ℝ) / (vDen M m : ℝ)) * v ^ r) *
            (∑ s ∈ Finset.range (M + 2),
              ((vCoeffZ (M + 1) (m + 1) s : ℝ) / (vDen (M + 1) (m + 1) : ℝ)) * v ^ s)) := by
        ring
      rw [← mul_assoc, hid, hfactor]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    exact le_trans hmul_sum (mul_le_mul_of_nonneg_left ha_mul hd_nn)
  have hfinal := le_trans (mul_le_mul_of_nonneg_left hconv_sum (by positivity)) ha_combine
  linarith

/-- Explicit shifted-polynomial quadratic lower bound on
`orliczExpWeight x - (1 / 3) * (x ^ 2 / Real.log 2) ^ 2` for `1 ≤ x ^ 2 / Real.log 2`. -/
theorem orliczExpWeight_sub_center_two_ge {x : ℝ} (h1u : 1 ≤ x ^ 2 / Real.log 2) :
    let y := x ^ 2 / Real.log 2 - 1
    0 ≤ orliczExpWeight x - (1 / 3 : ℝ) * (x ^ 2 / Real.log 2) ^ 2 ∧
      (665 / 1000 : ℝ) + (332 / 1000 : ℝ) * y + (12 / 1000 : ℝ) * y ^ 2 ≤
        orliczExpWeight x - (1 / 3 : ℝ) * (x ^ 2 / Real.log 2) ^ 2 := by
  intro y
  have hq_all : ∀ r ∈ Finset.range 7, (0 : ℤ) ≤ vCoeffZ 6 2 r := by decide
  have h_v := orlicz_sub_center_ge_vSum x 6 2 (by omega)
  have hv0 : 0 ≤ y := sub_nonneg.mpr h1u
  have hc2 : (orliczCenterCoeff 2 : ℝ) = 1 / 3 := by
    rw [orliczCenterCoeff_eq]; push_cast; norm_num [Nat.factorial]
  rw [hc2] at h_v
  have hsub : Finset.range 3 ⊆ Finset.range 7 := Finset.range_mono (by omega)
  have hdrop : ∑ r ∈ Finset.range 3, ((vCoeffZ 6 2 r : ℝ) / (vDen 6 2 : ℝ)) * y ^ r ≤
      ∑ r ∈ Finset.range 7, ((vCoeffZ 6 2 r : ℝ) / (vDen 6 2 : ℝ)) * y ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ by
      have hr0 : (0 : ℝ) ≤ (vCoeffZ 6 2 r : ℝ) := by exact_mod_cast hq_all r hr
      exact mul_nonneg (div_nonneg hr0 (by positivity)) (pow_nonneg hv0 r)
  have h3 : ∑ r ∈ Finset.range 3, ((vCoeffZ 6 2 r : ℝ) / (vDen 6 2 : ℝ)) * y ^ r =
      ((vCoeffZ 6 2 0 : ℝ) / (vDen 6 2 : ℝ)) +
        ((vCoeffZ 6 2 1 : ℝ) / (vDen 6 2 : ℝ)) * y +
        ((vCoeffZ 6 2 2 : ℝ) / (vDen 6 2 : ℝ)) * y ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  have hq0 : (665 / 1000 : ℝ) ≤ (vCoeffZ 6 2 0 : ℝ) / (vDen 6 2 : ℝ) := by
    have hnat : 665 * (vDen 6 2 : ℤ) ≤ 1000 * vCoeffZ 6 2 0 := by decide
    have hreal : (665 : ℝ) * (vDen 6 2 : ℝ) ≤ 1000 * (vCoeffZ 6 2 0 : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ (by norm_num) (by unfold vDen; positivity)]; linarith
  have hq1 : (332 / 1000 : ℝ) ≤ (vCoeffZ 6 2 1 : ℝ) / (vDen 6 2 : ℝ) := by
    have hnat : 332 * (vDen 6 2 : ℤ) ≤ 1000 * vCoeffZ 6 2 1 := by decide
    have hreal : (332 : ℝ) * (vDen 6 2 : ℝ) ≤ 1000 * (vCoeffZ 6 2 1 : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ (by norm_num) (by unfold vDen; positivity)]; linarith
  have hq2 : (12 / 1000 : ℝ) ≤ (vCoeffZ 6 2 2 : ℝ) / (vDen 6 2 : ℝ) := by
    have hnat : 12 * (vDen 6 2 : ℤ) ≤ 1000 * vCoeffZ 6 2 2 := by decide
    have hreal : (12 : ℝ) * (vDen 6 2 : ℝ) ≤ 1000 * (vCoeffZ 6 2 2 : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ (by norm_num) (by unfold vDen; positivity)]; linarith
  have hquad : (665 / 1000 : ℝ) + (332 / 1000 : ℝ) * y + (12 / 1000 : ℝ) * y ^ 2 ≤
      orliczExpWeight x - (1 / 3 : ℝ) * (x ^ 2 / Real.log 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hq1 hv0
    have h2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg y)
    change _ ≤ orliczExpWeight x - (1 / 3 : ℝ) * (x ^ 2 / Real.log 2) ^ 2
    linarith
  exact ⟨le_trans (by positivity) hquad, hquad⟩

/-- Quadratic discriminant inequality for `1 ≤ k ≤ 6` on the large-argument domain
`1 ≤ x ^ 2 / Real.log 2`. -/
theorem orliczDiscriminant_one_to_six {x : ℝ} (h1u : 1 ≤ x ^ 2 / Real.log 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    0 ≤ orliczEvenGap x (k + 1) ∧ 0 ≤ orliczEvenGap x (k + 2) ∧
      orliczOddGap x (k + 1) ^ 2 ≤
        4 * orliczSplitRem k * orliczSplitWeight (k + 1) *
          orliczEvenGap x (k + 1) * orliczEvenGap x (k + 2) := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine orliczDiscriminant_of_checkVPolyZ h1u (k := 1) (m := 2) (M := 6)
      (dNum := 38) (dDen := 25) (by omega) (by norm_num) (by simp; norm_num) (by decide)
  · refine orliczDiscriminant_of_checkVPolyZ h1u (k := 2) (m := 3) (M := 6)
      (dNum := 16) (dDen := 25) (by omega) (by norm_num) (by simp; norm_num) (by decide)
  · refine orliczDiscriminant_of_checkVPolyZ h1u (k := 3) (m := 4) (M := 6)
      (dNum := 3) (dDen := 5) (by omega) (by norm_num)
      (by rw [orliczSplitRem_succ, orliczSplitWeight_three,
        show 3 + 1 = 0 + 4 by omega, orliczSplitWeight_add_four]; norm_num)
      (by decide)
  · refine orliczDiscriminant_of_checkVPolyZ h1u (k := 4) (m := 5) (M := 7)
      (dNum := 3) (dDen := 4) (by omega) (by norm_num)
      (by rw [orliczSplitRem_succ, show 4 = 0 + 4 by omega, orliczSplitWeight_add_four,
        show 0 + 4 + 1 = 1 + 4 by omega, orliczSplitWeight_add_four]; norm_num)
      (by decide)
  · refine orliczDiscriminant_of_checkVPolyZ h1u (k := 5) (m := 6) (M := 8)
      (dNum := 3) (dDen := 4) (by omega) (by norm_num)
      (by rw [orliczSplitRem_succ, show 5 = 1 + 4 by omega, orliczSplitWeight_add_four,
        show 1 + 4 + 1 = 2 + 4 by omega, orliczSplitWeight_add_four]; norm_num)
      (by decide)
  · refine orliczDiscriminant_of_checkVPolyZ h1u (k := 6) (m := 7) (M := 9)
      (dNum := 3) (dDen := 4) (by omega) (by norm_num)
      (by rw [orliczSplitRem_succ, show 6 = 2 + 4 by omega, orliczSplitWeight_add_four,
        show 2 + 4 + 1 = 3 + 4 by omega, orliczSplitWeight_add_four]; norm_num)
      (by decide)

end ProbabilityTheory
