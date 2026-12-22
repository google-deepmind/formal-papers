module

public import PaperLib.Analysis.BooleanFunction.Influence

import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kahn–Kalai–Linial Squared-Influence Inequality

This module establishes the explicit-constant Kahn–Kalai–Linial (KKL) lower bound on the sum of
squared coordinate influences $\sum_{i \in \iota} \mathrm{Inf}_i(f)^2$ for Boolean-valued
functions $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ on the discrete Boolean hypercube, together
with its nonnegative-expectation specialization, maximal-influence corollary, and a concrete
strict-inequality witness on `Fin 2`. All proofs rely exclusively on standard Lean axioms.

## Main declarations

- `BooleanFunction.IsBoolValued.sum_coordInf_sq_ge_kkl`: explicit-constant KKL squared-influence
  bound
  $\frac{\mathrm{Var}(f)^2}{20}\,\frac{(\log |\iota|)^2}{|\iota|} \le
  \sum_{i \in \iota} \mathrm{Inf}_i(f)^2$.
- `BooleanFunction.IsBoolValued.sum_coordInf_sq_ge_kkl_of_cubeExpect_nonneg`: nonnegative
  expectation form in terms of $p = (1 - \mathbb{E}[f]) / 2$, giving
  $\frac{p^2 (\log |\iota|)^2}{5 |\iota|} \le \sum_{i \in \iota} \mathrm{Inf}_i(f)^2$.
- `BooleanFunction.IsBoolValued.exists_coordInf_ge_kkl_of_cubeExpect_nonneg`: existence of a
  coordinate $i \in \iota$ with
  $\frac{p \log |\iota|}{\sqrt{5}\,|\iota|} \le \mathrm{Inf}_i(f)$ for $|\iota| \ge 1$.
- `BooleanFunction.exists_kkl_influenceSq_witness_fin_two`: concrete balanced dictator witness on
  `Fin 2 → Bool` satisfying the strict inequality.

## References

* Gennian Ge, Jialuo Wang, Zixiang Xu, *Improvement on the Erdős-Kleitman conjecture via the KKL
  theorem*, arXiv:2603.18948 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators

section Helpers

private lemma log_three_lt : Real.log 3 < 11 / 10 := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (3 : ℝ) ^ 10 < Real.exp 11 := by
    calc (3 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 11 := by norm_num
      _ < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 11 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma sqrt_five_gt : (223 / 100 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma mul_three_zpow_antitone {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (d : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) ≤ (k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkd
  clear hkd
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_trans ?_ ih
    have h1 : (1 : ℝ) ≤ ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + m)
    have hstep : (((k + (m + 1) : ℕ) : ℝ) * (3 : ℝ) ^ (1 - ((k + (m + 1) : ℕ) : ℤ))) =
        ((((k + m : ℕ) : ℝ) + 1) / 3) * (3 : ℝ) ^ (1 - ((k + m : ℕ) : ℤ)) := by
      have hexp : (1 - ((k + (m + 1) : ℕ) : ℤ)) = (1 - ((k + m : ℕ) : ℤ)) + (-1) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_neg_one]; push_cast; ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma cubeVar_le_div_add_three_pow_pred_div_mul {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) {d : ℕ} (hd : 1 ≤ d) :
    cubeVar f ≤
      totalInf f / ((d : ℝ) + 1) +
        ((3 : ℝ) ^ (d - 1) / (d : ℝ)) * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) := by
  let I₁ := Finset.Icc 1 (Fintype.card ι)
  rw [cubeVar_eq_sum_fourierWeight,
    ← Finset.sum_filter_add_sum_filter_not I₁ (fun k : ℕ ↦ k ≤ d) (fun k ↦ fourierWeight k f),
    add_comm]
  refine add_le_add ?_ ?_
  · have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [totalInf_eq_sum_fourierWeight, div_eq_mul_inv, Finset.sum_mul]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (fourierWeight_nonneg k f)) (by positivity))
    have hle_r : (d : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
    have hmul := mul_le_mul_of_nonneg_right
      ((one_le_div hd_pos).mpr hle_r) (fourierWeight_nonneg k f)
    rwa [one_mul, div_eq_mul_inv, mul_right_comm] at hmul
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hinv : ((3 : ℝ) ^ (d - 1) / (d : ℝ)) * ((d : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ))) = 1 := by
      have hz : (1 - (d : ℤ)) = -((d - 1 : ℕ) : ℤ) := by omega
      rw [hz, zpow_neg, zpow_natCast]; field_simp [hd_pos.ne']
    calc ∑ k ∈ I₁.filter (fun k : ℕ ↦ k ≤ d), fourierWeight k f
        ≤ ∑ k ∈ I₁.filter (fun k : ℕ ↦ k ≤ d),
            ((3 : ℝ) ^ (d - 1) / (d : ℝ)) *
              ((k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hkI, hkd⟩ := Finset.mem_filter.mp hk
          have h1 : (1 : ℝ) ≤
              ((3 : ℝ) ^ (d - 1) / (d : ℝ)) * ((k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ))) :=
            hinv.symm.trans_le (mul_le_mul_of_nonneg_left
              (mul_three_zpow_antitone (Finset.mem_Icc.mp hkI).1 hkd) (by positivity))
          simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right h1 (fourierWeight_nonneg k f)
      _ ≤ ∑ k ∈ I₁, ((3 : ℝ) ^ (d - 1) / (d : ℝ)) *
            ((k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
            mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by positivity))
                (fourierWeight_nonneg k f))
      _ = ((3 : ℝ) ^ (d - 1) / (d : ℝ)) *
            ∑ k ∈ I₁, (k : ℝ) * (3 : ℝ) ^ (1 - (k : ℤ)) * fourierWeight k f :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((3 : ℝ) ^ (d - 1) / (d : ℝ)) * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hf.sum_fourierWeight_le_sum_coordInf_rpow (by positivity)

private lemma sum_coordInf_rpow_three_halves_sq_le {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    (∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2)) ^ 2 ≤
      totalInf f * ∑ i : ι, coordInf i f ^ 2 := by
  have hterm : ∀ i : ι,
      (coordInf i f) ^ ((3 : ℝ) / 2) = Real.sqrt (coordInf i f) * coordInf i f := fun i ↦ by
    rcases eq_or_lt_of_le (coordInf_nonneg i f) with hzero | hpos
    · rw [← hzero, Real.zero_rpow (by norm_num), mul_zero]
    · rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hpos,
        Real.sqrt_eq_rpow, Real.rpow_one]
  simp_rw [hterm]
  calc (∑ i : ι, Real.sqrt (coordInf i f) * coordInf i f) ^ 2
      ≤ (∑ i : ι, Real.sqrt (coordInf i f) ^ 2) * (∑ i : ι, coordInf i f ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = totalInf f * ∑ i : ι, coordInf i f ^ 2 := by
        congr 1; rw [totalInf_def]
        exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (coordInf_nonneg i f)

private lemma nine_pow_mul_log_cube_le {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hd_le : (d : ℝ) ≤ 3 * Real.log (n : ℝ) / (4 * Real.sqrt 5)) :
    (9 : ℝ) ^ d * Real.log (n : ℝ) ^ 3 ≤ 40 * Real.sqrt 5 * (d : ℝ) ^ 2 * (n : ℝ) := by
  set L : ℝ := Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hratio : 3 * Real.log 3 / (2 * Real.sqrt 5) < 3 / 4 := by
    have hlog3 := log_three_lt; have hsq5 := sqrt_five_gt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h9d : (9 : ℝ) ^ d ≤ Real.exp (3 * L / 4) := by
    have h9 : (9 : ℝ) = Real.exp (2 * Real.log 3) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
    rw [h9, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    calc (d : ℝ) * (2 * Real.log 3)
        ≤ (3 * L / (4 * Real.sqrt 5)) * (2 * Real.log 3) :=
          mul_le_mul_of_nonneg_right hd_le (by positivity)
      _ = L * (3 * Real.log 3 / (2 * Real.sqrt 5)) := by ring
      _ ≤ L * (3 / 4) := mul_le_mul_of_nonneg_left hratio.le hL_pos.le
      _ = 3 * L / 4 := by ring
  have hL3 : L ^ 3 ≤ (1728 / Real.exp 1 ^ 3) * Real.exp (L / 4) := by
    have h1 : L / 12 ≤ Real.exp (L / 12 - 1) := by linarith [Real.add_one_le_exp (L / 12 - 1)]
    have h2 : (L / 12) ^ 3 ≤ (Real.exp (L / 12 - 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    rw [Real.exp_sub, div_pow, div_pow, ← Real.exp_natCast_mul,
      show (3 : ℕ) * (L / 12) = L / 4 by push_cast; ring,
      show (12 : ℝ) ^ 3 = 1728 by norm_num] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1728)
    linarith [show 1728 * (L ^ 3 / 1728) = L ^ 3 by ring,
      show 1728 * (Real.exp (L / 4) / Real.exp 1 ^ 3) =
        (1728 / Real.exp 1 ^ 3) * Real.exp (L / 4) by ring]
  have hconst : 1728 / Real.exp 1 ^ 3 ≤ 40 * Real.sqrt 5 * (d : ℝ) ^ 2 := by
    have he3 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1728 : ℝ) ≤ 40 * Real.sqrt 5 * Real.exp 1 ^ 3 := by
      have hnum : (1728 : ℝ) ≤ 40 * (223 / 100) * (2718 / 1000) ^ 3 := by norm_num
      nlinarith [sqrt_five_gt, pow_pos (by norm_num : (0 : ℝ) < 2718 / 1000) 3]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < 40 * Real.sqrt 5)
      (by positivity : (0 : ℝ) < Real.exp 1 ^ 3)]
  calc (9 : ℝ) ^ d * L ^ 3
      ≤ Real.exp (3 * L / 4) * ((1728 / Real.exp 1 ^ 3) * Real.exp (L / 4)) :=
        mul_le_mul h9d hL3 (by positivity) (by positivity)
    _ = (1728 / Real.exp 1 ^ 3) * (Real.exp (3 * L / 4) * Real.exp (L / 4)) := by ring
    _ = (1728 / Real.exp 1 ^ 3) * Real.exp L := by rw [← Real.exp_add]; congr 2; ring
    _ = (1728 / Real.exp 1 ^ 3) * (n : ℝ) := by rw [Real.exp_log hn_pos]
    _ ≤ (40 * Real.sqrt 5 * (d : ℝ) ^ 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hconst hn_pos.le

end Helpers

section MainTheorems

variable {ι : Type*} [Fintype ι]

/-- **Kahn–Kalai–Linial Squared-Influence Inequality**: for any Boolean-valued function
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$,
$\frac{\mathrm{Var}(f)^2}{20}\,\frac{(\log |\iota|)^2}{|\iota|} \le
\sum_{i \in \iota} \mathrm{Inf}_i(f)^2$. -/
theorem IsBoolValued.sum_coordInf_sq_ge_kkl {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) :
    (cubeVar f ^ 2 / 20) * (Real.log (Fintype.card ι : ℝ) ^ 2 / (Fintype.card ι : ℝ)) ≤
      ∑ i : ι, coordInf i f ^ 2 := by
  set n : ℕ := Fintype.card ι
  set V : ℝ := cubeVar f
  set I : ℝ := totalInf f
  set S₂ : ℝ := ∑ i : ι, coordInf i f ^ 2
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hn2 : n < 2
  · have hzero : Real.log (n : ℝ) ^ 2 / (n : ℝ) = 0 := by
      rcases (by omega : n = 0 ∨ n = 1) with h | h <;> simp [h]
    rw [hzero, mul_zero]; exact hS₂_nonneg
  push Not at hn2
  rcases eq_or_lt_of_le (cubeVar_nonneg f) with hV0 | hV_pos
  · change 0 = V at hV0; rw [← hV0]; simp [hS₂_nonneg]
  change 0 < V at hV_pos
  set L : ℝ := Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hV_le_one : V ≤ 1 := by nlinarith [hf.cubeVar_eq, sq_nonneg (cubeExpect f)]
  have hI_sq : I ^ 2 ≤ (n : ℝ) * S₂ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ coordInf i f)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    simpa only [I, totalInf_def] using hcs
  by_cases hcase : V * L / (2 * Real.sqrt 5) ≤ I
  · have hsq : (V ^ 2 / 20) * L ^ 2 ≤ I ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hcase 2
      rwa [show (V * L / (2 * Real.sqrt 5)) ^ 2 = (V ^ 2 / 20) * L ^ 2 by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring] at h
    calc (V ^ 2 / 20) * (L ^ 2 / (n : ℝ)) = ((V ^ 2 / 20) * L ^ 2) / (n : ℝ) := by ring
      _ ≤ I ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right hsq hn_pos.le
      _ ≤ S₂ := (div_le_iff₀ hn_pos).mpr (by linarith)
  · push Not at hcase
    have h2sq5_lt_L : 2 * Real.sqrt 5 < L := by
      have h1 := lt_of_le_of_lt (cubeVar_le_totalInf f) hcase
      nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 5)).mp h1]
    set d : ℕ := Nat.floor (3 * L / (4 * Real.sqrt 5))
    have hd_ge_one : 1 ≤ d := Nat.le_floor <| by
      have : (3 / 2 : ℝ) < 3 * L / (4 * Real.sqrt 5) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge_one
    have hd_le : (d : ℝ) ≤ 3 * L / (4 * Real.sqrt 5) := Nat.floor_le (by positivity)
    have hI_div : I / ((d : ℝ) + 1) < (2 / 3) * V := by
      rw [div_lt_iff₀ (by positivity)]
      calc I < V * L / (2 * Real.sqrt 5) := hcase
        _ = (2 / 3) * V * (3 * L / (4 * Real.sqrt 5)) := by ring
        _ < (2 / 3) * V * ((d : ℝ) + 1) :=
          mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (by positivity)
    have hlow : (1 / 3) * V <
        ((3 : ℝ) ^ (d - 1) / (d : ℝ)) * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2) := by
      linarith [cubeVar_le_div_add_three_pow_pred_div_mul hf hd_ge_one]
    have h9pow : (9 : ℝ) * ((3 : ℝ) ^ (d - 1)) ^ 2 = (9 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm (d - 1) 2, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num,
        ← pow_succ', Nat.sub_add_cancel hd_ge_one]
    have hdV_lt : (d : ℝ) ^ 2 * V ^ 2 < (9 : ℝ) ^ d * I * S₂ := by
      have h1 : V ^ 2 / 9 < ((3 : ℝ) ^ (d - 1) / (d : ℝ)) ^ 2 * (I * S₂) := by
        calc V ^ 2 / 9 = ((1 / 3) * V) ^ 2 := by ring
          _ < (((3 : ℝ) ^ (d - 1) / (d : ℝ)) * ∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2)) ^ 2 :=
            pow_lt_pow_left₀ hlow (by positivity) (by norm_num)
          _ = ((3 : ℝ) ^ (d - 1) / (d : ℝ)) ^ 2 *
              (∑ i : ι, (coordInf i f) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
          _ ≤ ((3 : ℝ) ^ (d - 1) / (d : ℝ)) ^ 2 * (I * S₂) :=
            mul_le_mul_of_nonneg_left (sum_coordInf_rpow_three_halves_sq_le f) (by positivity)
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 9 * (d : ℝ) ^ 2)
      have hr : 9 * (d : ℝ) ^ 2 * (((3 : ℝ) ^ (d - 1) / (d : ℝ)) ^ 2 * (I * S₂)) =
          (9 : ℝ) ^ d * I * S₂ := by
        rw [div_pow, show 9 * (d : ℝ) ^ 2 * (((3 : ℝ) ^ (d - 1)) ^ 2 / (d : ℝ) ^ 2 * (I * S₂)) =
          (9 * ((3 : ℝ) ^ (d - 1)) ^ 2) * (I * S₂) by field_simp [hd_pos.ne'], h9pow]; ring
      linarith [show 9 * (d : ℝ) ^ 2 * (V ^ 2 / 9) = (d : ℝ) ^ 2 * V ^ 2 by ring]
    have hS₂_pos : 0 < S₂ := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle hS₂_nonneg, mul_zero] at hdV_lt
      nlinarith [mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos hV_pos)]
    have hmain_lt : 2 * Real.sqrt 5 * (d : ℝ) ^ 2 * V ^ 2 < (9 : ℝ) ^ d * L * S₂ := by
      have h1 : (9 : ℝ) ^ d * I * S₂ < (9 : ℝ) ^ d * (V * L / (2 * Real.sqrt 5)) * S₂ := by
        nlinarith [show 0 < (9 : ℝ) ^ d * S₂ by positivity]
      have h3 := mul_lt_mul_of_pos_left (lt_trans hdV_lt h1)
        (by positivity : (0 : ℝ) < 2 * Real.sqrt 5)
      rw [show 2 * Real.sqrt 5 * ((9 : ℝ) ^ d * (V * L / (2 * Real.sqrt 5)) * S₂) =
          V * ((9 : ℝ) ^ d * L * S₂) by
        have hne : (2 * Real.sqrt 5 : ℝ) ≠ 0 := by positivity
        field_simp [hne]] at h3
      have h4 : 2 * Real.sqrt 5 * (d : ℝ) ^ 2 * V < (9 : ℝ) ^ d * L * S₂ := by nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith : V ^ 2 ≤ V) (by positivity)) h4
    have hbound : 2 * Real.sqrt 5 * (d : ℝ) ^ 2 * V ^ 2 * L ^ 2 <
        40 * Real.sqrt 5 * (d : ℝ) ^ 2 * (n : ℝ) * S₂ := by
      calc 2 * Real.sqrt 5 * (d : ℝ) ^ 2 * V ^ 2 * L ^ 2
          < ((9 : ℝ) ^ d * L * S₂) * L ^ 2 :=
            mul_lt_mul_of_pos_right hmain_lt (sq_pos_of_pos hL_pos)
        _ = ((9 : ℝ) ^ d * L ^ 3) * S₂ := by ring
        _ ≤ (40 * Real.sqrt 5 * (d : ℝ) ^ 2 * (n : ℝ)) * S₂ :=
            mul_le_mul_of_nonneg_right (nine_pow_mul_log_cube_le hn2 hd_ge_one hd_le) hS₂_nonneg
    rw [show (V ^ 2 / 20) * (L ^ 2 / (n : ℝ)) =
        (2 * Real.sqrt 5 * (d : ℝ) ^ 2 * V ^ 2 * L ^ 2) /
          (40 * Real.sqrt 5 * (d : ℝ) ^ 2 * (n : ℝ)) by
      have hne1 : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hd_pos.ne', hn_pos.ne']; ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hbound])

/-- Nonnegative-expectation form of the KKL squared-influence inequality: if
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ satisfies $\mathbb{E}[f] \ge 0$, then for
$p = (1 - \mathbb{E}[f]) / 2$,
$\frac{p^2 (\log |\iota|)^2}{5 |\iota|} \le \sum_{i \in \iota} \mathrm{Inf}_i(f)^2$. -/
theorem IsBoolValued.sum_coordInf_sq_ge_kkl_of_cubeExpect_nonneg {f : (ι → Bool) → ℝ}
    (hf : IsBoolValued f) (hexp : 0 ≤ cubeExpect f) :
    let p : ℝ := (1 - cubeExpect f) / 2
    (p ^ 2 * Real.log (Fintype.card ι : ℝ) ^ 2) / (5 * (Fintype.card ι : ℝ)) ≤
      ∑ i : ι, coordInf i f ^ 2 := by
  dsimp only
  set p : ℝ := (1 - cubeExpect f) / 2
  have hvar : cubeVar f = 1 - cubeExpect f ^ 2 := hf.cubeVar_eq
  have hexp_le : cubeExpect f ≤ 1 := by nlinarith [cubeVar_nonneg f]
  have hp_nonneg : 0 ≤ p := by dsimp only [p]; linarith
  have h2p_le : 2 * p ≤ cubeVar f := by
    have : cubeVar f = (1 - cubeExpect f) * (1 + cubeExpect f) := by rw [hvar]; ring
    dsimp only [p]; nlinarith
  have hsq : p ^ 2 / 5 ≤ cubeVar f ^ 2 / 20 := by nlinarith
  calc (p ^ 2 * Real.log (Fintype.card ι : ℝ) ^ 2) / (5 * (Fintype.card ι : ℝ))
      = (p ^ 2 / 5) * (Real.log (Fintype.card ι : ℝ) ^ 2 / (Fintype.card ι : ℝ)) := by ring
    _ ≤ (cubeVar f ^ 2 / 20) * (Real.log (Fintype.card ι : ℝ) ^ 2 / (Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ ≤ ∑ i : ι, coordInf i f ^ 2 := hf.sum_coordInf_sq_ge_kkl

/-- Existence of an influential coordinate under nonnegative expectation: if $|\iota| \ge 1$ and
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ satisfies $\mathbb{E}[f] \ge 0$, then for
$p = (1 - \mathbb{E}[f]) / 2$, there exists $i \in \iota$ with
$\frac{p \log |\iota|}{\sqrt{5}\,|\iota|} \le \mathrm{Inf}_i(f)$. -/
theorem IsBoolValued.exists_coordInf_ge_kkl_of_cubeExpect_nonneg (hn : 1 ≤ Fintype.card ι)
    {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) (hexp : 0 ≤ cubeExpect f) :
    let p : ℝ := (1 - cubeExpect f) / 2
    ∃ i : ι,
      (p * Real.log (Fintype.card ι : ℝ)) / (Real.sqrt 5 * (Fintype.card ι : ℝ)) ≤
        coordInf i f := by
  dsimp only
  set n : ℕ := Fintype.card ι
  set p : ℝ := (1 - cubeExpect f) / 2
  set c : ℝ := (p * Real.log (n : ℝ)) / (Real.sqrt 5 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  by_contra h; push Not at h
  have hsum_lt : ∑ i : ι, coordInf i f ^ 2 < ∑ _i : ι, c ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
      pow_lt_pow_left₀ (h i) (coordInf_nonneg i f) (by norm_num)
  have hrhs : (∑ _i : ι, c ^ 2) = (p ^ 2 * Real.log (n : ℝ) ^ 2) / (5 * (n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℝ) * c ^ 2 = (p ^ 2 * Real.log (n : ℝ) ^ 2) / (5 * (n : ℝ))
    simp only [c, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    field_simp [hn_pos.ne']
  linarith [hf.sum_coordInf_sq_ge_kkl_of_cubeExpect_nonneg hexp]

end MainTheorems

section Witnesses

/-- Concrete strict-inequality witness on `Fin 2 → Bool`: the first-coordinate dictator
`walshChar {0}` is Boolean-valued and balanced ($\mathbb{E}[f] = 0$, $\mathrm{Var}(f) = 1$), with
$\sum_{i \in \mathrm{Fin}\,2} \mathrm{Inf}_i(f)^2 = 1 > \frac{(\log 2)^2}{40}$. -/
theorem exists_kkl_influenceSq_witness_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ,
      IsBoolValued f ∧ cubeExpect f = 0 ∧
        (cubeVar f ^ 2 / 20) * (Real.log 2 ^ 2 / 2) < ∑ i : Fin 2, coordInf i f ^ 2 := by
  let f : (Fin 2 → Bool) → ℝ := walshChar ({0} : Finset (Fin 2))
  have hf_bool : IsBoolValued f := walshChar_eq_one_or_neg_one _
  have hf_exp : cubeExpect f = 0 := by simp [f, cubeExpect_walshChar]
  have hf_var : cubeVar f = 1 := by rw [hf_bool.cubeVar_eq, hf_exp]; norm_num
  have hf_inf0 : coordInf 0 f = 1 := by
    rw [coordInf_eq_sum_fourierCoeff_sq,
      Finset.sum_eq_single ({0} : Finset (Fin 2))
        (fun S _ hS ↦ by simp [f, fourierCoeff_walshChar, Ne.symm hS])
        (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm)]
    simp [f, fourierCoeff_walshChar]
  have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin 2, coordInf i f ^ 2 := by
    calc (1 : ℝ) = coordInf 0 f ^ 2 := by rw [hf_inf0]; norm_num
      _ ≤ ∑ i : Fin 2, coordInf i f ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 2 ↦ coordInf i f ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have hlog2 : Real.log 2 < 1 := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
  have hlog2_sq : Real.log 2 ^ 2 < 1 := by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨f, hf_bool, hf_exp, ?_⟩
  rw [hf_var]; linarith

end Witnesses

end BooleanFunction
