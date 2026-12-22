module

public import PaperLib.Analysis.LipschitzExtension.CardinalityConstant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.LipschitzExtension.BallAveraging
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Lee–Naor Finite-Cardinality Lipschitz Extension Theorem

This module proves the **Lee–Naor theorem** (under standard Lean axioms): every `c`-Lipschitz map
from a `≤ k`-element subset (`3 ≤ k`) of an arbitrary extended pseudometric space `M` into any real
normed vector space `V` admits a global extension with Lipschitz constant at most
`256 * (Real.log k / Real.log (Real.log k)) * c`.

The finite-cardinality Lipschitz extension constant `Metric.cardLipschitzExtConst` and its basic
calculus live in `PaperLib.Analysis.LipschitzExtension.CardinalityConstant`, while the
continuous uniform-ball averaging operator `Metric.ballAvg` and its total-variation continuity
estimate live in `PaperLib.Analysis.LipschitzExtension.BallAveraging`.

## Main declarations

* `Metric.exists_lee_naor_lipschitz_extension`
* `Metric.cardLipschitzExtConst_le_log_div_log_log`

Formalizing the
finite-subset Lipschitz extension theorem of J. R. Lee and A. Naor, *Extending Lipschitz functions
via random metric partitions*, Invent. Math. 160 (2005), 59–95.

## References

* Konstantin Makarychev, Yury Makarychev, *A Union of Euclidean Metric Spaces is Euclidean*,
  arXiv:1602.08426 (2016) (source licensed under CC BY 4.0).
-/

public section

open Set Finset
open scoped NNReal ENNReal

namespace Metric

/-! ### 1. Logarithmic parameter estimates and summation helpers -/

section LeeNaorBounds

private noncomputable def leeNaorLevelCount (k : ℕ) : ℕ :=
  if Real.log (k : ℝ) < 625 then 1 else Nat.floor (Real.log (Real.log (k : ℝ)) / (2 * Real.log 5))

private lemma one_lt_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) :=
  (by linarith [Real.log_three_gt_d9] : 1 < Real.log 3).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hk))

private lemma two_point_seven_lt_log_div_log_log {k : ℕ} (hk : 3 ≤ k) :
    (2.7 : ℝ) < Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
  set u : ℝ := Real.log (k : ℝ)
  have hu : 1 < u := one_lt_log_of_three_le hk
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hlu_pos : 0 < Real.log u := Real.log_pos hu
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos he_pos)
  rw [Real.log_div hu_pos.ne' he_pos.ne', Real.log_exp] at h1
  have h2 : Real.exp 1 * Real.log u ≤ u := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log u ≤ u / Real.exp 1) he_pos.le
    rwa [mul_div_cancel₀ _ he_pos.ne'] at hmul
  have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (lt_div_iff₀ hlu_pos).mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_right h27 hlu_pos) h2)

private lemma two_le_leeNaorLevelCount_of_le {k : ℕ} (h625 : 625 ≤ Real.log (k : ℝ)) :
    2 ≤ leeNaorLevelCount k := by
  simp only [leeNaorLevelCount, not_lt.mpr h625, ↓reduceIte]
  refine Nat.le_floor ?_
  have h4 : 4 * Real.log 5 ≤ Real.log (Real.log (k : ℝ)) := by
    calc 4 * Real.log 5 = Real.log ((5 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (Real.log (k : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  rw [Nat.cast_ofNat, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 5)]; linarith

private lemma one_le_leeNaorLevelCount (k : ℕ) : 1 ≤ leeNaorLevelCount k := by
  by_cases h625 : Real.log (k : ℝ) < 625
  · simp [leeNaorLevelCount, h625]
  · exact le_trans (by omega) (two_le_leeNaorLevelCount_of_le (not_lt.mp h625))

private lemma log_div_levelCount_le {k : ℕ} (hk : 3 ≤ k) :
    Real.log (k : ℝ) / (leeNaorLevelCount k : ℝ) ≤
      7 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
  have hu : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hu_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans hu
  have hlu_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hu
  have h4log5 : 4 * Real.log 5 < 7 := by linarith [Real.log_five_lt_d9]
  by_cases h625 : Real.log (k : ℝ) < 625
  · simp only [leeNaorLevelCount, h625, ↓reduceIte, Nat.cast_one, div_one]
    have hlog625 : Real.log 625 = 4 * Real.log 5 := by
      rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlt : Real.log (Real.log (k : ℝ)) < 7 :=
      (Real.log_lt_log hu_pos h625).trans (hlog625 ▸ h4log5)
    rw [mul_div_assoc', le_div_iff₀ hlu_pos]
    exact (mul_le_mul_of_nonneg_left hlt.le hu_pos.le).trans_eq (mul_comm _ _)
  · have hge : 625 ≤ Real.log (k : ℝ) := not_lt.mp h625
    set m : ℕ := leeNaorLevelCount k
    have hm2 : 2 ≤ m := two_le_leeNaorLevelCount_of_le hge
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hfloor : Real.log (Real.log (k : ℝ)) / (2 * Real.log 5) < (m : ℝ) + 1 := by
      simp only [m, leeNaorLevelCount, h625, ↓reduceIte]; exact Nat.lt_floor_add_one _
    have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    have hmul : Real.log (Real.log (k : ℝ)) < 2 * (m : ℝ) * (2 * Real.log 5) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * Real.log 5)).mp (hfloor.trans_le hm1)
    have hlu_le : Real.log (Real.log (k : ℝ)) ≤ 7 * (m : ℝ) := by nlinarith [h4log5, hm_pos]
    rw [mul_div_assoc', div_le_div_iff₀ hm_pos hlu_pos]; nlinarith [hu_pos, hlu_le]

private lemma five_pow_le_sqrt_log_of_le {k : ℕ} (h625 : 625 ≤ Real.log (k : ℝ)) :
    (5 : ℝ) ^ leeNaorLevelCount k ≤ Real.sqrt (Real.log (k : ℝ)) := by
  have hu_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlu_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos (by linarith)
  set m : ℕ := leeNaorLevelCount k
  have hm_le : (m : ℝ) ≤ Real.log (Real.log (k : ℝ)) / (2 * Real.log 5) := by
    simp only [m, leeNaorLevelCount, not_lt.mpr h625, ↓reduceIte]
    exact Nat.floor_le (div_nonneg hlu_pos.le (by positivity))
  have hm_mul : (m : ℝ) * Real.log 5 ≤ Real.log (Real.log (k : ℝ)) / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 5)).mp hm_le; linarith
  have hexp : (5 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 5) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (5 : ℝ) ^ m), Real.log_pow]
  have hsqrt : Real.exp (Real.log (Real.log (k : ℝ)) / 2) = Real.sqrt (Real.log (k : ℝ)) := by
    symm; refine (Real.sqrt_eq_iff_mul_self_eq hu_pos.le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add, add_halves, Real.exp_log hu_pos]
  rw [hexp, ← hsqrt]; exact Real.exp_le_exp.mpr hm_mul

private lemma five_pow_levelCount_le {k : ℕ} (hk : 3 ≤ k) :
    (5 : ℝ) ^ leeNaorLevelCount k ≤ 2 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
  by_cases h625 : Real.log (k : ℝ) < 625
  · simp only [leeNaorLevelCount, h625, ↓reduceIte, pow_one]
    linarith [two_point_seven_lt_log_div_log_log hk]
  · have hge : 625 ≤ Real.log (k : ℝ) := not_lt.mp h625
    have hu_pos : 0 < Real.log (k : ℝ) := by linarith
    have hlu_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos (one_lt_log_of_three_le hk)
    set t : ℝ := Real.sqrt (Real.log (k : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hu_pos
    have ht_sq : t ^ 2 = Real.log (k : ℝ) := Real.sq_sqrt hu_pos.le
    have hlog_u : Real.log (Real.log (k : ℝ)) ≤ 2 * t := by
      have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      have h2 : Real.log (Real.log (k : ℝ)) = 2 * Real.log t := by
        rw [← ht_sq, Real.log_pow]; norm_num
      linarith
    calc (5 : ℝ) ^ leeNaorLevelCount k ≤ t := five_pow_le_sqrt_log_of_le hge
      _ ≤ 2 * (t ^ 2 / Real.log (Real.log (k : ℝ))) := by
        rw [mul_div_assoc', le_div_iff₀ hlu_pos]; nlinarith [ht_pos, hlog_u]
      _ = 2 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by rw [ht_sq]

private lemma levelCount_mul_five_pow_pred_le {k : ℕ} (hk : 3 ≤ k)
    (h625 : 625 ≤ Real.log (k : ℝ)) :
    (leeNaorLevelCount k : ℝ) * (5 : ℝ) ^ (leeNaorLevelCount k - 1) ≤
      (4 / 15 : ℝ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
  set u : ℝ := Real.log (k : ℝ)
  have hu_pos : 0 < u := by linarith
  have hlu_pos : 0 < Real.log u := Real.log_pos (one_lt_log_of_three_le hk)
  set m : ℕ := leeNaorLevelCount k
  have hm1 : 1 ≤ m := one_le_leeNaorLevelCount k
  have hm_le : (m : ℝ) ≤ Real.log u / 3 := by
    have hf : (m : ℝ) ≤ Real.log u / (2 * Real.log 5) := by
      simp only [m, u, leeNaorLevelCount, not_lt.mpr h625, ↓reduceIte]
      exact Nat.floor_le (div_nonneg hlu_pos.le (by positivity))
    exact hf.trans (div_le_div_of_nonneg_left hlu_pos.le (by norm_num)
      (by linarith [Real.log_five_gt_d9] : 3 ≤ 2 * Real.log 5))
  have h5_pred : (5 : ℝ) ^ (m - 1) ≤ Real.sqrt u / 5 := by
    have hpow : (5 : ℝ) ^ m = 5 * (5 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    linarith [five_pow_le_sqrt_log_of_le h625]
  set t : ℝ := Real.sqrt u
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hu_pos
  have ht_sq : t ^ 2 = u := Real.sq_sqrt hu_pos.le
  set s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hlogs : Real.log s ≤ s / 2 := by
    have hdiv : Real.log s = Real.log (s / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < s / 2), Real.log_two_lt_d9]
  have hlogu_le : Real.log u ≤ 2 * s := by
    have hs4 : s ^ 4 = u := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq, ht_sq]
    have h4 : Real.log u = 4 * Real.log s := by rw [← hs4, Real.log_pow]; norm_num
    linarith
  have hlogu_sq : Real.log u ^ 2 ≤ 4 * t := by
    calc Real.log u ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hlu_pos.le hlogu_le 2
      _ = 4 * t := by rw [mul_pow, hs_sq]; ring
  calc (m : ℝ) * (5 : ℝ) ^ (m - 1) ≤ (Real.log u / 3) * (t / 5) :=
      mul_le_mul hm_le h5_pred (by positivity) (by positivity)
    _ = ((Real.log u ^ 2) * t) / (15 * Real.log u) := by field_simp [hlu_pos.ne']; ring
    _ ≤ ((4 * t) * t) / (15 * Real.log u) := by gcongr
    _ = (4 / 15 : ℝ) * (u / Real.log u) := by rw [mul_assoc, ← sq, ht_sq]; ring

end LeeNaorBounds

section MultiscaleBallMeans

private lemma norm_sum_signed_smul_le {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {w : ι → ℝ} {g : ι → V} {B : ℝ} (_hB : 0 ≤ B)
    (hg : ∀ i ∈ s, w i ≠ 0 → ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, w i • g i‖ ≤ (∑ i ∈ s, |w i|) * B := by
  calc ‖∑ i ∈ s, w i • g i‖
      ≤ ∑ i ∈ s, ‖w i • g i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, |w i| * ‖g i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i ∈ s, |w i| * B := Finset.sum_le_sum fun i hi ↦ by
        by_cases h0 : w i = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hg i hi h0) (abs_nonneg _)
    _ = (∑ i ∈ s, |w i|) * B := (Finset.sum_mul _ _ _).symm

private lemma norm_sum_smul_le {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {w : ι → ℝ} {g : ι → V} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, w i ≠ 0 → ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, w i • g i‖ ≤ (∑ i ∈ s, w i) * B := by
  have heq : ∑ i ∈ s, |w i| = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (hw i hi)
  exact heq ▸ norm_sum_signed_smul_le hB hg

private lemma sum_smul_sub_const {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {a : ι → ℝ} {A : ι → V} (v₀ : V) (ha : ∑ i ∈ s, a i = 1) :
    (∑ i ∈ s, a i • A i) - v₀ = ∑ i ∈ s, a i • (A i - v₀) := by
  have h1 : (∑ i ∈ s, a i) • v₀ = v₀ := by rw [ha, one_smul]
  calc (∑ i ∈ s, a i • A i) - v₀
      = (∑ i ∈ s, a i • A i) - ∑ i ∈ s, a i • v₀ := by rw [← Finset.sum_smul, h1]
    _ = ∑ i ∈ s, a i • (A i - v₀) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm

private lemma sum_sub_sum_smul {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Finset ι} {a b : ι → ℝ} {A B : ι → V} (v₀ : V)
    (ha : ∑ i ∈ s, a i = 1) (hb : ∑ i ∈ s, b i = 1) :
    (∑ i ∈ s, a i • A i) - ∑ i ∈ s, b i • B i =
      (∑ i ∈ s, a i • (A i - B i)) + ∑ i ∈ s, (a i - b i) • (B i - v₀) := by
  have h0 : ∑ i ∈ s, (a i - b i) • v₀ = 0 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ sub_smul (a i) (b i) v₀), Finset.sum_sub_distrib,
      ← Finset.sum_smul, ← Finset.sum_smul, ha, hb, sub_self]
  have h1 : (∑ i ∈ s, a i • A i) - ∑ i ∈ s, b i • B i =
      (∑ i ∈ s, a i • (A i - B i)) + ∑ i ∈ s, (a i - b i) • B i := by
    rw [Finset.sum_congr rfl (fun i _ ↦ smul_sub (a i) (A i) (B i)),
      Finset.sum_congr rfl (fun i _ ↦ sub_smul (a i) (b i) (B i)),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel
  rw [h1, ← sub_zero (∑ i ∈ s, (a i - b i) • B i), ← h0, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm

end MultiscaleBallMeans

/-! ### 2. Multiscale Lee–Naor extension on pseudometric spaces and extended lifting -/

section LeeNaorPseudoMetric

private noncomputable def leeNaorRadius (n : ℤ) (j : ℕ) : ℝ :=
  8 * (5 : ℝ) ^ j * (2 : ℝ) ^ n

private lemma leeNaorRadius_pos (n : ℤ) (j : ℕ) : 0 < leeNaorRadius n j := by
  dsimp only [leeNaorRadius]; positivity

private lemma eight_zpow_le_leeNaorRadius (n : ℤ) (j : ℕ) :
    8 * (2 : ℝ) ^ n ≤ leeNaorRadius n j := by
  have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h2 : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  dsimp only [leeNaorRadius]; nlinarith

private lemma two_mul_leeNaorRadius_add_le (n : ℤ) (j : ℕ) :
    2 * leeNaorRadius n j + 6 * (2 : ℝ) ^ n ≤ leeNaorRadius n (j + 1) - 6 * (2 : ℝ) ^ n := by
  have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h2 : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  dsimp only [leeNaorRadius]; rw [pow_succ']; nlinarith

private lemma leeNaorRadius_le_top (n : ℤ) {j m : ℕ} (hjm : j < m) :
    leeNaorRadius n j ≤ 8 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n := by
  have h5 : (5 : ℝ) ^ j ≤ (5 : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt hjm)
  have h2 : 0 ≤ (2 : ℝ) ^ n := (zpow_pos (by norm_num) n).le
  dsimp only [leeNaorRadius]; gcongr

private noncomputable def goodSet {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (j : ℕ) : Set P :=
  {z : P | 1 ≤ ballCard Sfin z (2 * (2 : ℝ) ^ n) ∧
    Real.log (ballCard Sfin z (2 * leeNaorRadius n j + 6 * (2 : ℝ) ^ n) : ℝ) -
      Real.log (ballCard Sfin z (leeNaorRadius n j - 6 * (2 : ℝ) ^ n) : ℝ) ≤
      Real.log (k : ℝ) / (leeNaorLevelCount k : ℝ)}

private lemma exists_mem_goodSet {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} (hScard : Sfin.card ≤ k) (n : ℤ) {x : P}
    (hx : 1 ≤ ballCard Sfin x (2 * (2 : ℝ) ^ n)) :
    ∃ j ∈ Finset.range (leeNaorLevelCount k), x ∈ goodSet Sfin k n j := by
  set m : ℕ := leeNaorLevelCount k
  have hm1 : 1 ≤ m := one_le_leeNaorLevelCount k
  let A : ℕ → ℕ := fun j ↦ ballCard Sfin x (leeNaorRadius n j - 6 * (2 : ℝ) ^ n)
  let B : ℕ → ℕ := fun j ↦ ballCard Sfin x (2 * leeNaorRadius n j + 6 * (2 : ℝ) ^ n)
  have hA0 : A 0 = ballCard Sfin x (2 * (2 : ℝ) ^ n) := by
    simp only [A, leeNaorRadius, pow_zero, mul_one]; ring_nf
  have hAB : ∀ j, A j ≤ B j := fun j ↦ ballCard_mono Sfin x (by
    linarith [leeNaorRadius_pos n j, (zpow_pos (by norm_num : (0 : ℝ) < 2) n).le])
  have hBA : ∀ j, B j ≤ A (j + 1) :=
    fun j ↦ ballCard_mono Sfin x (two_mul_leeNaorRadius_add_le n j)
  have hA_ge : ∀ j, 1 ≤ A j := fun j ↦ by
    induction j with
    | zero => simpa [hA0] using hx
    | succ j ih => exact (ih.trans (hAB j)).trans (hBA j)
  have htele : ∀ N, 1 ≤ N →
      ∑ j ∈ Finset.range N, (Real.log (B j : ℝ) - Real.log (A j : ℝ)) ≤
        Real.log (B (N - 1) : ℝ) - Real.log (A 0 : ℝ) := fun N hN ↦ by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp
      · have hih := ih hNpos
        have hstep : Real.log (B (N - 1) : ℝ) ≤ Real.log (A N : ℝ) := by
          have h1 : (1 : ℝ) ≤ (B (N - 1) : ℝ) := by
            exact_mod_cast (hA_ge (N - 1)).trans (hAB (N - 1))
          have hle : (B (N - 1) : ℝ) ≤ (A N : ℝ) := by
            have := hBA (N - 1); rw [Nat.sub_add_cancel hNpos] at this; exact_mod_cast this
          exact Real.log_le_log (by positivity) hle
        rw [Finset.sum_range_succ, Nat.succ_sub_one]; linarith
  have hB_le : (B (m - 1) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (ballCard_le_card Sfin x _).trans hScard
  have hB_pos : 0 < (B (m - 1) : ℝ) := by
    exact_mod_cast (hA_ge (m - 1)).trans (hAB (m - 1))
  have hA0_ge1 : (1 : ℝ) ≤ (A 0 : ℝ) := by exact_mod_cast hA_ge 0
  have hsum_le : ∑ j ∈ Finset.range m, (Real.log (B j : ℝ) - Real.log (A j : ℝ)) ≤
      Real.log (k : ℝ) := by
    have h1 := htele m hm1
    have h2 : 0 ≤ Real.log (A 0 : ℝ) := Real.log_nonneg hA0_ge1
    have h3 : Real.log (B (m - 1) : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hB_pos hB_le
    linarith
  by_contra hno; push Not at hno
  have hgt : ∀ j ∈ Finset.range m,
      Real.log (k : ℝ) / (m : ℝ) < Real.log (B j : ℝ) - Real.log (A j : ℝ) := fun j hj ↦ by
    by_contra hle; exact hno j hj ⟨hx, not_lt.mp hle⟩
  have hsum_gt : Real.log (k : ℝ) <
      ∑ j ∈ Finset.range m, (Real.log (B j : ℝ) - Real.log (A j : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
    simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne'] using hlt
  linarith

private noncomputable def scaleAlpha {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (j : ℕ) (x : P) : ℝ := by
  classical
  exact if (goodSet Sfin k n j).Nonempty then
    max 0 (1 - Metric.infDist x (goodSet Sfin k n j) / (2 * (2 : ℝ) ^ n))
  else 0

private lemma scaleAlpha_nonneg {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (j : ℕ) (x : P) :
    0 ≤ scaleAlpha Sfin k n j x := by
  classical
  dsimp only [scaleAlpha]
  split_ifs <;> positivity

private lemma scaleAlpha_eq_one_of_mem {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {j : ℕ} {x : P} (hx : x ∈ goodSet Sfin k n j) :
    scaleAlpha Sfin k n j x = 1 := by
  have hne : (goodSet Sfin k n j).Nonempty := ⟨x, hx⟩
  dsimp only [scaleAlpha]
  rw [ite_eq_left hne, Metric.infDist_zero_of_mem hx, zero_div, sub_zero,
    max_eq_right zero_le_one]

private lemma one_half_le_scaleAlpha_of_dist_le {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {j : ℕ} {x y : P} (hx : x ∈ goodSet Sfin k n j)
    (hxy : dist x y ≤ (2 : ℝ) ^ n) :
    1 / 2 ≤ scaleAlpha Sfin k n j y := by
  have hne : (goodSet Sfin k n j).Nonempty := ⟨x, hx⟩
  have h2 : 0 < 2 * (2 : ℝ) ^ n := mul_pos two_pos (zpow_pos (by norm_num) n)
  have hinf : Metric.infDist y (goodSet Sfin k n j) ≤ (2 : ℝ) ^ n :=
    (Metric.infDist_le_dist_of_mem hx).trans (dist_comm y x ▸ hxy)
  have hdiv : Metric.infDist y (goodSet Sfin k n j) / (2 * (2 : ℝ) ^ n) ≤ 1 / 2 :=
    (div_le_iff₀ h2).mpr (by linarith)
  dsimp only [scaleAlpha]
  rw [ite_eq_left hne, le_max_iff]
  exact Or.inr (by linarith)

private lemma exists_goodSet_of_scaleAlpha_pos {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {j : ℕ} {x : P}
    (hx : 0 < scaleAlpha Sfin k n j x) :
    ∃ z ∈ goodSet Sfin k n j, dist x z < 2 * (2 : ℝ) ^ n := by
  by_cases hne : (goodSet Sfin k n j).Nonempty
  · dsimp only [scaleAlpha] at hx
    rw [ite_eq_left hne] at hx
    have h2 : 0 < 2 * (2 : ℝ) ^ n := mul_pos two_pos (zpow_pos (by norm_num) n)
    have hpos : 0 < 1 - Metric.infDist x (goodSet Sfin k n j) / (2 * (2 : ℝ) ^ n) :=
      lt_of_not_ge fun hle ↦ (max_eq_left hle ▸ hx).false
    exact (Metric.infDist_lt_iff hne).mp ((div_lt_one h2).mp (by linarith))
  · dsimp only [scaleAlpha] at hx
    rw [ite_eq_right hne] at hx
    exact absurd hx (lt_irrefl 0)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_le]; rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; exact abs_le.mp le_rfl
  · rw [max_eq_right ha, max_eq_left hb]
    exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
  · rw [max_eq_left ha, max_eq_right hb]
    exact ⟨by linarith [neg_abs_le (a - b)], by linarith [abs_nonneg (a - b)]⟩
  · rw [max_eq_left ha, max_eq_left hb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private lemma scaleAlpha_abs_sub_le {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (j : ℕ) (x y : P) :
    |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y| ≤ dist x y / (2 * (2 : ℝ) ^ n) := by
  have h2 : 0 < 2 * (2 : ℝ) ^ n := mul_pos two_pos (zpow_pos (by norm_num) n)
  by_cases hne : (goodSet Sfin k n j).Nonempty
  · dsimp only [scaleAlpha]; rw [ite_eq_left hne, ite_eq_left hne]
    have htri : |Metric.infDist x (goodSet Sfin k n j) - Metric.infDist y (goodSet Sfin k n j)| ≤
        dist x y := abs_le.mpr
      ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := goodSet Sfin k n j),
          dist_comm x y],
       by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := goodSet Sfin k n j)]⟩
    set a : ℝ := 1 - Metric.infDist x (goodSet Sfin k n j) / (2 * (2 : ℝ) ^ n)
    set b : ℝ := 1 - Metric.infDist y (goodSet Sfin k n j) / (2 * (2 : ℝ) ^ n)
    have heq : a - b =
        -(Metric.infDist x (goodSet Sfin k n j) - Metric.infDist y (goodSet Sfin k n j)) /
          (2 * (2 : ℝ) ^ n) := by ring
    exact (abs_max_zero_sub_le a b).trans (by
      rw [heq, abs_div, abs_neg, abs_of_pos h2]
      exact div_le_div_of_nonneg_right htri h2.le)
  · dsimp only [scaleAlpha]; rw [ite_eq_right hne, ite_eq_right hne, sub_self, abs_zero]
    exact div_nonneg dist_nonneg h2.le

private noncomputable def scaleAlphaSum {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (x : P) : ℝ :=
  ∑ j ∈ Finset.range (leeNaorLevelCount k), scaleAlpha Sfin k n j x

private lemma scaleAlphaSum_nonneg {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (x : P) : 0 ≤ scaleAlphaSum Sfin k n x :=
  Finset.sum_nonneg fun j _ ↦ scaleAlpha_nonneg Sfin k n j x

private lemma one_le_scaleAlphaSum_of_infDist_lt {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} (hSne : Sfin.Nonempty) (hScard : Sfin.card ≤ k)
    {n : ℤ} {x : P} (hDx : Metric.infDist x (Sfin : Set P) < 2 * (2 : ℝ) ^ n) :
    1 ≤ scaleAlphaSum Sfin k n x := by
  obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff hSne).mp hDx
  obtain ⟨j, hj_mem, hj_good⟩ := exists_mem_goodSet hScard n (one_le_ballCard_of_mem hs hds.le)
  have h1 := scaleAlpha_eq_one_of_mem hj_good
  have h2 := Finset.single_le_sum (fun i _ ↦ scaleAlpha_nonneg Sfin k n i x) hj_mem
  dsimp only [scaleAlphaSum]; linarith

private lemma one_half_le_scaleAlphaSum_of_dist_le {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} (hSne : Sfin.Nonempty) (hScard : Sfin.card ≤ k)
    {n : ℤ} {x y : P} (hDx : Metric.infDist x (Sfin : Set P) < 2 * (2 : ℝ) ^ n)
    (hxy : dist x y ≤ (2 : ℝ) ^ n) :
    1 / 2 ≤ scaleAlphaSum Sfin k n y := by
  obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff hSne).mp hDx
  obtain ⟨j, hj_mem, hj_good⟩ := exists_mem_goodSet hScard n (one_le_ballCard_of_mem hs hds.le)
  have h1 := one_half_le_scaleAlpha_of_dist_le hj_good hxy
  have h2 := Finset.single_le_sum (fun i _ ↦ scaleAlpha_nonneg Sfin k n i y) hj_mem
  dsimp only [scaleAlphaSum]; linarith

private noncomputable def scaleWeight {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (j : ℕ) (x : P) : ℝ :=
  if scaleAlphaSum Sfin k n x = 0 then 0 else scaleAlpha Sfin k n j x / scaleAlphaSum Sfin k n x

private lemma scaleWeight_nonneg {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (k : ℕ) (n : ℤ) (j : ℕ) (x : P) : 0 ≤ scaleWeight Sfin k n j x := by
  dsimp only [scaleWeight]; split_ifs
  · exact le_refl 0
  · exact div_nonneg (scaleAlpha_nonneg Sfin k n j x) (scaleAlphaSum_nonneg Sfin k n x)

private lemma pos_scaleAlpha_of_scaleWeight_ne_zero {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {j : ℕ} {x : P} (hw : scaleWeight Sfin k n j x ≠ 0) :
    0 < scaleAlpha Sfin k n j x := by
  by_contra hle
  exact hw (by simp [scaleWeight, le_antisymm (not_lt.mp hle) (scaleAlpha_nonneg Sfin k n j x)])

private lemma sum_scaleWeight_eq_one {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {x : P} (hx : 0 < scaleAlphaSum Sfin k n x) :
    ∑ j ∈ Finset.range (leeNaorLevelCount k), scaleWeight Sfin k n j x = 1 := by
  have hne : scaleAlphaSum Sfin k n x ≠ 0 := hx.ne'
  simp only [scaleWeight, hne, ↓reduceIte, ← Finset.sum_div]; exact div_self hne

private lemma sum_abs_scaleWeight_sub_le {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {x y : P}
    (hx : 1 ≤ scaleAlphaSum Sfin k n x) (hy : 0 < scaleAlphaSum Sfin k n y) :
    ∑ j ∈ Finset.range (leeNaorLevelCount k),
        |scaleWeight Sfin k n j x - scaleWeight Sfin k n j y| ≤
      (leeNaorLevelCount k : ℝ) * dist x y / (2 : ℝ) ^ n := by
  set m : ℕ := leeNaorLevelCount k
  set Wx : ℝ := scaleAlphaSum Sfin k n x
  set Wy : ℝ := scaleAlphaSum Sfin k n y
  have hWx : 0 < Wx := lt_of_lt_of_le zero_lt_one hx
  have hsum_wy : ∑ j ∈ Finset.range m, scaleWeight Sfin k n j y = 1 := sum_scaleWeight_eq_one hy
  have hW_diff :
      |Wy - Wx| ≤ ∑ j ∈ Finset.range m, |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y| := by
    have heq : Wy - Wx =
        ∑ j ∈ Finset.range m, (scaleAlpha Sfin k n j y - scaleAlpha Sfin k n j x) := by
      dsimp only [Wx, Wy, scaleAlphaSum, m]; rw [Finset.sum_sub_distrib]
    rw [heq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _)
  have hpt : ∀ j ∈ Finset.range m, |scaleWeight Sfin k n j x - scaleWeight Sfin k n j y| ≤
      |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y| / Wx +
        scaleWeight Sfin k n j y * (|Wy - Wx| / Wx) := fun j _ ↦ by
    have hw_eq : scaleWeight Sfin k n j x - scaleWeight Sfin k n j y =
        (scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y) / Wx +
          scaleWeight Sfin k n j y * ((Wy - Wx) / Wx) := by
      dsimp only [scaleWeight]; rw [ite_eq_right hWx.ne', ite_eq_right hy.ne']
      change scaleAlpha Sfin k n j x / Wx - scaleAlpha Sfin k n j y / Wy =
        (scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y) / Wx +
          (scaleAlpha Sfin k n j y / Wy) * ((Wy - Wx) / Wx)
      field_simp [hWx.ne', show Wy ≠ 0 from hy.ne']; ring
    rw [hw_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hWx, abs_mul, abs_of_nonneg (scaleWeight_nonneg Sfin k n j y),
      abs_div, abs_of_pos hWx]
  have h2 : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hsum_a : ∑ j ∈ Finset.range m, |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y| ≤
      (m : ℝ) * dist x y / (2 * (2 : ℝ) ^ n) :=
    (Finset.sum_le_sum fun j _ ↦ scaleAlpha_abs_sub_le Sfin k n j x y).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc'])
  calc ∑ j ∈ Finset.range m, |scaleWeight Sfin k n j x - scaleWeight Sfin k n j y|
      ≤ (∑ j ∈ Finset.range m, |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y|) / Wx +
          (∑ j ∈ Finset.range m, scaleWeight Sfin k n j y) * (|Wy - Wx| / Wx) := by
        refine (Finset.sum_le_sum hpt).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = (∑ j ∈ Finset.range m, |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y| +
          |Wy - Wx|) / Wx := by
        rw [hsum_wy, one_mul, add_div]
    _ ≤ (2 * ∑ j ∈ Finset.range m, |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y|) / Wx := by
        gcongr; linarith
    _ ≤ 2 * (∑ j ∈ Finset.range m, |scaleAlpha Sfin k n j x - scaleAlpha Sfin k n j y|) :=
        div_le_self (by positivity) hx
    _ ≤ 2 * ((m : ℝ) * dist x y / (2 * (2 : ℝ) ^ n)) := by gcongr
    _ = (m : ℝ) * dist x y / (2 : ℝ) ^ n := by ring

private noncomputable def scaleExt {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (k : ℕ) (f : Sfin → V) (n : ℤ) (x : P) : V :=
  ∑ j ∈ Finset.range (leeNaorLevelCount k),
    scaleWeight Sfin k n j x • ballAvg Sfin f x (leeNaorRadius n j) (2 * leeNaorRadius n j)

private lemma one_le_ballCard_of_scaleAlpha_pos {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {k : ℕ} {n : ℤ} {j : ℕ} {x y : P} (hxy : dist x y ≤ (2 : ℝ) ^ n)
    (hy : 0 < scaleAlpha Sfin k n j y) :
    1 ≤ ballCard Sfin x (leeNaorRadius n j) := by
  obtain ⟨z, hzG, hdz⟩ := exists_goodSet_of_scaleAlpha_pos hy
  have hz_card : 1 ≤ (ballFinset Sfin z (2 * (2 : ℝ) ^ n)).card := by
    rw [← ballCard_def]; exact hzG.1
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hz_card
  have hs' := mem_ballFinset.mp hs
  refine one_le_ballCard_of_mem hs'.1 ?_
  calc dist x s ≤ dist x y + dist y z + dist z s := by
        linarith [dist_triangle x z s, dist_triangle x y z]
    _ ≤ (2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n := by linarith [hxy, hdz, hs'.2]
    _ ≤ 8 * (2 : ℝ) ^ n := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) n]
    _ ≤ leeNaorRadius n j := eight_zpow_le_leeNaorRadius n j

private lemma norm_scaleExt_sub_le {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Sfin : Finset P} {k : ℕ} {f : Sfin → V} {c : ℝ≥0} (hf : LipschitzWith c f)
    {n : ℤ} {x : P} (hx : 0 < scaleAlphaSum Sfin k n x) (s₀ : Sfin) {B₀ : ℝ}
    (hB₀ : dist x s₀.val ≤ B₀) :
    ‖scaleExt Sfin k f n x - f s₀‖ ≤
      (c : ℝ) * (16 * (5 : ℝ) ^ (leeNaorLevelCount k - 1) * (2 : ℝ) ^ n + B₀) := by
  set m : ℕ := leeNaorLevelCount k
  have hsum_w : ∑ j ∈ Finset.range m, scaleWeight Sfin k n j x = 1 := sum_scaleWeight_eq_one hx
  have hB_nn : 0 ≤ (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n + B₀) := by
    have h2 : 0 ≤ (2 : ℝ) ^ n := (zpow_pos (by norm_num) n).le
    have hB0_nn : 0 ≤ B₀ := dist_nonneg.trans hB₀
    positivity
  dsimp only [scaleExt]
  rw [sum_smul_sub_const (f s₀) hsum_w]
  refine (norm_sum_smul_le hB_nn (fun j _ ↦ scaleWeight_nonneg Sfin k n j x)
      fun j hj hw ↦ ?_).trans_eq (by rw [hsum_w, one_mul])
  have hcard : 1 ≤ ballCard Sfin x (leeNaorRadius n j) :=
    one_le_ballCard_of_scaleAlpha_pos (by rw [dist_self]; positivity)
      (pos_scaleAlpha_of_scaleWeight_ne_zero hw)
  have hR_pos := leeNaorRadius_pos n j
  refine norm_ballAvg_sub_le Sfin f x (by linarith) hcard (f s₀) fun s hs ↦ ?_
  have h2R : 2 * leeNaorRadius n j ≤ 16 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n := by
    linarith [leeNaorRadius_le_top n (Finset.mem_range.mp hj)]
  calc ‖f s - f s₀‖ = dist (f s) (f s₀) := (dist_eq_norm _ _).symm
    _ ≤ (c : ℝ) * dist s.val s₀.val := hf.dist_le_mul s s₀
    _ ≤ (c : ℝ) * (2 * leeNaorRadius n j + B₀) := by
        gcongr; exact (dist_triangle s.val x s₀.val).trans (add_le_add (dist_comm s.val x ▸ hs) hB₀)
    _ ≤ (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n + B₀) := by gcongr

private lemma norm_scaleExt_sub_scaleExt_le {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Sfin : Finset P} {k : ℕ} (hk : 3 ≤ k) (hSne : Sfin.Nonempty) (hScard : Sfin.card ≤ k)
    {f : Sfin → V} {c : ℝ≥0} (hf : LipschitzWith c f) {n : ℤ} {x y : P}
    (hxy : dist x y ≤ (2 : ℝ) ^ n) (hDx : Metric.infDist x (Sfin : Set P) < 2 * (2 : ℝ) ^ n) :
    ‖scaleExt Sfin k f n x - scaleExt Sfin k f n y‖ ≤
      144 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) * (c : ℝ) * dist x y := by
  set m : ℕ := leeNaorLevelCount k
  set u : ℝ := Real.log (k : ℝ)
  set lu : ℝ := Real.log u
  have h2_pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hq_pos : 0 < u / lu := by linarith [two_point_seven_lt_log_div_log_log hk]
  have h0_prod : 0 ≤ (c : ℝ) * dist x y := mul_nonneg (NNReal.coe_nonneg c) dist_nonneg
  obtain ⟨s₀, hs₀_mem, hs₀_dist⟩ := (Metric.infDist_lt_iff hSne).mp hDx
  have hWx_ge : 1 ≤ scaleAlphaSum Sfin k n x :=
    one_le_scaleAlphaSum_of_infDist_lt hSne hScard hDx
  have hWy_pos : 0 < scaleAlphaSum Sfin k n y :=
    lt_of_lt_of_le (by norm_num) (one_half_le_scaleAlphaSum_of_dist_le hSne hScard hDx hxy)
  have hwx_sum : ∑ j ∈ Finset.range m, scaleWeight Sfin k n j x = 1 :=
    sum_scaleWeight_eq_one (by linarith)
  have hwy_sum : ∑ j ∈ Finset.range m, scaleWeight Sfin k n j y = 1 :=
    sum_scaleWeight_eq_one hWy_pos
  let Ex := fun j ↦ ballAvg Sfin f x (leeNaorRadius n j) (2 * leeNaorRadius n j)
  let Ey := fun j ↦ ballAvg Sfin f y (leeNaorRadius n j) (2 * leeNaorRadius n j)
  have hsplit : scaleExt Sfin k f n x - scaleExt Sfin k f n y =
      ∑ j ∈ Finset.range m, scaleWeight Sfin k n j x • (Ex j - Ey j) +
        ∑ j ∈ Finset.range m, (scaleWeight Sfin k n j x - scaleWeight Sfin k n j y) •
          (Ey j - f ⟨s₀, hs₀_mem⟩) :=
    sum_sub_sum_smul (f ⟨s₀, hs₀_mem⟩) hwx_sum hwy_sum
  have hterm1 : ‖∑ j ∈ Finset.range m, scaleWeight Sfin k n j x • (Ex j - Ey j)‖ ≤
      133 * (u / lu) * (c : ℝ) * dist x y := by
    refine (norm_sum_smul_le (B := 133 * (u / lu) * (c : ℝ) * dist x y) (by positivity)
      (fun j _ ↦ scaleWeight_nonneg Sfin k n j x) fun j _ hw ↦ ?_).trans_eq
      (by rw [hwx_sum, one_mul])
    obtain ⟨z, hzG, hxz⟩ :=
      exists_goodSet_of_scaleAlpha_pos (pos_scaleAlpha_of_scaleWeight_ne_zero hw)
    have hsubA : ballFinset Sfin z (leeNaorRadius n j - 6 * (2 : ℝ) ^ n) ⊆
        ballFinset Sfin x (leeNaorRadius n j - dist x y) := by
      rw [show leeNaorRadius n j - 6 * (2 : ℝ) ^ n =
          (leeNaorRadius n j - dist x y) - (6 * (2 : ℝ) ^ n - dist x y) by ring]
      exact ballFinset_sub_subset Sfin (by linarith [dist_comm z x, hxz, hxy, h2_pos])
    have hsubB : ballFinset Sfin x (2 * leeNaorRadius n j + dist x y) ⊆
        ballFinset Sfin z (2 * leeNaorRadius n j + 6 * (2 : ℝ) ^ n) := by
      rw [show 2 * leeNaorRadius n j + 6 * (2 : ℝ) ^ n =
          (2 * leeNaorRadius n j + dist x y) + (6 * (2 : ℝ) ^ n - dist x y) by ring]
      exact ballFinset_subset_add Sfin (by linarith [dist_comm z x, hxz, hxy, h2_pos])
    have hcardA_z : 1 ≤ ballCard Sfin z (leeNaorRadius n j - 6 * (2 : ℝ) ^ n) :=
      hzG.1.trans (ballCard_mono Sfin z (by linarith [eight_zpow_le_leeNaorRadius n j]))
    have hcard_A : ballCard Sfin z (leeNaorRadius n j - 6 * (2 : ℝ) ^ n) ≤
        ballCard Sfin x (leeNaorRadius n j - dist x y) := by
      rw [ballCard_def, ballCard_def]
      exact Finset.card_le_card hsubA
    have hcardA_x : 1 ≤ ballCard Sfin x (leeNaorRadius n j - dist x y) :=
      hcardA_z.trans hcard_A
    have hR_pos := leeNaorRadius_pos n j
    have h2δ : 2 * dist x y ≤ 2 * leeNaorRadius n j - leeNaorRadius n j := by
      linarith [eight_zpow_le_leeNaorRadius n j, hxy]
    have hB : ∀ s : Sfin, dist x s.val ≤ 2 * leeNaorRadius n j + dist x y →
        ‖f s - f ⟨s₀, hs₀_mem⟩‖ ≤ (c : ℝ) * (19 * (5 : ℝ) ^ j * (2 : ℝ) ^ n) := fun s hs ↦ by
      have h5j : (1 : ℝ) ≤ (5 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      calc ‖f s - f ⟨s₀, hs₀_mem⟩‖ = dist (f s) (f ⟨s₀, hs₀_mem⟩) := (dist_eq_norm _ _).symm
        _ ≤ (c : ℝ) * dist s.val s₀ := hf.dist_le_mul s ⟨s₀, hs₀_mem⟩
        _ ≤ (c : ℝ) * (19 * (5 : ℝ) ^ j * (2 : ℝ) ^ n) := by
            gcongr
            have hd : dist s.val s₀ ≤ dist x s.val + dist x s₀ :=
              (dist_triangle s.val x s₀).trans_eq (by rw [dist_comm s.val x])
            dsimp only [leeNaorRadius] at hs hd ⊢; nlinarith [hs, hs₀_dist, hxy, h5j, h2_pos]
    have havg := norm_ballAvg_sub_ballAvg_le Sfin f x y (by linarith) h2δ hcardA_x
      (f ⟨s₀, hs₀_mem⟩) hB
    have hlog_le : Real.log (ballCard Sfin x (2 * leeNaorRadius n j + dist x y) : ℝ) -
        Real.log (ballCard Sfin x (leeNaorRadius n j - dist x y) : ℝ) ≤ u / (m : ℝ) := by
      have hposA : (0 : ℝ) < (ballCard Sfin z (leeNaorRadius n j - 6 * (2 : ℝ) ^ n) : ℝ) := by
        exact_mod_cast hcardA_z
      have hposBx : (0 : ℝ) < (ballCard Sfin x (2 * leeNaorRadius n j + dist x y) : ℝ) := by
        exact_mod_cast hcardA_x.trans
          (ballCard_mono Sfin x (by linarith [hR_pos, dist_nonneg (x := x) (y := y)]))
      have hcard_B : ballCard Sfin x (2 * leeNaorRadius n j + dist x y) ≤
          ballCard Sfin z (2 * leeNaorRadius n j + 6 * (2 : ℝ) ^ n) := by
        rw [ballCard_def, ballCard_def]
        exact Finset.card_le_card hsubB
      have hl1 := Real.log_le_log hposBx (Nat.cast_le.mpr hcard_B)
      have hl2 := Real.log_le_log hposA (Nat.cast_le.mpr hcard_A)
      linarith [hzG.2]
    have hcancel : 8 * dist x y / (2 * leeNaorRadius n j - leeNaorRadius n j) * (u / (m : ℝ)) *
        ((c : ℝ) * (19 * (5 : ℝ) ^ j * (2 : ℝ) ^ n)) = 19 * (u / (m : ℝ)) * (c : ℝ) * dist x y := by
      dsimp only [leeNaorRadius]; have h5pos : (5 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [h5pos, h2_pos.ne']; ring
    calc ‖Ex j - Ey j‖
        ≤ 8 * dist x y / (2 * leeNaorRadius n j - leeNaorRadius n j) *
            (Real.log (ballCard Sfin x (2 * leeNaorRadius n j + dist x y) : ℝ) -
              Real.log (ballCard Sfin x (leeNaorRadius n j - dist x y) : ℝ)) *
            ((c : ℝ) * (19 * (5 : ℝ) ^ j * (2 : ℝ) ^ n)) := havg
      _ ≤ 8 * dist x y / (2 * leeNaorRadius n j - leeNaorRadius n j) * (u / (m : ℝ)) *
            ((c : ℝ) * (19 * (5 : ℝ) ^ j * (2 : ℝ) ^ n)) := by
          gcongr; exact div_nonneg (by positivity) (by linarith)
      _ = 19 * (u / (m : ℝ)) * (c : ℝ) * dist x y := hcancel
      _ ≤ 133 * (u / lu) * (c : ℝ) * dist x y := by nlinarith [log_div_levelCount_le hk, h0_prod]
  have hterm2 : ‖∑ j ∈ Finset.range m,
        (scaleWeight Sfin k n j x - scaleWeight Sfin k n j y) • (Ey j - f ⟨s₀, hs₀_mem⟩)‖ ≤
      11 * (u / lu) * (c : ℝ) * dist x y := by
    have hB_nn : 0 ≤ (c : ℝ) * (19 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n) := by positivity
    have hbd : ‖∑ j ∈ Finset.range m,
          (scaleWeight Sfin k n j x - scaleWeight Sfin k n j y) • (Ey j - f ⟨s₀, hs₀_mem⟩)‖ ≤
        (∑ j ∈ Finset.range m, |scaleWeight Sfin k n j x - scaleWeight Sfin k n j y|) *
          ((c : ℝ) * (19 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n)) := by
      refine norm_sum_signed_smul_le hB_nn fun j hj hne ↦ ?_
      have hcard_y : 1 ≤ ballCard Sfin y (leeNaorRadius n j) := by
        by_cases hwx0 : scaleWeight Sfin k n j x = 0
        · exact one_le_ballCard_of_scaleAlpha_pos (by rw [dist_self]; positivity)
            (pos_scaleAlpha_of_scaleWeight_ne_zero (fun h ↦ hne (by rw [hwx0, h, sub_self])))
        · exact one_le_ballCard_of_scaleAlpha_pos (dist_comm y x ▸ hxy)
            (pos_scaleAlpha_of_scaleWeight_ne_zero hwx0)
      have hR_pos := leeNaorRadius_pos n j
      refine norm_ballAvg_sub_le Sfin f y (by linarith) hcard_y (f ⟨s₀, hs₀_mem⟩) fun s hs ↦ ?_
      have h5m : (1 : ℝ) ≤ (5 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
      have hRj := leeNaorRadius_le_top n (Finset.mem_range.mp hj)
      have hd : dist s.val s₀ ≤ dist y s.val + dist y x + dist x s₀ := by
        linarith [dist_triangle s.val x s₀, dist_triangle s.val y x, dist_comm s.val y]
      calc ‖f s - f ⟨s₀, hs₀_mem⟩‖ = dist (f s) (f ⟨s₀, hs₀_mem⟩) := (dist_eq_norm _ _).symm
        _ ≤ (c : ℝ) * dist s.val s₀ := hf.dist_le_mul s ⟨s₀, hs₀_mem⟩
        _ ≤ (c : ℝ) * (19 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n) := by
            gcongr; dsimp only [leeNaorRadius] at hs hRj
            have h23 : 3 * (2 : ℝ) ^ n ≤ 3 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n := by
              nlinarith [h5m, h2_pos]
            linarith [hd, hs, hs₀_dist, dist_comm y x ▸ hxy, hRj, h23]
    have hm5_le : 19 * ((m : ℝ) * (5 : ℝ) ^ (m - 1)) ≤ 11 * (u / lu) := by
      by_cases h625 : 625 ≤ u
      · linarith [levelCount_mul_five_pow_pred_le hk h625]
      · have hm_eq : m = 1 := by simp [m, u, leeNaorLevelCount, not_le.mp h625]
        have h27 := two_point_seven_lt_log_div_log_log hk
        rw [hm_eq]; norm_num; linarith
    calc _ ≤ ((m : ℝ) * dist x y / (2 : ℝ) ^ n) *
            ((c : ℝ) * (19 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n)) :=
          hbd.trans (mul_le_mul_of_nonneg_right (sum_abs_scaleWeight_sub_le hWx_ge hWy_pos) hB_nn)
      _ = 19 * ((m : ℝ) * (5 : ℝ) ^ (m - 1)) * (c : ℝ) * dist x y := by field_simp [h2_pos.ne']
      _ ≤ 11 * (u / lu) * (c : ℝ) * dist x y := by nlinarith [hm5_le, h0_prod]
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [hterm1, hterm2])

private noncomputable def tentBase (u : ℝ) : ℝ :=
  max 0 (min (2 * u - 1) (2 - u))

private lemma tentBase_nonneg (u : ℝ) : 0 ≤ tentBase u := le_max_left 0 _

private lemma tentBase_abs_sub_le (u v : ℝ) : |tentBase u - tentBase v| ≤ 2 * |u - v| := by
  have hmin : ∀ a₁ a₂ b₁ b₂ : ℝ, |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ a₂ b₁ b₂; rw [abs_le]
    rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans (neg_abs_le _),
        (le_abs_self _).trans (le_max_left _ _)⟩
    · rw [min_eq_left h1, min_eq_right h2]
      exact ⟨by linarith [neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|],
        by linarith [le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]⟩
    · rw [min_eq_right h1, min_eq_left h2]
      exact ⟨by linarith [neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|],
        by linarith [le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]⟩
    · rw [min_eq_right h1, min_eq_right h2]
      exact ⟨(neg_le_neg (le_max_right _ _)).trans (neg_abs_le _),
        (le_abs_self _).trans (le_max_right _ _)⟩
  refine (abs_max_zero_sub_le _ _).trans ((hmin _ _ _ _).trans (max_le ?_ ?_))
  · rw [show (2 * u - 1) - (2 * v - 1) = 2 * (u - v) by ring, abs_mul, abs_of_pos two_pos]
  · rw [show (2 - u) - (2 - v) = -(u - v) by ring, abs_neg]; linarith [abs_nonneg (u - v)]

private noncomputable def dyadicLevel (r : ℝ) : ℤ :=
  Int.floor (Real.log r / Real.log 2)

private lemma zpow_dyadicLevel_le {r : ℝ} (hr : 0 < r) : (2 : ℝ) ^ dyadicLevel r ≤ r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (dyadicLevel r : ℝ) * Real.log 2 ≤ Real.log r := (le_div_iff₀ hlog2).mp (Int.floor_le _)
  conv_rhs => rw [← Real.exp_log hr]
  rw [← Real.rpow_intCast (2 : ℝ) (dyadicLevel r),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact Real.exp_le_exp.mpr h1

private lemma lt_zpow_dyadicLevel_add_one {r : ℝ} (hr : 0 < r) :
    r < (2 : ℝ) ^ (dyadicLevel r + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log r < ((dyadicLevel r : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
  conv_lhs => rw [← Real.exp_log hr]
  rw [← Real.rpow_intCast (2 : ℝ) (dyadicLevel r + 1),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  push_cast; exact Real.exp_lt_exp.mpr h1

private noncomputable def tentWeight {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (n : ℤ) (x : P) : ℝ :=
  tentBase (Metric.infDist x (Sfin : Set P) / (2 : ℝ) ^ n)

private lemma tentWeight_nonneg {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (n : ℤ) (x : P) : 0 ≤ tentWeight Sfin n x :=
  tentBase_nonneg _

private lemma tentWeight_abs_sub_le {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) (n : ℤ) (x y : P) :
    |tentWeight Sfin n x - tentWeight Sfin n y| ≤ 2 * dist x y / (2 : ℝ) ^ n := by
  have h2_pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have htri : |Metric.infDist x (Sfin : Set P) - Metric.infDist y (Sfin : Set P)| ≤ dist x y :=
    abs_le.mpr
      ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := (Sfin : Set P)),
          dist_comm x y],
       by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := (Sfin : Set P))]⟩
  dsimp only [tentWeight]
  refine (tentBase_abs_sub_le _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos h2_pos]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri h2_pos.le)
    two_pos.le).trans_eq (by ring)

private lemma tentWeight_eq_zero_of_not_mem {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) {x : P} (hx : 0 < Metric.infDist x (Sfin : Set P)) {n : ℤ}
    (hn0 : n ≠ dyadicLevel (Metric.infDist x (Sfin : Set P)))
    (hn1 : n ≠ dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1) :
    tentWeight Sfin n x = 0 := by
  set D : ℝ := Metric.infDist x (Sfin : Set P)
  set n₀ : ℤ := dyadicLevel D
  have h2_pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hle : (2 : ℝ) ^ n₀ ≤ D := zpow_dyadicLevel_le hx
  have hlt : D < (2 : ℝ) ^ (n₀ + 1) := lt_zpow_dyadicLevel_add_one hx
  dsimp only [tentWeight, tentBase]; rw [max_eq_left]; simp only [min_le_iff]
  rcases lt_or_gt_of_ne hn0 with hlt0 | hgt0
  · right
    have h2 : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ n₀ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    linarith [(le_div_iff₀ h2_pos).mpr (by linarith : 2 * (2 : ℝ) ^ n ≤ D)]
  · left
    have h2 : (2 : ℝ) ^ (n₀ + 2) ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (n₀ + 2) = 2 * (2 : ℝ) ^ (n₀ + 1) := by
      rw [show n₀ + 2 = n₀ + 1 + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring
    have hdiv : D / (2 : ℝ) ^ n < 1 / 2 := (div_lt_iff₀ h2_pos).mpr (by linarith)
    linarith

private lemma sum_tentWeight_eq_one {P : Type*} [PseudoMetricSpace P]
    (Sfin : Finset P) {x : P} (hx : 0 < Metric.infDist x (Sfin : Set P))
    {I : Finset ℤ}
    (hI : ({dyadicLevel (Metric.infDist x (Sfin : Set P)),
        dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1} : Finset ℤ) ⊆ I) :
    ∑ n ∈ I, tentWeight Sfin n x = 1 := by
  set D : ℝ := Metric.infDist x (Sfin : Set P)
  set n₀ : ℤ := dyadicLevel D
  have hle : (2 : ℝ) ^ n₀ ≤ D := zpow_dyadicLevel_le hx
  have hlt : D < (2 : ℝ) ^ (n₀ + 1) := lt_zpow_dyadicLevel_add_one hx
  have h2_pos : 0 < (2 : ℝ) ^ n₀ := zpow_pos (by norm_num) n₀
  have hsub : ∑ n ∈ I, tentWeight Sfin n x = tentWeight Sfin n₀ x + tentWeight Sfin (n₀ + 1) x := by
    rw [← Finset.sum_subset hI fun n _ hn ↦ ?_]
    · simp [Finset.sum_pair (by omega : n₀ ≠ n₀ + 1)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact tentWeight_eq_zero_of_not_mem Sfin hx hn.1 hn.2
  set u : ℝ := D / (2 : ℝ) ^ n₀
  have hu1 : 1 ≤ u := (one_le_div h2_pos).mpr hle
  have hu2 : u < 2 := (div_lt_iff₀ h2_pos).mpr (by
    rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm] at hlt)
  have ht0 : tentWeight Sfin n₀ x = 2 - u := by
    change tentBase u = 2 - u; dsimp only [tentBase]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have ht1 : tentWeight Sfin (n₀ + 1) x = u - 1 := by
    have hdiv : D / (2 : ℝ) ^ (n₀ + 1) = u / 2 := by
      dsimp only [u]; rw [zpow_add₀ (by norm_num), zpow_one]; ring
    change tentBase (D / (2 : ℝ) ^ (n₀ + 1)) = u - 1
    rw [hdiv]; dsimp only [tentBase]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [hsub, ht0, ht1]; ring

private lemma infDist_lt_two_mul_zpow_of_tentWeight_pos {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {n : ℤ} {x : P} (h : 0 < tentWeight Sfin n x) :
    Metric.infDist x (Sfin : Set P) < 2 * (2 : ℝ) ^ n := by
  have h2_pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  dsimp only [tentWeight, tentBase] at h
  have hmin : 0 < min (2 * (Metric.infDist x (Sfin : Set P) / (2 : ℝ) ^ n) - 1)
      (2 - Metric.infDist x (Sfin : Set P) / (2 : ℝ) ^ n) := by simpa using h
  exact (div_lt_iff₀ h2_pos).mp (by linarith [(lt_min_iff.mp hmin).2])

private lemma zpow_le_two_mul_infDist_of_tentWeight_pos {P : Type*} [PseudoMetricSpace P]
    {Sfin : Finset P} {n : ℤ} {x : P} (h : 0 < tentWeight Sfin n x) :
    (2 : ℝ) ^ n ≤ 2 * Metric.infDist x (Sfin : Set P) := by
  have h2_pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  dsimp only [tentWeight, tentBase] at h
  have hmin : 0 < min (2 * (Metric.infDist x (Sfin : Set P) / (2 : ℝ) ^ n) - 1)
      (2 - Metric.infDist x (Sfin : Set P) / (2 : ℝ) ^ n) := by simpa using h
  have h1 : (1 / 2 : ℝ) < Metric.infDist x (Sfin : Set P) / (2 : ℝ) ^ n := by
    linarith [(lt_min_iff.mp hmin).1]
  linarith [(lt_div_iff₀ h2_pos).mp h1]

private noncomputable def leeNaorPseudoExt {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (k : ℕ) (f : Sfin → V) (x : P) : V := by
  classical
  exact if Metric.infDist x (Sfin : Set P) = 0 then
    if hs : ∃ s : Sfin, dist x s.val = 0 then f hs.choose else 0
  else ∑ n ∈ ({dyadicLevel (Metric.infDist x (Sfin : Set P)),
      dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1} : Finset ℤ),
    tentWeight Sfin n x • scaleExt Sfin k f n x

private lemma leeNaorPseudoExt_eq_sum {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (k : ℕ) (f : Sfin → V) {x : P}
    (hx : 0 < Metric.infDist x (Sfin : Set P)) {I : Finset ℤ}
    (hI : ({dyadicLevel (Metric.infDist x (Sfin : Set P)),
        dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1} : Finset ℤ) ⊆ I) :
    leeNaorPseudoExt Sfin k f x = ∑ n ∈ I, tentWeight Sfin n x • scaleExt Sfin k f n x := by
  classical
  simp only [leeNaorPseudoExt, hx.ne', ↓reduceIte]
  refine Finset.sum_subset hI fun n _ hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rw [tentWeight_eq_zero_of_not_mem Sfin hx hn.1 hn.2, zero_smul]

private lemma leeNaorPseudoExt_eq_of_dist_zero {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (k : ℕ) {f : Sfin → V} {c : ℝ≥0} (hf : LipschitzWith c f)
    {x : P} (hx0 : Metric.infDist x (Sfin : Set P) = 0) {s : Sfin} (hxs : dist x s.val = 0) :
    leeNaorPseudoExt Sfin k f x = f s := by
  classical
  have hs : ∃ s' : Sfin, dist x s'.val = 0 := ⟨s, hxs⟩
  simp only [leeNaorPseudoExt, hx0, ↓reduceIte]
  rw [dite_eq_left hs]
  have hd0 : dist hs.choose s = 0 := by
    rw [Subtype.dist_eq]
    exact le_antisymm
      (by linarith [dist_triangle hs.choose.val x s.val,
        dist_comm x hs.choose.val ▸ hs.choose_spec, hxs])
      dist_nonneg
  exact dist_eq_zero.mp (le_antisymm (by simpa [hd0] using hf.dist_le_mul hs.choose s) dist_nonneg)

private lemma leeNaorPseudoExt_eq_on {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Sfin : Finset P) (k : ℕ) {f : Sfin → V} {c : ℝ≥0} (hf : LipschitzWith c f) (s : Sfin) :
    leeNaorPseudoExt Sfin k f s.val = f s :=
  leeNaorPseudoExt_eq_of_dist_zero Sfin k hf (Metric.infDist_zero_of_mem s.property)
      (dist_self s.val)

private lemma norm_leeNaorPseudoExt_sub_le {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Sfin : Finset P} {k : ℕ} (hSne : Sfin.Nonempty) (hScard : Sfin.card ≤ k)
    {f : Sfin → V} {c : ℝ≥0} (hf : LipschitzWith c f) {x : P}
    (hx : 0 < Metric.infDist x (Sfin : Set P)) (s₀ : Sfin) {B₀ : ℝ} (hB₀ : dist x s₀.val ≤ B₀) :
    ‖leeNaorPseudoExt Sfin k f x - f s₀‖ ≤
      (c : ℝ) * (32 * (5 : ℝ) ^ (leeNaorLevelCount k - 1) * Metric.infDist x (Sfin : Set P) +
        B₀) := by
  set I : Finset ℤ := {dyadicLevel (Metric.infDist x (Sfin : Set P)),
    dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1}
  have hsum_t : ∑ n ∈ I, tentWeight Sfin n x = 1 := sum_tentWeight_eq_one Sfin hx Finset.Subset.rfl
  rw [leeNaorPseudoExt_eq_sum Sfin k f hx Finset.Subset.rfl, sum_smul_sub_const (f s₀) hsum_t]
  have hB0_nn : 0 ≤ B₀ := dist_nonneg.trans hB₀
  have hbound_nn : 0 ≤ (c : ℝ) *
      (32 * (5 : ℝ) ^ (leeNaorLevelCount k - 1) * Metric.infDist x (Sfin : Set P) + B₀) := by
    have := Metric.infDist_nonneg (x := x) (s := (Sfin : Set P)); positivity
  refine (norm_sum_smul_le hbound_nn (fun n _ ↦ tentWeight_nonneg Sfin n x)
      fun n _ hw ↦ ?_).trans_eq (by rw [hsum_t, one_mul])
  have hw_pos : 0 < tentWeight Sfin n x := lt_of_le_of_ne (tentWeight_nonneg Sfin n x) (Ne.symm hw)
  have hW_pos : 0 < scaleAlphaSum Sfin k n x := lt_of_lt_of_le zero_lt_one
    (one_le_scaleAlphaSum_of_infDist_lt hSne hScard
      (infDist_lt_two_mul_zpow_of_tentWeight_pos hw_pos))
  have h2n := zpow_le_two_mul_infDist_of_tentWeight_pos hw_pos
  have h16 : 16 * (5 : ℝ) ^ (leeNaorLevelCount k - 1) * (2 : ℝ) ^ n ≤
      32 * (5 : ℝ) ^ (leeNaorLevelCount k - 1) * Metric.infDist x (Sfin : Set P) := by
    nlinarith [h2n, show (0 : ℝ) ≤ (5 : ℝ) ^ (leeNaorLevelCount k - 1) by positivity]
  exact (norm_scaleExt_sub_le hf hW_pos s₀ hB₀).trans
    (mul_le_mul_of_nonneg_left (add_le_add h16 le_rfl) (NNReal.coe_nonneg c))

private lemma exists_lee_naor_pseudoMetric_ext {P V : Type*} [PseudoMetricSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (hk : 3 ≤ k)
    (Sfin : Finset P) (hSne : Sfin.Nonempty) (hScard : Sfin.card ≤ k)
    {c : ℝ≥0} {f : Sfin → V} (hf : LipschitzWith c f) :
    ∃ g : P → V, (∀ s : Sfin, g s.val = f s) ∧
      ∀ x y : P, ‖g x - g y‖ ≤
        256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) * (c : ℝ) * dist x y := by
  classical
  refine ⟨leeNaorPseudoExt Sfin k f, leeNaorPseudoExt_eq_on Sfin k hf, fun x y ↦ ?_⟩
  set u : ℝ := Real.log (k : ℝ)
  set lu : ℝ := Real.log u
  set m : ℕ := leeNaorLevelCount k
  have h27 : (2.7 : ℝ) < u / lu := two_point_seven_lt_log_div_log_log hk
  have hm1 : 1 ≤ m := one_le_leeNaorLevelCount k
  have h5_pred_le : (5 : ℝ) ^ (m - 1) ≤ (2 / 5 : ℝ) * (u / lu) := by
    have hpow : (5 : ℝ) ^ m = 5 * (5 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    linarith [five_pow_levelCount_le hk]
  have h1_le_uq : (1 : ℝ) ≤ u / lu := by linarith
  have hcomp : IsCompact (Sfin : Set P) := Sfin.finite_toSet.isCompact
  have hzero_le : ∀ z w : P, Metric.infDist z (Sfin : Set P) = 0 →
      0 < Metric.infDist w (Sfin : Set P) →
      ‖leeNaorPseudoExt Sfin k f z - leeNaorPseudoExt Sfin k f w‖ ≤
        256 * (u / lu) * (c : ℝ) * dist z w := fun z w hz0 hw_pos ↦ by
    obtain ⟨s₀, hs₀_mem, hs₀_dist⟩ := hcomp.exists_infDist_eq_dist hSne z
    have hzs : dist z s₀ = 0 := hz0 ▸ hs₀_dist.symm
    have hgz := leeNaorPseudoExt_eq_of_dist_zero Sfin k hf hz0 (s := ⟨s₀, hs₀_mem⟩) hzs
    have hws : dist w s₀ ≤ dist z w := by linarith [dist_triangle w z s₀, dist_comm w z]
    have hDw : Metric.infDist w (Sfin : Set P) ≤ dist z w :=
      (Metric.infDist_le_dist_of_mem hs₀_mem).trans hws
    have hnorm := norm_leeNaorPseudoExt_sub_le hSne hScard hf hw_pos ⟨s₀, hs₀_mem⟩ hws
    have h32 : (32 * (5 : ℝ) ^ (m - 1) + 1) ≤ 256 * (u / lu) := by linarith [h5_pred_le, h1_le_uq]
    have h0 : 0 ≤ (c : ℝ) * dist z w := mul_nonneg (NNReal.coe_nonneg c) dist_nonneg
    rw [hgz, norm_sub_rev]
    calc ‖leeNaorPseudoExt Sfin k f w - f ⟨s₀, hs₀_mem⟩‖
        ≤ (c : ℝ) * (32 * (5 : ℝ) ^ (m - 1) * Metric.infDist w (Sfin : Set P) + dist z w) := hnorm
      _ ≤ (c : ℝ) * (32 * (5 : ℝ) ^ (m - 1) * dist z w + dist z w) := by gcongr
      _ = (32 * (5 : ℝ) ^ (m - 1) + 1) * (c : ℝ) * dist z w := by ring
      _ ≤ 256 * (u / lu) * (c : ℝ) * dist z w := by nlinarith [h32, h0]
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := (Sfin : Set P))) with hx0 | hx_pos
  · rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := y) (s := (Sfin : Set P))) with hy0 | hy_pos
    · obtain ⟨sx, hsx_mem, hsx_dist⟩ := hcomp.exists_infDist_eq_dist hSne x
      obtain ⟨sy, hsy_mem, hsy_dist⟩ := hcomp.exists_infDist_eq_dist hSne y
      have hgx := leeNaorPseudoExt_eq_of_dist_zero Sfin k hf hx0.symm
        (s := ⟨sx, hsx_mem⟩) (hx0.symm ▸ hsx_dist.symm)
      have hgy := leeNaorPseudoExt_eq_of_dist_zero Sfin k hf hy0.symm
        (s := ⟨sy, hsy_mem⟩) (hy0.symm ▸ hsy_dist.symm)
      have hd_xy : dist sx sy ≤ dist x y := by
        linarith [dist_triangle sx x y, dist_triangle sx y sy, dist_comm x sx]
      have h0 : 0 ≤ (c : ℝ) * dist x y := mul_nonneg (NNReal.coe_nonneg c) dist_nonneg
      rw [hgx, hgy]
      calc ‖f ⟨sx, hsx_mem⟩ - f ⟨sy, hsy_mem⟩‖
          = dist (f ⟨sx, hsx_mem⟩) (f ⟨sy, hsy_mem⟩) := (dist_eq_norm _ _).symm
        _ ≤ (c : ℝ) * dist sx sy := hf.dist_le_mul ⟨sx, hsx_mem⟩ ⟨sy, hsy_mem⟩
        _ ≤ (c : ℝ) * dist x y := by gcongr
        _ ≤ 256 * (u / lu) * (c : ℝ) * dist x y := by nlinarith [h1_le_uq, h0]
    · exact hzero_le x y hx0.symm hy_pos
  · rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := y) (s := (Sfin : Set P))) with hy0 | hy_pos
    · rw [norm_sub_rev, dist_comm]; exact hzero_le y x hy0.symm hx_pos
    · by_cases hlarge : min (Metric.infDist x (Sfin : Set P)) (Metric.infDist y (Sfin : Set P)) ≤
          4 * dist x y
      · have h_of_le : ∀ a b : P, 0 < Metric.infDist a (Sfin : Set P) →
            0 < Metric.infDist b (Sfin : Set P) →
            Metric.infDist a (Sfin : Set P) ≤ Metric.infDist b (Sfin : Set P) →
            Metric.infDist a (Sfin : Set P) ≤ 4 * dist a b →
            ‖leeNaorPseudoExt Sfin k f a - leeNaorPseudoExt Sfin k f b‖ ≤
              256 * (u / lu) * (c : ℝ) * dist a b := fun a b ha_pos hb_pos _ ha4 ↦ by
          obtain ⟨s₀, hs₀_mem, hs₀_dist⟩ := hcomp.exists_infDist_eq_dist hSne a
          have ha_s : dist a s₀ ≤ 4 * dist a b := by linarith
          have hb_s : dist b s₀ ≤ 5 * dist a b := by linarith [dist_triangle b a s₀, dist_comm b a]
          have hDb : Metric.infDist b (Sfin : Set P) ≤ 5 * dist a b :=
            (Metric.infDist_le_dist_of_mem hs₀_mem).trans hb_s
          have hga := norm_leeNaorPseudoExt_sub_le hSne hScard hf ha_pos ⟨s₀, hs₀_mem⟩ ha_s
          have hgb := norm_leeNaorPseudoExt_sub_le hSne hScard hf hb_pos ⟨s₀, hs₀_mem⟩ hb_s
          have htri : ‖leeNaorPseudoExt Sfin k f a - leeNaorPseudoExt Sfin k f b‖ ≤
              ‖leeNaorPseudoExt Sfin k f a - f ⟨s₀, hs₀_mem⟩‖ +
                ‖leeNaorPseudoExt Sfin k f b - f ⟨s₀, hs₀_mem⟩‖ := by
            simpa only [sub_sub_sub_cancel_right] using
              norm_sub_le (leeNaorPseudoExt Sfin k f a - f ⟨s₀, hs₀_mem⟩)
                (leeNaorPseudoExt Sfin k f b - f ⟨s₀, hs₀_mem⟩)
          have hbd : 288 * (5 : ℝ) ^ (m - 1) + 9 ≤ 256 * (u / lu) := by linarith [h5_pred_le, h27]
          have h0 : 0 ≤ (c : ℝ) * dist a b := mul_nonneg (NNReal.coe_nonneg c) dist_nonneg
          calc ‖leeNaorPseudoExt Sfin k f a - leeNaorPseudoExt Sfin k f b‖
              ≤ (c : ℝ) * (32 * (5 : ℝ) ^ (m - 1) * Metric.infDist a (Sfin : Set P) +
                    4 * dist a b) +
                  (c : ℝ) * (32 * (5 : ℝ) ^ (m - 1) * Metric.infDist b (Sfin : Set P) +
                    5 * dist a b) :=
                htri.trans (add_le_add hga hgb)
            _ ≤ (c : ℝ) * (32 * (5 : ℝ) ^ (m - 1) * (4 * dist a b) + 4 * dist a b) +
                  (c : ℝ) * (32 * (5 : ℝ) ^ (m - 1) * (5 * dist a b) + 5 * dist a b) := by gcongr
            _ = (288 * (5 : ℝ) ^ (m - 1) + 9) * (c : ℝ) * dist a b := by ring
            _ ≤ 256 * (u / lu) * (c : ℝ) * dist a b := by nlinarith [hbd, h0]
        rcases le_total (Metric.infDist x (Sfin : Set P))
            (Metric.infDist y (Sfin : Set P)) with hle | hle
        · exact h_of_le x y hx_pos hy_pos hle (by rwa [min_eq_left hle] at hlarge)
        · rw [norm_sub_rev, dist_comm]
          exact h_of_le y x hy_pos hx_pos hle (by rwa [min_eq_right hle, dist_comm] at hlarge)
      · have hsmall := lt_of_not_ge hlarge
        have h4x : 4 * dist x y < Metric.infDist x (Sfin : Set P) := (lt_min_iff.mp hsmall).1
        have h4y : 4 * dist x y < Metric.infDist y (Sfin : Set P) := (lt_min_iff.mp hsmall).2
        set I : Finset ℤ := {dyadicLevel (Metric.infDist x (Sfin : Set P)),
          dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1,
          dyadicLevel (Metric.infDist y (Sfin : Set P)),
          dyadicLevel (Metric.infDist y (Sfin : Set P)) + 1}
        have hIx : ({dyadicLevel (Metric.infDist x (Sfin : Set P)),
            dyadicLevel (Metric.infDist x (Sfin : Set P)) + 1} : Finset ℤ) ⊆ I := fun n hn ↦ by
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hn ⊢; tauto
        have hIy : ({dyadicLevel (Metric.infDist y (Sfin : Set P)),
            dyadicLevel (Metric.infDist y (Sfin : Set P)) + 1} : Finset ℤ) ⊆ I := fun n hn ↦ by
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hn ⊢; tauto
        have htx_sum : ∑ n ∈ I, tentWeight Sfin n x = 1 := sum_tentWeight_eq_one Sfin hx_pos hIx
        have hty_sum : ∑ n ∈ I, tentWeight Sfin n y = 1 := sum_tentWeight_eq_one Sfin hy_pos hIy
        obtain ⟨s₀, hs₀_mem, hs₀_dist⟩ := hcomp.exists_infDist_eq_dist hSne x
        rw [leeNaorPseudoExt_eq_sum Sfin k f hx_pos hIx,
          leeNaorPseudoExt_eq_sum Sfin k f hy_pos hIy,
          sum_sub_sum_smul (f ⟨s₀, hs₀_mem⟩) htx_sum hty_sum]
        have hsum1 :
            ‖∑ n ∈ I, tentWeight Sfin n x • (scaleExt Sfin k f n x - scaleExt Sfin k f n y)‖ ≤
            144 * (u / lu) * (c : ℝ) * dist x y := by
          refine (norm_sum_smul_le (B := 144 * (u / lu) * (c : ℝ) * dist x y) (by positivity)
            (fun n _ ↦ tentWeight_nonneg Sfin n x) fun n _ hw ↦ ?_).trans_eq
            (by rw [htx_sum, one_mul])
          have hw_pos : 0 < tentWeight Sfin n x :=
            lt_of_le_of_ne (tentWeight_nonneg Sfin n x) (Ne.symm hw)
          have hDx := infDist_lt_two_mul_zpow_of_tentWeight_pos hw_pos
          have h2n := zpow_le_two_mul_infDist_of_tentWeight_pos hw_pos
          exact norm_scaleExt_sub_scaleExt_le hk hSne hScard hf (y := y)
            (by linarith [dist_nonneg (x := x) (y := y)]) hDx
        have hsum2 : ‖∑ n ∈ I, (tentWeight Sfin n x - tentWeight Sfin n y) •
              (scaleExt Sfin k f n y - f ⟨s₀, hs₀_mem⟩)‖ ≤
            112 * (u / lu) * (c : ℝ) * dist x y := by
          have h0_prod : 0 ≤ (c : ℝ) * dist x y := mul_nonneg (NNReal.coe_nonneg c) dist_nonneg
          have hpt : ∀ n ∈ I, |tentWeight Sfin n x - tentWeight Sfin n y| *
                ‖scaleExt Sfin k f n y - f ⟨s₀, hs₀_mem⟩‖ ≤
              2 * (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) + 3) * dist x y := fun n _ ↦ by
            have h2_pos : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
            rcases eq_or_lt_of_le (tentWeight_nonneg Sfin n x) with hwx0 | hwx_pos
            · rcases eq_or_lt_of_le (tentWeight_nonneg Sfin n y) with hwy0 | hwy_pos
              · simp only [← hwx0, ← hwy0, sub_self, abs_zero, zero_mul]; positivity
              · have hDy := infDist_lt_two_mul_zpow_of_tentWeight_pos hwy_pos
                have h2n := zpow_le_two_mul_infDist_of_tentWeight_pos hwy_pos
                have hWy : 0 < scaleAlphaSum Sfin k n y :=
                  lt_of_lt_of_le zero_lt_one (one_le_scaleAlphaSum_of_infDist_lt hSne hScard hDy)
                have hDx_le : Metric.infDist x (Sfin : Set P) ≤
                    Metric.infDist y (Sfin : Set P) + dist x y :=
                  Metric.infDist_le_infDist_add_dist
                have hys : dist y s₀ ≤ 3 * (2 : ℝ) ^ n := by
                  linarith [dist_triangle y x s₀, dist_comm y x, hs₀_dist]
                calc _ ≤ (2 * dist x y / (2 : ℝ) ^ n) *
                        ((c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n + 3 * (2 : ℝ) ^ n)) :=
                      mul_le_mul (tentWeight_abs_sub_le Sfin n x y)
                        (norm_scaleExt_sub_le hf hWy ⟨s₀, hs₀_mem⟩ hys)
                        (norm_nonneg _) (by positivity)
                  _ = 2 * (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) + 3) * dist x y := by
                      field_simp [h2_pos.ne']
            · have hDx := infDist_lt_two_mul_zpow_of_tentWeight_pos hwx_pos
              have h2n := zpow_le_two_mul_infDist_of_tentWeight_pos hwx_pos
              have hWy : 0 < scaleAlphaSum Sfin k n y := lt_of_lt_of_le (by norm_num)
                (one_half_le_scaleAlphaSum_of_dist_le hSne hScard hDx (by linarith))
              have hys : dist y s₀ ≤ 3 * (2 : ℝ) ^ n := by
                linarith [dist_triangle y x s₀, dist_comm y x, hs₀_dist]
              calc _ ≤ (2 * dist x y / (2 : ℝ) ^ n) *
                      ((c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) * (2 : ℝ) ^ n + 3 * (2 : ℝ) ^ n)) :=
                    mul_le_mul (tentWeight_abs_sub_le Sfin n x y)
                      (norm_scaleExt_sub_le hf hWy ⟨s₀, hs₀_mem⟩ hys)
                      (norm_nonneg _) (by positivity)
                _ = 2 * (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) + 3) * dist x y := by
                    field_simp [h2_pos.ne']
          have hI_card : (I.card : ℝ) ≤ 4 := by
            exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (by simp)))))
          have h112 : 8 * (16 * (5 : ℝ) ^ (m - 1) + 3) ≤ 112 * (u / lu) := by
            linarith [h5_pred_le, h27]
          calc ‖∑ n ∈ I, (tentWeight Sfin n x - tentWeight Sfin n y) •
                  (scaleExt Sfin k f n y - f ⟨s₀, hs₀_mem⟩)‖
              ≤ ∑ n ∈ I, |tentWeight Sfin n x - tentWeight Sfin n y| *
                  ‖scaleExt Sfin k f n y - f ⟨s₀, hs₀_mem⟩‖ :=
                (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs])
            _ ≤ ∑ _ ∈ I, 2 * (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) + 3) * dist x y :=
                Finset.sum_le_sum hpt
            _ = (I.card : ℝ) * (2 * (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) + 3) * dist x y) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 4 * (2 * (c : ℝ) * (16 * (5 : ℝ) ^ (m - 1) + 3) * dist x y) := by gcongr
            _ = 8 * (16 * (5 : ℝ) ^ (m - 1) + 3) * (c : ℝ) * dist x y := by ring
            _ ≤ 112 * (u / lu) * (c : ℝ) * dist x y := by nlinarith [h112, h0_prod]
        exact (norm_add_le _ _).trans (by linarith [hsum1, hsum2])

end LeeNaorPseudoMetric

/-- **Lee–Naor finite-cardinality Lipschitz extension theorem.** For any `k ≥ 3`, any
`≤ k`-element finite subset `S` of an arbitrary extended pseudometric space `M`, and any
`c`-Lipschitz map `f : S → V` into a real normed vector space `V`, there exists a global extension
`g : M → V` with Lipschitz constant at most `256 * (Real.log k / Real.log (Real.log k)) * c`. -/
theorem exists_lee_naor_lipschitz_extension {M V : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} (hk : 3 ≤ k)
    (S : Set M) (hSfin : S.Finite) (hScard : S.ncard ≤ k) {c : ℝ≥0} (f : S → V)
    (hf : LipschitzWith c f) :
    ∃ g : M → V, (∀ x : S, g x.val = f x) ∧
      LipschitzWith (Real.toNNReal (256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) * c)
        g := by
  classical
  rcases eq_or_ne c 0 with rfl | hc_ne
  · rw [mul_zero]
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨s₀, hs₀⟩
    · exact ⟨fun _ ↦ 0, fun x ↦ x.property.elim, LipschitzWith.const 0⟩
    · refine ⟨fun _ ↦ f ⟨s₀, hs₀⟩, fun x ↦ ?_, LipschitzWith.const _⟩
      have h0 : edist (f ⟨s₀, hs₀⟩) (f x) ≤ 0 := by simpa using hf ⟨s₀, hs₀⟩ x
      exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp h0)
  · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc_ne
    let L : ℝ≥0 := Real.toNNReal (256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
    have hL_pos_real : 0 < 256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
      linarith [two_point_seven_lt_log_div_log_log hk]
    have hL_pos : 0 < L := Real.toNNReal_pos.mpr hL_pos_real
    have hL_coe : (L : ℝ) = 256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) :=
      Real.coe_toNNReal _ hL_pos_real.le
    let rel : M → M → Prop := fun x y ↦ edist x y ≠ ⊤
    have hrel : Equivalence rel :=
      ⟨fun _ ↦ by simp [rel], fun h ↦ by simpa [rel, edist_comm] using h, fun h1 h2 ↦
        ((edist_triangle _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1.lt_top, h2.lt_top⟩)).ne⟩
    let sM : Setoid M := ⟨rel, hrel⟩
    let Comp (q : Quotient sM) : Type _ := {y : M // Quotient.mk sM y = q}
    have hcomp_ext : ∀ q : Quotient sM, ∃ gq : M → V,
        (∀ y : M, Quotient.mk sM y = q → ∀ hy : y ∈ S, gq y = f ⟨y, hy⟩) ∧
        (∀ a b : M, Quotient.mk sM a = q → Quotient.mk sM b = q →
          dist (gq a) (gq b) ≤ (L : ℝ) * (c : ℝ) * (edist a b).toReal) := fun q ↦ by
      let pmq : PseudoMetricSpace (Comp q) :=
        PseudoEMetricSpace.toPseudoMetricSpace fun y z ↦ Quotient.exact
            (y.property.trans z.property.symm)
      have hdist_comp : ∀ u v : Comp q, dist u v = (edist u.val v.val).toReal := fun _ _ ↦ rfl
      let Sq : Set (Comp q) := {y : Comp q | y.val ∈ S}
      have hSq_fin : Sq.Finite := hSfin.preimage Subtype.val_injective.injOn
      let Sfin : Finset (Comp q) := hSq_fin.toFinset
      by_cases hne : Sfin.Nonempty
      · have hScard_q : Sfin.card ≤ k := by
          have himg : (Subtype.val '' Sq) ⊆ S := by rintro y ⟨a, ha, rfl⟩; exact ha
          exact ((Set.ncard_eq_toFinset_card Sq hSq_fin).symm ▸
            (Set.ncard_image_of_injective Sq Subtype.val_injective).symm ▸
            Set.ncard_le_ncard himg hSfin).trans hScard
        let fq : Sfin → V := fun s ↦ f ⟨s.val.val, hSq_fin.mem_toFinset.mp s.property⟩
        have hfq_lip : LipschitzWith c fq := LipschitzWith.of_dist_le_mul fun a b ↦ by
          have hfin : edist a.val.val b.val.val ≠ ⊤ :=
              Quotient.exact (a.val.property.trans b.val.property.symm)
          have hle := hf ⟨a.val.val, hSq_fin.mem_toFinset.mp a.property⟩
            ⟨b.val.val, hSq_fin.mem_toFinset.mp b.property⟩
          rw [edist_dist, Subtype.edist_eq] at hle
          have hnn : 0 ≤ (c : ℝ) * (edist a.val.val b.val.val).toReal :=
            mul_nonneg (NNReal.coe_nonneg c) ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_le_ofReal_iff hnn] at hle
          rw [Subtype.dist_eq, hdist_comp]
          exact hle
        obtain ⟨gq, hgq_ext, hgq_lip⟩ :=
          exists_lee_naor_pseudoMetric_ext hk Sfin hne hScard_q hfq_lip
        refine ⟨fun y ↦ if hy : Quotient.mk sM y = q then gq ⟨y, hy⟩ else 0, ?_, ?_⟩
        · intro y hy hyS
          dsimp only; rw [dite_eq_left hy]
          exact hgq_ext ⟨⟨y, hy⟩, hSq_fin.mem_toFinset.mpr hyS⟩
        · intro a b ha hb
          dsimp only; rw [dite_eq_left ha, dite_eq_left hb]
          have hlip := hgq_lip ⟨a, ha⟩ ⟨b, hb⟩
          rw [hdist_comp] at hlip
          simpa [hL_coe, dist_eq_norm] using hlip
      · refine ⟨fun _ ↦ 0, fun y hy hyS ↦ ?_, fun a b _ _ ↦ ?_⟩
        · exfalso; exact hne ⟨⟨y, hy⟩, hSq_fin.mem_toFinset.mpr hyS⟩
        · simp only [dist_self]
          exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg L) (NNReal.coe_nonneg c))
            ENNReal.toReal_nonneg
    choose g_fn hg_ext hg_lip using hcomp_ext
    refine ⟨fun x ↦ g_fn (Quotient.mk sM x) x, fun x ↦ hg_ext _ x.val rfl x.property, fun x y ↦ ?_⟩
    rcases eq_or_ne (edist x y) ⊤ with htop | hxy
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (mul_pos hL_pos hc_pos).ne')]
      exact le_top
    · have hq : Quotient.mk sM x = Quotient.mk sM y := Quotient.sound hxy
      have hdist := hg_lip (Quotient.mk sM x) x y rfl hq.symm
      have hgy : g_fn (Quotient.mk sM y) y = g_fn (Quotient.mk sM x) y := by rw [hq]
      dsimp only
      rw [hgy, edist_dist]
      calc ENNReal.ofReal (dist (g_fn (Quotient.mk sM x) x) (g_fn (Quotient.mk sM x) y))
          ≤ ENNReal.ofReal ((L : ℝ) * (c : ℝ) * (edist x y).toReal) :=
            ENNReal.ofReal_le_ofReal hdist
        _ = (↑(L * c) : ℝ≥0∞) * edist x y := by
            rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg L) (NNReal.coe_nonneg c)),
              ENNReal.ofReal_toReal hxy, ENNReal.ofReal_mul (NNReal.coe_nonneg L),
              ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

/-- **Lee–Naor upper bound**: for `k ≥ 3`, every extended pseudometric space `M`, and every
real normed vector space `V`, `cardLipschitzExtConst k M V ≤ ENNReal.ofReal (256 * (Real.log k /
Real.log (Real.log k)))`. -/
theorem cardLipschitzExtConst_le_log_div_log_log (k : ℕ) (hk : 3 ≤ k) (M V : Type*)
    [PseudoEMetricSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V] :
    cardLipschitzExtConst k M V ≤
      ENNReal.ofReal (256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by
  have hpos : 0 < 256 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
    linarith [two_point_seven_lt_log_div_log_log hk]
  simpa only [ENNReal.ofReal] using cardLipschitzExtConst_le_of_forall_lipschitzWith
    (Real.toNNReal_pos.mpr hpos)
    fun S hSfin hScard c f hf ↦ exists_lee_naor_lipschitz_extension hk S hSfin hScard f hf

end Metric
