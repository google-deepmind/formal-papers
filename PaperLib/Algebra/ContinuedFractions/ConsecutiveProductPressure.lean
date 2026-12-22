module

public import PaperLib.Algebra.ContinuedFractions.Pressure
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Pressure Theory for Consecutive Products of Partial Quotients

Develops the iterative exponent `hwxFactor`, optimal growth-rate partition (`hwxBeta`, `hwxDelta`),
geometric potential `hwxPotential`, level partition sum `hwxLevelSum`, and topological pressure
critical exponent `hwxCritDim` governing sets of continued fractions with large consecutive products
of partial quotients (Wang–Wu 2008; Li–Wang–Wu–Xu 2014; Huang–Wu–Xu 2020):

- **Exponents & partition**: `hwxFactor`, `inv_hwxFactor`, monotonicity and continuity on `[0, 1]`,
  `hwxBeta`, `hwxBeta_balance`, `hwxDelta`, and `sum_hwxDelta`.
- **Potential & variation**: `hwxPotential`, derivative agreement
  `hwxPotential_eq_neg_log_abs_deriv_gaussMap`, and cylinder variation bounds
  `gaussCylinderVar_hwxPotential_one_lt_top` and `tendsto_gaussCylinderVar_hwxPotential`.
- **Critical dimension & approximations**: `hwxCritDim`, `hwxLevelSum`, `hwxLevelDim`, partition-sum
  comparisons, zero-pressure characterization `gaussSubsystemPressure_hwxCritDim_eq_zero`,
  monotonicity, continuity, boundary limits, and finite-alphabet / finite-level approximations
  `tendsto_hwxCritDim_Icc` and `tendsto_hwxLevelDim_Icc`.

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *Metrical properties of the product of partial
  quotients with geometric mean in continued fractions*, arXiv:2309.00353 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

/-! ### Iterative Exponent `hwxFactor` and Optimal Partition (`hwxBeta`, `hwxDelta`) -/

section HwxExponents

/-- Iterative exponent `f_m(s)` governing the pressure potential for `m`-fold consecutive
products of partial quotients: `f_0(s) = 0`, `f_1(s) = s`, and
`f_{k+1}(s) = s * f_k(s) / (1 - s + f_k(s))` for `k ≥ 1`. -/
noncomputable def hwxFactor : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => s
  | k + 2, s => s * hwxFactor (k + 1) s / (1 - s + hwxFactor (k + 1) s)

theorem hwxFactor_def :
    hwxFactor = fun k s ↦ match k with
      | 0 => 0
      | 1 => s
      | j + 2 => s * hwxFactor (j + 1) s / (1 - s + hwxFactor (j + 1) s) := by
  funext k s; cases k with | zero => rfl | succ j => cases j <;> rfl

@[simp, grind =] theorem hwxFactor_zero (s : ℝ) : hwxFactor 0 s = 0 := by rfl

@[simp, grind =] theorem hwxFactor_one (s : ℝ) : hwxFactor 1 s = s := by rfl

/-- Recursive step law for `hwxFactor` when `1 ≤ k`. -/
theorem hwxFactor_succ {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    hwxFactor (k + 1) s = s * hwxFactor k s / (1 - s + hwxFactor k s) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

@[simp, grind =] theorem hwxFactor_zero_right (m : ℕ) : hwxFactor m 0 = 0 := by
  cases m with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ j => rw [hwxFactor_succ (by omega)]; simp

private lemma hwxGeomSum_pos {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) :
    0 < ∑ j ∈ Finset.range m, ((1 - s) / s) ^ j := by
  rcases le_or_gt s 1 with hs1 | hs1
  · exact (by norm_num : (0 : ℝ) < ((1 - s) / s) ^ 0).trans_le <|
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (div_nonneg (sub_nonneg.mpr hs1) hs0.le) j)
        (Finset.mem_range.mpr (by omega))
  · set r : ℝ := (1 - s) / s
    have hr_abs : |r| < 1 :=
      abs_lt.mpr ⟨(lt_div_iff₀ hs0).mpr (by linarith), (div_lt_iff₀ hs0).mpr (by linarith)⟩
    have hpow_lt : r ^ m < 1 := (le_abs_self _).trans_lt
      (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr_abs (by omega))
    rw [geom_sum_eq (fun h ↦ by have := (div_eq_iff hs0.ne').mp h; linarith),
      ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_pos (sub_pos.mpr hpow_lt) (sub_pos.mpr ((div_lt_one hs0).mpr (by linarith)))

private lemma hwxFactor_pos_and_inv {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) :
    0 < hwxFactor m s ∧
      (hwxFactor m s)⁻¹ = s⁻¹ * ∑ j ∈ Finset.range m, ((1 - s) / s) ^ j := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨by simpa using hs0, by simp⟩
  | succ k hk ih =>
    obtain ⟨hf_pos, hf_inv⟩ := ih
    have hsum_pos := hwxGeomSum_pos (by omega : 1 ≤ k + 1) hs0
    have hden_eq : 1 - s + hwxFactor k s =
        hwxFactor k s * ∑ j ∈ Finset.range (k + 1), ((1 - s) / s) ^ j := by
      have h1 : ∑ j ∈ Finset.range (k + 1), ((1 - s) / s) ^ j =
          1 + ((1 - s) / s) * ∑ j ∈ Finset.range k, ((1 - s) / s) ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [pow_succ']; ring
      have h2 : ∑ j ∈ Finset.range k, ((1 - s) / s) ^ j = s * (hwxFactor k s)⁻¹ := by
        rw [hf_inv, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
      rw [h1, mul_add, mul_one, h2]; field_simp [hs0.ne', hf_pos.ne']; ring
    rw [hwxFactor_succ hk]
    refine ⟨div_pos (mul_pos hs0 hf_pos) (by rw [hden_eq]; positivity), ?_⟩
    rw [inv_div, hden_eq]; field_simp [hs0.ne', hf_pos.ne']

/-- Positivity of `hwxFactor m s` for `1 ≤ m` and `0 < s`. -/
theorem hwxFactor_pos {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) : 0 < hwxFactor m s :=
  (hwxFactor_pos_and_inv hm hs0).1

/-- Closed-form reciprocal of `hwxFactor m s` for `1 ≤ m` and `0 < s`:
`(hwxFactor m s)⁻¹ = s⁻¹ * ∑ j ∈ Finset.range m, ((1 - s) / s) ^ j`. -/
theorem inv_hwxFactor {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) :
    (hwxFactor m s)⁻¹ = s⁻¹ * ∑ j ∈ Finset.range m, ((1 - s) / s) ^ j :=
  (hwxFactor_pos_and_inv hm hs0).2

/-- Upper bound `hwxFactor m s ≤ s` for `1 ≤ m` and `0 < s ≤ 1`. -/
theorem hwxFactor_le_self {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    hwxFactor m s ≤ s := by
  rw [← inv_le_inv₀ hs0 (hwxFactor_pos hm hs0), inv_hwxFactor hm hs0]
  have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range m, ((1 - s) / s) ^ j :=
    (by norm_num : (1 : ℝ) = ((1 - s) / s) ^ 0).trans_le <|
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (div_nonneg (sub_nonneg.mpr hs1) hs0.le) j)
        (Finset.mem_range.mpr (by omega))
  nlinarith [inv_pos.mpr hs0]

/-- Lower bound `s ≤ hwxFactor m s` for `1 ≤ m` and `1 ≤ s`. -/
theorem le_hwxFactor_of_one_le {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs1 : 1 ≤ s) :
    s ≤ hwxFactor m s := by
  have hs0 : 0 < s := by linarith
  rw [← inv_le_inv₀ (hwxFactor_pos hm hs0) hs0, inv_hwxFactor hm hs0]
  have hsum_le : ∑ j ∈ Finset.range m, ((1 - s) / s) ^ j ≤ 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rcases eq_or_lt_of_le hs1 with rfl | hgt
    · simp [Finset.sum_range_succ']
    · set r : ℝ := (1 - s) / s
      have hr_neg : r < 0 := div_neg_of_neg_of_pos (by linarith) hs0
      have hr_gt : -1 < r := (lt_div_iff₀ hs0).mpr (by linarith)
      have h1 : (-r) ^ (k + 1) ≤ -r := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by linarith) (by linarith))
      have h2 : -r ^ (k + 1) ≤ (-r) ^ (k + 1) :=
        (neg_le_abs _).trans_eq (by rw [abs_pow, abs_of_neg hr_neg])
      rw [geom_sum_eq (by linarith : r ≠ 1), ← neg_div_neg_eq, neg_sub, neg_sub,
        div_le_one (by linarith)]
      linarith
  nlinarith [inv_pos.mpr hs0]

/-- Normalization `hwxFactor m 1 = 1` for `1 ≤ m`. -/
@[simp, grind =] theorem hwxFactor_at_one {m : ℕ} (hm : 1 ≤ m) : hwxFactor m 1 = 1 :=
  le_antisymm (hwxFactor_le_self hm zero_lt_one le_rfl) (le_hwxFactor_of_one_le hm le_rfl)

/-- Value at `s = 1 / 2`: `hwxFactor m (1 / 2) = 1 / (2 * m)` for `1 ≤ m`. -/
theorem hwxFactor_at_half {m : ℕ} (hm : 1 ≤ m) : hwxFactor m (1 / 2) = 1 / (2 * (m : ℝ)) := by
  have hinv := inv_hwxFactor hm (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num] at hinv
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hinv
  rw [← inv_inj, hinv, one_div, inv_inv]; norm_num

/-- Lower bound `2 * s - 1 < hwxFactor m s` for `1 ≤ m` and `1 / 2 < s < 1`. -/
theorem two_mul_sub_one_lt_hwxFactor {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 1 / 2 < s) (hs1 : s < 1) : 2 * s - 1 < hwxFactor m s := by
  have hs_pos : 0 < s := by linarith
  have h2s : 0 < 2 * s - 1 := by linarith
  rw [← inv_lt_inv₀ (hwxFactor_pos hm hs_pos) h2s, inv_hwxFactor hm hs_pos]
  set r : ℝ := (1 - s) / s
  have hr_lt1 : r < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have hsum : ∑ j ∈ Finset.range m, r ^ j < 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_lt_div_of_pos_right
      (by linarith [pow_pos (div_pos (sub_pos.mpr hs1) hs_pos) m]) (sub_pos.mpr hr_lt1)
  refine (mul_lt_mul_of_pos_left hsum (inv_pos.mpr hs_pos)).trans_eq ?_
  dsimp only [r]; field_simp [hs_pos.ne', h2s.ne']; ring

/-- Strict monotonicity of `hwxFactor m` on `(0, 1]` for `1 ≤ m`. -/
theorem strictMonoOn_hwxFactor {m : ℕ} (hm : 1 ≤ m) : StrictMonoOn (hwxFactor m) (Ioc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [← inv_lt_inv₀ (hwxFactor_pos hm hs₂.1) (hwxFactor_pos hm hs₁.1),
    inv_hwxFactor hm hs₂.1, inv_hwxFactor hm hs₁.1]
  have hsum_le : ∑ j ∈ Finset.range m, ((1 - s₂) / s₂) ^ j ≤
      ∑ j ∈ Finset.range m, ((1 - s₁) / s₁) ^ j :=
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hs₂.2) hs₂.1.le)
      ((div_le_div_iff₀ hs₂.1 hs₁.1).mpr (by nlinarith)) j
  exact (mul_lt_mul_of_pos_right (inv_strictAnti₀ hs₁.1 hlt) (hwxGeomSum_pos hm hs₂.1)).trans_le
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hs₁.1.le))

/-- Monotonicity of `hwxFactor m` on `[0, 1]` for `1 ≤ m`. -/
theorem monoOn_hwxFactor_Icc {m : ℕ} (hm : 1 ≤ m) : MonotoneOn (hwxFactor m) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
  · rcases eq_or_lt_of_le hs₂.1 with rfl | hs₂_pos
    · exact le_rfl
    · rw [hwxFactor_zero_right]; exact (hwxFactor_pos hm hs₂_pos).le
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_hwxFactor hm ⟨hs₁_pos, hs₁.2⟩ ⟨hs₁_pos.trans hlt, hs₂.2⟩ hlt).le

/-- Continuity of `hwxFactor m` on `(0, 1]` for `1 ≤ m`. -/
theorem continuousOn_hwxFactor {m : ℕ} (hm : 1 ≤ m) : ContinuousOn (hwxFactor m) (Ioc 0 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact continuousOn_id.congr fun s _ ↦ hwxFactor_one s
  | succ k hk ih =>
    refine ContinuousOn.congr (ContinuousOn.div (continuousOn_id.mul ih)
      ((continuousOn_const.sub continuousOn_id).add ih) fun s hs ↦ ?_)
      fun s _ ↦ hwxFactor_succ hk s
    change 1 - s + hwxFactor k s ≠ 0; linarith [hwxFactor_pos hk hs.1, hs.2]

/-- Continuity of `hwxFactor m` on `[0, 1]` for `1 ≤ m`. -/
theorem continuousOn_hwxFactor_Icc {m : ℕ} (hm : 1 ≤ m) : ContinuousOn (hwxFactor m) (Icc 0 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [ContinuousWithinAt, hwxFactor_zero_right, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; refine ⟨ε, hε, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [hwxFactor_zero_right] using hε
    · rw [abs_of_pos (hwxFactor_pos hm ht_pos)]
      exact (hwxFactor_le_self hm ht_pos ht.2).trans_lt (by rwa [abs_of_pos ht_pos] at hdist)
  · exact (continuousOn_hwxFactor hm s ⟨hs_pos, hs.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi 0, Ioi_mem_nhds hs_pos, fun t ⟨ht0, ht1⟩ ↦ ⟨ht0, ht1.2⟩⟩)

/-- Optimal cumulative growth-rate exponents `β_k(m, s)` (`0 ≤ k ≤ m`):
`hwxBeta m s k = hwxFactor m s * (s⁻¹ * ∑ j ∈ Finset.range k, ((1 - s) / s) ^ j)`. -/
noncomputable def hwxBeta (m : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  hwxFactor m s * (s⁻¹ * ∑ j ∈ Finset.range k, ((1 - s) / s) ^ j)

theorem hwxBeta_def (m : ℕ) (s : ℝ) (k : ℕ) :
    hwxBeta m s k = hwxFactor m s * (s⁻¹ * ∑ j ∈ Finset.range k, ((1 - s) / s) ^ j) := by rfl

@[simp, grind =] theorem hwxBeta_zero (m : ℕ) (s : ℝ) : hwxBeta m s 0 = 0 := by simp [hwxBeta_def]

/-- Terminal normalization `hwxBeta m s m = 1` for `1 ≤ m` and `0 < s`. -/
theorem hwxBeta_self {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) : hwxBeta m s m = 1 := by
  rw [hwxBeta_def, ← inv_hwxFactor hm hs0, mul_inv_cancel₀ (hwxFactor_pos hm hs0).ne']

/-- Fundamental balance identity for `hwxBeta`:
`s * hwxBeta m s k - (1 - s) * hwxBeta m s (k - 1) = hwxFactor m s` for `s ≠ 0` and `1 ≤ k`. -/
theorem hwxBeta_balance (m : ℕ) {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    s * hwxBeta m s k - (1 - s) * hwxBeta m s (k - 1) = hwxFactor m s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, hwxBeta_def]
  have h1 : ∑ i ∈ Finset.range (j + 1), ((1 - s) / s) ^ i =
      1 + ((1 - s) / s) * ∑ i ∈ Finset.range j, ((1 - s) / s) ^ i := by
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [pow_succ']; ring
  rw [h1]; field_simp [hs]; ring

/-- Nonnegativity of `hwxBeta m s k` for `1 ≤ m` and `0 < s ≤ 1`. -/
theorem hwxBeta_nonneg {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (k : ℕ) :
    0 ≤ hwxBeta m s k :=
  mul_nonneg (hwxFactor_pos hm hs0).le (mul_nonneg (inv_nonneg.mpr hs0.le)
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg (div_nonneg (sub_nonneg.mpr hs1) hs0.le) j))

/-- Upper bound `hwxBeta m s k ≤ 1` for `1 ≤ m`, `0 < s ≤ 1`, and `k ≤ m`. -/
theorem hwxBeta_le_one {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {k : ℕ} (hkm : k ≤ m) : hwxBeta m s k ≤ 1 := by
  rw [← hwxBeta_self hm hs0, hwxBeta_def, hwxBeta_def]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) fun j _ _ ↦
      pow_nonneg (div_nonneg (sub_nonneg.mpr hs1) hs0.le) j) (inv_nonneg.mpr hs0.le))
    (hwxFactor_pos hm hs0).le

/-- Optimal growth-rate increments `δ_k(m, s) = β_k(m, s) - β_{k-1}(m, s)`. -/
noncomputable def hwxDelta (m : ℕ) (s : ℝ) (k : ℕ) : ℝ := hwxBeta m s k - hwxBeta m s (k - 1)

theorem hwxDelta_def (m : ℕ) (s : ℝ) (k : ℕ) :
    hwxDelta m s k = hwxBeta m s k - hwxBeta m s (k - 1) := by rfl

/-- Closed form of `hwxDelta m s k` for `1 ≤ k`:
`hwxDelta m s k = hwxFactor m s * s⁻¹ * ((1 - s) / s) ^ (k - 1)`. -/
theorem hwxDelta_eq (m : ℕ) (s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    hwxDelta m s k = hwxFactor m s * s⁻¹ * ((1 - s) / s) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, hwxDelta_def, hwxBeta_def, Finset.sum_range_succ]; ring

/-- Positivity of `hwxDelta m s k` for `1 ≤ m`, `0 < s < 1`, and `1 ≤ k`. -/
theorem hwxDelta_pos {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ} (hk : 1 ≤ k) : 0 < hwxDelta m s k := by
  rw [hwxDelta_eq m s hk]
  have := hwxFactor_pos hm hs0; have : 0 < (1 - s) / s := div_pos (sub_pos.mpr hs1) hs0; positivity

/-- Partial sum identity `∑ i ∈ Finset.Icc 1 k, hwxDelta m s i = hwxBeta m s k`. -/
theorem sum_hwxDelta_Icc (m : ℕ) (s : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, hwxDelta m s i = hwxBeta m s k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hwxDelta_def, Nat.add_sub_cancel]; ring

/-- Sum of optimal increments `∑ k ∈ Finset.Icc 1 m, hwxDelta m s k = 1` for `1 ≤ m`, `0 < s`. -/
theorem sum_hwxDelta {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s) :
    ∑ k ∈ Finset.Icc 1 m, hwxDelta m s k = 1 := by
  rw [sum_hwxDelta_Icc, hwxBeta_self hm hs0]

end HwxExponents

/-! ### Geometric Potential `hwxPotential` and Cylinder Variations -/

section PotentialAndVariation

/-- Geometric continued-fraction potential `φ_{m, B, s}(x) = 2 * s * log x - f_m(s) * log B`. -/
noncomputable def hwxPotential (m : ℕ) (B s x : ℝ) : ℝ :=
  2 * s * Real.log x - hwxFactor m s * Real.log B

theorem hwxPotential_def (m : ℕ) (B s x : ℝ) :
    hwxPotential m B s x = 2 * s * Real.log x - hwxFactor m s * Real.log B := by rfl

/-- Specialization at `m = 1`: `hwxPotential 1 B s x = 2 * s * Real.log x - s * Real.log B`. -/
theorem hwxPotential_one (B s x : ℝ) :
    hwxPotential 1 B s x = 2 * s * Real.log x - s * Real.log B := by
  rw [hwxPotential_def, hwxFactor_one]

/-- Agreement with the derivative form `-s * log |T'(x)| - f_m(s) * log B` at every irrational
`x ∈ (0, 1)`. -/
theorem hwxPotential_eq_neg_log_abs_deriv_gaussMap (m : ℕ) (B s : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ)) :
    hwxPotential m B s x = -s * Real.log |deriv gaussMap x| - hwxFactor m s * Real.log B := by
  rw [hwxPotential_def, abs_deriv_gaussMap_of_irrational ⟨hx.1.1.le, hx.1.2⟩ hx.2,
    Real.log_inv, Real.log_pow]; ring

private lemma hwxPotential_eq_gaussGeomPotential_of_mem {m : ℕ} {B s x : ℝ}
    (hx : x ∈ gaussFullSubshift) :
    hwxPotential m B s x = gaussGeomPotential s (-hwxFactor m s * Real.log B) x := by
  have hirr := mem_gaussFullSubshift_iff.mp hx
  rw [hwxPotential_def, gaussGeomPotential_def, abs_deriv_gaussMap_of_irrational hirr.1 hirr.2,
    Real.log_inv, Real.log_pow]; ring

private lemma gaussCylinderVar_hwxPotential_eq (m : ℕ) (B s : ℝ) (n : ℕ) :
    gaussCylinderVar (hwxPotential m B s) n =
      gaussCylinderVar (gaussGeomPotential s (-hwxFactor m s * Real.log B)) n := by
  simp only [gaussCylinderVar_def]
  exact iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦
    iSup_congr fun _ ↦ by
      rw [hwxPotential_eq_gaussGeomPotential_of_mem hx,
        hwxPotential_eq_gaussGeomPotential_of_mem hy]

/-- The first cylinder variation of `hwxPotential m B s` is finite. -/
theorem gaussCylinderVar_hwxPotential_one_lt_top (m : ℕ) (B s : ℝ) :
    gaussCylinderVar (hwxPotential m B s) 1 < ⊤ :=
  gaussCylinderVar_hwxPotential_eq m B s 1 ▸
    gaussCylinderVar_gaussGeomPotential_one_lt_top s (-hwxFactor m s * Real.log B)

/-- The cylinder variations of `hwxPotential m B s` vanish as `n → ∞`. -/
theorem tendsto_gaussCylinderVar_hwxPotential (m : ℕ) (B s : ℝ) :
    Tendsto (gaussCylinderVar (hwxPotential m B s)) atTop (𝓝 0) :=
  (funext (gaussCylinderVar_hwxPotential_eq m B s)).symm ▸
    tendsto_gaussCylinderVar_gaussGeomPotential s (-hwxFactor m s * Real.log B)

end PotentialAndVariation

/-! ### Critical Dimension, Level Partition Sums, and Pressure Properties -/

section CriticalDimension

private lemma nonempty_Ici_one : (Ici (1 : ℕ)).Nonempty := ⟨1, mem_Ici.mpr le_rfl⟩

private def wordSeq {A : Set ℕ} {N : ℕ} (w : Fin N → A) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ N then (w ⟨j - 1, by omega⟩).val else 1

private lemma wordSeq_apply {A : Set ℕ} {N : ℕ} (w : Fin N → A) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ N) : wordSeq w j = (w ⟨j - 1, by omega⟩).val := by
  simp only [wordSeq, hj1, hjN, and_self, ↓reduceDIte]

private lemma one_le_wordSeq {A : Set ℕ} (hA : A ⊆ Ici 1) {N : ℕ} (w : Fin N → A) (j : ℕ) :
    1 ≤ wordSeq w j := by
  dsimp only [wordSeq]; split_ifs with h; exacts [hA (w _).property, le_rfl]

/-- Critical dimension `s(m, A, B) = inf {s ≥ 0 | P_A(T, hwxPotential m B s) ≤ 0}`. -/
noncomputable def hwxCritDim (m : ℕ) (A : Set ℕ) (B : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (hwxPotential m B s) ≤ 0}

theorem hwxCritDim_def (m : ℕ) (A : Set ℕ) (B : ℝ) :
    hwxCritDim m A B =
      sInf {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure A (hwxPotential m B s) ≤ 0} := by rfl

/-- Level-`N` denominator partition sum for `hwxPotential m B s` over alphabet `A`:
`∑'_{w : Fin N → A} q_N(w)^{-2s} * B^{-f_m(s) * N}` in `ℝ≥0∞`. -/
noncomputable def hwxLevelSum (m : ℕ) (A : Set ℕ) (B s : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∑' w : Fin N → A, ENNReal.ofReal
    ((cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ N then (w ⟨j - 1, by omega⟩).val else 1) N : ℝ) ^
        (-2 * s) *
      B ^ (-hwxFactor m s * (N : ℝ)))

theorem hwxLevelSum_def (m : ℕ) (A : Set ℕ) (B s : ℝ) (N : ℕ) :
    hwxLevelSum m A B s N =
      ∑' w : Fin N → A, ENNReal.ofReal
        ((cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ N then (w ⟨j - 1, by omega⟩).val else 1) N : ℝ) ^
            (-2 * s) *
          B ^ (-hwxFactor m s * (N : ℝ))) := by rfl

private lemma hwxLevelSum_eq_wordSeq (m : ℕ) (A : Set ℕ) (B s : ℝ) (N : ℕ) :
    hwxLevelSum m A B s N = ∑' w : Fin N → A, ENNReal.ofReal
      ((cfDenSeq (wordSeq w) N : ℝ) ^ (-2 * s) * B ^ (-hwxFactor m s * (N : ℝ))) := by rfl

/-- Level-`N` critical dimension `s_N(m, A, B) = inf {s ≥ 0 | hwxLevelSum m A B s N ≤ 1}`. -/
noncomputable def hwxLevelDim (m : ℕ) (A : Set ℕ) (B : ℝ) (N : ℕ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ hwxLevelSum m A B s N ≤ 1}

theorem hwxLevelDim_def (m : ℕ) (A : Set ℕ) (B : ℝ) (N : ℕ) :
    hwxLevelDim m A B N = sInf {s : ℝ | 0 ≤ s ∧ hwxLevelSum m A B s N ≤ 1} := by rfl

private lemma Ici_one_eq_setOf : Ici (1 : ℕ) = {k : ℕ | 1 ≤ k} := rfl

private lemma gaussSubshift_subset_full {A : Set ℕ} (hA : A ⊆ Ici 1) :
    gaussSubshift A ⊆ gaussFullSubshift := gaussFullSubshift_def.symm ▸ gaussSubshift_mono hA

private def wordTypeEquiv (A : Set ℕ) (N : ℕ) : (Fin N → A) ≃ {u : Fin N → ℕ // ∀ i, u i ∈ A} :=
  ⟨fun w ↦ ⟨fun i ↦ (w i).val, fun i ↦
      (w i).property⟩, fun u i ↦ ⟨u.val i, u.property i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma gaussPartitionSum_hwxPotential_eq {m N : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (B s : ℝ) :
    gaussPartitionSum A (hwxPotential m B s) N =
      gaussPartitionSum A (gaussGeomPotential s (-hwxFactor m s * Real.log B)) N := by
  simp only [gaussPartitionSum_def, gaussBirkhoffSum_def]
  refine tsum_congr fun w ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ hwxPotential_eq_gaussGeomPotential_of_mem
    (gaussSubshift_subset_full hA
      (iterate_gaussMap_mem_gaussSubshift (gaussWordParam_mem_gaussSubshift hA w.property hx) k))

private lemma gaussSubsystemPressure_hwxPotential_eq {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (B s : ℝ) :
    gaussSubsystemPressure A (hwxPotential m B s) =
      gaussSubsystemPressure A (gaussGeomPotential s (-hwxFactor m s * Real.log B)) := by
  simp only [gaussSubsystemPressure_def, gaussPartitionSum_hwxPotential_eq hA]

private lemma hwxLevelSum_eq_gaussContinuantSum {m N : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    {B s : ℝ} (hB : 0 < B) :
    hwxLevelSum m A B s N = gaussContinuantSum A s (-hwxFactor m s * Real.log B) N := by
  rw [hwxLevelSum_eq_wordSeq, gaussContinuantSum_def, ← (wordTypeEquiv A N).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have hseq : gaussWordSeq (wordTypeEquiv A N w).val = wordSeq w :=
    funext fun j ↦ by rw [gaussWordSeq_def]; rfl
  have hq_pos : (0 : ℝ) < cfDenSeq (wordSeq w) N :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hA w j)
  rw [hseq, mul_comm, Real.rpow_def_of_pos hB, ← Real.rpow_natCast (cfDenSeq (wordSeq w) N : ℝ) 2,
    ← Real.rpow_mul hq_pos.le]
  congr 1; congr 1 <;> [congr 1; congr 1] <;> ring

private lemma gaussBirkhoffSum_geom_eq (s c : ℝ) (N : ℕ) (x : ℝ) :
    gaussBirkhoffSum (gaussGeomPotential s c) N x =
      -s * (∑ k ∈ Finset.range N, Real.log |deriv gaussMap (gaussMap^[k] x)|) + (N : ℝ) * c := by
  simp [gaussBirkhoffSum_def, gaussGeomPotential_def, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Upper comparison `gaussPartitionSum A (hwxPotential m B s) N ≤ hwxLevelSum m A B s N` for
`A ⊆ Ici 1`, `0 < B`, and `0 ≤ s`. -/
theorem gaussPartitionSum_hwxPotential_le_hwxLevelSum {m N : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) :
    gaussPartitionSum A (hwxPotential m B s) N ≤ hwxLevelSum m A B s N := by
  rw [gaussPartitionSum_hwxPotential_eq hA, hwxLevelSum_eq_gaussContinuantSum hA hB,
    gaussPartitionSum_def, gaussContinuantSum_def]
  refine tsum_le_tsum fun w ↦ iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  have hw1 : ∀ i, 1 ≤ w.val i := fun i ↦ hA (w.property i)
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.val) N :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hw1 j)
  have hlog := log_cfDenSeq_sq_le_sum_log_abs_deriv_gaussMap N hw1 (gaussSubshift_subset_full hA hx)
  rw [gaussBirkhoffSum_geom_eq, Real.rpow_def_of_pos (sq_pos_of_pos hq), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Lower comparison
`ENNReal.ofReal (2 ^ (-2 * s)) * hwxLevelSum m A B s N ≤ gaussPartitionSum A (hwxPotential m B s) N`
for nonempty `A ⊆ Ici 1`, `0 < B`, and `0 ≤ s`. -/
theorem mul_hwxLevelSum_le_gaussPartitionSum_hwxPotential {m N : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) :
    ENNReal.ofReal ((2 : ℝ) ^ (-2 * s)) * hwxLevelSum m A B s N ≤
      gaussPartitionSum A (hwxPotential m B s) N := by
  obtain ⟨x₀, hx₀⟩ := gaussSubshift_nonempty hA hne
  rw [gaussPartitionSum_hwxPotential_eq hA, hwxLevelSum_eq_gaussContinuantSum hA hB,
    gaussPartitionSum_def, gaussContinuantSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ le_iSup₂_of_le x₀ hx₀ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]; refine ENNReal.ofReal_le_ofReal ?_
  have hw1 : ∀ i, 1 ≤ w.val i := fun i ↦ hA (w.property i)
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.val) N :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hw1 j)
  have hlog := sum_log_abs_deriv_gaussMap_le_log_four_mul_cfDenSeq_sq N hw1
    (gaussSubshift_subset_full hA hx₀)
  rw [Real.log_mul (by norm_num) (sq_pos_of_pos hq).ne'] at hlog
  have h4 : (2 : ℝ) ^ (-2 * s) = Real.exp (-s * Real.log 4) := by
    rw [Real.rpow_def_of_pos (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    congr 1; push_cast; ring
  rw [h4, gaussBirkhoffSum_geom_eq, Real.rpow_def_of_pos (sq_pos_of_pos hq), ← Real.exp_add,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma hwxLevelSum_one_Ici (m : ℕ) {B s : ℝ} (hB : 0 < B) :
    hwxLevelSum m (Ici 1) B s 1 =
      ENNReal.ofReal (B ^ (-hwxFactor m s)) *
        ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-2 * s)) := by
  rw [hwxLevelSum_eq_wordSeq, ← ENNReal.tsum_mul_left]
  let e : ℕ ≃ (Fin 1 → Ici (1 : ℕ)) :=
    ⟨fun n _ ↦ ⟨n + 1, by simp⟩, fun w ↦ (w 0).val - 1, fun _ ↦ by simp, fun w ↦ by
      funext i; fin_cases i; apply Subtype.ext; have h1 : 1 ≤ (w 0).val :=
          (w 0).property; dsimp; omega⟩
  rw [← e.tsum_eq]; refine tsum_congr fun n ↦ ?_
  have hden : cfDenSeq (wordSeq (e n)) 1 = n + 1 := by
    rw [cfDenSeq_one, wordSeq_apply _ le_rfl le_rfl]; rfl
  rw [hden, Nat.cast_add, Nat.cast_one, mul_one,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _), mul_comm]

private lemma hwxLevelSum_pos {m N : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1) (hne : A.Nonempty)
    {B s : ℝ} (hB : 0 < B) : 0 < hwxLevelSum m A B s N := by
  obtain ⟨a₀, ha₀⟩ := hne; let w₀ : Fin N → A := fun _ ↦ ⟨a₀, ha₀⟩
  have hq : (0 : ℝ) < cfDenSeq (wordSeq w₀) N :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hA w₀ j)
  rw [hwxLevelSum_eq_wordSeq]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hq (-2 * s))
    (Real.rpow_pos_of_pos hB (-hwxFactor m s * (N : ℝ))))).trans_le
    (le_tsum (fun w : Fin N → A ↦ ENNReal.ofReal
      ((cfDenSeq (wordSeq w) N : ℝ) ^ (-2 * s) * B ^ (-hwxFactor m s * (N : ℝ)))) w₀)

private lemma hwxLevelSum_zero (m : ℕ) (A : Set ℕ) (B s : ℝ) : hwxLevelSum m A B s 0 = 1 := by
  rw [hwxLevelSum_eq_wordSeq, tsum_fintype]; simp [cfDenSeq_zero]

private def finWordAppendEquiv (A : Set ℕ) (n k : ℕ) :
    (Fin n → A) × (Fin k → A) ≃ (Fin (n + k) → A) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd n j))
  left_inv p := Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
  right_inv w := funext fun i ↦ by
    dsimp only; rcases lt_or_ge i.val n with hlt | hge
    · rw [show i = Fin.castAdd k ⟨i.val, hlt⟩ from Fin.ext rfl, Fin.append_left]
    · rw [show i = Fin.natAdd n ⟨i.val - n, by omega⟩ by ext; simp; omega, Fin.append_right]

private lemma ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [← ENNReal.tsum_mul_right]; simp_rw [← ENNReal.tsum_mul_left]; exact tsum_prod.symm

private lemma cfDenSeq_wordSeq_append_bounds {A : Set ℕ} (hA : A ⊆ Ici 1) {n k : ℕ}
    (u : Fin n → A) (v : Fin k → A) :
    cfDenSeq (wordSeq u) n * cfDenSeq (wordSeq v) k ≤
        cfDenSeq (wordSeq (Fin.append u v)) (n + k) ∧
      cfDenSeq (wordSeq (Fin.append u v)) (n + k) ≤
        2 * (cfDenSeq (wordSeq u) n * cfDenSeq (wordSeq v) k) := by
  have hl : cfDenSeq (wordSeq (Fin.append u v)) n = cfDenSeq (wordSeq u) n :=
    cfDenSeq_congr fun j hj1 hjn ↦ by
      rw [wordSeq_apply _ hj1 (by omega), wordSeq_apply _ hj1 hjn,
        show (⟨j - 1, by omega⟩ : Fin (n + k)) = Fin.castAdd k ⟨j - 1, by omega⟩ from rfl,
        Fin.append_left]
  have hr : cfDenSeq (fun i ↦ wordSeq (Fin.append u v) (n + i)) k = cfDenSeq (wordSeq v) k :=
    cfDenSeq_congr fun j hj1 hjk ↦ by
      rw [wordSeq_apply _ (by omega) (by omega), wordSeq_apply _ hj1 hjk,
        show (⟨n + j - 1, by omega⟩ : Fin (n + k)) = Fin.natAdd n ⟨j - 1, by omega⟩ by
          ext; simp; omega, Fin.append_right]
  refine ⟨hl ▸ hr ▸ cfDenSeq_mul_le (wordSeq (Fin.append u v)) n k, ?_⟩
  have h := cfDen_shift_add_le_two_mul (R := ℕ) (a := wordSeq (Fin.append u v)) (m := n) (n := k)
    fun j _ _ ↦ one_le_wordSeq hA _ j
  have hshift : cfDen (fun i ↦ wordSeq (Fin.append u v) (n + i + 1)) k =
      cfDenSeq (fun i ↦ wordSeq (Fin.append u v) (n + i)) k := by rw [cfDenSeq_def]; congr 1
  rwa [← cfDenSeq_def, ← cfDenSeq_def, hshift, hl, hr] at h

private lemma hwxLevelSum_add_bounds {m n k : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) :
    hwxLevelSum m A B s (n + k) ≤ hwxLevelSum m A B s n * hwxLevelSum m A B s k ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-2 * s)) * (hwxLevelSum m A B s n * hwxLevelSum m A B s k) ≤
        hwxLevelSum m A B s (n + k) := by
  have hBadd : B ^ (-hwxFactor m s * ((n + k : ℕ) : ℝ)) =
      B ^ (-hwxFactor m s * (n : ℝ)) * B ^ (-hwxFactor m s * (k : ℝ)) := by
    rw [← Real.rpow_add hB]; congr 1; push_cast; ring
  have hqp : ∀ {l : ℕ} (u : Fin l → A), (0 : ℝ) < cfDenSeq (wordSeq u) l := fun u ↦
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hA u j)
  constructor
  · rw [hwxLevelSum_eq_wordSeq, hwxLevelSum_eq_wordSeq, hwxLevelSum_eq_wordSeq,
      ennreal_tsum_mul_tsum, ← (finWordAppendEquiv A n k).tsum_eq]
    refine tsum_le_tsum fun ⟨u, v⟩ ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have hcast : (cfDenSeq (wordSeq u) n : ℝ) * (cfDenSeq (wordSeq v) k : ℝ) ≤
          (cfDenSeq (wordSeq (Fin.append u v)) (n + k) : ℝ) := by
        exact_mod_cast (cfDenSeq_wordSeq_append_bounds hA u v).1
      have hr := Real.rpow_le_rpow_of_nonpos (mul_pos (hqp u) (hqp v)) hcast (by linarith : -2 * s ≤
        0)
      rw [Real.mul_rpow (hqp u).le (hqp v).le] at hr; dsimp only [finWordAppendEquiv]; rw [hBadd]
      exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)
  · rw [hwxLevelSum_eq_wordSeq, hwxLevelSum_eq_wordSeq, hwxLevelSum_eq_wordSeq,
      ennreal_tsum_mul_tsum, ← ENNReal.tsum_mul_left, ← (finWordAppendEquiv A n k).tsum_eq]
    refine tsum_le_tsum fun ⟨u, v⟩ ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcast : (cfDenSeq (wordSeq (Fin.append u v)) (n + k) : ℝ) ≤
          2 * ((cfDenSeq (wordSeq u) n : ℝ) * (cfDenSeq (wordSeq v) k : ℝ)) := by
        exact_mod_cast (cfDenSeq_wordSeq_append_bounds hA u v).2
      have hr := Real.rpow_le_rpow_of_nonpos (hqp (Fin.append u v)) hcast (by linarith : -2 * s ≤ 0)
      rw [Real.mul_rpow (by norm_num) (mul_pos (hqp u) (hqp v)).le,
        Real.mul_rpow (hqp u).le (hqp v).le] at hr
      dsimp only [finWordAppendEquiv]; rw [hBadd]
      exact (by ring : _ = ((2 : ℝ) ^ (-2 * s) * ((cfDenSeq (wordSeq u) n : ℝ) ^ (-2 * s) *
        (cfDenSeq (wordSeq v) k : ℝ) ^ (-2 * s))) *
        (B ^ (-hwxFactor m s * (n : ℝ)) * B ^ (-hwxFactor m s * (k : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_right hr (by positivity))

private lemma hwxLevelSum_pow_bounds {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) (N : ℕ) :
    (ENNReal.ofReal ((2 : ℝ) ^ (-2 * s)) * hwxLevelSum m A B s 1) ^ N ≤
        hwxLevelSum m A B s N ∧ hwxLevelSum m A B s N ≤ hwxLevelSum m A B s 1 ^ N := by
  induction N with
  | zero => simp [hwxLevelSum_zero]
  | succ k ih =>
    refine ⟨?_, by
      rw [pow_succ]; exact (hwxLevelSum_add_bounds hA hB hs0).1.trans (by gcongr; exact ih.2)⟩
    rw [pow_succ', mul_assoc, Nat.add_comm k 1]
    exact (by gcongr; exact ih.1 :
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-2 * s)) *
        (hwxLevelSum m A B s 1 * hwxLevelSum m A B s k)).trans
      (hwxLevelSum_add_bounds hA hB hs0).2

private lemma tendsto_gaussPressureRatio_hwxLevelSum {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) :
    Tendsto (fun N : ℕ ↦ gaussPressureRatio (hwxLevelSum m A B s N) N)
      atTop (𝓝 (gaussSubsystemPressure A (hwxPotential m B s))) := by
  rw [gaussSubsystemPressure_hwxPotential_eq hA]
  simpa only [hwxLevelSum_eq_gaussContinuantSum hA hB] using
    tendsto_gaussContinuantSum hA hne hs0 (-hwxFactor m s * Real.log B)

private lemma gaussSubsystemPressure_hwxPotential_eq_top_of_one_eq_top {m : ℕ} {A : Set ℕ}
    (hA : A ⊆ Ici 1) (hne : A.Nonempty) {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s)
    (htop : hwxLevelSum m A B s 1 = ⊤) :
    gaussSubsystemPressure A (hwxPotential m B s) = ⊤ := by
  have hev : (fun N : ℕ ↦ gaussPressureRatio (hwxLevelSum m A B s N) N) =ᶠ[atTop] fun _ ↦ ⊤ :=
    (eventually_ge_atTop 1).mono fun N hN ↦ by
      have hpow := (hwxLevelSum_pow_bounds (m := m) hA hB hs0 N).1
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (by norm_num) _)).ne', ENNReal.top_pow (by omega)] at hpow
      dsimp only; rw [top_unique hpow, gaussPressureRatio_top]
  exact tendsto_nhds_unique (tendsto_gaussPressureRatio_hwxLevelSum hA hne hB hs0)
    (tendsto_const_nhds.congr' hev.symm)

private lemma pressure_bounds_of_hwxLevelSum_one_lt_top {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s)
    (hfin : hwxLevelSum m A B s 1 < ⊤) :
    ((Real.log (hwxLevelSum m A B s 1).toReal - 2 * s * Real.log 2 : ℝ) : EReal) ≤
        gaussSubsystemPressure A (hwxPotential m B s) ∧
      gaussSubsystemPressure A (hwxPotential m B s) < ⊤ := by
  have ht := tendsto_gaussPressureRatio_hwxLevelSum (m := m) hA hne hB hs0
  have h1pos : 0 < (hwxLevelSum m A B s 1).toReal :=
    ENNReal.toReal_pos (hwxLevelSum_pos hA hne hB).ne' hfin.ne
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-2 * s) := Real.rpow_pos_of_pos (by norm_num) _
  have hstep : ∀ᶠ N : ℕ in atTop,
      ((Real.log (hwxLevelSum m A B s 1).toReal - 2 * s * Real.log 2 : ℝ) : EReal) ≤
        gaussPressureRatio (hwxLevelSum m A B s N) N ∧
      gaussPressureRatio (hwxLevelSum m A B s N) N ≤
        ((Real.log (hwxLevelSum m A B s 1).toReal : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun N hN ↦ by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      obtain ⟨hloN, hhiN⟩ := hwxLevelSum_pow_bounds (m := m) hA hB hs0 N
      have hneN : hwxLevelSum m A B s N ≠ ⊤ := (hhiN.trans_lt (ENNReal.pow_lt_top hfin)).ne
      have hposN : 0 < hwxLevelSum m A B s N := hwxLevelSum_pos hA hne hB
      simp only [gaussPressureRatio_def, hneN, hposN.ne', ↓reduceIte, EReal.coe_le_coe_iff]
      refine ⟨?_, ?_⟩
      · have hto := ENNReal.toReal_mono hneN hloN
        rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2pos.le] at hto
        have hlog := Real.log_le_log (pow_pos (mul_pos h2pos h1pos) N) hto
        rw [Real.log_pow, Real.log_mul h2pos.ne' h1pos.ne', Real.log_rpow (by norm_num)] at hlog
        exact (le_div_iff₀ hNpos).mpr (by linarith)
      · have hto := ENNReal.toReal_mono (ENNReal.pow_lt_top hfin).ne hhiN
        rw [ENNReal.toReal_pow] at hto
        have hlog := Real.log_le_log (ENNReal.toReal_pos hposN.ne' hneN) hto
        rw [Real.log_pow] at hlog; exact (div_le_iff₀ hNpos).mpr (by linarith)
  exact ⟨ge_of_tendsto ht (hstep.mono fun _ h ↦ h.1),
    (le_of_tendsto ht (hstep.mono fun _ h ↦ h.2)).trans_lt (EReal.coe_lt_top _)⟩

private lemma gaussSubsystemPressure_hwxPotential_ne_bot {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) :
    gaussSubsystemPressure A (hwxPotential m B s) ≠ ⊥ := by
  by_cases htop : hwxLevelSum m A B s 1 = ⊤
  · rw [gaussSubsystemPressure_hwxPotential_eq_top_of_one_eq_top hA hne hB hs0 htop]; simp
  · exact ne_of_gt ((EReal.bot_lt_coe _).trans_le
      (pressure_bounds_of_hwxLevelSum_one_lt_top hA hne hB hs0 (lt_top_iff_ne_top.mpr htop)).1)

private lemma hwxLevelSum_fin_pos {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1) (hne : A.Nonempty)
    {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s)
    (hfinP : gaussSubsystemPressure A (hwxPotential m B s) < ⊤) (N : ℕ) :
    hwxLevelSum m A B s N ≠ ⊤ ∧ 0 < (hwxLevelSum m A B s N).toReal := by
  have h1lt : hwxLevelSum m A B s 1 < ⊤ := by_contra fun h ↦
    hfinP.ne (gaussSubsystemPressure_hwxPotential_eq_top_of_one_eq_top hA hne hB hs0
      (top_unique (not_lt.mp h)))
  have hneN : hwxLevelSum m A B s N ≠ ⊤ :=
    ((hwxLevelSum_pow_bounds (m := m) hA hB hs0 N).2.trans_lt (ENNReal.pow_lt_top h1lt)).ne
  exact ⟨hneN, ENNReal.toReal_pos (hwxLevelSum_pos hA hne hB).ne' hneN⟩

private lemma tendsto_log_hwxLevelSum_toReal {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B s : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s)
    (hfinP : gaussSubsystemPressure A (hwxPotential m B s) < ⊤) :
    Tendsto (fun N : ℕ ↦ Real.log (hwxLevelSum m A B s N).toReal / (N : ℝ))
      atTop (𝓝 (gaussSubsystemPressure A (hwxPotential m B s)).toReal) := by
  have ht := tendsto_gaussPressureRatio_hwxLevelSum (m := m) hA hne hB hs0
  rw [← EReal.coe_toReal hfinP.ne
    (gaussSubsystemPressure_hwxPotential_ne_bot hA hne hB hs0)] at ht
  exact EReal.tendsto_coe.mp (ht.congr fun N ↦ by
    simp [gaussPressureRatio_def, (hwxLevelSum_fin_pos hA hne hB hs0 hfinP N).1,
      (hwxLevelSum_pos hA hne hB).ne'])

private lemma gaussSubsystemPressure_hwxPotential_real_sub_le {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) {B s₁ s₂ : ℝ} (hB : 1 ≤ B) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (hf_le : hwxFactor m s₁ ≤ hwxFactor m s₂)
    (hfin1 : gaussSubsystemPressure A (hwxPotential m B s₁) < ⊤)
    (hfin2 : gaussSubsystemPressure A (hwxPotential m B s₂) < ⊤) :
    (gaussSubsystemPressure A (hwxPotential m B s₂)).toReal ≤
      (gaussSubsystemPressure A (hwxPotential m B s₁)).toReal - (s₂ - s₁) * Real.log 2 := by
  have heven : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  refine le_of_tendsto_of_tendsto
    ((tendsto_log_hwxLevelSum_toReal hA hne (by linarith) (hs₁.trans hle) hfin2).comp heven)
    (((tendsto_log_hwxLevelSum_toReal hA hne (by linarith) hs₁ hfin1).comp heven).sub
      tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hZ : hwxLevelSum m A B s₂ (2 * k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (s₂ - s₁) * (k : ℝ)))) * hwxLevelSum m A B s₁ (2 * k) := by
    rw [hwxLevelSum_eq_wordSeq, hwxLevelSum_eq_wordSeq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
      have hq_ge : (2 : ℝ) ^ (k : ℝ) ≤ cfDenSeq (wordSeq w) (2 * k) := by
        have h2 := two_pow_half_le_cfDen (R := ℕ) (b := fun i ↦ wordSeq w (i + 1)) (n := 2 * k)
          fun j _ ↦ one_le_wordSeq hA w (j + 1)
        rw [← cfDenSeq_def, Nat.mul_div_right k (by omega)] at h2
        rw [Real.rpow_natCast]; exact_mod_cast h2
      have hq_pos := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hq_ge
      rw [show (-2 * s₂ : ℝ) = -(2 * (s₂ - s₁)) + (-2 * s₁) by ring,
        Real.rpow_add hq_pos, mul_assoc]
      have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
        hq_ge (by linarith : -(2 * (s₂ - s₁)) ≤ 0)
      rw [← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), neg_mul] at hr
      exact mul_le_mul hr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * k)])) (by positivity))
        (by positivity) (by positivity)
  have hfp1 := hwxLevelSum_fin_pos hA hne (by linarith) hs₁ hfin1 (2 * k)
  have hfp2 := hwxLevelSum_fin_pos hA hne (by linarith) (hs₁.trans hle) hfin2 (2 * k)
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp1.1) hZ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  have hlog := Real.log_le_log hfp2.2 hto
  rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hfp1.2.ne',
    Real.log_rpow (by norm_num)] at hlog
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def]
  exact (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)).trans_eq
    (by push_cast; field_simp [hk0]; ring)

private lemma hwxPotential_one_one (s : ℝ) : hwxPotential 1 1 s = fun x ↦ 2 * s * Real.log x :=
  funext fun _ ↦ by simp [hwxPotential_def]

private lemma hwxLevelSum_base_eq_top_of_le_half {s : ℝ} (hs1 : s ≤ 1 / 2) :
    hwxLevelSum 1 (Ici 1) 1 s 1 = ⊤ := by
  rw [hwxLevelSum_one_Ici 1 zero_lt_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  by_contra hne
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
    simpa using Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith))
      ((ENNReal.summable_toReal hne).congr fun n ↦ ENNReal.toReal_ofReal (by positivity))))

private lemma hwxLevelSum_base_lt_top_of_half_lt {s : ℝ} (hs : 1 / 2 < s) :
    hwxLevelSum 1 (Ici 1) 1 s 1 < ⊤ := by
  rw [hwxLevelSum_one_Ici 1 zero_lt_one, Real.one_rpow, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (((summable_nat_add_iff 1).mpr
      ((Real.summable_nat_rpow_inv (p := 2 * s)).mpr (by linarith))).congr
      fun n ↦ by rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity), neg_mul])]
  exact ENNReal.ofReal_lt_top

private lemma gaussSubsystemPressure_base_eq_top_of_le_half {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 2) : gaussSubsystemPressure (Ici 1) (fun x ↦ 2 * s * Real.log x) = ⊤ :=
  hwxPotential_one_one s ▸ gaussSubsystemPressure_hwxPotential_eq_top_of_one_eq_top Subset.rfl
    nonempty_Ici_one zero_lt_one hs0 (hwxLevelSum_base_eq_top_of_le_half hs1)

private lemma gaussSubsystemPressure_base_lt_top_of_half_lt {s : ℝ} (hs : 1 / 2 < s) :
    gaussSubsystemPressure (Ici 1) (fun x ↦ 2 * s * Real.log x) < ⊤ :=
  hwxPotential_one_one s ▸ (pressure_bounds_of_hwxLevelSum_one_lt_top Subset.rfl nonempty_Ici_one
    zero_lt_one (by linarith) (hwxLevelSum_base_lt_top_of_half_lt hs)).2

/-- Base geometric pressure `P_0(s) = P_{Ici 1}(T, 2 * s * log x).toReal` on `(1 / 2, ∞)`. -/
private noncomputable def basePressureReal (s : ℝ) : ℝ :=
  (gaussSubsystemPressure (Ici 1) (fun x ↦ 2 * s * Real.log x)).toReal

private lemma gaussSubsystemPressure_base_eq_coe {s : ℝ} (hs : 1 / 2 < s) :
    gaussSubsystemPressure (Ici 1) (fun x ↦ 2 * s * Real.log x) = (basePressureReal s : EReal) :=
  (EReal.coe_toReal (gaussSubsystemPressure_base_lt_top_of_half_lt hs).ne
    (hwxPotential_one_one s ▸ gaussSubsystemPressure_hwxPotential_ne_bot Subset.rfl nonempty_Ici_one
      zero_lt_one (by linarith))).symm

private lemma gaussPressureRatio_exp_mul (Z : ℝ≥0∞) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gaussPressureRatio (ENNReal.ofReal (Real.exp ((n : ℝ) * c)) * Z) n =
      gaussPressureRatio Z n + (c : EReal) := by
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * c))
  have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  by_cases hZtop : Z = ⊤
  · rw [hZtop, ENNReal.mul_top hE0, gaussPressureRatio_top, EReal.top_add_coe]
  · by_cases hZ0 : Z = 0
    · rw [hZ0, mul_zero, gaussPressureRatio_zero, EReal.bot_add]
    · have hEZtop : E * Z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZtop
      have hEZ0 : E * Z ≠ 0 := mul_ne_zero hE0 hZ0
      simp only [gaussPressureRatio_def, hZtop, hZ0, hEZtop, hEZ0, ↓reduceIte,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos hZ0 hZtop).ne',
        Real.log_exp, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), add_comm]

private lemma gaussSubsystemPressure_hwxPotential_eq_add {m : ℕ} {A : Set ℕ} (hA : A ⊆ Ici 1)
    (hne : A.Nonempty) (B s : ℝ) :
    gaussSubsystemPressure A (hwxPotential m B s) =
      gaussSubsystemPressure A (fun x ↦ 2 * s * Real.log x) +
        ((-(hwxFactor m s * Real.log B) : ℝ) : EReal) := by
  set c : ℝ := -(hwxFactor m s * Real.log B)
  have ht0 := tendsto_gaussSubsystemPressure hA hne
    (hwxPotential_one_one s ▸ gaussCylinderVar_hwxPotential_one_lt_top 1 1 s)
  have hpart : ∀ n : ℕ, gaussPartitionSum A (hwxPotential m B s) n =
      ENNReal.ofReal (Real.exp ((n : ℝ) * c)) *
        gaussPartitionSum A (fun x ↦ 2 * s * Real.log x) n := fun n ↦ by
    rw [gaussPartitionSum_def, gaussPartitionSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w ↦ ?_; simp_rw [ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2
    simp only [gaussBirkhoffSum_def, hwxPotential_def, c, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hev :
      (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A (hwxPotential m B s) n) n) =ᶠ[atTop]
      fun n ↦ gaussPressureRatio (gaussPartitionSum A (fun x ↦ 2 * s * Real.log x) n) n +
        (c : EReal) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only; rw [hpart n, gaussPressureRatio_exp_mul _ c hn]
  exact tendsto_nhds_unique
    (tendsto_gaussSubsystemPressure hA hne (gaussCylinderVar_hwxPotential_one_lt_top m B s))
    (((EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c))
      (Or.inr (EReal.coe_ne_top c))).tendsto.comp (ht0.prodMk_nhds tendsto_const_nhds)).congr'
      hev.symm)

private lemma gaussSubsystemPressure_hwxPotential_Ici_eq_coe (m : ℕ) (B : ℝ) {s : ℝ}
    (hs : 1 / 2 < s) :
    gaussSubsystemPressure (Ici 1) (hwxPotential m B s) =
      ((basePressureReal s - hwxFactor m s * Real.log B : ℝ) : EReal) := by
  rw [gaussSubsystemPressure_hwxPotential_eq_add Subset.rfl nonempty_Ici_one,
    gaussSubsystemPressure_base_eq_coe hs, ← EReal.coe_add, sub_eq_add_neg]

private lemma hwxLevelSum_one_one_bounds (N : ℕ) :
    1 ≤ hwxLevelSum 1 (Ici 1) 1 1 N ∧ hwxLevelSum 1 (Ici 1) 1 1 N ≤ 2 := by
  have hvol : ∀ w : Fin N → Ici (1 : ℕ),
      volume (cylinder (wordSeq w) N) ≤ ENNReal.ofReal ((cfDenSeq (wordSeq w) N : ℝ) ^ (-2 : ℝ)) ∧
        ENNReal.ofReal ((cfDenSeq (wordSeq w) N : ℝ) ^ (-2 : ℝ)) ≤
          2 * volume (cylinder (wordSeq w) N) := fun w ↦ by
    have hq_pos : (0 : ℝ) < cfDenSeq (wordSeq w) N :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq Subset.rfl w j)
    have hqp_le : (cfDenPrev (wordSeq w) N : ℝ) ≤ cfDenSeq (wordSeq w) N := by
      exact_mod_cast cfDenPrev_le_cfDenSeq fun j _ _ ↦ one_le_wordSeq Subset.rfl w j
    have hpow : (cfDenSeq (wordSeq w) N : ℝ) ^ (-2 : ℝ) = 1 / (cfDenSeq (wordSeq w) N : ℝ) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
        Real.rpow_natCast, one_div]
    rw [volume_cylinder (fun j _ _ ↦ one_le_wordSeq Subset.rfl w j), hpow]
    refine ⟨ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev (wordSeq w) N)])), ?_⟩
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal <| by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpw : Pairwise (Disjoint on fun w : Fin N → Ici (1 : ℕ) ↦ cylinder (wordSeq w) N) :=
    fun w₁ w₂ hne ↦ by
      obtain ⟨i, hi⟩ : ∃ i : Fin N, w₁ i ≠ w₂ i := by
        by_contra h; push Not at h; exact hne (funext h)
      refine disjoint_cylinder_of_exists_ne (fun j _ _ ↦ one_le_wordSeq Subset.rfl w₁ j)
        (fun j _ _ ↦ one_le_wordSeq Subset.rfl w₂ j) ⟨i.val + 1, by omega, by omega, fun heq ↦ ?_⟩
      rw [wordSeq_apply w₁ (by omega) (by omega), wordSeq_apply w₂ (by omega) (by omega)] at heq
      exact hi (Subtype.ext (by simpa [Nat.add_sub_cancel] using heq))
  have hsum_vol_le : ∑' w : Fin N → Ici (1 : ℕ), volume (cylinder (wordSeq w) N) ≤ 1 := by
    rw [← measure_iUnion hpw (fun _ ↦ measurableSet_cylinder _ _)]
    exact (measure_mono (iUnion_subset fun w ↦
      cylinder_subset_Icc_zero_one fun j _ _ ↦ one_le_wordSeq Subset.rfl w j)).trans_eq
      (by simp [Real.volume_Icc])
  have h1_le_vol : 1 ≤ ∑' w : Fin N → Ici (1 : ℕ), volume (cylinder (wordSeq w) N) := by
    have hv : volume (Ico (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ)) = 1 := by
      rw [measure_sdiff_null (Set.Countable.measure_zero (Set.countable_range _) _),
        Real.volume_Ico]; norm_num
    rw [← hv]
    exact (measure_mono (s := Ico (0 : ℝ) 1 \ Set.range (Rat.cast : ℚ → ℝ))
      (t := ⋃ w : Fin N → Ici (1 : ℕ), cylinder (wordSeq w) N) fun x ⟨hx01, hirr⟩ ↦ by
        let w : Fin N → Ici (1 : ℕ) := fun i ↦
          ⟨cfDigit x (i.val + 1), (irrational_iff_forall_one_le_cfDigit hx01).mp hirr _ (by omega)⟩
        exact mem_iUnion.mpr ⟨w, (mem_cylinder_iff_of_irrational hx01 hirr
          fun j _ _ ↦ one_le_wordSeq Subset.rfl w j).mpr fun k hk1 hkN ↦ by
            rw [wordSeq_apply w hk1 hkN]; dsimp only [w]; congr 1; omega⟩).trans
      (measure_iUnion_le _)
  rw [show hwxLevelSum 1 (Ici 1) 1 1 N =
    ∑' w : Fin N → Ici (1 : ℕ), ENNReal.ofReal ((cfDenSeq (wordSeq w) N : ℝ) ^ (-2 : ℝ)) from by
      rw [hwxLevelSum_eq_wordSeq]; exact tsum_congr fun _ ↦ by simp]
  refine ⟨h1_le_vol.trans (tsum_le_tsum fun w ↦ (hvol w).1),
    (tsum_le_tsum fun w ↦ (hvol w).2).trans ?_⟩
  rw [ENNReal.tsum_mul_left]; simpa using mul_le_mul_right hsum_vol_le 2

private lemma basePressureReal_one : basePressureReal 1 = 0 := by
  have hbounds : ∀ N, (1 : ℝ) ≤ (hwxLevelSum 1 (Ici 1) 1 1 N).toReal ∧
      (hwxLevelSum 1 (Ici 1) 1 1 N).toReal ≤ 2 := fun N ↦
    ⟨by simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num)
        (hwxLevelSum_one_one_bounds N).2) (hwxLevelSum_one_one_bounds N).1,
      by simpa using ENNReal.toReal_mono (by norm_num) (hwxLevelSum_one_one_bounds N).2⟩
  rw [basePressureReal, ← hwxPotential_one_one]
  exact tendsto_nhds_unique (tendsto_log_hwxLevelSum_toReal Subset.rfl nonempty_Ici_one zero_lt_one
      zero_le_one (hwxPotential_one_one 1 ▸ gaussSubsystemPressure_base_lt_top_of_half_lt
        (by norm_num)))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ)) atTop (𝓝 0))
      (eventually_atTop.mpr ⟨1, fun N _ ↦ div_nonneg (Real.log_nonneg (hbounds N).1)
        (Nat.cast_nonneg N)⟩)
      (eventually_atTop.mpr ⟨1, fun N _ ↦ div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith [(hbounds N).1]) (hbounds N).2) (Nat.cast_nonneg N)⟩))

private lemma basePressureReal_sub_le {s₁ s₂ : ℝ} (hs₁ : 1 / 2 < s₁) (hle : s₁ ≤ s₂) :
    basePressureReal s₂ ≤ basePressureReal s₁ - (s₂ - s₁) * Real.log 2 := by
  simpa [basePressureReal, hwxPotential_one_one] using
    gaussSubsystemPressure_hwxPotential_real_sub_le (m := 1) Subset.rfl nonempty_Ici_one le_rfl
      (by linarith) hle (by simpa [hwxFactor_one] using hle)
      (hwxPotential_one_one s₁ ▸ gaussSubsystemPressure_base_lt_top_of_half_lt hs₁)
      (hwxPotential_one_one s₂ ▸ gaussSubsystemPressure_base_lt_top_of_half_lt (hs₁.trans_le hle))

private lemma convexOn_basePressureReal : ConvexOn ℝ (Ioi (1 / 2 : ℝ)) basePressureReal := by
  refine ⟨convex_Ioi (1 / 2), fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | _; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | _; · simp [show a = 1 by linarith]
  have hs_mid : 1 / 2 < a * s₁ + b * s₂ := by nlinarith [mem_Ioi.mp hs₁, mem_Ioi.mp hs₂]
  have hfinP : ∀ s, 1 / 2 < s → gaussSubsystemPressure (Ici 1) (hwxPotential 1 1 s) < ⊤ :=
    fun s hs ↦ hwxPotential_one_one s ▸ gaussSubsystemPressure_base_lt_top_of_half_lt hs
  have hL_tend : ∀ s, 1 / 2 < s →
      Tendsto (fun N : ℕ ↦ Real.log (hwxLevelSum 1 (Ici 1) 1 s N).toReal / (N : ℝ))
      atTop (𝓝 (basePressureReal s)) := fun s hs ↦ by
    simpa [basePressureReal, hwxPotential_one_one] using
      tendsto_log_hwxLevelSum_toReal Subset.rfl nonempty_Ici_one zero_lt_one (by linarith)
        (hfinP s hs)
  have hL_fp : ∀ s, 1 / 2 < s → ∀ N,
      hwxLevelSum 1 (Ici 1) 1 s N ≠ ⊤ ∧ 0 < (hwxLevelSum 1 (Ici 1) 1 s N).toReal := fun s hs N ↦
    hwxLevelSum_fin_pos Subset.rfl nonempty_Ici_one zero_lt_one (by linarith) (hfinP s hs) N
  refine le_of_tendsto_of_tendsto (hL_tend (a * s₁ + b * s₂) hs_mid)
    (((hL_tend s₁ hs₁).const_mul a).add ((hL_tend s₂ hs₂).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  let f : ℝ → (Fin N → Ici (1 : ℕ)) → ℝ := fun s w ↦ (cfDenSeq (wordSeq w) N : ℝ) ^ (-2 * s)
  have hL_eq : ∀ s, 1 / 2 < s →
      Summable (f s) ∧ (hwxLevelSum 1 (Ici 1) 1 s N).toReal = ∑' w, f s w := fun s hs ↦ by
    have hsum_eq : hwxLevelSum 1 (Ici 1) 1 s N = ∑' w, ENNReal.ofReal (f s w) := by
      rw [hwxLevelSum_eq_wordSeq]; exact tsum_congr fun _ ↦ by simp [f]
    have hsbl : Summable (f s) := (ENNReal.summable_toReal (hsum_eq ▸ (hL_fp s hs N).1)).congr
      fun _ ↦ ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact ⟨hsbl, by
      rw [hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        hsbl, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)]⟩
  obtain ⟨hsbl1, hL1_eq⟩ := hL_eq s₁ hs₁; obtain ⟨hsbl2, hL2_eq⟩ := hL_eq s₂ hs₂
  obtain ⟨hsblm, hLm_eq⟩ := hL_eq (a * s₁ + b * s₂) hs_mid
  set L₁ := (hwxLevelSum 1 (Ici 1) 1 s₁ N).toReal; set L₂ := (hwxLevelSum 1 (Ici 1) 1 s₂ N).toReal
  have hL1_pos := (hL_fp s₁ hs₁ N).2; have hL2_pos := (hL_fp s₂ hs₂ N).2
  have hholder := Summable.tsum_le_tsum (fun w ↦ by
    have hq_pos : (0 : ℝ) < cfDenSeq (wordSeq w) N :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq Subset.rfl w j)
    have hfac : f (a * s₁ + b * s₂) w = f s₁ w ^ a * f s₂ w ^ b := by
      dsimp only [f]
      rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
      congr 1; ring
    rw [hfac, mul_div_mul_comm, ← Real.div_rpow (by dsimp only [f]; positivity) hL1_pos.le,
      ← Real.div_rpow (by dsimp only [f]; positivity) hL2_pos.le]
    exact Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (by dsimp only [f]; positivity) hL1_pos.le)
      (div_nonneg (by dsimp only [f]; positivity) hL2_pos.le) hab)
    (hsblm.div_const _) ((hsbl1.div_const L₁ |>.mul_left a).add (hsbl2.div_const L₂ |>.mul_left b))
  rw [tsum_div_const, Summable.tsum_add (hsbl1.div_const L₁ |>.mul_left a)
    (hsbl2.div_const L₂ |>.mul_left b), tsum_mul_left, tsum_mul_left, tsum_div_const,
    tsum_div_const, ← hLm_eq, ← hL1_eq, ← hL2_eq, div_self hL1_pos.ne', div_self hL2_pos.ne',
    mul_one, mul_one, hab, div_le_one (mul_pos (Real.rpow_pos_of_pos hL1_pos a)
      (Real.rpow_pos_of_pos hL2_pos b))] at hholder
  have hlog := Real.log_le_log (hL_fp _ hs_mid N).2 hholder
  rw [Real.log_mul (Real.rpow_pos_of_pos hL1_pos a).ne' (Real.rpow_pos_of_pos hL2_pos b).ne',
    Real.log_rpow hL1_pos, Real.log_rpow hL2_pos] at hlog
  simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hlog (Nat.cast_nonneg N)

private lemma continuousOn_basePressureReal : ContinuousOn basePressureReal (Ioi (1 / 2 : ℝ)) :=
  convexOn_basePressureReal.continuousOn isOpen_Ioi

private lemma tendsto_basePressureReal_nhdsGT_half :
    Tendsto basePressureReal (𝓝[>] (1 / 2 : ℝ)) atTop := by
  rw [tendsto_atTop]; intro C
  have hdiv : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹) atTop atTop :=
    by_contra fun hnot ↦ by
      have hbdd : BddAbove (Set.range fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹) :=
        by_contra fun hnb ↦ hnot (((Finset.sum_mono_set_of_nonneg fun _ ↦ by positivity).comp
          Finset.range_mono).tendsto_atTop_atTop fun b ↦ by
            obtain ⟨_, ⟨K, rfl⟩, hK⟩ := not_bddAbove_iff.mp hnb b; exact ⟨K, hK.le⟩)
      exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
        simpa using summable_of_sum_range_le (fun _ ↦ by positivity) (c := sSup _)
          fun K ↦ le_csSup hbdd ⟨K, rfl⟩))
  obtain ⟨K, hK⟩ := (hdiv.eventually (eventually_gt_atTop (Real.exp (C + 2 * Real.log 2)))).exists
  have hcont : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (-2 * s) := by
    fun_prop (disch := intro _ _; exact Or.inl (by positivity))
  have hval : (∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (-2 * (1 / 2 : ℝ))) =
      ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ := Finset.sum_congr rfl fun _ _ ↦ by
    rw [show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  filter_upwards [nhdsWithin_le_nhds ((hcont.tendsto (1 / 2)).eventually (lt_mem_nhds (hval ▸ hK))),
    self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s hsum_gt hs_gt hs_lt
  have hs_lo : 1 / 2 < s := mem_Ioi.mp hs_gt; have hs_hi : s < 1 := mem_Iio.mp hs_lt
  have h1lt := hwxLevelSum_base_lt_top_of_half_lt hs_lo
  have hlo := (pressure_bounds_of_hwxLevelSum_one_lt_top (m := 1) Subset.rfl nonempty_Ici_one
    zero_lt_one (by linarith) h1lt).1
  rw [hwxPotential_one_one, gaussSubsystemPressure_base_eq_coe hs_lo, EReal.coe_le_coe_iff] at hlo
  have hnn : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (-2 * s) := fun _ _ ↦
    Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) _
  have hZ_lo : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (-2 * s) ≤
      (hwxLevelSum 1 (Ici 1) 1 s 1).toReal := by
    have hto := ENNReal.toReal_mono h1lt.ne (by
      rw [hwxLevelSum_one_Ici 1 zero_lt_one, Real.one_rpow, ENNReal.ofReal_one, one_mul,
        ENNReal.ofReal_sum_of_nonneg hnn]
      exact sum_le_tsum (Finset.range K) :
        ENNReal.ofReal (∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (-2 * s)) ≤
          hwxLevelSum 1 (Ici 1) 1 s 1)
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)] at hto
  have hlog_ge := Real.log_le_log (Real.exp_pos _) (hsum_gt.le.trans hZ_lo)
  rw [Real.log_exp] at hlog_ge; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma exists_unique_hwxCritDim_root {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    ∃ s₀ : ℝ, 1 / 2 < s₀ ∧ s₀ ≤ 1 ∧ basePressureReal s₀ - hwxFactor m s₀ * Real.log B = 0 := by
  let F : ℝ → ℝ := fun s ↦ basePressureReal s - hwxFactor m s * Real.log B
  have hF1 : F 1 ≤ 0 := by
    dsimp only [F]; rw [basePressureReal_one, hwxFactor_at_one hm, one_mul, zero_sub]
    linarith [Real.log_nonneg hB]
  rcases eq_or_lt_of_le hF1 with h1 | h1lt
  · exact ⟨1, by norm_num, le_rfl, h1⟩
  · obtain ⟨a, ha_big, ha_gt, ha_lt⟩ := ((tendsto_basePressureReal_nhdsGT_half.eventually
      (eventually_gt_atTop (Real.log B + 1))).and
      ((eventually_mem_nhdsWithin (s := Ioi (1 / 2 : ℝ))).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))).exists
    have ha_half : 1 / 2 < a := mem_Ioi.mp ha_gt
    have hFa : 0 < F a := by
      dsimp only [F]
      nlinarith [(hwxFactor_le_self hm (by linarith) ha_lt.le).trans ha_lt.le, Real.log_nonneg hB]
    have hcont : ContinuousOn F (Icc a 1) :=
      (continuousOn_basePressureReal.mono (fun _ h ↦ lt_of_lt_of_le ha_half h.1 : Icc a 1 ⊆ _)).sub
        (((continuousOn_hwxFactor hm).mono
          (fun _ h ↦ ⟨by linarith [h.1], h.2⟩ : Icc a 1 ⊆ Ioc 0 1)).mul continuousOn_const)
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' ha_lt.le hcont ⟨h1lt.le, hFa.le⟩
    exact ⟨s₀, lt_of_lt_of_le ha_half hs₀_mem.1, hs₀_mem.2, hs₀_eq⟩

private lemma hwxFactor_le_of_le_one_le {m : ℕ} (hm : 1 ≤ m) {s₀ s : ℝ}
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) (hle : s₀ ≤ s) : hwxFactor m s₀ ≤ hwxFactor m s := by
  rcases le_or_gt s 1 with hs1 | hs1
  · exact monoOn_hwxFactor_Icc hm ⟨hs₀0.le, hs₀1⟩ ⟨by linarith, hs1⟩ hle
  · exact (hwxFactor_le_self hm hs₀0 hs₀1).trans
      (hs₀1.trans (hs1.le.trans (le_hwxFactor_of_one_le hm hs1.le)))

private lemma hwxCritDim_eq_root {m : ℕ} (hm : 1 ≤ m) {B s₀ : ℝ} (hB : 1 ≤ B)
    (hs₀_lo : 1 / 2 < s₀) (hs₀_hi : s₀ ≤ 1)
    (hroot : basePressureReal s₀ - hwxFactor m s₀ * Real.log B = 0) :
    hwxCritDim m (Ici 1) B = s₀ := by
  have hset : {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure (Ici 1) (hwxPotential m B s) ≤ 0} =
      Ici s₀ := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hs0, hple⟩ ↦ by_contra fun hlt ↦ ?_, fun hge ↦ ⟨by linarith, ?_⟩⟩
    · push Not at hlt; rcases le_or_gt s (1 / 2) with hs_half | hs_half
      · rw [gaussSubsystemPressure_hwxPotential_eq_add Subset.rfl nonempty_Ici_one,
          gaussSubsystemPressure_base_eq_top_of_le_half hs0 hs_half, EReal.top_add_coe] at hple
        exact not_lt_of_ge hple (EReal.coe_lt_top 0)
      · rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs_half, ← EReal.coe_zero,
          EReal.coe_le_coe_iff] at hple
        nlinarith [basePressureReal_sub_le hs_half hlt.le,
          strictMonoOn_hwxFactor hm ⟨by linarith, hlt.le.trans hs₀_hi⟩ ⟨by linarith, hs₀_hi⟩ hlt,
          Real.log_nonneg hB, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B (lt_of_lt_of_le hs₀_lo hge),
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      nlinarith [basePressureReal_sub_le hs₀_lo hge,
        hwxFactor_le_of_le_one_le hm (by linarith) hs₀_hi hge,
        Real.log_nonneg hB, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [hwxCritDim_def, hset, csInf_Ici]

/-- For `1 ≤ m` and `1 ≤ B`, `1 / 2 < hwxCritDim m (Ici 1) B`. -/
theorem one_half_lt_hwxCritDim {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    1 / 2 < hwxCritDim m (Ici 1) B := by
  obtain ⟨_, hlo, hhi, hroot⟩ := exists_unique_hwxCritDim_root hm hB
  rwa [hwxCritDim_eq_root hm hB hlo hhi hroot]

/-- For `1 ≤ m` and `1 ≤ B`, `hwxCritDim m (Ici 1) B ≤ 1`. -/
theorem hwxCritDim_le_one {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    hwxCritDim m (Ici 1) B ≤ 1 := by
  obtain ⟨_, hlo, hhi, hroot⟩ := exists_unique_hwxCritDim_root hm hB
  rwa [hwxCritDim_eq_root hm hB hlo hhi hroot]

/-- Zero-pressure characterization:
`gaussSubsystemPressure (Ici 1) (hwxPotential m B (hwxCritDim m (Ici 1) B)) = 0` for `1 ≤ m` and
`1 ≤ B`. -/
theorem gaussSubsystemPressure_hwxCritDim_eq_zero {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    gaussSubsystemPressure (Ici 1) (hwxPotential m B (hwxCritDim m (Ici 1) B)) = 0 := by
  obtain ⟨_, hlo, hhi, hroot⟩ := exists_unique_hwxCritDim_root hm hB
  rw [hwxCritDim_eq_root hm hB hlo hhi hroot,
    gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hlo, hroot]; rfl

/-- At `B = 1`, `hwxCritDim m (Ici 1) 1 = 1` for `1 ≤ m`. -/
@[simp, grind =] theorem hwxCritDim_one {m : ℕ} (hm : 1 ≤ m) : hwxCritDim m (Ici 1) 1 = 1 :=
  hwxCritDim_eq_root hm le_rfl (by norm_num) le_rfl (by simp [basePressureReal_one])

/-- For `1 ≤ m` and `1 < B`, `hwxCritDim m (Ici 1) B < 1`. -/
theorem hwxCritDim_lt_one {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 < B) :
    hwxCritDim m (Ici 1) B < 1 :=
  lt_of_le_of_ne (hwxCritDim_le_one hm hB.le) fun heq ↦ by
    have hz := gaussSubsystemPressure_hwxCritDim_eq_zero hm hB.le
    rw [heq, gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B (by norm_num), basePressureReal_one,
      hwxFactor_at_one hm, one_mul, zero_sub, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hz
    linarith [Real.log_pos hB]

/-- Negative pressure strictly above `hwxCritDim`: for `1 ≤ m`, `1 ≤ B`, and
`hwxCritDim m (Ici 1) B < s`, `gaussSubsystemPressure (Ici 1) (hwxPotential m B s) < 0`. -/
theorem gaussSubsystemPressure_lt_zero_of_hwxCritDim_lt {m : ℕ} (hm : 1 ≤ m) {B s : ℝ}
    (hB : 1 ≤ B) (hs : hwxCritDim m (Ici 1) B < s) :
    gaussSubsystemPressure (Ici 1) (hwxPotential m B s) < 0 := by
  obtain ⟨_, hlo, hhi, hroot⟩ := exists_unique_hwxCritDim_root hm hB
  rw [hwxCritDim_eq_root hm hB hlo hhi hroot] at hs
  rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B (hlo.trans hs), ← EReal.coe_zero,
    EReal.coe_lt_coe_iff]
  nlinarith [basePressureReal_sub_le hlo hs.le,
    hwxFactor_le_of_le_one_le hm (by linarith) hhi hs.le,
    Real.log_nonneg hB, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Exponential decay of `hwxLevelSum m (Ici 1) B s N` strictly above `hwxCritDim`. -/
theorem eventually_hwxLevelSum_le_exp_of_hwxCritDim_lt {m : ℕ} (hm : 1 ≤ m) {B s : ℝ}
    (hB : 1 ≤ B) (hs : hwxCritDim m (Ici 1) B < s) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      hwxLevelSum m (Ici 1) B s N ≤ ENNReal.ofReal (Real.exp (-c * (N : ℝ))) := by
  have hs_lo := (one_half_lt_hwxCritDim hm hB).trans hs
  have hneg := gaussSubsystemPressure_lt_zero_of_hwxCritDim_lt hm hB hs
  have hfin : gaussSubsystemPressure (Ici 1) (hwxPotential m B s) < ⊤ :=
    hneg.trans (EReal.coe_lt_top 0)
  have hP_neg : (gaussSubsystemPressure (Ici 1) (hwxPotential m B s)).toReal < 0 := by
    rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs_lo, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff] at hneg
    rwa [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs_lo, EReal.toReal_coe]
  refine ⟨-(gaussSubsystemPressure (Ici 1) (hwxPotential m B s)).toReal / 2, by linarith, ?_⟩
  filter_upwards [(tendsto_log_hwxLevelSum_toReal (m := m) Subset.rfl nonempty_Ici_one (by linarith)
    (by linarith) hfin).eventually (gt_mem_nhds (by linarith :
      (gaussSubsystemPressure (Ici 1) (hwxPotential m B s)).toReal <
        -(-(gaussSubsystemPressure (Ici 1) (hwxPotential m B s)).toReal / 2))),
    eventually_ge_atTop 1] with N hlt hN
  have hfp := hwxLevelSum_fin_pos (m := m) Subset.rfl nonempty_Ici_one (by linarith)
    (by linarith) hfin N
  rw [← ENNReal.ofReal_toReal hfp.1]; refine ENNReal.ofReal_le_ofReal ?_
  have hexp := Real.exp_le_exp.mpr ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp hlt).le
  rwa [Real.exp_log hfp.2] at hexp

/-- Positive pressure strictly below `hwxCritDim`: for `1 ≤ m`, `1 ≤ B`, and
`0 ≤ s < hwxCritDim m (Ici 1) B`,
`0 < gaussSubsystemPressure (Ici 1) (hwxPotential m B s)`. -/
theorem zero_lt_gaussSubsystemPressure_of_lt_hwxCritDim {m : ℕ} (hm : 1 ≤ m) {B s : ℝ}
    (hB : 1 ≤ B) (hs0 : 0 ≤ s) (hs : s < hwxCritDim m (Ici 1) B) :
    0 < gaussSubsystemPressure (Ici 1) (hwxPotential m B s) := by
  obtain ⟨_, hlo, hhi, hroot⟩ := exists_unique_hwxCritDim_root hm hB
  rw [hwxCritDim_eq_root hm hB hlo hhi hroot] at hs
  rcases le_or_gt s (1 / 2) with hs_half | hs_half
  · rw [gaussSubsystemPressure_hwxPotential_eq_add Subset.rfl nonempty_Ici_one,
      gaussSubsystemPressure_base_eq_top_of_le_half hs0 hs_half, EReal.top_add_coe]
    exact EReal.coe_lt_top 0
  · rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs_half, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    nlinarith [basePressureReal_sub_le hs_half hs.le,
      strictMonoOn_hwxFactor hm ⟨by linarith, hs.le.trans hhi⟩ ⟨by linarith, hhi⟩ hs,
      Real.log_nonneg hB, Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Strict decrease of `B ↦ hwxCritDim m (Ici 1) B` on `[1, ∞)` for `1 ≤ m`. -/
theorem strictAntiOn_hwxCritDim {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (hwxCritDim m (Ici 1)) (Ici 1) := by
  intro B₁ hB₁ B₂ hB₂ hlt; set s₁ := hwxCritDim m (Ici 1) B₁
  have hs₁_lo := one_half_lt_hwxCritDim hm hB₁
  have hz₁ := gaussSubsystemPressure_hwxCritDim_eq_zero hm hB₁
  rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B₁ hs₁_lo, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at hz₁
  have hneg : gaussSubsystemPressure (Ici 1) (hwxPotential m B₂ s₁) < 0 := by
    rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B₂ hs₁_lo, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    nlinarith [hwxFactor_pos hm (by linarith : 0 < s₁),
      Real.log_lt_log (by linarith [mem_Ici.mp hB₁]) hlt]
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · rw [heq, gaussSubsystemPressure_hwxCritDim_eq_zero hm hB₂] at hneg; exact lt_irrefl _ hneg
  · exact not_lt_of_ge hneg.le
      (zero_lt_gaussSubsystemPressure_of_lt_hwxCritDim hm hB₂ (by linarith) hgt)

/-- Continuity of `B ↦ hwxCritDim m (Ici 1) B` on `[1, ∞)` for `1 ≤ m`. -/
theorem continuousOn_hwxCritDim {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (hwxCritDim m (Ici 1)) (Ici 1) := by
  intro B₀ hB₀; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set s₀ := hwxCritDim m (Ici 1) B₀
  have hs₀_lo := one_half_lt_hwxCritDim hm hB₀; have hs₀_hi := hwxCritDim_le_one hm hB₀
  have hcontB : ∀ s, ContinuousAt (fun B ↦ basePressureReal s - hwxFactor m s * Real.log B) B₀ :=
    fun s ↦ continuousAt_const.sub (continuousAt_const.mul (Real.continuousAt_log
      (by linarith [mem_Ici.mp hB₀])))
  set s_lo := max ((1 / 2 + s₀) / 2) (s₀ - ε / 2)
  have hs_lo_half : 1 / 2 < s_lo := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hpos_lo : 0 < basePressureReal s_lo - hwxFactor m s_lo * Real.log B₀ := by
    have h := zero_lt_gaussSubsystemPressure_of_lt_hwxCritDim hm hB₀ (by linarith)
      (max_lt (by linarith) (by linarith))
    rwa [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B₀ hs_lo_half, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff] at h
  obtain ⟨δ₁, hδ₁, hB_lo⟩ := Metric.eventually_nhds_iff.mp
    ((hcontB s_lo).tendsto.eventually (lt_mem_nhds hpos_lo))
  have hhi_case : ∃ δ₂ > 0, ∀ B ∈ Ici (1 : ℝ), dist B B₀ < δ₂ →
      hwxCritDim m (Ici 1) B < s₀ + ε := by
    rcases eq_or_lt_of_le hs₀_hi with _ | hs₀_lt1
    · exact ⟨1, zero_lt_one, fun B hB _ ↦ (hwxCritDim_le_one hm hB).trans_lt (by linarith)⟩
    · set s_hi := min 1 (s₀ + ε / 2); have hs_hi_gt : s₀ < s_hi := lt_min hs₀_lt1 (by linarith)
      have hs_hi_half : 1 / 2 < s_hi := hs₀_lo.trans hs_hi_gt
      have hneg_hi : basePressureReal s_hi - hwxFactor m s_hi * Real.log B₀ < 0 := by
        have h := gaussSubsystemPressure_lt_zero_of_hwxCritDim_lt hm hB₀ hs_hi_gt
        rwa [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B₀ hs_hi_half, ← EReal.coe_zero,
          EReal.coe_lt_coe_iff] at h
      obtain ⟨δ₂, hδ₂, hB_hi⟩ := Metric.eventually_nhds_iff.mp
        ((hcontB s_hi).tendsto.eventually (gt_mem_nhds hneg_hi))
      refine ⟨δ₂, hδ₂, fun B hB hdist ↦ (by_contra fun hgt ↦ ?_ : hwxCritDim m (Ici 1) B ≤ s_hi
        ).trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩
      push Not at hgt
      exact not_lt_of_ge (by
        rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs_hi_half, ← EReal.coe_zero,
          EReal.coe_lt_coe_iff]; exact hB_hi hdist :
          gaussSubsystemPressure (Ici 1) (hwxPotential m B s_hi) < 0).le
        (zero_lt_gaussSubsystemPressure_of_lt_hwxCritDim hm hB (by linarith) hgt)
  obtain ⟨δ₂, hδ₂, hB_hi⟩ := hhi_case
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun B hB hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith [hB_hi B hB (lt_of_lt_of_le hdist (min_le_right _ _))]⟩
  have hge : s_lo ≤ hwxCritDim m (Ici 1) B := by_contra fun hlt ↦ by
    push Not at hlt
    exact not_lt_of_ge (by
      rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs_lo_half, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]; exact hB_lo (lt_of_lt_of_le hdist (min_le_left _ _)) :
        0 < gaussSubsystemPressure (Ici 1) (hwxPotential m B s_lo)).le
      (gaussSubsystemPressure_lt_zero_of_hwxCritDim_lt hm hB hlt)
  linarith [le_max_right ((1 / 2 + s₀) / 2) (s₀ - ε / 2)]

/-- Right-hand limit `hwxCritDim m (Ici 1) B → 1` as `B → 1⁺` for `1 ≤ m`. -/
theorem tendsto_hwxCritDim_nhdsGT_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (hwxCritDim m (Ici 1)) (𝓝[>] 1) (𝓝 1) := by
  have hc : Tendsto (hwxCritDim m (Ici 1)) (𝓝[>] 1) (𝓝 (hwxCritDim m (Ici 1) 1)) :=
    (continuousOn_hwxCritDim hm 1 le_rfl).mono Ioi_subset_Ici_self
  rwa [hwxCritDim_one hm] at hc

/-- Asymptotic limit `hwxCritDim m (Ici 1) B → 1 / 2` as `B → ∞` for `1 ≤ m`. -/
theorem tendsto_hwxCritDim_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (hwxCritDim m (Ici 1)) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set s₁ := min 1 (1 / 2 + ε / 2); have hs₁_lo : 1 / 2 < s₁ := lt_min (by norm_num) (by linarith)
  refine ⟨max 1 (Real.exp ((basePressureReal s₁ + 1) / hwxFactor m s₁)), fun B hB ↦ ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hlogB : (basePressureReal s₁ + 1) / hwxFactor m s₁ ≤ Real.log B := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hB)
  have hle : hwxCritDim m (Ici 1) B ≤ s₁ := by_contra fun hgt ↦ by
    push Not at hgt
    exact not_lt_of_ge (by
      rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B hs₁_lo, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]
      linarith [(div_le_iff₀ (hwxFactor_pos hm (by linarith : 0 < s₁))).mp hlogB] :
        gaussSubsystemPressure (Ici 1) (hwxPotential m B s₁) < 0).le
      (zero_lt_gaussSubsystemPressure_of_lt_hwxCritDim hm hB1 (by linarith) hgt)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (one_half_lt_hwxCritDim hm hB1))]
  linarith [min_le_right (1 : ℝ) (1 / 2 + ε / 2)]

private lemma gaussSubsystemPressure_Icc_lt_top {m M : ℕ} (hM : 1 ≤ M) {B s : ℝ}
    (hB : 0 < B) (hs0 : 0 ≤ s) : gaussSubsystemPressure (Icc 1 M) (hwxPotential m B s) < ⊤ :=
  (pressure_bounds_of_hwxLevelSum_one_lt_top (A := Icc 1 M) (fun _ h ↦ h.1) ⟨1, le_rfl, hM⟩ hB hs0
    (by rw [hwxLevelSum_eq_wordSeq, tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)).2

/-- Finite-alphabet approximation: for `1 ≤ m` and `1 ≤ B`,
`hwxCritDim m (Icc 1 M) B → hwxCritDim m (Ici 1) B` as `M → ∞`. -/
theorem tendsto_hwxCritDim_Icc {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun M : ℕ ↦ hwxCritDim m (Icc 1 M) B) atTop (𝓝 (hwxCritDim m (Ici 1) B)) := by
  set s₀ := hwxCritDim m (Ici 1) B
  have hs₀_lo := one_half_lt_hwxCritDim hm hB; have hs₀_hi := hwxCritDim_le_one hm hB
  have hB0 : 0 < B := by linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  set s₁ := max (1 / 2 + (s₀ - 1 / 2) / 2) (s₀ - ε / 2)
  have hs₁_lt : s₁ < s₀ := max_lt (by linarith) (by linarith)
  have hs₁_nn : 0 ≤ s₁ := by linarith [le_max_left (1 / 2 + (s₀ - 1 / 2) / 2) (s₀ - ε / 2)]
  have hpos := zero_lt_gaussSubsystemPressure_of_lt_hwxCritDim hm hB hs₁_nn hs₁_lt
  rw [Ici_one_eq_setOf, ← gaussPressure_def,
    gaussPressure_eq_iSup_Icc (gaussCylinderVar_hwxPotential_one_lt_top m B s₁)
      (tendsto_gaussCylinderVar_hwxPotential m B s₁)] at hpos
  obtain ⟨M₀, hM₀_gt⟩ := lt_iSup_iff.mp hpos; obtain ⟨_, hM₀_pos⟩ := lt_iSup_iff.mp hM₀_gt
  refine ⟨max 1 M₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hsub : Icc (1 : ℕ) M ⊆ Ici 1 := fun _ h ↦ h.1
  have hneM : (Icc (1 : ℕ) M).Nonempty := ⟨1, le_rfl, hM1⟩
  have h1_mem :
      (1 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure (Icc 1 M) (hwxPotential m B s) ≤ 0} := by
    refine ⟨zero_le_one, (gaussSubsystemPressure_mono hsub _).trans ?_⟩
    rw [gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B (by norm_num), basePressureReal_one,
      hwxFactor_at_one hm, one_mul, zero_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [Real.log_nonneg hB]
  have hle_s₀ : hwxCritDim m (Icc 1 M) B ≤ s₀ := csInf_le ⟨0, fun _ hs ↦ hs.1⟩
    ⟨by linarith, (gaussSubsystemPressure_mono hsub _).trans
      (gaussSubsystemPressure_hwxCritDim_eq_zero hm hB).le⟩
  have hM_pos : 0 < gaussSubsystemPressure (Icc 1 M) (hwxPotential m B s₁) :=
    hM₀_pos.trans_le (gaussSubsystemPressure_mono
      (Icc_subset_Icc_right (le_trans (le_max_right _ _) hM)) _)
  have hs₁_le : s₁ ≤ hwxCritDim m (Icc 1 M) B := le_csInf ⟨1, h1_mem⟩ fun s hs ↦ by
    by_contra hlt; push Not at hlt
    have hfin1 := gaussSubsystemPressure_Icc_lt_top (m := m) hM1 hB0 hs₁_nn
    have hfin := gaussSubsystemPressure_Icc_lt_top (m := m) hM1 hB0 hs.1
    have hsubP := gaussSubsystemPressure_hwxPotential_real_sub_le (A := Icc 1 M) hsub hneM hB hs.1
      hlt.le (monoOn_hwxFactor_Icc hm ⟨hs.1, hlt.le.trans (hs₁_lt.le.trans hs₀_hi)⟩
        ⟨hs₁_nn, hs₁_lt.le.trans hs₀_hi⟩ hlt.le) hfin hfin1
    rw [← EReal.coe_toReal hfin1.ne
      (gaussSubsystemPressure_hwxPotential_ne_bot hsub hneM hB0 hs₁_nn),
      ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hM_pos
    have hs2 := hs.2
    rw [← EReal.coe_toReal hfin.ne (gaussSubsystemPressure_hwxPotential_ne_bot hsub hneM hB0 hs.1),
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hs2
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_s₀)]
  linarith [le_max_right (1 / 2 + (s₀ - 1 / 2) / 2) (s₀ - ε / 2)]

/-- For `1 ≤ m`, `2 ≤ M`, `1 < B`, `1 ≤ N`, and `0 ≤ s < hwxLevelDim m (Icc 1 M) B N`,
we have `1 < hwxLevelSum m (Icc 1 M) B s N`. -/
theorem one_lt_hwxLevelSum_of_lt_hwxLevelDim {m M N : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M) (hN : 1 ≤ N)
    {B s : ℝ} (hB : 1 < B) (hs0 : 0 ≤ s) (hs : s < hwxLevelDim m (Icc 1 M) B N) :
    1 < hwxLevelSum m (Icc 1 M) B s N := by
  have _hne : {t : ℝ | 0 ≤ t ∧ hwxLevelSum m (Icc 1 M) B t N ≤ 1}.Nonempty := by
    let t : ℝ := max 1 (Real.log ((M : ℝ) ^ N) / ((N : ℝ) * Real.log B) + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    refine ⟨t, by linarith, ?_⟩
    rw [hwxLevelSum_eq_wordSeq, tsum_fintype]
    have hsum : ∑ w : Fin N → Icc (1 : ℕ) M, ENNReal.ofReal
        ((cfDenSeq (wordSeq w) N : ℝ) ^ (-2 * t) * B ^ (-hwxFactor m t * (N : ℝ))) ≤
        ∑ _w : Fin N → Icc (1 : ℕ) M, ENNReal.ofReal (B ^ (-t * (N : ℝ))) :=
      Finset.sum_le_sum fun w _ ↦ ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast cfDenSeq_pos fun j _ _ ↦
            one_le_wordSeq (A := Icc 1 M) (fun _ h ↦ h.1) w j)
          (by linarith)) (Real.rpow_nonneg (by linarith) _)).trans (by
            rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hB.le
              (by nlinarith [le_hwxFactor_of_one_le hm ht1, Nat.cast_nonneg (α := ℝ) N]))
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin N → Icc (1 : ℕ) M) = M ^ N by
      simp [Fintype.card_fin, Nat.card_Icc], nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_pow,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log ((M : ℝ) ^ N) ≤ t * ((N : ℝ) * Real.log B) :=
      (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos hB))).mp
        (le_trans (by linarith) (le_max_right 1 _))
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by positivity : (0 : ℝ) < (M : ℝ) ^ N),
      ← Real.exp_add, Real.exp_le_one_iff]; linarith
  by_contra hle; push Not at hle
  exact not_le_of_gt hs
    (csInf_le ⟨0, fun _ (ht : 0 ≤ _ ∧ hwxLevelSum m (Icc 1 M) B _ N ≤ 1) ↦ ht.1⟩ ⟨hs0, hle⟩)

/-- Finite-level approximation on finite alphabets: for `1 ≤ m`, `2 ≤ M`, and `1 < B`,
`hwxLevelDim m (Icc 1 M) B N → hwxCritDim m (Icc 1 M) B` as `N → ∞`. -/
theorem tendsto_hwxLevelDim_Icc {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M) {B : ℝ} (hB : 1 < B) :
    Tendsto (hwxLevelDim m (Icc 1 M) B) atTop (𝓝 (hwxCritDim m (Icc 1 M) B)) := by
  have hsub : Icc (1 : ℕ) M ⊆ Ici 1 := fun _ h ↦ h.1
  have hne : (Icc (1 : ℕ) M).Nonempty := ⟨1, le_rfl, by omega⟩
  have hB0 : 0 < B := zero_lt_one.trans hB
  let P : ℝ → ℝ := fun s ↦ (gaussSubsystemPressure (Icc 1 M) (hwxPotential m B s)).toReal
  have hP_coe : ∀ {s}, 0 ≤ s →
      gaussSubsystemPressure (Icc 1 M) (hwxPotential m B s) = (P s : EReal) :=
    fun {s} hs0 ↦ (EReal.coe_toReal (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 hs0).ne
      (gaussSubsystemPressure_hwxPotential_ne_bot hsub hne hB0 hs0)).symm
  have hP1 : P 1 < 0 := by
    have hle := gaussSubsystemPressure_mono hsub (hwxPotential m B 1)
    rw [hP_coe zero_le_one, gaussSubsystemPressure_hwxPotential_Ici_eq_coe m B (by norm_num),
      basePressureReal_one, hwxFactor_at_one hm, one_mul, zero_sub, EReal.coe_le_coe_iff] at hle
    linarith [Real.log_pos hB]
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ gaussSubsystemPressure (Icc 1 M) (hwxPotential m B s) ≤ 0}
  have h1S : (1 : ℝ) ∈ S :=
    ⟨zero_le_one, by rw [hP_coe zero_le_one, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hP1.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  let sM : ℝ := hwxCritDim m (Icc 1 M) B
  have hsM_eq : sM = sInf S := rfl
  have hsM_le1 : sM ≤ 1 := csInf_le hS_bdd h1S; have hsM_nn : 0 ≤ sM :=
    le_csInf ⟨1, h1S⟩ fun _ h ↦ h.1
  have hP_sub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a ≤ b → P b ≤ P a - (b - a) * Real.log 2 :=
    fun {a b} ha hb hab ↦ gaussSubsystemPressure_hwxPotential_real_sub_le (A := Icc 1 M) hsub hne
      hB.le ha hab (monoOn_hwxFactor_Icc hm ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab)
      (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 ha)
      (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 (ha.trans hab))
  rw [Metric.tendsto_atTop]; intro ε hε
  let s₂ : ℝ := min 1 (sM + ε / 2); have hs₂_nn : 0 ≤ s₂ := le_min zero_le_one (by linarith)
  have hP_s₂ : P s₂ < 0 := by
    by_cases hlt : sM < 1
    · obtain ⟨t, htS, hts₂⟩ :=
        (csInf_lt_iff hS_bdd ⟨1, h1S⟩).mp (lt_min hlt (by linarith) : sM < s₂)
      have ht0 : P t ≤ 0 := by
        have h := htS.2; rwa [hP_coe htS.1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
      nlinarith [hP_sub htS.1 (min_le_left _ _) hts₂.le, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · rw [show s₂ = 1 from min_eq_left (by linarith)]; exact hP1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_log_hwxLevelSum_toReal (m := m) hsub hne hB0 hs₂_nn
      (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 hs₂_nn)).eventually (gt_mem_nhds hP_s₂))
  have hL₂ : ∀ N ≥ max 1 N₂, hwxLevelSum m (Icc 1 M) B s₂ N ≤ 1 := fun N hN ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := le_trans (le_max_left _ _) hN; omega)
    have hfp := hwxLevelSum_fin_pos (m := m) hsub hne hB0 hs₂_nn
      (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 hs₂_nn) N
    rw [← ENNReal.ofReal_toReal hfp.1, ← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    have := Real.exp_le_exp.mpr
      (by linarith [(div_lt_iff₀ hNpos).mp (hN₂ N (le_trans (le_max_right _ _) hN))] :
        Real.log (hwxLevelSum m (Icc 1 M) B s₂ N).toReal ≤ 0)
    rwa [Real.exp_log hfp.2, Real.exp_zero] at this
  have hlo_ev : ∃ N₁ : ℕ, ∀ N ≥ N₁, sM - ε < hwxLevelDim m (Icc 1 M) B N := by
    by_cases hsM_pos : sM ≤ ε / 2
    · refine ⟨1, fun N _ ↦ ?_⟩
      have hnn : 0 ≤ hwxLevelDim m (Icc 1 M) B N := by
        rw [hwxLevelDim_def]
        by_cases hneL : {t : ℝ | 0 ≤ t ∧ hwxLevelSum m (Icc 1 M) B t N ≤ 1}.Nonempty
        · exact le_csInf hneL fun _ ht ↦ ht.1
        · simp [Set.not_nonempty_iff_eq_empty.mp hneL]
      linarith
    · push Not at hsM_pos; set s₁ : ℝ := sM - ε / 2 with hs₁_def
      have hs₁_nn : 0 ≤ s₁ := by linarith
      have hP_s₁ : 0 < P s₁ := by_contra fun hle ↦ by
        push Not at hle
        exact not_lt_of_ge (csInf_le hS_bdd
          ⟨hs₁_nn, by rw [hP_coe hs₁_nn, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hle⟩)
          (by linarith)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((tendsto_log_hwxLevelSum_toReal (m := m) hsub hne hB0 hs₁_nn
          (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 hs₁_nn)).eventually (lt_mem_nhds hP_s₁))
      refine ⟨max (max 1 N₂) N₁, fun N hN ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr
        (by have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN); omega)
      have hfp₁ := hwxLevelSum_fin_pos (m := m) hsub hne hB0 hs₁_nn
        (gaussSubsystemPressure_Icc_lt_top (by omega) hB0 hs₁_nn) N
      have hL₁ : 1 < hwxLevelSum m (Icc 1 M) B s₁ N := by
        rw [← ENNReal.ofReal_toReal hfp₁.1, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff hfp₁.2]
        have := Real.exp_lt_exp.mpr
          (by linarith [(lt_div_iff₀ hNpos).mp (hN₁ N (le_trans (le_max_right _ _) hN))] :
            0 < Real.log (hwxLevelSum m (Icc 1 M) B s₁ N).toReal)
        rwa [Real.exp_log hfp₁.2, Real.exp_zero] at this
      have hge : s₁ ≤ hwxLevelDim m (Icc 1 M) B N :=
        le_csInf ⟨s₂, hs₂_nn, hL₂ N (le_trans (le_max_left _ _) hN)⟩ fun t ht ↦ by
          by_contra hlt; push Not at hlt
          refine not_lt_of_ge ht.2 (hL₁.trans_le ?_)
          rw [hwxLevelSum_eq_wordSeq, hwxLevelSum_eq_wordSeq]
          refine tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal <| mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq hsub w j) (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hB.le (by
              nlinarith [monoOn_hwxFactor_Icc hm ⟨ht.1, by linarith⟩ ⟨by linarith, by linarith⟩
                hlt.le, Nat.cast_nonneg (α := ℝ) N]))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      linarith
  obtain ⟨N₁, hN₁⟩ := hlo_ev
  refine ⟨max (max 1 N₂) N₁, fun N hN ↦ ?_⟩
  have hle : hwxLevelDim m (Icc 1 M) B N ≤ s₂ :=
    csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hs₂_nn, hL₂ N (le_trans (le_max_left _ _) hN)⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₁ N (le_trans (le_max_right _ _) hN)],
    by linarith [min_le_right (1 : ℝ) (sM + ε / 2)]⟩

end CriticalDimension

/-! ### Concrete Witnesses -/

section Witnesses

/-- Concrete exponent witness at `m = 2, s = 1 / 2`: `hwxFactor 2 (1 / 2) = 1 / 4`,
`hwxBeta 2 (1 / 2) 1 = 1 / 2`, `hwxBeta 2 (1 / 2) 2 = 1`, and
`hwxDelta 2 (1 / 2) 1 + hwxDelta 2 (1 / 2) 2 = 1`. -/
theorem hwxFactor_two_half_witness :
    hwxFactor 2 (1 / 2) = 1 / 4 ∧ hwxBeta 2 (1 / 2) 1 = 1 / 2 ∧
      hwxBeta 2 (1 / 2) 2 = 1 ∧ hwxDelta 2 (1 / 2) 1 + hwxDelta 2 (1 / 2) 2 = 1 := by
  have hf : hwxFactor 2 (1 / 2) = 1 / 4 := by rw [hwxFactor_at_half (m := 2) (by omega)]; norm_num
  refine ⟨hf, by rw [hwxBeta_def, hf]; norm_num, hwxBeta_self (by omega) (by norm_num), ?_⟩
  simpa [Finset.sum_Icc_succ_top] using sum_hwxDelta (m := 2) (by omega) (s := 1 / 2) (by norm_num)

/-- Concrete critical-dimension witness at `B = 1`: `hwxCritDim 2 (Ici 1) 1 = 1` and
`gaussSubsystemPressure (Ici 1) (hwxPotential 2 1 1) = 0`. -/
theorem hwxCritDim_one_witness :
    hwxCritDim 2 (Ici 1) 1 = 1 ∧ gaussSubsystemPressure (Ici 1) (hwxPotential 2 1 1) = 0 :=
  ⟨hwxCritDim_one (m := 2) (by omega),
    by simpa [hwxCritDim_one (m := 2) (by omega)] using
      gaussSubsystemPressure_hwxCritDim_eq_zero (m := 2) (by omega) le_rfl⟩

end Witnesses

end GenContFract
