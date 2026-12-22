module

public import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt

/-!
# Discrete Reverse Hölder Classes, Gehring Self-Improvement, and `Aₚ` Open-Endedness

Foundational theory of the discrete Reverse Hölder weight classes `RH_r(ℤ)` (`1 < r < ∞`):
local functionals, `ℝ≥0∞`-valued characteristics and real norms, basic API and constant /
exponential witnesses, monotonicity in the exponent `r`, relative subset weight bounds, the
discrete Gehring self-improvement theorem (`A_∞(ℤ) → ∃ r > 1, RH_r(ℤ)`) via a finite binary-tree
Calderón–Zygmund stopping-time decomposition, and open-endedness of discrete Muckenhoupt classes
(`Aₚ(ℤ) → ∃ ε > 0, A_{p - ε}(ℤ)` for `1 < p`).

## Main declarations

* `MeasureTheory.discreteRHTerm`, `MeasureTheory.discreteRHChar`, `MeasureTheory.discreteRHNorm`,
  `MeasureTheory.IsDiscreteRH`: local Reverse Hölder functional, `ℝ≥0∞` characteristic, real norm,
  and class predicate `RH_r(ℤ)`, with complete `_def`/`_iff` API, constant witnesses
  (`MeasureTheory.isDiscreteRH_const`, `MeasureTheory.isDiscreteRH_const_one`), and exponential
  non-membership witness (`MeasureTheory.not_isDiscreteRH_two_zpow`).
* `MeasureTheory.discreteRHChar_le_of_le`, `MeasureTheory.discreteRHNorm_le_of_le`,
  `MeasureTheory.IsDiscreteRH.mono`: monotonicity `RH_s(ℤ) ⊆ RH_r(ℤ)` for `1 < r ≤ s`.
* `MeasureTheory.IsDiscreteRH.weightSum_div_le`: relative subset weight bound
  `ω(S) / ω(J) ≤ [ω]_{RH_r} (|S| / |J|)^{1 - 1/r}` for `S ⊆ J`.
* `MeasureTheory.IsDiscreteAInfty.exists_isDiscreteRH`: discrete Gehring self-improvement
  (`ω ∈ A_∞(ℤ) → ∃ r > 1, ω ∈ RH_r(ℤ)`).
* `MeasureTheory.IsDiscreteAp.exists_lt`: open-endedness of discrete Muckenhoupt classes
  (`1 < p → ω ∈ Aₚ(ℤ) → ∃ ε > 0, 1 < p - ε ∧ ω ∈ A_{p - ε}(ℤ)`).

## References

* Xuebing Hao, Shuai Yang, Baode Li, *The Hardy-Littlewood Maximal Operator on Discrete Weighted
  Morrey Spaces*, arXiv:2309.00804 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Discrete Reverse Hölder Class `RH_r(ℤ)` -/

/-- Local discrete Reverse Hölder functional on `J : Finset ℤ` in `ℝ≥0∞`:
`|J|^{1 - 1/r} (∑_{k ∈ J} ω(k)^r)^{1/r} / (∑_{k ∈ J} ω(k))`. -/
noncomputable def discreteRHTerm (r : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (((J.card : ℝ) ^ (1 - 1 / r) * (∑ k ∈ J, (ω k) ^ r) ^ (1 / r)) / discreteWeightSum ω J)

/-- The `ℝ≥0∞`-valued discrete Reverse Hölder `RH_r(ℤ)` characteristic. -/
noncomputable def discreteRHChar (r : ℝ) (ω : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteRHTerm r ω J

/-- The real-valued discrete Reverse Hölder `RH_r(ℤ)` norm `(discreteRHChar r ω).toReal`. -/
noncomputable def discreteRHNorm (r : ℝ) (ω : ℤ → ℝ) : ℝ :=
  (discreteRHChar r ω).toReal

/-- Discrete Reverse Hölder class `RH_r(ℤ)` (`1 < r < ∞`): strictly positive weight with finite
Reverse Hölder characteristic. -/
def IsDiscreteRH (r : ℝ) (ω : ℤ → ℝ) : Prop :=
  IsDiscreteWeight ω ∧ 1 < r ∧ discreteRHChar r ω < ⊤

section DiscreteRHAPI
variable {r : ℝ} {ω : ℤ → ℝ}

theorem discreteRHTerm_def (r : ℝ) (ω : ℤ → ℝ) (J : Finset ℤ) :
    discreteRHTerm r ω J = ENNReal.ofReal (((J.card : ℝ) ^ (1 - 1 / r) *
      (∑ k ∈ J, (ω k) ^ r) ^ (1 / r)) / discreteWeightSum ω J) := rfl

theorem discreteRHChar_def (r : ℝ) (ω : ℤ → ℝ) :
    discreteRHChar r ω = ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), discreteRHTerm r ω J := rfl

theorem discreteRHNorm_def (r : ℝ) (ω : ℤ → ℝ) :
    discreteRHNorm r ω = (discreteRHChar r ω).toReal := rfl

@[simp, grind =] theorem isDiscreteRH_iff :
    IsDiscreteRH r ω ↔ IsDiscreteWeight ω ∧ 1 < r ∧ discreteRHChar r ω < ⊤ := Iff.rfl

theorem IsDiscreteRH.isDiscreteWeight (hω : IsDiscreteRH r ω) : IsDiscreteWeight ω := hω.1

theorem IsDiscreteRH.one_lt (hω : IsDiscreteRH r ω) : 1 < r := hω.2.1

theorem IsDiscreteRH.char_lt_top (hω : IsDiscreteRH r ω) : discreteRHChar r ω < ⊤ := hω.2.2

theorem discreteRHChar_le_iff {C : ℝ≥0∞} :
    discreteRHChar r ω ≤ C ↔ ∀ J : Finset ℤ, IsDiscreteInterval J → discreteRHTerm r ω J ≤ C := by
  rw [discreteRHChar_def]; simp only [iSup_le_iff]

/-- Equivalent average-ratio form of the local discrete Reverse Hölder quantity. -/
theorem discreteRHTerm_eq_div_avg (hr : 0 < r) (hω : IsDiscreteWeight ω) {J : Finset ℤ}
    (hJ : J.Nonempty) :
    discreteRHTerm r ω J = ENNReal.ofReal
      (((∑ k ∈ J, (ω k) ^ r) / (J.card : ℝ)) ^ (1 / r) /
        (discreteWeightSum ω J / (J.card : ℝ))) := by
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) r
  have hW : 0 < discreteWeightSum ω J := hω.discreteWeightSum_pos hJ
  have hpow : (J.card : ℝ) ^ ((r - 1) / r) * (J.card : ℝ) ^ (1 / r) = (J.card : ℝ) := by
    rw [← Real.rpow_add hcard, show (r - 1) / r + 1 / r = 1 by field_simp; ring, Real.rpow_one]
  rw [discreteRHTerm_def, Real.div_rpow hS hcard.le]
  congr 1
  have h1 : (J.card : ℝ) ^ (1 / r) ≠ 0 := (Real.rpow_pos_of_pos hcard _).ne'
  have h2 : (J.card : ℝ) ≠ 0 := hcard.ne'
  have h3 : discreteWeightSum ω J ≠ 0 := hW.ne'
  field_simp
  calc (J.card : ℝ) ^ ((r - 1) / r) * (∑ k ∈ J, (ω k) ^ r) ^ (1 / r) * (J.card : ℝ) ^ (1 / r)
      = (∑ k ∈ J, (ω k) ^ r) ^ (1 / r) *
          ((J.card : ℝ) ^ ((r - 1) / r) * (J.card : ℝ) ^ (1 / r)) := by ring
    _ = (∑ k ∈ J, (ω k) ^ r) ^ (1 / r) * (J.card : ℝ) := by rw [hpow]

/-- At the endpoint `r = 1`, every local Reverse Hölder functional equals `1`. -/
@[simp] theorem discreteRHTerm_one (hω : IsDiscreteWeight ω) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteRHTerm 1 ω J = 1 := by
  have hW : 0 < discreteWeightSum ω J := hω.discreteWeightSum_pos hJ
  rw [discreteRHTerm_def]
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, ← discreteWeightSum_def,
    div_self hW.ne', ENNReal.ofReal_one]

/-- At the endpoint `r = 1`, the Reverse Hölder characteristic of any positive weight equals `1`. -/
@[simp] theorem discreteRHChar_one (hω : IsDiscreteWeight ω) : discreteRHChar 1 ω = 1 := by
  refine le_antisymm (discreteRHChar_le_iff.mpr fun J hJ ↦ (discreteRHTerm_one hω hJ.nonempty).le)
    ?_
  rw [← discreteRHTerm_one hω (Finset.singleton_nonempty (0 : ℤ))]
  exact discreteRHChar_le_iff.mp (le_refl _) {0} (isDiscreteInterval_singleton 0)

/-- For `1 ≤ r`, any positive discrete weight, and nonempty `J`, `1 ≤ discreteRHTerm r ω J`. -/
theorem one_le_discreteRHTerm (hr : 1 ≤ r) (hω : IsDiscreteWeight ω) {J : Finset ℤ}
    (hJ : J.Nonempty) : 1 ≤ discreteRHTerm r ω J := by
  rcases eq_or_lt_of_le hr with rfl | hr'
  · rw [discreteRHTerm_one hω hJ]
  · have hW : 0 < discreteWeightSum ω J := hω.discreteWeightSum_pos hJ
    have hhol := sum_abs_mul_weight_le_rpow_mul_weightSum hr' (ω := fun _ ↦ (1 : ℝ)) (J := J)
      (fun _ _ ↦ zero_le_one) ω
    simp only [mul_one, discreteWeightSum_const_one] at hhol
    have hsum1 : ∑ k ∈ J, |ω k| = discreteWeightSum ω J :=
      Finset.sum_congr rfl fun k _ ↦ abs_of_pos (hω.pos k)
    have hsum2 : ∑ k ∈ J, |ω k| ^ r = ∑ k ∈ J, (ω k) ^ r :=
      Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_pos (hω.pos k)]
    rw [hsum1, hsum2, mul_comm] at hhol
    rw [discreteRHTerm_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hW).mpr hhol)

/-- Every positive discrete weight satisfies `1 ≤ discreteRHChar r ω` for all `1 ≤ r`. -/
theorem one_le_discreteRHChar (hr : 1 ≤ r) (hω : IsDiscreteWeight ω) :
    1 ≤ discreteRHChar r ω :=
  (one_le_discreteRHTerm hr hω (Finset.singleton_nonempty 0)).trans
    (discreteRHChar_le_iff.mp (le_refl _) {0} (isDiscreteInterval_singleton 0))

/-- Every `RH_r(ℤ)` weight satisfies `1 ≤ discreteRHNorm r ω`. -/
theorem one_le_discreteRHNorm (hω : IsDiscreteRH r ω) : 1 ≤ discreteRHNorm r ω := by
  simpa [discreteRHNorm_def] using
    ENNReal.toReal_mono hω.char_lt_top.ne (one_le_discreteRHChar hω.one_lt.le hω.isDiscreteWeight)

/-- Sum-form Reverse Hölder inequality on any discrete interval `J ⊂ ℤ`. -/
theorem IsDiscreteRH.rpow_sum_le (hω : IsDiscreteRH r ω) {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) :
    (J.card : ℝ) ^ (1 - 1 / r) * (∑ k ∈ J, (ω k) ^ r) ^ (1 / r) ≤
      discreteRHNorm r ω * discreteWeightSum ω J := by
  have hW : 0 < discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isDiscreteWeight.nonneg k) r
  have h := ENNReal.toReal_mono hω.char_lt_top.ne
    (discreteRHChar_le_iff.mp (le_refl (discreteRHChar r ω)) J hJ)
  rw [discreteRHTerm_def, ENNReal.toReal_ofReal (by positivity), ← discreteRHNorm_def] at h
  exact (div_le_iff₀ hW).mp h

/-- Average-form Reverse Hölder inequality on any discrete interval `J ⊂ ℤ`:
`(|J|⁻¹ ∑_{k ∈ J} ω(k)^r)^{1/r} ≤ [ω]_{RH_r} · (|J|⁻¹ ∑_{k ∈ J} ω(k))`. -/
theorem IsDiscreteRH.rpow_avg_le (hω : IsDiscreteRH r ω) {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) :
    ((∑ k ∈ J, (ω k) ^ r) / (J.card : ℝ)) ^ (1 / r) ≤
      discreteRHNorm r ω * (discreteWeightSum ω J / (J.card : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans hω.one_lt
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hW : 0 < discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isDiscreteWeight.nonneg k) r
  have h := ENNReal.toReal_mono hω.char_lt_top.ne
    (discreteRHChar_le_iff.mp (le_refl (discreteRHChar r ω)) J hJ)
  rw [discreteRHTerm_eq_div_avg hr0 hω.isDiscreteWeight hJ.nonempty,
    ENNReal.toReal_ofReal (by positivity), ← discreteRHNorm_def] at h
  exact (div_le_iff₀ (div_pos hW hcard)).mp h

/-- Every positive constant weight has `RH_r(ℤ)` characteristic equal to `1` for `1 ≤ r`. -/
theorem discreteRHChar_const (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    discreteRHChar r (fun _ ↦ c) = 1 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  refine le_antisymm (discreteRHChar_le_iff.mpr fun J hJ ↦ ?_)
    (one_le_discreteRHChar hr fun _ ↦ hc)
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  rw [discreteRHTerm_eq_div_avg hr0 (fun _ ↦ hc) hJ.nonempty, discreteWeightSum_def]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard.ne']
  rw [← Real.rpow_mul hc.le, mul_one_div_cancel hr0.ne', Real.rpow_one, div_self hc.ne',
    ENNReal.ofReal_one]

/-- Non-vacuity witness: every positive constant weight belongs to `RH_r(ℤ)` for `1 < r`. -/
theorem isDiscreteRH_const (hr : 1 < r) {c : ℝ} (hc : 0 < c) : IsDiscreteRH r (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, hr, by rw [discreteRHChar_const hr.le hc]; exact ENNReal.one_lt_top⟩

/-- Non-vacuity witness: the constant-`1` weight belongs to `RH_r(ℤ)` for every `1 < r`. -/
theorem isDiscreteRH_const_one (hr : 1 < r) : IsDiscreteRH r (fun _ : ℤ ↦ (1 : ℝ)) :=
  isDiscreteRH_const hr zero_lt_one

/-- Non-tautology witness: the exponential weight `k ↦ 2^k` does not belong to `RH_r(ℤ)` for any
`1 < r`. -/
theorem not_isDiscreteRH_two_zpow {r : ℝ} (hr : 1 < r) :
    ¬ IsDiscreteRH r (fun k : ℤ ↦ (2 : ℝ) ^ k) := by
  intro hRH
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hα : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hr0).mpr hr)
  set C : ℝ := discreteRHNorm r (fun k : ℤ ↦ (2 : ℝ) ^ k)
  have hC : 1 ≤ C := one_le_discreteRHNorm hRH
  have h2C : 0 < 2 * C := by linarith
  set n : ℕ := ⌈(2 * C) ^ (1 / (1 - 1 / r))⌉₊
  have hn_gt : (2 * C) ^ (1 / (1 - 1 / r)) < (n : ℝ) + 1 :=
    (Nat.le_ceil _).trans_lt (lt_add_one (n : ℝ))
  have hpow_gt : 2 * C < ((n : ℝ) + 1) ^ (1 - 1 / r) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg h2C.le _) hn_gt hα
    rwa [← Real.rpow_mul h2C.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hlt
  let J : Finset ℤ := Finset.Icc (0 : ℤ) (n : ℤ)
  have hJ : IsDiscreteInterval J := isDiscreteInterval_Icc (Int.natCast_nonneg n)
  have hcard : (J.card : ℝ) = (n : ℝ) + 1 := by
    rw [Int.card_Icc, sub_zero]; exact_mod_cast Int.toNat_natCast (n + 1)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
  have hsum_r_ge : (2 : ℝ) ^ n ≤ (∑ k ∈ J, ((2 : ℝ) ^ k) ^ r) ^ (1 / r) := by
    have hsingle : ((2 : ℝ) ^ n) ^ r ≤ ∑ k ∈ J, ((2 : ℝ) ^ k) ^ r := by
      have hmem : (n : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨Int.natCast_nonneg n, le_rfl⟩
      simpa [zpow_natCast] using Finset.single_le_sum (f := fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ r)
        (fun k _ ↦ Real.rpow_nonneg (zpow_nonneg zero_le_two k) r) hmem
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg h2n_pos.le r) hsingle (one_div_nonneg.mpr hr0.le)
    rwa [← Real.rpow_mul h2n_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one] at hp
  have hsum_w_lt : discreteWeightSum (fun k : ℤ ↦ (2 : ℝ) ^ k) J < 2 * (2 : ℝ) ^ n := by
    have hbij : discreteWeightSum (fun k : ℤ ↦ (2 : ℝ) ^ k) J =
        ∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ m := by
      rw [discreteWeightSum_def]
      refine Finset.sum_bij (fun k _ ↦ k.toNat) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun m hm ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hm
        exact ⟨(m : ℤ), Finset.mem_Icc.mpr ⟨Int.natCast_nonneg m, by omega⟩, Int.toNat_natCast m⟩
      · rw [Finset.mem_Icc] at hk
        have hkeq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk.1
        conv_lhs => rw [← hkeq]
        exact zpow_natCast (2 : ℝ) k.toNat
    rw [hbij, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    rw [pow_succ']; linarith
  have hbd := hRH.rpow_sum_le hJ
  rw [hcard] at hbd
  have h1 : ((n : ℝ) + 1) ^ (1 - 1 / r) * (2 : ℝ) ^ n ≤ C * (2 * (2 : ℝ) ^ n) :=
    (mul_le_mul_of_nonneg_left hsum_r_ge (Real.rpow_nonneg (by positivity) _)).trans
      (hbd.trans (mul_le_mul_of_nonneg_left hsum_w_lt.le (by linarith)))
  have h2 : ((n : ℝ) + 1) ^ (1 - 1 / r) ≤ 2 * C :=
    le_of_mul_le_mul_right (by linarith) h2n_pos
  linarith

end DiscreteRHAPI

/-! ### 2. Monotonicity of `RH_r(ℤ)` and Relative Subset Weight Bounds -/

/-- Monotonicity of the local discrete Reverse Hölder functional in `r`: for `1 ≤ r ≤ s`,
`discreteRHTerm r ω J ≤ discreteRHTerm s ω J`. -/
theorem discreteRHTerm_le_of_le {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) {r s : ℝ} (hr : 1 ≤ r)
    (hrs : r ≤ s) {J : Finset ℤ} (hJ : J.Nonempty) :
    discreteRHTerm r ω J ≤ discreteRHTerm s ω J := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs0 : 0 < s := hr0.trans hlt
  have hq : 1 < s / r := (one_lt_div hr0).mpr hlt
  have hcard : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hW : 0 < discreteWeightSum ω J := hω.discreteWeightSum_pos hJ
  have hhol := sum_abs_mul_weight_le_rpow_mul_weightSum hq (ω := fun _ ↦ (1 : ℝ)) (J := J)
    (fun _ _ ↦ zero_le_one) (fun k ↦ (ω k) ^ r)
  simp only [mul_one, discreteWeightSum_const_one] at hhol
  have hsum1 : ∑ k ∈ J, |(ω k) ^ r| = ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_pos (Real.rpow_pos_of_pos (hω.pos k) r)
  have hsum2 : ∑ k ∈ J, |(ω k) ^ r| ^ (s / r) = ∑ k ∈ J, (ω k) ^ s :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (hω.pos k) r), ← Real.rpow_mul (hω.nonneg k),
        mul_div_cancel₀ s hr0.ne']
  rw [hsum1, hsum2] at hhol
  have hSr : 0 ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) r
  have hSs : 0 ≤ ∑ k ∈ J, (ω k) ^ s :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) s
  have hpow := Real.rpow_le_rpow hSr hhol (one_div_nonneg.mpr hr0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hSs _) (Real.rpow_nonneg hcard.le _),
    ← Real.rpow_mul hSs, ← Real.rpow_mul hcard.le,
    show 1 / (s / r) * (1 / r) = 1 / s by field_simp,
    show (1 - 1 / (s / r)) * (1 / r) = 1 / r - 1 / s by field_simp] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hcard.le (1 - 1 / r))
  have hcard_exp :
      (J.card : ℝ) ^ (1 - 1 / r) * ((∑ k ∈ J, (ω k) ^ s) ^ (1 / s) *
        (J.card : ℝ) ^ (1 / r - 1 / s)) =
      (J.card : ℝ) ^ (1 - 1 / s) * (∑ k ∈ J, (ω k) ^ s) ^ (1 / s) := by
    rw [mul_left_comm, ← Real.rpow_add hcard,
      show 1 - 1 / r + (1 / r - 1 / s) = 1 - 1 / s by ring, mul_comm]
  rw [hcard_exp] at hmul
  rw [discreteRHTerm_def, discreteRHTerm_def]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmul hW.le)

/-- Monotonicity of the discrete Reverse Hölder characteristic: `[ω]_{RH_r} ≤ [ω]_{RH_s}` for
`1 ≤ r ≤ s`. -/
theorem discreteRHChar_le_of_le {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) {r s : ℝ} (hr : 1 ≤ r)
    (hrs : r ≤ s) : discreteRHChar r ω ≤ discreteRHChar s ω :=
  discreteRHChar_le_iff.mpr fun J hJ ↦
    (discreteRHTerm_le_of_le hω hr hrs hJ.nonempty).trans
      (discreteRHChar_le_iff.mp (le_refl _) J hJ)

/-- Monotonicity of the real discrete Reverse Hölder norm for `1 ≤ r ≤ s`. -/
theorem discreteRHNorm_le_of_le {r s : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteRH s ω) (hr : 1 ≤ r)
    (hrs : r ≤ s) : discreteRHNorm r ω ≤ discreteRHNorm s ω :=
  ENNReal.toReal_mono hω.char_lt_top.ne (discreteRHChar_le_of_le hω.isDiscreteWeight hr hrs)

/-- Monotonicity of the discrete Reverse Hölder classes: `RH_s(ℤ) ⊆ RH_r(ℤ)` for `1 < r ≤ s`. -/
theorem IsDiscreteRH.mono {r s : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteRH s ω) (hr : 1 < r)
    (hrs : r ≤ s) : IsDiscreteRH r ω :=
  ⟨hω.isDiscreteWeight, hr,
    (discreteRHChar_le_of_le hω.isDiscreteWeight hr.le hrs).trans_lt hω.char_lt_top⟩

/-- Relative subset weight bound from `RH_r(ℤ)`: for every discrete interval `J ⊂ ℤ` and every
subset `S ⊆ J`, `ω(S) / ω(J) ≤ [ω]_{RH_r} (|S| / |J|)^{1 - 1/r}`. -/
theorem IsDiscreteRH.weightSum_div_le {r : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteRH r ω)
    {J S : Finset ℤ} (hJ : IsDiscreteInterval J) (hSJ : S ⊆ J) :
    discreteWeightSum ω S / discreteWeightSum ω J ≤
      discreteRHNorm r ω * ((S.card : ℝ) / (J.card : ℝ)) ^ (1 - 1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hω.one_lt
  have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hWJ : 0 < discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  have hhol := sum_abs_mul_weight_le_rpow_mul_weightSum hω.one_lt (ω := fun _ ↦ (1 : ℝ)) (J := S)
    (fun _ _ ↦ zero_le_one) ω
  simp only [mul_one, discreteWeightSum_const_one] at hhol
  have hsum1 : ∑ k ∈ S, |ω k| = discreteWeightSum ω S :=
    Finset.sum_congr rfl fun k _ ↦ abs_of_pos (hω.isDiscreteWeight.pos k)
  have hsum2 : ∑ k ∈ S, |ω k| ^ r = ∑ k ∈ S, (ω k) ^ r :=
    Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_pos (hω.isDiscreteWeight.pos k)]
  rw [hsum1, hsum2] at hhol
  have hsub_sum : ∑ k ∈ S, (ω k) ^ r ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hSJ fun k _ _ ↦
      Real.rpow_nonneg (hω.isDiscreteWeight.nonneg k) r
  have hpow_sub : (∑ k ∈ S, (ω k) ^ r) ^ (1 / r) ≤ (∑ k ∈ J, (ω k) ^ r) ^ (1 / r) :=
    Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isDiscreteWeight.nonneg k) r)
      hsub_sum (one_div_nonneg.mpr hr0.le)
  have hrh : (∑ k ∈ J, (ω k) ^ r) ^ (1 / r) ≤
      discreteRHNorm r ω * discreteWeightSum ω J / (J.card : ℝ) ^ (1 - 1 / r) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hcardJ _), mul_comm]
    exact hω.rpow_sum_le hJ
  have hS_bd : discreteWeightSum ω S ≤
      (discreteRHNorm r ω * discreteWeightSum ω J / (J.card : ℝ) ^ (1 - 1 / r)) *
        (S.card : ℝ) ^ (1 - 1 / r) :=
    hhol.trans (mul_le_mul_of_nonneg_right (hpow_sub.trans hrh)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [div_le_iff₀ hWJ, Real.div_rpow (Nat.cast_nonneg _) hcardJ.le]
  refine hS_bd.trans_eq ?_
  have hJpow_ne : (J.card : ℝ) ^ (1 - 1 / r) ≠ 0 := (Real.rpow_pos_of_pos hcardJ _).ne'
  field_simp

/-! ### 3. Discrete Gehring Self-Improvement (`A_∞(ℤ) → ∃ r > 1, RH_r(ℤ)`) -/

/-- Subset weight decay for `ω ∈ Aₚ(ℤ)` (`1 < p`): if `E ⊆ I` has `|E| ≤ (1 / 2) |I|`, then
`ω(E) ≤ (1 - (1 / 2)^p / [ω]_{Aₚ}) ω(I)`. -/
private lemma discreteWeightSum_subset_le_of_card_le_half {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ}
    (hω : IsDiscreteAp p ω) {I E : Finset ℤ} (hI : IsDiscreteInterval I) (hEI : E ⊆ I)
    (hcardE : (E.card : ℝ) ≤ (1 / 2 : ℝ) * (I.card : ℝ)) :
    discreteWeightSum ω E ≤
      (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω) * discreteWeightSum ω I := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcardI : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hWI : 0 < discreteWeightSum ω I := hω.isDiscreteWeight.discreteWeightSum_pos hI.nonempty
  have hK : 1 ≤ discreteApNorm p ω := one_le_discreteApNorm hω
  have hK0 : 0 < discreteApNorm p ω := zero_lt_one.trans_le hK
  let F : Finset ℤ := I \ E
  have hWF_add : discreteWeightSum ω E + discreteWeightSum ω F = discreteWeightSum ω I := by
    rw [discreteWeightSum_def, discreteWeightSum_def, discreteWeightSum_def, add_comm]
    exact Finset.sum_sdiff hEI
  have hcardF_add : (E.card : ℝ) + (F.card : ℝ) = (I.card : ℝ) := by
    have hnat : F.card + E.card = I.card := Finset.card_sdiff_add_card_eq_card hEI
    have hcast : (F.card : ℝ) + (E.card : ℝ) = (I.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hcardF_ge : (1 / 2 : ℝ) ≤ (F.card : ℝ) / (I.card : ℝ) := by
    rw [le_div_iff₀ hcardI]; linarith
  let x : ℤ → ℝ := fun k ↦ if k ∈ F then 1 else 0
  have havg := avg_abs_le_apNorm_rpow_mul_weighted_avg hp hω hI x
  have hsum1 : ∑ k ∈ I, |x k| = (F.card : ℝ) := by
    have h1 : ∑ k ∈ I, |x k| = ∑ k ∈ I, if k ∈ F then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [x]; split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset]
    simp [F]
  have hsum2 : ∑ k ∈ I, |x k| ^ p * ω k = discreteWeightSum ω F := by
    have h2 : ∑ k ∈ I, |x k| ^ p * ω k = ∑ k ∈ I, if k ∈ F then ω k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [x]; split_ifs <;> simp [Real.zero_rpow hp0.ne']
    rw [h2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset,
      discreteWeightSum_def]
  rw [hsum1, hsum2] at havg
  have hdiv_nonneg : 0 ≤ discreteWeightSum ω F / discreteWeightSum ω I :=
    div_nonneg (hω.isDiscreteWeight.discreteWeightSum_nonneg F) hWI.le
  have hpow := Real.rpow_le_rpow (by positivity) havg hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hK0.le _) (Real.rpow_nonneg hdiv_nonneg _),
    ← Real.rpow_mul hK0.le, ← Real.rpow_mul hdiv_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hhalf : (1 / 2 : ℝ) ^ p ≤
      discreteApNorm p ω * (discreteWeightSum ω F / discreteWeightSum ω I) :=
    (Real.rpow_le_rpow (by norm_num) hcardF_ge hp0.le).trans hpow
  have hF_ge : (1 / 2 : ℝ) ^ p / discreteApNorm p ω * discreteWeightSum ω I ≤
      discreteWeightSum ω F := by
    have h1 : (1 / 2 : ℝ) ^ p / discreteApNorm p ω ≤
        discreteWeightSum ω F / discreteWeightSum ω I :=
      (div_le_iff₀' hK0).mpr hhalf
    exact (le_div_iff₀ hWI).mp h1
  linarith

/-- One-level finite binary-tree Calderón–Zygmund decomposition on a discrete interval `I` whose
`ω`-average is at most `t > 0`: produces a finite pairwise-disjoint family `𝒞` of discrete
subintervals `Q ⊆ I` with `t < avg_Q ω ≤ 3 t` such that `ω(k) ≤ t` outside `⋃_{Q ∈ 𝒞} Q`. -/
private lemma exists_czDecomp_of_avg_le {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) {t : ℝ} (ht : 0 < t)
    {I : Finset ℤ} (hI : IsDiscreteInterval I)
    (havg : discreteWeightSum ω I / (I.card : ℝ) ≤ t) :
    ∃ 𝒞 : Finset (Finset ℤ),
      (∀ Q ∈ 𝒞, IsDiscreteInterval Q ∧ Q ⊆ I) ∧
      (𝒞 : Set (Finset ℤ)).PairwiseDisjoint id ∧
      (∀ Q ∈ 𝒞, t < discreteWeightSum ω Q / (Q.card : ℝ) ∧
        discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * t) ∧
      (∀ k ∈ I, k ∉ 𝒞.biUnion id → ω k ≤ t) := by
  suffices hmain : ∀ n : ℕ, ∀ I : Finset ℤ, I.card = n → IsDiscreteInterval I →
      discreteWeightSum ω I / (I.card : ℝ) ≤ t →
      ∃ 𝒞 : Finset (Finset ℤ),
        (∀ Q ∈ 𝒞, IsDiscreteInterval Q ∧ Q ⊆ I) ∧
        (𝒞 : Set (Finset ℤ)).PairwiseDisjoint id ∧
        (∀ Q ∈ 𝒞, t < discreteWeightSum ω Q / (Q.card : ℝ) ∧
          discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * t) ∧
        (∀ k ∈ I, k ∉ 𝒞.biUnion id → ω k ≤ t) from hmain I.card I rfl hI havg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro I hcard hI havg
    rcases hI with ⟨a, b, hab, rfl⟩
    by_cases hlen : a = b
    · subst hlen
      refine ⟨∅, by simp, by simp, by simp, fun k hk _ ↦ ?_⟩
      simp only [Finset.Icc_self, Finset.mem_singleton] at hk
      subst hk
      simpa [Finset.Icc_self, discreteWeightSum_singleton] using havg
    · have hab' : a < b := lt_of_le_of_ne hab hlen
      let m : ℤ := (a + b) / 2
      have ham : a ≤ m := by dsimp only [m]; omega
      have hmb : m + 1 ≤ b := by dsimp only [m]; omega
      let L : Finset ℤ := Finset.Icc a m
      let R : Finset ℤ := Finset.Icc (m + 1) b
      have hL : IsDiscreteInterval L := isDiscreteInterval_Icc ham
      have hR : IsDiscreteInterval R := isDiscreteInterval_Icc hmb
      have hLsub : L ⊆ Finset.Icc a b := Finset.Icc_subset_Icc_right (by omega)
      have hRsub : R ⊆ Finset.Icc a b := Finset.Icc_subset_Icc_left (by omega)
      have hdisjLR : Disjoint L R := Finset.disjoint_left.mpr fun k hkL hkR ↦ by
        rw [Finset.mem_Icc] at hkL hkR; omega
      have hunionLR : L ∪ R = Finset.Icc a b := by
        ext k; simp only [L, R, Finset.mem_union, Finset.mem_Icc]; omega
      have hcardI_eq : (Finset.Icc a b).card = (b + 1 - a).toNat := Int.card_Icc a b
      have hcardL_eq : L.card = (m + 1 - a).toNat := Int.card_Icc a m
      have hcardR_eq : R.card = (b + 1 - (m + 1)).toNat := Int.card_Icc (m + 1) b
      have hLlt : L.card < n := by rw [← hcard, hcardI_eq, hcardL_eq]; dsimp only [m]; omega
      have hRlt : R.card < n := by rw [← hcard, hcardI_eq, hcardR_eq]; dsimp only [m]; omega
      have hI_le_3L : ((Finset.Icc a b).card : ℝ) ≤ 3 * (L.card : ℝ) := by
        have hnat : (Finset.Icc a b).card ≤ 3 * L.card := by
          rw [hcardI_eq, hcardL_eq]; dsimp only [m]; omega
        exact_mod_cast hnat
      have hI_le_3R : ((Finset.Icc a b).card : ℝ) ≤ 3 * (R.card : ℝ) := by
        have hnat : (Finset.Icc a b).card ≤ 3 * R.card := by
          rw [hcardI_eq, hcardR_eq]; dsimp only [m]; omega
        exact_mod_cast hnat
      have hchild : ∀ (C : Finset ℤ), IsDiscreteInterval C → C ⊆ Finset.Icc a b →
          C.card < n → ((Finset.Icc a b).card : ℝ) ≤ 3 * (C.card : ℝ) →
          ∃ 𝒞C : Finset (Finset ℤ),
            (∀ Q ∈ 𝒞C, IsDiscreteInterval Q ∧ Q ⊆ C) ∧
            (𝒞C : Set (Finset ℤ)).PairwiseDisjoint id ∧
            (∀ Q ∈ 𝒞C, t < discreteWeightSum ω Q / (Q.card : ℝ) ∧
              discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * t) ∧
            (∀ k ∈ C, k ∉ 𝒞C.biUnion id → ω k ≤ t) := by
        intro C hC hCsub hClt h3C
        by_cases hCavg : discreteWeightSum ω C / (C.card : ℝ) ≤ t
        · exact ih C.card hClt C rfl hC hCavg
        · replace hCavg := not_le.mp hCavg
          refine ⟨{C}, ?_, ?_, ?_, ?_⟩
          · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact ⟨hC, Finset.Subset.rfl⟩
          · simp
          · intro Q hQ; rw [Finset.mem_singleton] at hQ; rw [hQ]
            refine ⟨hCavg, ?_⟩
            have hcardC : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
            have hcardI_pos : (0 : ℝ) < ((Finset.Icc a b).card : ℝ) :=
              Nat.cast_pos.mpr (isDiscreteInterval_Icc hab).card_pos
            have hWle : discreteWeightSum ω C ≤ discreteWeightSum ω (Finset.Icc a b) :=
              discreteWeightSum_mono (fun k _ ↦ hω.nonneg k) hCsub
            have hWI_le : discreteWeightSum ω (Finset.Icc a b) ≤
                t * ((Finset.Icc a b).card : ℝ) := by
              rwa [div_le_iff₀ hcardI_pos] at havg
            rw [div_le_iff₀ hcardC]
            calc discreteWeightSum ω C ≤ t * ((Finset.Icc a b).card : ℝ) := hWle.trans hWI_le
              _ ≤ t * (3 * (C.card : ℝ)) := mul_le_mul_of_nonneg_left h3C ht.le
              _ = 3 * t * (C.card : ℝ) := by ring
          · intro k hk hnot
            rw [Finset.singleton_biUnion, id_eq] at hnot; exact absurd hk hnot
      obtain ⟨𝒞L, hL1, hL2, hL3, hL4⟩ := hchild L hL hLsub hLlt hI_le_3L
      obtain ⟨𝒞R, hR1, hR2, hR3, hR4⟩ := hchild R hR hRsub hRlt hI_le_3R
      refine ⟨𝒞L ∪ 𝒞R, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_union.mp hQ with hQL | hQR
        · exact ⟨(hL1 Q hQL).1, (hL1 Q hQL).2.trans hLsub⟩
        · exact ⟨(hR1 Q hQR).1, (hR1 Q hQR).2.trans hRsub⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        simp only [Finset.mem_coe, Finset.mem_union] at hQ₁ hQ₂
        rcases hQ₁ with h1L | h1R <;> rcases hQ₂ with h2L | h2R
        · exact hL2 h1L h2L hne
        · exact hdisjLR.mono (hL1 Q₁ h1L).2 (hR1 Q₂ h2R).2
        · exact hdisjLR.symm.mono (hR1 Q₁ h1R).2 (hL1 Q₂ h2L).2
        · exact hR2 h1R h2R hne
      · intro Q hQ
        rcases Finset.mem_union.mp hQ with hQL | hQR
        · exact hL3 Q hQL
        · exact hR3 Q hQR
      · intro k hk hnot
        rw [← hunionLR, Finset.mem_union] at hk
        rw [Finset.union_biUnion, Finset.mem_union, not_or] at hnot
        rcases hk with hkL | hkR
        · exact hL4 k hkL hnot.1
        · exact hR4 k hkR hnot.2

/-- Telescoping finite sum along a descending chain of `Finset ℤ`. -/
private lemma sum_eq_sum_range_sdiff_add {f : ℤ → ℝ} {U : ℕ → Finset ℤ}
    (hsub : ∀ m, U (m + 1) ⊆ U m) (M : ℕ) :
    ∑ k ∈ U 0, f k =
      (∑ m ∈ Finset.range M, ∑ k ∈ U m \ U (m + 1), f k) + ∑ k ∈ U M, f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_assoc, Finset.sum_sdiff (hsub M), ih]

/-- Elementary exponential growth lower bound `m < 6 ^ m` for all `m : ℕ`. -/
private lemma lt_six_pow (m : ℕ) : m < 6 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : 1 ≤ 6 ^ m := Nat.one_le_pow m 6 (by norm_num)
    rw [pow_succ]; omega

/-- Choice of exponent `r > 1` with `6 ^ (r - 1) * η < 1` for any `η ∈ (0, 1)`. -/
private lemma exists_r_gt_one_mul_lt_one {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ r : ℝ, 1 < r ∧ (6 : ℝ) ^ (r - 1) * η < 1 := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlogη : Real.log η < 0 := Real.log_neg hη0 hη1
  let r : ℝ := 1 + (-Real.log η) / (2 * Real.log 6)
  have hr1 : 1 < r := by
    have : 0 < (-Real.log η) / (2 * Real.log 6) := div_pos (neg_pos.mpr hlogη) (by positivity)
    linarith
  have hrm1 : r - 1 = (-Real.log η) / (2 * Real.log 6) := by dsimp only [r]; ring
  refine ⟨r, hr1, ?_⟩
  have hpos : 0 < (6 : ℝ) ^ (r - 1) * η := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hη0
  have hsq : ((6 : ℝ) ^ (r - 1) * η) ^ 2 = η := by
    rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (r - 1)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), Nat.cast_ofNat,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), hrm1,
      show Real.log 6 * (-Real.log η / (2 * Real.log 6) * 2) = -Real.log η by
        have : Real.log 6 ≠ 0 := hlog6.ne'; field_simp,
      Real.exp_neg, Real.exp_log hη0, sq]
    field_simp [hη0.ne']
  nlinarith [sq_nonneg ((6 : ℝ) ^ (r - 1) * η - 1)]

/-- Quantitative Gehring Reverse Hölder bound on a single discrete interval `J` for `ω ∈ Aₚ(ℤ)`
(`1 < p`) and any `r > 1` satisfying `6^(r - 1) (1 - (1 / 2)^p / [ω]_{Aₚ}) < 1`. -/
private lemma rpow_sum_le_of_isDiscreteAp {p r : ℝ} (hp : 1 < p) (hr : 1 < r) {ω : ℤ → ℝ}
    (hω : IsDiscreteAp p ω)
    (hq : (6 : ℝ) ^ (r - 1) * (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω) < 1)
    {J : Finset ℤ} (hJ : IsDiscreteInterval J) :
    ∑ k ∈ J, (ω k) ^ r ≤
      ((6 : ℝ) ^ (r - 1) / (1 - (6 : ℝ) ^ (r - 1) *
        (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω))) *
        (discreteWeightSum ω J / (J.card : ℝ)) ^ (r - 1) * discreteWeightSum ω J := by
  have hK : 1 ≤ discreteApNorm p ω := one_le_discreteApNorm hω
  have hK0 : 0 < discreteApNorm p ω := zero_lt_one.trans_le hK
  have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hWJ : 0 < discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  set η : ℝ := 1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω
  have hη_nonneg : 0 ≤ η := by
    have h1 : (1 / 2 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ^ p / discreteApNorm p ω ≤ 1 := (div_le_one hK0).mpr (h1.trans hK)
    linarith
  set t₀ : ℝ := discreteWeightSum ω J / (J.card : ℝ)
  have ht₀ : 0 < t₀ := div_pos hWJ hcardJ
  classical
  let child : ℕ → Finset ℤ → Finset (Finset ℤ) := fun m I ↦
    if h : IsDiscreteInterval I ∧
        discreteWeightSum ω I / (I.card : ℝ) ≤ (6 : ℝ) ^ (m + 1) * t₀
    then Classical.choose
      (exists_czDecomp_of_avg_le hω.isDiscreteWeight (by positivity) h.1 h.2)
    else ∅
  let 𝒞 : ℕ → Finset (Finset ℤ) := Nat.rec {J} (fun m s ↦ s.biUnion (child m))
  have hchild_of : ∀ (m : ℕ) {I : Finset ℤ}, IsDiscreteInterval I →
      discreteWeightSum ω I / (I.card : ℝ) ≤ 3 * ((6 : ℝ) ^ m * t₀) →
      (∀ Q ∈ child m I, IsDiscreteInterval Q ∧ Q ⊆ I) ∧
      (↑(child m I) : Set (Finset ℤ)).PairwiseDisjoint id ∧
      (∀ Q ∈ child m I, (6 : ℝ) ^ (m + 1) * t₀ < discreteWeightSum ω Q / (Q.card : ℝ) ∧
        discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * ((6 : ℝ) ^ (m + 1) * t₀)) ∧
      (∀ k ∈ I, k ∉ (child m I).biUnion id → ω k ≤ (6 : ℝ) ^ (m + 1) * t₀) := by
    intro m I hI hIavg
    have hcond : IsDiscreteInterval I ∧
        discreteWeightSum ω I / (I.card : ℝ) ≤ (6 : ℝ) ^ (m + 1) * t₀ := by
      refine ⟨hI, hIavg.trans ?_⟩
      rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) m]
    dsimp only [child]
    simp only [hcond]
    exact Classical.choose_spec
      (exists_czDecomp_of_avg_le hω.isDiscreteWeight (by positivity) hcond.1 hcond.2)
  have h𝒞_prop : ∀ m : ℕ,
      (∀ Q ∈ 𝒞 m, IsDiscreteInterval Q ∧ Q ⊆ J) ∧
      (SetLike.coe (𝒞 m)).PairwiseDisjoint id ∧
      (∀ Q ∈ 𝒞 m, discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * ((6 : ℝ) ^ m * t₀)) := by
    intro m
    induction m with
    | zero =>
      have h𝒞0 : 𝒞 0 = {J} := rfl
      refine ⟨fun Q hQ ↦ ?_, by rw [h𝒞0]; simp, fun Q hQ ↦ ?_⟩
      · rw [h𝒞0, Finset.mem_singleton] at hQ; subst hQ; exact ⟨hJ, Finset.Subset.rfl⟩
      · rw [h𝒞0, Finset.mem_singleton] at hQ; subst hQ
        rw [pow_zero, one_mul]; dsimp only [t₀]; linarith
    | succ m ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨fun Q hQ ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
      · obtain ⟨I, hI, hQI⟩ := Finset.mem_biUnion.mp hQ
        have hs := (hchild_of m (ih1 I hI).1 (ih3 I hI)).1 Q hQI
        exact ⟨hs.1, hs.2.trans (ih1 I hI).2⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        simp only [Finset.mem_coe] at hQ₁ hQ₂
        obtain ⟨I₁, hI₁, hQ₁I⟩ := Finset.mem_biUnion.mp hQ₁
        obtain ⟨I₂, hI₂, hQ₂I⟩ := Finset.mem_biUnion.mp hQ₂
        by_cases hIeq : I₁ = I₂
        · subst hIeq; exact (hchild_of m (ih1 I₁ hI₁).1 (ih3 I₁ hI₁)).2.1 hQ₁I hQ₂I hne
        · exact (ih2 hI₁ hI₂ hIeq).mono
            ((hchild_of m (ih1 I₁ hI₁).1 (ih3 I₁ hI₁)).1 Q₁ hQ₁I).2
            ((hchild_of m (ih1 I₂ hI₂).1 (ih3 I₂ hI₂)).1 Q₂ hQ₂I).2
      · obtain ⟨I, hI, hQI⟩ := Finset.mem_biUnion.mp hQ
        exact ((hchild_of m (ih1 I hI).1 (ih3 I hI)).2.2.1 Q hQI).2
  let U : ℕ → Finset ℤ := fun m ↦ (𝒞 m).biUnion id
  have hU0 : U 0 = J := by simp [U, 𝒞]
  have hstep_all : ∀ m : ℕ,
      (∀ Q ∈ 𝒞 (m + 1), (6 : ℝ) ^ (m + 1) * t₀ < discreteWeightSum ω Q / (Q.card : ℝ)) ∧
      U (m + 1) ⊆ U m ∧
      (∀ k ∈ U m, k ∉ U (m + 1) → ω k ≤ (6 : ℝ) ^ (m + 1) * t₀) ∧
      discreteWeightSum ω (U (m + 1)) ≤ η * discreteWeightSum ω (U m) := by
    intro m
    obtain ⟨h1, h2, h3⟩ := h𝒞_prop m
    have h𝒞_succ : 𝒞 (m + 1) = (𝒞 m).biUnion (child m) := rfl
    have hU_succ : U (m + 1) = (𝒞 m).biUnion (fun I ↦ (child m I).biUnion id) := by
      ext k
      simp only [U, h𝒞_succ, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨Q, ⟨I, hI, hQ⟩, hkQ⟩ ↦ ⟨I, hI, Q, hQ, hkQ⟩,
        fun ⟨I, hI, Q, hQ, hkQ⟩ ↦ ⟨Q, ⟨I, hI, hQ⟩, hkQ⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨I, hI, hQI⟩ := Finset.mem_biUnion.mp (h𝒞_succ ▸ hQ)
      exact ((hchild_of m (h1 I hI).1 (h3 I hI)).2.2.1 Q hQI).1
    · intro k hk
      obtain ⟨I, hI, hkI⟩ := Finset.mem_biUnion.mp (hU_succ ▸ hk)
      obtain ⟨Q, hQ, hkQ⟩ := Finset.mem_biUnion.mp hkI
      exact Finset.mem_biUnion.mpr ⟨I, hI, ((hchild_of m (h1 I hI).1 (h3 I hI)).1 Q hQ).2 hkQ⟩
    · intro k hk hnot
      obtain ⟨I, hI, hkI⟩ := Finset.mem_biUnion.mp hk
      apply (hchild_of m (h1 I hI).1 (h3 I hI)).2.2.2 k hkI
      intro hmem
      exact hnot (hU_succ ▸ Finset.mem_biUnion.mpr ⟨I, hI, hmem⟩)
    · have hpw_child :
          (SetLike.coe (𝒞 m)).PairwiseDisjoint (fun I ↦ (child m I).biUnion id) := by
        intro I₁ hI₁ I₂ hI₂ hne
        have hsub₁ : (child m I₁).biUnion id ⊆ I₁ :=
          Finset.biUnion_subset.mpr fun Q hQ ↦ ((hchild_of m (h1 I₁ hI₁).1 (h3 I₁ hI₁)).1 Q hQ).2
        have hsub₂ : (child m I₂).biUnion id ⊆ I₂ :=
          Finset.biUnion_subset.mpr fun Q hQ ↦ ((hchild_of m (h1 I₂ hI₂).1 (h3 I₂ hI₂)).1 Q hQ).2
        exact (h2 hI₁ hI₂ hne).mono hsub₁ hsub₂
      rw [hU_succ, discreteWeightSum_def, Finset.sum_biUnion hpw_child,
        discreteWeightSum_def, Finset.sum_biUnion h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI ↦ ?_
      change discreteWeightSum ω ((child m I).biUnion id) ≤ η * discreteWeightSum ω I
      have hcs := hchild_of m (h1 I hI).1 (h3 I hI)
      have hsubI : (child m I).biUnion id ⊆ I :=
        Finset.biUnion_subset.mpr fun Q hQ ↦ (hcs.1 Q hQ).2
      have hcard_half : (((child m I).biUnion id).card : ℝ) ≤ (1 / 2 : ℝ) * (I.card : ℝ) := by
        have ht_pos : 0 < (6 : ℝ) ^ (m + 1) * t₀ := by positivity
        have hsum_card : (((child m I).biUnion id).card : ℝ) =
            ∑ Q ∈ child m I, (Q.card : ℝ) := by
          rw [Finset.card_biUnion hcs.2.1]; push_cast; rfl
        have hmul_le : (6 : ℝ) ^ (m + 1) * t₀ * (((child m I).biUnion id).card : ℝ) ≤
            (6 : ℝ) ^ (m + 1) * t₀ * ((1 / 2 : ℝ) * (I.card : ℝ)) := by
          calc (6 : ℝ) ^ (m + 1) * t₀ * (((child m I).biUnion id).card : ℝ)
              = ∑ Q ∈ child m I, (6 : ℝ) ^ (m + 1) * t₀ * (Q.card : ℝ) := by
                  rw [hsum_card, Finset.mul_sum]
            _ ≤ ∑ Q ∈ child m I, discreteWeightSum ω Q := by
                  refine Finset.sum_le_sum fun Q hQ ↦ ?_
                  have hQcard : (0 : ℝ) < (Q.card : ℝ) :=
                    Nat.cast_pos.mpr (hcs.1 Q hQ).1.card_pos
                  exact ((lt_div_iff₀ hQcard).mp (hcs.2.2.1 Q hQ).1).le
            _ = discreteWeightSum ω ((child m I).biUnion id) := by
                  rw [discreteWeightSum_def, Finset.sum_biUnion hcs.2.1]; rfl
            _ ≤ discreteWeightSum ω I :=
                  discreteWeightSum_mono (fun k _ ↦ hω.isDiscreteWeight.nonneg k) hsubI
            _ ≤ 3 * ((6 : ℝ) ^ m * t₀) * (I.card : ℝ) := by
                  have hIcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (h1 I hI).1.card_pos
                  exact (div_le_iff₀ hIcard).mp (h3 I hI)
            _ = (6 : ℝ) ^ (m + 1) * t₀ * ((1 / 2 : ℝ) * (I.card : ℝ)) := by
                  rw [pow_succ']; ring
        exact le_of_mul_le_mul_left hmul_le ht_pos
      exact discreteWeightSum_subset_le_of_card_le_half hp hω (h1 I hI).1 hsubI hcard_half
  have hU_decay : ∀ m : ℕ, discreteWeightSum ω (U m) ≤ η ^ m * discreteWeightSum ω J := by
    intro m
    induction m with
    | zero => rw [hU0, pow_zero, one_mul]
    | succ m ih =>
      calc discreteWeightSum ω (U (m + 1))
          ≤ η * discreteWeightSum ω (U m) := (hstep_all m).2.2.2
        _ ≤ η * (η ^ m * discreteWeightSum ω J) := mul_le_mul_of_nonneg_left ih hη_nonneg
        _ = η ^ (m + 1) * discreteWeightSum ω J := by rw [pow_succ']; ring
  let Mval : ℝ := J.sup' hJ.nonempty ω
  let M : ℕ := ⌈Mval / t₀⌉₊ + 1
  have hUM_empty : U M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨Q, hQ, -⟩ := Finset.mem_biUnion.mp hk
    have hQsub : Q ⊆ J := ((h𝒞_prop M).1 Q hQ).2
    have hQcard : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr ((h𝒞_prop M).1 Q hQ).1.card_pos
    have havg_gt : (6 : ℝ) ^ M * t₀ < discreteWeightSum ω Q / (Q.card : ℝ) :=
      (hstep_all ⌈Mval / t₀⌉₊).1 Q hQ
    have havg_le : discreteWeightSum ω Q / (Q.card : ℝ) ≤ Mval := by
      rw [div_le_iff₀ hQcard, discreteWeightSum_def, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ Finset.le_sup' ω (hQsub hj)
    have hM_gt : Mval / t₀ < (6 : ℝ) ^ M := by
      have h1 : Mval / t₀ < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil (Mval / t₀)]
      have h2 : (M : ℝ) < (6 : ℝ) ^ M := by exact_mod_cast lt_six_pow M
      linarith
    have hMval_lt : Mval < (6 : ℝ) ^ M * t₀ := (div_lt_iff₀ ht₀).mp hM_gt
    linarith
  have hdecomp : ∑ k ∈ J, (ω k) ^ r =
      ∑ m ∈ Finset.range M, ∑ k ∈ U m \ U (m + 1), (ω k) ^ r := by
    have h := sum_eq_sum_range_sdiff_add (f := fun k ↦ (ω k) ^ r) (fun m ↦ (hstep_all m).2.1) M
    rw [hU0, hUM_empty, Finset.sum_empty, add_zero] at h
    exact h
  have hrm1 : 0 < r - 1 := sub_pos.mpr hr
  set q : ℝ := (6 : ℝ) ^ (r - 1) * η
  have hq_nonneg : 0 ≤ q := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hη_nonneg
  have hterm_le : ∀ m : ℕ, ∑ k ∈ U m \ U (m + 1), (ω k) ^ r ≤
      (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * q ^ m := by
    intro m
    have hpt : ∑ k ∈ U m \ U (m + 1), (ω k) ^ r ≤
        ((6 : ℝ) ^ (m + 1) * t₀) ^ (r - 1) * discreteWeightSum ω (U m \ U (m + 1)) := by
      rw [discreteWeightSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_sdiff] at hk
      have hwk_le : ω k ≤ (6 : ℝ) ^ (m + 1) * t₀ := (hstep_all m).2.2.1 k hk.1 hk.2
      have hrw : (ω k) ^ r = (ω k) ^ (r - 1) * ω k := by
        conv_lhs => rw [show r = (r - 1) + 1 by ring]
        rw [Real.rpow_add (hω.isDiscreteWeight.pos k), Real.rpow_one]
      rw [hrw]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hω.isDiscreteWeight.nonneg k) hwk_le hrm1.le)
        (hω.isDiscreteWeight.nonneg k)
    have hsub_w : discreteWeightSum ω (U m \ U (m + 1)) ≤ discreteWeightSum ω (U m) :=
      discreteWeightSum_mono (fun k _ ↦ hω.isDiscreteWeight.nonneg k) Finset.sdiff_subset
    have hbd_w : discreteWeightSum ω (U m \ U (m + 1)) ≤ η ^ m * discreteWeightSum ω J :=
      hsub_w.trans (hU_decay m)
    refine hpt.trans ((mul_le_mul_of_nonneg_left hbd_w (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) ht₀.le, ← Real.rpow_natCast (6 : ℝ) (m + 1),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), mul_comm ((m + 1 : ℕ) : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), Real.rpow_natCast, pow_succ', mul_pow]
    ring
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq
    rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
      have h1 : 1 - q ≠ 0 := h1q.ne'
      have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nonneg M]) h1q.le
  calc ∑ k ∈ J, (ω k) ^ r
      = ∑ m ∈ Finset.range M, ∑ k ∈ U m \ U (m + 1), (ω k) ^ r := hdecomp
    _ ≤ ∑ m ∈ Finset.range M, (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * q ^ m :=
        Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * ∑ m ∈ Finset.range M, q ^ m := by
        rw [← Finset.mul_sum]
    _ ≤ (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((6 : ℝ) ^ (r - 1) / (1 - q)) * t₀ ^ (r - 1) * discreteWeightSum ω J := by ring

/-- Discrete Gehring self-improvement theorem: every weight in `A_∞(ℤ)` belongs to `RH_r(ℤ)` for
some `1 < r`. -/
theorem IsDiscreteAInfty.exists_isDiscreteRH {ω : ℤ → ℝ} (hω : IsDiscreteAInfty ω) :
    ∃ r : ℝ, 1 < r ∧ IsDiscreteRH r ω := by
  obtain ⟨p₀, hp₀, hAp₀⟩ := hω
  have hAp : IsDiscreteAp (p₀ + 1) ω := hAp₀.mono (by linarith)
  have hp : 1 < p₀ + 1 := by linarith
  set p : ℝ := p₀ + 1
  have hK : 1 ≤ discreteApNorm p ω := one_le_discreteApNorm hAp
  have hK0 : 0 < discreteApNorm p ω := zero_lt_one.trans_le hK
  set η : ℝ := 1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hhalf_lt : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hη0 : 0 < η := by
    have : (1 / 2 : ℝ) ^ p / discreteApNorm p ω < 1 := (div_lt_one hK0).mpr (hhalf_lt.trans_le hK)
    linarith
  have hη1 : η < 1 := by
    have : 0 < (1 / 2 : ℝ) ^ p / discreteApNorm p ω := div_pos hhalf_pos hK0
    linarith
  obtain ⟨r, hr, hq⟩ := exists_r_gt_one_mul_lt_one hη0 hη1
  have hr0 : 0 < r := zero_lt_one.trans hr
  set C₀ : ℝ := (6 : ℝ) ^ (r - 1) / (1 - (6 : ℝ) ^ (r - 1) * η)
  have hC₀ : 0 < C₀ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hq)
  refine ⟨r, hr, hAp.isDiscreteWeight, hr, lt_of_le_of_lt (b := ENNReal.ofReal (C₀ ^ (1 / r))) ?_
    ENNReal.ofReal_lt_top⟩
  rw [discreteRHChar_le_iff]
  intro J hJ
  have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hWJ : 0 < discreteWeightSum ω J := hAp.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hAp.isDiscreteWeight.nonneg k) r
  have hbd := rpow_sum_le_of_isDiscreteAp hp hr hAp hq hJ
  have hrhs_eq :
      C₀ * (discreteWeightSum ω J / (J.card : ℝ)) ^ (r - 1) * discreteWeightSum ω J =
        C₀ * (discreteWeightSum ω J ^ r / (J.card : ℝ) ^ (r - 1)) := by
    rw [Real.div_rpow hWJ.le hcardJ.le]
    have hwpow : discreteWeightSum ω J ^ (r - 1) * discreteWeightSum ω J =
        discreteWeightSum ω J ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by ring]
      rw [Real.rpow_add hWJ, Real.rpow_one]
    have hne : (J.card : ℝ) ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hcardJ _).ne'
    field_simp; exact hwpow
  rw [hrhs_eq] at hbd
  have hpow := Real.rpow_le_rpow hS hbd (one_div_nonneg.mpr hr0.le)
  rw [Real.mul_rpow hC₀.le (by positivity),
    Real.div_rpow (Real.rpow_nonneg hWJ.le r) (Real.rpow_nonneg hcardJ.le _),
    ← Real.rpow_mul hWJ.le, mul_one_div_cancel hr0.ne', Real.rpow_one,
    ← Real.rpow_mul hcardJ.le, show (r - 1) * (1 / r) = 1 - 1 / r by field_simp] at hpow
  rw [discreteRHTerm_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hWJ]
  have hJpow_pos : 0 < (J.card : ℝ) ^ (1 - 1 / r) := Real.rpow_pos_of_pos hcardJ _
  have hmul := mul_le_mul_of_nonneg_left hpow hJpow_pos.le
  refine hmul.trans_eq ?_
  field_simp [hJpow_pos.ne']

/-! ### 4. Open-Endedness of Discrete `Aₚ(ℤ)` -/

/-- Open-endedness of discrete Muckenhoupt classes `Aₚ(ℤ)` (`1 < p`): if `ω ∈ Aₚ(ℤ)`, then there
exists `ε > 0` with `1 < p - ε` such that `ω ∈ A_{p - ε}(ℤ)`. -/
theorem IsDiscreteAp.exists_lt {p : ℝ} {ω : ℤ → ℝ} (hp : 1 < p) (hω : IsDiscreteAp p ω) :
    ∃ ε : ℝ, 0 < ε ∧ 1 < p - ε ∧ IsDiscreteAp (p - ε) ω := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let σ : ℤ → ℝ := fun k ↦ (ω k) ^ (-(1 / (p - 1)))
  have hσAp : IsDiscreteAp (p / (p - 1)) σ :=
    (isDiscreteAp_dual_iff hp hω.isDiscreteWeight).mp hω
  obtain ⟨r, hr, hσRH⟩ := hσAp.isDiscreteAInfty.exists_isDiscreteRH
  have hr0 : 0 < r := zero_lt_one.trans hr
  set p₀ : ℝ := 1 + (p - 1) / r
  have hp₀_gt : 1 < p₀ := by dsimp only [p₀]; linarith [div_pos hp1 hr0]
  have hp₀_lt : p₀ < p := by
    have : (p - 1) / r < p - 1 := (div_lt_iff₀ hr0).mpr (by nlinarith)
    dsimp only [p₀]; linarith
  have hp₀_sub : p₀ - 1 = (p - 1) / r := by dsimp only [p₀]; ring
  refine ⟨p - p₀, sub_pos.mpr hp₀_lt, by rwa [sub_sub_cancel], ?_⟩
  rw [sub_sub_cancel]
  set C : ℝ := discreteRHNorm r σ ^ (p - 1) * discreteApNorm p ω
  refine ⟨hω.isDiscreteWeight, hp₀_gt.le, lt_of_le_of_lt (b := ENNReal.ofReal C) ?_
    ENNReal.ofReal_lt_top⟩
  rw [discreteApChar_le_iff hp₀_gt]
  intro J hJ
  have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hWJ : 0 ≤ discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_nonneg J
  have hsum_eq : ∑ k ∈ J, (ω k) ^ (-(1 / (p₀ - 1))) = ∑ k ∈ J, (σ k) ^ r :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [σ]
      rw [← Real.rpow_mul (hω.isDiscreteWeight.nonneg k), hp₀_sub]
      congr 1; field_simp [hp1.ne', hr0.ne']
  have hSr : 0 ≤ ∑ k ∈ J, (σ k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hσRH.isDiscreteWeight.nonneg k) r
  have hrh_avg := hσRH.rpow_avg_le hJ
  have hrh_pow := Real.rpow_le_rpow (by positivity) hrh_avg hp1.le
  rw [← Real.rpow_mul (by positivity),
    Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hσRH))
      (div_nonneg (hσRH.isDiscreteWeight.discreteWeightSum_nonneg J) hcardJ.le),
    show 1 / r * (p - 1) = p₀ - 1 by rw [hp₀_sub]; ring] at hrh_pow
  rw [discreteApTerm_def, hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpair := hω.pairing_le_norm hp hJ
  change (discreteWeightSum ω J / (J.card : ℝ)) *
      (discreteWeightSum σ J / (J.card : ℝ)) ^ (p - 1) ≤ discreteApNorm p ω at hpair
  calc (discreteWeightSum ω J / (J.card : ℝ)) *
        ((∑ k ∈ J, (σ k) ^ r) / (J.card : ℝ)) ^ (p₀ - 1)
      ≤ (discreteWeightSum ω J / (J.card : ℝ)) *
        (discreteRHNorm r σ ^ (p - 1) * (discreteWeightSum σ J / (J.card : ℝ)) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left hrh_pow (div_nonneg hWJ hcardJ.le)
    _ = discreteRHNorm r σ ^ (p - 1) *
        ((discreteWeightSum ω J / (J.card : ℝ)) *
          (discreteWeightSum σ J / (J.card : ℝ)) ^ (p - 1)) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_left hpair
          (Real.rpow_nonneg (zero_le_one.trans (one_le_discreteRHNorm hσRH)) _)

end MeasureTheory
