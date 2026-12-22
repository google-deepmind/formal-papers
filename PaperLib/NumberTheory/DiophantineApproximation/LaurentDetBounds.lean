module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.NumberTheory.Height.NumberField
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentZeroEstimate

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Transcendental.Baker.Delta
import PaperLib.NumberTheory.DiophantineApproximation.LaurentAnalyticBound
import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
import PaperLib.NumberTheory.DiophantineApproximation.LaurentMomentBounds

/-!
# Local Determinant and Liouville Bounds for the LMN Two-Logarithm Proof

This module provides the local (ultrametric, archimedean, and distinguished real-place) bounds
for the two-variable Laurent–Mignotte–Nesterenko interpolation determinant together with the
elementary Liouville fallbacks for small coefficients or same-sign terms.
-/

open scoped Polynomial NumberField

namespace LaurentProof

/-! ### Elementary Inequalities and Liouville Fallbacks -/

private lemma abs_exp_sub_one_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  rcases le_or_gt 0 u with hu0 | hu0
  · have hu_le : u ≤ 1 / 2 := (le_abs_self u).trans hu
    have h1u_pos : 0 < 1 - u := by linarith only [hu_le]
    have hexp_ge : 1 - u ≤ Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
    rw [Real.exp_neg] at hexp_ge
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      have h := inv_anti₀ h1u_pos hexp_ge
      rwa [inv_inv] at h
    have hinv_le : (1 - u)⁻¹ ≤ 1 + 2 * u := by
      rw [inv_le_iff_one_le_mul₀' h1u_pos]
      have hprod : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu0 (by linarith only [hu_le])
      nlinarith only [hprod]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0)), abs_of_nonneg hu0]
    linarith only [hexp_le, hinv_le]
  · have hlt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu0
    have hge : 1 + u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg hu0]
    linarith only [hge, hu0]

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith only [h]

public section

/-- Relates the unnormalized logarithmic height in `E` to `D * absLogHeight₁ (γ : ℝ)`. -/
theorem logHeight₁_eq_finrank_mul_absLogHeight₁
    (E : IntermediateField ℚ ℝ) [NumberField E] (γ : E) :
    Height.logHeight₁ γ = (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ : ℝ) := by
  have hD0 : (Module.finrank ℚ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := E)).ne'
  have hmap : NumberField.absLogHeight₁ (γ : ℝ) = NumberField.absLogHeight₁ γ := by
    simpa using NumberField.absLogHeight₁_map E.val.toRingHom γ
  rw [hmap, NumberField.absLogHeight₁_eq_div]
  field_simp [hD0]

end

private lemma liouville_zpow_mul_zpow_sub_one
    (E : IntermediateField ℚ ℝ) [NumberField E]
    (γ₁ γ₂ : E) (b₁ b₂ : ℤ) (hne : (γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ ≠ 1) :
    -(Module.finrank ℚ E : ℝ) *
        (|(b₁ : ℝ)| * NumberField.absLogHeight₁ (γ₁ : ℝ) +
         |(b₂ : ℝ)| * NumberField.absLogHeight₁ (γ₂ : ℝ) + Real.log 2) ≤
      Real.log |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ - 1| := by
  let v : NumberField.InfinitePlace E :=
    NumberField.InfinitePlace.mk (Complex.ofRealHom.comp E.val.toRingHom)
  let ξ : E := γ₁ ^ b₁ * γ₂ ^ b₂ - 1
  have hval : (ξ : ℝ) = (γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ - 1 := by
    change E.val (γ₁ ^ b₁ * γ₂ ^ b₂ - 1) = (γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ - 1
    simp [map_sub, map_mul, map_zpow₀]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne (by rw [← hval, h0, ZeroMemClass.coe_zero])
  have hv_eq : v ξ = |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ - 1| := by
    change ‖(Complex.ofRealHom.comp E.val.toRingHom) ξ‖ = _
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IntermediateField.coe_val, hval, Complex.ofRealHom_eq_coe, Complex.norm_real,
      Real.norm_eq_abs]
  have hfund : (Height.mulHeight₁ ξ)⁻¹ ≤ |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ - 1| := by
    rw [← hv_eq]
    exact (v.inv_mulHeight₁_le_min_one_apply hξ_ne).trans (min_le_right _ _)
  have hlog_inv : -Height.logHeight₁ ξ ≤ Real.log |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ b₂ - 1| := by
    have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos ξ)) hfund
    rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
  have hht1 : Height.logHeight₁ (γ₁ ^ b₁) =
      (Module.finrank ℚ E : ℝ) * (|(b₁ : ℝ)| * NumberField.absLogHeight₁ (γ₁ : ℝ)) := by
    rw [Height.logHeight₁_zpow, logHeight₁_eq_finrank_mul_absLogHeight₁ E γ₁,
      Nat.cast_natAbs, Int.cast_abs]
    ring
  have hht2 : Height.logHeight₁ (γ₂ ^ b₂) =
      (Module.finrank ℚ E : ℝ) * (|(b₂ : ℝ)| * NumberField.absLogHeight₁ (γ₂ : ℝ)) := by
    rw [Height.logHeight₁_zpow, logHeight₁_eq_finrank_mul_absLogHeight₁ E γ₂,
      Nat.cast_natAbs, Int.cast_abs]
    ring
  have hht_ξ : Height.logHeight₁ ξ ≤
      (Module.finrank ℚ E : ℝ) *
        (|(b₁ : ℝ)| * NumberField.absLogHeight₁ (γ₁ : ℝ) +
         |(b₂ : ℝ)| * NumberField.absLogHeight₁ (γ₂ : ℝ) + Real.log 2) := by
    calc Height.logHeight₁ ξ
      _ ≤ Height.totalWeight E * Real.log 2 +
            Height.logHeight₁ (γ₁ ^ b₁ * γ₂ ^ b₂) + Height.logHeight₁ (1 : E) :=
          Height.logHeight₁_sub_le _ _
      _ = (Module.finrank ℚ E : ℝ) * Real.log 2 + Height.logHeight₁ (γ₁ ^ b₁ * γ₂ ^ b₂) := by
          rw [NumberField.totalWeight_eq_finrank E, Height.logHeight₁_one, add_zero]
      _ ≤ (Module.finrank ℚ E : ℝ) * Real.log 2 +
            (Height.logHeight₁ (γ₁ ^ b₁) + Height.logHeight₁ (γ₂ ^ b₂)) := by
          linarith only [Height.logHeight₁_mul_le (γ₁ ^ b₁) (γ₂ ^ b₂)]
      _ = (Module.finrank ℚ E : ℝ) *
            (|(b₁ : ℝ)| * NumberField.absLogHeight₁ (γ₁ : ℝ) +
             |(b₂ : ℝ)| * NumberField.absLogHeight₁ (γ₂ : ℝ) + Real.log 2) := by
          rw [hht1, hht2]; ring
  linarith only [hlog_inv, hht_ξ]

public section

/-- Liouville fallback when both terms in the linear form have the same sign. -/
theorem liouville_one_log_lower_bound
    (E : IntermediateField ℚ ℝ) [NumberField E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {A₁ A₂ A H : ℝ}
    (hγ₁ : 1 < (γ₁ : ℝ)) (hγ₂ : 1 < (γ₂ : ℝ))
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hH21 : 21 ≤ H) (hHD : (Module.finrank ℚ E : ℝ) / 2 ≤ H)
    (hht₁ : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) ≤ A₁) :
    -(2434 / 100 * H ^ 2 * A) <
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  have hγ₁_pos : 0 < (γ₁ : ℝ) := by linarith only [hγ₁]
  have hlog₁ : 0 < Real.log (γ₁ : ℝ) := Real.log_pos hγ₁
  have hlog₂ : 0 < Real.log (γ₂ : ℝ) := Real.log_pos hγ₂
  have hb₁_ge : (1 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
  have hb₂_ge : (1 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb₂
  have hsum_ge : Real.log (γ₁ : ℝ) ≤
      (b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ) := by
    have h1 : Real.log (γ₁ : ℝ) ≤ (b₁ : ℝ) * Real.log (γ₁ : ℝ) :=
      le_mul_of_one_le_left hlog₁.le hb₁_ge
    have h2 : 0 ≤ (b₂ : ℝ) * Real.log (γ₂ : ℝ) := mul_nonneg (by linarith only [hb₂_ge]) hlog₂.le
    linarith only [h1, h2]
  have hinv_lt : (γ₁ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ₁
  have hne : (γ₁ : ℝ) ^ (-1 : ℤ) * (γ₂ : ℝ) ^ (0 : ℤ) ≠ 1 := by
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
    exact hinv_lt.ne
  have hdiff_pos : 0 < 1 - (γ₁ : ℝ)⁻¹ := by linarith only [hinv_lt]
  have habs_eq : |(γ₁ : ℝ) ^ (-1 : ℤ) * (γ₂ : ℝ) ^ (0 : ℤ) - 1| = 1 - (γ₁ : ℝ)⁻¹ := by
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
    rw [abs_of_neg (by linarith only [hinv_lt])]; ring
  have hge_diff : |(γ₁ : ℝ) ^ (-1 : ℤ) * (γ₂ : ℝ) ^ (0 : ℤ) - 1| ≤
      |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
    rw [habs_eq, abs_of_pos (lt_of_lt_of_le hlog₁ hsum_ge)]
    exact (one_sub_inv_le_log hγ₁_pos).trans hsum_ge
  have hlog_ge : Real.log |(γ₁ : ℝ) ^ (-1 : ℤ) * (γ₂ : ℝ) ^ (0 : ℤ) - 1| ≤
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| :=
    Real.log_le_log (by rw [habs_eq]; exact hdiff_pos) hge_diff
  have hliouv := liouville_zpow_mul_zpow_sub_one E γ₁ γ₂ (-1) 0 hne
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, abs_neg, abs_one, abs_zero, one_mul,
    zero_mul, add_zero] at hliouv
  have hD_nn : (0 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := Nat.cast_nonneg _
  have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have hD_log2 : (Module.finrank ℚ E : ℝ) * Real.log 2 ≤ (Module.finrank ℚ E : ℝ) :=
    mul_le_of_le_one_right hD_nn hlog2_lt.le
  have hA_ge : 1 ≤ A := by rw [hA]; nlinarith only [hA₁, hA₂]
  have hA₁_le_A : A₁ ≤ A := by rw [hA]; nlinarith only [hA₁, hA₂]
  have hbound : A₁ + (Module.finrank ℚ E : ℝ) * Real.log 2 < 2434 / 100 * H ^ 2 * A := by
    have h1 : A₁ + (Module.finrank ℚ E : ℝ) * Real.log 2 ≤ A + 2 * H := by
      linarith only [hA₁_le_A, hD_log2, hHD]
    have h2 : 2 * H ≤ 2 * H * A := le_mul_of_one_le_right (by linarith only [hH21]) hA_ge
    have h3 : (1 + 2 * H) * A < 2434 / 100 * H ^ 2 * A := by
      have hquad : 1 + 2 * H < 2434 / 100 * H ^ 2 := by nlinarith only [hH21]
      exact mul_lt_mul_of_pos_right hquad (by linarith only [hA_ge])
    linarith only [h1, h2, h3]
  have hmul : (Module.finrank ℚ E : ℝ) * (NumberField.absLogHeight₁ (γ₁ : ℝ) + Real.log 2) =
      (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) +
        (Module.finrank ℚ E : ℝ) * Real.log 2 := by ring
  linarith only [hlog_ge, hliouv, hht₁, hbound, hmul]

/-- Liouville fallback when $b_1 A_1 + b_2 A_2 \le 2 \tau \sqrt{A}$ (so injectivity of the
linear combination on the lattice diamond is not guaranteed). -/
theorem liouville_two_log_lower_bound
    (E : IntermediateField ℚ ℝ) [NumberField E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {A₁ A₂ A H : ℝ}
    (hγ₁ : 1 < (γ₁ : ℝ)) (hγ₂ : 1 < (γ₂ : ℝ))
    (hindep : ∀ k₁ k₂ : ℤ, (γ₁ : ℝ) ^ k₁ * (γ₂ : ℝ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hH21 : 21 ≤ H) (hHD : (Module.finrank ℚ E : ℝ) / 2 ≤ H)
    (hht₁ : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) ≤ A₁)
    (hht₂ : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₂ : ℝ) ≤ A₂)
    (hsmall : (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂ ≤
      2 * (Real.sqrt ((⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊ : ℝ) + 1) +
        Real.sqrt ((⌊36 * A + 1 / 2⌋₊ : ℝ) * (⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊ : ℝ) ^ 2 + 1) + 1) *
        Real.sqrt A) :
    -(2434 / 100 * H ^ 2 * A) <
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  set Γ : ℝ := (b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)
  have hA_ge : 1 ≤ A := by rw [hA]; nlinarith only [hA₁, hA₂]
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hH_pos : 0 < H := by linarith only [hH21]
  have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  by_cases hΓ_big : 1 / 2 < |Γ|
  · have h1 : Real.log (1 / 2) < Real.log |Γ| := Real.log_lt_log (by norm_num) hΓ_big
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h3 : 1 < 2434 / 100 * H ^ 2 * A := by nlinarith only [hH21, hA_ge]
    linarith only [h1, h2, hlog2_lt, h3]
  · push Not at hΓ_big
    have hγ₁_pos : 0 < (γ₁ : ℝ) := by linarith only [hγ₁]
    have hγ₂_pos : 0 < (γ₂ : ℝ) := by linarith only [hγ₂]
    have hexp_eq : Real.exp Γ = (γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) := by
      simp only [Γ, sub_eq_add_neg, Real.exp_add]
      congr 1
      · rw [mul_comm, Real.exp_mul, Real.exp_log hγ₁_pos, Real.rpow_intCast]
      · rw [show -((b₂ : ℝ) * Real.log (γ₂ : ℝ)) = Real.log (γ₂ : ℝ) * ((-b₂ : ℤ) : ℝ) by
            push_cast; ring,
          Real.exp_mul, Real.exp_log hγ₂_pos, Real.rpow_intCast]
    have hne : (γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) ≠ 1 := fun h1 ↦
      hb₁.ne' (hindep b₁ (-b₂) h1).1
    have hdiff_pos : 0 < |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) - 1| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle_two : |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) - 1| ≤ 2 * |Γ| := by
      rw [← hexp_eq]
      exact abs_exp_sub_one_le_two_mul hΓ_big
    have hΓ_pos : 0 < |Γ| := by linarith only [hdiff_pos, hle_two]
    have hlog_step :
        Real.log |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) - 1| ≤ Real.log 2 + Real.log |Γ| := by
      have h1 := Real.log_le_log hdiff_pos hle_two
      rwa [Real.log_mul (by norm_num) hΓ_pos.ne'] at h1
    have hliouv := liouville_zpow_mul_zpow_sub_one E γ₁ γ₂ b₁ (-b₂) hne
    have hliouv_le : -((b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂ + (Module.finrank ℚ E : ℝ) * Real.log 2) ≤
        Real.log |(γ₁ : ℝ) ^ b₁ * (γ₂ : ℝ) ^ (-b₂) - 1| := by
      have hb₁_r : |(b₁ : ℝ)| = (b₁ : ℝ) := abs_of_pos (by exact_mod_cast hb₁)
      have hb₂_r : |((-b₂ : ℤ) : ℝ)| = (b₂ : ℝ) := by
        rw [Int.cast_neg, abs_neg, abs_of_pos (by exact_mod_cast hb₂)]
      rw [hb₁_r, hb₂_r] at hliouv
      have h1 := mul_le_mul_of_nonneg_left hht₁ (by exact_mod_cast hb₁.le : (0 : ℝ) ≤ (b₁ : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hht₂ (by exact_mod_cast hb₂.le : (0 : ℝ) ≤ (b₂ : ℝ))
      have heq : (Module.finrank ℚ E : ℝ) *
            ((b₁ : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ) +
             (b₂ : ℝ) * NumberField.absLogHeight₁ (γ₂ : ℝ) + Real.log 2) =
          (b₁ : ℝ) * ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₁ : ℝ)) +
          (b₂ : ℝ) * ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ₂ : ℝ)) +
          (Module.finrank ℚ E : ℝ) * Real.log 2 := by ring
      linarith only [hliouv, h1, h2, heq]
    set M : ℕ := ⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊
    set q : ℕ := ⌊36 * A + 1 / 2⌋₊
    have hM_le : (M : ℝ) ≤ H := by
      have h1 : (M : ℝ) ≤ 4 / 5 * H + 1 / 2 := Nat.floor_le (by linarith only [hH21])
      linarith only [h1, hH21]
    have hq_le : (q : ℝ) ≤ 37 * A := by
      have h1 : (q : ℝ) ≤ 36 * A + 1 / 2 := Nat.floor_le (by linarith only [hA_ge])
      linarith only [h1, hA_ge]
    have hsqA_ge : 1 ≤ Real.sqrt A := by
      rw [Real.le_sqrt (by norm_num) hA_pos.le]; linarith only [hA_ge]
    have hsq1 : Real.sqrt ((M : ℝ) + 1) ≤ H * Real.sqrt A := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hA_pos.le]
      have : H ^ 2 ≤ H ^ 2 * A := le_mul_of_one_le_right (sq_nonneg H) hA_ge
      nlinarith only [hM_le, hH21, this]
    have hsq2 : Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) ≤ 7 * H * Real.sqrt A := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hA_pos.le]
      have hM2 : (M : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      have hqM2 : (q : ℝ) * (M : ℝ) ^ 2 ≤ 37 * A * H ^ 2 :=
        mul_le_mul hq_le hM2 (sq_nonneg _) (by positivity)
      have h1_le : 1 ≤ A * H ^ 2 := by nlinarith only [hA_ge, hH21]
      linarith only [hqM2, h1_le]
    have htau_le : Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1 ≤
        9 * H * Real.sqrt A := by
      have h1 : 1 ≤ H * Real.sqrt A := by nlinarith only [hH21, hsqA_ge]
      linarith only [hsq1, hsq2, h1]
    have h2tau : 2 * (Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1) *
        Real.sqrt A ≤ 18 * H * A := by
      have h1 := mul_le_mul_of_nonneg_right htau_le (Real.sqrt_nonneg A)
      have h2 : 9 * H * Real.sqrt A * Real.sqrt A = 9 * H * A := by
        rw [mul_assoc, Real.mul_self_sqrt hA_pos.le]
      linarith only [h1, h2]
    have hD_term : ((Module.finrank ℚ E : ℝ) + 1) * Real.log 2 ≤ 3 * H * A := by
      have h1 : ((Module.finrank ℚ E : ℝ) + 1) * Real.log 2 ≤ (Module.finrank ℚ E : ℝ) + 1 :=
        mul_le_of_le_one_right (by positivity) hlog2_lt.le
      have h2 : (Module.finrank ℚ E : ℝ) + 1 ≤ 3 * H := by linarith only [hHD, hH21]
      have h3 : 3 * H ≤ 3 * H * A := le_mul_of_one_le_right (by positivity) hA_ge
      linarith only [h1, h2, h3]
    have htot : 21 * H * A < 2434 / 100 * H ^ 2 * A := by
      have hq : 21 * H < 2434 / 100 * H ^ 2 := by nlinarith only [hH21]
      exact mul_lt_mul_of_pos_right hq hA_pos
    linarith only [hlog_step, hliouv_le, hsmall, h2tau, hD_term, htot]

end

/-! ### Generic Hölder + Lattice-Diamond Fourth-Moment Bound -/

private noncomputable abbrev holderK4 (M q : ℕ) (a₁ a₂ T : ℝ) : ℝ :=
  (9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) + 6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)) ^
      ((3 : ℝ) / 4) *
    (2 / (15 * (a₁ * a₂))) ^ ((1 : ℝ) / 4) * (T + (a₁ + a₂) / 2) ^ ((3 : ℝ) / 2)

private lemma holder_diamond_bound {M q : ℕ} (hM : 1 ≤ M)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T)
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T)
    (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, (f p) ^ 4 ≤
      2 / (15 * a₁ * a₂) * C * (T + (a₁ + a₂) / 2) ^ 6)
    (σ : Equiv.Perm (Fin (LaurentZero.liftedTriSet M q 0).card)) :
    ∑ i : Fin (LaurentZero.liftedTriSet M q 0).card,
        |((idx i).val.2 : ℝ) - (M : ℝ)| * |f (pts (σ i))| ≤
      holderK4 M q a₁ a₂ T * C ^ ((1 : ℝ) / 4) := by
  classical
  let N := (LaurentZero.liftedTriSet M q 0).card
  set L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
    6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
  set R : ℝ := T + (a₁ + a₂) / 2
  have hholder := LaurentMoment.sum_abs_mul_le_holder_four_thirds
    (fun i : Fin N ↦ ((idx i).val.2 : ℝ) - (M : ℝ)) (fun j : Fin N ↦ f (pts j)) σ
  have hsum_u : ∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| ^ ((4 : ℝ) / 3) ≤ L43 := by
    have heq : ∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| ^ ((4 : ℝ) / 3) =
        ∑ p ∈ LaurentZero.liftedTriSet M q 0, |((p.2 : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) := by
      rw [Equiv.sum_comp idx (fun p : ↥(LaurentZero.liftedTriSet M q 0) ↦
        |((p.val.2 : ℝ) - (M : ℝ))| ^ ((4 : ℝ) / 3))]
      rw [Finset.sum_coe_sort (LaurentZero.liftedTriSet M q 0)
        (fun p : ℕ × ℕ ↦ |((p.2 : ℝ) - (M : ℝ))| ^ ((4 : ℝ) / 3))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    rw [heq]
    exact LaurentMoment.sum_rpow_four_thirds_liftedTriSet_le hM
  have hsum_v : ∑ j : Fin N, |f (pts j)| ^ (4 : ℕ) ≤
      2 / (15 * (a₁ * a₂)) * C * R ^ 6 := by
    have h4 : ∀ j : Fin N, |f (pts j)| ^ (4 : ℕ) = (f (pts j)) ^ 4 := fun j ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    simp_rw [h4]
    have himg : ∑ j : Fin N, (f (pts j)) ^ 4 =
        ∑ p ∈ Finset.univ.image pts, (f p) ^ 4 :=
      (Finset.sum_image (s := (Finset.univ : Finset (Fin N))) (f := fun p : ℤ × ℤ ↦ (f p) ^ 4)
        (g := pts) fun _ _ _ _ h ↦ hpts_inj h).symm
    rw [himg]
    have hsub : Finset.univ.image pts ⊆ LaurentZero.latticeDiamond a₁ a₂ T := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact hpts_mem j
    have hle : ∑ p ∈ Finset.univ.image pts, (f p) ^ 4 ≤
        ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, (f p) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by positivity
    refine hle.trans ?_
    simpa only [R, mul_assoc] using hf
  have hR_nn : 0 ≤ R := by simp only [R]; linarith only [hT, ha₁, ha₂]
  have hL43_nn : 0 ≤ L43 := by simp only [L43]; positivity
  have h1 : (∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤
      L43 ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_u (by norm_num)
  have h2 : (∑ j : Fin N, |f (pts j)| ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤
      (2 / (15 * (a₁ * a₂)) * C * R ^ 6) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_v (by norm_num)
  have hsplit : (2 / (15 * (a₁ * a₂)) * C * R ^ 6) ^ ((1 : ℝ) / 4) =
      (2 / (15 * (a₁ * a₂))) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) * C ^ ((1 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hC, ← Real.rpow_natCast R 6, ← Real.rpow_mul hR_nn]
    norm_num; ring
  calc ∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| * |f (pts (σ i))|
      ≤ (∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
          (∑ j : Fin N, |f (pts j)| ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := hholder
    _ ≤ L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a₁ * a₂)) * C * R ^ 6) ^ ((1 : ℝ) / 4) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = holderK4 M q a₁ a₂ T * C ^ ((1 : ℝ) / 4) := by
        rw [hsplit]; simp only [holderK4, L43, R]; ring

private lemma holder_diamond_r_bound {M q : ℕ} (hM : 1 ≤ M)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T)
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T)
    (σ : Equiv.Perm (Fin (LaurentZero.liftedTriSet M q 0).card)) :
    ∑ i : Fin (LaurentZero.liftedTriSet M q 0).card,
        |((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)| ≤ holderK4 M q a₁ a₂ T / a₁ := by
  have h := holder_diamond_bound hM idx ha₁ ha₂ hT hpts_inj hpts_mem
    (fun p ↦ a₁ * (p.1 : ℝ)) zero_le_one
    (by simpa only [mul_one] using LaurentMoment.sum_fourth_r_latticeDiamond_le ha₁ ha₂ hT) σ
  simp only [Real.one_rpow, mul_one] at h
  rw [le_div_iff₀' ha₁, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le h
  rw [abs_mul, abs_of_pos ha₁]; ring

private lemma holder_diamond_s_bound {M q : ℕ} (hM : 1 ≤ M)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T)
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T)
    (σ : Equiv.Perm (Fin (LaurentZero.liftedTriSet M q 0).card)) :
    ∑ i : Fin (LaurentZero.liftedTriSet M q 0).card,
        |((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)| ≤ holderK4 M q a₁ a₂ T / a₂ := by
  have h := holder_diamond_bound hM idx ha₁ ha₂ hT hpts_inj hpts_mem
    (fun p ↦ a₂ * (p.2 : ℝ)) zero_le_one
    (by simpa only [mul_one] using LaurentMoment.sum_fourth_s_latticeDiamond_le ha₁ ha₂ hT) σ
  simp only [Real.one_rpow, mul_one] at h
  rw [le_div_iff₀' ha₂, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le h
  rw [abs_mul, abs_of_pos ha₂]; ring

/-! ### Finite-Place (Ultrametric) Interpolation Determinant Bound -/

private lemma adicAbv_sum_le {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {ι : Type*} (s : Finset ι)
    (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, NumberField.HeightOneSpectrum.adicAbv K v (f i) ≤ B) :
    NumberField.HeightOneSpectrum.adicAbv K v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma adicAbv_multichoose_le_one {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) (m : ℤ) :
    NumberField.HeightOneSpectrum.adicAbv K v
      (((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ K)).eval (m : K)) ≤ 1 := by
  have hmem := TauCeti.eval_map_multichoose_X_add_one_comp_C_mul_X_mem_range_intCast
    (K := K) k 1 (x := (m : K)) ⟨m, by simp⟩
  simp only [Int.cast_one, map_one, one_mul, Polynomial.comp_X] at hmem
  rcases hmem with ⟨z, hz⟩
  rw [← hz]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one K v z

private lemma pos_zpow_le_exp_abs_log {x : ℝ} (hx : 0 < x) (n : ℤ) :
    x ^ n ≤ Real.exp (|(n : ℝ)| * |Real.log x|) := by
  have heq : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hx, Real.rpow_intCast]
  rw [heq]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul _ _))

public section

/-- Ultrametric upper bound for $\log |\Delta|_v$ at any finite place $v$ of $E$. -/
theorem ultrametric_interp_det_bound {E : IntermediateField ℚ ℝ} [NumberField E]
    {M q : ℕ} (hM : 1 ≤ M)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T)
    {γ₁ γ₂ : E} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) {b₁ b₂ : ℤ}
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T)
    (hdet : (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let R : ℝ := T + (a₁ + a₂) / 2
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a₁ * a₂))) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    Real.log (NumberField.HeightOneSpectrum.adicAbv E v
      (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det) ≤
      K4 / a₁ * |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₁)| +
      K4 / a₂ * |Real.log (NumberField.HeightOneSpectrum.adicAbv E v γ₂)| := by
  intro L43 R K4
  let N := (LaurentZero.liftedTriSet M q 0).card
  let abv := NumberField.HeightOneSpectrum.adicAbv E v
  let mat : Matrix (Fin N) (Fin N) E := Matrix.of fun i j : Fin N ↦
    ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
        (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
      (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))
  have hv₁ : 0 < abv γ₁ := abv.pos hγ₁
  have hv₂ : 0 < abv γ₂ := abv.pos hγ₂
  have hvΔ : 0 < abv mat.det := abv.pos hdet
  set B : ℝ := Real.exp (K4 / a₁ * |Real.log (abv γ₁)| + K4 / a₂ * |Real.log (abv γ₂)|)
  have hdet_le : abv mat.det ≤ B := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine adicAbv_sum_le v Finset.univ _ (Real.exp_pos _).le fun σ _ ↦ ?_
    have hsign_eq : abv (Equiv.Perm.sign σ • (1 : E)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hsmul : abv (Equiv.Perm.sign σ • ∏ i : Fin N, mat.transpose (σ i) i) =
        ∏ i : Fin N, abv (mat i (σ i)) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, map_prod, Matrix.transpose_apply]
    rw [hsmul]
    have hterm : ∀ i : Fin N,
        abv (mat i (σ i)) ≤
        Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)| * |Real.log (abv γ₁)|) *
        Real.exp (|((idx i).val.2 : ℝ) -
            (M : ℝ)| * |((pts (σ i)).2 : ℝ)| * |Real.log (abv γ₂)|) := by
      intro i
      simp only [mat, Matrix.of_apply, map_mul]
      have hm1 := adicAbv_multichoose_le_one (K := E) v (idx i).val.1
        ((pts (σ i)).1 * b₂ + (pts (σ i)).2 * b₁)
      have hm2 : abv ((γ₁ ^ (pts (σ i)).1 * γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))) =
          (abv γ₁) ^ ((pts (σ i)).1 * (((idx i).val.2 : ℤ) - (M : ℤ))) *
          (abv γ₂) ^ ((pts (σ i)).2 * (((idx i).val.2 : ℤ) - (M : ℤ))) := by
        rw [map_zpow₀, map_mul, map_zpow₀, map_zpow₀, mul_zpow, ← zpow_mul, ← zpow_mul]
      rw [hm2]
      have hp1 : (abv γ₁) ^ ((pts (σ i)).1 * (((idx i).val.2 : ℤ) - (M : ℤ))) ≤
          Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)| *
            |Real.log (abv γ₁)|) := by
        refine (pos_zpow_le_exp_abs_log hv₁ _).trans_eq ?_
        congr 1; push_cast; rw [abs_mul]; ring
      have hp2 : (abv γ₂) ^ ((pts (σ i)).2 * (((idx i).val.2 : ℤ) - (M : ℤ))) ≤
          Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)| *
            |Real.log (abv γ₂)|) := by
        refine (pos_zpow_le_exp_abs_log hv₂ _).trans_eq ?_
        congr 1; push_cast; rw [abs_mul]; ring
      calc abv _ * ((abv γ₁) ^ _ * (abv γ₂) ^ _)
          ≤ 1 * (Real.exp _ * Real.exp _) :=
            mul_le_mul hm1 (mul_le_mul hp1 hp2 (zpow_nonneg (abv.nonneg _) _) (Real.exp_pos _).le)
              (mul_nonneg (zpow_nonneg (abv.nonneg _) _) (zpow_nonneg (abv.nonneg _) _))
              zero_le_one
        _ = _ := one_mul _
    calc ∏ i : Fin N, abv (mat i (σ i))
        ≤ ∏ i : Fin N, (Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)| *
              |Real.log (abv γ₁)|) *
            Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)| *
              |Real.log (abv γ₂)|)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ abv.nonneg _) (fun i _ ↦ hterm i)
      _ = Real.exp ((∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)|) *
              |Real.log (abv γ₁)| +
            (∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)|) *
              |Real.log (abv γ₂)|) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
            Finset.sum_mul, Finset.sum_mul]
      _ ≤ B := by
          refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_right
              (holder_diamond_r_bound hM idx ha₁ ha₂ hT hpts_inj hpts_mem σ) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (holder_diamond_s_bound hM idx ha₁ ha₂ hT hpts_inj hpts_mem σ) (abs_nonneg _)
  have hlog := Real.log_le_log hvΔ hdet_le
  rwa [Real.log_exp] at hlog

end

/-! ### Archimedean and Distinguished Real-Place Determinant Bounds -/

private lemma log_factorial_mul_chebProd_le {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {B_cheb : ℝ} (hB : 0 < B_cheb) :
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    Real.log ((N.factorial : ℝ) *
      ∏ i : Fin N, (2 * (B_cheb / 2) ^ (idx i).val.1 / ((idx i).val.1.factorial : ℝ))) ≤
      sum_k * Real.log (B_cheb / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 := by
  intro N sum_k
  have hN_pos : 1 ≤ N := by
    have hcard := LaurentZero.card_liftedTriSet M q 0
    have : N = q * M ^ 2 + (2 * M + 1) := by simpa only [N, zero_add, mul_one] using hcard
    omega
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hterm_pos : ∀ i : Fin N,
      0 < 2 * (B_cheb / 2) ^ (idx i).val.1 / ((idx i).val.1.factorial : ℝ) := fun i ↦ by
    have : (0 : ℝ) < ((idx i).val.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hprod_pos :
      0 < ∏ i : Fin N, (2 * (B_cheb / 2) ^ (idx i).val.1 / ((idx i).val.1.factorial : ℝ)) :=
    Finset.prod_pos fun i _ ↦ hterm_pos i
  rw [Real.log_mul hfac_pos.ne' hprod_pos.ne',
    Real.log_prod fun i _ ↦ (hterm_pos i).ne']
  have hlog_term : ∀ i : Fin N,
      Real.log (2 * (B_cheb / 2) ^ (idx i).val.1 / ((idx i).val.1.factorial : ℝ)) =
        Real.log 2 + ((idx i).val.1 : ℝ) * Real.log (B_cheb / 2) -
          Real.log ((idx i).val.1.factorial : ℝ) := fun i ↦ by
    have hfi : (0 : ℝ) < ((idx i).val.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [Real.log_div (by positivity) hfi.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  simp_rw [hlog_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum2 : ∑ _i : Fin N, Real.log 2 = (N : ℝ) * Real.log 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsumk : ∑ i : Fin N, ((idx i).val.1 : ℝ) * Real.log (B_cheb / 2) =
      sum_k * Real.log (B_cheb / 2) := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Equiv.sum_comp idx (fun p : ↥(LaurentZero.liftedTriSet M q 0) ↦ (p.val.1 : ℝ))]
    exact Finset.sum_coe_sort (LaurentZero.liftedTriSet M q 0) (fun p : ℕ × ℕ ↦ (p.1 : ℝ))
  have hsumf : ∑ i : Fin N, Real.log ((idx i).val.1.factorial : ℝ) =
      ∑ p ∈ LaurentZero.liftedTriSet M q 0, Real.log ((p.1).factorial : ℝ) := by
    rw [Equiv.sum_comp idx
      (fun p : ↥(LaurentZero.liftedTriSet M q 0) ↦ Real.log ((p.val.1).factorial : ℝ))]
    exact Finset.sum_coe_sort (LaurentZero.liftedTriSet M q 0)
      (fun p : ℕ × ℕ ↦ Real.log ((p.1).factorial : ℝ))
  rw [hsum2, hsumk, hsumf]
  have hNfac := LaurentMoment.log_factorial_le_mul_log hN_pos
  have hkfac := LaurentMoment.sum_log_factorial_liftedTriSet_ge hM hq
  linarith only [hNfac, hkfac]

private lemma ringHom_map_interp_det {E : IntermediateField ℚ ℝ}
    {M q : ℕ}
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    (γ₁ γ₂ : E) (b₁ b₂ : ℤ)
    (pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ) (φ : E →+* ℂ) :
    φ (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det =
      (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ ℂ)).eval
            ((((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ) : ℂ) *
          (φ γ₁ ^ (pts j).1 * φ γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_zpow₀]
  congr 1
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, Subsingleton.elim (φ.comp (algebraMap ℚ E))
    (algebraMap ℚ ℂ), ← Polynomial.eval_map, map_intCast, Complex.ofReal_intCast]

private lemma norm_eval_chebyshevScaled_map_le {B x : ℝ} (hB : 0 < B) (hx : |x| ≤ B) (k : ℕ) :
    ‖((LaurentAnalytic.chebyshevScaled B k).map (algebraMap ℝ ℂ)).eval (x : ℂ)‖ ≤
      2 * (B / 2) ^ k / (k.factorial : ℝ) := by
  have heq : ((LaurentAnalytic.chebyshevScaled B k).map (algebraMap ℝ ℂ)).eval (x : ℂ) =
      (((LaurentAnalytic.chebyshevScaled B k).eval x : ℝ) : ℂ) := by
    simpa [Polynomial.eval_map, Polynomial.eval₂_id, RingHom.comp_id,
      Complex.coe_algebraMap] using
      (Polynomial.hom_eval₂ (LaurentAnalytic.chebyshevScaled B k) (RingHom.id ℝ)
        (algebraMap ℝ ℂ) x).symm
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact LaurentAnalytic.abs_eval_chebyshevScaled_le hB hx k

public section

/-- Archimedean upper bound for $\log |\Delta|_w$ at any infinite place $w$ of $E$. -/
theorem archimedean_interp_det_bound {E : IntermediateField ℚ ℝ}
    {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {a₁ a₂ T B_cheb : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T) (hB : 0 < B_cheb)
    {γ₁ γ₂ : E} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) {b₁ b₂ : ℤ}
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T)
    (hx_le : ∀ j, |(((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)| ≤ B_cheb)
    (hdet : (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det ≠ 0)
    (w : NumberField.InfinitePlace E) :
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let R : ℝ := T + (a₁ + a₂) / 2
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a₁ * a₂))) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    Real.log (w (Matrix.of fun i j : Fin N ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det) ≤
      (sum_k * Real.log (B_cheb / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) +
      K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)| := by
  intro N sum_k L43 R K4
  set φ : E →+* ℂ := w.embedding
  set x : Fin N → ℝ := fun j ↦ (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)
  set P_cheb : ℝ := ∏ i : Fin N, (2 * (B_cheb / 2) ^ (idx i).val.1 / ((idx i).val.1.factorial : ℝ))
  have hw₁ : 0 < w γ₁ := NumberField.InfinitePlace.pos_iff.mpr hγ₁
  have hw₂ : 0 < w γ₂ := NumberField.InfinitePlace.pos_iff.mpr hγ₂
  have hwΔ : 0 < w (Matrix.of fun i j : Fin N ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det :=
    NumberField.InfinitePlace.pos_iff.mpr hdet
  have hP_pos : 0 < P_cheb := Finset.prod_pos fun i _ ↦ by
    have : (0 : ℝ) < ((idx i).val.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hdet_eq : φ (Matrix.of fun i j : Fin N ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det =
      (Matrix.of fun i j : Fin N ↦
        ((LaurentAnalytic.chebyshevScaled B_cheb (idx i).val.1).map (algebraMap ℝ ℂ)).eval
            (x j : ℂ) *
          (φ γ₁ ^ (pts j).1 * φ γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det := by
    rw [ringHom_map_interp_det idx γ₁ γ₂ b₁ b₂ pts φ]
    exact LaurentAnalytic.det_multichoose_eq_det_chebyshev hB.ne' idx x
      (fun l j ↦ (φ γ₁ ^ (pts j).1 * φ γ₂ ^ (pts j).2) ^ ((l : ℤ) - (M : ℤ)))
  have hnorm_le : w (Matrix.of fun i j : Fin N ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det ≤
      ((N.factorial : ℝ) * P_cheb) *
        Real.exp (K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)|) := by
    rw [← NumberField.InfinitePlace.norm_embedding_eq w, hdet_eq,
      ← Matrix.det_transpose, Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hperm_le : ∀ σ : Equiv.Perm (Fin N),
        ‖Equiv.Perm.sign σ • ∏ i : Fin N,
          (((LaurentAnalytic.chebyshevScaled B_cheb (idx i).val.1).map (algebraMap ℝ ℂ)).eval
              (x (σ i) : ℂ) *
            (φ γ₁ ^ (pts (σ i)).1 * φ γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ)))‖ ≤
          P_cheb * Real.exp (K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)|) := by
      intro σ
      have hsmul : ‖Equiv.Perm.sign σ • ∏ i : Fin N,
            (((LaurentAnalytic.chebyshevScaled B_cheb (idx i).val.1).map (algebraMap ℝ ℂ)).eval
                (x (σ i) : ℂ) *
              (φ γ₁ ^ (pts (σ i)).1 * φ γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ)))‖ =
          (∏ i : Fin N,
            ‖((LaurentAnalytic.chebyshevScaled B_cheb (idx i).val.1).map (algebraMap ℝ ℂ)).eval
                (x (σ i) : ℂ)‖) *
          (∏ i : Fin N,
            ‖(φ γ₁ ^ (pts (σ i)).1 * φ γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))‖) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, norm_prod, Finset.prod_mul_distrib]
      rw [hsmul]
      have hcheb_le : ∏ i : Fin N,
          ‖((LaurentAnalytic.chebyshevScaled B_cheb (idx i).val.1).map (algebraMap ℝ ℂ)).eval
              (x (σ i) : ℂ)‖ ≤ P_cheb :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          norm_eval_chebyshevScaled_map_le hB (hx_le (σ i)) (idx i).val.1
      have hexp_le : ∏ i : Fin N,
          ‖(φ γ₁ ^ (pts (σ i)).1 * φ γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))‖ ≤
          Real.exp (K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)|) := by
        have hterm : ∀ i : Fin N,
            ‖(φ γ₁ ^ (pts (σ i)).1 * φ γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))‖ ≤
            Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)| *
                |Real.log (w γ₁)|) *
              Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)| *
                |Real.log (w γ₂)|) := by
          intro i
          rw [norm_zpow, norm_mul, norm_zpow, norm_zpow,
            NumberField.InfinitePlace.norm_embedding_eq w γ₁,
            NumberField.InfinitePlace.norm_embedding_eq w γ₂,
            mul_zpow, ← zpow_mul, ← zpow_mul]
          refine mul_le_mul ?_ ?_ (zpow_nonneg hw₂.le _) (Real.exp_pos _).le
          · refine (pos_zpow_le_exp_abs_log hw₁ _).trans_eq ?_
            congr 1; push_cast; rw [abs_mul]; ring
          · refine (pos_zpow_le_exp_abs_log hw₂ _).trans_eq ?_
            congr 1; push_cast; rw [abs_mul]; ring
        calc ∏ i : Fin N,
              ‖(φ γ₁ ^ (pts (σ i)).1 * φ γ₂ ^ (pts (σ i)).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))‖
            ≤ ∏ i : Fin N, (Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)| *
                  |Real.log (w γ₁)|) *
                Real.exp (|((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)| *
                  |Real.log (w γ₂)|)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hterm i
          _ = Real.exp ((∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).1 : ℝ)|) *
                  |Real.log (w γ₁)| +
                (∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| * |((pts (σ i)).2 : ℝ)|) *
                  |Real.log (w γ₂)|) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,
                Finset.sum_mul, Finset.sum_mul]
          _ ≤ Real.exp (K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)|) := by
              refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
              · exact mul_le_mul_of_nonneg_right
                  (holder_diamond_r_bound hM idx ha₁ ha₂ hT hpts_inj hpts_mem σ) (abs_nonneg _)
              · exact mul_le_mul_of_nonneg_right
                  (holder_diamond_s_bound hM idx ha₁ ha₂ hT hpts_inj hpts_mem σ) (abs_nonneg _)
      exact mul_le_mul hcheb_le hexp_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hP_pos.le
    calc ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • _‖
        ≤ ∑ _σ : Equiv.Perm (Fin N),
            (P_cheb * Real.exp (K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)|)) :=
          Finset.sum_le_sum fun σ _ ↦ hperm_le σ
      _ = ((N.factorial : ℝ) * P_cheb) *
            Real.exp (K4 / a₁ * |Real.log (w γ₁)| + K4 / a₂ * |Real.log (w γ₂)|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
  have hlog := Real.log_le_log hwΔ hnorm_le
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [Real.log_mul (mul_pos hfac_pos hP_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hcheb_log := log_factorial_mul_chebProd_le hM hq idx hB
  linarith only [hlog, hcheb_log]

/-- Sharp Schwarz-lemma upper bound for $\log |\Delta|_{w_0}$ at the distinguished real place
$w_0 : E \hookrightarrow \mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem distinguished_real_place_det_bound {E : IntermediateField ℚ ℝ}
    {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {A₁ A₂ A τ B_cheb c : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA : A = A₁ * A₂)
    (hτ : 1 ≤ τ) (hB : 0 < B_cheb) (hc : 1 / 3 ≤ c)
    (hcN : 1 ≤ c * ((LaurentZero.liftedTriSet M q 0).card : ℝ))
    {γ₁ γ₂ : E} (hγ₁ : 1 < (γ₁ : ℝ)) (hγ₂ : 1 < (γ₂ : ℝ))
    {b₁ b₂ : ℤ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h2T : 2 * (τ * Real.sqrt A) < (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂)
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ}
    (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond A₁ A₂ (τ * Real.sqrt A))
    (hx_le : ∀ j, |(((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)| ≤ B_cheb)
    (hdet : (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det ≠ 0)
    (hrem : (LaurentZero.liftedTriSet M q 0).card * (M : ℝ) *
        (3 + (6 : ℝ) ^ (c * ((LaurentZero.liftedTriSet M q 0).card : ℝ))) *
        |(b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤ 1) :
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    let x₁ : ℝ := Real.log (γ₁ : ℝ) / A₁
    let x₂ : ℝ := Real.log (γ₂ : ℝ) / A₂
    let K_eff : ℝ := ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k
    let w₀ : NumberField.InfinitePlace E :=
      NumberField.InfinitePlace.mk (Complex.ofRealHom.comp E.val.toRingHom)
    Real.log (w₀ (Matrix.of fun i j : Fin N ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det) ≤
      (sum_k * Real.log (B_cheb / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) +
      6 * K4 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) + 2 - K_eff * Real.log 6 := by
  intro N sum_k R L43 K4 x₁ x₂ K_eff w₀
  set φ₀ : E →+* ℂ := Complex.ofRealHom.comp E.val.toRingHom
  have hφ₀_real : NumberField.ComplexEmbedding.IsReal φ₀ := by
    ext z
    simp only [φ₀, RingHom.star_apply, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
      Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
  have hw₀_emb : w₀.embedding = φ₀ :=
    NumberField.InfinitePlace.embedding_mk_eq_of_isReal hφ₀_real
  have hA_pos : 0 < A := by rw [hA]; exact mul_pos hA₁ hA₂
  have hT_nn : 0 ≤ τ * Real.sqrt A := by positivity
  set Γ : ℝ := (b₁ : ℝ) * Real.log (γ₁ : ℝ) - (b₂ : ℝ) * Real.log (γ₂ : ℝ)
  set b' : ℝ := (b₁ : ℝ) / A₂ + (b₂ : ℝ) / A₁
  have hb'_pos : 0 < b' := by
    have : (0 : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb₁
    have : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb₂
    simp only [b']; positivity
  have hAb'_eq : A * b' = (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂ := by
    simp only [b', hA]; field_simp
  set lam₀ : ℝ := (x₁ + x₂) / b'
  set x_real : Fin N → ℝ := fun j ↦ (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : ℝ)
  set δ_real : Fin N → ℝ := fun j ↦
    (A₁ * ((pts j).1 : ℝ) - A₂ * ((pts j).2 : ℝ)) / (A * b') * Γ
  have hdecomp : ∀ j : Fin N,
      lam₀ * x_real j + δ_real j =
        ((pts j).1 : ℝ) * Real.log (γ₁ : ℝ) + ((pts j).2 : ℝ) * Real.log (γ₂ : ℝ) := by
    intro j
    have hAb'_ne : A * b' ≠ 0 := (mul_pos hA_pos hb'_pos).ne'
    have hsum_ne : (b₁ : ℝ) * A₁ + (b₂ : ℝ) * A₂ ≠ 0 := by linarith only [h2T, hT_nn]
    have h1 : A * b' * (lam₀ * x_real j + δ_real j) =
        A * b' * (((pts j).1 : ℝ) * Real.log (γ₁ : ℝ) + ((pts j).2 : ℝ) * Real.log (γ₂ : ℝ)) := by
      simp only [lam₀, x_real, δ_real, x₁, x₂, Γ, b', hA]
      push_cast
      field_simp [hA₁.ne', hA₂.ne', hsum_ne]
      ring
    exact mul_left_cancel₀ hAb'_ne h1
  have hlamx_eq : ∀ j : Fin N,
      lam₀ * x_real j = (x₁ * (A₁ * ((pts j).1 : ℝ)) + x₂ * (A₂ * ((pts j).2 : ℝ))) - δ_real j := by
    intro j
    have hlin : x₁ * (A₁ * ((pts j).1 : ℝ)) + x₂ * (A₂ * ((pts j).2 : ℝ)) =
        ((pts j).1 : ℝ) * Real.log (γ₁ : ℝ) + ((pts j).2 : ℝ) * Real.log (γ₂ : ℝ) := by
      simp only [x₁, x₂]; field_simp [hA₁.ne', hA₂.ne']
    linarith only [hdecomp j, hlin]
  have hδ_le : ∀ j : Fin N, |δ_real j| ≤ (1 / 2) * |Γ| := by
    intro j
    have hmem := (LaurentZero.mem_latticeDiamond hA₁ hA₂).mp (hpts_mem j)
    have hnum : |A₁ * ((pts j).1 : ℝ) - A₂ * ((pts j).2 : ℝ)| ≤ τ * Real.sqrt A := by
      calc |A₁ * ((pts j).1 : ℝ) - A₂ * ((pts j).2 : ℝ)|
          ≤ |A₁ * ((pts j).1 : ℝ)| + |A₂ * ((pts j).2 : ℝ)| := abs_sub _ _
        _ = A₁ * |((pts j).1 : ℝ)| + A₂ * |((pts j).2 : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos hA₁, abs_of_pos hA₂]
        _ ≤ τ * Real.sqrt A := hmem
    have hden_pos : 0 < A * b' := mul_pos hA_pos hb'_pos
    have hfrac : |A₁ * ((pts j).1 : ℝ) - A₂ * ((pts j).2 : ℝ)| / (A * b') ≤ 1 / 2 := by
      rw [div_le_iff₀ hden_pos]; linarith only [hnum, h2T, hAb'_eq]
    simp only [δ_real, abs_mul, abs_div, abs_of_pos hden_pos]
    exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg Γ)
  have hγ₁_pos : 0 < (γ₁ : ℝ) := by linarith only [hγ₁]
  have hγ₂_pos : 0 < (γ₂ : ℝ) := by linarith only [hγ₂]
  set P : Fin N → ℂ[X] := fun i ↦
    (LaurentAnalytic.chebyshevScaled B_cheb (idx i).val.1).map (algebraMap ℝ ℂ)
  set a_vec : Fin N → ℂ := fun i ↦ ((((idx i).val.2 : ℤ) - (M : ℤ) : ℝ) * lam₀ : ℂ)
  set b_vec : Fin N → ℂ := fun i ↦ ((((idx i).val.2 : ℤ) - (M : ℤ) : ℝ) : ℂ)
  set x_vec : Fin N → ℂ := fun j ↦ (x_real j : ℂ)
  set δ_vec : Fin N → ℂ := fun j ↦ (δ_real j : ℂ)
  have hdet_eq : φ₀ (Matrix.of fun i j : Fin N ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det =
      (Matrix.of fun i j : Fin N ↦
        (P i).eval (x_vec j) * Complex.exp (a_vec i * x_vec j + b_vec i * δ_vec j)).det := by
    rw [ringHom_map_interp_det idx γ₁ γ₂ b₁ b₂ pts φ₀]
    rw [LaurentAnalytic.det_multichoose_eq_det_chebyshev hB.ne' idx x_real
      (fun l j ↦ (φ₀ γ₁ ^ (pts j).1 * φ₀ γ₂ ^ (pts j).2) ^ ((l : ℤ) - (M : ℤ)))]
    congr 1; ext i j
    simp only [Matrix.of_apply, P, x_vec, a_vec, b_vec, δ_vec]
    congr 1
    have hpow_real : ((γ₁ : ℝ) ^ (pts j).1 * (γ₂ : ℝ) ^ (pts j).2) ^ (((idx i).val.2 : ℤ) -
        (M : ℤ)) =
        Real.exp ((((idx i).val.2 : ℤ) - (M : ℤ) : ℝ) *
          (((pts j).1 : ℝ) * Real.log (γ₁ : ℝ) + ((pts j).2 : ℝ) * Real.log (γ₂ : ℝ))) := by
      have h1 : Real.exp (((pts j).1 : ℝ) * Real.log (γ₁ : ℝ)) = (γ₁ : ℝ) ^ (pts j).1 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hγ₁_pos, Real.rpow_intCast]
      have h2 : Real.exp (((pts j).2 : ℝ) * Real.log (γ₂ : ℝ)) = (γ₂ : ℝ) ^ (pts j).2 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hγ₂_pos, Real.rpow_intCast]
      rw [← Int.cast_sub ((idx i).val.2 : ℤ) (M : ℤ),
        mul_comm (((((idx i).val.2 : ℤ) - (M : ℤ) : ℤ) : ℝ)),
        Real.exp_mul, Real.exp_add, h1, h2, Real.rpow_intCast]
    have hφ_pow : (φ₀ γ₁ ^ (pts j).1 * φ₀ γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ)) =
        ((((γ₁ : ℝ) ^ (pts j).1 * (γ₂ : ℝ) ^ (pts j).2) ^
          (((idx i).val.2 : ℤ) - (M : ℤ)) : ℝ) : ℂ) := by
      simp only [φ₀, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, IntermediateField.coe_val, Complex.ofRealHom_eq_coe,
        Complex.ofReal_zpow, Complex.ofReal_mul]
    rw [hφ_pow, hpow_real, Complex.ofReal_exp, ← hdecomp j]
    congr 1; push_cast; ring
  set P_cheb : ℝ := ∏ i : Fin N, (2 * (B_cheb / 2) ^ (idx i).val.1 / ((idx i).val.1.factorial : ℝ))
  have hP_pos : 0 < P_cheb := Finset.prod_pos fun i _ ↦ by
    have : (0 : ℝ) < ((idx i).val.1.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set E_sup : ℝ := 6 * K4 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) +
    (N : ℝ) * (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ|
  set M_sup : ℝ := ((N.factorial : ℝ) * P_cheb) * Real.exp E_sup
  have hM_sup_nn : 0 ≤ M_sup := by positivity
  have hdeg : ∀ i : Fin N, (P i).natDegree ≤ (idx i).val.1 := fun i ↦ by
    simp only [P]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      LaurentAnalytic.natDegree_chebyshevScaled hB.ne']
  have hbound : ∀ z w : ℂ, ‖z‖ ≤ 6 → ‖w‖ ≤ 2 * (6 : ℝ) ^ (c * (N : ℝ)) →
      ‖(Matrix.of fun i j : Fin N ↦
        (P i).eval (x_vec j) * Complex.exp (a_vec i * x_vec j * z + b_vec i * δ_vec j * w)).det‖ ≤
        M_sup := by
    intro z w hz hw
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hperm : ∀ σ : Equiv.Perm (Fin N),
        ‖Equiv.Perm.sign σ • ∏ i : Fin N,
          ((P i).eval (x_vec (σ i)) *
            Complex.exp (a_vec i * x_vec (σ i) * z + b_vec i * δ_vec (σ i) * w))‖ ≤
          P_cheb * Real.exp E_sup := by
      intro σ
      have hsmul : ‖Equiv.Perm.sign σ • ∏ i : Fin N,
            ((P i).eval (x_vec (σ i)) *
              Complex.exp (a_vec i * x_vec (σ i) * z + b_vec i * δ_vec (σ i) * w))‖ =
          (∏ i : Fin N, ‖(P i).eval (x_vec (σ i))‖) *
          (∏ i : Fin N, ‖Complex.exp (a_vec i * x_vec (σ i) * z +
            b_vec i * δ_vec (σ i) * w)‖) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, norm_prod, Finset.prod_mul_distrib]
      rw [hsmul]
      have hcheb_le : ∏ i : Fin N, ‖(P i).eval (x_vec (σ i))‖ ≤ P_cheb :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          norm_eval_chebyshevScaled_map_le hB (hx_le (σ i)) (idx i).val.1
      have hexp_le : ∏ i : Fin N,
          ‖Complex.exp (a_vec i * x_vec (σ i) * z + b_vec i * δ_vec (σ i) * w)‖ ≤
          Real.exp E_sup := by
        have hterm : ∀ i : Fin N,
            ‖Complex.exp (a_vec i * x_vec (σ i) * z + b_vec i * δ_vec (σ i) * w)‖ ≤
            Real.exp (6 * (|((idx i).val.2 : ℝ) - (M : ℝ)| *
                |x₁ * (A₁ * ((pts (σ i)).1 : ℝ)) + x₂ * (A₂ * ((pts (σ i)).2 : ℝ))|) +
              (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ|) := by
          intro i
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
          have hlM_le : |((idx i).val.2 : ℝ) - (M : ℝ)| ≤ (M : ℝ) := by
            have hmem := (LaurentZero.mem_liftedTriSet.mp (idx i).property).1
            have hl2M : ((idx i).val.2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hmem
            have hl0 : (0 : ℝ) ≤ ((idx i).val.2 : ℝ) := Nat.cast_nonneg _
            rw [abs_le]; exact ⟨by linarith only [hl0], by linarith only [hl2M]⟩
          have ha_norm : ‖a_vec i * x_vec (σ i) * z‖ ≤
              6 * (|((idx i).val.2 : ℝ) - (M : ℝ)| *
                |x₁ * (A₁ * ((pts (σ i)).1 : ℝ)) + x₂ * (A₂ * ((pts (σ i)).2 : ℝ))|) +
              3 * (M : ℝ) * |Γ| := by
            have heq_ax : a_vec i * x_vec (σ i) =
                (((((idx i).val.2 : ℝ) - (M : ℝ)) * (lam₀ * x_real (σ i)) : ℝ) : ℂ) := by
              simp only [a_vec, x_vec]; push_cast; ring
            rw [norm_mul, heq_ax, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have h1 : |lam₀ * x_real (σ i)| ≤
                |x₁ * (A₁ * ((pts (σ i)).1 : ℝ)) + x₂ * (A₂ * ((pts (σ i)).2 : ℝ))| +
                  1 / 2 * |Γ| := by
              rw [hlamx_eq (σ i)]
              exact (abs_sub _ _).trans (add_le_add le_rfl (hδ_le (σ i)))
            have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (((idx i).val.2 : ℝ) - (M : ℝ)))
            have h3 := mul_le_mul h2 hz (norm_nonneg z) (by positivity)
            have h4 : |((idx i).val.2 : ℝ) - (M : ℝ)| * (1 / 2 * |Γ|) * 6 ≤ 3 * (M : ℝ) * |Γ| := by
              have := mul_le_mul_of_nonneg_right hlM_le (by positivity : 0 ≤ 3 * |Γ|)
              linarith only [this]
            linarith only [h3, h4]
          have hb_norm : ‖b_vec i * δ_vec (σ i) * w‖ ≤
              (M : ℝ) * (6 : ℝ) ^ (c * (N : ℝ)) * |Γ| := by
            have heq_bδ : b_vec i * δ_vec (σ i) =
                (((((idx i).val.2 : ℝ) - (M : ℝ)) * δ_real (σ i) : ℝ) : ℂ) := by
              simp only [b_vec, δ_vec]; push_cast; ring
            rw [norm_mul, heq_bδ, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have h1 : |((idx i).val.2 : ℝ) - (M : ℝ)| * |δ_real (σ i)| ≤
                (M : ℝ) * (1 / 2 * |Γ|) :=
              mul_le_mul hlM_le (hδ_le (σ i)) (abs_nonneg _) (Nat.cast_nonneg M)
            have h2 := mul_le_mul h1 hw (norm_nonneg w) (by positivity)
            linarith only [h2]
          calc ‖a_vec i * x_vec (σ i) * z + b_vec i * δ_vec (σ i) * w‖
              ≤ ‖a_vec i * x_vec (σ i) * z‖ + ‖b_vec i * δ_vec (σ i) * w‖ := norm_add_le _ _
            _ ≤ _ := by linarith only [ha_norm, hb_norm]
        calc ∏ i : Fin N, ‖Complex.exp (a_vec i * x_vec (σ i) * z + b_vec i * δ_vec (σ i) * w)‖
            ≤ ∏ i : Fin N, Real.exp (6 * (|((idx i).val.2 : ℝ) - (M : ℝ)| *
                  |x₁ * (A₁ * ((pts (σ i)).1 : ℝ)) + x₂ * (A₂ * ((pts (σ i)).2 : ℝ))|) +
                (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ|) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hterm i
          _ = Real.exp (6 * (∑ i : Fin N, |((idx i).val.2 : ℝ) - (M : ℝ)| *
                  |x₁ * (A₁ * ((pts (σ i)).1 : ℝ)) + x₂ * (A₂ * ((pts (σ i)).2 : ℝ))|) +
                (N : ℝ) * (M : ℝ) * (3 + (6 : ℝ) ^ (c * (N : ℝ))) * |Γ|) := by
              rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              congr 1; ring
          _ ≤ Real.exp E_sup := by
              refine Real.exp_le_exp.mpr ?_
              have hC_nn : 0 ≤ x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4 := by positivity
              have hmom := holder_diamond_bound hM idx hA₁ hA₂ hT_nn hpts_inj hpts_mem
                (fun p ↦ x₁ * (A₁ * (p.1 : ℝ)) + x₂ * (A₂ * (p.2 : ℝ))) hC_nn
                (LaurentMoment.sum_fourth_linComb_latticeDiamond_le hA₁ hA₂ hT_nn x₁ x₂) σ
              simp only [holderK4, ← hA] at hmom
              have h6 := mul_le_mul_of_nonneg_left hmom (by norm_num : (0 : ℝ) ≤ 6)
              simp only [E_sup]; linarith only [h6]
      exact mul_le_mul hcheb_le hexp_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hP_pos.le
    calc ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • _‖
        ≤ ∑ _σ : Equiv.Perm (Fin N), (P_cheb * Real.exp E_sup) :=
          Finset.sum_le_sum fun σ _ ↦ hperm σ
      _ = M_sup := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          simp only [M_sup]; ring
  have hschwarz := LaurentAnalytic.interp_det_schwarz_bound hdeg x_vec a_vec b_vec δ_vec
    (by norm_num : (1 : ℝ) < 6) hc hM_sup_nn hbound
  have hsum_idx : ∑ i : Fin N, ((idx i).val.1 : ℝ) = sum_k := by
    rw [Equiv.sum_comp idx (fun p : ↥(LaurentZero.liftedTriSet M q 0) ↦ (p.val.1 : ℝ))]
    exact Finset.sum_coe_sort (LaurentZero.liftedTriSet M q 0) (fun p : ℕ × ℕ ↦ (p.1 : ℝ))
  rw [hsum_idx] at hschwarz
  have hw₀Δ : 0 < w₀ (Matrix.of fun i j : Fin N ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
          (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det :=
    NumberField.InfinitePlace.pos_iff.mpr hdet
  have hnorm_w₀ : w₀ (Matrix.of fun i j : Fin N ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ E)).eval
            (((pts j).1 * b₂ + (pts j).2 * b₁ : ℤ) : E) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).val.2 : ℤ) - (M : ℤ))).det ≤
      2 * M_sup * (6 : ℝ) ^ (-K_eff) := by
    rw [← NumberField.InfinitePlace.norm_embedding_eq w₀, hw₀_emb, hdet_eq]
    exact hschwarz
  have hlog := Real.log_le_log hw₀Δ hnorm_w₀
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hM_sup_pos : 0 < M_sup := mul_pos (mul_pos hfac_pos hP_pos) (Real.exp_pos _)
  rw [Real.log_mul (mul_pos two_pos hM_sup_pos).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_mul two_pos.ne' hM_sup_pos.ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 6)] at hlog
  simp only [M_sup] at hlog
  rw [Real.log_mul (mul_pos hfac_pos hP_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hcheb_log := log_factorial_mul_chebProd_le hM hq idx hB
  have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have _ := hcN
  have _ := hτ
  simp only [E_sup] at hlog
  linarith only [hlog, hcheb_log, hlog2_lt, hrem]

end

end LaurentProof
