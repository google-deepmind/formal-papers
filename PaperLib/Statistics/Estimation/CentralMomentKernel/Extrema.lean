module

public import PaperLib.Statistics.Estimation.CentralMomentKernel.Basic
import PaperLib.Statistics.Estimation.CentralMomentKernel.Calculus

/-!
# Sharp Box Extrema and Monotone-Slice Images of Heffernan's Kernel

This module establishes the global extremal bounds and monotone-slice image characterization of
Heffernan's degree-`k` central moment kernel `PaperLib.ProbabilityTheory.heffernanKernel`:

- Parity-dependent mode index `heffernanModeIndex` (`(3 + (-1)^k) / 2`) and lower extremal
  coefficient `heffernanLowerCoeff` (`-\binom{k}{m_k}^{-1}`).
- Sharp closed-box bounds (`heffernanKernel_le_of_mem_Icc`, `le_heffernanKernel_of_mem_Icc`)
  over `[a, b]^k` for all `2 ≤ k`.
- Strict interior open-interval bounds (`heffernanKernel_strictMono_mem_Ioo`) and exact
  open-interval image characterizations (`image_heffernanKernel_strictMono_endpoints_eq_Ioo`,
  `image_heffernanKernel_strictMono_eq_Ioo`) for strictly increasing tuples (`3 ≤ k`), together
  with the `k = 2` singleton sharpness witness
  (`image_heffernanKernel_two_strictMono_eq_singleton`).

## Main definitions

- `PaperLib.ProbabilityTheory.heffernanModeIndex`: parity-dependent binomial index
  `(3 + (-1)^k) / 2`.
- `PaperLib.ProbabilityTheory.heffernanLowerCoeff`: sharp lower extremal coefficient
  `-\binom{k}{(3 + (-1)^k)/2}^{-1}` of `heffernanKernel k`.

## Main results

- `PaperLib.ProbabilityTheory.heffernanModeIndex_eq_ite`,
  `PaperLib.ProbabilityTheory.cast_heffernanModeIndex`,
  `PaperLib.ProbabilityTheory.heffernanLowerCoeff_def`.
- `PaperLib.ProbabilityTheory.heffernanKernel_le_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.le_heffernanKernel_of_mem_Icc`.
- `PaperLib.ProbabilityTheory.heffernanKernel_strictMono_mem_Ioo`,
  `PaperLib.ProbabilityTheory.image_heffernanKernel_strictMono_endpoints_eq_Ioo`,
  `PaperLib.ProbabilityTheory.image_heffernanKernel_strictMono_eq_Ioo`,
  `PaperLib.ProbabilityTheory.image_heffernanKernel_two_strictMono_eq_singleton`.

## References

- P. M. Heffernan, *Unbiased Estimation of Central Moments by using U-statistics*,
  J. R. Statist. Soc. B **59** (1997), no. 4, 861–863, DOI: `10.1111/1467-9868.00102`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  ISBN `978-0-521-78450-4`, DOI: `10.1017/cbo9780511802256`.
* Li Tuobang, *Robust estimations from distribution structures: II. Central Moments*,
  arXiv:2403.14570 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset Filter
open scoped BigOperators Interval Topology

namespace PaperLib.ProbabilityTheory

section Extrema

/-- Parity-dependent binomial index `(3 + (-1)^k) / 2` (`2` for even `k`, `1` for odd `k`). -/
def heffernanModeIndex (k : ℕ) : ℕ :=
  (3 + (-1 : ℤ) ^ k).toNat / 2

@[simp]
lemma heffernanModeIndex_eq_ite (k : ℕ) :
    heffernanModeIndex k = if Even k then 2 else 1 := by
  rw [heffernanModeIndex]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by ring⟩
    simp [he, pow_mul]
  · have hne : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp [hne, pow_add, pow_mul]

/-- Compatibility of `heffernanModeIndex` with the real expression `(3 + (-1)^k) / 2`. -/
lemma cast_heffernanModeIndex (k : ℕ) :
    ((heffernanModeIndex k : ℕ) : ℝ) = (3 + (-1 : ℝ) ^ k) / 2 := by
  rw [heffernanModeIndex_eq_ite]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by ring⟩
    simp [he, pow_mul]
    norm_num
  · have hne : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp [hne, pow_add, pow_mul]
    norm_num

/-- Sharp lower extremal coefficient `-\binom{k}{(3 + (-1)^k)/2}^{-1}` of `heffernanKernel k`. -/
noncomputable def heffernanLowerCoeff (k : ℕ) : ℝ :=
  -((k.choose (heffernanModeIndex k) : ℝ)⁻¹)

lemma heffernanLowerCoeff_def (k : ℕ) :
    heffernanLowerCoeff k = -((k.choose (heffernanModeIndex k) : ℝ)⁻¹) := by
  rw [heffernanLowerCoeff]

private noncomputable def twoPtUnitVal (k r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1 + r) * (k.choose r : ℝ)⁻¹

private lemma choose_mono_le_half {k a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ k) :
    k.choose a ≤ k.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine (ih (by omega)).trans ?_
    have h := Nat.choose_succ_right_eq k m
    have hmul : k.choose m * (m + 1) ≤ k.choose (m + 1) * (m + 1) := by
      rw [h]
      exact Nat.mul_le_mul_left _ (by omega : m + 1 ≤ k - m)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)

private lemma choose_ge_self {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    k ≤ k.choose r := by
  rcases le_or_gt (2 * r) k with hle | hgt
  · exact (Nat.choose_one_right k).symm.le.trans (choose_mono_le_half hr1 hle)
  · calc
      k = k.choose 1 := (Nat.choose_one_right k).symm
      _ ≤ k.choose (k - r) := choose_mono_le_half (by omega) (by omega)
      _ = k.choose r := Nat.choose_symm (by omega)

private lemma choose_ge_two {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k - 2) :
    k.choose 2 ≤ k.choose r := by
  rcases le_or_gt (2 * r) k with hle | hgt
  · exact choose_mono_le_half hr2 hle
  · exact (choose_mono_le_half (by omega) (by omega)).trans_eq (Nat.choose_symm (by omega))

private lemma heffernanLowerCoeff_neg {k : ℕ} (hk : 2 ≤ k) :
    heffernanLowerCoeff k < 0 := by
  rw [heffernanLowerCoeff_def, heffernanModeIndex_eq_ite]
  have hm_le : (if Even k then 2 else 1) ≤ k := by split_ifs <;> omega
  have hpos : (0 : ℝ) < (k.choose (if Even k then 2 else 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm_le)
  linarith [inv_pos.mpr hpos]

private lemma neg_heffernanLowerCoeff_le_one {k : ℕ} (hk : 2 ≤ k) :
    -heffernanLowerCoeff k ≤ 1 := by
  rw [heffernanLowerCoeff_def, neg_neg, heffernanModeIndex_eq_ite]
  have hm_le : (if Even k then 2 else 1) ≤ k := by split_ifs <;> omega
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.choose_pos hm_le)

private lemma mul_heffernanLowerCoeff_le_neg_inv_pred {k : ℕ} (hk : 2 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * heffernanLowerCoeff (k + 1) ≤ -((k : ℝ)⁻¹) := by
  rw [heffernanLowerCoeff_def, heffernanModeIndex_eq_ite]
  by_cases he : Even (k + 1)
  · simp only [he, ↓reduceIte]
    have hch2 : ((k + 1).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hdiv : 2 ∣ (k + 1) * k := by
        rcases he with ⟨m, hm⟩
        exact ⟨m * k, by rw [hm]; ring⟩
      rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_ofNat]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [hch2]
    have hsimp : ((k + 1 : ℕ) : ℝ) * -((((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2)⁻¹) =
        -2 * ((k : ℝ)⁻¹) := by
      field_simp [hk1_ne, hk_pos.ne']
    rw [hsimp]
    linarith [inv_pos.mpr hk_pos]
  · simp only [he, ↓reduceIte, Nat.choose_one_right]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsimp : ((k + 1 : ℕ) : ℝ) * -(((k + 1 : ℕ) : ℝ)⁻¹) = -1 := by field_simp [hk1_ne]
    rw [hsimp]
    have hge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [inv_le_one_of_one_le₀ hge1]

private lemma twoPtUnitVal_bounds {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    heffernanLowerCoeff k ≤ twoPtUnitVal k r ∧ twoPtUnitVal k r ≤ (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hch_ge_k : (k : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast choose_ge_self hr1 hrk
  have hch_pos : (0 : ℝ) < (k.choose r : ℝ) := lt_of_lt_of_le hk_pos hch_ge_k
  have hinv_le : (k.choose r : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk_pos hch_ge_k
  have hpow_le : (-1 : ℝ) ^ (k + 1 + r) ≤ 1 := by
    rcases Nat.even_or_odd' (k + 1 + r) with ⟨m, hm | hm⟩
    · rw [hm, pow_mul]; norm_num
    · rw [hm, pow_add, pow_mul]; norm_num
  have hpow_ge : (-1 : ℝ) ≤ (-1 : ℝ) ^ (k + 1 + r) := by
    rcases Nat.even_or_odd' (k + 1 + r) with ⟨m, hm | hm⟩
    · rw [hm, pow_mul]; norm_num
    · rw [hm, pow_add, pow_mul]; norm_num
  refine ⟨?_, ?_⟩
  · rw [heffernanLowerCoeff_def, heffernanModeIndex_eq_ite]
    by_cases he : Even k
    · simp only [he, ↓reduceIte]
      by_cases her : Even r
      · have hr2 : 2 ≤ r := by rcases her with ⟨mr, rfl⟩; omega
        have hrk2 : r ≤ k - 2 := by
          rcases he with ⟨mk, rfl⟩; rcases her with ⟨mr, rfl⟩; omega
        have hch2_pos : (0 : ℝ) < (k.choose 2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hinv2 : (k.choose r : ℝ)⁻¹ ≤ (k.choose 2 : ℝ)⁻¹ :=
          inv_anti₀ hch2_pos (by exact_mod_cast choose_ge_two hr2 hrk2)
        calc
          -((k.choose 2 : ℝ)⁻¹) ≤ -((k.choose r : ℝ)⁻¹) := neg_le_neg hinv2
          _ = (-1 : ℝ) * (k.choose r : ℝ)⁻¹ := by ring
          _ ≤ (-1 : ℝ) ^ (k + 1 + r) * (k.choose r : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow_ge (inv_nonneg.mpr hch_pos.le)
      · have hodd_r : Odd r := Nat.not_even_iff_odd.mp her
        have heven_sum : Even (k + 1 + r) := by
          rcases he with ⟨mk, rfl⟩; rcases hodd_r with ⟨mr, rfl⟩
          exact ⟨mk + mr + 1, by ring⟩
        have hval : twoPtUnitVal k r = (k.choose r : ℝ)⁻¹ := by
          rw [twoPtUnitVal, heven_sum.neg_one_pow, one_mul]
        rw [hval]
        have hch2_nonneg : (0 : ℝ) ≤ (k.choose 2 : ℝ)⁻¹ := by positivity
        linarith [inv_nonneg.mpr hch_pos.le]
    · simp only [he, ↓reduceIte, Nat.choose_one_right]
      calc
        -((k : ℝ)⁻¹) ≤ -((k.choose r : ℝ)⁻¹) := neg_le_neg hinv_le
        _ = (-1 : ℝ) * (k.choose r : ℝ)⁻¹ := by ring
        _ ≤ (-1 : ℝ) ^ (k + 1 + r) * (k.choose r : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_ge (inv_nonneg.mpr hch_pos.le)
  · calc
      twoPtUnitVal k r ≤ 1 * (k.choose r : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hch_pos.le)
      _ ≤ (k : ℝ)⁻¹ := by simpa using hinv_le

private lemma twoPtUnitVal_top {k : ℕ} (hk : 2 ≤ k) :
    twoPtUnitVal k (k - 1) = (k : ℝ)⁻¹ := by
  rw [twoPtUnitVal]
  have hexp : k + 1 + (k - 1) = 2 * k := by omega
  have hch : k.choose (k - 1) = k := by
    have : k.choose (k - 1) = k.choose 1 := by
      conv_rhs => rw [← Nat.choose_symm (by omega : 1 ≤ k)]
    rw [this, Nat.choose_one_right]
  rw [hexp, pow_mul, hch]
  norm_num

private lemma twoPtUnitVal_mode {k : ℕ} (hk : 3 ≤ k) :
    twoPtUnitVal k (heffernanModeIndex k) = heffernanLowerCoeff k := by
  rw [twoPtUnitVal, heffernanLowerCoeff_def, heffernanModeIndex_eq_ite]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by ring⟩
    simp only [he, ↓reduceIte]
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  · have hne : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    simp only [hne, ↓reduceIte]
    rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
    norm_num

private noncomputable def faceVals (k a c : ℕ) : Finset ℝ :=
  (Finset.Icc a (k - c)).image (twoPtUnitVal k)

private lemma faceVals_nonempty {k a c : ℕ} (hac : a + c ≤ k) :
    (faceVals k a c).Nonempty :=
  Finset.Nonempty.image ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ _

private noncomputable def faceLower (k a c : ℕ) (hac : a + c ≤ k) : ℝ :=
  (faceVals k a c).min' (faceVals_nonempty hac)

private noncomputable def faceUpper (k a c : ℕ) (hac : a + c ≤ k) : ℝ :=
  (faceVals k a c).max' (faceVals_nonempty hac)

private lemma faceLower_le_val {k a c r : ℕ} (hac : a + c ≤ k) (hr : r ∈ Finset.Icc a (k - c)) :
    faceLower k a c hac ≤ twoPtUnitVal k r :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)

private lemma val_le_faceUpper {k a c r : ℕ} (hac : a + c ≤ k) (hr : r ∈ Finset.Icc a (k - c)) :
    twoPtUnitVal k r ≤ faceUpper k a c hac :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr)

private lemma faceLower_neg_and_faceUpper_pos {k a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hstrict : a + c < k) :
    faceLower k a c hstrict.le < 0 ∧ 0 < faceUpper k a c hstrict.le := by
  have ha_mem : a ∈ Finset.Icc a (k - c) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have ha1_mem : a + 1 ∈ Finset.Icc a (k - c) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hch_a : (0 : ℝ) < (k.choose a : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hch_a1 : (0 : ℝ) < (k.choose (a + 1) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  rcases Nat.even_or_odd' (k + 1 + a) with ⟨m, hm | hm⟩
  · have hva : 0 < twoPtUnitVal k a := by
      have hp : (-1 : ℝ) ^ (k + 1 + a) = 1 := by rw [hm, pow_mul]; norm_num
      rw [twoPtUnitVal, hp, one_mul]; exact hch_a
    have hva1 : twoPtUnitVal k (a + 1) < 0 := by
      have hp : (-1 : ℝ) ^ (k + 1 + (a + 1)) = -1 := by
        rw [show k + 1 + (a + 1) = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
      rw [twoPtUnitVal, hp]; linarith
    exact ⟨lt_of_le_of_lt (faceLower_le_val hstrict.le ha1_mem) hva1,
      lt_of_lt_of_le hva (val_le_faceUpper hstrict.le ha_mem)⟩
  · have hva : twoPtUnitVal k a < 0 := by
      have hp : (-1 : ℝ) ^ (k + 1 + a) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
      rw [twoPtUnitVal, hp]; linarith
    have hva1 : 0 < twoPtUnitVal k (a + 1) := by
      have hp : (-1 : ℝ) ^ (k + 1 + (a + 1)) = 1 := by
        rw [show k + 1 + (a + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
      rw [twoPtUnitVal, hp, one_mul]; exact hch_a1
    exact ⟨lt_of_le_of_lt (faceLower_le_val hstrict.le ha_mem) hva,
      lt_of_lt_of_le hva1 (val_le_faceUpper hstrict.le ha1_mem)⟩

private lemma euler_step_left {m a c : ℕ} (ha : 2 ≤ a) (hc : 1 ≤ c)
    (hstrict : a + c < m + 1) :
    let hac1 : (a - 1) + c ≤ m := by omega
    faceLower (m + 1) a c hstrict.le ≤
        ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * faceLower m (a - 1) c hac1 ∧
      ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * faceUpper m (a - 1) c hac1 ≤
        faceUpper (m + 1) a c hstrict.le := by
  intro hac1
  obtain ⟨hL_neg, hU_pos⟩ := faceLower_neg_and_faceUpper_pos (by omega) hc hstrict
  have hrel : ∀ r' ∈ Finset.Icc (a - 1) (m - c),
      faceLower (m + 1) a c hstrict.le ≤
          ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * twoPtUnitVal m r' ∧
        ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * twoPtUnitVal m r' ≤
          faceUpper (m + 1) a c hstrict.le := by
    intro r' hr'
    rw [Finset.mem_Icc] at hr'
    let r := r' + 1
    have hr_mem : r ∈ Finset.Icc a (m + 1 - c) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hch : (m + 1) * m.choose r' = r * (m + 1).choose r := by
      simpa [r, Nat.mul_comm] using Nat.add_one_mul_choose_eq m r'
    have hch_r : ((m + 1 : ℕ) : ℝ) * (m.choose r' : ℝ) = (r : ℝ) * ((m + 1).choose r : ℝ) := by
      exact_mod_cast hch
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hinv_eq : ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * (m.choose r' : ℝ)⁻¹ =
        ((a : ℝ) / (r : ℝ)) * ((m + 1).choose r : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc, ← mul_inv, ← mul_inv, hch_r]
    have hsign : (-1 : ℝ) ^ (m + 1 + r') = (-1 : ℝ) ^ (m + 1 + 1 + r) := by
      conv_rhs => rw [show m + 1 + 1 + r = (m + 1 + r') + 2 by omega, pow_add]
      norm_num
    have hval_eq : ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * twoPtUnitVal m r' =
        ((a : ℝ) / (r : ℝ)) * twoPtUnitVal (m + 1) r := by
      rw [twoPtUnitVal, twoPtUnitVal, hsign]
      linear_combination (-1 : ℝ) ^ (m + 1 + 1 + r) * hinv_eq
    rw [hval_eq]
    have har_nonneg : (0 : ℝ) ≤ (a : ℝ) / (r : ℝ) := by positivity
    have har_le_one : (a : ℝ) / (r : ℝ) ≤ 1 :=
      (div_le_one hr_pos).mpr (by exact_mod_cast (by omega : a ≤ r))
    have hvL := faceLower_le_val hstrict.le hr_mem
    have hvU := val_le_faceUpper hstrict.le hr_mem
    rcases le_or_gt 0 (twoPtUnitVal (m + 1) r) with hv0 | hv0
    · exact ⟨le_trans hL_neg.le (mul_nonneg har_nonneg hv0),
        (mul_le_mul_of_nonneg_right har_le_one hv0).trans (by simpa using hvU)⟩
    · refine ⟨?_, le_trans (mul_nonpos_of_nonneg_of_nonpos har_nonneg hv0.le) hU_pos.le⟩
      exact (by simpa using hvL : faceLower (m + 1) a c hstrict.le ≤ 1 * _).trans
        (mul_le_mul_of_nonpos_right har_le_one hv0.le)
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (faceVals m (a - 1) c)
      (faceVals_nonempty hac1))
    change _ ≤ ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * (faceVals m (a - 1) c).min' _
    rw [← hy_eq]
    exact (hrel y hy).1
  · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (faceVals m (a - 1) c)
      (faceVals_nonempty hac1))
    change ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) * (faceVals m (a - 1) c).max' _ ≤ _
    rw [← hy_eq]
    exact (hrel y hy).2

private lemma euler_step_right {m a c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c)
    (hstrict : a + c < m + 1) :
    let hac1 : a + (c - 1) ≤ m := by omega
    faceLower (m + 1) a c hstrict.le ≤
        -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * faceUpper m a (c - 1) hac1 ∧
      -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * faceLower m a (c - 1) hac1 ≤
        faceUpper (m + 1) a c hstrict.le := by
  intro hac1
  obtain ⟨hL_neg, hU_pos⟩ := faceLower_neg_and_faceUpper_pos ha (by omega) hstrict
  have hrel : ∀ r ∈ Finset.Icc a (m - (c - 1)),
      faceLower (m + 1) a c hstrict.le ≤
          -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * twoPtUnitVal m r ∧
        -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * twoPtUnitVal m r ≤
          faceUpper (m + 1) a c hstrict.le := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_mem : r ∈ Finset.Icc a (m + 1 - c) := Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
    have hchoose : (m + 1) * m.choose r = (m + 1 - r) * (m + 1).choose r := by
      have h := Nat.add_one_mul_choose_eq m (m - r)
      have h1 : m.choose (m - r) = m.choose r := Nat.choose_symm (by omega)
      have h2 : (m + 1).choose (m - r + 1) = (m + 1).choose r := by
        conv_rhs => rw [← Nat.choose_symm (by omega : r ≤ m + 1)]
        congr 1; omega
      have h3 : m - r + 1 = m + 1 - r := by omega
      rw [h1, h2, h3, Nat.mul_comm ((m + 1).choose r)] at h
      exact h
    have hch_r : ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) =
        ((m + 1 - r : ℕ) : ℝ) * ((m + 1).choose r : ℝ) := by
      exact_mod_cast hchoose
    have hkr_pos : (0 : ℝ) < ((m + 1 - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1 - r)
    have hinv_eq : ((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * (m.choose r : ℝ)⁻¹ =
        ((c : ℝ) / ((m + 1 - r : ℕ) : ℝ)) * ((m + 1).choose r : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc, ← mul_inv, ← mul_inv, hch_r]
    have hsign : -((-1 : ℝ) ^ (m + 1 + r)) = (-1 : ℝ) ^ (m + 1 + 1 + r) := by
      conv_rhs => rw [show m + 1 + 1 + r = (m + 1 + r) + 1 by omega, pow_succ]
      ring
    have hval_eq : -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * twoPtUnitVal m r =
        ((c : ℝ) / ((m + 1 - r : ℕ) : ℝ)) * twoPtUnitVal (m + 1) r := by
      rw [twoPtUnitVal, twoPtUnitVal, ← hsign]
      linear_combination -((-1 : ℝ) ^ (m + 1 + r)) * hinv_eq
    rw [hval_eq]
    have hcr_nonneg : (0 : ℝ) ≤ (c : ℝ) / ((m + 1 - r : ℕ) : ℝ) := by positivity
    have hcr_le_one : (c : ℝ) / ((m + 1 - r : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hkr_pos).mpr (by exact_mod_cast (by omega : c ≤ m + 1 - r))
    have hvL := faceLower_le_val hstrict.le hr_mem
    have hvU := val_le_faceUpper hstrict.le hr_mem
    rcases le_or_gt 0 (twoPtUnitVal (m + 1) r) with hv0 | hv0
    · exact ⟨le_trans hL_neg.le (mul_nonneg hcr_nonneg hv0),
        (mul_le_mul_of_nonneg_right hcr_le_one hv0).trans (by simpa using hvU)⟩
    · refine ⟨?_, le_trans (mul_nonpos_of_nonneg_of_nonpos hcr_nonneg hv0.le) hU_pos.le⟩
      exact (by simpa using hvL : faceLower (m + 1) a c hstrict.le ≤ 1 * _).trans
        (mul_le_mul_of_nonpos_right hcr_le_one hv0.le)
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (faceVals m a (c - 1))
      (faceVals_nonempty hac1))
    change _ ≤ -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * (faceVals m a (c - 1)).max' _
    rw [← hy_eq]
    exact (hrel y hy).1
  · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (faceVals m a (c - 1))
      (faceVals_nonempty hac1))
    change -((c : ℝ) / ((m + 1 : ℕ) : ℝ)) * (faceVals m a (c - 1)).min' _ ≤ _
    rw [← hy_eq]
    exact (hrel y hy).2

private def face01 (k : ℕ) (A C : Finset (Fin k)) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i ↦ if i ∈ A then Set.Icc 0 0 else if i ∈ C then Set.Icc 1 1 else Set.Icc 0 1

private lemma isCompact_face01 (k : ℕ) (A C : Finset (Fin k)) : IsCompact (face01 k A C) :=
  isCompact_univ_pi fun _ ↦ by split_ifs <;> exact isCompact_Icc

private lemma face01_nonempty (k : ℕ) (A C : Finset (Fin k)) : (face01 k A C).Nonempty := by
  refine ⟨fun i ↦ if i ∈ A then 0 else 1, fun i _ ↦ ?_⟩
  by_cases hiA : i ∈ A
  · simp [hiA]
  · by_cases hiC : i ∈ C <;> simp [hiA, hiC]

private lemma box01_bounds_of_face01 {m : ℕ} (hm : 2 ≤ m)
    (hface : ∀ (A C : Finset (Fin m)), Disjoint A C → 1 ≤ A.card → 1 ≤ C.card →
      ∀ (hac : A.card + C.card ≤ m), ∀ x ∈ face01 m A C,
        faceLower m A.card C.card hac ≤ heffernanKernel m x ∧
          heffernanKernel m x ≤ faceUpper m A.card C.card hac)
    (y : Fin m → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    heffernanLowerCoeff m ≤ heffernanKernel m y ∧ heffernanKernel m y ≤ (m : ℝ)⁻¹ := by
  have hm1 : 1 ≤ m := by omega
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  let α := Finset.univ.inf' huniv y
  let β := Finset.univ.sup' huniv y
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' huniv y
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' huniv y
  have hαβ : α ≤ β := (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
    (Finset.le_sup' _ (Finset.mem_univ i₀))
  have hlow_neg : heffernanLowerCoeff m < 0 := heffernanLowerCoeff_neg hm
  have hupp_pos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  rcases eq_or_lt_of_le hαβ with h_eq | h_lt
  · have hy_const : y = fun i ↦ 0 * y i + α := by
      ext i
      have h1 : α ≤ y i := Finset.inf'_le _ (Finset.mem_univ i)
      have h2 : y i ≤ β := Finset.le_sup' _ (Finset.mem_univ i)
      linarith
    rw [hy_const, heffernanKernel_affine hm1 0 α y, zero_pow (by omega : m ≠ 0), zero_mul]
    exact ⟨hlow_neg.le, hupp_pos.le⟩
  · have hi_ne : i₀ ≠ i₁ := fun h ↦ h_lt.ne (by dsimp [α, β]; rw [hi₀, hi₁, h])
    let z : Fin m → ℝ := fun i ↦ (y i - α) / (β - α)
    have hba_pos : 0 < β - α := sub_pos.mpr h_lt
    have hba_le : β - α ≤ 1 := by
      have hα0 : 0 ≤ α := by dsimp [α]; rw [hi₀]; exact (hy i₀).1
      have hβ1 : β ≤ 1 := by dsimp [β]; rw [hi₁]; exact (hy i₁).2
      linarith
    have hz_mem : z ∈ face01 m {i₀} {i₁} := by
      intro i _
      by_cases h0 : i = i₀
      · subst h0; simp [z, α, hi₀]
      · by_cases h1 : i = i₁
        · subst h1
          simp only [Finset.mem_singleton, h0, ↓reduceIte, Set.mem_Icc]
          have hval : z i = 1 := by dsimp [z, β]; rw [← hi₁, div_self hba_pos.ne']
          rw [hval]; exact ⟨ le_rfl, le_rfl ⟩
        · simp only [Finset.mem_singleton, h0, h1, ↓reduceIte, Set.mem_Icc]
          exact ⟨div_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))) hba_pos.le,
            (div_le_one hba_pos).mpr (sub_le_sub_right (Finset.le_sup' _ (Finset.mem_univ i)) α)⟩
    have hfz := hface {i₀} {i₁} (Finset.disjoint_singleton.mpr hi_ne) (by simp) (by simp)
      (by simp; omega) z hz_mem
    simp only [Finset.card_singleton] at hfz
    have hL_ge : heffernanLowerCoeff m ≤ faceLower m 1 1 hm := by
      obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (faceVals m 1 1)
        (faceVals_nonempty hm))
      change heffernanLowerCoeff m ≤ (faceVals m 1 1).min' _
      rw [← hr_eq]
      exact (twoPtUnitVal_bounds hm (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).1
    have hU_le : faceUpper m 1 1 hm ≤ (m : ℝ)⁻¹ := by
      obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (faceVals m 1 1)
        (faceVals_nonempty hm))
      change (faceVals m 1 1).max' _ ≤ (m : ℝ)⁻¹
      rw [← hr_eq]
      exact (twoPtUnitVal_bounds hm (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).2
    have hzr : heffernanLowerCoeff m ≤ heffernanKernel m z ∧ heffernanKernel m z ≤ (m : ℝ)⁻¹ :=
      ⟨hL_ge.trans hfz.1, hfz.2.trans hU_le⟩
    have hy_aff : y = fun i ↦ (β - α) * z i + α := by
      ext i; dsimp [z]; rw [mul_div_cancel₀ _ hba_pos.ne']; ring
    rw [hy_aff, heffernanKernel_affine hm1 (β - α) α z]
    have hpow_nonneg : 0 ≤ (β - α) ^ m := pow_nonneg hba_pos.le m
    have hpow_le : (β - α) ^ m ≤ 1 := pow_le_one₀ hba_pos.le hba_le
    refine ⟨?_, ?_⟩
    · calc
        heffernanLowerCoeff m = 1 * heffernanLowerCoeff m := (one_mul _).symm
        _ ≤ (β - α) ^ m * heffernanLowerCoeff m :=
          mul_le_mul_of_nonpos_right hpow_le hlow_neg.le
        _ ≤ (β - α) ^ m * heffernanKernel m z :=
          mul_le_mul_of_nonneg_left hzr.1 hpow_nonneg
    · calc
        (β - α) ^ m * heffernanKernel m z ≤ (β - α) ^ m * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hzr.2 hpow_nonneg
        _ ≤ 1 * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hpow_le hupp_pos.le
        _ = (m : ℝ)⁻¹ := one_mul _

private lemma interior_stationary_one_one_strict {m : ℕ} (hm : 2 ≤ m)
    (hbox_prev : ∀ y : Fin m → ℝ, (∀ r, y r ∈ Set.Icc (0 : ℝ) 1) →
      heffernanLowerCoeff m ≤ heffernanKernel m y ∧ heffernanKernel m y ≤ (m : ℝ)⁻¹)
    (i₀ i₁ : Fin (m + 1)) (hi_ne : i₀ ≠ i₁) (x : Fin (m + 1) → ℝ)
    (hx0 : x i₀ = 0) (hx1 : x i₁ = 1)
    (hx_int : ∀ j, j ≠ i₀ → j ≠ i₁ → x j ∈ Set.Ioo (0 : ℝ) 1)
    (hstat : ∀ j, j ≠ i₀ → j ≠ i₁ →
      (∏ r ∈ Finset.univ.erase j, (x j - x r)) - heffernanKernel m (x ∘ j.succAbove) = 0) :
    heffernanLowerCoeff (m + 1) < heffernanKernel (m + 1) x ∧
      heffernanKernel (m + 1) x < ((m + 1 : ℕ) : ℝ)⁻¹ := by
  let B : Finset (Fin (m + 1)) := (Finset.univ.erase i₀).erase i₁
  have hB_card : B.card = m - 1 := by
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩
    rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let M := B.sup' hB_ne x
  obtain ⟨j_max, hj_max_B, hj_max_eq⟩ := Finset.exists_mem_eq_sup' hB_ne x
  have hj_max_ne1 : j_max ≠ i₁ := (Finset.mem_erase.mp hj_max_B).1
  have hj_max_ne0 : j_max ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj_max_B).2).1
  have hM_Ioo : M ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [M]; rw [hj_max_eq]; exact hx_int j_max hj_max_ne0 hj_max_ne1
  have hM_pos : 0 < M := hM_Ioo.1
  have hM_lt1 : M < 1 := hM_Ioo.2
  have heuler := euler_heffernanKernel_eq (by omega : 1 ≤ m) x
  have hsum_eq : ∑ j : Fin (m + 1), x j *
      ((∏ r ∈ Finset.univ.erase j, (x j - x r)) - heffernanKernel m (x ∘ j.succAbove)) =
      (∏ r ∈ Finset.univ.erase i₁, (1 - x r)) - heffernanKernel m (x ∘ i₁.succAbove) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hrest0 : ∑ j ∈ Finset.univ.erase i₁, x j *
        ((∏ r ∈ Finset.univ.erase j, (x j - x r)) - heffernanKernel m (x ∘ j.succAbove)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
      by_cases hj0 : j = i₀
      · simp [hj0, hx0]
      · rw [hstat j hj0 hj1, mul_zero]
    rw [hrest0, add_zero, hx1, one_mul]
  rw [hsum_eq] at heuler
  have hprod_pos : 0 < ∏ r ∈ Finset.univ.erase i₁, (1 - x r) := by
    refine Finset.prod_pos fun r hr ↦ ?_
    have hr1 : r ≠ i₁ := (Finset.mem_erase.mp hr).1
    by_cases hr0 : r = i₀
    · simp [hr0, hx0]
    · linarith [(hx_int r hr0 hr1).2]
  have hprod_le : ∏ r ∈ Finset.univ.erase i₁, (1 - x r) ≤ 1 - M := by
    have hj_mem : j_max ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hj_max_ne1, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun r ↦ 1 - x r) hj_mem]
    have hrest_Icc : ∏ r ∈ (Finset.univ.erase i₁).erase j_max, (1 - x r) ∈ Set.Icc (0 : ℝ) 1 := by
      refine Finset.prod_induction _ (fun v : ℝ ↦ v ∈ Set.Icc 0 1)
        (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩)
        ⟨zero_le_one, le_rfl⟩ fun r hr ↦ ?_
      have hr1 : r ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      by_cases hr0 : r = i₀
      · simp [hr0, hx0]
      · exact ⟨by linarith [(hx_int r hr0 hr1).2], by linarith [(hx_int r hr0 hr1).1]⟩
    calc
      (1 - x j_max) * ∏ r ∈ (Finset.univ.erase i₁).erase j_max, (1 - x r) ≤ (1 - M) * 1 := by
        have hjm : x j_max = M := hj_max_eq.symm
        rw [hjm]
        exact mul_le_mul_of_nonneg_left hrest_Icc.2 (by linarith)
      _ = 1 - M := mul_one _
  let y : Fin m → ℝ := x ∘ i₁.succAbove
  let z : Fin m → ℝ := fun r ↦ y r / M
  have hz_Icc : ∀ r, z r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r
    have hr_ne1 : i₁.succAbove r ≠ i₁ := Fin.succAbove_ne i₁ r
    by_cases hr0 : i₁.succAbove r = i₀
    · simp [z, y, hr0, hx0]
    · have hrB : i₁.succAbove r ∈ B := Finset.mem_erase.mpr
        ⟨hr_ne1, Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ _⟩⟩
      exact ⟨div_nonneg (hx_int _ hr0 hr_ne1).1.le hM_pos.le,
        (div_le_one hM_pos).mpr (Finset.le_sup' x hrB)⟩
  have hz_bounds := hbox_prev z hz_Icc
  have hy_eq : y = fun r ↦ M * z r := by
    ext r; dsimp [z]; exact (mul_div_cancel₀ (y r) hM_pos.ne').symm
  have hy_kern : heffernanKernel m y = M ^ m * heffernanKernel m z := by
    rw [hy_eq, heffernanKernel_const_mul (by omega : 1 ≤ m) M z]
  have hM_pow_pos : 0 < M ^ m := pow_pos hM_pos m
  have hM_pow_lt_M : M ^ m < M :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hM_pos.le hM_lt1.le hm) (by nlinarith)
  have hM_pow_lt1 : M ^ m < 1 := hM_pow_lt_M.trans hM_lt1
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hy_ub : heffernanKernel m y < (m : ℝ)⁻¹ := by
      rw [hy_kern]
      have hm_inv_pos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      calc
        M ^ m * heffernanKernel m z ≤ M ^ m * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hz_bounds.2 hM_pow_pos.le
        _ < 1 * (m : ℝ)⁻¹ := mul_lt_mul_of_pos_right hM_pow_lt1 hm_inv_pos
        _ = (m : ℝ)⁻¹ := one_mul _
    have hmul_gt : ((m + 1 : ℕ) : ℝ) * heffernanLowerCoeff (m + 1) <
        ((m + 1 : ℕ) : ℝ) * heffernanKernel (m + 1) x := by
      linarith [mul_heffernanLowerCoeff_le_neg_inv_pred hm]
    exact lt_of_mul_lt_mul_left hmul_gt hm1_pos.le
  · have hy_lb : -M < heffernanKernel m y := by
      rw [hy_kern]
      have hneg_le1 := neg_heffernanLowerCoeff_le_one hm
      have h1 : -(M ^ m) ≤ M ^ m * heffernanLowerCoeff m := by
        linarith [mul_le_mul_of_nonneg_left hneg_le1 hM_pow_pos.le]
      linarith [mul_le_mul_of_nonneg_left hz_bounds.1 hM_pow_pos.le]
    have hmul_lt : ((m + 1 : ℕ) : ℝ) * heffernanKernel (m + 1) x <
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [mul_inv_cancel₀ hm1_pos.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt hm1_pos.le

private lemma face01_bounds :
    ∀ k : ℕ, 2 ≤ k → ∀ (A C : Finset (Fin k)), Disjoint A C → 1 ≤ A.card → 1 ≤ C.card →
      ∀ (hac : A.card + C.card ≤ k), ∀ x ∈ face01 k A C,
        faceLower k A.card C.card hac ≤ heffernanKernel k x ∧
          heffernanKernel k x ≤ faceUpper k A.card C.card hac := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro A C hdisj ha hc hac
    suffices h_inner : ∀ b : ℕ, ∀ (A C : Finset (Fin k)), Disjoint A C → 1 ≤ A.card →
        1 ≤ C.card → ∀ (hac : A.card + C.card ≤ k), k - A.card - C.card = b →
        ∀ x ∈ face01 k A C,
          faceLower k A.card C.card hac ≤ heffernanKernel k x ∧
            heffernanKernel k x ≤ faceUpper k A.card C.card hac from
      h_inner (k - A.card - C.card) A C hdisj ha hc hac rfl
    intro b
    induction b with
    | zero =>
      intro A C hdisj ha hc hac hb x hx
      have hac_eq : A.card + C.card = k := by omega
      have hC_eq : C = Aᶜ := by
        refine Finset.eq_of_subset_of_card_le (fun m hmC ↦
          Finset.mem_compl.mpr fun hmA ↦ Finset.disjoint_left.mp hdisj hmA hmC) ?_
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have hx_two : heffernanKernel k x = twoPtUnitVal k A.card := by
        have h := heffernanKernel_twoPoint hk A ha (by omega) 0 1 x
          (fun m hm ↦ by
            have hm_mem := hx m (Set.mem_univ m)
            simp only [hm, ↓reduceIte, Set.mem_Icc] at hm_mem; linarith)
          (fun m hm ↦ by
            have hmC : m ∈ C := hC_eq ▸ Finset.mem_compl.mpr hm
            have hm_mem := hx m (Set.mem_univ m)
            simp only [hm, hmC, ↓reduceIte, Set.mem_Icc] at hm_mem; linarith)
        rw [h, twoPtUnitVal, show (0 : ℝ) - 1 = -1 by ring, mul_right_comm, ← pow_add,
          show 1 + A.card + k = k + 1 + A.card by omega]
      rw [hx_two]
      have ha_mem : A.card ∈ Finset.Icc A.card (k - C.card) :=
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      exact ⟨faceLower_le_val hac ha_mem, val_le_faceUpper hac ha_mem⟩
    | succ b ih_b =>
      intro A C hdisj ha hc hac hb x hx
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm2 : 2 ≤ m := by omega
      have hstrict : A.card + C.card < m + 1 := by omega
      have hbox_prev : ∀ y : Fin m → ℝ, (∀ r, y r ∈ Set.Icc (0 : ℝ) 1) →
          heffernanLowerCoeff m ≤ heffernanKernel m y ∧ heffernanKernel m y ≤ (m : ℝ)⁻¹ :=
        box01_bounds_of_face01 hm2 (ih_k m (Nat.lt_succ_self m) hm2)
      have h_ext : ∀ x_ext ∈ face01 (m + 1) A C,
          (∀ j, j ∉ A → j ∉ C → x_ext j ∈ Set.Ioo (0 : ℝ) 1 →
            (∏ r ∈ Finset.univ.erase j, (x_ext j - x_ext r)) -
              heffernanKernel m (x_ext ∘ j.succAbove) = 0) →
          faceLower (m + 1) A.card C.card hac ≤ heffernanKernel (m + 1) x_ext ∧
            heffernanKernel (m + 1) x_ext ≤ faceUpper (m + 1) A.card C.card hac := by
        intro x_ext hx_ext hstat_int
        by_cases h_bdry : ∃ j, j ∉ A ∧ j ∉ C ∧ (x_ext j = 0 ∨ x_ext j = 1)
        · rcases h_bdry with ⟨j, hjA, hjC, hj0 | hj1⟩
          · have hdisj' : Disjoint (insert j A) C := Finset.disjoint_insert_left.mpr ⟨hjC, hdisj⟩
            have hcardA' : (insert j A).card = A.card + 1 := Finset.card_insert_of_notMem hjA
            have hx_in : x_ext ∈ face01 (m + 1) (insert j A) C := by
              intro i _
              by_cases hij : i = j
              · subst hij; simp [hj0]
              · have hi := hx_ext i (Set.mem_univ i)
                simp only [Finset.mem_insert, hij, false_or]; exact hi
            have hac' : (insert j A).card + C.card ≤ m + 1 := by omega
            have hres := ih_b (insert j A) C hdisj' (by omega) hc hac' (by omega) x_ext hx_in
            have hsub : faceVals (m + 1) (insert j A).card C.card ⊆
                faceVals (m + 1) A.card C.card :=
              Finset.image_subset_image (Finset.Icc_subset_Icc_left (by omega))
            exact ⟨(Finset.le_min' _ _ _ fun v hv ↦ Finset.min'_le _ _ (hsub hv)).trans hres.1,
              hres.2.trans (Finset.max'_le _ _ _ fun v hv ↦ Finset.le_max' _ _ (hsub hv))⟩
          · have hdisj' : Disjoint A (insert j C) := Finset.disjoint_insert_right.mpr ⟨hjA, hdisj⟩
            have hcardC' : (insert j C).card = C.card + 1 := Finset.card_insert_of_notMem hjC
            have hx_in : x_ext ∈ face01 (m + 1) A (insert j C) := by
              intro i _
              by_cases hij : i = j
              · subst hij; simp [hjA, hj1]
              · have hi := hx_ext i (Set.mem_univ i)
                by_cases hiA : i ∈ A
                · simp only [hiA, ↓reduceIte] at hi ⊢; exact hi
                · simp only [hiA, Finset.mem_insert, hij, false_or, ↓reduceIte] at hi ⊢; exact hi
            have hac' : A.card + (insert j C).card ≤ m + 1 := by omega
            have hres := ih_b A (insert j C) hdisj' ha (by omega) hac' (by omega) x_ext hx_in
            have hsub : faceVals (m + 1) A.card (insert j C).card ⊆
                faceVals (m + 1) A.card C.card :=
              Finset.image_subset_image (Finset.Icc_subset_Icc_right (by omega))
            exact ⟨(Finset.le_min' _ _ _ fun v hv ↦ Finset.min'_le _ _ (hsub hv)).trans hres.1,
              hres.2.trans (Finset.max'_le _ _ _ fun v hv ↦ Finset.le_max' _ _ (hsub hv))⟩
        · push Not at h_bdry
          have hx_int : ∀ j, j ∉ A → j ∉ C → x_ext j ∈ Set.Ioo (0 : ℝ) 1 := by
            intro j hjA hjC
            have hj_mem := hx_ext j (Set.mem_univ j)
            simp only [hjA, hjC, ↓reduceIte, Set.mem_Icc] at hj_mem
            have hne := h_bdry j hjA hjC
            exact ⟨lt_of_le_of_ne hj_mem.1 hne.1.symm, lt_of_le_of_ne hj_mem.2 hne.2⟩
          have hxA : ∀ i ∈ A, x_ext i = 0 := fun i hi ↦ by
            have hm := hx_ext i (Set.mem_univ i)
            simp only [hi, ↓reduceIte, Set.mem_Icc] at hm; linarith
          have hxC : ∀ i ∈ C, x_ext i = 1 := fun i hi ↦ by
            have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hi
            have hm := hx_ext i (Set.mem_univ i)
            simp only [hiA, hi, ↓reduceIte, Set.mem_Icc] at hm; linarith
          by_cases ha2 : 2 ≤ A.card
          · have heu := euler_heffernanKernel_sub_one (by omega : 1 ≤ m) x_ext
            have hsum_A : ∑ j : Fin (m + 1), (x_ext j - 1) *
                ((∏ r ∈ Finset.univ.erase j, (x_ext j - x_ext r)) -
                  heffernanKernel m (x_ext ∘ j.succAbove)) =
                ∑ j ∈ A, heffernanKernel m (x_ext ∘ j.succAbove) := by
              rw [← Finset.sum_subset (Finset.subset_univ A)]
              · refine Finset.sum_congr rfl fun j hjA ↦ ?_
                obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by
                  rw [Finset.card_erase_of_mem hjA]; omega : 0 < (A.erase j).card)
                have hm₀_erase : m₀ ∈ Finset.univ.erase j :=
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm₀).1, Finset.mem_univ _⟩
                have hp0 : ∏ r ∈ Finset.univ.erase j, (x_ext j - x_ext r) = 0 :=
                  Finset.prod_eq_zero hm₀_erase
                    (by rw [hxA j hjA, hxA m₀ (Finset.mem_erase.mp hm₀).2, sub_self])
                rw [hp0, hxA j hjA]; ring
              · intro j _ hjA
                by_cases hjC : j ∈ C
                · simp [hxC j hjC]
                · rw [hstat_int j hjA hjC (hx_int j hjA hjC), mul_zero]
            rw [hsum_A] at heu
            have hac1 : (A.card - 1) + C.card ≤ m := by omega
            have hterm_bounds : ∀ j ∈ A,
                faceLower m (A.card - 1) C.card hac1 ≤ heffernanKernel m (x_ext ∘ j.succAbove) ∧
                  heffernanKernel m (x_ext ∘ j.succAbove) ≤
                    faceUpper m (A.card - 1) C.card hac1 := by
              intro j hjA
              let A' : Finset (Fin m) := Finset.univ.filter fun r ↦ j.succAbove r ∈ A
              let C' : Finset (Fin m) := Finset.univ.filter fun r ↦ j.succAbove r ∈ C
              have hdisj' : Disjoint A' C' := Finset.disjoint_left.mpr fun r hrA hrC ↦
                Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hrA).2
                  (Finset.mem_filter.mp hrC).2
              have hcardA' : A'.card = A.card - 1 := by
                have hbij : A'.card = (A.erase j).card := by
                  refine Finset.card_bij (fun r _ ↦ j.succAbove r) ?_ ?_ ?_
                  · intro r hr
                    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j r, (Finset.mem_filter.mp hr).2⟩
                  · intro r₁ _ r₂ _ h; exact j.succAbove_right_injective h
                  · intro q hq
                    rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hq).1 with ⟨r, hr⟩
                    exact ⟨r, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, hr ▸ (Finset.mem_erase.mp hq).2⟩, hr⟩
                rw [hbij, Finset.card_erase_of_mem hjA]
              have hcardC' : C'.card = C.card := by
                refine Finset.card_bij (fun r _ ↦ j.succAbove r) ?_ ?_ ?_
                · intro r hr; exact (Finset.mem_filter.mp hr).2
                · intro r₁ _ r₂ _ h; exact j.succAbove_right_injective h
                · intro q hqC
                  have hqj : q ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hjA (h ▸ hqC)
                  rcases Fin.exists_succAbove_eq hqj with ⟨r, hr⟩
                  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hqC⟩, hr⟩
              have hy_in : (x_ext ∘ j.succAbove) ∈ face01 m A' C' := by
                intro r _
                by_cases hrA : r ∈ A'
                · simp [hrA, hxA _ (Finset.mem_filter.mp hrA).2]
                · by_cases hrC : r ∈ C'
                  · simp [hrA, hrC, hxC _ (Finset.mem_filter.mp hrC).2]
                  · simp only [hrA, hrC, ↓reduceIte]
                    exact Set.Ioo_subset_Icc_self (hx_int _
                      (fun h ↦ hrA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                      (fun h ↦ hrC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
              have hac'' : A'.card + C'.card ≤ m := by omega
              simpa [hcardA', hcardC'] using ih_k m (Nat.lt_succ_self m) hm2 A' C' hdisj'
                (by omega) (by omega) hac'' (x_ext ∘ j.succAbove) hy_in
            have hsum_lb : (A.card : ℝ) * faceLower m (A.card - 1) C.card hac1 ≤
                ∑ j ∈ A, heffernanKernel m (x_ext ∘ j.succAbove) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using
                Finset.sum_le_sum fun j hj ↦ (hterm_bounds j hj).1
            have hsum_ub : ∑ j ∈ A, heffernanKernel m (x_ext ∘ j.succAbove) ≤
                (A.card : ℝ) * faceUpper m (A.card - 1) C.card hac1 := by
              simpa [Finset.sum_const, nsmul_eq_mul] using
                Finset.sum_le_sum fun j hj ↦ (hterm_bounds j hj).2
            have hstep := euler_step_left ha2 hc hstrict
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hdiv : heffernanKernel (m + 1) x_ext =
                (∑ j ∈ A, heffernanKernel m (x_ext ∘ j.succAbove)) / ((m + 1 : ℕ) : ℝ) := by
              field_simp [hm1_pos.ne']; linarith
            rw [hdiv]
            refine ⟨?_, ?_⟩
            · refine hstep.1.trans ?_
              rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hsum_lb hm1_pos.le
            · refine (div_le_div_of_nonneg_right hsum_ub hm1_pos.le).trans ?_
              rw [← div_mul_eq_mul_div]
              exact hstep.2
          · by_cases hc2 : 2 ≤ C.card
            · have heu := euler_heffernanKernel_eq (by omega : 1 ≤ m) x_ext
              have hsum_C : ∑ j : Fin (m + 1), x_ext j *
                  ((∏ r ∈ Finset.univ.erase j, (x_ext j - x_ext r)) -
                    heffernanKernel m (x_ext ∘ j.succAbove)) =
                  ∑ j ∈ C, -(heffernanKernel m (x_ext ∘ j.succAbove)) := by
                rw [← Finset.sum_subset (Finset.subset_univ C)]
                · refine Finset.sum_congr rfl fun j hjC ↦ ?_
                  obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by
                    rw [Finset.card_erase_of_mem hjC]; omega : 0 < (C.erase j).card)
                  have hm₁_erase : m₁ ∈ Finset.univ.erase j :=
                    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm₁).1, Finset.mem_univ _⟩
                  have hp0 : ∏ r ∈ Finset.univ.erase j, (x_ext j - x_ext r) = 0 :=
                    Finset.prod_eq_zero hm₁_erase
                      (by rw [hxC j hjC, hxC m₁ (Finset.mem_erase.mp hm₁).2, sub_self])
                  rw [hp0, hxC j hjC]; ring
                · intro j _ hjC
                  by_cases hjA : j ∈ A
                  · simp [hxA j hjA]
                  · rw [hstat_int j hjA hjC (hx_int j hjA hjC), mul_zero]
              rw [hsum_C] at heu
              have hac1 : A.card + (C.card - 1) ≤ m := by omega
              have hterm_bounds : ∀ j ∈ C,
                  faceLower m A.card (C.card - 1) hac1 ≤ heffernanKernel m (x_ext ∘ j.succAbove) ∧
                    heffernanKernel m (x_ext ∘ j.succAbove) ≤
                      faceUpper m A.card (C.card - 1) hac1 := by
                intro j hjC
                let A' : Finset (Fin m) := Finset.univ.filter fun r ↦ j.succAbove r ∈ A
                let C' : Finset (Fin m) := Finset.univ.filter fun r ↦ j.succAbove r ∈ C
                have hdisj' : Disjoint A' C' := Finset.disjoint_left.mpr fun r hrA hrC ↦
                  Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hrA).2
                    (Finset.mem_filter.mp hrC).2
                have hcardA' : A'.card = A.card := by
                  refine Finset.card_bij (fun r _ ↦ j.succAbove r) ?_ ?_ ?_
                  · intro r hr; exact (Finset.mem_filter.mp hr).2
                  · intro r₁ _ r₂ _ h; exact j.succAbove_right_injective h
                  · intro q hqA
                    have hqj : q ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hqA) hjC
                    rcases Fin.exists_succAbove_eq hqj with ⟨r, hr⟩
                    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hqA⟩, hr⟩
                have hcardC' : C'.card = C.card - 1 := by
                  have hbij : C'.card = (C.erase j).card := by
                    refine Finset.card_bij (fun r _ ↦ j.succAbove r) ?_ ?_ ?_
                    · intro r hr
                      exact Finset.mem_erase.mpr
                        ⟨Fin.succAbove_ne j r, (Finset.mem_filter.mp hr).2⟩
                    · intro r₁ _ r₂ _ h; exact j.succAbove_right_injective h
                    · intro q hq
                      rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hq).1 with ⟨r, hr⟩
                      exact ⟨r, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, hr ▸ (Finset.mem_erase.mp hq).2⟩, hr⟩
                  rw [hbij, Finset.card_erase_of_mem hjC]
                have hy_in : (x_ext ∘ j.succAbove) ∈ face01 m A' C' := by
                  intro r _
                  by_cases hrA : r ∈ A'
                  · simp [hrA, hxA _ (Finset.mem_filter.mp hrA).2]
                  · by_cases hrC : r ∈ C'
                    · simp [hrA, hrC, hxC _ (Finset.mem_filter.mp hrC).2]
                    · simp only [hrA, hrC, ↓reduceIte]
                      exact Set.Ioo_subset_Icc_self (hx_int _
                        (fun h ↦ hrA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                        (fun h ↦ hrC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
                have hac'' : A'.card + C'.card ≤ m := by omega
                simpa [hcardA', hcardC'] using ih_k m (Nat.lt_succ_self m) hm2 A' C' hdisj'
                  (by omega) (by omega) hac'' (x_ext ∘ j.succAbove) hy_in
              have hsum_lb : -((C.card : ℝ) * faceUpper m A.card (C.card - 1) hac1) ≤
                  ∑ j ∈ C, -(heffernanKernel m (x_ext ∘ j.succAbove)) := by
                calc
                  -((C.card : ℝ) * faceUpper m A.card (C.card - 1) hac1) =
                      ∑ _j ∈ C, -(faceUpper m A.card (C.card - 1) hac1) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                  _ ≤ ∑ j ∈ C, -(heffernanKernel m (x_ext ∘ j.succAbove)) :=
                    Finset.sum_le_sum fun j hj ↦ neg_le_neg (hterm_bounds j hj).2
              have hsum_ub : ∑ j ∈ C, -(heffernanKernel m (x_ext ∘ j.succAbove)) ≤
                  -((C.card : ℝ) * faceLower m A.card (C.card - 1) hac1) := by
                calc
                  ∑ j ∈ C, -(heffernanKernel m (x_ext ∘ j.succAbove)) ≤
                      ∑ _j ∈ C, -(faceLower m A.card (C.card - 1) hac1) :=
                    Finset.sum_le_sum fun j hj ↦ neg_le_neg (hterm_bounds j hj).1
                  _ = -((C.card : ℝ) * faceLower m A.card (C.card - 1) hac1) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
              have hstep := euler_step_right ha hc2 hstrict
              have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              have hdiv : heffernanKernel (m + 1) x_ext =
                  (∑ j ∈ C, -(heffernanKernel m (x_ext ∘ j.succAbove))) / ((m + 1 : ℕ) : ℝ) := by
                field_simp [hm1_pos.ne']; linarith
              rw [hdiv]
              refine ⟨?_, ?_⟩
              · refine hstep.1.trans ?_
                have heq_l : -((C.card : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                    faceUpper m A.card (C.card - 1) hac1 =
                    (-((C.card : ℝ) * faceUpper m A.card (C.card - 1) hac1)) /
                      ((m + 1 : ℕ) : ℝ) := by ring
                rw [heq_l]
                exact div_le_div_of_nonneg_right hsum_lb hm1_pos.le
              · refine (div_le_div_of_nonneg_right hsum_ub hm1_pos.le).trans ?_
                have heq_u : (-((C.card : ℝ) * faceLower m A.card (C.card - 1) hac1)) /
                    ((m + 1 : ℕ) : ℝ) =
                    -((C.card : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                      faceLower m A.card (C.card - 1) hac1 := by ring
                rw [heq_u]
                exact hstep.2
            · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
              obtain ⟨i₁, rfl⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
              have hi_ne : i₀ ≠ i₁ := Finset.disjoint_singleton.mp hdisj
              have hstrict_11 := interior_stationary_one_one_strict hm2 hbox_prev i₀ i₁ hi_ne
                x_ext (hxA i₀ (Finset.mem_singleton_self _))
                (hxC i₁ (Finset.mem_singleton_self _))
                (fun j hj0 hj1 ↦ hx_int j (Finset.notMem_singleton.mpr hj0)
                  (Finset.notMem_singleton.mpr hj1))
                (fun j hj0 hj1 ↦ hstat_int j (Finset.notMem_singleton.mpr hj0)
                  (Finset.notMem_singleton.mpr hj1)
                  (hx_int j (Finset.notMem_singleton.mpr hj0) (Finset.notMem_singleton.mpr hj1)))
              simp only [Finset.card_singleton]
              have hm_mem : heffernanModeIndex (m + 1) ∈ Finset.Icc 1 m := by
                rw [heffernanModeIndex_eq_ite, Finset.mem_Icc]
                split_ifs with he
                · rcases he with ⟨q, hq⟩; omega
                · omega
              have htop_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
              have hL_le : faceLower (m + 1) 1 1 (by omega) ≤ heffernanLowerCoeff (m + 1) := by
                rw [← twoPtUnitVal_mode (by omega)]
                exact faceLower_le_val (by omega) hm_mem
              have hU_ge : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ faceUpper (m + 1) 1 1 (by omega) := by
                rw [← twoPtUnitVal_top (by omega)]
                exact val_le_faceUpper (by omega) htop_mem
              exact ⟨hL_le.trans hstrict_11.1.le, hstrict_11.2.le.trans hU_ge⟩
      obtain ⟨x_min, hx_min_mem, hx_min_is⟩ := (isCompact_face01 (m + 1) A C).exists_isMinOn
        (face01_nonempty (m + 1) A C) (continuous_heffernanKernel (m + 1)).continuousOn
      obtain ⟨x_max, hx_max_mem, hx_max_is⟩ := (isCompact_face01 (m + 1) A C).exists_isMaxOn
        (face01_nonempty (m + 1) A C) (continuous_heffernanKernel (m + 1)).continuousOn
      have hupd_mem : ∀ z ∈ face01 (m + 1) A C, ∀ j, j ∉ A → j ∉ C → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Function.update z j t ∈ face01 (m + 1) A C := by
        intro z hz j hjA hjC t ht i _
        by_cases hij : i = j
        · subst hij; simp [hjA, hjC, ht]
        · rw [Function.update_of_ne hij]; exact hz i (Set.mem_univ i)
      have hstat_min : ∀ j, j ∉ A → j ∉ C → x_min j ∈ Set.Ioo (0 : ℝ) 1 →
          (∏ r ∈ Finset.univ.erase j, (x_min j - x_min r)) -
            heffernanKernel m (x_min ∘ j.succAbove) = 0 := by
        intro j hjA hjC hj_oo
        have hloc : IsLocalMin (fun t ↦ heffernanKernel (m + 1) (Function.update x_min j t))
            (x_min j) := by
          filter_upwards [Ioo_mem_nhds hj_oo.1 hj_oo.2] with t ht
          simpa using hx_min_is (hupd_mem x_min hx_min_mem j hjA hjC t
            (Set.Ioo_subset_Icc_self ht))
        rw [← (hasDerivAt_heffernanKernel_update (by omega) x_min j).deriv]
        exact hloc.deriv_eq_zero
      have hstat_max : ∀ j, j ∉ A → j ∉ C → x_max j ∈ Set.Ioo (0 : ℝ) 1 →
          (∏ r ∈ Finset.univ.erase j, (x_max j - x_max r)) -
            heffernanKernel m (x_max ∘ j.succAbove) = 0 := by
        intro j hjA hjC hj_oo
        have hloc : IsLocalMax (fun t ↦ heffernanKernel (m + 1) (Function.update x_max j t))
            (x_max j) := by
          filter_upwards [Ioo_mem_nhds hj_oo.1 hj_oo.2] with t ht
          simpa using hx_max_is (hupd_mem x_max hx_max_mem j hjA hjC t
            (Set.Ioo_subset_Icc_self ht))
        rw [← (hasDerivAt_heffernanKernel_update (by omega) x_max j).deriv]
        exact hloc.deriv_eq_zero
      exact ⟨(h_ext x_min hx_min_mem hstat_min).1.trans (hx_min_is hx),
        (hx_max_is hx).trans (h_ext x_max hx_max_mem hstat_max).2⟩

private lemma unit_box_bounds {k : ℕ} (hk : 2 ≤ k) (y : Fin k → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    heffernanLowerCoeff k ≤ heffernanKernel k y ∧ heffernanKernel k y ≤ (k : ℝ)⁻¹ :=
  box01_bounds_of_face01 hk (face01_bounds k hk) y hy

/-- **Sharp upper bound on `[a, b]^k`**: for `2 ≤ k`, `a ≤ b`, and `x : Fin k → ℝ` with
`x i ∈ [a, b]`, `heffernanKernel k x ≤ (1 / k) * (b - a) ^ k`. -/
theorem heffernanKernel_le_of_mem_Icc {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (hab : a ≤ b)
    (x : Fin k → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) :
    heffernanKernel k x ≤ (k : ℝ)⁻¹ * (b - a) ^ k := by
  have hk1 : 1 ≤ k := by omega
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hx_const : x = fun i ↦ 0 * x i + a := by
      ext i; linarith [(hx i).1, (hx i).2]
    rw [hx_const, heffernanKernel_affine hk1 0 a x, sub_self, zero_pow (by omega : k ≠ 0)]
    simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    let y : Fin k → ℝ := fun i ↦ (x i - a) / (b - a)
    have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨div_nonneg (sub_nonneg.mpr (hx i).1) hba_pos.le,
        (div_le_one hba_pos).mpr (sub_le_sub_right (hx i).2 a)⟩
    have hx_aff : x = fun i ↦ (b - a) * y i + a := by
      ext i; dsimp [y]; rw [mul_div_cancel₀ _ hba_pos.ne']; ring
    rw [hx_aff, heffernanKernel_affine hk1 (b - a) a y, mul_comm ((k : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (unit_box_bounds hk y hy).2 (pow_nonneg hba_pos.le k)

/-- **Sharp lower bound on `[a, b]^k`**: for `2 ≤ k`, `a ≤ b`, and `x : Fin k → ℝ` with
`x i ∈ [a, b]`, `heffernanLowerCoeff k * (b - a) ^ k ≤ heffernanKernel k x`. -/
theorem le_heffernanKernel_of_mem_Icc {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (hab : a ≤ b)
    (x : Fin k → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) :
    heffernanLowerCoeff k * (b - a) ^ k ≤ heffernanKernel k x := by
  have hk1 : 1 ≤ k := by omega
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hx_const : x = fun i ↦ 0 * x i + a := by
      ext i; linarith [(hx i).1, (hx i).2]
    rw [hx_const, heffernanKernel_affine hk1 0 a x, sub_self, zero_pow (by omega : k ≠ 0)]
    simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    let y : Fin k → ℝ := fun i ↦ (x i - a) / (b - a)
    have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨div_nonneg (sub_nonneg.mpr (hx i).1) hba_pos.le,
        (div_le_one hba_pos).mpr (sub_le_sub_right (hx i).2 a)⟩
    have hx_aff : x = fun i ↦ (b - a) * y i + a := by
      ext i; dsimp [y]; rw [mul_div_cancel₀ _ hba_pos.ne']; ring
    rw [hx_aff, heffernanKernel_affine hk1 (b - a) a y, mul_comm (heffernanLowerCoeff k)]
    exact mul_le_mul_of_nonneg_left (unit_box_bounds hk y hy).1 (pow_nonneg hba_pos.le k)

/-- **Strict open-interval bound for strictly increasing tuples** (`3 ≤ k`): if `StrictMono x` and
`x 0 - x_{k-1} = Δ`, then `heffernanKernel k x` lies strictly inside
`(heffernanLowerCoeff k * (-Δ) ^ k, (1 / k) * (-Δ) ^ k)`. -/
theorem heffernanKernel_strictMono_mem_Ioo {k : ℕ} (hk : 3 ≤ k) {Δ : ℝ} (x : Fin k → ℝ)
    (hmono : StrictMono x) (hΔ : x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩ = Δ) :
    heffernanKernel k x ∈ Set.Ioo (heffernanLowerCoeff k * (-Δ) ^ k) ((k : ℝ)⁻¹ * (-Δ) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm2 : 2 ≤ m := by omega
  let i₀ : Fin (m + 1) := ⟨0, by omega⟩
  let i₁ : Fin (m + 1) := ⟨m, by omega⟩
  have hi_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  have hx_lt : x i₀ < x i₁ := hmono hi_lt
  have hΔ' : x i₀ - x i₁ = Δ := hΔ
  have hnegΔ_pos : 0 < -Δ := by linarith
  have hba_eq : x i₁ - x i₀ = -Δ := by linarith
  let y : Fin (m + 1) → ℝ := fun i ↦ (x i - x i₀) / (-Δ)
  have hy0 : y i₀ = 0 := by simp [y]
  have hy1 : y i₁ = 1 := by simp [y, hba_eq, div_self hnegΔ_pos.ne']
  have hy_mono : StrictMono y := fun m₁ m₂ hm_lt ↦
    div_lt_div_of_pos_right (sub_lt_sub_right (hmono hm_lt) _) hnegΔ_pos
  have hy_int : ∀ j, j ≠ i₀ → j ≠ i₁ → y j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j hj0 hj1
    have hj_gt : i₀ < j := Fin.pos_iff_ne_zero.mpr (fun h ↦ hj0 (Fin.ext (by simp [h, i₀])))
    have hj_lt : j < i₁ :=
      Fin.mk_lt_mk.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun heq ↦ hj1 (Fin.ext heq))
    exact ⟨hy0 ▸ hy_mono hj_gt, hy1 ▸ hy_mono hj_lt⟩
  have hy_Icc : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    by_cases hj0 : j = i₀
    · simp [hj0, hy0]
    · by_cases hj1 : j = i₁
      · simp [hj1, hy1]
      · exact Set.Ioo_subset_Icc_self (hy_int j hj0 hj1)
  have hy_bounds := unit_box_bounds (by omega) y hy_Icc
  have hbox_prev : ∀ z : Fin m → ℝ, (∀ r, z r ∈ Set.Icc (0 : ℝ) 1) →
      heffernanLowerCoeff m ≤ heffernanKernel m z ∧ heffernanKernel m z ≤ (m : ℝ)⁻¹ :=
    fun z hz ↦ unit_box_bounds hm2 z hz
  have hy_strict : heffernanLowerCoeff (m + 1) < heffernanKernel (m + 1) y ∧
      heffernanKernel (m + 1) y < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    refine ⟨lt_of_le_of_ne hy_bounds.1 ?_, lt_of_le_of_ne hy_bounds.2 ?_⟩
    · intro heq_min
      have hstat : ∀ j, j ≠ i₀ → j ≠ i₁ →
          (∏ r ∈ Finset.univ.erase j, (y j - y r)) -
            heffernanKernel m (y ∘ j.succAbove) = 0 := by
        intro j hj0 hj1
        have hloc : IsLocalMin (fun t ↦ heffernanKernel (m + 1) (Function.update y j t))
            (y j) := by
          filter_upwards [Ioo_mem_nhds (hy_int j hj0 hj1).1 (hy_int j hj0 hj1).2] with t ht
          have hupd_Icc : ∀ r, Function.update y j t r ∈ Set.Icc (0 : ℝ) 1 := by
            intro r
            by_cases hrj : r = j
            · subst hrj; rw [Function.update_self]; exact Set.Ioo_subset_Icc_self ht
            · rw [Function.update_of_ne hrj]; exact hy_Icc r
          simpa [← heq_min] using (unit_box_bounds (by omega) _ hupd_Icc).1
        rw [← (hasDerivAt_heffernanKernel_update (by omega) y j).deriv]
        exact hloc.deriv_eq_zero
      exact (interior_stationary_one_one_strict hm2 hbox_prev i₀ i₁ hi_lt.ne y hy0 hy1
        hy_int hstat).1.ne heq_min
    · intro heq_max
      have hstat : ∀ j, j ≠ i₀ → j ≠ i₁ →
          (∏ r ∈ Finset.univ.erase j, (y j - y r)) -
            heffernanKernel m (y ∘ j.succAbove) = 0 := by
        intro j hj0 hj1
        have hloc : IsLocalMax (fun t ↦ heffernanKernel (m + 1) (Function.update y j t))
            (y j) := by
          filter_upwards [Ioo_mem_nhds (hy_int j hj0 hj1).1 (hy_int j hj0 hj1).2] with t ht
          have hupd_Icc : ∀ r, Function.update y j t r ∈ Set.Icc (0 : ℝ) 1 := by
            intro r
            by_cases hrj : r = j
            · subst hrj; rw [Function.update_self]; exact Set.Ioo_subset_Icc_self ht
            · rw [Function.update_of_ne hrj]; exact hy_Icc r
          simpa [heq_max] using (unit_box_bounds (by omega) _ hupd_Icc).2
        rw [← (hasDerivAt_heffernanKernel_update (by omega) y j).deriv]
        exact hloc.deriv_eq_zero
      exact (interior_stationary_one_one_strict hm2 hbox_prev i₀ i₁ hi_lt.ne y hy0 hy1
        hy_int hstat).2.ne heq_max
  have hx_aff : x = fun i ↦ (-Δ) * y i + x i₀ := by
    ext i; dsimp [y]; rw [mul_div_cancel₀ _ hnegΔ_pos.ne']; ring
  rw [hx_aff, heffernanKernel_affine (by omega) (-Δ) (x i₀) y]
  have hpow_pos : 0 < (-Δ) ^ (m + 1) := pow_pos hnegΔ_pos (m + 1)
  refine ⟨?_, ?_⟩
  · rw [mul_comm (heffernanLowerCoeff (m + 1))]
    exact mul_lt_mul_of_pos_left hy_strict.1 hpow_pos
  · rw [mul_comm (((m + 1 : ℕ) : ℝ)⁻¹)]
    exact mul_lt_mul_of_pos_left hy_strict.2 hpow_pos

/-- **Exact open-interval image on fixed-endpoint strictly increasing tuples** (`3 ≤ k`):
for `a < b`, the image of `{x : Fin k → ℝ | StrictMono x ∧ x 0 = a ∧ x_{k-1} = b}` under
`heffernanKernel k` is `Ioo (heffernanLowerCoeff k * (b - a) ^ k) ((1 / k) * (b - a) ^ k)`. -/
theorem image_heffernanKernel_strictMono_endpoints_eq_Ioo {k : ℕ} (hk : 3 ≤ k) {a b : ℝ}
    (hab : a < b) :
    heffernanKernel k '' {x : Fin k → ℝ |
        StrictMono x ∧ x ⟨0, by omega⟩ = a ∧ x ⟨k - 1, by omega⟩ = b} =
      Set.Ioo (heffernanLowerCoeff k * (b - a) ^ k) ((k : ℝ)⁻¹ * (b - a) ^ k) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hmono, ha, hb⟩, rfl⟩
    have hΔ : x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩ = a - b := by rw [ha, hb]
    simpa [neg_sub] using heffernanKernel_strictMono_mem_Ioo hk x hmono hΔ
  · intro z hz
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hpow_pos : 0 < (b - a) ^ k := pow_pos hba_pos k
    have hk1_ne0 : k - 1 ≠ 0 := by omega
    let w := z / (b - a) ^ k
    have hw : w ∈ Set.Ioo (heffernanLowerCoeff k) ((k : ℝ)⁻¹) :=
      ⟨(lt_div_iff₀ hpow_pos).mpr hz.1, (div_lt_iff₀ hpow_pos).mpr hz.2⟩
    let m_idx := heffernanModeIndex k
    have hm_idx_ge1 : 1 ≤ m_idx := by
      dsimp [m_idx]; rw [heffernanModeIndex_eq_ite]; split_ifs <;> omega
    have hm_idx_lt : m_idx ≤ k - 1 := by
      dsimp [m_idx]; rw [heffernanModeIndex_eq_ite]
      split_ifs with he
      · rcases he with ⟨m, rfl⟩; omega
      · omega
    let curve (r : ℕ) (ε : ℝ) : Fin k → ℝ := fun m ↦
      if (m : ℕ) = 0 then 0
      else if (m : ℕ) = k - 1 then 1
      else if (m : ℕ) < r then ε * (m : ℝ)
      else 1 - ε * ((k - 1 - (m : ℕ) : ℕ) : ℝ)
    have hcurve_lim : ∀ (r : ℕ), 1 ≤ r → r < k →
        Tendsto (fun ε : ℝ ↦ heffernanKernel k (curve r ε)) (𝓝 0)
          (𝓝 (twoPtUnitVal k r)) := by
      intro r hr1 hrk
      let v₀ : Fin k → ℝ := fun m ↦ if (m : ℕ) < r then 0 else 1
      have hv0_val : heffernanKernel k v₀ = twoPtUnitVal k r := by
        rw [heffernanKernel_twoPoint_prefix (by omega) hr1 hrk 0 1, twoPtUnitVal,
          show (0 : ℝ) - 1 = -1 by ring, mul_right_comm, ← pow_add,
          show 1 + r + k = k + 1 + r by omega]
      rw [← hv0_val]
      refine (continuous_heffernanKernel k).continuousAt.tendsto.comp ?_
      rw [tendsto_pi_nhds]
      intro m
      by_cases hm0 : (m : ℕ) = 0
      · have h0lt : 0 < r := by omega
        simp [curve, v₀, hm0, h0lt]
      · by_cases hmk : (m : ℕ) = k - 1
        · have hnotlt : ¬ k - 1 < r := by omega
          simp [curve, v₀, hmk, hk1_ne0, hnotlt]
        · by_cases hmr : (m : ℕ) < r
          · simp only [curve, v₀, hm0, hmk, hmr, ↓reduceIte]
            simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (m : ℝ)
          · simp only [curve, v₀, hm0, hmk, hmr, ↓reduceIte]
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ((k - 1 - (m : ℕ) : ℕ) : ℝ))
    have hcurve_mono : ∀ (r : ℕ), 1 ≤ r → r < k → ∀ ε : ℝ, 0 < ε → ε < (2 * (k : ℝ))⁻¹ →
        StrictMono (curve r ε) ∧ curve r ε ⟨0, by omega⟩ = 0 ∧
          curve r ε ⟨k - 1, by omega⟩ = 1 := by
      intro r _hr1 _hrk ε hε_pos hε_ub
      have hε_k : ε * (k : ℝ) < 2⁻¹ := (lt_inv_mul_iff₀' (by positivity)).mp
        (by simpa [mul_inv, mul_comm] using hε_ub)
      refine ⟨fun m₁ m₂ hm ↦ ?_, by simp [curve], by simp [curve, hk1_ne0]⟩
      have hm_lt : (m₁ : ℕ) < (m₂ : ℕ) := hm
      have hm2_le : (m₂ : ℕ) ≤ k - 1 := Nat.le_sub_one_of_lt m₂.isLt
      have hm1_lt_k : (m₁ : ℕ) < k - 1 := by omega
      have hm2_ne0 : (m₂ : ℕ) ≠ 0 := by omega
      have h_mid_bound : ∀ m : Fin k, (m : ℕ) ≠ 0 → (m : ℕ) ≠ k - 1 →
          ((m : ℕ) < r → 0 < ε * (m : ℝ) ∧ ε * (m : ℝ) < 2⁻¹) ∧
          (¬ (m : ℕ) < r → 2⁻¹ < 1 - ε * ((k - 1 - (m : ℕ) : ℕ) : ℝ) ∧
            1 - ε * ((k - 1 - (m : ℕ) : ℕ) : ℝ) < 1) := by
        intro m hne0 hnek
        have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0)
        have hm_lt_k : ((m : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr m.isLt
        have hsub_pos : (0 : ℝ) < ((k - 1 - (m : ℕ) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub_lt_k : ((k - 1 - (m : ℕ) : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
        refine ⟨fun _ ↦
            ⟨mul_pos hε_pos hm_pos, (mul_lt_mul_of_pos_left hm_lt_k hε_pos).trans hε_k⟩,
          fun _ ↦ ⟨?_, by linarith [mul_pos hε_pos hsub_pos]⟩⟩
        linarith [(mul_lt_mul_of_pos_left hsub_lt_k hε_pos).trans hε_k]
      by_cases hm1_0 : (m₁ : ℕ) = 0
      · by_cases hm2_k : (m₂ : ℕ) = k - 1
        · simp [curve, hm1_0, hm2_k, hk1_ne0]
        · simp only [curve, hm1_0, ↓reduceIte, hm2_ne0, hm2_k]
          split_ifs with hm2_r
          · exact ((h_mid_bound m₂ hm2_ne0 hm2_k).1 hm2_r).1
          · linarith [((h_mid_bound m₂ hm2_ne0 hm2_k).2 hm2_r).1]
      · have hm1_k : (m₁ : ℕ) ≠ k - 1 := by omega
        by_cases hm2_k : (m₂ : ℕ) = k - 1
        · simp only [curve, hm1_0, hm1_k, hm2_k, hk1_ne0, ↓reduceIte]
          split_ifs with hm1_r
          · linarith [((h_mid_bound m₁ hm1_0 hm1_k).1 hm1_r).2]
          · exact ((h_mid_bound m₁ hm1_0 hm1_k).2 hm1_r).2
        · simp only [curve, hm1_0, hm1_k, hm2_ne0, hm2_k, ↓reduceIte]
          by_cases hm1_r : (m₁ : ℕ) < r
          · by_cases hm2_r : (m₂ : ℕ) < r
            · simp only [hm1_r, hm2_r, ↓reduceIte]
              exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hm_lt) hε_pos
            · simp only [hm1_r, hm2_r, ↓reduceIte]
              linarith [((h_mid_bound m₁ hm1_0 hm1_k).1 hm1_r).2,
                ((h_mid_bound m₂ hm2_ne0 hm2_k).2 hm2_r).1]
          · have hm2_r : ¬ (m₂ : ℕ) < r := by omega
            simp only [hm1_r, hm2_r, ↓reduceIte]
            have hsub_gt : ((k - 1 - (m₂ : ℕ) : ℕ) : ℝ) < ((k - 1 - (m₁ : ℕ) : ℕ) : ℝ) :=
              Nat.cast_lt.mpr (by omega)
            linarith [mul_lt_mul_of_pos_left hsub_gt hε_pos]
    have hlim_low : Tendsto (fun ε : ℝ ↦ heffernanKernel k (curve m_idx ε)) (𝓝 0)
        (𝓝 (heffernanLowerCoeff k)) := by
      rw [← twoPtUnitVal_mode hk]
      exact hcurve_lim m_idx hm_idx_ge1 (by omega)
    have hlim_high : Tendsto (fun ε : ℝ ↦ heffernanKernel k (curve (k - 1) ε)) (𝓝 0)
        (𝓝 ((k : ℝ)⁻¹)) := by
      rw [← twoPtUnitVal_top (by omega)]
      exact hcurve_lim (k - 1) (by omega) (by omega)
    have h_ev_low := hlim_low.eventually (gt_mem_nhds hw.1)
    have h_ev_high := hlim_high.eventually (lt_mem_nhds hw.2)
    have h_Ioo_nhds : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ε ∈ Set.Ioo 0 ((2 * (k : ℝ))⁻¹) ∧
          heffernanKernel k (curve m_idx ε) < w ∧
          w < heffernanKernel k (curve (k - 1) ε) := by
      have hub_pos : (0 : ℝ) < (2 * (k : ℝ))⁻¹ := by positivity
      exact Filter.eventually_inf_principal.mpr <|
        Filter.mem_of_superset
          (Filter.inter_mem (Iio_mem_nhds hub_pos) (Filter.inter_mem h_ev_low h_ev_high))
          fun ε hε hpos ↦ ⟨⟨hpos, hε.1⟩, hε.2.1, hε.2.2⟩
    obtain ⟨ε, hε_Ioo, hε_lt, hε_gt⟩ := h_Ioo_nhds.exists
    let y₀ := curve m_idx ε
    let y₁ := curve (k - 1) ε
    have hy₀ := hcurve_mono m_idx hm_idx_ge1 (by omega) ε hε_Ioo.1 hε_Ioo.2
    have hy₁ := hcurve_mono (k - 1) (by omega) (by omega) ε hε_Ioo.1 hε_Ioo.2
    let γ : ℝ → Fin k → ℝ := fun t i ↦ (1 - t) * y₀ i + t * y₁ i
    have hγ_cont : Continuous (fun t : ℝ ↦ heffernanKernel k (γ t)) :=
      (continuous_heffernanKernel k).comp (by fun_prop)
    have hγ0 : γ 0 = y₀ := by ext i; simp [γ]
    have hγ1 : γ 1 = y₁ := by ext i; simp [γ]
    have hw_mem : w ∈ Set.Icc (heffernanKernel k (γ 0)) (heffernanKernel k (γ 1)) := by
      rw [hγ0, hγ1]
      exact ⟨hε_lt.le, hε_gt.le⟩
    obtain ⟨t, ht_Icc, htw⟩ := intermediate_value_Icc (zero_le_one' ℝ) hγ_cont.continuousOn hw_mem
    have htw' : heffernanKernel k (γ t) = w := htw
    let x : Fin k → ℝ := fun i ↦ (b - a) * γ t i + a
    refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro m₁ m₂ hm
      have hγ_mono : γ t m₁ < γ t m₂ := by
        have h0 := hy₀.1 hm
        have h1 := hy₁.1 hm
        rcases eq_or_lt_of_le ht_Icc.1 with rfl | ht0
        · simpa [γ] using h0
        · rcases eq_or_lt_of_le ht_Icc.2 with rfl | ht1
          · simpa [γ] using h1
          · dsimp [γ]; nlinarith
      exact add_lt_add_left (mul_lt_mul_of_pos_left hγ_mono hba_pos) a
    · dsimp only [x, γ, y₀, y₁]
      rw [hy₀.2.1, hy₁.2.1]
      ring
    · dsimp only [x, γ, y₀, y₁]
      rw [hy₀.2.2, hy₁.2.2]
      ring
    · rw [heffernanKernel_affine (by omega) (b - a) a (γ t), htw']
      exact mul_div_cancel₀ z hpow_pos.ne'

/-- **Exact open-interval image on strictly increasing tuples of given span** (`3 ≤ k`):
for `Δ < 0`, the image of `{x : Fin k → ℝ | StrictMono x ∧ x 0 - x_{k-1} = Δ}` under
`heffernanKernel k` is `Ioo (heffernanLowerCoeff k * (-Δ) ^ k) ((1 / k) * (-Δ) ^ k)`. -/
theorem image_heffernanKernel_strictMono_eq_Ioo {k : ℕ} (hk : 3 ≤ k) {Δ : ℝ} (hΔ : Δ < 0) :
    heffernanKernel k '' {x : Fin k → ℝ |
        StrictMono x ∧ x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩ = Δ} =
      Set.Ioo (heffernanLowerCoeff k * (-Δ) ^ k) ((k : ℝ)⁻¹ * (-Δ) ^ k) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hmono, hxΔ⟩, rfl⟩
    exact heffernanKernel_strictMono_mem_Ioo hk x hmono hxΔ
  · have hsub : {x : Fin k → ℝ |
        StrictMono x ∧ x ⟨0, by omega⟩ = 0 ∧ x ⟨k - 1, by omega⟩ = -Δ} ⊆
        {x : Fin k → ℝ | StrictMono x ∧ x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩ = Δ} := by
      rintro x ⟨hmono, h0, hk1⟩
      exact ⟨hmono, by linarith⟩
    have himg := image_heffernanKernel_strictMono_endpoints_eq_Ioo hk (a := 0) (b := -Δ)
      (by linarith)
    rw [sub_zero] at himg
    rw [← himg]
    exact Set.image_mono hsub

/-- **Sharpness of `3 ≤ k` in `image_heffernanKernel_strictMono_eq_Ioo`**: for `k = 2` and `Δ < 0`,
the image of `{x : Fin 2 → ℝ | StrictMono x ∧ x 0 - x 1 = Δ}` under `heffernanKernel 2` is the
singleton `{(-Δ) ^ 2 / 2}` rather than an open interval. -/
theorem image_heffernanKernel_two_strictMono_eq_singleton {Δ : ℝ} (hΔ : Δ < 0) :
    heffernanKernel 2 '' {x : Fin 2 → ℝ | StrictMono x ∧ x 0 - x 1 = Δ} = {(-Δ) ^ 2 / 2} := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨_, hxΔ⟩, rfl⟩
    rw [heffernanKernel_two, hxΔ]
    ring
  · rintro rfl
    refine ⟨![0, -Δ], ⟨?_, by simp⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · simp; linarith
      · exact (Nat.not_lt_zero _ hij).elim
      · exact (lt_irrefl _ hij).elim
    · rw [heffernanKernel_two]
      simp

end Extrema

end PaperLib.ProbabilityTheory
