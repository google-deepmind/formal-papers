module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import PaperLib.Analysis.Fredholm.EssentialSpectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# Essential Spectral Radius, Quasi-Compactness, and Peripheral Spectral Gap

For a bounded linear endomorphism `T : E →L[ℂ] E` of a complex Banach space `E`, the *essential
spectral radius* `T.essentialSpectralRadius` (valued in `ℝ≥0∞`) and its real counterpart
`T.essentialSpectralRadiusReal` (valued in `ℝ`) are defined via the spectral radius and Gelfand
radius of the Calkin coset `calkinMk ℂ E T` in `CalkinAlgebra ℂ E`. Combining the Calkin
identification `essentialSpectrum ℂ T = spectrum ℂ (calkinMk ℂ E T)` with Gelfand's spectral radius
formula yields Nussbaum's formula
`((T ^ n).essentialNorm) ^ (1 / n) → T.essentialSpectralRadiusReal` and the compact-approximation
criterion for bounding `T.essentialSpectralRadiusReal`.

Calling `T` *quasi-compact* (`ContinuousLinearMap.IsQuasiCompactOperator`) when
`T.essentialSpectralRadiusReal < 1`, we define the peripheral spectral annulus
`T.peripheralSpectrum κ = {μ ∈ spectrum ℂ T | κ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1}` and establish, for self-adjoint
operators on a complex Hilbert space `H`:

* the dyadic-power spectral bound `IsSelfAdjoint.norm_apply_le_of_pow_bound`,
* finiteness of multiplicity and isolation of spectral points with modulus strictly above
  `T.essentialSpectralRadiusReal`,
* rank-one orthogonal deflation `T - InnerProductSpace.rankOne ℂ u u` at a simple unit eigenvalue
  `1`, including the spectral-gap characterization `norm_sub_rankOneProj_lt_one_iff` and the
  punctured peripheral-spectrum dichotomy (`exists_mem_peripheralSpectrum_norm_eq_sub_rankOneProj`,
  `norm_sub_rankOneProj_le_of_peripheralSpectrum_diff_eq_empty`, and
  `norm_sub_rankOneProj_le_of_forall_peripheralSpectrum_diff_eq_empty`).

## Main declarations

* `ContinuousLinearMap.essentialSpectralRadius`,
  `ContinuousLinearMap.essentialSpectralRadiusReal`,
  `ContinuousLinearMap.essentialSpectralRadius_eq_ofReal`,
  `ContinuousLinearMap.toReal_essentialSpectralRadius`,
  `ContinuousLinearMap.norm_le_essentialSpectralRadiusReal_of_mem_essentialSpectrum`
* `ContinuousLinearMap.tendsto_essentialNorm_pow_rpow_one_div`,
  `ContinuousLinearMap.tendsto_sInf_norm_pow_sub_compact_rpow`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_le_of_exists_compact_bound`,
  `ContinuousLinearMap.essentialSpectralRadiusReal_id`
* `ContinuousLinearMap.IsQuasiCompactOperator`, `ContinuousLinearMap.peripheralSpectrum`,
  `ContinuousLinearMap.isQuasiCompactOperator_zero_l2Complex`,
  `ContinuousLinearMap.not_isQuasiCompactOperator_id_l2Complex`
* `IsSelfAdjoint.norm_apply_le_of_pow_bound`,
  `ContinuousLinearMap.hasEigenvalue_of_mem_spectrum_of_essentialSpectralRadiusReal_lt`,
  `ContinuousLinearMap.finite_spectrum_ge_of_isSelfAdjoint`,
  `ContinuousLinearMap.finite_peripheralSpectrum_of_isSelfAdjoint`
* `ContinuousLinearMap.pow_sub_rankOneProj`,
  `ContinuousLinearMap.norm_sub_rankOneProj_eq_toReal_spectralRadius`,
  `ContinuousLinearMap.spectrum_sub_rankOneProj_diff_zero_one`,
  `ContinuousLinearMap.one_notMem_spectrum_sub_rankOneProj_iff`,
  `ContinuousLinearMap.spectrum_sub_rankOneProj_eq_of_eigenspace_eq`,
  `ContinuousLinearMap.norm_sub_rankOneProj_lt_one_iff`,
  `ContinuousLinearMap.exists_mem_peripheralSpectrum_norm_eq_sub_rankOneProj`,
  `ContinuousLinearMap.norm_sub_rankOneProj_le_of_peripheralSpectrum_diff_eq_empty`,
  `ContinuousLinearMap.norm_sub_rankOneProj_le_of_forall_peripheralSpectrum_diff_eq_empty`
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace lp

/-! ### Dyadic-power spectral bound for self-adjoint Hilbert operators -/

namespace IsSelfAdjoint

section DyadicPowerBound

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma norm_apply_pow_two_pow_le {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) (v : H) :
    ∀ k : ℕ, ‖S v‖ ^ (2 ^ k) ≤ ‖v‖ ^ (2 ^ k - 1) * ‖(S ^ (2 ^ k)) v‖
  | 0 => by simp
  | k + 1 => by
    have ih := norm_apply_pow_two_pow_le hS v k
    have hpow_sa : IsSelfAdjoint (S ^ (2 ^ k)) := hS.pow (2 ^ k)
    have hcs : ‖(S ^ (2 ^ k)) v‖ ^ 2 ≤ ‖v‖ * ‖(S ^ (2 ^ (k + 1))) v‖ := by
      have hre : ‖(S ^ (2 ^ k)) v‖ ^ 2 = RCLike.re ⟪v, (S ^ (2 ^ (k + 1))) v⟫_𝕜 := by
        have h1 : ⟪(S ^ (2 ^ k)) v, (S ^ (2 ^ k)) v⟫_𝕜 = ⟪v, (S ^ (2 ^ (k + 1))) v⟫_𝕜 := by
          calc
            ⟪(S ^ (2 ^ k)) v, (S ^ (2 ^ k)) v⟫_𝕜
                = ⟪v, ContinuousLinearMap.adjoint (S ^ (2 ^ k)) ((S ^ (2 ^ k)) v)⟫_𝕜 :=
                  (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
            _ = ⟪v, ((S ^ (2 ^ k)) * (S ^ (2 ^ k))) v⟫_𝕜 := by
                  rw [hpow_sa.adjoint_eq]; rfl
            _ = ⟪v, (S ^ (2 ^ (k + 1))) v⟫_𝕜 := by
                  rw [← pow_add, ← two_mul, pow_succ']
        rw [← h1, inner_self_eq_norm_sq]
      rw [hre]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
    calc
      ‖S v‖ ^ (2 ^ (k + 1)) = (‖S v‖ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (‖v‖ ^ (2 ^ k - 1) * ‖(S ^ (2 ^ k)) v‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) ih 2
      _ = ‖v‖ ^ (2 * (2 ^ k - 1)) * ‖(S ^ (2 ^ k)) v‖ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      _ ≤ ‖v‖ ^ (2 * (2 ^ k - 1)) * (‖v‖ * ‖(S ^ (2 ^ (k + 1))) v‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ‖v‖ ^ (2 * (2 ^ k - 1) + 1) * ‖(S ^ (2 ^ (k + 1))) v‖ := by
            rw [← mul_assoc, ← pow_succ]
      _ = ‖v‖ ^ (2 ^ (k + 1) - 1) * ‖(S ^ (2 ^ (k + 1))) v‖ := by rw [hexp]

/-- **Dyadic-power bound for self-adjoint Hilbert operators**: if `S` is self-adjoint on a Hilbert
space over `ℝ` or `ℂ`, `0 ≤ ρ`, and `‖(S ^ m) v‖ ≤ M * ρ ^ m` for every `m ≥ 1`, then
`‖S v‖ ≤ ρ * ‖v‖`. -/
theorem norm_apply_le_of_pow_bound {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) {ρ M : ℝ}
    (hρ : 0 ≤ ρ) {v : H} (h : ∀ m ≥ 1, ‖(S ^ m) v‖ ≤ M * ρ ^ m) :
    ‖S v‖ ≤ ρ * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let C : ℝ := max M 1 / ‖v‖
  have hCpos : 0 < C := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hvpos
  have hbound : ∀ k : ℕ, ‖S v‖ ≤ C ^ ((2 ^ k : ℕ) : ℝ)⁻¹ * (ρ * ‖v‖) := by
    intro k
    have h2pos : (2 ^ k : ℕ) ≠ 0 := by positivity
    have h2ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hstep1 : ‖v‖ * ‖S v‖ ^ (2 ^ k) ≤ max M 1 * (ρ * ‖v‖) ^ (2 ^ k) := by
      have hk := norm_apply_pow_two_pow_le hS v k
      have hm : ‖(S ^ (2 ^ k)) v‖ ≤ max M 1 * ρ ^ (2 ^ k) :=
        (h (2 ^ k) h2ge).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hk hvpos.le
      calc
        ‖v‖ * ‖S v‖ ^ (2 ^ k)
            ≤ ‖v‖ * (‖v‖ ^ (2 ^ k - 1) * ‖(S ^ (2 ^ k)) v‖) := hmul
        _ = ‖v‖ ^ (2 ^ k) * ‖(S ^ (2 ^ k)) v‖ := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h2ge]
        _ ≤ ‖v‖ ^ (2 ^ k) * (max M 1 * ρ ^ (2 ^ k)) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
        _ = max M 1 * (ρ * ‖v‖) ^ (2 ^ k) := by
              rw [mul_pow]; ring
    have hstep2 : ‖S v‖ ^ (2 ^ k) ≤ C * (ρ * ‖v‖) ^ (2 ^ k) := by
      rw [mul_comm ‖v‖] at hstep1
      rw [show C * (ρ * ‖v‖) ^ (2 ^ k) = (max M 1 * (ρ * ‖v‖) ^ (2 ^ k)) / ‖v‖ by
        simp [C, div_mul_eq_mul_div]]
      exact (le_div_iff₀ hvpos).mpr hstep1
    have hrpow := Real.rpow_le_rpow (by positivity) hstep2
      (by positivity : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (norm_nonneg _) h2pos,
      Real.mul_rpow hCpos.le (by positivity),
      Real.pow_rpow_inv_natCast (mul_nonneg hρ hvpos.le) h2pos] at hrpow
    exact hrpow
  have h2atTop : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ hk.trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩
  have h2tend : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp h2atTop
  have hlim : Tendsto (fun k : ℕ ↦ C ^ ((2 ^ k : ℕ) : ℝ)⁻¹ * (ρ * ‖v‖)) atTop (𝓝 (ρ * ‖v‖)) := by
    simpa using (((Real.continuous_const_rpow hCpos.ne').tendsto' 0 1 (Real.rpow_zero C)).comp
      h2tend).mul_const (ρ * ‖v‖)
  exact ge_of_tendsto' hlim hbound

end DyadicPowerBound

end IsSelfAdjoint

/-! ### Essential spectral radius and Nussbaum--Gelfand formula -/

namespace ContinuousLinearMap

section EssentialSpectralRadiusDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **essential spectral radius** of a bounded linear endomorphism `T : E →L[ℂ] E` on a complex
normed space, valued in `ℝ≥0∞` as the spectral radius of its Calkin coset `calkinMk ℂ E T`. -/
noncomputable def essentialSpectralRadius (T : E →L[ℂ] E) : ℝ≥0∞ :=
  spectralRadius ℂ (calkinMk ℂ E T)

/-- Definitional unfolding of `ContinuousLinearMap.essentialSpectralRadius`. -/
theorem essentialSpectralRadius_def (T : E →L[ℂ] E) :
    T.essentialSpectralRadius = spectralRadius ℂ (calkinMk ℂ E T) :=
  (rfl)

/-- The real-valued **essential spectral radius** of `T : E →L[ℂ] E`, defined as the Gelfand radius
of its Calkin coset `calkinMk ℂ E T`. -/
noncomputable def essentialSpectralRadiusReal (T : E →L[ℂ] E) : ℝ :=
  gelfandRadius (calkinMk ℂ E T)

/-- Definitional unfolding of `ContinuousLinearMap.essentialSpectralRadiusReal`. -/
theorem essentialSpectralRadiusReal_def (T : E →L[ℂ] E) :
    T.essentialSpectralRadiusReal = gelfandRadius (calkinMk ℂ E T) :=
  (rfl)

/-- The real essential spectral radius is nonnegative. -/
@[simp]
theorem essentialSpectralRadiusReal_nonneg (T : E →L[ℂ] E) :
    0 ≤ T.essentialSpectralRadiusReal :=
  gelfandRadius_nonneg (calkinMk ℂ E T)

/-- The essential spectral radius is bounded above by the essential norm. -/
theorem essentialSpectralRadiusReal_le_essentialNorm (T : E →L[ℂ] E) :
    T.essentialSpectralRadiusReal ≤ T.essentialNorm := by
  rw [essentialSpectralRadiusReal_def, ← norm_calkinMk T]
  exact gelfandRadius_le_norm (calkinMk ℂ E T)

/-- The essential spectral radius is bounded above by the operator norm. -/
theorem essentialSpectralRadiusReal_le_opNorm (T : E →L[ℂ] E) :
    T.essentialSpectralRadiusReal ≤ ‖T‖ :=
  (essentialSpectralRadiusReal_le_essentialNorm T).trans (essentialNorm_le_opNorm T)

/-- The essential spectral radius is bounded above by the Gelfand radius `gelfandRadius T`. -/
theorem essentialSpectralRadiusReal_le_gelfandRadius (T : E →L[ℂ] E) :
    T.essentialSpectralRadiusReal ≤ gelfandRadius T := by
  rw [essentialSpectralRadiusReal_def]
  refine gelfandRadius_le_of_norm_pow_le 1 fun n ↦ ?_
  rw [one_mul, ← map_pow, norm_calkinMk]
  exact essentialNorm_le_opNorm (T ^ n)

/-- The zero operator has essential spectral radius `0`. -/
@[simp, grind =]
theorem essentialSpectralRadiusReal_zero :
    (0 : E →L[ℂ] E).essentialSpectralRadiusReal = 0 := by
  rw [essentialSpectralRadiusReal_def, map_zero, gelfandRadius_zero]

/-- Negation preserves the essential spectral radius. -/
@[simp, grind =]
theorem essentialSpectralRadiusReal_neg (T : E →L[ℂ] E) :
    (-T).essentialSpectralRadiusReal = T.essentialSpectralRadiusReal := by
  rw [essentialSpectralRadiusReal_def, essentialSpectralRadiusReal_def, map_neg, gelfandRadius_neg]

/-- Scalar homogeneity of the essential spectral radius. -/
@[simp]
theorem essentialSpectralRadiusReal_smul (c : ℂ) (T : E →L[ℂ] E) :
    (c • T).essentialSpectralRadiusReal = ‖c‖ * T.essentialSpectralRadiusReal := by
  rw [essentialSpectralRadiusReal_def, essentialSpectralRadiusReal_def, map_smul]
  exact gelfandRadius_smul c (calkinMk ℂ E T)

/-- Every compact operator has essential spectral radius `0`. -/
@[simp]
theorem essentialSpectralRadiusReal_of_isCompactOperator {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) : K.essentialSpectralRadiusReal = 0 := by
  rw [essentialSpectralRadiusReal_def, calkinMk_eq_zero_iff.mpr hK, gelfandRadius_zero]

/-- Adding a compact operator leaves the essential spectral radius unchanged. -/
@[simp]
theorem essentialSpectralRadiusReal_add_of_isCompactOperator (T : E →L[ℂ] E) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) :
    (T + K).essentialSpectralRadiusReal = T.essentialSpectralRadiusReal := by
  rw [essentialSpectralRadiusReal_def, essentialSpectralRadiusReal_def, map_add,
    calkinMk_eq_zero_iff.mpr hK, add_zero]

/-- Subtracting a compact operator leaves the essential spectral radius unchanged. -/
@[simp]
theorem essentialSpectralRadiusReal_sub_of_isCompactOperator (T : E →L[ℂ] E) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) :
    (T - K).essentialSpectralRadiusReal = T.essentialSpectralRadiusReal := by
  rw [essentialSpectralRadiusReal_def, essentialSpectralRadiusReal_def, map_sub,
    calkinMk_eq_zero_iff.mpr hK, sub_zero]

/-- **Nussbaum--Gelfand formula** (essential-norm form): `‖T ^ n‖_ess ^ (1 / n)` converges to
`T.essentialSpectralRadiusReal` as `n → ∞`. -/
theorem tendsto_essentialNorm_pow_rpow_one_div (T : E →L[ℂ] E) :
    Tendsto (fun n : ℕ ↦ (T ^ n).essentialNorm ^ (1 / (n : ℝ))) atTop
      (𝓝 T.essentialSpectralRadiusReal) := by
  have h := tendsto_gelfandRadius (calkinMk ℂ E T)
  simpa only [essentialSpectralRadiusReal_def, ← map_pow, norm_calkinMk, one_div] using h

/-- **Nussbaum--Gelfand formula** (compact-distance infimum form): the `n`-th root of the distance
from `T ^ n` to the ideal of compact operators converges to `T.essentialSpectralRadiusReal`. -/
theorem tendsto_sInf_norm_pow_sub_compact_rpow (T : E →L[ℂ] E) :
    Tendsto
      (fun n : ℕ ↦
        (sInf ((fun K : E →L[ℂ] E ↦ ‖T ^ n - K‖) '' {K | IsCompactOperator K})) ^ (1 / (n : ℝ)))
      atTop (𝓝 T.essentialSpectralRadiusReal) := by
  simpa only [← essentialNorm_eq_sInf_norm_sub] using tendsto_essentialNorm_pow_rpow_one_div T

/-- **Compact-approximation upper bound on the essential spectral radius**: if `0 ≤ r`, `0 < C`,
and for every `n ≥ 1` there exists a compact operator `K` with `‖T ^ n - K‖ ≤ C * r ^ n`, then
`T.essentialSpectralRadiusReal ≤ r`. -/
theorem essentialSpectralRadiusReal_le_of_exists_compact_bound {T : E →L[ℂ] E} {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 < C)
    (h : ∀ n ≥ 1, ∃ K : E →L[ℂ] E, IsCompactOperator K ∧ ‖T ^ n - K‖ ≤ C * r ^ n) :
    T.essentialSpectralRadiusReal ≤ r := by
  have hlim : Tendsto (fun n : ℕ ↦ C ^ (1 / (n : ℝ)) * r) atTop (𝓝 r) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_nhds_zero_nat
    simpa using (((Real.continuous_const_rpow hC.ne').tendsto' 0 1 (Real.rpow_zero C)).comp
      hinv).mul_const r
  refine le_of_tendsto_of_tendsto (tendsto_essentialNorm_pow_rpow_one_div T) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨K, hK, hTK⟩ := h n hn
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hess : (T ^ n).essentialNorm ≤ C * r ^ n :=
    (essentialNorm_le_norm_sub (T ^ n) hK).trans hTK
  have hrpow := Real.rpow_le_rpow (essentialNorm_nonneg _) hess
    (one_div_nonneg.mpr (Nat.cast_nonneg n))
  rw [Real.mul_rpow hC.le (by positivity), one_div, Real.pow_rpow_inv_natCast hr hne, ← one_div]
    at hrpow
  exact hrpow

/-! ### Quasi-compactness and peripheral spectrum -/

/-- A bounded endomorphism `T : E →L[ℂ] E` on a complex normed space is **quasi-compact** if its
essential spectral radius is strictly less than `1`. -/
def IsQuasiCompactOperator (T : E →L[ℂ] E) : Prop :=
  T.essentialSpectralRadiusReal < 1

/-- Definitional unfolding of `ContinuousLinearMap.IsQuasiCompactOperator`. -/
theorem isQuasiCompactOperator_def (T : E →L[ℂ] E) :
    T.IsQuasiCompactOperator = (T.essentialSpectralRadiusReal < 1) :=
  (rfl)

/-- Characterization of `T.IsQuasiCompactOperator` as `T.essentialSpectralRadiusReal < 1`. -/
@[simp, grind =]
theorem isQuasiCompactOperator_iff {T : E →L[ℂ] E} :
    T.IsQuasiCompactOperator ↔ T.essentialSpectralRadiusReal < 1 :=
  Iff.rfl

/-- Every compact operator is quasi-compact. -/
theorem IsQuasiCompactOperator.of_isCompactOperator {K : E →L[ℂ] E} (hK : IsCompactOperator K) :
    K.IsQuasiCompactOperator := by
  rw [isQuasiCompactOperator_iff, essentialSpectralRadiusReal_of_isCompactOperator hK]
  exact zero_lt_one

/-- An operator whose essential spectral radius is bounded by `r < 1` is quasi-compact. -/
theorem IsQuasiCompactOperator.of_le_lt_one {T : E →L[ℂ] E} {r : ℝ}
    (hle : T.essentialSpectralRadiusReal ≤ r) (hr : r < 1) :
    T.IsQuasiCompactOperator :=
  hle.trans_lt hr

/-- The zero operator is quasi-compact. -/
theorem IsQuasiCompactOperator.zero : (0 : E →L[ℂ] E).IsQuasiCompactOperator := by
  rw [isQuasiCompactOperator_iff, essentialSpectralRadiusReal_zero]
  exact zero_lt_one

/-- Compact perturbations preserve quasi-compactness. -/
theorem IsQuasiCompactOperator.add_of_isCompactOperator {T K : E →L[ℂ] E}
    (hT : T.IsQuasiCompactOperator) (hK : IsCompactOperator K) :
    (T + K).IsQuasiCompactOperator := by
  rw [isQuasiCompactOperator_iff, essentialSpectralRadiusReal_add_of_isCompactOperator T hK]
  exact hT

/-- Subtracting a compact operator preserves quasi-compactness. -/
theorem IsQuasiCompactOperator.sub_of_isCompactOperator {T K : E →L[ℂ] E}
    (hT : T.IsQuasiCompactOperator) (hK : IsCompactOperator K) :
    (T - K).IsQuasiCompactOperator := by
  rw [isQuasiCompactOperator_iff, essentialSpectralRadiusReal_sub_of_isCompactOperator T hK]
  exact hT

/-- Every operator of essential norm strictly less than `1` is quasi-compact. -/
theorem IsQuasiCompactOperator.of_essentialNorm_lt_one {T : E →L[ℂ] E}
    (hT : T.essentialNorm < 1) : T.IsQuasiCompactOperator :=
  (essentialSpectralRadiusReal_le_essentialNorm T).trans_lt hT

/-- Every strict contraction (`‖T‖ < 1`) is quasi-compact. -/
theorem IsQuasiCompactOperator.of_norm_lt_one {T : E →L[ℂ] E} (hT : ‖T‖ < 1) :
    T.IsQuasiCompactOperator :=
  (essentialSpectralRadiusReal_le_opNorm T).trans_lt hT

/-- The **peripheral spectral annulus** of `T : E →L[ℂ] E` at threshold `κ : ℝ`, consisting of all
spectral values `μ ∈ spectrum ℂ T` with `κ ≤ ‖μ‖ ≤ 1`. -/
def peripheralSpectrum (T : E →L[ℂ] E) (κ : ℝ) : Set ℂ :=
  {μ ∈ spectrum ℂ T | κ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1}

/-- Definitional unfolding of `ContinuousLinearMap.peripheralSpectrum`. -/
theorem peripheralSpectrum_def (T : E →L[ℂ] E) (κ : ℝ) :
    T.peripheralSpectrum κ = {μ ∈ spectrum ℂ T | κ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1} :=
  (rfl)

/-- Membership characterization for `ContinuousLinearMap.peripheralSpectrum`. -/
@[simp, grind =]
theorem mem_peripheralSpectrum_iff {T : E →L[ℂ] E} {κ : ℝ} {μ : ℂ} :
    μ ∈ T.peripheralSpectrum κ ↔ μ ∈ spectrum ℂ T ∧ κ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1 :=
  Iff.rfl

end EssentialSpectralRadiusDefs

section EssentialSpectralRadiusComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Agreement between the `ℝ≥0∞`-valued and real-valued essential spectral radii on a complex
Banach space. -/
theorem essentialSpectralRadius_eq_ofReal (T : E →L[ℂ] E) :
    T.essentialSpectralRadius = ENNReal.ofReal T.essentialSpectralRadiusReal :=
  spectrum.spectralRadius_eq_gelfandRadius (calkinMk ℂ E T)

/-- Converting `T.essentialSpectralRadius` to `ℝ` recovers `T.essentialSpectralRadiusReal`. -/
@[simp]
theorem toReal_essentialSpectralRadius (T : E →L[ℂ] E) :
    T.essentialSpectralRadius.toReal = T.essentialSpectralRadiusReal := by
  rw [essentialSpectralRadius_eq_ofReal,
    ENNReal.toReal_ofReal (essentialSpectralRadiusReal_nonneg T)]

/-- The `ℝ≥0∞`-valued essential spectral radius is bounded above by the ordinary spectral radius. -/
theorem essentialSpectralRadius_le_spectralRadius (T : E →L[ℂ] E) :
    T.essentialSpectralRadius ≤ spectralRadius ℂ T := by
  rw [essentialSpectralRadius_eq_ofReal, spectrum.spectralRadius_eq_gelfandRadius T]
  exact ENNReal.ofReal_le_ofReal (essentialSpectralRadiusReal_le_gelfandRadius T)

/-- The real essential spectral radius is bounded above by `(spectralRadius ℂ T).toReal`. -/
theorem essentialSpectralRadiusReal_le_spectralRadius (T : E →L[ℂ] E) :
    T.essentialSpectralRadiusReal ≤ (spectralRadius ℂ T).toReal := by
  rw [spectrum.spectralRadius_eq_gelfandRadius T, ENNReal.toReal_ofReal (gelfandRadius_nonneg T)]
  exact essentialSpectralRadiusReal_le_gelfandRadius T

/-- Every point of `essentialSpectrum ℂ T` has norm at most `T.essentialSpectralRadiusReal`. -/
theorem norm_le_essentialSpectralRadiusReal_of_mem_essentialSpectrum {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ essentialSpectrum ℂ T) : ‖μ‖ ≤ T.essentialSpectralRadiusReal := by
  rw [essentialSpectrum_eq_spectrum_calkinMk] at hμ
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ T.essentialSpectralRadius := by
    rw [essentialSpectralRadius_def, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (calkinMk ℂ E T)) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  rw [essentialSpectralRadius_eq_ofReal] at hle
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa [ENNReal.toReal_ofReal (essentialSpectralRadiusReal_nonneg T)] using htoReal

/-- Any scalar `μ : ℂ` with `T.essentialSpectralRadiusReal < ‖μ‖` lies outside
`essentialSpectrum ℂ T`. -/
theorem notMem_essentialSpectrum_of_essentialSpectralRadiusReal_lt {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : T.essentialSpectralRadiusReal < ‖μ‖) : μ ∉ essentialSpectrum ℂ T :=
  fun hmem ↦ hμ.not_ge (norm_le_essentialSpectralRadiusReal_of_mem_essentialSpectrum hmem)

/-- On an infinite-dimensional complex Banach space `E`, the identity operator has essential
spectral radius `1`. -/
theorem essentialSpectralRadiusReal_id (hE : ¬ FiniteDimensional ℂ E) :
    (ContinuousLinearMap.id ℂ E).essentialSpectralRadiusReal = 1 := by
  let _ : NormOneClass (CalkinAlgebra ℂ E) := ⟨norm_one_calkinAlgebra hE⟩
  rw [essentialSpectralRadiusReal_def]
  change gelfandRadius (calkinMk ℂ E 1) = 1
  rw [map_one, gelfandRadius_one]

/-- For a quasi-compact operator `T`, `1` does not belong to `essentialSpectrum ℂ T`. -/
theorem IsQuasiCompactOperator.one_notMem_essentialSpectrum {T : E →L[ℂ] E}
    (hT : T.IsQuasiCompactOperator) : (1 : ℂ) ∉ essentialSpectrum ℂ T :=
  notMem_essentialSpectrum_of_essentialSpectralRadiusReal_lt (by simpa using hT)

end EssentialSpectralRadiusComplete

section QuasiCompactWitnesses

/-- Positive `[Nontrivial]` witness: the zero operator on `lp (fun _ : ℕ ↦ ℂ) 2` is
quasi-compact. -/
theorem isQuasiCompactOperator_zero_l2Complex :
    (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).IsQuasiCompactOperator :=
  .zero

/-- Negative `[Nontrivial]` witness: the identity operator on `lp (fun _ : ℕ ↦ ℂ) 2` is not
quasi-compact. -/
theorem not_isQuasiCompactOperator_id_l2Complex :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).IsQuasiCompactOperator := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
  rw [isQuasiCompactOperator_iff, essentialSpectralRadiusReal_id hinf]
  exact lt_irrefl 1

end QuasiCompactWitnesses

/-! ### Self-adjoint discrete peripheral spectrum and rank-one orthogonal deflation -/

section HilbertSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma eigenspace_eq_ker_sub_smul (T : H →L[ℂ] H) (μ : ℂ) :
    Module.End.eigenspace (T : Module.End ℂ H) μ = (T - μ • (1 : H →L[ℂ] H)).ker := by
  ext x
  simp [sub_eq_zero]

/-- For a self-adjoint operator `T` on a complex Hilbert space `H`, every spectral value `μ` with
`T.essentialSpectralRadiusReal < ‖μ‖` is an eigenvalue of finite multiplicity. -/
theorem hasEigenvalue_of_mem_spectrum_of_essentialSpectralRadiusReal_lt {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {μ : ℂ} (hμ_spec : μ ∈ spectrum ℂ T)
    (hμ_gt : T.essentialSpectralRadiusReal < ‖μ‖) :
    Module.End.HasEigenvalue (T : Module.End ℂ H) μ ∧
      FiniteDimensional ℂ (Module.End.eigenspace (T : Module.End ℂ H) μ) := by
  have hdiff : μ ∈ spectrum ℂ T \ essentialSpectrum ℂ T :=
    ⟨hμ_spec, notMem_essentialSpectrum_of_essentialSpectralRadiusReal_lt hμ_gt⟩
  have hnt : Nontrivial (T - μ • (1 : H →L[ℂ] H)).ker :=
    nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hT hdiff
  have hfin : FiniteDimensional ℂ (T - μ • (1 : H →L[ℂ] H)).ker :=
    ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT).mp hdiff).2.2
  rw [Module.End.hasEigenvalue_iff, eigenspace_eq_ker_sub_smul]
  exact ⟨Submodule.nontrivial_iff_ne_bot.mp hnt, hfin⟩

/-- For a self-adjoint operator `T` on a complex Hilbert space `H` and `κ` strictly above
`T.essentialSpectralRadiusReal`, the set `{μ ∈ spectrum ℂ T | κ ≤ ‖μ‖}` is finite. -/
theorem finite_spectrum_ge_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {κ : ℝ}
    (hκ : T.essentialSpectralRadiusReal < κ) :
    {μ ∈ spectrum ℂ T | κ ≤ ‖μ‖}.Finite := by
  set S : Set ℂ := {μ ∈ spectrum ℂ T | κ ≤ ‖μ‖}
  have hS_closed : IsClosed S :=
    show IsClosed (spectrum ℂ T ∩ {μ : ℂ | κ ≤ ‖μ‖}) from
      (spectrum.isClosed ℂ T).inter (isClosed_le continuous_const continuous_norm)
  have hS_compact : IsCompact S :=
    (spectrum.isCompact ℂ T).of_isClosed_subset hS_closed (fun _ h ↦ h.1)
  by_contra hinf
  obtain ⟨μ, hμS, hacc⟩ := (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact
    hS_compact Subset.rfl
  have hdiff : μ ∈ spectrum ℂ T \ essentialSpectrum ℂ T :=
    ⟨hμS.1, notMem_essentialSpectrum_of_essentialSpectralRadiusReal_lt (hκ.trans_le hμS.2)⟩
  have hnot_acc : ¬ AccPt μ (𝓟 (spectrum ℂ T)) :=
    ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT).mp hdiff).2.1
  exact hnot_acc (hacc.mono (principal_mono.mpr fun _ hx ↦ hx.1))

/-- For a self-adjoint operator `T` on a complex Hilbert space `H` and `κ` strictly above
`T.essentialSpectralRadiusReal`, the peripheral spectrum `T.peripheralSpectrum κ` is finite. -/
theorem finite_peripheralSpectrum_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {κ : ℝ}
    (hκ : T.essentialSpectralRadiusReal < κ) :
    (T.peripheralSpectrum κ).Finite :=
  (finite_spectrum_ge_of_isSelfAdjoint hT hκ).subset fun _ hμ ↦ ⟨hμ.1, hμ.2.1⟩

private lemma rankOne_comp_of_isSelfAdjoint {T : H →L[ℂ] H} {u : H} (hT : IsSelfAdjoint T)
    (hTu : T u = u) :
    (InnerProductSpace.rankOne ℂ u u).comp T = InnerProductSpace.rankOne ℂ u u := by
  rw [InnerProductSpace.rankOne_comp, hT.adjoint_eq, hTu]

/-- For a self-adjoint operator `T` with unit eigenvector `u` (`T u = u`, `‖u‖ = 1`), every positive
power of the deflated operator satisfies
`(T - InnerProductSpace.rankOne ℂ u u) ^ n = T ^ n - InnerProductSpace.rankOne ℂ u u`. -/
theorem pow_sub_rankOneProj {T : H →L[ℂ] H} {u : H} (hT : IsSelfAdjoint T) (hTu : T u = u)
    (hu : ‖u‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    (T - InnerProductSpace.rankOne ℂ u u) ^ n = T ^ n - InnerProductSpace.rankOne ℂ u u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hP2 : InnerProductSpace.rankOne ℂ u u * InnerProductSpace.rankOne ℂ u u =
        InnerProductSpace.rankOne ℂ u u :=
      (InnerProductSpace.isIdempotentElem_rankOne_self hu).eq
    have hPT : InnerProductSpace.rankOne ℂ u u * T = InnerProductSpace.rankOne ℂ u u :=
      rankOne_comp_of_isSelfAdjoint hT hTu
    have hTkP :
        T ^ (k + 1) * InnerProductSpace.rankOne ℂ u u = InnerProductSpace.rankOne ℂ u u := by
      have hTku : (T ^ (k + 1)) u = u := by
        clear ih
        induction k with
        | zero => simpa using hTu
        | succ m ihm =>
          rw [pow_succ', _root_.mul_apply_eq_comp, ihm, hTu]
      change (T ^ (k + 1)).comp (InnerProductSpace.rankOne ℂ u u) = InnerProductSpace.rankOne ℂ u u
      rw [InnerProductSpace.comp_rankOne, hTku]
    rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ, hTkP, hPT, hP2]
    abel

/-- For self-adjoint `T`, the operator norm of `T - InnerProductSpace.rankOne ℂ u u` equals the
real spectral radius `(spectralRadius ℂ (T - InnerProductSpace.rankOne ℂ u u)).toReal`. -/
theorem norm_sub_rankOneProj_eq_toReal_spectralRadius {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (u : H) :
    ‖T - InnerProductSpace.rankOne ℂ u u‖ =
      (spectralRadius ℂ (T - InnerProductSpace.rankOne ℂ u u)).toReal :=
  (hT.sub (InnerProductSpace.adjoint_rankOne u u)).toReal_spectralRadius_complex_eq_norm.symm

private lemma isUnit_of_idempotent_block {A : Type*} [Ring A] [Algebra ℂ A]
    {X Y P : A} {c : ℂ} (hc : c ≠ 0)
    (hX_comm : Commute X P)
    (hY_agree_right : Y * (1 - P) = X * (1 - P))
    (hY_agree_left : (1 - P) * Y = (1 - P) * X)
    (hYP : Y * P = c • P) (hPY : P * Y = c • P) (hX : IsUnit X) : IsUnit Y := by
  obtain ⟨U, rfl⟩ := hX
  have hUinvP : U.inv * P = P * U.inv := by
    have h := congrArg (fun Z ↦ U.inv * Z * U.inv) hX_comm.eq
    simp only [mul_assoc] at h
    have h1 : U.inv * (U.val * (P * U.inv)) = P * U.inv := by
      rw [← mul_assoc, U.inv_val, one_mul]
    have h2 : U.inv * (P * (U.val * U.inv)) = U.inv * P := by
      rw [U.val_inv, mul_one]
    rw [h1, h2] at h
    exact h.symm
  have hUinv1P : (1 - P) * U.inv = U.inv * (1 - P) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hUinvP]
  let V : A := U.inv * (1 - P) + c⁻¹ • P
  have hright : Y * V = 1 := by
    calc
      Y * V = Y * (U.inv * (1 - P)) + c⁻¹ • (Y * P) := by simp [V, mul_add]
      _ = Y * (1 - P) * U.inv + c⁻¹ • (c • P) := by rw [← hUinv1P, ← mul_assoc, hYP]
      _ = U.val * (1 - P) * U.inv + P := by
            rw [hY_agree_right, smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = U.val * U.inv * (1 - P) + P := by rw [mul_assoc, hUinv1P, ← mul_assoc]
      _ = 1 := by rw [U.val_inv, one_mul, sub_add_cancel]
  have hleft : V * Y = 1 := by
    calc
      V * Y = U.inv * ((1 - P) * Y) + c⁻¹ • (P * Y) := by simp [V, add_mul, mul_assoc]
      _ = U.inv * ((1 - P) * U.val) + c⁻¹ • (c • P) := by rw [hY_agree_left, hPY]
      _ = (1 - P) * (U.inv * U.val) + P := by
            rw [← mul_assoc, ← hUinv1P, mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = 1 := by rw [U.inv_val, mul_one, sub_add_cancel]
  exact ⟨⟨Y, V, hright, hleft⟩, rfl⟩

/-- Away from `{0, 1}`, rank-one orthogonal deflation at a unit eigenvector `u` (`T u = u`,
`‖u‖ = 1`) preserves the spectrum:
`spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) \ {0, 1} = spectrum ℂ T \ {0, 1}`. -/
theorem spectrum_sub_rankOneProj_diff_zero_one {T : H →L[ℂ] H} {u : H} (hT : IsSelfAdjoint T)
    (hTu : T u = u) (hu : ‖u‖ = 1) :
    spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) \ {0, 1} = spectrum ℂ T \ {0, 1} := by
  set P : H →L[ℂ] H := InnerProductSpace.rankOne ℂ u u
  have hP2 : P * P = P := (InnerProductSpace.isIdempotentElem_rankOne_self hu).eq
  have hTP : T * P = P := by
    change T.comp (InnerProductSpace.rankOne ℂ u u) = InnerProductSpace.rankOne ℂ u u
    rw [InnerProductSpace.comp_rankOne, hTu]
  have hPT : P * T = P := rankOne_comp_of_isSelfAdjoint hT hTu
  have hP1P : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
  have h1PP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP2, sub_self]
  ext μ
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  refine and_congr_left fun ⟨hμ0, hμ1⟩ ↦ ?_
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one]
  have hcommT : Commute (μ • (1 : H →L[ℂ] H) - T) P := by
    rw [Commute, SemiconjBy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hTP, hPT]
  have hcommS : Commute (μ • (1 : H →L[ℂ] H) - (T - P)) P := by
    rw [Commute, SemiconjBy, sub_mul, mul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hTP, hPT]
  have hagree_r :
      (μ • (1 : H →L[ℂ] H) - T) * (1 - P) = (μ • 1 - (T - P)) * (1 - P) := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm, add_mul, hP1P, add_zero]
  have hagree_l :
      (1 - P) * (μ • (1 : H →L[ℂ] H) - T) = (1 - P) * (μ • 1 - (T - P)) := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm, mul_add, h1PP, add_zero]
  refine ⟨isUnit_of_idempotent_block (sub_ne_zero.mpr hμ1) hcommS hagree_r hagree_l ?_ ?_,
    isUnit_of_idempotent_block hμ0 hcommT hagree_r.symm hagree_l.symm ?_ ?_⟩
  · rw [sub_mul, smul_mul_assoc, one_mul, hTP, sub_smul, one_smul]
  · rw [mul_sub, mul_smul_comm, mul_one, hPT, sub_smul, one_smul]
  · rw [sub_mul, sub_mul, smul_mul_assoc, one_mul, hTP, hP2, sub_self, sub_zero]
  · rw [mul_sub, mul_sub, mul_smul_comm, mul_one, hPT, hP2, sub_self, sub_zero]

/-- When `1` is a simple eigenvalue of a self-adjoint operator `T` with unit eigenvector `u`,
`1` is removed from the spectrum of `T - InnerProductSpace.rankOne ℂ u u` if and only if
`1 ∉ essentialSpectrum ℂ T`. -/
theorem one_notMem_spectrum_sub_rankOneProj_iff {T : H →L[ℂ] H} {u : H} (hT : IsSelfAdjoint T)
    (hTu : T u = u) (hu : ‖u‖ = 1)
    (heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u}) :
    (1 : ℂ) ∉ spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) ↔
      (1 : ℂ) ∉ essentialSpectrum ℂ T := by
  have hP_cpt : IsCompactOperator (InnerProductSpace.rankOne ℂ u u) :=
    InnerProductSpace.isCompactOperator_rankOne u u
  have hnegP_cpt : IsCompactOperator (-InnerProductSpace.rankOne ℂ u u : H →L[ℂ] H) := by
    simpa only [FunLike.coe_neg] using hP_cpt.neg
  have hess_eq : essentialSpectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) =
      essentialSpectrum ℂ T := by
    simpa only [sub_eq_add_neg] using essentialSpectrum_add_of_isCompactOperator T hnegP_cpt
  constructor
  · intro hnot hmem
    exact hnot (essentialSpectrum_subset_spectrum (T - InnerProductSpace.rankOne ℂ u u)
      (hess_eq.symm ▸ hmem))
  · intro hnot hmem
    have hdiff :
        (1 : ℂ) ∈ spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) \
          essentialSpectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) :=
      ⟨hmem, hess_eq.symm ▸ hnot⟩
    have hnt := nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum
      (hT.sub (InnerProductSpace.adjoint_rankOne u u)) hdiff
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ :=
      exists_ne (0 : ((T - InnerProductSpace.rankOne ℂ u u) - (1 : ℂ) • 1).ker)
    have hv0 : v ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    have hSv : (T - InnerProductSpace.rankOne ℂ u u) v = v := by
      simpa [LinearMap.mem_ker, sub_eq_zero] using hv_ker
    have hPv : InnerProductSpace.rankOne ℂ u u v = 0 := by
      have hPS :
          (InnerProductSpace.rankOne ℂ u u).comp (T - InnerProductSpace.rankOne ℂ u u) = 0 := by
        rw [comp_sub, rankOne_comp_of_isSelfAdjoint hT hTu,
          show (InnerProductSpace.rankOne ℂ u u).comp (InnerProductSpace.rankOne ℂ u u) =
              InnerProductSpace.rankOne ℂ u u from
            (InnerProductSpace.isIdempotentElem_rankOne_self hu).eq,
          sub_self]
      calc
        InnerProductSpace.rankOne ℂ u u v =
            ((InnerProductSpace.rankOne ℂ u u).comp (T - InnerProductSpace.rankOne ℂ u u)) v := by
          rw [comp_apply, hSv]
        _ = 0 := by rw [hPS, zero_apply]
    have hTv : T v = v := by simpa [sub_apply, hPv] using hSv
    have hv_span : v ∈ Submodule.span ℂ ({u} : Set H) := by
      rw [← heig, Module.End.mem_eigenspace_iff, one_smul]; exact hTv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    have hPu : InnerProductSpace.rankOne ℂ u u u = u := by
      simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu]
    exact hv0 (by simpa [map_smul, hPu] using hPv)

/-- **Spectral deflation at a simple isolated unit eigenvalue**: if `T` is self-adjoint, `T u = u`,
`‖u‖ = 1`, `1 ∉ essentialSpectrum ℂ T`, and `eigenspace T 1 = span {u}`, then
`spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) \ {0} = spectrum ℂ T \ {0, 1}`. -/
theorem spectrum_sub_rankOneProj_eq_of_eigenspace_eq {T : H →L[ℂ] H} {u : H}
    (hT : IsSelfAdjoint T) (hTu : T u = u) (hu : ‖u‖ = 1)
    (h1 : (1 : ℂ) ∉ essentialSpectrum ℂ T)
    (heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u}) :
    spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) \ {0} = spectrum ℂ T \ {0, 1} := by
  have h1_not : (1 : ℂ) ∉ spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) :=
    (one_notMem_spectrum_sub_rankOneProj_iff hT hTu hu heig).mpr h1
  have hdiff := spectrum_sub_rankOneProj_diff_zero_one hT hTu hu
  ext μ
  by_cases hμ1 : μ = 1
  · subst hμ1; simp [h1_not]
  · simpa [hμ1] using congrArg (fun s : Set ℂ ↦ μ ∈ s) hdiff

private lemma exists_mem_spectrum_norm_eq_sub_rankOneProj {T : H →L[ℂ] H} {u : H}
    (hT : IsSelfAdjoint T) (hu : ‖u‖ = 1) :
    ∃ μ ∈ spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u),
      ‖μ‖ = ‖T - InnerProductSpace.rankOne ℂ u u‖ := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hnt : Nontrivial (H →L[ℂ] H) := ⟨⟨1, 0, fun h10 ↦ by
    have := DFunLike.congr_fun h10 u; simp [hu0] at this⟩⟩
  obtain ⟨μ, hμ_spec, hμ_rad⟩ :=
    spectrum.exists_eNorm_eq_spectralRadius (T - InnerProductSpace.rankOne ℂ u u)
  exact ⟨μ, hμ_spec, by rw [norm_sub_rankOneProj_eq_toReal_spectralRadius hT u, ← hμ_rad]; simp⟩

/-- **Spectral-gap characterization via rank-one deflation**: for a self-adjoint contraction
`T : H →L[ℂ] H` (`‖T‖ ≤ 1`) with unit eigenvector `u` (`T u = u`, `‖u‖ = 1`), the deflated operator
is a strict contraction (`‖T - InnerProductSpace.rankOne ℂ u u‖ < 1`) if and only if `T` is
quasi-compact, `1` is the only unimodular point in `spectrum ℂ T`, and the `1`-eigenspace is
spanned by `u`. -/
theorem norm_sub_rankOneProj_lt_one_iff {T : H →L[ℂ] H} {u : H} (hT : IsSelfAdjoint T)
    (hnorm : ‖T‖ ≤ 1) (hTu : T u = u) (hu : ‖u‖ = 1) :
    ‖T - InnerProductSpace.rankOne ℂ u u‖ < 1 ↔
      T.IsQuasiCompactOperator ∧
        (∀ μ ∈ spectrum ℂ T, ‖μ‖ = 1 → μ = 1) ∧
        Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u} := by
  constructor
  · intro hlt
    have hqc : T.IsQuasiCompactOperator := by
      rw [isQuasiCompactOperator_iff, ← essentialSpectralRadiusReal_sub_of_isCompactOperator T
        (InnerProductSpace.isCompactOperator_rankOne u u)]
      exact (essentialSpectralRadiusReal_le_opNorm
        (T - InnerProductSpace.rankOne ℂ u u)).trans_lt hlt
    have hper : ∀ μ ∈ spectrum ℂ T, ‖μ‖ = 1 → μ = 1 := by
      intro μ hμ hμ1
      by_contra hne1
      have hne0 : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ1
      have hmemS : μ ∈ spectrum ℂ (T - InnerProductSpace.rankOne ℂ u u) := by
        have hmem : μ ∈ spectrum ℂ T \ {0, 1} := by simp [hμ, hne0, hne1]
        exact (spectrum_sub_rankOneProj_diff_zero_one hT hTu hu ▸ hmem).1
      linarith [spectrum.norm_le_norm_of_mem hmemS]
    have heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u} := by
      refine le_antisymm ?_ ?_
      · intro v hv
        rw [Module.End.mem_eigenspace_iff, one_smul] at hv
        change T v = v at hv
        set w : H := v - InnerProductSpace.rankOne ℂ u u v
        have hPw : InnerProductSpace.rankOne ℂ u u w = 0 := by
          have hpp : InnerProductSpace.rankOne ℂ u u (InnerProductSpace.rankOne ℂ u u v) =
              InnerProductSpace.rankOne ℂ u u v :=
            DFunLike.congr_fun (InnerProductSpace.isIdempotentElem_rankOne_self hu).eq v
          simp only [w, map_sub, hpp, sub_self]
        have hSw : (T - InnerProductSpace.rankOne ℂ u u) w = w := by
          have htp :
              T (InnerProductSpace.rankOne ℂ u u v) = InnerProductSpace.rankOne ℂ u u v := by
            have hc : T.comp (InnerProductSpace.rankOne ℂ u u) =
                InnerProductSpace.rankOne ℂ u u := by
              rw [InnerProductSpace.comp_rankOne, hTu]
            exact DFunLike.congr_fun hc v
          rw [sub_apply, hPw, sub_zero, map_sub, hv, htp]
        have hw0 : w = 0 := by
          by_contra hwne
          have hle := (T - InnerProductSpace.rankOne ℂ u u).le_opNorm w
          rw [hSw] at hle
          nlinarith [norm_pos_iff.mpr hwne]
        rw [sub_eq_zero.mp hw0, InnerProductSpace.rankOne_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, one_smul]
        exact hTu
    exact ⟨hqc, hper, heig⟩
  · rintro ⟨hqc, hper, heig⟩
    obtain ⟨μ, hμ_spec, hμ_norm⟩ := exists_mem_spectrum_norm_eq_sub_rankOneProj hT hu
    rw [← hμ_norm]
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hspec := spectrum_sub_rankOneProj_eq_of_eigenspace_eq hT hTu hu
        hqc.one_notMem_essentialSpectrum heig
      have hmem : μ ∈ spectrum ℂ T \ {0, 1} := hspec ▸ ⟨hμ_spec, hμ0⟩
      have hle1 : ‖μ‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hmem.1).trans hnorm
      exact lt_of_le_of_ne hle1 fun h1 ↦ hmem.2 (Or.inr (hper μ hmem.1 h1))

private lemma exists_mem_peripheralSpectrum_diff_one_of_le_norm {T : H →L[ℂ] H} {u : H} {κ : ℝ}
    (hT : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) (hTu : T u = u) (hu : ‖u‖ = 1)
    (hκ : T.essentialSpectralRadiusReal < κ) (hκ1 : κ < 1)
    (heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u})
    (hκle : κ ≤ ‖T - InnerProductSpace.rankOne ℂ u u‖) :
    ∃ μ ∈ T.peripheralSpectrum κ \ {1}, ‖μ‖ = ‖T - InnerProductSpace.rankOne ℂ u u‖ := by
  have hqc : T.IsQuasiCompactOperator := hκ.trans hκ1
  have hspec := spectrum_sub_rankOneProj_eq_of_eigenspace_eq hT hTu hu
    hqc.one_notMem_essentialSpectrum heig
  have hκpos : 0 < κ := (essentialSpectralRadiusReal_nonneg T).trans_lt hκ
  obtain ⟨μ₀, hμ₀_spec, hμ₀_norm⟩ := exists_mem_spectrum_norm_eq_sub_rankOneProj hT hu
  have hμ₀_ne0 : μ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ₀_norm; linarith
  have hμ₀_diff : μ₀ ∈ spectrum ℂ T \ {0, 1} := hspec ▸ ⟨hμ₀_spec, hμ₀_ne0⟩
  exact ⟨μ₀,
    ⟨⟨hμ₀_diff.1, hμ₀_norm ▸ hκle, (spectrum.norm_le_norm_of_mem hμ₀_diff.1).trans hnorm⟩,
      fun h1 ↦ hμ₀_diff.2 (Or.inr h1)⟩,
    hμ₀_norm⟩

/-- **Punctured peripheral-spectrum dichotomy (nonempty case)**: for a self-adjoint contraction
`T : H →L[ℂ] H` (`‖T‖ ≤ 1`) with simple unit eigenvector `u` (`T u = u`, `‖u‖ = 1`,
`eigenspace T 1 = span {u}`) and threshold `κ ∈ (r_ess(T), 1)`, if `T.peripheralSpectrum κ \ {1}`
is nonempty, then `‖T - InnerProductSpace.rankOne ℂ u u‖` is attained by some
`μ ∈ T.peripheralSpectrum κ \ {1}` and equals
`sSup ((fun μ ↦ ‖μ‖) '' (T.peripheralSpectrum κ \ {1}))`. -/
theorem exists_mem_peripheralSpectrum_norm_eq_sub_rankOneProj {T : H →L[ℂ] H} {u : H} {κ : ℝ}
    (hT : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) (hTu : T u = u) (hu : ‖u‖ = 1)
    (hκ : T.essentialSpectralRadiusReal < κ) (hκ1 : κ < 1)
    (heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u})
    (hne : (T.peripheralSpectrum κ \ {1}).Nonempty) :
    (∃ μ ∈ T.peripheralSpectrum κ \ {1}, ‖μ‖ = ‖T - InnerProductSpace.rankOne ℂ u u‖) ∧
      ‖T - InnerProductSpace.rankOne ℂ u u‖ =
        sSup ((fun μ ↦ ‖μ‖) '' (T.peripheralSpectrum κ \ {1})) := by
  have hqc : T.IsQuasiCompactOperator := hκ.trans hκ1
  have hspec := spectrum_sub_rankOneProj_eq_of_eigenspace_eq hT hTu hu
    hqc.one_notMem_essentialSpectrum heig
  have hκpos : 0 < κ := (essentialSpectralRadiusReal_nonneg T).trans_lt hκ
  have hupper : ∀ μ ∈ T.peripheralSpectrum κ \ {1},
      ‖μ‖ ≤ ‖T - InnerProductSpace.rankOne ℂ u u‖ := by
    intro μ hμ
    have hμ0 : μ ≠ 0 := fun h0 ↦ by have hge := hμ.1.2.1; rw [h0, norm_zero] at hge; linarith
    have hmem : μ ∈ spectrum ℂ T \ {0, 1} := ⟨hμ.1.1, by simp [hμ0, hμ.2]⟩
    exact spectrum.norm_le_norm_of_mem (hspec ▸ hmem).1
  obtain ⟨μ₁, hμ₁⟩ := hne
  obtain ⟨μ₀, hμ₀_mem, hμ₀_norm⟩ :=
    exists_mem_peripheralSpectrum_diff_one_of_le_norm hT hnorm hTu hu hκ hκ1 heig
      (hμ₁.1.2.1.trans (hupper μ₁ hμ₁))
  refine ⟨⟨μ₀, hμ₀_mem, hμ₀_norm⟩, le_antisymm ?_ ?_⟩
  · have hbdd : BddAbove ((fun μ : ℂ ↦ ‖μ‖) '' (T.peripheralSpectrum κ \ {1})) :=
      ⟨‖T - InnerProductSpace.rankOne ℂ u u‖, by rintro _ ⟨μ, hμ, rfl⟩; exact hupper μ hμ⟩
    exact le_csSup hbdd ⟨μ₀, hμ₀_mem, hμ₀_norm⟩
  · exact csSup_le ⟨‖μ₁‖, μ₁, hμ₁, rfl⟩ (by rintro _ ⟨μ, hμ, rfl⟩; exact hupper μ hμ)

/-- **Punctured peripheral-spectrum dichotomy (empty case)**: under the same hypotheses, if
`T.peripheralSpectrum κ \ {1} = ∅`, then `‖T - InnerProductSpace.rankOne ℂ u u‖ ≤ κ`. -/
theorem norm_sub_rankOneProj_le_of_peripheralSpectrum_diff_eq_empty {T : H →L[ℂ] H} {u : H} {κ : ℝ}
    (hT : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) (hTu : T u = u) (hu : ‖u‖ = 1)
    (hκ : T.essentialSpectralRadiusReal < κ) (hκ1 : κ < 1)
    (heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u})
    (hempty : T.peripheralSpectrum κ \ {1} = ∅) :
    ‖T - InnerProductSpace.rankOne ℂ u u‖ ≤ κ := by
  by_contra! hgt
  obtain ⟨μ₀, hμ₀_mem, _⟩ :=
    exists_mem_peripheralSpectrum_diff_one_of_le_norm hT hnorm hTu hu hκ hκ1 heig hgt.le
  rw [hempty] at hμ₀_mem
  exact hμ₀_mem

/-- **Universal-threshold spectral gap corollary**: if `T.essentialSpectralRadiusReal ≤ α < 1` and
`T.peripheralSpectrum κ \ {1} = ∅` for every `κ ∈ Set.Ioo α 1`, then
`‖T - InnerProductSpace.rankOne ℂ u u‖ ≤ α`. -/
theorem norm_sub_rankOneProj_le_of_forall_peripheralSpectrum_diff_eq_empty {T : H →L[ℂ] H} {u : H}
    {α : ℝ} (hT : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) (hTu : T u = u) (hu : ‖u‖ = 1)
    (hα : T.essentialSpectralRadiusReal ≤ α) (hα1 : α < 1)
    (heig : Module.End.eigenspace (T : Module.End ℂ H) 1 = Submodule.span ℂ {u})
    (hall : ∀ κ ∈ Set.Ioo α 1, T.peripheralSpectrum κ \ {1} = ∅) :
    ‖T - InnerProductSpace.rankOne ℂ u u‖ ≤ α := by
  by_contra! hgt
  set κ : ℝ := (α + min ‖T - InnerProductSpace.rankOne ℂ u u‖ 1) / 2
  have hmin : α < min ‖T - InnerProductSpace.rankOne ℂ u u‖ 1 := lt_min hgt hα1
  have hα_lt_κ : α < κ := by dsimp [κ]; linarith
  have hκ_lt_min : κ < min ‖T - InnerProductSpace.rankOne ℂ u u‖ 1 := by dsimp [κ]; linarith
  have hκ1 : κ < 1 := hκ_lt_min.trans_le (min_le_right _ _)
  have hκ_lt_norm : κ < ‖T - InnerProductSpace.rankOne ℂ u u‖ :=
    hκ_lt_min.trans_le (min_le_left _ _)
  have hle := norm_sub_rankOneProj_le_of_peripheralSpectrum_diff_eq_empty hT hnorm hTu hu
    (hα.trans_lt hα_lt_κ) hκ1 heig (hall κ ⟨hα_lt_κ, hκ1⟩)
  linarith

end HilbertSelfAdjoint

end ContinuousLinearMap

end
