module

public import PaperLib.Probability.RandomMatrixUniversality.BulkPerturbation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Short-Time Divisible Wigner Interpolation and Rescaled Base Ensemble

Constructs the short-time Ornstein--Uhlenbeck-style Gaussian interpolation
`interpWigner H P u` (`0 ≤ u ≤ √(divisibleTime N)` with `divisibleTime N = N^(-3/4)`)
between a complex Hermitian asymptotic Wigner ensemble `H` and its Gaussian-divisible
partner `divisibleWigner H P = divisibleBase H P + √(divisibleTime N) • GUE(N)`.

## Main declarations

* `divisibleTime`, `interpCoeff`, `interpWigner`, `divisibleBase`, `divisibleWigner`.
* `hasDerivAt_interpCoeff`, `deriv_interpCoeff_mul_self_mul_var`, `abs_deriv_interpCoeff_le`:
  exact variance-preserving derivative identity for off-diagonal coefficients.
* `isAsymptoticWignerMatrix_interpWigner`, `hasSubexpTail_interpWigner`,
  `isAsymptoticWignerMatrix_divisibleWigner`, `hasSubexpTail_divisibleWigner`:
  uniform ensemble closure along the interpolation path.
* `isAsymptoticWignerMatrix_rescaled_divisibleBase`, `hasSubexpTail_rescaled_divisibleBase`:
  exact `(1 - divisibleTime N)⁻¹/²` rescaling of `divisibleBase H P` into an asymptotic Wigner
  ensemble with uniform subexponential entry tails.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Divisible time scale and variance-preserving coefficients -/

section DivisibleTimeAndCoeff

/-- Short time horizon `t_N = N^(-3/4)` used for Gaussian-divisible Wigner approximation. -/
def divisibleTime (N : ℕ) : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 4)

/-- Definitional expansion of `ProbabilityTheory.divisibleTime`. -/
theorem divisibleTime_def (N : ℕ) : divisibleTime N = (N : ℝ) ^ (-(3 : ℝ) / 4) := (rfl)

/-- For every `0 < N`, `divisibleTime N > 0`. -/
theorem divisibleTime_pos {N : ℕ} (hN : 0 < N) : 0 < divisibleTime N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

/-- For every `0 < N`, `divisibleTime N ≤ 1`. -/
theorem divisibleTime_le_one {N : ℕ} (hN : 0 < N) : divisibleTime N ≤ 1 := by
  rw [divisibleTime_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : -(3 : ℝ) / 4 ≤ 0)

/-- The divisible time horizon `divisibleTime N = N^(-3/4)` tends to `0` as `N → ∞`. -/
theorem tendsto_divisibleTime : Tendsto divisibleTime atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(3 : ℝ) / 4)) atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
  exact h1.comp tendsto_natCast_atTop_atTop

/-- Entrywise variance-preserving scaling coefficient `α_{ij}(u)` for the Gaussian interpolation:
`1` on the diagonal and `√(max 0 (1 - u² / (N * E[‖H_{ij}‖²])))` off the diagonal. -/
def interpCoeff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (i j : Fin N) : ℝ :=
  if i = j then 1
  else Real.sqrt (max 0 (1 - u ^ 2 / ((N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P)))

/-- Definitional expansion of `ProbabilityTheory.interpCoeff`. -/
theorem interpCoeff_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (i j : Fin N) :
    interpCoeff H P u i j =
      if i = j then 1
      else Real.sqrt (max 0 (1 - u ^ 2 / ((N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P))) := (rfl)

/-- Diagonal interpolation coefficients are identically `1`. -/
@[simp] theorem interpCoeff_self {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (i : Fin N) :
    interpCoeff H P u i i = 1 := by
  simp [interpCoeff_def]

/-- At `u = 0`, every interpolation coefficient equals `1`. -/
@[simp] theorem interpCoeff_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (i j : Fin N) :
    interpCoeff H P 0 i j = 1 := by
  rw [interpCoeff_def]
  split_ifs <;> simp

/-- Every interpolation coefficient is nonnegative. -/
theorem interpCoeff_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (i j : Fin N) :
    0 ≤ interpCoeff H P u i j := by
  rw [interpCoeff_def]
  split_ifs
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

/-- Every interpolation coefficient is at most `1`. -/
theorem interpCoeff_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ) (i j : Fin N) :
    interpCoeff H P u i j ≤ 1 := by
  rw [interpCoeff_def]
  split_ifs
  · exact le_rfl
  · refine (Real.sqrt_le_sqrt (max_le zero_le_one ?_)).trans_eq Real.sqrt_one
    have hvar_nn : 0 ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hq_nn : 0 ≤ u ^ 2 / ((N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P) := by positivity
    linarith

/-- For a pointwise Hermitian ensemble, `interpCoeff` is symmetric in `(i, j)`. -/
theorem interpCoeff_symm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (P : Measure Ω) (u : ℝ) (i j : Fin N) :
    interpCoeff H P u i j = interpCoeff H P u j i := by
  rw [interpCoeff_def, interpCoeff_def]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hnorm : ∀ ω, ‖H ω i j‖ ^ 2 = ‖H ω j i‖ ^ 2 := fun ω ↦ by
      have hconj : star (H ω j i) = H ω i j := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hH ω) i) j
      rw [← hconj, norm_star]
    simp_rw [hnorm]

/-- For an asymptotic Wigner matrix and `u² ≤ c₁ / 2`, the off-diagonal radicand is at least
`1 / 2`. -/
theorem one_sub_div_var_ge_half {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    {i j : Fin N} (hij : i ≠ j) :
    (1 / 2 : ℝ) ≤ 1 - u ^ 2 / ((N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P) := by
  obtain ⟨hc₁, _, _, _, _, _, _, _, _, hlo, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNS : c₁ ≤ (N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
    have h1 := hlo i j hij
    rw [div_le_iff₀ hN_pos] at h1
    linarith
  have hq : u ^ 2 / ((N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P) ≤ 1 / 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le hc₁ hNS)]
    nlinarith
  linarith

/-- Lower bound `√(1 / 2) ≤ interpCoeff H P u i j` when `u² ≤ c₁ / 2`. -/
theorem sqrt_half_le_interpCoeff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    (i j : Fin N) :
    Real.sqrt (1 / 2) ≤ interpCoeff H P u i j := by
  by_cases hij : i = j
  · subst hij
    rw [interpCoeff_self]
    exact (Real.sqrt_le_sqrt (by norm_num)).trans_eq Real.sqrt_one
  · rw [interpCoeff_def, ite_eq_right hij]
    exact Real.sqrt_le_sqrt
      ((one_sub_div_var_ge_half hN hW hu hij).trans (le_max_right _ _))

/-- Exact off-diagonal variance preservation:
`α_{ij}(u)² * E[‖H_{ij}‖²] + u² / N = E[‖H_{ij}‖²]` when `u² ≤ c₁ / 2`. -/
theorem interpCoeff_sq_mul_var_add {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    {i j : Fin N} (hij : i ≠ j) :
    interpCoeff H P u i j ^ 2 * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) + u ^ 2 / (N : ℝ) =
      ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
  obtain ⟨hc₁, _, _, _, _, _, _, _, _, hlo, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_pos : 0 < ∫ ω, ‖H ω i j‖ ^ 2 ∂P :=
    lt_of_lt_of_le (div_pos hc₁ hN_pos) (hlo i j hij)
  have hrad := one_sub_div_var_ge_half hN hW hu hij
  rw [interpCoeff_def, ite_eq_right hij, max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
  field_simp [hN_pos.ne', hS_pos.ne']
  ring

/-- Derivative of the off-diagonal interpolation coefficient `u ↦ interpCoeff H P u i j`
whenever `u² < (3 / 4) * c₁` (in particular whenever `u² ≤ c₁ / 2`). -/
theorem hasDerivAt_interpCoeff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    {i j : Fin N} (hij : i ≠ j) :
    HasDerivAt (fun s ↦ interpCoeff H P s i j)
      (-u / ((N : ℝ) * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) * interpCoeff H P u i j)) u := by
  obtain ⟨hc₁, _, _, _, _, _, _, _, _, hlo, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set D : ℝ := (N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P
  have hD_ge : c₁ ≤ D := by
    have h1 := hlo i j hij
    rw [div_le_iff₀ hN_pos] at h1
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le hc₁ hD_ge
  let f : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / D
  have hf_u : (1 / 2 : ℝ) ≤ f u := one_sub_div_var_ge_half hN hW hu hij
  have hf_pos : 0 < f u := by linarith
  have hf_cont : Continuous f := by fun_prop
  have hev : ∀ᶠ s in nhds u, interpCoeff H P s i j = Real.sqrt (f s) := by
    have hopen : IsOpen {s : ℝ | 0 < f s} := isOpen_lt continuous_const hf_cont
    filter_upwards [hopen.mem_nhds hf_pos] with s hs
    rw [interpCoeff_def, ite_eq_right hij, max_eq_right hs.le]
  have hfd : HasDerivAt f (-(2 * u / D)) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / D) (2 * u / D) u := by
      simpa using (hasDerivAt_pow 2 u).div_const D
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / D) (0 - 2 * u / D) u :=
      (hasDerivAt_const u (1 : ℝ)).sub h1
    simpa [f] using h2
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (f s))
      (-(2 * u / D) / (2 * Real.sqrt (f u))) u := by
    have h1 := hfd.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hf_pos.ne')
    simp_rw [← Real.sqrt_eq_rpow] at h1
    refine h1.congr_deriv ?_
    have hneg : f u ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (f u))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hf_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hneg]
    ring
  have hα_eq : interpCoeff H P u i j = Real.sqrt (f u) := by
    rw [interpCoeff_def, ite_eq_right hij, max_eq_right hf_pos.le]
  have hα_pos : 0 < interpCoeff H P u i j := by
    rw [hα_eq]; exact Real.sqrt_pos.mpr hf_pos
  refine (hsqrt.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← hα_eq]
  field_simp [hD_pos.ne', hα_pos.ne']

/-- Exact product identity `α'_{ij}(u) * α_{ij}(u) * E[‖H_{ij}‖²] = -u / N` off the diagonal. -/
theorem deriv_interpCoeff_mul_self_mul_var {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    {i j : Fin N} (hij : i ≠ j) :
    deriv (fun s ↦ interpCoeff H P s i j) u * interpCoeff H P u i j *
        (∫ ω, ‖H ω i j‖ ^ 2 ∂P) = -u / (N : ℝ) := by
  obtain ⟨hc₁, _, _, _, _, _, _, _, _, hlo, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_pos : 0 < ∫ ω, ‖H ω i j‖ ^ 2 ∂P :=
    lt_of_lt_of_le (div_pos hc₁ hN_pos) (hlo i j hij)
  have hα_pos : 0 < interpCoeff H P u i j :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (sqrt_half_le_interpCoeff hN hW hu i j)
  rw [(hasDerivAt_interpCoeff hN hW hu hij).deriv]
  field_simp [hN_pos.ne', hS_pos.ne', hα_pos.ne']

/-- Uniform bound on the derivative of the off-diagonal interpolation coefficient:
`|α'_{ij}(u)| ≤ (2 / c₁) * |u|` whenever `u² ≤ c₁ / 2`. -/
theorem abs_deriv_interpCoeff_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2)
    {i j : Fin N} (hij : i ≠ j) :
    |deriv (fun s ↦ interpCoeff H P s i j) u| ≤ (2 / c₁) * |u| := by
  obtain ⟨hc₁, _, _, _, _, _, _, _, _, hlo, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNS : c₁ ≤ (N : ℝ) * ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
    have h1 := hlo i j hij
    rw [div_le_iff₀ hN_pos] at h1
    linarith
  have hα_ge : (1 / 2 : ℝ) ≤ interpCoeff H P u i j := by
    have h1 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact h1.trans (sqrt_half_le_interpCoeff hN hW hu i j)
  have hden_ge : c₁ / 2 ≤
      (N : ℝ) * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) * interpCoeff H P u i j := by
    have h1 := mul_le_mul hNS hα_ge (by norm_num) (le_trans hc₁.le hNS)
    linarith
  rw [(hasDerivAt_interpCoeff hN hW hu hij).deriv, abs_div, abs_neg,
    abs_of_pos (lt_of_lt_of_le (by positivity) hden_ge)]
  calc |u| / ((N : ℝ) * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) * interpCoeff H P u i j)
      ≤ |u| / (c₁ / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg u) (by positivity) hden_ge
    _ = (2 / c₁) * |u| := by ring

/-- In a complex Hermitian ensemble, `∫ (H_{ij}.re)² = (1 / 2) * ∫ ‖H_{ij}‖²` for `i < j`. -/
theorem integral_re_sq_eq_half_norm_sq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    {i j : Fin N} (hij : i < j) :
    ∫ ω, (H ω i j).re ^ 2 ∂P = (∫ ω, ‖H ω i j‖ ^ 2 ∂P) / 2 := by
  obtain ⟨_, _, _, _, hmeas, _, hmem, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hnorm_sq : Integrable (fun ω ↦ ‖H ω i j‖ ^ 2) P := (hmem i j).norm.integrable_sq
  have hre_sq : Integrable (fun ω ↦ (H ω i j).re ^ 2) P :=
    hnorm_sq.mono' ((Complex.measurable_re.comp (hmeas i j)).pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have him_sq : Integrable (fun ω ↦ (H ω i j).im ^ 2) P :=
    hnorm_sq.mono' ((Complex.measurable_im.comp (hmeas i j)).pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
  have hnorm : (fun ω ↦ ‖H ω i j‖ ^ 2) = fun ω ↦ (H ω i j).re ^ 2 + (H ω i j).im ^ 2 := by
    ext ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm, integral_add hre_sq him_sq, ← ((isComplexHermitianEnsemble_def H P).mp hC i j hij).2]
  ring

/-- In a complex Hermitian ensemble, `∫ (H_{ij}.im)² = (1 / 2) * ∫ ‖H_{ij}‖²` for `i < j`. -/
theorem integral_im_sq_eq_half_norm_sq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    {i j : Fin N} (hij : i < j) :
    ∫ ω, (H ω i j).im ^ 2 ∂P = (∫ ω, ‖H ω i j‖ ^ 2 ∂P) / 2 := by
  rw [← ((isComplexHermitianEnsemble_def H P).mp hC i j hij).2]
  exact integral_re_sq_eq_half_norm_sq hW hC hij

end DivisibleTimeAndCoeff

/-! ### Section 2: Interpolating Wigner matrix, divisible base, and divisible ensemble -/

section DivisibleDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Variance-preserving Gaussian interpolation `H_u = (α_{ij}(u) H_{ij}) + u • GUE(N)` on the
product space `Ω × (Fin N × Fin N → ℝ)`. -/
def interpWigner (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ)
    (ωg : Ω × (Fin N × Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j ↦ (interpCoeff H P u i j : ℂ) * H ωg.1 i j) +
    (u : ℂ) • gaussianEnsemble 2 N ωg.2

/-- Definitional expansion of `ProbabilityTheory.interpWigner`. -/
theorem interpWigner_def (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ)
    (ωg : Ω × (Fin N × Fin N → ℝ)) :
    interpWigner H P u ωg =
      Matrix.of (fun i j ↦ (interpCoeff H P u i j : ℂ) * H ωg.1 i j) +
        (u : ℂ) • gaussianEnsemble 2 N ωg.2 := (rfl)

/-- Entrywise expansion of `interpWigner`. -/
@[simp] theorem interpWigner_apply (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (u : ℝ)
    (ωg : Ω × (Fin N × Fin N → ℝ)) (i j : Fin N) :
    interpWigner H P u ωg i j =
      (interpCoeff H P u i j : ℂ) * H ωg.1 i j + (u : ℂ) * gaussianEnsemble 2 N ωg.2 i j := by
  simp [interpWigner_def]

/-- At `u = 0`, `interpWigner H P 0 (ω, g) = H ω`. -/
@[simp] theorem interpWigner_zero (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (ωg : Ω × (Fin N × Fin N → ℝ)) :
    interpWigner H P 0 ωg = H ωg.1 := by
  ext i j
  simp [interpWigner_apply]

/-- Base matrix `A_N` obtained from `H` by scaling entries by `interpCoeff H P √(divisibleTime N)`.
-/
def divisibleBase (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (ω : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j ↦ (interpCoeff H P (Real.sqrt (divisibleTime N)) i j : ℂ) * H ω i j)

/-- Definitional expansion of `ProbabilityTheory.divisibleBase`. -/
theorem divisibleBase_def (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (ω : Ω) :
    divisibleBase H P ω =
      Matrix.of (fun i j ↦
        (interpCoeff H P (Real.sqrt (divisibleTime N)) i j : ℂ) * H ω i j) := (rfl)

/-- Entrywise expansion of `divisibleBase`. -/
@[simp] theorem divisibleBase_apply (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (ω : Ω) (i j : Fin N) :
    divisibleBase H P ω i j =
      (interpCoeff H P (Real.sqrt (divisibleTime N)) i j : ℂ) * H ω i j := (rfl)

/-- Gaussian-divisible Wigner ensemble `divisibleBase H P + √(divisibleTime N) • GUE(N)`. -/
def divisibleWigner (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (ωg : Ω × (Fin N × Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℂ :=
  interpWigner H P (Real.sqrt (divisibleTime N)) ωg

/-- Definitional expansion of `ProbabilityTheory.divisibleWigner`. -/
theorem divisibleWigner_def (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (ωg : Ω × (Fin N × Fin N → ℝ)) :
    divisibleWigner H P ωg = interpWigner H P (Real.sqrt (divisibleTime N)) ωg := (rfl)

/-- Additive decomposition `divisibleWigner H P (ω, g) = divisibleBase H P ω + √t_N • GUE(g)`. -/
theorem divisibleWigner_eq_add (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (ωg : Ω × (Fin N × Fin N → ℝ)) :
    divisibleWigner H P ωg =
      divisibleBase H P ωg.1 +
        ((Real.sqrt (divisibleTime N) : ℝ) : ℂ) • gaussianEnsemble 2 N ωg.2 := (rfl)

/-- `interpWigner H P u` is pointwise Hermitian whenever `H` is pointwise Hermitian. -/
theorem isHermitian_interpWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (P : Measure Ω) (u : ℝ)
    (ωg : Ω × (Fin N × Fin N → ℝ)) :
    (interpWigner H P u ωg).IsHermitian := by
  rw [interpWigner_def]
  refine Matrix.IsHermitian.add ?_
    ((isHermitian_gaussianEnsemble 2 N ωg.2).smul (Complex.conj_ofReal u))
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have hconj : (starRingEnd ℂ) (H ωg.1 j i) = H ωg.1 i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hH ωg.1) i) j
  rw [hconj, interpCoeff_symm hH P u j i, mul_comm]

/-- `divisibleBase H P` is pointwise Hermitian whenever `H` is pointwise Hermitian. -/
theorem isHermitian_divisibleBase {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (P : Measure Ω) (ω : Ω) :
    (divisibleBase H P ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, divisibleBase_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have hconj : (starRingEnd ℂ) (H ω j i) = H ω i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hH ω) i) j
  rw [hconj, interpCoeff_symm hH P (Real.sqrt (divisibleTime N)) j i, mul_comm]

/-- `divisibleWigner H P` is pointwise Hermitian whenever `H` is pointwise Hermitian. -/
theorem isHermitian_divisibleWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (P : Measure Ω) (ωg : Ω × (Fin N × Fin N → ℝ)) :
    (divisibleWigner H P ωg).IsHermitian :=
  isHermitian_interpWigner hH P (Real.sqrt (divisibleTime N)) ωg

/-- Entrywise measurability of `divisibleBase H P`. -/
theorem measurable_divisibleBase_apply {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (P : Measure Ω) (i j : Fin N) :
    Measurable fun ω ↦ divisibleBase H P ω i j :=
  measurable_const.mul (hH_meas i j)

/-- Entrywise measurability of `interpWigner H P u`. -/
theorem measurable_interpWigner_apply {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hN : 0 < N)
    (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (P : Measure Ω) (u : ℝ) (i j : Fin N) :
    Measurable fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ interpWigner H P u ωg i j := by
  obtain ⟨_, _, _, hG_meas, _, _, _, _, _, _⟩ :=
    (isGeneralizedWignerMatrix_def (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) 1 1).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN)
  have h1 : Measurable fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      (interpCoeff H P u i j : ℂ) * H ωg.1 i j :=
    measurable_const.mul ((hH_meas i j).comp measurable_fst)
  have h2 : Measurable fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      (u : ℂ) * gaussianEnsemble 2 N ωg.2 i j :=
    measurable_const.mul ((hG_meas i j).comp measurable_snd)
  have hadd : Measurable fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      (interpCoeff H P u i j : ℂ) * H ωg.1 i j + (u : ℂ) * gaussianEnsemble 2 N ωg.2 i j :=
    h1.add h2
  simpa only [interpWigner_apply] using hadd

/-- Entrywise measurability of `divisibleWigner H P`. -/
theorem measurable_divisibleWigner_apply {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hN : 0 < N)
    (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (P : Measure Ω) (i j : Fin N) :
    Measurable fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ divisibleWigner H P ωg i j :=
  measurable_interpWigner_apply hN hH_meas P (Real.sqrt (divisibleTime N)) i j

end DivisibleDefinitions

/-! ### Section 3: Uniform Wigner and subexponential closure along the interpolation -/

section EnsembleClosure

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

private lemma integral_norm_sq_add_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω₁ → ℂ} {Y : Ω₂ → ℂ} (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 ν)
    (hX0 : ∫ ω₁, X ω₁ ∂μ = 0) :
    ∫ ω : Ω₁ × Ω₂, ‖X ω.1 + Y ω.2‖ ^ 2 ∂(μ.prod ν) =
      (∫ ω₁, ‖X ω₁‖ ^ 2 ∂μ) + (∫ ω₂, ‖Y ω₂‖ ^ 2 ∂ν) := by
  have hX1 : Integrable X μ := hX2.integrable one_le_two
  have hY1 : Integrable Y ν := hY2.integrable one_le_two
  have hYstar : Integrable (fun ω₂ ↦ star (Y ω₂)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hY1
  have hXsq : Integrable (fun ω₁ ↦ ‖X ω₁‖ ^ 2) μ := hX2.norm.integrable_sq
  have hYsq : Integrable (fun ω₂ ↦ ‖Y ω₂‖ ^ 2) ν := hY2.norm.integrable_sq
  have hX_prod : Integrable (fun ω : Ω₁ × Ω₂ ↦ ‖X ω.1‖ ^ 2) (μ.prod ν) := hXsq.comp_fst ν
  have hY_prod : Integrable (fun ω : Ω₁ × Ω₂ ↦ ‖Y ω.2‖ ^ 2) (μ.prod ν) := hYsq.comp_snd μ
  have hXY_prod : Integrable (fun ω : Ω₁ × Ω₂ ↦ ‖X ω.1‖ ^ 2 + ‖Y ω.2‖ ^ 2) (μ.prod ν) :=
    hX_prod.add hY_prod
  have hcross_prod : Integrable (fun ω : Ω₁ × Ω₂ ↦ (X ω.1 * star (Y ω.2)).re) (μ.prod ν) := by
    have hmul : Integrable (fun ω : Ω₁ × Ω₂ ↦ X ω.1 * star (Y ω.2)) (μ.prod ν) :=
      hX1.mul_prod hYstar
    exact Complex.reCLM.integrable_comp hmul
  have hexpand : ∀ ω : Ω₁ × Ω₂,
      ‖X ω.1 + Y ω.2‖ ^ 2 =
        ‖X ω.1‖ ^ 2 + ‖Y ω.2‖ ^ 2 + 2 * (X ω.1 * star (Y ω.2)).re := fun ω ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add]
    simp [mul_comm]
  simp_rw [hexpand]
  rw [integral_add hXY_prod (hcross_prod.const_mul 2),
    integral_add hX_prod hY_prod, integral_const_mul]
  have hfst : ∫ ω : Ω₁ × Ω₂, ‖X ω.1‖ ^ 2 ∂(μ.prod ν) = ∫ ω₁, ‖X ω₁‖ ^ 2 ∂μ := by
    rw [integral_prod _ hX_prod]
    simp [integral_const]
  have hsnd : ∫ ω : Ω₁ × Ω₂, ‖Y ω.2‖ ^ 2 ∂(μ.prod ν) = ∫ ω₂, ‖Y ω₂‖ ^ 2 ∂ν := by
    rw [integral_prod _ hY_prod]
    simp [integral_const]
  have hcross : ∫ ω : Ω₁ × Ω₂, (X ω.1 * star (Y ω.2)).re ∂(μ.prod ν) = 0 := by
    have hmul : Integrable (fun ω : Ω₁ × Ω₂ ↦ X ω.1 * star (Y ω.2)) (μ.prod ν) :=
      hX1.mul_prod hYstar
    have hre_comm : ∫ ω : Ω₁ × Ω₂, (X ω.1 * star (Y ω.2)).re ∂(μ.prod ν) =
        (∫ ω : Ω₁ × Ω₂, X ω.1 * star (Y ω.2) ∂(μ.prod ν)).re :=
      Complex.reCLM.integral_comp_comm hmul
    rw [hre_comm, integral_prod _ hmul]
    simp_rw [integral_const_mul, integral_mul_const, hX0, zero_mul, Complex.zero_re]
  rw [hfst, hsnd, hcross, mul_zero, add_zero]

/-- Exact entrywise variance of `interpWigner H P u`. -/
theorem integral_norm_sq_interpWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ} (hN : 0 < N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (u : ℝ) (i j : Fin N) :
    ∫ ωg, ‖interpWigner H P u ωg i j‖ ^ 2 ∂(P.prod (gaussianMatrixMeasure N)) =
      interpCoeff H P u i j ^ 2 * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) + u ^ 2 / (N : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hmemH, hmeanH, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  obtain ⟨_, _, _, _, _, hmemG, _, hrowG, hloG, hhiG⟩ :=
    (isGeneralizedWignerMatrix_def (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) 1 1).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN)
  have hvarG : ∫ g, ‖gaussianEnsemble 2 N g i j‖ ^ 2 ∂gaussianMatrixMeasure N = 1 / (N : ℝ) := by
    by_cases hij : i = j
    · subst hij
      have hrow := hrowG i
      have hother : ∀ k : Fin N, k ≠ i →
          ∫ g, ‖gaussianEnsemble 2 N g i k‖ ^ 2 ∂gaussianMatrixMeasure N = 1 / (N : ℝ) := by
        intro k hki
        exact le_antisymm (hhiG i k) (hloG i k (Ne.symm hki))
      have hsum_eq : ∑ k : Fin N,
          ∫ g, ‖gaussianEnsemble 2 N g i k‖ ^ 2 ∂gaussianMatrixMeasure N =
          (∫ g, ‖gaussianEnsemble 2 N g i i‖ ^ 2 ∂gaussianMatrixMeasure N) +
            ((N : ℝ) - 1) * (1 / (N : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [Finset.sum_congr rfl fun k hk ↦ hother k (Finset.ne_of_mem_erase hk),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [hsum_eq] at hrow
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have h1 : ((N : ℝ) - 1) * (1 / (N : ℝ)) = 1 - 1 / (N : ℝ) := by field_simp [hN_ne]
      linarith
    · exact le_antisymm (hhiG i j) (hloG i j hij)
  have h1 : MemLp (fun ω ↦ (interpCoeff H P u i j : ℂ) * H ω i j) 2 P :=
    (hmemH i j).const_mul _
  have h2 : MemLp (fun g ↦ (u : ℂ) * gaussianEnsemble 2 N g i j) 2 (gaussianMatrixMeasure N) :=
    (hmemG i j).const_mul _
  have h0 : ∫ ω, (interpCoeff H P u i j : ℂ) * H ω i j ∂P = 0 := by
    rw [integral_const_mul, hmeanH i j, mul_zero]
  simp_rw [interpWigner_apply]
  rw [integral_norm_sq_add_prod h1 h2 h0]
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
    hvarG]
  ring

/-- **Uniform asymptotic Wigner closure along the interpolation:** for all `u` with
`u² ≤ min (c₁ / 2) 1`, `interpWigner H P u` is an asymptotic Wigner matrix with uniform
parameters `(c₁, c₂ + 1, c₃ + 1)`. -/
theorem isAsymptoticWignerMatrix_interpWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ} (hN : 0 < N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) {u : ℝ} (hu : u ^ 2 ≤ min (c₁ / 2) 1) :
    IsAsymptoticWignerMatrix (interpWigner H P u) (P.prod (gaussianMatrixMeasure N))
      c₁ (c₂ + 1) (c₃ + 1) := by
  obtain ⟨hc₁, hc₁₂, hc₃, hH, hmeasH, hindH, hmemH, hmeanH, hrowH, hloH, hhiH⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  obtain ⟨_, _, _, hmeasG, hindG, hmemG, hmeanG, _, _, _⟩ :=
    (isGeneralizedWignerMatrix_def (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) 1 1).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN)
  have hu_c : u ^ 2 ≤ c₁ / 2 := hu.trans (min_le_left _ _)
  have hu_1 : u ^ 2 ≤ 1 := hu.trans (min_le_right _ _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨hc₁, by linarith, by linarith, isHermitian_interpWigner hH P u,
    measurable_interpWigner_apply hN hmeasH P u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpair := iIndepFun_prod_pair hindH hindG
      (fun p ↦ hmeasH p.val.1 p.val.2) (fun p ↦ hmeasG p.val.1 p.val.2)
    let φ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℂ × ℂ → ℂ := fun p xy ↦
      (interpCoeff H P u p.val.1 p.val.2 : ℂ) * xy.1 + (u : ℂ) * xy.2
    have hcomp := hpair.comp φ fun p ↦
      (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
    refine hcomp.congr fun p ↦ .of_forall fun ωg ↦ ?_
    simp [φ, interpWigner_apply]
  · intro i j
    have h1 : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (interpCoeff H P u i j : ℂ) * H ωg.1 i j) 2 (P.prod (gaussianMatrixMeasure N)) :=
      ((hmemH i j).const_mul _).comp_fst (gaussianMatrixMeasure N)
    have h2 : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (u : ℂ) * gaussianEnsemble 2 N ωg.2 i j) 2 (P.prod (gaussianMatrixMeasure N)) :=
      ((hmemG i j).const_mul _).comp_snd P
    have hadd : MemLp (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (interpCoeff H P u i j : ℂ) * H ωg.1 i j + (u : ℂ) * gaussianEnsemble 2 N ωg.2 i j) 2
        (P.prod (gaussianMatrixMeasure N)) := h1.add h2
    simpa only [interpWigner_apply] using hadd
  · intro i j
    have h1 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (interpCoeff H P u i j : ℂ) * H ωg.1 i j) (P.prod (gaussianMatrixMeasure N)) :=
      (((hmemH i j).integrable one_le_two).const_mul _).comp_fst (gaussianMatrixMeasure N)
    have h2 : Integrable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (u : ℂ) * gaussianEnsemble 2 N ωg.2 i j) (P.prod (gaussianMatrixMeasure N)) :=
      (((hmemG i j).integrable one_le_two).const_mul _).comp_snd P
    simp_rw [interpWigner_apply]
    rw [integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
    simp [integral_const, integral_const_mul, hmeanH i j, hmeanG i j]
  · intro i
    have hterm : ∀ j : Fin N,
        ∫ ωg, ‖interpWigner H P u ωg i j‖ ^ 2 ∂(P.prod (gaussianMatrixMeasure N)) =
          (∫ ω, ‖H ω i j‖ ^ 2 ∂P) + if j = i then u ^ 2 / (N : ℝ) else 0 := fun j ↦ by
      rw [integral_norm_sq_interpWigner hN hW u i j]
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji, add_zero]
        exact interpCoeff_sq_mul_var_add hN hW hu_c (Ne.symm hji)
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub : (∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) + u ^ 2 / (N : ℝ) - 1 =
        ((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1) + u ^ 2 / (N : ℝ) := by ring
    rw [hsub]
    calc |((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1) + u ^ 2 / (N : ℝ)|
        ≤ |(∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1| + |u ^ 2 / (N : ℝ)| := abs_add_le _ _
      _ ≤ c₃ / (N : ℝ) + u ^ 2 / (N : ℝ) := by
          have hnn : 0 ≤ u ^ 2 / (N : ℝ) := by positivity
          rw [abs_of_nonneg hnn]
          gcongr; exact hrowH i
      _ ≤ c₃ / (N : ℝ) + 1 / (N : ℝ) := by gcongr
      _ = (c₃ + 1) / (N : ℝ) := by ring
  · intro i j hij
    rw [integral_norm_sq_interpWigner hN hW u i j, interpCoeff_sq_mul_var_add hN hW hu_c hij]
    exact hloH i j hij
  · intro i j
    rw [integral_norm_sq_interpWigner hN hW u i j]
    by_cases hij : i = j
    · subst hij
      rw [interpCoeff_self, one_pow, one_mul]
      calc (∫ ω, ‖H ω i i‖ ^ 2 ∂P) + u ^ 2 / (N : ℝ)
          ≤ c₂ / (N : ℝ) + 1 / (N : ℝ) := add_le_add (hhiH i i) (by gcongr)
        _ = (c₂ + 1) / (N : ℝ) := by ring
    · rw [interpCoeff_sq_mul_var_add hN hW hu_c hij]
      exact (hhiH i j).trans (div_le_div_of_nonneg_right (by linarith) hN_pos.le)

/-- **Uniform subexponential tail closure along the interpolation:** for `|u| ≤ 1`, rescaled
entries of `interpWigner H P u` satisfy `HasSubexpTail` with uniform parameters depending only on
`(ϑ, B)`. -/
theorem hasSubexpTail_interpWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϑ B : ℝ} (hN : 0 < N)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    {u : ℝ} (hu : |u| ≤ 1) (i j : Fin N) :
    HasSubexpTail
      (fun ωg ↦ ((Real.sqrt N : ℝ) : ℂ) * interpWigner H P u ωg i j)
      (P.prod (gaussianMatrixMeasure N))
      (min ϑ 1 / 2)
      (max (B + 4 * Real.exp (1 / 2)) (Real.exp (4 ^ (min ϑ 1 / 2)))) := by
  have h1 : HasSubexpTail
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ ((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j)
      (P.prod (gaussianMatrixMeasure N)) ϑ B :=
    (hT i j).comp_fst
  have h2 : HasSubexpTail
      (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        ((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j)
      (P.prod (gaussianMatrixMeasure N)) 1 (4 * Real.exp (1 / 2)) :=
    (hasSubexpTail_gaussianEnsemble_two N hN i j).comp_snd
  have hα : ‖(interpCoeff H P u i j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (interpCoeff_nonneg H P u i j)]
    exact interpCoeff_le_one H P u i j
  have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hu
  have hsum := h1.add_smul_unit h2 hα hu_norm
  have hfun : (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
      ((Real.sqrt N : ℝ) : ℂ) * interpWigner H P u ωg i j) =
      fun ωg ↦ (interpCoeff H P u i j : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * H ωg.1 i j) +
        (u : ℂ) * (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 2 N ωg.2 i j) := by
    ext ωg; simp [interpWigner_apply]; ring
  rw [hfun]
  exact hsum

/-- `divisibleWigner H P` is an asymptotic Wigner matrix with uniform parameters
`(c₁, c₂ + 1, c₃ + 1)` whenever `divisibleTime N ≤ min (c₁ / 2) 1`. -/
theorem isAsymptoticWignerMatrix_divisibleWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ} (hN : 0 < N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (ht : divisibleTime N ≤ min (c₁ / 2) 1) :
    IsAsymptoticWignerMatrix (divisibleWigner H P) (P.prod (gaussianMatrixMeasure N))
      c₁ (c₂ + 1) (c₃ + 1) := by
  have hsq : Real.sqrt (divisibleTime N) ^ 2 ≤ min (c₁ / 2) 1 := by
    rwa [Real.sq_sqrt (divisibleTime_pos hN).le]
  exact isAsymptoticWignerMatrix_interpWigner hN hW hsq

/-- Rescaled entries of `divisibleWigner H P` satisfy uniform `HasSubexpTail`. -/
theorem hasSubexpTail_divisibleWigner {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϑ B : ℝ} (hN : 0 < N)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    (i j : Fin N) :
    HasSubexpTail
      (fun ωg ↦ ((Real.sqrt N : ℝ) : ℂ) * divisibleWigner H P ωg i j)
      (P.prod (gaussianMatrixMeasure N))
      (min ϑ 1 / 2)
      (max (B + 4 * Real.exp (1 / 2)) (Real.exp (4 ^ (min ϑ 1 / 2)))) := by
  have hu : |Real.sqrt (divisibleTime N)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (divisibleTime_le_one hN)).trans_eq Real.sqrt_one
  exact hasSubexpTail_interpWigner hN hT hu i j

/-- **Rescaled base ensemble closure:** scaling `divisibleBase H P` by
`(√(1 - divisibleTime N))⁻¹` yields an asymptotic Wigner matrix with uniform parameters
`(c₁ / 2, 2 * c₂, 2 * (c₃ + 1))` whenever `divisibleTime N ≤ min (c₁ / 2) (1 / 2)`. -/
theorem isAsymptoticWignerMatrix_rescaled_divisibleBase {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} {c₁ c₂ c₃ : ℝ} (hN : 0 < N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (ht : divisibleTime N ≤ min (c₁ / 2) (1 / 2)) :
    IsAsymptoticWignerMatrix
      (fun ω ↦ (((Real.sqrt (1 - divisibleTime N))⁻¹ : ℝ) : ℂ) • divisibleBase H P ω)
      P (c₁ / 2) (2 * c₂) (2 * (c₃ + 1)) := by
  obtain ⟨hc₁, hc₁₂, hc₃, hH, hmeasH, hindH, hmemH, hmeanH, hrowH, hloH, hhiH⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN
  have ht_c : divisibleTime N ≤ c₁ / 2 := ht.trans (min_le_left _ _)
  have ht_half : divisibleTime N ≤ 1 / 2 := ht.trans (min_le_right _ _)
  have h1t_ge : (1 / 2 : ℝ) ≤ 1 - divisibleTime N := by linarith
  have h1t_pos : 0 < 1 - divisibleTime N := by linarith
  have h1t_le1 : 1 - divisibleTime N ≤ 1 := by linarith
  set s : ℝ := (Real.sqrt (1 - divisibleTime N))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr h1t_pos)
  have hs_sq : s ^ 2 = (1 - divisibleTime N)⁻¹ := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt h1t_pos.le]
  have hs_sq_ge1 : 1 ≤ s ^ 2 := by
    rw [hs_sq]; exact one_le_inv₀ h1t_pos |>.mpr h1t_le1
  have hs_sq_le2 : s ^ 2 ≤ 2 := by
    rw [hs_sq, inv_le_comm₀ h1t_pos two_pos]; linarith
  have hu_sq : Real.sqrt (divisibleTime N) ^ 2 = divisibleTime N := Real.sq_sqrt ht_pos.le
  have hu_c : Real.sqrt (divisibleTime N) ^ 2 ≤ c₁ / 2 := hu_sq.le.trans ht_c
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hvar : ∀ i j : Fin N,
      ∫ ω, ‖((s : ℂ) • divisibleBase H P ω) i j‖ ^ 2 ∂P =
        s ^ 2 * (interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2 *
          ∫ ω, ‖H ω i j‖ ^ 2 ∂P) := fun i j ↦ by
    have hpt : ∀ ω, ‖((s : ℂ) • divisibleBase H P ω) i j‖ ^ 2 =
        (s ^ 2 * interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2) * ‖H ω i j‖ ^ 2 :=
      fun ω ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, divisibleBase_apply, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
    simp_rw [hpt, integral_const_mul, mul_assoc]
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨by positivity, by linarith, by linarith,
    fun ω ↦ (isHermitian_divisibleBase hH P ω).smul (Complex.conj_ofReal s),
    fun i j ↦ measurable_const.mul (measurable_divisibleBase_apply hmeasH P i j),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let φ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℂ → ℂ := fun p z ↦
      (s : ℂ) * ((interpCoeff H P (Real.sqrt (divisibleTime N)) p.val.1 p.val.2 : ℂ) * z)
    have hcomp := hindH.comp φ fun _ ↦ measurable_const.mul (measurable_const.mul measurable_id)
    refine hcomp.congr fun p ↦ .of_forall fun ω ↦ ?_
    simp [φ, divisibleBase_apply]
  · intro i j
    have hpt : (fun ω ↦ ((s : ℂ) • divisibleBase H P ω) i j) =
        fun ω ↦ ((s : ℂ) * (interpCoeff H P (Real.sqrt (divisibleTime N)) i j : ℂ)) * H ω i j := by
      ext ω; simp [divisibleBase_apply, mul_assoc]
    rw [hpt]
    exact (hmemH i j).const_mul _
  · intro i j
    have hpt : (fun ω ↦ ((s : ℂ) • divisibleBase H P ω) i j) =
        fun ω ↦ ((s : ℂ) * (interpCoeff H P (Real.sqrt (divisibleTime N)) i j : ℂ)) * H ω i j := by
      ext ω; simp [divisibleBase_apply, mul_assoc]
    rw [hpt, integral_const_mul, hmeanH i j, mul_zero]
  · intro i
    have hterm : ∀ j : Fin N,
        interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2 * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) =
          (∫ ω, ‖H ω i j‖ ^ 2 ∂P) - if j = i then 0 else divisibleTime N / (N : ℝ) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji]
        have heq := interpCoeff_sq_mul_var_add hN hW hu_c (Ne.symm hji)
        rw [hu_sq] at heq
        linarith
    simp_rw [hvar i _, ← Finset.mul_sum, hterm, Finset.sum_sub_distrib]
    have hsub_sum :
        ∑ j : Fin N, (if j = i then (0 : ℝ) else divisibleTime N / (N : ℝ)) =
          divisibleTime N - divisibleTime N / (N : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
      have hcongr : ∑ j ∈ Finset.univ.erase i,
          (if j = i then (0 : ℝ) else divisibleTime N / (N : ℝ)) =
          ∑ _j ∈ Finset.univ.erase i, (divisibleTime N / (N : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [hN_ne]
    rw [hsub_sum]
    have hident : s ^ 2 * ((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) -
        (divisibleTime N - divisibleTime N / (N : ℝ))) - 1 =
        s ^ 2 * (((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1) + divisibleTime N / (N : ℝ)) := by
      rw [hs_sq]
      field_simp [h1t_pos.ne']
      ring
    rw [hident, abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc s ^ 2 * |((∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1) + divisibleTime N / (N : ℝ)|
        ≤ 2 * (|(∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P) - 1| + |divisibleTime N / (N : ℝ)|) :=
          mul_le_mul hs_sq_le2 (abs_add_le _ _) (abs_nonneg _) zero_le_two
      _ ≤ 2 * (c₃ / (N : ℝ) + 1 / (N : ℝ)) := by
          have htd_nn : 0 ≤ divisibleTime N / (N : ℝ) := div_nonneg ht_pos.le hN_pos.le
          rw [abs_of_nonneg htd_nn]
          gcongr
          · exact hrowH i
          · exact divisibleTime_le_one hN
      _ = 2 * (c₃ + 1) / (N : ℝ) := by ring
  · intro i j hij
    rw [hvar i j]
    have hbase : c₁ / (2 * (N : ℝ)) ≤
        interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2 * (∫ ω, ‖H ω i j‖ ^ 2 ∂P) := by
      have heq := interpCoeff_sq_mul_var_add hN hW hu_c hij
      rw [hu_sq] at heq
      have hlo := hloH i j hij
      have ht_div : divisibleTime N / (N : ℝ) ≤ (c₁ / 2) / (N : ℝ) :=
        div_le_div_of_nonneg_right ht_c hN_pos.le
      have hsplit : c₁ / (2 * (N : ℝ)) = c₁ / (N : ℝ) - (c₁ / 2) / (N : ℝ) := by ring
      linarith
    calc (c₁ / 2) / (N : ℝ) = 1 * (c₁ / (2 * (N : ℝ))) := by ring
      _ ≤ s ^ 2 * (interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2 *
            (∫ ω, ‖H ω i j‖ ^ 2 ∂P)) :=
          mul_le_mul hs_sq_ge1 hbase (by positivity) (sq_nonneg s)
  · intro i j
    rw [hvar i j]
    have hα_le1 : interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2 ≤ 1 := by
      have h0 := interpCoeff_nonneg H P (Real.sqrt (divisibleTime N)) i j
      have h1 := interpCoeff_le_one H P (Real.sqrt (divisibleTime N)) i j
      nlinarith
    have hvar_nn : 0 ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    calc s ^ 2 * (interpCoeff H P (Real.sqrt (divisibleTime N)) i j ^ 2 *
            (∫ ω, ‖H ω i j‖ ^ 2 ∂P))
        ≤ 2 * (1 * (c₂ / (N : ℝ))) :=
          mul_le_mul hs_sq_le2
            (mul_le_mul hα_le1 (hhiH i j) hvar_nn zero_le_one)
            (mul_nonneg (sq_nonneg _) hvar_nn) zero_le_two
      _ = 2 * c₂ / (N : ℝ) := by ring

/-- Rescaled entries of `(√(1 - divisibleTime N))⁻¹ • divisibleBase H P` satisfy uniform
`HasSubexpTail` with parameters `(ϑ / 2, max B (exp (2 ^ ϑ)))`. -/
theorem hasSubexpTail_rescaled_divisibleBase {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϑ B : ℝ}
    (ht : divisibleTime N ≤ 1 / 2)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    (i j : Fin N) :
    HasSubexpTail
      (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) *
        ((((Real.sqrt (1 - divisibleTime N))⁻¹ : ℝ) : ℂ) • divisibleBase H P ω) i j)
      P (ϑ / 2) (max B (Real.exp (2 ^ ϑ))) := by
  have h1t_pos : 0 < 1 - divisibleTime N := by linarith
  set s : ℝ := (Real.sqrt (1 - divisibleTime N))⁻¹
  have hs_nn : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs_le2 : s ≤ 2 := by
    have hsq : s ^ 2 ≤ 2 ^ 2 := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt h1t_pos.le]
      have : (1 - divisibleTime N)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1t_pos two_pos]; linarith
      linarith
    nlinarith
  set c : ℂ := ((s * interpCoeff H P (Real.sqrt (divisibleTime N)) i j : ℝ) : ℂ)
  have hc_norm : ‖c‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hs_nn (interpCoeff_nonneg _ _ _ _ _))]
    calc s * interpCoeff H P (Real.sqrt (divisibleTime N)) i j
        ≤ 2 * 1 := mul_le_mul hs_le2 (interpCoeff_le_one _ _ _ _ _)
          (interpCoeff_nonneg _ _ _ _ _) zero_le_two
      _ = 2 := mul_one 2
  have hfun : (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) *
      ((((Real.sqrt (1 - divisibleTime N))⁻¹ : ℝ) : ℂ) • divisibleBase H P ω) i j) =
      fun ω ↦ c * (((Real.sqrt N : ℝ) : ℂ) * H ω i j) := by
    ext ω
    simp [c, s, divisibleBase_apply]
    ring
  rw [hfun]
  exact (hT i j).const_mul_of_norm_le (by norm_num : (1 : ℝ) ≤ 2) hc_norm

end EnsembleClosure

end ProbabilityTheory

end
