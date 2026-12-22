module

public import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Frequency-Truncation Bochner Energy Identities and Integral Gronwall in 1D

This module develops frequency-truncation operators on `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k`,
Bochner time-differentiation of squared Sobolev norms, the three canonical multiplier energy
identities for `(1 - α ∂_x²) ∂_t φ - β ∂_x² φ + δ ∂_x³ φ + γ ∂_x⁴ φ = G`, and an integral
Gronwall inequality.

## Main declarations

* `TauCeti.wkpLowerOrder1D`, `TauCeti.wkpFreqCutoff1D`, `TauCeti.wkpFourier1D_wkpFreqCutoff1D_ae`
* `TauCeti.norm_wkpFreqCutoff1D_self_le`, `TauCeti.tendsto_wkpFreqCutoff1D_self`
* `TauCeti.wkpDeriv1D_wkpFreqCutoff1D`, `TauCeti.wkpIterDeriv1D_wkpFreqCutoff1D`
* `TauCeti.norm_sq_sub_eq_two_mul_integral_inner_of_bochner`
* `TauCeti.norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral`
* `TauCeti.norm_sq_wkpIterDeriv1D_three_sub_eq_neg_two_mul_integral`
* `TauCeti.pp_energy_identity_zero`, `TauCeti.pp_energy_identity_zero_convex_flux`
* `TauCeti.pp_energy_identity_one`, `TauCeti.pp_energy_identity_two`,
  `TauCeti.pp_energy_identity_two_deg`
* `TauCeti.energy_gronwall_le`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Order-Lowering Projections and Symmetric Frequency Truncation on `W^{k,2}(ℝ)` -/

private def wkpLowerBy : (m d : ℕ) →
    Wkp (volume : Measure ℝ) ⊤ 2 (m + d) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m
  | _, 0 => ContinuousLinearMap.id ℝ _
  | m, d + 1 => (wkpLowerBy m d).comp (Wkp.lowerOrderL (m + d))

private lemma wkpValue1D_wkpLowerBy (m : ℕ) :
    ∀ (d : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (m + d)),
      wkpValue1D m (wkpLowerBy m d u) = wkpValue1D (m + d) u
  | 0, _ => rfl
  | d + 1, u => by
      simp only [wkpLowerBy, ContinuousLinearMap.comp_apply]
      rw [wkpValue1D_wkpLowerBy m d, Wkp.lowerOrderL_apply (m + d) u, wkpValue1D_lowerOrder]; rfl

private lemma wkpIterDeriv1D_wkpLowerBy (j m : ℕ) (hjm : j ≤ m) :
    ∀ (d : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (m + d)),
      wkpIterDeriv1D j m hjm (wkpLowerBy m d u) = wkpIterDeriv1D j (m + d) (by omega) u
  | 0, _ => rfl
  | d + 1, u => by
      simp only [wkpLowerBy, ContinuousLinearMap.comp_apply]
      rw [wkpIterDeriv1D_wkpLowerBy j m hjm d, Wkp.lowerOrderL_apply (m + d) u,
        wkpIterDeriv1D_lowerOrder]; rfl

/-- The iterated order-lowering continuous linear projection
`W^{k,2}(ℝ) →L[ℝ] W^{m,2}(ℝ)` for `m ≤ k`. -/
def wkpLowerOrder1D (m k : ℕ) (hmk : m ≤ k) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m :=
  Nat.add_sub_of_le hmk ▸ wkpLowerBy m (k - m)

private lemma wkpLowerOrder1D_add (m d : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 (m + d)) :
    wkpLowerOrder1D m (m + d) (Nat.le_add_right m d) u = wkpLowerBy m d u := by
  have hsub : m + d - m = d := Nat.add_sub_cancel_left m d
  unfold wkpLowerOrder1D; generalize Nat.add_sub_of_le (Nat.le_add_right m d) = heq
  revert heq; rw [hsub]; intro heq; rfl

@[simp]
theorem wkpValue1D_wkpLowerOrder1D {m k : ℕ} (hmk : m ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpValue1D m (wkpLowerOrder1D m k hmk u) = wkpValue1D k u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [wkpLowerOrder1D_add, wkpValue1D_wkpLowerBy]

@[simp]
theorem wkpLowerOrder1D_self (k : ℕ) (h : k ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpLowerOrder1D k k h u = u :=
  wkpValue1D_injective k (by simp)

@[simp]
theorem wkpFourier1D_wkpLowerOrder1D {m k : ℕ} (hmk : m ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpFourier1D m (wkpLowerOrder1D m k hmk u) = wkpFourier1D k u := by
  rw [wkpFourier1D_def, wkpFourier1D_def, wkpValue1D_wkpLowerOrder1D]

@[simp]
theorem wkpIterDeriv1D_wkpLowerOrder1D {j m k : ℕ} (hjm : j ≤ m) (hmk : m ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpIterDeriv1D j m hjm (wkpLowerOrder1D m k hmk u) =
      wkpIterDeriv1D j k (hjm.trans hmk) u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [wkpLowerOrder1D_add, wkpIterDeriv1D_wkpLowerBy]

theorem wkpLowerOrder1D_comp {l m k : ℕ} (hlm : l ≤ m) (hmk : m ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpLowerOrder1D l m hlm (wkpLowerOrder1D m k hmk u) =
      wkpLowerOrder1D l k (hlm.trans hmk) u :=
  wkpValue1D_injective l (by simp)

private def castVolToWkp0 :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 0 :=
  (castLpₗᵢ (𝕜 := ℝ) (by simp : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume)
    ).symm.toLinearIsometry.toContinuousLinearMap

private lemma wkpFourier1D_castVolToWkp0 (f : Lp ℝ 2 (volume : Measure ℝ)) :
    wkpFourier1D 0 (castVolToWkp0 f) = Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp f) := by
  rw [wkpFourier1D_def, wkpValue1D_def, Wkp.value_zero]
  congr 2
  exact (castLpₗᵢ (𝕜 := ℝ) (by simp :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume)).apply_symm_apply f

private def freqCutoffSym (R : ℝ) (ξ : ℝ) : ℂ :=
  if |ξ| ≤ R then (1 : ℂ) else 0

private lemma freqCutoffSym_bound (m : ℕ) (R : ℝ) :
    ∀ᵐ ξ ∂volume, ‖freqCutoffSym R ξ‖ ≤
      (1 + (2 * Real.pi * max R 0) ^ 2) ^ ((m : ℝ) / 2) *
        (1 + (2 * Real.pi * ξ) ^ 2) ^ (((-(m : ℤ) : ℤ) : ℝ) / 2) :=
  Eventually.of_forall fun ξ ↦ by
    dsimp only [freqCutoffSym]; split_ifs with hξ
    · have hp : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
      have hsq : (2 * Real.pi * ξ) ^ 2 ≤ (2 * Real.pi * max R 0) ^ 2 := by
        have h1 : |ξ| ^ 2 ≤ (max R 0) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans (le_max_left R 0)) 2
        nlinarith [sq_abs ξ, sq_nonneg (2 * Real.pi)]
      have hinv : (1 + (2 * Real.pi * ξ) ^ 2) ^ ((m : ℝ) / 2) *
          (1 + (2 * Real.pi * ξ) ^ 2) ^ (((-(m : ℤ) : ℤ) : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hp,
          show (m : ℝ) / 2 + ((-(m : ℤ) : ℤ) : ℝ) / 2 = 0 by push_cast; ring, Real.rpow_zero]
      calc ‖(1 : ℂ)‖ = (1 + (2 * Real.pi * ξ) ^ 2) ^ ((m : ℝ) / 2) *
              (1 + (2 * Real.pi * ξ) ^ 2) ^ (((-(m : ℤ) : ℤ) : ℝ) / 2) := norm_one.trans hinv.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hp.le (by linarith) (by positivity)) (Real.rpow_nonneg hp.le _)
    · rw [norm_zero]; positivity

/-- **Symmetric frequency-truncation operator `P_R : W^{k,2}(ℝ) →L[ℝ] W^{k+m,2}(ℝ)`**:
multiplies the Fourier transform by `1_{|ξ| ≤ R}`, smoothing any `W^{k,2}(ℝ)` function into
`W^{k+m,2}(ℝ)` for every `m : ℕ`. -/
def wkpFreqCutoff1D (k m : ℕ) (R : ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 (k + m) :=
  wkpFourierMultiplier (k := k) (k' := k + m) (d := -(m : ℤ)) (by omega)
    ((measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ by dsimp only [freqCutoffSym]; rw [abs_neg]; split_ifs <;> simp)
    (Real.rpow_nonneg (by positivity) _) (freqCutoffSym_bound m R)

/-- Exact Fourier characterization of `wkpFreqCutoff1D`:
`𝓕(P_R u)(ξ) = (if |ξ| ≤ R then 1 else 0) * 𝓕u(ξ)` almost everywhere. -/
theorem wkpFourier1D_wkpFreqCutoff1D_ae (k m : ℕ) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    (wkpFourier1D (k + m) (wkpFreqCutoff1D k m R u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D k u ξ :=
  wkpFourier1D_wkpFourierMultiplier_ae _ _ _ _ _ u

private lemma lp_eq_of_fourier_ofReal_eq {a b : Lp ℝ 2 (volume : Measure ℝ)}
    (h : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp a) =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp b)) : a = b := by
  have hC := (Lp.fourierTransformₗᵢ ℝ ℂ).injective h
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp a, Complex.ofRealCLM.coeFn_compLp b,
    EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hC)] with x h1 h2 h3
  exact Complex.ofReal_injective (by
    rw [← Complex.ofRealCLM_apply, ← h1, ← Complex.ofRealCLM_apply, ← h2]; exact h3)

private lemma wkp_eq_of_wkpFourier1D_ae_eq {k : ℕ} {u v : Wkp (volume : Measure ℝ) ⊤ 2 k}
    (h : (wkpFourier1D k u : ℝ → ℂ) =ᵐ[volume] wkpFourier1D k v) : u = v :=
  wkpValue1D_injective k (lp_eq_of_fourier_ofReal_eq (by
    rw [← wkpFourier1D_def, ← wkpFourier1D_def]; exact Lp.ext h))

/-- Order-lowering compatibility of `wkpFreqCutoff1D`. -/
theorem wkpLowerOrder1D_wkpFreqCutoff1D {k₁ m₁ k₂ m₂ : ℕ} (hk : k₁ ≤ k₂) (hkm : k₁ + m₁ ≤ k₂ + m₂)
    (R : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k₂) :
    wkpLowerOrder1D (k₁ + m₁) (k₂ + m₂) hkm (wkpFreqCutoff1D k₂ m₂ R u) =
      wkpFreqCutoff1D k₁ m₁ R (wkpLowerOrder1D k₁ k₂ hk u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq; rw [wkpFourier1D_wkpLowerOrder1D]
  filter_upwards [wkpFourier1D_wkpFreqCutoff1D_ae k₂ m₂ R u,
    wkpFourier1D_wkpFreqCutoff1D_ae k₁ m₁ R (wkpLowerOrder1D k₁ k₂ hk u)] with ξ h1 h2
  rw [h1, h2, wkpFourier1D_wkpLowerOrder1D]

/-- Commutation of `wkpFreqCutoff1D` with `wkpDeriv1D` at `m = 0`. -/
theorem wkpDeriv1D_wkpFreqCutoff1D (k : ℕ) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    wkpDeriv1D k (wkpFreqCutoff1D (k + 1) 0 R u) =
      wkpFreqCutoff1D k 0 R (wkpDeriv1D k u) := by
  apply wkp_eq_of_wkpFourier1D_ae_eq
  filter_upwards [wkpFourier1D_wkpDeriv1D_ae k (wkpFreqCutoff1D (k + 1) 0 R u),
    wkpFourier1D_wkpFreqCutoff1D_ae (k + 1) 0 R u,
    wkpFourier1D_wkpFreqCutoff1D_ae k 0 R (wkpDeriv1D k u),
    wkpFourier1D_wkpDeriv1D_ae k u] with ξ h1 h2 h3 h4
  rw [h1, show wkpFourier1D (k + 1) (wkpFreqCutoff1D (k + 1) 0 R u) ξ =
      (if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D (k + 1) u ξ from h2,
    show wkpFourier1D k (wkpFreqCutoff1D k 0 R (wkpDeriv1D k u)) ξ =
      (if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D k (wkpDeriv1D k u) ξ from h3, h4]
  ring

private def lpFreqCutoff1D (R : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ((wkpValue1D 0).comp (wkpFreqCutoff1D 0 0 R)).comp castVolToWkp0

/-- Commutation of `wkpFreqCutoff1D` with `wkpIterDeriv1D` across arbitrary smoothing gain `m`. -/
theorem wkpIterDeriv1D_wkpFreqCutoff1D (j k m : ℕ) (hjk : j ≤ k) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u) =
      wkpIterDeriv1D j k hjk (wkpFreqCutoff1D k 0 R u) := by
  have hlow : wkpLowerOrder1D k (k + m) (by omega) (wkpFreqCutoff1D k m R u) =
      wkpFreqCutoff1D k 0 R u := by
    have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := k) (m₁ := 0) (k₂ := k) (m₂ := m)
      le_rfl (by omega) R u
    rw [wkpLowerOrder1D_self] at h; exact h
  rw [← hlow, wkpIterDeriv1D_wkpLowerOrder1D]

private lemma wkpIterDeriv1D_wkpFreqCutoff1D_eq_lp (j k m : ℕ) (hjk : j ≤ k) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u) =
      lpFreqCutoff1D R (wkpIterDeriv1D j k hjk u) := by
  refine lp_eq_of_fourier_ofReal_eq (Lp.ext ?_)
  filter_upwards [fourier_wkpIterDeriv1D_ae j (k + m) (by omega) (wkpFreqCutoff1D k m R u),
    wkpFourier1D_wkpFreqCutoff1D_ae k m R u,
    wkpFourier1D_wkpFreqCutoff1D_ae 0 0 R (castVolToWkp0 (wkpIterDeriv1D j k hjk u)),
    fourier_wkpIterDeriv1D_ae j k hjk u] with ξ h1 h2 h3 h4
  have hR' : (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp
      (lpFreqCutoff1D R (wkpIterDeriv1D j k hjk u))) : ℝ → ℂ) ξ =
      (if |ξ| ≤ R then (1 : ℂ) else 0) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u)) ξ) := by
    have h0 : wkpFourier1D 0 (wkpFreqCutoff1D 0 0 R (castVolToWkp0 (wkpIterDeriv1D j k hjk u))) =
        Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp
          (lpFreqCutoff1D R (wkpIterDeriv1D j k hjk u))) := wkpFourier1D_def 0 _
    rw [← h0, show wkpFourier1D 0 (wkpFreqCutoff1D 0 0 R (castVolToWkp0 _)) ξ =
        (if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D 0 (castVolToWkp0 _) ξ from h3,
      wkpFourier1D_castVolToWkp0]
  rw [h1, h2, hR', h4]; ring

private lemma wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp (j k : ℕ) (hjk : j ≤ k) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    wkpIterDeriv1D j k hjk (wkpFreqCutoff1D k 0 R u) =
      lpFreqCutoff1D R (wkpIterDeriv1D j k hjk u) :=
  wkpIterDeriv1D_wkpFreqCutoff1D_eq_lp j k 0 hjk R u

private lemma integrable_fourier_weight_sq (j k : ℕ) (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2) volume := by
  have hL2 := Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ
    (Complex.ofRealCLM.compLp (wkpIterDeriv1D j k hjk u)))
  refine ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2).congr ?_
  filter_upwards [fourier_wkpIterDeriv1D_ae j k hjk u] with ξ hξ
  have h2pi : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
    rw [show (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
        by push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hξ, norm_mul, norm_pow, mul_pow, h2pi, ← pow_mul, mul_comm j 2, pow_mul, sq_abs, ← pow_mul]

/-- Exact derivative-norm contraction of `wkpFreqCutoff1D`:
`‖∂_x^j (P_R u)‖_{L²} ≤ ‖∂_x^j u‖_{L²}` for all `j ≤ k`. -/
theorem norm_wkpIterDeriv1D_wkpFreqCutoff1D_le (j k m : ℕ) (hjk : j ≤ k) (R : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u)‖ ≤
      ‖wkpIterDeriv1D j k hjk u‖ := by
  have hsq : ‖wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u)‖ ^ 2 ≤
      ‖wkpIterDeriv1D j k hjk u‖ ^ 2 := by
    rw [norm_sq_wkpIterDeriv1D_eq_integral, norm_sq_wkpIterDeriv1D_eq_integral]
    refine integral_mono_ae (integrable_fourier_weight_sq j (k + m) (by omega) _)
      (integrable_fourier_weight_sq j k hjk u) ?_
    filter_upwards [wkpFourier1D_wkpFreqCutoff1D_ae k m R u] with ξ hξ
    have hsq_ξ : ‖(if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D k u ξ‖ ^ 2 =
        ‖(if |ξ| ≤ R then (1 : ℂ) else 0)‖ ^ 2 * ‖wkpFourier1D k u ξ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    rw [hξ, hsq_ξ]
    have hcoeff : ‖(if |ξ| ≤ R then (1 : ℂ) else 0)‖ ^ 2 ≤ 1 := by split_ifs <;> norm_num
    have hpow_nn : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) := by rw [pow_mul]; positivity
    exact mul_le_mul_of_nonneg_left (by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖wkpFourier1D k u ξ‖))
      hpow_nn
  nlinarith [norm_nonneg (wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u)),
    norm_nonneg (wkpIterDeriv1D j k hjk u)]

/-- Exact contraction bound `‖P_R u‖_{W^{k,2}} ≤ ‖u‖_{W^{k,2}}` for `m = 0`. -/
theorem norm_wkpFreqCutoff1D_self_le (k : ℕ) (R : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖wkpFreqCutoff1D k 0 R u‖ ≤ ‖u‖ := by
  have hsq : ‖wkpFreqCutoff1D k 0 R u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_wkp_eq_sum_iterDeriv1D, norm_sq_wkp_eq_sum_iterDeriv1D]
    exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_wkpIterDeriv1D_wkpFreqCutoff1D_le j.val k 0 (Nat.lt_succ_iff.mp j.isLt) R u) 2
  nlinarith [norm_nonneg (wkpFreqCutoff1D k 0 R u), norm_nonneg u]

/-- Strong `L²`-convergence of `∂_x^j (P_R u)` to `∂_x^j u` as `R → ∞`. -/
theorem tendsto_wkpIterDeriv1D_wkpFreqCutoff1D (j k m : ℕ) (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Tendsto (fun R : ℝ ↦ wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u))
      atTop (𝓝 (wkpIterDeriv1D j k hjk u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun R : ℝ ↦
      ‖wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u) -
        wkpIterDeriv1D j k hjk u‖ ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ R : ℝ,
        ‖wkpIterDeriv1D j (k + m) (by omega) (wkpFreqCutoff1D k m R u) -
          wkpIterDeriv1D j k hjk u‖ ^ 2 =
        ∫ ξ : ℝ, (if |ξ| ≤ R then (0 : ℝ) else 1) *
          ((2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2) := fun R ↦ by
      rw [wkpIterDeriv1D_wkpFreqCutoff1D j k m hjk R u, ← map_sub,
        norm_sq_wkpIterDeriv1D_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wkpFourier1D k (wkpFreqCutoff1D k 0 R u)) (wkpFourier1D k u),
        wkpFourier1D_wkpFreqCutoff1D_ae k 0 R u] with ξ hsub hcut
      rw [map_sub, hsub, Pi.sub_apply,
        show wkpFourier1D k (wkpFreqCutoff1D k 0 R u) ξ =
          (if |ξ| ≤ R then (1 : ℂ) else 0) * wkpFourier1D k u ξ from hcut]
      split_ifs <;> simp
    simp_rw [hrew]
    have hbound := integrable_fourier_weight_sq j k hjk u
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun R ξ ↦ (if |ξ| ≤ R then (0 : ℝ) else 1) *
        ((2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2))
      (f := fun _ ↦ (0 : ℝ))
      (bound := fun ξ ↦ (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2) (l := atTop)
      (Eventually.of_forall fun R ↦
        ((measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
          measurable_const).aestronglyMeasurable).mul hbound.aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun ξ ↦ by
        have hnn : 0 ≤ (2 * Real.pi * ξ) ^ (2 * j) * ‖wkpFourier1D k u ξ‖ ^ 2 := by
          rw [pow_mul]; positivity
        split_ifs
        · rw [zero_mul, norm_zero]; exact hnn
        · rw [one_mul, Real.norm_of_nonneg hnn])
      hbound
      (Eventually.of_forall fun ξ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop |ξ|] with R hR; simp [hR]))
    rw [integral_zero] at hlim; exact hlim
  have hsqrt : Tendsto (fun R : ℝ ↦ Real.sqrt (‖wkpIterDeriv1D j (k + m) (by omega)
      (wkpFreqCutoff1D k m R u) - wkpIterDeriv1D j k hjk u‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Strong `W^{k,2}` convergence `P_R u → u` as `R → ∞`. -/
theorem tendsto_wkpFreqCutoff1D_self (k : ℕ) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    Tendsto (fun R : ℝ ↦ wkpFreqCutoff1D k 0 R u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun R : ℝ ↦ ‖wkpFreqCutoff1D k 0 R u - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sq_wkp_eq_sum_iterDeriv1D k, map_sub]
    have hsum : Tendsto (fun R : ℝ ↦
        ∑ j : Fin (k + 1), ‖wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt)
          (wkpFreqCutoff1D k 0 R u) - wkpIterDeriv1D j.val k (Nat.lt_succ_iff.mp j.isLt) u‖ ^ 2)
        atTop (𝓝 (∑ _j : Fin (k + 1), (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ ↦ by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
          (tendsto_wkpIterDeriv1D_wkpFreqCutoff1D j.val k 0 (Nat.lt_succ_iff.mp j.isLt) u)).pow 2
    simpa using hsum
  have hsqrt : Tendsto (fun R : ℝ ↦ Real.sqrt (‖wkpFreqCutoff1D k 0 R u - u‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-! ### 2. Bochner Norm-Squared Differentiation -/

/-- **Hilbert-space Bochner norm-squared identity**: if `u, u' : ℝ → H` satisfy
`u t - u a = ∫ s in a..t, u' s` for all `t ∈ [a, b]` with `u'` interval-integrable on `a..b`,
then `‖u t‖² - ‖u a‖² = 2 ∫_a^t ⟪u s, u' s⟫ ds` for all `t ∈ [a, b]`. -/
theorem norm_sq_sub_eq_two_mul_integral_inner_of_bochner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b) {u u' : ℝ → H}
    (hu' : IntervalIntegrable u' volume a b)
    (hftc : ∀ t ∈ Set.Icc a b, u t - u a = ∫ s in a..t, u' s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖u t‖ ^ 2 - ‖u a‖ ^ 2 = 2 * ∫ s in a..t, ⟪u s, u' s⟫_ℝ := by
  have hu'_at : IntervalIntegrable u' volume a t := hu'.mono_set (by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
  have hu_eq : ∀ s ∈ Set.uIcc a t, u s = u a + ∫ r in a..s, u' r := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs; exact eq_add_of_sub_eq' (hftc s ⟨hs.1, hs.2.trans ht.2⟩)
  have hac_u : AbsolutelyContinuousOnInterval u a t :=
    (((LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hu'_at.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc)).congr
      fun s hs ↦ (hu_eq s hs).symm
  have hderiv_u : ∀ᵐ s, s ∈ Set.uIoc a t → HasDerivAt u (u' s) s := by
    filter_upwards [hu'_at.ae_hasDerivAt_integral, volume.ae_ne a, volume.ae_ne t]
      with s hs _ hst hmem
    rw [Set.uIoc_of_le ht.1] at hmem
    refine ((by simpa using (hs (Set.Ioc_subset_Icc_self hmem |> fun h ↦ by
        rwa [Set.uIcc_of_le ht.1]) a Set.left_mem_uIcc).const_add (u a) :
      HasDerivAt (fun r ↦ u a + ∫ τ in a..r, u' τ) (u' s) s)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 (hmem.2.lt_of_ne hst)] with r hr
    exact hu_eq r (by rw [Set.uIcc_of_le ht.1]; exact ⟨hr.1.le, hr.2.le⟩)
  have hchain := hac_u.integral_fderiv_apply_eq_sub hderiv_u (contDiff_norm_sq ℝ : ContDiff ℝ 1 _)
  have hfderiv_eq : ∀ x v : H, fderiv ℝ (fun y : H ↦ ‖y‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := fun x v ↦ by
    have h1 : HasFDerivAt (fun y : H ↦ ⟪y, y⟫_ℝ)
        ((fderivInnerCLM ℝ (x, x)).comp ((ContinuousLinearMap.id ℝ H).prod
          (ContinuousLinearMap.id ℝ H))) x :=
      (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    rw [show (fun y : H ↦ ‖y‖ ^ 2) = fun y : H ↦ ⟪y, y⟫_ℝ from
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm, h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, real_inner_comm v x]; ring
  simp_rw [hfderiv_eq] at hchain
  rw [intervalIntegral.integral_const_mul] at hchain; exact hchain.symm

private lemma L2_inner_eq_integral_mul (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- **Bochner norm-squared differentiation for `∂_x^j φ` (`j ≤ m ≤ k`)**:
if `φ : ℝ → W^{k,2}(ℝ)` and `φ_t : ℝ → W^{m,2}(ℝ)` satisfy `φ_t ∈ L¹(a, b; W^{m,2})` and
`wkpLowerOrder1D m k hmk (φ t) - wkpLowerOrder1D m k hmk (φ a) = ∫ s in a..t, φ_t s` for all
`t ∈ [a, b]`, then for every `j ≤ m` and `t ∈ [a, b]`:
`‖∂_x^j φ(t)‖² - ‖∂_x^j φ(a)‖² = 2 ∫_a^t ∫_ℝ (∂_x^j φ(s))(x) (∂_x^j φ_t(s))(x) dx ds`. -/
theorem norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral
    {k m j : ℕ} (hmk : m ≤ k) (hjm : j ≤ m) {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 m}
    (hφt : IntervalIntegrable φ_t volume a b)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D m k hmk (φ t) - wkpLowerOrder1D m k hmk (φ a) = ∫ s in a..t, φ_t s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖wkpIterDeriv1D j k (hjm.trans hmk) (φ t)‖ ^ 2 -
        ‖wkpIterDeriv1D j k (hjm.trans hmk) (φ a)‖ ^ 2 =
      2 * ∫ s in a..t, ∫ x : ℝ,
        wkpIterDeriv1D j k (hjm.trans hmk) (φ s) x * wkpIterDeriv1D j m hjm (φ_t s) x := by
  let L : Wkp (volume : Measure ℝ) ⊤ 2 m →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    wkpIterDeriv1D j m hjm
  have hLφt : IntervalIntegrable (fun s ↦ L (φ_t s)) volume a b := by
    rw [intervalIntegrable_iff] at hφt ⊢; exact L.integrable_comp hφt
  have hLftc : ∀ s ∈ Set.Icc a b,
      wkpIterDeriv1D j k (hjm.trans hmk) (φ s) - wkpIterDeriv1D j k (hjm.trans hmk) (φ a) =
        ∫ r in a..s, L (φ_t r) := fun s hs ↦ by
    have hsub : Set.uIcc a s ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hs.2
    rw [← wkpIterDeriv1D_wkpLowerOrder1D hjm hmk (φ s),
      ← wkpIterDeriv1D_wkpLowerOrder1D hjm hmk (φ a), ← map_sub, hftc s hs,
      L.intervalIntegral_comp_comm (hφt.mono_set hsub)]
  rw [norm_sq_sub_eq_two_mul_integral_inner_of_bochner hab hLφt hLftc ht]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ L2_inner_eq_integral_mul _ _

private lemma tendsto_intervalIntegral_inner_wkpFreqCutoff1D
    {a t : ℝ} (hat : a ≤ t) {k₁ k₂ j₁ j₂ : ℕ} (hj₁ : j₁ ≤ k₁) (hj₂ : j₂ ≤ k₂)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k₁} {v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k₂}
    (hu_meas : AEStronglyMeasurable (fun s ↦ wkpIterDeriv1D j₁ k₁ hj₁ (u s))
      (volume.restrict (Set.Ioc a t)))
    (hv_meas : AEStronglyMeasurable (fun s ↦ wkpIterDeriv1D j₂ k₂ hj₂ (v s))
      (volume.restrict (Set.Ioc a t)))
    (hdom : IntegrableOn (fun s ↦ ‖wkpIterDeriv1D j₁ k₁ hj₁ (u s)‖ *
      ‖wkpIterDeriv1D j₂ k₂ hj₂ (v s)‖) (Set.Ioc a t) volume) :
    Tendsto (fun R : ℝ ↦ ∫ s in a..t, ∫ x : ℝ,
        wkpIterDeriv1D j₁ k₁ hj₁ (wkpFreqCutoff1D k₁ 0 R (u s)) x *
          wkpIterDeriv1D j₂ k₂ hj₂ (wkpFreqCutoff1D k₂ 0 R (v s)) x)
      atTop (𝓝 (∫ s in a..t, ∫ x : ℝ,
        wkpIterDeriv1D j₁ k₁ hj₁ (u s) x * wkpIterDeriv1D j₂ k₂ hj₂ (v s) x)) := by
  have hrew : ∀ R s,
      ∫ x : ℝ, wkpIterDeriv1D j₁ k₁ hj₁ (wkpFreqCutoff1D k₁ 0 R (u s)) x *
          wkpIterDeriv1D j₂ k₂ hj₂ (wkpFreqCutoff1D k₂ 0 R (v s)) x =
        ⟪lpFreqCutoff1D R (wkpIterDeriv1D j₁ k₁ hj₁ (u s)),
          lpFreqCutoff1D R (wkpIterDeriv1D j₂ k₂ hj₂ (v s))⟫_ℝ := fun R s ↦ by
    rw [L2_inner_eq_integral_mul, ← wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp j₁ k₁ hj₁ R (u s),
      ← wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp j₂ k₂ hj₂ R (v s)]
  simp_rw [intervalIntegral.integral_of_le hat, hrew, ← L2_inner_eq_integral_mul]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ ‖wkpIterDeriv1D j₁ k₁ hj₁ (u s)‖ * ‖wkpIterDeriv1D j₂ k₂ hj₂ (v s)‖)
    (Eventually.of_forall fun R ↦
      ((lpFreqCutoff1D R).continuous.comp_aestronglyMeasurable hu_meas).inner
        ((lpFreqCutoff1D R).continuous.comp_aestronglyMeasurable hv_meas))
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, ← wkpIterDeriv1D_wkpFreqCutoff1D_eq_lp j₁ k₁ 0 hj₁ R (u s),
        ← wkpIterDeriv1D_wkpFreqCutoff1D_eq_lp j₂ k₂ 0 hj₂ R (v s)]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (norm_wkpIterDeriv1D_wkpFreqCutoff1D_le j₁ k₁ 0 hj₁ R (u s))
        (norm_wkpIterDeriv1D_wkpFreqCutoff1D_le j₂ k₂ 0 hj₂ R (v s))
        (norm_nonneg _) (norm_nonneg _)))
    hdom
    (Eventually.of_forall fun s ↦
      ((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D j₁ k₁ 0 hj₁ (u s)).congr
        fun R ↦ wkpIterDeriv1D_wkpFreqCutoff1D_eq_lp j₁ k₁ 0 hj₁ R (u s)).inner
      ((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D j₂ k₂ 0 hj₂ (v s)).congr
        fun R ↦ wkpIterDeriv1D_wkpFreqCutoff1D_eq_lp j₂ k₂ 0 hj₂ R (v s)))

/-- **Critical `j = 3` Bochner norm-squared identity** via frequency truncation:
for `φ : ℝ → W^{3,2}`, `φ_t : ℝ → W^{2,2}`, `φ4 : ℝ → W^{4,2}` with `∂_t φ = φ_t`,
`wkpLowerOrder1D 3 4 _ (φ4 s) = φ s` a.e., and `‖∂_x⁴ φ4‖ * ‖∂_x² φ_t‖` integrable on `(a, b]`:
`‖∂_x³ φ(t)‖² - ‖∂_x³ φ(a)‖² = -2 ∫_a^t ∫_ℝ (∂_x⁴ φ4(s))(x) (∂_x² φ_t(s))(x) dx ds`. -/
theorem norm_sq_wkpIterDeriv1D_three_sub_eq_neg_two_mul_integral
    {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3}
    {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4}
    (hφt : IntervalIntegrable φ_t volume a b)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hφ4_meas : AEStronglyMeasurable (fun s ↦ wkpIterDeriv1D 4 4 le_rfl (φ4 s))
      (volume.restrict (Set.Ioc a b)))
    (hφ4_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s)
    (hdom : IntegrableOn (fun s ↦
      ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ * ‖wkpIterDeriv1D 2 2 le_rfl (φ_t s)‖)
      (Set.Ioc a b) volume)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖wkpIterDeriv1D 3 3 le_rfl (φ t)‖ ^ 2 - ‖wkpIterDeriv1D 3 3 le_rfl (φ a)‖ ^ 2 =
      -2 * ∫ s in a..t, ∫ x : ℝ,
        wkpIterDeriv1D 4 4 le_rfl (φ4 s) x * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x := by
  have hsub_oc : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hR_id : ∀ R : ℝ,
      ‖wkpIterDeriv1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ t))‖ ^ 2 -
        ‖wkpIterDeriv1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ a))‖ ^ 2 =
      -2 * ∫ s in a..t, ∫ x : ℝ,
        wkpIterDeriv1D 4 4 le_rfl (wkpFreqCutoff1D 4 0 R (φ4 s)) x *
          wkpIterDeriv1D 2 2 le_rfl (wkpFreqCutoff1D 2 0 R (φ_t s)) x := fun R ↦ by
    let P23 : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 3 :=
      wkpFreqCutoff1D 2 1 R
    have hPφt : IntervalIntegrable (fun s ↦ P23 (φ_t s)) volume a b := by
      rw [intervalIntegrable_iff] at hφt ⊢; exact P23.integrable_comp hφt
    have hPftc : ∀ s ∈ Set.Icc a b,
        wkpLowerOrder1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ s)) -
          wkpLowerOrder1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ a)) =
        ∫ r in a..s, P23 (φ_t r) := fun s hs ↦ by
      rw [wkpLowerOrder1D_self, wkpLowerOrder1D_self]
      have hlow (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :
          wkpFreqCutoff1D 3 0 R w = P23 (wkpLowerOrder1D 2 3 (by omega) w) := by
        have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 2) (m₁ := 1) (k₂ := 3) (m₂ := 0)
          (by omega) le_rfl R w
        rw [wkpLowerOrder1D_self] at h; exact h
      rw [hlow (φ s), hlow (φ a), ← map_sub, hftc s hs,
        P23.intervalIntegral_comp_comm (hφt.mono_set (by
          rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hs.2))]
    rw [norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral (k := 3) (m := 3) (j := 3)
      le_rfl le_rfl hab hPφt hPftc ht, show (-2 : ℝ) * (∫ s in a..t, _) = 2 * (- ∫ s in a..t, _)
      by ring]
    congr 1
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oc hφ4_eq] with s hs
    have hφ4_cut : wkpFreqCutoff1D 3 0 R (φ s) =
        wkpLowerOrder1D 3 4 (by omega) (wkpFreqCutoff1D 4 0 R (φ4 s)) := by
      have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 3) (m₁ := 0) (k₂ := 4) (m₂ := 0)
        (by omega) (by omega) R (φ4 s)
      rw [hs] at h; exact h.symm
    have hibp := integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 3) (k₁ := 4) (m := 2) (k₂ := 3)
      le_rfl le_rfl (wkpFreqCutoff1D 4 0 R (φ4 s)) (wkpFreqCutoff1D 2 1 R (φ_t s))
    rw [hφ4_cut, wkpIterDeriv1D_wkpLowerOrder1D, show P23 (φ_t s) = wkpFreqCutoff1D 2 1 R (φ_t s)
      from rfl, hibp, wkpIterDeriv1D_wkpFreqCutoff1D 2 2 1 le_rfl R (φ_t s)]
  have hLHS := (((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D 3 3 0 le_rfl (φ t)).norm).pow 2).sub
    (((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D 3 3 0 le_rfl (φ a)).norm).pow 2)
  have hφt_meas : AEStronglyMeasurable (fun s ↦ wkpIterDeriv1D 2 2 le_rfl (φ_t s))
      (volume.restrict (Set.Ioc a t)) :=
    (wkpIterDeriv1D 2 2 le_rfl).continuous.comp_aestronglyMeasurable
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hφt |>.mono_set hsub_oc
        |>.aestronglyMeasurable)
  exact tendsto_nhds_unique (hLHS.congr hR_id)
    ((tendsto_intervalIntegral_inner_wkpFreqCutoff1D ht.1 le_rfl le_rfl
      (hφ4_meas.mono_measure (Measure.restrict_mono hsub_oc le_rfl))
      hφt_meas (hdom.mono_set hsub_oc)).const_mul (-2))

/-! ### 3. Canonical Multiplier Energy Identities for Pseudo-Parabolic PDEs -/

private def IsL2On (a b : ℝ) (f : ℝ → Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) ∧
    IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Set.Ioc a b) volume

private lemma integral_sq_eq_norm_sq (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, f x * f x = ‖f‖ ^ 2 := by
  rw [← L2_inner_eq_integral_mul, real_inner_self_eq_norm_sq]

private lemma integrable_mul_lp (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ f x * g x) volume :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private lemma IsL2On.mono {a t b : ℝ} {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (ht : t ≤ b) (hf : IsL2On a b f) : IsL2On a t f :=
  ⟨hf.1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl),
    hf.2.mono_set (Set.Ioc_subset_Ioc_right ht)⟩

private lemma isL2On_iterDeriv_cont {a b : ℝ} {k j : ℕ} (hj : j ≤ k)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hφ : ContinuousOn φ (Set.Icc a b)) :
    IsL2On a b (fun s ↦ wkpIterDeriv1D j k hj (φ s)) :=
  ⟨((wkpIterDeriv1D j k hj).continuous.comp_continuousOn hφ |>.mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc,
    (((wkpIterDeriv1D j k hj).continuous.comp_continuousOn hφ).norm.pow 2).integrableOn_Icc
      |>.mono_set Set.Ioc_subset_Icc_self⟩

private lemma isL2On_value_cont {a b : ℝ} {k : ℕ}
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hφ : ContinuousOn φ (Set.Icc a b)) :
    IsL2On a b (fun s ↦ wkpValue1D k (φ s)) := by
  simpa only [wkpIterDeriv1D_zero] using isL2On_iterDeriv_cont (Nat.zero_le k) hφ

private lemma isL2On_iterDeriv_sq {a b : ℝ} {k j : ℕ} (hj : j ≤ k)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Set.Ioc a b)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Set.Ioc a b) volume) :
    IsL2On a b (fun s ↦ wkpIterDeriv1D j k hj (u s)) := by
  have hm := (wkpIterDeriv1D j k hj).continuous.comp_aestronglyMeasurable hu_m
  refine ⟨hm, hu_sq.mono' (hm.norm.pow 2) (.of_forall fun s ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_wkpIterDeriv1D_le j k hj (u s)) 2

private lemma isL2On_value_sq {a b : ℝ} {k : ℕ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Set.Ioc a b)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Set.Ioc a b) volume) :
    IsL2On a b (fun s ↦ wkpValue1D k (u s)) := by
  simpa only [wkpIterDeriv1D_zero] using isL2On_iterDeriv_sq (Nat.zero_le k) hu_m hu_sq

private lemma IsL2On.inner {a b : ℝ} {f g : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hf : IsL2On a b f) (hg : IsL2On a b g) :
    IntegrableOn (fun s ↦ ‖f s‖ * ‖g s‖) (Set.Ioc a b) volume ∧
      IntegrableOn (fun s ↦ ∫ x : ℝ, f s x * g s x) (Set.Ioc a b) volume := by
  have hprod : IntegrableOn (fun s ↦ ‖f s‖ * ‖g s‖) (Set.Ioc a b) volume :=
    ((hf.2.add hg.2).const_mul ((1 : ℝ) / 2)).mono' (hf.1.norm.mul hg.1.norm)
      (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f s‖ - ‖g s‖)])
  refine ⟨hprod, ?_⟩
  rw [show (fun s ↦ ∫ x : ℝ, f s x * g s x) = fun s ↦ ⟪f s, g s⟫_ℝ from
    funext fun s ↦ (L2_inner_eq_integral_mul (f s) (g s)).symm]
  exact hprod.mono' (hf.1.inner hg.1) (.of_forall fun s ↦ by
    rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f s) (g s))

private lemma IsL2On.sub_inner {a t : ℝ} {f₁ f₂ g : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hf₁ : IsL2On a t f₁) (hf₂ : IsL2On a t f₂) (hg : IsL2On a t g) :
    IntegrableOn (fun s ↦ ∫ x : ℝ, (f₁ s x - f₂ s x) * g s x) (Set.Ioc a t) volume := by
  refine ((hf₁.inner hg).2.sub (hf₂.inner hg).2).congr (.of_forall fun s ↦ ?_)
  simp only [Pi.sub_apply]
  rw [← integral_sub (integrable_mul_lp (f₁ s) (g s)) (integrable_mul_lp (f₂ s) (g s))]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private lemma integral_neg_add_eq {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ s, (-f s + g s) ∂μ = -(∫ s, f s ∂μ) + ∫ s, g s ∂μ := by
  have hf' : Integrable (fun s ↦ -f s) μ := hf.neg
  rw [integral_add hf' hg, integral_neg]

private lemma integral_add_const_mul_add {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ s, (c₁ * f₁ s + c₂ * f₂ s + f₃ s) ∂μ =
      c₁ * (∫ s, f₁ s ∂μ) + c₂ * (∫ s, f₂ s ∂μ) + ∫ s, f₃ s ∂μ := by
  have ha : Integrable (fun s ↦ c₁ * f₁ s + c₂ * f₂ s) μ := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add ha h₃, integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul]

private lemma intervalIntegral_add_const_mul_add {a t : ℝ} {f₁ f₂ f₃ : ℝ → ℝ} (α β : ℝ)
    (h₁ : IntervalIntegrable f₁ volume a t) (h₂ : IntervalIntegrable f₂ volume a t)
    (h₃ : IntervalIntegrable f₃ volume a t) :
    ∫ s in a..t, (f₁ s + α * f₂ s + β * f₃ s) =
      (∫ s in a..t, f₁ s) + α * (∫ s in a..t, f₂ s) + β * (∫ s in a..t, f₃ s) := by
  rw [intervalIntegral.integral_add (h₁.add (h₂.const_mul α)) (h₃.const_mul β),
    intervalIntegral.integral_add h₁ (h₂.const_mul α),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma intervalIntegral_neg_sub_eq {a t : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a t) (hg : IntervalIntegrable g volume a t) :
    ∫ s in a..t, (-f s - g s) = -(∫ s in a..t, f s) - ∫ s in a..t, g s := by
  have hf' : IntervalIntegrable (fun s ↦ -f s) volume a t := hf.neg
  rw [intervalIntegral.integral_sub hf' hg, intervalIntegral.integral_neg]

private lemma integral_mul_pde_expand {α β δ γ : ℝ}
    (M v0 v1 v2 v3 v4 G : Lp ℝ 2 (volume : Measure ℝ))
    (hpde : (fun x : ℝ ↦ v0 x - α * v1 x - β * v2 x + δ * v3 x + γ * v4 x) =ᵐ[volume] G) :
    ∫ x : ℝ, M x * G x =
      (∫ x : ℝ, M x * v0 x) - α * (∫ x : ℝ, M x * v1 x) - β * (∫ x : ℝ, M x * v2 x) +
        δ * (∫ x : ℝ, M x * v3 x) + γ * (∫ x : ℝ, M x * v4 x) := by
  have hG : ∫ x : ℝ, M x * G x =
      ∫ x : ℝ, ((((M x * v0 x - α * (M x * v1 x)) - β * (M x * v2 x)) +
        δ * (M x * v3 x)) + γ * (M x * v4 x)) :=
    integral_congr_ae (hpde.mono fun x hx ↦ by change M x * G x = _; rw [← hx]; ring)
  have h0 := integrable_mul_lp M v0
  have h1 := (integrable_mul_lp M v1).const_mul α
  have h2 := (integrable_mul_lp M v2).const_mul β
  have h3 := (integrable_mul_lp M v3).const_mul δ
  have h4 := (integrable_mul_lp M v4).const_mul γ
  have h01 : Integrable (fun x ↦ M x * v0 x - α * (M x * v1 x)) volume := h0.sub h1
  have h012 : Integrable (fun x ↦ (M x * v0 x - α * (M x * v1 x)) - β * (M x * v2 x)) volume :=
    h01.sub h2
  have h0123 : Integrable (fun x ↦
      ((M x * v0 x - α * (M x * v1 x)) - β * (M x * v2 x)) + δ * (M x * v3 x)) volume :=
    h012.add h3
  rw [hG, integral_add h0123 h4, integral_add h012 h3, integral_sub h01 h2, integral_sub h0 h1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integral_sub_mul_lp (A B w : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (A - B : Lp ℝ 2 (volume : Measure ℝ)) x * w x =
      (∫ x : ℝ, A x * w x) - ∫ x : ℝ, B x * w x := by
  rw [← integral_sub (integrable_mul_lp A w) (integrable_mul_lp B w)]
  exact integral_congr_ae ((Lp.coeFn_sub A B).mono fun x hx ↦ by
    change (A - B : Lp ℝ 2 volume) x * w x = _; rw [hx, Pi.sub_apply]; ring)

private lemma pp_spatial_pair_zero {α β δ γ : ℝ}
    (u : Wkp (volume : Measure ℝ) ⊤ 2 3) (ut : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (u4 : Wkp (volume : Measure ℝ) ⊤ 2 4) (G : Lp ℝ 2 (volume : Measure ℝ))
    (hu4 : wkpLowerOrder1D 3 4 (by omega) u4 = u)
    (hpde : (fun x : ℝ ↦
      wkpValue1D 2 ut x - α * wkpIterDeriv1D 2 2 le_rfl ut x -
        β * wkpIterDeriv1D 2 3 (by omega) u x + δ * wkpIterDeriv1D 3 3 le_rfl u x +
        γ * wkpIterDeriv1D 4 4 le_rfl u4 x) =ᵐ[volume] G) :
    1 * (∫ x : ℝ, wkpValue1D 3 u x * wkpValue1D 2 ut x) +
      α * (∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) ut x) +
      (β * ‖wkpIterDeriv1D 1 3 (by omega) u‖ ^ 2 + γ * ‖wkpIterDeriv1D 2 3 (by omega) u‖ ^ 2) =
    ∫ x : ℝ, wkpValue1D 3 u x * G x := by
  rw [integral_mul_pde_expand (wkpValue1D 3 u) (wkpValue1D 2 ut) (wkpIterDeriv1D 2 2 le_rfl ut)
    (wkpIterDeriv1D 2 3 (by omega) u) (wkpIterDeriv1D 3 3 le_rfl u)
    (wkpIterDeriv1D 4 4 le_rfl u4) G hpde]
  have h1 : ∫ x : ℝ, wkpValue1D 3 u x * wkpIterDeriv1D 2 2 le_rfl ut x =
      - ∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) ut x := by
    simpa [wkpIterDeriv1D_zero] using integral_wkpIterDeriv1D_mul_succ_eq_neg
      (j := 0) (k₁ := 3) (m := 1) (k₂ := 2) (by omega) le_rfl u ut
  have h2 : ∫ x : ℝ, wkpValue1D 3 u x * wkpIterDeriv1D 2 3 (by omega) u x =
      - ‖wkpIterDeriv1D 1 3 (by omega) u‖ ^ 2 := by
    rw [← integral_sq_eq_norm_sq]
    simpa [wkpIterDeriv1D_zero] using integral_wkpIterDeriv1D_mul_succ_eq_neg
      (j := 0) (k₁ := 3) (m := 1) (k₂ := 3) (by omega) (by omega) u u
  have h3 := integral_wkpValue1D_mul_wkpIterDeriv1D_three_eq_zero u
  have h4 : ∫ x : ℝ, wkpValue1D 3 u x * wkpIterDeriv1D 4 4 le_rfl u4 x =
      ‖wkpIterDeriv1D 2 3 (by omega) u‖ ^ 2 := by
    have h2eq := integral_wkpIterDeriv1D_two_mul_two_eq_zero_mul_four
      (wkpLowerOrder1D 2 4 (by omega) u4) u4
    rw [wkpValue1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
      integral_sq_eq_norm_sq] at h2eq
    rw [← hu4, wkpValue1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D]; exact h2eq.symm
  rw [h1, h2, h3, h4]; ring

private lemma pp_spatial_pair_one {α β δ γ : ℝ}
    (u : Wkp (volume : Measure ℝ) ⊤ 2 3) (ut : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (u4 : Wkp (volume : Measure ℝ) ⊤ 2 4) (G : Lp ℝ 2 (volume : Measure ℝ))
    (hu4 : wkpLowerOrder1D 3 4 (by omega) u4 = u)
    (hpde : (fun x : ℝ ↦
      wkpValue1D 2 ut x - α * wkpIterDeriv1D 2 2 le_rfl ut x -
        β * wkpIterDeriv1D 2 3 (by omega) u x + δ * wkpIterDeriv1D 3 3 le_rfl u x +
        γ * wkpIterDeriv1D 4 4 le_rfl u4 x) =ᵐ[volume] G) :
    (β + 1) * (∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) ut x) +
      (α + γ) * (∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpIterDeriv1D 2 2 le_rfl ut x) +
      (‖wkpValue1D 2 ut‖ ^ 2 + α * ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 +
        β * ‖wkpIterDeriv1D 2 3 (by omega) u‖ ^ 2 + γ * ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ 2) =
    δ * (∫ x : ℝ, wkpIterDeriv1D 1 2 (by omega) ut x * wkpIterDeriv1D 2 3 (by omega) u x) +
      ∫ x : ℝ, (wkpValue1D 2 ut x - wkpIterDeriv1D 2 3 (by omega) u x) * G x := by
  set M : Lp ℝ 2 (volume : Measure ℝ) := wkpValue1D 2 ut - wkpIterDeriv1D 2 3 (by omega) u
  have hMG : ∫ x : ℝ, (wkpValue1D 2 ut x - wkpIterDeriv1D 2 3 (by omega) u x) * G x =
      ∫ x : ℝ, M x * G x :=
    integral_congr_ae ((Lp.coeFn_sub _ _).symm.mono fun x hx ↦ by
      change (wkpValue1D 2 ut x - wkpIterDeriv1D 2 3 (by omega) u x) * G x = M x * G x
      rw [← hx]; rfl)
  rw [hMG, integral_mul_pde_expand M (wkpValue1D 2 ut) (wkpIterDeriv1D 2 2 le_rfl ut)
    (wkpIterDeriv1D 2 3 (by omega) u) (wkpIterDeriv1D 3 3 le_rfl u)
    (wkpIterDeriv1D 4 4 le_rfl u4) G hpde,
    integral_sub_mul_lp, integral_sub_mul_lp, integral_sub_mul_lp, integral_sub_mul_lp,
    integral_sub_mul_lp]
  have ha0 := integral_sq_eq_norm_sq (wkpValue1D 2 ut)
  have hc0 : ∫ x : ℝ, wkpValue1D 2 ut x * wkpIterDeriv1D 2 3 (by omega) u x =
      - ∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) ut x := by
    have hibp := integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 0) (k₁ := 2) (m := 1) (k₂ := 3)
      (by omega) (by omega) ut u
    rw [wkpIterDeriv1D_zero] at hibp
    rw [hibp]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have ha1 : ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpValue1D 2 ut x =
      - ∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) ut x :=
    (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)).trans hc0
  have hb0 : ∫ x : ℝ, wkpValue1D 2 ut x * wkpIterDeriv1D 2 2 le_rfl ut x =
      - ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 := by
    rw [← integral_sq_eq_norm_sq]
    simpa [wkpIterDeriv1D_zero] using integral_wkpIterDeriv1D_mul_succ_eq_neg
      (j := 0) (k₁ := 2) (m := 1) (k₂ := 2) (by omega) le_rfl ut ut
  have hc1 := integral_sq_eq_norm_sq (wkpIterDeriv1D 2 3 (by omega) u)
  have hd0 : ∫ x : ℝ, wkpValue1D 2 ut x * wkpIterDeriv1D 3 3 le_rfl u x =
      - ∫ x : ℝ, wkpIterDeriv1D 1 2 (by omega) ut x * wkpIterDeriv1D 2 3 (by omega) u x := by
    simpa [wkpIterDeriv1D_zero] using integral_wkpIterDeriv1D_mul_succ_eq_neg
      (j := 0) (k₁ := 2) (m := 2) (k₂ := 3) (by omega) le_rfl ut u
  have hd1 := integral_wkpIterDeriv1D_two_mul_three_eq_zero u
  have he0 : ∫ x : ℝ, wkpValue1D 2 ut x * wkpIterDeriv1D 4 4 le_rfl u4 x =
      ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpIterDeriv1D 2 2 le_rfl ut x := by
    rw [← integral_wkpIterDeriv1D_two_mul_two_eq_zero_mul_four ut u4, ← hu4,
      wkpIterDeriv1D_wkpLowerOrder1D]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have he1 : ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpIterDeriv1D 4 4 le_rfl u4 x =
      - ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ 2 := by
    rw [← hu4, wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
      ← integral_sq_eq_norm_sq]
    exact integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 2) (k₁ := 4) (m := 3) (k₂ := 4)
      (by omega) le_rfl u4 u4
  rw [ha0, ha1, hb0, hc0, hc1, hd0, hd1, he0, he1]; ring

private lemma pp_spatial_pair_two {α β δ γ : ℝ}
    (u : Wkp (volume : Measure ℝ) ⊤ 2 3) (ut : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (u4 : Wkp (volume : Measure ℝ) ⊤ 2 4) (G : Lp ℝ 2 (volume : Measure ℝ))
    (hu4 : wkpLowerOrder1D 3 4 (by omega) u4 = u)
    (hpde : (fun x : ℝ ↦
      wkpValue1D 2 ut x - α * wkpIterDeriv1D 2 2 le_rfl ut x -
        β * wkpIterDeriv1D 2 3 (by omega) u x + δ * wkpIterDeriv1D 3 3 le_rfl u x +
        γ * wkpIterDeriv1D 4 4 le_rfl u4 x) =ᵐ[volume] G) :
    (β + 1) * (∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpIterDeriv1D 2 2 le_rfl ut x) +
      (-(α + γ)) * (∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl u4 x * wkpIterDeriv1D 2 2 le_rfl ut x) +
      (‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 + α * ‖wkpIterDeriv1D 2 2 le_rfl ut‖ ^ 2 +
        β * ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ 2 + γ * ‖wkpIterDeriv1D 4 4 le_rfl u4‖ ^ 2) =
    δ * (∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl ut x * wkpIterDeriv1D 3 3 le_rfl u x) +
      ∫ x : ℝ, (wkpIterDeriv1D 4 4 le_rfl u4 x - wkpIterDeriv1D 2 2 le_rfl ut x) * G x := by
  set M : Lp ℝ 2 (volume : Measure ℝ) := wkpIterDeriv1D 4 4 le_rfl u4 - wkpIterDeriv1D 2 2 le_rfl ut
  have hMG : ∫ x : ℝ, (wkpIterDeriv1D 4 4 le_rfl u4 x - wkpIterDeriv1D 2 2 le_rfl ut x) * G x =
      ∫ x : ℝ, M x * G x :=
    integral_congr_ae ((Lp.coeFn_sub _ _).symm.mono fun x hx ↦ by
      change (wkpIterDeriv1D 4 4 le_rfl u4 x - wkpIterDeriv1D 2 2 le_rfl ut x) * G x = M x * G x
      rw [← hx]; rfl)
  rw [hMG, integral_mul_pde_expand M (wkpValue1D 2 ut) (wkpIterDeriv1D 2 2 le_rfl ut)
    (wkpIterDeriv1D 2 3 (by omega) u) (wkpIterDeriv1D 3 3 le_rfl u)
    (wkpIterDeriv1D 4 4 le_rfl u4) G hpde,
    integral_sub_mul_lp, integral_sub_mul_lp, integral_sub_mul_lp, integral_sub_mul_lp,
    integral_sub_mul_lp]
  have ha0 : ∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl u4 x * wkpValue1D 2 ut x =
      ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpIterDeriv1D 2 2 le_rfl ut x := by
    rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _),
      ← integral_wkpIterDeriv1D_two_mul_two_eq_zero_mul_four ut u4, ← hu4,
      wkpIterDeriv1D_wkpLowerOrder1D]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have ha1 : ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl ut x * wkpValue1D 2 ut x =
      - ‖wkpIterDeriv1D 1 2 (by omega) ut‖ ^ 2 := by
    rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _), ← integral_sq_eq_norm_sq]
    simpa [wkpIterDeriv1D_zero] using integral_wkpIterDeriv1D_mul_succ_eq_neg
      (j := 0) (k₁ := 2) (m := 1) (k₂ := 2) (by omega) le_rfl ut ut
  have hb1 := integral_sq_eq_norm_sq (wkpIterDeriv1D 2 2 le_rfl ut)
  have hc0 : ∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl u4 x * wkpIterDeriv1D 2 3 (by omega) u x =
      - ‖wkpIterDeriv1D 3 3 le_rfl u‖ ^ 2 := by
    rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _), ← hu4,
      wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D, ← integral_sq_eq_norm_sq]
    exact integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 2) (k₁ := 4) (m := 3) (k₂ := 4)
      (by omega) le_rfl u4 u4
  have hc1 : ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl ut x * wkpIterDeriv1D 2 3 (by omega) u x =
      ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) u x * wkpIterDeriv1D 2 2 le_rfl ut x :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have hd0 : ∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl u4 x * wkpIterDeriv1D 3 3 le_rfl u x = 0 := by
    rw [← hu4, wkpIterDeriv1D_wkpLowerOrder1D]
    exact integral_wkpIterDeriv1D_four_mul_three_eq_zero u4
  have he0 := integral_sq_eq_norm_sq (wkpIterDeriv1D 4 4 le_rfl u4)
  have he1 : ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl ut x * wkpIterDeriv1D 4 4 le_rfl u4 x =
      ∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl u4 x * wkpIterDeriv1D 2 2 le_rfl ut x :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [ha0, ha1, hb1, hc0, hc1, hd0, he0, he1]; ring

private lemma ae_eq_wkpFreqCutoff1D_pde_deg {α β : ℝ}
    {φ : Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : Wkp (volume : Measure ℝ) ⊤ 2 2}
    {G : Wkp (volume : Measure ℝ) ⊤ 2 1}
    (hpde : (fun x : ℝ ↦
      wkpValue1D 2 φ_t x - α * wkpIterDeriv1D 2 2 le_rfl φ_t x -
        β * wkpIterDeriv1D 2 3 (by omega) φ x) =ᵐ[volume] wkpValue1D 1 G) (R : ℝ) :
    (fun x : ℝ ↦
      wkpValue1D 2 (wkpFreqCutoff1D 2 0 R φ_t) x -
        α * wkpIterDeriv1D 2 2 le_rfl (wkpFreqCutoff1D 2 0 R φ_t) x -
        β * wkpIterDeriv1D 2 3 (by omega) (wkpFreqCutoff1D 3 0 R φ) x) =ᵐ[volume]
      wkpValue1D 1 (wkpFreqCutoff1D 1 0 R G) := by
  have hLp_eq : wkpValue1D 2 φ_t - α • wkpIterDeriv1D 2 2 le_rfl φ_t -
      β • wkpIterDeriv1D 2 3 (by omega) φ = wkpValue1D 1 G := by
    apply Lp.ext
    filter_upwards [hpde,
      Lp.coeFn_sub _ (β • wkpIterDeriv1D 2 3 (by omega) φ),
      Lp.coeFn_sub (wkpValue1D 2 φ_t) (α • wkpIterDeriv1D 2 2 le_rfl φ_t),
      Lp.coeFn_smul α (wkpIterDeriv1D 2 2 le_rfl φ_t),
      Lp.coeFn_smul β (wkpIterDeriv1D 2 3 (by omega) φ)] with x h0 h1 h2 hs1 hs2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, hs1, hs2]; simpa [smul_eq_mul] using h0
  have hP := congrArg (lpFreqCutoff1D R) hLp_eq
  have h0 : lpFreqCutoff1D R (wkpValue1D 2 φ_t) = wkpValue1D 2 (wkpFreqCutoff1D 2 0 R φ_t) := by
    simpa [wkpIterDeriv1D_zero] using
      (wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp 0 2 (Nat.zero_le 2) R φ_t).symm
  have h1 := (wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp 2 2 le_rfl R φ_t).symm
  have h2 := (wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp 2 3 (by omega) R φ).symm
  have h3 : lpFreqCutoff1D R (wkpValue1D 1 G) = wkpValue1D 1 (wkpFreqCutoff1D 1 0 R G) := by
    simpa [wkpIterDeriv1D_zero] using
      (wkpIterDeriv1D_wkpFreqCutoff1D_zero_eq_lp 0 1 (Nat.zero_le 1) R G).symm
  simp only [map_sub, map_smul, h0, h1, h2, h3] at hP
  filter_upwards [EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 volume ↦ (z : ℝ → ℝ)) hP),
    Lp.coeFn_sub _ (β • wkpIterDeriv1D 2 3 (by omega) (wkpFreqCutoff1D 3 0 R φ)),
    Lp.coeFn_sub (wkpValue1D 2 (wkpFreqCutoff1D 2 0 R φ_t))
      (α • wkpIterDeriv1D 2 2 le_rfl (wkpFreqCutoff1D 2 0 R φ_t)),
    Lp.coeFn_smul α (wkpIterDeriv1D 2 2 le_rfl (wkpFreqCutoff1D 2 0 R φ_t)),
    Lp.coeFn_smul β (wkpIterDeriv1D 2 3 (by omega) (wkpFreqCutoff1D 3 0 R φ))]
    with x ha hb hc hd he
  rw [hb, Pi.sub_apply, hc, Pi.sub_apply, hd, he] at ha; simpa [smul_eq_mul] using ha

/-- **Canonical multiplier energy identity (i) (multiplier `φ`, general forcing `G`)**:
`(1/2)(‖φ(t)‖² + α‖∂_x φ(t)‖²) + ∫_a^t (β‖∂_x φ‖² + γ‖∂_x² φ‖²)
  = (1/2)(‖φ(a)‖² + α‖∂_x φ(a)‖²) + ∫_a^t ∫_ℝ φ G`. -/
theorem pp_energy_identity_zero {α β δ γ : ℝ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4} {G : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφt_int : IntervalIntegrable φ_t volume a b)
    (hφt_sq : IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc a b) volume)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hφ4_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s)
    (hpde : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ s) x +
          δ * wkpIterDeriv1D 3 3 le_rfl (φ s) x +
          γ * wkpIterDeriv1D 4 4 le_rfl (φ4 s) x) =ᵐ[volume] G s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (1 / 2 : ℝ) * (‖wkpValue1D 3 (φ t)‖ ^ 2 + α * ‖wkpIterDeriv1D 1 3 (by omega) (φ t)‖ ^ 2) +
        ∫ s in a..t, (β * ‖wkpIterDeriv1D 1 3 (by omega) (φ s)‖ ^ 2 +
          γ * ‖wkpIterDeriv1D 2 3 (by omega) (φ s)‖ ^ 2) =
      (1 / 2 : ℝ) * (‖wkpValue1D 3 (φ a)‖ ^ 2 + α * ‖wkpIterDeriv1D 1 3 (by omega) (φ a)‖ ^ 2) +
        ∫ s in a..t, ∫ x : ℝ, wkpValue1D 3 (φ s) x * G s x := by
  have hsub_oc : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hφt_m := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hφt_int).aestronglyMeasurable
  have h0 := norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral (k := 3) (m := 2) (j := 0)
    (by omega) (by omega) hab hφt_int hftc ht
  have h1 := norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral (k := 3) (m := 2) (j := 1)
    (by omega) (by omega) hab hφt_int hftc ht
  simp only [wkpIterDeriv1D_zero] at h0
  have hφ0 := (isL2On_value_cont hφ_cont).mono ht.2
  have hφ1 := (isL2On_iterDeriv_cont (by omega : 1 ≤ 3) hφ_cont).mono ht.2
  have hφ2 := (isL2On_iterDeriv_cont (by omega : 2 ≤ 3) hφ_cont).mono ht.2
  have hφt0 := (isL2On_value_sq hφt_m hφt_sq).mono ht.2
  have hφt1 := (isL2On_iterDeriv_sq (by omega : 1 ≤ 2) hφt_m hφt_sq).mono ht.2
  have hD_t : IntegrableOn (fun s ↦ β * ‖wkpIterDeriv1D 1 3 (by omega) (φ s)‖ ^ 2 +
      γ * ‖wkpIterDeriv1D 2 3 (by omega) (φ s)‖ ^ 2) (Set.Ioc a t) volume :=
    (hφ1.2.const_mul β).add (hφ2.2.const_mul γ)
  have hpt := (ae_restrict_of_ae_restrict_of_subset hsub_oc hφ4_eq).and
    (ae_restrict_of_ae_restrict_of_subset hsub_oc hpde) |>.mono fun s ⟨hs4, hspde⟩ ↦
      pp_spatial_pair_zero (φ s) (φ_t s) (φ4 s) (G s) hs4 hspde
  have hint_eq := (integral_add_const_mul_add 1 α (hφ0.inner hφt0).2 (hφ1.inner hφt1).2
    hD_t).symm.trans (integral_congr_ae hpt)
  simp_rw [← intervalIntegral.integral_of_le ht.1] at hint_eq
  have h0' : (∫ s in a..t, ∫ x : ℝ, wkpValue1D 3 (φ s) x * wkpValue1D 2 (φ_t s) x) =
      (1 / 2 : ℝ) * (‖wkpValue1D 3 (φ t)‖ ^ 2 - ‖wkpValue1D 3 (φ a)‖ ^ 2) := by linarith
  have h1' : (∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) (φ s) x *
        wkpIterDeriv1D 1 2 (by omega) (φ_t s) x) =
      (1 / 2 : ℝ) * (‖wkpIterDeriv1D 1 3 (by omega) (φ t)‖ ^ 2 -
        ‖wkpIterDeriv1D 1 3 (by omega) (φ a)‖ ^ 2) := by linarith
  rw [h0', h1'] at hint_eq; linarith

/-- **Canonical multiplier energy identity (i) with convex-flux nonlinearity**:
when `G(s) = -(f'(φ + U) φ' + (f'(φ + U) - f'(U)) U') + F(s)` for `f ∈ C²` and bounded `C¹`
background `U(s)` with bounded `∂_x U(s)`, rewrites the convective term into the Bregman
dissipation integral `∫_a^t ∫_ℝ Φ(f, U, φ) ∂_x U`. -/
theorem pp_energy_identity_zero_convex_flux {α β δ γ : ℝ} {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : ℝ → ℝ → ℝ} (hU : ∀ s ∈ Set.Icc a b, ContDiff ℝ 1 (U s))
    {M_U M_U' : ℝ}
    (hMU : ∀ s ∈ Set.Icc a b, ∀ x, |U s x| ≤ M_U)
    (hMU' : ∀ s ∈ Set.Icc a b, ∀ x, |deriv (U s) x| ≤ M_U')
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4} {G F : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφt_int : IntervalIntegrable φ_t volume a b)
    (hφt_sq : IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc a b) volume)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)))
    (hG_sq : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioc a b) volume)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ioc a b)))
    (hF_sq : IntegrableOn (fun s ↦ ‖F s‖ ^ 2) (Set.Ioc a b) volume)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hφ4_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s)
    (hpde : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ s) x +
          δ * wkpIterDeriv1D 3 3 le_rfl (φ s) x +
          γ * wkpIterDeriv1D 4 4 le_rfl (φ4 s) x) =ᵐ[volume] G s)
    (hG_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (G s : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
        -(deriv f (wkpEval1D 3 (by omega) (φ s) x + U s x) *
            wkpIterDeriv1D 1 3 (by omega) (φ s) x +
          (deriv f (wkpEval1D 3 (by omega) (φ s) x + U s x) - deriv f (U s x)) *
            deriv (U s) x) + F s x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (1 / 2 : ℝ) * (‖wkpValue1D 3 (φ t)‖ ^ 2 + α * ‖wkpIterDeriv1D 1 3 (by omega) (φ t)‖ ^ 2) +
        (∫ s in a..t, ∫ x : ℝ,
          relativeFluxPotential f (U s x) (wkpEval1D 3 (by omega) (φ s) x) * deriv (U s) x) +
        ∫ s in a..t, (β * ‖wkpIterDeriv1D 1 3 (by omega) (φ s)‖ ^ 2 +
          γ * ‖wkpIterDeriv1D 2 3 (by omega) (φ s)‖ ^ 2) =
      (1 / 2 : ℝ) * (‖wkpValue1D 3 (φ a)‖ ^ 2 + α * ‖wkpIterDeriv1D 1 3 (by omega) (φ a)‖ ^ 2) +
        ∫ s in a..t, ∫ x : ℝ, wkpValue1D 3 (φ s) x * F s x := by
  have hbase := pp_energy_identity_zero hab hφ_cont hφt_int hφt_sq hftc hφ4_eq hpde ht
  have hsub_oc : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hφ0 := (isL2On_value_cont hφ_cont).mono ht.2
  have hIG := (hφ0.inner (IsL2On.mono ht.2 ⟨hG_meas, hG_sq⟩)).2
  have hIF := (hφ0.inner (IsL2On.mono ht.2 ⟨hF_meas, hF_sq⟩)).2
  have hflux_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc a t)),
      (∫ x : ℝ, wkpValue1D 3 (φ s) x * G s x) =
        -(∫ x : ℝ, relativeFluxPotential f (U s x) (wkpEval1D 3 (by omega) (φ s) x) *
            deriv (U s) x) +
          ∫ x : ℝ, wkpValue1D 3 (φ s) x * F s x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oc hG_eq,
      ae_restrict_mem measurableSet_Ioc] with s hsG hsmem
    have hs_cc : s ∈ Set.Icc a b := ⟨hsmem.1.le, hsmem.2.trans ht.2⟩
    have hlow : wkpEval1D 1 le_rfl (wkpLowerOrder1D 1 3 (by omega) (φ s)) =
        wkpEval1D 3 (by omega) (φ s) := by
      rw [wkpEval1D_eq_iff, wkpValue1D_wkpLowerOrder1D]
      exact wkpValue1D_ae_eq_wkpEval1D 3 (by omega) (φ s)
    have hflux := integral_convex_flux_identity hf (hU s hs_cc) (hMU s hs_cc) (hMU' s hs_cc)
      (wkpLowerOrder1D 1 3 (by omega) (φ s))
    rw [hlow, wkpIterDeriv1D_wkpLowerOrder1D le_rfl (by omega) (φ s)] at hflux
    let convTerm : ℝ → ℝ := fun x ↦ wkpValue1D 3 (φ s) x *
      (deriv f (wkpEval1D 3 (by omega) (φ s) x + U s x) * wkpIterDeriv1D 1 3 (by omega) (φ s) x +
        (deriv f (wkpEval1D 3 (by omega) (φ s) x + U s x) - deriv f (U s x)) * deriv (U s) x)
    have hconv_int : Integrable convTerm volume :=
      ((integrable_mul_lp (wkpValue1D 3 (φ s)) (F s)).sub
        (integrable_mul_lp (wkpValue1D 3 (φ s)) (G s))).congr
        (hsG.mono fun x hx ↦ by
          change wkpValue1D 3 (φ s) x * F s x - wkpValue1D 3 (φ s) x * G s x = convTerm x
          rw [hx]; dsimp only [convTerm]; ring)
    have hG_split : ∫ x : ℝ, wkpValue1D 3 (φ s) x * G s x =
        -(∫ x : ℝ, convTerm x) + ∫ x : ℝ, wkpValue1D 3 (φ s) x * F s x :=
      (integral_congr_ae (hsG.mono fun x hx ↦ by
        rw [hx]; dsimp only [convTerm]; ring)).trans
        (integral_neg_add_eq hconv_int (integrable_mul_lp (wkpValue1D 3 (φ s)) (F s)))
    rw [hG_split, ← hflux]; congr 2
    exact integral_congr_ae ((wkpValue1D_ae_eq_wkpEval1D 3 (by omega) (φ s)).mono fun x hx ↦ by
      dsimp only [convTerm]; rw [hx])
  let fluxFn : ℝ → ℝ := fun s ↦ ∫ x : ℝ,
    relativeFluxPotential f (U s x) (wkpEval1D 3 (by omega) (φ s) x) * deriv (U s) x
  have hflux_int : IntegrableOn fluxFn (Set.Ioc a t) volume :=
    (hIF.sub hIG).congr (hflux_ae.mono fun s hs ↦ by
      change (∫ x : ℝ, wkpValue1D 3 (φ s) x * F s x) -
        (∫ x : ℝ, wkpValue1D 3 (φ s) x * G s x) = fluxFn s; linarith)
  have hsplit : ∫ s in a..t, ∫ x : ℝ, wkpValue1D 3 (φ s) x * G s x =
      -(∫ s in a..t, fluxFn s) + ∫ s in a..t, ∫ x : ℝ, wkpValue1D 3 (φ s) x * F s x := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1]
    exact (integral_congr_ae hflux_ae).trans (integral_neg_add_eq hflux_int hIF)
  linarith

/-- **Canonical multiplier energy identity (ii) (multiplier `∂_t φ - ∂_x² φ`)**:
`((β + 1)/2) ‖∂_x φ(t)‖² + ((α + γ)/2) ‖∂_x² φ(t)‖²
  + ∫_a^t (‖φ_t‖² + α ‖∂_x φ_t‖² + β ‖∂_x² φ‖² + γ ‖∂_x³ φ‖²)
= ((β + 1)/2) ‖∂_x φ(a)‖² + ((α + γ)/2) ‖∂_x² φ(a)‖²
  + δ ∫_a^t ∫_ℝ (∂_x φ_t)(∂_x² φ) + ∫_a^t ∫_ℝ (φ_t - ∂_x² φ) G`. -/
theorem pp_energy_identity_one {α β δ γ : ℝ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4} {G : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφt_int : IntervalIntegrable φ_t volume a b)
    (hφt_sq : IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc a b) volume)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)))
    (hG_sq : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioc a b) volume)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hφ4_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s)
    (hpde : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ s) x +
          δ * wkpIterDeriv1D 3 3 le_rfl (φ s) x +
          γ * wkpIterDeriv1D 4 4 le_rfl (φ4 s) x) =ᵐ[volume] G s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 1 3 (by omega) (φ t)‖ ^ 2 +
        ((α + γ) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (φ t)‖ ^ 2 +
        ∫ s in a..t, (‖wkpValue1D 2 (φ_t s)‖ ^ 2 +
          α * ‖wkpIterDeriv1D 1 2 (by omega) (φ_t s)‖ ^ 2 +
          β * ‖wkpIterDeriv1D 2 3 (by omega) (φ s)‖ ^ 2 +
          γ * ‖wkpIterDeriv1D 3 3 le_rfl (φ s)‖ ^ 2) =
      ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 1 3 (by omega) (φ a)‖ ^ 2 +
        ((α + γ) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (φ a)‖ ^ 2 +
        δ * (∫ s in a..t, ∫ x : ℝ,
          wkpIterDeriv1D 1 2 (by omega) (φ_t s) x * wkpIterDeriv1D 2 3 (by omega) (φ s) x) +
        ∫ s in a..t, ∫ x : ℝ,
          (wkpValue1D 2 (φ_t s) x - wkpIterDeriv1D 2 3 (by omega) (φ s) x) * G s x := by
  have hsub_oc : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hφt_m := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hφt_int).aestronglyMeasurable
  have h1 := norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral (k := 3) (m := 2) (j := 1)
    (by omega) (by omega) hab hφt_int hftc ht
  have h2 := norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral (k := 3) (m := 2) (j := 2)
    (by omega) le_rfl hab hφt_int hftc ht
  have hφ1 := (isL2On_iterDeriv_cont (by omega : 1 ≤ 3) hφ_cont).mono ht.2
  have hφ2 := (isL2On_iterDeriv_cont (by omega : 2 ≤ 3) hφ_cont).mono ht.2
  have hφ3 := (isL2On_iterDeriv_cont le_rfl hφ_cont).mono ht.2
  have hφt0 := (isL2On_value_sq hφt_m hφt_sq).mono ht.2
  have hφt1 := (isL2On_iterDeriv_sq (by omega : 1 ≤ 2) hφt_m hφt_sq).mono ht.2
  have hφt2 := (isL2On_iterDeriv_sq le_rfl hφt_m hφt_sq).mono ht.2
  have hGL2 : IsL2On a t G := IsL2On.mono ht.2 ⟨hG_meas, hG_sq⟩
  have hD_t : IntegrableOn (fun s ↦ ‖wkpValue1D 2 (φ_t s)‖ ^ 2 +
      α * ‖wkpIterDeriv1D 1 2 (by omega) (φ_t s)‖ ^ 2 +
      β * ‖wkpIterDeriv1D 2 3 (by omega) (φ s)‖ ^ 2 +
      γ * ‖wkpIterDeriv1D 3 3 le_rfl (φ s)‖ ^ 2) (Set.Ioc a t) volume :=
    ((hφt0.2.add (hφt1.2.const_mul α)).add (hφ2.2.const_mul β)).add (hφ3.2.const_mul γ)
  have hpt := (ae_restrict_of_ae_restrict_of_subset hsub_oc hφ4_eq).and
    (ae_restrict_of_ae_restrict_of_subset hsub_oc hpde) |>.mono fun s ⟨hs4, hspde⟩ ↦
      pp_spatial_pair_one (φ s) (φ_t s) (φ4 s) (G s) hs4 hspde
  have hRHS_int : ∫ s in Set.Ioc a t, (δ * (∫ x : ℝ, wkpIterDeriv1D 1 2 (by omega) (φ_t s) x *
        wkpIterDeriv1D 2 3 (by omega) (φ s) x) +
      ∫ x : ℝ, (wkpValue1D 2 (φ_t s) x - wkpIterDeriv1D 2 3 (by omega) (φ s) x) * G s x) =
      δ * (∫ s in Set.Ioc a t, ∫ x : ℝ, wkpIterDeriv1D 1 2 (by omega) (φ_t s) x *
          wkpIterDeriv1D 2 3 (by omega) (φ s) x) +
        ∫ s in Set.Ioc a t, ∫ x : ℝ,
          (wkpValue1D 2 (φ_t s) x - wkpIterDeriv1D 2 3 (by omega) (φ s) x) * G s x := by
    rw [integral_add ((hφt1.inner hφ2).2.const_mul δ) (hφt0.sub_inner hφ2 hGL2), integral_const_mul]
  have hint_eq := ((integral_add_const_mul_add (β + 1) (α + γ) (hφ1.inner hφt1).2
    (hφ2.inner hφt2).2 hD_t).symm.trans (integral_congr_ae hpt)).trans hRHS_int
  simp_rw [← intervalIntegral.integral_of_le ht.1] at hint_eq
  have h1' : (∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 1 3 (by omega) (φ s) x *
        wkpIterDeriv1D 1 2 (by omega) (φ_t s) x) =
      (1 / 2 : ℝ) * (‖wkpIterDeriv1D 1 3 (by omega) (φ t)‖ ^ 2 -
        ‖wkpIterDeriv1D 1 3 (by omega) (φ a)‖ ^ 2) := by linarith
  have h2' : (∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) (φ s) x *
        wkpIterDeriv1D 2 2 le_rfl (φ_t s) x) =
      (1 / 2 : ℝ) * (‖wkpIterDeriv1D 2 3 (by omega) (φ t)‖ ^ 2 -
        ‖wkpIterDeriv1D 2 3 (by omega) (φ a)‖ ^ 2) := by linarith
  rw [h1', h2'] at hint_eq; linarith

/-- **Canonical multiplier energy identity (iii) (multiplier `∂_x⁴ φ - ∂_t ∂_x² φ`, general `γ`)**:
`((β + 1)/2) ‖∂_x² φ(t)‖² + ((α + γ)/2) ‖∂_x³ φ(t)‖²
  + ∫_a^t (‖∂_x φ_t‖² + α ‖∂_x² φ_t‖² + β ‖∂_x³ φ‖² + γ ‖∂_x⁴ φ4‖²)
= ((β + 1)/2) ‖∂_x² φ(a)‖² + ((α + γ)/2) ‖∂_x³ φ(a)‖²
  + δ ∫_a^t ∫_ℝ (∂_x² φ_t)(∂_x³ φ) + ∫_a^t ∫_ℝ (∂_x⁴ φ4 - ∂_x² φ_t) G`. -/
theorem pp_energy_identity_two {α β δ γ : ℝ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {φ4 : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4} {G : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφt_int : IntervalIntegrable φ_t volume a b)
    (hφt_sq : IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc a b) volume)
    (hφ4_meas : AEStronglyMeasurable (fun s ↦ wkpIterDeriv1D 4 4 le_rfl (φ4 s))
      (volume.restrict (Set.Ioc a b)))
    (hφ4_sq : IntegrableOn (fun s ↦ ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2)
      (Set.Ioc a b) volume)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)))
    (hG_sq : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioc a b) volume)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hφ4_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      wkpLowerOrder1D 3 4 (by omega) (φ4 s) = φ s)
    (hpde : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ s) x +
          δ * wkpIterDeriv1D 3 3 le_rfl (φ s) x +
          γ * wkpIterDeriv1D 4 4 le_rfl (φ4 s) x) =ᵐ[volume] G s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (φ t)‖ ^ 2 +
        ((α + γ) / 2 : ℝ) * ‖wkpIterDeriv1D 3 3 le_rfl (φ t)‖ ^ 2 +
        ∫ s in a..t, (‖wkpIterDeriv1D 1 2 (by omega) (φ_t s)‖ ^ 2 +
          α * ‖wkpIterDeriv1D 2 2 le_rfl (φ_t s)‖ ^ 2 +
          β * ‖wkpIterDeriv1D 3 3 le_rfl (φ s)‖ ^ 2 +
          γ * ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2) =
      ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (φ a)‖ ^ 2 +
        ((α + γ) / 2 : ℝ) * ‖wkpIterDeriv1D 3 3 le_rfl (φ a)‖ ^ 2 +
        δ * (∫ s in a..t, ∫ x : ℝ,
          wkpIterDeriv1D 2 2 le_rfl (φ_t s) x * wkpIterDeriv1D 3 3 le_rfl (φ s) x) +
        ∫ s in a..t, ∫ x : ℝ,
          (wkpIterDeriv1D 4 4 le_rfl (φ4 s) x - wkpIterDeriv1D 2 2 le_rfl (φ_t s) x) * G s x := by
  have hsub_oc : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
  have hφt_m := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hφt_int).aestronglyMeasurable
  have hφ4L2_ab : IsL2On a b (fun s ↦ wkpIterDeriv1D 4 4 le_rfl (φ4 s)) := ⟨hφ4_meas, hφ4_sq⟩
  have hφt2_ab := isL2On_iterDeriv_sq le_rfl hφt_m hφt_sq
  have h2 := norm_sq_wkpIterDeriv1D_sub_eq_two_mul_integral (k := 3) (m := 2) (j := 2)
    (by omega) le_rfl hab hφt_int hftc ht
  have h3 := norm_sq_wkpIterDeriv1D_three_sub_eq_neg_two_mul_integral hab hφt_int hftc
    hφ4_meas hφ4_eq (hφ4L2_ab.inner hφt2_ab).1 ht
  have hφ2 := (isL2On_iterDeriv_cont (by omega : 2 ≤ 3) hφ_cont).mono ht.2
  have hφ3 := (isL2On_iterDeriv_cont le_rfl hφ_cont).mono ht.2
  have hφt1 := (isL2On_iterDeriv_sq (by omega : 1 ≤ 2) hφt_m hφt_sq).mono ht.2
  have hφt2 := hφt2_ab.mono ht.2
  have hφ4L2 := hφ4L2_ab.mono ht.2
  have hGL2 : IsL2On a t G := IsL2On.mono ht.2 ⟨hG_meas, hG_sq⟩
  have hD_t : IntegrableOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (φ_t s)‖ ^ 2 +
      α * ‖wkpIterDeriv1D 2 2 le_rfl (φ_t s)‖ ^ 2 +
      β * ‖wkpIterDeriv1D 3 3 le_rfl (φ s)‖ ^ 2 +
      γ * ‖wkpIterDeriv1D 4 4 le_rfl (φ4 s)‖ ^ 2) (Set.Ioc a t) volume :=
    ((hφt1.2.add (hφt2.2.const_mul α)).add (hφ3.2.const_mul β)).add (hφ4L2.2.const_mul γ)
  have hpt := (ae_restrict_of_ae_restrict_of_subset hsub_oc hφ4_eq).and
    (ae_restrict_of_ae_restrict_of_subset hsub_oc hpde) |>.mono fun s ⟨hs4, hspde⟩ ↦
      pp_spatial_pair_two (φ s) (φ_t s) (φ4 s) (G s) hs4 hspde
  have hRHS_int : ∫ s in Set.Ioc a t, (δ * (∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl (φ_t s) x *
        wkpIterDeriv1D 3 3 le_rfl (φ s) x) +
      ∫ x : ℝ, (wkpIterDeriv1D 4 4 le_rfl (φ4 s) x - wkpIterDeriv1D 2 2 le_rfl (φ_t s) x) * G s x) =
      δ * (∫ s in Set.Ioc a t, ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl (φ_t s) x *
          wkpIterDeriv1D 3 3 le_rfl (φ s) x) +
        ∫ s in Set.Ioc a t, ∫ x : ℝ,
          (wkpIterDeriv1D 4 4 le_rfl (φ4 s) x - wkpIterDeriv1D 2 2 le_rfl (φ_t s) x) * G s x := by
    rw [integral_add ((hφt2.inner hφ3).2.const_mul δ) (hφ4L2.sub_inner hφt2 hGL2),
      integral_const_mul]
  have hint_eq := ((integral_add_const_mul_add (β + 1) (-(α + γ)) (hφ2.inner hφt2).2
    (hφ4L2.inner hφt2).2 hD_t).symm.trans (integral_congr_ae hpt)).trans hRHS_int
  simp_rw [← intervalIntegral.integral_of_le ht.1] at hint_eq
  have h2' : (∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 2 3 (by omega) (φ s) x *
        wkpIterDeriv1D 2 2 le_rfl (φ_t s) x) =
      (1 / 2 : ℝ) * (‖wkpIterDeriv1D 2 3 (by omega) (φ t)‖ ^ 2 -
        ‖wkpIterDeriv1D 2 3 (by omega) (φ a)‖ ^ 2) := by linarith
  have h3' : (∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl (φ4 s) x *
        wkpIterDeriv1D 2 2 le_rfl (φ_t s) x) =
      -(1 / 2 : ℝ) * (‖wkpIterDeriv1D 3 3 le_rfl (φ t)‖ ^ 2 -
        ‖wkpIterDeriv1D 3 3 le_rfl (φ a)‖ ^ 2) := by linarith
  rw [h2', h3'] at hint_eq; linarith

private lemma pp_energy_identity_two_deg_cutoff {α β : ℝ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 1}
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφt_int : IntervalIntegrable φ_t volume a b)
    (hφt_sq : IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc a b) volume)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)))
    (hG_sq : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioc a b) volume)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hpde : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ s) x) =ᵐ[volume] wkpValue1D 1 (G s))
    {t : ℝ} (ht : t ∈ Set.Icc a b) (R : ℝ) :
    ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (wkpFreqCutoff1D 3 0 R (φ t))‖ ^ 2 +
        (α / 2 : ℝ) * ‖wkpIterDeriv1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ t))‖ ^ 2 +
        (∫ s in a..t, ‖wkpIterDeriv1D 1 2 (by omega) (wkpFreqCutoff1D 2 0 R (φ_t s))‖ ^ 2) +
        α * (∫ s in a..t, ‖wkpIterDeriv1D 2 2 le_rfl (wkpFreqCutoff1D 2 0 R (φ_t s))‖ ^ 2) +
        β * (∫ s in a..t, ‖wkpIterDeriv1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ s))‖ ^ 2) =
      ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (wkpFreqCutoff1D 3 0 R (φ a))‖ ^ 2 +
        (α / 2 : ℝ) * ‖wkpIterDeriv1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ a))‖ ^ 2 -
        (∫ s in a..t, ∫ x : ℝ,
          wkpIterDeriv1D 2 2 le_rfl (wkpFreqCutoff1D 2 0 R (φ_t s)) x *
            wkpValue1D 1 (wkpFreqCutoff1D 1 0 R (G s)) x) -
        ∫ s in a..t, ∫ x : ℝ,
          wkpIterDeriv1D 3 3 le_rfl (wkpFreqCutoff1D 3 0 R (φ s)) x *
            wkpIterDeriv1D 1 1 le_rfl (wkpFreqCutoff1D 1 0 R (G s)) x := by
  let φR : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3 := fun s ↦ wkpFreqCutoff1D 3 0 R (φ s)
  let φtR : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 := fun s ↦ wkpFreqCutoff1D 2 0 R (φ_t s)
  let φ4R : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 4 := fun s ↦ wkpFreqCutoff1D 3 1 R (φ s)
  let GRw : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 1 := fun s ↦ wkpFreqCutoff1D 1 0 R (G s)
  have hφR_cont : ContinuousOn φR (Set.Icc a b) :=
    (wkpFreqCutoff1D 3 0 R).continuous.comp_continuousOn hφ_cont
  have hφ4R_cont : ContinuousOn φ4R (Set.Icc a b) :=
    (wkpFreqCutoff1D 3 1 R).continuous.comp_continuousOn hφ_cont
  have hφtR_int : IntervalIntegrable φtR volume a b := by
    rw [intervalIntegrable_iff] at hφt_int ⊢; exact (wkpFreqCutoff1D 2 0 R).integrable_comp hφt_int
  have hφtR_m := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hφtR_int).aestronglyMeasurable
  have hφtR_sq : IntegrableOn (fun s ↦ ‖φtR s‖ ^ 2) (Set.Ioc a b) volume :=
    hφt_sq.mono' (hφtR_m.norm.pow 2) (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_wkpFreqCutoff1D_self_le 2 R (φ_t s)) 2)
  have hφ4R_L2 := isL2On_iterDeriv_cont (k := 4) (j := 4) le_rfl hφ4R_cont
  have hGRw_m : AEStronglyMeasurable GRw (volume.restrict (Set.Ioc a b)) :=
    (wkpFreqCutoff1D 1 0 R).continuous.comp_aestronglyMeasurable hG_meas
  have hGRw_sq : IntegrableOn (fun s ↦ ‖GRw s‖ ^ 2) (Set.Ioc a b) volume :=
    hG_sq.mono' (hGRw_m.norm.pow 2) (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_wkpFreqCutoff1D_self_le 1 R (G s)) 2)
  have hGR0 := isL2On_value_sq hGRw_m hGRw_sq
  have hftcR : ∀ s ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φR s) - wkpLowerOrder1D 2 3 (by omega) (φR a) =
        ∫ r in a..s, φtR r := fun s hs ↦ by
    have hlow (w : Wkp (volume : Measure ℝ) ⊤ 2 3) :=
      wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 2) (m₁ := 0) (k₂ := 3) (m₂ := 0)
        (by omega) (by omega) R w
    dsimp only [φR, φtR]
    rw [hlow (φ s), hlow (φ a), ← map_sub, hftc s hs,
      (wkpFreqCutoff1D 2 0 R).intervalIntegral_comp_comm (hφt_int.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hs.2))]
  have hφ4R_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      wkpLowerOrder1D 3 4 (by omega) (φ4R s) = φR s :=
    Eventually.of_forall fun s ↦ by
      have h := wkpLowerOrder1D_wkpFreqCutoff1D (k₁ := 3) (m₁ := 0) (k₂ := 3) (m₂ := 1)
        le_rfl (by omega) R (φ s)
      rw [wkpLowerOrder1D_self] at h; exact h
  have hpdeR : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φtR s) x - α * wkpIterDeriv1D 2 2 le_rfl (φtR s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φR s) x +
          (0 : ℝ) * wkpIterDeriv1D 3 3 le_rfl (φR s) x +
          (0 : ℝ) * wkpIterDeriv1D 4 4 le_rfl (φ4R s) x) =ᵐ[volume] wkpValue1D 1 (GRw s) :=
    hpde.mono fun s hs ↦ (ae_eq_wkpFreqCutoff1D_pde_deg hs R).mono fun _ hx ↦ by simpa using hx
  have hmain := pp_energy_identity_two (δ := 0) (γ := 0) hab hφR_cont hφtR_int hφtR_sq
    hφ4R_L2.1 hφ4R_L2.2 hGR0.1 hGR0.2 hftcR hφ4R_eq hpdeR ht
  simp only [add_zero, zero_mul] at hmain
  have hφt1 := (isL2On_iterDeriv_sq (by omega : 1 ≤ 2) hφtR_m hφtR_sq).mono ht.2
  have hφt2 := (isL2On_iterDeriv_sq le_rfl hφtR_m hφtR_sq).mono ht.2
  have hφ3 := (isL2On_iterDeriv_cont le_rfl hφR_cont).mono ht.2
  have hGR1 := (isL2On_iterDeriv_sq le_rfl hGRw_m hGRw_sq).mono ht.2
  have hD_split := intervalIntegral_add_const_mul_add α β
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hφt1.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hφt2.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hφ3.2)
  have hT1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hφt2.inner (hGR0.mono ht.2)).2
  have hT2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hφ3.inner hGR1).2
  have hGR_split : ∫ s in a..t, ∫ x : ℝ,
        (wkpIterDeriv1D 4 4 le_rfl (φ4R s) x - wkpIterDeriv1D 2 2 le_rfl (φtR s) x) *
          wkpValue1D 1 (GRw s) x =
      -(∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl (φtR s) x * wkpValue1D 1 (GRw s) x) -
        ∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 3 3 le_rfl (φR s) x *
          wkpIterDeriv1D 1 1 le_rfl (GRw s) x := by
    rw [← intervalIntegral_neg_sub_eq hT1 hT2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hsplit : ∫ x : ℝ, (wkpIterDeriv1D 4 4 le_rfl (φ4R s) x -
          wkpIterDeriv1D 2 2 le_rfl (φtR s) x) * wkpValue1D 1 (GRw s) x =
        (∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl (φ4R s) x * wkpValue1D 1 (GRw s) x) -
          ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl (φtR s) x * wkpValue1D 1 (GRw s) x := by
      rw [← integral_sub
        (integrable_mul_lp (wkpIterDeriv1D 4 4 le_rfl (φ4R s)) (wkpValue1D 1 (GRw s)))
        (integrable_mul_lp (wkpIterDeriv1D 2 2 le_rfl (φtR s)) (wkpValue1D 1 (GRw s)))]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hibp : ∫ x : ℝ, wkpIterDeriv1D 4 4 le_rfl (φ4R s) x * wkpValue1D 1 (GRw s) x =
        - ∫ x : ℝ, wkpIterDeriv1D 3 3 le_rfl (φR s) x * wkpIterDeriv1D 1 1 le_rfl (GRw s) x := by
      have hstep := integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 0) (k₁ := 1) (m := 3) (k₂ := 4)
        le_rfl le_rfl (GRw s) (φ4R s)
      rw [wkpIterDeriv1D_zero, wkpIterDeriv1D_wkpFreqCutoff1D 3 3 1 le_rfl R (φ s)] at hstep
      rw [integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _), hstep]
      congr 1; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [hsplit, hibp]; ring
  rw [hD_split, hGR_split] at hmain; linarith

/-- **Canonical multiplier energy identity (iii) in the degenerate `γ = δ = 0` regime**
(requiring NO `W^{4,2}` regularity on `φ`, only `G ∈ L²(a, b; W^{1,2})`):
`((β + 1)/2) ‖∂_x² φ(t)‖² + (α/2) ‖∂_x³ φ(t)‖²
  + ∫_a^t (‖∂_x φ_t‖² + α ‖∂_x² φ_t‖² + β ‖∂_x³ φ‖²)
= ((β + 1)/2) ‖∂_x² φ(a)‖² + (α/2) ‖∂_x³ φ(a)‖²
  - ∫_a^t ∫_ℝ ((∂_x² φ_t) G + (∂_x³ φ)(∂_x G))`. -/
theorem pp_energy_identity_two_deg {α β : ℝ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 3} {φ_t : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {G : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 1}
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφt_int : IntervalIntegrable φ_t volume a b)
    (hφt_sq : IntegrableOn (fun s ↦ ‖φ_t s‖ ^ 2) (Set.Ioc a b) volume)
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)))
    (hG_sq : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioc a b) volume)
    (hftc : ∀ t ∈ Set.Icc a b,
      wkpLowerOrder1D 2 3 (by omega) (φ t) - wkpLowerOrder1D 2 3 (by omega) (φ a) =
        ∫ s in a..t, φ_t s)
    (hpde : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (fun x : ℝ ↦
        wkpValue1D 2 (φ_t s) x - α * wkpIterDeriv1D 2 2 le_rfl (φ_t s) x -
          β * wkpIterDeriv1D 2 3 (by omega) (φ s) x) =ᵐ[volume] wkpValue1D 1 (G s))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (φ t)‖ ^ 2 +
        (α / 2 : ℝ) * ‖wkpIterDeriv1D 3 3 le_rfl (φ t)‖ ^ 2 +
        ∫ s in a..t, (‖wkpIterDeriv1D 1 2 (by omega) (φ_t s)‖ ^ 2 +
          α * ‖wkpIterDeriv1D 2 2 le_rfl (φ_t s)‖ ^ 2 +
          β * ‖wkpIterDeriv1D 3 3 le_rfl (φ s)‖ ^ 2) =
      ((β + 1) / 2 : ℝ) * ‖wkpIterDeriv1D 2 3 (by omega) (φ a)‖ ^ 2 +
        (α / 2 : ℝ) * ‖wkpIterDeriv1D 3 3 le_rfl (φ a)‖ ^ 2 -
        ∫ s in a..t, ∫ x : ℝ,
          (wkpIterDeriv1D 2 2 le_rfl (φ_t s) x * wkpValue1D 1 (G s) x +
            wkpIterDeriv1D 3 3 le_rfl (φ s) x * wkpIterDeriv1D 1 1 le_rfl (G s) x) := by
  have hφt_m := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hφt_int).aestronglyMeasurable
  have hφ3 := (isL2On_iterDeriv_cont le_rfl hφ_cont).mono ht.2
  have hφt1 := (isL2On_iterDeriv_sq (by omega : 1 ≤ 2) hφt_m hφt_sq).mono ht.2
  have hφt2 := (isL2On_iterDeriv_sq le_rfl hφt_m hφt_sq).mono ht.2
  have hG0 := (isL2On_iterDeriv_sq (by omega : 0 ≤ 1) hG_meas hG_sq).mono ht.2
  have hG0v := (isL2On_value_sq hG_meas hG_sq).mono ht.2
  have hG1 := (isL2On_iterDeriv_sq le_rfl hG_meas hG_sq).mono ht.2
  have hLim_n (j k : ℕ) (hjk : j ≤ k) (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :=
    ((tendsto_wkpIterDeriv1D_wkpFreqCutoff1D j k 0 hjk u).norm).pow 2
  have hLim_sq {k j : ℕ} (hjk : j ≤ k) (u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k)
      (hu : IsL2On a t (fun s ↦ wkpIterDeriv1D j k hjk (u s))) :
      Tendsto (fun R : ℝ ↦ ∫ s in a..t, ‖wkpIterDeriv1D j k hjk (wkpFreqCutoff1D k 0 R (u s))‖ ^ 2)
        atTop (𝓝 (∫ s in a..t, ‖wkpIterDeriv1D j k hjk (u s)‖ ^ 2)) := by
    simpa only [integral_sq_eq_norm_sq] using
      tendsto_intervalIntegral_inner_wkpFreqCutoff1D ht.1 hjk hjk hu.1 hu.1 (hu.inner hu).1
  have hR3 := tendsto_intervalIntegral_inner_wkpFreqCutoff1D ht.1 (k₁ := 2) (k₂ := 1)
    (j₁ := 2) (j₂ := 0) le_rfl (by omega) hφt2.1 hG0.1 (hφt2.inner hG0).1
  have hR4 := tendsto_intervalIntegral_inner_wkpFreqCutoff1D ht.1 (k₁ := 3) (k₂ := 1)
    (j₁ := 3) (j₂ := 1) le_rfl le_rfl hφ3.1 hG1.1 (hφ3.inner hG1).1
  simp only [wkpIterDeriv1D_zero] at hR3
  have hLHS := (((((hLim_n 2 3 (by omega) (φ t)).const_mul ((β + 1) / 2)).add
      ((hLim_n 3 3 le_rfl (φ t)).const_mul (α / 2))).add
      (hLim_sq (by omega : 1 ≤ 2) φ_t hφt1)).add
      ((hLim_sq le_rfl φ_t hφt2).const_mul α)).add
      ((hLim_sq le_rfl φ hφ3).const_mul β)
  have hRHS := ((((hLim_n 2 3 (by omega) (φ a)).const_mul ((β + 1) / 2)).add
      ((hLim_n 3 3 le_rfl (φ a)).const_mul (α / 2))).sub hR3).sub hR4
  have heq_lim := tendsto_nhds_unique
    (hLHS.congr (pp_energy_identity_two_deg_cutoff hab hφ_cont hφt_int hφt_sq hG_meas hG_sq
      hftc hpde ht)) hRHS
  have hD_comb := intervalIntegral_add_const_mul_add α β
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hφt1.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hφt2.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hφ3.2)
  have hG_comb : ∫ s in a..t, ∫ x : ℝ,
        (wkpIterDeriv1D 2 2 le_rfl (φ_t s) x * wkpValue1D 1 (G s) x +
          wkpIterDeriv1D 3 3 le_rfl (φ s) x * wkpIterDeriv1D 1 1 le_rfl (G s) x) =
      (∫ s in a..t, ∫ x : ℝ, wkpIterDeriv1D 2 2 le_rfl (φ_t s) x * wkpValue1D 1 (G s) x) +
        ∫ s in a..t, ∫ x : ℝ,
          wkpIterDeriv1D 3 3 le_rfl (φ s) x * wkpIterDeriv1D 1 1 le_rfl (G s) x := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hφt2.inner hG0v).2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hφ3.inner hG1).2)]
    exact intervalIntegral.integral_congr fun s _ ↦
      integral_add (integrable_mul_lp (wkpIterDeriv1D 2 2 le_rfl (φ_t s)) (wkpValue1D 1 (G s)))
        (integrable_mul_lp (wkpIterDeriv1D 3 3 le_rfl (φ s)) (wkpIterDeriv1D 1 1 le_rfl (G s)))
  rw [hD_comb, hG_comb]; linarith

/-! ### 4. Integral Gronwall Inequality -/

/-- **Integral Gronwall inequality for energy-dissipation estimates**:
if `E, D, g : ℝ → ℝ` satisfy `0 ≤ D` and `0 ≤ g` on `[a, b]`, with `E` continuous on `[a, b]`
and `g` interval-integrable on `a..b`, and
`E t + ∫ s in a..t, D s ≤ E a + C₁ + ∫ s in a..t, g s * (1 + E s)` for all `t ∈ [a, b]`,
then for all `t ∈ [a, b]`:
`E t + ∫ s in a..t, D s ≤ (E a + C₁ + ∫ s in a..t, g s) * Real.exp (∫ s in a..t, g s)`. -/
theorem energy_gronwall_le {a b C₁ : ℝ} (hab : a ≤ b) {E D g : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Set.Icc a b))
    (hD_nn : ∀ s ∈ Set.Icc a b, 0 ≤ D s)
    (hg_nn : ∀ s ∈ Set.Icc a b, 0 ≤ g s)
    (hg_int : IntervalIntegrable g volume a b)
    (hineq : ∀ t ∈ Set.Icc a b,
      E t + ∫ s in a..t, D s ≤ E a + C₁ + ∫ s in a..t, g s * (1 + E s))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    E t + ∫ s in a..t, D s ≤ (E a + C₁ + ∫ s in a..t, g s) * Real.exp (∫ s in a..t, g s) := by
  have hg_at : IntervalIntegrable g volume a t := hg_int.mono_set (by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
  have hgE_at : IntervalIntegrable (fun s ↦ g s * E s) volume a t :=
    hg_at.mul_continuousOn (by
      rw [Set.uIcc_of_le ht.1]; exact hE_cont.mono (Set.Icc_subset_Icc_right ht.2))
  let A : ℝ := E a + C₁ + ∫ s in a..t, g s
  let G : ℝ → ℝ := fun r ↦ ∫ s in a..r, g s
  let Y : ℝ → ℝ := fun r ↦ ∫ s in a..r, g s * E s
  let Z : ℝ → ℝ := fun r ↦ Real.exp (-G r) * (A + Y r)
  have hZ_ac : AbsolutelyContinuousOnInterval Z a t :=
    ((hg_at.absolutelyContinuousOnInterval_intervalIntegral
        Set.left_mem_uIcc).neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).mul
      ((LipschitzWith.const A).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hgE_at.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc))
  have hZ_deriv : ∀ᵐ r, r ∈ Set.uIoc a t →
      HasDerivAt Z (Real.exp (-G r) * (g r * (E r - (A + Y r)))) r := by
    filter_upwards [hg_at.ae_hasDerivAt_integral, hgE_at.ae_hasDerivAt_integral]
      with r hGr hYr hmem
    convert (hGr (Set.uIoc_subset_uIcc hmem) a Set.left_mem_uIcc).neg.exp.mul
      ((hYr (Set.uIoc_subset_uIcc hmem) a Set.left_mem_uIcc).const_add A) using 1
    simp only [Pi.neg_apply]; ring
  have hZ_nonpos : ∀ r ∈ Set.Ioc a t, Real.exp (-G r) * (g r * (E r - (A + Y r))) ≤ 0 := by
    intro r hmem
    have hr_ab : r ∈ Set.Icc a b := ⟨hmem.1.le, hmem.2.trans ht.2⟩
    have hDr_nn : 0 ≤ ∫ s in a..r, D s :=
      intervalIntegral.integral_nonneg hmem.1.le fun s hs ↦
        hD_nn s ⟨hs.1, hs.2.trans (hmem.2.trans ht.2)⟩
    have har_g : IntervalIntegrable g volume a r := hg_at.mono_set (by
      rw [Set.uIcc_of_le hmem.1.le, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right hmem.2)
    have hrt_g : IntervalIntegrable g volume r t := hg_at.mono_set (by
      rw [Set.uIcc_of_le hmem.2, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_left hmem.1.le)
    have hGr_le : ∫ s in a..r, g s ≤ ∫ s in a..t, g s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals har_g hrt_g]
      have htail : 0 ≤ ∫ s in r..t, g s := intervalIntegral.integral_nonneg hmem.2 fun s hs ↦
        hg_nn s ⟨hmem.1.le.trans hs.1, hs.2.trans ht.2⟩
      linarith
    have hsplit : ∫ s in a..r, g s * (1 + E s) = G r + Y r := by
      rw [show (fun s ↦ g s * (1 + E s)) = fun s ↦ g s + g s * E s by ext s; ring,
        intervalIntegral.integral_add har_g (hgE_at.mono_set (by
          rw [Set.uIcc_of_le hmem.1.le, Set.uIcc_of_le ht.1]
          exact Set.Icc_subset_Icc_right hmem.2))]
    have hEr_le : E r ≤ A + Y r := by
      have hi := hineq r hr_ab; rw [hsplit] at hi; dsimp only [A, G] at hGr_le ⊢; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (hg_nn r hr_ab) (sub_nonpos.mpr hEr_le))
  have hftcZ := hZ_ac.integral_eq_sub_of_ae_hasDerivAt hZ_deriv
  have hint_nonpos : ∫ r in a..t, Real.exp (-G r) * (g r * (E r - (A + Y r))) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hZ_nonpos)
  have hZt_le : Z t ≤ A := by
    have hZa : Z a = A := by simp [Z, G, Y]
    linarith
  have hAY_le : A + Y t ≤ A * Real.exp (G t) := by
    have hmul := mul_le_mul_of_nonneg_left hZt_le (Real.exp_pos (G t)).le
    have hcancel : Real.exp (G t) * Z t = A + Y t := by
      dsimp only [Z]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hsplit_t : ∫ s in a..t, g s * (1 + E s) = G t + Y t := by
    rw [show (fun s ↦ g s * (1 + E s)) = fun s ↦ g s + g s * E s by ext s; ring,
      intervalIntegral.integral_add hg_at hgE_at]
  have hi_t := hineq t ht
  rw [hsplit_t] at hi_t; dsimp only [A, G] at hAY_le hi_t ⊢; linarith

end TauCeti
