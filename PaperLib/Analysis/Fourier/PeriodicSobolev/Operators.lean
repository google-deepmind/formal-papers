module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Periodic Sobolev Spaces on Scaled Tori: Operators, Zero-Mean Subspaces, and Multipliers

This module develops general real even Fourier multipliers, spectral differential operators
($\nabla$, $\Delta$, $(-\Delta)^{-1}$), zero-mean closed Hilbert subspaces
$\dot{H}^m_{\mathrm{per}}([0, L]^d)$, the orthogonal fluctuation projection $P_0$, Poincaré
inequality, elliptic multiplier isomorphisms, and elliptic regularity bounds on
`UnitAddTorus.PeriodicSobolev d L m` ($H^m_{\mathrm{per}}([0, L]^d)$).

## Main declarations

* `UnitAddTorus.periodicMultiplierCLM`, `UnitAddTorus.torusCosCoeff_periodicMultiplierCLM`,
  `UnitAddTorus.torusSinCoeff_periodicMultiplierCLM`, `UnitAddTorus.norm_periodicMultiplierCLM_le`,
  `UnitAddTorus.inner_toL2_periodicMultiplierCLM_symm`,
  `UnitAddTorus.inner_toL2_periodicMultiplierCLM_nonneg`,
  `UnitAddTorus.periodicMultiplierCLM_comp`:
  general real even Fourier multipliers $H^{m+2s}_{\mathrm{per}} \to H^m_{\mathrm{per}}$ of order
  $2s$ with symmetry, positivity, and composition laws.
* `UnitAddTorus.periodicGradEnergy`, `UnitAddTorus.periodicGradInner`,
  `UnitAddTorus.periodicLaplacianL`,
  `UnitAddTorus.inner_neg_periodicLaplacianL_eq_periodicGradInner`:
  spectral gradient Dirichlet form, periodic Laplacian $\Delta : H^{m+2}_{\mathrm{per}} \to
  H^m_{\mathrm{per}}$, and the integration-by-parts identity
  $\langle -\Delta u, v \rangle_{L^2} = \langle \nabla u, \nabla v \rangle_{L^2}$.
* `UnitAddTorus.periodicMean`, `UnitAddTorus.IsPeriodicZeroMean`,
  `UnitAddTorus.periodicFluctProjL2`, `UnitAddTorus.periodicFluctProj`,
  `UnitAddTorus.periodicZeroMeanSubspace`, `UnitAddTorus.periodicPoincare_le`,
  `UnitAddTorus.periodicInvNegLaplacian`, `UnitAddTorus.periodicHMinusOneInner`:
  spatial mean, zero-mean closed Hilbert subspace $\dot{H}^m_{\mathrm{per}}([0, L]^d)$, orthogonal
  fluctuation projection $P_0$, Poincaré inequality, inverse negative Laplacian
  $(-\Delta)^{-1} : H^m_{\mathrm{per}} \to H^{m+2}_{\mathrm{per}}$, and the $H^{-1}$ inner
  product.
* `UnitAddTorus.periodicMultiplierCLE`, `UnitAddTorus.periodicZeroMeanMultiplierCLE`,
  `UnitAddTorus.norm_le_of_periodicLaplacianL`, `UnitAddTorus.norm_le_of_shiftedBiharmonic`:
  elliptic multiplier isomorphisms on $H^m_{\mathrm{per}}$ and $\dot{H}^m_{\mathrm{per}}$,
  elliptic regularity for $\Delta$, and non-resonant coercivity for $(\Delta + I)^2$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. General Real Even Fourier Multipliers on `PeriodicSobolev` -/

section Multipliers

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Internal unified constructor for bounded real even Fourier multipliers between arbitrary orders
`m₁` and `m₂`. -/
private def mkSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂ :=
  have hterm (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
      (1 + periodicFreqSq L k) ^ m₂ *
          ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2) ≤
        C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      (1 + periodicFreqSq L k) ^ m₂ *
          ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2)
          = (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      _ ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (hBound k) hcs
      _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
  have hsum_u (u : PeriodicSobolev d L m₁) :
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ m₂ *
          ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m₂ k).le (by positivity))
      (hterm u) (((memPeriodicSobolev_iff L m₁ u.val).1 u.mem).mul_left (C ^ 2))
  let f : PeriodicSobolev d L m₁ → PeriodicSobolev d L m₂ := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ σ k * torusCosCoeff u.val k)
      (fun k ↦ σ k * torusSinCoeff u.val k)
      (fun k ↦ by rw [hEven k, torusCosCoeff_neg])
      (fun k ↦ by rw [hEven k, torusSinCoeff_neg, mul_neg])
      (hsum_u u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, mul_add]
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusSinCoeff_add_periodic hL.out, mul_add]
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, torusCosCoeff_smul_periodic hL.out]
          ring
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, torusSinCoeff_smul_periodic hL.out]
          ring }
    C fun u ↦ by
      change ‖f u‖ ≤ C * ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        have hhs := (PeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2)
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq (f u)) hhs
        simp only [f, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
        calc
          L ^ d * (1 + periodicFreqSq L k) ^ m₂ *
              ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2)
              = L ^ d * ((1 + periodicFreqSq L k) ^ m₂ *
                  ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2)) := by
                ring
          _ ≤ L ^ d * (C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
              mul_le_mul_of_nonneg_left (hterm u k) hLd
          _ = C ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ m₁ *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
      nlinarith [norm_nonneg (f u), mul_nonneg hC0 (norm_nonneg u)]

private theorem torusCosCoeff_mkSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
    torusCosCoeff (mkSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u).val k =
      σ k * torusCosCoeff u.val k := by
  unfold mkSpectralCLM
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_mkSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
    torusSinCoeff (mkSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u).val k =
      σ k * torusSinCoeff u.val k := by
  unfold mkSpectralCLM
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- General real even Fourier multiplier of order `2 * s` mapping
`PeriodicSobolev d L (m + 2 * s) →L[ℝ] PeriodicSobolev d L m`, multiplying both cosine and sine
Fourier coefficients of wavevector `k` by `σ k`. -/
def periodicMultiplierCLM {m s : ℕ} (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k)
    (hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s) :
    PeriodicSobolev d L (m + 2 * s) →L[ℝ] PeriodicSobolev d L m :=
  let C : ℝ := max (Classical.choose hGrowth) 0
  mkSpectralCLM σ hEven (le_max_right _ _) fun k ↦ by
    have hC : |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s :=
      (Classical.choose_spec hGrowth k).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (one_add_periodicFreqSq_pow_pos L s k).le)
    have hσ2 : σ k ^ 2 ≤ C ^ 2 * ((1 + periodicFreqSq L k) ^ s) ^ 2 := by
      rw [← sq_abs (σ k), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hC 2
    have hpow : (1 + periodicFreqSq L k) ^ (m + 2 * s) =
        (1 + periodicFreqSq L k) ^ m * ((1 + periodicFreqSq L k) ^ s) ^ 2 := by
      rw [pow_add, mul_comm 2 s, pow_mul]
    rw [hpow]
    have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
    calc
      (1 + periodicFreqSq L k) ^ m * σ k ^ 2
          ≤ (1 + periodicFreqSq L k) ^ m * (C ^ 2 * ((1 + periodicFreqSq L k) ^ s) ^ 2) :=
        mul_le_mul_of_nonneg_left hσ2 hw
      _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m * ((1 + periodicFreqSq L k) ^ s) ^ 2) := by ring

/-- Cosine Fourier coefficients of `periodicMultiplierCLM`. -/
@[simp]
theorem torusCosCoeff_periodicMultiplierCLM {m s : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u : PeriodicSobolev d L (m + 2 * s)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicMultiplierCLM (d := d) (L := L) (m := m) σ hEven hGrowth u).val k =
      σ k * torusCosCoeff u.val k := by
  unfold periodicMultiplierCLM
  exact torusCosCoeff_mkSpectralCLM _ _ _ _ u k

/-- Sine Fourier coefficients of `periodicMultiplierCLM`. -/
@[simp]
theorem torusSinCoeff_periodicMultiplierCLM {m s : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u : PeriodicSobolev d L (m + 2 * s)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicMultiplierCLM (d := d) (L := L) (m := m) σ hEven hGrowth u).val k =
      σ k * torusSinCoeff u.val k := by
  unfold periodicMultiplierCLM
  exact torusSinCoeff_mkSpectralCLM _ _ _ _ u k

/-- Explicit norm bound for `periodicMultiplierCLM` from an explicit symbol bound `C ≥ 0`. -/
theorem norm_periodicMultiplierCLM_le {m s : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u : PeriodicSobolev d L (m + 2 * s)) :
    ‖periodicMultiplierCLM (d := d) (L := L) (m := m) σ hEven hGrowth u‖ ≤ C * ‖u‖ := by
  have hsq : ‖periodicMultiplierCLM (d := d) (L := L) (m := m) σ hEven hGrowth u‖ ^ 2 ≤
      (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    have hhs := (PeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2)
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _) hhs
    rw [torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM]
    have hσ2 : σ k ^ 2 ≤ C ^ 2 * ((1 + periodicFreqSq L k) ^ s) ^ 2 := by
      rw [← sq_abs (σ k), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2
    have hpow : (1 + periodicFreqSq L k) ^ (m + 2 * s) =
        (1 + periodicFreqSq L k) ^ m * ((1 + periodicFreqSq L k) ^ s) ^ 2 := by
      rw [pow_add, mul_comm 2 s, pow_mul]
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      L ^ d * (1 + periodicFreqSq L k) ^ m *
          ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2)
          = L ^ d * (1 + periodicFreqSq L k) ^ m * σ k ^ 2 *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      _ ≤ L ^ d * (1 + periodicFreqSq L k) ^ m * (C ^ 2 * ((1 + periodicFreqSq L k) ^ s) ^ 2) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 (mul_nonneg hLd hw)) hcs
      _ = C ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ (m + 2 * s) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by rw [hpow]; ring
  nlinarith [norm_nonneg (periodicMultiplierCLM (d := d) (L := L) (m := m) σ hEven hGrowth u),
    mul_nonneg hC0 (norm_nonneg u)]

/-- `L²`-symmetry of a real even Fourier multiplier. -/
theorem inner_toL2_periodicMultiplierCLM_symm {s : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s)
    (u v : PeriodicSobolev d L (0 + 2 * s)) :
    ⟪PeriodicSobolev.toL2 (periodicMultiplierCLM (d := d) (L := L) (m := 0) σ hEven hGrowth u),
        PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 u,
        PeriodicSobolev.toL2
          (periodicMultiplierCLM (d := d) (L := L) (m := 0) σ hEven hGrowth v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out
    (periodicMultiplierCLM (d := d) (L := L) (m := 0) σ hEven hGrowth u).val v.val
  have h2 := hasSum_inner_periodicBoxMeasure hL.out u.val
    (periodicMultiplierCLM (d := d) (L := L) (m := 0) σ hEven hGrowth v).val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM]
  ring

/-- `L²`-positivity of a real even Fourier multiplier with nonnegative symbol. -/
theorem inner_toL2_periodicMultiplierCLM_nonneg {s : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s)
    (hNonneg : ∀ k, 0 ≤ σ k) (u : PeriodicSobolev d L (0 + 2 * s)) :
    0 ≤ ⟪PeriodicSobolev.toL2
        (periodicMultiplierCLM (d := d) (L := L) (m := 0) σ hEven hGrowth u),
      PeriodicSobolev.toL2 u⟫_ℝ := by
  have h1 := hasSum_inner_periodicBoxMeasure hL.out
    (periodicMultiplierCLM (d := d) (L := L) (m := 0) σ hEven hGrowth u).val u.val
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, ← h1.tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  rw [torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM]
  have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
  have hσ : 0 ≤ σ k := hNonneg k
  have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
  calc
    0 ≤ L ^ d * σ k * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
      mul_nonneg (mul_nonneg hLd hσ) hcs
    _ = L ^ d * (σ k * torusCosCoeff u.val k * torusCosCoeff u.val k +
          σ k * torusSinCoeff u.val k * torusSinCoeff u.val k) := by ring

/-- Composition of two real even Fourier multipliers multiplies their symbols. -/
theorem periodicMultiplierCLM_comp {m s₁ s₂ : ℕ}
    (σ₁ σ₂ : (Fin d → ℤ) → ℝ)
    (hEven₁ : ∀ k, σ₁ (-k) = σ₁ k) (hEven₂ : ∀ k, σ₂ (-k) = σ₂ k)
    (hGrowth₁ : ∃ C, ∀ k, |σ₁ k| ≤ C * (1 + periodicFreqSq L k) ^ s₁)
    (hGrowth₂ : ∃ C, ∀ k, |σ₂ k| ≤ C * (1 + periodicFreqSq L k) ^ s₂)
    (hGrowth₁₂ : ∃ C, ∀ k, |σ₁ k * σ₂ k| ≤ C * (1 + periodicFreqSq L k) ^ (s₁ + s₂))
    (u : PeriodicSobolev d L ((m + 2 * s₁) + 2 * s₂)) :
    periodicMultiplierCLM (d := d) (L := L) (m := m) σ₁ hEven₁ hGrowth₁
        (periodicMultiplierCLM (d := d) (L := L) (m := m + 2 * s₁) σ₂ hEven₂ hGrowth₂ u) =
      periodicMultiplierCLM (d := d) (L := L) (m := m) (fun k ↦ σ₁ k * σ₂ k)
        (fun k ↦ by rw [hEven₁ k, hEven₂ k]) hGrowth₁₂
        (PeriodicSobolev.toLower (by omega) u) := by
  apply PeriodicSobolev.ext
  have hlow : (PeriodicSobolev.toLower (m₁ := m + 2 * (s₁ + s₂)) (by omega) u).val = u.val := by
    rw [← PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_apply]
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicMultiplierCLM, torusCosCoeff_periodicMultiplierCLM,
      torusCosCoeff_periodicMultiplierCLM, hlow]
    ring
  · rw [torusSinCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM,
      torusSinCoeff_periodicMultiplierCLM, hlow]
    ring

end Multipliers

/-! ### 2. Spectral Gradient Form, Periodic Laplacian, and Integration by Parts -/

section GradientLaplacian

variable {d : ℕ} {L : ℝ}

/-- Spectral gradient inner product
`⟨∇ u, ∇ v⟩_{L²([0, L]^d)} = L^d ∑_k |2π k / L|² (c_k(u) c_k(v) + s_k(u) s_k(v))`
for `u, v ∈ PeriodicSobolev d L 1`. -/
def periodicGradInner (d : ℕ) (L : ℝ) (u v : PeriodicSobolev d L 1) : ℝ :=
  ∑' k : Fin d → ℤ,
    L ^ d * periodicFreqSq L k *
      (torusCosCoeff u.val k * torusCosCoeff v.val k +
        torusSinCoeff u.val k * torusSinCoeff v.val k)

/-- Definitional unfolding of `periodicGradInner`. -/
theorem periodicGradInner_def (u v : PeriodicSobolev d L 1) :
    periodicGradInner d L u v =
      ∑' k : Fin d → ℤ,
        L ^ d * periodicFreqSq L k *
          (torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k) := by rfl

/-- Spectral Dirichlet (gradient) energy
`∫_{[0, L]^d} |∇ u|² = L^d ∑_k |2π k / L|² (c_k(u)² + s_k(u)²)` for `u ∈ PeriodicSobolev d L 1`. -/
def periodicGradEnergy (d : ℕ) (L : ℝ) (u : PeriodicSobolev d L 1) : ℝ :=
  periodicGradInner d L u u

/-- Definitional unfolding of `periodicGradEnergy`. -/
theorem periodicGradEnergy_def (u : PeriodicSobolev d L 1) :
    periodicGradEnergy d L u =
      ∑' k : Fin d → ℤ,
        L ^ d * periodicFreqSq L k *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
  simp only [periodicGradEnergy, periodicGradInner_def, sq]

variable [hL : Fact (0 < L)]

/-- Summability of the gradient inner product series for `u, v ∈ PeriodicSobolev d L 1`. -/
theorem hasSum_periodicGradInner (u v : PeriodicSobolev d L 1) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * periodicFreqSq L k *
          (torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k))
      (periodicGradInner d L u v) := by
  have hsum : Summable fun k : Fin d → ℤ ↦
      L ^ d * periodicFreqSq L k *
        (torusCosCoeff u.val k * torusCosCoeff v.val k +
          torusSinCoeff u.val k * torusSinCoeff v.val k) := by
    have hdom : Summable fun k : Fin d → ℤ ↦
        ((L ^ d * (1 + periodicFreqSq L k) ^ 1 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) +
          (L ^ d * (1 + periodicFreqSq L k) ^ 1 *
            (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2))) / 2 :=
      ((PeriodicSobolev.hasSum_norm_sq u).summable.add
        (PeriodicSobolev.hasSum_norm_sq v).summable).div_const 2
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (pow_nonneg hL.out.le d) (periodicFreqSq_nonneg L k))]
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hfle : periodicFreqSq L k ≤ (1 + periodicFreqSq L k) ^ 1 := by rw [pow_one]; linarith
    have hcs : |torusCosCoeff u.val k * torusCosCoeff v.val k +
        torusSinCoeff u.val k * torusSinCoeff v.val k| ≤
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 +
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) / 2 := by
      have h1 : |torusCosCoeff u.val k * torusCosCoeff v.val k| ≤
          (torusCosCoeff u.val k ^ 2 + torusCosCoeff v.val k ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|torusCosCoeff u.val k| - |torusCosCoeff v.val k|),
          sq_abs (torusCosCoeff u.val k), sq_abs (torusCosCoeff v.val k)]
      have h2 : |torusSinCoeff u.val k * torusSinCoeff v.val k| ≤
          (torusSinCoeff u.val k ^ 2 + torusSinCoeff v.val k ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|torusSinCoeff u.val k| - |torusSinCoeff v.val k|),
          sq_abs (torusSinCoeff u.val k), sq_abs (torusSinCoeff v.val k)]
      exact (abs_add_le _ _).trans (by linarith)
    calc
      L ^ d * periodicFreqSq L k *
          |torusCosCoeff u.val k * torusCosCoeff v.val k +
            torusSinCoeff u.val k * torusSinCoeff v.val k|
          ≤ L ^ d * (1 + periodicFreqSq L k) ^ 1 *
              ((torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 +
                (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfle hLd) hcs (abs_nonneg _)
            (mul_nonneg hLd (one_add_periodicFreqSq_pow_pos L 1 k).le)
      _ = ((L ^ d * (1 + periodicFreqSq L k) ^ 1 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) +
          (L ^ d * (1 + periodicFreqSq L k) ^ 1 *
            (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2))) / 2 := by ring
  exact hsum.hasSum

/-- Summability of the gradient energy series for `u ∈ PeriodicSobolev d L 1`. -/
theorem hasSum_periodicGradEnergy (u : PeriodicSobolev d L 1) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * periodicFreqSq L k * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
      (periodicGradEnergy d L u) := by
  simpa only [periodicGradEnergy, sq] using hasSum_periodicGradInner u u

/-- The gradient energy is nonnegative. -/
theorem periodicGradEnergy_nonneg (u : PeriodicSobolev d L 1) : 0 ≤ periodicGradEnergy d L u := by
  rw [periodicGradEnergy_def]
  exact tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (periodicFreqSq_nonneg L k)) (by positivity)

omit hL in
/-- Symmetry of the spectral gradient inner product. -/
theorem periodicGradInner_symm (u v : PeriodicSobolev d L 1) :
    periodicGradInner d L u v = periodicGradInner d L v u := by
  simp only [periodicGradInner_def]
  exact tsum_congr fun k ↦ by ring

/-- `H^1` inner product decomposes as `L²` inner product plus gradient inner product. -/
theorem inner_one_eq_L2_add_periodicGradInner (u v : PeriodicSobolev d L 1) :
    ⟪u, v⟫_ℝ = ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ +
      periodicGradInner d L u v := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out u.val v.val
  have h2 := hasSum_periodicGradInner u v
  refine (PeriodicSobolev.hasSum_inner u v).unique ((h1.add h2).congr_fun fun k ↦ ?_)
  ring

/-- `H^1` squared norm decomposes as `‖u‖_{L²}² + ∫ |∇ u|²`. -/
theorem norm_sq_one_eq_L2_add_periodicGradEnergy (u : PeriodicSobolev d L 1) :
    ‖u‖ ^ 2 = ‖PeriodicSobolev.toL2 u‖ ^ 2 + periodicGradEnergy d L u := by
  simpa only [real_inner_self_eq_norm_sq, periodicGradEnergy] using
    inner_one_eq_L2_add_periodicGradInner u u

end GradientLaplacian

section LaplacianDef

/-- The periodic Laplacian `Δ : PeriodicSobolev d L (m + 2) →L[ℝ] PeriodicSobolev d L m`,
acting on wavevector `k` by multiplication by `-periodicFreqSq L k = -|2π k / L|²`. -/
def periodicLaplacianL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L (m + 2) →L[ℝ] PeriodicSobolev d L m :=
  periodicMultiplierCLM (d := d) (L := L) (m := m) (s := 1)
    (fun k ↦ -periodicFreqSq L k)
    (fun k ↦ by simp)
    ⟨1, fun k ↦ by
      rw [abs_neg, abs_of_nonneg (periodicFreqSq_nonneg L k), one_mul, pow_one]
      linarith⟩

end LaplacianDef

section GradientLaplacianProps

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Cosine Fourier coefficients of `periodicLaplacianL d L m u`. -/
@[simp]
theorem torusCosCoeff_periodicLaplacianL {m : ℕ} (u : PeriodicSobolev d L (m + 2))
    (k : Fin d → ℤ) :
    torusCosCoeff (periodicLaplacianL d L m u).val k =
      -(periodicFreqSq L k * torusCosCoeff u.val k) := by
  unfold periodicLaplacianL
  rw [torusCosCoeff_periodicMultiplierCLM, neg_mul]

/-- Sine Fourier coefficients of `periodicLaplacianL d L m u`. -/
@[simp]
theorem torusSinCoeff_periodicLaplacianL {m : ℕ} (u : PeriodicSobolev d L (m + 2))
    (k : Fin d → ℤ) :
    torusSinCoeff (periodicLaplacianL d L m u).val k =
      -(periodicFreqSq L k * torusSinCoeff u.val k) := by
  unfold periodicLaplacianL
  rw [torusSinCoeff_periodicMultiplierCLM, neg_mul]

/-- Integration-by-parts identity on the periodic torus $[0, L]^d$:
`⟪-(toL2 (periodicLaplacianL d L 0 u)), toL2 v⟫_ℝ = periodicGradInner d L (toLower _ u) v`
for all `u ∈ H²_per([0, L]^d)` and `v ∈ H¹_per([0, L]^d)`. -/
theorem inner_neg_periodicLaplacianL_eq_periodicGradInner (u : PeriodicSobolev d L 2)
    (v : PeriodicSobolev d L 1) :
    ⟪-PeriodicSobolev.toL2 (periodicLaplacianL d L 0 u), PeriodicSobolev.toL2 v⟫_ℝ =
      periodicGradInner d L (PeriodicSobolev.toLower (by omega) u) v := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out (-(periodicLaplacianL d L 0 u).val) v.val
  have h2 := hasSum_periodicGradInner (PeriodicSobolev.toLower (by omega) u) v
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_neg_periodic hL.out, torusSinCoeff_neg_periodic hL.out,
    torusCosCoeff_periodicLaplacianL, torusSinCoeff_periodicLaplacianL,
    ← PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_apply]
  ring

end GradientLaplacianProps

/-! ### 3. Zero-Mean Subspaces, Fluctuation Projection $P_0$, Poincaré, and $(-\Delta)^{-1}$ -/

section ZeroMean

/-- Spatial mean `(1 / L^d) ∫_{[0, L]^d} u = ∫_{T^d} u = torusCosCoeff u 0` of
`u ∈ L²(periodicBoxMeasure d L)`. -/
def periodicMean {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) : ℝ :=
  torusCosCoeff u 0

/-- Definitional unfolding of `periodicMean`. -/
theorem periodicMean_def {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicMean u = torusCosCoeff u 0 := by rfl

/-- Spatial mean equals `(L ^ d)⁻¹ * ∫ x, u x ∂(periodicBoxMeasure d L)` for `0 < L`. -/
theorem periodicMean_eq_inv_mul_integral {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicMean u = (L ^ d)⁻¹ * ∫ x, u x ∂(periodicBoxMeasure d L) := by
  rw [periodicMean_def, torusCosCoeff_def, integral_periodicBoxMeasure_real hLpos.le]
  have hpos : L ^ d ≠ 0 := (pow_pos hLpos d).ne'
  simp only [neg_zero, mFourier_zero, FunLike.coe_one, Pi.one_apply, Complex.one_re, one_smul]
  field_simp [hpos]

/-- Predicate asserting that `u ∈ L²(periodicBoxMeasure d L)` has zero spatial mean. -/
def IsPeriodicZeroMean {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) : Prop :=
  periodicMean u = 0

/-- Definitional unfolding of `IsPeriodicZeroMean`. -/
theorem isPeriodicZeroMean_def {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    IsPeriodicZeroMean u ↔ periodicMean u = 0 := by rfl

/-- Characterization of `IsPeriodicZeroMean`. -/
@[simp]
theorem isPeriodicZeroMean_iff {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    IsPeriodicZeroMean u ↔ torusCosCoeff u 0 = 0 := by rfl

/-- `0` has zero spatial mean for `0 < L`. -/
theorem isPeriodicZeroMean_zero {d : ℕ} {L : ℝ} (hLpos : 0 < L) :
    IsPeriodicZeroMean (0 : Lp ℝ 2 (periodicBoxMeasure d L)) := by
  rw [isPeriodicZeroMean_iff, torusCosCoeff_zero_periodic hLpos]

/-- `IsPeriodicZeroMean` is closed under addition for `0 < L`. -/
theorem IsPeriodicZeroMean.add {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hu : IsPeriodicZeroMean u) (hv : IsPeriodicZeroMean v) :
    IsPeriodicZeroMean (u + v) := by
  rw [isPeriodicZeroMean_iff, torusCosCoeff_add_periodic hLpos,
    (isPeriodicZeroMean_iff u).1 hu, (isPeriodicZeroMean_iff v).1 hv, add_zero]

/-- `IsPeriodicZeroMean` is closed under scalar multiplication for `0 < L`. -/
theorem IsPeriodicZeroMean.smul {d : ℕ} {L : ℝ} (hLpos : 0 < L) (c : ℝ)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : IsPeriodicZeroMean u) :
    IsPeriodicZeroMean (c • u) := by
  rw [isPeriodicZeroMean_iff, torusCosCoeff_smul_periodic hLpos,
    (isPeriodicZeroMean_iff u).1 hu, mul_zero]

/-- `IsPeriodicZeroMean` is closed under negation for `0 < L`. -/
theorem IsPeriodicZeroMean.neg {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : IsPeriodicZeroMean u) :
    IsPeriodicZeroMean (-u) := by
  simpa only [neg_one_smul] using hu.smul hLpos (-1)

/-- `IsPeriodicZeroMean` is closed under subtraction for `0 < L`. -/
theorem IsPeriodicZeroMean.sub {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    {u v : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hu : IsPeriodicZeroMean u) (hv : IsPeriodicZeroMean v) :
    IsPeriodicZeroMean (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hLpos (hv.neg hLpos)

/-- Orthogonal fluctuation projection `P_0 u = u - mean(u)` on `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
def periodicFluctProjL2 (d : ℕ) {L : ℝ} (hLpos : 0 < L) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  ((periodicL2ToVolCLE d hLpos).symm.toContinuousLinearMap.comp
    (torusFluctProj (d := Fin d) (E := ℝ))).comp (periodicL2ToVolCLE d hLpos).toContinuousLinearMap

/-- Cosine Fourier coefficients of `periodicFluctProjL2`. -/
@[simp]
theorem torusCosCoeff_periodicFluctProjL2 {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicFluctProjL2 d hLpos u) k =
      if k = 0 then 0 else torusCosCoeff u k := by
  simp only [periodicFluctProjL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, torusCosCoeff_periodicL2ToVolCLE_symm]
  let f := periodicL2ToVolCLE d hLpos u
  change torusCosCoeff (torusFluctProj f) k = if k = 0 then 0 else torusCosCoeff u k
  rw [torusFluctProj_apply, torusMeanProj_apply]
  have hf_int : Integrable (f : UnitAddTorus (Fin d) → ℝ) volume :=
    (Lp.memLp f).integrable one_le_two
  have hc_int : Integrable (Lp.const (α := UnitAddTorus (Fin d)) 2 volume (torusMean f) :
      UnitAddTorus (Fin d) → ℝ) volume := (Lp.memLp _).integrable one_le_two
  have hsub : torusCosCoeff (f - Lp.const (α := UnitAddTorus (Fin d)) 2 volume (torusMean f)) k =
      torusCosCoeff f k -
        torusCosCoeff (Lp.const (α := UnitAddTorus (Fin d)) 2 volume (torusMean f)) k := by
    rw [torusCosCoeff_congr_ae (Lp.coeFn_sub f _)]
    have hfun : (f : UnitAddTorus (Fin d) → ℝ) -
          (Lp.const 2 volume (torusMean f) : UnitAddTorus (Fin d) → ℝ) =
        (f : UnitAddTorus (Fin d) → ℝ) +
          (-1 : ℝ) • (Lp.const 2 volume (torusMean f) : UnitAddTorus (Fin d) → ℝ) := by
      ext x
      simp [sub_eq_add_neg]
    rw [hfun, torusCosCoeff_add hf_int (hc_int.smul (-1)), torusCosCoeff_smul]
    simp [sub_eq_add_neg]
  rw [hsub, torusCosCoeff_congr_ae (Lp.coeFn_const 2 volume (torusMean f)),
    show Function.const (UnitAddTorus (Fin d)) (torusMean f) = fun _ ↦ torusMean f from rfl,
    torusCosCoeff_const, torusMean_eq_torusCosCoeff_zero]
  have hf : torusCosCoeff f k = torusCosCoeff u k := torusCosCoeff_periodicL2ToVolCLE hLpos u k
  have hf0 : torusCosCoeff f 0 = torusCosCoeff u 0 := torusCosCoeff_periodicL2ToVolCLE hLpos u 0
  by_cases hk : k = 0 <;> simp [hk, hf, hf0]

/-- Sine Fourier coefficients of `periodicFluctProjL2`. -/
@[simp]
theorem torusSinCoeff_periodicFluctProjL2 {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicFluctProjL2 d hLpos u) k =
      if k = 0 then 0 else torusSinCoeff u k := by
  simp only [periodicFluctProjL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, torusSinCoeff_periodicL2ToVolCLE_symm]
  let f := periodicL2ToVolCLE d hLpos u
  change torusSinCoeff (torusFluctProj f) k = if k = 0 then 0 else torusSinCoeff u k
  rw [torusFluctProj_apply, torusMeanProj_apply]
  have hf_int : Integrable (f : UnitAddTorus (Fin d) → ℝ) volume :=
    (Lp.memLp f).integrable one_le_two
  have hc_int : Integrable (Lp.const (α := UnitAddTorus (Fin d)) 2 volume (torusMean f) :
      UnitAddTorus (Fin d) → ℝ) volume := (Lp.memLp _).integrable one_le_two
  have hsub : torusSinCoeff (f - Lp.const (α := UnitAddTorus (Fin d)) 2 volume (torusMean f)) k =
      torusSinCoeff f k -
        torusSinCoeff (Lp.const (α := UnitAddTorus (Fin d)) 2 volume (torusMean f)) k := by
    rw [torusSinCoeff_congr_ae (Lp.coeFn_sub f _)]
    have hfun : (f : UnitAddTorus (Fin d) → ℝ) -
          (Lp.const 2 volume (torusMean f) : UnitAddTorus (Fin d) → ℝ) =
        (f : UnitAddTorus (Fin d) → ℝ) +
          (-1 : ℝ) • (Lp.const 2 volume (torusMean f) : UnitAddTorus (Fin d) → ℝ) := by
      ext x
      simp [sub_eq_add_neg]
    rw [hfun, torusSinCoeff_add hf_int (hc_int.smul (-1)), torusSinCoeff_smul]
    simp [sub_eq_add_neg]
  rw [hsub, torusSinCoeff_congr_ae (Lp.coeFn_const 2 volume (torusMean f)),
    show Function.const (UnitAddTorus (Fin d)) (torusMean f) = fun _ ↦ torusMean f from rfl,
    torusSinCoeff_const, sub_zero]
  have hf : torusSinCoeff f k = torusSinCoeff u k := torusSinCoeff_periodicL2ToVolCLE hLpos u k
  by_cases hk : k = 0 <;> simp [hk, hf, torusSinCoeff_zero]

/-- `periodicFluctProjL2` maps into zero-mean functions. -/
theorem isPeriodicZeroMean_periodicFluctProjL2 {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    IsPeriodicZeroMean (periodicFluctProjL2 d hLpos u) := by
  rw [isPeriodicZeroMean_iff, torusCosCoeff_periodicFluctProjL2]
  simp

/-- `periodicFluctProjL2` is idempotent: `P_0 (P_0 u) = P_0 u`. -/
@[simp]
theorem periodicFluctProjL2_idem {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicFluctProjL2 d hLpos (periodicFluctProjL2 d hLpos u) =
      periodicFluctProjL2 d hLpos u := by
  refine eq_of_torusCoeff_eq_periodic hLpos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicFluctProjL2, torusCosCoeff_periodicFluctProjL2]
    by_cases hk : k = 0 <;> simp [hk]
  · rw [torusSinCoeff_periodicFluctProjL2, torusSinCoeff_periodicFluctProjL2]
    by_cases hk : k = 0 <;> simp [hk]

/-- `periodicFluctProjL2` fixes zero-mean functions. -/
theorem periodicFluctProjL2_eq_self_of_zeroMean {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    {u : Lp ℝ 2 (periodicBoxMeasure d L)} (hu : IsPeriodicZeroMean u) :
    periodicFluctProjL2 d hLpos u = u := by
  refine eq_of_torusCoeff_eq_periodic hLpos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicFluctProjL2]
    by_cases hk : k = 0
    · subst hk; simp [(isPeriodicZeroMean_iff u).1 hu]
    · simp [hk]
  · rw [torusSinCoeff_periodicFluctProjL2]
    by_cases hk : k = 0
    · subst hk; simp [torusSinCoeff_zero]
    · simp [hk]

/-- `periodicFluctProjL2` is self-adjoint in `L²(periodicBoxMeasure d L)`. -/
theorem inner_periodicFluctProjL2_left {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ⟪periodicFluctProjL2 d hLpos u, v⟫_ℝ = ⟪u, periodicFluctProjL2 d hLpos v⟫_ℝ := by
  have h1 := hasSum_inner_periodicBoxMeasure hLpos (periodicFluctProjL2 d hLpos u) v
  have h2 := hasSum_inner_periodicBoxMeasure hLpos u (periodicFluctProjL2 d hLpos v)
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_periodicFluctProjL2, torusSinCoeff_periodicFluctProjL2,
    torusCosCoeff_periodicFluctProjL2, torusSinCoeff_periodicFluctProjL2]
  by_cases hk : k = 0 <;> simp [hk]

/-- `⟪P_0 u, φ⟫_{L²} = ⟪u, φ⟫_{L²}` for every zero-mean test function `φ`. -/
theorem inner_periodicFluctProjL2_eq_of_zeroMean {d : ℕ} {L : ℝ} (hLpos : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) {φ : Lp ℝ 2 (periodicBoxMeasure d L)}
    (hφ : IsPeriodicZeroMean φ) :
    ⟪periodicFluctProjL2 d hLpos u, φ⟫_ℝ = ⟪u, φ⟫_ℝ := by
  rw [inner_periodicFluctProjL2_left, periodicFluctProjL2_eq_self_of_zeroMean hLpos hφ]

/-- Orthogonal fluctuation projection `P_0 : PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L m`. -/
def periodicFluctProj (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L m :=
  periodicMultiplierCLM (d := d) (L := L) (m := m) (s := 0)
    (fun k ↦ if k = 0 then 0 else 1)
    (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
    ⟨1, fun k ↦ by by_cases hk : k = 0 <;> simp [hk]⟩

/-- Cosine Fourier coefficients of `periodicFluctProj d L m u`. -/
theorem torusCosCoeff_periodicFluctProj {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusCosCoeff (periodicFluctProj d L m u).val k =
      if k = 0 then 0 else torusCosCoeff u.val k := by
  unfold periodicFluctProj
  rw [torusCosCoeff_periodicMultiplierCLM]
  by_cases hk : k = 0 <;> simp [hk]

/-- Sine Fourier coefficients of `periodicFluctProj d L m u`. -/
theorem torusSinCoeff_periodicFluctProj {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusSinCoeff (periodicFluctProj d L m u).val k =
      if k = 0 then 0 else torusSinCoeff u.val k := by
  unfold periodicFluctProj
  rw [torusSinCoeff_periodicMultiplierCLM]
  by_cases hk : k = 0 <;> simp [hk]

/-- `periodicFluctProj` intertwines with `periodicFluctProjL2` on `.val`. -/
@[simp]
theorem val_periodicFluctProj {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    (periodicFluctProj d L m u).val = periodicFluctProjL2 d hL.out u.val := by
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicFluctProj, torusCosCoeff_periodicFluctProjL2]
  · rw [torusSinCoeff_periodicFluctProj, torusSinCoeff_periodicFluctProjL2]

/-- `periodicFluctProj` intertwines with `periodicFluctProjL2` under `toL2`. -/
theorem toL2_periodicFluctProj {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    PeriodicSobolev.toL2 (periodicFluctProj d L m u) =
      periodicFluctProjL2 d hL.out (PeriodicSobolev.toL2 u) := by
  simpa only [PeriodicSobolev.toL2_apply] using val_periodicFluctProj u

/-- `periodicFluctProj` maps into zero-mean functions. -/
theorem isPeriodicZeroMean_periodicFluctProj {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (periodicFluctProj d L m u)) := by
  rw [toL2_periodicFluctProj]
  exact isPeriodicZeroMean_periodicFluctProjL2 hL.out _

/-- `periodicFluctProj` is idempotent: `P_0 (P_0 u) = P_0 u`. -/
@[simp]
theorem periodicFluctProj_idem {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    periodicFluctProj d L m (periodicFluctProj d L m u) = periodicFluctProj d L m u := by
  apply PeriodicSobolev.toL2_injective
  rw [toL2_periodicFluctProj, toL2_periodicFluctProj, periodicFluctProjL2_idem]

/-- `periodicFluctProj` fixes zero-mean elements of `PeriodicSobolev d L m`. -/
theorem periodicFluctProj_eq_self_of_zeroMean {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    {u : PeriodicSobolev d L m} (hu : IsPeriodicZeroMean (PeriodicSobolev.toL2 u)) :
    periodicFluctProj d L m u = u := by
  apply PeriodicSobolev.toL2_injective
  rw [toL2_periodicFluctProj]
  exact periodicFluctProjL2_eq_self_of_zeroMean hL.out hu

/-- `periodicFluctProj` is self-adjoint (hence an orthogonal projection) in
`PeriodicSobolev d L m`. -/
theorem inner_periodicFluctProj_left {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u v : PeriodicSobolev d L m) :
    ⟪periodicFluctProj d L m u, v⟫_ℝ = ⟪u, periodicFluctProj d L m v⟫_ℝ := by
  have h1 := PeriodicSobolev.hasSum_inner (periodicFluctProj d L m u) v
  have h2 := PeriodicSobolev.hasSum_inner u (periodicFluctProj d L m v)
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  rw [torusCosCoeff_periodicFluctProj, torusSinCoeff_periodicFluctProj,
    torusCosCoeff_periodicFluctProj, torusSinCoeff_periodicFluctProj]
  by_cases hk : k = 0 <;> simp [hk]

/-- `⟪P_0 u, φ⟫_{H^m} = ⟪u, φ⟫_{H^m}` for every zero-mean `φ ∈ PeriodicSobolev d L m`. -/
theorem inner_periodicFluctProj_eq_of_zeroMean {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) {φ : PeriodicSobolev d L m}
    (hφ : IsPeriodicZeroMean (PeriodicSobolev.toL2 φ)) :
    ⟪periodicFluctProj d L m u, φ⟫_ℝ = ⟪u, φ⟫_ℝ := by
  rw [inner_periodicFluctProj_left, periodicFluctProj_eq_self_of_zeroMean hφ]

/-- `periodicFluctProj` is contractive in `PeriodicSobolev d L m`. -/
theorem norm_periodicFluctProj_le {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    ‖periodicFluctProj d L m u‖ ≤ ‖u‖ := by
  unfold periodicFluctProj
  simpa only [one_mul] using
    norm_periodicMultiplierCLM_le (d := d) (L := L) (m := m) (s := 0)
      (fun k ↦ if k = 0 then 0 else 1)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
      ⟨1, fun k ↦ by by_cases hk : k = 0 <;> simp [hk]⟩
      zero_le_one (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) u

/-- The closed zero-mean subspace $\dot{H}^m_{\mathrm{per}}([0, L]^d)$ of
`PeriodicSobolev d L m`. -/
def periodicZeroMeanSubspace (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    Submodule ℝ (PeriodicSobolev d L m) where
  carrier := {u | IsPeriodicZeroMean (PeriodicSobolev.toL2 u)}
  zero_mem' := by
    change IsPeriodicZeroMean (PeriodicSobolev.toL2 (0 : PeriodicSobolev d L m))
    rw [map_zero]
    exact isPeriodicZeroMean_zero hL.out
  add_mem' {u v} hu hv := by
    change IsPeriodicZeroMean (PeriodicSobolev.toL2 (u + v))
    rw [map_add]
    exact hu.add hL.out hv
  smul_mem' c {u} hu := by
    change IsPeriodicZeroMean (PeriodicSobolev.toL2 (c • u))
    rw [map_smul]
    exact hu.smul hL.out c

/-- Membership characterization for `periodicZeroMeanSubspace`. -/
@[simp]
theorem mem_periodicZeroMeanSubspace_iff {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    u ∈ periodicZeroMeanSubspace d L m ↔ IsPeriodicZeroMean (PeriodicSobolev.toL2 u) := by rfl

/-- `periodicZeroMeanSubspace d L m` is closed in `PeriodicSobolev d L m`. -/
theorem isClosed_periodicZeroMeanSubspace (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    IsClosed (periodicZeroMeanSubspace d L m : Set (PeriodicSobolev d L m)) := by
  have heq : (periodicZeroMeanSubspace d L m : Set (PeriodicSobolev d L m)) =
      (PeriodicSobolev.cosCoeffCLM (d := d) (L := L) (m := m) 0) ⁻¹' {0} := by
    ext u
    simp [Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact isClosed_singleton.preimage (PeriodicSobolev.cosCoeffCLM 0).continuous

/-- `periodicZeroMeanSubspace d L m` is a complete real Hilbert space. -/
instance instCompleteSpacePeriodicZeroMeanSubspace (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    CompleteSpace (periodicZeroMeanSubspace d L m) :=
  (isClosed_periodicZeroMeanSubspace d L m).completeSpace_coe

/-- **Periodic Poincaré inequality** on $\dot{H}^1_{\mathrm{per}}([0, L]^d)$:
for any zero-mean `u ∈ PeriodicSobolev d L 1`,
`(2π / L)² ‖u‖_{L²}² ≤ ∫_{[0, L]^d} |∇ u|²`. -/
theorem periodicPoincare_le {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {u : PeriodicSobolev d L 1}
    (hu : IsPeriodicZeroMean (PeriodicSobolev.toL2 u)) :
    (2 * Real.pi / L) ^ 2 * ‖PeriodicSobolev.toL2 u‖ ^ 2 ≤ periodicGradEnergy d L u := by
  have h1 := (hasSum_norm_sq_periodicBoxMeasure hL.out u.val).mul_left ((2 * Real.pi / L) ^ 2)
  have h2 := hasSum_periodicGradEnergy u
  rw [PeriodicSobolev.toL2_apply]
  refine hasSum_le (fun k ↦ ?_) h1 h2
  by_cases hk : k = 0
  · subst hk
    rw [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff] at hu
    simp [hu, torusSinCoeff_zero]
  · have hfreq : (2 * Real.pi / L) ^ 2 ≤ periodicFreqSq L k :=
      two_pi_div_sq_le_periodicFreqSq L hk
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      (2 * Real.pi / L) ^ 2 *
          (L ^ d * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
          = L ^ d * (2 * Real.pi / L) ^ 2 *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      _ ≤ L ^ d * periodicFreqSq L k *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfreq hLd) hcs

/-- The inverse negative periodic Laplacian
`(-Δ)⁻¹ : PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L (m + 2)`, acting on wavevector `k` by
`0` for `k = 0` and `(periodicFreqSq L k)⁻¹` for `k ≠ 0`. -/
def periodicInvNegLaplacian (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L (m + 2) :=
  mkSpectralCLM (d := d) (L := L) (m₁ := m) (m₂ := m + 2)
    (fun k ↦ if k = 0 then 0 else (periodicFreqSq L k)⁻¹)
    (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
    (C := (L / (2 * Real.pi)) ^ 2 + 1) (by positivity) fun k ↦ by
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (sq_nonneg _) (one_add_periodicFreqSq_pow_pos L m 0).le
      · simp only [hk, ↓reduceIte]
        have hpos : 0 < periodicFreqSq L k := periodicFreqSq_pos_of_ne_zero hL.out.ne' hk
        have hlow : (2 * Real.pi / L) ^ 2 ≤ periodicFreqSq L k :=
          two_pi_div_sq_le_periodicFreqSq L hk
        have hpi : 0 < (2 * Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos (by positivity) hL.out)
        have hinv_bd : (periodicFreqSq L k)⁻¹ ≤ (L / (2 * Real.pi)) ^ 2 := by
          have h1 : (periodicFreqSq L k)⁻¹ ≤ ((2 * Real.pi / L) ^ 2)⁻¹ := inv_anti₀ hpi hlow
          have h2 : ((2 * Real.pi / L) ^ 2)⁻¹ = (L / (2 * Real.pi)) ^ 2 := by
            rw [← inv_pow, inv_div]
          exact h1.trans_eq h2
        have hlin : (1 + periodicFreqSq L k) * (periodicFreqSq L k)⁻¹ ≤
            (L / (2 * Real.pi)) ^ 2 + 1 := by
          rw [add_mul, one_mul, mul_inv_cancel₀ hpos.ne']
          linarith
        have hinv_sq : (1 + periodicFreqSq L k) ^ 2 * ((periodicFreqSq L k)⁻¹) ^ 2 ≤
            ((L / (2 * Real.pi)) ^ 2 + 1) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀
            (mul_nonneg (one_le_one_add_periodicFreqSq L k |> fun h ↦ by linarith)
              (inv_nonneg.2 hpos.le)) hlin 2
        have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
        calc
          (1 + periodicFreqSq L k) ^ (m + 2) * ((periodicFreqSq L k)⁻¹) ^ 2
              = (1 + periodicFreqSq L k) ^ m *
                  ((1 + periodicFreqSq L k) ^ 2 * ((periodicFreqSq L k)⁻¹) ^ 2) := by
                rw [pow_add]; ring
          _ ≤ (1 + periodicFreqSq L k) ^ m * ((L / (2 * Real.pi)) ^ 2 + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hinv_sq hw
          _ = ((L / (2 * Real.pi)) ^ 2 + 1) ^ 2 * (1 + periodicFreqSq L k) ^ m := by ring

/-- Cosine Fourier coefficients of `periodicInvNegLaplacian d L m u`. -/
@[simp]
theorem torusCosCoeff_periodicInvNegLaplacian {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusCosCoeff (periodicInvNegLaplacian d L m u).val k =
      (if k = 0 then 0 else (periodicFreqSq L k)⁻¹) * torusCosCoeff u.val k := by
  unfold periodicInvNegLaplacian
  exact torusCosCoeff_mkSpectralCLM _ _ _ _ u k

/-- Sine Fourier coefficients of `periodicInvNegLaplacian d L m u`. -/
@[simp]
theorem torusSinCoeff_periodicInvNegLaplacian {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusSinCoeff (periodicInvNegLaplacian d L m u).val k =
      (if k = 0 then 0 else (periodicFreqSq L k)⁻¹) * torusSinCoeff u.val k := by
  unfold periodicInvNegLaplacian
  exact torusSinCoeff_mkSpectralCLM _ _ _ _ u k

/-- `periodicInvNegLaplacian` maps into zero-mean functions. -/
theorem isPeriodicZeroMean_periodicInvNegLaplacian {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (periodicInvNegLaplacian d L m u)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicInvNegLaplacian]
  simp

/-- `periodicInvNegLaplacian` vanishes on functions with zero fluctuation (constants). -/
theorem periodicInvNegLaplacian_eq_zero_of_fluct_eq_zero {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} {u : PeriodicSobolev d L m} (hu : periodicFluctProj d L m u = 0) :
    periodicInvNegLaplacian d L m u = 0 := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_zero, torusCosCoeff_periodicInvNegLaplacian,
      torusCosCoeff_zero_periodic hL.out]
    by_cases hk : k = 0
    · simp [hk]
    · have h0 := congrArg (fun w : PeriodicSobolev d L m ↦ torusCosCoeff w.val k) hu
      rw [torusCosCoeff_periodicFluctProj, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic hL.out] at h0
      simp only [hk, ↓reduceIte] at h0 ⊢
      rw [h0, mul_zero]
  · rw [PeriodicSobolev.val_zero, torusSinCoeff_periodicInvNegLaplacian,
      torusSinCoeff_zero_periodic hL.out]
    by_cases hk : k = 0
    · simp [hk]
    · have h0 := congrArg (fun w : PeriodicSobolev d L m ↦ torusSinCoeff w.val k) hu
      rw [torusSinCoeff_periodicFluctProj, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic hL.out] at h0
      simp only [hk, ↓reduceIte] at h0 ⊢
      rw [h0, mul_zero]

/-- `(-Δ) ∘ (-Δ)⁻¹ = P_0` on `PeriodicSobolev d L m`. -/
theorem neg_periodicLaplacianL_periodicInvNegLaplacian {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (u : PeriodicSobolev d L m) :
    -(periodicLaplacianL d L m (periodicInvNegLaplacian d L m u)) =
      periodicFluctProj d L m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic hL.out,
      torusCosCoeff_periodicLaplacianL, torusCosCoeff_periodicInvNegLaplacian,
      torusCosCoeff_periodicFluctProj]
    by_cases hk : k = 0
    · simp [hk]
    · have hpos : periodicFreqSq L k ≠ 0 := (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk).ne'
      simp [hk, ← mul_assoc, mul_inv_cancel₀ hpos]
  · rw [PeriodicSobolev.val_neg, torusSinCoeff_neg_periodic hL.out,
      torusSinCoeff_periodicLaplacianL, torusSinCoeff_periodicInvNegLaplacian,
      torusSinCoeff_periodicFluctProj]
    by_cases hk : k = 0
    · simp [hk]
    · have hpos : periodicFreqSq L k ≠ 0 := (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk).ne'
      simp [hk, ← mul_assoc, mul_inv_cancel₀ hpos]

/-- `(-Δ)⁻¹ ∘ (-Δ) = P_0` on `PeriodicSobolev d L (m + 2)`. -/
theorem periodicInvNegLaplacian_neg_periodicLaplacianL {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (u : PeriodicSobolev d L (m + 2)) :
    periodicInvNegLaplacian d L m (-(periodicLaplacianL d L m u)) =
      periodicFluctProj d L (m + 2) u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicInvNegLaplacian, PeriodicSobolev.val_neg,
      torusCosCoeff_neg_periodic hL.out, torusCosCoeff_periodicLaplacianL,
      torusCosCoeff_periodicFluctProj]
    by_cases hk : k = 0
    · simp [hk]
    · have hpos : periodicFreqSq L k ≠ 0 := (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk).ne'
      simp [hk, ← mul_assoc, inv_mul_cancel₀ hpos]
  · rw [torusSinCoeff_periodicInvNegLaplacian, PeriodicSobolev.val_neg,
      torusSinCoeff_neg_periodic hL.out, torusSinCoeff_periodicLaplacianL,
      torusSinCoeff_periodicFluctProj]
    by_cases hk : k = 0
    · simp [hk]
    · have hpos : periodicFreqSq L k ≠ 0 := (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk).ne'
      simp [hk, ← mul_assoc, inv_mul_cancel₀ hpos]

/-- On zero-mean functions, `(-Δ) ∘ (-Δ)⁻¹ = id`. -/
theorem neg_periodicLaplacianL_periodicInvNegLaplacian_of_zeroMean {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {m : ℕ} {u : PeriodicSobolev d L m} (hu : IsPeriodicZeroMean (PeriodicSobolev.toL2 u)) :
    -(periodicLaplacianL d L m (periodicInvNegLaplacian d L m u)) = u := by
  rw [neg_periodicLaplacianL_periodicInvNegLaplacian, periodicFluctProj_eq_self_of_zeroMean hu]

/-- On zero-mean functions, `(-Δ)⁻¹ ∘ (-Δ) = id`. -/
theorem periodicInvNegLaplacian_neg_periodicLaplacianL_of_zeroMean {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {m : ℕ} {u : PeriodicSobolev d L (m + 2)} (hu : IsPeriodicZeroMean (PeriodicSobolev.toL2 u)) :
    periodicInvNegLaplacian d L m (-(periodicLaplacianL d L m u)) = u := by
  rw [periodicInvNegLaplacian_neg_periodicLaplacianL, periodicFluctProj_eq_self_of_zeroMean hu]

/-- The $H^{-1}_{\mathrm{per}}([0, L]^d)$ inner product
`⟨u, (-Δ)⁻¹ v⟩_{L²([0, L]^d)}` for `u, v ∈ L²(periodicBoxMeasure d L)`. -/
def periodicHMinusOneInner (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) : ℝ :=
  ⟪u, PeriodicSobolev.toL2 (periodicInvNegLaplacian d L 0
    ⟨v, memPeriodicSobolev_zero_order hL.out v⟩)⟫_ℝ

/-- Definitional unfolding of `periodicHMinusOneInner`. -/
theorem periodicHMinusOneInner_def {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicHMinusOneInner d L u v =
      ⟪u, PeriodicSobolev.toL2 (periodicInvNegLaplacian d L 0
        ⟨v, memPeriodicSobolev_zero_order hL.out v⟩)⟫_ℝ := by rfl

/-- Real Fourier Parseval formula for `periodicHMinusOneInner`. -/
theorem hasSum_periodicHMinusOneInner {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦
        if k = 0 then (0 : ℝ) else
          L ^ d * (periodicFreqSq L k)⁻¹ *
            (torusCosCoeff u k * torusCosCoeff v k + torusSinCoeff u k * torusSinCoeff v k))
      (periodicHMinusOneInner d L u v) := by
  rw [periodicHMinusOneInner_def, PeriodicSobolev.toL2_apply]
  have h := hasSum_inner_periodicBoxMeasure hL.out u
    (periodicInvNegLaplacian d L 0 ⟨v, memPeriodicSobolev_zero_order hL.out v⟩).val
  refine h.congr_fun fun k ↦ ?_
  rw [torusCosCoeff_periodicInvNegLaplacian, torusSinCoeff_periodicInvNegLaplacian]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    ring

/-- Symmetry of `periodicHMinusOneInner`. -/
theorem periodicHMinusOneInner_symm {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicHMinusOneInner d L u v = periodicHMinusOneInner d L v u := by
  refine (hasSum_periodicHMinusOneInner u v).unique
    ((hasSum_periodicHMinusOneInner v u).congr_fun fun k ↦ ?_)
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    ring

/-- Nonnegativity of the quadratic form `periodicHMinusOneInner d L u u`. -/
theorem periodicHMinusOneInner_self_nonneg {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    0 ≤ periodicHMinusOneInner d L u u := by
  rw [← (hasSum_periodicHMinusOneInner u u).tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hsq : 0 ≤ torusCosCoeff u k * torusCosCoeff u k + torusSinCoeff u k * torusSinCoeff u k :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact mul_nonneg
      (mul_nonneg (pow_nonneg hL.out.le d) (inv_nonneg.2 (periodicFreqSq_nonneg L k))) hsq

end ZeroMean

/-! ### 4. Elliptic Multiplier Isomorphisms and Elliptic Regularity -/

section EllipticIsomorphisms

/-- **Elliptic Fourier multiplier isomorphism** on `PeriodicSobolev d L`:
if `σ` is an even real symbol satisfying `c₁ (1 + |ξ_k|²)^s ≤ σ k ≤ c₂ (1 + |ξ_k|²)^s` for all
`k` with `0 < c₁`, then `periodicMultiplierCLM` is a continuous linear equivalence
`PeriodicSobolev d L (m + 2 * s) ≃L[ℝ] PeriodicSobolev d L m`. -/
def periodicMultiplierCLE {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m s : ℕ}
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hLower : ∀ k, c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ k)
    (hUpper : ∀ k, σ k ≤ c₂ * (1 + periodicFreqSq L k) ^ s) :
    PeriodicSobolev d L (m + 2 * s) ≃L[ℝ] PeriodicSobolev d L m :=
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦
    lt_of_lt_of_le (mul_pos hc₁ (one_add_periodicFreqSq_pow_pos L s k)) (hLower k)
  have hGrowth : ∃ C, ∀ k, |σ k| ≤ C * (1 + periodicFreqSq L k) ^ s :=
    ⟨c₂, fun k ↦ by rw [abs_of_pos (hσ_pos k)]; exact hUpper k⟩
  let fwd := periodicMultiplierCLM (d := d) (L := L) (m := m) (s := s) σ hEven hGrowth
  let inv := mkSpectralCLM (d := d) (L := L) (m₁ := m) (m₂ := m + 2 * s)
    (fun k ↦ (σ k)⁻¹) (fun k ↦ by rw [hEven k]) (inv_nonneg.2 hc₁.le) fun k ↦ by
      have h1 : (σ k)⁻¹ ≤ (c₁ * (1 + periodicFreqSq L k) ^ s)⁻¹ :=
        inv_anti₀ (mul_pos hc₁ (one_add_periodicFreqSq_pow_pos L s k)) (hLower k)
      have h2 : (1 + periodicFreqSq L k) ^ s * (σ k)⁻¹ ≤ c₁⁻¹ := by
        have hpos := (one_add_periodicFreqSq_pow_pos L s k).ne'
        calc
          (1 + periodicFreqSq L k) ^ s * (σ k)⁻¹
              ≤ (1 + periodicFreqSq L k) ^ s * (c₁ * (1 + periodicFreqSq L k) ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (one_add_periodicFreqSq_pow_pos L s k).le
          _ = c₁⁻¹ := by rw [mul_inv]; field_simp [hpos, hc₁.ne']
      have hinv_le : (1 + periodicFreqSq L k) ^ (2 * s) * ((σ k)⁻¹) ^ 2 ≤ (c₁⁻¹) ^ 2 := by
        have hpow : (1 + periodicFreqSq L k) ^ (2 * s) * ((σ k)⁻¹) ^ 2 =
            ((1 + periodicFreqSq L k) ^ s * (σ k)⁻¹) ^ 2 := by
          rw [mul_pow, mul_comm 2 s, pow_mul]
        rw [hpow]
        exact pow_le_pow_left₀
          (mul_nonneg (one_add_periodicFreqSq_pow_pos L s k).le (inv_nonneg.2 (hσ_pos k).le)) h2 2
      have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
      calc
        (1 + periodicFreqSq L k) ^ (m + 2 * s) * ((σ k)⁻¹) ^ 2
            = (1 + periodicFreqSq L k) ^ m *
                ((1 + periodicFreqSq L k) ^ (2 * s) * ((σ k)⁻¹) ^ 2) := by rw [pow_add]; ring
        _ ≤ (1 + periodicFreqSq L k) ^ m * (c₁⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hinv_le hw
        _ = (c₁⁻¹) ^ 2 * (1 + periodicFreqSq L k) ^ m := by ring
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun v ↦ by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          torusCosCoeff_periodicMultiplierCLM, torusCosCoeff_mkSpectralCLM, ← mul_assoc,
          mul_inv_cancel₀ (hσ_pos k).ne', one_mul]
      · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          torusSinCoeff_periodicMultiplierCLM, torusSinCoeff_mkSpectralCLM, ← mul_assoc,
          mul_inv_cancel₀ (hσ_pos k).ne', one_mul])
    (ContinuousLinearMap.ext fun u ↦ by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          torusCosCoeff_mkSpectralCLM, torusCosCoeff_periodicMultiplierCLM, ← mul_assoc,
          inv_mul_cancel₀ (hσ_pos k).ne', one_mul]
      · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          torusSinCoeff_mkSpectralCLM, torusSinCoeff_periodicMultiplierCLM, ← mul_assoc,
          inv_mul_cancel₀ (hσ_pos k).ne', one_mul])

/-- Cosine Fourier coefficients of `periodicMultiplierCLE`. -/
@[simp]
theorem torusCosCoeff_periodicMultiplierCLE {d : ℕ} {L : ℝ} [Fact (0 < L)] {m s : ℕ}
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hLower : ∀ k, c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ k)
    (hUpper : ∀ k, σ k ≤ c₂ * (1 + periodicFreqSq L k) ^ s)
    (u : PeriodicSobolev d L (m + 2 * s)) (k : Fin d → ℤ) :
    torusCosCoeff
        (periodicMultiplierCLE (d := d) (L := L) (m := m) σ hEven hc₁ hLower hUpper u).val k =
      σ k * torusCosCoeff u.val k := by
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦
    lt_of_lt_of_le (mul_pos hc₁ (one_add_periodicFreqSq_pow_pos L s j)) (hLower j)
  have hGrowth : ∃ C, ∀ j, |σ j| ≤ C * (1 + periodicFreqSq L j) ^ s :=
    ⟨c₂, fun j ↦ by rw [abs_of_pos (hσ_pos j)]; exact hUpper j⟩
  change torusCosCoeff (periodicMultiplierCLM σ hEven hGrowth u).val k = _
  exact torusCosCoeff_periodicMultiplierCLM σ hEven hGrowth u k

/-- Sine Fourier coefficients of `periodicMultiplierCLE`. -/
@[simp]
theorem torusSinCoeff_periodicMultiplierCLE {d : ℕ} {L : ℝ} [Fact (0 < L)] {m s : ℕ}
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hLower : ∀ k, c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ k)
    (hUpper : ∀ k, σ k ≤ c₂ * (1 + periodicFreqSq L k) ^ s)
    (u : PeriodicSobolev d L (m + 2 * s)) (k : Fin d → ℤ) :
    torusSinCoeff
        (periodicMultiplierCLE (d := d) (L := L) (m := m) σ hEven hc₁ hLower hUpper u).val k =
      σ k * torusSinCoeff u.val k := by
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦
    lt_of_lt_of_le (mul_pos hc₁ (one_add_periodicFreqSq_pow_pos L s j)) (hLower j)
  have hGrowth : ∃ C, ∀ j, |σ j| ≤ C * (1 + periodicFreqSq L j) ^ s :=
    ⟨c₂, fun j ↦ by rw [abs_of_pos (hσ_pos j)]; exact hUpper j⟩
  change torusSinCoeff (periodicMultiplierCLM σ hEven hGrowth u).val k = _
  exact torusSinCoeff_periodicMultiplierCLM σ hEven hGrowth u k

/-- **Zero-mean elliptic Fourier multiplier isomorphism**:
if `σ` is an even real symbol with `c₁ (1 + |ξ_k|²)^s ≤ σ k ≤ c₂ (1 + |ξ_k|²)^s` for all `k ≠ 0`
(`0 < c₁`), then the multiplier restricts to a continuous linear equivalence
`periodicZeroMeanSubspace d L (m + 2 * s) ≃L[ℝ] periodicZeroMeanSubspace d L m`. -/
def periodicZeroMeanMultiplierCLE {d : ℕ} {L : ℝ} [Fact (0 < L)] {m s : ℕ}
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hLower : ∀ k, k ≠ 0 → c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ k)
    (hUpper : ∀ k, k ≠ 0 → σ k ≤ c₂ * (1 + periodicFreqSq L k) ^ s) :
    periodicZeroMeanSubspace d L (m + 2 * s) ≃L[ℝ] periodicZeroMeanSubspace d L m :=
  let σ' : (Fin d → ℤ) → ℝ := fun k ↦ if k = 0 then c₁ else σ k
  have hEven' : ∀ k, σ' (-k) = σ' k := fun k ↦ by
    by_cases hk : k = 0 <;> simp [σ', hk, hEven k]
  have hLower' : ∀ k, c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ' k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [σ']
    · simp only [σ', hk, ↓reduceIte]; exact hLower k hk
  have hUpper' : ∀ k, σ' k ≤ max c₁ c₂ * (1 + periodicFreqSq L k) ^ s := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [σ']
    · simp only [σ', hk, ↓reduceIte]
      exact (hUpper k hk).trans
        (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (one_add_periodicFreqSq_pow_pos L s k).le)
  let e := periodicMultiplierCLE (d := d) (L := L) (m := m) σ' hEven' hc₁ hLower' hUpper'
  have hmem_fwd (u : periodicZeroMeanSubspace d L (m + 2 * s)) :
      e u.val ∈ periodicZeroMeanSubspace d L m := by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      torusCosCoeff_periodicMultiplierCLE]
    have hu0 : torusCosCoeff u.val.val 0 = 0 := by
      have hu2 := (mem_periodicZeroMeanSubspace_iff u.val).1 u.property
      rwa [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff] at hu2
    rw [hu0, mul_zero]
  have hmem_inv (v : periodicZeroMeanSubspace d L m) :
      e.symm v.val ∈ periodicZeroMeanSubspace d L (m + 2 * s) := by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    have h0 := congrArg (fun w : PeriodicSobolev d L m ↦ torusCosCoeff w.val 0)
      (e.apply_symm_apply v.val)
    rw [torusCosCoeff_periodicMultiplierCLE] at h0
    have hv0 : torusCosCoeff v.val.val 0 = 0 := by
      have hv2 := (mem_periodicZeroMeanSubspace_iff v.val).1 v.property
      rwa [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff] at hv2
    rw [hv0] at h0
    have hσ0 : σ' 0 = c₁ := by simp [σ']
    rw [hσ0] at h0
    exact (mul_eq_zero.1 h0).resolve_left hc₁.ne'
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((e.toContinuousLinearMap.comp (periodicZeroMeanSubspace d L (m + 2 * s)).subtypeL).codRestrict
      (periodicZeroMeanSubspace d L m) hmem_fwd)
    ((e.symm.toContinuousLinearMap.comp (periodicZeroMeanSubspace d L m).subtypeL).codRestrict
      (periodicZeroMeanSubspace d L (m + 2 * s)) hmem_inv)
    (ContinuousLinearMap.ext fun v ↦ Subtype.ext (e.apply_symm_apply v.val))
    (ContinuousLinearMap.ext fun u ↦ Subtype.ext (e.symm_apply_apply u.val))

/-- Cosine Fourier coefficients of `periodicZeroMeanMultiplierCLE`. -/
@[simp]
theorem torusCosCoeff_periodicZeroMeanMultiplierCLE {d : ℕ} {L : ℝ} [Fact (0 < L)] {m s : ℕ}
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hLower : ∀ k, k ≠ 0 → c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ k)
    (hUpper : ∀ k, k ≠ 0 → σ k ≤ c₂ * (1 + periodicFreqSq L k) ^ s)
    (u : periodicZeroMeanSubspace d L (m + 2 * s)) (k : Fin d → ℤ) :
    torusCosCoeff
        ((periodicZeroMeanMultiplierCLE (d := d) (L := L) (m := m) σ hEven hc₁ hLower hUpper
          u).val).val k =
      σ k * torusCosCoeff u.val.val k := by
  let σ' : (Fin d → ℤ) → ℝ := fun j ↦ if j = 0 then c₁ else σ j
  have hEven' : ∀ j, σ' (-j) = σ' j := fun j ↦ by by_cases hj : j = 0 <;> simp [σ', hj, hEven j]
  have hLower' : ∀ j, c₁ * (1 + periodicFreqSq L j) ^ s ≤ σ' j := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [σ']
    · simp only [σ', hj, ↓reduceIte]; exact hLower j hj
  have hUpper' : ∀ j, σ' j ≤ max c₁ c₂ * (1 + periodicFreqSq L j) ^ s := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [σ']
    · simp only [σ', hj, ↓reduceIte]
      exact (hUpper j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (one_add_periodicFreqSq_pow_pos L s j).le)
  change torusCosCoeff (periodicMultiplierCLE (d := d) (L := L) (m := m) σ' hEven' hc₁
    hLower' hUpper' u.val).val k = _
  rw [torusCosCoeff_periodicMultiplierCLE]
  by_cases hk : k = 0
  · subst hk
    have hu0 : torusCosCoeff u.val.val 0 = 0 := by
      have hu2 := (mem_periodicZeroMeanSubspace_iff u.val).1 u.property
      rwa [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff] at hu2
    rw [hu0, mul_zero, mul_zero]
  · simp [σ', hk]

/-- Sine Fourier coefficients of `periodicZeroMeanMultiplierCLE`. -/
@[simp]
theorem torusSinCoeff_periodicZeroMeanMultiplierCLE {d : ℕ} {L : ℝ} [Fact (0 < L)] {m s : ℕ}
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hLower : ∀ k, k ≠ 0 → c₁ * (1 + periodicFreqSq L k) ^ s ≤ σ k)
    (hUpper : ∀ k, k ≠ 0 → σ k ≤ c₂ * (1 + periodicFreqSq L k) ^ s)
    (u : periodicZeroMeanSubspace d L (m + 2 * s)) (k : Fin d → ℤ) :
    torusSinCoeff
        ((periodicZeroMeanMultiplierCLE (d := d) (L := L) (m := m) σ hEven hc₁ hLower hUpper
          u).val).val k =
      σ k * torusSinCoeff u.val.val k := by
  let σ' : (Fin d → ℤ) → ℝ := fun j ↦ if j = 0 then c₁ else σ j
  have hEven' : ∀ j, σ' (-j) = σ' j := fun j ↦ by by_cases hj : j = 0 <;> simp [σ', hj, hEven j]
  have hLower' : ∀ j, c₁ * (1 + periodicFreqSq L j) ^ s ≤ σ' j := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [σ']
    · simp only [σ', hj, ↓reduceIte]; exact hLower j hj
  have hUpper' : ∀ j, σ' j ≤ max c₁ c₂ * (1 + periodicFreqSq L j) ^ s := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [σ']
    · simp only [σ', hj, ↓reduceIte]
      exact (hUpper j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (one_add_periodicFreqSq_pow_pos L s j).le)
  change torusSinCoeff (periodicMultiplierCLE (d := d) (L := L) (m := m) σ' hEven' hc₁
    hLower' hUpper' u.val).val k = _
  rw [torusSinCoeff_periodicMultiplierCLE]
  by_cases hk : k = 0
  · subst hk
    simp [torusSinCoeff_zero]
  · simp [σ', hk]

/-- **Elliptic regularity for the periodic Laplacian**:
for every regularity order `m`, there exists `C > 0` such that
`‖u‖ ≤ C * (‖periodicLaplacianL d L m u‖ + ‖toL2 u‖)` for all `u ∈ H^{m+2}_per([0, L]^d)`. -/
theorem norm_le_of_periodicLaplacianL (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ∃ C > 0, ∀ u : PeriodicSobolev d L (m + 2),
      ‖u‖ ≤ C * (‖periodicLaplacianL d L m u‖ + ‖PeriodicSobolev.toL2 u‖) := by
  let C : ℝ := Real.sqrt (2 ^ (m + 2))
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hsq : ‖u‖ ^ 2 ≤ C ^ 2 * (‖periodicLaplacianL d L m u‖ ^ 2 +
      ‖PeriodicSobolev.toL2 u‖ ^ 2) := by
    have hCsq : C ^ 2 = (2 : ℝ) ^ (m + 2) := Real.sq_sqrt (by positivity)
    rw [hCsq, PeriodicSobolev.toL2_apply]
    have hsum_rhs := ((PeriodicSobolev.hasSum_norm_sq (periodicLaplacianL d L m u)).add
      (hasSum_norm_sq_periodicBoxMeasure hL.out u.val)).mul_left ((2 : ℝ) ^ (m + 2))
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq u) hsum_rhs
    rw [torusCosCoeff_periodicLaplacianL, torusSinCoeff_periodicLaplacianL]
    have hx : 0 ≤ periodicFreqSq L k := periodicFreqSq_nonneg L k
    have hpoly : (1 + periodicFreqSq L k) ^ (m + 2) ≤
        (2 : ℝ) ^ (m + 2) * ((1 + periodicFreqSq L k) ^ m * periodicFreqSq L k ^ 2 + 1) := by
      by_cases h1 : periodicFreqSq L k ≤ 1
      · have hle : 1 + periodicFreqSq L k ≤ 2 := by linarith
        have hp : (1 + periodicFreqSq L k) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) :=
          pow_le_pow_left₀ (by linarith) hle (m + 2)
        have hnn : 0 ≤ (1 + periodicFreqSq L k) ^ m * periodicFreqSq L k ^ 2 :=
          mul_nonneg (one_add_periodicFreqSq_pow_pos L m k).le (sq_nonneg _)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 2)]
      · push Not at h1
        have h2 : (1 + periodicFreqSq L k) ^ 2 ≤ 4 * periodicFreqSq L k ^ 2 := by nlinarith
        have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this ⊢
          exact this
        have hm : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
        have hstep : (1 + periodicFreqSq L k) ^ (m + 2) ≤
            4 * ((1 + periodicFreqSq L k) ^ m * periodicFreqSq L k ^ 2) := by
          rw [pow_add]
          nlinarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 2),
          mul_nonneg hm (sq_nonneg (periodicFreqSq L k))]
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc
      L ^ d * (1 + periodicFreqSq L k) ^ (m + 2) *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
          ≤ L ^ d * ((2 : ℝ) ^ (m + 2) *
              ((1 + periodicFreqSq L k) ^ m * periodicFreqSq L k ^ 2 + 1)) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hLd) hcs
      _ = (2 : ℝ) ^ (m + 2) *
            (L ^ d * (1 + periodicFreqSq L k) ^ m *
                ((-(periodicFreqSq L k * torusCosCoeff u.val k)) ^ 2 +
                  (-(periodicFreqSq L k * torusSinCoeff u.val k)) ^ 2) +
              L ^ d * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
  have hsum_sq : ‖periodicLaplacianL d L m u‖ ^ 2 + ‖PeriodicSobolev.toL2 u‖ ^ 2 ≤
      (‖periodicLaplacianL d L m u‖ + ‖PeriodicSobolev.toL2 u‖) ^ 2 := by
    nlinarith [norm_nonneg (periodicLaplacianL d L m u), norm_nonneg (PeriodicSobolev.toL2 u)]
  have htot : ‖u‖ ^ 2 ≤ (C * (‖periodicLaplacianL d L m u‖ + ‖PeriodicSobolev.toL2 u‖)) ^ 2 := by
    rw [mul_pow]
    exact hsq.trans (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg C))
  nlinarith [norm_nonneg u,
    mul_nonneg hC.le (add_nonneg (norm_nonneg (periodicLaplacianL d L m u))
      (norm_nonneg (PeriodicSobolev.toL2 u)))]

/-- **Non-resonant shifted biharmonic coercivity**:
when `∀ k ≠ 0, periodicFreqSq L k ≠ 1`, there exists `C > 0` such that every zero-mean
`u ∈ H⁴_per([0, L]^d)` satisfies `‖u‖ ≤ C * ‖toL2 ((Δ + I)² u)‖`, where `(Δ + I)²` has Fourier
symbol `(1 - periodicFreqSq L k)²`. -/
theorem norm_le_of_shiftedBiharmonic (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]
    (hNonRes : ∀ k : Fin d → ℤ, k ≠ 0 → periodicFreqSq L k ≠ 1) :
    ∃ C > 0, ∀ u : PeriodicSobolev d L 4,
      IsPeriodicZeroMean (PeriodicSobolev.toL2 u) →
        ‖u‖ ≤ C * ‖PeriodicSobolev.toL2
          (periodicMultiplierCLM (d := d) (L := L) (m := 0) (s := 2)
            (fun k ↦ (1 - periodicFreqSq L k) ^ 2)
            (fun k ↦ by simp)
            ⟨1, fun k ↦ by
              rw [abs_of_nonneg (sq_nonneg _), one_mul]
              have hx := periodicFreqSq_nonneg L k
              nlinarith⟩
            u)‖ := by
  have hgap : ∃ c > 0, ∀ k : Fin d → ℤ, k ≠ 0 →
      c * (1 + periodicFreqSq L k) ^ 2 ≤ (1 - periodicFreqSq L k) ^ 2 := by
    let R : ℕ := Nat.ceil (Real.sqrt 2 * L / (2 * Real.pi)) + 1
    let box : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
    let bad : Finset (Fin d → ℤ) := box.filter fun k ↦ k ≠ 0
    have hlow_outside : ∀ k : Fin d → ℤ, k ∉ box → 2 < periodicFreqSq L k := by
      intro k hk
      have hR_le : Real.sqrt 2 * L / (2 * Real.pi) ≤ (R : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hex : ∃ i : Fin d, (R : ℝ) < |(k i : ℝ)| := by
        by_contra hall
        push Not at hall
        apply hk
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hi := abs_le.1 (hall i)
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      obtain ⟨i, hi⟩ := hex
      have hpi : 0 < 2 * Real.pi / L := div_pos (by positivity) hL.out
      have hmul : Real.sqrt 2 < 2 * Real.pi / L * |(k i : ℝ)| := by
        have h1 : Real.sqrt 2 * L / (2 * Real.pi) < |(k i : ℝ)| := lt_of_le_of_lt hR_le hi
        have h2 : 2 * Real.pi / L * (Real.sqrt 2 * L / (2 * Real.pi)) = Real.sqrt 2 := by
          field_simp [hL.out.ne', Real.pi_ne_zero]
        rw [← h2]
        exact mul_lt_mul_of_pos_left h1 hpi
      have hsq : 2 < (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
        have hlt := pow_lt_pow_left₀ hmul (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow, sq_abs] at hlt
        have heq : (2 * Real.pi / L) ^ 2 * (k i : ℝ) ^ 2 = (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
          ring
        rwa [heq] at hlt
      rw [periodicFreqSq_def]
      exact lt_of_lt_of_le hsq
        (Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
    let q : (Fin d → ℤ) → ℝ := fun k ↦
      (1 - periodicFreqSq L k) ^ 2 / (1 + periodicFreqSq L k) ^ 2
    have hq_pos : ∀ k : Fin d → ℤ, k ≠ 0 → 0 < q k := fun k hk ↦
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 (hNonRes k hk).symm))
        (one_add_periodicFreqSq_pow_pos L 2 k)
    let c : ℝ := if h : bad.Nonempty then min (1 / 9 : ℝ) (bad.inf' h q) else (1 / 9 : ℝ)
    have hc_pos : 0 < c := by
      dsimp only [c]
      split_ifs with h
      · refine lt_min (by norm_num) ?_
        rw [Finset.lt_inf'_iff]
        exact fun k hk ↦ hq_pos k (Finset.mem_filter.1 hk).2
      · norm_num
    refine ⟨c, hc_pos, fun k hk ↦ ?_⟩
    have hq_ge : c ≤ q k := by
      by_cases hbox : k ∈ box
      · have hmem : k ∈ bad := Finset.mem_filter.2 ⟨hbox, hk⟩
        have hne : bad.Nonempty := ⟨k, hmem⟩
        simp only [c, hne, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le q hmem)
      · have hgt : 2 < periodicFreqSq L k := hlow_outside k hbox
        have hc_le : c ≤ 1 / 9 := by
          dsimp only [c]
          split_ifs with h
          · exact min_le_left _ _
          · exact le_rfl
        have h19 : (1 / 9 : ℝ) ≤ q k := by
          rw [le_div_iff₀ (one_add_periodicFreqSq_pow_pos L 2 k)]
          nlinarith
        exact hc_le.trans h19
    exact (le_div_iff₀ (one_add_periodicFreqSq_pow_pos L 2 k)).1 hq_ge
  obtain ⟨c, hc, hgap⟩ := hgap
  refine ⟨c⁻¹, inv_pos.2 hc, fun u hu ↦ ?_⟩
  let M := periodicMultiplierCLM (d := d) (L := L) (m := 0) (s := 2)
    (fun k ↦ (1 - periodicFreqSq L k) ^ 2)
    (fun k ↦ by simp)
    ⟨1, fun k ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      have hx := periodicFreqSq_nonneg L k
      nlinarith⟩
  have hsq : c ^ 2 * ‖u‖ ^ 2 ≤ ‖PeriodicSobolev.toL2 (M u)‖ ^ 2 := by
    rw [PeriodicSobolev.toL2_apply]
    have h1 := (PeriodicSobolev.hasSum_norm_sq u).mul_left (c ^ 2)
    have h2 := hasSum_norm_sq_periodicBoxMeasure hL.out (M u).val
    refine hasSum_le (fun k ↦ ?_) h1 h2
    simp only [M, torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM]
    by_cases hk : k = 0
    · subst hk
      rw [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff] at hu
      simp [hu, torusSinCoeff_zero]
    · have hgk := hgap k hk
      have hgk2 : c ^ 2 * (1 + periodicFreqSq L k) ^ 4 ≤ ((1 - periodicFreqSq L k) ^ 2) ^ 2 := by
        have hnn : 0 ≤ c * (1 + periodicFreqSq L k) ^ 2 :=
          mul_nonneg hc.le (one_add_periodicFreqSq_pow_pos L 2 k).le
        have hp := pow_le_pow_left₀ hnn hgk 2
        rw [mul_pow, ← pow_mul] at hp
        exact hp
      have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      calc
        c ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ 4 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
            = L ^ d * (c ^ 2 * (1 + periodicFreqSq L k) ^ 4) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
        _ ≤ L ^ d * ((1 - periodicFreqSq L k) ^ 2) ^ 2 *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgk2 hLd) hcs
        _ = L ^ d * (((1 - periodicFreqSq L k) ^ 2 * torusCosCoeff u.val k) ^ 2 +
              ((1 - periodicFreqSq L k) ^ 2 * torusSinCoeff u.val k) ^ 2) := by ring
  have hlin : c * ‖u‖ ≤ ‖PeriodicSobolev.toL2 (M u)‖ := by
    have hsq' : (c * ‖u‖) ^ 2 ≤ ‖PeriodicSobolev.toL2 (M u)‖ ^ 2 := by rw [mul_pow]; exact hsq
    nlinarith [mul_nonneg hc.le (norm_nonneg u), norm_nonneg (PeriodicSobolev.toL2 (M u))]
  exact (le_inv_mul_iff₀ hc).2 hlin

end EllipticIsomorphisms

end UnitAddTorus
