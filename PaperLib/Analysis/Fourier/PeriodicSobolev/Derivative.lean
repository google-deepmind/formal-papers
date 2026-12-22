module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Periodic Sobolev Spaces on Scaled Tori: Spectral Derivatives and Bounded Multiplication

This module develops general-order real even and odd Fourier spectral operators on
`UnitAddTorus.PeriodicSobolev d L m` ($H^m_{\mathrm{per}}([0, L]^d)$), extends the first-order
periodic partial derivatives `UnitAddTorus.periodicPartialDeriv`
($\partial_j : H^{m+1}_{\mathrm{per}}([0, L]^d) \to H^m_{\mathrm{per}}([0, L]^d)$, imported from
`PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient`) with spectral identification, Sobolev
compatibility, integration by parts, Laplacian factorization, and 1D kernel characterizations for
all dimensions `d : ℕ`, periods `L > 0`, and regularity orders `m : ℕ`, and develops bounded
pointwise multiplication by real $L^\infty$ functions on real $L^2$ spaces.

## Main declarations

* `UnitAddTorus.periodicSpectralCLM`, `UnitAddTorus.torusCosCoeff_periodicSpectralCLM`,
  `UnitAddTorus.torusSinCoeff_periodicSpectralCLM`, `UnitAddTorus.norm_periodicSpectralCLM_le`,
  `UnitAddTorus.periodicSpectralCLM_congr`, `UnitAddTorus.inner_toL2_periodicSpectralCLM_symm`,
  `UnitAddTorus.inner_toL2_periodicSpectralCLM_nonneg`, `UnitAddTorus.periodicSpectralCLM_comp`,
  `UnitAddTorus.isCompactOperator_toL2_comp_periodicSpectralCLM`:
  general-order even real Fourier spectral operators $H^{m_1}_{\mathrm{per}} \to
  H^{m_2}_{\mathrm{per}}$, norm bounds, $L^2$-symmetry/positivity, composition, and compactness
  into $L^2$ for $m_2 > 0$.
* `UnitAddTorus.periodicOddSpectralCLM`, `UnitAddTorus.torusCosCoeff_periodicOddSpectralCLM`,
  `UnitAddTorus.torusSinCoeff_periodicOddSpectralCLM`,
  `UnitAddTorus.norm_periodicOddSpectralCLM_le`, `UnitAddTorus.periodicOddSpectralCLM_congr`,
  `UnitAddTorus.isPeriodicZeroMean_toL2_periodicOddSpectralCLM`,
  `UnitAddTorus.inner_toL2_periodicOddSpectralCLM_skew`,
  `UnitAddTorus.periodicSpectralCLM_comp_periodicOddSpectralCLM`,
  `UnitAddTorus.periodicOddSpectralCLM_comp_periodicSpectralCLM`,
  `UnitAddTorus.periodicOddSpectralCLM_comp_periodicOddSpectralCLM`:
  general-order odd real Fourier spectral operators acting by
  $(c_k, s_k) \mapsto (-\beta_k s_k, \beta_k c_k)$, zero-mean range, $L^2$-skew-symmetry, and
  even/odd composition algebra.
* `UnitAddTorus.periodicPartialDeriv_eq_periodicOddSpectralCLM`,
  `UnitAddTorus.isPeriodicZeroMean_toL2_periodicPartialDeriv`,
  `UnitAddTorus.periodicPartialDeriv_toLower`,
  `UnitAddTorus.inner_toL2_periodicPartialDeriv_skew`,
  `UnitAddTorus.sum_inner_toL2_periodicPartialDeriv_eq_periodicGradInner`,
  `UnitAddTorus.norm_sq_toL2_periodicPartialDeriv_oneD`,
  `UnitAddTorus.sum_periodicPartialDeriv_sq_eq_periodicLaplacianL`,
  `UnitAddTorus.periodicPartialDeriv_sq_eq_periodicLaplacianL_oneD`,
  `UnitAddTorus.periodicPartialDeriv_eq_zero_iff_oneD`,
  `UnitAddTorus.exists_nontrivial_periodicPartialDeriv_witness`:
  spectral identification, integration by parts, gradient inner product and Laplacian factorization
  identities, 1D kernel characterization, and concrete nontriviality witnesses for
  `UnitAddTorus.periodicPartialDeriv`.
* `MeasureTheory.Lp.lpInfMulL2CLM`, `MeasureTheory.Lp.lpInfMulL2CLM_ae`,
  `MeasureTheory.Lp.lpInfMulL2CLM_apply`, `MeasureTheory.Lp.norm_lpInfMulL2CLM_apply_le`,
  `MeasureTheory.Lp.norm_lpInfMulL2CLM_le`, `MeasureTheory.Lp.lpInfMulL2CLM_add`,
  `MeasureTheory.Lp.lpInfMulL2CLM_smul`, `MeasureTheory.Lp.lpInfMulL2CLM_zero`,
  `MeasureTheory.Lp.lpInfMulL2CLM_const`, `MeasureTheory.Lp.inner_lpInfMulL2CLM_left`,
  `MeasureTheory.Lp.inner_lpInfMulL2CLM_self_nonneg`, `MeasureTheory.Lp.lpInfMulL2CLM_congr_ae`:
  bounded real $L^\infty$ multiplication operators on $L^2(\mu; \mathbb{R})$ via Hölder's
  inequality.

## References

* Vishal Vasan, Manisha, Didier Auroux, *Ocean-depth measurement using shallow-water wave
  models*, arXiv:2106.00964 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 1. General-Order Real Even Spectral Operators -/

section SpectralOperators

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem norm_le_of_coeff_bound {m₁ m₂ : ℕ} {u : PeriodicSobolev d L m₁}
    {v : PeriodicSobolev d L m₂} {C : ℝ} (hC0 : 0 ≤ C)
    (hpt : ∀ k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ m₂ *
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2) ≤
        C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    have hhs := (PeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2)
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq v) hhs
    have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
    calc
      L ^ d * (1 + periodicFreqSq L k) ^ m₂ *
          (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)
          = L ^ d * ((1 + periodicFreqSq L k) ^ m₂ *
              (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) := by ring
      _ ≤ L ^ d * (C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
          mul_le_mul_of_nonneg_left (hpt k) hLd
      _ = C ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ m₁ *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
  nlinarith [norm_nonneg v, mul_nonneg hC0 (norm_nonneg u)]

omit hL in
private theorem mul_coeff_sq_bound {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ) {C : ℝ}
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (a b : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m₂ * ((σ k * a) ^ 2 + (σ k * b) ^ 2) ≤
      C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * (a ^ 2 + b ^ 2)) := by
  have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  calc
    (1 + periodicFreqSq L k) ^ m₂ * ((σ k * a) ^ 2 + (σ k * b) ^ 2)
        = (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 * (a ^ 2 + b ^ 2) := by ring
    _ ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁ * (a ^ 2 + b ^ 2) :=
        mul_le_mul_of_nonneg_right (hBound k) hab
    _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * (a ^ 2 + b ^ 2)) := by ring

/-- General-order real even Fourier spectral operator
`PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂`, multiplying both cosine and sine Fourier
coefficients of wavevector `k` by `σ k`. -/
def periodicSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂ :=
  have hsum_u (u : PeriodicSobolev d L m₁) :
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ m₂ *
          ((σ k * torusCosCoeff u.val k) ^ 2 + (σ k * torusSinCoeff u.val k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m₂ k).le (by positivity))
      (fun k ↦ mul_coeff_sq_bound σ hBound (torusCosCoeff u.val k) (torusSinCoeff u.val k) k)
      (((memPeriodicSobolev_iff L m₁ u.val).1 u.mem).mul_left (C ^ 2))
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
      refine norm_le_of_coeff_bound hC0 fun k ↦ ?_
      dsimp only [f]
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      exact mul_coeff_sq_bound σ hBound (torusCosCoeff u.val k) (torusSinCoeff u.val k) k

/-- Cosine Fourier coefficients of `periodicSpectralCLM`. -/
@[simp]
theorem torusCosCoeff_periodicSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
    torusCosCoeff (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u).val k =
      σ k * torusCosCoeff u.val k := by
  unfold periodicSpectralCLM
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `periodicSpectralCLM`. -/
@[simp]
theorem torusSinCoeff_periodicSpectralCLM {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
    torusSinCoeff (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u).val k =
      σ k * torusSinCoeff u.val k := by
  unfold periodicSpectralCLM
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Norm bound for `periodicSpectralCLM` with respect to any symbol bound `C' ≥ 0`. -/
theorem norm_periodicSpectralCLM_le {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    {C' : ℝ} (hC'0 : 0 ≤ C')
    (hBound' : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C' ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) :
    ‖periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u‖ ≤ C' * ‖u‖ :=
  norm_le_of_coeff_bound hC'0 fun k ↦ by
    rw [torusCosCoeff_periodicSpectralCLM, torusSinCoeff_periodicSpectralCLM]
    exact mul_coeff_sq_bound σ hBound' (torusCosCoeff u.val k) (torusSinCoeff u.val k) k

/-- Congruence of `periodicSpectralCLM` under pointwise equality of even symbols. -/
theorem periodicSpectralCLM_congr {m₁ m₂ : ℕ} {σ₁ σ₂ : (Fin d → ℤ) → ℝ}
    (hEq : ∀ k, σ₁ k = σ₂ k)
    (hEven₁ : ∀ k, σ₁ (-k) = σ₁ k) (hEven₂ : ∀ k, σ₂ (-k) = σ₂ k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hBound₁ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ₁ k ^ 2 ≤
      C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (hBound₂ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ₂ k ^ 2 ≤
      C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    periodicSpectralCLM (d := d) (L := L) σ₁ hEven₁ hC₁ hBound₁ =
      periodicSpectralCLM (d := d) (L := L) σ₂ hEven₂ hC₂ hBound₂ := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [hEq k]
  · simp [hEq k]

/-- `L²`-symmetry of a general-order real even spectral operator `periodicSpectralCLM`. -/
theorem inner_toL2_periodicSpectralCLM_symm {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u v : PeriodicSobolev d L m₁) :
    ⟪PeriodicSobolev.toL2 (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u),
        PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 u,
        PeriodicSobolev.toL2 (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out
    (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u).val v.val
  have h2 := hasSum_inner_periodicBoxMeasure hL.out u.val
    (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound v).val
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_periodicSpectralCLM, torusSinCoeff_periodicSpectralCLM]
  ring

/-- `L²`-nonnegativity of `periodicSpectralCLM` when its symbol is pointwise nonnegative. -/
theorem inner_toL2_periodicSpectralCLM_nonneg {m₁ m₂ : ℕ} (σ : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (hNonneg : ∀ k, 0 ≤ σ k) (u : PeriodicSobolev d L m₁) :
    0 ≤ ⟪PeriodicSobolev.toL2 (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u),
      PeriodicSobolev.toL2 u⟫_ℝ := by
  have h1 := hasSum_inner_periodicBoxMeasure hL.out
    (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound u).val u.val
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, ← h1.tsum_eq]
  refine tsum_nonneg fun k ↦ ?_
  rw [torusCosCoeff_periodicSpectralCLM, torusSinCoeff_periodicSpectralCLM]
  have hLd : 0 ≤ L ^ d := pow_nonneg hL.out.le d
  have hσ : 0 ≤ σ k := hNonneg k
  have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
  calc
    0 ≤ L ^ d * σ k * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
      mul_nonneg (mul_nonneg hLd hσ) hcs
    _ = L ^ d * (σ k * torusCosCoeff u.val k * torusCosCoeff u.val k +
          σ k * torusSinCoeff u.val k * torusSinCoeff u.val k) := by ring

/-- Composition of two real even spectral operators multiplies their symbols. -/
theorem periodicSpectralCLM_comp {m₁ m₂ m₃ : ℕ}
    (σ₁ σ₂ : (Fin d → ℤ) → ℝ)
    (hEven₁ : ∀ k, σ₁ (-k) = σ₁ k) (hEven₂ : ∀ k, σ₂ (-k) = σ₂ k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hBound₁ : ∀ k, (1 + periodicFreqSq L k) ^ m₃ * σ₁ k ^ 2 ≤
      C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂)
    (hBound₂ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ₂ k ^ 2 ≤
      C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    (periodicSpectralCLM (d := d) (L := L) σ₁ hEven₁ hC₁ hBound₁).comp
        (periodicSpectralCLM (d := d) (L := L) σ₂ hEven₂ hC₂ hBound₂) =
      periodicSpectralCLM (d := d) (L := L) (fun k ↦ σ₁ k * σ₂ k)
        (fun k ↦ by rw [hEven₁ k, hEven₂ k]) (mul_nonneg hC₁ hC₂)
        (fun k ↦ by
          calc
            (1 + periodicFreqSq L k) ^ m₃ * (σ₁ k * σ₂ k) ^ 2
                = ((1 + periodicFreqSq L k) ^ m₃ * σ₁ k ^ 2) * σ₂ k ^ 2 := by ring
            _ ≤ (C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂) * σ₂ k ^ 2 :=
                mul_le_mul_of_nonneg_right (hBound₁ k) (sq_nonneg _)
            _ = C₁ ^ 2 * ((1 + periodicFreqSq L k) ^ m₂ * σ₂ k ^ 2) := by ring
            _ ≤ C₁ ^ 2 * (C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :=
                mul_le_mul_of_nonneg_left (hBound₂ k) (sq_nonneg _)
            _ = (C₁ * C₂) ^ 2 * (1 + periodicFreqSq L k) ^ m₁ := by ring) := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [mul_assoc]
  · simp [mul_assoc]

/-- For `0 < m₂`, composing `PeriodicSobolev.toL2` with `periodicSpectralCLM` produces a compact
operator into `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem isCompactOperator_toL2_comp_periodicSpectralCLM {m₁ m₂ : ℕ} (hm₂ : 0 < m₂)
    (σ : (Fin d → ℤ) → ℝ) (hEven : ∀ k, σ (-k) = σ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    IsCompactOperator
      (PeriodicSobolev.toL2.comp
        (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound)) := by
  have hcomp : PeriodicSobolev.toL2.comp
        (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound) =
      (PeriodicSobolev.toL2.comp (PeriodicSobolev.toLower (Nat.zero_le m₂))).comp
        (periodicSpectralCLM (d := d) (L := L) σ hEven hC0 hBound) := by
    ext1 u
    exact (PeriodicSobolev.toL2_toLower (Nat.zero_le m₂) _).symm
  rw [hcomp]
  exact ((PeriodicSobolev.isCompactOperator_toLower hm₂).clm_comp PeriodicSobolev.toL2).comp_clm _

end SpectralOperators

/-! ### 2. General-Order Real Odd Spectral Operators -/

section OddSpectralOperators

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

omit hL in
private theorem odd_coeff_sq_bound {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ) {C : ℝ}
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (a b : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m₂ * ((-(β k * b)) ^ 2 + (β k * a) ^ 2) ≤
      C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * (a ^ 2 + b ^ 2)) := by
  have hab : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  calc
    (1 + periodicFreqSq L k) ^ m₂ * ((-(β k * b)) ^ 2 + (β k * a) ^ 2)
        = (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 * (a ^ 2 + b ^ 2) := by ring
    _ ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ m₁ * (a ^ 2 + b ^ 2) :=
        mul_le_mul_of_nonneg_right (hBound k) hab
    _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ m₁ * (a ^ 2 + b ^ 2)) := by ring

/-- General-order real odd Fourier spectral operator
`PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂` for an odd symbol `β (-k) = -β k`, acting
on Fourier coefficients via `c_k ↦ -(β k * s_k)` and `s_k ↦ β k * c_k`. -/
def periodicOddSpectralCLM {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ) (hOdd : ∀ k, β (-k) = -β k)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    PeriodicSobolev d L m₁ →L[ℝ] PeriodicSobolev d L m₂ :=
  have hsum_u (u : PeriodicSobolev d L m₁) :
      Summable fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ m₂ *
          ((-(β k * torusSinCoeff u.val k)) ^ 2 + (β k * torusCosCoeff u.val k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m₂ k).le (by positivity))
      (fun k ↦ odd_coeff_sq_bound β hBound (torusCosCoeff u.val k) (torusSinCoeff u.val k) k)
      (((memPeriodicSobolev_iff L m₁ u.val).1 u.mem).mul_left (C ^ 2))
  let f : PeriodicSobolev d L m₁ → PeriodicSobolev d L m₂ := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ -(β k * torusSinCoeff u.val k))
      (fun k ↦ β k * torusCosCoeff u.val k)
      (fun k ↦ by rw [hOdd k, torusSinCoeff_neg]; ring)
      (fun k ↦ by rw [hOdd k, torusCosCoeff_neg]; ring)
      (hsum_u u)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
        · simp only [f, PeriodicSobolev.val_add, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
      map_smul' := fun r u ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            torusCosCoeff_smul_periodic hL.out, torusSinCoeff_smul_periodic hL.out]
          ring
        · simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
            torusCosCoeff_smul_periodic hL.out, torusSinCoeff_smul_periodic hL.out]
          ring }
    C fun u ↦ by
      change ‖f u‖ ≤ C * ‖u‖
      refine norm_le_of_coeff_bound hC0 fun k ↦ ?_
      dsimp only [f]
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      exact odd_coeff_sq_bound β hBound (torusCosCoeff u.val k) (torusSinCoeff u.val k) k

/-- Cosine Fourier coefficients of `periodicOddSpectralCLM`. -/
@[simp]
theorem torusCosCoeff_periodicOddSpectralCLM {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ)
    (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
    torusCosCoeff (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound u).val k =
      -(β k * torusSinCoeff u.val k) := by
  unfold periodicOddSpectralCLM
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `periodicOddSpectralCLM`. -/
@[simp]
theorem torusSinCoeff_periodicOddSpectralCLM {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ)
    (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) (k : Fin d → ℤ) :
    torusSinCoeff (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound u).val k =
      β k * torusCosCoeff u.val k := by
  unfold periodicOddSpectralCLM
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Norm bound for `periodicOddSpectralCLM` with respect to any symbol bound `C' ≥ 0`. -/
theorem norm_periodicOddSpectralCLM_le {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ)
    (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    {C' : ℝ} (hC'0 : 0 ≤ C')
    (hBound' : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C' ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) :
    ‖periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound u‖ ≤ C' * ‖u‖ :=
  norm_le_of_coeff_bound hC'0 fun k ↦ by
    rw [torusCosCoeff_periodicOddSpectralCLM, torusSinCoeff_periodicOddSpectralCLM]
    exact odd_coeff_sq_bound β hBound' (torusCosCoeff u.val k) (torusSinCoeff u.val k) k

/-- Congruence of `periodicOddSpectralCLM` under pointwise equality of odd symbols. -/
theorem periodicOddSpectralCLM_congr {m₁ m₂ : ℕ} {β₁ β₂ : (Fin d → ℤ) → ℝ}
    (hEq : ∀ k, β₁ k = β₂ k)
    (hOdd₁ : ∀ k, β₁ (-k) = -β₁ k) (hOdd₂ : ∀ k, β₂ (-k) = -β₂ k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hBound₁ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β₁ k ^ 2 ≤
      C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (hBound₂ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β₂ k ^ 2 ≤
      C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    periodicOddSpectralCLM (d := d) (L := L) β₁ hOdd₁ hC₁ hBound₁ =
      periodicOddSpectralCLM (d := d) (L := L) β₂ hOdd₂ hC₂ hBound₂ := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [hEq k]
  · simp [hEq k]

/-- Every odd spectral operator `periodicOddSpectralCLM` maps into zero-mean functions since
`β 0 = 0`. -/
theorem isPeriodicZeroMean_toL2_periodicOddSpectralCLM {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ)
    (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u : PeriodicSobolev d L m₁) :
    IsPeriodicZeroMean
      (PeriodicSobolev.toL2 (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound u)) := by
  have hβ0 : β 0 = 0 := by
    have h0 := hOdd 0
    rw [neg_zero] at h0
    linarith
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicOddSpectralCLM,
    hβ0, zero_mul, neg_zero]

/-- `L²`-skew-symmetry of a real odd spectral operator `periodicOddSpectralCLM`. -/
theorem inner_toL2_periodicOddSpectralCLM_skew {m₁ m₂ : ℕ} (β : (Fin d → ℤ) → ℝ)
    (hOdd : ∀ k, β (-k) = -β k) {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ m₁)
    (u v : PeriodicSobolev d L m₁) :
    ⟪PeriodicSobolev.toL2 (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound u),
        PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪PeriodicSobolev.toL2 u,
        PeriodicSobolev.toL2
          (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  have h1 := hasSum_inner_periodicBoxMeasure hL.out
    (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound u).val v.val
  have h2 := (hasSum_inner_periodicBoxMeasure hL.out u.val
    (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC0 hBound v).val).neg
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_periodicOddSpectralCLM, torusSinCoeff_periodicOddSpectralCLM]
  ring

/-- Composing an even spectral operator on the left with an odd spectral operator yields the odd
spectral operator with product symbol `σ * β`. -/
theorem periodicSpectralCLM_comp_periodicOddSpectralCLM {m₁ m₂ m₃ : ℕ}
    (σ β : (Fin d → ℤ) → ℝ)
    (hEven : ∀ k, σ (-k) = σ k) (hOdd : ∀ k, β (-k) = -β k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hBound₁ : ∀ k, (1 + periodicFreqSq L k) ^ m₃ * σ k ^ 2 ≤
      C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂)
    (hBound₂ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β k ^ 2 ≤
      C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    (periodicSpectralCLM (d := d) (L := L) σ hEven hC₁ hBound₁).comp
        (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC₂ hBound₂) =
      periodicOddSpectralCLM (d := d) (L := L) (fun k ↦ σ k * β k)
        (fun k ↦ by rw [hEven k, hOdd k, mul_neg]) (mul_nonneg hC₁ hC₂)
        (fun k ↦ by
          calc
            (1 + periodicFreqSq L k) ^ m₃ * (σ k * β k) ^ 2
                = ((1 + periodicFreqSq L k) ^ m₃ * σ k ^ 2) * β k ^ 2 := by ring
            _ ≤ (C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂) * β k ^ 2 :=
                mul_le_mul_of_nonneg_right (hBound₁ k) (sq_nonneg _)
            _ = C₁ ^ 2 * ((1 + periodicFreqSq L k) ^ m₂ * β k ^ 2) := by ring
            _ ≤ C₁ ^ 2 * (C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :=
                mul_le_mul_of_nonneg_left (hBound₂ k) (sq_nonneg _)
            _ = (C₁ * C₂) ^ 2 * (1 + periodicFreqSq L k) ^ m₁ := by ring) := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [mul_assoc]
  · simp [mul_assoc]

/-- Composing an odd spectral operator on the left with an even spectral operator yields the odd
spectral operator with product symbol `β * σ`. -/
theorem periodicOddSpectralCLM_comp_periodicSpectralCLM {m₁ m₂ m₃ : ℕ}
    (β σ : (Fin d → ℤ) → ℝ)
    (hOdd : ∀ k, β (-k) = -β k) (hEven : ∀ k, σ (-k) = σ k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hBound₁ : ∀ k, (1 + periodicFreqSq L k) ^ m₃ * β k ^ 2 ≤
      C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂)
    (hBound₂ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2 ≤
      C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    (periodicOddSpectralCLM (d := d) (L := L) β hOdd hC₁ hBound₁).comp
        (periodicSpectralCLM (d := d) (L := L) σ hEven hC₂ hBound₂) =
      periodicOddSpectralCLM (d := d) (L := L) (fun k ↦ β k * σ k)
        (fun k ↦ by rw [hOdd k, hEven k, neg_mul]) (mul_nonneg hC₁ hC₂)
        (fun k ↦ by
          calc
            (1 + periodicFreqSq L k) ^ m₃ * (β k * σ k) ^ 2
                = ((1 + periodicFreqSq L k) ^ m₃ * β k ^ 2) * σ k ^ 2 := by ring
            _ ≤ (C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂) * σ k ^ 2 :=
                mul_le_mul_of_nonneg_right (hBound₁ k) (sq_nonneg _)
            _ = C₁ ^ 2 * ((1 + periodicFreqSq L k) ^ m₂ * σ k ^ 2) := by ring
            _ ≤ C₁ ^ 2 * (C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :=
                mul_le_mul_of_nonneg_left (hBound₂ k) (sq_nonneg _)
            _ = (C₁ * C₂) ^ 2 * (1 + periodicFreqSq L k) ^ m₁ := by ring) := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [mul_assoc]
  · simp [mul_assoc]

/-- Composing two odd spectral operators yields the even spectral operator with negated product
symbol `-(β₁ * β₂)`. -/
theorem periodicOddSpectralCLM_comp_periodicOddSpectralCLM {m₁ m₂ m₃ : ℕ}
    (β₁ β₂ : (Fin d → ℤ) → ℝ)
    (hOdd₁ : ∀ k, β₁ (-k) = -β₁ k) (hOdd₂ : ∀ k, β₂ (-k) = -β₂ k)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hBound₁ : ∀ k, (1 + periodicFreqSq L k) ^ m₃ * β₁ k ^ 2 ≤
      C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂)
    (hBound₂ : ∀ k, (1 + periodicFreqSq L k) ^ m₂ * β₂ k ^ 2 ≤
      C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :
    (periodicOddSpectralCLM (d := d) (L := L) β₁ hOdd₁ hC₁ hBound₁).comp
        (periodicOddSpectralCLM (d := d) (L := L) β₂ hOdd₂ hC₂ hBound₂) =
      periodicSpectralCLM (d := d) (L := L) (fun k ↦ -(β₁ k * β₂ k))
        (fun k ↦ by rw [hOdd₁ k, hOdd₂ k, neg_mul_neg]) (mul_nonneg hC₁ hC₂)
        (fun k ↦ by
          calc
            (1 + periodicFreqSq L k) ^ m₃ * (-(β₁ k * β₂ k)) ^ 2
                = ((1 + periodicFreqSq L k) ^ m₃ * β₁ k ^ 2) * β₂ k ^ 2 := by ring
            _ ≤ (C₁ ^ 2 * (1 + periodicFreqSq L k) ^ m₂) * β₂ k ^ 2 :=
                mul_le_mul_of_nonneg_right (hBound₁ k) (sq_nonneg _)
            _ = C₁ ^ 2 * ((1 + periodicFreqSq L k) ^ m₂ * β₂ k ^ 2) := by ring
            _ ≤ C₁ ^ 2 * (C₂ ^ 2 * (1 + periodicFreqSq L k) ^ m₁) :=
                mul_le_mul_of_nonneg_left (hBound₂ k) (sq_nonneg _)
            _ = (C₁ * C₂) ^ 2 * (1 + periodicFreqSq L k) ^ m₁ := by ring) := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [ContinuousLinearMap.comp_apply, torusCosCoeff_periodicOddSpectralCLM,
      torusSinCoeff_periodicOddSpectralCLM, torusCosCoeff_periodicSpectralCLM]
    ring
  · simp only [ContinuousLinearMap.comp_apply, torusSinCoeff_periodicOddSpectralCLM,
      torusCosCoeff_periodicOddSpectralCLM, torusSinCoeff_periodicSpectralCLM]
    ring

end OddSpectralOperators

/-! ### 3. First-Order Periodic Partial Derivatives -/

section PartialDerivative

private theorem partialDeriv_symbol_bound {d : ℕ} (L : ℝ) (j : Fin d) (m : ℕ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m * (2 * Real.pi * (k j : ℝ) / L) ^ 2 ≤
      1 ^ 2 * (1 + periodicFreqSq L k) ^ (m + 1) := by
  have hterm : (2 * Real.pi * (k j : ℝ) / L) ^ 2 ≤ periodicFreqSq L k := by
    rw [periodicFreqSq_def]
    exact Finset.single_le_sum
      (f := fun i : Fin d ↦ (2 * Real.pi * (k i : ℝ) / L) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hw : 0 ≤ (1 + periodicFreqSq L k) ^ m := (one_add_periodicFreqSq_pow_pos L m k).le
  calc
    (1 + periodicFreqSq L k) ^ m * (2 * Real.pi * (k j : ℝ) / L) ^ 2
        ≤ (1 + periodicFreqSq L k) ^ m * (1 + periodicFreqSq L k) :=
      mul_le_mul_of_nonneg_left (hterm.trans (by linarith)) hw
    _ = 1 ^ 2 * (1 + periodicFreqSq L k) ^ (m + 1) := by
      rw [one_pow, one_mul, pow_succ]

/-- The spectral partial derivative `periodicPartialDeriv d L m j` coincides with the odd
spectral multiplier `periodicOddSpectralCLM` of symbol `β k = 2π k_j / L`. -/
theorem periodicPartialDeriv_eq_periodicOddSpectralCLM (d : ℕ) (L : ℝ) [hL : Fact (0 < L)]
    (m : ℕ) (j : Fin d)
    (hOdd : ∀ k : Fin d → ℤ, 2 * Real.pi * ((-k) j : ℝ) / L = -(2 * Real.pi * (k j : ℝ) / L))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hBound : ∀ k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m * (2 * Real.pi * (k j : ℝ) / L) ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ (m + 1)) :
    periodicPartialDeriv d L m j =
      periodicOddSpectralCLM (d := d) (L := L) (m₁ := m + 1) (m₂ := m)
        (fun k ↦ 2 * Real.pi * (k j : ℝ) / L) hOdd hC0 hBound := by
  ext1 u
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [torusCosCoeff_periodicPartialDeriv, torusCosCoeff_periodicOddSpectralCLM]
  · simp [torusSinCoeff_periodicPartialDeriv, torusSinCoeff_periodicOddSpectralCLM]

/-- Every periodic partial derivative has zero spatial mean. -/
theorem isPeriodicZeroMean_toL2_periodicPartialDeriv {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (j : Fin d) {m : ℕ} (u : PeriodicSobolev d L (m + 1)) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (periodicPartialDeriv d L m j u)) :=
  isPeriodicZeroMean_periodicPartialDeriv j u

/-- `periodicPartialDeriv` commutes with the Sobolev inclusion `PeriodicSobolev.toLower`. -/
theorem periodicPartialDeriv_toLower {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (j : Fin d)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev d L (m₂ + 1)) :
    PeriodicSobolev.toLower h (periodicPartialDeriv d L m₂ j u) =
      periodicPartialDeriv d L m₁ j (PeriodicSobolev.toLower (Nat.add_le_add_right h 1) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp
  · simp

/-- Periodic integration by parts (`L²`-skew-symmetry) for first-order partial derivatives on
`PeriodicSobolev d L 1`. -/
theorem inner_toL2_periodicPartialDeriv_skew {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (j : Fin d) (u v : PeriodicSobolev d L 1) :
    ⟪PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j u), PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j v)⟫_ℝ := by
  rw [periodicPartialDeriv_eq_periodicOddSpectralCLM d L 0 j
    (fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg]; ring)
    zero_le_one (partialDeriv_symbol_bound L j 0)]
  exact inner_toL2_periodicOddSpectralCLM_skew _ _ _ _ u v

/-- Sum of `L²` inner products of first-order partial derivatives equals the spectral gradient
inner product `periodicGradInner`. -/
theorem sum_inner_toL2_periodicPartialDeriv_eq_periodicGradInner {d : ℕ} {L : ℝ}
    [hL : Fact (0 < L)] (u v : PeriodicSobolev d L 1) :
    ∑ j : Fin d, ⟪PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j u),
        PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j v)⟫_ℝ =
      periodicGradInner d L u v := by
  have hterm (j : Fin d) :
      HasSum (fun k : Fin d → ℤ ↦
          L ^ d * (2 * Real.pi * (k j : ℝ) / L) ^ 2 *
            (torusCosCoeff u.val k * torusCosCoeff v.val k +
              torusSinCoeff u.val k * torusSinCoeff v.val k))
        ⟪PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j u),
          PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j v)⟫_ℝ := by
    rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
    refine (hasSum_inner_periodicBoxMeasure hL.out (periodicPartialDeriv d L 0 j u).val
      (periodicPartialDeriv d L 0 j v).val).congr_fun fun k ↦ ?_
    rw [torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
      torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv]
    ring
  have hsum := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦ hterm j
  have hLHS : (fun k : Fin d → ℤ ↦ ∑ j : Fin d,
      L ^ d * (2 * Real.pi * (k j : ℝ) / L) ^ 2 *
        (torusCosCoeff u.val k * torusCosCoeff v.val k +
          torusSinCoeff u.val k * torusSinCoeff v.val k)) =
      fun k : Fin d → ℤ ↦ L ^ d * periodicFreqSq L k *
        (torusCosCoeff u.val k * torusCosCoeff v.val k +
          torusSinCoeff u.val k * torusSinCoeff v.val k) := funext fun k ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum, periodicFreqSq_def]
  rw [hLHS] at hsum
  exact hsum.unique (hasSum_periodicGradInner u v)

/-- In dimension `d = 1`, the squared `L²` norm of `periodicPartialDeriv 1 L 0 0 u` equals
`periodicGradEnergy 1 L u`. -/
theorem norm_sq_toL2_periodicPartialDeriv_oneD {L : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) :
    ‖PeriodicSobolev.toL2 (periodicPartialDeriv 1 L 0 0 u)‖ ^ 2 = periodicGradEnergy 1 L u := by
  have h := sum_inner_toL2_periodicPartialDeriv_eq_periodicGradInner u u
  rw [Fin.sum_univ_one, real_inner_self_eq_norm_sq] at h
  have heq : periodicGradEnergy 1 L u = periodicGradInner 1 L u u :=
    (hasSum_periodicGradEnergy u).unique (by simpa only [sq] using hasSum_periodicGradInner u u)
  exact h.trans heq.symm

/-- Sum of iterated coordinate partial derivatives equals the periodic Laplacian
`periodicLaplacianL`. -/
theorem sum_periodicPartialDeriv_sq_eq_periodicLaplacianL {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m : ℕ} (u : PeriodicSobolev d L (m + 2)) :
    ∑ j : Fin d, periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u) =
      periodicLaplacianL d L m u := by
  apply PeriodicSobolev.ext
  have hcos_sum (k : Fin d → ℤ) :
      torusCosCoeff (∑ j : Fin d,
          periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u)).val k =
        ∑ j : Fin d, torusCosCoeff
          (periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u)).val k := by
    simpa only [PeriodicSobolev.cosCoeffCLM_apply] using
      map_sum (PeriodicSobolev.cosCoeffCLM (d := d) (L := L) (m := m) k)
        (fun j ↦ periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u)) Finset.univ
  have hsin_sum (k : Fin d → ℤ) :
      torusSinCoeff (∑ j : Fin d,
          periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u)).val k =
        ∑ j : Fin d, torusSinCoeff
          (periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u)).val k := by
    simpa only [PeriodicSobolev.sinCoeffCLM_apply] using
      map_sum (PeriodicSobolev.sinCoeffCLM (d := d) (L := L) (m := m) k)
        (fun j ↦ periodicPartialDeriv d L m j (periodicPartialDeriv d L (m + 1) j u)) Finset.univ
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [hcos_sum k, torusCosCoeff_periodicLaplacianL, periodicFreqSq_def, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv]
    ring
  · rw [hsin_sum k, torusSinCoeff_periodicLaplacianL, periodicFreqSq_def, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [torusSinCoeff_periodicPartialDeriv, torusCosCoeff_periodicPartialDeriv]
    ring

/-- In dimension `d = 1`, the second partial derivative equals `periodicLaplacianL 1 L m`. -/
theorem periodicPartialDeriv_sq_eq_periodicLaplacianL_oneD {L : ℝ} [Fact (0 < L)]
    {m : ℕ} (u : PeriodicSobolev 1 L (m + 2)) :
    periodicPartialDeriv 1 L m 0 (periodicPartialDeriv 1 L (m + 1) 0 u) =
      periodicLaplacianL 1 L m u := by
  simpa only [Fin.sum_univ_one] using sum_periodicPartialDeriv_sq_eq_periodicLaplacianL u

/-- In dimension `d = 1`, `periodicPartialDeriv 1 L m 0 u = 0` if and only if the fluctuation
projection `periodicFluctProj 1 L (m + 1) u` vanishes (i.e., `u` is constant). -/
theorem periodicPartialDeriv_eq_zero_iff_oneD {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev 1 L (m + 1)) :
    periodicPartialDeriv 1 L m 0 u = 0 ↔ periodicFluctProj 1 L (m + 1) u = 0 := by
  constructor
  · intro h0
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
        torusCosCoeff_periodicFluctProj]
      by_cases hk : k = 0
      · simp [hk]
      · have hk0 : k 0 ≠ 0 := fun h ↦ hk (funext fun i ↦ by fin_cases i; exact h)
        have hsin := congrArg (fun w : PeriodicSobolev 1 L m ↦ torusSinCoeff w.val k) h0
        rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out,
          torusSinCoeff_periodicPartialDeriv] at hsin
        have hfac : 2 * Real.pi * (k 0 : ℝ) / L ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
            (Int.cast_ne_zero.2 hk0)) hL.out.ne'
        simp [hk, (mul_eq_zero.1 hsin).resolve_left hfac]
    · rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out,
        torusSinCoeff_periodicFluctProj]
      by_cases hk : k = 0
      · simp [hk]
      · have hk0 : k 0 ≠ 0 := fun h ↦ hk (funext fun i ↦ by fin_cases i; exact h)
        have hcos := congrArg (fun w : PeriodicSobolev 1 L m ↦ torusCosCoeff w.val k) h0
        rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
          torusCosCoeff_periodicPartialDeriv, neg_eq_zero] at hcos
        have hfac : 2 * Real.pi * (k 0 : ℝ) / L ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
            (Int.cast_ne_zero.2 hk0)) hL.out.ne'
        simp [hk, (mul_eq_zero.1 hcos).resolve_left hfac]
  · intro h0
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
        torusCosCoeff_periodicPartialDeriv, neg_eq_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · have hsin := congrArg (fun w : PeriodicSobolev 1 L (m + 1) ↦ torusSinCoeff w.val k) h0
        rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out,
          torusSinCoeff_periodicFluctProj] at hsin
        simp only [hk, ↓reduceIte] at hsin
        rw [hsin, mul_zero]
    · rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out,
        torusSinCoeff_periodicPartialDeriv]
      by_cases hk : k = 0
      · subst hk; simp
      · have hcos := congrArg (fun w : PeriodicSobolev 1 L (m + 1) ↦ torusCosCoeff w.val k) h0
        rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
          torusCosCoeff_periodicFluctProj] at hcos
        simp only [hk, ↓reduceIte] at hcos
        rw [hcos, mul_zero]

/-- Concrete nontriviality witness for `periodicPartialDeriv 1 L m 0`: the first cosine mode is
mapped to a nonzero pure sine mode, while a nonzero constant mode is annihilated. -/
theorem exists_nontrivial_periodicPartialDeriv_witness (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ∃ (uCos uConst : PeriodicSobolev 1 L (m + 1)),
      uCos ≠ 0 ∧
      torusCosCoeff uCos.val (fun _ ↦ 1) = 1 ∧
      (∀ k : Fin 1 → ℤ, torusSinCoeff uCos.val k = 0) ∧
      periodicPartialDeriv 1 L m 0 uCos ≠ 0 ∧
      (∀ k : Fin 1 → ℤ, torusCosCoeff (periodicPartialDeriv 1 L m 0 uCos).val k = 0) ∧
      torusSinCoeff (periodicPartialDeriv 1 L m 0 uCos).val (fun _ ↦ 1) = 2 * Real.pi / L ∧
      uConst ≠ 0 ∧
      periodicFluctProj 1 L (m + 1) uConst = 0 ∧
      periodicPartialDeriv 1 L m 0 uConst = 0 := by
  let k1 : Fin 1 → ℤ := fun _ ↦ 1
  have hk1_ne0 : k1 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k1] at this
  let uCos : PeriodicSobolev 1 L (m + 1) :=
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0)
      (fun k ↦ by
        by_cases h1 : k = k1
        · subst h1; simp
        · by_cases h2 : k = -k1
          · subst h2; simp
          · simp [h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
              show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)])
      (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2])
  let uConst : PeriodicSobolev 1 L (m + 1) :=
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ 0)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [hk])
  have huCos_k1 : torusCosCoeff uCos.val k1 = 1 := by
    simpa only [true_or, ↓reduceIte] using
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs (d := 1) (L := L) (m := m + 1)
        (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ k1
  have huCos_sin (k : Fin 1 → ℤ) : torusSinCoeff uCos.val k = 0 :=
    PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs (d := 1) (L := L) (m := m + 1)
      _ (fun _ ↦ 0) _ _ _ k
  have hderiv_sin :
      torusSinCoeff (periodicPartialDeriv 1 L m 0 uCos).val k1 = 2 * Real.pi / L := by
    rw [torusSinCoeff_periodicPartialDeriv, huCos_k1]
    simp [k1]
  have hderiv_ne0 : periodicPartialDeriv 1 L m 0 uCos ≠ 0 := by
    intro h0
    have hs := congrArg (fun w : PeriodicSobolev 1 L m ↦ torusSinCoeff w.val k1) h0
    rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out, hderiv_sin] at hs
    have hpos : 0 < 2 * Real.pi / L := div_pos (by positivity) hL.out
    linarith
  have huConst_fluct : periodicFluctProj 1 L (m + 1) uConst = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
        torusCosCoeff_periodicFluctProj]
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, uConst]
    · rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out,
        torusSinCoeff_periodicFluctProj]
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, uConst]
  refine ⟨uCos, uConst, ?_, huCos_k1, huCos_sin, hderiv_ne0, ?_, hderiv_sin, ?_,
    huConst_fluct, (periodicPartialDeriv_eq_zero_iff_oneD uConst).2 huConst_fluct⟩
  · intro h0
    have hc := congrArg (fun w : PeriodicSobolev 1 L (m + 1) ↦ torusCosCoeff w.val k1) h0
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out, huCos_k1] at hc
    linarith
  · intro k
    rw [torusCosCoeff_periodicPartialDeriv, huCos_sin k, mul_zero, neg_zero]
  · intro h0
    have hc := congrArg (fun w : PeriodicSobolev 1 L (m + 1) ↦ torusCosCoeff w.val 0) h0
    have hu0 : torusCosCoeff uConst.val 0 = 1 := by
      simpa only [↓reduceIte] using
        PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs (d := 1) (L := L) (m := m + 1)
          (fun k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ 0
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out, hu0] at hc
    linarith

end PartialDerivative

end UnitAddTorus

/-! ### 4. Real `L^∞` Multiplication Operators on `L²` -/

namespace MeasureTheory.Lp

section RealMultiplication

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise multiplication by a real essentially bounded function `a : Lp ℝ ∞ μ`, as a
continuous linear operator `Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
def lpInfMulL2CLM (μ : Measure α) (a : Lp ℝ ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL μ ∞ 2 2 a

/-- Pointwise almost-everywhere characterization of `lpInfMulL2CLM`. -/
theorem lpInfMulL2CLM_ae {μ : Measure α} (a : Lp ℝ ∞ μ) (f : Lp ℝ 2 μ) :
    (lpInfMulL2CLM μ a f : α → ℝ) =ᵐ[μ] fun x ↦ a x * f x := by
  simpa only [lpInfMulL2CLM, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2) a f

/-- `lpInfMulL2CLM` coincides with heterogeneous `Lp` scalar multiplication `a • f`. -/
theorem lpInfMulL2CLM_apply {μ : Measure α} (a : Lp ℝ ∞ μ) (f : Lp ℝ 2 μ) :
    lpInfMulL2CLM μ a f = a • f := by
  apply Lp.ext
  exact (lpInfMulL2CLM_ae a f).trans (Lp.coeFn_lpSMul (r := 2) a f).symm

/-- `L²` norm bound `‖lpInfMulL2CLM μ a f‖ ≤ ‖a‖ * ‖f‖`. -/
theorem norm_lpInfMulL2CLM_apply_le {μ : Measure α} (a : Lp ℝ ∞ μ) (f : Lp ℝ 2 μ) :
    ‖lpInfMulL2CLM μ a f‖ ≤ ‖a‖ * ‖f‖ := by
  rw [lpInfMulL2CLM_apply]
  exact Lp.norm_smul_le a f

/-- Operator norm bound `‖lpInfMulL2CLM μ a‖ ≤ ‖a‖`. -/
theorem norm_lpInfMulL2CLM_le {μ : Measure α} (a : Lp ℝ ∞ μ) :
    ‖lpInfMulL2CLM μ a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_lpInfMulL2CLM_apply_le a)

/-- Multiplication by `0 : Lp ℝ ∞ μ` is the zero operator. -/
@[simp]
theorem lpInfMulL2CLM_zero (μ : Measure α) :
    lpInfMulL2CLM μ (0 : Lp ℝ ∞ μ) = 0 := by
  simp [lpInfMulL2CLM]

/-- `lpInfMulL2CLM` is additive in the `L^∞` multiplier. -/
@[simp]
theorem lpInfMulL2CLM_add {μ : Measure α} (a b : Lp ℝ ∞ μ) :
    lpInfMulL2CLM μ (a + b) = lpInfMulL2CLM μ a + lpInfMulL2CLM μ b := by
  simp [lpInfMulL2CLM]

/-- `lpInfMulL2CLM` is homogeneous in the `L^∞` multiplier. -/
@[simp]
theorem lpInfMulL2CLM_smul {μ : Measure α} (c : ℝ) (a : Lp ℝ ∞ μ) :
    lpInfMulL2CLM μ (c • a) = c • lpInfMulL2CLM μ a := by
  simp [lpInfMulL2CLM]

/-- On a finite measure space, multiplication by `Lp.const ∞ μ c` acts as scalar multiplication
`c • id`. -/
@[simp]
theorem lpInfMulL2CLM_const (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) :
    lpInfMulL2CLM μ (Lp.const ∞ μ c) = c • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
  ext f
  filter_upwards [lpInfMulL2CLM_ae (Lp.const ∞ μ c) f, Lp.coeFn_smul c f,
    Lp.coeFn_const (μ := μ) ∞ c] with x hm hf hc
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, hm, hf, hc,
    Function.const_apply, Pi.smul_apply, smul_eq_mul]

/-- Symmetry (self-adjointness) of `lpInfMulL2CLM μ a` with respect to the real `L²` inner
product. -/
theorem inner_lpInfMulL2CLM_left {μ : Measure α} (a : Lp ℝ ∞ μ) (f g : Lp ℝ 2 μ) :
    ⟪lpInfMulL2CLM μ a f, g⟫_ℝ = ⟪f, lpInfMulL2CLM μ a g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInfMulL2CLM_ae a f, lpInfMulL2CLM_ae a g] with x hf hg
  simp only [hf, hg, RCLike.inner_apply, conj_trivial]
  ring

/-- Nonnegativity of `⟪lpInfMulL2CLM μ a f, f⟫_ℝ` when `0 ≤ a` almost everywhere. -/
theorem inner_lpInfMulL2CLM_self_nonneg {μ : Measure α} {a : Lp ℝ ∞ μ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (f : Lp ℝ 2 μ) :
    0 ≤ ⟪lpInfMulL2CLM μ a f, f⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [lpInfMulL2CLM_ae a f, ha] with x hf hax
  simp only [Pi.zero_apply, hf, RCLike.inner_apply, conj_trivial]
  calc
    0 ≤ a x * f x ^ 2 := mul_nonneg hax (sq_nonneg _)
    _ = f x * (a x * f x) := by ring

/-- Almost-everywhere equal `L^∞` multipliers define the same multiplication operator on `L²`. -/
theorem lpInfMulL2CLM_congr_ae {μ : Measure α} {a₁ a₂ : Lp ℝ ∞ μ} (h : a₁ =ᵐ[μ] a₂) :
    lpInfMulL2CLM μ a₁ = lpInfMulL2CLM μ a₂ := by
  rw [Lp.ext h]

end RealMultiplication

end MeasureTheory.Lp
