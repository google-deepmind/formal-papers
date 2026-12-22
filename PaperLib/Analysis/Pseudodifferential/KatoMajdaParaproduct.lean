/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaKernel
import TauCeti.Analysis.Distribution.SchwartzSpace.Bernstein
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Littlewood–Paley Paraproduct and Tame Product Estimate

This module builds the Littlewood–Paley and Bony paraproduct infrastructure on scalar Schwartz
functions `𝓢(E, ℂ)` parameterized by an arbitrary radial bump `φ : ContDiffBump (0 : E)` and
proves the tame product estimate on `𝓢(E, ℂ)` (`r > 0`) and `H^r(E, ℂ)` (`dim E < 2 r`) under
standard Lean axioms:

1. **Littlewood–Paley operators & frequency support**: `lpBlock`, `lpLow`, `mollBessel`,
   `enlargedBesselSymbol`, annular and ball frequency-support lemmas,
   `enlargedLittlewoodPaley_eq_one`, and Plancherel shell lemmas (`exists_sum_sq_lpBlock_le`,
   `exists_norm_sum_bessel_sq_le_of_annular_support`,
   `exists_norm_sum_bessel_sq_le_of_ball_support`).
2. **Uniform `L^∞`, gradient, and reverse Bernstein bounds**: uniform `L^∞` bounds for `lpBlock`,
   `lpLow`, and `mollBessel`, gradient stability of `lpLow`, and reverse Bernstein
   `‖lpBlock φ j f‖_∞ ≤ C 2^{-j} ‖∇ f‖_∞` (`j ≥ 1`).
3. **Finite-`N` Bony paraproduct & Tame Product Estimate**: `bonyPara`, `bonyRem`,
   `pairing_lpLow_eq_bony`, convergence in `H^r`, `exists_norm_pairing_bessel_le_tame`, and
   `exists_norm_besselMul_le_tame` (`‖u · v‖_{H^r} ≤ C (‖u‖_{C₀} ‖v‖_{H^r} + ‖v‖_{C₀} ‖u‖_{H^r})`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace TauCeti
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv RealInnerProductSpace

namespace PaperLib.Analysis.Pseudodifferential

/-! ### Littlewood–Paley Infrastructure on `𝓢(E, ℂ)` -/

section LittlewoodPaleySchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_schwartz_sq (f : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ ‖f x‖ ^ 2) volume :=
  (f.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero

private lemma norm_sum_toLp_sq_le_card_mul {ι : Type*} (s : Finset ι) (u : ι → 𝓢(E, ℂ))
    {M : ℕ} (hs : s.card ≤ M) :
    ‖(∑ k ∈ s, u k).toLp 2 (volume : Measure E)‖ ^ 2 ≤
      (M : ℝ) * ∑ k ∈ s, ‖(u k).toLp 2 (volume : Measure E)‖ ^ 2 := by
  have hlin : (∑ k ∈ s, u k).toLp 2 (volume : Measure E) =
      ∑ k ∈ s, (u k).toLp 2 (volume : Measure E) :=
    map_sum (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) u s
  rw [hlin]
  have h1 : ‖∑ k ∈ s, (u k).toLp 2 (volume : Measure E)‖ ^ 2 ≤
      (∑ k ∈ s, ‖(u k).toLp 2 (volume : Measure E)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ k ∈ s, ‖(u k).toLp 2 (volume : Measure E)‖) ^ 2 ≤
      (s.card : ℝ) * ∑ k ∈ s, ‖(u k).toLp 2 (volume : Measure E)‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ))
      (fun k ↦ ‖(u k).toLp 2 (volume : Measure E)‖)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- `L²` norm bound for pointwise Schwartz multiplication with an `L^∞` bound on the first
factor. -/
theorem norm_toLp_pairing_mul_le_left (f g : 𝓢(E, ℂ)) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hf : ∀ x, ‖f x‖ ≤ Mf) :
    ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g).toLp 2 (volume : Measure E)‖ ≤
      Mf * ‖g.toLp 2 (volume : Measure E)‖ := by
  let fg := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g
  rw [Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (fg.toLp 2 (volume : Measure E) : E → ℂ) 2 volume ≤
      ENNReal.ofReal Mf * eLpNorm (g.toLp 2 (volume : Measure E) : E → ℂ) 2 volume := by
    rw [eLpNorm_congr_ae (fg.coeFn_toLp two_ne_zero volume),
      eLpNorm_congr_ae (g.coeFn_toLp two_ne_zero volume)]
    calc eLpNorm (fg : E → ℂ) 2 volume
        ≤ eLpNorm (Mf • (g : E → ℂ)) 2 volume :=
          eLpNorm_mono_ae fg.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
            simp only [fg, Pi.smul_apply, SchwartzMap.pairing_apply_apply,
              ContinuousLinearMap.mul_apply', norm_mul, norm_smul, Real.norm_of_nonneg hMf]
            exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _))
      _ = ENNReal.ofReal Mf * eLpNorm (g : E → ℂ) 2 volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMf]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMf] at h2

/-- Squared `L²` norm of a Schwartz function as an integral. -/
theorem norm_toLp_schwartz_sq_eq_integral (f : 𝓢(E, ℂ)) :
    ‖f.toLp 2 (volume : Measure E)‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
  SchwartzMap.norm_toLp_sq f

/-- Plancherel identity for scalar Schwartz functions: `‖f‖_{L²}² = ∫ ‖𝓕 f ξ‖² dξ`. -/
theorem norm_toLp_schwartz_sq_eq_integral_fourier (f : 𝓢(E, ℂ)) :
    ‖f.toLp 2 (volume : Measure E)‖ ^ 2 = ∫ ξ : E, ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2 := by
  have h := SchwartzMap.norm_fourierInv_toL2_eq (𝓕 f : 𝓢(E, ℂ))
  rw [FourierTransform.fourierInv_fourier_eq] at h
  rw [h, norm_toLp_schwartz_sq_eq_integral]

/-- Plancherel formula for the squared `H^s` norm of a scalar Schwartz function. -/
theorem norm_toBesselPotentialSpaceCLM_sq (s : ℝ) (f : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ ^ 2 =
      ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2 :=
  SchwartzMap.norm_toBesselPotentialSpaceCLM_sq s f

/-- Mollified Bessel potential operator `P_{s, ε} = J_ε Λ^s` on scalar Schwartz functions with
cutoff bump `φ`. -/
def mollBessel (φ : ContDiffBump (0 : E)) (s ε : ℝ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (φ (ε • ξ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Temperate growth of the symbol of `mollBessel`. -/
theorem hasTemperateGrowth_mollBesselSymbol (φ : ContDiffBump (0 : E)) (s ε : ℝ) :
    (fun ξ : E ↦ (φ (ε • ξ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  have hφ : (fun ξ : E ↦ (φ (ε • ξ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      ((φ.hasCompactSupport.hasTemperateGrowth φ.contDiff).comp
        (ε • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  exact hφ.mul (by fun_prop)

/-- Fourier transform of `mollBessel φ s ε f`. -/
theorem fourier_mollBessel_apply (φ : ContDiffBump (0 : E)) (s ε : ℝ) (f : 𝓢(E, ℂ)) (ξ : E) :
    (𝓕 (mollBessel φ s ε f) : 𝓢(E, ℂ)) ξ =
      (φ (ε • ξ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (𝓕 f : 𝓢(E, ℂ)) ξ := by
  rw [mollBessel, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_mollBesselSymbol φ s ε), smul_eq_mul]

/-- Compatibility of `mollBessel (kmBump E)` with `kmMollCLM` on Schwartz functions. -/
theorem toLp_mollBessel_eq_kmMollCLM (s ε : ℝ) (f : 𝓢(E, ℂ)) :
    (mollBessel (kmBump E) s ε f).toLp 2 (volume : Measure E) =
      (kmMollCLM s ε (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)).toLp := by
  rw [kmMollCLM_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  congr 1
  apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) _).symm.trans
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ))
    (SchwartzMap.fourierMultiplierCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) _)]
  congr 1; ext ξ
  rw [fourier_mollBessel_apply, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kmMollSymbol ε),
    smul_eq_mul, smul_eq_mul, kmMollSymbol_apply]
  ring

/-- Compatibility of `mollBessel (kmBump E)` with `kmMollLiftCLM` on Schwartz functions for
`ε > 0`. -/
theorem toLp_mollBessel_eq_kmMollLiftCLM (s ε : ℝ) (hε : 0 < ε) (f : 𝓢(E, ℂ)) :
    (mollBessel (kmBump E) s ε f).toLp 2 (volume : Measure E) =
      (kmMollLiftCLM s ε hε (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 f)).toLp := by
  rw [toLp_mollBessel_eq_kmMollCLM, ← kmMollLiftCLM_inclusion s ε hε,
    inclusion_toBesselPotentialSpaceCLM]

/-- Uniform `H^s → L²` bound for `mollBessel`: `‖P_{s, ε} f‖_{L²} ≤ ‖f‖_{H^s}`. -/
theorem norm_toLp_mollBessel_le (φ : ContDiffBump (0 : E)) (s ε : ℝ) (f : 𝓢(E, ℂ)) :
    ‖(mollBessel φ s ε f).toLp 2 (volume : Measure E)‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_toLp_schwartz_sq_eq_integral_fourier, norm_toBesselPotentialSpaceCLM_sq]
  refine integral_mono (integrable_norm_schwartz_sq (𝓕 (mollBessel φ s ε f)))
    (SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm_fourier_sq s f) fun ξ ↦ ?_
  rw [fourier_mollBessel_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg φ.nonneg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2)),
    mul_pow, mul_pow, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (s / 2)),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
  have hexp : s / 2 * 2 = s := by ring
  rw [hexp]
  have hφ : (φ (ε • ξ)) ^ 2 ≤ 1 := by
    have h1 := φ.le_one (x := ε • ξ)
    nlinarith [φ.nonneg (x := ε • ξ)]
  have hsq : (φ (ε • ξ)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2 ≤
      1 * (1 + ‖ξ‖ ^ 2) ^ s * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφ (by positivity)) (sq_nonneg _)
  simpa [mul_assoc] using hsq

/-- The `j`-th inhomogeneous Littlewood–Paley block `Δ_j` on scalar Schwartz functions for an
arbitrary radial bump `φ : ContDiffBump (0 : E)`. -/
def lpBlock (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))

/-- Evaluation of `lpBlock`. -/
theorem lpBlock_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (f : 𝓢(E, ℂ)) :
    lpBlock φ j f = SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : E ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f := by rfl

/-- Fourier transform of `lpBlock φ j f`. -/
theorem fourier_lpBlock_apply (φ : ContDiffBump (0 : E)) (j : ℕ) (f : 𝓢(E, ℂ)) (ξ : E) :
    (𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ξ =
      (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * (𝓕 f : 𝓢(E, ℂ)) ξ := by
  rw [lpBlock_apply, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
    smul_eq_mul]

/-- Partial Littlewood–Paley sum `S_N = ∑_{j < N} Δ_j` on scalar Schwartz functions for an
arbitrary radial bump `φ : ContDiffBump (0 : E)`. -/
def lpLow (φ : ContDiffBump (0 : E)) (N : ℕ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ∑ j ∈ Finset.range N, lpBlock φ j

/-- Evaluation of `lpLow`. -/
@[simp]
theorem lpLow_apply (φ : ContDiffBump (0 : E)) (N : ℕ) (f : 𝓢(E, ℂ)) :
    lpLow φ N f = ∑ j ∈ Finset.range N, lpBlock φ j f := by
  simp [lpLow]

/-- `lpLow φ 0 = 0`. -/
theorem lpLow_zero (φ : ContDiffBump (0 : E)) (f : 𝓢(E, ℂ)) : lpLow φ 0 f = 0 := by
  simp [lpLow_apply]

/-- For `N ≥ 1`, `lpLow φ N` is the low-pass Fourier multiplier with symbol
`ξ ↦ φ(2^{-(N-1)} ξ)`. -/
theorem lpLow_succ_eq (φ : ContDiffBump (0 : E)) (N : ℕ) :
    lpLow φ (N + 1) =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) := by
  rw [← SchwartzMap.sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_range φ N]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [lpLow_apply, sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ lpBlock_apply φ j f

/-- Fourier transform of `lpLow φ (N + 1) f`. -/
theorem fourier_lpLow_succ_apply (φ : ContDiffBump (0 : E)) (N : ℕ) (f : 𝓢(E, ℂ)) (ξ : E) :
    (𝓕 (lpLow φ (N + 1) f) : 𝓢(E, ℂ)) ξ =
      (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) * (𝓕 f : 𝓢(E, ℂ)) ξ := by
  have htg : (fun ξ : E ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      ((φ.hasCompactSupport.hasTemperateGrowth φ.contDiff).comp
        (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  rw [lpLow_succ_eq, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

/-- Frequency support upper bound for `lpBlock φ j f`: `‖ξ‖ ≤ 2 ^ j * φ.rOut`. -/
theorem support_fourier_lpBlock_subset_ball (φ : ContDiffBump (0 : E)) (j : ℕ) (f : 𝓢(E, ℂ)) :
    Function.support ⇑(𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ⊆
      closedBall 0 ((2 : ℝ) ^ j * φ.rOut) := by
  intro ξ hξ
  rw [Function.mem_support, fourier_lpBlock_apply] at hξ
  have hψ : φ.inhomogeneousLittlewoodPaley j ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ
  exact φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j (subset_tsupport _ hψ)

/-- Annular frequency support of `lpBlock φ j f` for `1 ≤ j`:
`2^(j-1) * φ.rIn ≤ ‖ξ‖ ≤ 2^j * φ.rOut`. -/
theorem support_fourier_lpBlock_subset_annulus (φ : ContDiffBump (0 : E)) {j : ℕ} (hj : 1 ≤ j)
    (f : 𝓢(E, ℂ)) :
    Function.support ⇑(𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ⊆
      {ξ | (2 : ℝ) ^ (j - 1) * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ j * φ.rOut} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  intro ξ hξ
  rw [Function.mem_support, fourier_lpBlock_apply] at hξ
  have hψ : φ.inhomogeneousLittlewoodPaley (m + 1) ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ
  simpa using φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset m (subset_tsupport _ hψ)

/-- Frequency support upper bound for `lpLow φ m f`: `‖ξ‖ ≤ 2 ^ (m - 1) * φ.rOut`. -/
theorem support_fourier_lpLow_subset_ball (φ : ContDiffBump (0 : E)) (m : ℕ) (f : 𝓢(E, ℂ)) :
    Function.support ⇑(𝓕 (lpLow φ m f) : 𝓢(E, ℂ)) ⊆
      closedBall 0 ((2 : ℝ) ^ (m - 1) * φ.rOut) := by
  cases m with
  | zero => intro ξ hξ; simp [FourierTransform.fourier_zero] at hξ
  | succ n =>
    intro ξ hξ
    rw [Function.mem_support, fourier_lpLow_succ_apply] at hξ
    have hφ : φ (((2 : ℝ) ^ n)⁻¹ • ξ) ≠ 0 := fun h0 ↦ by simp [h0] at hξ
    have hmem : ((2 : ℝ) ^ n)⁻¹ • ξ ∈ closedBall (0 : E) φ.rOut := by
      simpa [φ.tsupport_eq] using subset_tsupport _ hφ
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_pow, Real.norm_two] at hmem
    rw [mem_closedBall_zero_iff, Nat.add_sub_cancel]
    exact (inv_mul_le_iff₀ (by positivity)).mp hmem

private lemma exists_fourier_factors_ne_zero_of_fourier_pairing_ne_zero (f g : 𝓢(E, ℂ)) {ξ : E}
    (hξ : (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) : 𝓢(E, ℂ)) ξ ≠ 0) :
    ∃ t : E, (𝓕 f : 𝓢(E, ℂ)) t ≠ 0 ∧ (𝓕 g : 𝓢(E, ℂ)) (ξ - t) ≠ 0 := by
  rw [SchwartzMap.fourier_pairing_apply] at hξ
  by_contra hall
  push Not at hall
  apply hξ
  exact integral_eq_zero_of_ae (.of_forall fun t ↦ by
    dsimp only
    by_cases ht : (𝓕 f : 𝓢(E, ℂ)) t = 0
    · rw [ContinuousLinearMap.mul_apply', ht, zero_mul]; rfl
    · rw [ContinuousLinearMap.mul_apply', hall t ht, mul_zero]; rfl)

/-- Annular frequency support of the low-high product `(lpLow φ (k - d) f) · (lpBlock φ k g)`
when `2 * φ.rOut ≤ 2^d * φ.rIn` and `d + 1 ≤ k`:
`2^(k-1) * (φ.rIn / 2) ≤ ‖ξ‖ ≤ 2^(k+1) * φ.rOut`. -/
theorem support_fourier_pairing_lpLow_lpBlock_subset (φ : ContDiffBump (0 : E)) {d k : ℕ}
    (hsep : 2 * φ.rOut ≤ (2 : ℝ) ^ d * φ.rIn) (hk : d + 1 ≤ k) (f g : 𝓢(E, ℂ)) :
    Function.support ⇑(𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpLow φ (k - d) f) (lpBlock φ k g)) : 𝓢(E, ℂ)) ⊆
      {ξ | (2 : ℝ) ^ (k - 1) * (φ.rIn / 2) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) * φ.rOut} := by
  intro ξ hξ
  rw [Function.mem_support] at hξ
  obtain ⟨t, ht1, ht2⟩ := exists_fourier_factors_ne_zero_of_fourier_pairing_ne_zero _ _ hξ
  have h1 : ‖t‖ ≤ (2 : ℝ) ^ (k - d - 1) * φ.rOut :=
    mem_closedBall_zero_iff.mp (support_fourier_lpLow_subset_ball φ (k - d) f ht1)
  have h2 := support_fourier_lpBlock_subset_annulus φ (by omega : 1 ≤ k) g ht2
  have hpow1 : (2 : ℝ) ^ (k - d - 1) * φ.rOut ≤ (2 : ℝ) ^ (k - 1) * (φ.rIn / 2) := by
    have hk1 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - d - 1) * (2 : ℝ) ^ d := by
      rw [← pow_add, show k - d - 1 + d = k - 1 by omega]
    rw [hk1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow2 : (2 : ℝ) ^ (k - d - 1) * φ.rOut ≤ (2 : ℝ) ^ k * φ.rOut :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rOut_pos.le
  have hpow3 : (2 : ℝ) ^ (k + 1) * φ.rOut = 2 * ((2 : ℝ) ^ k * φ.rOut) := by
    rw [pow_succ']; ring
  refine ⟨?_, ?_⟩
  · have htri : ‖ξ - t‖ - ‖t‖ ≤ ‖ξ‖ := by linarith [norm_sub_le ξ t]
    linarith [h2.1, h1, hpow1]
  · have htri : ‖ξ‖ ≤ ‖ξ - t‖ + ‖t‖ := by simpa using norm_add_le (ξ - t) t
    linarith [h2.2, h1, hpow2, hpow3]

/-- Ball frequency support of `(lpBlock φ j f) · (lpBlock φ k g)`:
`‖ξ‖ ≤ 2 ^ (max j k + 1) * φ.rOut`. -/
theorem support_fourier_pairing_lpBlock_subset (φ : ContDiffBump (0 : E)) (j k : ℕ)
    (f g : 𝓢(E, ℂ)) :
    Function.support ⇑(𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (lpBlock φ j f) (lpBlock φ k g)) : 𝓢(E, ℂ)) ⊆
      closedBall 0 ((2 : ℝ) ^ (max j k + 1) * φ.rOut) := by
  intro ξ hξ
  rw [Function.mem_support] at hξ
  obtain ⟨t, ht1, ht2⟩ := exists_fourier_factors_ne_zero_of_fourier_pairing_ne_zero _ _ hξ
  have h1 : ‖t‖ ≤ (2 : ℝ) ^ j * φ.rOut :=
    mem_closedBall_zero_iff.mp (support_fourier_lpBlock_subset_ball φ j f ht1)
  have h2 : ‖ξ - t‖ ≤ (2 : ℝ) ^ k * φ.rOut :=
    mem_closedBall_zero_iff.mp (support_fourier_lpBlock_subset_ball φ k g ht2)
  have hle1 : (2 : ℝ) ^ j * φ.rOut ≤ (2 : ℝ) ^ (max j k) * φ.rOut :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (le_max_left j k)) φ.rOut_pos.le
  have hle2 : (2 : ℝ) ^ k * φ.rOut ≤ (2 : ℝ) ^ (max j k) * φ.rOut :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (le_max_right j k)) φ.rOut_pos.le
  have htri : ‖ξ‖ ≤ ‖ξ - t‖ + ‖t‖ := by simpa using norm_add_le (ξ - t) t
  rw [mem_closedBall_zero_iff, pow_succ', mul_assoc, two_mul]
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- The enlarged Littlewood–Paley cutoff `φ.enlargedLittlewoodPaley L j` (`1 ≤ L`) equals `1` on
`{ξ | 2^(j - L) * φ.rOut ≤ ‖ξ‖ ≤ 2^(j + L - 1) * φ.rIn}` for `L ≤ j`, and on
`{ξ | ‖ξ‖ ≤ 2^(j + L - 1) * φ.rIn}` for `j < L`. -/
theorem enlargedLittlewoodPaley_eq_one (φ : ContDiffBump (0 : E)) {L : ℕ} (hL : 1 ≤ L) (j : ℕ)
    {ξ : E} (hlo : L ≤ j → (2 : ℝ) ^ (j - L) * φ.rOut ≤ ‖ξ‖)
    (hhi : ‖ξ‖ ≤ (2 : ℝ) ^ (j + L - 1) * φ.rIn) :
    φ.enlargedLittlewoodPaley L j ξ = 1 := by
  have hsum := φ.hasSum_inhomogeneousLittlewoodPaley ξ
  have hzero : ∀ m ∉ Finset.Ico (j + 1 - L) (j + L),
      φ.inhomogeneousLittlewoodPaley m ξ = 0 := by
    intro m hm
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
    rcases hm with hm | hm
    · have hjL : L ≤ j := by omega
      exact φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm <|
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega : m ≤ j - L))
          φ.rOut_pos.le).trans (hlo hjL)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      exact φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le <|
        hhi.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (by omega : j + L - 1 ≤ n)) φ.rIn_pos.le)
  rw [φ.enlargedLittlewoodPaley_apply]
  exact (hasSum_sum_of_ne_finset_zero hzero).unique hsum

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_enlargedBessel (ψ φ : ContDiffBump (0 : E)) (L : ℕ) (s ε : ℝ)
    (j : ℕ) :
    HasCompactSupport (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (ψ (ε • ξ) * φ.enlargedLittlewoodPaley L j ξ) : ℝ) : ℂ)) :=
  (((φ.hasCompactSupport_enlargedLittlewoodPaley L j).mul_left).mul_left
    (f := fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2))).comp_left Complex.ofReal_zero

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_enlargedBessel (ψ φ : ContDiffBump (0 : E)) (L : ℕ) (s ε : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (ψ (ε • ξ) * φ.enlargedLittlewoodPaley L j ξ) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity).mul
      ((ψ.contDiff.comp (contDiff_const_smul ε)).mul (φ.contDiff_enlargedLittlewoodPaley L j)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Schwartz symbol `ξ ↦ ⟨ξ⟩^s · ψ(ε ξ) · Ψ_{L, j}(ξ)` for localizing `mollBessel ψ s ε` onto
the `j`-th dyadic shell. -/
def enlargedBesselSymbol (ψ φ : ContDiffBump (0 : E)) (L : ℕ) (s ε : ℝ) (j : ℕ) : 𝓢(E, ℂ) :=
  (hasCompactSupport_enlargedBessel ψ φ L s ε j).toSchwartzMap
    (contDiff_enlargedBessel ψ φ L s ε j)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation of `enlargedBesselSymbol`. -/
@[simp]
theorem enlargedBesselSymbol_apply (ψ φ : ContDiffBump (0 : E)) (L : ℕ) (s ε : ℝ) (j : ℕ)
    (ξ : E) :
    enlargedBesselSymbol ψ φ L s ε j ξ =
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (ψ (ε • ξ) * φ.enlargedLittlewoodPaley L j ξ) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- Localization of `mollBessel ψ s ε` onto any Schwartz function whose Fourier support lies in the
region where `φ.enlargedLittlewoodPaley L j = 1`. -/
theorem mollBessel_eq_enlarged (ψ φ : ContDiffBump (0 : E)) (L : ℕ) (s ε : ℝ) (j : ℕ)
    (h : 𝓢(E, ℂ)) (hsupp : ∀ ξ, (𝓕 h : 𝓢(E, ℂ)) ξ ≠ 0 → φ.enlargedLittlewoodPaley L j ξ = 1) :
    mollBessel ψ s ε h =
      SchwartzMap.fourierMultiplierCLM ℂ (enlargedBesselSymbol ψ φ L s ε j) h := by
  apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) _).symm.trans
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ))
    (SchwartzMap.fourierMultiplierCLM ℂ (enlargedBesselSymbol ψ φ L s ε j) h)]
  congr 1; ext ξ
  rw [fourier_mollBessel_apply, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (enlargedBesselSymbol ψ φ L s ε j).hasTemperateGrowth,
    smul_eq_mul, enlargedBesselSymbol_apply]
  by_cases h0 : (𝓕 h : 𝓢(E, ℂ)) ξ = 0
  · simp [h0]
  · simp [hsupp ξ h0, mul_comm]

/-- Localization of `mollBessel ψ s ε` on `lpBlock φ j f` when `2 * φ.rOut ≤ 2^L * φ.rIn`. -/
theorem mollBessel_lpBlock_eq_enlarged (ψ φ : ContDiffBump (0 : E)) {L : ℕ} (hL : 1 ≤ L)
    (hsep : 2 * φ.rOut ≤ (2 : ℝ) ^ L * φ.rIn) (s ε : ℝ) (j : ℕ) (f : 𝓢(E, ℂ)) :
    mollBessel ψ s ε (lpBlock φ j f) =
      SchwartzMap.fourierMultiplierCLM ℂ (enlargedBesselSymbol ψ φ L s ε j) (lpBlock φ j f) := by
  refine mollBessel_eq_enlarged ψ φ L s ε j (lpBlock φ j f) fun ξ hξ ↦ ?_
  have hr : φ.rOut ≤ (2 : ℝ) ^ (L - 1) * φ.rIn := by
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hL]
    rw [h2, mul_assoc] at hsep; linarith
  refine enlargedLittlewoodPaley_eq_one φ hL j (fun hjL ↦ ?_) ?_
  · have h := (support_fourier_lpBlock_subset_annulus φ (by omega) f hξ).1
    have hpow : (2 : ℝ) ^ (j - L) * φ.rOut ≤ (2 : ℝ) ^ (j - 1) * φ.rIn := by
      rw [show (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (j - L) * (2 : ℝ) ^ (L - 1) by
        rw [← pow_add, show j - L + (L - 1) = j - 1 by omega], mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    exact hpow.trans h
  · have h := mem_closedBall_zero_iff.mp (support_fourier_lpBlock_subset_ball φ j f hξ)
    have hpow : (2 : ℝ) ^ j * φ.rOut ≤ (2 : ℝ) ^ (j + L - 1) * φ.rIn := by
      rw [show (2 : ℝ) ^ (j + L - 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (L - 1) by
        rw [← pow_add, show j + (L - 1) = j + L - 1 by omega], mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    exact h.trans hpow

/-- Localization of `mollBessel ψ s ε` on `(lpLow φ (k - d) f) · (lpBlock φ k g)` when
`L ≤ d + 1`, `4 * φ.rOut ≤ 2^L * φ.rIn`, and `d + 1 ≤ k`. -/
theorem mollBessel_pairing_lpLow_eq_enlarged (ψ φ : ContDiffBump (0 : E)) {d L k : ℕ}
    (hL : 1 ≤ L) (hLd : L ≤ d + 1) (hsepL : 4 * φ.rOut ≤ (2 : ℝ) ^ L * φ.rIn)
    (hk : d + 1 ≤ k) (s ε : ℝ) (f g : 𝓢(E, ℂ)) :
    mollBessel ψ s ε
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ (k - d) f) (lpBlock φ k g)) =
      SchwartzMap.fourierMultiplierCLM ℂ (enlargedBesselSymbol ψ φ L s ε k)
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (lpLow φ (k - d) f) (lpBlock φ k g)) := by
  have hL2 : 2 ≤ L := by
    by_contra hlt; have hL1 : L = 1 := by omega
    rw [hL1, pow_one] at hsepL; linarith [φ.rIn_lt_rOut, φ.rIn_pos]
  have h2L : (2 : ℝ) ^ L = 4 * (2 : ℝ) ^ (L - 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (L - 2) = L by omega]
  have hr : φ.rOut ≤ (2 : ℝ) ^ (L - 2) * φ.rIn := by rw [h2L, mul_assoc] at hsepL; linarith
  have hsep : 2 * φ.rOut ≤ (2 : ℝ) ^ d * φ.rIn := by
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel hL]
    have hpow : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two (by omega)
    have h1 : 2 * φ.rOut ≤ (2 : ℝ) ^ (L - 1) * φ.rIn := by rw [h2, mul_assoc] at hsepL; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hpow φ.rIn_pos.le)
  refine mollBessel_eq_enlarged ψ φ L s ε k _ fun ξ hξ ↦ ?_
  have h := support_fourier_pairing_lpLow_lpBlock_subset φ hsep hk f g hξ
  refine enlargedLittlewoodPaley_eq_one φ hL k (fun hkL ↦ ?_) ?_
  · have hpow : (2 : ℝ) ^ (k - L) * φ.rOut ≤ (2 : ℝ) ^ (k - 1) * (φ.rIn / 2) := by
      have hk1 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - L) * (2 : ℝ) ^ (L - 2) * 2 := by
        rw [← pow_add, ← pow_succ, show k - L + (L - 2) + 1 = k - 1 by omega]
      rw [hk1, mul_assoc, mul_assoc, show (2 : ℝ) * (φ.rIn / 2) = φ.rIn by ring]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    exact hpow.trans h.1
  · have hpow : (2 : ℝ) ^ (k + 1) * φ.rOut ≤ (2 : ℝ) ^ (k + L - 1) * φ.rIn := by
      have := φ.rIn_pos
      rw [show (2 : ℝ) ^ (k + L - 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (L - 2) by
        rw [← pow_add, show k + 1 + (L - 2) = k + L - 1 by omega], mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    exact h.2.trans hpow

/-- Plancherel Littlewood–Paley square-function bound:
`∑_{j < N} (2^j)^{2r} ‖Δ_j f‖_{L²}² ≤ C ‖f‖_{H^r}²` for an arbitrary bump `φ`. -/
theorem exists_sum_sq_lpBlock_le (φ : ContDiffBump (0 : E)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : 𝓢(E, ℂ)),
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ (2 * r) *
          ‖(lpBlock φ j f).toLp 2 (volume : Measure E)‖ ^ 2 ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 f‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley (-r)
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_inhomogeneousLittlewoodPaley_le
  refine ⟨c ^ 2 * (L : ℝ), by positivity, fun N f ↦ ?_⟩
  simp_rw [norm_toLp_schwartz_sq_eq_integral_fourier, norm_toBesselPotentialSpaceCLM_sq,
    ← integral_const_mul]
  have hint (j : ℕ) : Integrable (fun ξ : E ↦
      ((2 : ℝ) ^ j) ^ (2 * r) * ‖(𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ξ‖ ^ 2) volume :=
    (integrable_norm_schwartz_sq (𝓕 (lpBlock φ j f))).const_mul _
  have hint_rhs : Integrable (fun ξ : E ↦
      (c ^ 2 * (L : ℝ)) * ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2)) volume :=
    (SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm_fourier_sq r f).const_mul _
  rw [← integral_finsetSum _ fun j _ ↦ hint j]
  refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint j) hint_rhs fun ξ ↦ ?_
  have hterm (j : ℕ) : ((2 : ℝ) ^ j) ^ (2 * r) * ‖(𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ξ‖ ^ 2 ≤
      c ^ 2 * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 *
        ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2) := by
    rw [fourier_lpBlock_apply, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    by_cases hψ : φ.inhomogeneousLittlewoodPaley j ξ = 0
    · simp [hψ]
    · have h1 := hc j ξ (subset_tsupport _ hψ)
      have hsq : (1 + ‖ξ‖ ^ 2) ^ (-r) ≤ c ^ 2 * ((2 : ℝ) ^ j) ^ (-2 * r) := by
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ ((-r) / 2)),
          ← Real.rpow_mul (by positivity), ← Real.rpow_two (((2 : ℝ) ^ j) ^ (-r)),
          ← Real.rpow_mul (by positivity)] at h2
        rwa [show (-r) / 2 * 2 = -r by ring, show (-r) * 2 = -2 * r by ring] at h2
      have hbr : ((2 : ℝ) ^ j) ^ (2 * r) ≤ c ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r := by
        have hm := mul_le_mul_of_nonneg_left hsq
          (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (2 * r) * (1 + ‖ξ‖ ^ 2) ^ r)
        have hL1 : ((2 : ℝ) ^ j) ^ (2 * r) * (1 + ‖ξ‖ ^ 2) ^ r * (1 + ‖ξ‖ ^ 2) ^ (-r) =
            ((2 : ℝ) ^ j) ^ (2 * r) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
        have hR1 : ((2 : ℝ) ^ j) ^ (2 * r) * (1 + ‖ξ‖ ^ 2) ^ r *
            (c ^ 2 * ((2 : ℝ) ^ j) ^ (-2 * r)) = c ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r := by
          rw [show ((2 : ℝ) ^ j) ^ (2 * r) * (1 + ‖ξ‖ ^ 2) ^ r *
              (c ^ 2 * ((2 : ℝ) ^ j) ^ (-2 * r)) = c ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r *
                (((2 : ℝ) ^ j) ^ (2 * r) * ((2 : ℝ) ^ j) ^ (-2 * r)) by ring,
            ← Real.rpow_add (by positivity), show 2 * r + -2 * r = 0 by ring,
            Real.rpow_zero, mul_one]
        linarith
      calc ((2 : ℝ) ^ j) ^ (2 * r) *
              ((φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2)
          ≤ (c ^ 2 * (1 + ‖ξ‖ ^ 2) ^ r) *
              ((φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hbr (by positivity)
        _ = c ^ 2 * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 *
              ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2) := by ring
  calc ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ (2 * r) * ‖(𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ξ‖ ^ 2
      ≤ ∑ j ∈ Finset.range N, c ^ 2 * (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2 *
          ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = c ^ 2 * (∑ j ∈ Finset.range N, (φ.inhomogeneousLittlewoodPaley j ξ) ^ 2) *
          ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ c ^ 2 * (L : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 f : 𝓢(E, ℂ)) ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hL (Finset.range N) ξ) (sq_nonneg c)) (by positivity)

private lemma norm_toBessel_sum_sq_le_of_card_le (r : ℝ) (s : Finset ℕ) (u : ℕ → 𝓢(E, ℂ))
    {M : ℕ} {C_w : ℝ} (hCw : 0 ≤ C_w)
    (hcard : ∀ ξ : E, (s.filter fun k ↦ (𝓕 (u k) : 𝓢(E, ℂ)) ξ ≠ 0).card ≤ M)
    (hwt : ∀ k ∈ s, ∀ ξ : E, (𝓕 (u k) : 𝓢(E, ℂ)) ξ ≠ 0 →
      (1 + ‖ξ‖ ^ 2) ^ r ≤ C_w * ((2 : ℝ) ^ k) ^ (2 * r)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (∑ k ∈ s, u k)‖ ^ 2 ≤
      ((M : ℝ) * C_w) * ∑ k ∈ s,
        ((2 : ℝ) ^ k) ^ (2 * r) * ‖(u k).toLp 2 (volume : Measure E)‖ ^ 2 := by
  rw [norm_toBesselPotentialSpaceCLM_sq]
  simp_rw [norm_toLp_schwartz_sq_eq_integral_fourier, Finset.mul_sum, ← integral_const_mul]
  have hint_k (k : ℕ) : Integrable (fun ξ : E ↦
      ((M : ℝ) * C_w) * (((2 : ℝ) ^ k) ^ (2 * r) * ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2)) volume :=
    (integrable_norm_schwartz_sq (𝓕 (u k))).const_mul _ |>.const_mul _
  rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
  refine integral_mono
    (SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm_fourier_sq r (∑ k ∈ s, u k))
    (integrable_finsetSum _ fun k _ ↦ hint_k k) fun ξ ↦ ?_
  rw [FourierTransform.fourier_sum, sum_apply]
  let A : Finset ℕ := s.filter fun k ↦ (𝓕 (u k) : 𝓢(E, ℂ)) ξ ≠ 0
  have hsum_eq : ∑ k ∈ s, (𝓕 (u k) : 𝓢(E, ℂ)) ξ = ∑ k ∈ A, (𝓕 (u k) : 𝓢(E, ℂ)) ξ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs with h <;> [rfl; exact not_not.mp h]
  have hcs : ‖∑ k ∈ A, (𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2 ≤
      (M : ℝ) * ∑ k ∈ A, ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2 := by
    have h1 : ‖∑ k ∈ A, (𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2 ≤
        (∑ k ∈ A, ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 : (∑ k ∈ A, ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖) ^ 2 ≤
        (A.card : ℝ) * ∑ k ∈ A, ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ))
        (fun k ↦ ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard ξ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [hsum_eq]
  calc (1 + ‖ξ‖ ^ 2) ^ r * ‖∑ k ∈ A, (𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2
      ≤ (1 + ‖ξ‖ ^ 2) ^ r * ((M : ℝ) * ∑ k ∈ A, ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∑ k ∈ A, (M : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ r * ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2) := by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ k ∈ A, ((M : ℝ) * C_w) * (((2 : ℝ) ^ k) ^ (2 * r) * ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_filter.mp hk
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwt k hk'.1 ξ hk'.2)
          (sq_nonneg _)) (Nat.cast_nonneg M)).trans_eq (by ring)
    _ ≤ ∑ k ∈ s, ((M : ℝ) * C_w) * (((2 : ℝ) ^ k) ^ (2 * r) * ‖(𝓕 (u k) : 𝓢(E, ℂ)) ξ‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

private lemma card_filter_annular_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (a N : ℕ) (u : ℕ → 𝓢(E, ℂ))
    (hsupp : ∀ k ∈ Finset.Ico a N,
      Function.support ⇑(𝓕 (u k) : 𝓢(E, ℂ)) ⊆
        {ξ | (2 : ℝ) ^ k * c₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ k * c₂}) (ξ : E) :
    ((Finset.Ico a N).filter fun k ↦ (𝓕 (u k) : 𝓢(E, ℂ)) ξ ≠ 0).card ≤
      Nat.clog 2 (Nat.ceil (c₂ / c₁)) + 1 := by
  let D : ℕ := Nat.clog 2 (Nat.ceil (c₂ / c₁))
  let A := (Finset.Ico a N).filter fun k ↦ (𝓕 (u k) : 𝓢(E, ℂ)) ξ ≠ 0
  change A.card ≤ D + 1
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  · set m := A.min' hA
    have hmA : m ∈ A := Finset.min'_mem A hA
    have hsub : A ⊆ Finset.Icc m (m + D) := fun k hk ↦ by
      rw [Finset.mem_Icc]
      have hmk : m ≤ k := Finset.min'_le A k hk
      refine ⟨hmk, ?_⟩
      have hkm := Finset.mem_filter.mp hk
      have hmm := Finset.mem_filter.mp hmA
      have h1 : (2 : ℝ) ^ k * c₁ ≤ (2 : ℝ) ^ m * c₂ :=
        (hsupp k hkm.1 hkm.2).1.trans (hsupp m hmm.1 hmm.2).2
      have hpow : (2 : ℝ) ^ (k - m) * c₁ ≤ c₂ := by
        rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) by
          rw [← pow_add, Nat.add_sub_cancel' hmk], mul_assoc] at h1
        exact le_of_mul_le_mul_left h1 (by positivity)
      have h2D : (2 : ℝ) ^ (k - m) ≤ (2 : ℝ) ^ D := by
        calc (2 : ℝ) ^ (k - m) ≤ c₂ / c₁ := (le_div_iff₀ hc₁).mpr hpow
          _ ≤ (Nat.ceil (c₂ / c₁) : ℝ) := Nat.le_ceil _
          _ ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil (c₂ / c₁))
      have hle : k - m ≤ D := (pow_le_pow_iff_right₀ one_lt_two).mp h2D
      omega
    exact (Finset.card_le_card hsub).trans_eq (by simp; omega)

/-- **Weighted Annular Shell Lemma**: if `u : ℕ → 𝓢(E, ℂ)` satisfies
`support (𝓕 (u k)) ⊆ {2^k * c₁ ≤ ‖ξ‖ ≤ 2^k * c₂}` for `k ∈ Ico a N` (`0 < c₁`), then
`‖∑ u k‖_{H^r}² ≤ C ∑ (2^k)^{2r} ‖u k‖_{L²}²`. -/
theorem exists_norm_sum_bessel_sq_le_of_annular_support (r : ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (u : ℕ → 𝓢(E, ℂ)),
      (∀ k ∈ Finset.Ico a N,
        Function.support ⇑(𝓕 (u k) : 𝓢(E, ℂ)) ⊆
          {ξ | (2 : ℝ) ^ k * c₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ k * c₂}) →
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (∑ k ∈ Finset.Ico a N, u k)‖ ^ 2 ≤
        C * ∑ k ∈ Finset.Ico a N,
          ((2 : ℝ) ^ k) ^ (2 * r) * ‖(u k).toLp 2 (volume : Measure E)‖ ^ 2 := by
  let M : ℕ := Nat.clog 2 (Nat.ceil (c₂ / c₁)) + 1
  let C_r : ℝ := max ((c₁ ^ 2) ^ r) ((1 + c₂ ^ 2) ^ r)
  refine ⟨(M : ℝ) * C_r, by positivity, fun N u hsupp ↦ ?_⟩
  refine norm_toBessel_sum_sq_le_of_card_le r (Finset.Ico a N) u (by positivity)
    (card_filter_annular_le hc₁ a N u hsupp) fun k hk ξ hne ↦ ?_
  have hann := hsupp k hk hne
  have hlo : c₁ ^ 2 * ((2 : ℝ) ^ k) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    have hsq : ((2 : ℝ) ^ k * c₁) ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hann.1 2
    nlinarith [sq_nonneg ((2 : ℝ) ^ k * c₁)]
  have hhi : 1 + ‖ξ‖ ^ 2 ≤ (1 + c₂ ^ 2) * ((2 : ℝ) ^ k) ^ 2 := by
    have hsq : ‖ξ‖ ^ 2 ≤ ((2 : ℝ) ^ k * c₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hann.2 2
    have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
    nlinarith
  have hrpow_sq : (((2 : ℝ) ^ k) ^ 2) ^ r = ((2 : ℝ) ^ k) ^ (2 * r) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
  rcases le_or_gt 0 r with hr | hr
  · calc (1 + ‖ξ‖ ^ 2) ^ r ≤ ((1 + c₂ ^ 2) * ((2 : ℝ) ^ k) ^ 2) ^ r :=
          Real.rpow_le_rpow (by positivity) hhi hr
      _ = (1 + c₂ ^ 2) ^ r * ((2 : ℝ) ^ k) ^ (2 * r) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hrpow_sq]
      _ ≤ C_r * ((2 : ℝ) ^ k) ^ (2 * r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · calc (1 + ‖ξ‖ ^ 2) ^ r ≤ (c₁ ^ 2 * ((2 : ℝ) ^ k) ^ 2) ^ r :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlo hr.le
      _ = (c₁ ^ 2) ^ r * ((2 : ℝ) ^ k) ^ (2 * r) := by
          rw [Real.mul_rpow (by positivity) (by positivity), hrpow_sq]
      _ ≤ C_r * ((2 : ℝ) ^ k) ^ (2 * r) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Unweighted Annular Shell Lemma**: if `support (𝓕 (u k)) ⊆ {2^k * c₁ ≤ ‖ξ‖ ≤ 2^k * c₂}`
for `k ∈ Ico a N` (`0 < c₁`), then `‖∑_{k ∈ Ico a N} u k‖_{L²}² ≤ C ∑ ‖u k‖_{L²}²`. -/
theorem norm_sum_toLp_sq_le_of_annular_support {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (a N : ℕ)
    (u : ℕ → 𝓢(E, ℂ))
    (hsupp : ∀ k ∈ Finset.Ico a N,
      Function.support ⇑(𝓕 (u k) : 𝓢(E, ℂ)) ⊆
        {ξ | (2 : ℝ) ^ k * c₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ k * c₂}) :
    ‖(∑ k ∈ Finset.Ico a N, u k).toLp 2 (volume : Measure E)‖ ^ 2 ≤
      ((Nat.clog 2 (Nat.ceil (c₂ / c₁)) + 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.Ico a N, ‖(u k).toLp 2 (volume : Measure E)‖ ^ 2 := by
  have h := norm_toBessel_sum_sq_le_of_card_le 0 (Finset.Ico a N) u zero_le_one
    (card_filter_annular_le hc₁ a N u hsupp) (fun _ _ _ _ ↦ by simp)
  rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero] at h
  simpa using h

/-- **Plancherel `H^r` upper bound from `lpLow`**:
`‖lpLow φ Q w‖_{H^r}² ≤ C ∑_{q < Q} (2^q)^{2r} ‖lpBlock φ q w‖_{L²}²`. -/
theorem exists_norm_lpLow_bessel_sq_le (φ : ContDiffBump (0 : E)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) (w : 𝓢(E, ℂ)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (lpLow φ Q w)‖ ^ 2 ≤
        C * ∑ q ∈ Finset.range Q,
          ((2 : ℝ) ^ q) ^ (2 * r) * ‖(lpBlock φ q w).toLp 2 (volume : Measure E)‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ :=
    φ.exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley r
  let D : ℕ := Nat.clog 2 (Nat.ceil (φ.rOut / (φ.rIn / 2))) + 1
  refine ⟨((D + 1 : ℕ) : ℝ) * c ^ 2, by positivity, fun Q w ↦ ?_⟩
  rw [lpLow_apply]
  refine norm_toBessel_sum_sq_le_of_card_le r (Finset.range Q) (fun q ↦ lpBlock φ q w)
    (sq_nonneg c) (fun ξ ↦ ?_) (fun q _ ξ hne ↦ ?_)
  · have hsub : (Finset.range Q).filter (fun q ↦ (𝓕 (lpBlock φ q w) : 𝓢(E, ℂ)) ξ ≠ 0) ⊆
        insert 0 ((Finset.Ico 1 Q).filter fun q ↦ (𝓕 (lpBlock φ q w) : 𝓢(E, ℂ)) ξ ≠ 0) := by
      intro q hq; obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, Finset.mem_range.mp hq1⟩, hq2⟩)
    have hcard := card_filter_annular_le (c₁ := φ.rIn / 2) (c₂ := φ.rOut)
      (half_pos φ.rIn_pos) 1 Q (fun q ↦ lpBlock φ q w) (fun q hq η hη ↦ ?_) ξ
    · exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    · have h1 := (support_fourier_lpBlock_subset_annulus φ (Finset.mem_Ico.mp hq).1 w hη).1
      have h2 := mem_closedBall_zero_iff.mp (support_fourier_lpBlock_subset_ball φ q w hη)
      have h2q : (2 : ℝ) ^ q * (φ.rIn / 2) = (2 : ℝ) ^ (q - 1) * φ.rIn := by
        rw [show (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) * 2 by
          rw [← pow_succ, Nat.sub_add_cancel (Finset.mem_Ico.mp hq).1], mul_assoc,
          mul_div_cancel₀ _ two_ne_zero]
      exact ⟨h2q ▸ h1, h2⟩
  · have hψ : φ.inhomogeneousLittlewoodPaley q ξ ≠ 0 := by
      rw [fourier_lpBlock_apply] at hne; intro h0; simp [h0] at hne
    have hsq := pow_le_pow_left₀ (by positivity) (hc q ξ (subset_tsupport _ hψ)) 2
    rw [mul_pow, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (r / 2)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_two (((2 : ℝ) ^ q) ^ r), ← Real.rpow_mul (by positivity)] at hsq
    rwa [show r / 2 * 2 = r by ring, show r * 2 = 2 * r by ring] at hsq

private lemma geom_sum_sub_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c : ℕ} {r : ℝ}
    (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) (hinj : Set.InjOn f (S : Set ℕ))
    (hsub : S.image f ⊆ Finset.range B) :
    ((2 : ℝ) ^ c) ^ r * ∑ x ∈ S, ρ ^ (f x) ≤ ((2 : ℝ) ^ c) ^ r / (1 - ρ) := by
  have hsum_le : ∑ m ∈ Finset.range B, ρ ^ m ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ1.ne]
    calc (ρ ^ B - 1) / (ρ - 1) = (1 - ρ ^ B) / (1 - ρ) := by rw [← neg_div_neg_eq]; ring_nf
      _ ≤ 1 / (1 - ρ) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le B]) (by linarith)
      _ = (1 - ρ)⁻¹ := one_div _
  calc ((2 : ℝ) ^ c) ^ r * ∑ x ∈ S, ρ ^ (f x)
      = ((2 : ℝ) ^ c) ^ r * ∑ m ∈ S.image f, ρ ^ m := by rw [Finset.sum_image hinj]
    _ ≤ ((2 : ℝ) ^ c) ^ r * ∑ m ∈ Finset.range B, ρ ^ m := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0.le _) (by positivity)
    _ ≤ ((2 : ℝ) ^ c) ^ r * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((2 : ℝ) ^ c) ^ r / (1 - ρ) := (div_eq_mul_inv _ _).symm

/-- **Ball-Support Shell Lemma** (for `r > 0`, `R₀ > 0`): if `v : ℕ → 𝓢(E, ℂ)` satisfies
`support (𝓕 (v k)) ⊆ closedBall 0 (2^k * R₀)` for `k < N`, then
`‖∑_{k < N} v k‖_{H^r}² ≤ C ∑_{k < N} (2^k)^{2r} ‖v k‖_{L²}²`. -/
theorem exists_norm_sum_bessel_sq_le_of_ball_support {r : ℝ} (hr : 0 < r)
    {R₀ : ℝ} (_hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (v : ℕ → 𝓢(E, ℂ)),
      (∀ k ∈ Finset.range N,
        Function.support ⇑(𝓕 (v k) : 𝓢(E, ℂ)) ⊆ closedBall 0 ((2 : ℝ) ^ k * R₀)) →
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (∑ k ∈ Finset.range N, v k)‖ ^ 2 ≤
        C * ∑ k ∈ Finset.range N,
          ((2 : ℝ) ^ k) ^ (2 * r) * ‖(v k).toLp 2 (volume : Measure E)‖ ^ 2 := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ_rIn : φ.rIn = 1 := rfl
  let c : ℕ := Nat.clog 2 (Nat.ceil R₀)
  have hR₀_le : R₀ ≤ (2 : ℝ) ^ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil R₀))
  obtain ⟨C_lp, hClp0, hClp⟩ := exists_norm_lpLow_bessel_sq_le φ r
  set ρ : ℝ := (2 : ℝ) ^ (-r)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two (-r)
  have hρ1 : ρ < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  set A : ℝ := ((2 : ℝ) ^ c) ^ r / (1 - ρ)
  refine ⟨C_lp * (A * A), by positivity, fun N v hsupp_raw ↦ ?_⟩
  have hsupp : ∀ k ∈ Finset.range N,
      Function.support ⇑(𝓕 (v k) : 𝓢(E, ℂ)) ⊆ closedBall 0 ((2 : ℝ) ^ (k + c)) :=
    fun k hk ξ hξ ↦ mem_closedBall_zero_iff.mpr <|
      (mem_closedBall_zero_iff.mp (hsupp_raw k hk hξ)).trans
        ((mul_le_mul_of_nonneg_left hR₀_le (by positivity)).trans_eq (pow_add 2 k c).symm)
  set w : 𝓢(E, ℂ) := ∑ k ∈ Finset.range N, v k
  set Q : ℕ := N + c + 2
  have hw_eq : lpLow φ Q w = w := by
    apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) _).symm.trans
    rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) w]; congr 1; ext ξ
    rw [show Q = (N + c + 1) + 1 by omega, fourier_lpLow_succ_apply]
    by_cases h0 : (𝓕 w : 𝓢(E, ℂ)) ξ = 0
    · simp [h0]
    · have hmem : ‖ξ‖ ≤ (2 : ℝ) ^ (N + c) := by
        rw [FourierTransform.fourier_sum, sum_apply] at h0
        obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        exact (mem_closedBall_zero_iff.mp (hsupp k hk hkne)).trans
          (pow_le_pow_right₀ one_le_two (by have := Finset.mem_range.mp hk; omega))
      have h1 : φ (((2 : ℝ) ^ (N + c + 1))⁻¹ • ξ) = 1 := by
        refine φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
        rw [hφ_rIn, norm_smul, norm_inv, norm_pow, Real.norm_two]
        exact inv_mul_le_one_of_le₀
          (hmem.trans (pow_le_pow_right₀ one_le_two (by omega))) (by positivity)
      simp [h1]
  have hvanish (q k : ℕ) (hk : k ∈ Finset.range N) (hqk : k + c + 1 ≤ q) :
      lpBlock φ q (v k) = 0 := by
    apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) _).symm.trans
    rw [← (show (𝓕⁻ (0 : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) = 0 from FourierTransform.fourierInv_zero)]
    congr 1; ext ξ; rw [fourier_lpBlock_apply, zero_apply]
    by_cases h0 : (𝓕 (v k) : 𝓢(E, ℂ)) ξ = 0
    · simp [h0]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q)
      have hz : φ.inhomogeneousLittlewoodPaley (m + 1) ξ = 0 :=
        φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by
          rw [hφ_rIn, mul_one]
          exact (mem_closedBall_zero_iff.mp (hsupp k hk h0)).trans
            (pow_le_pow_right₀ one_lt_two.le (by omega : k + c ≤ m)))
      simp [hz]
  have hnorm_block (q k : ℕ) :
      ‖(lpBlock φ q (v k)).toLp 2 (volume : Measure E)‖ ≤ ‖(v k).toLp 2 (volume : Measure E)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_toLp_schwartz_sq_eq_integral_fourier, norm_toLp_schwartz_sq_eq_integral_fourier]
    refine integral_mono (integrable_norm_schwartz_sq (𝓕 (lpBlock φ q (v k))))
      (integrable_norm_schwartz_sq (𝓕 (v k))) fun ξ ↦ ?_
    rw [fourier_lpBlock_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 : |φ.inhomogeneousLittlewoodPaley q ξ| ^ 2 ≤ 1 := by
      have := φ.abs_inhomogeneousLittlewoodPaley_le_one q ξ
      nlinarith [abs_nonneg (φ.inhomogeneousLittlewoodPaley q ξ)]
    nlinarith [sq_nonneg ‖(𝓕 (v k) : 𝓢(E, ℂ)) ξ‖]
  let K : ℕ → ℕ → ℝ := fun q k ↦
    if q ≤ k + c then ((2 : ℝ) ^ q) ^ r / ((2 : ℝ) ^ k) ^ r else 0
  have hexp (q k : ℕ) (hqk : q ≤ k + c) :
      ((2 : ℝ) ^ q) ^ r / ((2 : ℝ) ^ k) ^ r = ((2 : ℝ) ^ c) ^ r * ρ ^ (k + c - q) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast ρ,
      ← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) c,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1; rw [Nat.cast_sub hqk, Nat.cast_add]; ring
  have hrow (q : ℕ) (_ : q ∈ Finset.range Q) : ∑ k ∈ Finset.range N, K q k ≤ A := by
    let S := (Finset.range N).filter fun k ↦ q ≤ k + c
    have hsum1 : ∑ k ∈ Finset.range N, K q k = ((2 : ℝ) ^ c) ^ r * ∑ k ∈ S, ρ ^ (k + c - q) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [K]; split_ifs with h <;> [exact hexp q k h; rfl]
    rw [hsum1]
    refine geom_sum_sub_bound hρ0 hρ1 S (fun k ↦ k + c - q) (N + c + 1)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
        dsimp only at heq; omega)
      (fun m hm ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega))
  have hcol (k : ℕ) (_ : k ∈ Finset.range N) : ∑ q ∈ Finset.range Q, K q k ≤ A := by
    let S := (Finset.range Q).filter fun q ↦ q ≤ k + c
    have hsum1 : ∑ q ∈ Finset.range Q, K q k = ((2 : ℝ) ^ c) ^ r * ∑ q ∈ S, ρ ^ (k + c - q) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [K]; split_ifs with h <;> [exact hexp q k h; rfl]
    rw [hsum1]
    refine geom_sum_sub_bound hρ0 hρ1 S (fun q ↦ k + c - q) (k + c + 1)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        have := (Finset.mem_filter.mp hq₁).2; have := (Finset.mem_filter.mp hq₂).2
        dsimp only at heq; omega)
      (fun m hm ↦ by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_range.mpr (by omega))
  have hschur := schur_test_sum_sq (Finset.range Q) (Finset.range N) K
    (fun k ↦ ((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 (volume : Measure E)‖)
    (by positivity : 0 ≤ A) (fun q _ k _ ↦ by dsimp only [K]; split_ifs <;> positivity)
    hrow hcol
  have hterm (q : ℕ) :
      ((2 : ℝ) ^ q) ^ (2 * r) * ‖(lpBlock φ q w).toLp 2 (volume : Measure E)‖ ^ 2 ≤
        (∑ k ∈ Finset.range N, K q k *
          (((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 (volume : Measure E)‖)) ^ 2 := by
    have hle : ((2 : ℝ) ^ q) ^ r * ‖(lpBlock φ q w).toLp 2 (volume : Measure E)‖ ≤
        ∑ k ∈ Finset.range N, K q k *
          (((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 (volume : Measure E)‖) := by
      have hlin : (lpBlock φ q w).toLp 2 (volume : Measure E) =
          ∑ k ∈ Finset.range N, (lpBlock φ q (v k)).toLp 2 (volume : Measure E) := by
        rw [show lpBlock φ q w = ∑ k ∈ Finset.range N, lpBlock φ q (v k) from map_sum _ _ _]
        exact map_sum (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) _ _
      rw [hlin]
      calc ((2 : ℝ) ^ q) ^ r * ‖∑ k ∈ Finset.range N, (lpBlock φ q (v k)).toLp 2 volume‖
          ≤ ((2 : ℝ) ^ q) ^ r * ∑ k ∈ Finset.range N, ‖(lpBlock φ q (v k)).toLp 2 volume‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ k ∈ Finset.range N, ((2 : ℝ) ^ q) ^ r * ‖(lpBlock φ q (v k)).toLp 2 volume‖ :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range N, K q k *
              (((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 (volume : Measure E)‖) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            dsimp only [K]; split_ifs with hqk
            · have hpos : ((2 : ℝ) ^ k) ^ r ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
              calc ((2 : ℝ) ^ q) ^ r * ‖(lpBlock φ q (v k)).toLp 2 volume‖
                  ≤ ((2 : ℝ) ^ q) ^ r * ‖(v k).toLp 2 volume‖ :=
                    mul_le_mul_of_nonneg_left (hnorm_block q k) (by positivity)
                _ = ((2 : ℝ) ^ q) ^ r / ((2 : ℝ) ^ k) ^ r *
                      (((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 volume‖) := by field_simp
            · rw [hvanish q k hk (by omega),
                show (0 : 𝓢(E, ℂ)).toLp 2 (volume : Measure E) = 0 from
                  map_zero (SchwartzMap.toLpCLM ℝ ℂ 2 volume), norm_zero, mul_zero, zero_mul]
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity)] at hsq
    simpa [mul_comm r 2] using hsq
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ ^ 2
      = ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (lpLow φ Q w)‖ ^ 2 := by rw [hw_eq]
    _ ≤ C_lp * ∑ q ∈ Finset.range Q,
          ((2 : ℝ) ^ q) ^ (2 * r) * ‖(lpBlock φ q w).toLp 2 (volume : Measure E)‖ ^ 2 := hClp Q w
    _ ≤ C_lp * ∑ q ∈ Finset.range Q,
          (∑ k ∈ Finset.range N, K q k *
            (((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 (volume : Measure E)‖)) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hterm q) hClp0
    _ ≤ C_lp * (A * A * ∑ k ∈ Finset.range N,
          (((2 : ℝ) ^ k) ^ r * ‖(v k).toLp 2 (volume : Measure E)‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hschur hClp0
    _ = C_lp * (A * A) * ∑ k ∈ Finset.range N,
          ((2 : ℝ) ^ k) ^ (2 * r) * ‖(v k).toLp 2 (volume : Measure E)‖ ^ 2 := by
        rw [← mul_assoc]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]; ring_nf

end LittlewoodPaleySchwartz

/-! ### Uniform `L^∞`, Gradient Stability, and Reverse Bernstein Bounds -/

section UniformLinfAndBernstein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise `L^∞` bound for a Schwartz Fourier multiplier:
`‖T_σ f x‖ ≤ (∫ ‖𝓕⁻ σ‖) * Mf`. -/
theorem norm_fourierMultiplierCLM_apply_le (σ f : 𝓢(E, ℂ)) {Mf : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ Mf) (x : E) :
    ‖SchwartzMap.fourierMultiplierCLM ℂ σ f x‖ ≤ (∫ y : E, ‖(𝓕⁻ σ : 𝓢(E, ℂ)) y‖) * Mf := by
  rw [SchwartzMap.fourierMultiplierCLM_apply_eq_integral]
  calc ‖∫ y : E, (𝓕⁻ σ : 𝓢(E, ℂ)) (x - y) • f y‖
      ≤ ∫ y : E, ‖(𝓕⁻ σ : 𝓢(E, ℂ)) (x - y) • f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, ‖(𝓕⁻ σ : 𝓢(E, ℂ)) (x - y)‖ * Mf := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (((SchwartzMap.integrable (𝓕⁻ σ)).norm.comp_sub_left x).mul_const Mf)
          (.of_forall fun y ↦ ?_)
        dsimp only; rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _)
    _ = (∫ y : E, ‖(𝓕⁻ σ : 𝓢(E, ℂ)) (x - y)‖) * Mf := integral_mul_const _ _
    _ = (∫ y : E, ‖(𝓕⁻ σ : 𝓢(E, ℂ)) y‖) * Mf := by
        rw [integral_sub_left_eq_self (fun y ↦ ‖(𝓕⁻ σ : 𝓢(E, ℂ)) y‖) volume x]

/-- Uniform `L^∞` bound for the low-pass Littlewood–Paley truncations `lpLow φ m`. -/
theorem exists_norm_lpLow_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (f : 𝓢(E, ℂ)) {Mf : ℝ}, 0 ≤ Mf →
      (∀ x, ‖f x‖ ≤ Mf) → ∀ x, ‖lpLow φ m f x‖ ≤ C * Mf := by
  let σ₀ : 𝓢(E, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  refine ⟨∫ y : E, ‖(𝓕⁻ σ₀ : 𝓢(E, ℂ)) y‖, integral_nonneg fun _ ↦ norm_nonneg _,
    fun m f {Mf} hMf hf x ↦ ?_⟩
  cases m with
  | zero =>
    rw [lpLow_zero, zero_apply, norm_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hMf
  | succ n =>
    have hcs : HasCompactSupport (fun ξ : E ↦ (φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ)) :=
      (φ.hasCompactSupport.comp_smul (inv_ne_zero (by positivity : (2 : ℝ) ^ n ≠ 0))).comp_left
        Complex.ofReal_zero
    have hcd : ContDiff ℝ ∞ (fun ξ : E ↦ (φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _))
    let σn : 𝓢(E, ℂ) := hcs.toSchwartzMap hcd
    have hσn : ⇑σn = fun ξ : E ↦ (φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ) :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have heq : lpLow φ (n + 1) f = SchwartzMap.fourierMultiplierCLM ℂ σn f := by
      rw [lpLow_succ_eq]
      change SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E ↦ (φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ))
        f = SchwartzMap.fourierMultiplierCLM ℂ (σn : E → ℂ) f
      rw [hσn]
    rw [heq]
    refine (norm_fourierMultiplierCLM_apply_le σn f hf x).trans_eq ?_
    congr 1
    simp_rw [SchwartzMap.fourierInv_coe, hσn]
    have hσ₀ : ⇑σ₀ = fun ξ : E ↦ (φ ξ : ℂ) := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    rw [hσ₀]
    exact TauCeti.integral_norm_fourierInv_comp_smul (fun ξ : E ↦ (φ ξ : ℂ))
      (inv_ne_zero (by positivity : (2 : ℝ) ^ n ≠ 0))

/-- Uniform `L^∞` bound for individual Littlewood–Paley blocks `lpBlock φ j`. -/
theorem exists_norm_lpBlock_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (f : 𝓢(E, ℂ)) {Mf : ℝ}, 0 ≤ Mf →
      (∀ x, ‖f x‖ ≤ Mf) → ∀ x, ‖lpBlock φ j f x‖ ≤ C * Mf := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_lpLow_le φ
  refine ⟨2 * C, by positivity, fun j f {Mf} hMf hf x ↦ ?_⟩
  have hdiff : lpBlock φ j f = lpLow φ (j + 1) f - lpLow φ j f := by
    rw [lpLow_apply, lpLow_apply, Finset.sum_range_succ, add_sub_cancel_left]
  rw [hdiff, sub_apply]
  calc ‖lpLow φ (j + 1) f x - lpLow φ j f x‖
      ≤ ‖lpLow φ (j + 1) f x‖ + ‖lpLow φ j f x‖ := norm_sub_le _ _
    _ ≤ C * Mf + C * Mf := add_le_add (hC (j + 1) f hMf hf x) (hC j f hMf hf x)
    _ = 2 * C * Mf := by ring

/-- Uniform `L^∞` bound for `mollBessel (kmBump E) s ε (lpBlock (kmBump E) j f)` across `j ∈ ℕ`
and `ε ∈ [0, 1]`. -/
theorem exists_norm_mollBessel_lpBlock_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (j : ℕ) (f : 𝓢(E, ℂ)) {Mf : ℝ}, 0 ≤ Mf →
      (∀ x, ‖f x‖ ≤ Mf) → ∀ x,
        ‖mollBessel (kmBump E) s ε (lpBlock (kmBump E) j f) x‖ ≤ C * ((2 : ℝ) ^ j) ^ s * Mf := by
  obtain ⟨C_k, hCk0, hCk⟩ := exists_integral_norm_fourierInv_kmEnlargedMoll_le (E := E) s
  obtain ⟨C_b, hCb0, hCb⟩ := exists_norm_lpBlock_le (kmBump E)
  refine ⟨C_k * C_b, by positivity, fun ε hε j f {Mf} hMf hf x ↦ ?_⟩
  rw [mollBessel_lpBlock_eq_enlarged (kmBump E) (kmBump E) (L := 3) (by omega)
    (by simp [kmBump_rIn, kmBump_rOut]; norm_num)]
  have h1 := norm_fourierMultiplierCLM_apply_le
    (enlargedBesselSymbol (kmBump E) (kmBump E) 3 s ε j)
    (lpBlock (kmBump E) j f) (hCb j f hMf hf) x
  have hker : ∫ y : E,
      ‖(𝓕⁻ (enlargedBesselSymbol (kmBump E) (kmBump E) 3 s ε j) : 𝓢(E, ℂ)) y‖ ≤
      C_k * ((2 : ℝ) ^ j) ^ s := by
    have hcoe : (enlargedBesselSymbol (kmBump E) (kmBump E) 3 s ε j : E → ℂ) = fun ξ : E ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * kmEnlargedMoll ε j ξ : ℝ) : ℂ) :=
      funext fun ξ ↦ by simp [kmEnlargedMoll_apply]
    simpa [SchwartzMap.fourierInv_coe, hcoe] using hCk ε hε j
  calc ‖SchwartzMap.fourierMultiplierCLM ℂ
          (enlargedBesselSymbol (kmBump E) (kmBump E) 3 s ε j) (lpBlock (kmBump E) j f) x‖
      ≤ (∫ y : E, ‖(𝓕⁻ (enlargedBesselSymbol (kmBump E) (kmBump E) 3 s ε j) : 𝓢(E, ℂ)) y‖) *
          (C_b * Mf) := h1
    _ ≤ (C_k * ((2 : ℝ) ^ j) ^ s) * (C_b * Mf) :=
        mul_le_mul_of_nonneg_right hker (mul_nonneg hCb0 hMf)
    _ = C_k * C_b * ((2 : ℝ) ^ j) ^ s * Mf := by ring

/-- `lpLow φ m` commutes with directional derivatives `∂_v`. -/
theorem lpLow_lineDerivOp (φ : ContDiffBump (0 : E)) (m : ℕ) (v : E) (f : 𝓢(E, ℂ)) :
    lpLow φ m (∂_{v} f) = ∂_{v} (lpLow φ m f) := by
  cases m with
  | zero => simp
  | succ n =>
    apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) _).symm.trans
    rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) (∂_{v} (lpLow φ (n + 1) f))]
    congr 1; ext ξ
    rw [fourier_lpLow_succ_apply, SchwartzMap.fourier_lineDerivOp_apply,
      SchwartzMap.fourier_lineDerivOp_apply, fourier_lpLow_succ_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- Uniform gradient `L^∞` stability for `lpLow φ m`. -/
theorem exists_norm_fderiv_lpLow_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (f : 𝓢(E, ℂ)) {Mg : ℝ}, 0 ≤ Mg →
      (∀ x, ‖fderiv ℝ (f : E → ℂ) x‖ ≤ Mg) →
        ∀ x, ‖fderiv ℝ (lpLow φ m f : E → ℂ) x‖ ≤ C * Mg := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_lpLow_le φ
  refine ⟨C, hC0, fun m f {Mg} hMg hf x ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hMg) fun v ↦ ?_
  have hdv : fderiv ℝ (lpLow φ m f : E → ℂ) x v = lpLow φ m (∂_{v} f) x := by
    rw [lpLow_lineDerivOp, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hdv]
  have hbd (y : E) : ‖(∂_{v} f) y‖ ≤ Mg * ‖v‖ := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact ((fderiv ℝ (f : E → ℂ) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hf y) (norm_nonneg v))
  exact (hC m (∂_{v} f) (mul_nonneg hMg (norm_nonneg v)) hbd x).trans_eq (mul_assoc C Mg ‖v‖).symm

/-- **Reverse Bernstein inequality in `L^∞`** for `j ≥ 1`:
`‖lpBlock φ j f x‖ ≤ C 2^{-j} ‖∇ f‖_∞`. -/
theorem exists_norm_lpBlock_le_of_fderiv (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ (f : 𝓢(E, ℂ)) {Mg : ℝ}, 0 ≤ Mg →
      (∀ x, ‖fderiv ℝ (f : E → ℂ) x‖ ≤ Mg) →
        ∀ x, ‖lpBlock φ j f x‖ ≤ C * ((2 : ℝ) ^ j)⁻¹ * Mg := by
  have hrin_pos : 0 < φ.rIn := φ.rIn_pos
  let K_ratio : ℝ := 2 * φ.rOut / φ.rIn
  obtain ⟨C_b, hCb⟩ :=
    SchwartzMap.exists_eLpNorm_le_eLpNorm_iteratedFDeriv_of_support_fourier_subset
      (E := E) (F := ℂ) 1 K_ratio (p := ∞) (by simp)
  obtain ⟨C_g, hCg0, hCg⟩ := exists_norm_fderiv_lpLow_le φ
  refine ⟨(4 / φ.rIn) * (C_b : ℝ) * C_g, by positivity, fun {j} hj f {Mg} hMg hf x ↦ ?_⟩
  set R : ℝ := (2 : ℝ) ^ (j - 1) * φ.rIn
  have hR : 0 < R := by positivity
  have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
  have hrin : φ.rIn ≠ 0 := hrin_pos.ne'
  have hsupp : Function.support ⇑(𝓕 (lpBlock φ j f) : 𝓢(E, ℂ)) ⊆
      {ξ | R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ K_ratio * R} := fun ξ hξ ↦ by
    have h := support_fourier_lpBlock_subset_annulus φ hj f hξ
    refine ⟨h.1, h.2.trans_eq ?_⟩
    dsimp only [K_ratio, R]; rw [h2]; field_simp
  have hbern := hCb hR (lpBlock φ j f) hsupp
  have hgrad (y : E) : ‖iteratedFDeriv ℝ 1 (lpBlock φ j f : E → ℂ) y‖ ≤ 2 * C_g * Mg := by
    rw [norm_iteratedFDeriv_one]
    have hdiff : (lpBlock φ j f : E → ℂ) =
        (lpLow φ (j + 1) f : E → ℂ) - (lpLow φ j f : E → ℂ) := by
      ext z
      have h : lpBlock φ j f = lpLow φ (j + 1) f - lpLow φ j f := by
        rw [lpLow_apply, lpLow_apply, Finset.sum_range_succ, add_sub_cancel_left]
      simp [h]
    rw [hdiff, fderiv_sub (lpLow φ (j + 1) f).differentiableAt (lpLow φ j f).differentiableAt]
    calc ‖fderiv ℝ (lpLow φ (j + 1) f : E → ℂ) y - fderiv ℝ (lpLow φ j f : E → ℂ) y‖
        ≤ ‖fderiv ℝ (lpLow φ (j + 1) f : E → ℂ) y‖ + ‖fderiv ℝ (lpLow φ j f : E → ℂ) y‖ :=
          norm_sub_le _ _
      _ ≤ C_g * Mg + C_g * Mg := add_le_add (hCg (j + 1) f hMg hf y) (hCg j f hMg hf y)
      _ = 2 * C_g * Mg := by ring
  have hgrad_lp : eLpNorm (iteratedFDeriv ℝ 1 (lpBlock φ j f : E → ℂ)) ∞ volume ≤
      ENNReal.ofReal (2 * C_g * Mg) := by
    rw [eLpNorm_exponent_top
      (((lpBlock φ j f).smooth 1).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable]
    exact essSup_le_of_ae_le _ (.of_forall fun y ↦ by
      dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgrad y))
  set M : ℝ := (4 / φ.rIn) * (C_b : ℝ) * C_g * ((2 : ℝ) ^ j)⁻¹ * Mg
  have hR_inv : R⁻¹ = (2 / φ.rIn) * ((2 : ℝ) ^ j)⁻¹ := by
    dsimp only [R]; rw [h2]; field_simp
  have hle_M : eLpNorm (lpBlock φ j f : E → ℂ) ∞ volume ≤ ENNReal.ofReal M := by
    refine hbern.trans ((mul_le_mul_of_nonneg_left hgrad_lp zero_le).trans_eq ?_)
    rw [pow_one, hR_inv, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hae : ∀ᵐ y ∂(volume : Measure E), ‖lpBlock φ j f y‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (lpBlock φ j f : E → ℂ) (volume : Measure E)] with
      y hy
    rw [← eLpNorm_exponent_top (lpBlock φ j f).continuous.aestronglyMeasurable] at hy
    have h1 : ENNReal.ofReal ‖lpBlock φ j f y‖ ≤ ENNReal.ofReal M := by
      rw [ofReal_norm]; exact hy.trans hle_M
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M)).mp h1
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (volume : Measure E) {y : E | M < ‖lpBlock φ j f y‖} :=
    (isOpen_lt continuous_const (lpBlock φ j f).continuous.norm).measure_pos volume ⟨x, hlt⟩
  exact hpos.ne' (measure_mono_null (fun y hy ↦ not_le.mpr hy) (ae_iff.mp hae))

end UniformLinfAndBernstein

/-! ### Finite-`N` Bony Paraproduct and Tame Product Estimate -/

section TameProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Finite-`N` Bony paraproduct `T^N_f g = ∑_{k ∈ Ico (d + 1) N} (S_{k-d} f) · (Δ_k g)`
associated to a Littlewood–Paley bump `φ` and separation offset `d`. -/
def bonyPara (φ : ContDiffBump (0 : E)) (d N : ℕ) (f g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  ∑ k ∈ Finset.Ico (d + 1) N,
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ (k - d) f) (lpBlock φ k g)

/-- Definitional unfolding of `bonyPara`. -/
theorem bonyPara_def (φ : ContDiffBump (0 : E)) (d N : ℕ) (f g : 𝓢(E, ℂ)) :
    bonyPara φ d N f g = ∑ k ∈ Finset.Ico (d + 1) N,
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ (k - d) f) (lpBlock φ k g) := by
  rfl

/-- Finite-`N` Bony resonant remainder
`R^N(f, g) = ∑_{j < N} ∑_{k < N, |j - k| ≤ d} (Δ_j f) · (Δ_k g)` associated to `φ` and `d`. -/
def bonyRem (φ : ContDiffBump (0 : E)) (d N : ℕ) (f g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  ∑ j ∈ Finset.range N,
    ∑ k ∈ (Finset.range N).filter (fun k ↦ j ≤ k + d ∧ k ≤ j + d),
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpBlock φ j f) (lpBlock φ k g)

/-- Definitional unfolding of `bonyRem`. -/
theorem bonyRem_def (φ : ContDiffBump (0 : E)) (d N : ℕ) (f g : 𝓢(E, ℂ)) :
    bonyRem φ d N f g = ∑ j ∈ Finset.range N,
      ∑ k ∈ (Finset.range N).filter (fun k ↦ j ≤ k + d ∧ k ≤ j + d),
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpBlock φ j f) (lpBlock φ k g) := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pairing_mul_comm (f g : 𝓢(E, ℂ)) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) g f := by
  ext x; simp [mul_comm]

/-- Symmetry of the Bony resonant remainder `bonyRem`. -/
theorem bonyRem_comm (φ : ContDiffBump (0 : E)) (d N : ℕ) (f g : 𝓢(E, ℂ)) :
    bonyRem φ d N f g = bonyRem φ d N g f := by
  simp only [bonyRem_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : k ≤ j + d ∧ j ≤ k + d
  · simp [h, pairing_mul_comm]
  · have h' : ¬(j ≤ k + d ∧ k ≤ j + d) := fun h1 ↦ h ⟨h1.2, h1.1⟩
    simp [h, h']

private lemma sum_ite_add_lt_eq {α : Type*} [AddCommMonoid α] (d N : ℕ) (F : ℕ → ℕ → α) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + d < k then F j k else 0) =
      ∑ k ∈ Finset.Ico (d + 1) N, ∑ j ∈ Finset.range (k - d), F j k := by
  rw [Finset.sum_comm]
  have hinner (k : ℕ) (hk : k ∈ Finset.range N) :
      ∑ j ∈ Finset.range N, (if j + d < k then F j k else 0) =
        if d + 1 ≤ k then ∑ j ∈ Finset.range (k - d), F j k else 0 := by
    split_ifs with hkd
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp hk; omega
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

/-- **Finite-`N` Bony paraproduct identity**:
`(S_N f) · (S_N g) = T^N_f g + T^N_g f + R^N(f, g)`. -/
theorem pairing_lpLow_eq_bony (φ : ContDiffBump (0 : E)) (d N : ℕ) (f g : 𝓢(E, ℂ)) :
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ N f) (lpLow φ N g) =
      bonyPara φ d N f g + bonyPara φ d N g f + bonyRem φ d N f g := by
  let F : ℕ → ℕ → 𝓢(E, ℂ) := fun j k ↦
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpBlock φ j f) (lpBlock φ k g)
  have h1 : SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ N f) (lpLow φ N g) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, F j k := by
    rw [lpLow_apply, lpLow_apply, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_sum, sum_apply]
  have hpara1 : bonyPara φ d N f g =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j + d < k then F j k else 0 := by
    rw [sum_ite_add_lt_eq, bonyPara_def]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [lpLow_apply, map_sum, sum_apply]
  have hpara2 : bonyPara φ d N g f =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if k + d < j then F j k else 0 := by
    have hsw : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if k + d < j then F j k else 0) =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k + d < j then F j k else 0 :=
      Finset.sum_comm
    rw [hsw, sum_ite_add_lt_eq d N (fun k j ↦ F j k), bonyPara_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lpLow_apply, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ pairing_mul_comm _ _
  have hrem : bonyRem φ d N f g =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if j ≤ k + d ∧ k ≤ j + d then F j k else 0 := by
    simp only [bonyRem_def, Finset.sum_filter]; rfl
  rw [h1, hpara1, hpara2, hrem, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlt1 : j + d < k
  · simp [hlt1, show ¬(k + d < j) by omega, show ¬(j ≤ k + d ∧ k ≤ j + d) by omega]
  · by_cases hlt2 : k + d < j
    · simp [hlt1, hlt2, show ¬(j ≤ k + d ∧ k ≤ j + d) by omega]
    · simp [hlt1, hlt2, show j ≤ k + d ∧ k ≤ j + d by omega]

/-- Convergence of `(S_N f) · (S_N g)` to `f · g` in `H^r(E, ℂ)` for any `r : ℝ`. -/
theorem tendsto_toBessel_pairing_lpLow (φ : ContDiffBump (0 : E)) (r : ℝ) (f g : 𝓢(E, ℂ)) :
    Tendsto (fun N ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ N f) (lpLow φ N g))) atTop
      (𝓝 (SchwartzMap.toBesselPotentialSpaceCLM r 2
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g))) := by
  let r₀ : ℝ := max r ((Module.finrank ℝ E : ℝ) + 1)
  have hrr₀ : r ≤ r₀ := le_max_left _ _
  have hr₀ : Module.finrank ℝ E < 2 * r₀ := by
    have : (Module.finrank ℝ E : ℝ) + 1 ≤ r₀ := le_max_right _ _
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hf : Tendsto (fun N ↦ SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 (lpLow φ N f)) atTop
      (𝓝 (SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 f)) :=
    ((SchwartzMap.toBesselPotentialSpaceCLM r₀ 2).continuous.tendsto f).comp
      (by simpa [lpLow_apply, lpBlock_apply] using
        SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ f)
  have hg : Tendsto (fun N ↦ SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 (lpLow φ N g)) atTop
      (𝓝 (SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 g)) :=
    ((SchwartzMap.toBesselPotentialSpaceCLM r₀ 2).continuous.tendsto g).comp
      (by simpa [lpLow_apply, lpBlock_apply] using
        SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ g)
  have hmul : Tendsto (fun N ↦ besselMul hr₀
      (SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 (lpLow φ N f))
      (SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 (lpLow φ N g))) atTop
      (𝓝 (besselMul hr₀ (SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 f)
        (SchwartzMap.toBesselPotentialSpaceCLM r₀ 2 g))) :=
    ((besselMul hr₀).continuous₂.tendsto _).comp (hf.prodMk_nhds hg)
  have hinc := ((inclusion hrr₀).continuous.tendsto _).comp hmul
  simpa only [Function.comp_def, besselMul_toBesselPotentialSpaceCLM,
    inclusion_toBesselPotentialSpaceCLM] using hinc

/-- `H^r` bound for the Bony paraproduct `bonyPara φ d N f g` (valid for all `r : ℝ`):
`‖T^N_f g‖_{H^r} ≤ C ‖f‖_∞ ‖g‖_{H^r}`. -/
theorem exists_norm_bonyPara_bessel_le (φ : ContDiffBump (0 : E)) {d : ℕ}
    (hsep : 2 * φ.rOut ≤ (2 : ℝ) ^ d * φ.rIn) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f g : 𝓢(E, ℂ)) {Mf : ℝ}, 0 ≤ Mf →
      (∀ x, ‖f x‖ ≤ Mf) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bonyPara φ d N f g)‖ ≤
          C * Mf * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 g‖ := by
  obtain ⟨C_a, hCa0, hCa⟩ := exists_norm_sum_bessel_sq_le_of_annular_support (E := E) r
    (c₁ := φ.rIn / 4) (c₂ := 2 * φ.rOut) (by linarith [φ.rIn_pos]) (d + 1)
  obtain ⟨C_l, hCl0, hCl⟩ := exists_norm_lpLow_le φ
  obtain ⟨C_s, hCs0, hCs⟩ := exists_sum_sq_lpBlock_le φ r
  refine ⟨Real.sqrt (C_a * C_s) * C_l, by positivity, fun N f g {Mf} hMf hf ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [bonyPara_def]
  have h1 := hCa N (fun k ↦
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpLow φ (k - d) f) (lpBlock φ k g))
    fun k hk ↦ by
      have hk1 : d + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      refine (support_fourier_pairing_lpLow_lpBlock_subset φ hsep hk1 f g).trans fun ξ hξ ↦ ⟨?_, ?_⟩
      · have hpos : 1 ≤ k := by omega
        have hk2 : (2 : ℝ) ^ (k - 1) * (φ.rIn / 2) = (2 : ℝ) ^ k * (φ.rIn / 4) := by
          rw [show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hpos]]
          ring
        linarith [hξ.1]
      · have hk2 : (2 : ℝ) ^ (k + 1) * φ.rOut = (2 : ℝ) ^ k * (2 * φ.rOut) := by
          rw [pow_succ']; ring
        linarith [hξ.2]
  have hterm (k : ℕ) :
      ((2 : ℝ) ^ k) ^ (2 * r) *
          ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpLow φ (k - d) f) (lpBlock φ k g)).toLp 2 (volume : Measure E)‖ ^ 2 ≤
        (C_l * Mf) ^ 2 *
          (((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 (volume : Measure E)‖ ^ 2) := by
    have hlp := norm_toLp_pairing_mul_le_left (lpLow φ (k - d) f) (lpBlock φ k g)
      (mul_nonneg hCl0 hMf) (hCl (k - d) f hMf hf)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlp 2
    rw [mul_pow] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  have hsub : Finset.Ico (d + 1) N ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
          (∑ k ∈ Finset.Ico (d + 1) N, SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpLow φ (k - d) f) (lpBlock φ k g))‖ ^ 2
      ≤ C_a * ∑ k ∈ Finset.Ico (d + 1) N, ((2 : ℝ) ^ k) ^ (2 * r) *
          ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpLow φ (k - d) f) (lpBlock φ k g)).toLp 2 volume‖ ^ 2 := h1
    _ ≤ C_a * ∑ k ∈ Finset.Ico (d + 1) N, (C_l * Mf) ^ 2 *
          (((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) hCa0
    _ = C_a * (C_l * Mf) ^ 2 * ∑ k ∈ Finset.Ico (d + 1) N,
          ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ C_a * (C_l * Mf) ^ 2 * ∑ k ∈ Finset.range N,
          ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ C_a * (C_l * Mf) ^ 2 * (C_s * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hCs N g) (by positivity)
    _ = (Real.sqrt (C_a * C_s) * C_l * Mf *
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 g‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (mul_nonneg hCa0 hCs0)]; ring

/-- `H^r` bound for the Bony resonant remainder `bonyRem φ d N f g` (`r > 0`):
`‖R^N(f, g)‖_{H^r} ≤ C ‖f‖_∞ ‖g‖_{H^r}`. -/
theorem exists_norm_bonyRem_bessel_le (φ : ContDiffBump (0 : E)) (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f g : 𝓢(E, ℂ)) {Mf : ℝ}, 0 ≤ Mf →
      (∀ x, ‖f x‖ ≤ Mf) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bonyRem φ d N f g)‖ ≤
          C * Mf * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 g‖ := by
  have hrout : 0 < φ.rOut := φ.rOut_pos
  let R₀ : ℝ := (2 : ℝ) ^ (d + 1) * φ.rOut
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨C_ball, hCball0, hCball⟩ := exists_norm_sum_bessel_sq_le_of_ball_support (E := E) hr hR₀
  obtain ⟨C_b, hCb0, hCb⟩ := exists_norm_lpBlock_le φ
  obtain ⟨C_s, hCs0, hCs⟩ := exists_sum_sq_lpBlock_le φ r
  set M_d : ℕ := 2 * d + 1
  set K₀ : ℝ := C_ball * (M_d : ℝ) ^ 2 * (((2 : ℝ) ^ d) ^ (2 * r)) * C_s
  refine ⟨Real.sqrt K₀ * C_b, by positivity, fun N f g {Mf} hMf hf ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [bonyRem_def]
  let S (j : ℕ) : Finset ℕ := (Finset.range N).filter fun k ↦ j ≤ k + d ∧ k ≤ j + d
  let v (j : ℕ) : 𝓢(E, ℂ) := ∑ k ∈ S j,
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpBlock φ j f) (lpBlock φ k g)
  have hcard_S (j : ℕ) : (S j).card ≤ M_d := by
    have hsub : S j ⊆ Finset.Icc (j - d) (j + d) := fun k hk ↦ by
      have h := (Finset.mem_filter.mp hk).2; rw [Finset.mem_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by simp [M_d]; omega)
  have hv_supp (j : ℕ) (_ : j ∈ Finset.range N) :
      Function.support ⇑(𝓕 (v j) : 𝓢(E, ℂ)) ⊆ closedBall 0 ((2 : ℝ) ^ j * R₀) := by
    intro ξ hξ
    rw [Function.mem_support, FourierTransform.fourier_sum, sum_apply] at hξ
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    have hk_le : k ≤ j + d := (Finset.mem_filter.mp hk).2.2
    have hmax : max j k + 1 ≤ j + d + 1 := by simp [max_le_iff]; omega
    have hmem := mem_closedBall_zero_iff.mp (support_fourier_pairing_lpBlock_subset φ j k f g hkne)
    rw [mem_closedBall_zero_iff]
    refine hmem.trans (le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two hmax) hrout.le) ?_)
    dsimp only [R₀]; rw [pow_add]; ring_nf; rfl
  have hv_norm (j : ℕ) :
      ((2 : ℝ) ^ j) ^ (2 * r) * ‖(v j).toLp 2 (volume : Measure E)‖ ^ 2 ≤
        (M_d : ℝ) * ((2 : ℝ) ^ d) ^ (2 * r) * (C_b * Mf) ^ 2 *
          ∑ k ∈ S j, ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 := by
    have hnorm := norm_sum_toLp_sq_le_card_mul (S j)
      (fun k ↦ SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (lpBlock φ j f) (lpBlock φ k g))
      (hcard_S j)
    have hinner : ∑ k ∈ S j, ((2 : ℝ) ^ j) ^ (2 * r) *
          ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpBlock φ j f) (lpBlock φ k g)).toLp 2 volume‖ ^ 2 ≤
        ((2 : ℝ) ^ d) ^ (2 * r) * (C_b * Mf) ^ 2 *
          ∑ k ∈ S j, ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hjk : j ≤ k + d := (Finset.mem_filter.mp hk).2.1
      have h2j : ((2 : ℝ) ^ j) ^ (2 * r) ≤ ((2 : ℝ) ^ d) ^ (2 * r) * ((2 : ℝ) ^ k) ^ (2 * r) := by
        calc ((2 : ℝ) ^ j) ^ (2 * r) ≤ ((2 : ℝ) ^ (k + d)) ^ (2 * r) :=
              Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two hjk) (by positivity)
          _ = ((2 : ℝ) ^ d) ^ (2 * r) * ((2 : ℝ) ^ k) ^ (2 * r) := by
              rw [pow_add, mul_comm, Real.mul_rpow (by positivity) (by positivity)]
      have hlp := norm_toLp_pairing_mul_le_left (lpBlock φ j f) (lpBlock φ k g)
        (mul_nonneg hCb0 hMf) (hCb j f hMf hf)
      have hsq : ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
            (lpBlock φ j f) (lpBlock φ k g)).toLp 2 volume‖ ^ 2 ≤
          (C_b * Mf) ^ 2 * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlp 2
      exact (mul_le_mul h2j hsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := (mul_le_mul_of_nonneg_left hnorm (by positivity :
      0 ≤ ((2 : ℝ) ^ j) ^ (2 * r))).trans_eq (by
        rw [← mul_assoc, mul_comm _ (M_d : ℝ), mul_assoc, Finset.mul_sum])
    exact (h1.trans (mul_le_mul_of_nonneg_left hinner (by positivity))).trans_eq (by ring)
  have hdouble : ∑ j ∈ Finset.range N,
        ∑ k ∈ S j, ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 ≤
      (M_d : ℝ) * ∑ k ∈ Finset.range N,
        ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2 := by
    let a (k : ℕ) : ℝ := ((2 : ℝ) ^ k) ^ (2 * r) * ‖(lpBlock φ k g).toLp 2 volume‖ ^ 2
    have hcomm : ∑ j ∈ Finset.range N, ∑ k ∈ S j, a k =
        ∑ k ∈ Finset.range N, ((S k).card : ℝ) * a k := by
      simp_rw [S, Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hite : ∑ j ∈ Finset.range N, (if j ≤ k + d ∧ k ≤ j + d then a k else 0) =
          ∑ _j ∈ (Finset.range N).filter (fun j ↦ k ≤ j + d ∧ j ≤ k + d), a k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ by
          by_cases h : j ≤ k + d ∧ k ≤ j + d <;>
            simp [h, show k ≤ j + d ∧ j ≤ k + d ↔ j ≤ k + d ∧ k ≤ j + d by tauto]
      rw [hite, Finset.sum_const, nsmul_eq_mul]
    rw [hcomm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S k) (by positivity)
  have h1 := (hCball N v hv_supp).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ hv_norm j) hCball0)
  rw [← Finset.mul_sum, ← mul_assoc] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hdouble (by positivity))
  have h3 := h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hCs N g) (by positivity)) (by positivity))
  exact h3.trans_eq (by
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ K₀)]; dsimp only [K₀]; ring)

/-- **Tame Product Estimate on `𝓢(E, ℂ)`** (`r > 0`):
`‖f · g‖_{H^r} ≤ C (‖f‖_∞ ‖g‖_{H^r} + ‖g‖_∞ ‖f‖_{H^r})`. -/
theorem exists_norm_pairing_bessel_le_tame {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : 𝓢(E, ℂ)) {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      (∀ x, ‖f x‖ ≤ Mf) → (∀ x, ‖g x‖ ≤ Mg) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)‖ ≤
          C * (Mf * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 g‖ +
            Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 f‖) := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hsep : 2 * φ.rOut ≤ (2 : ℝ) ^ 2 * φ.rIn := by
    change 2 * (2 : ℝ) ≤ (2 : ℝ) ^ 2 * 1; norm_num
  obtain ⟨C_p, hCp0, hCp⟩ := exists_norm_bonyPara_bessel_le φ hsep r
  obtain ⟨C_r, hCr0, hCr⟩ := exists_norm_bonyRem_bessel_le φ 2 hr
  refine ⟨C_p + C_r, add_nonneg hCp0 hCr0, fun f g {Mf Mg} hMf hMg hf hg ↦ ?_⟩
  refine le_of_tendsto (tendsto_toBessel_pairing_lpLow φ r f g).norm (.of_forall fun N ↦ ?_)
  rw [pairing_lpLow_eq_bony φ 2 N f g, map_add, map_add]
  have h1 := hCp N f g hMf hf
  have h2 := hCp N g f hMg hg
  have h3 := hCr N f g hMf hf
  have htri := (norm_add_le (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bonyPara φ 2 N f g) +
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (bonyPara φ 2 N g f))
      (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bonyRem φ 2 N f g))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hnn : 0 ≤ C_r * Mg * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 f‖ := by positivity
  linarith

/-- **Tame Product Estimate on `H^r(E, ℂ)`** (`dim E < 2 r`):
`‖u · v‖_{H^r} ≤ C (‖u‖_{C₀} ‖v‖_{H^r} + ‖v‖_{C₀} ‖u‖_{H^r})`. -/
theorem exists_norm_besselMul_le_tame {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : H^{r}(E, ℂ)),
      ‖besselMul hr u v‖ ≤
        C * (‖toZeroAtInftyCLM hr u‖ * ‖v‖ + ‖toZeroAtInftyCLM hr v‖ * ‖u‖) := by
  have hr_pos : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  obtain ⟨C, hC0, hC⟩ := exists_norm_pairing_bessel_le_tame (E := E) hr_pos
  refine ⟨C, hC0, fun u v ↦ ?_⟩
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) r
    ENNReal.ofNat_ne_top
  obtain ⟨un, hun_mem, hun_lim⟩ := mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ u)
  obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ v)
  choose fn hfn using hun_mem; choose gn hgn using hvn_mem
  have hfn_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (fn n)) atTop (𝓝 u) :=
    by simpa only [hfn] using hun_lim
  have hgn_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (gn n)) atTop (𝓝 v) :=
    by simpa only [hgn] using hvn_lim
  have hlhs := (((besselMul hr).continuous₂.tendsto _).comp (hfn_lim.prodMk_nhds hgn_lim)).norm
  have hrhs := ((((toZeroAtInftyCLM hr).continuous.tendsto u).comp hfn_lim |>.norm.mul
    hgn_lim.norm).add (((toZeroAtInftyCLM hr).continuous.tendsto v).comp hgn_lim |>.norm.mul
    hfn_lim.norm)).const_mul C
  refine le_of_tendsto_of_tendsto hlhs hrhs (.of_forall fun n ↦ ?_)
  simp only [Function.comp_def, Function.uncurry, besselMul_toBesselPotentialSpaceCLM]
  exact hC (fn n) (gn n) (norm_nonneg _) (norm_nonneg _)
    (norm_schwartz_le_norm_toZeroAtInftyCLM hr (fn n))
    (norm_schwartz_le_norm_toZeroAtInftyCLM hr (gn n))

end TameProduct

end PaperLib.Analysis.Pseudodifferential
