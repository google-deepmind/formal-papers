module

public import PaperLib.Analysis.Fourier.PeriodicStrip.Basic
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.InnerProductSpace.L2.Product

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Plancherel Theory on the Periodic Strip

Building on the strip measures and pointwise Fourier transforms in
`PaperLib.Analysis.Fourier.PeriodicStrip.Basic`, this module establishes the unitary $L^2$
Plancherel theory on the periodic strip $\mathbb{T}_{2\pi} \times \mathbb{R}$.

We first identify $L^2(\mathrm{stripVolume})$ unitarily with $L^2(\mathrm{stripHaar})$ by
scaling by $\sqrt{2\pi}$ (`stripVolumeToHaarEquiv`). On $L^2(\mathrm{stripHaar})$, the
harmonic mode embeddings `stripModeEmbed k : L²(ℝ) →ₗᵢ[ℂ] L²(stripHaar)` defined by
$g \mapsto ((x, y) \mapsto e^{ikx} g(y))$ form a complete orthogonal family (`IsHilbertSum`).
Conjugating the resulting mode decomposition by the one-dimensional Hilbert-space Bochner–Plancherel
equivalence `MeasureTheory.Lp.bochnerPlancherelEquiv` yields the unitary strip Plancherel
isomorphism
`MeasureTheory.stripPlancherelEquiv : Lp ℂ 2 stripVolume ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure`.

On $L^1 \cap L^2$, both `stripPlancherelEquiv` and `stripPlancherelEquiv.symm` agree almost
everywhere with the pointwise integrals `stripFourier` and `stripFourierInv`, yielding the
Plancherel norm identity, the Parseval inner-product identity, vanishing rigidity for continuous
$L^1 \cap L^2$ functions, and an explicit first-harmonic Gaussian witness.

## Main declarations

* `MeasureTheory.stripVolumeToHaarEquiv`, `MeasureTheory.coeFn_stripVolumeToHaarEquiv`,
  `MeasureTheory.coeFn_stripVolumeToHaarEquiv_symm`, `MeasureTheory.norm_stripVolumeToHaarEquiv`:
  unitary identification $L^2(\mathrm{stripVolume}) \simeq_{\mathrm{li}} L^2(\mathrm{stripHaar})$.
* `MeasureTheory.stripModeEmbed`, `MeasureTheory.coeFn_stripModeEmbed`,
  `MeasureTheory.inner_stripModeEmbed_of_ne`, `MeasureTheory.orthogonalFamily_stripModeEmbed`,
  `MeasureTheory.orthogonal_iSup_range_stripModeEmbed_eq_bot`,
  `MeasureTheory.topologicalClosure_iSup_range_stripModeEmbed_eq_top`,
  `MeasureTheory.isHilbertSum_stripModeEmbed`: Hilbert-sum mode decomposition of
  $L^2(\mathrm{stripHaar})$.
* `MeasureTheory.stripPlancherelEquiv`, `MeasureTheory.norm_stripPlancherelEquiv`,
  `MeasureTheory.inner_stripPlancherelEquiv`: unitary Plancherel isometry equivalence
  $L^2(\mathrm{stripVolume}) \simeq_{\mathrm{li}} L^2(\mathrm{stripFreqMeasure})$.
* `MeasureTheory.Integrable.coeFn_stripPlancherelEquiv_toLp`,
  `MeasureTheory.Integrable.coeFn_stripPlancherelEquiv_symm_toLp`,
  `MeasureTheory.Integrable.eLpNorm_stripFourier_two_eq`,
  `MeasureTheory.Integrable.memLp_stripFourier_two`,
  `MeasureTheory.Integrable.integral_norm_sq_stripFourier_eq`,
  `MeasureTheory.Integrable.summable_integral_norm_sq_stripFourier`,
  `MeasureTheory.Integrable.tsum_integral_norm_sq_stripFourier_eq`,
  `MeasureTheory.Integrable.integral_inner_stripFourier_eq`,
  `MeasureTheory.Integrable.memLp_stripFourierInv_two`,
  `MeasureTheory.Integrable.integral_norm_sq_stripFourierInv_eq`: $L^1 \cap L^2$ agreement for
  both forward and inverse transforms, Plancherel norm identities, and Parseval inner-product
  identity.
* `MeasureTheory.ae_eq_zero_of_stripFourier_eq_zero`,
  `MeasureTheory.eq_zero_of_continuous_stripFourier_eq_zero`: $L^1 \cap L^2$ and continuous
  vanishing rigidity.
* `MeasureTheory.stripGaussianFirstHarmonic`, `MeasureTheory.integrable_stripGaussianFirstHarmonic`,
  `MeasureTheory.memLp_stripGaussianFirstHarmonic`,
  `MeasureTheory.stripFourier_stripGaussianFirstHarmonic`,
  `MeasureTheory.integral_norm_sq_stripGaussianFirstHarmonic`,
  `MeasureTheory.norm_sq_toLp_stripGaussianFirstHarmonic`: explicit first-harmonic Gaussian witness
  with exact forward transform and $L^2$ norm squared $2\pi\sqrt{\pi}$.

## References

* Xueke Pu, Wenli Zhou, Dongfen Bian, *Linear stability analysis of the Couette flow for the 2D
  Euler-Poisson system*, arXiv:2401.17102 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal ComplexConjugate FourierTransform InnerProductSpace Topology

namespace MeasureTheory

private theorem twoPiPosFact : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private theorem norm_addCircle_fourier (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    ‖AddCircle.fourier k x‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

private theorem norm_cexp_mul_I (y ξ : ℝ) :
    ‖Complex.exp ((y * ξ : ℂ) * Complex.I)‖ = 1 := by
  rw [show (y * ξ : ℂ) * Complex.I = ((y * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

section StripPlancherel

private theorem eLpNorm_stripVolume_eq_sqrt_mul_haar (f : PeriodicStrip → ℂ) :
    eLpNorm f 2 stripVolume =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * eLpNorm f 2 stripHaar := by
  rw [stripVolume_def, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne']
  congr 1
  have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [h2, ENNReal.ofReal_rpow_of_nonneg Real.two_pi_pos.le (by positivity), ← Real.sqrt_eq_rpow]

private theorem memLp_haar_of_stripVolume (u : Lp ℂ 2 stripVolume) :
    MemLp (fun p : PeriodicStrip ↦ (Real.sqrt (2 * Real.pi) : ℂ) * u p) 2 stripHaar :=
  (memLp_stripVolume_iff_haar.mp (Lp.memLp u)).const_mul (Real.sqrt (2 * Real.pi) : ℂ)

private theorem memLp_stripVolume_of_haar (v : Lp ℂ 2 stripHaar) :
    MemLp (fun p : PeriodicStrip ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * v p) 2 stripVolume :=
  (memLp_stripVolume_iff_haar.mpr (Lp.memLp v)).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)

/-- Unitary identification `Lp ℂ 2 stripVolume ≃ₗᵢ[ℂ] Lp ℂ 2 stripHaar` scaling functions by
`√(2π)`. -/
def stripVolumeToHaarEquiv : Lp ℂ 2 stripVolume ≃ₗᵢ[ℂ] Lp ℂ 2 stripHaar where
  toFun u := (memLp_haar_of_stripVolume u).toLp
    (fun p : PeriodicStrip ↦ (Real.sqrt (2 * Real.pi) : ℂ) * u p)
  invFun v := (memLp_stripVolume_of_haar v).toLp
    (fun p : PeriodicStrip ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * v p)
  left_inv u := by
    apply Lp.ext
    have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have h2 : (fun p : PeriodicStrip ↦ (memLp_haar_of_stripVolume u).toLp _ p) =ᵐ[stripVolume]
        fun p ↦ (Real.sqrt (2 * Real.pi) : ℂ) * u p :=
      ae_stripVolume_eq_stripHaar ▸ (memLp_haar_of_stripVolume u).coeFn_toLp
    filter_upwards [(memLp_stripVolume_of_haar ((memLp_haar_of_stripVolume u).toLp _)).coeFn_toLp,
      h2] with p hp1 hp2
    rw [hp1, hp2, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  right_inv v := by
    apply Lp.ext
    have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have h2 : (fun p : PeriodicStrip ↦ (memLp_stripVolume_of_haar v).toLp _ p) =ᵐ[stripHaar]
        fun p ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * v p :=
      ae_stripVolume_eq_stripHaar.symm ▸ (memLp_stripVolume_of_haar v).coeFn_toLp
    filter_upwards [(memLp_haar_of_stripVolume ((memLp_stripVolume_of_haar v).toLp _)).coeFn_toLp,
      h2] with p hp1 hp2
    rw [hp1, hp2, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  map_add' u₁ u₂ := by
    apply Lp.ext
    have hadd : (⇑(u₁ + u₂) : PeriodicStrip → ℂ) =ᵐ[stripHaar] fun p ↦ u₁ p + u₂ p :=
      ae_stripVolume_eq_stripHaar.symm ▸ Lp.coeFn_add u₁ u₂
    filter_upwards [(memLp_haar_of_stripVolume (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_haar_of_stripVolume u₁).toLp _)
        ((memLp_haar_of_stripVolume u₂).toLp _),
      (memLp_haar_of_stripVolume u₁).coeFn_toLp,
      (memLp_haar_of_stripVolume u₂).coeFn_toLp, hadd] with p hp1 hp2 hp3 hp4 hpadd
    rw [hp1, hp2, Pi.add_apply, hp3, hp4, hpadd, mul_add]
  map_smul' c u := by
    apply Lp.ext
    have hsmul : (⇑(c • u) : PeriodicStrip → ℂ) =ᵐ[stripHaar] fun p ↦ c * u p :=
      ae_stripVolume_eq_stripHaar.symm ▸ Lp.coeFn_smul c u
    filter_upwards [(memLp_haar_of_stripVolume (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_haar_of_stripVolume u).toLp _),
      (memLp_haar_of_stripVolume u).coeFn_toLp, hsmul] with p hp1 hp2 hp3 hps
    rw [RingHom.id_apply, hp1, hp2, Pi.smul_apply, smul_eq_mul, hp3, hps, mul_left_comm]
  norm_map' u := by
    change ‖(memLp_haar_of_stripVolume u).toLp _‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae ((memLp_haar_of_stripVolume u).coeFn_toLp),
      show (fun p : PeriodicStrip ↦ (Real.sqrt (2 * Real.pi) : ℂ) * u p) =
        (Real.sqrt (2 * Real.pi) : ℂ) • ⇑u from rfl,
      eLpNorm_const_smul, eLpNorm_stripVolume_eq_sqrt_mul_haar]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Almost-everywhere representative of `stripVolumeToHaarEquiv u`. -/
theorem coeFn_stripVolumeToHaarEquiv (u : Lp ℂ 2 stripVolume) :
    (⇑(stripVolumeToHaarEquiv u) : PeriodicStrip → ℂ) =ᵐ[stripHaar]
      fun p : PeriodicStrip ↦ (Real.sqrt (2 * Real.pi) : ℂ) * u p :=
  (memLp_haar_of_stripVolume u).coeFn_toLp

/-- Almost-everywhere representative of `stripVolumeToHaarEquiv.symm v`. -/
theorem coeFn_stripVolumeToHaarEquiv_symm (v : Lp ℂ 2 stripHaar) :
    (⇑(stripVolumeToHaarEquiv.symm v) : PeriodicStrip → ℂ) =ᵐ[stripVolume]
      fun p : PeriodicStrip ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * v p :=
  (memLp_stripVolume_of_haar v).coeFn_toLp

/-- Norm preservation of `stripVolumeToHaarEquiv`. -/
theorem norm_stripVolumeToHaarEquiv (u : Lp ℂ 2 stripVolume) :
    ‖stripVolumeToHaarEquiv u‖ = ‖u‖ :=
  stripVolumeToHaarEquiv.norm_map u

private theorem stripHaar_eq_prod :
    ((@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact).prod (volume : Measure ℝ)) =
      stripHaar :=
  rfl

private def lpCastHaarEquiv :
    Lp ℂ 2 ((@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact).prod (volume : Measure ℝ))
      ≃ₗᵢ[ℂ] Lp ℂ 2 stripHaar :=
  stripHaar_eq_prod ▸ LinearIsometryEquiv.refl ℂ _

private theorem coeFn_lpCastMeasure {α : Type*} {m : MeasurableSpace α}
    {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) :
    (⇑(h ▸ f : Lp ℂ 2 μ₂) : α → ℂ) =ᵐ[μ₂] ⇑f := by
  subst h
  exact .refl _ _

/-- Isometric embedding of the $k$-th harmonic mode
`Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 stripHaar` sending `g ↦ (x, y) ↦ fourier k x * g y`. -/
def stripModeEmbed (k : ℤ) : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 stripHaar where
  toFun g := lpCastHaarEquiv (Lp.prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) g)
  map_add' g₁ g₂ := by rw [Lp.prodMul_add_right, lpCastHaarEquiv.map_add]
  map_smul' c g := by rw [Lp.prodMul_smul_right, lpCastHaarEquiv.map_smul]; rfl
  norm_map' g := by
    let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
    change ‖lpCastHaarEquiv (Lp.prodMul (@AddCircle.fourierLp
        (2 * Real.pi) twoPiPosFact 2 _ k) g)‖ =
      ‖g‖
    rw [lpCastHaarEquiv.norm_map, Lp.norm_prodMul,
      (AddCircle.orthonormal_fourier (T := 2 * Real.pi)).1 k, one_mul]

/-- Almost-everywhere representative of `stripModeEmbed k g`. -/
theorem coeFn_stripModeEmbed (k : ℤ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(stripModeEmbed k g) : PeriodicStrip → ℂ) =ᵐ[stripHaar]
      fun p : PeriodicStrip ↦ AddCircle.fourier k p.1 * g p.2 := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  have hf_prod : (fun p : PeriodicStrip ↦
        (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) p.1) =ᵐ[stripHaar]
      fun p : PeriodicStrip ↦ AddCircle.fourier k p.1 := by
    rw [stripHaar_def]
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (AddCircle.coeFn_fourierLp (T := 2 * Real.pi) 2 k)
  have hmul : (⇑(Lp.prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) g) :
        PeriodicStrip → ℂ) =ᵐ[stripHaar]
      fun p : PeriodicStrip ↦
        (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) p.1 * g p.2 := by
    rw [← stripHaar_eq_prod]
    exact Lp.coeFn_prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) g
  have hcast : (⇑(stripModeEmbed k g) : PeriodicStrip → ℂ) =ᵐ[stripHaar]
      ⇑(Lp.prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) g) :=
    coeFn_lpCastMeasure stripHaar_eq_prod _
  filter_upwards [hcast, hmul, hf_prod] with p hp1 hp2 hp3
  rw [hp1, hp2, hp3]

/-- Distinct harmonic modes `stripModeEmbed j` and `stripModeEmbed k` (`j ≠ k`) are orthogonal in
`Lp ℂ 2 stripHaar`. -/
theorem inner_stripModeEmbed_of_ne {j k : ℤ} (hjk : j ≠ k)
    (g h : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪stripModeEmbed j g, stripModeEmbed k h⟫_ℂ = 0 := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  change ⟪lpCastHaarEquiv (Lp.prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ j) g),
    lpCastHaarEquiv (Lp.prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k) h)⟫_ℂ = 0
  rw [lpCastHaarEquiv.inner_map_map, Lp.inner_prodMul,
    (AddCircle.orthonormal_fourier (T := 2 * Real.pi)).2 hjk, zero_mul]

/-- The family `stripModeEmbed` is an `OrthogonalFamily` in `Lp ℂ 2 stripHaar`. -/
theorem orthogonalFamily_stripModeEmbed :
    OrthogonalFamily ℂ (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) stripModeEmbed :=
  fun _ _ hjk g h ↦ inner_stripModeEmbed_of_ne hjk g h

/-- The ranges of `stripModeEmbed k` have trivial orthogonal complement in `Lp ℂ 2 stripHaar`. -/
theorem orthogonal_iSup_range_stripModeEmbed_eq_bot :
    (⨆ k : ℤ, LinearMap.range (stripModeEmbed k).toLinearMap)ᗮ = ⊥ := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
  rw [Submodule.mem_orthogonal] at hu
  let b₁ : HilbertBasis ℤ ℂ
      (Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact)) :=
    AddCircle.fourierBasis
  obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))
  let S : Submodule ℂ (Lp ℂ 2 ((@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact).prod
      (volume : Measure ℝ))) :=
    Submodule.span ℂ (Set.range (fun ij : ℤ × ι₂ ↦ Lp.prodMul (b₁ ij.1) (b₂ ij.2)))
  have horth : lpCastHaarEquiv.symm u ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨ij, rfl⟩
      have hmem : stripModeEmbed ij.1 (b₂ ij.2) ∈
          ⨆ k : ℤ, LinearMap.range (stripModeEmbed k).toLinearMap :=
        Submodule.mem_iSup_of_mem ij.1 ⟨b₂ ij.2, rfl⟩
      have hzero : ⟪stripModeEmbed ij.1 (b₂ ij.2), u⟫_ℂ = 0 := hu _ hmem
      have hcast : stripModeEmbed ij.1 (b₂ ij.2) =
          lpCastHaarEquiv (Lp.prodMul (b₁ ij.1) (b₂ ij.2)) := by
        change lpCastHaarEquiv (Lp.prodMul (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _
            ij.1) (b₂ ij.2)) = _
        congr 2
        exact (AddCircle.coe_fourierBasis (T := 2 * Real.pi) ▸ rfl)
      rw [hcast, ← lpCastHaarEquiv.symm.inner_map_map, lpCastHaarEquiv.symm_apply_apply] at hzero
      exact hzero
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a _ _ h => rw [inner_smul_left, h, mul_zero]
  have hbot : Sᗮ = ⊥ := HilbertBasis.orthogonal_span_range_prodMul_eq_bot b₁ b₂
  rw [hbot, Submodule.mem_bot] at horth
  exact lpCastHaarEquiv.symm.injective (by simpa using horth)

/-- The closed linear span of the ranges of `stripModeEmbed k` is all of `Lp ℂ 2 stripHaar`. -/
theorem topologicalClosure_iSup_range_stripModeEmbed_eq_top :
    (⨆ k : ℤ, LinearMap.range (stripModeEmbed k).toLinearMap).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff,
    orthogonal_iSup_range_stripModeEmbed_eq_bot]

/-- `Lp ℂ 2 stripHaar` is a Hilbert sum of `Lp ℂ 2 (volume : Measure ℝ)` via `stripModeEmbed`. -/
theorem isHilbertSum_stripModeEmbed :
    IsHilbertSum ℂ (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) stripModeEmbed :=
  IsHilbertSum.mk orthogonalFamily_stripModeEmbed
    topologicalClosure_iSup_range_stripModeEmbed_eq_top.ge

private def stripHaarToLpEquiv :
    Lp ℂ 2 stripHaar ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) 2 :=
  isHilbertSum_stripModeEmbed.linearIsometryEquiv

private theorem norm_sq_lp_two_eq_integral {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x : α, ‖g x‖ ^ 2 ∂μ := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private def lpMapRight {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) :
    lp (fun _ : ℤ ↦ H₁) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H₂) 2 where
  toFun w := ⟨fun k ↦ e (w k), by
    change Memℓp (fun k ↦ e (w k)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [e.norm_map] using (memℓp_gen_iff (by norm_num : (0 : ℝ) <
        (2 : ℝ≥0∞).toReal)).mp w.memℓp⟩
  invFun w := ⟨fun k ↦ e.symm (w k), by
    change Memℓp (fun k ↦ e.symm (w k)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [e.symm.norm_map] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.memℓp⟩
  left_inv w := by ext k; exact e.symm_apply_apply (w k)
  right_inv w := by ext k; exact e.apply_symm_apply (w k)
  map_add' w₁ w₂ := by ext k; exact e.map_add (w₁ k) (w₂ k)
  map_smul' c w := by ext k; exact e.map_smul c (w k)
  norm_map' w := by
    change ‖(⟨fun k ↦ e (w k), _⟩ : lp (fun _ : ℤ ↦ H₂) 2)‖ = ‖w‖
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (⟨fun k ↦ e (w k), by
        change Memℓp (fun k ↦ e (w k)) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simpa [e.norm_map] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.memℓp⟩ :
        lp (fun _ : ℤ ↦ H₂) 2)
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coe_mk, e.norm_map] at h1 h2
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2]

private theorem memLp_lpToStripFreqLp (w : lp (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) 2) :
    MemLp (fun q : PeriodicStripFreq ↦ (w q.1) q.2) 2 stripFreqMeasure := by
  rw [memLp_stripFreqMeasure_two_iff]
  refine ⟨fun k ↦ Lp.memLp (w k), ?_⟩
  have hsum : Summable (fun k : ℤ ↦ ‖w k‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.memℓp
  exact hsum.congr fun k ↦ norm_sq_lp_two_eq_integral volume (w k)

private theorem memℓp_stripFreqLpToLp (u : Lp ℂ 2 stripFreqMeasure) :
    Memℓp (fun k : ℤ ↦ ((memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).1 k).toLp
      (fun ξ : ℝ ↦ u (k, ξ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).2.congr fun k ↦ ?_
  have hmem := (memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).1 k
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_lp_two_eq_integral volume (hmem.toLp _)]
  exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

private def lpToStripFreqLpEquiv :
    lp (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure where
  toFun w := (memLp_lpToStripFreqLp w).toLp (fun q : PeriodicStripFreq ↦ (w q.1) q.2)
  invFun u := ⟨fun k ↦ ((memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).1 k).toLp
    (fun ξ : ℝ ↦ u (k, ξ)), memℓp_stripFreqLpToLp u⟩
  left_inv w := by
    apply lp.ext
    funext k
    apply Lp.ext
    have h1 := ((memLp_stripFreqMeasure_two_iff.mp
      (Lp.memLp ((memLp_lpToStripFreqLp w).toLp _))).1 k).coeFn_toLp
    exact h1.trans (ae_stripFreqMeasure_iff.mp (memLp_lpToStripFreqLp w).coeFn_toLp k)
  right_inv u := by
    apply Lp.ext
    rw [ae_stripFreqMeasure_iff]
    intro k
    let w : lp (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) 2 :=
      ⟨fun j ↦ ((memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).1 j).toLp
        (fun ξ : ℝ ↦ u (j, ξ)), memℓp_stripFreqLpToLp u⟩
    exact (ae_stripFreqMeasure_iff.mp (memLp_lpToStripFreqLp w).coeFn_toLp k).trans
      ((memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).1 k).coeFn_toLp
  map_add' w₁ w₂ := by
    apply Lp.ext
    have hadd : (fun q : PeriodicStripFreq ↦ ((w₁ + w₂) q.1) q.2) =ᵐ[stripFreqMeasure]
        fun q ↦ (w₁ q.1) q.2 + (w₂ q.1) q.2 :=
      ae_stripFreqMeasure_iff.mpr fun k ↦ Lp.coeFn_add (w₁ k) (w₂ k)
    filter_upwards [(memLp_lpToStripFreqLp (w₁ + w₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_lpToStripFreqLp w₁).toLp _)
        ((memLp_lpToStripFreqLp w₂).toLp _),
      (memLp_lpToStripFreqLp w₁).coeFn_toLp,
      (memLp_lpToStripFreqLp w₂).coeFn_toLp, hadd] with q hq1 hq2 hq3 hq4 hqadd
    rw [hq1, hq2, Pi.add_apply, hq3, hq4, hqadd]
  map_smul' c w := by
    apply Lp.ext
    have hsmul : (fun q : PeriodicStripFreq ↦ ((c • w) q.1) q.2) =ᵐ[stripFreqMeasure]
        fun q ↦ c * (w q.1) q.2 :=
      ae_stripFreqMeasure_iff.mpr fun k ↦
        (Lp.coeFn_smul c (w k)).mono fun ξ hξ ↦ by simpa [smul_eq_mul] using hξ
    filter_upwards [(memLp_lpToStripFreqLp (c • w)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_lpToStripFreqLp w).toLp _),
      (memLp_lpToStripFreqLp w).coeFn_toLp, hsmul] with q hq1 hq2 hq3 hqs
    rw [RingHom.id_apply, hq1, hq2, Pi.smul_apply, smul_eq_mul, hq3, hqs]
  norm_map' w := by
    change ‖(memLp_lpToStripFreqLp w).toLp _‖ = ‖w‖
    have hsq_w := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsq_w
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_lp_two_eq_integral stripFreqMeasure ((memLp_lpToStripFreqLp w).toLp _), hsq_w]
    have hsq_int : Integrable (fun q : PeriodicStripFreq ↦
        ‖((memLp_lpToStripFreqLp w).toLp (fun r ↦ (w r.1) r.2)) q‖ ^ 2) stripFreqMeasure :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    rw [integral_stripFreqMeasure_eq_tsum hsq_int]
    refine tsum_congr fun k ↦ ?_
    rw [norm_sq_lp_two_eq_integral volume (w k)]
    refine integral_congr_ae ?_
    filter_upwards [ae_stripFreqMeasure_iff.mp (memLp_lpToStripFreqLp w).coeFn_toLp k] with ξ hξ
    rw [hξ]

private theorem coeFn_lpToStripFreqLpEquiv (w : lp (fun _ : ℤ ↦ Lp ℂ 2 (volume : Measure ℝ)) 2) :
    (⇑(lpToStripFreqLpEquiv w) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q ↦ (w q.1) q.2 :=
  (memLp_lpToStripFreqLp w).coeFn_toLp

private theorem coeFn_lpToStripFreqLpEquiv_symm (u : Lp ℂ 2 stripFreqMeasure) (k : ℤ) :
    (⇑(lpToStripFreqLpEquiv.symm u k) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ u (k, ξ) :=
  ((memLp_stripFreqMeasure_two_iff.mp (Lp.memLp u)).1 k).coeFn_toLp

/-- **Unitary Strip Plancherel Equivalence**: the unitary $L^2$ isomorphism
`Lp ℂ 2 stripVolume ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure` extending the pointwise strip Fourier
transform `stripFourier`. -/
def stripPlancherelEquiv : Lp ℂ 2 stripVolume ≃ₗᵢ[ℂ] Lp ℂ 2 stripFreqMeasure :=
  stripVolumeToHaarEquiv.trans
    (stripHaarToLpEquiv.trans
      ((lpMapRight (Lp.bochnerPlancherelEquiv ℝ ℂ)).trans lpToStripFreqLpEquiv))

/-- Plancherel $L^2$ norm preservation for `stripPlancherelEquiv`. -/
theorem norm_stripPlancherelEquiv (u : Lp ℂ 2 stripVolume) :
    ‖stripPlancherelEquiv u‖ = ‖u‖ :=
  stripPlancherelEquiv.norm_map u

/-- Parseval $L^2$ inner-product preservation for `stripPlancherelEquiv`. -/
theorem inner_stripPlancherelEquiv (u v : Lp ℂ 2 stripVolume) :
    ⟪stripPlancherelEquiv u, stripPlancherelEquiv v⟫_ℂ = ⟪u, v⟫_ℂ :=
  stripPlancherelEquiv.inner_map_map u v

private theorem memLp_sqrt_mul_stripCircleCoeff {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) (k : ℤ) :
    MemLp (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * stripCircleCoeff (fun x ↦ f (x, y)) k)
      2 volume := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  have hc_int : Integrable (fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi) : ℂ) * stripCircleCoeff (fun x ↦ f (x, y)) k) volume :=
    (hf.stripCircleCoeff k).const_mul _
  have hf₂_haar : MemLp f 2 stripHaar := memLp_stripVolume_iff_haar.mp hf₂
  have hsq_haar : Integrable (fun p : PeriodicStrip ↦ ‖f p‖ ^ 2) stripHaar :=
    (memLp_two_iff_integrable_sq_norm hf₂_haar.aestronglyMeasurable).mp hf₂_haar
  rw [stripHaar_def] at hsq_haar
  have hslice_int : Integrable (fun y : ℝ ↦
      (2 * Real.pi) * ∫ x : AddCircle (2 * Real.pi), ‖f (x, y)‖ ^ 2
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact)) volume :=
    hsq_haar.integral_prod_right.const_mul _
  have hslice_ae : ∀ᵐ y : ℝ ∂volume,
      MemLp (fun x : AddCircle (2 * Real.pi) ↦ f (x, y)) 2
        (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact) := by
    have hae_meas := hf₂_haar.aestronglyMeasurable
    rw [stripHaar_def] at hae_meas
    filter_upwards [hae_meas.prodMk_right, hsq_haar.prod_left_ae] with y hym hysq
    exact (memLp_two_iff_integrable_sq_norm hym).mpr hysq
  rw [memLp_two_iff_integrable_sq_norm hc_int.aestronglyMeasurable]
  refine hslice_int.mono' (hc_int.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [hslice_ae] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt Real.two_pi_pos.le]
  gcongr
  have hinner_eq : stripCircleCoeff (fun x ↦ f (x, y)) k =
      ⟪@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k,
        hy.toLp (fun x ↦ f (x, y))⟫_ℂ := by
    rw [stripCircleCoeff_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [AddCircle.coeFn_fourierLp (T := 2 * Real.pi) 2 k, hy.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply', ← AddCircle.fourier_neg, mul_comm]
  rw [hinner_eq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (@AddCircle.fourierLp (2 * Real.pi) twoPiPosFact 2 _ k)
    (hy.toLp (fun x ↦ f (x, y)))
  rw [(AddCircle.orthonormal_fourier (T := 2 * Real.pi)).1 k, one_mul] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq ?_
  rw [norm_sq_lp_two_eq_integral (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact)
    (hy.toLp (fun x ↦ f (x, y)))]
  exact integral_congr_ae (hy.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem coeFn_stripVolumeToHaarEquiv_toLp {f : PeriodicStrip → ℂ}
    (hf₂ : MemLp f 2 stripVolume) :
    (⇑(stripVolumeToHaarEquiv (hf₂.toLp f)) : PeriodicStrip → ℂ) =ᵐ[stripHaar]
      fun p ↦ (Real.sqrt (2 * Real.pi) : ℂ) * f p := by
  have hu_ae : (⇑(hf₂.toLp f) : PeriodicStrip → ℂ) =ᵐ[stripHaar] f := by
    rw [Filter.EventuallyEq, ← ae_stripVolume_eq_stripHaar]
    exact hf₂.coeFn_toLp
  filter_upwards [coeFn_stripVolumeToHaarEquiv (hf₂.toLp f), hu_ae] with p hp1 hp2
  rw [hp1, hp2]

private theorem stripHaarToLpEquiv_stripVolumeToHaarEquiv_toLp {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) (k : ℤ) :
    stripHaarToLpEquiv (stripVolumeToHaarEquiv (hf₂.toLp f)) k =
      (memLp_sqrt_mul_stripCircleCoeff hf hf₂ k).toLp
        (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
          stripCircleCoeff (fun x ↦ f (x, y)) k) := by
  let v := stripVolumeToHaarEquiv (hf₂.toLp f)
  let c : ℝ → ℂ := fun y ↦
    (Real.sqrt (2 * Real.pi) : ℂ) * stripCircleCoeff (fun x ↦ f (x, y)) k
  let hc := memLp_sqrt_mul_stripCircleCoeff hf hf₂ k
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [← lp.inner_single_left k φ (stripHaarToLpEquiv v),
    ← stripHaarToLpEquiv.symm.inner_map_map, stripHaarToLpEquiv.symm_apply_apply,
    show stripHaarToLpEquiv.symm (lp.single 2 k φ) = stripModeEmbed k φ from
      isHilbertSum_stripModeEmbed.linearIsometryEquiv_symm_apply_single φ,
    L2.inner_def]
  have hae_eq : (fun p : PeriodicStrip ↦ ⟪stripModeEmbed k φ p, v p⟫_ℂ) =ᵐ[stripHaar]
      fun p : PeriodicStrip ↦
        conj (AddCircle.fourier k p.1 * φ p.2) * ((Real.sqrt (2 * Real.pi) : ℂ) * f p) := by
    filter_upwards [coeFn_stripModeEmbed k φ, coeFn_stripVolumeToHaarEquiv_toLp hf₂] with
      p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply']
  have hintegrand_int : Integrable (fun p : PeriodicStrip ↦
      conj (AddCircle.fourier k p.1 * φ p.2) * ((Real.sqrt (2 * Real.pi) : ℂ) * f p)) stripHaar :=
    (L2.integrable_inner (stripModeEmbed k φ) v).congr hae_eq
  rw [integral_congr_ae hae_eq, integral_stripHaar_prod_symm hintegrand_int]
  have hinner : ∀ y : ℝ,
      (∫ x : AddCircle (2 * Real.pi),
          conj (AddCircle.fourier k x * φ y) * ((Real.sqrt (2 * Real.pi) : ℂ) * f (x, y))
          ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) =
        ⟪φ y, c y⟫_ℂ := by
    intro y
    have hrew : (fun x : AddCircle (2 * Real.pi) ↦
          conj (AddCircle.fourier k x * φ y) * ((Real.sqrt (2 * Real.pi) : ℂ) * f (x, y))) =
        fun x ↦ (conj (φ y) * (Real.sqrt (2 * Real.pi) : ℂ)) *
          (AddCircle.fourier (-k) x * f (x, y)) := by
      ext x
      rw [map_mul, ← AddCircle.fourier_neg]
      ring
    rw [hrew, integral_const_mul, ← stripCircleCoeff_def, RCLike.inner_apply']
    dsimp only [c]
    ring
  simp_rw [hinner]
  rw [L2.inner_def]
  exact integral_congr_ae (hc.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])

/-- On `L¹(stripVolume) ∩ L²(stripVolume)`, the unitary strip Plancherel operator
`stripPlancherelEquiv` agrees almost everywhere with the pointwise strip Fourier transform
`stripFourier`. -/
theorem Integrable.coeFn_stripPlancherelEquiv_toLp {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    (⇑(stripPlancherelEquiv (hf₂.toLp f)) : PeriodicStripFreq → ℂ) =ᵐ[stripFreqMeasure]
      fun q : PeriodicStripFreq ↦ stripFourier f q.1 q.2 := by
  change (⇑(lpToStripFreqLpEquiv (lpMapRight (Lp.bochnerPlancherelEquiv ℝ ℂ)
    (stripHaarToLpEquiv (stripVolumeToHaarEquiv (hf₂.toLp f))))) : PeriodicStripFreq → ℂ)
      =ᵐ[stripFreqMeasure] _
  refine (coeFn_lpToStripFreqLpEquiv _).trans ?_
  rw [ae_stripFreqMeasure_iff]
  intro k
  change (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ
    (stripHaarToLpEquiv (stripVolumeToHaarEquiv (hf₂.toLp f)) k)) : ℝ → ℂ) =ᵐ[volume]
    fun ξ : ℝ ↦ stripFourier f k ξ
  rw [stripHaarToLpEquiv_stripVolumeToHaarEquiv_toLp hf hf₂ k]
  have hc_int : Integrable (fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi) : ℂ) *
        MeasureTheory.stripCircleCoeff (fun x ↦ f (x, y)) k) volume :=
    (MeasureTheory.Integrable.stripCircleCoeff hf k).const_mul _
  have hc_mem := memLp_sqrt_mul_stripCircleCoeff hf hf₂ k
  filter_upwards [hc_int.coeFn_bochnerPlancherelEquiv_toLp hc_mem] with ξ hξ
  rw [hξ, stripFourier_eq_bochnerFourier_stripCircleCoeff hf k ξ, bochnerFourier_def,
    bochnerFourier_def]
  have hpull : (∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
      ((Real.sqrt (2 * Real.pi) : ℂ) *
        MeasureTheory.stripCircleCoeff (fun x ↦ f (x, y)) k)) =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
          MeasureTheory.stripCircleCoeff (fun x ↦ f (x, y)) k := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp only [smul_eq_mul]; ring)
  rw [hpull]
  simp_rw [Algebra.smul_def, Complex.coe_algebraMap]
  ring

private theorem summable_bochnerFourierInv_term {g : PeriodicStripFreq → ℂ}
    (hg_sum : Summable (fun k : ℤ ↦ ∫ ξ : ℝ, ‖g (k, ξ)‖)) (p : PeriodicStrip) :
    Summable (fun k : ℤ ↦
      AddCircle.fourier k p.1 * bochnerFourierInv (fun ξ ↦ g (k, ξ)) p.2) := by
  refine Summable.of_norm_bounded (hg_sum.mul_left ((2 * Real.pi) ^ (-(1 : ℝ) / 2))) fun k ↦ ?_
  rw [norm_mul, norm_addCircle_fourier, one_mul, bochnerFourierInv_def, Module.finrank_self ℝ,
    Nat.cast_one, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, norm_mul, show (⟪ξ, p.2⟫_ℝ : ℂ) * Complex.I =
    ((⟪ξ, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I by rfl, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- On `L¹(stripFreqMeasure) ∩ L²(stripFreqMeasure)`, the inverse strip Plancherel operator
`stripPlancherelEquiv.symm` agrees almost everywhere with `stripFourierInv`. -/
theorem Integrable.coeFn_stripPlancherelEquiv_symm_toLp {g : PeriodicStripFreq → ℂ}
    (hg : Integrable g stripFreqMeasure) (hg₂ : MemLp g 2 stripFreqMeasure) :
    (⇑(stripPlancherelEquiv.symm (hg₂.toLp g)) : PeriodicStrip → ℂ) =ᵐ[stripVolume]
      stripFourierInv g := by
  have hg_slice := integrable_stripFreqMeasure_iff.mp hg
  have hg₂_slice := memLp_stripFreqMeasure_two_iff.mp hg₂
  let w₀ := lpToStripFreqLpEquiv.symm (hg₂.toLp g)
  let w₁ := (lpMapRight (Lp.bochnerPlancherelEquiv ℝ ℂ)).symm w₀
  let z := stripHaarToLpEquiv.symm w₁
  have hsymm_eq : stripPlancherelEquiv.symm (hg₂.toLp g) = stripVolumeToHaarEquiv.symm z := rfl
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  have hz_nat : HasSum (fun n : ℕ ↦ stripModeEmbed (e n) (w₁ (e n))) z :=
    e.hasSum_iff.mpr (isHilbertSum_stripModeEmbed.hasSum_linearIsometryEquiv_symm w₁)
  obtain ⟨ns, hns, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hz_nat.tendsto_sum_nat).exists_seq_tendsto_ae
  have hpart_ae : ∀ᵐ p : PeriodicStrip ∂stripHaar, ∀ N : ℕ,
      (⇑(∑ n ∈ Finset.range N, stripModeEmbed (e n) (w₁ (e n))) : PeriodicStrip → ℂ) p =
        ∑ n ∈ Finset.range N, (stripModeEmbed (e n) (w₁ (e n))) p :=
    ae_all_iff.mpr fun N ↦ Lp.coeFn_fun_finsetSum (Finset.range N) _
  have hmode_ae : ∀ᵐ p : PeriodicStrip ∂stripHaar, ∀ k : ℤ,
      (stripModeEmbed k (w₁ k)) p = AddCircle.fourier k p.1 * (w₁ k) p.2 :=
    ae_all_iff.mpr fun k ↦ coeFn_stripModeEmbed k (w₁ k)
  have hboch_ae : ∀ᵐ p : PeriodicStrip ∂stripHaar, ∀ k : ℤ,
      (w₁ k) p.2 = bochnerFourierInv (fun ξ ↦ g (k, ξ)) p.2 := by
    rw [ae_all_iff]
    intro k
    have hw0_k : w₀ k = (hg₂_slice.1 k).toLp (fun ξ ↦ g (k, ξ)) := by
      apply Lp.ext
      exact ((coeFn_lpToStripFreqLpEquiv_symm (hg₂.toLp g) k).trans
        (ae_stripFreqMeasure_iff.mp hg₂.coeFn_toLp k)).trans (hg₂_slice.1 k).coeFn_toLp.symm
    have hw1_k : (⇑(w₁ k) : ℝ → ℂ) =ᵐ[volume] bochnerFourierInv (fun ξ ↦ g (k, ξ)) := by
      change (⇑((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (w₀ k)) : ℝ → ℂ) =ᵐ[volume] _
      rw [hw0_k]
      exact (hg_slice.1 k).coeFn_bochnerPlancherelEquiv_symm_toLp (hg₂_slice.1 k)
    rw [stripHaar_def]
    exact Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hw1_k
  have hz_ae : (⇑z : PeriodicStrip → ℂ) =ᵐ[stripHaar]
      fun p : PeriodicStrip ↦
        ∑' k : ℤ, AddCircle.fourier k p.1 * bochnerFourierInv (fun ξ ↦ g (k, ξ)) p.2 := by
    filter_upwards [hns_ae, hpart_ae, hmode_ae, hboch_ae] with p hp_lim hp_sum hp_mode hp_boch
    have hpt_tend : Tendsto (fun i : ℕ ↦ ∑ n ∈ Finset.range (ns i),
          AddCircle.fourier (e n) p.1 * bochnerFourierInv (fun ξ ↦ g (e n, ξ)) p.2)
        atTop (𝓝 (∑' k : ℤ, AddCircle.fourier k p.1 * bochnerFourierInv (fun ξ ↦ g (k, ξ)) p.2)) :=
      (e.hasSum_iff.mpr (summable_bochnerFourierInv_term hg_slice.2 p).hasSum).tendsto_sum_nat.comp
        hns.tendsto_atTop
    have hlim_eq : (fun i : ℕ ↦
        (⇑(∑ n ∈ Finset.range (ns i), stripModeEmbed (e n) (w₁ (e n))) : PeriodicStrip → ℂ) p) =
        fun i : ℕ ↦ ∑ n ∈ Finset.range (ns i),
          AddCircle.fourier (e n) p.1 * bochnerFourierInv (fun ξ ↦ g (e n, ξ)) p.2 := by
      ext i
      rw [hp_sum (ns i)]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hp_mode (e n), hp_boch (e n)]
    rw [hlim_eq] at hp_lim
    exact tendsto_nhds_unique hp_lim hpt_tend
  rw [hsymm_eq]
  have hz_vol : (⇑z : PeriodicStrip → ℂ) =ᵐ[stripVolume]
      fun p : PeriodicStrip ↦
        ∑' k : ℤ, AddCircle.fourier k p.1 * bochnerFourierInv (fun ξ ↦ g (k, ξ)) p.2 := by
    rw [Filter.EventuallyEq, ae_stripVolume_eq_stripHaar]
    exact hz_ae
  filter_upwards [coeFn_stripVolumeToHaarEquiv_symm z, hz_vol] with p hp1 hp2
  rw [hp1, hp2, stripFourierInv_def]
  have hker_int : Integrable (fun q : PeriodicStripFreq ↦
      AddCircle.fourier q.1 p.1 * Complex.exp ((p.2 * q.2 : ℂ) * Complex.I) • g q)
      stripFreqMeasure := by
    have hmeas : AEStronglyMeasurable (fun q : PeriodicStripFreq ↦
        AddCircle.fourier q.1 p.1 * Complex.exp
            ((p.2 * q.2 : ℂ) * Complex.I)) stripFreqMeasure := by
      rw [stripFreqMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff]
      intro k
      rw [(measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff]
      exact (by fun_prop : Continuous fun ξ : ℝ ↦
        AddCircle.fourier k p.1 * Complex.exp ((p.2 * ξ : ℂ) * Complex.I)).aestronglyMeasurable
    have hbdd := hg.bdd_mul (c := 1) hmeas (.of_forall fun q ↦ by
      rw [norm_mul, norm_addCircle_fourier, norm_cexp_mul_I, one_mul])
    refine hbdd.congr (.of_forall fun q ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_assoc]
  rw [integral_stripFreqMeasure_eq_tsum hker_int, ← tsum_mul_left, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [bochnerFourierInv_def, Module.finrank_self ℝ, Nat.cast_one]
  have hcoeff : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Real.sqrt_eq_rpow,
      ← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos,
      show -(1 / 2 : ℝ) + -(1 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]
  have hint_k : (∫ ξ : ℝ, AddCircle.fourier k p.1 * Complex.exp ((p.2 * ξ : ℂ) * Complex.I) •
        g (k, ξ)) =
      AddCircle.fourier k p.1 *
        ∫ ξ : ℝ, Complex.exp ((⟪ξ, p.2⟫_ℝ : ℂ) * Complex.I) • g (k, ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  dsimp only
  rw [hint_k, Algebra.smul_def, Complex.coe_algebraMap]
  calc
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (AddCircle.fourier k p.1 *
        ((((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) : ℂ) *
          ∫ ξ : ℝ, Complex.exp ((⟪ξ, p.2⟫_ℝ : ℂ) * Complex.I) • g (k, ξ))) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) : ℂ)) *
        (AddCircle.fourier k p.1 *
          ∫ ξ : ℝ, Complex.exp ((⟪ξ, p.2⟫_ℝ : ℂ) * Complex.I) • g (k, ξ)) := by ring
    _ = _ := by rw [hcoeff]

/-- For `f ∈ L¹(stripVolume) ∩ L²(stripVolume)`, the `L²(stripFreqMeasure)` seminorm of
`stripFourier f` equals the `L²(stripVolume)` seminorm of `f`. -/
theorem Integrable.eLpNorm_stripFourier_two_eq {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    eLpNorm (fun q : PeriodicStripFreq ↦ stripFourier f q.1 q.2) 2 stripFreqMeasure =
      eLpNorm f 2 stripVolume := by
  rw [← eLpNorm_congr_ae (hf.coeFn_stripPlancherelEquiv_toLp hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_stripPlancherelEquiv]

/-- The pointwise strip Fourier transform of an `L¹(stripVolume) ∩ L²(stripVolume)` function
belongs to `L²(stripFreqMeasure)`. -/
theorem Integrable.memLp_stripFourier_two {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    MemLp (fun q : PeriodicStripFreq ↦ stripFourier f q.1 q.2) 2 stripFreqMeasure :=
  (Lp.memLp (stripPlancherelEquiv (hf₂.toLp f))).ae_eq
    (hf.coeFn_stripPlancherelEquiv_toLp hf₂)

/-- **Strip Plancherel Integral Identity** on `L¹(stripVolume) ∩ L²(stripVolume)`:
`∫ q, ‖stripFourier f q.1 q.2‖ ^ 2 ∂stripFreqMeasure = ∫ p, ‖f p‖ ^ 2 ∂stripVolume`. -/
theorem Integrable.integral_norm_sq_stripFourier_eq {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    ∫ q : PeriodicStripFreq, ‖stripFourier f q.1 q.2‖ ^ 2 ∂stripFreqMeasure =
      ∫ p : PeriodicStrip, ‖f p‖ ^ 2 ∂stripVolume := by
  have h1 : (∫ q : PeriodicStripFreq, ‖stripFourier f q.1 q.2‖ ^ 2 ∂stripFreqMeasure) =
      ∫ q : PeriodicStripFreq, ‖stripPlancherelEquiv (hf₂.toLp f) q‖ ^ 2 ∂stripFreqMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_stripPlancherelEquiv_toLp hf₂] with q hq
    rw [hq]
  have h2 : (∫ p : PeriodicStrip, ‖hf₂.toLp f p‖ ^ 2 ∂stripVolume) =
      ∫ p : PeriodicStrip, ‖f p‖ ^ 2 ∂stripVolume := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with p hp
    rw [hp]
  rw [h1, ← norm_sq_lp_two_eq_integral stripFreqMeasure, norm_stripPlancherelEquiv,
    norm_sq_lp_two_eq_integral stripVolume, h2]

/-- For `f ∈ L¹(stripVolume) ∩ L²(stripVolume)`, the frequency-mode squared $L^2$ norms
`k ↦ ∫ ξ, ‖stripFourier f k ξ‖ ^ 2` are summable over `ℤ`. -/
theorem Integrable.summable_integral_norm_sq_stripFourier {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    Summable (fun k : ℤ ↦ ∫ ξ : ℝ, ‖stripFourier f k ξ‖ ^ 2) :=
  (memLp_stripFreqMeasure_two_iff.mp (hf.memLp_stripFourier_two hf₂)).2

/-- **Series-Integral Strip Plancherel Identity**:
`∑' k : ℤ, ∫ ξ : ℝ, ‖stripFourier f k ξ‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂stripVolume` for
`f ∈ L¹(stripVolume) ∩ L²(stripVolume)`. -/
theorem Integrable.tsum_integral_norm_sq_stripFourier_eq {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume) :
    ∑' k : ℤ, ∫ ξ : ℝ, ‖stripFourier f k ξ‖ ^ 2 =
      ∫ p : PeriodicStrip, ‖f p‖ ^ 2 ∂stripVolume := by
  have hmem := hf.memLp_stripFourier_two hf₂
  have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [← integral_stripFreqMeasure_eq_tsum hsq]
  exact hf.integral_norm_sq_stripFourier_eq hf₂

/-- **Strip Parseval Inner-Product Identity** on `L¹(stripVolume) ∩ L²(stripVolume)`:
`∫ q, ⟪stripFourier f q.1 q.2, stripFourier g q.1 q.2⟫_ℂ ∂stripFreqMeasure =`
`∫ p, ⟪f p, g p⟫_ℂ ∂stripVolume`. -/
theorem Integrable.integral_inner_stripFourier_eq {f g : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume)
    (hg : Integrable g stripVolume) (hg₂ : MemLp g 2 stripVolume) :
    ∫ q : PeriodicStripFreq, ⟪stripFourier f q.1 q.2, stripFourier g q.1 q.2⟫_ℂ
        ∂stripFreqMeasure =
      ∫ p : PeriodicStrip, ⟪f p, g p⟫_ℂ ∂stripVolume := by
  have h1 : (∫ q : PeriodicStripFreq,
        ⟪stripFourier f q.1 q.2, stripFourier g q.1 q.2⟫_ℂ ∂stripFreqMeasure) =
      ∫ q : PeriodicStripFreq,
        ⟪stripPlancherelEquiv (hf₂.toLp f) q, stripPlancherelEquiv (hg₂.toLp g) q⟫_ℂ
          ∂stripFreqMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_stripPlancherelEquiv_toLp hf₂,
      hg.coeFn_stripPlancherelEquiv_toLp hg₂] with q hq1 hq2
    rw [hq1, hq2]
  have h2 : (∫ p : PeriodicStrip, ⟪hf₂.toLp f p, hg₂.toLp g p⟫_ℂ ∂stripVolume) =
      ∫ p : PeriodicStrip, ⟪f p, g p⟫_ℂ ∂stripVolume := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2]
  rw [h1, ← L2.inner_def, inner_stripPlancherelEquiv, L2.inner_def, h2]

/-- The inverse strip Fourier transform of an `L¹(stripFreqMeasure) ∩ L²(stripFreqMeasure)`
function belongs to `L²(stripVolume)`. -/
theorem Integrable.memLp_stripFourierInv_two {g : PeriodicStripFreq → ℂ}
    (hg : Integrable g stripFreqMeasure) (hg₂ : MemLp g 2 stripFreqMeasure) :
    MemLp (stripFourierInv g) 2 stripVolume :=
  (Lp.memLp (stripPlancherelEquiv.symm (hg₂.toLp g))).ae_eq
    (hg.coeFn_stripPlancherelEquiv_symm_toLp hg₂)

/-- **Inverse Strip Plancherel Identity** on `L¹(stripFreqMeasure) ∩ L²(stripFreqMeasure)`:
`∫ p, ‖stripFourierInv g p‖ ^ 2 ∂stripVolume = ∫ q, ‖g q‖ ^ 2 ∂stripFreqMeasure`. -/
theorem Integrable.integral_norm_sq_stripFourierInv_eq {g : PeriodicStripFreq → ℂ}
    (hg : Integrable g stripFreqMeasure) (hg₂ : MemLp g 2 stripFreqMeasure) :
    ∫ p : PeriodicStrip, ‖stripFourierInv g p‖ ^ 2 ∂stripVolume =
      ∫ q : PeriodicStripFreq, ‖g q‖ ^ 2 ∂stripFreqMeasure := by
  have h1 : (∫ p : PeriodicStrip, ‖stripFourierInv g p‖ ^ 2 ∂stripVolume) =
      ∫ p : PeriodicStrip, ‖stripPlancherelEquiv.symm (hg₂.toLp g) p‖ ^ 2 ∂stripVolume := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_stripPlancherelEquiv_symm_toLp hg₂] with p hp
    rw [hp]
  have h2 : (∫ q : PeriodicStripFreq, ‖hg₂.toLp g q‖ ^ 2 ∂stripFreqMeasure) =
      ∫ q : PeriodicStripFreq, ‖g q‖ ^ 2 ∂stripFreqMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hg₂.coeFn_toLp] with q hq
    rw [hq]
  rw [h1, ← norm_sq_lp_two_eq_integral stripVolume, stripPlancherelEquiv.symm.norm_map,
    norm_sq_lp_two_eq_integral stripFreqMeasure, h2]

/-- **$L^1 \cap L^2$ vanishing rigidity**: if `f ∈ L¹(stripVolume) ∩ L²(stripVolume)` has
`stripFourier f k ξ = 0` for all `k : ℤ` and `ξ : ℝ`, then `f =ᵐ[stripVolume] 0`. -/
theorem ae_eq_zero_of_stripFourier_eq_zero {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume)
    (hzero : ∀ (k : ℤ) (ξ : ℝ), stripFourier f k ξ = 0) :
    f =ᵐ[stripVolume] 0 := by
  have hLp0 : stripPlancherelEquiv (hf₂.toLp f) = 0 := by
    apply Lp.ext
    filter_upwards [hf.coeFn_stripPlancherelEquiv_toLp hf₂,
      Lp.coeFn_zero ℂ 2 stripFreqMeasure] with q hq hq0
    rw [hq, hq0, Pi.zero_apply, hzero q.1 q.2]
  have hu0 : hf₂.toLp f = 0 := stripPlancherelEquiv.injective (by simpa using hLp0)
  exact hf₂.coeFn_toLp.symm.trans (hu0 ▸ Lp.coeFn_zero ℂ 2 stripVolume)

/-- **Continuous vanishing rigidity**: if `f : PeriodicStrip → ℂ` is continuous, lies in
`L¹(stripVolume) ∩ L²(stripVolume)`, and satisfies `stripFourier f k ξ = 0` for all `k, ξ`,
then `f = 0` everywhere. -/
theorem eq_zero_of_continuous_stripFourier_eq_zero {f : PeriodicStrip → ℂ}
    (hcont : Continuous f) (hf : Integrable f stripVolume) (hf₂ : MemLp f 2 stripVolume)
    (hzero : ∀ (k : ℤ) (ξ : ℝ), stripFourier f k ξ = 0) :
    f = 0 :=
  Measure.eq_of_ae_eq (μ := stripVolume)
    (ae_eq_zero_of_stripFourier_eq_zero hf hf₂ hzero) hcont continuous_const

end StripPlancherel

section Witness

/-- Concrete first-harmonic Gaussian witness on `PeriodicStrip`:
`stripGaussianFirstHarmonic (x, y) = fourier 1 x * exp (-y^2 / 2)`. -/
@[expose]
def stripGaussianFirstHarmonic (p : PeriodicStrip) : ℂ :=
  AddCircle.fourier 1 p.1 * Complex.exp (-(p.2 ^ 2) / 2)

/-- Definitional unfolding of `stripGaussianFirstHarmonic`. -/
theorem stripGaussianFirstHarmonic_def (p : PeriodicStrip) :
    stripGaussianFirstHarmonic p = AddCircle.fourier 1 p.1 * Complex.exp (-(p.2 ^ 2) / 2) :=
  rfl

/-- Evaluation formula for `stripGaussianFirstHarmonic`. -/
@[simp, grind =]
theorem stripGaussianFirstHarmonic_apply (p : PeriodicStrip) :
    stripGaussianFirstHarmonic p = AddCircle.fourier 1 p.1 * Complex.exp (-(p.2 ^ 2) / 2) :=
  rfl

/-- `stripGaussianFirstHarmonic` is continuous on `PeriodicStrip`. -/
theorem continuous_stripGaussianFirstHarmonic : Continuous stripGaussianFirstHarmonic :=
  ((AddCircle.fourier 1).continuous.comp continuous_fst).mul (by fun_prop)

private theorem cexp_neg_sq_div_two (y : ℝ) :
    Complex.exp (-((y : ℂ) ^ 2) / 2) = (Real.exp (-(y ^ 2) / 2) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- `stripGaussianFirstHarmonic` is integrable with respect to `stripVolume`. -/
theorem integrable_stripGaussianFirstHarmonic :
    Integrable stripGaussianFirstHarmonic stripVolume := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  rw [integrable_stripVolume_iff_haar, stripHaar_def]
  have h1 : Integrable (AddCircle.fourier (T := 2 * Real.pi) 1)
      (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact) :=
    (AddCircle.fourier 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun y : ℝ ↦ Complex.exp (-(y ^ 2) / 2)) volume := by
    refine (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).ofReal.congr
      (.of_forall fun y ↦ ?_)
    dsimp only
    rw [cexp_neg_sq_div_two]
    congr 2
    ring
  exact h1.mul_prod h2

/-- `stripGaussianFirstHarmonic` belongs to `L²(stripVolume)`. -/
theorem memLp_stripGaussianFirstHarmonic :
    MemLp stripGaussianFirstHarmonic 2 stripVolume := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  rw [memLp_stripVolume_iff_haar, stripHaar_def]
  have h1 : MemLp (AddCircle.fourier (T := 2 * Real.pi) 1) 2
      (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact) :=
    ContinuousMap.memLp (@AddCircle.haarAddCircle (2 * Real.pi) twoPiPosFact) ℂ
        (AddCircle.fourier 1)
  have h2 : MemLp (fun y : ℝ ↦ Complex.exp (-(y ^ 2) / 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-(y ^ 2) / 2)).aestronglyMeasurable]
    refine (integrable_exp_neg_mul_sq zero_lt_one).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [cexp_neg_sq_div_two, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← exp_natCast_mul]
    congr 1
    ring
  exact h1.mul_prod h2

/-- Exact closed-form evaluation of `stripFourier stripGaussianFirstHarmonic k ξ`:
`if k = 1 then √(2π) * exp (-ξ^2 / 2) else 0`. -/
theorem stripFourier_stripGaussianFirstHarmonic (k : ℤ) (ξ : ℝ) :
    stripFourier stripGaussianFirstHarmonic k ξ =
      if k = 1 then (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(ξ ^ 2) / 2) else 0 := by
  rw [stripFourier_eq_bochnerFourier_stripCircleCoeff integrable_stripGaussianFirstHarmonic k ξ]
  have hslice : (fun y : ℝ ↦
        stripCircleCoeff (fun x ↦ stripGaussianFirstHarmonic (x, y)) k) =
      fun y : ℝ ↦ (if k = 1 then (1 : ℂ) else 0) * Complex.exp (-(y ^ 2) / 2) := by
    ext y
    have hmul : (fun x : AddCircle (2 * Real.pi) ↦ stripGaussianFirstHarmonic (x, y)) =
        fun x ↦ Complex.exp (-(y ^ 2) / 2) * AddCircle.fourier 1 x := by
      ext x
      dsimp only [stripGaussianFirstHarmonic]
      ring
    rw [hmul, stripCircleCoeff_const_mul, stripCircleCoeff_fourier]
    ring
  rw [hslice]
  split_ifs with hk
  · subst hk
    simp only [one_mul]
    congr 1
    have hboch := bochnerFourier_gaussian_real (1 : ℂ) ξ
    have hrew : (fun y : ℝ ↦ Real.exp (-(y ^ 2) / 2) • (1 : ℂ)) =
        fun y : ℝ ↦ Complex.exp (-(y ^ 2) / 2) := by
      ext y
      rw [Algebra.smul_def, Complex.coe_algebraMap, mul_one, cexp_neg_sq_div_two]
    rw [hrew] at hboch
    rw [hboch, Algebra.smul_def, Complex.coe_algebraMap, mul_one, cexp_neg_sq_div_two]
  · simp

/-- Exact $L^2(\mathrm{stripVolume})$ norm squared of `stripGaussianFirstHarmonic`:
`∫ p, ‖stripGaussianFirstHarmonic p‖ ^ 2 ∂stripVolume = 2π * √π`. -/
theorem integral_norm_sq_stripGaussianFirstHarmonic :
    ∫ p : PeriodicStrip, ‖stripGaussianFirstHarmonic p‖ ^ 2 ∂stripVolume =
      2 * Real.pi * Real.sqrt Real.pi := by
  have hsq_int : Integrable (fun p : PeriodicStrip ↦
      ‖stripGaussianFirstHarmonic p‖ ^ 2) stripVolume :=
    (memLp_two_iff_integrable_sq_norm
      continuous_stripGaussianFirstHarmonic.aestronglyMeasurable).mp
      memLp_stripGaussianFirstHarmonic
  rw [integral_stripVolume_prod hsq_int]
  have hgauss : ∫ y : ℝ, Real.exp (-(1 : ℝ) * y ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hinner : ∀ x : AddCircle (2 * Real.pi),
      (∫ y : ℝ, ‖stripGaussianFirstHarmonic (x, y)‖ ^ 2) = Real.sqrt Real.pi := by
    intro x
    rw [← hgauss]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [stripGaussianFirstHarmonic]
    rw [norm_mul, norm_addCircle_fourier, one_mul, cexp_neg_sq_div_two, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← exp_natCast_mul]
    congr 1
    ring
  simp_rw [hinner]
  have hprob : (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩).real univ = 1 := by
    let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
    simp [Measure.real, measure_univ]
  rw [integral_const, hprob, one_smul, smul_eq_mul]

/-- Exact norm squared in `Lp ℂ 2 stripVolume` of `stripGaussianFirstHarmonic`:
`‖memLp_stripGaussianFirstHarmonic.toLp stripGaussianFirstHarmonic‖ ^ 2 = 2π * √π`. -/
theorem norm_sq_toLp_stripGaussianFirstHarmonic :
    ‖memLp_stripGaussianFirstHarmonic.toLp stripGaussianFirstHarmonic‖ ^ 2 =
      2 * Real.pi * Real.sqrt Real.pi := by
  rw [norm_sq_lp_two_eq_integral stripVolume]
  have h1 : (∫ p : PeriodicStrip,
        ‖memLp_stripGaussianFirstHarmonic.toLp stripGaussianFirstHarmonic p‖ ^ 2 ∂stripVolume) =
      ∫ p : PeriodicStrip, ‖stripGaussianFirstHarmonic p‖ ^ 2 ∂stripVolume :=
    integral_congr_ae (memLp_stripGaussianFirstHarmonic.coeFn_toLp.mono
      fun p hp ↦ by dsimp only; rw [hp])
  rw [h1, integral_norm_sq_stripGaussianFirstHarmonic]

end Witness

end MeasureTheory
