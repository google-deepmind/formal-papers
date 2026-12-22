module

public import PaperLib.Analysis.Fourier.BernsteinSpace

import PaperLib.Analysis.Fourier.PaleyWienerSampling
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oversampled Uniqueness and Schwartz Interpolation on Bernstein Spaces

A bounded continuous function $f \in C_b(\mathbb{R}, \mathbb{C})$ distributionally band-limited to
$[-a, a]$ need not belong to $L^2(\mathbb{R}, \mathbb{C})$, so classical Paley–Wiener $L^2$
sampling theory does not apply directly at or below the critical Nyquist step $d = (2a)^{-1}$.
Under strict oversampling $2 a d < 1$ ($d > 0$, $a \ge 0$), however, multiplying $f$ by a
spatial translate of the inverse Fourier transform of a narrow spectral bump localizes $f$ into
the Paley–Wiener space $\mathrm{PW}^2_{1/(2d)}$ while preserving vanishing on $d\mathbb{Z}$,
yielding Beurling's oversampled uniqueness theorem on $C_b(\mathbb{R}, \mathbb{C})$ and
$C_b(\mathbb{R}, \mathbb{R})$. At the critical Nyquist threshold $2 a d = 1$, uniqueness fails on
$C_b(\mathbb{R}, \mathbb{R})$ as witnessed by $x \mapsto \sin(\pi x / d)$. Dual to oversampled
uniqueness, when the spectral bandwidth strictly exceeds the Nyquist rate
($1 / \delta < t_2 - t_1$), smooth frequency-domain regularization of a boxcar cutoff produces
rapidly decaying Schwartz cardinal interpolants vanishing on $\delta(\mathbb{Z} \setminus \{0\})$
with value $1$ at $0$.

Under standard Lean axioms, this module develops:
1. Frequency modulation `BoundedContinuousFunction.modulate` and spatial scaling
   `BoundedContinuousFunction.spatialScale` / `BoundedContinuousFunction.realSpatialScale` with
   their spectral support shift and dilation laws on compact intervals.
2. Oversampled lattice uniqueness (`IsBandLimitedOn.eq_zero_of_samples_eq_zero`,
   `IsBandLimitedOn.eq_of_samples_eq`, `IsBandLimitedOn.eq_zero_of_Icc_samples_eq_zero`,
   `IsBandLimitedOn.eq_of_Icc_samples_eq`, real counterparts, and Bernstein-space corollaries),
   together with critical Nyquist sharpness (`nyquistSine`).
3. Band-limited Schwartz cardinal and lattice interpolants
   (`SchwartzMap.exists_real_bandLimited_cardinal_interpolation`,
   `SchwartzMap.exists_real_bandLimited_lattice_interpolation`, and
   `SchwartzMap.exists_complex_bandLimited_lattice_interpolation`).

## Main declarations

* `BoundedContinuousFunction.modulate`, `BoundedContinuousFunction.spatialScale`,
  `BoundedContinuousFunction.realSpatialScale`,
  `BoundedContinuousFunction.IsBandLimitedOn.modulate_Icc`,
  `BoundedContinuousFunction.IsBandLimitedOn.spatialScale_Icc`,
  `BoundedContinuousFunction.IsRealBandLimitedOn.realSpatialScale_Icc`
* `BoundedContinuousFunction.IsBandLimitedOn.eq_zero_of_samples_eq_zero`,
  `BoundedContinuousFunction.IsBandLimitedOn.eq_of_samples_eq`,
  `BoundedContinuousFunction.IsBandLimitedOn.eq_zero_of_Icc_samples_eq_zero`,
  `BoundedContinuousFunction.IsBandLimitedOn.eq_of_Icc_samples_eq`,
  `BoundedContinuousFunction.IsRealBandLimitedOn.eq_zero_of_samples_eq_zero`,
  `BoundedContinuousFunction.IsRealBandLimitedOn.eq_of_samples_eq`,
  `BoundedContinuousFunction.BernsteinSpace.eq_of_samples_eq`,
  `BoundedContinuousFunction.RealBernsteinSpace.eq_of_samples_eq`
* `BoundedContinuousFunction.nyquistSine`,
  `BoundedContinuousFunction.isRealBandLimitedOn_nyquistSine`,
  `BoundedContinuousFunction.nyquistSine_samples_eq_zero`,
  `BoundedContinuousFunction.exists_nonzero_realBernsteinSpace_samples_eq_zero`
* `SchwartzMap.exists_real_bandLimited_cardinal_interpolation`,
  `SchwartzMap.exists_real_bandLimited_lattice_interpolation`,
  `SchwartzMap.exists_complex_bandLimited_lattice_interpolation`

## References

* Jianjie Zhao, *Minimal subsystems of given mean dimension in Bernstein spaces*,
  arXiv:2204.03902 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace BoundedContinuousFunction

/-! ### 1. Frequency modulation and spatial scaling on bounded continuous functions -/

private theorem norm_exp_two_pi_I_mul_real (ω x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ω * x)‖ = 1 := by
  have hrew : 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x : ℂ) =
      ((2 * Real.pi * ω * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

/-- Frequency modulation `(modulate ω f) x = exp(2π i ω x) * f x` on `ℝ →ᵇ ℂ`. -/
def modulate (ω : ℝ) (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  ofNormedAddCommGroup (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ω * x) * f x)
    (by fun_prop) ‖f‖ fun x ↦ by
      rw [norm_mul, norm_exp_two_pi_I_mul_real, one_mul]
      exact norm_coe_le_norm f x

theorem modulate_def (ω : ℝ) (f : ℝ →ᵇ ℂ) :
    f.modulate ω =
      ofNormedAddCommGroup (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ω * x) * f x)
        (by fun_prop) ‖f‖ (fun x ↦ by
          rw [norm_mul, norm_exp_two_pi_I_mul_real, one_mul]
          exact norm_coe_le_norm f x) := by rfl

@[simp, grind =]
theorem modulate_apply (ω : ℝ) (f : ℝ →ᵇ ℂ) (x : ℝ) :
    f.modulate ω x = Complex.exp (2 * Real.pi * Complex.I * ω * x) * f x := by rfl

@[simp]
theorem modulate_zero (f : ℝ →ᵇ ℂ) : f.modulate 0 = f := by ext x; simp

@[simp]
theorem modulate_zero_right (ω : ℝ) : (0 : ℝ →ᵇ ℂ).modulate ω = 0 := by ext x; simp

/-- Composition law for frequency modulation on `ℝ →ᵇ ℂ`. -/
theorem modulate_add (ω₁ ω₂ : ℝ) (f : ℝ →ᵇ ℂ) :
    (f.modulate ω₁).modulate ω₂ = f.modulate (ω₁ + ω₂) := by
  ext x
  simp only [modulate_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

@[simp]
theorem norm_modulate (ω : ℝ) (f : ℝ →ᵇ ℂ) : ‖f.modulate ω‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [norm_le (norm_nonneg f)]
    intro x; rw [modulate_apply, norm_mul, norm_exp_two_pi_I_mul_real, one_mul]
    exact norm_coe_le_norm f x
  · have hinv : f = (f.modulate ω).modulate (-ω) := by simp [modulate_add]
    calc ‖f‖ = ‖(f.modulate ω).modulate (-ω)‖ := congrArg norm hinv
      _ ≤ ‖f.modulate ω‖ := by
          rw [norm_le (norm_nonneg (f.modulate ω))]
          intro x; rw [modulate_apply, norm_mul, norm_exp_two_pi_I_mul_real, one_mul]
          exact norm_coe_le_norm (f.modulate ω) x

/-- Spatial scaling `(spatialScale δ f) x = f (x / δ)` on `ℝ →ᵇ E`. -/
def spatialScale {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (f : ℝ →ᵇ E) : ℝ →ᵇ E :=
  f.compContinuous ⟨fun x : ℝ ↦ x / δ, by fun_prop⟩

theorem spatialScale_def {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (f : ℝ →ᵇ E) :
    f.spatialScale δ = f.compContinuous ⟨fun x : ℝ ↦ x / δ, by fun_prop⟩ := by rfl

@[simp, grind =]
theorem spatialScale_apply {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (f : ℝ →ᵇ E) (x : ℝ) :
    f.spatialScale δ x = f (x / δ) := by rfl

/-- Spatial scaling by `δ ≠ 0` preserves the uniform norm on `ℝ →ᵇ E`. -/
theorem norm_spatialScale {E : Type*} [NormedAddCommGroup E] {δ : ℝ} (hδ : δ ≠ 0)
    (f : ℝ →ᵇ E) : ‖f.spatialScale δ‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [norm_le (norm_nonneg f)]; intro x; exact norm_coe_le_norm f (x / δ)
  · rw [norm_le (norm_nonneg (f.spatialScale δ))]
    intro x
    have hx : (δ * x) / δ = x := mul_div_cancel_left₀ x hδ
    simpa [spatialScale_apply, hx] using norm_coe_le_norm (f.spatialScale δ) (δ * x)

@[simp]
theorem ofReal_spatialScale (δ : ℝ) (f : ℝ →ᵇ ℝ) :
    ofReal (f.spatialScale δ) = (ofReal f).spatialScale δ := by ext x; simp

/-- Spatial scaling `(realSpatialScale δ f) x = f (x / δ)` on `ℝ →ᵇ ℝ`. -/
def realSpatialScale (δ : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  f.spatialScale δ

theorem realSpatialScale_eq_spatialScale (δ : ℝ) (f : ℝ →ᵇ ℝ) :
    f.realSpatialScale δ = f.spatialScale δ := by rfl

theorem realSpatialScale_def (δ : ℝ) (f : ℝ →ᵇ ℝ) :
    f.realSpatialScale δ = f.compContinuous ⟨fun x : ℝ ↦ x / δ, by fun_prop⟩ := by rfl

@[simp, grind =]
theorem realSpatialScale_apply (δ : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    f.realSpatialScale δ x = f (x / δ) := by rfl

@[simp]
theorem ofReal_realSpatialScale (δ : ℝ) (f : ℝ →ᵇ ℝ) :
    ofReal (f.realSpatialScale δ) = (ofReal f).spatialScale δ := by ext x; simp

/-- Spatial scaling by `δ ≠ 0` preserves the uniform norm on `ℝ →ᵇ ℝ`. -/
theorem norm_realSpatialScale {δ : ℝ} (hδ : δ ≠ 0) (f : ℝ →ᵇ ℝ) :
    ‖f.realSpatialScale δ‖ = ‖f‖ := by
  rw [realSpatialScale_eq_spatialScale]
  exact norm_spatialScale hδ f

/-- Frequency modulation by `ω` shifts compact-interval distributional spectral support from
`[a, b]` to `[a + ω, b + ω]`. -/
theorem IsBandLimitedOn.modulate_Icc {a b : ℝ} (ω : ℝ) {f : ℝ →ᵇ ℂ}
    (hf : f.IsBandLimitedOn (Set.Icc a b)) :
    (f.modulate ω).IsBandLimitedOn (Set.Icc (a + ω) (b + ω)) := by
  rw [isBandLimitedOn_iff] at hf ⊢
  intro g hdj
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  let shiftFn : ℝ → ℝ := fun η ↦ η + ω
  have hshift_temp : shiftFn.HasTemperateGrowth :=
    Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const ω)
  have hshift_anti : AntilipschitzWith 1 shiftFn :=
    AntilipschitzWith.of_le_mul_dist fun η₁ η₂ ↦ by
      change |η₁ - η₂| ≤ (1 : ℝ) * |(η₁ + ω) - (η₂ + ω)|
      rw [one_mul, add_sub_add_right_eq_sub]
  let gShift : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ hshift_temp hshift_anti g
  have hgShift_apply : ∀ η : ℝ, gShift η = g (η + ω) := fun η ↦ by simp [gShift, shiftFn]
  have hts : tsupport (gShift : ℝ → ℂ) ⊆ shiftFn ⁻¹' tsupport (g : ℝ → ℂ) := by
    refine closure_minimal ?_ ((isClosed_tsupport (g : ℝ → ℂ)).preimage (by fun_prop))
    intro η hη
    exact subset_tsupport (g : ℝ → ℂ) fun hg0 ↦ hη (by simp [hgShift_apply, shiftFn, hg0])
  have hdj' : Disjoint (tsupport (gShift : ℝ → ℂ)) (Set.Icc a b) :=
    Set.disjoint_left.mpr fun η hη1 hη2 ↦
      Set.disjoint_left.mp hdj (hts hη1) ⟨by linarith [hη2.1], by linarith [hη2.2]⟩
  have hfourier : ∀ x : ℝ,
      (𝓕 g) x * Complex.exp (2 * Real.pi * Complex.I * ω * x) = (𝓕 gShift) x := fun x ↦ by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) * g ξ) ω,
      ← integral_mul_const]
    congr 1 with η
    rw [hgShift_apply, mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h1 : ∫ x : ℝ, (𝓕 g) x * f.modulate ω x = ∫ x : ℝ, (𝓕 gShift) x * f x := by
    congr 1 with x
    rw [modulate_apply, ← mul_assoc, hfourier]
  rw [h1]
  have hkey := hf gShift hdj'
  rwa [TemperedDistribution.fourier_apply, toTemperedDistribution_apply] at hkey

/-- Spatial scaling by `δ > 0` scales compact-interval distributional spectral support from
`[a, b]` to `[a / δ, b / δ]`. -/
theorem IsBandLimitedOn.spatialScale_Icc {a b δ : ℝ} (hδ : 0 < δ) {f : ℝ →ᵇ ℂ}
    (hf : f.IsBandLimitedOn (Set.Icc a b)) :
    (f.spatialScale δ).IsBandLimitedOn (Set.Icc (a / δ) (b / δ)) := by
  rw [isBandLimitedOn_iff] at hf ⊢
  intro g hdj
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply]
  let scaleLin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) δ⁻¹
  have hscale_temp : (scaleLin : ℝ → ℝ).HasTemperateGrowth := scaleLin.hasTemperateGrowth
  let Kδ : ℝ≥0 := ⟨δ, hδ.le⟩
  have hscale_anti : AntilipschitzWith Kδ (scaleLin : ℝ → ℝ) :=
    AntilipschitzWith.of_le_mul_dist fun η₁ η₂ ↦ by
      change |η₁ - η₂| ≤ δ * |η₁ * δ⁻¹ - η₂ * δ⁻¹|
      rw [← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ), ← mul_assoc,
        mul_comm δ, mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one]
  let gScale : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ hscale_temp hscale_anti g
  have hgScale_apply : ∀ η : ℝ, gScale η = g (η / δ) := fun η ↦ by
    simp [gScale, scaleLin, div_eq_mul_inv]
  have hts : tsupport (gScale : ℝ → ℂ) ⊆ (fun η : ℝ ↦ η / δ) ⁻¹' tsupport (g : ℝ → ℂ) := by
    refine closure_minimal ?_ ((isClosed_tsupport (g : ℝ → ℂ)).preimage (by fun_prop))
    intro η hη
    exact subset_tsupport (g : ℝ → ℂ) fun hg0 ↦ hη (by simp [hgScale_apply, hg0])
  have hdj' : Disjoint (tsupport (gScale : ℝ → ℂ)) (Set.Icc a b) :=
    Set.disjoint_left.mpr fun η hη1 hη2 ↦
      Set.disjoint_left.mp hdj (hts hη1)
        ⟨div_le_div_of_nonneg_right hη2.1 hδ.le, div_le_div_of_nonneg_right hη2.2 hδ.le⟩
  have hfourier : ∀ y : ℝ, (𝓕 g) (δ * y) = ((δ⁻¹ : ℝ) : ℂ) * (𝓕 gScale) y := fun y ↦ by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have hchg := MeasureTheory.Measure.integral_comp_mul_left
      (fun η : ℝ ↦ Complex.exp (↑(-2 * Real.pi * η * y) * Complex.I) * gScale η) δ
    rw [abs_of_pos (inv_pos.mpr hδ), Complex.real_smul] at hchg
    refine Eq.trans ?_ hchg
    congr 1 with ξ
    have hdiv : (δ * ξ) / δ = ξ := mul_div_cancel_left₀ ξ hδ.ne'
    have hexp : -2 * Real.pi * ξ * (δ * y) = -2 * Real.pi * (δ * ξ) * y := by ring
    rw [hgScale_apply, hdiv, hexp]
  have hchg_outer := MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (𝓕 g) x * f.spatialScale δ x) δ
  rw [abs_of_pos (inv_pos.mpr hδ), Complex.real_smul] at hchg_outer
  have hlhs : (∫ y : ℝ, (𝓕 g) (δ * y) * f.spatialScale δ (δ * y)) =
      ((δ⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, (𝓕 gScale) y * f y := by
    rw [← integral_const_mul]
    congr 1 with y
    rw [spatialScale_apply, mul_div_cancel_left₀ y hδ.ne', hfourier y, mul_assoc]
  have hkey := hf gScale hdj'
  rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply] at hkey
  rw [hkey, mul_zero] at hlhs
  have hzero : ((δ⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, (𝓕 g) x * f.spatialScale δ x = 0 :=
    hchg_outer.symm.trans hlhs
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hδ.ne'))

/-- Spatial scaling by `δ > 0` scales real compact-interval distributional spectral support from
`[a, b]` to `[a / δ, b / δ]`. -/
theorem IsRealBandLimitedOn.spatialScale_Icc {a b δ : ℝ} (hδ : 0 < δ) {f : ℝ →ᵇ ℝ}
    (hf : f.IsRealBandLimitedOn (Set.Icc a b)) :
    (f.spatialScale δ).IsRealBandLimitedOn (Set.Icc (a / δ) (b / δ)) := by
  rw [isRealBandLimitedOn_iff] at hf ⊢
  rw [ofReal_spatialScale]
  exact hf.spatialScale_Icc hδ

/-- Spatial scaling by `δ > 0` scales real compact-interval distributional spectral support from
`[a, b]` to `[a / δ, b / δ]`. -/
theorem IsRealBandLimitedOn.realSpatialScale_Icc {a b δ : ℝ} (hδ : 0 < δ) {f : ℝ →ᵇ ℝ}
    (hf : f.IsRealBandLimitedOn (Set.Icc a b)) :
    (f.realSpatialScale δ).IsRealBandLimitedOn (Set.Icc (a / δ) (b / δ)) := by
  rw [realSpatialScale_eq_spatialScale]
  exact hf.spatialScale_Icc hδ

/-! ### 2. Oversampled uniqueness and critical Nyquist sharpness -/

private def schwartzRealBump {ψ₁ : ℝ → ℝ}
    (hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (hψ₁_cpt : HasCompactSupport ψ₁) : 𝓢(ℝ, ℂ) :=
  (hψ₁_cpt.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
    (by simpa using (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hψ₁_smooth)

/-- Beurling's oversampled uniqueness theorem on `ℝ →ᵇ ℂ`: if `f` is bounded, continuous, and
distributionally band-limited to `[-a, a]` with `0 < d` and `2 * a * d < 1`, and `f` vanishes at
every lattice point `d * n` (`n : ℤ`), then `f = 0`. -/
theorem IsBandLimitedOn.eq_zero_of_samples_eq_zero
    {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn (Set.Icc (-a) a))
    (h0 : ∀ n : ℤ, f (d * (n : ℝ)) = 0) : f = 0 := by
  ext x₀
  change f x₀ = 0
  set B : ℝ := 1 / (2 * d)
  have hB : 0 < B := by positivity
  have haB : a < B := by
    dsimp [B]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * d)]
    linarith
  set δ : ℝ := (B - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have haδB : a + δ < B := by dsimp [δ]; linarith
  let bump : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ψ₁ : ℝ → ℝ := bump.normed volume
  have hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := bump.contDiff_normed
  have hψ₁_cpt : HasCompactSupport ψ₁ := bump.hasCompactSupport_normed
  have hψ₁_int : ∫ ξ : ℝ, ψ₁ ξ = 1 := bump.integral_normed
  have hψ₁_zero : ∀ ξ : ℝ, δ ≤ |ξ| → ψ₁ ξ = 0 := fun ξ hξ ↦ by
    have hd0 : bump.rOut ≤ dist ξ 0 := by simpa [bump, Real.dist_0_eq_abs] using hξ
    dsimp only [ψ₁]
    rw [ContDiffBump.normed_def, bump.zero_of_le_dist hd0, zero_div]
  let ψ : 𝓢(ℝ, ℂ) := schwartzRealBump hψ₁_smooth hψ₁_cpt
  have hψ_apply : ∀ ξ : ℝ, ψ ξ = (ψ₁ ξ : ℂ) := fun _ ↦ rfl
  let modLin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-2 * Real.pi * x₀)
  let modFn : ℝ → ℂ := (fun u : ℝ ↦ Complex.exp (u * Complex.I)) ∘ modLin
  have hmod_temp : modFn.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp modLin.hasTemperateGrowth
  let ψx₀ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ modFn ψ
  have hψx₀_apply : ∀ ξ : ℝ,
      ψx₀ ξ = Complex.exp (↑(-2 * Real.pi * x₀ * ξ) * Complex.I) * (ψ₁ ξ : ℂ) := fun ξ ↦ by
    simp only [ψx₀, SchwartzMap.smulLeftCLM_apply_apply hmod_temp, modFn, modLin,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      hψ_apply]
    congr 2; push_cast; ring
  let h : 𝓢(ℝ, ℂ) := 𝓕⁻ ψx₀
  have hh_x₀ : h x₀ = 1 := by
    change (𝓕⁻ ψx₀) x₀ = 1
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have heq : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, x₀⟫) * Complex.I) • ψx₀ ξ) =
        fun ξ : ℝ ↦ (ψ₁ ξ : ℂ) := by
      ext ξ
      simp only [smul_eq_mul, hψx₀_apply, ← mul_assoc, ← Complex.exp_add, inner, star_trivial,
        RCLike.re_to_real]
      convert one_mul (ψ₁ ξ : ℂ)
      convert Complex.exp_zero
      push_cast; ring
    have hofReal : (∫ ξ : ℝ, (ψ₁ ξ : ℂ)) = Complex.ofReal (∫ ξ : ℝ, ψ₁ ξ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm (bump.integrable_normed (μ := volume))
    rw [heq, hofReal, hψ₁_int, Complex.ofReal_one]
  let F : ℝ → ℂ := fun x ↦ f x * h x
  have hF_cont : Continuous F := f.continuous.mul h.continuous
  have hF_int : Integrable F volume :=
    (h.integrable.norm.const_mul ‖f‖).mono' hF_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        change ‖f x * h x‖ ≤ ‖f‖ * ‖h x‖; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_coe_le_norm f x) (norm_nonneg (h x)))
  have hF_memLp : MemLp F 2 volume :=
    ((h.memLp 2 two_ne_zero volume).norm.const_mul ‖f‖).mono' hF_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        change ‖f x * h x‖ ≤ ‖f‖ * ‖h x‖; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_coe_le_norm f x) (norm_nonneg (h x)))
  have hF_pw : MeasureTheory.IsPaleyWiener B F := by
    rw [MeasureTheory.isPaleyWiener_iff_fourier hF_int hF_memLp]
    refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
    let reflFn : ℝ → ℝ := fun η ↦ ξ - η
    have hrefl_temp : reflFn.HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const ξ).sub Function.HasTemperateGrowth.id
    have hrefl_anti : AntilipschitzWith 1 reflFn :=
      AntilipschitzWith.of_le_mul_dist fun η₁ η₂ ↦ by
        change |η₁ - η₂| ≤ (1 : ℝ) * |(ξ - η₁) - (ξ - η₂)|
        rw [one_mul]
        exact le_of_eq (by rw [show (ξ - η₁) - (ξ - η₂) = -(η₁ - η₂) by ring, abs_neg])
    let gξ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ hrefl_temp hrefl_anti ψx₀
    have hgξ_apply : ∀ η : ℝ, gξ η = ψx₀ (ξ - η) := fun η ↦ by simp [gξ, reflFn]
    have hts : tsupport (gξ : ℝ → ℂ) ⊆ Set.Icc (ξ - δ) (ξ + δ) := by
      refine closure_minimal ?_ isClosed_Icc
      intro η hη
      by_contra hnot
      have hdist : δ ≤ |ξ - η| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      exact hη (by simp [hgξ_apply, hψx₀_apply, hψ₁_zero (ξ - η) hdist])
    have hdj : Disjoint (tsupport (gξ : ℝ → ℂ)) (Set.Icc (-a) a) := by
      refine Set.disjoint_left.mpr fun η hη1 hη2 ↦ ?_
      have hη_in := hts hη1
      have habs1 : |ξ - η| ≤ δ := abs_le.mpr ⟨by linarith [hη_in.2], by linarith [hη_in.1]⟩
      have habs2 : |η| ≤ a := abs_le.mpr hη2
      have htri : |ξ| ≤ |ξ - η| + |η| := by
        calc |ξ| = |(ξ - η) + η| := by ring_nf
          _ ≤ |ξ - η| + |η| := abs_add_le _ _
      linarith
    have hfourier_gξ : ∀ x : ℝ,
        (𝓕 gξ) x = Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) * h x := fun x ↦ by
      change (𝓕 gξ) x = Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) * (𝓕⁻ ψx₀) x
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
        Real.fourier_real_eq_integral_exp_smul, Real.fourierInv_eq']
      simp only [smul_eq_mul, ← integral_const_mul]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (Complex.exp (↑(2 * Real.pi * ⟪u, x⟫) * Complex.I) * ψx₀ u)) volume ξ]
      congr 1 with η
      rw [hgξ_apply, ← mul_assoc, ← Complex.exp_add]
      simp only [inner, star_trivial, RCLike.re_to_real]
      congr 2; push_cast; ring
    have hvan := (isBandLimitedOn_iff.mp hf) gξ hdj
    rw [TemperedDistribution.fourier_apply, toTemperedDistribution_apply] at hvan
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine Eq.trans ?_ hvan
    congr 1 with x
    dsimp only [F]
    rw [smul_eq_mul, hfourier_gξ x]
    ring
  have hF_samples : ∀ k : ℤ, F ((k : ℝ) / (2 * B)) = 0 := fun k ↦ by
    have hk : (k : ℝ) / (2 * B) = d * (k : ℝ) := by
      dsimp [B]; field_simp [hd.ne']
    simp [F, hk, h0 k]
  have hF_zero := MeasureTheory.paleyWiener_eq_zero_of_samples_eq_zero hB hF_cont hF_pw hF_samples
    x₀
  simpa [F, hh_x₀] using hF_zero

/-- Oversampled uniqueness on `ℝ →ᵇ ℂ`: two functions band-limited to `[-a, a]` with `0 < d` and
`2 * a * d < 1` that agree on `d * ℤ` are equal everywhere. -/
theorem IsBandLimitedOn.eq_of_samples_eq
    {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f g : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn (Set.Icc (-a) a))
    (hg : g.IsBandLimitedOn (Set.Icc (-a) a))
    (h : ∀ n : ℤ, f (d * (n : ℝ)) = g (d * (n : ℝ))) : f = g := by
  rw [← sub_eq_zero]
  exact (hf.sub hg).eq_zero_of_samples_eq_zero hd had fun n ↦ by simp [h n]

/-- Oversampled uniqueness on an arbitrary compact frequency interval `[t₁, t₂]` and shifted
sampling lattice `τ + d * ℤ`: if `0 < d`, `(t₂ - t₁) * d < 1`, `f` is band-limited to `[t₁, t₂]`,
and `f (τ + d * n) = 0` for all `n : ℤ`, then `f = 0`. -/
theorem IsBandLimitedOn.eq_zero_of_Icc_samples_eq_zero
    {t₁ t₂ d : ℝ} (hd : 0 < d) (htd : (t₂ - t₁) * d < 1) (τ : ℝ)
    {f : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn (Set.Icc t₁ t₂))
    (h0 : ∀ n : ℤ, f (τ + d * (n : ℝ)) = 0) : f = 0 := by
  set a : ℝ := (t₂ - t₁) / 2
  set ω : ℝ := -((t₁ + t₂) / 2)
  have had : 2 * a * d < 1 := by dsimp [a]; linarith
  let g : ℝ →ᵇ ℂ := (f.translate τ).modulate ω
  have hsub : Set.Icc (t₁ + ω) (t₂ + ω) ⊆ Set.Icc (-a) a := fun ξ hξ ↦ by
    dsimp [a, ω] at hξ ⊢; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hg_bl : g.IsBandLimitedOn (Set.Icc (-a) a) :=
    ((hf.translate τ).modulate_Icc ω).mono hsub
  have hg0 : ∀ n : ℤ, g (d * (n : ℝ)) = 0 := fun n ↦ by
    simp only [g, modulate_apply, translate_apply]
    rw [add_comm _ τ, h0 n, mul_zero]
  have hg_zero : g = 0 := hg_bl.eq_zero_of_samples_eq_zero hd had hg0
  have htr_zero : f.translate τ = 0 := by
    have h1 := congrArg (modulate (-ω)) hg_zero
    simpa [g, modulate_add] using h1
  ext x
  have hx := congrFun (congrArg DFunLike.coe htr_zero) (x - τ)
  simpa [translate_apply] using hx

/-- Two bounded continuous functions band-limited to `[t₁, t₂]` with `0 < d` and
`(t₂ - t₁) * d < 1` that agree on `τ + d * ℤ` coincide everywhere on `ℝ`. -/
theorem IsBandLimitedOn.eq_of_Icc_samples_eq
    {t₁ t₂ d : ℝ} (hd : 0 < d) (htd : (t₂ - t₁) * d < 1) (τ : ℝ)
    {f g : ℝ →ᵇ ℂ} (hf : f.IsBandLimitedOn (Set.Icc t₁ t₂))
    (hg : g.IsBandLimitedOn (Set.Icc t₁ t₂))
    (h : ∀ n : ℤ, f (τ + d * (n : ℝ)) = g (τ + d * (n : ℝ))) : f = g := by
  rw [← sub_eq_zero]
  exact (hf.sub hg).eq_zero_of_Icc_samples_eq_zero hd htd τ fun n ↦ by simp [h n]

/-- Oversampled uniqueness for real-valued bounded continuous functions band-limited to `[-a, a]`:
if `0 < d`, `2 * a * d < 1`, and `f (d * n) = 0` for all `n : ℤ`, then `f = 0`. -/
theorem IsRealBandLimitedOn.eq_zero_of_samples_eq_zero
    {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f : ℝ →ᵇ ℝ} (hf : f.IsRealBandLimitedOn (Set.Icc (-a) a))
    (h0 : ∀ n : ℤ, f (d * (n : ℝ)) = 0) : f = 0 := by
  rw [← ofReal_eq_zero]
  exact (isRealBandLimitedOn_iff.mp hf).eq_zero_of_samples_eq_zero hd had
    fun n ↦ by simp [h0 n]

/-- Two real-valued bounded continuous functions band-limited to `[-a, a]` with `0 < d` and
`2 * a * d < 1` that agree on `d * ℤ` are equal everywhere. -/
theorem IsRealBandLimitedOn.eq_of_samples_eq
    {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f g : ℝ →ᵇ ℝ} (hf : f.IsRealBandLimitedOn (Set.Icc (-a) a))
    (hg : g.IsRealBandLimitedOn (Set.Icc (-a) a))
    (h : ∀ n : ℤ, f (d * (n : ℝ)) = g (d * (n : ℝ))) : f = g := by
  rw [← sub_eq_zero]
  exact (hf.sub hg).eq_zero_of_samples_eq_zero hd had fun n ↦ by simp [h n]

/-- Oversampled lattice uniqueness on `BernsteinSpace (Set.Icc (-a) a)`. -/
theorem BernsteinSpace.eq_of_samples_eq
    {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f g : BernsteinSpace (Set.Icc (-a) a)}
    (h : ∀ n : ℤ, f.val (d * (n : ℝ)) = g.val (d * (n : ℝ))) : f = g :=
  BernsteinSpace.ext (f.property.2.eq_of_samples_eq hd had g.property.2 h)

/-- Oversampled lattice uniqueness on `RealBernsteinSpace (Set.Icc (-a) a)`. -/
theorem RealBernsteinSpace.eq_of_samples_eq
    {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f g : RealBernsteinSpace (Set.Icc (-a) a)}
    (h : ∀ n : ℤ, f.val (d * (n : ℝ)) = g.val (d * (n : ℝ))) : f = g :=
  RealBernsteinSpace.ext (f.property.2.eq_of_samples_eq hd had g.property.2 h)

/-- Critical Nyquist sine wave `x ↦ sin(π x / d)` in `ℝ →ᵇ ℝ`. -/
def nyquistSine (d : ℝ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x : ℝ ↦ Real.sin (Real.pi * x / d)) (by fun_prop) 1 fun x ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _

theorem nyquistSine_def (d : ℝ) :
    nyquistSine d =
      ofNormedAddCommGroup (fun x : ℝ ↦ Real.sin (Real.pi * x / d)) (by fun_prop) 1
        (fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _) := by rfl

@[simp, grind =]
theorem nyquistSine_apply (d x : ℝ) : nyquistSine d x = Real.sin (Real.pi * x / d) := by rfl

/-- Uniform norm bound `‖nyquistSine d‖ ≤ 1`. -/
theorem norm_nyquistSine_le_one (d : ℝ) : ‖nyquistSine d‖ ≤ 1 :=
  (norm_le zero_le_one).mpr fun x ↦ by
    rw [nyquistSine_apply, Real.norm_eq_abs]; exact Real.abs_sin_le_one _

/-- For `d > 0`, `nyquistSine d` has uniform norm equal to `1`. -/
theorem norm_nyquistSine {d : ℝ} (hd : 0 < d) : ‖nyquistSine d‖ = 1 := by
  refine le_antisymm (norm_nyquistSine_le_one d) ?_
  have hval := norm_coe_le_norm (nyquistSine d) (d / 2)
  have harg : Real.pi * (d / 2) / d = Real.pi / 2 := by field_simp [hd.ne']
  simpa [nyquistSine_apply, harg, Real.sin_pi_div_two] using hval

/-- For `d > 0`, `nyquistSine d` is nonzero. -/
theorem nyquistSine_ne_zero {d : ℝ} (hd : 0 < d) : nyquistSine d ≠ 0 := by
  intro h0
  have hnorm := norm_nyquistSine hd
  simp [h0] at hnorm

/-- For `d > 0`, `nyquistSine d` is real distributionally band-limited to the critical Nyquist
interval `[-(1 / (2 * d)), 1 / (2 * d)]` satisfying `2 * (1 / (2 * d)) * d = 1`. -/
theorem isRealBandLimitedOn_nyquistSine {d : ℝ} (hd : 0 < d) :
    (nyquistSine d).IsRealBandLimitedOn (Set.Icc (-(1 / (2 * d))) (1 / (2 * d))) := by
  set a : ℝ := 1 / (2 * d)
  have ha : 0 ≤ a := by positivity
  rw [isRealBandLimitedOn_iff]
  have hdecomp : ofReal (nyquistSine d) =
      (Complex.I / 2 : ℂ) • (expModulate (-a) 0 - expModulate a 0) := by
    ext x
    simp only [ofReal_apply, nyquistSine_apply, smul_apply, sub_apply, expModulate_apply,
      Complex.ofReal_zero, add_zero]
    set θ : ℝ := Real.pi * x / d
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-a : ℝ) : ℂ) * (x : ℂ) =
        -(θ : ℂ) * Complex.I := by
      dsimp [a, θ]; push_cast; field_simp [hd.ne']
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (x : ℂ) =
        (θ : ℂ) * Complex.I := by
      dsimp [a, θ]; push_cast; field_simp [hd.ne']
    rw [smul_eq_mul, h1, h2, Complex.ofReal_sin]
    have hsin := Complex.two_sin (θ : ℂ)
    linear_combination (1 / 2 : ℂ) * hsin
  rw [hdecomp]
  exact ((isBandLimitedOn_expModulate (I := Set.Icc (-a) a) ⟨le_rfl, by linarith⟩ 0).sub
    (isBandLimitedOn_expModulate (I := Set.Icc (-a) a) ⟨by linarith, le_rfl⟩ 0)).smul _

/-- For `d ≠ 0`, `nyquistSine d` vanishes on the entire lattice `d * ℤ`. -/
theorem nyquistSine_samples_eq_zero {d : ℝ} (hd : d ≠ 0) (n : ℤ) :
    nyquistSine d (d * (n : ℝ)) = 0 := by
  rw [nyquistSine_apply]
  have harg : Real.pi * (d * (n : ℝ)) / d = (n : ℝ) * Real.pi := by field_simp [hd]
  rw [harg, Real.sin_int_mul_pi]

/-- Sharpness of the strict inequality `2 * a * d < 1` at the critical Nyquist threshold
`a = 1 / (2 * d)`: for every `d > 0`, there exists a nonzero element of
`RealBernsteinSpace (Set.Icc (-(1 / (2 * d))) (1 / (2 * d)))` vanishing on `d * ℤ`. -/
theorem exists_nonzero_realBernsteinSpace_samples_eq_zero {d : ℝ} (hd : 0 < d) :
    ∃ f : RealBernsteinSpace (Set.Icc (-(1 / (2 * d))) (1 / (2 * d))),
      f ≠ 0 ∧ ∀ n : ℤ, f.val (d * (n : ℝ)) = 0 := by
  refine ⟨⟨nyquistSine d, norm_nyquistSine_le_one d, isRealBandLimitedOn_nyquistSine hd⟩, ?_,
    nyquistSine_samples_eq_zero hd.ne'⟩
  intro h0
  exact nyquistSine_ne_zero hd (congrArg Subtype.val h0)

end BoundedContinuousFunction

namespace SchwartzMap

/-! ### 3. Band-limited Schwartz cardinal and lattice interpolation -/

private theorem quad_decay_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(ℝ, F)) : ∃ C₁ > 0, ∀ x : ℝ, ‖f x‖ ≤ C₁ / (1 + x ^ 2) := by
  set C₁ : ℝ := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f + 1
  have hC₁ : 0 < C₁ := by
    have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ f
    have h2 : 0 ≤ SchwartzMap.seminorm ℝ 2 0 f := apply_nonneg _ f
    linarith
  refine ⟨C₁, hC₁, fun x ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < 1 + x ^ 2), mul_comm]
  have h0 : ‖f x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := f.norm_le_seminorm ℝ x
  have h2 : x ^ 2 * ‖f x‖ ≤ SchwartzMap.seminorm ℝ 2 0 f := by
    simpa [Real.norm_eq_abs, sq_abs] using f.norm_pow_mul_le_seminorm ℝ 2 x
  linarith

private theorem intervalIntegral_cexp_int {n : ℤ} (hn : n ≠ 0) :
    (∫ ζ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (ζ : ℂ))) = 0 := by
  set c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
  let G : ℝ → ℂ := fun ζ ↦ Complex.exp (c * (ζ : ℂ)) / c
  have hderiv : ∀ ζ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt G (Complex.exp (c * (ζ : ℂ))) ζ := fun ζ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c ζ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ζ)).const_mul c
    simpa [G, mul_div_cancel_right₀ _ hc] using hlin.cexp.div_const c
  have hint :
      IntervalIntegrable (fun ζ : ℝ ↦ Complex.exp (c * (ζ : ℂ))) volume (-1 / 2) (1 / 2) :=
    (by fun_prop : Continuous fun ζ : ℝ ↦ Complex.exp (c * (ζ : ℂ))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hper : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
    have hshift : c * ((1 / 2 : ℝ) : ℂ) =
        c * ((-1 / 2 : ℝ) : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]; push_cast; ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hG_eq : G (1 / 2) = G (-1 / 2) := by dsimp [G]; rw [hper]
  rw [hG_eq, sub_self] at hftc
  refine Eq.trans ?_ hftc
  refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
  dsimp [c]

/-- For every `ε > 0`, there exists a real-valued Schwartz function `f : 𝓢(ℝ, ℝ)` that is real
distributionally band-limited to `[-(1 + ε) / 2, (1 + ε) / 2]` and satisfies the cardinal
interpolation conditions `f 0 = 1` and `f n = 0` for every nonzero `n : ℤ`. -/
theorem exists_real_bandLimited_cardinal_interpolation {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(ℝ, ℝ),
      f.toBoundedContinuousFunction.IsRealBandLimitedOn
        (Set.Icc (-(1 + ε) / 2) ((1 + ε) / 2)) ∧
      f 0 = 1 ∧
      ∀ n : ℤ, n ≠ 0 → f n = 0 := by
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  let bump : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let η₁ : ℝ → ℝ := bump.normed volume
  have hη₁_smooth : ContDiff ℝ (⊤ : ℕ∞) η₁ := bump.contDiff_normed
  have hη₁_cont : Continuous η₁ := bump.continuous_normed
  have hη₁_int : Integrable η₁ volume := bump.integrable_normed
  have hη₁_norm_int : ∫ u : ℝ, η₁ u = 1 := bump.integral_normed
  have hη₁_even : ∀ u : ℝ, η₁ (-u) = η₁ u := bump.normed_neg
  have hη₁_nonneg : ∀ u : ℝ, 0 ≤ η₁ u := bump.nonneg_normed
  have hη₁_zero : ∀ u : ℝ, δ ≤ |u| → η₁ u = 0 := fun u hu ↦ by
    have hd0 : bump.rOut ≤ dist u 0 := by simpa [bump, Real.dist_0_eq_abs] using hu
    dsimp only [η₁]
    rw [ContDiffBump.normed_def, bump.zero_of_le_dist hd0, zero_div]
  let P : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, η₁ u
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (η₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hη₁_cont.intervalIntegrable 0 t)
      (hη₁_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hη₁_cont.continuousAt
  let Ψ : ℝ → ℝ := fun ξ ↦ ∫ u in (ξ - 1 / 2)..(ξ + 1 / 2), η₁ u
  have hΨ_eq_P : ∀ ξ : ℝ, Ψ ξ = P (ξ + 1 / 2) - P (ξ - 1 / 2) := fun ξ ↦ by
    dsimp [Ψ, P]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hη₁_cont.intervalIntegrable 0 (ξ - 1 / 2))
      (hη₁_cont.intervalIntegrable (ξ - 1 / 2) (ξ + 1 / 2))
    linarith
  have hΨ_hasDeriv : ∀ ξ : ℝ, HasDerivAt Ψ (η₁ (ξ + 1 / 2) - η₁ (ξ - 1 / 2)) ξ := fun ξ ↦ by
    rw [funext hΨ_eq_P]
    have h1 := (hP_deriv (ξ + 1 / 2)).comp ξ ((hasDerivAt_id ξ).add_const (1 / 2))
    rw [mul_one] at h1
    have h2 := (hP_deriv (ξ - 1 / 2)).comp ξ ((hasDerivAt_id ξ).sub_const (1 / 2))
    rw [mul_one] at h2
    exact h1.sub h2
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
    have hdiff : Differentiable ℝ Ψ := fun ξ ↦ (hΨ_hasDeriv ξ).differentiableAt
    have hderiv_eq : deriv Ψ = fun ξ : ℝ ↦ η₁ (ξ + 1 / 2) - η₁ (ξ - 1 / 2) :=
      funext fun ξ ↦ (hΨ_hasDeriv ξ).deriv
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv Ψ) := by
      rw [hderiv_eq]
      exact (hη₁_smooth.comp (contDiff_id.add contDiff_const)).sub
        (hη₁_smooth.comp (contDiff_id.sub contDiff_const))
    refine contDiff_infty.mpr fun n ↦ ?_
    exact ((contDiff_succ_iff_deriv (n := ((n : ℕ∞) : WithTop ℕ∞))).mpr
      ⟨hdiff, by simp, hderiv_smooth.of_le (WithTop.coe_le_coe.mpr le_top)⟩).of_le
      (Nat.cast_le.mpr (Nat.le_succ n))
  have hΨ_shift : ∀ ξ : ℝ, Ψ ξ = ∫ ζ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), η₁ (ζ + ξ) := fun ξ ↦ by
    have hcomp :=
      intervalIntegral.integral_comp_add_right η₁ ξ (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : (-1 / 2 : ℝ) + ξ = ξ - 1 / 2 := by ring
    have hb : (1 / 2 : ℝ) + ξ = ξ + 1 / 2 := by ring
    rw [ha, hb] at hcomp
    exact hcomp.symm
  have hΨ_even : ∀ ξ : ℝ, Ψ (-ξ) = Ψ ξ := fun ξ ↦ by
    rw [hΨ_shift (-ξ), hΨ_shift ξ]
    have hneg := intervalIntegral.integral_comp_neg (fun ζ : ℝ ↦ η₁ (ζ + -ξ))
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : -(-1 / 2 : ℝ) = (1 / 2 : ℝ) := by ring
    have hb : -(1 / 2 : ℝ) = (-1 / 2 : ℝ) := by ring
    rw [hb, ha] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    have harg : -ζ + -ξ = -(ζ + ξ) := by ring
    rw [harg, hη₁_even]
  have hΨ_tsupp : tsupport Ψ ⊆ Set.Icc (-(1 + ε) / 2) ((1 + ε) / 2) := by
    refine closure_minimal ?_ isClosed_Icc
    intro ξ hξ
    by_contra hnot
    have habs_ξ : (1 + ε) / 2 < |ξ| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hzero_int : Ψ ξ = 0 := by
      rw [hΨ_shift ξ]
      refine (intervalIntegral.integral_congr fun ζ hζ ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hζ
      have habs_ζ : |ζ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hζ.1], hζ.2⟩
      have htri : |ξ| ≤ |ζ + ξ| + |ζ| := by
        calc |ξ| = |(ζ + ξ) - ζ| := by ring_nf
          _ ≤ |ζ + ξ| + |ζ| := abs_sub _ _
      exact hη₁_zero (ζ + ξ) (by linarith)
    exact hξ hzero_int
  have hΨ_cpt : HasCompactSupport Ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport Ψ).trans hΨ_tsupp)
  let ΨC : 𝓢(ℝ, ℂ) :=
    (hΨ_cpt.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
      (by simpa using (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hΨ_smooth)
  have hΨC_apply : ∀ ξ : ℝ, ΨC ξ = (Ψ ξ : ℂ) := fun _ ↦ rfl
  let fC : 𝓢(ℝ, ℂ) := 𝓕⁻ ΨC
  let f : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM fC
  have hf_apply : ∀ x : ℝ, f x = (fC x).re := fun _ ↦ rfl
  have hfC_conj : ∀ x : ℝ, starRingEnd ℂ (fC x) = fC x := fun x ↦ by
    change starRingEnd ℂ ((𝓕⁻ ΨC) x) = (𝓕⁻ ΨC) x
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj,
      ← MeasureTheory.integral_neg_eq_self
        (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) • ΨC ξ) volume]
    congr 1 with ξ
    rw [smul_eq_mul, smul_eq_mul, hΨC_apply, hΨC_apply, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, hΨ_even ξ]
    congr 1
    simp only [inner, star_trivial, RCLike.re_to_real]
    congr 1
    apply Complex.ext <;> simp
  have hf_ofReal :
      BoundedContinuousFunction.ofReal f.toBoundedContinuousFunction =
        fC.toBoundedContinuousFunction := by
    ext x
    rw [BoundedContinuousFunction.ofReal_apply]
    exact Complex.conj_eq_iff_re.mp (hfC_conj x)
  have hf_bl : f.toBoundedContinuousFunction.IsRealBandLimitedOn
      (Set.Icc (-(1 + ε) / 2) ((1 + ε) / 2)) := by
    rw [BoundedContinuousFunction.isRealBandLimitedOn_iff, hf_ofReal,
      BoundedContinuousFunction.schwartz_isBandLimitedOn_iff isClosed_Icc fC]
    have hFF : (𝓕 fC : 𝓢(ℝ, ℂ)) = ΨC := FourierInvPair.fourier_fourierInv_eq ΨC
    rw [hFF]
    refine (closure_minimal ?_ (isClosed_tsupport Ψ)).trans hΨ_tsupp
    intro ξ hξ
    exact subset_tsupport Ψ fun h0 ↦ hξ (by simp [hΨC_apply, h0])
  have hfC_factor : ∀ x : ℝ,
      fC x =
        (∫ ζ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ζ : ℂ))) *
        (∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (u : ℂ)) * (η₁ u : ℂ)) := by
    intro x
    change (𝓕⁻ ΨC) x = _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    let I₀ : Set ℝ := Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)
    let μI : Measure ℝ := volume.restrict I₀
    have hΨC_set : ∀ ξ : ℝ, ΨC ξ = ∫ ζ, (η₁ (ζ + ξ) : ℂ) ∂μI := fun ξ ↦ by
      have hofReal : (∫ ζ, (η₁ (ζ + ξ) : ℂ) ∂μI) = Complex.ofReal (∫ ζ, η₁ (ζ + ξ) ∂μI) := by
        simpa using
          Complex.ofRealCLM.integral_comp_comm ((hη₁_int.comp_add_right ξ).restrict (s := I₀))
      rw [hofReal, hΨC_apply, hΨ_shift ξ, intervalIntegral.integral_of_le (by norm_num)]
    let G : ℝ × ℝ → ℂ := fun p ↦
      Complex.exp (↑(2 * Real.pi * ⟪p.1, x⟫) * Complex.I) * (η₁ (p.2 + p.1) : ℂ)
    have hG_meas : AEStronglyMeasurable G (volume.prod μI) :=
      (by fun_prop : Continuous G).aestronglyMeasurable
    have hG_int : Integrable G (volume.prod μI) := by
      rw [MeasureTheory.integrable_prod_iff' hG_meas]
      refine ⟨Filter.Eventually.of_forall fun ζ ↦ ?_, ?_⟩
      · have hshift : Integrable (fun ξ : ℝ ↦ η₁ (ζ + ξ)) volume := hη₁_int.comp_add_left ζ
        refine hshift.mono'
          (by fun_prop : Continuous fun ξ : ℝ ↦ G (ξ, ζ)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [G]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hη₁_nonneg (ζ + ξ))]
      · have hconst : ∀ ζ : ℝ, (∫ ξ : ℝ, ‖G (ξ, ζ)‖) = 1 := fun ζ ↦ by
          have heq : (fun ξ : ℝ ↦ ‖G (ξ, ζ)‖) = fun ξ : ℝ ↦ η₁ (ζ + ξ) := by
            ext ξ; dsimp only [G]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (hη₁_nonneg (ζ + ξ))]
          rw [heq, MeasureTheory.integral_add_left_eq_self η₁ ζ, hη₁_norm_int]
        simp_rw [hconst]
        exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h1 : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I) • ΨC ξ) =
        ∫ ξ : ℝ, ∫ ζ, G (ξ, ζ) ∂μI := by
      congr 1 with ξ
      rw [smul_eq_mul, hΨC_set ξ, ← integral_const_mul]
    rw [h1, MeasureTheory.integral_integral_swap hG_int]
    have hinner : ∀ ζ : ℝ,
        (∫ ξ : ℝ, G (ξ, ζ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ζ : ℂ)) *
            ∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (u : ℂ)) * (η₁ u : ℂ) := by
      intro ζ
      rw [← integral_const_mul,
        ← MeasureTheory.integral_add_left_eq_self
          (fun u : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ζ : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (u : ℂ)) * (η₁ u : ℂ))) ζ]
      congr 1 with ξ
      dsimp only [G]
      rw [← mul_assoc, ← Complex.exp_add]
      simp only [inner, star_trivial, RCLike.re_to_real]
      congr 2; push_cast; ring
    simp_rw [hinner]
    rw [integral_mul_const,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  refine ⟨f, hf_bl, ?_, ?_⟩
  · rw [hf_apply, hfC_factor 0]
    have h1 : (∫ ζ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (ζ : ℂ))) = 1 := by
      simp; norm_num
    have h2 : (∫ u : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (u : ℂ)) * (η₁ u : ℂ)) = 1 := by
      have heq : (fun u : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (u : ℂ)) * (η₁ u : ℂ)) =
          fun u : ℝ ↦ (η₁ u : ℂ) := by ext u; simp
      have hofReal : (∫ u : ℝ, (η₁ u : ℂ)) = Complex.ofReal (∫ u : ℝ, η₁ u) := by
        simpa using Complex.ofRealCLM.integral_comp_comm hη₁_int
      rw [heq, hofReal, hη₁_norm_int, Complex.ofReal_one]
    rw [h1, h2, mul_one, Complex.one_re]
  · intro n hn
    rw [hf_apply, hfC_factor (n : ℝ)]
    simp only [Complex.ofReal_intCast]
    rw [intervalIntegral_cexp_int hn, zero_mul, Complex.zero_re]

/-- Real lattice Schwartz interpolation: for `δ > 0` and `a > 1 / (2 * δ)` (equivalently
`2 * a * δ > 1`), there exists `f : 𝓢(ℝ, ℝ)` real band-limited to `[-a, a]` with `f 0 = 1`,
`f (δ * n) = 0` for all nonzero `n : ℤ`, and quadratic decay `|f x| ≤ C₁ / (1 + x ^ 2)`. -/
theorem exists_real_bandLimited_lattice_interpolation
    {δ a : ℝ} (hδ : 0 < δ) (ha : 1 / (2 * δ) < a) :
    ∃ f : 𝓢(ℝ, ℝ),
      f.toBoundedContinuousFunction.IsRealBandLimitedOn (Set.Icc (-a) a) ∧
      f 0 = 1 ∧
      (∀ n : ℤ, n ≠ 0 → f (δ * (n : ℝ)) = 0) ∧
      ∃ C₁ > 0, ∀ x : ℝ, |f x| ≤ C₁ / (1 + x ^ 2) := by
  have h2aδ : 1 < 2 * a * δ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp ha
    linarith
  set ε : ℝ := (2 * a * δ - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨g, hg_bl, hg0, hgn⟩ := exists_real_bandLimited_cardinal_interpolation hε
  let scaleLin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) δ⁻¹
  have hscale_temp : (scaleLin : ℝ → ℝ).HasTemperateGrowth := scaleLin.hasTemperateGrowth
  let Kδ : ℝ≥0 := ⟨δ, hδ.le⟩
  have hscale_anti : AntilipschitzWith Kδ (scaleLin : ℝ → ℝ) :=
    AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ by
      change |x₁ - x₂| ≤ δ * |x₁ * δ⁻¹ - x₂ * δ⁻¹|
      rw [← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ), ← mul_assoc,
        mul_comm δ, mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one]
  let f : 𝓢(ℝ, ℝ) := SchwartzMap.compCLMOfAntilipschitz ℝ hscale_temp hscale_anti g
  have hf_apply : ∀ x : ℝ, f x = g (x / δ) := fun x ↦ by
    simp [f, scaleLin, div_eq_mul_inv]
  have hf_bcf : f.toBoundedContinuousFunction =
      g.toBoundedContinuousFunction.realSpatialScale δ := by
    ext x; exact hf_apply x
  have hsub : Set.Icc ((-(1 + ε) / 2) / δ) (((1 + ε) / 2) / δ) ⊆ Set.Icc (-a) a := by
    intro ξ hξ
    have hbound : ((1 + ε) / 2) / δ ≤ a := by
      rw [div_le_iff₀ hδ]
      dsimp [ε]; linarith
    have hbound_neg : -a ≤ (-(1 + ε) / 2) / δ := by
      rw [le_div_iff₀ hδ]
      dsimp [ε]; linarith
    exact ⟨hbound_neg.trans hξ.1, hξ.2.trans hbound⟩
  have hf_bl : f.toBoundedContinuousFunction.IsRealBandLimitedOn (Set.Icc (-a) a) := by
    rw [hf_bcf]
    exact (hg_bl.realSpatialScale_Icc hδ).mono hsub
  obtain ⟨C₁, hC₁, hdecay⟩ := quad_decay_bound f
  refine ⟨f, hf_bl, by simp [hf_apply, hg0], fun n hn ↦ ?_, C₁, hC₁,
    fun x ↦ by simpa [Real.norm_eq_abs] using hdecay x⟩
  rw [hf_apply, mul_div_cancel_left₀ (n : ℝ) hδ.ne']
  exact hgn n hn

/-- Complex lattice Schwartz interpolation on `δ * ℤ` with arbitrary frequency interval `[t₁, t₂]`
above the Nyquist rate (`1 / δ < t₂ - t₁`): there exists `f : 𝓢(ℝ, ℂ)` distributionally
band-limited to `[t₁, t₂]` satisfying `f 0 = 1`, `f (δ * n) = 0` for all `n ≠ 0`, and
`‖f x‖ ≤ C₁ / (1 + x ^ 2)` for some `C₁ > 0`. -/
theorem exists_complex_bandLimited_lattice_interpolation
    {δ t₁ t₂ : ℝ} (hδ : 0 < δ) (ht : 1 / δ < t₂ - t₁) :
    ∃ f : 𝓢(ℝ, ℂ),
      f.toBoundedContinuousFunction.IsBandLimitedOn (Set.Icc t₁ t₂) ∧
      f 0 = 1 ∧
      (∀ n : ℤ, n ≠ 0 → f (δ * (n : ℝ)) = 0) ∧
      ∃ C₁ > 0, ∀ x : ℝ, ‖f x‖ ≤ C₁ / (1 + x ^ 2) := by
  set a : ℝ := (t₂ - t₁) / 2
  set ω : ℝ := (t₁ + t₂) / 2
  have ha : 1 / (2 * δ) < a := by
    dsimp [a]
    rw [div_lt_div_iff₀ (by positivity : 0 < 2 * δ) two_pos]
    have h1 := (div_lt_iff₀ hδ).mp ht
    linarith
  obtain ⟨g, hg_bl, hg0, hgn, _⟩ := exists_real_bandLimited_lattice_interpolation hδ ha
  let gC : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g
  let modLin : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * Real.pi * ω)
  let modFn : ℝ → ℂ := (fun u : ℝ ↦ Complex.exp (u * Complex.I)) ∘ modLin
  have hmod_temp : modFn.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp modLin.hasTemperateGrowth
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ modFn gC
  have hf_apply : ∀ x : ℝ,
      f x = Complex.exp (2 * Real.pi * Complex.I * ω * x) * (g x : ℂ) := fun x ↦ by
    simp only [f, gC, SchwartzMap.smulLeftCLM_apply_apply hmod_temp,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, modFn, modLin,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    congr 2; push_cast; ring
  have hf_bcf : f.toBoundedContinuousFunction =
      (BoundedContinuousFunction.ofReal g.toBoundedContinuousFunction).modulate ω := by
    ext x
    rw [BoundedContinuousFunction.modulate_apply, BoundedContinuousFunction.ofReal_apply]
    exact hf_apply x
  have hIcc : Set.Icc (-a + ω) (a + ω) = Set.Icc t₁ t₂ := by
    congr 1 <;> (dsimp [a, ω]; ring)
  have hf_bl : f.toBoundedContinuousFunction.IsBandLimitedOn (Set.Icc t₁ t₂) := by
    rw [hf_bcf, ← hIcc]
    exact (BoundedContinuousFunction.isRealBandLimitedOn_iff.mp hg_bl).modulate_Icc ω
  refine ⟨f, hf_bl, by simp [hf_apply, hg0], fun n hn ↦ by simp [hf_apply, hgn n hn],
    quad_decay_bound f⟩

end SchwartzMap
