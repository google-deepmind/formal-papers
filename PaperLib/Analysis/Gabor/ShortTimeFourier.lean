module

public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannTransform

/-!
# Short-Time Fourier Transform, π-Scaled Bargmann Transform, and Hermite Identities

This module develops the continuous short-time Fourier transform (STFT) on
$L^2(\mathbb{R}, \mathbb{C})$, Moyal's orthogonality and Plancherel identities, the $\pi$-scaled
unitary Bargmann transform $B_\pi : L^2(\mathbb{R}, \mathbb{C}) \simeq
\mathcal{F}_\pi^2(\mathbb{C})$ with Schwarz reflection for real-valued signals, and the exact
polyanalytic Bargmann--STFT identities for the first two Hermite windows $h_0$ and $h_1$.

## Main declarations

- Short-time Fourier transform (`Gabor`): `stftFun`, `stft`, `stft_eq_integral`,
  `stft_toLp_eq_stftFun`, linearity/conjugate-linearity, `norm_stft_le`,
  `norm_stft_of_lpPhaseEquiv`, `continuous_stft`, `integrable_norm_stft_sq`,
  `integral_norm_stft_sq`, `integrable_stft_mul_star`, `integral_stft_mul_star`,
  `integrable_norm_stft_conj_sq`, `integral_norm_stft_conj_sq`.
- $\pi$-scaled unitary Bargmann transform (`Gabor`): `instFactRealPiPos`, `bargmannTransformPi`,
  `bargmannTransformPi_apply`, `differentiable_bargmannTransformPi`, `deriv_bargmannTransformPi`,
  `conj_bargmannTransformPi_apply`, `conj_iteratedDeriv_bargmannTransformPi`,
  `conj_deriv_bargmannTransformPi`.
- Hermite windows and Bargmann--STFT identities (`Gabor`): `gaussianWindowLp`,
  `norm_gaussianWindowLp`, `hermiteWindowOne`, `continuous_hermiteWindowOne`,
  `integrable_hermiteWindowOne`, `memLp_two_hermiteWindowOne`, `hermiteWindowOneLp`,
  `norm_hermiteWindowOneLp_sq`, `norm_hermiteWindowOneLp`, `bargmannEta`, `bargmannEta_ne_zero`,
  `norm_bargmannEta`, `stft_gaussianWindowLp_mul_bargmannEta`,
  `stft_hermiteWindowOneLp_mul_bargmannEta`, `gaussianWindowLp_ne_zero`,
  `hermiteWindowOneLp_ne_zero`, `inner_gaussianWindowLp_hermiteWindowOneLp`.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

namespace Gabor

/-! ### Short-Time Fourier Transform and Moyal's Identity -/

/-- Pointwise short-time Fourier transform
`V_g f (x, ω) = ∫ t, f t * star (g (t - x)) * exp (-2π i t ω)`. -/
def stftFun (g f : ℝ → ℂ) (x ω : ℝ) : ℂ :=
  ∫ t : ℝ, f t * star (g (t - x)) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))

/-- Definitional unfolding of `stftFun`. -/
theorem stftFun_def (g f : ℝ → ℂ) (x ω : ℝ) :
    stftFun g f x ω = ∫ t : ℝ, f t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by rfl

/-- Pointwise evaluation of `stftFun`. -/
@[simp, grind =]
theorem stftFun_apply (g f : ℝ → ℂ) (x ω : ℝ) :
    stftFun g f x ω = ∫ t : ℝ, f t * star (g (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by rfl

/-- Hilbert-space short-time Fourier transform `V_g f (x, ω) = ⟪M_ω T_x g, f⟫_ℂ` for
`g, f ∈ L²(ℝ, ℂ)`. -/
def stft (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) : ℂ :=
  ⟪timeFreqShiftLp x ω g, f⟫_ℂ

/-- Definitional unfolding of `stft`. -/
theorem stft_def (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g f x ω = ⟪timeFreqShiftLp x ω g, f⟫_ℂ := by rfl

/-- Pointwise evaluation of `stft`. -/
@[simp, grind =]
theorem stft_apply (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g f x ω = ⟪timeFreqShiftLp x ω g, f⟫_ℂ := by rfl

private lemma star_exp_two_pi_I_mul (ω t : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Integral representation of the `L²` short-time Fourier transform. -/
theorem stft_eq_integral (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g f x ω = ∫ t : ℝ, (f : ℝ → ℂ) t * star ((g : ℝ → ℂ) (t - x)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by
  rw [stft_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeFreqShiftLp x ω g] with t ht
  rw [ht, timeFreqShiftFun_apply, RCLike.inner_apply, starRingEnd_apply, star_mul',
    star_exp_two_pi_I_mul]
  ring

/-- Bridge between `Gabor.stft` on `toLp` representatives and `Gabor.stftFun`. -/
theorem stft_toLp_eq_stftFun {g f : ℝ → ℂ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume)
    (x ω : ℝ) : stft (hg.toLp g) (hf.toLp f) x ω = stftFun g f x ω := by
  rw [stft_eq_integral, stftFun_apply]
  refine integral_congr_ae ?_
  have hg_sub : (fun t : ℝ ↦ (hg.toLp g : ℝ → ℂ) (t - x)) =ᵐ[volume] fun t ↦ g (t - x) :=
    (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp
  filter_upwards [hf.coeFn_toLp, hg_sub] with t hft hgt
  rw [hft, hgt]

/-- Additivity of `stft` in the signal `f`. -/
theorem stft_add_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g (f₁ + f₂) x ω = stft g f₁ x ω + stft g f₂ x ω := by
  simp only [stft_apply, inner_add_right]

/-- Homogeneity of `stft` in the signal `f`. -/
theorem stft_smul_right (g : Lp ℂ 2 (volume : Measure ℝ)) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g (c • f) x ω = c * stft g f x ω := by
  simp only [stft_apply, inner_smul_right]

/-- Evaluation of `stft` at the zero signal. -/
theorem stft_zero_right (g : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g 0 x ω = 0 := by
  simp only [stft_apply, inner_zero_right]

/-- Subtraction linearity of `stft` in the signal `f`. -/
theorem stft_sub_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft g (f₁ - f₂) x ω = stft g f₁ x ω - stft g f₂ x ω := by
  simp only [stft_apply, inner_sub_right]

/-- Additivity of `stft` in the window `g`. -/
theorem stft_add_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft (g₁ + g₂) f x ω = stft g₁ f x ω + stft g₂ f x ω := by
  simp only [stft_apply, map_add, inner_add_left]

/-- Conjugate-homogeneity of `stft` in the window `g`. -/
theorem stft_smul_left (c : ℂ) (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft (c • g) f x ω = star c * stft g f x ω := by
  simp only [stft_apply, map_smul, inner_smul_left, starRingEnd_apply]

/-- Evaluation of `stft` at the zero window. -/
theorem stft_zero_left (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft 0 f x ω = 0 := by
  simp only [stft_apply, map_zero, inner_zero_left]

/-- Subtraction linearity of `stft` in the window `g`. -/
theorem stft_sub_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    stft (g₁ - g₂) f x ω = stft g₁ f x ω - stft g₂ f x ω := by
  simp only [stft_apply, map_sub, inner_sub_left]

/-- Cauchy--Schwarz bound for the short-time Fourier transform:
`‖stft g f x ω‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_stft_le (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    ‖stft g f x ω‖ ≤ ‖g‖ * ‖f‖ := by
  rw [stft_apply]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [(timeFreqShiftLp x ω).norm_map]

/-- Global phase equivalence preserves the modulus of the short-time Fourier transform. -/
theorem norm_stft_of_lpPhaseEquiv (g : Lp ℂ 2 (volume : Measure ℝ))
    {f h : Lp ℂ 2 (volume : Measure ℝ)} (hfh : LpPhaseEquiv f h) (x ω : ℝ) :
    ‖stft g f x ω‖ = ‖stft g h x ω‖ := by
  rw [lpPhaseEquiv_iff] at hfh
  obtain ⟨θ, rfl⟩ := hfh
  rw [stft_smul_right, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_modulateLp (h : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous fun ω : ℝ ↦ modulateLp ω h := by
  have heq : (fun ω : ℝ ↦ modulateLp ω h) =
      fun ω : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (translateLp ω (Lp.fourierTransformₗᵢ ℝ ℂ h)) := by
    funext ω
    rw [← fourierTransform_modulateLp, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.comp (continuous_translateLp _)

/-- Joint continuity of `(x, ω) ↦ stft g f x ω` on `ℝ × ℝ`. -/
theorem continuous_stft (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ stft g f p.1 p.2) := by
  have htf : Continuous (fun p : ℝ × ℝ ↦ timeFreqShiftLp p.1 p.2 g) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
      Metric.continuousAt_iff.mp (continuous_translateLp g).continuousAt (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
      Metric.continuousAt_iff.mp (continuous_modulateLp (translateLp p₀.1 g)).continuousAt
        (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
    have hp1 : dist p.1 p₀.1 < δ₁ := ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
    have hp2 : dist p.2 p₀.2 < δ₂ := ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
    simp only [timeFreqShiftLp_apply]
    calc dist (modulateLp p.2 (translateLp p.1 g)) (modulateLp p₀.2 (translateLp p₀.1 g))
        = ‖modulateLp p.2 (translateLp p.1 g) - modulateLp p₀.2 (translateLp p₀.1 g)‖ :=
          dist_eq_norm _ _
      _ ≤ ‖modulateLp p.2 (translateLp p.1 g) - modulateLp p.2 (translateLp p₀.1 g)‖ +
          ‖modulateLp p.2 (translateLp p₀.1 g) - modulateLp p₀.2 (translateLp p₀.1 g)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = dist (translateLp p.1 g) (translateLp p₀.1 g) +
          dist (modulateLp p.2 (translateLp p₀.1 g)) (modulateLp p₀.2 (translateLp p₀.1 g)) := by
          rw [← map_sub, (modulateLp p.2).norm_map, dist_eq_norm, dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add (hδ₁_spec hp1) (hδ₂_spec hp2)
      _ = ε := add_halves ε
  exact htf.inner continuous_const

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  have h2 : eLpNorm f 2 μ = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
  have heq : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  rw [← heq, h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ := by
  have hu : MemLp (u : α → ℂ) 2 μ := Lp.memLp u
  have hint : Integrable (fun a : α ↦ ‖(u : α → ℂ) a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp hu
  have h_eq : ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq hu
    rw [show hu.toLp (u : α → ℂ) = u from Lp.ext hu.coeFn_toLp] at h1
    rw [← h1]
    refine lintegral_congr fun a ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h_eq

private lemma integrable_norm_stft_sq_schwartz (φ ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦ ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) ∧
    (∫ p : ℝ × ℝ, ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ ^ 2) =
      ‖ψ.toLp 2 volume‖ ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := by
  let gLp := φ.toLp 2 (volume : Measure ℝ)
  let fLp := ψ.toLp 2 (volume : Measure ℝ)
  have hg2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have hf2 : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2 two_ne_zero volume
  have hg_eq : gLp = hg2.toLp φ := φ.toLp_of_ne_zero two_ne_zero
  have hf_eq : fLp = hf2.toLp ψ := ψ.toLp_of_ne_zero two_ne_zero
  have hcont : Continuous fun p : ℝ × ℝ ↦ ‖stft gLp fLp p.1 p.2‖ ^ 2 :=
    (continuous_stft gLp fLp).norm.pow 2
  have hstft_ft : ∀ x ω : ℝ, stft gLp fLp x ω =
      𝓕 (fun t : ℝ ↦ (ψ : ℝ → ℂ) t * star ((φ : ℝ → ℂ) (t - x))) ω := fun x ω ↦ by
    rw [hg_eq, hf_eq, stft_toLp_eq_stftFun hg2 hf2, stftFun_apply, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show ↑(-2 * Real.pi * (ω * t)) * Complex.I =
      -2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ) by push_cast; ring]
    ring
  have hslice_eq : ∀ x : ℝ,
      ∫⁻ ω : ℝ, ‖stft gLp fLp x ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : ℝ, ‖(ψ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : ℝ → ℂ) (t - x)‖ₑ ^ (2 : ℝ) := fun x ↦ by
    let Φx : ℝ → ℂ := fun t ↦ (ψ : ℝ → ℂ) t * star ((φ : ℝ → ℂ) (t - x))
    have hΦ1 : Integrable Φx volume := by
      have hφ_sub : MemLp (fun t : ℝ ↦ star ((φ : ℝ → ℂ) (t - x))) 2 volume :=
        (hg2.comp_measurePreserving (measurePreserving_sub_right volume x)).norm.mono'
          (continuous_star.comp
            (φ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
          (.of_forall fun t ↦ by simp)
      exact hf2.integrable_mul hφ_sub
    have hΦ2 : MemLp Φx 2 volume := by
      refine (hf2.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
        (ψ.continuous.mul (continuous_star.comp
          (φ.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      have hbd : ‖(φ : ℝ → ℂ) (t - x)‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
        simpa [pow_zero, one_mul] using SchwartzMap.norm_le_seminorm ℝ φ (t - x)
      dsimp only [Φx]
      rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    have hl1 : ∫⁻ ω : ℝ, ‖stft gLp fLp x ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ ω : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φx) : ℝ → ℂ) ω‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae ((hΦ1.coeFn_fourier_toLp hΦ2).mono fun ω hω ↦ ?_)
      dsimp only
      rw [hstft_ft x ω]
      exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℝ)) hω.symm
    have hl2 : ∫⁻ ω : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φx) : ℝ → ℂ) ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : ℝ, ‖(hΦ2.toLp Φx : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) := by
      have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq
        (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φx)))
      have h2 := lintegral_enorm_sq_eq_ofReal_norm_sq (Lp.memLp (hΦ2.toLp Φx))
      rw [show (Lp.memLp _).toLp _ = Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φx) from
        Lp.ext (Lp.memLp _).coeFn_toLp] at h1
      rw [show (Lp.memLp _).toLp _ = hΦ2.toLp Φx from Lp.ext (Lp.memLp _).coeFn_toLp] at h2
      rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map] at h1
      exact h1.trans h2.symm
    have hl3 : ∫⁻ t : ℝ, ‖(hΦ2.toLp Φx : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : ℝ, ‖(ψ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : ℝ → ℂ) (t - x)‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae (hΦ2.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      simp
    rw [hl1, hl2, hl3]
  have hprod_lint : ∫⁻ p : ℝ × ℝ, ‖stft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖fLp‖ ^ 2 * ‖gLp‖ ^ 2) := by
    have hmeas1 : Measurable fun p : ℝ × ℝ ↦ ‖stft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) :=
      ((continuous_stft gLp fLp).measurable.eNorm).pow_const (2 : ℝ)
    have hmeas2 : Measurable fun p : ℝ × ℝ ↦
        ‖(ψ : ℝ → ℂ) p.2‖ₑ ^ (2 : ℝ) * ‖(φ : ℝ → ℂ) (p.2 - p.1)‖ₑ ^ (2 : ℝ) :=
      ((ψ.continuous.measurable.comp measurable_snd).eNorm.pow_const 2).mul
        ((φ.continuous.measurable.comp (measurable_snd.sub measurable_fst)).eNorm.pow_const 2)
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas1.aemeasurable]
    simp_rw [hslice_eq]
    rw [← lintegral_prod _ hmeas2.aemeasurable, lintegral_prod_symm _ hmeas2.aemeasurable]
    have hinner : ∀ t : ℝ,
        ∫⁻ x : ℝ, ‖(ψ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : ℝ → ℂ) (t - x)‖ₑ ^ (2 : ℝ) =
          ‖(ψ : ℝ → ℂ) t‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖gLp‖ ^ 2) := fun t ↦ by
      have hm_sub : Measurable fun x : ℝ ↦ ‖(φ : ℝ → ℂ) (t - x)‖ₑ ^ (2 : ℝ) :=
        ((φ.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm).pow_const 2
      rw [lintegral_const_mul _ hm_sub]
      congr 1
      have hmp := (volume : Measure ℝ).measurePreserving_sub_left t
      have hcomp := hmp.lintegral_comp_emb (measurableEmbedding_subLeft t)
        (fun y : ℝ ↦ ‖(φ : ℝ → ℂ) y‖ₑ ^ (2 : ℝ))
      rw [hcomp, lintegral_enorm_sq_eq_ofReal_norm_sq hg2, ← hg_eq]
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((ψ.continuous.measurable.eNorm).pow_const 2),
      lintegral_enorm_sq_eq_ofReal_norm_sq hf2, ← ENNReal.ofReal_mul (sq_nonneg _), ← hf_eq]
  have hint : Integrable (fun p : ℝ × ℝ ↦ ‖stft gLp fLp p.1 p.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    change ∫⁻ p : ℝ × ℝ, ‖‖stft gLp fLp p.1 p.2‖ ^ 2‖ₑ < ⊤
    have hpt : (fun p : ℝ × ℝ ↦ ‖‖stft gLp fLp p.1 p.2‖ ^ 2‖ₑ) =
        fun p : ℝ × ℝ ↦ ‖stft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [hpt, hprod_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ p : ℝ × ℝ, ‖stft gLp fLp p.1 p.2‖ ^ 2) =
      ENNReal.ofReal (‖fLp‖ ^ 2 * ‖gLp‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), ← hprod_lint]
    refine lintegral_congr fun p ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (by positivity)).mp hofReal

private lemma memLp_stft_limit
    (T : Lp ℂ 2 (volume : Measure ℝ) → ℝ × ℝ → ℂ)
    (hsub : ∀ u v p, T (u - v) p = T u p - T v p)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ u p, ‖T u p‖ ≤ C * ‖u‖)
    (hsch : ∀ φ : 𝓢(ℝ, ℂ),
      MemLp (T (φ.toLp 2 volume)) 2 (volume : Measure (ℝ × ℝ)) ∧
      (∫ p : ℝ × ℝ, ‖T (φ.toLp 2 volume) p‖ ^ 2) = C ^ 2 * ‖φ.toLp 2 volume‖ ^ 2)
    (x : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (T x) 2 (volume : Measure (ℝ × ℝ)) ∧
    (∫ p : ℝ × ℝ, ‖T x p‖ ^ 2) = C ^ 2 * ‖x‖ ^ 2 := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) ENNReal.ofNat_ne_top x
  have hex : ∀ n : ℕ, ∃ φ : 𝓢(ℝ, ℂ),
      dist ((φ.toLp 2 (volume : Measure ℝ))) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hdense (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm]⟩
  choose φ hφ_dist using hex
  have hφ_lim : Tendsto (fun n ↦ (φ n).toLp 2 (volume : Measure ℝ)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hφ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let u : ℕ → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun n ↦
    (hsch (φ n)).1.toLp (T ((φ n).toLp 2 volume))
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub_lp : (φ m - φ n).toLp 2 (volume : Measure ℝ) =
        (φ m).toLp 2 volume - (φ n).toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_sub]
      rfl
    have hm_lp : MemLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume := by
      simpa only [hsub_lp] using (hsch (φ m - φ n)).1
    have hsub_u : u m - u n =
        hm_lp.toLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (u m) (u n), (hsch (φ m)).1.coeFn_toLp,
        (hsch (φ n)).1.coeFn_toLp, hm_lp.coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, hsub]
    rw [dist_eq_norm, hsub_u, Lp.norm_toLp]
    have hsq_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal ^ 2 =
        C ^ 2 * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ ^ 2 := by
      rw [← Lp.norm_toLp _ hm_lp, lp_norm_sq_eq_integral_sq]
      have h_ae : (fun p ↦ ‖(hm_lp.toLp _ : ℝ × ℝ → ℂ) p‖ ^ 2) =ᵐ[volume]
          fun p ↦ ‖T ((φ m).toLp 2 volume - (φ n).toLp 2 volume) p‖ ^ 2 :=
        hm_lp.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]
      rw [integral_congr_ae h_ae]
      simpa only [hsub_lp] using (hsch (φ m - φ n)).2
    have hnorm_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal =
        C * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ := by
      refine (sq_eq_sq₀ ENNReal.toReal_nonneg (mul_nonneg hC (norm_nonneg _))).mp ?_
      rw [hsq_eq, mul_pow]
    rw [hnorm_eq]
    calc C * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖
        ≤ (C + 1) * dist ((φ m).toLp 2 volume) ((φ n).toLp 2 volume) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_lim).exists_seq_tendsto_ae
  have hpt : ∀ p : ℝ × ℝ, Tendsto (fun n ↦ T ((φ n).toLp 2 volume) p) atTop (𝓝 (T x p)) :=
    fun p ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← hsub]
    calc ‖T ((φ n).toLp 2 volume - x) p‖
        ≤ C * ‖(φ n).toLp 2 volume - x‖ := hbd _ _
      _ ≤ (C + 1) * dist ((φ n).toLp 2 volume) x := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hU_ae : (⇑U : ℝ × ℝ → ℂ) =ᵐ[volume] T x := by
    have hu_ae : ∀ k : ℕ, (⇑(u (ns k)) : ℝ × ℝ → ℂ) =ᵐ[volume] T ((φ (ns k)).toLp 2 volume) :=
      fun k ↦ (hsch (φ (ns k))).1.coeFn_toLp
    filter_upwards [hns_ae, ae_all_iff.mpr hu_ae] with p hp hpk
    exact tendsto_nhds_unique hp (((hpt p).comp hns_mono.tendsto_atTop).congr fun k ↦ (hpk k).symm)
  have hmem : MemLp (T x) 2 (volume : Measure (ℝ × ℝ)) := (Lp.memLp U).ae_eq hU_ae
  refine ⟨hmem, ?_⟩
  have heq_n : ∀ n : ℕ, ‖u n‖ ^ 2 = C ^ 2 * ‖(φ n).toLp 2 volume‖ ^ 2 := fun n ↦ by
    rw [lp_norm_sq_eq_integral_sq,
      integral_congr_ae ((hsch (φ n)).1.coeFn_toLp.mono fun p hp ↦
        congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp),
      (hsch (φ n)).2]
  have hnorm_U : ‖U‖ ^ 2 = C ^ 2 * ‖x‖ ^ 2 :=
    tendsto_nhds_unique (((hU_lim.norm).pow 2).congr fun n ↦ heq_n n)
      (tendsto_const_nhds.mul ((hφ_lim.norm).pow 2))
  rw [lp_norm_sq_eq_integral_sq U,
    integral_congr_ae (hU_ae.mono fun p hp ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp)] at hnorm_U
  exact hnorm_U

private lemma memLp_stft (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun p : ℝ × ℝ ↦ stft g f p.1 p.2) 2 (volume : Measure (ℝ × ℝ)) ∧
    (∫ p : ℝ × ℝ, ‖stft g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have hleft : ∀ φ : 𝓢(ℝ, ℂ),
      MemLp (fun p : ℝ × ℝ ↦ stft (φ.toLp 2 volume) f p.1 p.2) 2 volume ∧
      (∫ p : ℝ × ℝ, ‖stft (φ.toLp 2 volume) f p.1 p.2‖ ^ 2) =
        ‖f‖ ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := fun φ ↦ by
    have := memLp_stft_limit (fun u p ↦ stft (φ.toLp 2 volume) u p.1 p.2)
      (fun u v p ↦ stft_sub_right _ u v p.1 p.2)
      ‖φ.toLp 2 volume‖ (norm_nonneg _) (fun u p ↦ norm_stft_le _ u p.1 p.2)
      (fun ψ ↦ ⟨(memLp_two_iff_integrable_sq_norm
        (continuous_stft _ _).aestronglyMeasurable).mpr
        (integrable_norm_stft_sq_schwartz φ ψ).1,
        by rw [(integrable_norm_stft_sq_schwartz φ ψ).2, mul_comm]⟩) f
    rwa [mul_comm (‖φ.toLp 2 volume‖ ^ 2)] at this
  exact memLp_stft_limit (fun u p ↦ stft u f p.1 p.2)
    (fun u v p ↦ stft_sub_left u v f p.1 p.2)
    ‖f‖ (norm_nonneg _) (fun u p ↦ by rw [mul_comm]; exact norm_stft_le u f p.1 p.2)
    hleft g

/-- Moyal integrability: `p ↦ ‖stft g f p.1 p.2‖ ^ 2` is integrable on `ℝ × ℝ`. -/
theorem integrable_norm_stft_sq (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦ ‖stft g f p.1 p.2‖ ^ 2) (volume : Measure (ℝ × ℝ)) :=
  (memLp_two_iff_integrable_sq_norm (continuous_stft g f).aestronglyMeasurable).mp
    (memLp_stft g f).1

/-- Moyal's Plancherel identity for the short-time Fourier transform:
`∫ p : ℝ × ℝ, ‖stft g f p.1 p.2‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2`. -/
theorem integral_norm_stft_sq (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ p : ℝ × ℝ, ‖stft g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 :=
  (memLp_stft g f).2

/-- Integrability of the polarized Moyal integrand
`p ↦ stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2)` on `ℝ × ℝ`. -/
theorem integrable_stft_mul_star (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦ stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2))
      (volume : Measure (ℝ × ℝ)) := by
  have h1 : MemLp (fun p : ℝ × ℝ ↦ stft g₁ f₁ p.1 p.2) 2 volume := (memLp_stft g₁ f₁).1
  have h2 : MemLp (fun p : ℝ × ℝ ↦ star (stft g₂ f₂ p.1 p.2)) 2 volume :=
    (memLp_stft g₂ f₂).1.norm.mono'
      (continuous_star.comp (continuous_stft g₂ f₂)).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [norm_star])
  exact h1.integrable_mul h2

private lemma complex_polarization {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B₁ B₂ : E → E → ℂ)
    (h₁_add_l : ∀ x y z, B₁ (x + y) z = B₁ x z + B₁ y z)
    (h₁_add_r : ∀ x y z, B₁ x (y + z) = B₁ x y + B₁ x z)
    (h₁_smul_l : ∀ (c : ℂ) x y, B₁ (c • x) y = star c * B₁ x y)
    (h₁_smul_r : ∀ (c : ℂ) x y, B₁ x (c • y) = c * B₁ x y)
    (h₂_add_l : ∀ x y z, B₂ (x + y) z = B₂ x z + B₂ y z)
    (h₂_add_r : ∀ x y z, B₂ x (y + z) = B₂ x y + B₂ x z)
    (h₂_smul_l : ∀ (c : ℂ) x y, B₂ (c • x) y = star c * B₂ x y)
    (h₂_smul_r : ∀ (c : ℂ) x y, B₂ x (c • y) = c * B₂ x y)
    (hdiag : ∀ x, B₁ x x = B₂ x x) (x y : E) : B₁ x y = B₂ x y := by
  have expand : ∀ (B : E → E → ℂ)
      (ha_l : ∀ a b c, B (a + b) c = B a c + B b c)
      (ha_r : ∀ a b c, B a (b + c) = B a b + B a c)
      (hs_l : ∀ (c : ℂ) a b, B (c • a) b = star c * B a b)
      (hs_r : ∀ (c : ℂ) a b, B a (c • b) = c * B a b),
      4 * B x y = B (x + y) (x + y) - B (x - y) (x - y) +
        (-Complex.I) * B (x + Complex.I • y) (x + Complex.I • y) -
        (-Complex.I) * B (x - Complex.I • y) (x - Complex.I • y) := by
    intro B ha_l ha_r hs_l hs_r
    have hsub_l : ∀ a b c, B (a - b) c = B a c - B b c := fun a b c ↦ by
      rw [sub_eq_add_neg, ha_l, ← neg_one_smul ℂ b, hs_l]
      simp [sub_eq_add_neg]
    have hsub_r : ∀ a b c, B a (b - c) = B a b - B a c := fun a b c ↦ by
      rw [sub_eq_add_neg, ha_r, ← neg_one_smul ℂ c, hs_r]
      simp [sub_eq_add_neg]
    simp only [ha_l, ha_r, hsub_l, hsub_r, hs_l, hs_r, Complex.star_def, Complex.conj_I]
    linear_combination (2 * B x y - 2 * B y x) * Complex.I_sq
  have h1 := expand B₁ h₁_add_l h₁_add_r h₁_smul_l h₁_smul_r
  have h2 := expand B₂ h₂_add_l h₂_add_r h₂_smul_l h₂_smul_r
  rw [hdiag, hdiag, hdiag, hdiag] at h1
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (h1.trans h2.symm)

/-- Polarized Moyal orthogonality identity:
`∫ p : ℝ × ℝ, stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2) = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ`. -/
theorem integral_stft_mul_star (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ p : ℝ × ℝ, stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2)) =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  let S : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) →
      Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun g f ↦
    (memLp_stft g f).1.toLp (fun p : ℝ × ℝ ↦ stft g f p.1 p.2)
  have hS_add_r : ∀ g u v, S g (u + v) = S g u + S g v := fun g u v ↦ Lp.ext (by
    filter_upwards [(memLp_stft g (u + v)).1.coeFn_toLp, Lp.coeFn_add (S g u) (S g v),
      (memLp_stft g u).1.coeFn_toLp, (memLp_stft g v).1.coeFn_toLp] with p h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, stft_add_right])
  have hS_smul_r : ∀ g (c : ℂ) u, S g (c • u) = c • S g u := fun g c u ↦ Lp.ext (by
    filter_upwards [(memLp_stft g (c • u)).1.coeFn_toLp, Lp.coeFn_smul c (S g u),
      (memLp_stft g u).1.coeFn_toLp] with p h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, stft_smul_right])
  have hS_add_l : ∀ u v f, S (u + v) f = S u f + S v f := fun u v f ↦ Lp.ext (by
    filter_upwards [(memLp_stft (u + v) f).1.coeFn_toLp, Lp.coeFn_add (S u f) (S v f),
      (memLp_stft u f).1.coeFn_toLp, (memLp_stft v f).1.coeFn_toLp] with p h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, stft_add_left])
  have hS_smul_l : ∀ (c : ℂ) u f, S (c • u) f = star c • S u f := fun c u f ↦ Lp.ext (by
    filter_upwards [(memLp_stft (c • u) f).1.coeFn_toLp, Lp.coeFn_smul (star c) (S u f),
      (memLp_stft u f).1.coeFn_toLp] with p h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, stft_smul_left])
  have hinner_eq : ∀ g₁ f₁ g₂ f₂,
      ⟪S g₂ f₂, S g₁ f₁⟫_ℂ = ∫ p : ℝ × ℝ, stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2) := by
    intro a₁ b₁ a₂ b₂
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_stft a₂ b₂).1.coeFn_toLp,
      (memLp_stft a₁ b₁).1.coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [← hinner_eq g₁ f₁ g₂ f₂]
  have hdiag_f : ∀ g f, ⟪S g f, S g f⟫_ℂ = ⟪f, f⟫_ℂ * ⟪g, g⟫_ℂ := fun g f ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
    rw [lp_norm_sq_eq_integral_sq (S g f),
      integral_congr_ae ((memLp_stft g f).1.coeFn_toLp.mono fun p hp ↦
        congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp),
      integral_norm_stft_sq]
  have hfixed_g : ∀ g u v, ⟪S g u, S g v⟫_ℂ = ⟪u, v⟫_ℂ * ⟪g, g⟫_ℂ := fun g u v ↦
    complex_polarization (fun x y ↦ ⟪S g x, S g y⟫_ℂ) (fun x y ↦ ⟪x, y⟫_ℂ * ⟪g, g⟫_ℂ)
      (fun x y z ↦ by rw [hS_add_r, inner_add_left])
      (fun x y z ↦ by rw [hS_add_r, inner_add_right])
      (fun c x y ↦ by rw [hS_smul_r, inner_smul_left, starRingEnd_apply])
      (fun c x y ↦ by rw [hS_smul_r, inner_smul_right])
      (fun x y z ↦ by rw [inner_add_left, add_mul])
      (fun x y z ↦ by rw [inner_add_right, add_mul])
      (fun c x y ↦ by rw [inner_smul_left, starRingEnd_apply, mul_assoc])
      (fun c x y ↦ by rw [inner_smul_right, mul_assoc])
      (hdiag_f g) u v
  exact complex_polarization (fun x y ↦ ⟪S y f₂, S x f₁⟫_ℂ) (fun x y ↦ ⟪f₂, f₁⟫_ℂ * ⟪x, y⟫_ℂ)
    (fun x y z ↦ by rw [hS_add_l, inner_add_right])
    (fun x y z ↦ by rw [hS_add_l, inner_add_left])
    (fun c x y ↦ by rw [hS_smul_l, inner_smul_right])
    (fun c x y ↦ by rw [hS_smul_l, inner_smul_left, starRingEnd_apply, star_star])
    (fun x y z ↦ by rw [inner_add_left, mul_add])
    (fun x y z ↦ by rw [inner_add_right, mul_add])
    (fun c x y ↦ by rw [inner_smul_left, starRingEnd_apply, mul_left_comm])
    (fun c x y ↦ by rw [inner_smul_right, mul_left_comm])
    (fun g ↦ hfixed_g g f₂ f₁) g₁ g₂

private def conjRealProdEquiv : ℂ ≃ᵐ ℝ × ℝ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ))).toMeasurableEquiv

private lemma measurePreserving_conj_realProd :
    MeasurePreserving conjRealProdEquiv (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  rw [← Measure.volume_eq_prod] at h2
  exact h2.comp h1

/-- Complex-plane Moyal integrability: `z ↦ ‖stft g f z.re (-z.im)‖ ^ 2` is integrable on `ℂ`. -/
theorem integrable_norm_stft_conj_sq (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun z : ℂ ↦ ‖stft g f z.re (-z.im)‖ ^ 2) (volume : Measure ℂ) :=
  (measurePreserving_conj_realProd.integrable_comp_emb
    conjRealProdEquiv.measurableEmbedding).mpr (integrable_norm_stft_sq g f)

/-- Complex-plane Moyal Plancherel identity:
`∫ z : ℂ, ‖stft g f z.re (-z.im)‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2`. -/
theorem integral_norm_stft_conj_sq (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ z : ℂ, ‖stft g f z.re (-z.im)‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  rw [← integral_norm_stft_sq g f]
  exact measurePreserving_conj_realProd.integral_comp'
    (g := fun p : ℝ × ℝ ↦ ‖stft g f p.1 p.2‖ ^ 2)

/-! ### The `π`-Scaled Unitary Bargmann Transform -/

/-- Positivity of `Real.pi` for Bargmann--Fock space instances at `α = π`. -/
instance instFactRealPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private lemma neZero_inv_sqrt_pi : ((Real.sqrt Real.pi : ℂ)⁻¹) ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')

private lemma one_div_norm_inv_sqrt_pi_sq :
    (1 : ℝ) / ‖((Real.sqrt Real.pi : ℂ)⁻¹)‖ ^ 2 = Real.pi := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt Real.pi_pos.le, one_div, inv_inv]

private def fockCast {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (h : α = β) :
    Complex.BargmannFockSpace α ≃ₗᵢ[ℂ] Complex.BargmannFockSpace β where
  toFun f := Complex.BargmannFockSpace.ofEntire f.differentiable (h ▸ f.memLp)
  invFun g := Complex.BargmannFockSpace.ofEntire g.differentiable (h.symm ▸ g.memLp)
  map_add' f₁ f₂ := by subst h; ext z; simp
  map_smul' c f := by subst h; ext z; simp
  left_inv f := by subst h; ext z; simp
  right_inv g := by subst h; ext z; simp
  norm_map' f := by
    subst h
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [Complex.BargmannFockSpace.norm_sq_eq_integral]

private lemma fockCast_apply {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (h : α = β)
    (f : Complex.BargmannFockSpace α) (z : ℂ) : fockCast h f z = f z :=
  Complex.BargmannFockSpace.ofEntire_apply f.differentiable (h ▸ f.memLp) z

/-- The `π`-scaled unitary Bargmann transform
`B_π : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] BargmannFockSpace π`, obtained by conjugating `Complex.bargmannTransform`
with `dilateLp √π` and `fockDilation 1 (√π)⁻¹`. -/
def bargmannTransformPi :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Complex.BargmannFockSpace Real.pi :=
  have : NeZero ((Real.sqrt Real.pi : ℂ)⁻¹) := ⟨neZero_inv_sqrt_pi⟩
  (dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos)).trans
    (Complex.bargmannTransform.trans
      ((Complex.fockDilation (1 : ℝ) ((Real.sqrt Real.pi : ℂ)⁻¹)).trans
        (fockCast one_div_norm_inv_sqrt_pi_sq)))

private lemma sqrt_pi_const_mul :
    (((Real.sqrt (Real.sqrt Real.pi))⁻¹ * (2 / Real.pi) ^ ((1 : ℝ) / 4) *
      Real.sqrt Real.pi : ℝ) : ℂ) = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  congr 1
  have h1 : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have h2 : (2 / Real.pi) ^ ((1 : ℝ) / 4) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
  rw [h1, ← Real.rpow_neg Real.pi_pos.le, h2, Real.sqrt_eq_rpow]
  calc Real.pi ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ))) *
        Real.pi ^ (1 / 2 : ℝ)
      = (2 : ℝ) ^ (1 / 4 : ℝ) *
          (Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.pi ^ (-(1 / 4 : ℝ) + -(1 / 4 : ℝ) + (1 / 2 : ℝ)) := by
        rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) := by norm_num

private lemma integral_dilateLp_sqrt_pi (f : Lp ℂ 2 (volume : Measure ℝ)) (F : ℝ → ℂ) :
    ∫ x : ℝ, (dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos) f : ℝ → ℂ) x * F x =
      (Real.sqrt Real.pi : ℂ) * ∫ t : ℝ, ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
        (f : ℝ → ℂ) t * F (Real.sqrt Real.pi * t) := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hdil : ∫ x : ℝ, (dilateLp (Real.sqrt Real.pi) hs_pos f : ℝ → ℂ) x * F x =
      ∫ x : ℝ, ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) * (f : ℝ → ℂ) (x / Real.sqrt Real.pi) *
        F x :=
    integral_congr_ae ((coeFn_dilateLp hs_pos f).mono fun x hx ↦ by
      dsimp only; rw [hx, dilateFun_apply])
  have hcov := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
      (f : ℝ → ℂ) (x / Real.sqrt Real.pi) * F x) (Real.sqrt Real.pi)
  rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, Complex.ofReal_inv] at hcov
  have hmul := congrArg (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * w) hcov
  rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
  rw [hdil, ← hmul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_div_cancel_left₀ t hs_pos.ne']

/-- Pointwise integral formula for the `π`-scaled Bargmann transform:
`bargmannTransformPi f z = 2^{1/4} ∫ t, f t * exp (2π t z - π t² - (π / 2) z²) dt`. -/
theorem bargmannTransformPi_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransformPi f z = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ, (f : ℝ → ℂ) t * Complex.exp (2 * Real.pi * (t : ℂ) * z -
        Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2) := by
  have : NeZero ((Real.sqrt Real.pi : ℂ)⁻¹) := ⟨neZero_inv_sqrt_pi⟩
  rw [bargmannTransformPi, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, fockCast_apply, Complex.fockDilation_apply,
    div_inv_eq_mul, mul_comm z, Complex.bargmannTransform_apply, integral_dilateLp_sqrt_pi,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.bargmannKernel_apply]
  have hsq_pi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hexp : 2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
      ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2 =
      2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 := by
    push_cast
    linear_combination (2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq_pi
  rw [hexp]
  have hconst := sqrt_pi_const_mul
  push_cast at hconst
  calc (Real.sqrt Real.pi : ℂ) * (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) * (f : ℝ → ℂ) t *
        ((((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)))
      = (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          ((f : ℝ → ℂ) t * Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)) := by ring
    _ = _ := by rw [hconst]

/-- `bargmannTransformPi f` is an entire function on `ℂ`. -/
@[fun_prop]
theorem differentiable_bargmannTransformPi (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Differentiable ℂ (bargmannTransformPi f : ℂ → ℂ) :=
  (bargmannTransformPi f).differentiable

/-- Complex derivative formula for `bargmannTransformPi f`. -/
theorem deriv_bargmannTransformPi (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    deriv (bargmannTransformPi f : ℂ → ℂ) z = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ∫ t : ℝ, (f : ℝ → ℂ) t * (2 * Real.pi * (t : ℂ) - Real.pi * z) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) := by
  have : NeZero ((Real.sqrt Real.pi : ℂ)⁻¹) := ⟨neZero_inv_sqrt_pi⟩
  let g := dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos) f
  have hpi_eq : (bargmannTransformPi f : ℂ → ℂ) =
      fun w : ℂ ↦ Complex.bargmannIntegral (g : ℝ → ℂ) ((Real.sqrt Real.pi : ℂ) * w) := by
    funext w
    rw [bargmannTransformPi, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply, fockCast_apply, Complex.fockDilation_apply,
      div_inv_eq_mul, mul_comm w, Complex.bargmannTransform_apply_eq_bargmannIntegral]
  have hd_bg := Complex.hasDerivAt_bargmannIntegral one_le_two (Lp.memLp g)
    ((Real.sqrt Real.pi : ℂ) * z)
  have hd_mul : HasDerivAt (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * w)
      (Real.sqrt Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.sqrt Real.pi : ℂ)
  have hd_comp : HasDerivAt (bargmannTransformPi f : ℂ → ℂ)
      ((∫ x : ℝ, (g : ℝ → ℂ) x * ((2 * (x : ℂ) - (Real.sqrt Real.pi : ℂ) * z) *
        Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x)) * (Real.sqrt Real.pi : ℂ)) z := by
    rw [hpi_eq]
    exact hd_bg.comp z hd_mul
  rw [hd_comp.deriv, mul_comm _ (Real.sqrt Real.pi : ℂ), integral_dilateLp_sqrt_pi,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.bargmannKernel_apply]
  have hsq_pi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hexp : 2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
      ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2 =
      2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 := by
    push_cast
    linear_combination (2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq_pi
  have hlin : (Real.sqrt Real.pi : ℂ) *
      (2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) - (Real.sqrt Real.pi : ℂ) * z) =
      2 * Real.pi * (t : ℂ) - Real.pi * z := by
    push_cast
    linear_combination (2 * (t : ℂ) - z) * hsq_pi
  rw [hexp]
  have hconst := sqrt_pi_const_mul
  push_cast at hconst
  calc (Real.sqrt Real.pi : ℂ) * ((Real.sqrt Real.pi : ℂ) *
        (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) * (f : ℝ → ℂ) t *
          ((2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) - (Real.sqrt Real.pi : ℂ) * z) *
            ((((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
                (Real.pi / 2 : ℂ) * z ^ 2)))))
      = (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) *
          ((f : ℝ → ℂ) t * ((Real.sqrt Real.pi : ℂ) *
            (2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) - (Real.sqrt Real.pi : ℂ) * z)) *
            Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
              (Real.pi / 2 : ℂ) * z ^ 2)) := by ring
    _ = _ := by rw [hconst, hlin]

/-- Schwarz reflection for the `π`-scaled Bargmann transform of an a.e. real-valued signal. -/
theorem conj_bargmannTransformPi_apply {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0) (z : ℂ) :
    conj (bargmannTransformPi f z) = bargmannTransformPi f (conj z) := by
  rw [bargmannTransformPi_apply, bargmannTransformPi_apply, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  refine integral_congr_ae (hf.mono fun t ht ↦ ?_)
  have hft : starRingEnd ℂ ((f : ℝ → ℂ) t) = (f : ℝ → ℂ) t :=
    Complex.conj_eq_iff_im.mpr ht
  dsimp only
  simp only [map_mul, hft, ← Complex.exp_conj, map_sub, map_div₀, map_pow, map_ofNat,
    Complex.conj_ofReal]

private lemma deriv_conj_eq_conj_deriv {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hsym : ∀ z : ℂ, conj (G z) = G (conj z)) (z : ℂ) :
    conj (deriv G z) = deriv G (conj z) := by
  have h_emb : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx ↦ Complex.ofReal_ne_zero.mpr hx)
  have hd1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hG z).hasDerivAt).comp h_emb
  have hd2 := (hasDerivAt_iff_tendsto_slope_zero.mp (hG (conj z)).hasDerivAt).comp h_emb
  have hconj_lim : Tendsto (fun x : ℝ ↦
      conj (((x : ℂ))⁻¹ • (G (z + (x : ℂ)) - G z))) (𝓝[≠] 0) (𝓝 (conj (deriv G z))) :=
    (Complex.continuous_conj.tendsto _).comp hd1
  have heq : (fun x : ℝ ↦ conj (((x : ℂ))⁻¹ • (G (z + (x : ℂ)) - G z))) =
      fun x : ℝ ↦ ((x : ℂ))⁻¹ • (G (conj z + (x : ℂ)) - G (conj z)) := by
    funext x
    simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, Complex.conj_ofReal, hsym, map_add]
  exact tendsto_nhds_unique (hconj_lim.congr fun x ↦ congrFun heq x) hd2

/-- Schwarz reflection for all complex derivatives of `bargmannTransformPi f` when `f` is a.e.
real-valued. -/
theorem conj_iteratedDeriv_bargmannTransformPi {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0) (n : ℕ) (z : ℂ) :
    conj (iteratedDeriv n (bargmannTransformPi f : ℂ → ℂ) z) =
      iteratedDeriv n (bargmannTransformPi f : ℂ → ℂ) (conj z) := by
  have hanalytic : AnalyticOnNhd ℂ (bargmannTransformPi f : ℂ → ℂ) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_bargmannTransformPi f)
  have hcontdiff : ContDiff ℂ ⊤ (bargmannTransformPi f : ℂ → ℂ) :=
    contDiffOn_univ.mp (hanalytic.contDiffOn uniqueDiffOn_univ)
  induction n generalizing z with
  | zero => simpa using conj_bargmannTransformPi_apply hf z
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hdiff_n : Differentiable ℂ (iteratedDeriv n (bargmannTransformPi f : ℂ → ℂ)) :=
      hcontdiff.differentiable_iteratedDeriv n (by simp)
    exact deriv_conj_eq_conj_deriv hdiff_n ih z

/-- Schwarz reflection for the first derivative of `bargmannTransformPi f` when `f` is a.e.
real-valued. -/
theorem conj_deriv_bargmannTransformPi {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∀ᵐ t : ℝ, ((f : ℝ → ℂ) t).im = 0) (z : ℂ) :
    conj (deriv (bargmannTransformPi f : ℂ → ℂ) z) =
      deriv (bargmannTransformPi f : ℂ → ℂ) (conj z) := by
  simpa only [iteratedDeriv_one] using conj_iteratedDeriv_bargmannTransformPi hf 1 z

/-! ### First Two Hermite Windows and Exact Bargmann--STFT Identities -/

/-- Canonical `L²`-normalized Gaussian window `h₀(t) = 2^{1/4} exp (-π t²)` as an element of
`L²(ℝ, ℂ)`. -/
def gaussianWindowLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_two_gaussianWindow.toLp gaussianWindow

/-- Definitional unfolding of `gaussianWindowLp`. -/
theorem gaussianWindowLp_def :
    gaussianWindowLp = memLp_two_gaussianWindow.toLp gaussianWindow := by rfl

/-- Almost-everywhere representative of `gaussianWindowLp`. -/
theorem coeFn_gaussianWindowLp :
    (⇑gaussianWindowLp : ℝ → ℂ) =ᵐ[volume] gaussianWindow :=
  memLp_two_gaussianWindow.coeFn_toLp

/-- `gaussianWindowLp` has unit `L²` norm. -/
@[simp]
theorem norm_gaussianWindowLp : ‖gaussianWindowLp‖ = 1 := by
  rw [gaussianWindowLp_def, Lp.norm_toLp, eLpNorm_gaussianWindow_two, ENNReal.toReal_one]

/-- First Hermite window `h₁(t) = 2^{5/4} π t exp (-π t²)`. -/
def hermiteWindowOne (t : ℝ) : ℂ :=
  (((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.exp (-(Real.pi * (t : ℂ) ^ 2))

/-- Definitional unfolding of `hermiteWindowOne`. -/
theorem hermiteWindowOne_def (t : ℝ) :
    hermiteWindowOne t =
      (((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) := by rfl

/-- Pointwise evaluation of `hermiteWindowOne`. -/
@[simp, grind =]
theorem hermiteWindowOne_apply (t : ℝ) :
    hermiteWindowOne t =
      (((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t : ℝ) : ℂ) *
        Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) := by rfl

private lemma dilateFun_sqrt_pi_gaussianWindow (x : ℝ) :
    dilateFun (Real.sqrt Real.pi) gaussianWindow x = Complex.scaledHermiteFunction 0 x := by
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [dilateFun_apply, gaussianWindow_apply, Complex.scaledHermiteFunction_zero, ← mul_assoc]
  have hconst : (((Real.sqrt (Real.sqrt Real.pi))⁻¹ * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_neg Real.pi_pos.le, Real.div_rpow zero_le_two Real.pi_pos.le,
      div_eq_mul_inv (2 ^ ((1 : ℝ) / 4)), ← Real.rpow_neg Real.pi_pos.le, mul_comm]
    norm_num
  have hexp : -(Real.pi * (x / Real.sqrt Real.pi) ^ 2 : ℝ) = -(x ^ 2 : ℝ) := by
    rw [div_pow, hsq, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hconst, ← Complex.ofReal_neg, hexp,
    Complex.ofReal_neg, Complex.ofReal_pow]

private lemma dilateFun_sqrt_pi_hermiteWindowOne (x : ℝ) :
    dilateFun (Real.sqrt Real.pi) hermiteWindowOne x =
      (Real.sqrt Real.pi : ℂ) * Complex.scaledHermiteFunction 1 x := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [dilateFun_apply, hermiteWindowOne_apply, Complex.scaledHermiteFunction_def,
    TauCeti.hermiteFunction_one_eq]
  have hexp1 : Complex.exp (-(Real.pi * ((x / Real.sqrt Real.pi : ℝ) : ℂ) ^ 2)) =
      (Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2)) : ℝ) := by
    rw [Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 2
    rw [div_pow, hsq, mul_div_cancel₀ _ Real.pi_ne_zero, mul_pow, Real.sq_sqrt zero_le_two,
      mul_div_cancel_left₀ _ two_ne_zero]
  rw [hexp1]
  have hr : (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
      ((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * (x / Real.sqrt Real.pi)) =
      Real.sqrt Real.pi * (Real.sqrt (Real.sqrt 2) *
        (Real.sqrt 2 * (Real.sqrt 2 * x) / Real.sqrt (Real.sqrt Real.pi))) := by
    have h2_eq : (2 : ℝ) ^ (5 / 4 : ℝ) = Real.sqrt (Real.sqrt 2) * 2 := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add_one zero_lt_two.ne']
      norm_num
    have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hpi_mul : 2 * Real.pi = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
      rw [Real.mul_self_sqrt Real.pi_pos.le]
    rw [h2_eq, div_eq_mul_inv, div_eq_mul_inv]
    calc (Real.sqrt (Real.sqrt Real.pi))⁻¹ *
          (Real.sqrt (Real.sqrt 2) * 2 * Real.pi * (x * (Real.sqrt Real.pi)⁻¹))
        = (Real.sqrt (Real.sqrt Real.pi))⁻¹ * (Real.sqrt (Real.sqrt 2) *
            (2 * Real.pi) * (x * (Real.sqrt Real.pi)⁻¹)) := by ring
      _ = (Real.sqrt (Real.sqrt Real.pi))⁻¹ * (Real.sqrt (Real.sqrt 2) *
            (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) * (x * (Real.sqrt Real.pi)⁻¹)) := by
          rw [hpi_mul]
      _ = (Real.sqrt (Real.sqrt Real.pi))⁻¹ * (Real.sqrt (Real.sqrt 2) * 2 *
            Real.sqrt Real.pi * x * (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹)) := by ring
      _ = (Real.sqrt (Real.sqrt Real.pi))⁻¹ * (Real.sqrt (Real.sqrt 2) * 2 *
            Real.sqrt Real.pi * x * 1) := by rw [mul_inv_cancel₀ hs_pos.ne']
      _ = Real.sqrt Real.pi * (Real.sqrt (Real.sqrt 2) *
            ((Real.sqrt 2 * (Real.sqrt 2 * x)) * (Real.sqrt (Real.sqrt Real.pi))⁻¹)) := by
          rw [← mul_assoc (Real.sqrt 2), h2_sq]; ring
  rw [← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul, hr]
  push_cast
  ring

/-- Continuity of `hermiteWindowOne`. -/
@[fun_prop]
theorem continuous_hermiteWindowOne : Continuous hermiteWindowOne := by
  change Continuous fun t : ℝ ↦
    (((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * t : ℝ) : ℂ) * Complex.exp (-(Real.pi * (t : ℂ) ^ 2))
  fun_prop

/-- `hermiteWindowOne` is Lebesgue integrable on `ℝ`. -/
theorem integrable_hermiteWindowOne : Integrable hermiteWindowOne (volume : Measure ℝ) := by
  have heq : hermiteWindowOne =
      fun t : ℝ ↦ ((Real.sqrt (Real.sqrt Real.pi) * Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.scaledHermiteFunction 1 (Real.sqrt Real.pi * t) := by
    funext t
    have h1 := congrArg (fun z : ℂ ↦ (Real.sqrt (Real.sqrt Real.pi) : ℂ) * z)
      (dilateFun_sqrt_pi_hermiteWindowOne (Real.sqrt Real.pi * t))
    have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hss_ne : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
    rw [dilateFun_apply, mul_div_cancel_left₀ t hs_pos.ne', ← mul_assoc, mul_inv_cancel₀ hss_ne,
      one_mul] at h1
    rw [h1]
    push_cast
    ring
  rw [heq]
  exact ((Complex.integrable_scaledHermiteFunction 1).comp_mul_left'
    (Real.sqrt_pos.mpr Real.pi_pos).ne').const_mul _

/-- `hermiteWindowOne` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_hermiteWindowOne : MemLp hermiteWindowOne 2 (volume : Measure ℝ) := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : MemLp (fun x : ℝ ↦ (Real.sqrt Real.pi : ℂ) * Complex.scaledHermiteFunction 1 x) 2
      (volume : Measure ℝ) :=
    (Complex.memLp_two_scaledHermiteFunction 1).const_mul (Real.sqrt Real.pi : ℂ)
  have h2 : MemLp (dilateFun (Real.sqrt Real.pi)⁻¹
      (fun x : ℝ ↦ (Real.sqrt Real.pi : ℂ) * Complex.scaledHermiteFunction 1 x)) 2
      (volume : Measure ℝ) := by
    have hae : (⇑(dilateLp (Real.sqrt Real.pi)⁻¹ (inv_pos.mpr hs_pos)
        (h1.toLp _)) : ℝ → ℂ) =ᵐ[volume]
        dilateFun (Real.sqrt Real.pi)⁻¹
          (fun x : ℝ ↦ (Real.sqrt Real.pi : ℂ) * Complex.scaledHermiteFunction 1 x) :=
      coeFn_dilateLp_toLp (inv_pos.mpr hs_pos) h1
    exact (Lp.memLp _).ae_eq hae
  refine h2.ae_eq (.of_forall fun t ↦ ?_)
  have hfun : (fun x : ℝ ↦ (Real.sqrt Real.pi : ℂ) * Complex.scaledHermiteFunction 1 x) =
      dilateFun (Real.sqrt Real.pi) hermiteWindowOne :=
    funext fun x ↦ (dilateFun_sqrt_pi_hermiteWindowOne x).symm
  rw [hfun, dilateFun_inv_comp hs_pos]

/-- First Hermite window `h₁(t) = 2^{5/4} π t exp (-π t²)` as an element of `L²(ℝ, ℂ)`. -/
def hermiteWindowOneLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_two_hermiteWindowOne.toLp hermiteWindowOne

/-- Definitional unfolding of `hermiteWindowOneLp`. -/
theorem hermiteWindowOneLp_def :
    hermiteWindowOneLp = memLp_two_hermiteWindowOne.toLp hermiteWindowOne := by rfl

/-- Almost-everywhere representative of `hermiteWindowOneLp`. -/
theorem coeFn_hermiteWindowOneLp :
    (⇑hermiteWindowOneLp : ℝ → ℂ) =ᵐ[volume] hermiteWindowOne :=
  memLp_two_hermiteWindowOne.coeFn_toLp

private lemma dilateLp_sqrt_pi_gaussianWindowLp :
    dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos) gaussianWindowLp =
      Complex.scaledHermiteHilbertBasis 0 := by
  apply Lp.ext
  filter_upwards [coeFn_dilateLp_toLp (Real.sqrt_pos.mpr Real.pi_pos) memLp_two_gaussianWindow,
    Complex.coeFn_scaledHermiteHilbertBasis 0] with x hx1 hx2
  rw [gaussianWindowLp_def, hx1, hx2, dilateFun_sqrt_pi_gaussianWindow]

private lemma dilateLp_sqrt_pi_hermiteWindowOneLp :
    dilateLp (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos) hermiteWindowOneLp =
      (Real.sqrt Real.pi : ℂ) • Complex.scaledHermiteHilbertBasis 1 := by
  apply Lp.ext
  filter_upwards [coeFn_dilateLp_toLp (Real.sqrt_pos.mpr Real.pi_pos) memLp_two_hermiteWindowOne,
    Lp.coeFn_smul (Real.sqrt Real.pi : ℂ) (Complex.scaledHermiteHilbertBasis 1),
    Complex.coeFn_scaledHermiteHilbertBasis 1] with x hx1 hx2 hx3
  rw [hermiteWindowOneLp_def, hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3,
    dilateFun_sqrt_pi_hermiteWindowOne]

/-- Exact `L²` norm of `hermiteWindowOneLp`: `‖hermiteWindowOneLp‖ = √π`. -/
@[simp]
theorem norm_hermiteWindowOneLp : ‖hermiteWindowOneLp‖ = Real.sqrt Real.pi := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [← (dilateLp (Real.sqrt Real.pi) hs_pos).norm_map, dilateLp_sqrt_pi_hermiteWindowOneLp,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
    Complex.scaledHermiteHilbertBasis.orthonormal.norm_eq_one, mul_one]

/-- Exact squared `L²` norm of `hermiteWindowOneLp`: `‖hermiteWindowOneLp‖ ^ 2 = π`. -/
theorem norm_hermiteWindowOneLp_sq : ‖hermiteWindowOneLp‖ ^ 2 = Real.pi := by
  rw [norm_hermiteWindowOneLp, Real.sq_sqrt Real.pi_pos.le]

/-- Nonvanishing witness: `gaussianWindowLp ≠ 0`. -/
theorem gaussianWindowLp_ne_zero : gaussianWindowLp ≠ 0 := by
  intro h
  have h1 := norm_gaussianWindowLp
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Nonvanishing witness: `hermiteWindowOneLp ≠ 0`. -/
theorem hermiteWindowOneLp_ne_zero : hermiteWindowOneLp ≠ 0 := by
  intro h
  have h1 := norm_hermiteWindowOneLp_sq
  rw [h, norm_zero, sq, zero_mul] at h1
  exact Real.pi_ne_zero h1.symm

/-- Orthogonality of the first two Hermite windows in `L²(ℝ, ℂ)`. -/
theorem inner_gaussianWindowLp_hermiteWindowOneLp :
    ⟪gaussianWindowLp, hermiteWindowOneLp⟫_ℂ = 0 := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [← (dilateLp (Real.sqrt Real.pi) hs_pos).inner_map_map,
    dilateLp_sqrt_pi_gaussianWindowLp, dilateLp_sqrt_pi_hermiteWindowOneLp,
    inner_smul_right, Complex.scaledHermiteHilbertBasis.orthonormal.inner_eq_zero (by norm_num),
    mul_zero]

/-- Modulation--Gaussian factor `η(z) = exp (-π i x y + (π / 2) |z|²)` linking the Hermite STFT
to the `π`-scaled Bargmann transform. -/
def bargmannEta (z : ℂ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
    (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ))

/-- Definitional unfolding of `bargmannEta`. -/
theorem bargmannEta_def (z : ℂ) :
    bargmannEta z = Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
      (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) := by rfl

/-- Pointwise evaluation of `bargmannEta`. -/
@[simp, grind =]
theorem bargmannEta_apply (z : ℂ) :
    bargmannEta z = Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
      (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) := by rfl

/-- Nonvanishing of `bargmannEta z`. -/
theorem bargmannEta_ne_zero (z : ℂ) : bargmannEta z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Exact modulus `‖bargmannEta z‖ = exp ((π / 2) * ‖z‖²)`. -/
theorem norm_bargmannEta (z : ℂ) :
    ‖bargmannEta z‖ = Real.exp (Real.pi / 2 * ‖z‖ ^ 2) := by
  rw [bargmannEta_apply, Complex.norm_exp, ← Complex.ofReal_pow]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma star_hermiteWindowOne (t : ℝ) : star (hermiteWindowOne t) = hermiteWindowOne t := by
  rw [hermiteWindowOne_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]

private lemma bargmann_exponent_identity (t : ℝ) (z : ℂ) :
    -(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2 +
      (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) +
      (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
        (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) =
      2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hnorm : (‖z‖ ^ 2 : ℂ) = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
    push_cast
    ring
  rw [hnorm]
  conv_rhs => rw [hz]
  push_cast
  linear_combination (Real.pi / 2 : ℂ) * (z.im : ℂ) ^ 2 * Complex.I_sq

/-- Exact Bargmann--STFT identity for the Gaussian window `h₀`:
`V_{h₀} f (x, -y) * η(z) = B_π f (z)` for `z = x + i y`. -/
theorem stft_gaussianWindowLp_mul_bargmannEta (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    stft gaussianWindowLp f z.re (-z.im) * bargmannEta z = bargmannTransformPi f z := by
  rw [stft_eq_integral, bargmannTransformPi_apply,
    ← integral_mul_const (bargmannEta z) _, ← integral_const_mul, bargmannEta_apply]
  have hg_sub : (fun t : ℝ ↦ (gaussianWindowLp : ℝ → ℂ) (t - z.re)) =ᵐ[volume]
      fun t : ℝ ↦ gaussianWindow (t - z.re) :=
    (measurePreserving_sub_right (volume : Measure ℝ) z.re).quasiMeasurePreserving.ae_eq_comp
      coeFn_gaussianWindowLp
  refine integral_congr_ae ?_
  filter_upwards [hg_sub] with t ht
  rw [ht, star_gaussianWindow, gaussianWindow_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    ← neg_mul (Real.pi : ℂ)]
  calc (f : ℝ → ℂ) t * ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
          (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ))
      = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((f : ℝ → ℂ) t *
          (Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
              (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)))) := by ring
    _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, bargmann_exponent_identity]

private lemma integrable_bargmannPi_integrand (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Integrable (fun t : ℝ ↦ (f : ℝ → ℂ) t * Complex.exp (2 * Real.pi * (t : ℂ) * z -
      Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2)) volume := by
  have hg_sub : (fun t : ℝ ↦ (gaussianWindowLp : ℝ → ℂ) (t - z.re)) =ᵐ[volume]
      fun t : ℝ ↦ gaussianWindow (t - z.re) :=
    (measurePreserving_sub_right (volume : Measure ℝ) z.re).quasiMeasurePreserving.ae_eq_comp
      coeFn_gaussianWindowLp
  have hint : Integrable (fun t : ℝ ↦ (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
      (((f : ℝ → ℂ) t * star ((timeFreqShiftLp z.re (-z.im) gaussianWindowLp : ℝ → ℂ) t)) *
        bargmannEta z)) volume :=
    ((L2.integrable_inner (timeFreqShiftLp z.re (-z.im) gaussianWindowLp) f).mul_const
      (bargmannEta z)).const_mul _
  refine hint.congr ?_
  filter_upwards [coeFn_timeFreqShiftLp z.re (-z.im) gaussianWindowLp, hg_sub] with t htf ht
  rw [htf, timeFreqShiftFun_apply, star_mul', star_exp_two_pi_I_mul, ht,
    star_gaussianWindow, gaussianWindow_apply, bargmannEta_apply, Complex.ofReal_mul,
    Complex.ofReal_pow, ← neg_mul (Real.pi : ℂ)]
  have h2_ne : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
        ((f : ℝ → ℂ) t * (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2))) *
          Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
            (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)))
      = ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
          ((f : ℝ → ℂ) t * (Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
              (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)))) := by ring
    _ = _ := by
        rw [inv_mul_cancel₀ h2_ne, one_mul, ← Complex.exp_add, ← Complex.exp_add,
          bargmann_exponent_identity]

private lemma integrable_deriv_bargmannPi_integrand (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    Integrable (fun t : ℝ ↦ (f : ℝ → ℂ) t * (2 * Real.pi * (t : ℂ) - Real.pi * z) *
      Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
        (Real.pi / 2 : ℂ) * z ^ 2)) volume := by
  have hh_sub : (fun t : ℝ ↦ (hermiteWindowOneLp : ℝ → ℂ) (t - z.re)) =ᵐ[volume]
      fun t : ℝ ↦ hermiteWindowOne (t - z.re) :=
    (measurePreserving_sub_right (volume : Measure ℝ) z.re).quasiMeasurePreserving.ae_eq_comp
      coeFn_hermiteWindowOneLp
  have h1 : Integrable (fun t : ℝ ↦ (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
      (((f : ℝ → ℂ) t * star ((timeFreqShiftLp z.re (-z.im) hermiteWindowOneLp : ℝ → ℂ) t)) *
        bargmannEta z)) volume :=
    ((L2.integrable_inner (timeFreqShiftLp z.re (-z.im) hermiteWindowOneLp) f).mul_const
      (bargmannEta z)).const_mul _
  have h2 := (integrable_bargmannPi_integrand f z).const_mul (Real.pi * conj z)
  refine (h1.add h2).congr ?_
  have h2_eq : (((2 : ℝ) ^ (5 / 4 : ℝ) : ℝ) : ℂ) = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
  have h2_ne : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hconj : z + conj z = 2 * (z.re : ℂ) := by rw [Complex.add_conj]; push_cast; rfl
  filter_upwards [coeFn_timeFreqShiftLp z.re (-z.im) hermiteWindowOneLp, hh_sub] with t htf ht
  simp only [Pi.add_apply]
  rw [htf, timeFreqShiftFun_apply, star_mul', star_exp_two_pi_I_mul, ht,
    star_hermiteWindowOne, hermiteWindowOne_apply, bargmannEta_apply, ← neg_mul (Real.pi : ℂ)]
  have hcast : (((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * (t - z.re) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) := by
    push_cast; rw [h2_eq]; ring
  rw [hcast]
  have hterm1 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ *
      ((f : ℝ → ℂ) t * (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
        ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2))) *
        Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
          (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ))) =
      (f : ℝ → ℂ) t * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) := by
    calc _ = ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
          ((f : ℝ → ℂ) t * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) *
            (Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
                (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)))) := by ring
      _ = _ := by
          rw [inv_mul_cancel₀ h2_ne, one_mul, ← Complex.exp_add, ← Complex.exp_add,
            bargmann_exponent_identity]
  rw [hterm1]
  linear_combination (Real.pi : ℂ) * (f : ℝ → ℂ) t *
    Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
      (Real.pi / 2 : ℂ) * z ^ 2) * hconj

/-- Exact Bargmann--STFT identity for the first Hermite window `h₁`:
`V_{h₁} f (x, -y) * η(z) = (B_π f)'(z) - π * conj z * B_π f (z)` for `z = x + i y`. -/
theorem stft_hermiteWindowOneLp_mul_bargmannEta (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    stft hermiteWindowOneLp f z.re (-z.im) * bargmannEta z =
      deriv (bargmannTransformPi f : ℂ → ℂ) z - Real.pi * conj z * bargmannTransformPi f z := by
  rw [stft_eq_integral, ← integral_mul_const (bargmannEta z) _,
    bargmannEta_apply, deriv_bargmannTransformPi, bargmannTransformPi_apply,
    mul_left_comm (Real.pi * conj z) (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ),
    ← mul_sub (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ),
    ← integral_const_mul (Real.pi * conj z) _,
    ← integral_sub (integrable_deriv_bargmannPi_integrand f z)
      ((integrable_bargmannPi_integrand f z).const_mul (Real.pi * conj z)),
    ← integral_const_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) _]
  have hh_sub : (fun t : ℝ ↦ (hermiteWindowOneLp : ℝ → ℂ) (t - z.re)) =ᵐ[volume]
      fun t : ℝ ↦ hermiteWindowOne (t - z.re) :=
    (measurePreserving_sub_right (volume : Measure ℝ) z.re).quasiMeasurePreserving.ae_eq_comp
      coeFn_hermiteWindowOneLp
  refine integral_congr_ae ?_
  filter_upwards [hh_sub] with t ht
  rw [ht, star_hermiteWindowOne, hermiteWindowOne_apply, ← neg_mul (Real.pi : ℂ)]
  have h2_eq : (((2 : ℝ) ^ (5 / 4 : ℝ) : ℝ) : ℂ) = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hconj : z + conj z = 2 * (z.re : ℂ) := by rw [Complex.add_conj]; push_cast; rfl
  have hcast : (((2 : ℝ) ^ (5 / 4 : ℝ) * Real.pi * (t - z.re) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) := by
    push_cast; rw [h2_eq]; ring
  rw [hcast]
  have hleft : (f : ℝ → ℂ) t *
      (((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ)))) *
        Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2)) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
      Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
        (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ((f : ℝ → ℂ) t * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)) := by
    rw [← bargmann_exponent_identity]
    calc _ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ((f : ℝ → ℂ) t * (2 * Real.pi * ((t : ℂ) - (z.re : ℂ))) *
            (Complex.exp (-(Real.pi : ℂ) * ((t - z.re : ℝ) : ℂ) ^ 2) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((-z.im : ℝ) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
                (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)))) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]
  rw [hleft]
  linear_combination (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Real.pi : ℂ) * (f : ℝ → ℂ) t *
    Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
      (Real.pi / 2 : ℂ) * z ^ 2) * hconj

end Gabor
