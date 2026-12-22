module

public import PaperLib.Analysis.Fourier.DistanceSet.Basic
public import PaperLib.Analysis.Fourier.SphereFourier.Basic

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Large-Distance Realization for Positive-Density Euclidean Sets

This module proves the harmonic-analytic theorem of Bourgain (1986), Furstenberg, Katznelson, and
Weiss (1990), and Kolountzakis (2004): in every dimension $d \ge 2$, any Lebesgue measurable set
$E \subseteq \mathbb{R}^d$ of positive upper ball density
(`MeasureTheory.HasPositiveUpperBallDensity`) realizes all sufficiently large Euclidean distances
(`MeasureTheory.RealizesAllLargeDistances`).

The proof operates directly on the ball-truncated indicator function
$f_0 = \mathbf{1}_{(E - x_0) \cap B(0, R)}$ without smooth mollification:
1. **Parseval autocorrelation and spherical orthogonality**: For any measurable set $S$ of finite
   volume and shift $y \in \mathbb{R}^d$, Parseval's identity in $L^2(\mathbb{R}^d)$ yields
   $\int_{\mathbb{R}^d} \lVert \mathcal{F}\mathbf{1}_S(\xi)\rVert^2
   e^{-2\pi i \langle y, \xi\rangle} \, d\xi = \mathrm{vol}(S \cap (y + S))$. If $S \subseteq E$
   and $t \ge 0$ is omitted from `MeasureTheory.distanceSet E`, integrating $y = t\omega$ over the
   unit sphere $S^{d - 1}$ via Fubini's theorem gives
   $\int_{\mathbb{R}^d} \lVert \mathcal{F}\mathbf{1}_S(\xi)\rVert^2
   \mathrm{Re}\,\widehat{\sigma}_d(t\xi) \, d\xi = 0$.
2. **Low-frequency energy concentration**: When $S \subseteq B(0, R)$ satisfies
   $\mathrm{vol}(S) \ge c\,\mathrm{vol}(B(0, R))$, phase coherence $\cos(2\pi \langle x, \xi\rangle)
   \ge 1 / 2$ on $\xi \in B(0, 1 / (12 R))$ produces a scale-invariant lower bound
   $\int_{B(0, 1 / (12 R))} \lVert \mathcal{F}\mathbf{1}_S(\xi)\rVert^2 \, d\xi \ge
   c_1\,\mathrm{vol}(B(0, R))$ with $c_1 > 0$ depending only on $d$ and $c$.
3. **Lacunary annular pigeonhole**: Stationary-phase decay of `MeasureTheory.sphereMeasureFourier`
   in dimension $d \ge 2$ (`MeasureTheory.exists_norm_sphereMeasureFourier_le`) forces each omitted
   distance $t_j$ at scale $1 / (12 R) \le \eta_0 / t_j$ to deposit at least
   $(c_1 / 4)\,\mathrm{vol}(B(0, R))$ of $L^2$ Fourier energy into the frequency annulus
   $\{\xi : \eta_0 / t_j \le \lVert \xi\rVert < M_0 / t_j\}$. Choosing $N > 4 / c_1$ lacunary
   omitted distances first and then selecting a high-density ball $B(x_0, R)$ contradicts
   Plancherel's bound $\int_{\mathbb{R}^d} \lVert \mathcal{F} f_0(\xi)\rVert^2 \, d\xi \le
   \mathrm{vol}(B(0, R))$.

Combining this theorem with the $\varepsilon$-fattening density transfers from
`PaperLib.Analysis.Fourier.DistanceSet.Basic` yields large-distance realization for open ball
fattenings $\Lambda + B(0, \varepsilon)$ of uniformly discrete point sets of positive upper ball
counting density or positive uniform density. Dimension sharpness ($d \ge 2$ cannot be relaxed to
$d = 1$) is witnessed by $\mathbb{Z} + (-1/4, 1/4) \subseteq \mathbb{R}^1$ via
`MeasureTheory.not_realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth`.

## Main declarations

- **Indicator Fourier identities & low-frequency energy**:
  `MeasureTheory.integral_norm_fourier_indicator_sq_mul_exp`,
  `MeasureTheory.integral_norm_fourier_indicator_sq_mul_sphereMeasureFourier_re_eq_zero`,
  `MeasureTheory.low_freq_integral_norm_fourier_indicator_sq_ge`.
- **Large-distance theorems (`d ≥ 2`)**:
  `MeasureTheory.realizesAllLargeDistances_of_hasPositiveUpperBallDensity`,
  `MeasureTheory.realizesAllLargeDistances_add_ball_of_hasPositiveUpperBallCountingDensity`,
  `MeasureTheory.realizesAllLargeDistances_add_ball_of_hasUniformDensity`.
- **Positive & dimension-sharpness witnesses**:
  `MeasureTheory.realizesAllLargeDistances_zLatticeVec_add_ball`,
  `MeasureTheory.realizesAllLargeDistances_zLatticeVec_add_ball_one_tenth_two`,
  `MeasureTheory.realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth_three`,
  `MeasureTheory.exists_hasPositiveUpperBallDensity_not_realizesAllLargeDistances_dim_one`.

## References

* Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials*,
  arXiv:2509.05782 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Complex
open scoped ENNReal Pointwise FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### 1. Indicator Parseval Autocorrelation and Spherical Orthogonality -/

section IndicatorFourier

private lemma indicator_vadd_eq_comp_add_neg {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    (y +ᵥ S).indicator (fun _ ↦ (1 : ℂ)) =
      (S.indicator fun _ ↦ (1 : ℂ)) ∘ fun x ↦ x + -y := by
  ext x
  have hmem : x ∈ y +ᵥ S ↔ x + -y ∈ S := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  by_cases hx : x ∈ y +ᵥ S
  · simp [hx, hmem.mp hx]
  · simp [hx, mt hmem.mpr hx]

private lemma measurableSet_vadd_euclidean {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (y : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (y +ᵥ S) := by
  have hpre : y +ᵥ S = (fun x ↦ -y + x) ⁻¹' S := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  exact hpre ▸ hS.preimage (measurable_const_add (-y))

private lemma fourier_indicator_vadd {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (y ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((y +ᵥ S).indicator fun _ ↦ (1 : ℂ)) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ) *
        𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ := by
  rw [indicator_vadd_eq_comp_add_neg S y]
  have hcomp := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (EuclideanSpace ℝ (Fin d))) (S.indicator fun _ ↦ (1 : ℂ)) (-y)) ξ
  change 𝓕 (((S.indicator fun _ ↦ (1 : ℂ)) ∘ fun v ↦ v + -y)) ξ = _ at hcomp
  rw [hcomp, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  simp only [innerₗ_apply_apply, inner_neg_left]
  push_cast
  ring

private lemma complex_inner_self_mul (z w : ℂ) :
    ⟪z, w * z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) * w := by
  rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm]
  congr 1
  norm_cast

private lemma integrable_norm_fourier_indicator_sq_aux {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) :
    Integrable (fun ξ ↦ ‖𝓕 (S.indicator fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) ξ‖ ^ 2)
      volume := by
  set f₀ : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  have hf₁ : Integrable f₀ volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hS.nullMeasurableSet (1 : ℂ)
      (Or.inr hS_top))
  have hf₂ : MemLp f₀ 2 volume :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr hS_top)
  have hae := hf₁.coeFn_fourier_toLp hf₂
  have hint_c : Integrable (fun ξ ↦ ((‖𝓕 f₀ ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
    refine (L2.integrable_inner (𝓕 (hf₂.toLp f₀)) (𝓕 (hf₂.toLp f₀))).congr ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ, inner_self_eq_norm_sq_to_K]
    norm_cast
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hint_c

/-- **Parseval autocorrelation identity for set indicators**: for any measurable set `S ⊆ ℝ^d` of
finite volume and shift `y ∈ ℝ^d`, the inverse Fourier integral of `‖𝓕 (S.indicator 1)‖ ^ 2` at
`-y` equals `(volume (S ∩ (y +ᵥ S))).toReal`. -/
theorem integral_norm_fourier_indicator_sq_mul_exp {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        ((‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ) =
      ((volume (S ∩ (y +ᵥ S))).toReal : ℂ) := by
  set f₀ : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  set fy : EuclideanSpace ℝ (Fin d) → ℂ := (y +ᵥ S).indicator fun _ ↦ (1 : ℂ)
  have hSy : MeasurableSet (y +ᵥ S) := measurableSet_vadd_euclidean hS y
  have hSy_top : volume (y +ᵥ S) ≠ ⊤ := by rwa [measure_vadd]
  have hf₀_1 : Integrable f₀ volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hS.nullMeasurableSet (1 : ℂ)
      (Or.inr hS_top))
  have hfy_1 : Integrable fy volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hSy.nullMeasurableSet (1 : ℂ)
      (Or.inr hSy_top))
  have hf₀_2 : MemLp f₀ 2 volume :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr hS_top)
  have hfy_2 : MemLp fy 2 volume :=
    memLp_indicator_const 2 hSy.nullMeasurableSet (1 : ℂ) (Or.inr hSy_top)
  have hae₀ := hf₀_1.coeFn_fourier_toLp hf₀_2
  have haey := hfy_1.coeFn_fourier_toLp hfy_2
  have hint_eq : ∫ ξ, ((‖𝓕 f₀ ξ‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ) =
      ⟪𝓕 (hf₀_2.toLp f₀), 𝓕 (hfy_2.toLp fy)⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae₀, haey] with ξ hξ₀ hξy
    rw [hξ₀, hξy, fourier_indicator_vadd S y ξ, complex_inner_self_mul]
  rw [hint_eq, Lp.inner_fourier_eq]
  change ⟪indicatorConstLp 2 hS hS_top (1 : ℂ), indicatorConstLp 2 hSy hSy_top (1 : ℂ)⟫_ℂ = _
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one hS hSy hS_top hSy_top, measureReal_def]
  norm_cast

private lemma integral_norm_fourier_indicator_sq_aux {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 = (volume S).toReal := by
  have h0 := integral_norm_fourier_indicator_sq_mul_exp hS hS_top 0
  rw [zero_vadd, Set.inter_self] at h0
  have hlhs : (∫ ξ : EuclideanSpace ℝ (Fin d),
        ((‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ⟪(0 : EuclideanSpace ℝ (Fin d)), ξ⟫_ℝ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ((‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hlhs] at h0
  simp_rw [← Complex.coe_algebraMap, RCLike.algebraMap_eq_ofReal] at h0
  rw [integral_ofReal] at h0
  exact (RCLike.ofReal_inj (K := ℂ)).mp h0

private lemma norm_exp_neg_two_pi_I_mul_real (s : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma inter_smul_sphere_vadd_eq_empty {d : ℕ} {E S : Set (EuclideanSpace ℝ (Fin d))}
    (hSE : S ⊆ E) {t : ℝ} (ht : 0 ≤ t) (htE : t ∉ distanceSet E)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    S ∩ ((t • (ω : EuclideanSpace ℝ (Fin d))) +ᵥ S) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxShift⟩ ↦ htE ?_
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hxShift
  rw [mem_distanceSet_iff]
  refine ⟨x, hSE hxS, -(t • (ω : EuclideanSpace ℝ (Fin d))) + x, hSE hxShift, ?_⟩
  have hsub : x - (-(t • (ω : EuclideanSpace ℝ (Fin d))) + x) =
      t • (ω : EuclideanSpace ℝ (Fin d)) := by abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht, norm_eq_of_mem_sphere ω, mul_one]

/-- **Spherical Fourier orthogonality at omitted distances**: if `S ⊆ E` is measurable of finite
volume and `t ≥ 0` does not belong to `MeasureTheory.distanceSet E`, then
`‖𝓕 (S.indicator 1) ξ‖ ^ 2` is orthogonal to `ξ ↦ (sphereMeasureFourier d (t • ξ)).re`. -/
theorem integral_norm_fourier_indicator_sq_mul_sphereMeasureFourier_re_eq_zero {d : ℕ}
    {E S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : volume S ≠ ⊤)
    (hSE : S ⊆ E) {t : ℝ} (ht : 0 ≤ t) (htE : t ∉ distanceSet E) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 *
          (sphereMeasureFourier d (t • ξ)).re = 0 := by
  set f₀ : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hf₀_int : Integrable f₀ volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hS.nullMeasurableSet (1 : ℂ)
      (Or.inr hS_top))
  have hsq_int : Integrable (fun ξ ↦ ‖𝓕 f₀ ξ‖ ^ 2) volume :=
    integrable_norm_fourier_indicator_sq_aux hS hS_top
  have hcont_fourier : Continuous (𝓕 f₀) := hf₀_int.continuous_fourier
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ω ξ ↦ ((‖𝓕 f₀ ξ‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ⟪t • (ω : EuclideanSpace ℝ (Fin d)), ξ⟫_ℝ)
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ ((‖𝓕 f₀ p.2‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (((hcont_fourier.comp continuous_snd).norm).pow 2)
    have h2 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ ⟪t • (p.1 : EuclideanSpace ℝ (Fin d)), p.2⟫_ℝ :=
      Continuous.inner ((continuous_subtypeVal.comp continuous_fst).const_smul t) continuous_snd
    exact h1.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp h2)))
  have hF_int : Integrable (Function.uncurry F) (σ.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hsq_int).mono' hF_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ⟨ω, ξ⟩ ↦ ?_
    simp only [Function.uncurry_apply_pair, F, norm_mul, norm_exp_neg_two_pi_I_mul_real, mul_one,
      one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ ω, (∫ ξ, F ω ξ) ∂σ = 0 := by
    have hzero : ∀ ω, ∫ ξ, F ω ξ = 0 := fun ω ↦ by
      dsimp [F]
      rw [integral_norm_fourier_indicator_sq_mul_exp hS hS_top
        (t • (ω : EuclideanSpace ℝ (Fin d))),
        inter_smul_sphere_vadd_eq_empty hSE ht htE ω, measure_empty, ENNReal.toReal_zero,
        ofReal_zero]
    simp [hzero]
  have hrhs : ∫ ξ, (∫ ω, F ω ξ ∂σ) =
      ∫ ξ, (((‖𝓕 f₀ ξ‖ ^ 2 * (sphereMeasureFourier d (t • ξ)).re : ℝ) : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [F]
    rw [integral_const_mul]
    have hsph : ∫ ω, Complex.exp (-2 * Real.pi * Complex.I *
          ⟪t • (ω : EuclideanSpace ℝ (Fin d)), ξ⟫_ℝ) ∂σ =
        sphereMeasureFourier d (t • ξ) := by
      rw [sphereMeasureFourier_def]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have hinner : ⟪t • (ω : EuclideanSpace ℝ (Fin d)), ξ⟫_ℝ =
          ⟪t • ξ, (ω : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_comm, real_inner_smul_left]
      dsimp only
      rw [hinner]
    rw [hsph, ← ofReal_re_sphereMeasureFourier]
    push_cast
    rfl
  rw [hlhs, hrhs] at hswap
  simp_rw [← Complex.coe_algebraMap, RCLike.algebraMap_eq_ofReal] at hswap
  rw [integral_ofReal, ← RCLike.ofReal_zero] at hswap
  exact (RCLike.ofReal_inj (K := ℂ)).mp hswap.symm

end IndicatorFourier

/-! ### 2. Low-Frequency Phase Coherence and Energy Concentration -/

section LowFrequencyEnergy

private lemma half_le_cos_two_pi_inner_of_mem_balls {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x ξ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R)
    (hξ : ξ ∈ Metric.ball 0 (1 / (12 * R))) :
    (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) := by
  rw [Metric.mem_ball, dist_zero_right] at hx hξ
  have hcs : |⟪x, ξ⟫_ℝ| ≤ 1 / 12 := by
    calc |⟪x, ξ⟫_ℝ|
        ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
      _ ≤ R * (1 / (12 * R)) :=
          mul_le_mul hx.le hξ.le (norm_nonneg _) hR.le
      _ = 1 / 12 := by field_simp [hR.ne']
  have hang : |2 * Real.pi * ⟪x, ξ⟫_ℝ| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, hang.trans (by linarith [Real.pi_pos])⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hang

private lemma fourier_indicator_re_ge_of_mem_ball {d : ℕ} {c R : ℝ} (hR : 0 < R)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hSB : S ⊆ Metric.ball 0 R)
    (hvol : c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
      (volume S).toReal)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ Metric.ball 0 (1 / (12 * R))) :
    (c / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
      (𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ).re := by
  have hS_lt : volume S < ⊤ := (measure_mono hSB).trans_lt measure_ball_lt_top
  have hS_top : volume S ≠ ⊤ := hS_lt.ne
  have hf_eq : 𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ =
      ∫ x in S, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) := by
    rw [Real.fourier_eq', ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]
  have hcont_exp : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have hint_exp : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I))
      S volume := by
    refine IntegrableOn.of_bound hS_lt hcont_exp.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hre_eq : (𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ).re =
      ∫ x in S, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) := by
    rw [hf_eq]
    have hcomm := Complex.reCLM.integral_comp_comm hint_exp
    change Complex.reCLM (∫ x in S, _) = _
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re,
      show -2 * Real.pi * ⟪x, ξ⟫_ℝ = -(2 * Real.pi * ⟪x, ξ⟫_ℝ) by ring, Real.cos_neg]
  have hcont_cos : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const))
  have hint_cos : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)) S volume := by
    refine IntegrableOn.of_bound hS_lt hcont_cos.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hmono : ∫ _x in S, (1 / 2 : ℝ) ≤ ∫ x in S, Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) :=
    setIntegral_mono_on (integrableOn_const hS_top) hint_cos hS fun x hx ↦
      half_le_cos_two_pi_inner_of_mem_balls hR (hSB hx) hξ
  rw [setIntegral_const, measureReal_def, smul_eq_mul, ← hre_eq] at hmono
  calc (c / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
      = (c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal) * (1 / 2) := by ring
    _ ≤ (volume S).toReal * (1 / 2) := mul_le_mul_of_nonneg_right hvol (by positivity)
    _ ≤ (𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ).re := hmono

/-- **Scale-invariant low-frequency Fourier energy bound**: if a measurable set
`S ⊆ Metric.ball 0 R` (`R > 0`) has volume at least `c * vol(ball 0 R)` (`c > 0`), then the `L^2`
Fourier energy of `S.indicator 1` inside `Metric.ball 0 (1 / (12 * R))` is at least
`(c ^ 2 * vol(ball 0 1) ^ 2 / (4 * 12 ^ d)) * vol(ball 0 R)`. -/
theorem low_freq_integral_norm_fourier_indicator_sq_ge {d : ℕ} {c R : ℝ} (hc : 0 < c)
    (hR : 0 < R) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hSB : S ⊆ Metric.ball 0 R)
    (hvol : c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
      (volume S).toReal) :
    (c ^ 2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ^ 2 /
        (4 * (12 : ℝ) ^ d)) *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / (12 * R)),
      ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 := by
  set V_R : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  set ω_d : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  set r₀ : ℝ := 1 / (12 * R)
  have hr₀ : 0 < r₀ := by positivity
  have hV_R_pos : 0 < V_R := volume_toReal_ball_pos 0 hR
  have hS_top : volume S ≠ ⊤ := ((measure_mono hSB).trans_lt measure_ball_lt_top).ne
  have hsq_int : Integrable (fun ξ ↦ ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2) volume :=
    integrable_norm_fourier_indicator_sq_aux hS hS_top
  have hpt : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
      ((c / 2) * V_R) ^ 2 ≤ ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hre := fourier_indicator_re_ge_of_mem_ball hR hS hSB hvol hξ
    have hnorm : (c / 2) * V_R ≤ ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ :=
      hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact pow_le_pow_left₀ (by positivity) hnorm 2
  have hint_le : ∫ _ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀, ((c / 2) * V_R) ^ 2 ≤
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
        ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hsq_int.integrableOn
      measurableSet_ball hpt
  rw [setIntegral_const, measureReal_def, smul_eq_mul] at hint_le
  have hV_prod : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)).toReal * V_R =
      ω_d ^ 2 / (12 : ℝ) ^ d := by
    have h1 : V_R = R ^ d * ω_d := volume_toReal_ball_eq 0 hR
    have h2 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)).toReal = r₀ ^ d * ω_d :=
      volume_toReal_ball_eq 0 hr₀
    have hcancel : r₀ ^ d * R ^ d = 1 / (12 : ℝ) ^ d := by
      rw [← mul_pow, show r₀ * R = 1 / 12 by dsimp [r₀]; field_simp [hR.ne'], one_div_pow]
    calc (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)).toReal * V_R
        = r₀ ^ d * ω_d * (R ^ d * ω_d) := by rw [h1, h2]
      _ = (r₀ ^ d * R ^ d) * ω_d ^ 2 := by ring
      _ = ω_d ^ 2 / (12 : ℝ) ^ d := by rw [hcancel]; ring
  calc (c ^ 2 * ω_d ^ 2 / (4 * (12 : ℝ) ^ d)) * V_R
      = (c ^ 2 / 4) * (ω_d ^ 2 / (12 : ℝ) ^ d) * V_R := by ring
    _ = (c ^ 2 / 4) * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)).toReal * V_R) *
          V_R := by rw [← hV_prod]
    _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)).toReal *
          ((c / 2) * V_R) ^ 2 := by ring
    _ ≤ ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀,
          ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 := hint_le

end LowFrequencyEnergy

/-! ### 3. Bourgain--FKW--Kolountzakis Large-Distance Theorem in `d ≥ 2` -/

section LargeDistancesTheorem

private lemma exists_sphereMeasureFourier_re_ge_half {d : ℕ} (hd : 0 < d) :
    ∃ η₀ > 0, ∀ ζ : EuclideanSpace ℝ (Fin d),
      ‖ζ‖ < η₀ → (1 / 2 : ℝ) ≤ (sphereMeasureFourier d ζ).re := by
  have hcont : ContinuousAt (fun ζ ↦ (sphereMeasureFourier d ζ).re) 0 :=
    (Complex.continuous_re.comp (continuous_sphereMeasureFourier d)).continuousAt
  obtain ⟨η₀, hη₀, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  refine ⟨η₀, hη₀, fun ζ hζ ↦ ?_⟩
  have hdist : dist ((sphereMeasureFourier d ζ).re) ((sphereMeasureFourier d 0).re) < 1 / 2 :=
    hball (by simpa [dist_zero_right] using hζ)
  rw [sphereMeasureFourier_zero hd, Complex.one_re, Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).1]

private lemma exists_norm_sphereMeasureFourier_le_quarter {d : ℕ} (hd : 2 ≤ d)
    {η₀ c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ M₀ > η₀, ∀ ζ : EuclideanSpace ℝ (Fin d),
      M₀ ≤ ‖ζ‖ → ‖sphereMeasureFourier d ζ‖ ≤ c₁ / 4 := by
  obtain ⟨C₀, hC₀, hdecay⟩ := exists_norm_sphereMeasureFourier_le hd
  set M₀ : ℝ := max (η₀ + 1) ((4 * C₀ / c₁) ^ 2)
  refine ⟨M₀, lt_of_lt_of_le (lt_add_one η₀) (le_max_left _ _), fun ζ hζ ↦ ?_⟩
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1norm : 1 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have hexp : (1 + ‖ζ‖) ^ (-((d : ℝ) - 1) / 2) ≤ (1 + ‖ζ‖) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h1norm (by linarith)
  have hsq_le : (4 * C₀ / c₁) ^ 2 ≤ 1 + ‖ζ‖ := by
    linarith [le_max_right (η₀ + 1) ((4 * C₀ / c₁) ^ 2)]
  have hsqrt_le : 4 * C₀ / c₁ ≤ Real.sqrt (1 + ‖ζ‖) := by
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hinv : (1 + ‖ζ‖) ^ (-(1 / 2 : ℝ)) ≤ c₁ / (4 * C₀) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    calc (Real.sqrt (1 + ‖ζ‖))⁻¹
        ≤ (4 * C₀ / c₁)⁻¹ := inv_anti₀ (by positivity) hsqrt_le
      _ = c₁ / (4 * C₀) := inv_div _ _
  calc ‖sphereMeasureFourier d ζ‖
      ≤ C₀ * (1 + ‖ζ‖) ^ (-((d : ℝ) - 1) / 2) := hdecay ζ
    _ ≤ C₀ * (c₁ / (4 * C₀)) :=
        mul_le_mul_of_nonneg_left (hexp.trans hinv) hC₀.le
    _ = c₁ / 4 := by field_simp [hC₀.ne']

private lemma annular_fourier_energy_ge {d : ℕ} {R η₀ M₀ c₁ t : ℝ} (hc₁ : 0 < c₁)
    (hηM : η₀ < M₀) (ht : 0 < t) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hSB : S ⊆ Metric.ball 0 R)
    (hη₀_re : ∀ ζ : EuclideanSpace ℝ (Fin d),
      ‖ζ‖ < η₀ → (1 / 2 : ℝ) ≤ (sphereMeasureFourier d ζ).re)
    (hM₀_le : ∀ ζ : EuclideanSpace ℝ (Fin d),
      M₀ ≤ ‖ζ‖ → ‖sphereMeasureFourier d ζ‖ ≤ c₁ / 4)
    (hlow : c₁ * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / (12 * R)),
        ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2)
    (hscale : 1 / (12 * R) ≤ η₀ / t)
    (horth : ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 *
          (sphereMeasureFourier d (t • ξ)).re = 0) :
    (c₁ / 4) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M₀ / t) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η₀ / t),
        ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 := by
  set f₀ : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator fun _ ↦ (1 : ℂ)
  set V_R : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (η₀ / t)
  set B₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (M₀ / t)
  have hB₁_meas : MeasurableSet B₁ := measurableSet_ball
  have hB₂_meas : MeasurableSet B₂ := measurableSet_ball
  have hS_top : volume S ≠ ⊤ := ((measure_mono hSB).trans_lt measure_ball_lt_top).ne
  have hsq_int : Integrable (fun ξ ↦ ‖𝓕 f₀ ξ‖ ^ 2) volume :=
    integrable_norm_fourier_indicator_sq_aux hS hS_top
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ ‖𝓕 f₀ ξ‖ ^ 2 * (sphereMeasureFourier d (t • ξ)).re
  have hg_meas : AEStronglyMeasurable g volume := by
    refine hsq_int.aestronglyMeasurable.mul ?_
    exact (Complex.continuous_re.comp ((continuous_sphereMeasureFourier d).comp
      (continuous_id.const_smul t))).aestronglyMeasurable
  have hg_int : Integrable g volume := by
    refine hsq_int.mono' hg_meas (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((Complex.abs_re_le_norm _).trans (norm_sphereMeasureFourier_le_one d _))
  have hB12 : B₁ ⊆ B₂ := Metric.ball_subset_ball (div_le_div_of_nonneg_right hηM.le ht.le)
  have hsplit_compl : (∫ ξ in B₂, g ξ) + ∫ ξ in B₂ᶜ, g ξ = 0 := by
    rw [integral_add_compl hB₂_meas hg_int, horth]
  have hsplit_B₂ : ∫ ξ in B₂, g ξ = (∫ ξ in B₁, g ξ) + ∫ ξ in B₂ \ B₁, g ξ := by
    rw [← setIntegral_union disjoint_sdiff_self_right
      (hB₂_meas.diff hB₁_meas) hg_int.integrableOn hg_int.integrableOn,
      Set.union_sdiff_cancel hB12]
  have hB1_sq : c₁ * V_R ≤ ∫ ξ in B₁, ‖𝓕 f₀ ξ‖ ^ 2 :=
    hlow.trans (setIntegral_mono_set hsq_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Metric.ball_subset_ball hscale).eventuallySubset)
  have hB1_lo : (c₁ / 2) * V_R ≤ ∫ ξ in B₁, g ξ := by
    have hmono : ∫ ξ in B₁, (1 / 2 : ℝ) * ‖𝓕 f₀ ξ‖ ^ 2 ≤ ∫ ξ in B₁, g ξ := by
      refine setIntegral_mono_on (hsq_int.const_mul (1 / 2)).integrableOn hg_int.integrableOn
        hB₁_meas fun ξ hξ ↦ ?_
      have hlt : ‖t • ξ‖ < η₀ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm]
        exact (lt_div_iff₀ ht).mp (by simpa [B₁] using hξ)
      have hre := hη₀_re (t • ξ) hlt
      dsimp [g]
      calc (1 / 2 : ℝ) * ‖𝓕 f₀ ξ‖ ^ 2
          = ‖𝓕 f₀ ξ‖ ^ 2 * (1 / 2) := mul_comm _ _
        _ ≤ ‖𝓕 f₀ ξ‖ ^ 2 * (sphereMeasureFourier d (t • ξ)).re :=
            mul_le_mul_of_nonneg_left hre (sq_nonneg _)
    rw [integral_const_mul] at hmono
    calc (c₁ / 2) * V_R
        = (1 / 2) * (c₁ * V_R) := by ring
      _ ≤ (1 / 2) * ∫ ξ in B₁, ‖𝓕 f₀ ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hB1_sq (by positivity)
      _ ≤ ∫ ξ in B₁, g ξ := hmono
  have hAnn_hi : -∫ ξ in B₂ \ B₁, g ξ ≤ ∫ ξ in B₂ \ B₁, ‖𝓕 f₀ ξ‖ ^ 2 := by
    rw [← integral_neg]
    refine setIntegral_mono_on hg_int.neg.integrableOn hsq_int.integrableOn
      (hB₂_meas.diff hB₁_meas) fun ξ _ ↦ ?_
    have hre : -(sphereMeasureFourier d (t • ξ)).re ≤ 1 :=
      (neg_le_abs _).trans
        ((Complex.abs_re_le_norm _).trans (norm_sphereMeasureFourier_le_one d _))
    dsimp [g]
    calc -(‖𝓕 f₀ ξ‖ ^ 2 * (sphereMeasureFourier d (t • ξ)).re)
        = ‖𝓕 f₀ ξ‖ ^ 2 * -(sphereMeasureFourier d (t • ξ)).re := (mul_neg _ _).symm
      _ ≤ ‖𝓕 f₀ ξ‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hre (sq_nonneg _)
      _ = ‖𝓕 f₀ ξ‖ ^ 2 := mul_one _
  have hTail_hi : -∫ ξ in B₂ᶜ, g ξ ≤ (c₁ / 4) * V_R := by
    rw [← integral_neg]
    have hmono : ∫ ξ in B₂ᶜ, -g ξ ≤ ∫ ξ in B₂ᶜ, (c₁ / 4) * ‖𝓕 f₀ ξ‖ ^ 2 := by
      refine setIntegral_mono_on hg_int.neg.integrableOn (hsq_int.const_mul (c₁ / 4)).integrableOn
        hB₂_meas.compl fun ξ hξ ↦ ?_
      have hge : M₀ / t ≤ ‖ξ‖ := le_of_not_gt (by simpa [B₂] using hξ)
      have hM : M₀ ≤ ‖t • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm]
        exact (div_le_iff₀ ht).mp hge
      have hre : -(sphereMeasureFourier d (t • ξ)).re ≤ c₁ / 4 :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hM₀_le (t • ξ) hM))
      dsimp [g]
      calc -(‖𝓕 f₀ ξ‖ ^ 2 * (sphereMeasureFourier d (t • ξ)).re)
          = -(sphereMeasureFourier d (t • ξ)).re * ‖𝓕 f₀ ξ‖ ^ 2 := by ring
        _ ≤ (c₁ / 4) * ‖𝓕 f₀ ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hre (sq_nonneg _)
    have htot : ∫ ξ in B₂ᶜ, ‖𝓕 f₀ ξ‖ ^ 2 ≤ V_R :=
      (setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
        ((integral_norm_fourier_indicator_sq_aux hS hS_top).le.trans
          (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hSB)))
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left htot (by positivity))
  calc (c₁ / 4) * V_R
      = (c₁ / 2) * V_R - (c₁ / 4) * V_R := by ring
    _ ≤ (∫ ξ in B₁, g ξ) - (-∫ ξ in B₂ᶜ, g ξ) := sub_le_sub hB1_lo hTail_hi
    _ = -∫ ξ in B₂ \ B₁, g ξ := by
        have hsum : (∫ ξ in B₁, g ξ) + (∫ ξ in B₂ \ B₁, g ξ) + ∫ ξ in B₂ᶜ, g ξ = 0 := by
          rw [← hsplit_B₂, hsplit_compl]
        linarith
    _ ≤ ∫ ξ in B₂ \ B₁, ‖𝓕 f₀ ξ‖ ^ 2 := hAnn_hi

private lemma pairwiseDisjoint_lacunary_annuli {d : ℕ} {η₀ M₀ : ℝ} (hη₀ : 0 < η₀)
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_mono : StrictMono t)
    (ht_lac : ∀ k, (M₀ / η₀) * t k < t (k + 1)) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun k ↦
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M₀ / t k) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η₀ / t k) := by
  have aux : ∀ {i j : ℕ}, i < j → Disjoint
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M₀ / t i) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η₀ / t i))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M₀ / t j) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η₀ / t j)) := fun {i j} hij ↦ by
    have hstep : (M₀ / η₀) * t i < t j :=
      (ht_lac i).trans_le (ht_mono.monotone (Nat.succ_le_of_lt hij))
    have hrad : M₀ / t j < η₀ / t i := by
      rw [div_lt_div_iff₀ (ht_pos j) (ht_pos i)]
      calc M₀ * t i = η₀ * ((M₀ / η₀) * t i) := by field_simp [hη₀.ne']
        _ < η₀ * t j := mul_lt_mul_of_pos_left hstep hη₀
    refine Set.disjoint_left.mpr fun ξ hξi hξj ↦ hξi.2 ?_
    exact Metric.ball_subset_ball hrad.le hξj.1
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux hlt
  · exact (aux hgt).symm

/-- **Bourgain--Furstenberg--Katznelson--Weiss--Kolountzakis theorem**: in dimension `d ≥ 2`,
every Lebesgue measurable set `E ⊆ ℝ^d` of positive upper ball density realizes all sufficiently
large Euclidean distances. -/
theorem realizesAllLargeDistances_of_hasPositiveUpperBallDensity {d : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE : HasPositiveUpperBallDensity E) :
    RealizesAllLargeDistances E := by
  by_contra hnot_real
  rw [realizesAllLargeDistances_iff] at hnot_real
  push Not at hnot_real
  obtain ⟨c, hc, hball_E⟩ := hasPositiveUpperBallDensity_iff.mp hE
  set ω_d : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_d : 0 < ω_d := volume_toReal_ball_pos 0 zero_lt_one
  set c₁ : ℝ := c ^ 2 * ω_d ^ 2 / (4 * (12 : ℝ) ^ d)
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨η₀, hη₀, hη₀_re⟩ := exists_sphereMeasureFourier_re_ge_half (by omega : 0 < d)
  obtain ⟨M₀, hηM, hM₀_le⟩ := exists_norm_sphereMeasureFourier_le_quarter hd (η₀ := η₀) hc₁
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c₁)
  let nextT (b : ℝ) : ℝ := (hnot_real b).choose
  have hnext_ge (b : ℝ) : b ≤ nextT b := (hnot_real b).choose_spec.1
  have hnext_notMem (b : ℝ) : nextT b ∉ distanceSet E := (hnot_real b).choose_spec.2
  let t : ℕ → ℝ := fun k ↦ Nat.rec (nextT 1) (fun _ prev ↦ nextT ((M₀ / η₀) * prev + 1)) k
  have ht_ge_one : ∀ k, 1 ≤ t k := by
    intro k
    induction k with
    | zero => exact hnext_ge 1
    | succ k ih =>
      have hpos_term : 0 ≤ (M₀ / η₀) * t k := by
        have hM₀_pos : 0 < M₀ := hη₀.trans hηM
        exact mul_nonneg (div_nonneg hM₀_pos.le hη₀.le) (zero_le_one.trans ih)
      exact (by linarith : 1 ≤ (M₀ / η₀) * t k + 1).trans (hnext_ge _)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ zero_lt_one.trans_le (ht_ge_one k)
  have ht_notMem : ∀ k, t k ∉ distanceSet E := fun k ↦ by
    cases k <;> exact hnext_notMem _
  have ht_lac : ∀ k, (M₀ / η₀) * t k < t (k + 1) := fun k ↦
    (lt_add_one ((M₀ / η₀) * t k)).trans_le (hnext_ge _)
  have ht_mono : StrictMono t := strictMono_nat_of_lt_succ fun k ↦ by
    have hgt1 : 1 < M₀ / η₀ := (one_lt_div hη₀).mpr hηM
    calc t k = 1 * t k := (one_mul _).symm
      _ < (M₀ / η₀) * t k := mul_lt_mul_of_pos_right hgt1 (ht_pos k)
      _ < t (k + 1) := ht_lac k
  obtain ⟨R, hR_ge, hR, x₀, hvol_x₀⟩ := hball_E (max 1 (t N / (12 * η₀)))
  set E₀ : Set (EuclideanSpace ℝ (Fin d)) := (-x₀) +ᵥ E
  set S : Set (EuclideanSpace ℝ (Fin d)) := E₀ ∩ Metric.ball 0 R
  have hE₀_meas : MeasurableSet E₀ := measurableSet_vadd_euclidean hE_meas (-x₀)
  have hS_meas : MeasurableSet S := hE₀_meas.inter measurableSet_ball
  have hS_vol : c * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤
      (volume S).toReal := by
    have himg : (-x₀) +ᵥ (E ∩ Metric.ball x₀ R) = S := by
      ext y
      simp only [S, E₀, Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg,
        vadd_eq_add, Metric.mem_ball, dist_eq_norm]
      exact ⟨fun ⟨hyE, hyB⟩ ↦ ⟨hyE, by simpa [add_sub_cancel_left] using hyB⟩,
        fun ⟨hyE, hyB⟩ ↦ ⟨hyE, by simpa [add_sub_cancel_left] using hyB⟩⟩
    rw [← himg, measure_vadd, ← Measure.addHaar_ball_center volume x₀ R]
    exact hvol_x₀
  have hlow := low_freq_integral_norm_fourier_indicator_sq_ge hc hR hS_meas
    Set.inter_subset_right hS_vol
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M₀ / t k) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (η₀ / t k)
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint A :=
    (pairwiseDisjoint_lacunary_annuli hη₀ ht_pos ht_mono ht_lac).subset (Set.subset_univ _)
  set V_R : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  have hV_R_pos : 0 < V_R := volume_toReal_ball_pos 0 hR
  have hS_top : volume S ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hsq_int : Integrable (fun ξ ↦ ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2) volume :=
    integrable_norm_fourier_indicator_sq_aux hS_meas hS_top
  have hann_ge : ∀ j ∈ Finset.range N,
      (c₁ / 4) * V_R ≤ ∫ ξ in A j, ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 := fun j hj ↦ by
    have hjN : t j ≤ t N := ht_mono.monotone (Finset.mem_range.mp hj).le
    have hR_tN : t N / (12 * η₀) ≤ R := (le_max_right _ _).trans hR_ge
    have hscale : 1 / (12 * R) ≤ η₀ / t j := by
      rw [div_le_div_iff₀ (by positivity) (ht_pos j), one_mul]
      have h1 : t N ≤ R * (12 * η₀) := (div_le_iff₀ (by positivity)).mp hR_tN
      linarith
    have horth : ∫ ξ, ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 *
          (sphereMeasureFourier d (t j • ξ)).re = 0 :=
      integral_norm_fourier_indicator_sq_mul_sphereMeasureFourier_re_eq_zero hS_meas hS_top
        Set.inter_subset_left (ht_pos j).le (by rw [distanceSet_vadd]; exact ht_notMem j)
    exact annular_fourier_energy_ge hc₁ hηM (ht_pos j) hS_meas Set.inter_subset_right
      hη₀_re hM₀_le hlow hscale horth
  have hsum_le : (N : ℝ) * ((c₁ / 4) * V_R) ≤ V_R := by
    calc (N : ℝ) * ((c₁ / 4) * V_R)
        = ∑ _j ∈ Finset.range N, (c₁ / 4) * V_R := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∫ ξ in A j, ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 :=
          Finset.sum_le_sum hann_ge
      _ = ∫ ξ in ⋃ j ∈ Finset.range N, A j, ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 :=
          (integral_biUnion_finset (Finset.range N)
            (fun _ _ ↦ measurableSet_ball.diff measurableSet_ball) hdisj
            fun _ _ ↦ hsq_int.integrableOn).symm
      _ ≤ ∫ ξ, ‖𝓕 (S.indicator fun _ ↦ (1 : ℂ)) ξ‖ ^ 2 :=
          setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = (volume S).toReal := integral_norm_fourier_indicator_sq_aux hS_meas hS_top
      _ ≤ V_R := ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  have hgt1 : 1 < (N : ℝ) * (c₁ / 4) := by
    have hN' : 4 < (N : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp hN
    linarith
  nlinarith

end LargeDistancesTheorem

/-! ### 4. Epsilon-Fattening Corollaries and Non-Vacuity Witnesses -/

section CorollariesAndWitnesses

/-- In dimension `d ≥ 2`, if `Λ ⊆ ℝ^d` has positive upper ball counting density and is
`C`-uniformly discrete, then for every `0 < ε ≤ C / 2`, the open fattening `Λ + Metric.ball 0 ε`
realizes all sufficiently large Euclidean distances. -/
theorem realizesAllLargeDistances_add_ball_of_hasPositiveUpperBallCountingDensity {d : ℕ}
    (hd : 2 ≤ d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : HasPositiveUpperBallCountingDensity Λ) {C ε : ℝ}
    (hC : IsUniformlyDiscreteWith C Λ) (hε : 0 < ε) (hεC : ε ≤ C / 2) :
    RealizesAllLargeDistances (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  realizesAllLargeDistances_of_hasPositiveUpperBallDensity hd (measurableSet_add_ball Λ ε)
    (hΛ.hasPositiveUpperBallDensity_add_ball hC hε hεC)

/-- In dimension `d ≥ 2`, if `Λ ⊆ ℝ^d` has positive uniform density `D > 0` and is `C`-uniformly
discrete, then for every `0 < ε ≤ C / 2`, the open fattening `Λ + Metric.ball 0 ε` realizes all
sufficiently large Euclidean distances. -/
theorem realizesAllLargeDistances_add_ball_of_hasUniformDensity {d : ℕ} (hd : 2 ≤ d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hΛ : HasUniformDensity Λ D) (hD : 0 < D)
    {C ε : ℝ} (hC : IsUniformlyDiscreteWith C Λ) (hε : 0 < ε) (hεC : ε ≤ C / 2) :
    RealizesAllLargeDistances (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  realizesAllLargeDistances_add_ball_of_hasPositiveUpperBallCountingDensity hd
    (hΛ.hasPositiveUpperBallCountingDensity hD) hC hε hεC

/-- Positive witness: in every dimension `d ≥ 2` and for every fattening radius `0 < ε ≤ 1 / 2`,
`(Set.range zLatticeVec) + Metric.ball 0 ε` realizes all sufficiently large distances via the
Bourgain--FKW--Kolountzakis theorem. -/
theorem realizesAllLargeDistances_zLatticeVec_add_ball {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    RealizesAllLargeDistances
      (Set.range (zLatticeVec (d := d)) + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  realizesAllLargeDistances_of_hasPositiveUpperBallDensity hd
    (measurableSet_add_ball _ _)
    (hasPositiveUpperBallDensity_range_zLatticeVec_add_ball d hε hε_le)

/-- Positive witness in `d = 2` at small radius `ε = 1 / 10`:
`(Set.range zLatticeVec) + Metric.ball 0 (1 / 10)` realizes all sufficiently large distances. -/
theorem realizesAllLargeDistances_zLatticeVec_add_ball_one_tenth_two :
    RealizesAllLargeDistances
      (Set.range (zLatticeVec (d := 2)) +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 10)) :=
  realizesAllLargeDistances_zLatticeVec_add_ball (by decide) (by norm_num) (by norm_num)

/-- Positive witness in `d = 3` at radius `ε = 1 / 4`:
`(Set.range zLatticeVec) + Metric.ball 0 (1 / 4)` realizes all sufficiently large distances,
contrasting with `MeasureTheory.not_realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth` in
dimension `d = 1`. -/
theorem realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth_three :
    RealizesAllLargeDistances
      (Set.range (zLatticeVec (d := 3)) +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4)) :=
  realizesAllLargeDistances_zLatticeVec_add_ball (by decide) (by norm_num) (by norm_num)

/-- Dimension-sharpness witness (`d = 1`): there exists a Borel measurable subset of
`EuclideanSpace ℝ (Fin 1)` with positive upper ball Lebesgue density that fails to realize all
sufficiently large distances, witnessed by `(Set.range zLatticeVec) + Metric.ball 0 (1 / 4)` via
`MeasureTheory.not_realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth`. -/
theorem exists_hasPositiveUpperBallDensity_not_realizesAllLargeDistances_dim_one :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)),
      MeasurableSet E ∧ HasPositiveUpperBallDensity E ∧ ¬ RealizesAllLargeDistances E :=
  ⟨Set.range (zLatticeVec (d := 1)) + Metric.ball 0 (1 / 4),
    measurableSet_add_ball _ _,
    hasPositiveUpperBallDensity_range_zLatticeVec_add_ball_one_fourth 1,
    not_realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth⟩

end CorollariesAndWitnesses

end MeasureTheory

end
