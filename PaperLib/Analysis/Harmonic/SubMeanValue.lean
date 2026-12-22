module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup

import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Fefferman–Stein $L^p$ Sub-Mean-Value Inequality and Radial Polar Disintegration

Let $E$ be a finite-dimensional real inner product space and $F$ be a real normed vector space.
This module develops two potential-theoretic and measure-theoretic tools for harmonic maps
$u : E \to F$:

1. **Fefferman–Stein / Hardy–Littlewood $L^p$ sub-mean-value inequality ($0 < p < \infty$)**:
   across the full exponent range $0 < p < \infty$, including the non-convex sub-linear regime
   $0 < p < 1$ where $x \mapsto \|u(x)\|^p$ need not be subharmonic, $\|u(x_0)\|^p$ is bounded by
   an explicit dimensional-exponent multiple of the ball average of $\|u\|^p$.
2. **Orthogonal-invariant Borel measures, spherical disintegration, and radial harmonic mean-value
   identities**: any Borel measure invariant under linear isometries of $E$ disintegrates into its
   radial pushforward along the norm coupled with uniform spherical averages on concentric spheres,
   forcing every integrable entire harmonic map to integrate to $\mu(E) \bullet u(0)$ and every
   radially weighted entire harmonic map to integrate to $(\int_E w(\|x\|)\,\mathrm{d}\mu(x))
   \bullet u(0)$.

## Main declarations

* `InnerProductSpace.harmonicLpSubMeanConst`: explicit constant for the $L^p$ sub-mean-value
  inequality on $d$-dimensional inner product spaces ($1$ for $1 \le p$, $2^{d/p + d}$ for $p < 1$).
* `InnerProductSpace.HarmonicOnNhd.norm_rpow_le_inv_measureReal_mul_setIntegral_ball`,
  `InnerProductSpace.HarmonicOnNhd.norm_rpow_le_inv_measureReal_mul_setIntegral_ball_of_closedBall`,
  `InnerProductSpace.HarmonicOnNhd.norm_rpow_le_div_pow_finrank_mul_setIntegral_ball`:
  Fefferman–Stein / Hardy–Littlewood $L^p$ ($0 < p < \infty$) sub-mean-value inequalities on open
  balls, closed balls, and with explicit radius-power scaling.
* `MeasureTheory.IsOrthogonalInvariantMeasure`: Borel measures on $E$ invariant under all linear
  isometries $U : E \simeq_{\mathrm{li}} E$, closed under scalar multiplication, radial set
  restriction, radial density weighting, point mass at the origin, and additive Haar measures.
* `MeasureTheory.IsOrthogonalInvariantMeasure.lintegral_eq_lintegral_map_norm_laverage_toSphere`,
  `MeasureTheory.IsOrthogonalInvariantMeasure.integral_eq_integral_map_norm_average_toSphere`:
  polar / spherical disintegration of s-finite orthogonal-invariant Borel measures on nontrivial
  inner product spaces.
* `InnerProductSpace.HarmonicOnNhd`:
  `integral_eq_measureReal_univ_smul_zero_of_isOrthogonalInvariantMeasure` and
  `integral_radial_smul_eq_of_isOrthogonalInvariantMeasure` (radial harmonic mean-value identities
  for finite and radially weighted orthogonal-invariant measures across all finite dimensions).
* `InnerProductSpace.harmonicOnNhd_eval_zero_fin2`,
  `InnerProductSpace.norm_rpow_eval_zero_le_setIntegral_ball_fin2`,
  `InnerProductSpace.integral_exp_neg_norm_sq_mul_eval_zero_fin2`,
  `MeasureTheory.not_isOrthogonalInvariantMeasure_dirac_single_fin2`,
  `InnerProductSpace.integral_dirac_single_eval_zero_ne_fin2`: planar positive and negative
  witnesses confirming domain inhabitation and sharpness of orthogonal invariance.

## Source correspondence

* `subsec:harmonic-submean-radial` — module overview.
* `def:harmonic-lp-submean-const` — `InnerProductSpace.harmonicLpSubMeanConst`,
  `InnerProductSpace.harmonicLpSubMeanConst_def`,
  `InnerProductSpace.harmonicLpSubMeanConst_of_one_le`,
  `InnerProductSpace.harmonicLpSubMeanConst_of_lt_one`,
  `InnerProductSpace.harmonicLpSubMeanConst_pos`.
* `thm:harmonic-fefferman-stein-submean` —
  `InnerProductSpace.HarmonicOnNhd.norm_rpow_le_inv_measureReal_mul_setIntegral_ball`,
  `InnerProductSpace.HarmonicOnNhd.norm_rpow_le_inv_measureReal_mul_setIntegral_ball_of_closedBall`,
  `InnerProductSpace.HarmonicOnNhd.norm_rpow_le_div_pow_finrank_mul_setIntegral_ball`.
* `def:harmonic-orthogonal-invariant-measure` — `MeasureTheory.IsOrthogonalInvariantMeasure`,
  `MeasureTheory.isOrthogonalInvariantMeasure_def`,
  `MeasureTheory.isOrthogonalInvariantMeasure_iff`,
  `MeasureTheory.IsOrthogonalInvariantMeasure.smul`,
  `MeasureTheory.IsOrthogonalInvariantMeasure.restrict_preimage_norm`,
  `MeasureTheory.IsOrthogonalInvariantMeasure.withDensity_norm`,
  `MeasureTheory.isOrthogonalInvariantMeasure_dirac_zero`,
  `MeasureTheory.isOrthogonalInvariantMeasure_of_isAddHaarMeasure`.
* `thm:harmonic-polar-disintegration` —
  `MeasureTheory.IsOrthogonalInvariantMeasure.lintegral_eq_lintegral_map_norm_laverage_toSphere`,
  `MeasureTheory.IsOrthogonalInvariantMeasure.integral_eq_integral_map_norm_average_toSphere`.
* `thm:harmonic-radial-mean-value` — `InnerProductSpace.HarmonicOnNhd` declarations
  `integral_eq_measureReal_univ_smul_zero_of_isOrthogonalInvariantMeasure` and
  `integral_radial_smul_eq_of_isOrthogonalInvariantMeasure`.
* `prop:harmonic-submean-radial-witnesses` —
  `InnerProductSpace.harmonicOnNhd_eval_zero_fin2`,
  `InnerProductSpace.norm_rpow_eval_zero_le_setIntegral_ball_fin2`,
  `InnerProductSpace.integral_exp_neg_norm_sq_mul_eval_zero_fin2`,
  `MeasureTheory.not_isOrthogonalInvariantMeasure_dirac_single_fin2`,
  `InnerProductSpace.integral_dirac_single_eval_zero_ne_fin2`.

## References

* Vladan Jaguzović, Đorđije Vujadinović, *Toeplitz operators on pluriharmonic Fock spaces*,
  arXiv:2605.23256 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology Laplacian
open scoped ENNReal NNReal Pointwise

namespace InnerProductSpace

/-! ### 1. Fefferman–Stein $L^p$ Sub-Mean-Value Inequality ($0 < p < \infty$) -/

section SubMeanValue

/-- Explicit constant in the Fefferman–Stein $L^p$ sub-mean-value inequality for harmonic maps on a
$d$-dimensional real inner product space: equal to $1$ in the convex regime $1 \le p$ and
$2^{d / p + d}$ in the sub-convex regime $p < 1$. -/
def harmonicLpSubMeanConst (d : ℕ) (p : ℝ) : ℝ :=
  if 1 ≤ p then 1 else (2 : ℝ) ^ ((d : ℝ) / p + d)

/-- Explicit defining formula for `harmonicLpSubMeanConst`. -/
theorem harmonicLpSubMeanConst_def (d : ℕ) (p : ℝ) :
    harmonicLpSubMeanConst d p = if 1 ≤ p then 1 else (2 : ℝ) ^ ((d : ℝ) / p + d) := by
  rw [harmonicLpSubMeanConst]

@[simp, grind =]
theorem harmonicLpSubMeanConst_of_one_le (d : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    harmonicLpSubMeanConst d p = 1 := by simp [harmonicLpSubMeanConst, hp]

@[simp, grind =]
theorem harmonicLpSubMeanConst_of_lt_one (d : ℕ) {p : ℝ} (hp : p < 1) :
    harmonicLpSubMeanConst d p = (2 : ℝ) ^ ((d : ℝ) / p + d) := by
  simp [harmonicLpSubMeanConst, hp.not_ge]

/-- The Fefferman–Stein $L^p$ sub-mean-value constant is strictly positive for every dimension $d$
and every exponent $p$. -/
theorem harmonicLpSubMeanConst_pos (d : ℕ) (p : ℝ) : 0 < harmonicLpSubMeanConst d p := by
  rw [harmonicLpSubMeanConst_def]; split_ifs; · exact one_pos
  positivity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convex range $1 \le p$: Jensen's inequality applied on interior balls $B(x_0, r)$ ($r < R$)
followed by taking the limit $r \to R^-$ yields the sharp constant $1$. -/
private lemma norm_rpow_le_of_one_le {u : E → F} {x₀ : E} {R p : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hi : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (ball x₀ R) μ)
    (hp : 1 ≤ p) (hR : 0 < R) :
    ‖u x₀‖ ^ p ≤ (μ.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
  have hVR : 0 < μ.real (ball x₀ R) := measureReal_ball_pos μ x₀ hR
  rcases subsingleton_or_nontrivial E with hE | hE
  · have heq : ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ = μ.real (ball x₀ R) * ‖u x₀‖ ^ p := by
      rw [setIntegral_congr_fun measurableSet_ball (g := fun _ ↦ ‖u x₀‖ ^ p)
        fun x _ ↦ by rw [Subsingleton.elim x x₀], setIntegral_const, smul_eq_mul]
    rw [heq, inv_mul_cancel_left₀ hVR.ne']
  have hint_r (r : ℝ) (hr0 : 0 < r) (hrR : r < R) :
      μ.real (ball x₀ r) * ‖u x₀‖ ^ p ≤ ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
    have hsub : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball hrR
    have hcont : ContinuousOn u (closedBall x₀ r) := hu.continuousOn.mono hsub
    have hu_int_cb : IntegrableOn u (closedBall x₀ r) μ :=
      hcont.integrableOn_compact (isCompact_closedBall x₀ r)
    have hu_int : IntegrableOn u (ball x₀ r) μ := hu_int_cb.mono_set ball_subset_closedBall
    have hup_int : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (ball x₀ r) μ :=
      hi.mono_set (ball_subset_ball hrR.le)
    have h1 : ‖u x₀‖ ≤ ⨍ x in ball x₀ r, ‖u x‖ ∂μ := by
      rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center μ x₀ r]
      have hcb := (hu.mono hsub).norm_le_inv_measureReal_mul_integral_norm hu_int_cb hr0 subset_rfl
      have hae : (closedBall x₀ r : Set E) =ᵐ[μ] ball x₀ r := by
        have hdiff1 : μ (closedBall x₀ r \ ball x₀ r) = 0 := by
          rw [closedBall_sdiff_ball]
          exact Measure.addHaar_sphere μ x₀ r
        have hdiff2 : μ (ball x₀ r \ closedBall x₀ r) = 0 := by
          rw [sdiff_eq_empty.mpr ball_subset_closedBall]
          exact measure_empty
        exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩
      rwa [setIntegral_congr_set hae] at hcb
    have h0r : μ (ball x₀ r) ≠ 0 := (measure_ball_pos μ x₀ hr0).ne'
    have htr : μ (ball x₀ r) ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
    have hjensen : (⨍ x in ball x₀ r, ‖u x‖ ∂μ) ^ p ≤ ⨍ x in ball x₀ r, ‖u x‖ ^ p ∂μ :=
      (convexOn_rpow hp).map_set_average_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr
        (zero_le_one.trans hp)) isClosed_Ici h0r htr
        (ae_of_all _ fun x ↦ norm_nonneg (u x)) hu_int.norm hup_int
    have hrpow : ‖u x₀‖ ^ p ≤ ⨍ x in ball x₀ r, ‖u x‖ ^ p ∂μ :=
      (Real.rpow_le_rpow (norm_nonneg _) h1 (zero_le_one.trans hp)).trans hjensen
    have hVr : 0 < μ.real (ball x₀ r) := measureReal_ball_pos μ x₀ hr0
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hVr] at hrpow
    exact hrpow.trans (setIntegral_mono_set hi
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ball_subset_ball hrR.le).eventuallySubset)
  have htend : Tendsto (fun r : ℝ ↦ (r ^ finrank ℝ E * μ.real (ball (0 : E) 1)) * ‖u x₀‖ ^ p)
      (𝓝[<] R) (𝓝 (μ.real (ball x₀ R) * ‖u x₀‖ ^ p)) := by
    rw [μ.addHaar_real_ball_of_pos x₀ hR]
    exact (((continuous_pow (finrank ℝ E)).mul continuous_const).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : μ.real (ball x₀ R) * ‖u x₀‖ ^ p ≤ ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    rw [← μ.addHaar_real_ball_of_pos x₀ hr.1]
    exact hint_r r hr.1 hr.2
  rwa [le_inv_mul_iff₀ hVR]

/-- Sub-convex range $0 < p < 1$: Fefferman–Stein interior weighted-supremum argument on
`closedBall x₀ (R / 2)`. -/
private lemma norm_rpow_le_of_lt_one {u : E → F} {x₀ : E} {R p : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hi : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (ball x₀ R) μ)
    (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) :
    ‖u x₀‖ ^ p ≤ (2 : ℝ) ^ ((finrank ℝ E : ℝ) / p + finrank ℝ E) *
      (μ.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
  set d := finrank ℝ E
  have hVR : 0 < μ.real (ball x₀ R) := measureReal_ball_pos μ x₀ hR
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have : Subsingleton E := finrank_zero_iff.mp hd0
    have heq : ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ = μ.real (ball x₀ R) * ‖u x₀‖ ^ p := by
      rw [setIntegral_congr_fun measurableSet_ball (g := fun _ ↦ ‖u x₀‖ ^ p)
        fun x _ ↦ by rw [Subsingleton.elim x x₀], setIntegral_const, smul_eq_mul]
    have h1 : (2 : ℝ) ^ (((0 : ℕ) : ℝ) / p + (0 : ℕ)) = 1 := by norm_num
    rw [hd0, h1, one_mul, heq, inv_mul_cancel_left₀ hVR.ne']
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hdp : 0 < (d : ℝ) / p := div_pos hd_real hp0
  set r₁ := R / 2
  have hr₁ : 0 < r₁ := half_pos hR
  have hsub₁ : closedBall x₀ r₁ ⊆ ball x₀ R := closedBall_subset_ball (half_lt_self hR)
  set Φ : E → ℝ := fun x ↦ (r₁ - dist x x₀) ^ ((d : ℝ) / p) * ‖u x‖ with hΦ_def
  have hΦ_cont : ContinuousOn Φ (closedBall x₀ r₁) := by
    refine ((continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).rpow_const
      fun x _ ↦ Or.inr hdp.le).mul (hu.continuousOn.mono hsub₁).norm
  obtain ⟨x_star, hx_star, hmax⟩ :=
    (isCompact_closedBall x₀ r₁).exists_isMaxOn ⟨x₀, mem_closedBall_self hr₁.le⟩ hΦ_cont
  have hx₀_mem : x₀ ∈ closedBall x₀ r₁ := mem_closedBall_self hr₁.le
  have hΦx₀ : Φ x₀ = r₁ ^ ((d : ℝ) / p) * ‖u x₀‖ := by simp [hΦ_def]
  have hΦx₀_nonneg : 0 ≤ Φ x₀ := by rw [hΦx₀]; positivity
  by_cases hM : Φ x_star ≤ 0
  · have hx₀_le : r₁ ^ ((d : ℝ) / p) * ‖u x₀‖ ≤ 0 := hΦx₀ ▸ (hmax hx₀_mem).trans hM
    have hux₀ : ‖u x₀‖ = 0 := by
      have hr₁_pow : 0 < r₁ ^ ((d : ℝ) / p) := Real.rpow_pos_of_pos hr₁ _
      exact le_antisymm (nonpos_of_mul_nonpos_right hx₀_le hr₁_pow) (norm_nonneg _)
    have hI_nonneg : 0 ≤ ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [hux₀, Real.zero_rpow hp0.ne']
    positivity
  push Not at hM
  have hgap_nonneg : 0 ≤ r₁ - dist x_star x₀ := sub_nonneg.mpr (mem_closedBall.mp hx_star)
  have hgap_pos : 0 < r₁ - dist x_star x₀ := by
    rcases hgap_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have hMx : Φ x_star = (r₁ - dist x_star x₀) ^ ((d : ℝ) / p) * ‖u x_star‖ := rfl
      rw [hMx, ← h0, Real.zero_rpow hdp.ne', zero_mul] at hM
      exact lt_irrefl 0 hM
    · exact hpos
  have hu_star_pos : 0 < ‖u x_star‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖u x_star‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hMx : Φ x_star = (r₁ - dist x_star x₀) ^ ((d : ℝ) / p) * ‖u x_star‖ := rfl
    rw [hMx, h0, mul_zero] at hM
    exact lt_irrefl 0 hM
  set δ := (r₁ - dist x_star x₀) / 2
  have hδ : 0 < δ := half_pos hgap_pos
  have h2δ : r₁ - dist x_star x₀ = 2 * δ := by ring
  have hΦstar : Φ x_star = (2 * δ) ^ ((d : ℝ) / p) * ‖u x_star‖ := by
    change (r₁ - dist x_star x₀) ^ ((d : ℝ) / p) * ‖u x_star‖ = _
    rw [h2δ]
  have hball_sub₁ : closedBall x_star δ ⊆ closedBall x₀ r₁ := fun y hy ↦
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hy, dist_triangle y x_star x₀])
  have hball_subR : closedBall x_star δ ⊆ ball x₀ R := hball_sub₁.trans hsub₁
  have hubound : ∀ y ∈ closedBall x_star δ,
      ‖u y‖ ≤ (2 : ℝ) ^ ((d : ℝ) / p) * ‖u x_star‖ := by
    intro y hy
    have hygap : δ ≤ r₁ - dist y x₀ := by
      linarith [mem_closedBall.mp hy, dist_triangle y x_star x₀]
    have hle1 : δ ^ ((d : ℝ) / p) * ‖u y‖ ≤ Φ y :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ.le hygap hdp.le) (norm_nonneg _)
    have hle2 : Φ y ≤ δ ^ ((d : ℝ) / p) * ((2 : ℝ) ^ ((d : ℝ) / p) * ‖u x_star‖) := by
      calc Φ y ≤ Φ x_star := hmax (hball_sub₁ hy)
        _ = (2 * δ) ^ ((d : ℝ) / p) * ‖u x_star‖ := hΦstar
        _ = δ ^ ((d : ℝ) / p) * ((2 : ℝ) ^ ((d : ℝ) / p) * ‖u x_star‖) := by
          rw [Real.mul_rpow two_pos.le hδ.le]; ring
    exact le_of_mul_le_mul_left (hle1.trans hle2) (Real.rpow_pos_of_pos hδ _)
  have hu_int_δ : IntegrableOn u (closedBall x_star δ) μ :=
    (hu.continuousOn.mono hball_subR).integrableOn_compact (isCompact_closedBall x_star δ)
  have hmean : ‖u x_star‖ ≤ (μ.real (ball (0 : E) δ))⁻¹ * ∫ y in closedBall x_star δ, ‖u y‖ ∂μ :=
    (hu.mono hball_subR).norm_le_inv_measureReal_mul_integral_norm hu_int_δ hδ subset_rfl
  set B := (2 : ℝ) ^ ((d : ℝ) / p) * ‖u x_star‖
  have hB_pos : 0 < B := by positivity
  have hpt : ∀ y ∈ closedBall x_star δ, ‖u y‖ ≤ B ^ (1 - p) * ‖u y‖ ^ p := by
    intro y hy
    rcases (norm_nonneg (u y)).eq_or_lt with hy0 | hy_pos
    · rw [← hy0, Real.zero_rpow hp0.ne', mul_zero]
    · calc ‖u y‖ = ‖u y‖ ^ ((1 - p) + p) := by rw [sub_add_cancel, Real.rpow_one]
        _ = ‖u y‖ ^ (1 - p) * ‖u y‖ ^ p := Real.rpow_add hy_pos (1 - p) p
        _ ≤ B ^ (1 - p) * ‖u y‖ ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hy_pos.le (hubound y hy) (sub_nonneg.mpr hp1.le))
            (Real.rpow_nonneg hy_pos.le _)
  have hint_le : ∫ y in closedBall x_star δ, ‖u y‖ ∂μ ≤
      B ^ (1 - p) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ := by
    calc ∫ y in closedBall x_star δ, ‖u y‖ ∂μ
        ≤ ∫ y in closedBall x_star δ, B ^ (1 - p) * ‖u y‖ ^ p ∂μ :=
          setIntegral_mono_on hu_int_δ.norm ((hi.mono_set hball_subR).const_mul _)
            measurableSet_closedBall hpt
      _ = B ^ (1 - p) * ∫ y in closedBall x_star δ, ‖u y‖ ^ p ∂μ := integral_const_mul _ _
      _ ≤ B ^ (1 - p) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hball_subR.eventuallySubset)
            (Real.rpow_nonneg hB_pos.le _)
  have hVδ : 0 < μ.real (ball (0 : E) δ) := measureReal_ball_pos μ 0 hδ
  have hstar_bound : μ.real (ball (0 : E) δ) * ‖u x_star‖ ≤
      B ^ (1 - p) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ := by
    rw [← le_inv_mul_iff₀ hVδ]
    exact hmean.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hVδ.le))
  have hstar_p : μ.real (ball (0 : E) δ) * ‖u x_star‖ ^ p ≤
      (2 : ℝ) ^ (((d : ℝ) / p) * (1 - p)) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hu_star_pos (1 - p))
    calc μ.real (ball (0 : E) δ) * ‖u x_star‖ ^ p * ‖u x_star‖ ^ (1 - p)
        = μ.real (ball (0 : E) δ) * ‖u x_star‖ := by
          rw [mul_assoc, ← Real.rpow_add hu_star_pos, add_sub_cancel, Real.rpow_one]
      _ ≤ B ^ (1 - p) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ := hstar_bound
      _ = (2 : ℝ) ^ (((d : ℝ) / p) * (1 - p)) *
            (∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ) * ‖u x_star‖ ^ (1 - p) := by
          rw [Real.mul_rpow (by positivity) hu_star_pos.le, ← Real.rpow_mul two_pos.le]; ring
  have hx₀_star : r₁ ^ (d : ℝ) * ‖u x₀‖ ^ p ≤ (2 * δ) ^ (d : ℝ) * ‖u x_star‖ ^ p := by
    have h1 := Real.rpow_le_rpow hΦx₀_nonneg (hmax hx₀_mem) hp0.le
    rw [hΦx₀, hΦstar, Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hr₁.le,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * δ), div_mul_cancel₀ _ hp0.ne'] at h1
    exact h1
  have hvol_δ : μ.real (ball (0 : E) δ) = δ ^ (d : ℝ) * μ.real (ball (0 : E) 1) := by
    rw [μ.addHaar_real_ball_of_pos 0 hδ, Real.rpow_natCast]
  have hvol_R : μ.real (ball x₀ R) = R ^ (d : ℝ) * μ.real (ball (0 : E) 1) := by
    rw [μ.addHaar_real_ball_of_pos x₀ hR, Real.rpow_natCast]
  have hexp_sum : (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (d : ℝ) *
      (2 : ℝ) ^ (((d : ℝ) / p) * (1 - p))) = (2 : ℝ) ^ ((d : ℝ) / p + d) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; field_simp; ring
  have hmain : μ.real (ball x₀ R) * ‖u x₀‖ ^ p ≤
      (2 : ℝ) ^ ((d : ℝ) / p + d) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ := by
    calc μ.real (ball x₀ R) * ‖u x₀‖ ^ p
        = (2 : ℝ) ^ (d : ℝ) * μ.real (ball (0 : E) 1) * (r₁ ^ (d : ℝ) * ‖u x₀‖ ^ p) := by
          rw [hvol_R, show r₁ = R / 2 from rfl, Real.div_rpow hR.le two_pos.le]; field_simp
      _ ≤ (2 : ℝ) ^ (d : ℝ) * μ.real (ball (0 : E) 1) * ((2 * δ) ^ (d : ℝ) * ‖u x_star‖ ^ p) :=
          mul_le_mul_of_nonneg_left hx₀_star (by positivity)
      _ = (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (d : ℝ) * (μ.real (ball (0 : E) δ) * ‖u x_star‖ ^ p) := by
          rw [Real.mul_rpow two_pos.le hδ.le, hvol_δ]; ring
      _ ≤ (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (d : ℝ) *
            ((2 : ℝ) ^ (((d : ℝ) / p) * (1 - p)) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ) :=
          mul_le_mul_of_nonneg_left hstar_p (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / p + d) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ := by
          rw [← hexp_sum]; ring
  have hdiv := (le_inv_mul_iff₀ hVR).mpr hmain
  linarith [show (μ.real (ball x₀ R))⁻¹ *
      ((2 : ℝ) ^ ((d : ℝ) / p + d) * ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ) =
      (2 : ℝ) ^ ((d : ℝ) / p + d) * (μ.real (ball x₀ R))⁻¹ *
      ∫ y in ball x₀ R, ‖u y‖ ^ p ∂μ by ring]

/-- **Fefferman–Stein / Hardy–Littlewood $L^p$ sub-mean-value inequality on open balls**
($0 < p < \infty$). For any harmonic map $u : E \to F$ on a neighborhood of the open ball
$B(x_0, R)$ ($R > 0$) such that $\|u\|^p$ is $\mu$-integrable on $B(x_0, R)$, $\|u(x_0)\|^p$ is
bounded by `harmonicLpSubMeanConst (Module.finrank ℝ E) p` times the ball average of $\|u\|^p$.
No completeness hypothesis on $F$ is required. -/
theorem HarmonicOnNhd.norm_rpow_le_inv_measureReal_mul_setIntegral_ball
    {u : E → F} {x₀ : E} {R p : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hi : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (ball x₀ R) μ)
    (hp : 0 < p) (hR : 0 < R) :
    ‖u x₀‖ ^ p ≤ harmonicLpSubMeanConst (finrank ℝ E) p *
      (μ.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [harmonicLpSubMeanConst_of_one_le _ hp1, one_mul]
    exact norm_rpow_le_of_one_le hu hi hp1 hR
  · rw [harmonicLpSubMeanConst_of_lt_one _ hp1]
    exact norm_rpow_le_of_lt_one hu hi hp hp1 hR

/-- **Fefferman–Stein / Hardy–Littlewood $L^p$ sub-mean-value inequality for harmonic functions on
closed balls** ($0 < p < \infty$). When $u : E \to F$ is harmonic on a neighborhood of the compact
closed ball $\overline{B(x_0, R)}$ ($R > 0$), continuity on $\overline{B(x_0, R)}$ supplies
integrability of $\|u\|^p$ on $B(x_0, R)$ automatically. -/
theorem HarmonicOnNhd.norm_rpow_le_inv_measureReal_mul_setIntegral_ball_of_closedBall
    {u : E → F} {x₀ : E} {R p : ℝ}
    (hu : HarmonicOnNhd u (closedBall x₀ R)) (hp : 0 < p) (hR : 0 < R) :
    ‖u x₀‖ ^ p ≤ harmonicLpSubMeanConst (finrank ℝ E) p *
      (μ.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
  have hi : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (ball x₀ R) μ :=
    ((hu.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  exact (hu.mono ball_subset_closedBall).norm_rpow_le_inv_measureReal_mul_setIntegral_ball hi hp hR

/-- **Radius-explicit Fefferman–Stein $L^p$ sub-mean-value inequality** ($0 < p < \infty$),
expressing the ball measure via $R^{\dim_{\mathbb{R}} E} \mu(B(0, 1))$ across every finite
dimension (including $\dim_{\mathbb{R}} E = 0$). -/
theorem HarmonicOnNhd.norm_rpow_le_div_pow_finrank_mul_setIntegral_ball
    {u : E → F} {x₀ : E} {R p : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hi : IntegrableOn (fun x ↦ ‖u x‖ ^ p) (ball x₀ R) μ)
    (hp : 0 < p) (hR : 0 < R) :
    ‖u x₀‖ ^ p ≤ (harmonicLpSubMeanConst (finrank ℝ E) p / μ.real (ball (0 : E) 1)) /
      R ^ finrank ℝ E * ∫ x in ball x₀ R, ‖u x‖ ^ p ∂μ := by
  have h := hu.norm_rpow_le_inv_measureReal_mul_setIntegral_ball hi hp hR
  rw [μ.addHaar_real_ball_of_pos x₀ hR] at h
  exact h.trans_eq (by ring)

end SubMeanValue

end InnerProductSpace

/-! ### 2. Orthogonal-Invariant Borel Measures and Polar Disintegration -/

namespace MeasureTheory

section OrthogonalInvariantDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A Borel measure $\mu$ on a real inner product space $E$ is **orthogonal-invariant** (radial) if
it is preserved under pushforward along every linear isometric equivalence
$U : E \simeq_{\mathrm{li}} E$. -/
def IsOrthogonalInvariantMeasure (μ : Measure E) : Prop :=
  ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ

/-- Explicit defining formula for `IsOrthogonalInvariantMeasure`. -/
theorem isOrthogonalInvariantMeasure_def {μ : Measure E} :
    IsOrthogonalInvariantMeasure μ ↔ ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ := Iff.rfl

@[simp, grind =]
theorem isOrthogonalInvariantMeasure_iff {μ : Measure E} :
    IsOrthogonalInvariantMeasure μ ↔ ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ := Iff.rfl

/-- Pushforward invariance under any linear isometric automorphism of $E$. -/
theorem IsOrthogonalInvariantMeasure.map_linearIsometryEquiv {μ : Measure E}
    (hμ : IsOrthogonalInvariantMeasure μ) (U : E ≃ₗᵢ[ℝ] E) : μ.map U = μ := hμ U

end OrthogonalInvariantDefs

section OrthogonalInvariantBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every linear isometric automorphism is measure-preserving with respect to an
orthogonal-invariant Borel measure. -/
theorem IsOrthogonalInvariantMeasure.measurePreserving {μ : Measure E}
    (hμ : IsOrthogonalInvariantMeasure μ) (U : E ≃ₗᵢ[ℝ] E) : MeasurePreserving U μ μ :=
  ⟨U.continuous.measurable, hμ U⟩

/-- Orthogonal invariance is closed under scalar multiplication of measures. -/
theorem IsOrthogonalInvariantMeasure.smul {μ : Measure E}
    (hμ : IsOrthogonalInvariantMeasure μ) (c : ℝ≥0∞) : IsOrthogonalInvariantMeasure (c • μ) :=
  fun U ↦ by rw [Measure.map_smul _ U.continuous.measurable.aemeasurable, hμ U]

/-- Orthogonal invariance is preserved by restricting to any radially symmetric set `norm ⁻¹' s`. -/
theorem IsOrthogonalInvariantMeasure.restrict_preimage_norm {μ : Measure E}
    (hμ : IsOrthogonalInvariantMeasure μ) (s : Set ℝ) :
    IsOrthogonalInvariantMeasure (μ.restrict (norm ⁻¹' s)) := fun U ↦ by
  have hpre : U.toMeasurableEquiv ⁻¹' (norm ⁻¹' s) = norm ⁻¹' s := by ext x; simp
  have h := U.toMeasurableEquiv.restrict_map μ (norm ⁻¹' s)
  change (μ.map U).restrict (norm ⁻¹' s) =
    (μ.restrict (U.toMeasurableEquiv ⁻¹' (norm ⁻¹' s))).map U at h
  rw [hpre, hμ U] at h
  exact h.symm

/-- Orthogonal invariance is preserved by weighting with any radial density `x ↦ w ‖x‖`. -/
theorem IsOrthogonalInvariantMeasure.withDensity_norm {μ : Measure E}
    (hμ : IsOrthogonalInvariantMeasure μ) (w : ℝ → ℝ≥0∞) :
    IsOrthogonalInvariantMeasure (μ.withDensity (fun x ↦ w ‖x‖)) := fun U ↦ by
  have h := U.toMeasurableEquiv.map_withDensity μ (fun x ↦ w ‖x‖)
  change (μ.withDensity (fun x ↦ w ‖x‖)).map U =
    (μ.map U).withDensity (fun y ↦ w ‖U.symm y‖) at h
  simpa [hμ U] using h

/-- The Dirac point mass at the origin is orthogonal-invariant. -/
theorem isOrthogonalInvariantMeasure_dirac_zero :
    IsOrthogonalInvariantMeasure (Measure.dirac (0 : E)) := fun U ↦ by
  rw [Measure.map_dirac' U.continuous.measurable, map_zero]

/-- Transporting orthogonal invariance across a linear isometric equivalence between inner product
spaces. -/
theorem IsOrthogonalInvariantMeasure.map_equiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {μ : Measure E}
    (hμ : IsOrthogonalInvariantMeasure μ) (e : E ≃ₗᵢ[ℝ] E') :
    IsOrthogonalInvariantMeasure (μ.map e) := fun V ↦ by
  let W : E ≃ₗᵢ[ℝ] E := e.trans (V.trans e.symm)
  rw [Measure.map_map V.continuous.measurable e.continuous.measurable]
  have hcomp : (V : E' → E') ∘ (e : E → E') = (e : E → E') ∘ (W : E → E) := by ext x; simp [W]
  rw [hcomp, ← Measure.map_map e.continuous.measurable W.continuous.measurable, hμ W]

/-- Every additive Haar measure on a finite-dimensional real inner product space is
orthogonal-invariant. -/
theorem isOrthogonalInvariantMeasure_of_isAddHaarMeasure [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] : IsOrthogonalInvariantMeasure μ := fun U ↦ by
  rw [Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E),
    Measure.map_smul _ U.continuous.measurable.aemeasurable, U.measurePreserving.map_eq]

end OrthogonalInvariantBorel

section PolarDisintegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Normalized Haar probability measure on `O(m + 1)`. -/
private def orthogonalGroupProbMeasure (m : ℕ) :
    Measure (Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :=
  (TauCeti.orthogonalGroupMeasure (m + 1) univ)⁻¹ • TauCeti.orthogonalGroupMeasure (m + 1)

private lemma orthogonalGroupMeasure_univ_ne_zero (m : ℕ) :
    TauCeti.orthogonalGroupMeasure m univ ≠ 0 := by
  intro h0
  have := TauCeti.orthogonalGroupVolume_pos m
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

private instance instIsProbabilityMeasure_orthogonalGroupProbMeasure (m : ℕ) :
    IsProbabilityMeasure (orthogonalGroupProbMeasure m) :=
  ⟨by simp [orthogonalGroupProbMeasure,
    ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero (m + 1)) (measure_ne_top _ _)]⟩

/-- Pushing forward the normalized Haar probability measure on `O(m + 1)` along the last-column
orbit map yields the normalized surface probability measure on the unit sphere $S^m$. -/
private lemma map_orthogonalGroupLastColumn_probMeasure (m : ℕ) :
    (orthogonalGroupProbMeasure m).map (TauCeti.orthogonalGroupLastColumn m) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  have hm0 := orthogonalGroupMeasure_univ_ne_zero m
  have hm_top := measure_ne_top (TauCeti.orthogonalGroupMeasure m) univ
  rw [orthogonalGroupProbMeasure,
    Measure.map_smul _ (TauCeti.continuous_orthogonalGroupLastColumn m).measurable.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m,
    TauCeti.orthogonalGroupMeasure_univ_succ m, smul_smul,
    ENNReal.mul_inv (Or.inr hm_top) (Or.inr hm0), mul_assoc,
    ENNReal.inv_mul_cancel hm0 hm_top, mul_one]

/-- Surface-average invariance across different additive Haar measures on `E`: scaling an additive
Haar measure scales `toSphere` by the same positive finite constant. -/
private lemma toSphere_eq_smul_volume_toSphere (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.toSphere = ENNReal.ofNNReal (Measure.addHaarScalarFactor μ (volume : Measure E)) •
      (volume : Measure E).toSphere := by
  ext s hs
  set C : Set E := Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s) with hC_def
  have hμ_eq : μ C = ENNReal.ofNNReal (Measure.addHaarScalarFactor μ (volume : Measure E)) *
      (volume : Measure E) C := by
    have h := congrArg (fun ν : Measure E ↦ ν C)
      (Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E))
    simpa [smul_eq_mul] using h
  rw [Measure.toSphere_apply' _ hs, smul_apply, Measure.toSphere_apply' _ hs, ← hC_def, hμ_eq,
    smul_eq_mul, mul_left_comm]

/-- Measurable equivalence between unit spheres induced by a linear isometric equivalence. -/
private def sphereMeasurableEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂) :
    sphere (0 : E₁) 1 ≃ᵐ sphere (0 : E₂) 1 where
  toFun := Subtype.map e fun z hz ↦ by
    rwa [mem_sphere_zero_iff_norm, e.norm_map, ← mem_sphere_zero_iff_norm]
  invFun := Subtype.map e.symm fun z hz ↦ by
    rwa [mem_sphere_zero_iff_norm, e.symm.norm_map, ← mem_sphere_zero_iff_norm]
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  measurable_toFun := e.continuous.measurable.subtype_map fun z hz ↦ by
    rwa [mem_sphere_zero_iff_norm, e.norm_map, ← mem_sphere_zero_iff_norm]
  measurable_invFun := e.symm.continuous.measurable.subtype_map fun z hz ↦ by
    rwa [mem_sphere_zero_iff_norm, e.symm.norm_map, ← mem_sphere_zero_iff_norm]

/-- Pushing the normalized surface probability measure on $S^m$ along `sphereMeasurableEquiv e.symm`
yields the normalized surface probability measure of `Measure.addHaar.toSphere` on the unit sphere
of `E`. -/
private lemma map_sphereMeasurableEquiv_prob_toSphere {m : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    (((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ)⁻¹ •
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere).map
        (sphereMeasurableEquiv e.symm) =
      ((Measure.addHaar : Measure E).toSphere univ)⁻¹ •
        (Measure.addHaar : Measure E).toSphere := by
  let e_sph := sphereMeasurableEquiv e.symm
  have hmap_sph : ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere).map e_sph =
      (volume : Measure E).toSphere := by
    simpa [e_sph, sphereMeasurableEquiv, e.symm.measurePreserving.map_eq] using
      e.symm.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ =
      (volume : Measure E).toSphere univ := by
    rw [← hmap_sph, Measure.map_apply e_sph.measurable .univ, preimage_univ]
  rw [Measure.map_smul _ e_sph.measurable.aemeasurable, hmap_sph, huniv]
  set c := Measure.addHaarScalarFactor (Measure.addHaar : Measure E) (volume : Measure E)
    with hc_def
  have hc_pos : c ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Measure.addHaar : Measure E) (volume : Measure E)).ne'
  rw [toSphere_eq_smul_volume_toSphere (Measure.addHaar : Measure E), ← hc_def,
    smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hc_pos)) (Or.inl ENNReal.coe_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_pos) ENNReal.coe_ne_top,
    one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of the conjugated `O(m + 1)` action `(g, x) ↦ e.symm (g (e x))` on `E`. -/
private lemma continuous_conjOrthogonalAction {m : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    Continuous fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × E ↦
      (e.trans ((Matrix.UnitaryGroup.toLinearIsometryEquiv p.1).trans e.symm)) p.2 := by
  change Continuous fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × E ↦
    e.symm (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 (e p.2))
  refine e.symm.continuous.comp ?_
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (e.continuous.comp continuous_snd)))

omit [FiniteDimensional ℝ E] in
/-- Transitivity of the conjugated `O(m + 1)` action on spheres of `E`: for any `x ≠ 0`, there is
`h_x ∈ O(m + 1)` such that `U g x = ‖x‖ • e_sph (orthogonalGroupLastColumn m (g * h_x))`. -/
private lemma exists_orthogonalGroup_orbit_eq {m : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) {x : E} (hx : x ≠ 0) :
    ∃ h_x : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      ∀ g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        (e.trans ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).trans e.symm)) x =
          ‖x‖ • (sphereMeasurableEquiv e.symm
            (TauCeti.orthogonalGroupLastColumn m (g * h_x)) : E) := by
  let u_x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨‖e x‖⁻¹ • e x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        e.norm_map, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']⟩
  obtain ⟨h_x, hh_x⟩ := TauCeti.orthogonalGroupLastColumn_surjective m u_x
  have hx_eq : Matrix.UnitaryGroup.toLinearIsometryEquiv h_x
      (EuclideanSpace.single (Fin.last m) 1) = ‖x‖⁻¹ • e x := by
    simpa [u_x, e.norm_map] using congrArg Subtype.val hh_x
  refine ⟨h_x, fun g ↦ ?_⟩
  have hlhs : (e.trans ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).trans e.symm)) x =
      e.symm (Matrix.UnitaryGroup.toLinearIsometryEquiv g (e x)) := rfl
  have hrhs : (sphereMeasurableEquiv e.symm (TauCeti.orthogonalGroupLastColumn m (g * h_x)) : E) =
      e.symm (TauCeti.orthogonalGroupLastColumn m (g * h_x) : _) := rfl
  rw [hlhs, hrhs, TauCeti.coe_orthogonalGroupLastColumn,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hx_eq, map_smul, ← map_smul,
    smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul]

/-- Right-translation invariance of `orthogonalGroupProbMeasure m`. -/
private lemma map_mul_right_orthogonalGroupProbMeasure (m : ℕ)
    (h : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    (orthogonalGroupProbMeasure m).map (· * h) = orthogonalGroupProbMeasure m := by
  have : (TauCeti.orthogonalGroupMeasure (m + 1)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
  rw [orthogonalGroupProbMeasure, Measure.map_smul _ (measurable_mul_const h).aemeasurable,
    map_mul_right_eq_self]

/-- **Polar / spherical disintegration of orthogonal-invariant Borel measures** (extended
nonnegative form). Let $E$ be a nontrivial finite-dimensional real inner product space and $\mu$ an
s-finite orthogonal-invariant Borel measure on $E$. For every measurable function
$f : E \to [0, \infty]$, integrating $f$ against $\mu$ equals integrating the uniform spherical
averages of $f(r \bullet \theta)$ against the radial pushforward measure
$\mu.\mathrm{map}(\|\cdot\|)$. -/
theorem IsOrthogonalInvariantMeasure.lintegral_eq_lintegral_map_norm_laverage_toSphere
    [Nontrivial E] {μ : Measure E} [SFinite μ] (hμ : IsOrthogonalInvariantMeasure μ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ r, (⨍⁻ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere)
        ∂(μ.map norm) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (finrank_pos (R := ℝ) (M := E))
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hm)).repr
  let U (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) : E ≃ₗᵢ[ℝ] E :=
    e.trans ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).trans e.symm)
  set ν_prob := orthogonalGroupProbMeasure m
  have hmeas_act : Measurable fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × E ↦
      f (U p.1 p.2) := hf.comp (continuous_conjOrthogonalAction e).measurable
  have htonelli : ∫⁻ x, f x ∂μ = ∫⁻ x, (∫⁻ g, f (U g x) ∂ν_prob) ∂μ := by
    calc ∫⁻ x, f x ∂μ
        = ∫⁻ g, (∫⁻ x, f x ∂μ) ∂ν_prob := by simp [lintegral_const]
      _ = ∫⁻ g, (∫⁻ x, f (U g x) ∂μ) ∂ν_prob :=
          lintegral_congr fun g ↦ ((hμ.measurePreserving (U g)).lintegral_comp hf).symm
      _ = ∫⁻ x, (∫⁻ g, f (U g x) ∂ν_prob) ∂μ :=
          lintegral_lintegral_swap hmeas_act.aemeasurable
  have horbit (x : E) : ∫⁻ g, f (U g x) ∂ν_prob =
      ⨍⁻ θ : sphere (0 : E) 1, f (‖x‖ • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere := by
    rcases eq_or_ne x 0 with rfl | hx
    · have : NeZero (Measure.addHaar : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
      have hu0 : ∀ g, U g 0 = 0 := fun g ↦ map_zero (U g)
      simp_rw [hu0, norm_zero, zero_smul]
      rw [lintegral_const, measure_univ, mul_one, laverage_const]
    obtain ⟨h_x, hact'⟩ := exists_orthogonalGroup_orbit_eq e hx
    let e_sph := sphereMeasurableEquiv e.symm
    have hact_x : ∀ g, U g x =
        ‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m (g * h_x)) : E) := hact'
    have hmeas_ray : Measurable fun θ : sphere (0 : E) 1 ↦ f (‖x‖ • (θ : E)) :=
      hf.comp (Continuous.const_smul continuous_subtypeVal ‖x‖).measurable
    have hmeas_orb : Measurable (TauCeti.orthogonalGroupLastColumn m) :=
      (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
    simp_rw [hact_x]
    have h1 : ∫⁻ g, f (‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m (g * h_x)) : E)) ∂ν_prob =
        ∫⁻ g, f (‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m g) : E)) ∂ν_prob := by
      have hmap := lintegral_map ((hmeas_ray.comp e_sph.measurable).comp hmeas_orb)
        (measurable_mul_const h_x) (μ := ν_prob)
      rw [map_mul_right_orthogonalGroupProbMeasure m h_x] at hmap
      exact hmap.symm
    have h2 := lintegral_map (hmeas_ray.comp e_sph.measurable) hmeas_orb (μ := ν_prob)
    change (∫⁻ θ, f (‖x‖ • (e_sph θ : E)) ∂(ν_prob.map (TauCeti.orthogonalGroupLastColumn m))) =
      ∫⁻ g, f (‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m g) : E)) ∂ν_prob at h2
    rw [h1, ← h2, map_orthogonalGroupLastColumn_probMeasure m,
      ← e_sph.measurableEmbedding.lintegral_map (fun θ : sphere (0 : E) 1 ↦ f (‖x‖ • (θ : E))),
      map_sphereMeasurableEquiv_prob_toSphere e, laverage_eq']
  have hmeas_radial : Measurable fun r : ℝ ↦
      ⨍⁻ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere := by
    have hprod : Measurable fun p : ℝ × sphere (0 : E) 1 ↦ f (p.1 • (p.2 : E)) :=
      hf.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).measurable
    simpa only [laverage_eq'] using hprod.lintegral_prod_right'
  rw [htonelli, lintegral_congr horbit,
    ← lintegral_map hmeas_radial continuous_norm.measurable]

/-- **Polar / spherical disintegration of orthogonal-invariant Borel measures** (Bochner integral
form). Let $E$ be a nontrivial finite-dimensional real inner product space, $F$ a Banach space,
and $\mu$ an s-finite orthogonal-invariant Borel measure on $E$. For every $\mu$-integrable map
$f : E \to F$, its Bochner integral equals the integral against $\mu.\mathrm{map}(\|\cdot\|)$ of its
uniform spherical averages. -/
theorem IsOrthogonalInvariantMeasure.integral_eq_integral_map_norm_average_toSphere
    [Nontrivial E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} [SFinite μ] (hμ : IsOrthogonalInvariantMeasure μ)
    {f : E → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      ∫ r, (⨍ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere)
        ∂(μ.map norm) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (finrank_pos (R := ℝ) (M := E))
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hm)).repr
  let U (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) : E ≃ₗᵢ[ℝ] E :=
    e.trans ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).trans e.symm)
  set ν_prob := orthogonalGroupProbMeasure m
  set f₀ : E → F := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf.congr hf₀_ae
  have hprod_sm : StronglyMeasurable fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × E ↦
      f₀ (U p.1 p.2) := hf₀_sm.comp_measurable (continuous_conjOrthogonalAction e).measurable
  have hprod_int : Integrable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × E ↦
      f₀ (U p.1 p.2)) (ν_prob.prod μ) := by
    refine ⟨hprod_sm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hprod_sm.eNorm.aemeasurable]
    have hslice (g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
        ∫⁻ x, ‖f₀ (U g x)‖ₑ ∂μ = ∫⁻ x, ‖f₀ x‖ₑ ∂μ :=
      (hμ.measurePreserving (U g)).lintegral_comp hf₀_sm.eNorm
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
    exact hf₀_int.hasFiniteIntegral
  have hfubini : ∫ x, f x ∂μ = ∫ x, (∫ g, f₀ (U g x) ∂ν_prob) ∂μ := by
    calc ∫ x, f x ∂μ
        = ∫ x, f₀ x ∂μ := integral_congr_ae hf₀_ae
      _ = ∫ g, (∫ x, f₀ x ∂μ) ∂ν_prob := by
          rw [integral_const, probReal_univ, one_smul]
      _ = ∫ g, (∫ x, f₀ (U g x) ∂μ) ∂ν_prob := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
          have hg := integral_map_equiv (U g).toMeasurableEquiv f₀ (μ := μ)
          rwa [LinearIsometryEquiv.coe_toMeasurableEquiv, hμ (U g)] at hg
      _ = ∫ p, f₀ (U p.1 p.2) ∂(ν_prob.prod μ) := (integral_prod _ hprod_int).symm
      _ = ∫ x, (∫ g, f₀ (U g x) ∂ν_prob) ∂μ := integral_prod_symm _ hprod_int
  have horbit_bochner (x : E) : ∫ g, f₀ (U g x) ∂ν_prob =
      ⨍ θ : sphere (0 : E) 1, f₀ (‖x‖ • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere := by
    rcases eq_or_ne x 0 with rfl | hx
    · have : NeZero (Measure.addHaar : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
      have hu0 : ∀ g, U g 0 = 0 := fun g ↦ map_zero (U g)
      simp_rw [hu0, norm_zero, zero_smul]
      rw [integral_const, probReal_univ, one_smul, average_const]
    obtain ⟨h_x, hact'⟩ := exists_orthogonalGroup_orbit_eq e hx
    let e_sph := sphereMeasurableEquiv e.symm
    have hact_x : ∀ g, U g x =
        ‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m (g * h_x)) : E) := hact'
    have hsm_ray : StronglyMeasurable fun θ : sphere (0 : E) 1 ↦ f₀ (‖x‖ • (θ : E)) :=
      hf₀_sm.comp_measurable (Continuous.const_smul continuous_subtypeVal ‖x‖).measurable
    have hmeas_orb : Measurable (TauCeti.orthogonalGroupLastColumn m) :=
      (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
    simp_rw [hact_x]
    have h1 : ∫ g, f₀ (‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m (g * h_x)) : E)) ∂ν_prob =
        ∫ g, f₀ (‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m g) : E)) ∂ν_prob := by
      have hmap := integral_map_of_stronglyMeasurable (measurable_mul_const h_x)
        ((hsm_ray.comp_measurable e_sph.measurable).comp_measurable hmeas_orb) (μ := ν_prob)
      rw [map_mul_right_orthogonalGroupProbMeasure m h_x] at hmap
      exact hmap.symm
    have h2 := integral_map_of_stronglyMeasurable hmeas_orb
      (hsm_ray.comp_measurable e_sph.measurable) (μ := ν_prob)
    change (∫ θ, f₀ (‖x‖ • (e_sph θ : E)) ∂(ν_prob.map (TauCeti.orthogonalGroupLastColumn m))) =
      ∫ g, f₀ (‖x‖ • (e_sph (TauCeti.orthogonalGroupLastColumn m g) : E)) ∂ν_prob at h2
    rw [h1, ← h2, map_orthogonalGroupLastColumn_probMeasure m,
      ← e_sph.measurableEmbedding.integral_map (fun θ : sphere (0 : E) 1 ↦ f₀ (‖x‖ • (θ : E))),
      map_sphereMeasurableEquiv_prob_toSphere e, average_eq']
  set S := {x : E | f x ≠ f₀ x}
  set N := toMeasurable μ S
  have hN_ind_meas : Measurable (N.indicator fun _ : E ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_toMeasurable μ S)
  have hN_radial_meas : Measurable fun r : ℝ ↦
      ⨍⁻ θ : sphere (0 : E) 1, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (θ : E))
        ∂(Measure.addHaar : Measure E).toSphere := by
    have hprod : Measurable fun p : ℝ × sphere (0 : E) 1 ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 • (p.2 : E)) :=
      hN_ind_meas.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).measurable
    simpa only [laverage_eq'] using hprod.lintegral_prod_right'
  have hN_lint : ∫⁻ r, (⨍⁻ θ : sphere (0 : E) 1, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (θ : E))
      ∂(Measure.addHaar : Measure E).toSphere) ∂(μ.map norm) = 0 := by
    rw [← hμ.lintegral_eq_lintegral_map_norm_laverage_toSphere hN_ind_meas]
    have hN0 : μ N = 0 := by rw [measure_toMeasurable, ae_iff.mp hf₀_ae]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with x hx
    simp [hx]
  have hae_avg : ∀ᵐ r ∂(μ.map norm),
      (⨍ θ : sphere (0 : E) 1, f₀ (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere) =
        ⨍ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere := by
    filter_upwards [(lintegral_eq_zero_iff hN_radial_meas).mp hN_lint] with r hr
    change (⨍⁻ θ : sphere (0 : E) 1, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (θ : E))
      ∂(Measure.addHaar : Measure E).toSphere) = 0 at hr
    rw [laverage_eq, ENNReal.div_eq_zero_iff] at hr
    have hmeas_θ : Measurable fun θ : sphere (0 : E) 1 ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (θ : E)) :=
      hN_ind_meas.comp (Continuous.const_smul continuous_subtypeVal r).measurable
    refine average_congr ?_
    filter_upwards [(lintegral_eq_zero_iff hmeas_θ).mp (hr.resolve_right (measure_ne_top _ _))]
      with θ hθ
    by_cases hmem : r • (θ : E) ∈ N
    · simp [hmem] at hθ
    · by_contra hne
      exact hmem (subset_toMeasurable μ S (Ne.symm hne))
  have hsm_radial : StronglyMeasurable fun r : ℝ ↦
      ⨍ θ : sphere (0 : E) 1, f₀ (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere := by
    have hprod : StronglyMeasurable fun p : ℝ × sphere (0 : E) 1 ↦ f₀ (p.1 • (p.2 : E)) :=
      hf₀_sm.comp_measurable
        (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).measurable
    simpa only [average_eq'] using hprod.integral_prod_right'
  rw [hfubini]
  calc ∫ x, (∫ g, f₀ (U g x) ∂ν_prob) ∂μ
      = ∫ x, (⨍ θ : sphere (0 : E) 1, f₀ (‖x‖ • (θ : E))
          ∂(Measure.addHaar : Measure E).toSphere) ∂μ :=
        integral_congr_ae (ae_of_all _ horbit_bochner)
    _ = ∫ r, (⨍ θ : sphere (0 : E) 1, f₀ (r • (θ : E))
          ∂(Measure.addHaar : Measure E).toSphere) ∂(μ.map norm) :=
        (integral_map continuous_norm.measurable.aemeasurable hsm_radial.aestronglyMeasurable).symm
    _ = ∫ r, (⨍ θ : sphere (0 : E) 1, f (r • (θ : E))
          ∂(Measure.addHaar : Measure E).toSphere) ∂(μ.map norm) :=
        integral_congr_ae hae_avg

end PolarDisintegration

end MeasureTheory

/-! ### 3. Radial Harmonic Mean-Value Identity and Domain Witnesses -/

namespace InnerProductSpace

section RadialMeanValue

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Radial harmonic mean-value identity for finite orthogonal-invariant measures**: for any finite
orthogonal-invariant Borel measure $\mu$ on a finite-dimensional real inner product space $E$ (of
arbitrary finite dimension, including $0$) and any entire harmonic map $u : E \to F$ into a Banach
space that is $\mu$-integrable, $\int_E u(x)\,\mathrm{d}\mu(x) = \mu(E) \bullet u(0)$. -/
theorem HarmonicOnNhd.integral_eq_measureReal_univ_smul_zero_of_isOrthogonalInvariantMeasure
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsOrthogonalInvariantMeasure μ)
    {u : E → F} (hu : HarmonicOnNhd u Set.univ) (hi : Integrable u μ) :
    ∫ x, u x ∂μ = μ.real Set.univ • u 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [integral_congr_ae (ae_of_all _ fun x ↦ congrArg u (Subsingleton.elim x 0)),
      integral_const]
  rw [hμ.integral_eq_integral_map_norm_average_toSphere hi]
  have hae_nonneg : ∀ᵐ r ∂(μ.map norm), 0 ≤ r := by
    rw [ae_map_iff continuous_norm.measurable.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun x ↦ norm_nonneg x
  have havg : ∀ᵐ r ∂(μ.map norm),
      (⨍ θ : sphere (0 : E) 1, u (r • (θ : E)) ∂(Measure.addHaar : Measure E).toSphere) = u 0 := by
    filter_upwards [hae_nonneg] with r (hr : 0 ≤ r)
    simpa [zero_add] using
      (hu.mono (subset_univ (closedBall (0 : E) r))).average_toSphere_eq
        (μ := (Measure.addHaar : Measure E)) hr
  rw [integral_congr_ae havg, integral_const,
    measureReal_def, Measure.map_apply continuous_norm.measurable MeasurableSet.univ,
    preimage_univ, ← measureReal_def]

/-- **Radially weighted harmonic mean-value identity**: for any orthogonal-invariant Borel
measure $\mu$ on $E$, any measurable radial weight $w : \mathbb{R} \to \mathbb{R}$ nonnegative on
$[0, \infty)$ such that $x \mapsto w(\|x\|)$ is $\mu$-integrable, and any entire harmonic map
$u : E \to F$ into a Banach space such that $x \mapsto w(\|x\|) \bullet u(x)$ is $\mu$-integrable,
one has $\int_E w(\|x\|) \bullet u(x)\,\mathrm{d}\mu(x) =
(\int_E w(\|x\|)\,\mathrm{d}\mu(x)) \bullet u(0)$. -/
theorem HarmonicOnNhd.integral_radial_smul_eq_of_isOrthogonalInvariantMeasure
    {μ : Measure E} (hμ : IsOrthogonalInvariantMeasure μ)
    {w : ℝ → ℝ} (hw_nonneg : ∀ r, 0 ≤ r → 0 ≤ w r) (hw_meas : Measurable w)
    (hw_int : Integrable (fun x : E ↦ w ‖x‖) μ)
    {u : E → F} (hu : HarmonicOnNhd u Set.univ)
    (hi : Integrable (fun x : E ↦ w ‖x‖ • u x) μ) :
    ∫ x, w ‖x‖ • u x ∂μ = (∫ x, w ‖x‖ ∂μ) • u 0 := by
  set wn : E → ℝ≥0 := fun x ↦ (w ‖x‖).toNNReal
  have hwn_meas : Measurable wn := (hw_meas.comp continuous_norm.measurable).real_toNNReal
  have hwn_smul (x : E) : wn x • u x = w ‖x‖ • u x := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hw_nonneg ‖x‖ (norm_nonneg x))]
  have hwn_ennreal : (fun x : E ↦ (wn x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (w ‖x‖) := by
    ext x; rw [ENNReal.ofReal]
  set ν : Measure E := μ.withDensity (fun x ↦ (wn x : ℝ≥0∞))
  have hν_orth : IsOrthogonalInvariantMeasure ν := by
    change IsOrthogonalInvariantMeasure (μ.withDensity (fun x ↦ (wn x : ℝ≥0∞)))
    rw [hwn_ennreal]
    exact hμ.withDensity_norm (fun r ↦ ENNReal.ofReal (w r))
  have hν_univ : ν Set.univ = ∫⁻ x, ENNReal.ofReal (w ‖x‖) ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [← hwn_ennreal]
  have : IsFiniteMeasure ν :=
    ⟨hν_univ ▸ (ofReal_integral_eq_lintegral_ofReal hw_int
      (ae_of_all _ fun x ↦ hw_nonneg ‖x‖ (norm_nonneg x))) ▸ ENNReal.ofReal_lt_top⟩
  have hu_ν_int : Integrable u ν :=
    (integrable_withDensity_iff_integrable_smul hwn_meas).mpr
      (hi.congr (ae_of_all _ fun x ↦ (hwn_smul x).symm))
  have hν_eq := hu.integral_eq_measureReal_univ_smul_zero_of_isOrthogonalInvariantMeasure
    hν_orth hu_ν_int
  rw [integral_withDensity_eq_integral_smul hwn_meas] at hν_eq
  simp_rw [hwn_smul] at hν_eq
  rw [hν_eq]
  congr 1
  rw [measureReal_def, hν_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int
      (ae_of_all _ fun x ↦ hw_nonneg ‖x‖ (norm_nonneg x)),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hw_nonneg ‖x‖ (norm_nonneg x))]

end RadialMeanValue

/-! ### 4. Planar Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- The first coordinate functional $u(x) = x_0$ on $\mathbb{R}^2$ is globally harmonic. -/
theorem harmonicOnNhd_eval_zero_fin2 :
    HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) Set.univ := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  change HarmonicOnNhd (⇑L) Set.univ
  refine fun x _ ↦ ⟨L.contDiff.contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
  have hf : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [TauCeti.laplacian_eq_traceL, hf, fderiv_const_apply, map_zero, Pi.zero_apply]

/-- Positive planar witness for the Fefferman–Stein $L^p$ sub-mean-value inequality across the full
range $0 < p < \infty$: the harmonic coordinate function $u(x) = x_0$ on $\mathbb{R}^2$ satisfies
$|x_{0, 0}|^p \le C_{2, p}\,|B(x_0, R)|^{-1} \int_{B(x_0, R)} |x_0|^p\,\mathrm{d}x$. -/
theorem norm_rpow_eval_zero_le_setIntegral_ball_fin2
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R p : ℝ} (hp : 0 < p) (hR : 0 < R) :
    |x₀ 0| ^ p ≤ harmonicLpSubMeanConst 2 p *
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball x₀ R))⁻¹ *
        ∫ x in ball x₀ R, |x 0| ^ p := by
  simpa [finrank_euclideanSpace_fin, Real.norm_eq_abs] using
    (harmonicOnNhd_eval_zero_fin2.mono (subset_univ (closedBall x₀ R)))
      |>.norm_rpow_le_inv_measureReal_mul_setIntegral_ball_of_closedBall (μ := volume) hp hR

/-- Positive planar witness for the radially weighted harmonic mean-value identity: the Gaussian
integral $\int_{\mathbb{R}^2} e^{-\|x\|^2} x_0\,\mathrm{d}x$ vanishes identically. -/
theorem integral_exp_neg_norm_sq_mul_eval_zero_fin2 :
    ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x‖ ^ 2) * x 0 = 0 := by
  have horth : IsOrthogonalInvariantMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    isOrthogonalInvariantMeasure_of_isAddHaarMeasure _
  have hw_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (f := fun r : ℝ ↦ Real.exp (-r ^ 2))]
    exact ((integrable_mul_exp_neg_mul_sq one_pos).integrableOn (s := Ioi 0)).congr_fun
      (fun r _ ↦ by simp) measurableSet_Ioi
  have hprod_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x‖ ^ 2) • x 0) volume := by
    have hrad_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x‖ * Real.exp (-‖x‖ ^ 2)) volume := by
      rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (f := fun r : ℝ ↦ r * Real.exp (-r ^ 2))]
      refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := 2) (by norm_num)).congr_fun
        (fun r _ ↦ ?_) measurableSet_Ioi
      have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
      change r ^ (2 : ℝ) * Real.exp (-1 * r ^ 2) =
        r ^ (finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) • (r * Real.exp (-r ^ 2))
      rw [hd, pow_one, smul_eq_mul, Real.rpow_two, neg_one_mul]; ring
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2) • x 0 := by
      fun_prop
    refine hrad_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) (Real.exp_pos _).le
  simpa [smul_eq_mul] using
    harmonicOnNhd_eval_zero_fin2.integral_radial_smul_eq_of_isOrthogonalInvariantMeasure
      horth (w := fun r ↦ Real.exp (-r ^ 2)) (fun _ _ ↦ (Real.exp_pos _).le)
      (by fun_prop) hw_int hprod_int

/-- Sharpness witness on $\mathbb{R}^2$: the off-origin Dirac point mass $\mu = \delta_{(1, 0)}$ is
a finite Borel measure on $\mathbb{R}^2$ for which the entire harmonic coordinate map $u(x) = x_0$
is $\mu$-integrable yet violates $\int_{\mathbb{R}^2} u(x)\,\mathrm{d}\mu(x) = \mu(\mathbb{R}^2)
\bullet u(0)$. -/
theorem integral_dirac_single_eval_zero_ne_fin2 :
    (∫ x : EuclideanSpace ℝ (Fin 2), x 0
      ∂Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) ≠
      (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).real Set.univ •
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 0 := by
  simp [integral_dirac]

end Witnesses

end InnerProductSpace

namespace MeasureTheory

/-- Negative witness on $\mathbb{R}^2$: the off-origin Dirac point mass at $e_0 = (1, 0)$ is not
orthogonal-invariant. -/
theorem not_isOrthogonalInvariantMeasure_dirac_single_fin2 :
    ¬ IsOrthogonalInvariantMeasure
      (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro h
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have heval := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν {e₀})
    (h (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))))
  rw [Measure.map_dirac' (LinearIsometryEquiv.neg ℝ).continuous.measurable] at heval
  have hne : -e₀ ≠ e₀ := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [e₀] at h0; linarith
  simp [Measure.dirac_apply' _ (measurableSet_singleton e₀), Set.mem_singleton_iff, hne] at heval

end MeasureTheory
