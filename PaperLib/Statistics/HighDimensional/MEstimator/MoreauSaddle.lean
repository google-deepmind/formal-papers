module

public import PaperLib.Statistics.HighDimensional.MEstimator.NonlinearSystem.Defs
public import PaperLib.Statistics.HighDimensional.MEstimator.ScalarProx

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Moreau Envelope and Convex-Concave M-Estimator Saddle Potential

Foundational convex-analytic and calculus results for the scalar Moreau envelope
`moreauEnvelope ρ κ x = ρ (prox_{κ ρ}(x)) + (x - prox_{κ ρ}(x))^2 / (2 κ)` and the
two-variable convex-concave saddle potential
`mEstimatorSaddle ρ F γ α β = 𝔼[M_ρ(α Z + W; α / β) - ρ(W)] - α β γ / 2`
governing proportional high-dimensional M-estimation without any moment assumption on the
noise law `F`.

## Main declarations

* `ProbabilityTheory.moreauEnvelope`, `ProbabilityTheory.moreauEnvelope_def`,
  `ProbabilityTheory.moreauEnvelope_le`, `ProbabilityTheory.abs_sub_scalarProx_le_abs`,
  `ProbabilityTheory.scalarProx_zero_eq_zero`, `ProbabilityTheory.sub_scalarProx_eq_zero_iff`,
  `ProbabilityTheory.abs_scalarProx_sub_scalarProx_le`,
  `ProbabilityTheory.sq_sub_scalarProx_mono`.
* `ProbabilityTheory.moreauEnvelope_sub_le`, `ProbabilityTheory.moreauEnvelope_sub_ge`,
  `ProbabilityTheory.moreauEnvelope_convex_defect`, `ProbabilityTheory.moreauEnvelope_concave_beta`,
  `ProbabilityTheory.hasDerivAt_moreauEnvelope_beta`,
  `ProbabilityTheory.hasDerivAt_moreauEnvelope_alpha`.
* `ProbabilityTheory.mEstimatorSaddle`, `ProbabilityTheory.mEstimatorSaddle_def`,
  `ProbabilityTheory.convexOn_mEstimatorSaddle_alpha`,
  `ProbabilityTheory.concaveOn_mEstimatorSaddle_beta`,
  `ProbabilityTheory.mEstimatorSaddle_midpoint_defect`,
  `ProbabilityTheory.hasDerivAt_mEstimatorSaddle_beta`,
  `ProbabilityTheory.hasDerivAt_mEstimatorSaddle_alpha`,
  `ProbabilityTheory.isMEstimatorSystemSol_iff_saddle_deriv_zero`,
  `ProbabilityTheory.mEstimatorSaddle_ge`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Scalar Moreau envelope and proximal parameter regularity -/

section MoreauEnvelope

/-- Scalar Moreau envelope `M_ρ(x; κ) = ρ(prox_{κ ρ}(x)) + (x - prox_{κ ρ}(x)) ^ 2 / (2 * κ)`
for convex loss `ρ : ℝ → ℝ`, scale `κ : ℝ`, and argument `x : ℝ`. -/
def moreauEnvelope (ρ : ℝ → ℝ) (κ x : ℝ) : ℝ :=
  let p := scalarProx (fun u ↦ κ * ρ u) x
  ρ p + (x - p) ^ 2 / (2 * κ)

/-- Definitional unfolding of `moreauEnvelope`. -/
theorem moreauEnvelope_def (ρ : ℝ → ℝ) (κ x : ℝ) :
    moreauEnvelope ρ κ x =
      ρ (scalarProx (fun u ↦ κ * ρ u) x) +
        (x - scalarProx (fun u ↦ κ * ρ u) x) ^ 2 / (2 * κ) := by rfl

/-- Variational optimality of `moreauEnvelope`: for `0 < κ` and convex `ρ`,
`moreauEnvelope ρ κ x ≤ ρ u + (x - u) ^ 2 / (2 * κ)` for all `u : ℝ`. -/
theorem moreauEnvelope_le {ρ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hconv : ConvexOn ℝ univ ρ)
    (x u : ℝ) :
    moreauEnvelope ρ κ x ≤ ρ u + (x - u) ^ 2 / (2 * κ) := by
  have hle := scalarProx_le (hconv.smul hκ.le) x u
  simp only [smul_eq_mul] at hle
  rw [moreauEnvelope_def]
  have hdiv := div_le_div_of_nonneg_right hle hκ.le
  have h1 : ((x - scalarProx (fun u ↦ κ * ρ u) x) ^ 2 / 2 +
      κ * ρ (scalarProx (fun u ↦ κ * ρ u) x)) / κ =
      ρ (scalarProx (fun u ↦ κ * ρ u) x) +
        (x - scalarProx (fun u ↦ κ * ρ u) x) ^ 2 / (2 * κ) := by
    field_simp [hκ.ne']; ring
  have h2 : ((x - u) ^ 2 / 2 + κ * ρ u) / κ = ρ u + (x - u) ^ 2 / (2 * κ) := by
    field_simp [hκ.ne']; ring
  linarith

/-- If `ρ` is convex and minimized at `0`, then `(x - prox_{κ ρ}(x)) ^ 2 ≤ x ^ 2` for `κ ≥ 0`. -/
theorem sq_sub_scalarProx_le_sq {ρ : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ univ ρ)
    (hmin0 : ∀ u : ℝ, ρ 0 ≤ ρ u) (x : ℝ) :
    (x - scalarProx (fun u ↦ κ * ρ u) x) ^ 2 ≤ x ^ 2 := by
  have hle := scalarProx_le (hconv.smul hκ) x 0
  simp only [smul_eq_mul, sub_zero] at hle
  have hρ : κ * ρ 0 ≤ κ * ρ (scalarProx (fun u ↦ κ * ρ u) x) :=
    mul_le_mul_of_nonneg_left (hmin0 _) hκ
  linarith

/-- If `ρ` is convex and minimized at `0`, then `|x - prox_{κ ρ}(x)| ≤ |x|` for `κ ≥ 0`. -/
theorem abs_sub_scalarProx_le_abs {ρ : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ univ ρ)
    (hmin0 : ∀ u : ℝ, ρ 0 ≤ ρ u) (x : ℝ) :
    |x - scalarProx (fun u ↦ κ * ρ u) x| ≤ |x| := by
  have hsq := sq_sub_scalarProx_le_sq hκ hconv hmin0 x
  rw [← sq_abs (x - scalarProx (fun u ↦ κ * ρ u) x), ← sq_abs x] at hsq
  exact le_of_sq_le_sq hsq (abs_nonneg x)

/-- If `ρ` is convex and minimized at `0`, then `prox_{κ ρ}(0) = 0` for `κ ≥ 0`. -/
theorem scalarProx_zero_eq_zero {ρ : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ univ ρ)
    (hmin0 : ∀ u : ℝ, ρ 0 ≤ ρ u) :
    scalarProx (fun u ↦ κ * ρ u) 0 = 0 := by
  symm; refine scalarProx_unique (by simpa [smul_eq_mul] using hconv.smul hκ) fun u ↦ ?_
  have hρ : κ * ρ 0 ≤ κ * ρ u := mul_le_mul_of_nonneg_left (hmin0 u) hκ
  nlinarith [sq_nonneg (0 - u)]

/-- If `ρ` is convex and uniquely minimized at `0`, then for `κ > 0`,
`x - prox_{κ ρ}(x) = 0 ↔ x = 0`. -/
theorem sub_scalarProx_eq_zero_iff {ρ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hconv : ConvexOn ℝ univ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) (x : ℝ) :
    x - scalarProx (fun u ↦ κ * ρ u) x = 0 ↔ x = 0 := by
  have hmin0 : ∀ u : ℝ, ρ 0 ≤ ρ u := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hne
    · exact le_rfl
    · exact (hmin u hne).le
  constructor
  · intro h0
    have hpx : scalarProx (fun u ↦ κ * ρ u) x = x := by linarith
    have hsub := sub_scalarProx_mem_subdifferential (hconv.smul hκ.le) x 0
    simp only [smul_eq_mul] at hsub
    rw [hpx, sub_self, zero_mul, add_zero] at hsub
    have hle : ρ x ≤ ρ 0 := le_of_mul_le_mul_left hsub hκ
    by_contra hne
    linarith [hmin x hne]
  · rintro rfl
    rw [scalarProx_zero_eq_zero hκ.le hconv hmin0, sub_self]

/-- **Global Lipschitz continuity of `κ ↦ prox_{κ ρ}(x)` in the step-size parameter.**
For convex `L`-Lipschitz `ρ` and `κ₁, κ₂ > 0`,
`|prox_{κ₁ ρ}(x) - prox_{κ₂ ρ}(x)| ≤ |κ₁ - κ₂| * L`. -/
theorem abs_scalarProx_sub_scalarProx_le {ρ : ℝ → ℝ} {L κ₁ κ₂ : ℝ} (hL : 0 ≤ L)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith ⟨L, hL⟩ ρ) (x : ℝ) :
    |scalarProx (fun u ↦ κ₁ * ρ u) x - scalarProx (fun u ↦ κ₂ * ρ u) x| ≤ |κ₁ - κ₂| * L := by
  set p₁ := scalarProx (fun u ↦ κ₁ * ρ u) x
  set p₂ := scalarProx (fun u ↦ κ₂ * ρ u) x
  have h1 := sub_scalarProx_mem_subdifferential (hconv.smul hκ₁.le) x p₂
  have h2 := sub_scalarProx_mem_subdifferential (hconv.smul hκ₂.le) x p₁
  simp only [smul_eq_mul] at h1 h2
  have h1' : ρ p₁ + ((x - p₁) / κ₁) * (p₂ - p₁) ≤ ρ p₂ := by
    have := div_le_div_of_nonneg_right h1 hκ₁.le
    have ha : (κ₁ * ρ p₁ + (x - p₁) * (p₂ - p₁)) / κ₁ = ρ p₁ + ((x - p₁) / κ₁) * (p₂ - p₁) := by
      field_simp [hκ₁.ne']
    have hb : (κ₁ * ρ p₂) / κ₁ = ρ p₂ := mul_div_cancel_left₀ _ hκ₁.ne'
    linarith
  have h2' : ρ p₂ + ((x - p₂) / κ₂) * (p₁ - p₂) ≤ ρ p₁ := by
    have := div_le_div_of_nonneg_right h2 hκ₂.le
    have ha : (κ₂ * ρ p₂ + (x - p₂) * (p₁ - p₂)) / κ₂ = ρ p₂ + ((x - p₂) / κ₂) * (p₁ - p₂) := by
      field_simp [hκ₂.ne']
    have hb : (κ₂ * ρ p₁) / κ₂ = ρ p₁ := mul_div_cancel_left₀ _ hκ₂.ne'
    linarith
  have hmono : 0 ≤ ((x - p₁) / κ₁ - (x - p₂) / κ₂) * (p₁ - p₂) := by linarith
  have hmul := mul_nonneg hκ₂.le hmono
  have hid : κ₂ * (((x - p₁) / κ₁ - (x - p₂) / κ₂) * (p₁ - p₂)) =
      ((κ₂ - κ₁) / κ₁ * (x - p₁)) * (p₁ - p₂) - (p₁ - p₂) ^ 2 := by
    field_simp [hκ₁.ne', hκ₂.ne']; ring
  rw [hid] at hmul
  have hsq : (p₁ - p₂) ^ 2 ≤ ((κ₂ - κ₁) / κ₁ * (x - p₁)) * (p₁ - p₂) := by linarith
  have hbd : |(κ₂ - κ₁) / κ₁ * (x - p₁)| ≤ |κ₁ - κ₂| * L := by
    rw [abs_mul, abs_div, abs_of_pos hκ₁, abs_sub_comm]
    have hxp := abs_sub_scalarProx_mul_le hκ₁.le hL hconv hLip x
    calc |κ₁ - κ₂| / κ₁ * |x - p₁|
        ≤ |κ₁ - κ₂| / κ₁ * (κ₁ * L) := mul_le_mul_of_nonneg_left hxp (by positivity)
      _ = |κ₁ - κ₂| * L := by field_simp [hκ₁.ne']
  rcases eq_or_ne (p₁ - p₂) 0 with h0 | hne
  · rw [h0, abs_zero]; positivity
  · have hpos : 0 < |p₁ - p₂| := abs_pos.2 hne
    have hle1 : |p₁ - p₂| ^ 2 ≤ (|κ₁ - κ₂| * L) * |p₁ - p₂| := by
      calc |p₁ - p₂| ^ 2 = (p₁ - p₂) ^ 2 := sq_abs _
        _ ≤ ((κ₂ - κ₁) / κ₁ * (x - p₁)) * (p₁ - p₂) := hsq
        _ ≤ |((κ₂ - κ₁) / κ₁ * (x - p₁)) * (p₁ - p₂)| := le_abs_self _
        _ = |(κ₂ - κ₁) / κ₁ * (x - p₁)| * |p₁ - p₂| := abs_mul _ _
        _ ≤ (|κ₁ - κ₂| * L) * |p₁ - p₂| := mul_le_mul_of_nonneg_right hbd hpos.le
    rw [sq] at hle1
    exact le_of_mul_le_mul_right hle1 hpos

/-- Monotonicity of squared proximal residuals in `κ > 0`: for convex `ρ` and `0 < κ₁ ≤ κ₂`,
`(x - prox_{κ₁ ρ}(x)) ^ 2 ≤ (x - prox_{κ₂ ρ}(x)) ^ 2`. -/
theorem sq_sub_scalarProx_mono {ρ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (h12 : κ₁ ≤ κ₂)
    (hconv : ConvexOn ℝ univ ρ) (x : ℝ) :
    (x - scalarProx (fun u ↦ κ₁ * ρ u) x) ^ 2 ≤ (x - scalarProx (fun u ↦ κ₂ * ρ u) x) ^ 2 := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hκ₂ : 0 < κ₂ := hκ₁.trans hlt
    have h1 := moreauEnvelope_le hκ₁ hconv x (scalarProx (fun u ↦ κ₂ * ρ u) x)
    have h2 := moreauEnvelope_le hκ₂ hconv x (scalarProx (fun u ↦ κ₁ * ρ u) x)
    rw [moreauEnvelope_def] at h1 h2
    have hdiff : (x - scalarProx (fun u ↦ κ₁ * ρ u) x) ^ 2 * (1 / (2 * κ₁) - 1 / (2 * κ₂)) ≤
        (x - scalarProx (fun u ↦ κ₂ * ρ u) x) ^ 2 * (1 / (2 * κ₁) - 1 / (2 * κ₂)) := by
      have ha : (x - scalarProx (fun u ↦ κ₁ * ρ u) x) ^ 2 / (2 * κ₁) -
          (x - scalarProx (fun u ↦ κ₁ * ρ u) x) ^ 2 / (2 * κ₂) =
          (x - scalarProx (fun u ↦ κ₁ * ρ u) x) ^ 2 * (1 / (2 * κ₁) - 1 / (2 * κ₂)) := by ring
      have hb : (x - scalarProx (fun u ↦ κ₂ * ρ u) x) ^ 2 / (2 * κ₁) -
          (x - scalarProx (fun u ↦ κ₂ * ρ u) x) ^ 2 / (2 * κ₂) =
          (x - scalarProx (fun u ↦ κ₂ * ρ u) x) ^ 2 * (1 / (2 * κ₁) - 1 / (2 * κ₂)) := by ring
      linarith
    have hpos : 0 < 1 / (2 * κ₁) - 1 / (2 * κ₂) := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact le_of_mul_le_mul_right hdiff hpos

/-- Upper bound on the shifted Moreau envelope, independent of `w`:
`M_ρ(α z + w; α / β) - ρ w ≤ α * β / 2 * z ^ 2`. -/
theorem moreauEnvelope_sub_le {ρ : ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hconv : ConvexOn ℝ univ ρ) (z w : ℝ) :
    moreauEnvelope ρ (α / β) (α * z + w) - ρ w ≤ α * β / 2 * z ^ 2 := by
  have hle := moreauEnvelope_le (div_pos hα hβ) hconv (α * z + w) w
  have halg : (α * z + w - w) ^ 2 / (2 * (α / β)) = α * β / 2 * z ^ 2 := by
    field_simp [hα.ne', hβ.ne']; ring
  linarith

/-- Lower bound on the shifted Moreau envelope, independent of `w`:
`-L * α * |z| - α * L ^ 2 / (2 * β) ≤ M_ρ(α z + w; α / β) - ρ w`. -/
theorem moreauEnvelope_sub_ge {ρ : ℝ → ℝ} {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 < β)
    (hLip : LipschitzWith ⟨L, hL⟩ ρ) (z w : ℝ) :
    -L * α * |z| - α * L ^ 2 / (2 * β) ≤ moreauEnvelope ρ (α / β) (α * z + w) - ρ w := by
  rw [moreauEnvelope_def]
  set p := scalarProx (fun u ↦ (α / β) * ρ u) (α * z + w)
  have hdist : |ρ p - ρ w| ≤ L * |p - w| := by
    have h0 := hLip.dist_le_mul p w; rwa [Real.dist_eq, Real.dist_eq] at h0
  have htri : |p - w| ≤ |α * z| + |α * z + w - p| := by
    calc |p - w| = |α * z - (α * z + w - p)| := by ring_nf
      _ ≤ |α * z| + |α * z + w - p| := abs_sub _ _
  have habs_az : |α * z| = α * |z| := by rw [abs_mul, abs_of_pos hα]
  have hlip_lo : -L * α * |z| - L * |α * z + w - p| ≤ ρ p - ρ w := by
    have h1 := (neg_le_of_abs_le hdist)
    have h2 : L * |p - w| ≤ L * (α * |z| + |α * z + w - p|) :=
      mul_le_mul_of_nonneg_left (habs_az ▸ htri) hL
    linarith
  have hsq_comp : -(α * L ^ 2 / (2 * β)) ≤
      (α * z + w - p) ^ 2 / (2 * (α / β)) - L * |α * z + w - p| := by
    have hcomp : 0 ≤ (√(β / (2 * α)) * |α * z + w - p| - L / (2 * √(β / (2 * α)))) ^ 2 :=
      sq_nonneg _
    have hs_pos : 0 < √(β / (2 * α)) := Real.sqrt_pos.2 (by positivity)
    have hsq_s : √(β / (2 * α)) ^ 2 = β / (2 * α) := Real.sq_sqrt (by positivity)
    have hexp : (√(β / (2 * α)) * |α * z + w - p| - L / (2 * √(β / (2 * α)))) ^ 2 =
        (α * z + w - p) ^ 2 / (2 * (α / β)) - L * |α * z + w - p| + α * L ^ 2 / (2 * β) := by
      have h1 : (√(β / (2 * α)) * |α * z + w - p|) ^ 2 = (α * z + w - p) ^ 2 / (2 * (α / β)) := by
        rw [mul_pow, hsq_s, sq_abs]; field_simp [hα.ne', hβ.ne']
      have h2 : 2 * (√(β / (2 * α)) * |α * z + w - p|) * (L / (2 * √(β / (2 * α)))) =
          L * |α * z + w - p| := by field_simp [hs_pos.ne']
      have h3 : (L / (2 * √(β / (2 * α)))) ^ 2 = α * L ^ 2 / (2 * β) := by
        rw [div_pow, mul_pow, hsq_s]; field_simp [hα.ne', hβ.ne']
      linarith [sub_sq (√(β / (2 * α)) * |α * z + w - p|) (L / (2 * √(β / (2 * α))))]
    linarith
  have hneg : -α * L ^ 2 / (2 * β) = -(α * L ^ 2 / (2 * β)) := by ring
  linarith

/-- **Exact perspective convexity of the Moreau envelope with quadratic defect.** -/
theorem moreauEnvelope_convex_defect {ρ : ℝ → ℝ} {κ₁ κ₂ t : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hconv : ConvexOn ℝ univ ρ) (x₁ x₂ : ℝ) :
    let κ := (1 - t) * κ₁ + t * κ₂
    let x := (1 - t) * x₁ + t * x₂
    let r₁ := x₁ - scalarProx (fun u ↦ κ₁ * ρ u) x₁
    let r₂ := x₂ - scalarProx (fun u ↦ κ₂ * ρ u) x₂
    moreauEnvelope ρ κ x + t * (1 - t) * κ₁ * κ₂ / (2 * κ) * (r₁ / κ₁ - r₂ / κ₂) ^ 2 ≤
      (1 - t) * moreauEnvelope ρ κ₁ x₁ + t * moreauEnvelope ρ κ₂ x₂ := by
  intro κ x r₁ r₂
  have hκ : 0 < κ := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa [κ] using hκ₁
    · nlinarith
  set p₁ := scalarProx (fun u ↦ κ₁ * ρ u) x₁
  set p₂ := scalarProx (fun u ↦ κ₂ * ρ u) x₂
  set p := (1 - t) * p₁ + t * p₂
  have hle := moreauEnvelope_le hκ hconv x p
  have hρ : ρ p ≤ (1 - t) * ρ p₁ + t * ρ p₂ := by
    simpa [p, smul_eq_mul] using hconv.2 (mem_univ p₁) (mem_univ p₂) (by linarith) ht0 (by ring)
  have hxp : x - p = (1 - t) * r₁ + t * r₂ := by dsimp only [x, p, r₁, r₂]; ring
  have hid : (1 - t) * (r₁ ^ 2 / (2 * κ₁)) + t * (r₂ ^ 2 / (2 * κ₂)) -
      ((1 - t) * r₁ + t * r₂) ^ 2 / (2 * κ) =
      t * (1 - t) * κ₁ * κ₂ / (2 * κ) * (r₁ / κ₁ - r₂ / κ₂) ^ 2 := by
    have hκ_def : κ = (1 - t) * κ₁ + t * κ₂ := rfl
    rw [hκ_def]
    have hκ' : (1 - t) * κ₁ + t * κ₂ ≠ 0 := hκ.ne'
    field_simp [hκ₁.ne', hκ₂.ne', hκ']; ring
  rw [moreauEnvelope_def ρ κ₁ x₁, moreauEnvelope_def ρ κ₂ x₂]
  rw [hxp] at hle
  linarith

/-- Concavity of `β ↦ moreauEnvelope ρ (α / β) x` on `(0, ∞)`. -/
theorem moreauEnvelope_concave_beta {ρ : ℝ → ℝ} {α β₁ β₂ t : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hconv : ConvexOn ℝ univ ρ) (x : ℝ) :
    (1 - t) * moreauEnvelope ρ (α / β₁) x + t * moreauEnvelope ρ (α / β₂) x ≤
      moreauEnvelope ρ (α / ((1 - t) * β₁ + t * β₂)) x := by
  set β := (1 - t) * β₁ + t * β₂
  have hβ : 0 < β := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa [β] using hβ₁
    · nlinarith
  set p := scalarProx (fun u ↦ (α / β) * ρ u) x
  have h1 := moreauEnvelope_le (div_pos hα hβ₁) hconv x p
  have h2 := moreauEnvelope_le (div_pos hα hβ₂) hconv x p
  have hcomb : (1 - t) * (ρ p + (x - p) ^ 2 / (2 * (α / β₁))) +
      t * (ρ p + (x - p) ^ 2 / (2 * (α / β₂))) =
      ρ p + (x - p) ^ 2 / (2 * (α / β)) := by
    have hβ_def : β = (1 - t) * β₁ + t * β₂ := rfl
    rw [hβ_def]; field_simp [hα.ne', hβ₁.ne', hβ₂.ne']; ring
  rw [moreauEnvelope_def ρ (α / β) x]
  nlinarith

/-- Pointwise derivative of `β ↦ moreauEnvelope ρ (α / β) x` at `β > 0`. -/
theorem hasDerivAt_moreauEnvelope_beta {ρ : ℝ → ℝ} {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ) (x : ℝ) :
    HasDerivAt (fun β' ↦ moreauEnvelope ρ (α / β') x)
      ((x - scalarProx (fun u ↦ (α / β) * ρ u) x) ^ 2 / (2 * α)) β := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set r₀ := x - scalarProx (fun u ↦ (α / β) * ρ u) x
  have hcont_r : ContinuousAt (fun t : ℝ ↦ x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (β / 2) (ε * β ^ 2 / (2 * α * (L + 1))), by positivity, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    have ht1 : |t| < β / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < ε * β ^ 2 / (2 * α * (L + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
    have hbt : β / 2 < β + t := by linarith [(abs_lt.1 ht1).1]
    have hbt_pos : 0 < β + t := by linarith
    rw [Real.dist_eq, add_zero]
    have hsub : (x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x) -
        (x - scalarProx (fun u ↦ (α / β) * ρ u) x) =
        scalarProx (fun u ↦ (α / β) * ρ u) x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x := by
      ring
    rw [hsub]
    have hlip_p := abs_scalarProx_sub_scalarProx_le hL (div_pos hα hβ) (div_pos hα hbt_pos)
      hconv hLip x
    have hdiff : |α / β - α / (β + t)| = α * |t| / (β * (β + t)) := by
      rw [show α / β - α / (β + t) = α * t / (β * (β + t)) by
          field_simp [hβ.ne', hbt_pos.ne']; ring,
        abs_div, abs_mul, abs_of_pos hα, abs_of_pos (mul_pos hβ hbt_pos)]
    rw [hdiff] at hlip_p
    have hden : β ^ 2 / 2 ≤ β * (β + t) := by nlinarith
    have hle1 : α * |t| / (β * (β + t)) * L ≤ (2 * α * (L + 1) / β ^ 2) * |t| := by
      have h1 : α * |t| / (β * (β + t)) ≤ α * |t| / (β ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h2 : α * |t| / (β ^ 2 / 2) * L ≤ α * |t| / (β ^ 2 / 2) * (L + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : α * |t| / (β ^ 2 / 2) * (L + 1) = (2 * α * (L + 1) / β ^ 2) * |t| := by
        field_simp [hβ.ne']
      exact (mul_le_mul_of_nonneg_right h1 hL).trans (h2.trans_eq h3)
    have hlt_eps : (2 * α * (L + 1) / β ^ 2) * |t| < ε := by
      have hpos_c : 0 < 2 * α * (L + 1) := by positivity
      have h1 := mul_lt_mul_of_pos_left ht2 (div_pos hpos_c (sq_pos_of_pos hβ))
      have h2 : (2 * α * (L + 1) / β ^ 2) * (ε * β ^ 2 / (2 * α * (L + 1))) = ε := by
        field_simp [hpos_c.ne', hβ.ne']
      linarith
    exact hlip_p.trans_lt (hle1.trans_lt hlt_eps)
  have htend_r : Tendsto (fun t : ℝ ↦
      (x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x) ^ 2 / (2 * α))
      (𝓝[≠] 0) (𝓝 (r₀ ^ 2 / (2 * α))) := by
    have h1 : ContinuousAt (fun t : ℝ ↦
        (x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x) ^ 2 / (2 * α)) 0 :=
      (hcont_r.pow 2).div_const (2 * α)
    simpa [r₀] using h1.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t ↦ min (r₀ ^ 2 / (2 * α))
      ((x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x) ^ 2 / (2 * α)))
    (h := fun t ↦ max (r₀ ^ 2 / (2 * α))
      ((x - scalarProx (fun u ↦ (α / (β + t)) * ρ u) x) ^ 2 / (2 * α)))
    (by
      have h := (tendsto_const_nhds (x := r₀ ^ 2 / (2 * α))).min htend_r
      rwa [min_self] at h)
    (by
      have h := (tendsto_const_nhds (x := r₀ ^ 2 / (2 * α))).max htend_r
      rwa [max_self] at h) ?_ ?_
  all_goals
    have hmem : Ioo (-(β / 2)) (β / 2) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by linarith) (by linarith)) {0}
    filter_upwards [hmem] with t ht
    have ht_ne : t ≠ 0 := ht.2
    have hbt : 0 < β + t := by linarith [ht.1.1]
    set p₀ := scalarProx (fun u ↦ (α / β) * ρ u) x
    set pt := scalarProx (fun u ↦ (α / (β + t)) * ρ u) x
    have hup := moreauEnvelope_le (div_pos hα hbt) hconv x p₀
    have hlo := moreauEnvelope_le (div_pos hα hβ) hconv x pt
    rw [moreauEnvelope_def] at hup hlo
    have hup' : moreauEnvelope ρ (α / (β + t)) x - moreauEnvelope ρ (α / β) x ≤
        t * (r₀ ^ 2 / (2 * α)) := by
      rw [moreauEnvelope_def, moreauEnvelope_def]
      have halg : (x - p₀) ^ 2 / (2 * (α / (β + t))) - (x - p₀) ^ 2 / (2 * (α / β)) =
          t * (r₀ ^ 2 / (2 * α)) := by
        dsimp only [r₀, p₀]; field_simp [hα.ne', hβ.ne', hbt.ne']; ring
      linarith
    have hlo' : t * ((x - pt) ^ 2 / (2 * α)) ≤
        moreauEnvelope ρ (α / (β + t)) x - moreauEnvelope ρ (α / β) x := by
      rw [moreauEnvelope_def, moreauEnvelope_def]
      have halg : (x - pt) ^ 2 / (2 * (α / (β + t))) - (x - pt) ^ 2 / (2 * (α / β)) =
          t * ((x - pt) ^ 2 / (2 * α)) := by
        field_simp [hα.ne', hβ.ne', hbt.ne']; ring
      linarith
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · have h1 : r₀ ^ 2 / (2 * α) ≤
          t⁻¹ * (moreauEnvelope ρ (α / (β + t)) x - moreauEnvelope ρ (α / β) x) := by
        have := mul_le_mul_of_nonpos_left hup' (inv_neg_iff.2 hneg).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      have h2 : t⁻¹ * (moreauEnvelope ρ (α / (β + t)) x - moreauEnvelope ρ (α / β) x) ≤
          (x - pt) ^ 2 / (2 * α) := by
        have := mul_le_mul_of_nonpos_left hlo' (inv_neg_iff.2 hneg).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      first | exact (min_le_left _ _).trans h1 | exact h2.trans (le_max_right _ _)
    · have h1 : (x - pt) ^ 2 / (2 * α) ≤
          t⁻¹ * (moreauEnvelope ρ (α / (β + t)) x - moreauEnvelope ρ (α / β) x) := by
        have := mul_le_mul_of_nonneg_left hlo' (inv_pos.2 hpos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      have h2 : t⁻¹ * (moreauEnvelope ρ (α / (β + t)) x - moreauEnvelope ρ (α / β) x) ≤
          r₀ ^ 2 / (2 * α) := by
        have := mul_le_mul_of_nonneg_left hup' (inv_pos.2 hpos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      first | exact (min_le_right _ _).trans h1 | exact h2.trans (le_max_left _ _)

/-- Pointwise derivative of `α ↦ moreauEnvelope ρ (α / β) (α * z + w)` at `α > 0`. -/
theorem hasDerivAt_moreauEnvelope_alpha {ρ : ℝ → ℝ} {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ) (z w : ℝ) :
    HasDerivAt (fun α' ↦ moreauEnvelope ρ (α' / β) (α' * z + w))
      (let r := (α * z + w) - scalarProx (fun u ↦ (α / β) * ρ u) (α * z + w)
       (β / α) * r * z - (β / (2 * α ^ 2)) * r ^ 2) α := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set r₀ := (α * z + w) - scalarProx (fun u ↦ (α / β) * ρ u) (α * z + w)
  have hcont_r : ContinuousAt (fun t : ℝ ↦
      ((α + t) * z + w) - scalarProx (fun u ↦ ((α + t) / β) * ρ u) ((α + t) * z + w)) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (α / 2) (ε / (|z| + L / β + 1)), by positivity, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    have ht1 : |t| < α / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < ε / (|z| + L / β + 1) := lt_of_lt_of_le ht (min_le_right _ _)
    have hat : 0 < α + t := by linarith [(abs_lt.1 ht1).1]
    rw [Real.dist_eq, add_zero]
    set x₀ := α * z + w
    set xt := (α + t) * z + w
    set κ₀ := α / β
    set κt := (α + t) / β
    have htri : |(xt - scalarProx (fun u ↦ κt * ρ u) xt) -
        (x₀ - scalarProx (fun u ↦ κ₀ * ρ u) x₀)| ≤
        |(xt - scalarProx (fun u ↦ κt * ρ u) xt) - (x₀ - scalarProx (fun u ↦ κt * ρ u) x₀)| +
        |scalarProx (fun u ↦ κ₀ * ρ u) x₀ - scalarProx (fun u ↦ κt * ρ u) x₀| := by
      calc _ = |((xt - scalarProx (fun u ↦ κt * ρ u) xt) -
              (x₀ - scalarProx (fun u ↦ κt * ρ u) x₀)) +
              (scalarProx (fun u ↦ κ₀ * ρ u) x₀ - scalarProx (fun u ↦ κt * ρ u) x₀)| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have h1 : |(xt - scalarProx (fun u ↦ κt * ρ u) xt) -
        (x₀ - scalarProx (fun u ↦ κt * ρ u) x₀)| ≤ |t| * |z| := by
      have h0 := (lipschitzWith_id_sub_scalarProx (hconv.smul (div_pos hat hβ).le)).dist_le_mul
        xt x₀
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h0
      have hxx : xt - x₀ = t * z := by dsimp only [xt, x₀]; ring
      rwa [hxx, abs_mul] at h0
    have h2 : |scalarProx (fun u ↦ κ₀ * ρ u) x₀ - scalarProx (fun u ↦ κt * ρ u) x₀| ≤
        |t| * (L / β) := by
      have h0 := abs_scalarProx_sub_scalarProx_le hL (div_pos hα hβ) (div_pos hat hβ) hconv hLip x₀
      have hkk : |κ₀ - κt| = |t| / β := by
        dsimp only [κ₀, κt]
        rw [show α / β - (α + t) / β = -(t / β) by ring, abs_neg, abs_div, abs_of_pos hβ]
      rw [hkk] at h0; exact h0.trans_eq (by ring)
    have hsum : |t| * |z| + |t| * (L / β) ≤ |t| * (|z| + L / β + 1) := by nlinarith [abs_nonneg t]
    have hlt_eps : |t| * (|z| + L / β + 1) < ε := by
      have hc : 0 < |z| + L / β + 1 := by positivity
      exact (lt_div_iff₀ hc).1 ht2
    exact htri.trans_lt ((add_le_add h1 h2).trans_lt (hsum.trans_lt hlt_eps))
  let R : ℝ → ℝ := fun t ↦
    ((α + t) * z + w) - scalarProx (fun u ↦ ((α + t) / β) * ρ u) ((α + t) * z + w)
  let U : ℝ → ℝ := fun t ↦
    β * r₀ * z / (α + t) - β * r₀ ^ 2 / (2 * α * (α + t)) + β * t * z ^ 2 / (2 * (α + t))
  let Lf : ℝ → ℝ := fun t ↦
    β * R t * z / α - β * (R t) ^ 2 / (2 * α * (α + t)) - β * t * z ^ 2 / (2 * α)
  set D := (β / α) * r₀ * z - (β / (2 * α ^ 2)) * r₀ ^ 2
  have hU_tend : Tendsto U (𝓝[≠] 0) (𝓝 D) := by
    have hc : ContinuousAt U 0 := by
      have hne : α + (0 : ℝ) ≠ 0 := by linarith
      exact (((continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).sub
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (mul_ne_zero (by positivity) hne))).add
        ((continuousAt_const.mul continuousAt_id |>.mul continuousAt_const).div
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (mul_ne_zero two_ne_zero hne)))
    have hU0 : U 0 = D := by dsimp only [U, D]; field_simp [hα.ne']; ring
    simpa [hU0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hL_tend : Tendsto Lf (𝓝[≠] 0) (𝓝 D) := by
    have hc : ContinuousAt Lf 0 := by
      have hne : α + (0 : ℝ) ≠ 0 := by linarith
      exact (((continuousAt_const.mul hcont_r |>.mul continuousAt_const).div_const α).sub
        ((continuousAt_const.mul (hcont_r.pow 2)).div
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (mul_ne_zero (by positivity) hne))).sub
        ((continuousAt_const.mul continuousAt_id |>.mul continuousAt_const).div_const (2 * α))
    have hL0 : Lf 0 = D := by
      dsimp only [Lf, R, D, r₀]; rw [add_zero]; field_simp [hα.ne']; ring
    simpa [hL0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t ↦ min (Lf t) (U t)) (h := fun t ↦ max (Lf t) (U t))
    (by simpa using hL_tend.min hU_tend) (by simpa using hL_tend.max hU_tend) ?_ ?_
  all_goals
    have hmem : Ioo (-(α / 2)) (α / 2) \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by linarith) (by linarith)) {0}
    filter_upwards [hmem] with t ht
    have ht_ne : t ≠ 0 := ht.2
    have hat : 0 < α + t := by linarith [ht.1.1]
    set p₀ := scalarProx (fun u ↦ (α / β) * ρ u) (α * z + w)
    set pt := scalarProx (fun u ↦ ((α + t) / β) * ρ u) ((α + t) * z + w)
    have hup := moreauEnvelope_le (div_pos hat hβ) hconv ((α + t) * z + w) p₀
    have hlo := moreauEnvelope_le (div_pos hα hβ) hconv (α * z + w) pt
    rw [moreauEnvelope_def] at hup hlo
    have hup' : moreauEnvelope ρ ((α + t) / β) ((α + t) * z + w) -
        moreauEnvelope ρ (α / β) (α * z + w) ≤ t * U t := by
      rw [moreauEnvelope_def, moreauEnvelope_def]
      have hx_diff : (α + t) * z + w - p₀ = r₀ + t * z := by dsimp only [r₀, p₀]; ring
      have halg : (r₀ + t * z) ^ 2 / (2 * ((α + t) / β)) - r₀ ^ 2 / (2 * (α / β)) = t * U t := by
        dsimp only [U]; field_simp [hα.ne', hat.ne', hβ.ne']; ring
      rw [hx_diff] at hup
      change ρ pt + _ - (ρ p₀ + r₀ ^ 2 / (2 * (α / β))) ≤ t * U t
      linarith
    have hlo' : t * Lf t ≤ moreauEnvelope ρ ((α + t) / β) ((α + t) * z + w) -
        moreauEnvelope ρ (α / β) (α * z + w) := by
      rw [moreauEnvelope_def, moreauEnvelope_def]
      have hx_diff : α * z + w - pt = R t - t * z := by dsimp only [R, pt]; ring
      have halg : (R t) ^ 2 / (2 * ((α + t) / β)) - (R t - t * z) ^ 2 / (2 * (α / β)) =
          t * Lf t := by
        dsimp only [Lf]; field_simp [hα.ne', hat.ne', hβ.ne']; ring
      rw [hx_diff] at hlo
      change t * Lf t ≤ ρ pt + (R t) ^ 2 / (2 * ((α + t) / β)) - (ρ p₀ + _)
      linarith
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne ht_ne with hneg | hpos
    · have h1 : U t ≤ t⁻¹ * (moreauEnvelope ρ ((α + t) / β) ((α + t) * z + w) -
          moreauEnvelope ρ (α / β) (α * z + w)) := by
        have := mul_le_mul_of_nonpos_left hup' (inv_neg_iff.2 hneg).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      have h2 : t⁻¹ * (moreauEnvelope ρ ((α + t) / β) ((α + t) * z + w) -
          moreauEnvelope ρ (α / β) (α * z + w)) ≤ Lf t := by
        have := mul_le_mul_of_nonpos_left hlo' (inv_neg_iff.2 hneg).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      first | exact (min_le_right _ _).trans h1 | exact h2.trans (le_max_left _ _)
    · have h1 : Lf t ≤ t⁻¹ * (moreauEnvelope ρ ((α + t) / β) ((α + t) * z + w) -
          moreauEnvelope ρ (α / β) (α * z + w)) := by
        have := mul_le_mul_of_nonneg_left hlo' (inv_pos.2 hpos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      have h2 : t⁻¹ * (moreauEnvelope ρ ((α + t) / β) ((α + t) * z + w) -
          moreauEnvelope ρ (α / β) (α * z + w)) ≤ U t := by
        have := mul_le_mul_of_nonneg_left hup' (inv_pos.2 hpos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at this
      first | exact (min_le_left _ _).trans h1 | exact h2.trans (le_max_right _ _)

end MoreauEnvelope

/-! ### 2. Convex-concave saddle potential `mEstimatorSaddle` -/

section SaddlePotential

/-- Convex-concave saddle potential
`Ψ(α, β) = 𝔼[M_ρ(α Z + W; α / β) - ρ(W)] - α * β * γ / 2`
characterizing positive solutions of the proportional-asymptotic M-estimator system. -/
def mEstimatorSaddle (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α β : ℝ) : ℝ :=
  (∫ p : ℝ × ℝ, (moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2)
      ∂((gaussianReal 0 1).prod F)) - α * β * γ / 2

/-- Definitional unfolding of `mEstimatorSaddle`. -/
theorem mEstimatorSaddle_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α β : ℝ) :
    mEstimatorSaddle ρ F γ α β =
      (∫ p : ℝ × ℝ, (moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2)
          ∂((gaussianReal 0 1).prod F)) - α * β * γ / 2 := by rfl

/-- Continuity of the shifted Moreau integrand on `ℝ × ℝ`. -/
theorem continuous_moreauEnvelope_sub {ρ : ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hconv : ConvexOn ℝ univ ρ) :
    Continuous (fun p : ℝ × ℝ ↦ moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2) := by
  have hρ_cont : Continuous ρ := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hκ_pos : 0 < α / β := div_pos hα hβ
  have hprox : Continuous (scalarProx (fun u ↦ (α / β) * ρ u)) :=
    (lipschitzWith_scalarProx (by simpa [smul_eq_mul] using hconv.smul hκ_pos.le)).continuous
  have hlin : Continuous (fun p : ℝ × ℝ ↦ α * p.1 + p.2) :=
    (continuous_const.mul continuous_fst).add continuous_snd
  simp only [moreauEnvelope_def]
  exact ((hρ_cont.comp (hprox.comp hlin)).add
    (((hlin.sub (hprox.comp hlin)).pow 2).div_const (2 * (α / β)))).sub
    (hρ_cont.comp continuous_snd)

/-- Product integrability of the shifted Moreau integrand for convex `L`-Lipschitz `ρ` and
arbitrary probability measure `F` (no moments of `F` required). -/
theorem integrable_moreauEnvelope_sub {ρ : ℝ → ℝ} {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    Integrable (fun p : ℝ × ℝ ↦ moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2)
      ((gaussianReal 0 1).prod F) := by
  have hsq : Integrable (fun g : ℝ ↦ g ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have habs : Integrable (fun g : ℝ ↦ |g|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      α * β / 2 * p.1 ^ 2 + L * α * |p.1| + α * L ^ 2 / (2 * β))
      ((gaussianReal 0 1).prod F) :=
    (((hsq.comp_fst F).const_mul (α * β / 2)).add
      ((habs.comp_fst F).const_mul (L * α))).add (integrable_const _)
  refine hdom.mono' (continuous_moreauEnvelope_sub hα hβ hconv).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hhi := moreauEnvelope_sub_le hα hβ hconv p.1 p.2
  have hlo := moreauEnvelope_sub_ge hL hα hβ hLip p.1 p.2
  constructor <;> nlinarith [sq_nonneg p.1, abs_nonneg p.1,
    show 0 ≤ α * β / 2 * p.1 ^ 2 by positivity,
    show 0 ≤ L * α * |p.1| by positivity,
    show 0 ≤ α * L ^ 2 / (2 * β) by positivity]

/-- Product integrability of squared proximal residuals under `(gaussianReal 0 1).prod F`. -/
theorem integrable_sq_sub_scalarProx {ρ : ℝ → ℝ} {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] (α : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
        ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) ^ 2)
      ((gaussianReal 0 1).prod F) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) ^ 2) :=
    ((lipschitzWith_id_sub_scalarProx (by simpa [smul_eq_mul] using hconv.smul hκ)).continuous.comp
      ((continuous_const.mul continuous_fst).add continuous_snd)).pow 2
  refine (integrable_const ((κ * L) ^ 2)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (_ - _)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_sub_scalarProx_mul_le hκ hL hconv hLip (α * p.1 + p.2)) 2

/-- Product integrability of proximal residuals multiplied by the Gaussian coordinate `p.1`. -/
theorem integrable_sub_scalarProx_mul_fst {ρ : ℝ → ℝ} {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] (α : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
        ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) * p.1)
      ((gaussianReal 0 1).prod F) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ * ρ u) (α * p.1 + p.2)) * p.1) :=
    ((lipschitzWith_id_sub_scalarProx (by simpa [smul_eq_mul] using hconv.smul hκ)).continuous.comp
      ((continuous_const.mul continuous_fst).add continuous_snd)).mul continuous_fst
  have habs := (TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst F
  refine (habs.const_mul (κ * L)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_sub_scalarProx_mul_le hκ hL hconv hLip (α * p.1 + p.2)) (abs_nonneg p.1)

/-- Convexity of `α ↦ mEstimatorSaddle ρ F γ α β` on `(0, ∞)`. -/
theorem convexOn_mEstimatorSaddle_alpha {ρ : ℝ → ℝ} {L γ β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    ConvexOn ℝ (Ioi 0) (fun α ↦ mEstimatorSaddle ρ F γ α β) := by
  refine ⟨convex_Ioi 0, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  have hα₁' : 0 < α₁ := hα₁
  have hα₂' : 0 < α₂ := hα₂
  have hα : 0 < a * α₁ + b * α₂ := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hα₁'
    · nlinarith
  have ha_eq : a = 1 - b := by linarith
  have hi := integrable_moreauEnvelope_sub hL hα hβ hconv hLip F
  have hi1 := integrable_moreauEnvelope_sub hL hα₁' hβ hconv hLip F
  have hi2 := integrable_moreauEnvelope_sub hL hα₂' hβ hconv hLip F
  have hmono := integral_mono hi ((hi1.const_mul a).add (hi2.const_mul b)) fun p ↦ by
    have hdef := moreauEnvelope_convex_defect (div_pos hα₁' hβ) (div_pos hα₂' hβ) hb
      (by linarith) hconv (α₁ * p.1 + p.2) (α₂ * p.1 + p.2)
    have hκ : (1 - b) * (α₁ / β) + b * (α₂ / β) = (a * α₁ + b * α₂) / β := by
      rw [ha_eq]; ring
    have hx : (1 - b) * (α₁ * p.1 + p.2) + b * (α₂ * p.1 + p.2) =
        (a * α₁ + b * α₂) * p.1 + p.2 := by rw [ha_eq]; ring
    have hpos : 0 ≤ b * (1 - b) * (α₁ / β) * (α₂ / β) /
        (2 * ((a * α₁ + b * α₂) / β)) *
        (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ (α₁ / β) * ρ u) (α₁ * p.1 + p.2)) / (α₁ / β) -
         ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ (α₂ / β) * ρ u) (α₂ * p.1 + p.2)) /
          (α₂ / β)) ^ 2 := by
      have h1mb : 0 ≤ 1 - b := by linarith
      have hκp : 0 < (a * α₁ + b * α₂) / β := div_pos hα hβ
      positivity
    dsimp only at hdef ⊢
    rw [hκ, hx] at hdef
    simp only [Pi.add_apply]
    have hρ_lin : a * ρ p.2 + b * ρ p.2 = ρ p.2 := by rw [← add_mul, hab, one_mul]
    rw [← ha_eq] at hdef hpos
    linarith
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul,
    integral_const_mul] at hmono
  simp only [mEstimatorSaddle_def, smul_eq_mul]
  have hlin : (a * α₁ + b * α₂) * β * γ / 2 = a * (α₁ * β * γ / 2) + b * (α₂ * β * γ / 2) := by
    ring
  linarith

/-- Concavity of `β ↦ mEstimatorSaddle ρ F γ α β` on `(0, ∞)`. -/
theorem concaveOn_mEstimatorSaddle_beta {ρ : ℝ → ℝ} {L γ α : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    ConcaveOn ℝ (Ioi 0) (fun β ↦ mEstimatorSaddle ρ F γ α β) := by
  refine ⟨convex_Ioi 0, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  have hβ₁' : 0 < β₁ := hβ₁
  have hβ₂' : 0 < β₂ := hβ₂
  have hβ : 0 < a * β₁ + b * β₂ := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hβ₁'
    · nlinarith
  have ha_eq : a = 1 - b := by linarith
  have hi := integrable_moreauEnvelope_sub hL hα hβ hconv hLip F
  have hi1 := integrable_moreauEnvelope_sub hL hα hβ₁' hconv hLip F
  have hi2 := integrable_moreauEnvelope_sub hL hα hβ₂' hconv hLip F
  have hmono := integral_mono ((hi1.const_mul a).add (hi2.const_mul b)) hi fun p ↦ by
    have hcc := moreauEnvelope_concave_beta hα hβ₁' hβ₂' hb (by linarith) hconv (α * p.1 + p.2)
    rw [← ha_eq] at hcc
    simp only [Pi.add_apply]
    have hρ_lin : a * ρ p.2 + b * ρ p.2 = ρ p.2 := by rw [← add_mul, hab, one_mul]
    linarith
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul,
    integral_const_mul] at hmono
  simp only [mEstimatorSaddle_def, smul_eq_mul]
  have hlin : α * (a * β₁ + b * β₂) * γ / 2 = a * (α * β₁ * γ / 2) + b * (α * β₂ * γ / 2) := by
    ring
  linarith

/-- Midpoint quadratic defect for `mEstimatorSaddle` in `α`, used to prove uniqueness of
solutions. -/
theorem mEstimatorSaddle_midpoint_defect {ρ : ℝ → ℝ} {L γ α₁ α₂ β : ℝ} (hL : 0 ≤ L)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith ⟨L, hL⟩ ρ) (F : Measure ℝ) [IsFiniteMeasure F] :
    let αm := (α₁ + α₂) / 2
    let κ₁ := α₁ / β
    let κ₂ := α₂ / β
    mEstimatorSaddle ρ F γ αm β +
      (κ₁ * κ₂ / (4 * (κ₁ + κ₂))) *
        ∫ p : ℝ × ℝ,
          (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
           ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
          ∂((gaussianReal 0 1).prod F) ≤
      (mEstimatorSaddle ρ F γ α₁ β + mEstimatorSaddle ρ F γ α₂ β) / 2 := by
  intro αm κ₁ κ₂
  have hαm : 0 < αm := by positivity
  have hκ₁ : 0 < κ₁ := div_pos hα₁ hβ
  have hκ₂ : 0 < κ₂ := div_pos hα₂ hβ
  have hi_m := integrable_moreauEnvelope_sub hL hαm hβ hconv hLip F
  have hi1 := integrable_moreauEnvelope_sub hL hα₁ hβ hconv hLip F
  have hi2 := integrable_moreauEnvelope_sub hL hα₂ hβ hconv hLip F
  let q : ℝ × ℝ → ℝ := fun p ↦
    (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
     ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
  have hq_cont : Continuous q := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        (α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) :=
      (lipschitzWith_id_sub_scalarProx (hconv.smul hκ₁.le)).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_snd)
    have hc2 : Continuous (fun p : ℝ × ℝ ↦
        (α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) :=
      (lipschitzWith_id_sub_scalarProx (hconv.smul hκ₂.le)).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_snd)
    exact ((hc1.div_const κ₁).sub (hc2.div_const κ₂)).pow 2
  have hq_int : Integrable q ((gaussianReal 0 1).prod F) := by
    refine (integrable_const ((2 * L) ^ 2)).mono' hq_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [q]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (_ - _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 : |((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁| ≤ L := by
      rw [abs_div, abs_of_pos hκ₁, div_le_iff₀ hκ₁]
      exact (abs_sub_scalarProx_mul_le hκ₁.le hL hconv hLip _).trans_eq (mul_comm _ _)
    have h2 : |((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂| ≤ L := by
      rw [abs_div, abs_of_pos hκ₂, div_le_iff₀ hκ₂]
      exact (abs_sub_scalarProx_mul_le hκ₂.le hL hconv hLip _).trans_eq (mul_comm _ _)
    exact (abs_sub _ _).trans (by linarith)
  set c := κ₁ * κ₂ / (4 * (κ₁ + κ₂))
  have hmono := integral_mono (hi_m.add (hq_int.const_mul c))
    ((hi1.const_mul (1 / 2)).add (hi2.const_mul (1 / 2))) fun p ↦ by
    have hdef := moreauEnvelope_convex_defect hκ₁ hκ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hconv (α₁ * p.1 + p.2) (α₂ * p.1 + p.2)
    have hκm : (1 - (1 / 2 : ℝ)) * κ₁ + (1 / 2 : ℝ) * κ₂ = αm / β := by
      dsimp only [κ₁, κ₂, αm]; ring
    have hxm : (1 - (1 / 2 : ℝ)) * (α₁ * p.1 + p.2) + (1 / 2 : ℝ) * (α₂ * p.1 + p.2) =
        αm * p.1 + p.2 := by dsimp only [αm]; ring
    have hc_eq : (1 / 2 : ℝ) * (1 - 1 / 2) * κ₁ * κ₂ / (2 * (αm / β)) = c := by
      dsimp only [c, κ₁, κ₂, αm]; field_simp [hβ.ne', (add_pos hα₁ hα₂).ne']; ring
    dsimp only at hdef ⊢
    rw [hκm, hxm, hc_eq] at hdef
    simp only [Pi.add_apply, q]
    linarith
  simp only [Pi.add_apply] at hmono
  rw [integral_add hi_m (hq_int.const_mul c), integral_const_mul,
    integral_add (hi1.const_mul (1 / 2)) (hi2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul] at hmono
  simp only [mEstimatorSaddle_def]
  have hlin : αm * β * γ / 2 = (α₁ * β * γ / 2 + α₂ * β * γ / 2) / 2 := by dsimp only [αm]; ring
  linarith

/-- Partial derivative of `mEstimatorSaddle` in `β > 0`. -/
theorem hasDerivAt_mEstimatorSaddle_beta {ρ : ℝ → ℝ} {L γ α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    HasDerivAt (fun β' ↦ mEstimatorSaddle ρ F γ α β')
      (((∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2
            ∂((gaussianReal 0 1).prod F)) - α ^ 2 * γ) / (2 * α)) β := by
  let μ := (gaussianReal 0 1).prod F
  let G : ℝ → ℝ × ℝ → ℝ := fun β' p ↦ moreauEnvelope ρ (α / β') (α * p.1 + p.2) - ρ p.2
  let G' : ℝ → ℝ × ℝ → ℝ := fun β' p ↦
    ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β') * ρ u) (α * p.1 + p.2)) ^ 2 / (2 * α)
  set B := α * L ^ 2 / (2 * (β / 2) ^ 2)
  have hdiff_int : HasDerivAt (fun β' ↦ ∫ p, G β' p ∂μ) (∫ p, G' β p ∂μ) β := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
      (bound := fun _ ↦ B) (s := Metric.ball β (β / 2))
      (Metric.ball_mem_nhds β (half_pos hβ)) ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
    · filter_upwards [Metric.ball_mem_nhds β (half_pos hβ)] with β' hβ'
      have hβ'_pos : 0 < β' := by
        rw [Metric.mem_ball, Real.dist_eq] at hβ'; linarith [(abs_lt.1 hβ').1]
      exact (continuous_moreauEnvelope_sub hα hβ'_pos hconv).aestronglyMeasurable
    · exact integrable_moreauEnvelope_sub hL hα hβ hconv hLip F
    · exact (((lipschitzWith_id_sub_scalarProx (hconv.smul (div_pos hα hβ).le)).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_snd)).pow 2 |>.div_const
        (2 * α)).aestronglyMeasurable
    · refine ae_of_all _ fun p β' hβ' ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hβ'
      have hβ'_ge : β / 2 < β' := by linarith [(abs_lt.1 hβ').1]
      have hβ'_pos : 0 < β' := by linarith
      dsimp only [G']
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hr := abs_sub_scalarProx_mul_le (div_pos hα hβ'_pos).le hL hconv hLip (α * p.1 + p.2)
      have hsq : ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β') * ρ u) (α * p.1 + p.2)) ^ 2 ≤
          ((α / β') * L) ^ 2 := by
        rw [← sq_abs (_ - _)]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      calc ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β') * ρ u) (α * p.1 + p.2)) ^ 2 / (2 * α)
          ≤ ((α / β') * L) ^ 2 / (2 * α) := div_le_div_of_nonneg_right hsq (by positivity)
        _ = α * L ^ 2 / (2 * β' ^ 2) := by field_simp [hα.ne', hβ'_pos.ne']
        _ ≤ B := by
            dsimp only [B]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by nlinarith)
    · refine ae_of_all _ fun p β' hβ' ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hβ'
      have hβ'_pos : 0 < β' := by linarith [(abs_lt.1 hβ').1]
      exact (hasDerivAt_moreauEnvelope_beta hL hα hβ'_pos hconv hLip (α * p.1 + p.2)).sub_const
        (ρ p.2)
  have hlin : HasDerivAt (fun β' ↦ α * β' * γ / 2) (α * γ / 2) β := by
    have h1 := ((hasDerivAt_id β).const_mul α |>.mul_const γ).div_const 2
    simpa [mul_assoc] using h1
  have hsub := hdiff_int.fun_sub hlin
  have heq_f : (fun β' ↦ (∫ p, G β' p ∂μ) - α * β' * γ / 2) =
      fun β' ↦ mEstimatorSaddle ρ F γ α β' := funext fun _ ↦ rfl
  have heq_d : (∫ p, G' β p ∂μ) - α * γ / 2 =
      ((∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2 ∂μ) -
        α ^ 2 * γ) / (2 * α) := by
    dsimp only [G']
    rw [integral_div]
    field_simp [hα.ne']
  rw [heq_f, heq_d] at hsub
  exact hsub

/-- Partial derivative of `mEstimatorSaddle` in `α > 0`. -/
theorem hasDerivAt_mEstimatorSaddle_alpha {ρ : ℝ → ℝ} {L γ α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    HasDerivAt (fun α' ↦ mEstimatorSaddle ρ F γ α' β)
      ((β / α) * (∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) * p.1
            ∂((gaussianReal 0 1).prod F)) -
       (β / (2 * α ^ 2)) * (∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2
            ∂((gaussianReal 0 1).prod F)) -
       β * γ / 2) α := by
  let μ := (gaussianReal 0 1).prod F
  let G : ℝ → ℝ × ℝ → ℝ := fun α' p ↦ moreauEnvelope ρ (α' / β) (α' * p.1 + p.2) - ρ p.2
  let G' : ℝ → ℝ × ℝ → ℝ := fun α' p ↦
    let r := (α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α' * p.1 + p.2)
    (β / α') * r * p.1 - (β / (2 * α' ^ 2)) * r ^ 2
  let bound : ℝ × ℝ → ℝ := fun p ↦ L * |p.1| + L ^ 2 / (2 * β)
  have hbound_int : Integrable bound μ :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst F).const_mul L).add
      (integrable_const _)
  have hdiff_int : HasDerivAt (fun α' ↦ ∫ p, G α' p ∂μ) (∫ p, G' α p ∂μ) α := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
      (bound := bound) (s := Metric.ball α (α / 2))
      (Metric.ball_mem_nhds α (half_pos hα)) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds α (half_pos hα)] with α' hα'
      have hα'_pos : 0 < α' := by
        rw [Metric.mem_ball, Real.dist_eq] at hα'; linarith [(abs_lt.1 hα').1]
      exact (continuous_moreauEnvelope_sub hα'_pos hβ hconv).aestronglyMeasurable
    · exact integrable_moreauEnvelope_sub hL hα hβ hconv hLip F
    · have hrc : Continuous (fun p : ℝ × ℝ ↦
          (α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) :=
        (lipschitzWith_id_sub_scalarProx (hconv.smul (div_pos hα hβ).le)).continuous.comp
          ((continuous_const.mul continuous_fst).add continuous_snd)
      exact (((continuous_const.mul hrc).mul continuous_fst).sub
        (continuous_const.mul (hrc.pow 2))).aestronglyMeasurable
    · refine ae_of_all _ fun p α' hα' ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hα'
      have hα'_pos : 0 < α' := by linarith [(abs_lt.1 hα').1]
      dsimp only [G', bound]
      set r := (α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α' * p.1 + p.2)
      have hr := abs_sub_scalarProx_mul_le (div_pos hα'_pos hβ).le hL hconv hLip (α' * p.1 + p.2)
      rw [Real.norm_eq_abs]
      have h1 : |(β / α') * r * p.1| ≤ L * |p.1| := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hβ hα'_pos)]
        have ha : β / α' * |r| ≤ L := by
          calc β / α' * |r| ≤ β / α' * ((α' / β) * L) :=
                mul_le_mul_of_nonneg_left hr (by positivity)
            _ = L := by field_simp [hα'_pos.ne', hβ.ne']
        exact mul_le_mul_of_nonneg_right ha (abs_nonneg p.1)
      have h2 : |(β / (2 * α' ^ 2)) * r ^ 2| ≤ L ^ 2 / (2 * β) := by
        rw [abs_of_nonneg (by positivity)]
        have hr2 : r ^ 2 ≤ ((α' / β) * L) ^ 2 := by
          rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
        calc β / (2 * α' ^ 2) * r ^ 2
            ≤ β / (2 * α' ^ 2) * ((α' / β) * L) ^ 2 :=
              mul_le_mul_of_nonneg_left hr2 (by positivity)
          _ = L ^ 2 / (2 * β) := by field_simp [hα'_pos.ne', hβ.ne']
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    · refine ae_of_all _ fun p α' hα' ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hα'
      have hα'_pos : 0 < α' := by linarith [(abs_lt.1 hα').1]
      exact (hasDerivAt_moreauEnvelope_alpha hL hα'_pos hβ hconv hLip p.1 p.2).sub_const (ρ p.2)
  have hlin : HasDerivAt (fun α' ↦ α' * β * γ / 2) (β * γ / 2) α := by
    have h1 := ((hasDerivAt_id α).mul_const β |>.mul_const γ).div_const 2
    simpa [mul_assoc] using h1
  have hsub := hdiff_int.fun_sub hlin
  have hi1 := integrable_sub_scalarProx_mul_fst hL (div_pos hα hβ).le hconv hLip F α
  have hi2 := integrable_sq_sub_scalarProx hL (div_pos hα hβ).le hconv hLip F α
  have hsplit : ∫ p, G' α p ∂μ =
      (β / α) * (∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) * p.1 ∂μ) -
      (β / (2 * α ^ 2)) * (∫ p : ℝ × ℝ,
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2 ∂μ) := by
    have heq : (fun p : ℝ × ℝ ↦ G' α p) = fun p ↦
        (β / α) * (((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) * p.1) -
        (β / (2 * α ^ 2)) *
          ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2 := by
      funext p; dsimp only [G']; ring
    rw [heq, integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul]
  have heq_f : (fun α' ↦ (∫ p, G α' p ∂μ) - α' * β * γ / 2) =
      fun α' ↦ mEstimatorSaddle ρ F γ α' β := funext fun _ ↦ rfl
  rw [heq_f, hsplit] at hsub
  exact hsub

/-- **Stationary-point characterization of `IsMEstimatorSystemSol`.**
For `0 < α` and `0 < β`, `(α, α / β)` solves `IsMEstimatorSystemSol ρ F γ` if and only if
both partial derivatives of `mEstimatorSaddle ρ F γ` vanish at `(α, β)`. -/
theorem isMEstimatorSystemSol_iff_saddle_deriv_zero {ρ : ℝ → ℝ} {L γ α β : ℝ} (hL : 0 ≤ L)
    (hα : 0 < α) (hβ : 0 < β) (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsFiniteMeasure F] :
    IsMEstimatorSystemSol ρ F γ α (α / β) ↔
      deriv (fun β' ↦ mEstimatorSaddle ρ F γ α β') β = 0 ∧
      deriv (fun α' ↦ mEstimatorSaddle ρ F γ α' β) α = 0 := by
  rw [(hasDerivAt_mEstimatorSaddle_beta hL hα hβ hconv hLip F).deriv,
    (hasDerivAt_mEstimatorSaddle_alpha hL hα hβ hconv hLip F).deriv,
    isMEstimatorSystemSol_iff]
  set I₂ := ∫ p : ℝ × ℝ,
      ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2
        ∂((gaussianReal 0 1).prod F)
  set I₁ := ∫ p : ℝ × ℝ,
      ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) * p.1
        ∂((gaussianReal 0 1).prod F)
  have hκ : 0 < α / β := div_pos hα hβ
  constructor
  · rintro ⟨-, -, h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1, sub_self, zero_div]
    · rw [← h1, ← h2]; field_simp [hα.ne']; ring
  · rintro ⟨hdβ, hdα⟩
    have h1 : α ^ 2 * γ = I₂ := by
      have h0 : I₂ - α ^ 2 * γ = 0 := (div_eq_zero_iff.1 hdβ).resolve_right (by positivity)
      linarith
    have h2 : α * γ = I₁ := by
      rw [← h1] at hdα
      have h0 : (β / α) * (I₁ - α * γ) = 0 := by
        have halg : (β / α) * I₁ - β / (2 * α ^ 2) * (α ^ 2 * γ) - β * γ / 2 =
            (β / α) * (I₁ - α * γ) := by field_simp [hα.ne']; ring
        linarith
      have hsub := (mul_eq_zero.1 h0).resolve_left (div_pos hβ hα).ne'
      linarith
    exact ⟨hα, hκ, h1, h2⟩

/-- Explicit linear-in-`α` lower bound on `mEstimatorSaddle ρ F γ α β`. -/
theorem mEstimatorSaddle_ge {ρ : ℝ → ℝ} {L γ α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 < β)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith ⟨L, hL⟩ ρ)
    (F : Measure ℝ) [IsProbabilityMeasure F] :
    -L * α - α * L ^ 2 / (2 * β) - α * β * γ / 2 ≤ mEstimatorSaddle ρ F γ α β := by
  have hi := integrable_moreauEnvelope_sub hL hα hβ hconv hLip F
  have habs := (TauCeti.Probability.integrable_abs_gaussianReal 0 1).comp_fst F
  have hlo_int : Integrable (fun p : ℝ × ℝ ↦ -L * α * |p.1| - α * L ^ 2 / (2 * β))
      ((gaussianReal 0 1).prod F) :=
    (habs.const_mul (-L * α)).sub (integrable_const _)
  have hmono := integral_mono hlo_int hi fun p ↦ moreauEnvelope_sub_ge hL hα hβ hLip p.1 p.2
  rw [integral_sub (habs.const_mul (-L * α)) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_prod _ habs] at hmono
  have hgauss_abs : ∫ z : ℝ, |z| ∂(gaussianReal 0 1) ≤ 1 := by
    rw [TauCeti.Probability.integral_abs_gaussianReal 1]
    simp only [NNReal.coe_one, mul_one]
    exact (Real.sqrt_le_one).2 (by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi)
  have hprod_abs : ∫ x : ℝ, (∫ _ : ℝ, |x| ∂F) ∂(gaussianReal 0 1) =
      ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by
    simp [integral_const]
  rw [hprod_abs] at hmono
  rw [mEstimatorSaddle_def]
  have hmul : -L * α ≤ -L * α * ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by
    nlinarith [mul_nonneg hL hα.le]
  linarith

end SaddlePotential

end ProbabilityTheory

end

end
