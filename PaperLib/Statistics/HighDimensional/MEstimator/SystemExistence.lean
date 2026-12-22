module

public import PaperLib.Statistics.HighDimensional.MEstimator.SystemProfile

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Existence, Uniqueness, and Localization for High-Dimensional M-Estimator Systems

Proves unconditionally under standard Lean axioms the existence, uniqueness, and explicit
quantile-coercivity localization bound for positive solutions `(α, κ) ∈ (0, ∞)²` of the
proportional high-dimensional M-estimator nonlinear system `IsMEstimatorSystemSol ρ F γ α κ`
without moment assumptions on the noise distribution `F`.

The proof builds on the convex-concave saddle potential `mEstimatorSaddle` (`MoreauSaddle`),
optimal dual parameter `mEstimatorSaddleBeta` (`SystemBeta`), and reduced 1D convex `C¹` profile
`mEstimatorProfile` (`SystemProfile`):
1. A Huber Moreau-envelope comparison against `𝔼[Z⁴] = 3` proves `mEstimatorSaddle > 0` whenever
   `α > absQuantile F (r² c) / (r c) + b / c` for the explicit universal constant
   `c = mEstimatorLocConst γ`, simultaneously yielding existence and localization.
2. The exact perspective quadratic defect `mEstimatorSaddle_midpoint_defect` together with
   `0 < (F {w ≠ 0}).toReal` and unique minimization of `ρ` at `0` rules out two distinct solutions.
3. Scaling normalization reduces general `L`-Lipschitz losses to `L = 1`, `ρ 0 = 0`, and yields the
   unconditional `O(λ² + 1)` risk bound for `scaledLoss ρ λ`.

## Main declarations

* `ProbabilityTheory.mEstimatorLocConst`, `ProbabilityTheory.mEstimatorLocConst_def`,
  `ProbabilityTheory.mEstimatorLocConst_pos`, `ProbabilityTheory.mEstimatorLocConst_lt_one`.
* `ProbabilityTheory.mEstimatorSystem_existsUnique_and_bound`.
* `ProbabilityTheory.scaledLoss_existsUnique_and_sq_le`.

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

/-- Explicit universal localization constant `c(γ) ∈ (0, 1)` depending only on `γ ∈ (0, 1)`. -/
def mEstimatorLocConst (γ : ℝ) : ℝ :=
  min (1 / 2) ((1 - γ) / (16 * (1 + √(6 / (1 - γ))) ^ 2))

/-- Definitional unfolding of `mEstimatorLocConst`. -/
theorem mEstimatorLocConst_def (γ : ℝ) :
    mEstimatorLocConst γ = min (1 / 2) ((1 - γ) / (16 * (1 + √(6 / (1 - γ))) ^ 2)) := by rfl

/-- `mEstimatorLocConst γ > 0` whenever `γ < 1`. -/
theorem mEstimatorLocConst_pos {γ : ℝ} (hγ1 : γ < 1) : 0 < mEstimatorLocConst γ := by
  rw [mEstimatorLocConst_def]
  have h1 : 0 < 1 - γ := sub_pos.2 hγ1
  exact lt_min (by norm_num) (by positivity)

/-- `mEstimatorLocConst γ < 1` for every `γ : ℝ`. -/
theorem mEstimatorLocConst_lt_one (γ : ℝ) : mEstimatorLocConst γ < 1 := by
  rw [mEstimatorLocConst_def]
  exact (min_le_left _ _).trans_lt (by norm_num)

/-! ### 1. Normalization reduction (`ρ 0 = 0`, `L = 1`) -/

section Normalization

private def normLoss (ρ : ℝ → ℝ) (L x : ℝ) : ℝ := (ρ x - ρ 0) / L

private lemma normLoss_zero (ρ : ℝ → ℝ) (L : ℝ) : normLoss ρ L 0 = 0 := by
  simp [normLoss]

private lemma convexOn_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hconv : ConvexOn ℝ univ ρ) :
    ConvexOn ℝ univ (normLoss ρ L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [normLoss, smul_eq_mul] at hc ⊢
  have h1 : (ρ (a * x + b * y) - ρ 0) / L ≤ (a * ρ x + b * ρ y - ρ 0) / L :=
    div_le_div_of_nonneg_right (sub_le_sub_right hc _) hL.le
  have h2 : (a * ρ x + b * ρ y - ρ 0) / L =
      a * ((ρ x - ρ 0) / L) + b * ((ρ y - ρ 0) / L) := by
    linear_combination (ρ 0 / L) * hab
  exact h1.trans_eq h2

private lemma lipschitzWith_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : LipschitzWith ⟨L, hL.le⟩ ρ) : LipschitzWith 1 (normLoss ρ L) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, normLoss]
  have h0 := hLip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h0
  rw [show (ρ x - ρ 0) / L - (ρ y - ρ 0) / L = (ρ x - ρ y) / L by ring,
    abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm]
  exact h0

private lemma min_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) : ∀ x : ℝ, x ≠ 0 → 0 < normLoss ρ L x :=
  fun x hx ↦ div_pos (sub_pos.2 (hmin x hx)) hL

private lemma scalarProx_normLoss {ρ : ℝ → ℝ} {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ ρ) (x : ℝ) :
    scalarProx (fun u ↦ (κ * L) * normLoss ρ L u) x = scalarProx (fun u ↦ κ * ρ u) x := by
  have hcn : ConvexOn ℝ univ (fun u ↦ (κ * L) * normLoss ρ L u) := by
    simpa [smul_eq_mul] using (convexOn_normLoss hL hconv).smul (mul_nonneg hκ hL.le)
  symm; refine scalarProx_unique hcn fun u ↦ ?_
  have hle := scalarProx_le (by simpa [smul_eq_mul] using hconv.smul hκ) x u
  have heq (v : ℝ) : (κ * L) * normLoss ρ L v = κ * ρ v - κ * ρ 0 := by
    simp only [normLoss]; field_simp [hL.ne']
  rw [heq, heq]; linarith

private lemma isMEstimatorSystemSol_normLoss_iff {ρ : ℝ → ℝ} {L γ α κ : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ univ ρ) (F : Measure ℝ) :
    IsMEstimatorSystemSol ρ F γ α κ ↔ IsMEstimatorSystemSol (normLoss ρ L) F γ α (κ * L) := by
  simp only [isMEstimatorSystemSol_iff]
  constructor
  · rintro ⟨hα, hκ, h1, h2⟩
    refine ⟨hα, mul_pos hκ hL, ?_, ?_⟩
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h1
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h2
  · rintro ⟨hα, hκL, h1, h2⟩
    have hκ : 0 < κ := (mul_pos_iff_of_pos_right hL).1 hκL
    refine ⟨hα, hκ, ?_, ?_⟩
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h1
    · simpa [scalarProx_normLoss hL hκ.le hconv] using h2

private lemma subdiffDistSq_normLoss {ρ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (g w lam : ℝ) :
    subdiffDistSq ρ g w lam = subdiffDistSq (normLoss ρ L) g w (lam * L) := by
  simp only [subdiffDistSq_def]
  congr 1; ext y; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s / L, fun u ↦ ?_, by field_simp [hL.ne']⟩
    have h1 := div_le_div_of_nonneg_right (hs u) hL.le
    simp only [normLoss]; linarith [show (ρ w + s * (u - w)) / L - ρ 0 / L =
      (ρ w - ρ 0) / L + s / L * (u - w) by ring, show (ρ u - ρ 0) / L = ρ u / L - ρ 0 / L by ring]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨L * s, fun u ↦ ?_, by ring⟩
    have h1 := mul_le_mul_of_nonneg_left (hs u) hL.le
    simp only [normLoss] at h1
    have ha : L * ((ρ u - ρ 0) / L) = ρ u - ρ 0 := mul_div_cancel₀ _ hL.ne'
    have hb : L * ((ρ w - ρ 0) / L + s * (u - w)) = ρ w - ρ 0 + (L * s) * (u - w) := by
      field_simp [hL.ne']
    linarith

end Normalization

/-! ### 2. Explicit localization bound via Huber Moreau comparison and Gaussian 4th moment -/

section Localization

private lemma huber_moreau_le {s : ℝ} (hs : 0 < s) (x v : ℝ) :
    s * scalarHuberLoss 1 (x / s) ≤ |v| + (v - x) ^ 2 / (2 * s) := by
  by_cases h : |x / s| ≤ 1
  · rw [scalarHuberLoss_of_abs_le h]
    have halg : |v| + (v - x) ^ 2 / (2 * s) - s * ((1 / 2) * (x / s) ^ 2) =
        (|v| - v * (x / s)) + v ^ 2 / (2 * s) := by field_simp [hs.ne']; ring
    have h1 : v * (x / s) ≤ |v| := by
      calc v * (x / s) ≤ |v * (x / s)| := le_abs_self _
        _ = |v| * |x / s| := abs_mul _ _
        _ ≤ |v| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg v)
        _ = |v| := mul_one _
    linarith [show 0 ≤ v ^ 2 / (2 * s) by positivity]
  · push Not at h
    rw [scalarHuberLoss_of_lt_abs h]
    have htri : |x| ≤ |v| + |v - x| := by
      calc |x| = |v - (v - x)| := by ring_nf
        _ ≤ |v| + |v - x| := abs_sub _ _
    have hsq : |v - x| - s / 2 ≤ (v - x) ^ 2 / (2 * s) := by
      have h0 : 0 ≤ (|v - x| - s) ^ 2 / (2 * s) := by positivity
      have halg : (|v - x| - s) ^ 2 / (2 * s) = (v - x) ^ 2 / (2 * s) - |v - x| + s / 2 := by
        rw [sub_sq, sq_abs]; field_simp [hs.ne']
      linarith
    have halg : s * (1 * (|x / s| - 1 / 2 * 1)) = |x| - s / 2 := by
      rw [abs_div, abs_of_pos hs]; field_simp [hs.ne']
    rw [halg]; linarith

private lemma sq_mul_scalarHuberLoss_ge {t : ℝ} (ht : 0 < t) (z : ℝ) :
    z ^ 2 / 2 - z ^ 4 / (2 * t ^ 2) ≤ t ^ 2 * scalarHuberLoss 1 (z / t) := by
  by_cases h : |z / t| ≤ 1
  · rw [scalarHuberLoss_of_abs_le h]
    have halg : t ^ 2 * ((1 / 2) * (z / t) ^ 2) = z ^ 2 / 2 := by field_simp [ht.ne']
    rw [halg]; linarith [show 0 ≤ z ^ 4 / (2 * t ^ 2) by positivity]
  · push Not at h
    have hnn : 0 ≤ t ^ 2 * scalarHuberLoss 1 (z / t) :=
      mul_nonneg (sq_nonneg t) (scalarHuberLoss_nonneg zero_le_one _)
    have hgt : t < |z| := by rwa [abs_div, abs_of_pos ht, one_lt_div ht] at h
    have hsq : t ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ ht.le hgt.le 2
    have hle0 : z ^ 2 / 2 - z ^ 4 / (2 * t ^ 2) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ two_pos (by positivity)]
      nlinarith [sq_nonneg z]
    exact hle0.trans hnn

private lemma sq_mul_scalarHuberLoss_le {t : ℝ} (ht : 0 < t) (z : ℝ) :
    t ^ 2 * scalarHuberLoss 1 (z / t) ≤ z ^ 2 / 2 := by
  by_cases h : |z / t| ≤ 1
  · rw [scalarHuberLoss_of_abs_le h]; field_simp [ht.ne']; exact le_rfl
  · push Not at h; rw [scalarHuberLoss_of_lt_abs h]
    have halg : t ^ 2 * (1 * (|z / t| - 1 / 2 * 1)) = t * |z| - t ^ 2 / 2 := by
      rw [abs_div, abs_of_pos ht]; field_simp [ht.ne']
    have hsq : 0 ≤ (|z| - t) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at hsq
    linarith

private lemma integrable_scalarHuberLoss_div {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : ℝ ↦ scalarHuberLoss 1 (z / t)) (gaussianReal 0 1) := by
  have hcont : Continuous (fun z : ℝ ↦ scalarHuberLoss 1 (z / t)) :=
    (lipschitzWith_scalarHuberLoss zero_le_one).continuous.comp (continuous_id.div_const t)
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).div_const t).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scalarHuberLoss_nonneg zero_le_one _)]
  have hlip := (lipschitzWith_scalarHuberLoss zero_le_one).dist_le_mul (z / t) 0
  change |scalarHuberLoss 1 (z / t) - scalarHuberLoss 1 0| ≤ (1 : ℝ) * |z / t - 0| at hlip
  rwa [scalarHuberLoss_zero_right zero_le_one, sub_zero, sub_zero, one_mul,
    abs_of_nonneg (scalarHuberLoss_nonneg zero_le_one _), abs_div, abs_of_pos ht] at hlip

private lemma mEstimatorSaddle_pos_of_gt_locBound {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0)
    (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith 1 ρ)
    (F : Measure ℝ) [IsProbabilityMeasure F] {γ r b α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hb : 0 ≤ b)
    (hcoerc : ∀ x : ℝ, r * (|x| - b) ≤ ρ x)
    (hα : absQuantile F (r ^ 2 * mEstimatorLocConst γ) / (r * mEstimatorLocConst γ) +
      b / mEstimatorLocConst γ < α) :
    0 < mEstimatorSaddle ρ F γ α (r / √(6 / (1 - γ))) := by
  set c := mEstimatorLocConst γ
  have hc0 : 0 < c := mEstimatorLocConst_pos hγ1
  have hc1 : c < 1 := mEstimatorLocConst_lt_one γ
  set t := √(6 / (1 - γ))
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos (by norm_num) (sub_pos.2 hγ1))
  have ht_sq : t ^ 2 = 6 / (1 - γ) := Real.sq_sqrt (div_nonneg (by norm_num) (sub_pos.2 hγ1).le)
  have hα_pos : 0 < α :=
    (add_nonneg (div_nonneg (absQuantile_nonneg _ _) (mul_pos hr0 hc0).le)
      (div_nonneg hb hc0.le)).trans_lt hα
  set β := r / t
  have hβ_pos : 0 < β := div_pos hr0 ht
  have hQ_lt : absQuantile F (r ^ 2 * c) < r * c * (α - b / c) := by
    have h1 : absQuantile F (r ^ 2 * c) / (r * c) < α - b / c := by linarith
    exact (div_lt_iff₀ (mul_pos hr0 hc0)).1 h1 |>.trans_eq (mul_comm _ _)
  rw [absQuantile_def] at hQ_lt
  obtain ⟨q, ⟨hq_pos, hFq⟩, hq_lt⟩ := exists_lt_of_csInf_lt
    (nonempty_absQuantile_set F (mul_pos (sq_pos_of_pos hr0) hc0)) hQ_lt
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| < q}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_const
  let μ := (gaussianReal 0 1).prod F
  set p_q := (F {w : ℝ | q ≤ |w|}).toReal
  have hp_q_nn : 0 ≤ p_q := ENNReal.toReal_nonneg
  have hp_q_le : p_q ≤ r ^ 2 * c := hFq
  have hμEc : μ.real Eᶜ = p_q := by
    have hEc : Eᶜ = univ ×ˢ {w : ℝ | q ≤ |w|} := by ext p; simp [E]
    rw [hEc, Measure.real, Measure.prod_prod, measure_univ, one_mul]
  have hμE : μ.real E = 1 - p_q := by
    linarith [probReal_add_probReal_compl (μ := μ) (s := E) hE_meas, hμEc]
  have hi_main := integrable_moreauEnvelope_sub zero_le_one hα_pos hβ_pos hconv hLip F
  have hsplit := integral_add_compl hE_meas hi_main
  have hEc_bd : -p_q * α * (1 + t / (2 * r)) ≤
      ∫ p in Eᶜ, (moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2) ∂μ := by
    have habs_g := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    have hlo_int : IntegrableOn (fun p : ℝ × ℝ ↦ -α * |p.1| - α / (2 * β)) Eᶜ μ :=
      (((habs_g.comp_fst F).const_mul (-α)).sub (integrable_const _)).integrableOn
    have hmono := setIntegral_mono_on hlo_int hi_main.integrableOn hE_meas.compl fun p _ ↦ by
      simpa using moreauEnvelope_sub_ge zero_le_one hα_pos hβ_pos hLip p.1 p.2
    have hEc_prod : Eᶜ = univ ×ˢ {w : ℝ | q ≤ |w|} := by ext p; simp [E]
    have hprod_eval : ∫ p in univ ×ˢ {w : ℝ | q ≤ |w|}, -α * |p.1| ∂μ =
        (-α * ∫ z : ℝ, |z| ∂(gaussianReal 0 1)) * p_q := by
      have h1 : (∫ p in univ ×ˢ {w : ℝ | q ≤ |w|}, -α * |p.1| ∂μ) =
          ∫ p in univ ×ˢ {w : ℝ | q ≤ |w|}, (-α * |p.1|) * (1 : ℝ) ∂μ := by simp_rw [mul_one]
      rw [h1, setIntegral_prod_mul (f := fun z : ℝ ↦ -α * |z|) (g := fun _ : ℝ ↦ (1 : ℝ)),
        setIntegral_univ, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    have heval : ∫ p in Eᶜ, (-α * |p.1| - α / (2 * β)) ∂μ =
        -p_q * α * ((∫ z : ℝ, |z| ∂(gaussianReal 0 1)) + t / (2 * r)) := by
      rw [integral_sub (((habs_g.comp_fst F).const_mul (-α)).integrableOn)
        (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul, hμEc, hEc_prod,
        hprod_eval]
      change (-α * ∫ z, |z| ∂gaussianReal 0 1) * p_q - p_q * (α / (2 * (r / t))) = _
      field_simp [hr0.ne', ht.ne']; ring
    have hgauss_abs : ∫ z : ℝ, |z| ∂(gaussianReal 0 1) ≤ 1 := by
      rw [TauCeti.Probability.integral_abs_gaussianReal 1]
      simp only [NNReal.coe_one, mul_one]
      exact (Real.sqrt_le_one).2 (by rw [div_le_one Real.pi_pos]; exact Real.two_le_pi)
    rw [heval] at hmono
    have hle1 : -p_q * α * (1 + t / (2 * r)) ≤
        -p_q * α * ((∫ z : ℝ, |z| ∂(gaussianReal 0 1)) + t / (2 * r)) := by
      nlinarith [mul_nonneg hp_q_nn hα_pos.le]
    exact hle1.trans hmono
  have hhub_int := integrable_scalarHuberLoss_div ht
  have hE_bd : (1 - p_q) * (α * r * t * (∫ z : ℝ, scalarHuberLoss 1 (z / t) ∂(gaussianReal 0 1)) -
      2 * q - r * b) ≤ ∫ p in E, (moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2) ∂μ := by
    have hlo_int : IntegrableOn (fun p : ℝ × ℝ ↦
        α * r * t * scalarHuberLoss 1 (p.1 / t) - 2 * q - r * b) E μ :=
      (((hhub_int.comp_fst F).const_mul (α * r * t)).sub (integrable_const _)).sub
        (integrable_const _) |>.integrableOn
    have hmono := setIntegral_mono_on hlo_int hi_main.integrableOn hE_meas fun p hp ↦ by
      have hpw : |p.2| < q := hp
      have hρw : ρ p.2 ≤ q := by
        have hlip := hLip.dist_le_mul p.2 0
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, hρ0, sub_zero] at hlip
        linarith [le_abs_self (ρ p.2)]
      set v := scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)
      have hhm := huber_moreau_le (mul_pos hα_pos ht) (α * p.1 + p.2) v
      have hhm_r := mul_le_mul_of_nonneg_left hhm hr0.le
      have hden : r * ((v - (α * p.1 + p.2)) ^ 2 / (2 * (α * t))) =
          ((α * p.1 + p.2) - v) ^ 2 / (2 * (α / β)) := by
        dsimp only [β]; field_simp [hα_pos.ne', ht.ne', hr0.ne']; ring
      have hco : r * |v| - r * b ≤ ρ v := by linarith [hcoerc v]
      have hlip_h : scalarHuberLoss 1 (p.1 / t) - q / (α * t) ≤
          scalarHuberLoss 1 ((α * p.1 + p.2) / (α * t)) := by
        have h0 := (lipschitzWith_scalarHuberLoss zero_le_one).dist_le_mul
          (p.1 / t) ((α * p.1 + p.2) / (α * t))
        change |scalarHuberLoss 1 (p.1 / t) - scalarHuberLoss 1 ((α * p.1 + p.2) / (α * t))| ≤
          (1 : ℝ) * |p.1 / t - (α * p.1 + p.2) / (α * t)| at h0
        rw [one_mul] at h0
        have hdiff : p.1 / t - (α * p.1 + p.2) / (α * t) = -(p.2 / (α * t)) := by
          field_simp [hα_pos.ne', ht.ne']; ring
        rw [hdiff, abs_neg, abs_div, abs_of_pos (mul_pos hα_pos ht)] at h0
        have hle := (le_abs_self _).trans h0
        have hqdiv : |p.2| / (α * t) ≤ q / (α * t) :=
          div_le_div_of_nonneg_right hpw.le (mul_pos hα_pos ht).le
        linarith
      have hlip_scaled : α * r * t * scalarHuberLoss 1 (p.1 / t) - r * q ≤
          r * (α * t * scalarHuberLoss 1 ((α * p.1 + p.2) / (α * t))) := by
        have h1 := mul_le_mul_of_nonneg_left hlip_h (by positivity : 0 ≤ α * r * t)
        have ha : α * r * t * (q / (α * t)) = r * q := by field_simp [hα_pos.ne', ht.ne']
        nlinarith
      rw [moreauEnvelope_def]
      change _ ≤ ρ v + (α * p.1 + p.2 - v) ^ 2 / (2 * (α / β)) - ρ p.2
      nlinarith [mul_le_mul_of_nonneg_right hr1 hq_pos.le]
    have hE_prod : E = univ ×ˢ {w : ℝ | |w| < q} := by ext p; simp [E]
    have hF_E : F.real {w : ℝ | |w| < q} = 1 - p_q := by
      have hcompl : {w : ℝ | |w| < q}ᶜ = {w : ℝ | q ≤ |w|} := by ext w; simp
      linarith [probReal_add_probReal_compl (μ := F) (s := {w : ℝ | |w| < q})
        (measurableSet_lt continuous_abs.measurable measurable_const),
        show F.real {w : ℝ | |w| < q}ᶜ = p_q by rw [hcompl, Measure.real]]
    have hprod_hub : ∫ p in E, α * r * t * scalarHuberLoss 1 (p.1 / t) ∂μ =
        (α * r * t * ∫ z : ℝ, scalarHuberLoss 1 (z / t) ∂(gaussianReal 0 1)) * (1 - p_q) := by
      have h1 : (∫ p in E, α * r * t * scalarHuberLoss 1 (p.1 / t) ∂μ) =
          ∫ p in univ ×ˢ {w : ℝ | |w| < q},
            (α * r * t * scalarHuberLoss 1 (p.1 / t)) * (1 : ℝ) ∂μ := by
        rw [hE_prod]; simp_rw [mul_one]
      rw [h1, setIntegral_prod_mul (f := fun z : ℝ ↦ α * r * t * scalarHuberLoss 1 (z / t))
          (g := fun _ : ℝ ↦ (1 : ℝ)),
        setIntegral_univ, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, hF_E]
    have heval : ∫ p in E, (α * r * t * scalarHuberLoss 1 (p.1 / t) - 2 * q - r * b) ∂μ =
        (1 - p_q) * (α * r * t * (∫ z : ℝ, scalarHuberLoss 1 (z / t) ∂(gaussianReal 0 1)) -
          2 * q - r * b) := by
      have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ α * r * t * scalarHuberLoss 1 (p.1 / t) - 2 * q)
          E μ := (((hhub_int.comp_fst F).const_mul _).sub (integrable_const _)).integrableOn
      have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ α * r * t * scalarHuberLoss 1 (p.1 / t)) E μ :=
        ((hhub_int.comp_fst F).const_mul _).integrableOn
      rw [integral_sub (f := fun p : ℝ × ℝ ↦ α * r * t * scalarHuberLoss 1 (p.1 / t) - 2 * q)
          (g := fun _ : ℝ × ℝ ↦ r * b) hi1 (integrableOn_const (by simp)),
        integral_sub (f := fun p : ℝ × ℝ ↦ α * r * t * scalarHuberLoss 1 (p.1 / t))
          (g := fun _ : ℝ × ℝ ↦ 2 * q) hi2 (integrableOn_const (by simp)),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hμE, hprod_hub]
      ring
    rwa [heval] at hmono
  have hsq_g : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hhub_mom : (1 + γ) / 4 ≤ t ^ 2 * ∫ z : ℝ, scalarHuberLoss 1 (z / t) ∂(gaussianReal 0 1) := by
    have h4_g : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
      exact h.congr (ae_of_all _ fun z ↦ by
        change |z| ^ 4 = z ^ 4
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs])
    have hsub_int : Integrable (fun z : ℝ ↦ z ^ 2 / 2 - z ^ 4 / (2 * t ^ 2))
        (gaussianReal 0 1) := (hsq_g.div_const 2).sub (h4_g.div_const (2 * t ^ 2))
    have hmono := integral_mono hsub_int (hhub_int.const_mul (t ^ 2))
      (sq_mul_scalarHuberLoss_ge ht)
    rw [integral_sub (f := fun z : ℝ ↦ z ^ 2 / 2) (g := fun z : ℝ ↦ z ^ 4 / (2 * t ^ 2))
        (hsq_g.div_const 2) (h4_g.div_const (2 * t ^ 2)), integral_div, integral_div,
      integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1,
      show ∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1) = 3 by
        simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1] at hmono
    simp only [zero_pow two_ne_zero, NNReal.coe_one, add_zero] at hmono
    rw [ht_sq] at hmono
    have halg : 1 / 2 - 3 / (2 * (6 / (1 - γ))) = (1 + γ) / 4 := by
      field_simp [(sub_pos.2 hγ1).ne']; ring
    rw [halg, ← ht_sq] at hmono
    exact hmono
  set H := t ^ 2 * ∫ z : ℝ, scalarHuberLoss 1 (z / t) ∂(gaussianReal 0 1)
  have hH_le : H ≤ 1 / 2 := by
    have hmono := integral_mono (hhub_int.const_mul (t ^ 2)) (hsq_g.div_const 2)
      (sq_mul_scalarHuberLoss_le ht)
    rw [integral_const_mul, integral_div, TauCeti.Probability.integral_sq_gaussianReal 0 1] at hmono
    simpa [H] using hmono
  have hc_le : c ≤ (1 - γ) / (16 * (1 + t) ^ 2) := min_le_right _ _
  have hc_sq : c * (1 + t) ^ 2 ≤ (1 - γ) / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg (1 + t))
    have halg : (1 - γ) / (16 * (1 + t) ^ 2) * (1 + t) ^ 2 = (1 - γ) / 16 := by
      field_simp [(by positivity : (0 : ℝ) < 1 + t).ne']
    exact h1.trans_eq halg
  have hc_term1 : c * (1 / 2 + t + t ^ 2 / 2) ≤ (1 - γ) / 16 := by
    have h1 : 1 / 2 + t + t ^ 2 / 2 ≤ (1 + t) ^ 2 := by
      have h0 : 0 ≤ 1 / 2 + t + t ^ 2 / 2 := by positivity
      calc 1 / 2 + t + t ^ 2 / 2
          ≤ (1 / 2 + t + t ^ 2 / 2) + (1 / 2 + t + t ^ 2 / 2) := le_add_of_nonneg_right h0
        _ = (1 + t) ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left h1 hc0.le).trans hc_sq
  have hc_term2 : 2 * t * c ≤ (1 - γ) / 16 := by
    have h1 : 2 * t ≤ (1 + t) ^ 2 := by
      have h0 : 0 ≤ (1 - t) ^ 2 + 2 * t := by positivity
      calc 2 * t ≤ 2 * t + ((1 - t) ^ 2 + 2 * t) := le_add_of_nonneg_right h0
        _ = (1 + t) ^ 2 := by ring
    calc 2 * t * c = c * (2 * t) := mul_comm _ _
      _ ≤ c * (1 + t) ^ 2 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ ≤ (1 - γ) / 16 := hc_sq
  have hqb_lt : q / (α * r) + b / α < c := by
    have h1 : q < r * c * α - r * b := by
      have ha : r * c * (α - b / c) = r * c * α - r * b := by field_simp [hc0.ne']
      linarith only [hq_lt, ha]
    have h2 := div_lt_div_of_pos_right h1 (mul_pos hα_pos hr0)
    have ha : (r * c * α - r * b) / (α * r) = c - b / α := by
      field_simp [hα_pos.ne', hr0.ne']
    linarith only [h2, ha]
  have hcomb : 0 < (t / (α * r)) * mEstimatorSaddle ρ F γ α β := by
    rw [mEstimatorSaddle_def, ← hsplit]
    have htot : (1 - p_q) * (α * r / t * H - 2 * q - r * b) - p_q * α * (1 + t / (2 * r)) -
        α * (r / t) * γ / 2 ≤
        (∫ p in E, (moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2) ∂μ) +
        (∫ p in Eᶜ, (moreauEnvelope ρ (α / β) (α * p.1 + p.2) - ρ p.2) ∂μ) -
        α * β * γ / 2 := by
      have hH_eq : α * r * t * (∫ z : ℝ, scalarHuberLoss 1 (z / t) ∂(gaussianReal 0 1)) =
          α * r / t * H := by dsimp only [H]; field_simp [ht.ne']
      rw [hH_eq] at hE_bd
      have hadd := sub_le_sub_right (add_le_add hE_bd hEc_bd) (α * β * γ / 2)
      refine le_trans (le_of_eq ?_) hadd
      dsimp only [β]; ring
    have hscale := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ t / (α * r))
    have halg : t / (α * r) * ((1 - p_q) * (α * r / t * H - 2 * q - r * b) -
        p_q * α * (1 + t / (2 * r)) - α * (r / t) * γ / 2) =
        (1 - p_q) * H - γ / 2 - p_q * t / r * (1 + t / (2 * r)) -
        (1 - p_q) * t * (2 * q / (α * r) + b / α) := by
      field_simp [hα_pos.ne', hr0.ne', ht.ne']; ring
    rw [halg] at hscale
    have hp_q_le_c : p_q ≤ c :=
      hp_q_le.trans (mul_le_of_le_one_left hc0.le (pow_le_one₀ hr0.le hr1))
    have h1mp_nn : 0 ≤ 1 - p_q := sub_nonneg.2 (hp_q_le_c.trans hc1.le)
    have h1mp_le1 : 1 - p_q ≤ 1 := sub_le_self 1 hp_q_nn
    have hpq_r : p_q * t / r * (1 + t / (2 * r)) ≤ c * (t + t ^ 2 / 2) := by
      have h1 : p_q * t / r * (1 + t / (2 * r)) = (p_q / r ^ 2) * (r * t + t ^ 2 / 2) := by
        field_simp [hr0.ne']
      rw [h1]
      have h2 : p_q / r ^ 2 ≤ c :=
        (div_le_iff₀ (sq_pos_of_pos hr0)).2 (hp_q_le.trans_eq (mul_comm _ _))
      have h3 : r * t + t ^ 2 / 2 ≤ t + t ^ 2 / 2 :=
        add_le_add (mul_le_of_le_one_left ht.le hr1) le_rfl
      exact mul_le_mul h2 h3 (by positivity) hc0.le
    have hqb_bd : (1 - p_q) * t * (2 * q / (α * r) + b / α) < 2 * t * c := by
      have hb_nn : 0 ≤ b / α := by positivity
      have h2d : 2 * q / (α * r) = 2 * (q / (α * r)) := mul_div_assoc _ _ _
      have h1 : 2 * q / (α * r) + b / α < 2 * c := by linarith only [hqb_lt, hb_nn, h2d]
      have h2 : (1 - p_q) * t ≤ t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1mp_le1 ht.le
      calc (1 - p_q) * t * (2 * q / (α * r) + b / α)
          ≤ t * (2 * q / (α * r) + b / α) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ < t * (2 * c) := mul_lt_mul_of_pos_left h1 ht
        _ = 2 * t * c := by ring
    have hH_nn : 0 ≤ H := mul_nonneg (sq_nonneg t)
      (integral_nonneg fun z ↦ scalarHuberLoss_nonneg zero_le_one _)
    have hpH : p_q * H ≤ c * (1 / 2) := mul_le_mul hp_q_le_c hH_le hH_nn hc0.le
    have hpos_lhs : (1 - γ) / 8 < (1 - p_q) * H - γ / 2 - p_q * t / r * (1 + t / (2 * r)) -
        (1 - p_q) * t * (2 * q / (α * r) + b / α) := by
      linarith only [hhub_mom, hpH, hpq_r, hqb_bd, hc_term1, hc_term2]
    exact ((show (0 : ℝ) < (1 - γ) / 8 by linarith only [hγ1]).trans hpos_lhs).trans_le hscale
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < t / (α * r))).1 hcomb

end Localization

/-! ### 3. Main existence, uniqueness, localization, and scaled-loss theorems -/

section MainTheorems

private lemma exists_coercivity_normLoss {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → 0 < ρ x) :
    ∃ r > (0 : ℝ), r ≤ 1 ∧ ∀ x : ℝ, r * (|x| - 1) ≤ ρ x := by
  have hd_pos : 0 < derivWithin ρ (Ioi 1) 1 := by
    have h1 := hconv.slope_le_leftDeriv_of_mem_interior (mem_univ 0)
      (by simp : (1 : ℝ) ∈ interior univ) zero_lt_one
    have h2 := hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp : (1 : ℝ) ∈ interior univ)
    rw [slope_def_field, sub_zero, div_one, hρ0, sub_zero] at h1
    exact (hmin 1 one_ne_zero).trans_le (h1.trans h2)
  have hd_neg : derivWithin ρ (Iio (-1)) (-1) < 0 := by
    have h1 := hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp : (-1 : ℝ) ∈ interior univ)
    have h2 := hconv.rightDeriv_le_slope_of_mem_interior (by simp : (-1 : ℝ) ∈ interior univ)
      (mem_univ 0) (by norm_num)
    rw [slope_def_field, show (0 : ℝ) - (-1) = 1 by ring, div_one, hρ0, zero_sub] at h2
    linarith [hmin (-1) (by norm_num)]
  have hd1_le : derivWithin ρ (Ioi 1) 1 ≤ 1 := by
    have hmem : derivWithin ρ (Ioi 1) 1 ∈ {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ 1 + s * (u - 1)} := by
      rw [scalar_subdifferential_eq_Icc hconv 1]
      exact ⟨hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp), le_rfl⟩
    exact (abs_le.1 (abs_le_of_mem_scalar_subdifferential zero_le_one hLip hmem)).2
  set r := min (derivWithin ρ (Ioi 1) 1) (-derivWithin ρ (Iio (-1)) (-1))
  refine ⟨r, lt_min hd_pos (neg_pos.2 hd_neg), (min_le_left _ _).trans hd1_le, fun x ↦ ?_⟩
  have hρ_nn : 0 ≤ ρ x := by
    rcases eq_or_ne x 0 with rfl | hne
    · rw [hρ0]
    · exact (hmin x hne).le
  by_cases h1 : |x| ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (lt_min hd_pos (neg_pos.2 hd_neg)).le (by linarith)).trans hρ_nn
  · push Not at h1
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at h1 ⊢
      have hmem : derivWithin ρ (Ioi 1) 1 ∈ {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ 1 + s * (u - 1)} := by
        rw [scalar_subdifferential_eq_Icc hconv 1]
        exact ⟨hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp), le_rfl⟩
      have htan := hmem x
      have hr1 : r ≤ derivWithin ρ (Ioi 1) 1 := min_le_left _ _
      nlinarith [hmin 1 one_ne_zero]
    · rw [abs_of_neg hx0] at h1 ⊢
      have hmem : derivWithin ρ (Iio (-1)) (-1) ∈
          {s : ℝ | ∀ u : ℝ, ρ u ≥ ρ (-1) + s * (u - (-1))} := by
        rw [scalar_subdifferential_eq_Icc hconv (-1)]
        exact ⟨le_rfl, hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp)⟩
      have htan := hmem x
      have hr2 : r ≤ -derivWithin ρ (Iio (-1)) (-1) := min_le_right _ _
      nlinarith [hmin (-1) (by norm_num)]

private lemma mEstimatorSystem_normalized {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hW : 0 < (F {w : ℝ | w ≠ 0}).toReal)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
      1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam ∂((gaussianReal 0 1).prod F)) :
    (∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2) ∧
      ∀ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2 →
        ∀ (r b : ℝ), 0 < r → r ≤ 1 → 0 ≤ b →
          (∀ x : ℝ, r * (|x| - b) ≤ ρ x) →
          sol.1 ≤ absQuantile F (r ^ 2 * mEstimatorLocConst γ) / (r * mEstimatorLocConst γ) +
            b / mEstimatorLocConst γ := by
  have hmin' : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x := fun x hx ↦ hρ0.symm ▸ hmin x hx
  set c := mEstimatorLocConst γ
  have hc0 : 0 < c := mEstimatorLocConst_pos hγ1
  obtain ⟨α₀, hα₀_pos, hα₀_neg⟩ :=
    exists_alpha_mEstimatorProfile_neg hconv hLip hmin' F hW hγ0 hγ1 hdom
  obtain ⟨α_sm, hα_sm_pos, β_min, hβ_min_pos, hβ_lb⟩ :=
    exists_mEstimatorSaddleBeta_lower_bound hconv hLip hmin' F hW hγ0 hγ1
  obtain ⟨r₀, hr₀0, hr₀1, hcoerc₀⟩ := exists_coercivity_normLoss hρ0 hconv hLip hmin
  set R := max (α₀ + 1) (absQuantile F (r₀ ^ 2 * c) / (r₀ * c) + 1 / c + 1)
  have hR_gt_α₀ : α₀ < R := (by linarith : α₀ < α₀ + 1).trans_le (le_max_left _ _)
  have hR_pos : 0 < R := hα₀_pos.trans hR_gt_α₀
  have hR_prof_pos : 0 < mEstimatorProfile ρ F γ R := by
    have hR_gt : absQuantile F (r₀ ^ 2 * c) / (r₀ * c) + 1 / c < R :=
      (by linarith : absQuantile F (r₀ ^ 2 * c) / (r₀ * c) + 1 / c <
        absQuantile F (r₀ ^ 2 * c) / (r₀ * c) + 1 / c + 1).trans_le (le_max_right _ _)
    have hpos := mEstimatorSaddle_pos_of_gt_locBound hρ0 hconv hLip F hγ0 hγ1 hr₀0 hr₀1 zero_le_one
      hcoerc₀ hR_gt
    obtain ⟨-, -, -, -, hmax⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hR_pos
    rw [mEstimatorProfile_def]
    exact hpos.trans_le (hmax _ (by positivity))
  set C_lo := 1 + 1 / (2 * β_min) + (1 / √γ) * γ / 2
  have hC_lo_pos : 0 < C_lo := by positivity
  set α_lo := min (min (α₀ / 2) α_sm) ((-mEstimatorProfile ρ F γ α₀) / (2 * C_lo))
  have hα_lo_pos : 0 < α_lo := by
    have hneg : 0 < -mEstimatorProfile ρ F γ α₀ := neg_pos.2 hα₀_neg
    positivity
  have hα_lo_lt : α_lo < α₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hα₀_pos)
  have hα_lo_gt : mEstimatorProfile ρ F γ α₀ < mEstimatorProfile ρ F γ α_lo := by
    have hα_lo_sm : α_lo ≤ α_sm := (min_le_left _ _).trans (min_le_right _ _)
    have hβ_lo := hβ_lb α_lo hα_lo_pos hα_lo_sm
    obtain ⟨hβ_pos, hβ_hi, -, -, -⟩ :=
      mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hα_lo_pos
    have hge := mEstimatorSaddle_ge (γ := γ) zero_le_one hα_lo_pos hβ_pos hconv hLip F
    have h1 : 1 / (2 * mEstimatorSaddleBeta ρ F γ α_lo) ≤ 1 / (2 * β_min) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 : -C_lo * α_lo ≤ mEstimatorProfile ρ F γ α_lo := by
      have ha : -1 * α_lo - α_lo * 1 ^ 2 / (2 * mEstimatorSaddleBeta ρ F γ α_lo) -
          α_lo * mEstimatorSaddleBeta ρ F γ α_lo * γ / 2 =
          -(1 + 1 / (2 * mEstimatorSaddleBeta ρ F γ α_lo) +
            mEstimatorSaddleBeta ρ F γ α_lo * γ / 2) * α_lo := by ring
      rw [ha] at hge
      have h3 : 1 + 1 / (2 * mEstimatorSaddleBeta ρ F γ α_lo) +
          mEstimatorSaddleBeta ρ F γ α_lo * γ / 2 ≤ C_lo := by
        dsimp only [C_lo]; nlinarith
      rw [mEstimatorProfile_def]
      exact (by nlinarith : -C_lo * α_lo ≤ _).trans hge
    have h3 : α_lo ≤ (-mEstimatorProfile ρ F γ α₀) / (2 * C_lo) := min_le_right _ _
    have h4 : C_lo * α_lo ≤ (-mEstimatorProfile ρ F γ α₀) / 2 := by
      have := mul_le_mul_of_nonneg_left h3 hC_lo_pos.le
      have halg : C_lo * ((-mEstimatorProfile ρ F γ α₀) / (2 * C_lo)) =
          (-mEstimatorProfile ρ F γ α₀) / 2 := by field_simp [hC_lo_pos.ne']
      linarith
    linarith
  have hprof_cont : ContinuousOn (mEstimatorProfile ρ F γ) (Icc α_lo R) := fun α hα ↦
    (hasDerivAt_mEstimatorProfile hconv hLip hmin' F hγ0 hγ1
      (hα_lo_pos.trans_le hα.1)).continuousAt.continuousWithinAt
  obtain ⟨αs, hαs_mem, hαs_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨α₀, hα_lo_lt.le, hR_gt_α₀.le⟩ hprof_cont
  have hαs_pos : 0 < αs := hα_lo_pos.trans_le hαs_mem.1
  have hαs_le_α₀ : mEstimatorProfile ρ F γ αs ≤ mEstimatorProfile ρ F γ α₀ :=
    hαs_min ⟨hα_lo_lt.le, hR_gt_α₀.le⟩
  have hαs_gt_lo : α_lo < αs := lt_of_le_of_ne hαs_mem.1 fun heq ↦ by
    rw [← heq] at hαs_le_α₀; linarith
  have hαs_lt_R : αs < R := lt_of_le_of_ne hαs_mem.2 fun heq ↦ by
    rw [heq] at hαs_le_α₀; linarith
  have hloc_min : IsLocalMin (mEstimatorProfile ρ F γ) αs := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hαs_gt_lo hαs_lt_R) fun α' hα' ↦
      hαs_min ⟨hα'.1.le, hα'.2.le⟩
  have hd_prof := hasDerivAt_mEstimatorProfile hconv hLip hmin' F hγ0 hγ1 hαs_pos
  have hd_zero :
      deriv (fun α' ↦ mEstimatorSaddle ρ F γ α' (mEstimatorSaddleBeta ρ F γ αs)) αs = 0 :=
    hd_prof.deriv ▸ hloc_min.deriv_eq_zero
  obtain ⟨hβs_pos, -, hβs_eq, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hαs_pos
  have hdβ_zero :
      deriv (fun β' ↦ mEstimatorSaddle ρ F γ αs β') (mEstimatorSaddleBeta ρ F γ αs) = 0 := by
    rw [(hasDerivAt_mEstimatorSaddle_beta zero_le_one hαs_pos hβs_pos hconv hLip F).deriv]
    rw [← mEstimatorResSqInt_def, hβs_eq, sub_self, zero_div]
  have hsol_ex : IsMEstimatorSystemSol ρ F γ αs (αs / mEstimatorSaddleBeta ρ F γ αs) :=
    (isMEstimatorSystemSol_iff_saddle_deriv_zero zero_le_one hαs_pos hβs_pos hconv hLip F).2
      ⟨hdβ_zero, hd_zero⟩
  have hsol_glob_min : ∀ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2 →
      sol.1 / sol.2 = mEstimatorSaddleBeta ρ F γ sol.1 ∧
      ∀ α' > (0 : ℝ), mEstimatorProfile ρ F γ sol.1 ≤ mEstimatorProfile ρ F γ α' := by
    intro sol hsol
    have hα : 0 < sol.1 := (isMEstimatorSystemSol_iff.1 hsol).1
    have hκ : 0 < sol.2 := (isMEstimatorSystemSol_iff.1 hsol).2.1
    set β := sol.1 / sol.2
    have hβ : 0 < β := div_pos hα hκ
    have hsol' : IsMEstimatorSystemSol ρ F γ sol.1 (sol.1 / β) := by
      rwa [show sol.1 / β = sol.2 by dsimp only [β]; field_simp [hα.ne', hκ.ne']]
    obtain ⟨hdβ', hdα'⟩ :=
      (isMEstimatorSystemSol_iff_saddle_deriv_zero zero_le_one hα hβ hconv hLip F).1 hsol'
    obtain ⟨-, -, -, huniqβ, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hα
    rw [(hasDerivAt_mEstimatorSaddle_beta zero_le_one hα hβ hconv hLip F).deriv] at hdβ'
    have hreq : mEstimatorResSqInt ρ F sol.1 β = sol.1 ^ 2 * γ := by
      rw [← mEstimatorResSqInt_def] at hdβ'
      have h0 : mEstimatorResSqInt ρ F sol.1 β - sol.1 ^ 2 * γ = 0 :=
        (div_eq_zero_iff.1 hdβ').resolve_right (by positivity)
      linarith
    have hβ_eq : β = mEstimatorSaddleBeta ρ F γ sol.1 := huniqβ β hβ hreq
    refine ⟨hβ_eq, fun α' hα' ↦ ?_⟩
    have hcv := convexOn_mEstimatorProfile hconv hLip hmin' F hγ0 hγ1
    have hdp := hasDerivAt_mEstimatorProfile hconv hLip hmin' F hγ0 hγ1 hα
    have hdp0 : HasDerivAt (mEstimatorProfile ρ F γ) 0 sol.1 := by
      rw [← hβ_eq, hdα'] at hdp; exact hdp
    rcases lt_trichotomy α' sol.1 with hlt | rfl | hgt
    · have hsl := hcv.slope_le_of_hasDerivAt hα' hα hlt hdp0
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl; linarith
    · exact le_rfl
    · have hsl := hcv.deriv_le_slope hα hα' hgt hdp0.differentiableAt
      rw [hdp0.deriv, slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hsl; linarith
  have huniq : ∀ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2 →
      sol = (αs, αs / mEstimatorSaddleBeta ρ F γ αs) := by
    intro sol hsol
    obtain ⟨hβ_eq, hmin_sol⟩ := hsol_glob_min sol hsol
    obtain ⟨-, hmin_s⟩ := hsol_glob_min (αs, αs / mEstimatorSaddleBeta ρ F γ αs) hsol_ex
    have hα_pos : 0 < sol.1 := (isMEstimatorSystemSol_iff.1 hsol).1
    have hκ_pos : 0 < sol.2 := (isMEstimatorSystemSol_iff.1 hsol).2.1
    have hα_eq : sol.1 = αs := by
      by_contra hne
      set α₁ := min sol.1 αs
      set α₂ := max sol.1 αs
      have hα₁_pos : 0 < α₁ := lt_min hα_pos hαs_pos
      have hα₂_pos : 0 < α₂ := hα₁_pos.trans_le min_le_max
      have hα_lt : α₁ < α₂ := lt_of_le_of_ne min_le_max fun heq ↦ by
        dsimp only [α₁, α₂] at heq
        rcases le_total sol.1 αs with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at heq; exact hne heq
        · rw [min_eq_right hle, max_eq_left hle] at heq; exact hne heq.symm
      have hg_eq : mEstimatorProfile ρ F γ α₁ = mEstimatorProfile ρ F γ α₂ := by
        dsimp only [α₁, α₂]
        rcases le_total sol.1 αs with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          exact le_antisymm (hmin_sol αs hαs_pos) (hmin_s sol.1 hα_pos)
        · rw [min_eq_right hle, max_eq_left hle]
          exact le_antisymm (hmin_s sol.1 hα_pos) (hmin_sol αs hαs_pos)
      set αm := (α₁ + α₂) / 2
      have hαm_pos : 0 < αm := by positivity
      have hg_m : mEstimatorProfile ρ F γ α₁ ≤ mEstimatorProfile ρ F γ αm := by
        dsimp only [α₁]
        rcases le_total sol.1 αs with hle | hle
        · rw [min_eq_left hle]; exact hmin_sol αm hαm_pos
        · rw [min_eq_right hle]; exact hmin_s αm hαm_pos
      obtain ⟨hβm_pos, -, -, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hαm_pos
      obtain ⟨-, -, -, -, hmax₁⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hα₁_pos
      obtain ⟨-, -, -, -, hmax₂⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 hα₂_pos
      set βm := mEstimatorSaddleBeta ρ F γ αm
      set κ₁ := α₁ / βm; set κ₂ := α₂ / βm
      have hκ₁ : 0 < κ₁ := div_pos hα₁_pos hβm_pos
      have hκ₂ : 0 < κ₂ := div_pos hα₂_pos hβm_pos
      have hdef := mEstimatorSaddle_midpoint_defect (γ := γ) zero_le_one hα₁_pos hα₂_pos hβm_pos
        hconv hLip F
      have h1 : mEstimatorSaddle ρ F γ α₁ βm ≤ mEstimatorProfile ρ F γ α₁ := by
        rw [mEstimatorProfile_def]; exact hmax₁ βm hβm_pos
      have h2 : mEstimatorSaddle ρ F γ α₂ βm ≤ mEstimatorProfile ρ F γ α₂ := by
        rw [mEstimatorProfile_def]; exact hmax₂ βm hβm_pos
      have hq_nn : ∀ p : ℝ × ℝ, 0 ≤
          (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
           ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2 :=
        fun _ ↦ sq_nonneg _
      have hint_nn : 0 ≤ ∫ p : ℝ × ℝ,
          (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
           ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
          ∂((gaussianReal 0 1).prod F) := integral_nonneg hq_nn
      have hint_zero : ∫ p : ℝ × ℝ,
          (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
           ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
          ∂((gaussianReal 0 1).prod F) = 0 := by
        have hpos_c : 0 < κ₁ * κ₂ / (4 * (κ₁ + κ₂)) := by positivity
        have hle0 : κ₁ * κ₂ / (4 * (κ₁ + κ₂)) * ∫ p : ℝ × ℝ,
            (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
             ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
            ∂((gaussianReal 0 1).prod F) ≤ 0 := by
          have hdef' : mEstimatorSaddle ρ F γ αm βm + κ₁ * κ₂ / (4 * (κ₁ + κ₂)) * ∫ p : ℝ × ℝ,
              (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
               ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
              ∂((gaussianReal 0 1).prod F) ≤
              (mEstimatorSaddle ρ F γ α₁ βm + mEstimatorSaddle ρ F γ α₂ βm) / 2 := hdef
          have hm_eq : mEstimatorProfile ρ F γ αm = mEstimatorSaddle ρ F γ αm βm :=
            mEstimatorProfile_def ρ F γ αm
          linarith only [hdef', h1, h2, hg_eq, hg_m, hm_eq]
        exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hpos_c) hint_nn
      let q : ℝ × ℝ → ℝ := fun p ↦
        (((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁ -
         ((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂) ^ 2
      have hq_cont : Continuous q := by
        have hc1 : Continuous (fun p : ℝ × ℝ ↦
            (α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) :=
          (lipschitzWith_id_sub_scalarProx
            (by simpa [smul_eq_mul] using hconv.smul hκ₁.le)).continuous.comp
            ((continuous_const.mul continuous_fst).add continuous_snd)
        have hc2 : Continuous (fun p : ℝ × ℝ ↦
            (α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) :=
          (lipschitzWith_id_sub_scalarProx
            (by simpa [smul_eq_mul] using hconv.smul hκ₂.le)).continuous.comp
            ((continuous_const.mul continuous_fst).add continuous_snd)
        exact ((hc1.div_const κ₁).sub (hc2.div_const κ₂)).pow 2
      have hq_int : Integrable q ((gaussianReal 0 1).prod F) := by
        refine (integrable_const (4 : ℝ)).mono' hq_cont.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        dsimp only [q]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (_ - _)]
        have ha : |((α₁ * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * p.1 + p.2)) / κ₁| ≤
            1 := by
          rw [abs_div, abs_of_pos hκ₁, div_le_one hκ₁]
          simpa using abs_sub_scalarProx_mul_le hκ₁.le zero_le_one hconv hLip (α₁ * p.1 + p.2)
        have hb : |((α₂ * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * p.1 + p.2)) / κ₂| ≤
            1 := by
          rw [abs_div, abs_of_pos hκ₂, div_le_one hκ₂]
          simpa using abs_sub_scalarProx_mul_le hκ₂.le zero_le_one hconv hLip (α₂ * p.1 + p.2)
        exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ha hb)) 2).trans_eq
          (by norm_num)
      have hae : ∀ᵐ p ∂((gaussianReal 0 1).prod F), q p = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hq_nn) hq_int).1 hint_zero
      have hae_swap : ∀ᵐ p' ∂(F.prod (gaussianReal 0 1)), q (p'.2, p'.1) = 0 := by
        rw [← Measure.prod_swap]
        refine (ae_map_iff measurable_swap.aemeasurable ?_).2 ?_
        · exact measurableSet_eq_fun (hq_cont.comp continuous_swap).measurable measurable_const
        · exact hae.mono fun p hp ↦ hp
      have hae_symm : ∀ᵐ w ∂F, ∀ᵐ z ∂(gaussianReal 0 1), q (z, w) = 0 :=
        Measure.ae_ae_of_ae_prod hae_swap
      obtain ⟨w₀, hw₀_ne, hw₀_ae⟩ :
          ∃ w₀ : ℝ, w₀ ≠ 0 ∧ ∀ᵐ z ∂(gaussianReal 0 1), q (z, w₀) = 0 := by
        by_contra hall
        have hsub : {w : ℝ | w ≠ 0} ⊆ {w : ℝ | ¬ ∀ᵐ z ∂(gaussianReal 0 1), q (z, w) = 0} :=
          fun w hw hz ↦ hall ⟨w, hw, hz⟩
        have hnull : F {w : ℝ | w ≠ 0} = 0 := measure_mono_null hsub (ae_iff.1 hae_symm)
        rw [hnull, ENNReal.toReal_zero] at hW; exact lt_irrefl 0 hW
      have hq_all : ∀ z : ℝ, q (z, w₀) = 0 := fun z ↦ by
        by_contra hnz
        have hpos : 0 < q (z, w₀) := lt_of_le_of_ne (hq_nn _) (Ne.symm hnz)
        have hc_z : Continuous (fun z' : ℝ ↦ q (z', w₀)) :=
          hq_cont.comp (continuous_id.prodMk continuous_const)
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc_z.continuousAt (q (z, w₀) / 2)
          (half_pos hpos)
        have hsub : Real.toEReal ⁻¹' Ioo ((z - δ : ℝ) : EReal) ((z + δ : ℝ) : EReal) ⊆
            {z' : ℝ | q (z', w₀) ≠ 0} := fun z' hz' ↦ by
          rw [EReal.preimage_coe_Ioo] at hz'
          have hd : dist z' z < δ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hz'.1, hz'.2]
          have hq' := hball hd
          rw [Real.dist_eq, abs_lt] at hq'
          exact ne_of_gt (by linarith only [hpos, hq'.1])
        have hmeas_pos := (TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
          (EReal.coe_lt_coe_iff.2 (by linarith only [hδ]))).trans_le (measure_mono hsub)
        rw [ae_iff.1 hw₀_ae] at hmeas_pos
        exact lt_irrefl 0 hmeas_pos
      have hspec := hq_all (-w₀ / α₁)
      have h0 : ((α₁ * (-w₀ / α₁) + w₀) -
          scalarProx (fun u ↦ κ₁ * ρ u) (α₁ * (-w₀ / α₁) + w₀)) / κ₁ -
          ((α₂ * (-w₀ / α₁) + w₀) -
          scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * (-w₀ / α₁) + w₀)) / κ₂ = 0 :=
        sq_eq_zero_iff.1 hspec
      have harg1 : α₁ * (-w₀ / α₁) + w₀ = 0 := by field_simp [hα₁_pos.ne']; ring
      rw [harg1, (sub_scalarProx_eq_zero_iff hκ₁ hconv hmin' 0).2 rfl, zero_div, zero_sub,
        neg_eq_zero, div_eq_zero_iff] at h0
      have hr2_zero : (α₂ * (-w₀ / α₁) + w₀) -
          scalarProx (fun u ↦ κ₂ * ρ u) (α₂ * (-w₀ / α₁) + w₀) = 0 :=
        h0.resolve_right hκ₂.ne'
      have harg2_zero : α₂ * (-w₀ / α₁) + w₀ = 0 :=
        (sub_scalarProx_eq_zero_iff hκ₂ hconv hmin' _).1 hr2_zero
      have hfact : α₂ * (-w₀ / α₁) + w₀ = (α₁ - α₂) * w₀ / α₁ := by
        field_simp [hα₁_pos.ne']; ring
      rw [hfact, div_eq_zero_iff] at harg2_zero
      have hmul0 := harg2_zero.resolve_right hα₁_pos.ne'
      rcases mul_eq_zero.1 hmul0 with hsub0 | hw0
      · linarith
      · exact hw₀_ne hw0
    ext
    · exact hα_eq
    · dsimp only
      have h1 : αs / sol.2 = mEstimatorSaddleBeta ρ F γ αs := hα_eq ▸ hβ_eq
      have h2 : sol.2 = αs / mEstimatorSaddleBeta ρ F γ αs := by
        rw [← h1]; field_simp [hαs_pos.ne', hκ_pos.ne']
      exact h2
  refine ⟨⟨(αs, αs / mEstimatorSaddleBeta ρ F γ αs), hsol_ex, huniq⟩,
    fun sol hsol r b hr0 hr1 hb hcoerc ↦ ?_⟩
  obtain ⟨-, hmin_sol⟩ := hsol_glob_min sol hsol
  by_contra hgt; push Not at hgt
  have hpos := mEstimatorSaddle_pos_of_gt_locBound hρ0 hconv hLip F hγ0 hγ1 hr0 hr1 hb hcoerc hgt
  obtain ⟨-, -, -, -, hmax⟩ :=
    mEstimatorSaddleBeta_spec hconv hLip hmin' F hγ0 hγ1 (isMEstimatorSystemSol_iff.1 hsol).1
  have hprof_pos : 0 < mEstimatorProfile ρ F γ sol.1 := by
    rw [mEstimatorProfile_def]; exact hpos.trans_le (hmax _ (by positivity))
  linarith [hmin_sol α₀ hα₀_pos]

/-- **Existence, uniqueness, and localization for the high-dimensional M-estimator nonlinear
system** (proved unconditionally under standard Lean axioms).

For every aspect ratio `γ ∈ (0, 1)`, there exists `c ∈ (0, 1)` depending only on `γ` (explicitly
`c = mEstimatorLocConst γ`) such that for every convex `L`-Lipschitz loss `ρ : ℝ → ℝ` (`0 < L`)
uniquely minimized at `0` and every probability measure `F : Measure ℝ` with
`0 < (F {w : ℝ | w ≠ 0}).toReal` and
`∃ δ > 0, ∀ lam > 0, 1 - γ + δ ≤ 𝔼[subdiffDistSq ρ G W lam]`:
1. `IsMEstimatorSystemSol ρ F γ α κ` admits a unique positive solution `(α, κ)`;
2. for every `r ∈ (0, 1]` and `b ≥ 0` with `∀ x, r * (|x| - b) ≤ (ρ x - ρ 0) / L`,
   `α ≤ absQuantile F (r ^ 2 * c) / (r * c) + b / c`. -/
theorem mEstimatorSystem_existsUnique_and_bound
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c > (0 : ℝ), c < 1 ∧
      ∀ (ρ : ℝ → ℝ) (F : Measure ℝ) [IsProbabilityMeasure F]
        (L : ℝ) (hL : 0 < L) (_hLip : LipschitzWith ⟨L, hL.le⟩ ρ)
        (_hconv : ConvexOn ℝ univ ρ)
        (_hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
        (_hW : 0 < (F {w : ℝ | w ≠ 0}).toReal)
        (_hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
          1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam
            ∂((gaussianReal 0 1).prod F)),
      (∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2) ∧
        ∀ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2 →
          ∀ (r b : ℝ), 0 < r → r ≤ 1 → 0 ≤ b →
            (∀ x : ℝ, r * (|x| - b) ≤ (ρ x - ρ 0) / L) →
            sol.1 ≤ absQuantile F (r ^ 2 * c) / (r * c) + b / c := by
  refine ⟨mEstimatorLocConst γ, mEstimatorLocConst_pos hγ1, mEstimatorLocConst_lt_one γ, ?_⟩
  intro ρ F _ L hL hLip hconv hmin hW hdom
  have hdom' : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
      1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq (normLoss ρ L) p.1 p.2 lam
        ∂((gaussianReal 0 1).prod F) := by
    obtain ⟨δ, hδ, h⟩ := hdom
    refine ⟨δ, hδ, fun lam hlam ↦ ?_⟩
    have h1 := h (lam / L) (div_pos hlam hL)
    have hcongr : (fun p : ℝ × ℝ ↦ subdiffDistSq ρ p.1 p.2 (lam / L)) =
        fun p : ℝ × ℝ ↦ subdiffDistSq (normLoss ρ L) p.1 p.2 lam := by
      funext p; rw [subdiffDistSq_normLoss hL, div_mul_cancel₀ _ hL.ne']
    rwa [hcongr] at h1
  obtain ⟨⟨⟨α₀, κ₀⟩, hsol₀, huniq₀⟩, hloc₀⟩ := mEstimatorSystem_normalized (normLoss_zero ρ L)
    (convexOn_normLoss hL hconv) (lipschitzWith_normLoss hL hLip) (min_normLoss hL hmin)
    F hW hγ0 hγ1 hdom'
  refine ⟨⟨(α₀, κ₀ / L), ?_, ?_⟩, ?_⟩
  · exact (isMEstimatorSystemSol_normLoss_iff hL hconv F).2 (by
      rwa [div_mul_cancel₀ _ hL.ne'])
  · intro sol hsol
    have heq := huniq₀ (sol.1, sol.2 * L) ((isMEstimatorSystemSol_normLoss_iff hL hconv F).1 hsol)
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext h1 (by dsimp only; rw [← h2, mul_div_cancel_right₀ _ hL.ne'])
  · intro sol hsol r b hr0 hr1 hb hcoerc
    exact hloc₀ (sol.1, sol.2 * L) ((isMEstimatorSystemSol_normLoss_iff hL hconv F).1 hsol)
      r b hr0 hr1 hb hcoerc

/-- **Scaled-loss existence, uniqueness, and `O(λ² + 1)` risk bound**
(proved unconditionally under standard Lean axioms).
Under the differentiability, bounded-derivative, and atomless-noise hypotheses of
`system_conditions_of_differentiable_bounded_deriv`, for every `γ ∈ (0, 1)` there exists a
constant `C > 0` depending only on `(γ, ρ, M, F)` such that for every scale `lam > 0`, the system
`IsMEstimatorSystemSol (scaledLoss ρ lam) F γ` has a unique solution `(α, κ)` and satisfies
`α ^ 2 ≤ C * (lam ^ 2 + 1)`. -/
theorem scaledLoss_existsUnique_and_sq_le
    {γ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) (hbdd : ∀ x : ℝ, |deriv ρ x| ≤ M)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : (F {0}).toReal = 0) :
    ∃ C > (0 : ℝ), ∀ {lam : ℝ}, 0 < lam →
      (∃! sol : ℝ × ℝ, IsMEstimatorSystemSol (scaledLoss ρ lam) F γ sol.1 sol.2) ∧
      ∀ sol : ℝ × ℝ, IsMEstimatorSystemSol (scaledLoss ρ lam) F γ sol.1 sol.2 →
        sol.1 ^ 2 ≤ C * (lam ^ 2 + 1) := by
  obtain ⟨c, hc0, -, hsys_apply⟩ := mEstimatorSystem_existsUnique_and_bound hγ0 hγ1
  obtain ⟨hM_pos, hLip, -, -, -⟩ :=
    system_conditions_of_differentiable_bounded_deriv hconv hdiff hmin hbdd hγ0 F hF0
  obtain ⟨r, hr0, hr1, b₀, hb₀, hscale⟩ :=
    scaledLoss_regularity_and_coercivity hM_pos hconv hdiff hmin hLip
  set A := absQuantile F (r ^ 2 * c) / (r * c)
  set B := b₀ / c
  have hA_nonneg : 0 ≤ A := div_nonneg (absQuantile_nonneg _ _) (mul_pos hr0 hc0).le
  have hB_nonneg : 0 ≤ B := div_nonneg hb₀ hc0.le
  set C := 2 * A ^ 2 + 2 * B ^ 2 + 1
  refine ⟨C, by positivity, fun {lam} hlam ↦ ?_⟩
  obtain ⟨hconv_l, hdiff_l, hderiv_l, hmin_l, hLip_l, hcoerc_l⟩ := hscale hlam
  have hbdd_l : ∀ x : ℝ, |deriv (scaledLoss ρ lam) x| ≤ lam * M := fun x ↦ by
    rw [hderiv_l x, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hbdd (x / lam)) hlam.le
  obtain ⟨_, _, hW, _, hdom_l⟩ :=
    system_conditions_of_differentiable_bounded_deriv hconv_l hdiff_l hmin_l hbdd_l hγ0 F hF0
  obtain ⟨hexu, hloc⟩ := hsys_apply (scaledLoss ρ lam) F (lam * M) (mul_pos hlam hM_pos)
    hLip_l hconv_l hmin_l hW hdom_l
  refine ⟨hexu, fun sol hsol ↦ ?_⟩
  have hα_le : sol.1 ≤ A + lam * B := by
    simpa only [A, B, mul_div_assoc] using
      hloc sol hsol r (lam * b₀) hr0 hr1 (mul_nonneg hlam.le hb₀) hcoerc_l
  have hsq1 : sol.1 ^ 2 ≤ (A + lam * B) ^ 2 :=
    pow_le_pow_left₀ (isMEstimatorSystemSol_iff.1 hsol).1.le hα_le 2
  have hsq2 : (A + lam * B) ^ 2 ≤ 2 * A ^ 2 + 2 * (lam * B) ^ 2 := by
    nlinarith [sq_nonneg (A - lam * B)]
  nlinarith [sq_nonneg lam, sq_nonneg A, sq_nonneg B]

end MainTheorems

end ProbabilityTheory

end

end
