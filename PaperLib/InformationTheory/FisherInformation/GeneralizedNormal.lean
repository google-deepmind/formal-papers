module

public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic

import PaperLib.Analysis.SpecialFunctions.GammaMultifactorial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.GeneralizedNormal.Moments
import TauCeti.Probability.Distributions.GeneralizedNormal.Relations

/-!
# Quadratic-Mean Score and Fisher Information for Generalized Normal Scale Families

Parametric score function, quadratic-mean differentiability (`InformationTheory.HasScoreAt`), and
exact single-observation and i.i.d. product Fisher information (`InformationTheory.fisherInfo`) for
the scale-parametrized generalized normal family
$s \mapsto \mathrm{generalizedNormalMeasure}\ m\ s\ p$ ($s > 0$, $p > 0$) on $\mathbb{R}$,
together with the arbitrary-mean Gaussian standard-deviation specialization and $s \le 0$ /
$p \le 0$ boundary non-regularity.

## Main declarations

- `InformationTheory.generalizedNormalScaleScoreFun`,
  `InformationTheory.generalizedNormalScaleScoreFun_def`,
  `InformationTheory.generalizedNormalScaleScoreFun_apply`,
  `InformationTheory.memLp_generalizedNormalScaleScoreFun`,
  `InformationTheory.generalizedNormalScaleScore`,
  `InformationTheory.generalizedNormalScaleScore_ae_eq`,
  `InformationTheory.generalizedNormalScaleScore_of_not_pos`.
- `InformationTheory.integral_generalizedNormalScaleScoreFun`,
  `InformationTheory.integral_sq_generalizedNormalScaleScoreFun`,
  `InformationTheory.variance_generalizedNormalScaleScoreFun`.
- `InformationTheory.tilted_generalizedNormalMeasure`,
  `InformationTheory.hasScoreAt_generalizedNormalMeasure`,
  `InformationTheory.fisherInfo_generalizedNormalMeasure`,
  `InformationTheory.toReal_fisherInfo_generalizedNormalMeasure`,
  `InformationTheory.fisherInfo_pi_generalizedNormalMeasure`,
  `InformationTheory.toReal_fisherInfo_pi_generalizedNormalMeasure`.
- `InformationTheory.fisherInfo_gaussianReal_stdDev`,
  `InformationTheory.toReal_fisherInfo_gaussianReal_stdDev`.
- `InformationTheory.not_exists_hasScoreAt_generalizedNormalMeasure_of_nonpos`,
  `InformationTheory.fisherInfo_generalizedNormalMeasure_of_nonpos`,
  `InformationTheory.generalizedNormal_fisherInfo_witness`.

## References

* Precious Ugo Abara, Sandra Hirche, *Fisher Information of a Family of Generalized Normal
  Distributions*, arXiv:2011.08683 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace InformationTheory

section ScoreDefinition

/-- Pointwise scale score function
$x \mapsto -s^{-1} + \frac{p |x - m|^p}{s^{p + 1}}$ for the generalized normal distribution
`generalizedNormalMeasure m s p` with location $m \in \mathbb{R}$, scale $s > 0$, and shape
$p > 0$. -/
noncomputable def generalizedNormalScaleScoreFun (m s p x : ℝ) : ℝ :=
  -s⁻¹ + p * |x - m| ^ p / s ^ (p + 1)

/-- Definitional unfolding of `generalizedNormalScaleScoreFun`. -/
lemma generalizedNormalScaleScoreFun_def (m s p x : ℝ) :
    generalizedNormalScaleScoreFun m s p x = -s⁻¹ + p * |x - m| ^ p / s ^ (p + 1) := by
  rfl

/-- Evaluation lemma for `generalizedNormalScaleScoreFun`. -/
@[simp]
lemma generalizedNormalScaleScoreFun_apply (m s p x : ℝ) :
    generalizedNormalScaleScoreFun m s p x = -s⁻¹ + p * |x - m| ^ p / s ^ (p + 1) := by
  rfl

/-- Square-integrability of `generalizedNormalScaleScoreFun m s p` under
`generalizedNormalMeasure m s p` for `0 < s` and `0 < p`. -/
theorem memLp_generalizedNormalScaleScoreFun (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    MemLp (generalizedNormalScaleScoreFun m s p) 2 (generalizedNormalMeasure m s p) := by
  have : IsProbabilityMeasure (generalizedNormalMeasure m s p) :=
    isProbabilityMeasure_generalizedNormalMeasure hs hp m
  have h1 : MemLp (fun _ : ℝ ↦ -s⁻¹) 2 (generalizedNormalMeasure m s p) := memLp_const (-s⁻¹)
  have hpow_int : Integrable (fun x : ℝ ↦ (|x - m| ^ p) ^ 2)
      (generalizedNormalMeasure m s p) := by
    have hpow : (fun x : ℝ ↦ (|x - m| ^ p) ^ 2) = fun x : ℝ ↦ |x - m| ^ (2 * p) := by
      ext x
      rw [← Real.rpow_natCast (|x - m| ^ p) 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        mul_comm]
    rw [hpow]
    exact (integrable_rpow_abs_sub_generalizedNormalMeasure_iff (q := 2 * p) hs hp m).mpr
      (by linarith)
  have h2 : MemLp (fun x : ℝ ↦ |x - m| ^ p) 2 (generalizedNormalMeasure m s p) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hpow_int
  refine (h1.add (h2.const_mul (p / s ^ (p + 1)))).ae_eq (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, generalizedNormalScaleScoreFun_apply]
  ring

/-- Canonical $L^2(\mathrm{generalizedNormalMeasure}\ m\ s\ p)$ scale score element representing
`generalizedNormalScaleScoreFun m s p` when $s > 0$ and $p > 0$ (and totalized to $0$ otherwise). -/
noncomputable def generalizedNormalScaleScore (m s p : ℝ) :
    Lp ℝ 2 (generalizedNormalMeasure m s p) := by
  classical
  exact if h : 0 < s ∧ 0 < p then
    (memLp_generalizedNormalScaleScoreFun m h.1 h.2).toLp (generalizedNormalScaleScoreFun m s p)
  else 0

/-- Almost-everywhere evaluation of `generalizedNormalScaleScore m s p` when `0 < s` and `0 < p`. -/
theorem generalizedNormalScaleScore_ae_eq (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    (generalizedNormalScaleScore m s p : ℝ → ℝ) =ᵐ[generalizedNormalMeasure m s p]
      generalizedNormalScaleScoreFun m s p := by
  classical
  have hdef : generalizedNormalScaleScore m s p =
      (memLp_generalizedNormalScaleScoreFun m hs hp).toLp
        (generalizedNormalScaleScoreFun m s p) := by
    unfold generalizedNormalScaleScore
    exact dite_eq_left_of_eq_true (eq_true ⟨hs, hp⟩)
  rw [hdef]
  exact (memLp_generalizedNormalScaleScoreFun m hs hp).coeFn_toLp

/-- Outside the positive parameter domain `0 < s ∧ 0 < p`, `generalizedNormalScaleScore m s p`
vanishes. -/
theorem generalizedNormalScaleScore_of_not_pos (m s p : ℝ) (h : ¬ (0 < s ∧ 0 < p)) :
    generalizedNormalScaleScore m s p = 0 := by
  classical
  unfold generalizedNormalScaleScore
  exact dite_eq_right_iff.mpr fun hpos ↦ absurd hpos h

end ScoreDefinition

section ScoreMoments

/-- For $s > 0$ and $p > 0$, the pointwise scale score has mean zero under
`generalizedNormalMeasure m s p`. -/
theorem integral_generalizedNormalScaleScoreFun (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    ∫ x, generalizedNormalScaleScoreFun m s p x ∂generalizedNormalMeasure m s p = 0 := by
  have : IsProbabilityMeasure (generalizedNormalMeasure m s p) :=
    isProbabilityMeasure_generalizedNormalMeasure hs hp m
  have hint_rpow : Integrable (fun x : ℝ ↦ |x - m| ^ p) (generalizedNormalMeasure m s p) :=
    (integrable_rpow_abs_sub_generalizedNormalMeasure_iff (q := p) hs hp m).mpr (by linarith)
  have hmom : ∫ x, |x - m| ^ p ∂generalizedNormalMeasure m s p = s ^ p / p := by
    rw [integral_rpow_abs_sub_generalizedNormalMeasure hs hp (by linarith) m,
      Real.Gamma_add_one_div_self hp.ne']
    have hΓ_ne : Real.Gamma p⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hp)).ne'
    rw [one_div]
    field_simp [hp.ne', hΓ_ne]
  simp only [generalizedNormalScaleScoreFun_apply]
  rw [integral_add (integrable_const (-s⁻¹)) ((hint_rpow.const_mul p).div_const (s ^ (p + 1))),
    integral_const, probReal_univ, one_smul, integral_div, integral_const_mul, hmom]
  have hpow : s ^ (p + 1) = s ^ p * s := by rw [Real.rpow_add hs, Real.rpow_one]
  have hne : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hs p).ne'
  rw [hpow]
  field_simp [hs.ne', hp.ne', hne]
  ring

/-- For $s > 0$ and $p > 0$, the squared pointwise scale score has integral $p / s^2$ under
`generalizedNormalMeasure m s p`. -/
theorem integral_sq_generalizedNormalScaleScoreFun (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    ∫ x, generalizedNormalScaleScoreFun m s p x ^ 2 ∂generalizedNormalMeasure m s p =
      p / s ^ 2 := by
  have : IsProbabilityMeasure (generalizedNormalMeasure m s p) :=
    isProbabilityMeasure_generalizedNormalMeasure hs hp m
  have hint1 : Integrable (fun x : ℝ ↦ |x - m| ^ p) (generalizedNormalMeasure m s p) :=
    (integrable_rpow_abs_sub_generalizedNormalMeasure_iff (q := p) hs hp m).mpr (by linarith)
  have hint2 : Integrable (fun x : ℝ ↦ |x - m| ^ (2 * p)) (generalizedNormalMeasure m s p) :=
    (integrable_rpow_abs_sub_generalizedNormalMeasure_iff (q := 2 * p) hs hp m).mpr
      (by linarith)
  have hmom1 : ∫ x, |x - m| ^ p ∂generalizedNormalMeasure m s p = s ^ p / p := by
    rw [integral_rpow_abs_sub_generalizedNormalMeasure hs hp (by linarith) m,
      Real.Gamma_add_one_div_self hp.ne', one_div]
    have hΓ_ne : Real.Gamma p⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hp)).ne'
    field_simp [hp.ne', hΓ_ne]
  have hmom2 : ∫ x, |x - m| ^ (2 * p) ∂generalizedNormalMeasure m s p =
      s ^ (2 * p) * (p + 1) / p ^ 2 := by
    rw [integral_rpow_abs_sub_generalizedNormalMeasure hs hp (by linarith) m]
    have harg : (2 * p + 1) / p = (p⁻¹ + 1) + 1 := by field_simp [hp.ne']; ring
    have hinv_ne : p⁻¹ ≠ 0 := inv_ne_zero hp.ne'
    have hinv1_ne : p⁻¹ + 1 ≠ 0 := by positivity
    have hΓ_ne : Real.Gamma p⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hp)).ne'
    rw [harg, Real.Gamma_add_one hinv1_ne, Real.Gamma_add_one hinv_ne]
    field_simp [hp.ne', hΓ_ne]
    ring
  have hsq : ∀ x : ℝ, generalizedNormalScaleScoreFun m s p x ^ 2 =
      (s ^ 2)⁻¹ - (2 * p / s ^ (p + 2)) * |x - m| ^ p +
        (p ^ 2 / s ^ (2 * p + 2)) * |x - m| ^ (2 * p) := by
    intro x
    rw [generalizedNormalScaleScoreFun_apply]
    have hpow2 : (|x - m| ^ p) ^ 2 = |x - m| ^ (2 * p) := by
      rw [← Real.rpow_natCast (|x - m| ^ p) 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        mul_comm]
    have hspow : (s ^ (p + 1)) ^ 2 = s ^ (2 * p + 2) := by
      rw [← Real.rpow_natCast (s ^ (p + 1)) 2, ← Real.rpow_mul hs.le, Nat.cast_ofNat]
      congr 1; ring
    have hspow1 : s * s ^ (p + 1) = s ^ (p + 2) := by
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs]
      congr 1; ring
    calc (-s⁻¹ + p * |x - m| ^ p / s ^ (p + 1)) ^ 2
        = (s ^ 2)⁻¹ - 2 * p * |x - m| ^ p / (s * s ^ (p + 1)) +
            p ^ 2 * (|x - m| ^ p) ^ 2 / (s ^ (p + 1)) ^ 2 := by
          rw [← inv_pow]; ring
      _ = (s ^ 2)⁻¹ - (2 * p / s ^ (p + 2)) * |x - m| ^ p +
            (p ^ 2 / s ^ (2 * p + 2)) * |x - m| ^ (2 * p) := by
          rw [hpow2, hspow, hspow1]; ring
  have hsub_int : Integrable (fun x : ℝ ↦ (s ^ 2)⁻¹ - (2 * p / s ^ (p + 2)) * |x - m| ^ p)
      (generalizedNormalMeasure m s p) :=
    (integrable_const _).sub (hint1.const_mul _)
  simp_rw [hsq]
  rw [integral_add hsub_int (hint2.const_mul _),
    integral_sub (integrable_const _) (hint1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hmom1,
    hmom2]
  have hpow1 : s ^ (p + 2) = s ^ p * s ^ 2 := by rw [Real.rpow_add hs, Real.rpow_two]
  have hpow2 : s ^ (2 * p + 2) = s ^ (2 * p) * s ^ 2 := by rw [Real.rpow_add hs, Real.rpow_two]
  have hne1 : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hs p).ne'
  have hne2 : s ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hs (2 * p)).ne'
  rw [hpow1, hpow2]
  field_simp [hs.ne', hp.ne', hne1, hne2]
  ring

/-- For $s > 0$ and $p > 0$, the variance of the pointwise scale score under
`generalizedNormalMeasure m s p` equals $p / s^2$. -/
theorem variance_generalizedNormalScaleScoreFun (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    variance (generalizedNormalScaleScoreFun m s p) (generalizedNormalMeasure m s p) =
      p / s ^ 2 := by
  have hmeas : AEMeasurable (generalizedNormalScaleScoreFun m s p)
      (generalizedNormalMeasure m s p) :=
    (memLp_generalizedNormalScaleScoreFun m hs hp).aestronglyMeasurable.aemeasurable
  rw [variance_of_integral_eq_zero hmeas (integral_generalizedNormalScaleScoreFun m hs hp),
    integral_sq_generalizedNormalScaleScoreFun m hs hp]

end ScoreMoments

section ExponentialTiltingAndFisherInfo

private lemma generalizedNormalPDFReal_mul_exp_sub_inv_rpow
    (m : ℝ) {s t p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) (x : ℝ) :
    generalizedNormalPDFReal m s p x * Real.exp ((s ^ (-p) - t ^ (-p)) * |x - m| ^ p) =
      (t / s) * generalizedNormalPDFReal m t p x := by
  rw [generalizedNormalPDFReal_of_pos hs hp, generalizedNormalPDFReal_of_pos ht hp,
    mul_assoc, ← Real.exp_add]
  have hrpow_s : |(x - m) / s| ^ p = |x - m| ^ p * s ^ (-p) := by
    rw [abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg _) hs.le, Real.rpow_neg hs.le,
      div_eq_mul_inv]
  have hrpow_t : |(x - m) / t| ^ p = |x - m| ^ p * t ^ (-p) := by
    rw [abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg _) ht.le, Real.rpow_neg ht.le,
      div_eq_mul_inv]
  have hexp : -|(x - m) / s| ^ p + (s ^ (-p) - t ^ (-p)) * |x - m| ^ p =
      -|(x - m) / t| ^ p := by
    rw [hrpow_s, hrpow_t]
    ring
  rw [hexp]
  have hΓ : Real.Gamma p⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hp)).ne'
  field_simp [hs.ne', ht.ne', hΓ]

private lemma integrable_exp_sub_inv_rpow_generalizedNormalMeasure
    (m : ℝ) {s t p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ Real.exp ((s ^ (-p) - t ^ (-p)) * |x - m| ^ p))
      (generalizedNormalMeasure m s p) := by
  rw [integrable_generalizedNormalMeasure_iff]
  simp_rw [smul_eq_mul, generalizedNormalPDFReal_mul_exp_sub_inv_rpow m hs ht hp]
  exact (integrable_generalizedNormalPDFReal m t p).const_mul (t / s)

private lemma integral_exp_sub_inv_rpow_generalizedNormalMeasure
    (m : ℝ) {s t p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) :
    ∫ x, Real.exp ((s ^ (-p) - t ^ (-p)) * |x - m| ^ p) ∂generalizedNormalMeasure m s p =
      t / s := by
  rw [integral_generalizedNormalMeasure_eq]
  simp_rw [smul_eq_mul, generalizedNormalPDFReal_mul_exp_sub_inv_rpow m hs ht hp]
  rw [integral_const_mul, integral_generalizedNormalPDFReal_eq_one ht hp m, mul_one]

/-- Exponential tilting of `generalizedNormalMeasure m s p` along the sufficient statistic
$x \mapsto |x - m|^p$ with natural parameter shift $s^{-p} - t^{-p}$ yields
`generalizedNormalMeasure m t p`. -/
theorem tilted_generalizedNormalMeasure (m : ℝ) {s t p : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hp : 0 < p) :
    (generalizedNormalMeasure m s p).tilted
      (fun x ↦ (s ^ (-p) - t ^ (-p)) * |x - m| ^ p) = generalizedNormalMeasure m t p := by
  rw [generalizedNormalMeasure_eq_withDensity m s p,
    TauCeti.tilted_withDensity (measurable_generalizedNormalPDF m s p).aemeasurable
      (by fun_prop),
    ← generalizedNormalMeasure_eq_withDensity m s p,
    integral_exp_sub_inv_rpow_generalizedNormalMeasure m hs ht hp,
    generalizedNormalMeasure_eq_withDensity m t p]
  congr 1
  ext x
  rw [generalizedNormalPDF_eq_ofReal, generalizedNormalPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (generalizedNormalPDFReal_nonneg m s p x),
    ← mul_div_assoc, generalizedNormalPDFReal_mul_exp_sub_inv_rpow m hs ht hp,
    mul_div_cancel_left₀ _ (div_pos ht hs).ne']

private lemma zero_mem_interior_integrableExpSet_abs_sub_rpow
    (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    (0 : ℝ) ∈ interior (integrableExpSet
      (fun x : ℝ ↦ |x - m| ^ p) (generalizedNormalMeasure m s p)) := by
  have hsub : Iio (s ^ (-p)) ⊆ integrableExpSet
      (fun x : ℝ ↦ |x - m| ^ p) (generalizedNormalMeasure m s p) := by
    intro η hη
    rw [mem_Iio] at hη
    have hdiff_pos : 0 < s ^ (-p) - η := sub_pos.mpr hη
    let t : ℝ := (s ^ (-p) - η) ^ (-1 / p)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hdiff_pos (-1 / p)
    have ht_rpow : t ^ (-p) = s ^ (-p) - η := by
      dsimp [t]
      rw [← Real.rpow_mul hdiff_pos.le,
        show (-1 / p) * -p = 1 by field_simp [hp.ne'], Real.rpow_one]
    have hη_eq : η = s ^ (-p) - t ^ (-p) := by linarith
    change Integrable (fun x : ℝ ↦ Real.exp (η * |x - m| ^ p)) (generalizedNormalMeasure m s p)
    rw [hη_eq]
    exact integrable_exp_sub_inv_rpow_generalizedNormalMeasure m hs ht_pos hp
  exact mem_interior.mpr ⟨Iio (s ^ (-p)), hsub, isOpen_Iio,
    mem_Iio.mpr (Real.rpow_pos_of_pos hs (-p))⟩

/-- **Quadratic-mean differentiability of the generalized normal scale family**: for every
$m \in \mathbb{R}$, $s > 0$, and $p > 0$, the family
$t \mapsto \mathrm{generalizedNormalMeasure}\ m\ t\ p$ is differentiable in quadratic mean at $s$
with parametric score `generalizedNormalScaleScore m s p`. -/
theorem hasScoreAt_generalizedNormalMeasure (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    HasScoreAt (fun t ↦ generalizedNormalMeasure m t p) s
      (generalizedNormalScaleScore m s p) := by
  let μ₀ := generalizedNormalMeasure m s p
  let T : ℝ → ℝ := fun x ↦ |x - m| ^ p
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_generalizedNormalMeasure hs hp m
  let ψ : ℝ → ℝ := fun t ↦ s ^ (-p) - t ^ (-p)
  have hψ_s : ψ s = 0 := sub_self _
  have hψs_mem : ψ s ∈ interior (integrableExpSet T μ₀) := by
    rw [hψ_s]
    exact zero_mem_interior_integrableExpSet_abs_sub_rpow m hs hp
  have h_tilt_score : HasScoreAt (fun η ↦ μ₀.tilted (η * T ·)) (ψ s)
      (tiltedScore T μ₀ hψs_mem) :=
    hasScoreAt_tilted_mul hψs_mem
  have hψ_deriv : HasDerivAt ψ (p / s ^ (p + 1)) s := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t ^ (-p)) (-p * s ^ (-p - 1)) s :=
      Real.hasDerivAt_rpow_const (p := -p) (Or.inl hs.ne')
    have hpow : s ^ (-p - 1) = (s ^ (p + 1))⁻¹ := by
      rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hs.le]
    convert (hasDerivAt_const s (s ^ (-p))).sub hinv using 1
    rw [hpow]
    ring
  have h_comp : HasScoreAt (fun t ↦ μ₀.tilted (ψ t * T ·)) s
      ((p / s ^ (p + 1)) • tiltedScore T μ₀ hψs_mem) :=
    h_tilt_score.comp_hasDerivAt hψ_deriv
  have hP_nhds : (fun t ↦ μ₀.tilted (ψ t * T ·)) =ᶠ[𝓝 s]
      fun t ↦ generalizedNormalMeasure m t p := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact tilted_generalizedNormalMeasure m hs ht hp
  have hμ_zero : μ₀.tilted (ψ s * T ·) = generalizedNormalMeasure m s p := by
    simpa only [hψ_s, zero_mul] using tilted_const μ₀ 0
  have hderiv_cgf : deriv (cgf T μ₀) (ψ s) = s ^ p / p := by
    have h1 := integral_tilted_mul_self hψs_mem
    have hmom : ∫ x, |x - m| ^ p ∂generalizedNormalMeasure m s p = s ^ p / p := by
      rw [integral_rpow_abs_sub_generalizedNormalMeasure hs hp (by linarith) m,
        Real.Gamma_add_one_div_self hp.ne', one_div]
      have hΓ_ne : Real.Gamma p⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hp)).ne'
      field_simp [hp.ne', hΓ_ne]
    rw [hμ_zero, show (T : ℝ → ℝ) = fun x ↦ |x - m| ^ p from rfl, hmom] at h1
    exact h1.symm
  refine h_comp.congr_nhds hP_nhds ?_
  have hsmul := Lp.coeFn_smul (p / s ^ (p + 1)) (tiltedScore T μ₀ hψs_mem)
  have hgen : (generalizedNormalScaleScore m s p : ℝ → ℝ) =ᵐ[μ₀.tilted (ψ s * T ·)]
      generalizedNormalScaleScoreFun m s p := by
    rw [EventuallyEq, hμ_zero]
    exact generalizedNormalScaleScore_ae_eq m hs hp
  filter_upwards [hsmul, tiltedScore_ae_eq hψs_mem, hgen] with x hx1 hx2 hx3
  rw [Pi.smul_apply, smul_eq_mul] at hx1
  rw [hx1, hx2, hderiv_cgf, hx3, generalizedNormalScaleScoreFun_apply]
  dsimp [T]
  have hpow : s ^ (p + 1) = s ^ p * s := by rw [Real.rpow_add hs, Real.rpow_one]
  have hne : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hs p).ne'
  rw [hpow]
  field_simp [hs.ne', hp.ne', hne]
  ring

/-- Single-observation Fisher information (`ℝ≥0∞`-valued) of the generalized normal scale family
$t \mapsto \mathrm{generalizedNormalMeasure}\ m\ t\ p$ at $s > 0$, $p > 0$ equals
$\mathrm{ENNReal.ofReal}(p / s^2)$. -/
theorem fisherInfo_generalizedNormalMeasure (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    fisherInfo (fun t ↦ generalizedNormalMeasure m t p) s = ENNReal.ofReal (p / s ^ 2) := by
  have hscore := hasScoreAt_generalizedNormalMeasure m hs hp
  rw [← ENNReal.ofReal_toReal hscore.fisherInfo_ne_top,
    hscore.toReal_fisherInfo_eq_integral_sq,
    ← integral_sq_generalizedNormalScaleScoreFun m hs hp]
  refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
  filter_upwards [generalizedNormalScaleScore_ae_eq m hs hp] with x hx
  rw [hx]

/-- Real-valued single-observation Fisher information of
$t \mapsto \mathrm{generalizedNormalMeasure}\ m\ t\ p$ at $s > 0$, $p > 0$ equals $p / s^2$. -/
theorem toReal_fisherInfo_generalizedNormalMeasure (m : ℝ) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    (fisherInfo (fun t ↦ generalizedNormalMeasure m t p) s).toReal = p / s ^ 2 := by
  rw [fisherInfo_generalizedNormalMeasure m hs hp, ENNReal.toReal_ofReal (by positivity)]

/-- i.i.d. product Fisher information (`ℝ≥0∞`-valued) of `generalizedNormalMeasure m · p` over
a finite index type $\iota$ equals $|\iota| \cdot \mathrm{ENNReal.ofReal}(p / s^2)$. -/
theorem fisherInfo_pi_generalizedNormalMeasure (ι : Type*) [Fintype ι] (m : ℝ) {s p : ℝ}
    (hs : 0 < s) (hp : 0 < p) :
    fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ generalizedNormalMeasure m t p) s =
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (p / s ^ 2) := by
  rw [(hasScoreAt_generalizedNormalMeasure m hs hp).fisherInfo_pi,
    fisherInfo_generalizedNormalMeasure m hs hp]

/-- Real-valued i.i.d. product Fisher information of `generalizedNormalMeasure m · p` over a
finite index type $\iota$ equals $|\iota| \, p / s^2$. -/
theorem toReal_fisherInfo_pi_generalizedNormalMeasure (ι : Type*) [Fintype ι] (m : ℝ) {s p : ℝ}
    (hs : 0 < s) (hp : 0 < p) :
    (fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ generalizedNormalMeasure m t p) s).toReal =
      (Fintype.card ι : ℝ) * (p / s ^ 2) := by
  rw [fisherInfo_pi_generalizedNormalMeasure ι m hs hp, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]

end ExponentialTiltingAndFisherInfo

section GaussianAndBoundary

/-- For arbitrary fixed mean $m \in \mathbb{R}$, the Gaussian family parameterized by standard
deviation $\theta > 0$ satisfies
$\mathrm{fisherInfo}(t \mapsto \mathrm{gaussianReal}\ m\ (t^2).\mathrm{toNNReal}, \theta) =
\mathrm{ENNReal.ofReal}(2 / \theta^2)$. -/
theorem fisherInfo_gaussianReal_stdDev (m : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    fisherInfo (fun t ↦ gaussianReal m (t ^ 2).toNNReal) θ = ENNReal.ofReal (2 / θ ^ 2) := by
  have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hP_nhds : (fun t ↦ generalizedNormalMeasure m (√2 * t) 2) =ᶠ[𝓝 θ]
      fun t ↦ gaussianReal m (t ^ 2).toNNReal := by
    filter_upwards [lt_mem_nhds hθ] with t ht
    rw [generalizedNormalMeasure_two (mul_pos hsqrt2 ht) m]
    congr 2
    rw [mul_pow, Real.sq_sqrt zero_le_two, mul_div_cancel_left₀ _ two_ne_zero]
  rw [← fisherInfo_congr_nhds hP_nhds]
  have hscore := hasScoreAt_generalizedNormalMeasure m (mul_pos hsqrt2 hθ) two_pos
  have hderiv : HasDerivAt (fun t : ℝ ↦ √2 * t) (√2) θ := by
    simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (√2)
  rw [hscore.fisherInfo_comp_hasDerivAt hderiv,
    fisherInfo_generalizedNormalMeasure m (mul_pos hsqrt2 hθ) two_pos,
    ← ENNReal.ofReal_mul (sq_nonneg (√2))]
  congr 1
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  field_simp [hθ.ne']

/-- Real-valued Fisher information of the Gaussian family parameterized by standard deviation
$\theta > 0$ at arbitrary mean $m \in \mathbb{R}$. -/
theorem toReal_fisherInfo_gaussianReal_stdDev (m : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (fisherInfo (fun t ↦ gaussianReal m (t ^ 2).toNNReal) θ).toReal = 2 / θ ^ 2 := by
  rw [fisherInfo_gaussianReal_stdDev m hθ, ENNReal.toReal_ofReal (by positivity)]

/-- Boundary sharpness: outside the positive parameter locus $0 < s \land 0 < p$,
`generalizedNormalMeasure m s p` is the zero measure and therefore fails `HasScoreAt`. -/
theorem not_exists_hasScoreAt_generalizedNormalMeasure_of_nonpos (m s p : ℝ)
    (h : ¬ (0 < s ∧ 0 < p)) :
    ¬ ∃ u : Lp ℝ 2 (generalizedNormalMeasure m s p),
      HasScoreAt (fun t ↦ generalizedNormalMeasure m t p) s u := by
  rintro ⟨u, hu⟩
  have hprob := hu.isProbabilityMeasure
  rw [generalizedNormalMeasure_of_not_pos h] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Outside $0 < s \land 0 < p$, `fisherInfo (fun t ↦ generalizedNormalMeasure m t p) s = ∞`. -/
theorem fisherInfo_generalizedNormalMeasure_of_nonpos (m s p : ℝ)
    (h : ¬ (0 < s ∧ 0 < p)) :
    fisherInfo (fun t ↦ generalizedNormalMeasure m t p) s = ∞ :=
  fisherInfo_eq_top_iff.mpr (not_exists_hasScoreAt_generalizedNormalMeasure_of_nonpos m s p h)

/-- Concrete non-vacuity and boundary witness across general location, scale, shape, Gaussian
standard-deviation specialization, and the $s = 0$ degenerate boundary. -/
theorem generalizedNormal_fisherInfo_witness :
    (fisherInfo (fun t ↦ generalizedNormalMeasure 3 t 4) 2).toReal = 1 ∧
    (fisherInfo (fun t ↦ gaussianReal (-1) (t ^ 2).toNNReal) 1).toReal = 2 ∧
    (fisherInfo (fun t ↦ Measure.pi fun _ : Fin 3 ↦ generalizedNormalMeasure 0 t 4) 2).toReal =
      3 ∧
    fisherInfo (fun t ↦ generalizedNormalMeasure 0 t 4) 0 = ∞ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toReal_fisherInfo_generalizedNormalMeasure 3 two_pos (by norm_num)]
    norm_num
  · rw [toReal_fisherInfo_gaussianReal_stdDev (-1) zero_lt_one]
    norm_num
  · rw [toReal_fisherInfo_pi_generalizedNormalMeasure (Fin 3) 0 two_pos (by norm_num)]
    norm_num
  · exact fisherInfo_generalizedNormalMeasure_of_nonpos 0 0 4 (by norm_num)

end GaussianAndBoundary

end InformationTheory
