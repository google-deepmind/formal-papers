module

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedNormBound
import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.MarchenkoPastur.Continuity
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Companion Marchenko–Pastur Stieltjes Transform and High-Moment Operator-Norm Bounds

1. **Companion Marchenko–Pastur Stieltjes transform on `ℂ \ ℝ_{≥ 0}`**:
   For `κ > 0`, `ProbabilityTheory.companionMPStieltjes κ` is the resolvent transform of
   `generalizedCompanionMPMeasure κ (Measure.dirac 1)`, holomorphic on
   `ProbabilityTheory.slitRight = {z : ℂ | ¬ (0 ≤ z.re ∧ z.im = 0)}`. We prove its link to
   `TauCeti.Probability.marchenkoPastur`, conjugation symmetry, Herglotz sign conditions,
   quadratic equation `z v(z)^2 + (1 - κ + z) v(z) + 1 = 0`, radical closed form and positivity
   of `ProbabilityTheory.companionMPStieltjesReal κ` on `(-∞, 0)`, integral and algebraic
   derivative identities (including the derivative of `(-z v(z) - z)⁻¹`), joint continuity on
   `(0, ∞) × slitRight`, and uniform compact convergence of `v` and `v'` as `κ_n → κ > 0`.
2. **High-moment anisotropic sample covariance operator-norm bound on varying probability spaces**:
   For independent mean-zero, unit-variance arrays `Z n` on varying probability spaces `(Ω n, P n)`
   with uniformly bounded eighth moments `≤ M₈` and `p n / n → κ > 0`, truncation at `n ^ (1 / 3)`
   and `ProbabilityTheory.integral_trace_pow_sampleCovariance_le` give
   `P n {ω | C_A * (32 * (2 + κ) + 1) + 1 < ‖anisotropicSampleCovariance (A n) (Z n ω)‖} → 0`
   and `ProbabilityTheory.IsBigOInProbability`.

## Main declarations

* `ProbabilityTheory.slitRight`, `ProbabilityTheory.isOpen_slitRight`,
  `ProbabilityTheory.companionMPStieltjes`, `ProbabilityTheory.companionMPStieltjesReal`,
  `ProbabilityTheory.companionMPStieltjes_eq_mul_marchenkoPastur_add`,
  `ProbabilityTheory.differentiableOn_companionMPStieltjes`,
  `ProbabilityTheory.companionMPStieltjes_conj`,
  `ProbabilityTheory.im_companionMPStieltjes_pos_of_im_pos`,
  `ProbabilityTheory.im_companionMPStieltjes_neg_of_im_neg`,
  `ProbabilityTheory.im_companionMPStieltjes_mul_im_pos`,
  `ProbabilityTheory.companionMPStieltjesReal_pos`,
  `ProbabilityTheory.companionMPStieltjesReal_add_one_pos`,
  `ProbabilityTheory.companionMPStieltjes_quad_eq`,
  `ProbabilityTheory.one_add_companionMPStieltjes_ne_zero`,
  `ProbabilityTheory.mul_one_add_companionMPStieltjes_ne_zero`,
  `ProbabilityTheory.neg_mul_companionMPStieltjes_sub_ne_zero`,
  `ProbabilityTheory.companionMPStieltjes_eq_neg_inv`,
  `ProbabilityTheory.companionMPStieltjesReal_eq`.
* `ProbabilityTheory.hasDerivAt_companionMPStieltjes`,
  `ProbabilityTheory.deriv_companionMPStieltjes_eq_integral`,
  `ProbabilityTheory.two_mul_mul_companionMPStieltjes_add_ne_zero`,
  `ProbabilityTheory.deriv_companionMPStieltjes_eq_div`,
  `ProbabilityTheory.hasDerivAt_companionMPStieltjesReal`,
  `ProbabilityTheory.deriv_companionMPStieltjesReal_pos`,
  `ProbabilityTheory.deriv_companionMPStieltjesReal_div_sq_pos`,
  `ProbabilityTheory.hasDerivAt_inv_neg_mul_companionMPStieltjes_sub`,
  `ProbabilityTheory.continuousOn_companionMPStieltjesReal`,
  `ProbabilityTheory.tendsto_companionMPStieltjesReal_of_tendsto`,
  `ProbabilityTheory.continuousOn_companionMPStieltjes_joint`,
  `ProbabilityTheory.continuousOn_deriv_companionMPStieltjes_joint`,
  `ProbabilityTheory.tendsto_uniform_companionMPStieltjes_on_compact`,
  `ProbabilityTheory.tendsto_uniform_deriv_companionMPStieltjes_on_compact`.
* `ProbabilityTheory.tendsto_prob_l2_opNorm_sampleCovariance_gt`,
  `ProbabilityTheory.tendsto_prob_l2_opNorm_anisotropicSampleCovariance_gt`,
  `ProbabilityTheory.eventually_measureReal_l2_opNorm_anisotropicSampleCovariance_gt_le`,
  `ProbabilityTheory.isBigOInProbability_l2_opNorm_anisotropicSampleCovariance`,
  `ProbabilityTheory.companionMPStieltjesReal_one_neg_one`,
  `ProbabilityTheory.companionMPStieltjesReal_one_neg_one_pos`,
  `ProbabilityTheory.tendsto_prob_l2_opNorm_rademacherSampleCovariance_gt`,
  `ProbabilityTheory.isBigOInProbability_l2_opNorm_rademacherSampleCovariance`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal Real

namespace ProbabilityTheory

/-! ### Part 1: Companion Marchenko–Pastur Stieltjes Transform on `ℂ \ ℝ_{≥ 0}` -/

section CompanionStieltjesDefinitions

/-- The slit complex plane `ℂ \ ℝ_{≥ 0}` obtained by removing the nonnegative real ray. -/
def slitRight : Set ℂ := {z : ℂ | ¬ (0 ≤ z.re ∧ z.im = 0)}

/-- Definitional characterization of `slitRight`. -/
theorem slitRight_def : slitRight = {z : ℂ | ¬ (0 ≤ z.re ∧ z.im = 0)} := by rfl

/-- Membership characterization for `slitRight`. -/
@[simp, grind =]
theorem mem_slitRight_iff {z : ℂ} : z ∈ slitRight ↔ ¬ (0 ≤ z.re ∧ z.im = 0) := by rfl

/-- Equivalent disjunctive characterization: `z ∈ slitRight ↔ z.re < 0 ∨ z.im ≠ 0`. -/
theorem mem_slitRight_iff_lt_or_ne {z : ℂ} : z ∈ slitRight ↔ z.re < 0 ∨ z.im ≠ 0 := by
  simp only [mem_slitRight_iff, not_and_or, not_le]

/-- `slitRight` is an open subset of `ℂ`. -/
theorem isOpen_slitRight : IsOpen slitRight := by
  rw [show slitRight = {z : ℂ | z.re < 0} ∪ {z : ℂ | z.im ≠ 0} from
    Set.ext fun _ ↦ mem_slitRight_iff_lt_or_ne]
  exact (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- Every negative real number belongs to `slitRight`. -/
theorem ofReal_mem_slitRight_of_neg {x : ℝ} (hx : x < 0) : (x : ℂ) ∈ slitRight :=
  mem_slitRight_iff_lt_or_ne.mpr (Or.inl (by simpa using hx))

/-- Every non-real complex number belongs to `slitRight`. -/
theorem mem_slitRight_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ slitRight :=
  mem_slitRight_iff_lt_or_ne.mpr (Or.inr hz)

/-- Every point of `slitRight` is nonzero. -/
theorem ne_zero_of_mem_slitRight {z : ℂ} (hz : z ∈ slitRight) : z ≠ 0 := fun h0 ↦ by
  rw [h0, mem_slitRight_iff] at hz; exact hz ⟨le_rfl, rfl⟩

/-- The companion Marchenko–Pastur Stieltjes transform `v_κ(z)` defined as the resolvent transform
of `generalizedCompanionMPMeasure κ (Measure.dirac 1)`. -/
noncomputable def companionMPStieltjes (κ : ℝ) (z : ℂ) : ℂ :=
  resolventTransform (generalizedCompanionMPMeasure κ (Measure.dirac 1)) z

/-- Definitional formula for `companionMPStieltjes`. -/
theorem companionMPStieltjes_def (κ : ℝ) (z : ℂ) :
    companionMPStieltjes κ z =
      resolventTransform (generalizedCompanionMPMeasure κ (Measure.dirac 1)) z := by rfl

/-- Real specialization of the companion Marchenko–Pastur Stieltjes transform on `ℝ`. -/
noncomputable def companionMPStieltjesReal (κ x : ℝ) : ℝ :=
  (companionMPStieltjes κ (x : ℂ)).re

/-- Definitional formula for `companionMPStieltjesReal`. -/
theorem companionMPStieltjesReal_def (κ x : ℝ) :
    companionMPStieltjesReal κ x = (companionMPStieltjes κ (x : ℂ)).re := by rfl

private theorem notMem_image_support_of_subset_Ici {μ : Measure ℝ} (hsub : μ.support ⊆ Ici 0)
    {z : ℂ} (hz : z ∈ slitRight) : z ∉ algebraMap ℝ ℂ '' μ.support := by
  rintro ⟨t, ht, rfl⟩; exact hz ⟨by simpa using hsub ht, by simp⟩

private theorem companion_isCompactNonnegProb {κ : ℝ} (hκ : 0 ≤ κ) :
    IsCompactNonnegProbMeasure (generalizedCompanionMPMeasure κ (Measure.dirac 1)) :=
  isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hκ isCompactNonnegProbMeasure_dirac_one

private theorem notMem_companion_support {κ : ℝ} (hκ : 0 ≤ κ) {z : ℂ} (hz : z ∈ slitRight) :
    z ∉ algebraMap ℝ ℂ '' (generalizedCompanionMPMeasure κ (Measure.dirac 1)).support :=
  notMem_image_support_of_subset_Ici (companion_isCompactNonnegProb hκ).support_subset_Ici hz

private theorem notMem_mp_support (y : ℝ≥0) {z : ℂ} (hz : z ∈ slitRight) :
    z ∉ algebraMap ℝ ℂ '' (TauCeti.Probability.marchenkoPastur y).support := by
  have hsub := support_marchenkoPasturMeasure_subset (y : ℝ)
  rw [marchenkoPasturMeasure_coe_nnreal] at hsub
  exact notMem_image_support_of_subset_Ici (hsub.trans Icc_subset_Ici_self) hz

/-- On the real line, the imaginary part of `companionMPStieltjes κ (x : ℂ)` vanishes. -/
@[simp]
theorem im_companionMPStieltjes_ofReal (κ x : ℝ) : (companionMPStieltjes κ (x : ℂ)).im = 0 := by
  rw [companionMPStieltjes_def]
  rcases lt_or_ge κ 0 with hneg | hκ
  · rw [generalizedCompanionMPMeasure_of_not (fun h ↦ hneg.not_ge h.1)]; simp
  · have := (companion_isCompactNonnegProb hκ).isProbabilityMeasure
    rw [MeasureTheory.im_resolventTransform]; simp

/-- On the real line, `companionMPStieltjes κ (x : ℂ)` equals the cast of
`companionMPStieltjesReal κ x`. -/
theorem companionMPStieltjes_ofReal (κ x : ℝ) :
    companionMPStieltjes κ (x : ℂ) = (companionMPStieltjesReal κ x : ℂ) :=
  Complex.ext (by simp [companionMPStieltjesReal_def]) (by simp)

end CompanionStieltjesDefinitions

section CompanionStieltjesAlgebra

private theorem slitDist_le_norm_sub {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    max (-z.re) |z.im| ≤ ‖(t : ℂ) - z‖ :=
  max_le ((by linarith : -z.re ≤ t - z.re).trans
    ((le_abs_self _).trans (by simpa using Complex.abs_re_le_norm ((t : ℂ) - z))))
    (by simpa using Complex.abs_im_le_norm ((t : ℂ) - z))

private theorem slitDist_pos {z : ℂ} (hz : z ∈ slitRight) : 0 < max (-z.re) |z.im| :=
  (mem_slitRight_iff_lt_or_ne.mp hz).elim (fun h ↦ lt_max_of_lt_left (neg_pos.mpr h))
    (fun h ↦ lt_max_of_lt_right (abs_pos.mpr h))

private theorem generalizedMarchenkoPasturMeasure_dirac_one {κ : ℝ} (hκ : 0 < κ) :
    generalizedMarchenkoPasturMeasure κ (Measure.dirac 1) =
      TauCeti.Probability.marchenkoPastur ⟨κ, hκ.le⟩ := by
  rw [generalizedMarchenkoPasturMeasure_dirac hκ zero_le_one,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id from funext one_mul, Measure.map_id,
    marchenkoPasturMeasure_eq_marchenkoPastur hκ.le]

private theorem resolventTransform_smul_dirac_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {μ : Measure ℝ} {z : ℂ} (hd : Integrable (resolvent (R := ℝ) z) (Measure.dirac (0 : ℝ)))
    (hμ : Integrable (resolvent (R := ℝ) z) μ) :
    resolventTransform (ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal b • μ) z =
      (a : ℂ) * (-z⁻¹) + (b : ℂ) * resolventTransform μ z := by
  rw [resolventTransform_apply, integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
      (hμ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← resolventTransform_apply,
    ← resolventTransform_apply, resolventTransform_dirac, real_smul, real_smul]
  simp [resolvent, Ring.inverse_eq_inv']

/-- Relation between `companionMPStieltjes κ` and the resolvent transform of
`TauCeti.Probability.marchenkoPastur` on `slitRight`: `v_κ(z) = κ * m_κ(z) + (κ - 1) / z`. -/
theorem companionMPStieltjes_eq_mul_marchenkoPastur_add {κ : ℝ} (hκ : 0 < κ)
    {z : ℂ} (hz : z ∈ slitRight) :
    companionMPStieltjes κ z =
      (κ : ℂ) * resolventTransform (TauCeti.Probability.marchenkoPastur ⟨κ, hκ.le⟩) z +
        ((κ : ℂ) - 1) / z := by
  set μc := generalizedCompanionMPMeasure κ (Measure.dirac 1)
  set y : ℝ≥0 := ⟨κ, hκ.le⟩
  set μmp := TauCeti.Probability.marchenkoPastur y
  have hμc_prob : IsProbabilityMeasure μc :=
    (companion_isCompactNonnegProb hκ.le).isProbabilityMeasure
  have hz0 : z ≠ 0 := ne_zero_of_mem_slitRight hz
  have hint_d : Integrable (resolvent (R := ℝ) z) (Measure.dirac (0 : ℝ)) :=
    integrable_resolvent (notMem_image_support_of_subset_Ici
      (isCompactNonnegProbMeasure_dirac le_rfl).support_subset_Ici hz)
  have hint_mp : Integrable (resolvent (R := ℝ) z) μmp :=
    integrable_resolvent (notMem_mp_support y hz)
  have hint_c : Integrable (resolvent (R := ℝ) z) μc :=
    integrable_resolvent (notMem_companion_support hκ.le hz)
  rcases le_or_gt 1 κ with hκ1 | hκ1
  · have hmeas : μmp = ENNReal.ofReal (1 - κ⁻¹) • Measure.dirac 0 + ENNReal.ofReal κ⁻¹ • μc := by
      change TauCeti.Probability.marchenkoPastur ⟨κ, hκ.le⟩ = _
      rw [← generalizedMarchenkoPasturMeasure_dirac_one hκ]
      exact generalizedMarchenkoPasturMeasure_of_one_le hκ1 isCompactNonnegProbMeasure_dirac_one
    have hres := congrArg (fun ν ↦ resolventTransform ν z) hmeas
    rw [resolventTransform_smul_dirac_add_smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hκ1))
      (inv_nonneg.mpr hκ.le) hint_d hint_c] at hres
    rw [companionMPStieltjes_def, hres]; push_cast; field_simp [hκ.ne', hz0]; ring
  · set ν : Measure ℝ := ENNReal.ofReal (1 - κ) • Measure.dirac 0 + ENNReal.ofReal κ • μmp
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hκ1.le) hκ.le]; simp⟩
    have hμc_eq : μc = ν := Measure.ext_of_resolventTransform fun w hw ↦ by
      have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl _ hw
      have hrel := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hκ
        isCompactNonnegProbMeasure_dirac_one hw
      rw [generalizedMarchenkoPasturMeasure_dirac_one hκ] at hrel
      rw [hrel, resolventTransform_smul_dirac_add_smul (sub_nonneg.mpr hκ1.le) hκ.le
        (integrable_resolvent_of_im_ne_zero hw.ne') (integrable_resolvent_of_im_ne_zero hw.ne')]
      push_cast; field_simp [hw0]; ring
    change resolventTransform μc z = _
    rw [hμc_eq, resolventTransform_smul_dirac_add_smul (sub_nonneg.mpr hκ1.le) hκ.le
      hint_d hint_mp]
    push_cast; field_simp [hz0]; ring

/-- **Holomorphy on `slitRight`**: for `0 < κ`, `companionMPStieltjes κ` is holomorphic on
`ℂ \ ℝ_{≥ 0}`. -/
theorem differentiableOn_companionMPStieltjes {κ : ℝ} (hκ : 0 < κ) :
    DifferentiableOn ℂ (companionMPStieltjes κ) slitRight := by
  have := (companion_isCompactNonnegProb hκ.le).isProbabilityMeasure
  exact (MeasureTheory.analyticOn_resolventTransform
    (μ := generalizedCompanionMPMeasure κ (Measure.dirac 1))).differentiableOn.mono
    fun _ hz ↦ notMem_companion_support hκ.le hz

/-- **Conjugation symmetry**: `companionMPStieltjes κ (conj z) = conj (companionMPStieltjes κ z)`
for all `κ : ℝ` and `z : ℂ`. -/
theorem companionMPStieltjes_conj (κ : ℝ) (z : ℂ) :
    companionMPStieltjes κ (starRingEnd ℂ z) = starRingEnd ℂ (companionMPStieltjes κ z) :=
  MeasureTheory.Measure.resolventTransform_conj _ z

/-- **Herglotz upper half-plane sign**: for `0 < κ` and `0 < z.im`,
`0 < (companionMPStieltjes κ z).im`. -/
theorem im_companionMPStieltjes_pos_of_im_pos {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : 0 < z.im) :
    0 < (companionMPStieltjes κ z).im := by
  have := (companion_isCompactNonnegProb hκ.le).isProbabilityMeasure
  exact MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz

/-- **Herglotz lower half-plane sign**: for `0 < κ` and `z.im < 0`,
`(companionMPStieltjes κ z).im < 0`. -/
theorem im_companionMPStieltjes_neg_of_im_neg {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z.im < 0) :
    (companionMPStieltjes κ z).im < 0 := by
  have him :=
    im_companionMPStieltjes_pos_of_im_pos hκ (by simpa using hz : 0 < (starRingEnd ℂ z).im)
  rw [companionMPStieltjes_conj] at him; simpa using him

/-- **Combined Herglotz sign condition**: for `0 < κ` and `z.im ≠ 0`,
`0 < (companionMPStieltjes κ z).im * z.im`. -/
theorem im_companionMPStieltjes_mul_im_pos {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z.im ≠ 0) :
    0 < (companionMPStieltjes κ z).im * z.im :=
  (lt_or_gt_of_ne hz).elim
    (fun h ↦ mul_pos_of_neg_of_neg (im_companionMPStieltjes_neg_of_im_neg hκ h) h)
    (fun h ↦ mul_pos (im_companionMPStieltjes_pos_of_im_pos hκ h) h)

/-- **Positivity on the negative real axis**: for `0 < κ` and `x < 0`,
`0 < companionMPStieltjesReal κ x`. -/
theorem companionMPStieltjesReal_pos {κ x : ℝ} (hκ : 0 < κ) (hx : x < 0) :
    0 < companionMPStieltjesReal κ x := by
  set μc := generalizedCompanionMPMeasure κ (Measure.dirac 1)
  have hμc := companion_isCompactNonnegProb hκ.le
  have := hμc.isProbabilityMeasure
  have hint : Integrable (resolvent (R := ℝ) (x : ℂ)) μc :=
    integrable_resolvent (notMem_companion_support hκ.le (ofReal_mem_slitRight_of_neg hx))
  have hre : companionMPStieltjesReal κ x = ∫ t : ℝ, (t - x)⁻¹ ∂μc := by
    rw [companionMPStieltjesReal_def, companionMPStieltjes_def, resolventTransform_apply]
    refine (Complex.reCLM.integral_comp_comm hint).symm.trans
      (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp [resolvent, Ring.inverse_eq_inv', ← Complex.ofReal_sub, ← Complex.ofReal_inv]
  rw [hre]
  have hint_real : Integrable (fun t : ℝ ↦ (t - x)⁻¹) μc :=
    hμc.integrable_of_continuousOn (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      fun t ht h0 ↦ by linarith [ht.1])
  have hlb : (upperSupportEdge μc - x)⁻¹ ≤ ∫ t : ℝ, (t - x)⁻¹ ∂μc := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const _) hint_real <|
      hμc.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        inv_anti₀ (by linarith [ht.1]) (by linarith [ht.2])
  exact lt_of_lt_of_le (inv_pos.mpr (by linarith [hμc.upperSupportEdge_nonneg])) hlb

/-- For `0 < κ` and `x < 0`, `0 < companionMPStieltjesReal κ x + 1`. -/
theorem companionMPStieltjesReal_add_one_pos {κ x : ℝ} (hκ : 0 < κ) (hx : x < 0) :
    0 < companionMPStieltjesReal κ x + 1 := by
  linarith [companionMPStieltjesReal_pos hκ hx]

/-- **Self-consistent quadratic equation** on all of `slitRight`: for `0 < κ` and `z ∈ slitRight`,
`z * v(z)^2 + (1 - κ + z) * v(z) + 1 = 0`. -/
theorem companionMPStieltjes_quad_eq {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ slitRight) :
    z * (companionMPStieltjes κ z) ^ 2 +
      (1 - (κ : ℂ) + z) * companionMPStieltjes κ z + 1 = 0 := by
  set y : ℝ≥0 := ⟨κ, hκ.le⟩
  set mMP := resolventTransform (TauCeti.Probability.marchenkoPastur y) z
  have hz0 : z ≠ 0 := ne_zero_of_mem_slitRight hz
  have hq : (κ : ℂ) * z * (mMP * mMP) + (z + (κ : ℂ) - 1) * mMP + 1 = 0 :=
    TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
      (by simpa using notMem_mp_support y hz)
  have hzv : z * companionMPStieltjes κ z = (κ : ℂ) * z * mMP + (κ : ℂ) - 1 := by
    rw [companionMPStieltjes_eq_mul_marchenkoPastur_add hκ hz]; field_simp [hz0]; ring
  have hfac : z * (z * (companionMPStieltjes κ z) ^ 2 +
      (1 - (κ : ℂ) + z) * companionMPStieltjes κ z + 1) = 0 := by
    calc z * (z * (companionMPStieltjes κ z) ^ 2 +
            (1 - (κ : ℂ) + z) * companionMPStieltjes κ z + 1)
        = (z * companionMPStieltjes κ z) ^ 2 +
            (1 - (κ : ℂ) + z) * (z * companionMPStieltjes κ z) + z := by ring
      _ = ((κ : ℂ) * z * mMP + (κ : ℂ) - 1) ^ 2 +
            (1 - (κ : ℂ) + z) * ((κ : ℂ) * z * mMP + (κ : ℂ) - 1) + z := by rw [hzv]
      _ = (κ : ℂ) * z * ((κ : ℂ) * z * (mMP * mMP) + (z + (κ : ℂ) - 1) * mMP + 1) := by ring
      _ = 0 := by rw [hq, mul_zero]
  exact (mul_eq_zero.mp hfac).resolve_left hz0

/-- For `0 < κ` and `z ∈ slitRight`, `1 + companionMPStieltjes κ z ≠ 0`. -/
theorem one_add_companionMPStieltjes_ne_zero {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ slitRight) :
    1 + companionMPStieltjes κ z ≠ 0 := fun h0 ↦ by
  have hv : companionMPStieltjes κ z = -1 := by linear_combination h0
  have hq := companionMPStieltjes_quad_eq hκ hz; rw [hv] at hq
  exact hκ.ne' (Complex.ofReal_eq_zero.mp (by linear_combination hq : (κ : ℂ) = 0))

/-- For `0 < κ` and `z ∈ slitRight`, `z * (1 + companionMPStieltjes κ z) ≠ 0`. -/
theorem mul_one_add_companionMPStieltjes_ne_zero {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hz : z ∈ slitRight) : z * (1 + companionMPStieltjes κ z) ≠ 0 :=
  mul_ne_zero (ne_zero_of_mem_slitRight hz) (one_add_companionMPStieltjes_ne_zero hκ hz)

/-- For `0 < κ` and `z ∈ slitRight`, `-z * companionMPStieltjes κ z - z ≠ 0`. -/
theorem neg_mul_companionMPStieltjes_sub_ne_zero {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hz : z ∈ slitRight) : -z * companionMPStieltjes κ z - z ≠ 0 := by
  simpa only [show -(z * (1 + companionMPStieltjes κ z)) =
    -z * companionMPStieltjes κ z - z by ring] using
    neg_ne_zero.mpr (mul_one_add_companionMPStieltjes_ne_zero hκ hz)

/-- **Fixed-point form** of the companion Stieltjes equation on `slitRight`:
`companionMPStieltjes κ z = -(z - κ / (1 + companionMPStieltjes κ z))⁻¹`. -/
theorem companionMPStieltjes_eq_neg_inv {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ slitRight) :
    companionMPStieltjes κ z = -(z - (κ : ℂ) / (1 + companionMPStieltjes κ z))⁻¹ := by
  have h1v := one_add_companionMPStieltjes_ne_zero hκ hz
  have hmul : companionMPStieltjes κ z * (z - (κ : ℂ) / (1 + companionMPStieltjes κ z)) = -1 := by
    field_simp [h1v]; linear_combination companionMPStieltjes_quad_eq hκ hz
  have hden : z - (κ : ℂ) / (1 + companionMPStieltjes κ z) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul; exact zero_ne_one (by linear_combination -hmul)
  apply mul_right_cancel₀ hden; rw [hmul, neg_mul, inv_mul_cancel₀ hden]

/-- **Real radical closed form** on `(-∞, 0)`: for `0 < κ` and `x < 0`,
`companionMPStieltjesReal κ x = (-(1 - κ + x) - √((1 - κ + x)^2 - 4 x)) / (2 x)`. -/
theorem companionMPStieltjesReal_eq {κ x : ℝ} (hκ : 0 < κ) (hx : x < 0) :
    companionMPStieltjesReal κ x =
      (-(1 - κ + x) - Real.sqrt ((1 - κ + x) ^ 2 - 4 * x)) / (2 * x) := by
  have hqC := companionMPStieltjes_quad_eq hκ (ofReal_mem_slitRight_of_neg hx)
  rw [companionMPStieltjes_ofReal] at hqC
  have hq : x * (companionMPStieltjesReal κ x) ^ 2 +
      (1 - κ + x) * companionMPStieltjesReal κ x + 1 = 0 := by
    simpa [sq] using congrArg Complex.re hqC
  set v := companionMPStieltjesReal κ x; set b := 1 - κ + x; set Δ := b ^ 2 - 4 * x
  have hΔ : 0 < Δ := by dsimp only [Δ]; nlinarith [sq_nonneg b]
  have hsq : (2 * x * v + b) ^ 2 = (Real.sqrt Δ) ^ 2 := by
    rw [Real.sq_sqrt hΔ.le]; dsimp only [Δ]; linear_combination 4 * x * hq
  have hsqrt_gt : |b| < Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by dsimp only [Δ]; linarith)
  have hneg_branch : 2 * x * v + b = -Real.sqrt Δ :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun hpos ↦ by
      linarith [(le_abs_self b).trans_lt hsqrt_gt,
        mul_neg_of_neg_of_pos (by linarith : 2 * x < 0) (companionMPStieltjesReal_pos hκ hx)]
  rw [eq_div_iff (by linarith : 2 * x ≠ 0)]; linarith

end CompanionStieltjesAlgebra

section CompanionStieltjesDerivatives

/-- **Complex integral derivative** of `companionMPStieltjes κ` on `slitRight`. -/
theorem hasDerivAt_companionMPStieltjes {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ slitRight) :
    HasDerivAt (companionMPStieltjes κ)
      (∫ t : ℝ, ((t : ℂ) - z)⁻¹ ^ 2 ∂(generalizedCompanionMPMeasure κ (Measure.dirac 1))) z := by
  have := (companion_isCompactNonnegProb hκ.le).isProbabilityMeasure
  refine (MeasureTheory.hasDerivAt_resolventTransform
    (μ := generalizedCompanionMPMeasure κ (Measure.dirac 1)) z
    (notMem_companion_support hκ.le hz)).congr_deriv (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  simp [resolvent, Ring.inverse_eq_inv']

/-- Explicit integral formula for `deriv (companionMPStieltjes κ) z` on `slitRight`. -/
theorem deriv_companionMPStieltjes_eq_integral {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ slitRight) :
    deriv (companionMPStieltjes κ) z =
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ^ 2 ∂(generalizedCompanionMPMeasure κ (Measure.dirac 1)) :=
  (hasDerivAt_companionMPStieltjes hκ hz).deriv

/-- Nonvanishing of the quadratic derivative denominator `2 z v(z) + 1 - κ + z` on `slitRight`. -/
theorem two_mul_mul_companionMPStieltjes_add_ne_zero {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hz : z ∈ slitRight) :
    2 * z * companionMPStieltjes κ z + 1 - (κ : ℂ) + z ≠ 0 := fun h0 ↦ by
  have hdisc0 : (1 - (κ : ℂ) + z) ^ 2 - 4 * z = 0 := by
    have hsq : (2 * z * companionMPStieltjes κ z + 1 - (κ : ℂ) + z) ^ 2 =
        (1 - (κ : ℂ) + z) ^ 2 - 4 * z := by
      linear_combination 4 * z * companionMPStieltjes_quad_eq hκ hz
    rw [h0, zero_pow two_ne_zero] at hsq; exact hsq.symm
  have hsq_sqrt : ((Real.sqrt κ : ℂ) ^ 2) = (κ : ℂ) := by exact_mod_cast Real.sq_sqrt hκ.le
  have hfac : (z - (((1 - Real.sqrt κ) ^ 2 : ℝ) : ℂ)) *
      (z - (((1 + Real.sqrt κ) ^ 2 : ℝ) : ℂ)) = 0 := by
    calc (z - (((1 - Real.sqrt κ) ^ 2 : ℝ) : ℂ)) * (z - (((1 + Real.sqrt κ) ^ 2 : ℝ) : ℂ))
        = z ^ 2 - 2 * (1 + (Real.sqrt κ : ℂ) ^ 2) * z + (1 - (Real.sqrt κ : ℂ) ^ 2) ^ 2 := by
          push_cast; ring
      _ = (1 - (κ : ℂ) + z) ^ 2 - 4 * z := by rw [hsq_sqrt]; ring
      _ = 0 := hdisc0
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1, mem_slitRight_iff] at hz
    exact hz ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, Complex.ofReal_im _⟩
  · rw [sub_eq_zero.mp h2, mem_slitRight_iff] at hz
    exact hz ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, Complex.ofReal_im _⟩

/-- **Algebraic complex derivative identity** on `slitRight`:
`deriv (companionMPStieltjes κ) z = -(v(z)^2 + v(z)) / (2 z v(z) + 1 - κ + z)`. -/
theorem deriv_companionMPStieltjes_eq_div {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : z ∈ slitRight) :
    deriv (companionMPStieltjes κ) z =
      -((companionMPStieltjes κ z) ^ 2 + companionMPStieltjes κ z) /
        (2 * z * companionMPStieltjes κ z + 1 - (κ : ℂ) + z) := by
  have hd0 := hasDerivAt_companionMPStieltjes hκ hz
  have hd : HasDerivAt (companionMPStieltjes κ) (deriv (companionMPStieltjes κ) z) z :=
    hd0.deriv ▸ hd0
  let F : ℂ → ℂ := fun w ↦ w * (companionMPStieltjes κ w) ^ 2 +
    (1 - (κ : ℂ) + w) * companionMPStieltjes κ w + 1
  have hF_deriv : HasDerivAt F
      ((2 * z * companionMPStieltjes κ z + 1 - (κ : ℂ) + z) * deriv (companionMPStieltjes κ) z +
        ((companionMPStieltjes κ z) ^ 2 + companionMPStieltjes κ z)) z :=
    ((((hasDerivAt_id z).mul (hd.pow 2)).add
      (((hasDerivAt_const z (1 - (κ : ℂ))).add (hasDerivAt_id z)).mul hd)).add_const
        (1 : ℂ)).congr_deriv (by simp; ring)
  have h0 := hF_deriv.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_slitRight.mem_nhds hz) fun _ hw ↦
      companionMPStieltjes_quad_eq hκ hw))
  rw [eq_div_iff (two_mul_mul_companionMPStieltjes_add_ne_zero hκ hz)]
  linear_combination h0

/-- **Real derivative closed form** on `(-∞, 0)`: for `0 < κ` and `x < 0`,
`HasDerivAt (companionMPStieltjesReal κ) ... x`. -/
theorem hasDerivAt_companionMPStieltjesReal {κ x : ℝ} (hκ : 0 < κ) (hx : x < 0) :
    HasDerivAt (companionMPStieltjesReal κ)
      ((1 / 2) * (-(x - κ - 1) / (x * Real.sqrt ((1 - κ + x) ^ 2 - 4 * x)) +
        (1 - κ + Real.sqrt ((1 - κ + x) ^ 2 - 4 * x)) / x ^ 2)) x := by
  let g : ℝ → ℝ := fun y ↦ (-(1 - κ + y) - Real.sqrt ((1 - κ + y) ^ 2 - 4 * y)) / (2 * y)
  have heq : companionMPStieltjesReal κ =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds (mem_Iio.mpr hx)) fun _ hy ↦
      companionMPStieltjesReal_eq hκ hy
  have hΔ : 0 < (1 - κ + x) ^ 2 - 4 * x := by nlinarith [sq_nonneg (1 - κ + x)]
  have hD : HasDerivAt (fun y : ℝ ↦ (1 - κ + y) ^ 2 - 4 * y) (2 * (x - κ - 1)) x :=
    ((((hasDerivAt_const x (1 - κ)).add (hasDerivAt_id x)).pow 2).sub
      ((hasDerivAt_id x).const_mul 4)).congr_deriv (by simp; ring)
  have hlin : HasDerivAt (fun y : ℝ ↦ -(1 - κ + y)) (-1) x :=
    (((hasDerivAt_const x (1 - κ)).add (hasDerivAt_id x)).neg).congr_deriv (by simp)
  have hden : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  refine (((hlin.sub (hD.sqrt hΔ.ne')).div hden
    (by linarith : 2 * x ≠ 0)).congr_of_eventuallyEq heq).congr_deriv ?_
  set s := Real.sqrt ((1 - κ + x) ^ 2 - 4 * x)
  have hsne : s ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  change ((-1 - 2 * (x - κ - 1) / (2 * s)) * (2 * x) -
      (-(1 - κ + x) - s) * 2) / (2 * x) ^ 2 =
    1 / 2 * (-(x - κ - 1) / (x * s) + (1 - κ + s) / x ^ 2)
  field_simp [hx.ne, hsne]; ring

/-- **Strict positivity of the real derivative** on `(-∞, 0)`: for `0 < κ` and `x < 0`,
`0 < deriv (companionMPStieltjesReal κ) x`. -/
theorem deriv_companionMPStieltjesReal_pos {κ x : ℝ} (hκ : 0 < κ) (hx : x < 0) :
    0 < deriv (companionMPStieltjesReal κ) x := by
  set μc := generalizedCompanionMPMeasure κ (Measure.dirac 1)
  have hμc := companion_isCompactNonnegProb hκ.le; have := hμc.isProbabilityMeasure
  have hdR : HasDerivAt (companionMPStieltjesReal κ)
      (∫ t : ℝ, ((t : ℂ) - (x : ℂ))⁻¹ ^ 2 ∂μc).re x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (by
      simpa using (hasDerivAt_companionMPStieltjes hκ
        (ofReal_mem_slitRight_of_neg hx)).comp_ofReal)).congr_deriv rfl
  rw [hdR.deriv]
  have hintC : Integrable (fun t : ℝ ↦ ((t : ℂ) - (x : ℂ))⁻¹ ^ 2) μc :=
    hμc.integrable_of_continuousOn <|
      (ContinuousOn.inv₀ (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
        fun t ht h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only [Pi.sub_apply, sub_re, ofReal_re, zero_re] at hre; linarith [ht.1]).pow 2
  have hswap : (∫ t : ℝ, ((t : ℂ) - (x : ℂ))⁻¹ ^ 2 ∂μc).re = ∫ t : ℝ, (t - x)⁻¹ ^ 2 ∂μc :=
    (Complex.reCLM.integral_comp_comm hintC).symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ by
      simp [← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_pow]))
  rw [hswap]
  have hintR : Integrable (fun t : ℝ ↦ (t - x)⁻¹ ^ 2) μc :=
    hμc.integrable_of_continuousOn <| (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      fun t ht h0 ↦ by dsimp only [Pi.sub_apply, id_eq] at h0; linarith [ht.1]).pow 2
  have hlb : (upperSupportEdge μc - x)⁻¹ ^ 2 ≤ ∫ t : ℝ, (t - x)⁻¹ ^ 2 ∂μc := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const _) hintR <|
      hμc.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hμc.upperSupportEdge_nonneg]))
          (inv_anti₀ (by linarith [ht.1]) (by linarith [ht.2])) 2
  exact lt_of_lt_of_le (pow_pos (inv_pos.mpr (by linarith [hμc.upperSupportEdge_nonneg])) 2) hlb

/-- For `0 < κ` and `x < 0`,
`0 < deriv (companionMPStieltjesReal κ) x / (companionMPStieltjesReal κ x + 1) ^ 2`. -/
theorem deriv_companionMPStieltjesReal_div_sq_pos {κ x : ℝ} (hκ : 0 < κ) (hx : x < 0) :
    0 < deriv (companionMPStieltjesReal κ) x / (companionMPStieltjesReal κ x + 1) ^ 2 :=
  div_pos (deriv_companionMPStieltjesReal_pos hκ hx)
    (sq_pos_of_pos (companionMPStieltjesReal_add_one_pos hκ hx))

/-- Derivative of `w ↦ (-w * companionMPStieltjes κ w - w)⁻¹` on `slitRight`. -/
theorem hasDerivAt_inv_neg_mul_companionMPStieltjes_sub {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hz : z ∈ slitRight) :
    HasDerivAt (fun w ↦ (-w * companionMPStieltjes κ w - w)⁻¹)
      ((companionMPStieltjes κ z + z * deriv (companionMPStieltjes κ) z + 1) /
        (-z * companionMPStieltjes κ z - z) ^ 2) z := by
  have hd0 := hasDerivAt_companionMPStieltjes hκ hz
  have hd : HasDerivAt (companionMPStieltjes κ) (deriv (companionMPStieltjes κ) z) z :=
    hd0.deriv ▸ hd0
  have hden : HasDerivAt (fun w ↦ -w * companionMPStieltjes κ w - w)
      (-(companionMPStieltjes κ z + z * deriv (companionMPStieltjes κ) z + 1)) z :=
    (((hasDerivAt_id z).neg.mul hd).sub (hasDerivAt_id z)).congr_deriv (by
      simp only [Pi.neg_apply, id_eq]; ring)
  exact (hden.inv (neg_mul_companionMPStieltjes_sub_ne_zero hκ hz)).congr_deriv (by ring)

end CompanionStieltjesDerivatives

section CompanionStieltjesContinuity

/-- Joint continuity of `companionMPStieltjesReal` on `(0, ∞) × (-∞, 0)`. -/
theorem continuousOn_companionMPStieltjesReal :
    ContinuousOn (fun p : ℝ × ℝ ↦ companionMPStieltjesReal p.1 p.2) (Ioi 0 ×ˢ Iio 0) :=
  ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
      (-(1 - p.1 + p.2) - Real.sqrt ((1 - p.1 + p.2) ^ 2 - 4 * p.2)) / (2 * p.2))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by have : p.2 < 0 := hp.2; linarith)
    fun _ hp ↦ companionMPStieltjesReal_eq hp.1 hp.2

/-- Joint sequential convergence of `companionMPStieltjesReal`: if `κ_n → κ > 0` and `z_n → z < 0`,
then `companionMPStieltjesReal (κ_n) (z_n) → companionMPStieltjesReal κ z`. -/
theorem tendsto_companionMPStieltjesReal_of_tendsto {ι : Type*} {l : Filter ι}
    {κs zs : ι → ℝ} {κ z : ℝ} (hκ : 0 < κ) (hz : z < 0)
    (hκ_lim : Tendsto κs l (𝓝 κ)) (hz_lim : Tendsto zs l (𝓝 z)) :
    Tendsto (fun n ↦ companionMPStieltjesReal (κs n) (zs n)) l
      (𝓝 (companionMPStieltjesReal κ z)) :=
  (continuousOn_companionMPStieltjesReal.continuousAt
    ((isOpen_Ioi.prod isOpen_Iio).mem_nhds (⟨hκ, hz⟩ : (κ, z) ∈ Ioi 0 ×ˢ Iio 0))).tendsto.comp
    (hκ_lim.prodMk_nhds hz_lim)

private theorem tendsto_resolventTransform_marchenkoPastur_fixed_z {z₀ : ℂ} (hz₀ : z₀ ∈ slitRight)
    (y₀ : ℝ≥0) :
    Tendsto (fun y : ℝ≥0 ↦ resolventTransform (TauCeti.Probability.marchenkoPastur y) z₀)
      (𝓝 y₀) (𝓝 (resolventTransform (TauCeti.Probability.marchenkoPastur y₀) z₀)) := by
  set d := max (-z₀.re) |z₀.im|; have hd : 0 < d := slitDist_pos hz₀
  have hne : ∀ t : ℝ, ((max t 0 : ℝ) : ℂ) - z₀ ≠ 0 := fun t h0 ↦ by
    have := slitDist_le_norm_sub (le_max_right t 0) z₀; rw [h0, norm_zero] at this; linarith
  have hcont : Continuous (fun t : ℝ ↦ (((max t 0 : ℝ) : ℂ) - z₀)⁻¹) :=
    Continuous.inv₀ ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).sub
      continuous_const) hne
  have hbd : ∀ t : ℝ, ‖(((max t 0 : ℝ) : ℂ) - z₀)⁻¹‖ ≤ d⁻¹ := fun t ↦ by
    rw [norm_inv]; exact inv_anti₀ hd (slitDist_le_norm_sub (le_max_right t 0) z₀)
  let mkBCF (g : ℂ → ℝ) (hg : Continuous g) (hle : ∀ w, |g w| ≤ ‖w‖) :
      BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun t ↦ g ((((max t 0 : ℝ) : ℂ) - z₀)⁻¹), hg.comp hcont⟩
      (2 * d⁻¹) fun t s ↦ by
        rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
        exact (abs_sub _ _).trans (by linarith [(hle _).trans (hbd t), (hle _).trans (hbd s)])
  let φRe := mkBCF Complex.re Complex.continuous_re Complex.abs_re_le_norm
  let φIm := mkBCF Complex.im Complex.continuous_im Complex.abs_im_le_norm
  have hweak := TauCeti.Probability.continuous_marchenkoPastur.continuousAt (x := y₀)
  have hRe := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φRe
  have hIm := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φIm
  have heq : ∀ y : ℝ≥0, resolventTransform (TauCeti.Probability.marchenkoPastur y) z₀ =
      ((∫ t, φRe t ∂(TauCeti.Probability.marchenkoPastur y).toProbabilityMeasure : ℝ) : ℂ) +
      ((∫ t, φIm t ∂(TauCeti.Probability.marchenkoPastur y).toProbabilityMeasure : ℝ) : ℂ) * I := by
    intro y
    have hint := integrable_resolvent (μ := TauCeti.Probability.marchenkoPastur y)
      (notMem_mp_support y hz₀)
    have hae := TauCeti.Probability.ae_mem_Icc_zero_marchenkoPastur y
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
        add_zero, Measure.coe_toProbabilityMeasure, resolventTransform_apply]
      exact (Complex.reCLM.integral_comp_comm hint).symm.trans (integral_congr_ae (hae.mono
        fun t ht ↦ by simp [φRe, mkBCF, max_eq_left ht.1, resolvent, Ring.inverse_eq_inv']))
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, Measure.coe_toProbabilityMeasure, resolventTransform_apply]
      exact (Complex.imCLM.integral_comp_comm hint).symm.trans (integral_congr_ae (hae.mono
        fun t ht ↦ by simp [φIm, mkBCF, max_eq_left ht.1, resolvent, Ring.inverse_eq_inv']))
  simp_rw [heq]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hRe).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hIm).mul tendsto_const_nhds)

/-- **Joint continuity** of `companionMPStieltjes` on `(0, ∞) × slitRight`. -/
theorem continuousOn_companionMPStieltjes_joint :
    ContinuousOn (fun p : ℝ × ℂ ↦ companionMPStieltjes p.1 p.2) (Ioi 0 ×ˢ slitRight) := by
  rintro ⟨κ₀, z₀⟩ ⟨hκ₀, hz₀⟩
  set d := max (-z₀.re) |z₀.im|; have hd : 0 < d := slitDist_pos hz₀
  have hmp_contAt : ContinuousAt
      (fun p : ℝ × ℂ ↦ resolventTransform (TauCeti.Probability.marchenkoPastur p.1.toNNReal) p.2)
      (κ₀, z₀) := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hκ_close⟩ := Metric.tendsto_nhds_nhds.mp
      ((tendsto_resolventTransform_marchenkoPastur_fixed_z hz₀ κ₀.toNNReal).comp
        continuous_real_toNNReal.continuousAt.tendsto) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (min (d / 2) (ε * d ^ 2 / 4)),
      lt_min hδ₁ (lt_min (half_pos hd) (by positivity)), fun p hp ↦ ?_⟩
    have hdist_κ : dist p.1 κ₀ < δ₁ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
    have hdist_z : dist p.2 z₀ < min (d / 2) (ε * d ^ 2 / 4) :=
      (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
    have hz_d2 : ‖p.2 - z₀‖ < d / 2 := by
      simpa [dist_eq_norm] using hdist_z.trans_le (min_le_left _ _)
    have hz_eps : ‖p.2 - z₀‖ < ε * d ^ 2 / 4 := by
      simpa [dist_eq_norm] using hdist_z.trans_le (min_le_right _ _)
    have hnorm_ge : ∀ t : ℝ, 0 ≤ t → d / 2 ≤ ‖(t : ℂ) - p.2‖ := fun t ht ↦ by
      have htri : ‖(t : ℂ) - z₀‖ ≤ ‖(t : ℂ) - p.2‖ + ‖p.2 - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le ((t : ℂ) - p.2) (p.2 - z₀)
      linarith [slitDist_le_norm_sub ht z₀]
    have hpz_slit : p.2 ∈ slitRight := by
      by_contra hnot; rw [mem_slitRight_iff, not_not] at hnot
      have h0 : ‖(p.2.re : ℂ) - p.2‖ = 0 := by
        rw [show (p.2.re : ℂ) - p.2 = 0 from Complex.ext (by simp) (by simp [hnot.2]), norm_zero]
      linarith [hnorm_ge p.2.re hnot.1]
    set μp := TauCeti.Probability.marchenkoPastur p.1.toNNReal
    have hlip : ‖resolventTransform μp p.2 - resolventTransform μp z₀‖ ≤
        2 * ‖p.2 - z₀‖ / d ^ 2 := by
      rw [resolventTransform_apply, resolventTransform_apply,
        ← integral_sub (integrable_resolvent (notMem_mp_support _ hpz_slit))
          (integrable_resolvent (notMem_mp_support _ hz₀))]
      refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
      filter_upwards [TauCeti.Probability.ae_mem_Icc_zero_marchenkoPastur p.1.toNNReal] with t ht
      have htp_ne : (t : ℂ) - p.2 ≠ 0 := fun h0 ↦ by
        have := hnorm_ge t ht.1; rw [h0, norm_zero] at this; linarith
      have ht0_ne : (t : ℂ) - z₀ ≠ 0 := fun h0 ↦ by
        have := slitDist_le_norm_sub ht.1 z₀; rw [h0, norm_zero] at this; linarith
      rw [show resolvent (R := ℝ) p.2 t - resolvent (R := ℝ) z₀ t =
          (p.2 - z₀) / (((t : ℂ) - p.2) * ((t : ℂ) - z₀)) by
        simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
        field_simp [htp_ne, ht0_ne]; ring, norm_div, norm_mul]
      have hden_le : d ^ 2 / 2 ≤ ‖(t : ℂ) - p.2‖ * ‖(t : ℂ) - z₀‖ := by
        have hmul := mul_le_mul (hnorm_ge t ht.1) (slitDist_le_norm_sub ht.1 z₀)
          hd.le (by positivity)
        nlinarith
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_le).trans_eq (by ring)
    have h1 : dist (resolventTransform μp p.2) (resolventTransform μp z₀) < ε / 2 := by
      rw [dist_eq_norm]; exact hlip.trans_lt ((div_lt_iff₀ (sq_pos_of_pos hd)).mpr (by linarith))
    have h2 : dist (resolventTransform μp z₀)
        (resolventTransform (TauCeti.Probability.marchenkoPastur κ₀.toNNReal) z₀) < ε / 2 :=
      hκ_close hdist_κ
    exact (dist_triangle (resolventTransform μp p.2) (resolventTransform μp z₀) _).trans_lt
      (by linarith)
  have hrhs_contAt : ContinuousAt (fun p : ℝ × ℂ ↦
      (p.1 : ℂ) * resolventTransform (TauCeti.Probability.marchenkoPastur p.1.toNNReal) p.2 +
        ((p.1 : ℂ) - 1) / p.2) (κ₀, z₀) :=
    ((Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul hmp_contAt).add
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).continuousAt.div
        continuous_snd.continuousAt (ne_zero_of_mem_slitRight hz₀))
  refine (hrhs_contAt.congr ?_).continuousWithinAt
  filter_upwards [(isOpen_Ioi.prod isOpen_slitRight).mem_nhds ⟨hκ₀, hz₀⟩] with p hp
  rw [Real.toNNReal_of_nonneg hp.1.le]
  exact (companionMPStieltjes_eq_mul_marchenkoPastur_add hp.1 hp.2).symm

/-- **Joint continuity of the complex derivative** `(κ, z) ↦ deriv (companionMPStieltjes κ) z` on
`(0, ∞) × slitRight`. -/
theorem continuousOn_deriv_companionMPStieltjes_joint :
    ContinuousOn (fun p : ℝ × ℂ ↦ deriv (companionMPStieltjes p.1) p.2) (Ioi 0 ×ˢ slitRight) := by
  have hv := continuousOn_companionMPStieltjes_joint
  refine ContinuousOn.congr
    (f := fun p : ℝ × ℂ ↦ -((companionMPStieltjes p.1 p.2) ^ 2 + companionMPStieltjes p.1 p.2) /
      (2 * p.2 * companionMPStieltjes p.1 p.2 + 1 - (p.1 : ℂ) + p.2)) ?_
    fun _ hp ↦ deriv_companionMPStieltjes_eq_div hp.1 hp.2
  refine (((hv.pow 2).add hv).neg).div ?_ fun _ hp ↦
    two_mul_mul_companionMPStieltjes_add_ne_zero hp.1 hp.2
  exact ((((continuousOn_const.mul continuousOn_snd).mul hv).add continuousOn_const).sub
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn).add continuousOn_snd

private theorem tendsto_uniform_on_compact_of_continuousOn {f : ℝ → ℂ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × ℂ ↦ f p.1 p.2) (Ioi 0 ×ˢ slitRight))
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ slitRight)
    {ι : Type*} {l : Filter ι} {κs : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hκ_lim : Tendsto κs l (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ ζ ∈ K, ‖f (κs n) ζ - f κ ζ‖ < ε := by
  intro ε hε
  set S : Set (ℝ × ℂ) := Icc (κ / 2) (κ + 1) ×ˢ K
  have hS_sub : S ⊆ Ioi 0 ×ˢ slitRight := fun p hp ↦
    ⟨show (0 : ℝ) < p.1 by linarith [hp.1.1], hK_sub hp.2⟩
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hf.mono hS_sub)) ε hε
  have hmem : ∀ᶠ n in l, κs n ∈ Icc (κ / 2) (κ + 1) :=
    (hκ_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
  filter_upwards [hmem, hκ_lim.eventually (Metric.ball_mem_nhds κ hδ)] with n hmn hdn ζ hζ
  have hdp : dist (κs n, ζ) (κ, ζ) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hdn hδ
  simpa [dist_eq_norm] using hclose (κs n, ζ) ⟨hmn, hζ⟩ (κ, ζ) ⟨⟨by linarith, by linarith⟩, hζ⟩ hdp

/-- **Uniform compact convergence of `companionMPStieltjes`**: for any compact `K ⊆ slitRight` and
`κ_n → κ > 0`, `companionMPStieltjes (κ_n) → companionMPStieltjes κ` uniformly on `K`. -/
theorem tendsto_uniform_companionMPStieltjes_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ slitRight) {ι : Type*} {l : Filter ι} {κs : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hκ_lim : Tendsto κs l (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ ζ ∈ K, ‖companionMPStieltjes (κs n) ζ - companionMPStieltjes κ ζ‖ < ε :=
  tendsto_uniform_on_compact_of_continuousOn continuousOn_companionMPStieltjes_joint
    hK hK_sub hκ hκ_lim

/-- **Uniform compact convergence of `deriv (companionMPStieltjes ·)`**: for any compact
`K ⊆ slitRight` and `κ_n → κ > 0`,
`deriv (companionMPStieltjes (κ_n)) → deriv (companionMPStieltjes κ)` uniformly on `K`. -/
theorem tendsto_uniform_deriv_companionMPStieltjes_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ slitRight) {ι : Type*} {l : Filter ι} {κs : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hκ_lim : Tendsto κs l (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ ζ ∈ K,
      ‖deriv (companionMPStieltjes (κs n)) ζ - deriv (companionMPStieltjes κ) ζ‖ < ε :=
  tendsto_uniform_on_compact_of_continuousOn (f := fun a ζ ↦ deriv (companionMPStieltjes a) ζ)
    continuousOn_deriv_companionMPStieltjes_joint hK hK_sub hκ hκ_lim

end CompanionStieltjesContinuity

/-! ### Part 2: High-Moment Anisotropic Sample Covariance Operator-Norm Bound (`O_P(1)`) -/

section HighMomentOpNormBound

private theorem abs_pow_eight_eq (x : ℝ) : |x| ^ 8 = x ^ 8 := by
  have : (|x| ^ 2) ^ 4 = (x ^ 2) ^ 4 := by rw [sq_abs]
  linarith [show |x| ^ 8 = (|x| ^ 2) ^ 4 by ring, show x ^ 8 = (x ^ 2) ^ 4 by ring]

private theorem integrable_pow_le_eight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_aem : AEMeasurable X P)
    (hX8 : Integrable (fun ω ↦ X ω ^ 8) P) (m : ℕ) (hm : m ≤ 8) :
    Integrable (fun ω ↦ X ω ^ m) P := by
  refine (hX8.add (integrable_const (1 : ℝ))).mono' (hX_aem.pow_const m).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]; change |X ω| ^ m ≤ X ω ^ 8 + 1
  rcases le_or_gt |X ω| 1 with h1 | h1
  · linarith [pow_le_one₀ (abs_nonneg (X ω)) h1 (n := m), show (0 : ℝ) ≤ X ω ^ 8 by positivity]
  · have hle := pow_le_pow_right₀ h1.le hm; rw [abs_pow_eight_eq] at hle; linarith

private theorem measure_abs_gt_le_of_pow_eight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX8 : Integrable (fun ω ↦ X ω ^ 8) P)
    {M₈ R : ℝ} (hR : 0 < R) (hM₈ : ∫ ω, X ω ^ 8 ∂P ≤ M₈) :
    P {ω | R < |X ω|} ≤ ENNReal.ofReal (M₈ / R ^ 8) := by
  have hsub : {ω | R < |X ω|} ⊆ {ω | R ^ 8 ≤ X ω ^ 8} := fun ω hω ↦ by
    simpa [abs_pow_eight_eq] using pow_le_pow_left₀ hR.le (le_of_lt hω) 8
  have hreal : P.real {ω | R ^ 8 ≤ X ω ^ 8} ≤ M₈ / R ^ 8 :=
    (le_div_iff₀' (pow_pos hR 8)).mpr <|
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ by positivity) hX8 (R ^ 8)).trans hM₈
  exact ((measure_mono hsub).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _)).symm).trans
    (ENNReal.ofReal_le_ofReal hreal)

private theorem abs_integral_trunc_le_pow_eight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_aem : AEMeasurable X P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hX8 : Integrable (fun ω ↦ X ω ^ 8) P)
    {M₈ R : ℝ} (hR : 0 < R) (hM₈ : ∫ ω, X ω ^ 8 ∂P ≤ M₈) :
    |∫ ω, (if |X ω| ≤ R then X ω else 0) ∂P| ≤ M₈ / R ^ 7 := by
  have hX1 : Integrable X P := by simpa using integrable_pow_le_eight hX_aem hX8 1 (by norm_num)
  have hint_tr : Integrable (fun ω ↦ if |X ω| ≤ R then X ω else 0) P :=
    hX1.norm.mono' ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).comp_aemeasurable hX_aem).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; split_ifs <;> simp)
  have hint_tail : Integrable (fun ω ↦ if |X ω| ≤ R then 0 else X ω) P :=
    (hX1.sub hint_tr).congr (ae_of_all P fun ω ↦ by dsimp only [Pi.sub_apply]; split_ifs <;> ring)
  have hsum : (∫ ω, (if |X ω| ≤ R then X ω else 0) ∂P) +
      (∫ ω, (if |X ω| ≤ R then 0 else X ω) ∂P) = 0 := by
    rw [← integral_add hint_tr hint_tail]
    simpa [show ∀ ω, (if |X ω| ≤ R then X ω else 0) + (if |X ω| ≤ R then 0 else X ω) = X ω from
      fun ω ↦ by split_ifs <;> ring] using hX0
  rw [show ∫ ω, (if |X ω| ≤ R then X ω else 0) ∂P = -(∫ ω, (if |X ω| ≤ R then 0 else X ω) ∂P) by
    linarith, abs_neg]
  have hpw : ∀ ω, |(if |X ω| ≤ R then 0 else X ω)| ≤ X ω ^ 8 / R ^ 7 := fun ω ↦ by
    split_ifs with h
    · rw [abs_zero]; positivity
    · push Not at h; rw [le_div_iff₀ (pow_pos hR 7)]
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h.le 7) (abs_nonneg (X ω))
      rwa [← pow_succ', abs_pow_eight_eq] at h1
  exact (abs_integral_le_integral_abs.trans
    (integral_mono hint_tail.abs (hX8.div_const _) hpw)).trans <| by
      rw [integral_div]; exact div_le_div_of_nonneg_right hM₈ (by positivity)

private theorem one_sub_integral_trunc_sq_le_pow_eight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_aem : AEMeasurable X P)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hX8 : Integrable (fun ω ↦ X ω ^ 8) P)
    {M₈ R : ℝ} (hR : 0 < R) (hM₈ : ∫ ω, X ω ^ 8 ∂P ≤ M₈) :
    0 ≤ 1 - ∫ ω, (if |X ω| ≤ R then X ω else 0) ^ 2 ∂P ∧
      1 - ∫ ω, (if |X ω| ≤ R then X ω else 0) ^ 2 ∂P ≤ M₈ / R ^ 6 := by
  have hX2_int := integrable_pow_le_eight hX_aem hX8 2 (by norm_num)
  have hint_tr_sq : Integrable (fun ω ↦ (if |X ω| ≤ R then X ω else 0) ^ 2) P :=
    hX2_int.mono' (((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).pow_const 2).comp_aemeasurable hX_aem).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; split_ifs <;> simp [sq_nonneg])
  have hdiff : 1 - ∫ ω, (if |X ω| ≤ R then X ω else 0) ^ 2 ∂P =
      ∫ ω, (if |X ω| ≤ R then 0 else X ω ^ 2) ∂P := by
    rw [← hX2, ← integral_sub hX2_int hint_tr_sq]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; split_ifs <;> ring)
  rw [hdiff]
  refine ⟨integral_nonneg fun ω ↦ by split_ifs <;> positivity, ?_⟩
  have hpw : ∀ ω, (if |X ω| ≤ R then (0 : ℝ) else X ω ^ 2) ≤ X ω ^ 8 / R ^ 6 := fun ω ↦ by
    split_ifs with h
    · positivity
    · push Not at h; rw [le_div_iff₀ (pow_pos hR 6), ← sq_abs (X ω)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h.le 6) (sq_nonneg _)).trans_eq
        (by rw [← pow_add, abs_pow_eight_eq])
  exact (integral_mono ((hX2_int.sub hint_tr_sq).congr (ae_of_all P fun ω ↦ by
      dsimp only [Pi.sub_apply]; split_ifs <;> ring)) (hX8.div_const _) hpw).trans <| by
    rw [integral_div]; exact div_le_div_of_nonneg_right hM₈ (by positivity)

private theorem l2_opNorm_sampleCovariance_le_sum_sq {p n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin p) (Fin n) ℝ) :
    ‖Matrix.sampleCovariance M‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin n, (M i j) ^ 2 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Matrix.l2_opNorm_inv_sqrt_smul_sq hn]
  have hnn : 0 ≤ ∑ i : Fin p, ∑ j : Fin n, (((Real.sqrt n : ℝ)⁻¹ • M) i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ‖(Real.sqrt n : ℝ)⁻¹ • M‖ ^ 2
      ≤ (Real.sqrt (∑ i : Fin p, ∑ j : Fin n, (((Real.sqrt n : ℝ)⁻¹ • M) i j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_le_sqrt_sum_sq _) 2
    _ = ∑ i : Fin p, ∑ j : Fin n, (((Real.sqrt n : ℝ)⁻¹ • M) i j) ^ 2 := Real.sq_sqrt hnn
    _ = (n : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin n, (M i j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hnpos.le]

private theorem l2_opNorm_sampleCovariance_sub_le {p n : ℕ} (hn : 0 < n)
    (Z W : Matrix (Fin p) (Fin n) ℝ) :
    ‖Matrix.sampleCovariance Z - Matrix.sampleCovariance W‖ ≤
      ‖(Real.sqrt n : ℝ)⁻¹ • (Z - W)‖ *
        (2 * ‖(Real.sqrt n : ℝ)⁻¹ • W‖ + ‖(Real.sqrt n : ℝ)⁻¹ • (Z - W)‖) := by
  have hle := Matrix.l2_opNorm_anisoSampleCov_sub_le hn
    (Matrix.PosSemidef.one (n := Fin p) (R := ℝ)) Z W
  simp only [Matrix.anisotropicSampleCovariance_def, CFC.sqrt_one, Matrix.one_mul,
    Matrix.mul_one] at hle
  exact hle.trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Matrix.l2_opNorm_one_le (norm_nonneg _)) (by positivity)).trans_eq
    (by ring)

private noncomputable def truncScale (R μ σ x : ℝ) : ℝ := ((if |x| ≤ R then x else 0) - μ) / σ

private theorem measurable_truncScale (R μ σ : ℝ) : Measurable (truncScale R μ σ) :=
  ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const).sub measurable_const).div_const σ

private theorem exists_trunc_bsa_of_eighth_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {M₈ : ℝ} (hn : 2 ≤ n) (hM₈ : 0 ≤ M₈)
    (hdef : M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 ≤ (1 : ℝ) / 4) (hμ1 : M₈ / (n : ℝ) ^ 2 ≤ 1)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hZ_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P)
    (hZ_aem : ∀ i j, AEMeasurable (fun ω ↦ Z ω i j) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0) (hZ_var : ∀ i j, ∫ ω, (Z ω i j) ^ 2 ∂P = 1)
    (hZ_int8 : ∀ i j, Integrable (fun ω ↦ (Z ω i j) ^ 8) P)
    (hZ_m8 : ∀ i j, ∫ ω, (Z ω i j) ^ 8 ∂P ≤ M₈) :
    let R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    ∃ W : Ω → Matrix (Fin p) (Fin n) ℝ,
      IsBoundedStandardizedArray W P (4 * R) ((4 * R) ^ 4) ∧
      ∀ ω, (∀ i j, |Z ω i j| ≤ R) →
        ∀ i j, |Z ω i j - W ω i j| ≤ (4 * M₈ + 2 * M₈ ^ 2) * R / (n : ℝ) ^ 2 := by
  dsimp only; set R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hR1 : 1 ≤ R := Real.one_le_rpow hn1 (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR3 : R ^ 3 = (n : ℝ) := by
    dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have hR6 : R ^ 6 = (n : ℝ) ^ 2 := by calc R ^ 6 = (R ^ 3) ^ 2 := by ring
    _ = (n : ℝ) ^ 2 := by rw [hR3]
  have hR7_ge : (n : ℝ) ^ 2 ≤ R ^ 7 := by
    calc (n : ℝ) ^ 2 = R ^ 6 * 1 := by rw [hR6, mul_one]
      _ ≤ R ^ 6 * R := by gcongr
      _ = R ^ 7 := by ring
  let T (i : Fin p) (j : Fin n) (ω : Ω) : ℝ := if |Z ω i j| ≤ R then Z ω i j else 0
  let μ (i : Fin p) (j : Fin n) : ℝ := ∫ ω, T i j ω ∂P
  let v (i : Fin p) (j : Fin n) : ℝ := ∫ ω, (T i j ω - μ i j) ^ 2 ∂P
  let σ (i : Fin p) (j : Fin n) : ℝ := Real.sqrt (v i j)
  let W (ω : Ω) : Matrix (Fin p) (Fin n) ℝ :=
    Matrix.of fun i j ↦ truncScale R (μ i j) (σ i j) (Z ω i j)
  have hμ_n2 : ∀ i j, |μ i j| ≤ M₈ / (n : ℝ) ^ 2 := fun i j ↦
    (abs_integral_trunc_le_pow_eight (hZ_aem i j) (hZ_mean i j) (hZ_int8 i j) hR_pos
      (hZ_m8 i j)).trans (div_le_div_of_nonneg_left hM₈ (sq_pos_of_pos hnpos) hR7_ge)
  have hT_int : ∀ i j, Integrable (T i j) P := fun i j ↦
    (integrable_const R).mono'
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).comp_aemeasurable (hZ_aem i j)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp only [T]; rw [Real.norm_eq_abs]; split_ifs with h
        · exact h
        · rw [abs_zero]; exact hR_pos.le)
  have hT_sq_int : ∀ i j, Integrable (fun ω ↦ T i j ω ^ 2) P := fun i j ↦
    (integrable_const (R ^ 2)).mono'
      (((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).pow_const 2).comp_aemeasurable
        (hZ_aem i j)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; dsimp only [T]
        split_ifs with h
        · exact pow_le_pow_left₀ (abs_nonneg _) h 2
        · simp [sq_nonneg])
  have hv_def : ∀ i j, 0 ≤ 1 - v i j ∧ 1 - v i j ≤ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 := by
    intro i j
    have hv_eq : v i j = (∫ ω, T i j ω ^ 2 ∂P) - (μ i j) ^ 2 := by
      dsimp only [v]
      rw [show (fun ω ↦ (T i j ω - μ i j) ^ 2) =
          fun ω ↦ (T i j ω ^ 2 - 2 * μ i j * T i j ω) + (μ i j) ^ 2 from funext fun _ ↦ by ring,
        integral_add (f := fun ω ↦ T i j ω ^ 2 - 2 * μ i j * T i j ω)
          ((hT_sq_int i j).sub ((hT_int i j).const_mul _)) (integrable_const _),
        integral_sub (hT_sq_int i j) ((hT_int i j).const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      change (∫ ω, T i j ω ^ 2 ∂P) - 2 * μ i j * μ i j + (μ i j) ^ 2 = _; ring
    have hsq_def := one_sub_integral_trunc_sq_le_pow_eight (hZ_aem i j) (hZ_var i j)
      (hZ_int8 i j) hR_pos (hZ_m8 i j)
    rw [hR6] at hsq_def
    have hμ_sq : (μ i j) ^ 2 ≤ (M₈ / (n : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ_n2 i j) 2
    rw [hv_eq]; exact ⟨by nlinarith [sq_nonneg (μ i j), hsq_def.1], by linarith [hsq_def.2]⟩
  have hv_ge : ∀ i j, (3 : ℝ) / 4 ≤ v i j := fun i j ↦ by linarith [(hv_def i j).2]
  have hσ_ge : ∀ i j, (1 : ℝ) / 2 ≤ σ i j := fun i j ↦
    (show (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num).trans
      (Real.sqrt_le_sqrt (hv_ge i j))
  have hσ_le : ∀ i j, σ i j ≤ 1 := fun i j ↦ Real.sqrt_le_one.mpr (by linarith [(hv_def i j).1])
  have hσ_pos : ∀ i j, 0 < σ i j := fun i j ↦ by linarith [hσ_ge i j]
  have hW_apply : ∀ ω i j, W ω i j = (T i j ω - μ i j) / σ i j := fun _ _ _ ↦ rfl
  have hW_bdd : ∀ ω i j, |W ω i j| ≤ 4 * R := fun ω i j ↦ by
    rw [hW_apply, abs_div, abs_of_pos (hσ_pos i j), div_le_iff₀ (hσ_pos i j)]
    have hT_le : |T i j ω| ≤ R := by
      dsimp only [T]; split_ifs with h
      · exact h
      · rw [abs_zero]; exact hR_pos.le
    have hsub : |T i j ω - μ i j| ≤ 2 * R :=
      (abs_sub (T i j ω) (μ i j)).trans (by linarith [(hμ_n2 i j).trans (hμ1.trans hR1)])
    nlinarith [hσ_ge i j]
  have hW_aem : ∀ i j, AEMeasurable (fun ω ↦ W ω i j) P := fun i j ↦
    (measurable_truncScale _ _ _).comp_aemeasurable (hZ_aem i j)
  have hW_int : ∀ i j, Integrable (fun ω ↦ W ω i j) P := fun i j ↦
    (integrable_const (4 * R)).mono' (hW_aem i j).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω i j)
  have hpow4_abs : ∀ x : ℝ, x ^ 4 = |x| ^ 4 := fun x ↦ by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |x| ^ 4 := by ring
  have hW_int4 : ∀ i j, Integrable (fun ω ↦ (W ω i j) ^ 4) P := fun i j ↦
    (integrable_const ((4 * R) ^ 4)).mono' ((hW_aem i j).pow_const 4).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω i j) 4)
  refine ⟨W, ⟨(isStandardizedFourthMomentMatrix_iff _ _ _).mpr
    ⟨hZ_indep.comp (fun ij ↦ truncScale R (μ ij.1 ij.2) (σ ij.1 ij.2))
        (fun _ ↦ measurable_truncScale _ _ _),
      hW_int, fun i j ↦ ?_, fun i j ↦ ?_, hW_int4, fun i j ↦ ?_⟩, hW_bdd⟩, fun ω hgood i j ↦ ?_⟩
  · simp_rw [hW_apply]
    rw [integral_div, integral_sub (hT_int i j) (integrable_const _), integral_const, probReal_univ,
      one_smul]; change (μ i j - μ i j) / σ i j = 0; simp
  · simp_rw [hW_apply, div_pow]
    rw [integral_div, Real.sq_sqrt (by linarith [hv_ge i j])]
    exact div_self (by linarith [hv_ge i j])
  · simpa [probReal_univ] using integral_mono (hW_int4 i j) (integrable_const ((4 * R) ^ 4))
      fun ω ↦ by rw [hpow4_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω i j) 4
  · have hZ_le := hgood i j
    have hdiff_eq : Z ω i j - W ω i j = ((σ i j - 1) / σ i j) * Z ω i j + μ i j / σ i j := by
      rw [hW_apply]; dsimp only [T]; rw [ite_eq_left hZ_le]; field_simp [(hσ_pos i j).ne']; ring
    have h1σ : 1 - σ i j ≤ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 := by
      have : (σ i j) ^ 2 = v i j := Real.sq_sqrt (by linarith [hv_ge i j])
      nlinarith [hσ_le i j, hσ_pos i j, (hv_def i j).2]
    have hMn_nn : 0 ≤ M₈ / (n : ℝ) ^ 2 := div_nonneg hM₈ (sq_nonneg _)
    have hterm1 : |((σ i j - 1) / σ i j) * Z ω i j| ≤
        2 * (M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) * R := by
      rw [abs_mul, abs_div, abs_of_pos (hσ_pos i j), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hσ_le i j))]
      have hdiv : (1 - σ i j) / σ i j ≤ 2 * (M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) := by
        rw [div_le_iff₀ (hσ_pos i j)]
        have : 0 ≤ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 := by positivity
        nlinarith [hσ_ge i j]
      exact mul_le_mul hdiv hZ_le (abs_nonneg _) (by positivity)
    have hterm2 : |μ i j / σ i j| ≤ 2 * (M₈ / (n : ℝ) ^ 2) := by
      rw [abs_div, abs_of_pos (hσ_pos i j), div_le_iff₀ (hσ_pos i j)]
      nlinarith [hμ_n2 i j, hσ_ge i j]
    have hsq_le : (M₈ / (n : ℝ) ^ 2) ^ 2 ≤ M₈ ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_pow]
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg M₈) (sq_pos_of_pos hnpos) (by nlinarith)
    have hμ_R : 2 * (M₈ / (n : ℝ) ^ 2) ≤ 2 * M₈ * R / (n : ℝ) ^ 2 := by
      rw [show 2 * (M₈ / (n : ℝ) ^ 2) = 2 * M₈ * 1 / (n : ℝ) ^ 2 by ring]; gcongr
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
    have hsum_le : 2 * (M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) * R ≤
        2 * (M₈ / (n : ℝ) ^ 2 + M₈ ^ 2 / (n : ℝ) ^ 2) * R := by gcongr
    linarith [show 2 * (M₈ / (n : ℝ) ^ 2 + M₈ ^ 2 / (n : ℝ) ^ 2) * R + 2 * M₈ * R / (n : ℝ) ^ 2 =
      (4 * M₈ + 2 * M₈ ^ 2) * R / (n : ℝ) ^ 2 by ring]

private theorem measure_l2_opNorm_sampleCovariance_gt_le_of_bsa {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {κ M₄ : ℝ} (hp : 0 < p) (hn : 2 ≤ n)
    (hκ : 0 < κ) (hratio : (p : ℝ) / (n : ℝ) ≤ κ + 1)
    (hr : ((2 * Nat.log 2 (n + 2) + 3 : ℝ) ^ 12 * (4 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) / (n : ℝ) ≤
      (1 : ℝ) / 2)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsBoundedStandardizedArray W P (4 * (n : ℝ) ^ ((1 : ℝ) / 3)) M₄) :
    P {ω | 32 * (2 + κ) < ‖Matrix.sampleCovariance (W ω)‖} ≤ ENNReal.ofReal (2 / (n : ℝ)) := by
  set L := Nat.log 2 (n + 2); set k := 2 * L + 2; set K := 4 * (n : ℝ) ^ ((1 : ℝ) / 3)
  set r := ((k + 1 : ℝ) ^ 12 * K ^ 2) / (n : ℝ)
  have hn_pos : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hK1 : 1 ≤ K := by
    have h1 := Real.one_le_rpow (by exact_mod_cast hn_pos : (1 : ℝ) ≤ n)
      (by positivity : (0 : ℝ) ≤ 1 / 3)
    dsimp only [K]; linarith
  have hr_le : r ≤ 1 / 2 := by
    have hk_eq : (k + 1 : ℝ) = 2 * (L : ℝ) + 3 := by dsimp only [k]; push_cast; ring
    simpa only [r, hk_eq, K, L] using hr
  have hgeom : ∑ m ∈ Finset.range k, r ^ m ≤ 2 := by
    calc ∑ m ∈ Finset.range k, r ^ m
        ≤ ∑ m ∈ Finset.range k, ((1 : ℝ) / 2) ^ m :=
          Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by dsimp only [r, K]; positivity) hr_le m
      _ = 2 * (1 - ((1 : ℝ) / 2) ^ k) := by rw [geom_sum_eq (by norm_num) k]; ring
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k by positivity]
  have hmom2 : ∫ ω, ((Matrix.sampleCovariance (W ω)) ^ k).trace ∂P ≤
      2 * (n : ℝ) * (16 * (2 + κ)) ^ k := by
    have hbase : 16 * (1 + (p : ℝ) / (n : ℝ)) ≤ 16 * (2 + κ) := by linarith
    calc ∫ ω, ((Matrix.sampleCovariance (W ω)) ^ k).trace ∂P
        ≤ (n : ℝ) * (16 * (1 + (p : ℝ) / (n : ℝ))) ^ k * ∑ m ∈ Finset.range k, r ^ m :=
          integral_trace_pow_sampleCovariance_le hn_pos (by dsimp only [k]; omega) hK1 hW
      _ ≤ (n : ℝ) * (16 * (2 + κ)) ^ k * 2 := by gcongr
      _ = 2 * (n : ℝ) * (16 * (2 + κ)) ^ k := by ring
  have htr_nn : ∀ ω, 0 ≤ ((Matrix.sampleCovariance (W ω)) ^ k).trace := fun ω ↦
    (pow_nonneg (norm_nonneg _) _).trans
      (((Matrix.posSemidef_sampleCovariance (W ω)).l2_opNorm_pow_le_re_trace_pow k
        fun _ ↦ ⟨⟨0, hp⟩⟩).trans_eq RCLike.re_to_real)
  have htr_int : Integrable (fun ω ↦ ((Matrix.sampleCovariance (W ω)) ^ k).trace) P := by
    have hcont : Continuous (fun M : Matrix (Fin p) (Fin n) ℝ ↦
        ((Matrix.sampleCovariance M) ^ k).trace) := by
      have hsc : Continuous (fun M : Matrix (Fin p) (Fin n) ℝ ↦ Matrix.sampleCovariance M) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by
          simp only [Matrix.sampleCovariance_apply, star_trivial]
          exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
            Continuous.mul (f := fun M : Matrix (Fin p) (Fin n) ℝ ↦ M i l)
              (g := fun M ↦ M j l)
              ((continuous_apply l).comp (continuous_apply i))
              ((continuous_apply l).comp (continuous_apply j)))
      exact (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)).comp
        (hsc.pow k)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Matrix (Fin p) (Fin n) ℝ)
      (Real.sqrt ((p : ℝ) * (n : ℝ) * K ^ 2))).exists_bound_of_continuousOn hcont.continuousOn
    refine (integrable_const C).mono' (hcont.measurable.comp_aemeasurable
      hW.1.aemeasurable).aestronglyMeasurable (ae_of_all P fun ω ↦ hC (W ω) ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Matrix.l2_opNorm_le_sqrt_sum_sq (W ω)).trans (Real.sqrt_le_sqrt ?_)
    calc ∑ i : Fin p, ∑ j : Fin n, (W ω i j) ^ 2
        ≤ ∑ _i : Fin p, ∑ _j : Fin n, K ^ 2 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW.2 ω i j) 2
      _ = (p : ℝ) * (n : ℝ) * K ^ 2 := by simp [Finset.sum_const, Fintype.card_fin, mul_assoc]
  have hthr_pos : 0 < 32 * (2 + κ) := by positivity
  have hsubW : {ω | 32 * (2 + κ) < ‖Matrix.sampleCovariance (W ω)‖} ⊆
      {ω | (32 * (2 + κ)) ^ k ≤ ((Matrix.sampleCovariance (W ω)) ^ k).trace} :=
    fun ω hω ↦ (pow_le_pow_left₀ hthr_pos.le (le_of_lt hω) k).trans
      (((Matrix.posSemidef_sampleCovariance (W ω)).l2_opNorm_pow_le_re_trace_pow k
        fun _ ↦ ⟨⟨0, hp⟩⟩).trans_eq RCLike.re_to_real)
  have h2pow : ((n : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ k := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
    have hsq : (n + 2) ^ 2 ≤ 2 ^ k := by
      rw [show 2 ^ k = (2 ^ (L + 1)) ^ 2 by rw [← pow_mul]; dsimp only [k]; ring_nf]
      exact Nat.pow_le_pow_left hlt.le 2
    exact_mod_cast hsq
  have hreal : P.real {ω | (32 * (2 + κ)) ^ k ≤ ((Matrix.sampleCovariance (W ω)) ^ k).trace} ≤
      2 / (n : ℝ) := by
    have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all P htr_nn) htr_int
      ((32 * (2 + κ)) ^ k)).trans hmom2
    have hdiv : P.real {ω | (32 * (2 + κ)) ^ k ≤ ((Matrix.sampleCovariance (W ω)) ^ k).trace} ≤
        2 * (n : ℝ) / (2 : ℝ) ^ k := by
      refine ((le_div_iff₀' (pow_pos hthr_pos k)).mpr hmk).trans_eq ?_
      rw [show (32 * (2 + κ)) ^ k = (2 : ℝ) ^ k * (16 * (2 + κ)) ^ k by
        rw [← mul_pow]; congr 1; ring]
      field_simp [show (16 * (2 + κ)) ^ k ≠ 0 by positivity]
    exact hdiv.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow).trans
      ((div_le_div_iff₀ (by positivity) hnpos).mpr (by nlinarith)))
  exact ((measure_mono hsubW).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _)).symm).trans
    (ENNReal.ofReal_le_ofReal hreal)

private theorem walk_ratio_eventually_le_half :
    ∀ᶠ n : ℕ in atTop,
      ((2 * Nat.log 2 (n + 2) + 3 : ℝ) ^ 12 * (4 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) / (n : ℝ) ≤
        (1 : ℝ) / 2 := by
  set L : ℕ → ℕ := fun n ↦ Nat.log 2 (n + 2)
  set r : ℕ → ℝ := fun n ↦
    ((2 * L n + 3 : ℝ) ^ 12 * (4 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) / (n : ℝ)
  have hL_atTop : Tendsto L atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨2 ^ b, fun n hn ↦ Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
  have hpow_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 36 / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 36 (by norm_num : (1 : ℝ) < 2)
  have hupper : Tendsto (fun n ↦ (4 * 16 ^ 3 * 5 ^ 36 : ℝ) *
      (((L n + 1 : ℕ) : ℝ) ^ 36 / (2 : ℝ) ^ (L n + 1))) atTop (𝓝 0) := by
    simpa using (hpow_zero.comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (L n)) hL_atTop)).const_mul
      (4 * 16 ^ 3 * 5 ^ 36 : ℝ)
  have hr3_zero : Tendsto (fun n ↦ (r n) ^ 3) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ by dsimp only [r]; positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
    have hr3_eq : (r n) ^ 3 = 16 ^ 3 * (2 * L n + 3 : ℝ) ^ 36 / (n : ℝ) := by
      dsimp only [r]
      have hsq : (4 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 =
          16 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
      have hcube : (((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (n : ℝ) ^ 2 := by
        rw [← pow_mul, mul_comm 2 3, pow_mul, hpow3]
      rw [hsq, div_pow, mul_pow, mul_pow, hcube, ← pow_mul]; field_simp [hnpos.ne']
    have hk_le : (2 * L n + 3 : ℝ) ≤ 5 * ((L n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * L n + 3 ≤ 5 * (L n + 1))
    have h2L : (2 : ℝ) ^ (L n + 1) ≤ 4 * (n : ℝ) := by
      have h1 : 2 ^ L n ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast (by rw [pow_succ]; omega : 2 ^ (L n + 1) ≤ 4 * n)
    rw [hr3_eq]
    calc 16 ^ 3 * (2 * L n + 3 : ℝ) ^ 36 / (n : ℝ)
        ≤ 16 ^ 3 * (5 * ((L n + 1 : ℕ) : ℝ)) ^ 36 / (n : ℝ) := by gcongr
      _ = (16 ^ 3 * 5 ^ 36 : ℝ) * ((L n + 1 : ℕ) : ℝ) ^ 36 / (n : ℝ) := by ring
      _ ≤ (16 ^ 3 * 5 ^ 36 : ℝ) * ((L n + 1 : ℕ) : ℝ) ^ 36 / ((2 : ℝ) ^ (L n + 1) / 4) := by
          gcongr; linarith
      _ = (4 * 16 ^ 3 * 5 ^ 36 : ℝ) *
            (((L n + 1 : ℕ) : ℝ) ^ 36 / (2 : ℝ) ^ (L n + 1)) := by ring
  filter_upwards
    [hr3_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < ((1 : ℝ) / 2) ^ 3))]
    with n hn
  by_contra hgt; push Not at hgt
  linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)]

/-- **Eighth-moment isotropic sample covariance operator-norm bound** on varying probability spaces:
if `p n / n → κ > 0` and each `Z n` has independent mean-zero, unit-variance entries with
uniformly bounded eighth moments `≤ M₈`, then
`P n {ω | 32 * (2 + κ) + 1 < ‖Matrix.sampleCovariance (Z n ω)‖} → 0`. -/
theorem tendsto_prob_l2_opNorm_sampleCovariance_gt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {p : ℕ → ℕ} {κ M₈ : ℝ} (hκ : 0 < κ) (hM₈ : 0 ≤ M₈)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    {Z : ∀ n, Ω n → Matrix (Fin (p n)) (Fin n) ℝ}
    (hZ_indep : ∀ n, iIndepFun (fun ij : Fin (p n) × Fin n ↦ fun ω ↦ Z n ω ij.1 ij.2) (P n))
    (hZ_aem : ∀ n i j, AEMeasurable (fun ω ↦ Z n ω i j) (P n))
    (hZ_mean : ∀ n i j, ∫ ω, Z n ω i j ∂(P n) = 0)
    (hZ_var : ∀ n i j, ∫ ω, (Z n ω i j) ^ 2 ∂(P n) = 1)
    (hZ_int8 : ∀ n i j, Integrable (fun ω ↦ (Z n ω i j) ^ 8) (P n))
    (hZ_m8 : ∀ n i j, ∫ ω, (Z n ω i j) ^ 8 ∂(P n) ≤ M₈) :
    Tendsto (fun n ↦ P n {ω | 32 * (2 + κ) + 1 < ‖Matrix.sampleCovariance (Z n ω)‖})
      atTop (𝓝 0) := by
  have hr_ev := walk_ratio_eventually_le_half
  have hupper_tend : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((p n : ℝ) / (n : ℝ) * M₈ / (n : ℝ) ^ ((2 : ℝ) / 3)) +
      ENNReal.ofReal (2 / (n : ℝ))) atTop (𝓝 0) := by
    have h1 := (hp.mul_const M₈).div_atTop
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (ENNReal.tendsto_ofReal h1).add (ENNReal.tendsto_ofReal h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  set C₀ : ℝ := 4 * M₈ + 2 * M₈ ^ 2; set B : ℝ := 2 * Real.sqrt (32 * (2 + κ)) + 1
  have hB_pos : 0 < B := by positivity
  have hM_div : Tendsto (fun n : ℕ ↦ M₈ / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hdef_ev : ∀ᶠ n : ℕ in atTop, M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2 ≤ (1 : ℝ) / 4 :=
    ((by simpa using hM_div.add (hM_div.pow 2) :
      Tendsto (fun n : ℕ ↦ M₈ / (n : ℝ) ^ 2 + (M₈ / (n : ℝ) ^ 2) ^ 2) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hpert_ev :
      ∀ᶠ n : ℕ in atTop, Real.sqrt ((κ + 1) * C₀ ^ 2 / (n : ℝ) ^ 2) ≤ min 1 B⁻¹ := by
    have ht : Tendsto (fun n : ℕ ↦ (κ + 1) * C₀ ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hlim :
        Tendsto (fun n : ℕ ↦ Real.sqrt ((κ + 1) * C₀ ^ 2 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]; exact Real.continuous_sqrt.continuousAt.tendsto.comp ht
    exact (hlim.eventually (gt_mem_nhds (lt_min zero_lt_one (inv_pos.mpr hB_pos)))).mono
      fun _ h ↦ h.le
  have hp_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < p n := by
    filter_upwards [eventually_ge_atTop 1, hp.eventually (lt_mem_nhds hκ)] with n hn hpn
    by_contra hp0
    have hpz : p n = 0 := by omega
    rw [hpz, Nat.cast_zero, zero_div] at hpn; exact lt_irrefl 0 hpn
  filter_upwards [eventually_ge_atTop 2, hr_ev, hdef_ev, hpert_ev, hp_pos_ev,
    (hM_div.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le,
    hp.eventually (gt_mem_nhds (by linarith : κ < κ + 1))]
    with n hn2 hrn hdefn hpertn hp_pos hμn hratio
  set R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hn_pos : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hR1 : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hn_pos) (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR3 : R ^ 3 = (n : ℝ) := by
    dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have hR2_le : R ^ 2 ≤ (n : ℝ) := by
    calc R ^ 2 = R ^ 2 * 1 := by ring
      _ ≤ R ^ 2 * R := by gcongr
      _ = (n : ℝ) := by rw [← pow_succ, hR3]
  have hR8 : R ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hR2_eq : R ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
    calc R ^ 8 = (R ^ 3) ^ 2 * R ^ 2 := by ring
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hR3, hR2_eq]
  obtain ⟨W, hW_bsa, hW_diff⟩ := exists_trunc_bsa_of_eighth_moment hn2 hM₈ hdefn hμn
    (hZ_indep n) (hZ_aem n) (hZ_mean n) (hZ_var n) (hZ_int8 n) (hZ_m8 n)
  set Bad : Set (Ω n) := ⋃ ij : Fin (p n) × Fin n, {ω | R < |Z n ω ij.1 ij.2|}
  have hsub : {ω | 32 * (2 + κ) + 1 < ‖Matrix.sampleCovariance (Z n ω)‖} ⊆
      Bad ∪ {ω | 32 * (2 + κ) < ‖Matrix.sampleCovariance (W ω)‖} := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, Bad, mem_iUnion, not_exists] at hnot
    obtain ⟨hgood, hW_le⟩ := hnot
    have hD_le : ‖(Real.sqrt n : ℝ)⁻¹ • (Z n ω - W ω)‖ ≤ min 1 B⁻¹ := by
      refine ((Matrix.l2_opNorm_le_sqrt_sum_sq _).trans (Real.sqrt_le_sqrt ?_)).trans hpertn
      calc ∑ i : Fin (p n), ∑ j : Fin n, (((Real.sqrt n : ℝ)⁻¹ • (Z n ω - W ω)) i j) ^ 2
          = (n : ℝ)⁻¹ * ∑ i : Fin (p n), ∑ j : Fin n, (Z n ω i j - W ω i j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_pow, inv_pow,
              Real.sq_sqrt hnpos.le]
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin (p n), ∑ _j : Fin n, (C₀ * R / (n : ℝ) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hW_diff ω (fun a b ↦ hgood (a, b)) i j) 2)
              (by positivity)
        _ = ((p n : ℝ) / (n : ℝ)) * C₀ ^ 2 * R ^ 2 / (n : ℝ) ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hnpos.ne']
        _ ≤ (κ + 1) * C₀ ^ 2 * (n : ℝ) / (n : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hratio.le
              (sq_nonneg C₀)) hR2_le (sq_nonneg R) (by positivity)) (by positivity)
        _ = (κ + 1) * C₀ ^ 2 / (n : ℝ) ^ 2 := by field_simp [hnpos.ne']
    have hY_le : ‖(Real.sqrt n : ℝ)⁻¹ • W ω‖ ≤ Real.sqrt (32 * (2 + κ)) :=
      Real.le_sqrt_of_sq_le ((Matrix.l2_opNorm_inv_sqrt_smul_sq hn_pos (W ω)).le.trans hW_le)
    have hdiff_sc : ‖Matrix.sampleCovariance (Z n ω) - Matrix.sampleCovariance (W ω)‖ ≤ 1 :=
      (l2_opNorm_sampleCovariance_sub_le hn_pos (Z n ω) (W ω)).trans <|
        (mul_le_mul (hD_le.trans (min_le_right _ _))
          (by linarith [hD_le.trans (min_le_left _ _)]) (by positivity) (by positivity)).trans_eq
          (inv_mul_cancel₀ hB_pos.ne')
    have htri : ‖Matrix.sampleCovariance (Z n ω)‖ ≤
        ‖Matrix.sampleCovariance (W ω)‖ +
          ‖Matrix.sampleCovariance (Z n ω) - Matrix.sampleCovariance (W ω)‖ := by
      simpa [add_sub_cancel] using norm_add_le (Matrix.sampleCovariance (W ω))
        (Matrix.sampleCovariance (Z n ω) - Matrix.sampleCovariance (W ω))
    linarith [show 32 * (2 + κ) + 1 < ‖Matrix.sampleCovariance (Z n ω)‖ from hω]
  have hBad_le :
      P n Bad ≤ ENNReal.ofReal ((p n : ℝ) / (n : ℝ) * M₈ / (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    refine (measure_iUnion_fintype_le (P n) _).trans ?_
    calc ∑ ij : Fin (p n) × Fin n, P n {ω | R < |Z n ω ij.1 ij.2|}
        ≤ ∑ _ij : Fin (p n) × Fin n, ENNReal.ofReal (M₈ / R ^ 8) :=
          Finset.sum_le_sum fun ij _ ↦
            measure_abs_gt_le_of_pow_eight (hZ_int8 n ij.1 ij.2) hR_pos (hZ_m8 n ij.1 ij.2)
      _ = ENNReal.ofReal ((p n : ℝ) * (n : ℝ) * (M₈ / R ^ 8)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          rw [← ENNReal.ofReal_natCast (p n), ← ENNReal.ofReal_natCast n,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((p n : ℝ) / (n : ℝ) * M₈ / (n : ℝ) ^ ((2 : ℝ) / 3)) := by
          congr 1; rw [hR8]
          have h23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
          field_simp [hnpos.ne', h23]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add hBad_le (measure_l2_opNorm_sampleCovariance_gt_le_of_bsa hp_pos hn2 hκ hratio.le hrn
      hW_bsa))

section AnisotropicOpNorm

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {p : ℕ → ℕ} {κ M₈ C_A : ℝ}
  {A : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin (p n)) (Fin n) ℝ}

/-- **Eighth-moment anisotropic sample covariance operator-norm bound** on varying probability
spaces:
`P n {ω | C_A * (32 * (2 + κ) + 1) + 1 < ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖} → 0`.
-/
theorem tendsto_prob_l2_opNorm_anisotropicSampleCovariance_gt
    (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hC_A : 0 ≤ C_A)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    (hA_psd : ∀ n, (A n).PosSemidef) (hA_norm : ∀ n, ‖A n‖ ≤ C_A)
    (hZ_indep : ∀ n, iIndepFun (fun ij : Fin (p n) × Fin n ↦ fun ω ↦ Z n ω ij.1 ij.2) (P n))
    (hZ_aem : ∀ n i j, AEMeasurable (fun ω ↦ Z n ω i j) (P n))
    (hZ_mean : ∀ n i j, ∫ ω, Z n ω i j ∂(P n) = 0)
    (hZ_var : ∀ n i j, ∫ ω, (Z n ω i j) ^ 2 ∂(P n) = 1)
    (hZ_int8 : ∀ n i j, Integrable (fun ω ↦ (Z n ω i j) ^ 8) (P n))
    (hZ_m8 : ∀ n i j, ∫ ω, (Z n ω i j) ^ 8 ∂(P n) ≤ M₈) :
    Tendsto (fun n ↦ P n {ω | C_A * (32 * (2 + κ) + 1) + 1 <
        ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖}) atTop (𝓝 0) := by
  have hiso := tendsto_prob_l2_opNorm_sampleCovariance_gt hκ hM₈ hp
    hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hiso
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  have hle := (Matrix.l2_opNorm_anisotropicSampleCovariance_le (hA_psd n) (Z n ω)).trans
    (mul_le_mul_of_nonneg_right (hA_norm n) (norm_nonneg _))
  by_contra hnot; simp only [mem_ofPred_eq, not_lt] at hnot
  have hω' : C_A * (32 * (2 + κ) + 1) + 1 <
      ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖ := hω
  linarith [mul_le_mul_of_nonneg_left hnot hC_A]

/-- Eventual real-probability tightness corollary for the anisotropic sample covariance operator
norm under uniformly bounded eighth moments. -/
theorem eventually_measureReal_l2_opNorm_anisotropicSampleCovariance_gt_le
    (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hC_A : 0 ≤ C_A)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    (hA_psd : ∀ n, (A n).PosSemidef) (hA_norm : ∀ n, ‖A n‖ ≤ C_A)
    (hZ_indep : ∀ n, iIndepFun (fun ij : Fin (p n) × Fin n ↦ fun ω ↦ Z n ω ij.1 ij.2) (P n))
    (hZ_aem : ∀ n i j, AEMeasurable (fun ω ↦ Z n ω i j) (P n))
    (hZ_mean : ∀ n i j, ∫ ω, Z n ω i j ∂(P n) = 0)
    (hZ_var : ∀ n i j, ∫ ω, (Z n ω i j) ^ 2 ∂(P n) = 1)
    (hZ_int8 : ∀ n i j, Integrable (fun ω ↦ (Z n ω i j) ^ 8) (P n))
    (hZ_m8 : ∀ n i j, ∫ ω, (Z n ω i j) ^ 8 ∂(P n) ≤ M₈) :
    ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M < ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖} ≤ ε := by
  have htend := tendsto_prob_l2_opNorm_anisotropicSampleCovariance_gt hκ hM₈ hC_A hp
    hA_psd hA_norm hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8
  intro ε hε
  refine ⟨C_A * (32 * (2 + κ) + 1) + 1, by positivity, ?_⟩
  have hreal : Tendsto (fun n ↦ (P n).real {ω | C_A * (32 * (2 + κ) + 1) + 1 <
      ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖}) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  exact (hreal.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le

/-- **Uniform `IsBigOInProbability` operator-norm bound** across all `n : ℕ`:
`‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖ = O_P(1)`. -/
theorem isBigOInProbability_l2_opNorm_anisotropicSampleCovariance
    (hκ : 0 < κ) (hM₈ : 0 ≤ M₈) (hC_A : 0 ≤ C_A)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    (hA_psd : ∀ n, (A n).PosSemidef) (hA_norm : ∀ n, ‖A n‖ ≤ C_A)
    (hZ_indep : ∀ n, iIndepFun (fun ij : Fin (p n) × Fin n ↦ fun ω ↦ Z n ω ij.1 ij.2) (P n))
    (hZ_aem : ∀ n i j, AEMeasurable (fun ω ↦ Z n ω i j) (P n))
    (hZ_mean : ∀ n i j, ∫ ω, Z n ω i j ∂(P n) = 0)
    (hZ_var : ∀ n i j, ∫ ω, (Z n ω i j) ^ 2 ∂(P n) = 1)
    (hZ_int8 : ∀ n i j, Integrable (fun ω ↦ (Z n ω i j) ^ 8) (P n))
    (hZ_m8 : ∀ n i j, ∫ ω, (Z n ω i j) ^ 8 ∂(P n) ≤ M₈) :
    IsBigOInProbability P
      (fun n ω ↦ ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖) (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨M₀, hM₀, hev⟩ := eventually_measureReal_l2_opNorm_anisotropicSampleCovariance_gt_le
    hκ hM₈ hC_A hp hA_psd hA_norm hZ_indep hZ_aem hZ_mean hZ_var hZ_int8 hZ_m8 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let M : ℝ := M₀ + ∑ m ∈ Finset.range N, (C_A * (p m : ℝ) + 1) / ε
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, (C_A * (p m : ℝ) + 1) / ε :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hM_pos : 0 < M := by linarith
  refine ⟨M, hM_pos, eventually_top.mpr fun n ↦ ?_⟩
  simp only [abs_one, mul_one, abs_norm]
  by_cases hn : N ≤ n
  · exact (measureReal_mono fun ω hω ↦ (by linarith : M₀ ≤ M).trans_lt hω).trans (hN n hn)
  · push Not at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty :
          {ω : Ω 0 | M < ‖Matrix.anisotropicSampleCovariance (A 0) (Z 0 ω)‖} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hsc0 : Matrix.sampleCovariance (Z 0 ω) = 0 := by simp [Matrix.sampleCovariance_def]
        rw [Matrix.anisotropicSampleCovariance_def, hsc0, Matrix.mul_zero, Matrix.zero_mul,
          norm_zero]; exact hM_pos.le
      rw [hempty, measureReal_empty]; exact hε.le
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hM_ge : (C_A * (p n : ℝ) + 1) / ε ≤ M := by
        linarith [Finset.single_le_sum (f := fun m ↦ (C_A * (p m : ℝ) + 1) / ε)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hn)]
      let F : Ω n → ℝ :=
        fun ω ↦ C_A * (n : ℝ)⁻¹ * ∑ i : Fin (p n), ∑ j : Fin n, (Z n ω i j) ^ 2
      have hF_int : Integrable F (P n) :=
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_pow_le_eight (hZ_aem n i j) (hZ_int8 n i j) 2 (by norm_num)).const_mul _
      have hF_mean : ∫ ω, F ω ∂(P n) = C_A * (p n : ℝ) := by
        dsimp only [F]
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_pow_le_eight (hZ_aem n i j) (hZ_int8 n i j) 2 (by norm_num)]
        have hinner : ∀ i : Fin (p n), ∫ ω, (∑ j : Fin n, (Z n ω i j) ^ 2) ∂(P n) = (n : ℝ) :=
          fun i ↦ by
            rw [integral_finsetSum _ fun j _ ↦
              integrable_pow_le_eight (hZ_aem n i j) (hZ_int8 n i j) 2 (by norm_num)]
            simp [hZ_var n i]
        simp_rw [hinner]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp [hnpos.ne']
      have hsub :
          {ω | M < ‖Matrix.anisotropicSampleCovariance (A n) (Z n ω)‖} ⊆ {ω | M ≤ F ω} :=
        fun ω hω ↦ (le_of_lt hω).trans <|
          ((Matrix.l2_opNorm_anisotropicSampleCovariance_le (hA_psd n) (Z n ω)).trans
            (mul_le_mul_of_nonneg_right (hA_norm n) (norm_nonneg _))).trans
            ((mul_le_mul_of_nonneg_left (l2_opNorm_sampleCovariance_le_sum_sq hn_pos (Z n ω))
              hC_A).trans_eq (by dsimp only [F]; ring))
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all (P n) fun ω ↦
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hF_int M
      rw [hF_mean] at hmk
      refine (measureReal_mono hsub).trans (((le_div_iff₀' hM_pos).mpr hmk).trans ?_)
      rw [div_le_iff₀ hM_pos]; linarith [(div_le_iff₀' hε).mp hM_ge]

end AnisotropicOpNorm

end HighMomentOpNormBound

/-! ### Concrete Evaluation and Non-Vacuity Witnesses -/

section Witnesses

/-- Exact evaluation witness: `companionMPStieltjesReal 1 (-1) = (Real.sqrt 5 - 1) / 2`. -/
theorem companionMPStieltjesReal_one_neg_one :
    companionMPStieltjesReal 1 (-1) = (Real.sqrt 5 - 1) / 2 := by
  rw [companionMPStieltjesReal_eq zero_lt_one (by norm_num)]; norm_num; ring

/-- Strict positivity witness at `(κ, x) = (1, -1)`. -/
theorem companionMPStieltjesReal_one_neg_one_pos : 0 < companionMPStieltjesReal 1 (-1) :=
  companionMPStieltjesReal_pos zero_lt_one (by norm_num)

private theorem rademacherMatrixSlice_eighth_moment (n : ℕ) (i j : Fin n) :
    Integrable (fun ω ↦ (rademacherMatrixSlice n n n ω i j) ^ 8) rademacherArrayMeasure ∧
      ∫ ω, (rademacherMatrixSlice n n n ω i j) ^ 8 ∂rademacherArrayMeasure ≤ 1 := by
  have hae8 : (fun ω ↦ (rademacherMatrixSlice n n n ω i j) ^ 8) =ᵐ[rademacherArrayMeasure]
      fun _ ↦ (1 : ℝ) :=
    (ae_sq_rademacherMatrixSlice_eq_one n n n i j).mono fun ω hω ↦ by
      calc (rademacherMatrixSlice n n n ω i j) ^ 8
          = ((rademacherMatrixSlice n n n ω i j) ^ 2) ^ 4 := by ring
        _ = 1 := by rw [hω]; exact one_pow 4
  refine ⟨(integrable_const (1 : ℝ)).congr hae8.symm, ?_⟩
  rw [integral_congr_ae hae8, integral_const, probReal_univ, one_smul]

private theorem tendsto_div_self_one : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
    (div_self (Nat.cast_ne_zero.mpr (by omega))).symm)

/-- Concrete non-vacuity witness for `tendsto_prob_l2_opNorm_anisotropicSampleCovariance_gt` on the
canonical Rademacher array space with `p n = n` (`κ = 1`) and `A n = 1`. -/
theorem tendsto_prob_l2_opNorm_rademacherSampleCovariance_gt :
    Tendsto (fun n ↦ rademacherArrayMeasure {ω |
        (1 : ℝ) * (32 * (2 + 1) + 1) + 1 <
          ‖Matrix.anisotropicSampleCovariance (1 : Matrix (Fin n) (Fin n) ℝ)
            (rademacherMatrixSlice n n n ω)‖}) atTop (𝓝 0) :=
  let h := fun n ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice n n n
  tendsto_prob_l2_opNorm_anisotropicSampleCovariance_gt zero_lt_one zero_le_one zero_le_one
    tendsto_div_self_one (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.l2_opNorm_one_le)
    (fun n ↦ (h n).iIndepFun) (fun n i j ↦ (h n).aemeasurable_entry i j)
    (fun n i j ↦ (h n).integral_entry i j) (fun n i j ↦ (h n).integral_sq_entry i j)
    (fun n i j ↦ (rademacherMatrixSlice_eighth_moment n i j).1)
    (fun n i j ↦ (rademacherMatrixSlice_eighth_moment n i j).2)

/-- Concrete non-vacuity witness for `isBigOInProbability_l2_opNorm_anisotropicSampleCovariance` on
the canonical Rademacher array space. -/
theorem isBigOInProbability_l2_opNorm_rademacherSampleCovariance :
    IsBigOInProbability (fun _ : ℕ ↦ rademacherArrayMeasure)
      (fun n ω ↦ ‖Matrix.anisotropicSampleCovariance (1 : Matrix (Fin n) (Fin n) ℝ)
        (rademacherMatrixSlice n n n ω)‖) (fun _ ↦ 1) :=
  let h := fun n ↦ isStandardizedFourthMomentMatrix_rademacherMatrixSlice n n n
  isBigOInProbability_l2_opNorm_anisotropicSampleCovariance zero_lt_one zero_le_one zero_le_one
    tendsto_div_self_one (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.l2_opNorm_one_le)
    (fun n ↦ (h n).iIndepFun) (fun n i j ↦ (h n).aemeasurable_entry i j)
    (fun n i j ↦ (h n).integral_entry i j) (fun n i j ↦ (h n).integral_sq_entry i j)
    (fun n i j ↦ (rademacherMatrixSlice_eighth_moment n i j).1)
    (fun n i j ↦ (rademacherMatrixSlice_eighth_moment n i j).2)

end Witnesses

end ProbabilityTheory
