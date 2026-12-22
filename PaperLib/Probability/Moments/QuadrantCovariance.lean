module

public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Probability.Independence.Integration

/-!
# Fourier Quadrant Covariance Identities and Inequalities

Bivariate Fourier representations and bounds for level-set indicator covariances
$\mathrm{cov}(\mathbf{1}_{\{X > u\}}, \mathbf{1}_{\{Y > v\}})$ (Makogin–Oesting–Rapp–Spodarev)
without atomless marginal assumptions.

## Main declarations

* `ProbabilityTheory.charFunDiff`, `ProbabilityTheory.charFunDiff_def`,
  `ProbabilityTheory.charFunDiff_zero_left`, `ProbabilityTheory.charFunDiff_zero_right`,
  `ProbabilityTheory.continuous_charFunDiff`, `ProbabilityTheory.measurable_charFunDiff`,
  `ProbabilityTheory.norm_charFunDiff_le_two`, `ProbabilityTheory.charFunDiff_eq_zero_of_indepFun`.
* `ProbabilityTheory.dirichletWindow`, `ProbabilityTheory.dirichletWindow_def`,
  `ProbabilityTheory.dirichletWindow_zero`, `ProbabilityTheory.dirichletWindow_neg`,
  `ProbabilityTheory.dirichletWindow_self`, `ProbabilityTheory.abs_dirichletWindow_le`,
  `ProbabilityTheory.continuous_dirichletWindow`, `ProbabilityTheory.dirichletWindow_eq_integral`,
  `ProbabilityTheory.tendsto_dirichletWindow_sub`.
* `ProbabilityTheory.cov_dirichletWindow_eq_fourierIntegral`,
  `ProbabilityTheory.countable_measure_eq_ne_zero`,
  `ProbabilityTheory.exists_tendsto_gt_measure_eq_zero`,
  `ProbabilityTheory.cov_indicator_gt_eq_fourierIntegral`,
  `ProbabilityTheory.abs_cov_indicator_gt_le_one`, `ProbabilityTheory.measurable_cov_indicator_gt`,
  `ProbabilityTheory.integral_cov_indicator_gt_eq_fourierIntegral`.
* `ProbabilityTheory.abs_cov_indicator_gt_le_of_integrable`,
  `ProbabilityTheory.integral_abs_cov_indicator_gt_le_of_integrable`,
  `ProbabilityTheory.ofReal_abs_cov_indicator_gt_le`,
  `ProbabilityTheory.lintegral_abs_cov_indicator_gt_le`.
* `ProbabilityTheory.cov_indicator_gt_eq_zero_of_indepFun`,
  `ProbabilityTheory.indep_gaussian_quadrantCovariance_witness`,
  `ProbabilityTheory.gaussian_correlated_charFunDiff_eq`,
  `ProbabilityTheory.integrable_gaussian_correlated_charFunDiff_div`,
  `ProbabilityTheory.cov_indicator_gt_gaussian_correlated_pos`,
  `ProbabilityTheory.rademacher_self_charFunDiff_eq`,
  `ProbabilityTheory.not_integrable_rademacher_self_charFunDiff_div`,
  `ProbabilityTheory.cov_indicator_gt_rademacher_self_pos`.

## References

* Vitaly Makogin, Evgeny Spodarev, *A short memory condition for infinitely divisible random
  fields*, arXiv:2407.09205 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Characteristic-function covariance defect -/

section CharFunDiff

/-- Characteristic-function covariance defect
`𝔼[exp(i(s₁ X + s₂ Y))] - 𝔼[exp(i s₁ X)] 𝔼[exp(i s₂ Y)]`. -/
noncomputable def charFunDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) (s₁ s₂ : ℝ) : ℂ :=
  (∫ ω, Complex.exp (Complex.I * ((s₁ * X ω + s₂ * Y ω : ℝ) : ℂ)) ∂P) -
    (∫ ω, Complex.exp (Complex.I * ((s₁ * X ω : ℝ) : ℂ)) ∂P) *
      (∫ ω, Complex.exp (Complex.I * ((s₂ * Y ω : ℝ) : ℂ)) ∂P)

/-- Definitional expansion of `ProbabilityTheory.charFunDiff`. -/
theorem charFunDiff_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) (s₁ s₂ : ℝ) :
    charFunDiff P X Y s₁ s₂ =
      (∫ ω, Complex.exp (Complex.I * ((s₁ * X ω + s₂ * Y ω : ℝ) : ℂ)) ∂P) -
        (∫ ω, Complex.exp (Complex.I * ((s₁ * X ω : ℝ) : ℂ)) ∂P) *
          (∫ ω, Complex.exp (Complex.I * ((s₂ * Y ω : ℝ) : ℂ)) ∂P) := rfl

/-- `ProbabilityTheory.charFunDiff` vanishes at `s₁ = 0` on a probability space. -/
@[simp, grind =]
theorem charFunDiff_zero_left {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (s₂ : ℝ) :
    charFunDiff P X Y 0 s₂ = 0 := by simp [charFunDiff_def]

/-- `ProbabilityTheory.charFunDiff` vanishes at `s₂ = 0` on a probability space. -/
@[simp, grind =]
theorem charFunDiff_zero_right {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (s₁ : ℝ) :
    charFunDiff P X Y s₁ 0 = 0 := by simp [charFunDiff_def]

private lemma norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_integral_cexp_I_mul_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * (f ω : ℂ)) ∂P‖ ≤ 1 := by
  by_cases hint : Integrable (fun ω ↦ Complex.exp (Complex.I * (f ω : ℂ))) P
  · exact (norm_integral_le_integral_norm _).trans_eq <|
      (integral_congr_ae (.of_forall fun ω ↦ norm_cexp_I_mul_ofReal (f ω))).trans (by simp)
  · rw [integral_undef hint, norm_zero]; norm_num

/-- Uniform norm bound on a probability space: `‖charFunDiff P X Y s₁ s₂‖ ≤ 2`. -/
theorem norm_charFunDiff_le_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (s₁ s₂ : ℝ) :
    ‖charFunDiff P X Y s₁ s₂‖ ≤ 2 := by
  rw [charFunDiff_def]
  have h1 := norm_integral_cexp_I_mul_le_one P (fun ω ↦ s₁ * X ω + s₂ * Y ω)
  have hmul : ‖(∫ ω, Complex.exp (Complex.I * ((s₁ * X ω : ℝ) : ℂ)) ∂P) *
      (∫ ω, Complex.exp (Complex.I * ((s₂ * Y ω : ℝ) : ℂ)) ∂P)‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_mul (norm_integral_cexp_I_mul_le_one P _)
      (norm_integral_cexp_I_mul_le_one P _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (norm_sub_le _ _).trans (by linarith)

private lemma continuous_integral_cexp_I_mul_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : AEMeasurable Z₁ P) (hZ₂ : AEMeasurable Z₂ P) :
    Continuous (fun p : ℝ × ℝ ↦
      ∫ ω, Complex.exp (Complex.I * ((p.1 * Z₁ ω + p.2 * Z₂ ω : ℝ) : ℂ)) ∂P) :=
  continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun p ↦
    ((Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).measurable.comp_aemeasurable
      ((hZ₁.const_mul p.1).add (hZ₂.const_mul p.2))).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ (norm_cexp_I_mul_ofReal _).le) (integrable_const 1)
    (.of_forall fun _ ↦ by fun_prop)

private lemma continuous_integral_cexp_I_mul_single {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    Continuous (fun s : ℝ ↦ ∫ ω, Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) ∂P) := by
  rw [show (fun s : ℝ ↦ ∫ ω, Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) ∂P) =
      (fun p : ℝ × ℝ ↦ ∫ ω, Complex.exp (Complex.I * ((p.1 * Z ω + p.2 * (0 : ℝ) : ℝ) : ℂ))
        ∂P) ∘ fun s ↦ (s, 0) from by ext s; simp]
  exact (continuous_integral_cexp_I_mul_prod P hZ (aemeasurable_const (b := (0 : ℝ)))).comp
    (continuous_id.prodMk continuous_const)

/-- Joint continuity of `(s₁, s₂) ↦ charFunDiff P X Y s₁ s₂` on `ℝ × ℝ`. -/
theorem continuous_charFunDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    Continuous (fun p : ℝ × ℝ ↦ charFunDiff P X Y p.1 p.2) :=
  (continuous_integral_cexp_I_mul_prod P hX hY).sub
    (((continuous_integral_cexp_I_mul_single P hX).comp continuous_fst).mul
      ((continuous_integral_cexp_I_mul_single P hY).comp continuous_snd))

/-- Joint measurability of `(s₁, s₂) ↦ charFunDiff P X Y s₁ s₂` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_charFunDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    Measurable (fun p : ℝ × ℝ ↦ charFunDiff P X Y p.1 p.2) :=
  (continuous_charFunDiff P hX hY).measurable

/-- Vanishing of `ProbabilityTheory.charFunDiff` for independent random variables. -/
theorem charFunDiff_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (s₁ s₂ : ℝ) :
    charFunDiff P X Y s₁ s₂ = 0 := by
  rw [charFunDiff_def,
    show (fun ω ↦ Complex.exp (Complex.I * ((s₁ * X ω + s₂ * Y ω : ℝ) : ℂ))) =
      fun ω ↦ Complex.exp (Complex.I * ((s₁ * X ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((s₂ * Y ω : ℝ) : ℂ)) from by
      ext ω; rw [← Complex.exp_add]; congr 1; push_cast; ring,
    hXY.integral_fun_comp_mul_comp hX hY
      (f := fun x : ℝ ↦ Complex.exp (Complex.I * ((s₁ * x : ℝ) : ℂ)))
      (g := fun y : ℝ ↦ Complex.exp (Complex.I * ((s₂ * y : ℝ) : ℂ)))
      (by fun_prop) (by fun_prop), sub_self]

end CharFunDiff

/-! ### Dirichlet Fourier window -/

section DirichletWindow

/-- Truncated Dirichlet Fourier window `dirichletWindow ε R x = π⁻¹ * (Si(R x) - Si(ε x))`. -/
noncomputable def dirichletWindow (ε R x : ℝ) : ℝ :=
  Real.pi⁻¹ * (Real.sineIntegral (R * x) - Real.sineIntegral (ε * x))

/-- Definitional expansion of `ProbabilityTheory.dirichletWindow`. -/
theorem dirichletWindow_def (ε R x : ℝ) :
    dirichletWindow ε R x =
      Real.pi⁻¹ * (Real.sineIntegral (R * x) - Real.sineIntegral (ε * x)) := rfl

/-- `ProbabilityTheory.dirichletWindow` vanishes at `0`. -/
@[simp, grind =]
theorem dirichletWindow_zero (ε R : ℝ) : dirichletWindow ε R 0 = 0 := by simp [dirichletWindow_def]

/-- `ProbabilityTheory.dirichletWindow` is odd in its spatial argument. -/
@[simp, grind =]
theorem dirichletWindow_neg (ε R x : ℝ) :
    dirichletWindow ε R (-x) = -dirichletWindow ε R x := by
  simp [dirichletWindow_def, mul_neg, Real.sineIntegral_neg]; ring

/-- `ProbabilityTheory.dirichletWindow` vanishes when the cutoff frequencies coincide. -/
@[simp, grind =]
theorem dirichletWindow_self (R x : ℝ) : dirichletWindow R R x = 0 := by simp [dirichletWindow_def]

/-- Global uniform bound: `|dirichletWindow ε R x| ≤ π⁻¹ * (π + 4)`. -/
theorem abs_dirichletWindow_le (ε R x : ℝ) :
    |dirichletWindow ε R x| ≤ Real.pi⁻¹ * (Real.pi + 4) := by
  rw [dirichletWindow_def, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add
    (Real.abs_sineIntegral_le _) (Real.abs_sineIntegral_le _)).trans_eq (by ring)))
    (inv_nonneg.mpr Real.pi_pos.le)

/-- Continuity of `x ↦ dirichletWindow ε R x`. -/
theorem continuous_dirichletWindow (ε R : ℝ) : Continuous (dirichletWindow ε R) := by
  change Continuous fun x ↦ Real.pi⁻¹ * (Real.sineIntegral (R * x) - Real.sineIntegral (ε * x))
  exact continuous_const.mul ((Real.continuous_sineIntegral.comp
    (continuous_const.mul continuous_id)).sub
    (Real.continuous_sineIntegral.comp (continuous_const.mul continuous_id)))

/-- Complex Fourier integral representation of `ProbabilityTheory.dirichletWindow` on
`{s : ℝ | ε ≤ |s| ∧ |s| ≤ R}` for `0 < ε ≤ R`. -/
theorem dirichletWindow_eq_integral {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (x : ℝ) :
    ((dirichletWindow ε R x : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ s in {s : ℝ | ε ≤ |s| ∧ |s| ≤ R},
        Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) / (Complex.I * (s : ℂ)) := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) / (Complex.I * (s : ℂ))
  have hcf {a b : ℝ} (hab : ∀ s ∈ Set.Icc a b, s ≠ 0) : ContinuousOn f (Set.Icc a b) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)))).continuousOn.div
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun s hs ↦ mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hab s hs))
  have hf_pos := hcf (a := ε) (b := R) fun s hs ↦ (hε.trans_le hs.1).ne'
  have hf_neg := hcf (a := -R) (b := -ε) fun s hs ↦ (by linarith [hs.2] : s < 0).ne
  have hii_pos : IntervalIntegrable f volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR).2 hf_pos.integrableOn_Icc
  have hii_neg : IntervalIntegrable (fun s ↦ f (-s)) volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR).2 (hf_neg.comp continuous_neg.continuousOn
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).integrableOn_Icc
  have hpt : Set.EqOn (fun s ↦ f s + f (-s))
      (fun s ↦ ((2 * (Real.sin (s * x) / s) : ℝ) : ℂ)) (Set.uIcc ε R) := by
    intro s hs; rw [Set.uIcc_of_le hεR] at hs
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε.trans_le hs.1).ne'
    have h1 : Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) =
        ((Real.cos (s * x) : ℝ) : ℂ) + ((Real.sin (s * x) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (Complex.I * (((-s) * x : ℝ) : ℂ)) =
        ((Real.cos (s * x) : ℝ) : ℂ) - ((Real.sin (s * x) : ℝ) : ℂ) * Complex.I := by
      rw [show Complex.I * (((-s) * x : ℝ) : ℂ) = ((-(s * x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    dsimp only [f]; rw [show Complex.I * ((-s : ℝ) : ℂ) = -(Complex.I * (s : ℂ)) by push_cast; ring,
      div_neg, ← sub_eq_add_neg, ← sub_div, h1, h2]
    push_cast; field_simp [Complex.I_ne_zero, hsc]; ring
  have hA_eq : {s : ℝ | ε ≤ |s| ∧ |s| ≤ R} = Set.Icc (-R) (-ε) ∪ Set.Icc ε R := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]; exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun _ ↦ by linarith) id⟩
    · rw [abs_of_nonpos hs]; exact ⟨fun h ↦ Or.inl ⟨by linarith, by linarith⟩,
        fun h ↦ h.elim (fun _ ↦ ⟨by linarith, by linarith⟩) (fun _ ↦ by linarith)⟩
  have hreal : ∫ s in {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}, f s =
      ((2 * ∫ s in ε..R, Real.sin (s * x) / s : ℝ) : ℂ) := by
    rw [hA_eq, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Icc hf_neg.integrableOn_Icc hf_pos.integrableOn_Icc,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ -ε),
      ← intervalIntegral.integral_of_le hεR, ← intervalIntegral.integral_comp_neg, add_comm,
      ← intervalIntegral.integral_add hii_pos hii_neg, intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hsin_eq : ∫ s in ε..R, Real.sin (s * x) / s =
      Real.sineIntegral (R * x) - Real.sineIntegral (ε * x) := by
    by_cases hx : x = 0
    · subst hx; simp [Real.sineIntegral_zero]
    · have hcongr : ∫ s in ε..R, Real.sin (s * x) / s =
          x * ∫ s in ε..R, Real.sin (s * x) / (s * x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hεR] at hs; field_simp [(hε.trans_le hs.1).ne', hx]
      rw [hcongr, intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ Real.sin t / t) hx,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
        show ∫ t in (ε * x)..(R * x), Real.sin t / t = ∫ t in (ε * x)..(R * x), Real.sinc t from
          intervalIntegral.integral_congr_ae <| by
            filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
            exact (Real.sinc_of_ne_zero (by simpa using ht)).symm]
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (ε * x))
        (Real.continuous_sinc.intervalIntegrable (μ := volume) (ε * x) (R * x))
      rw [← Real.sineIntegral_def, ← Real.sineIntegral_def] at hsub; linarith
  rw [hreal, hsin_eq, dirichletWindow_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Pointwise convergence of `dirichletWindow ε_n R_n (x - u) + 1 / 2` to the symmetrized
Heaviside step function as `n → ∞`. -/
theorem tendsto_dirichletWindow_sub (x u : ℝ) :
    Tendsto (fun n : ℕ ↦ dirichletWindow ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) (x - u) + 1 / 2)
      atTop (𝓝 (if u < x then (1 : ℝ) else if x = u then 1 / 2 else 0)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hnat : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have heps : Tendsto (fun n : ℕ ↦ Real.sineIntegral ((n + 1 : ℝ)⁻¹ * (x - u))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * (x - u)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hinv.mul_const (x - u)
    simpa only [Function.comp_def, Real.sineIntegral_zero] using
      (Real.continuous_sineIntegral.tendsto 0).comp h0
  rcases lt_trichotomy u x with hux | hux | hux
  · have hlim := (tendsto_const_nhds (x := Real.pi⁻¹).mul
      ((Real.tendsto_sineIntegral_atTop.comp (hnat.atTop_mul_const (sub_pos.mpr hux))).sub
        heps)).add_const (1 / 2)
    rw [show Real.pi⁻¹ * (Real.pi / 2 - 0) + 1 / 2 = 1 by
      field_simp [Real.pi_ne_zero]; ring] at hlim
    simpa [hux, dirichletWindow_def] using hlim
  · subst hux; simp [dirichletWindow_zero]
  · have hlim := (tendsto_const_nhds (x := Real.pi⁻¹).mul
      ((Real.tendsto_sineIntegral_atBot.comp (hnat.atTop_mul_const_of_neg
        (sub_neg.mpr hux))).sub heps)).add_const (1 / 2)
    rw [show Real.pi⁻¹ * (-(Real.pi / 2) - 0) + 1 / 2 = 0 by
      field_simp [Real.pi_ne_zero]; ring] at hlim
    simpa [hux.not_gt, hux.ne, dirichletWindow_def] using hlim

end DirichletWindow

/-! ### Truncated Fubini identity and countable-atoms approximation -/

section TruncatedFubini

private lemma measurableSet_band (ε R : ℝ) : MeasurableSet {s : ℝ | ε ≤ |s| ∧ |s| ≤ R} :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

private lemma isFiniteMeasure_restrict_band {ε R : ℝ} (_hR : 0 ≤ R) :
    IsFiniteMeasure (volume.restrict {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ]
  have hsub : {s : ℝ | ε ≤ |s| ∧ |s| ≤ R} ⊆ Set.Icc (-R) R := fun _ hs ↦ abs_le.mp hs.2
  exact (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private lemma integrable_band_prod_kernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u : ℝ) :
    Integrable (Function.uncurry fun (ω : Ω) (s : ℝ) ↦
      Complex.exp (Complex.I * ((s * (Z ω - u) : ℝ) : ℂ)) / (Complex.I * (s : ℂ)))
      (P.prod (volume.restrict {s : ℝ | ε ≤ |s| ∧ |s| ≤ R})) := by
  have hfin := isFiniteMeasure_restrict_band (ε := ε) (hε.le.trans hεR)
  refine Integrable.of_bound ((by fun_prop : Measurable fun q : Ω × ℝ ↦ Complex.exp (Complex.I *
    ((q.2 * (Z q.1 - u) : ℝ) : ℂ)) / (Complex.I * (q.2 : ℂ))).aestronglyMeasurable) ε⁻¹ ?_
  rw [show P.prod (volume.restrict {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}) =
      (P.prod volume).restrict (Set.univ ×ˢ {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}) by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict, Measure.restrict_univ]]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_band ε R))] with q hq
  dsimp only [Function.uncurry]; rw [norm_div, norm_cexp_I_mul_ofReal, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, one_div]; exact inv_anti₀ hε hq.2.1

private lemma integrable_band_sq_prod_kernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u v : ℝ) :
    Integrable (Function.uncurry fun (ω : Ω) (p : ℝ × ℝ) ↦
      (Complex.exp (Complex.I * ((p.1 * (X ω - u) : ℝ) : ℂ)) / (Complex.I * (p.1 : ℂ))) *
        (Complex.exp (Complex.I * ((p.2 * (Y ω - v) : ℝ) : ℂ)) / (Complex.I * (p.2 : ℂ))))
      (P.prod (volume.restrict ({s : ℝ | ε ≤ |s| ∧ |s| ≤ R} ×ˢ {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}))) := by
  let A : Set ℝ := {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}
  have hfinA := isFiniteMeasure_restrict_band (ε := ε) (hε.le.trans hεR)
  have hfinAA : IsFiniteMeasure (volume.restrict (A ×ˢ A)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; infer_instance
  refine Integrable.of_bound ((by fun_prop : Measurable fun q : Ω × ℝ × ℝ ↦
    (Complex.exp (Complex.I * ((q.2.1 * (X q.1 - u) : ℝ) : ℂ)) / (Complex.I * (q.2.1 : ℂ))) *
      (Complex.exp (Complex.I * ((q.2.2 * (Y q.1 - v) : ℝ) : ℂ)) /
        (Complex.I * (q.2.2 : ℂ)))).aestronglyMeasurable) (ε⁻¹ * ε⁻¹) ?_
  rw [show P.prod (volume.restrict (A ×ˢ A)) = (P.prod volume).restrict (Set.univ ×ˢ (A ×ˢ A)) by
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict, Measure.restrict_univ]]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod
    ((measurableSet_band ε R).prod (measurableSet_band ε R)))] with q hq
  dsimp only [Function.uncurry]; rw [norm_mul, norm_div, norm_div, norm_cexp_I_mul_ofReal,
    norm_cexp_I_mul_ofReal, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, one_div, one_div]
  exact mul_le_mul (inv_anti₀ hε hq.2.1.1) (inv_anti₀ hε hq.2.2.1)
    (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr hε.le)

private lemma memLp_dirichletWindow_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (ε R t : ℝ) :
    MemLp (fun ω ↦ dirichletWindow ε R (Z ω - t)) 2 P :=
  MemLp.of_bound ((continuous_dirichletWindow ε R).measurable.comp
    (hZ.sub_const t)).aestronglyMeasurable (Real.pi⁻¹ * (Real.pi + 4)) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_dirichletWindow_le ε R (Z ω - t))

private lemma integral_dirichletWindow_sub_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (t : ℝ) :
    ∫ ω, ((dirichletWindow ε R (Z ω - t) : ℝ) : ℂ) ∂P =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ s in {s : ℝ | ε ≤ |s| ∧ |s| ≤ R},
        (Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ)) / (Complex.I * (s : ℂ))) *
          ∫ ω, Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) ∂P := by
  simp_rw [dirichletWindow_eq_integral hε hεR (Z _ - t), integral_const_mul]; congr 1
  rw [integral_integral_swap (integrable_band_prod_kernel hZ hε hεR t)]
  refine setIntegral_congr_fun (measurableSet_band ε R) fun s _ ↦ ?_
  rw [show (fun ω ↦ Complex.exp (Complex.I * ((s * (Z ω - t) : ℝ) : ℂ)) / (Complex.I * (s : ℂ))) =
      fun ω ↦ (Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ)) / (Complex.I * (s : ℂ))) *
        Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) from by
    ext ω; rw [div_eq_mul_inv, div_eq_mul_inv,
      show Complex.exp (Complex.I * ((s * (Z ω - t) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((s * Z ω : ℝ) : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    integral_const_mul]

/-- Truncated Fubini identity for `ProbabilityTheory.dirichletWindow` when `0 < ε ≤ R`. -/
theorem cov_dirichletWindow_eq_fourierIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u v : ℝ) :
    ((cov[fun ω ↦ dirichletWindow ε R (X ω - u),
        fun ω ↦ dirichletWindow ε R (Y ω - v); P] : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
        ∫ p in {s : ℝ | ε ≤ |s| ∧ |s| ≤ R} ×ˢ {s : ℝ | ε ≤ |s| ∧ |s| ≤ R},
          Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
            charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ) := by
  let A : Set ℝ := {s : ℝ | ε ≤ |s| ∧ |s| ≤ R}
  have hA_meas : MeasurableSet A := measurableSet_band ε R
  have hfinA := isFiniteMeasure_restrict_band (ε := ε) (hε.le.trans hεR)
  have hfinAA : IsFiniteMeasure (volume.restrict (A ×ˢ A)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; infer_instance
  let W : Ω → ℝ := fun ω ↦ dirichletWindow ε R (X ω - u)
  let Z : Ω → ℝ := fun ω ↦ dirichletWindow ε R (Y ω - v)
  have hcov : ((cov[W, Z; P] : ℝ) : ℂ) = (∫ ω, ((W ω : ℝ) : ℂ) * ((Z ω : ℝ) : ℂ) ∂P) -
      (∫ ω, ((W ω : ℝ) : ℂ) ∂P) * (∫ ω, ((Z ω : ℝ) : ℂ) ∂P) := by
    rw [covariance_eq_sub (memLp_dirichletWindow_sub hX ε R u) (memLp_dirichletWindow_sub hY ε R v),
      Complex.ofReal_sub, Complex.ofReal_mul]
    simp_rw [Pi.mul_apply, ← integral_complex_ofReal, Complex.ofReal_mul]; rfl
  let c : ℂ := ((2 * Real.pi)⁻¹ : ℂ)
  have hc_sq : c * c = ((4 * Real.pi ^ 2)⁻¹ : ℂ) := by dsimp only [c]; ring
  have hdenom_eq (s₁ s₂ : ℝ) :
      (Complex.I * (s₁ : ℂ)) * (Complex.I * (s₂ : ℂ)) = (-(s₁ * s₂ : ℝ) : ℂ) := by
    push_cast; rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
  have hterm1 : ∫ ω, ((W ω : ℝ) : ℂ) * ((Z ω : ℝ) : ℂ) ∂P = ((4 * Real.pi ^ 2)⁻¹ : ℂ) *
      ∫ p in A ×ˢ A, Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
        (∫ ω, Complex.exp (Complex.I * ((p.1 * X ω + p.2 * Y ω : ℝ) : ℂ)) ∂P) /
          (-(p.1 * p.2 : ℝ) : ℂ) := by
    let φ₁ : ℝ → Ω → ℂ := fun s ω ↦
      Complex.exp (Complex.I * ((s * (X ω - u) : ℝ) : ℂ)) / (Complex.I * (s : ℂ))
    let φ₂ : ℝ → Ω → ℂ := fun s ω ↦
      Complex.exp (Complex.I * ((s * (Y ω - v) : ℝ) : ℂ)) / (Complex.I * (s : ℂ))
    rw [show (fun ω ↦ ((W ω : ℝ) : ℂ) * ((Z ω : ℝ) : ℂ)) =
        fun ω ↦ (c * c) * ∫ p in A ×ˢ A, φ₁ p.1 ω * φ₂ p.2 ω from by
      ext ω; rw [show ((W ω : ℝ) : ℂ) = c * ∫ s in A, φ₁ s ω from
          dirichletWindow_eq_integral hε hεR (X ω - u),
        show ((Z ω : ℝ) : ℂ) = c * ∫ s in A, φ₂ s ω from
          dirichletWindow_eq_integral hε hεR (Y ω - v),
        Measure.volume_eq_prod,
        setIntegral_prod_mul (μ := volume) (ν := volume) (φ₁ · ω) (φ₂ · ω) A A]; ring,
      integral_const_mul, hc_sq]
    congr 1; rw [integral_integral_swap (integrable_band_sq_prod_kernel hX hY hε hεR u v)]
    refine setIntegral_congr_fun (hA_meas.prod hA_meas) fun p _ ↦ ?_
    rw [show (fun ω ↦ φ₁ p.1 ω * φ₂ p.2 ω) = fun ω ↦
        (Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) / (-(p.1 * p.2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((p.1 * X ω + p.2 * Y ω : ℝ) : ℂ)) from by
      ext ω; dsimp only [φ₁, φ₂]
      rw [div_mul_div_comm, hdenom_eq, div_eq_mul_inv, div_eq_mul_inv,
        show Complex.exp (Complex.I * ((p.1 * (X ω - u) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((p.2 * (Y ω - v) : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((p.1 * X ω + p.2 * Y ω : ℝ) : ℂ)) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]; ring,
      integral_const_mul]; ring
  have hterm2 : (∫ ω, ((W ω : ℝ) : ℂ) ∂P) * (∫ ω, ((Z ω : ℝ) : ℂ) ∂P) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p in A ×ˢ A,
        Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
          ((∫ ω, Complex.exp (Complex.I * ((p.1 * X ω : ℝ) : ℂ)) ∂P) *
            (∫ ω, Complex.exp (Complex.I * ((p.2 * Y ω : ℝ) : ℂ)) ∂P)) /
            (-(p.1 * p.2 : ℝ) : ℂ) := by
    rw [integral_dirichletWindow_sub_ofReal hX hε hεR u,
      integral_dirichletWindow_sub_ofReal hY hε hεR v, mul_mul_mul_comm, hc_sq]
    congr 1; rw [Measure.volume_eq_prod, ← setIntegral_prod_mul]
    refine setIntegral_congr_fun (hA_meas.prod hA_meas) fun p _ ↦ ?_
    rw [show Complex.exp (-Complex.I * ((p.1 * u : ℝ) : ℂ)) / (Complex.I * (p.1 : ℂ)) *
        (∫ ω, Complex.exp (Complex.I * ((p.1 * X ω : ℝ) : ℂ)) ∂P) *
        (Complex.exp (-Complex.I * ((p.2 * v : ℝ) : ℂ)) / (Complex.I * (p.2 : ℂ)) *
          ∫ ω, Complex.exp (Complex.I * ((p.2 * Y ω : ℝ) : ℂ)) ∂P) =
        (Complex.exp (-Complex.I * ((p.1 * u : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((p.2 * v : ℝ) : ℂ))) *
          ((∫ ω, Complex.exp (Complex.I * ((p.1 * X ω : ℝ) : ℂ)) ∂P) *
            (∫ ω, Complex.exp (Complex.I * ((p.2 * Y ω : ℝ) : ℂ)) ∂P)) /
          ((Complex.I * (p.1 : ℂ)) * (Complex.I * (p.2 : ℂ))) by ring,
      hdenom_eq, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hint_band {f : ℝ × ℝ → ℂ} (hm : Measurable f) (hbd : ∀ p ∈ A ×ˢ A, ‖f p‖ ≤ 1) :
      IntegrableOn (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
        f p / (-(p.1 * p.2 : ℝ) : ℂ)) (A ×ˢ A) := by
    refine Integrable.of_bound ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ))).measurable.mul hm |>.div
        (by fun_prop) |>.aestronglyMeasurable) (ε⁻¹ * ε⁻¹) ?_
    filter_upwards [ae_restrict_mem (hA_meas.prod hA_meas)] with p hp
    rw [norm_div, norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, ← mul_inv, ← one_div]
    exact (div_le_div_of_nonneg_right (hbd p hp) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul hp.1.1 hp.2.1 hε.le (abs_nonneg _)))
  have hintA1 := hint_band (continuous_integral_cexp_I_mul_prod P hX.aemeasurable
    hY.aemeasurable).measurable fun p _ ↦
    norm_integral_cexp_I_mul_le_one P (fun ω ↦ p.1 * X ω + p.2 * Y ω)
  have hintA2 : IntegrableOn (fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
        ((∫ ω, Complex.exp (Complex.I * ((p.1 * X ω : ℝ) : ℂ)) ∂P) *
          (∫ ω, Complex.exp (Complex.I * ((p.2 * Y ω : ℝ) : ℂ)) ∂P)) /
          (-(p.1 * p.2 : ℝ) : ℂ)) (A ×ˢ A) :=
    hint_band (((continuous_integral_cexp_I_mul_single P hX.aemeasurable).comp
      continuous_fst).mul ((continuous_integral_cexp_I_mul_single P hY.aemeasurable).comp
        continuous_snd)).measurable fun p _ ↦
      (norm_mul _ _).trans_le ((mul_le_mul
        (norm_integral_cexp_I_mul_le_one P (fun ω ↦ p.1 * X ω))
        (norm_integral_cexp_I_mul_le_one P (fun ω ↦ p.2 * Y ω))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [hcov, hterm1, hterm2, ← mul_sub, ← integral_sub hintA1 hintA2]
  congr 1; refine setIntegral_congr_fun (hA_meas.prod hA_meas) fun p _ ↦ ?_
  rw [charFunDiff_def]; ring

/-- A measurable real random variable on a finite measure space has at most countably many atoms. -/
theorem countable_measure_eq_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    {c : ℝ | P {ω | X ω = c} ≠ 0}.Countable := by
  let S : ℕ → Set ℝ := fun k ↦ {c : ℝ | (1 : ℝ) / (k + 1 : ℝ) ≤ P.real {ω | X ω = c}}
  refine Set.Countable.mono (fun c hc ↦ ?_ : {c : ℝ | P {ω | X ω = c} ≠ 0} ⊆ ⋃ k : ℕ, S k)
    (Set.countable_iUnion fun k ↦ Set.Finite.countable ?_)
  · rw [Set.mem_ofPred_eq] at hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hc
      ((MeasureTheory.measureReal_eq_zero_iff (measure_ne_top P _)).mp h0.symm))
    exact Set.mem_iUnion.mpr ⟨k, hk.le⟩
  · by_contra hinf
    have hinf' : (S k).Infinite := hinf
    let N : ℕ := Nat.floor ((k + 1 : ℝ) * P.real Set.univ) + 1
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
    have hdisj : (F : Set ℝ).PairwiseDisjoint (fun c : ℝ ↦ {ω | X ω = c}) := by
      intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hsum_le : (N : ℝ) * ((1 : ℝ) / (k + 1 : ℝ)) ≤ P.real Set.univ := by
      calc (N : ℝ) * ((1 : ℝ) / (k + 1 : ℝ)) = ∑ _ ∈ F, (1 : ℝ) / (k + 1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hFcard]
        _ ≤ ∑ c ∈ F, P.real {ω | X ω = c} := Finset.sum_le_sum fun c hc ↦ hFS hc
        _ ≤ P.real Set.univ := by
            rw [← MeasureTheory.measureReal_biUnion_finset (s := F) hdisj
              (fun c _ ↦ hX (measurableSet_singleton c))]
            exact MeasureTheory.measureReal_mono (Set.subset_univ _)
    have hN_le : (N : ℝ) ≤ (k + 1 : ℝ) * P.real Set.univ := by
      rwa [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < k + 1),
        mul_comm (P.real Set.univ)] at hsum_le
    have hN_gt : (k + 1 : ℝ) * P.real Set.univ < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    linarith

/-- For any measurable `X : Ω → ℝ` on a finite measure space and any `u₀ : ℝ`, there exists
`u n > u₀` converging to `u₀` with `P {ω | X ω = u n} = 0` for all `n`. -/
theorem exists_tendsto_gt_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) (u₀ : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, u₀ < u n) ∧ Tendsto u atTop (𝓝 u₀) ∧ ∀ n, P {ω | X ω = u n} = 0 := by
  have hcount := countable_measure_eq_ne_zero P hX
  have hex : ∀ n : ℕ, ∃ c : ℝ, u₀ < c ∧ c < u₀ + (n + 1 : ℝ)⁻¹ ∧ P {ω | X ω = c} = 0 := fun n ↦ by
    have hlt : u₀ < u₀ + (n + 1 : ℝ)⁻¹ := by
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)]
    have hnot : ¬ (Set.Ioo u₀ (u₀ + (n + 1 : ℝ)⁻¹)).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hlt, not_le]
      exact Cardinal.aleph0_lt_continuum
    have hnsub : ¬ Set.Ioo u₀ (u₀ + (n + 1 : ℝ)⁻¹) ⊆ {c : ℝ | P {ω | X ω = c} ≠ 0} :=
      fun hsub ↦ hnot (hcount.mono hsub)
    rw [Set.not_subset] at hnsub
    obtain ⟨c, hcI, hcS⟩ := hnsub; rw [Set.mem_ofPred_eq, not_not] at hcS
    exact ⟨c, hcI.1, hcI.2, hcS⟩
  choose u hu_gt hu_lt hu_zero using hex
  refine ⟨u, hu_gt, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ (hu_gt n).le) (fun n ↦ (hu_lt n).le), hu_zero⟩
  simpa using (tendsto_const_nhds (x := u₀)).add
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end TruncatedFubini

/-! ### Exact quadrant covariance Fourier identity and averaging -/

section ExactFormula

private lemma memLp_indicator_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (t : ℝ) :
    MemLp (Set.indicator {ω | t < Z ω} (1 : Ω → ℝ)) 2 P :=
  MemLp.of_bound ((measurable_const.indicator
    (hZ measurableSet_Ioi)).aestronglyMeasurable) 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; by_cases h : t < Z ω <;> simp [h])

private lemma norm_fourierIntegrand {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) (u v : ℝ) (p : ℝ × ℝ) :
    ‖Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
        charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ)‖ =
      ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2| := by
  rw [norm_div, norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs]

private lemma aesm_fourierKernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (u v : ℝ) : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I *
      ((p.1 * u + p.2 * v : ℝ) : ℂ)) * charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ))
      volume :=
  (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I *
    ((p.1 * u + p.2 * v : ℝ) : ℂ))).measurable.mul
    (measurable_charFunDiff P hX.aemeasurable hY.aemeasurable)).div
    (by fun_prop)).aestronglyMeasurable

private lemma tendsto_covariance_of_dominated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W Z : ℕ → Ω → ℝ} {W₀ Z₀ : Ω → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hWm : ∀ n, AEStronglyMeasurable (W n) P) (hZm : ∀ n, AEStronglyMeasurable (Z n) P)
    (hW0 : AEStronglyMeasurable W₀ P) (hZ0 : AEStronglyMeasurable Z₀ P)
    (hWb : ∀ n ω, ‖W n ω‖ ≤ C) (hZb : ∀ n ω, ‖Z n ω‖ ≤ C)
    (hW0b : ∀ ω, ‖W₀ ω‖ ≤ C) (hZ0b : ∀ ω, ‖Z₀ ω‖ ≤ C)
    (hWlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W n ω) atTop (𝓝 (W₀ ω)))
    (hZlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z₀ ω))) :
    Tendsto (fun n ↦ ((cov[W n, Z n; P] : ℝ) : ℂ)) atTop (𝓝 ((cov[W₀, Z₀; P] : ℝ) : ℂ)) := by
  have hlim_W := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hWm (integrable_const C)
    (fun n ↦ .of_forall (hWb n)) hWlim
  have hlim_Z := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hZm (integrable_const C)
    (fun n ↦ .of_forall (hZb n)) hZlim
  have hlim_WZ := tendsto_integral_of_dominated_convergence (fun _ ↦ C * C)
    (fun n ↦ (hWm n).mul (hZm n)) (integrable_const (C * C)) (fun n ↦ .of_forall fun ω ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hWb n ω)
        (by simpa [Real.norm_eq_abs] using hZb n ω) (abs_nonneg _) hC)
    (by filter_upwards [hWlim, hZlim] with ω hw hz; exact hw.mul hz)
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  rw [show (fun n ↦ cov[W n, Z n; P]) = fun n ↦ P[W n * Z n] - P[W n] * P[Z n] from
      funext fun n ↦ covariance_eq_sub (MemLp.of_bound (hWm n) C (.of_forall (hWb n)))
        (MemLp.of_bound (hZm n) C (.of_forall (hZb n))),
    covariance_eq_sub (MemLp.of_bound hW0 C (.of_forall hW0b))
      (MemLp.of_bound hZ0 C (.of_forall hZ0b))]
  exact hlim_WZ.sub (hlim_W.mul hlim_Z)

private lemma cov_indicator_gt_eq_fourierIntegral_of_measure_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|))
    {u v : ℝ} (hu : P {ω | X ω = u} = 0) (hv : P {ω | Y ω = v} = 0) :
    ((cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P] : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ,
        Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
          charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ) := by
  let ε : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let R : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  let C : ℝ := Real.pi⁻¹ * (Real.pi + 4) + 1 / 2
  have hC1 : 1 ≤ C := by
    dsimp only [C]; rw [mul_add, inv_mul_cancel₀ Real.pi_ne_zero]
    have hpos : 0 ≤ Real.pi⁻¹ * 4 := by positivity [Real.pi_pos]
    linarith
  have hae_lim {S : Ω → ℝ} {t : ℝ} (ht : P {ω | S ω = t} = 0) :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ dirichletWindow (ε n) (R n) (S ω - t) + 1 / 2)
        atTop (𝓝 (Set.indicator {ω | t < S ω} (1 : Ω → ℝ) ω)) := by
    filter_upwards [show ∀ᵐ ω ∂P, S ω ≠ t by rw [ae_iff]; simpa using ht] with ω hω
    have hlim := tendsto_dirichletWindow_sub (S ω) t
    have hiff : (if t < S ω then (1 : ℝ) else if S ω = t then 1 / 2 else 0) =
        Set.indicator {ω' | t < S ω'} (1 : Ω → ℝ) ω := by by_cases hlt : t < S ω <;> simp [hlt, hω]
    rwa [hiff] at hlim
  have hbd_win {S : Ω → ℝ} {t : ℝ} (n : ℕ) (ω : Ω) :
      ‖dirichletWindow (ε n) (R n) (S ω - t) + 1 / 2‖ ≤ C := (Real.norm_eq_abs _).trans_le <|
    (abs_add_le _ _).trans (add_le_add (abs_dirichletWindow_le _ _ _) (by norm_num))
  have hbd_ind (S : Ω → ℝ) (t : ℝ) (ω : Ω) : ‖Set.indicator {ω | t < S ω} (1 : Ω → ℝ) ω‖ ≤ C :=
    (by simp only [Set.indicator_apply, Pi.one_apply, Real.norm_eq_abs]; split_ifs <;> norm_num :
      ‖Set.indicator {ω | t < S ω} (1 : Ω → ℝ) ω‖ ≤ 1).trans hC1
  have hcov_lim := tendsto_covariance_of_dominated P (zero_le_one.trans hC1)
    (fun n ↦ (((continuous_dirichletWindow (ε n) (R n)).measurable.comp
      (hX.sub_const u)).add_const (1 / 2)).aestronglyMeasurable)
    (fun n ↦ (((continuous_dirichletWindow (ε n) (R n)).measurable.comp
      (hY.sub_const v)).add_const (1 / 2)).aestronglyMeasurable)
    (measurable_const.indicator (hX measurableSet_Ioi)).aestronglyMeasurable
    (measurable_const.indicator (hY measurableSet_Ioi)).aestronglyMeasurable
    (fun n ω ↦ hbd_win n ω) (fun n ω ↦ hbd_win n ω) (hbd_ind X u) (hbd_ind Y v)
    (hae_lim hu) (hae_lim hv)
  let G : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
    charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ)
  let A : ℕ → Set ℝ := fun n ↦ {s : ℝ | ε n ≤ |s| ∧ |s| ≤ R n}
  have hG_lim : Tendsto (fun n ↦ ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p in A n ×ˢ A n, G p) atTop
      (𝓝 (((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, G p)) := by
    refine tendsto_const_nhds.mul ?_
    rw [show (fun n ↦ ∫ p in A n ×ˢ A n, G p) =
        fun n ↦ ∫ p : ℝ × ℝ, (A n ×ˢ A n).indicator G p from funext fun n ↦
      (integral_indicator ((measurableSet_band _ _).prod (measurableSet_band _ _))).symm]
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|)
      (fun n ↦ (aesm_fourierKernel P hX hY u v).indicator
        ((measurableSet_band _ _).prod (measurableSet_band _ _)))
      hint (fun n ↦ .of_forall fun p ↦ by
        rw [← norm_fourierIntegrand P X Y u v p]; exact norm_indicator_le_norm_self _ _)
      (.of_forall fun p ↦ ?_)
    by_cases hp : p.1 = 0 ∨ p.2 = 0
    · have hG0 : G p = 0 := by rcases hp with h | h <;> simp [G, h]
      simp [Set.indicator_apply, hG0]
    · push Not at hp
      have hnat : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_inv_atTop_zero.comp hnat).eventually_le_const (abs_pos.mpr hp.1),
        (tendsto_inv_atTop_zero.comp hnat).eventually_le_const (abs_pos.mpr hp.2),
        hnat.eventually_ge_atTop |p.1|, hnat.eventually_ge_atTop |p.2|] with n h1 h2 h3 h4
      rw [Set.indicator_of_mem (show p ∈ A n ×ˢ A n from ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩)]
  refine tendsto_nhds_unique (hcov_lim.congr fun n ↦ ?_) hG_lim
  have hR1 : (1 : ℝ) ≤ R n := by change (1 : ℝ) ≤ (n : ℝ) + 1; linarith
  change ((cov[fun ω ↦ dirichletWindow (ε n) (R n) (X ω - u) + 1 / 2,
      fun ω ↦ dirichletWindow (ε n) (R n) (Y ω - v) + 1 / 2; P] : ℝ) : ℂ) = _
  rw [covariance_add_const_left
      ((memLp_dirichletWindow_sub hX (ε n) (R n) u).integrable one_le_two),
    covariance_add_const_right
      ((memLp_dirichletWindow_sub hY (ε n) (R n) v).integrable one_le_two)]
  exact cov_dirichletWindow_eq_fourierIntegral hX hY (inv_pos.mpr (by positivity))
    ((inv_le_one_of_one_le₀ hR1).trans hR1) u v

/-- **Main Exact Fourier Quadrant Covariance Identity**: for measurable real `X, Y` on `(Ω, P)`
with `‖charFunDiff P X Y s₁ s₂‖ / |s₁ * s₂|` integrable on `ℝ × ℝ`, and for **every**
`(u, v) ∈ ℝ × ℝ` (without any atomless assumption), `cov[1_{u < X}, 1_{v < Y}; P]` equals
`(4π²)⁻¹ ∫ exp(-i(s₁ u + s₂ v)) charFunDiff P X Y s₁ s₂ / (-(s₁ s₂))`. -/
theorem cov_indicator_gt_eq_fourierIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|)) (u v : ℝ) :
    ((cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P] : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ,
        Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
          charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ) := by
  obtain ⟨un, hun_gt, hun_lim, hun_zero⟩ := exists_tendsto_gt_measure_eq_zero P hX u
  obtain ⟨vn, hvn_gt, hvn_lim, hvn_zero⟩ := exists_tendsto_gt_measure_eq_zero P hY v
  have hpt_lim {S : Ω → ℝ} {t₀ : ℝ} {tn : ℕ → ℝ} (hgt : ∀ n, t₀ < tn n)
      (hlim : Tendsto tn atTop (𝓝 t₀)) (ω : Ω) :
      Tendsto (fun n ↦ Set.indicator {ω' | tn n < S ω'} (1 : Ω → ℝ) ω) atTop
        (𝓝 (Set.indicator {ω' | t₀ < S ω'} (1 : Ω → ℝ) ω)) := by
    by_cases hlt : t₀ < S ω
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually_lt_const hlt] with n hn; simp [hlt, hn]
    · have hall : ∀ n, ¬ (tn n < S ω) := fun n hn ↦ hlt ((hgt n).trans hn)
      refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_); simp [hlt, hall n]
  have hbd (S : Ω → ℝ) (t : ℝ) (ω : Ω) : ‖Set.indicator {ω | t < S ω} (1 : Ω → ℝ) ω‖ ≤ 1 := by
    simp only [Set.indicator_apply, Pi.one_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hcov_lim := tendsto_covariance_of_dominated P zero_le_one
    (fun _ ↦ (measurable_const.indicator (hX measurableSet_Ioi)).aestronglyMeasurable)
    (fun _ ↦ (measurable_const.indicator (hY measurableSet_Ioi)).aestronglyMeasurable)
    (measurable_const.indicator (hX measurableSet_Ioi)).aestronglyMeasurable
    (measurable_const.indicator (hY measurableSet_Ioi)).aestronglyMeasurable
    (fun n ω ↦ hbd X (un n) ω) (fun n ω ↦ hbd Y (vn n) ω) (hbd X u) (hbd Y v)
    (.of_forall (hpt_lim hun_gt hun_lim)) (.of_forall (hpt_lim hvn_gt hvn_lim))
  have hG_lim : Tendsto (fun n ↦ ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ,
      Complex.exp (-Complex.I * ((p.1 * un n + p.2 * vn n : ℝ) : ℂ)) *
        charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ)) atTop
      (𝓝 (((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ,
        Complex.exp (-Complex.I * ((p.1 * u + p.2 * v : ℝ) : ℂ)) *
          charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|)
      (fun n ↦ aesm_fourierKernel P hX hY (un n) (vn n)) hint
      (fun n ↦ .of_forall fun p ↦ (norm_fourierIntegrand P X Y (un n) (vn n) p).le)
      (.of_forall fun p ↦ (((Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.mul hun_lim).add
          (tendsto_const_nhds.mul hvn_lim))))).mul_const _).div_const _))
  exact tendsto_nhds_unique (hcov_lim.congr fun n ↦
    cov_indicator_gt_eq_fourierIntegral_of_measure_eq_zero hX hY hint (hun_zero n) (hvn_zero n))
    hG_lim

/-- Universal bound `|cov[1_{u < X}, 1_{v < Y}; P]| ≤ 1` on any probability space. -/
theorem abs_cov_indicator_gt_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X Y : Ω → ℝ) (u v : ℝ) :
    |cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P]| ≤ 1 := by
  have hunit (Z : Ω → ℝ) (t : ℝ) (ω : Ω) :
      |Set.indicator {ω' | t < Z ω'} (1 : Ω → ℝ) ω -
        P[Set.indicator {ω' | t < Z ω'} (1 : Ω → ℝ)]| ≤ 1 := by
    let f : Ω → ℝ := Set.indicator {ω' | t < Z ω'} (1 : Ω → ℝ)
    have hf0 : ∀ ω', 0 ≤ f ω' := fun ω' ↦ by by_cases h : t < Z ω' <;> simp [f, h]
    have hf1 : ∀ ω', f ω' ≤ 1 := fun ω' ↦ by by_cases h : t < Z ω' <;> simp [f, h]
    have hint_le : 0 ≤ P[f] ∧ P[f] ≤ 1 := by
      by_cases hint : Integrable f P
      · exact ⟨integral_nonneg hf0,
          (integral_mono hint (integrable_const 1) hf1).trans_eq (by simp)⟩
      · rw [integral_undef hint]; norm_num
    rw [abs_le]; dsimp only [f] at hf0 hf1 hint_le
    constructor <;> linarith [hf0 ω, hf1 ω, hint_le.1, hint_le.2]
  change |∫ ω, (Set.indicator {ω' | u < X ω'} (1 : Ω → ℝ) ω -
      P[Set.indicator {ω' | u < X ω'} (1 : Ω → ℝ)]) *
    (Set.indicator {ω' | v < Y ω'} (1 : Ω → ℝ) ω -
      P[Set.indicator {ω' | v < Y ω'} (1 : Ω → ℝ)]) ∂P| ≤ 1
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (hunit X u ω) (hunit Y v ω)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans_eq (by simp)

/-- Joint measurability of `(u, v) ↦ cov[1_{u < X}, 1_{v < Y}; P]` on `ℝ × ℝ`. -/
theorem measurable_cov_indicator_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun p : ℝ × ℝ ↦
      cov[Set.indicator {ω | p.1 < X ω} 1, Set.indicator {ω | p.2 < Y ω} 1; P]) := by
  rw [show (fun p : ℝ × ℝ ↦
      cov[Set.indicator {ω | p.1 < X ω} 1, Set.indicator {ω | p.2 < Y ω} 1; P]) =
      fun p ↦ (∫ ω, (if p.1 < X ω ∧ p.2 < Y ω then (1 : ℝ) else 0) ∂P) -
        (∫ ω, (if p.1 < X ω then (1 : ℝ) else 0) ∂P) *
          (∫ ω, (if p.2 < Y ω then (1 : ℝ) else 0) ∂P) from by
    ext p; rw [covariance_eq_sub (memLp_indicator_gt hX p.1) (memLp_indicator_gt hY p.2)]
    refine congrArg₂ (· - ·) (integral_congr_ae (.of_forall fun ω ↦ ?_))
      (congrArg₂ (· * ·) (integral_congr_ae (.of_forall fun ω ↦ ?_))
        (integral_congr_ae (.of_forall fun ω ↦ ?_)))
    · by_cases h1 : p.1 < X ω <;> by_cases h2 : p.2 < Y ω <;> simp [h1, h2]
    · by_cases h1 : p.1 < X ω <;> simp [h1]
    · by_cases h2 : p.2 < Y ω <;> simp [h2]]
  have hm1 : Measurable fun q : (ℝ × ℝ) × Ω ↦
      if q.1.1 < X q.2 ∧ q.1.2 < Y q.2 then (1 : ℝ) else 0 := Measurable.ite
    ((measurableSet_lt (measurable_fst.comp measurable_fst) (hX.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) (hY.comp measurable_snd)))
    measurable_const measurable_const
  have hm2 : Measurable fun q : (ℝ × ℝ) × Ω ↦ if q.1.1 < X q.2 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) (hX.comp measurable_snd))
      measurable_const measurable_const
  have hm3 : Measurable fun q : (ℝ × ℝ) × Ω ↦ if q.1.2 < Y q.2 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst) (hY.comp measurable_snd))
      measurable_const measurable_const
  exact ((hm1.stronglyMeasurable.integral_prod_right').measurable).sub
    (((hm2.stronglyMeasurable.integral_prod_right').measurable).mul
      ((hm3.stronglyMeasurable.integral_prod_right').measurable))

/-- Integrated Fourier quadrant covariance formula against any probability measure `μ` on `ℝ`:
`∫ u, ∫ v, cov[1_{u < X}, 1_{v < Y}; P] ∂μ ∂μ` equals
`(4π²)⁻¹ ∫ (charFunDiff P X Y s₁ s₂ / (-(s₁ s₂))) charFun μ (-s₁) charFun μ (-s₂)`. -/
theorem integral_cov_indicator_gt_eq_fourierIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ((∫ u, ∫ v, cov[Set.indicator {ω | u < X ω} 1,
        Set.indicator {ω | v < Y ω} 1; P] ∂μ ∂μ : ℝ) : ℂ) =
      ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ,
        (charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ)) *
          charFun μ (-p.1) * charFun μ (-p.2) := by
  let c : ℝ × ℝ → ℝ := fun q ↦
    cov[Set.indicator {ω | q.1 < X ω} 1, Set.indicator {ω | q.2 < Y ω} 1; P]
  have hc_int : Integrable c (μ.prod μ) :=
    Integrable.of_bound (measurable_cov_indicator_gt hX hY).aestronglyMeasurable 1
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact abs_cov_indicator_gt_le_one X Y q.1 q.2)
  let H : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun q p ↦
    Complex.exp (-Complex.I * ((p.1 * q.1 + p.2 * q.2 : ℝ) : ℂ)) *
      charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ)
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) ((μ.prod μ).prod volume) :=
    (((by fun_prop : Measurable fun qp : (ℝ × ℝ) × (ℝ × ℝ) ↦
      Complex.exp (-Complex.I * ((qp.2.1 * qp.1.1 + qp.2.2 * qp.1.2 : ℝ) : ℂ))).mul
      ((measurable_charFunDiff P hX.aemeasurable hY.aemeasurable).comp measurable_snd)).div
      (by fun_prop)).aestronglyMeasurable
  have hH_int : Integrable (Function.uncurry H) ((μ.prod μ).prod volume) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨.of_forall fun q ↦ hint.mono' (aesm_fourierKernel P hX hY q.1 q.2)
        (.of_forall fun p ↦ (norm_fourierIntegrand P X Y q.1 q.2 p).le), ?_⟩
    change Integrable (fun q : ℝ × ℝ ↦ ∫ p : ℝ × ℝ, ‖H q p‖) (μ.prod μ)
    rw [show (fun q : ℝ × ℝ ↦ ∫ p : ℝ × ℝ, ‖H q p‖) =
        fun _ ↦ ∫ p : ℝ × ℝ, ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2| from
      funext fun q ↦ integral_congr_ae (.of_forall fun p ↦ norm_fourierIntegrand P X Y q.1 q.2 p)]
    exact integrable_const _
  rw [show ((∫ u, ∫ v, c (u, v) ∂μ ∂μ : ℝ) : ℂ) = ∫ q : ℝ × ℝ, (c q : ℂ) ∂(μ.prod μ) from by
      rw [← integral_prod c hc_int, ← integral_complex_ofReal],
    show (fun q : ℝ × ℝ ↦ (c q : ℂ)) =
      fun q ↦ ((4 * Real.pi ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, H q p from
      funext fun q ↦ cov_indicator_gt_eq_fourierIntegral hX hY hint q.1 q.2,
    integral_const_mul, integral_integral_swap hH_int]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  rw [show (fun q : ℝ × ℝ ↦ H q p) = fun q ↦
      (charFunDiff P X Y p.1 p.2 / (-(p.1 * p.2 : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((p.1 * q.1 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((p.2 * q.2 : ℝ) : ℂ))) from by
      ext q; dsimp only [H]
      rw [show Complex.exp (-Complex.I * ((p.1 * q.1 + p.2 * q.2 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((p.1 * q.1 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((p.2 * q.2 : ℝ) : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    integral_const_mul,
    integral_prod_mul (fun u ↦ Complex.exp (-Complex.I * ((p.1 * u : ℝ) : ℂ)))
      (fun v ↦ Complex.exp (-Complex.I * ((p.2 * v : ℝ) : ℂ)))]
  have hcf (t : ℝ) : ∫ u, Complex.exp (-Complex.I * ((t * u : ℝ) : ℂ)) ∂μ = charFun μ (-t) := by
    rw [charFun_apply_real]; congr 1; ext u; congr 1; push_cast; ring
  rw [hcf p.1, hcf p.2]; ring

end ExactFormula

/-! ### Real and `ℝ≥0∞` level-set covariance bounds -/

section Bounds

/-- Pointwise `L¹`-Fourier upper bound on level-set indicator covariance under integrability. -/
theorem abs_cov_indicator_gt_le_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|)) (u v : ℝ) :
    |cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P]| ≤
      (4 * Real.pi ^ 2)⁻¹ * ∫ p : ℝ × ℝ, ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2| := by
  have hid := congrArg norm (cov_indicator_gt_eq_fourierIntegral hX hY hint u v)
  have hpi : ‖((4 * Real.pi ^ 2)⁻¹ : ℂ)‖ = (4 * Real.pi ^ 2)⁻¹ := by
    rw [show ((4 * Real.pi ^ 2)⁻¹ : ℂ) = (((4 * Real.pi ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos])]
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, hpi] at hid
  rw [hid]; refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun p ↦ norm_fourierIntegrand P X Y u v p))

/-- Integrated `L¹`-Fourier upper bound against any probability measure `μ` on `ℝ` under
integrability. -/
theorem integral_abs_cov_indicator_gt_le_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫ u, ∫ v, |cov[Set.indicator {ω | u < X ω} 1,
        Set.indicator {ω | v < Y ω} 1; P]| ∂μ ∂μ ≤
      (4 * Real.pi ^ 2)⁻¹ * ∫ p : ℝ × ℝ, ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2| := by
  let C : ℝ := (4 * Real.pi ^ 2)⁻¹ * ∫ p : ℝ × ℝ, ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|
  have hmeas_abs : Measurable (fun p : ℝ × ℝ ↦
      |cov[Set.indicator {ω | p.1 < X ω} 1, Set.indicator {ω | p.2 < Y ω} 1; P]|) :=
    continuous_abs.measurable.comp (measurable_cov_indicator_gt hX hY)
  have hC_int (u : ℝ) : Integrable (fun v ↦ |cov[Set.indicator {ω | u < X ω} 1,
      Set.indicator {ω | v < Y ω} 1; P]|) μ :=
    Integrable.of_bound
      (hmeas_abs.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact abs_cov_indicator_gt_le_one X Y u v)
  have houter_int : Integrable (fun u ↦ ∫ v, |cov[Set.indicator {ω | u < X ω} 1,
      Set.indicator {ω | v < Y ω} 1; P]| ∂μ) μ := by
    refine Integrable.of_bound
      ((hmeas_abs.stronglyMeasurable.integral_prod_right').aestronglyMeasurable) 1
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact (integral_mono (hC_int u) (integrable_const 1) fun v ↦
      abs_cov_indicator_gt_le_one X Y u v).trans_eq (by simp)
  exact (integral_mono houter_int (integrable_const C) fun u ↦ (integral_mono (hC_int u)
    (integrable_const C) fun v ↦ abs_cov_indicator_gt_le_of_integrable hX hY hint u v).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Unconditional `ℝ≥0∞`-valued pointwise bound on level-set indicator covariance. -/
theorem ofReal_abs_cov_indicator_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (u v : ℝ) :
    ENNReal.ofReal |cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P]| ≤
      ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|
  by_cases hint : Integrable f volume
  · calc ENNReal.ofReal |cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P]|
        ≤ ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹ * ∫ p : ℝ × ℝ, f p) :=
          ENNReal.ofReal_le_ofReal (abs_cov_indicator_gt_le_of_integrable hX hY hint u v)
      _ = ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ * ENNReal.ofReal (∫ p : ℝ × ℝ, f p) :=
          ENNReal.ofReal_mul (by positivity [Real.pi_pos])
      _ = ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun p ↦ by positivity)]
  · have hltop : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p) = ⊤ := by
      by_contra hne
      have hlt : ∫⁻ p : ℝ × ℝ, ‖f p‖ₑ < ⊤ := by
        rw [show (fun p ↦ ‖f p‖ₑ) = fun p ↦ ENNReal.ofReal (f p) from by
          ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]]
        exact lt_top_iff_ne_top.mpr hne
      exact hint ⟨((measurable_charFunDiff P hX.aemeasurable hY.aemeasurable).norm.div
        (by fun_prop)).aestronglyMeasurable, hlt⟩
    rw [hltop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne']
    exact le_top

/-- Unconditional `ℝ≥0∞`-valued integrated bound against any probability measure `μ` on `ℝ`. -/
theorem lintegral_abs_cov_indicator_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫⁻ u, ∫⁻ v, ENNReal.ofReal |cov[Set.indicator {ω | u < X ω} 1,
        Set.indicator {ω | v < Y ω} 1; P]| ∂μ ∂μ ≤
      ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|) :=
  (lintegral_mono fun u ↦ lintegral_mono fun v ↦
    ofReal_abs_cov_indicator_gt_le hX hY u v).trans_eq (by simp)

end Bounds

section Witnesses

/-- Under independence `X ⟂ᵢ[P] Y`, every level-set indicator covariance vanishes. -/
theorem cov_indicator_gt_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X) (hY : Measurable Y) (u v : ℝ) :
    cov[Set.indicator {ω | u < X ω} 1, Set.indicator {ω | v < Y ω} 1; P] = 0 := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|) := by
    rw [show (fun p : ℝ × ℝ ↦ ‖charFunDiff P X Y p.1 p.2‖ / |p.1 * p.2|) = 0 from by
      ext p; rw [charFunDiff_eq_zero_of_indepFun hXY hX.aemeasurable hY.aemeasurable, norm_zero,
        zero_div]; rfl]
    exact integrable_zero _ _ _
  have hid := cov_indicator_gt_eq_fourierIntegral hX hY hint u v
  simp_rw [charFunDiff_eq_zero_of_indepFun hXY hX.aemeasurable hY.aemeasurable] at hid
  simpa using hid

/-- Concrete independent witness on `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem indep_gaussian_quadrantCovariance_witness (s₁ s₂ u v : ℝ) :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    charFunDiff P Prod.fst Prod.snd s₁ s₂ = 0 ∧
      cov[Set.indicator {p : ℝ × ℝ | u < p.1} 1,
        Set.indicator {p : ℝ × ℝ | v < p.2} 1; P] = 0 := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hind : Prod.fst ⟂ᵢ[P] Prod.snd :=
    indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable
  exact ⟨charFunDiff_eq_zero_of_indepFun hind measurable_fst.aemeasurable
      measurable_snd.aemeasurable s₁ s₂,
    cov_indicator_gt_eq_zero_of_indepFun hind measurable_fst measurable_snd u v⟩

private lemma integral_cexp_I_mul_gaussianReal_zero_one (t : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂(gaussianReal 0 1) =
      ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t; rw [charFun_apply_real] at h
  rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) =
      fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) from by
    ext x; congr 1; push_cast; ring, h,
    show ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((1 : NNReal) : ℂ) * (t : ℂ) ^ 2 / 2) =
      ((-(t ^ 2 / 2) : ℝ) : ℂ) from by push_cast; ring, ← Complex.ofReal_exp, neg_div]

private lemma integral_prod_cexp_gaussian (a b : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((a * p.1 + b * p.2 : ℝ) : ℂ))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ((Real.exp (-(a ^ 2 + b ^ 2) / 2) : ℝ) : ℂ) := by
  rw [show (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((a * p.1 + b * p.2 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((a * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((b * p.2 : ℝ) : ℂ)) from by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring,
    integral_prod_mul (fun x ↦ Complex.exp (Complex.I * ((a * x : ℝ) : ℂ)))
      (fun y ↦ Complex.exp (Complex.I * ((b * y : ℝ) : ℂ))),
    integral_cexp_I_mul_gaussianReal_zero_one a,
    integral_cexp_I_mul_gaussianReal_zero_one b, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

/-- Exact `charFunDiff` for the correlated Gaussian pair `(Z₁, Z₁ + Z₂)` (`Z₁, Z₂` i.i.d.
`N(0, 1)`). -/
theorem gaussian_correlated_charFunDiff_eq (s₁ s₂ : ℝ) :
    charFunDiff ((gaussianReal 0 1).prod (gaussianReal 0 1))
        Prod.fst (fun p : ℝ × ℝ ↦ p.1 + p.2) s₁ s₂ =
      ((Real.exp (-(s₁ ^ 2 + 2 * s₂ ^ 2) / 2) * (Real.exp (-(s₁ * s₂)) - 1) : ℝ) : ℂ) := by
  rw [charFunDiff_def,
    show (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((s₁ * p.1 + s₂ * (p.1 + p.2) : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (((s₁ + s₂) * p.1 + s₂ * p.2 : ℝ) : ℂ)) from by
      ext p; congr 2; push_cast; ring,
    show (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((s₁ * p.1 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((s₁ * p.1 + 0 * p.2 : ℝ) : ℂ)) from by
      ext p; congr 2; push_cast; ring,
    show (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((s₂ * (p.1 + p.2) : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((s₂ * p.1 + s₂ * p.2 : ℝ) : ℂ)) from by
      ext p; congr 2; push_cast; ring,
    integral_prod_cexp_gaussian (s₁ + s₂) s₂, integral_prod_cexp_gaussian s₁ 0,
    integral_prod_cexp_gaussian s₂ s₂, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Real.exp_add]
  congr 1; rw [show Real.exp (-((s₁ + s₂) ^ 2 + s₂ ^ 2) / 2) =
      Real.exp (-(s₁ ^ 2 + 2 * s₂ ^ 2) / 2) * Real.exp (-(s₁ * s₂)) by
    rw [← Real.exp_add]; congr 1; ring,
    show -(s₁ ^ 2 + 0 ^ 2) / 2 + -(s₂ ^ 2 + s₂ ^ 2) / 2 = -(s₁ ^ 2 + 2 * s₂ ^ 2) / 2 by ring]
  ring

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    calc Real.exp x - 1 = Real.exp x * (1 - Real.exp (-x)) := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp x * x :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos _).le
      _ = x * Real.exp x := mul_comm _ _
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), abs_of_nonpos hx, neg_sub]
    exact (by linarith [Real.add_one_le_exp x] : 1 - Real.exp x ≤ -x).trans
      ((mul_one (-x)).symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.one_le_exp (neg_nonneg.mpr hx)) (neg_nonneg.mpr hx)))

/-- Integrability of `‖charFunDiff‖ / |s₁ * s₂|` for the correlated Gaussian pair `(Z₁, Z₁ + Z₂)`.
-/
theorem integrable_gaussian_correlated_charFunDiff_div :
    Integrable (fun p : ℝ × ℝ ↦ ‖charFunDiff ((gaussianReal 0 1).prod (gaussianReal 0 1))
        Prod.fst (fun q : ℝ × ℝ ↦ q.1 + q.2) p.1 p.2‖ / |p.1 * p.2|) := by
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(1 / 8 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 3 : ℝ) * p.2 ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 3))
  refine hdom.mono' (((measurable_charFunDiff _ measurable_fst.aemeasurable
      (measurable_fst.add measurable_snd).aemeasurable).norm.div
      (by fun_prop)).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  rw [gaussian_correlated_charFunDiff_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)), abs_mul,
    abs_of_pos (Real.exp_pos _)]
  by_cases hp : p.1 * p.2 = 0
  · rw [hp, abs_zero, div_zero]; positivity
  · have hexp_bd : |Real.exp (-(p.1 * p.2)) - 1| / |p.1 * p.2| ≤ Real.exp |p.1 * p.2| := by
      rw [div_le_iff₀ (abs_pos.mpr hp)]
      simpa only [abs_neg, mul_comm] using abs_exp_sub_one_le (-(p.1 * p.2))
    have hsq : |p.1 * p.2| ≤ (3 / 8 : ℝ) * p.1 ^ 2 + (2 / 3 : ℝ) * p.2 ^ 2 := by
      have h0 : 0 ≤ (3 * |p.1| - 4 * |p.2|) ^ 2 := sq_nonneg _
      rw [abs_mul]; nlinarith [sq_abs p.1, sq_abs p.2]
    calc Real.exp (-(p.1 ^ 2 + 2 * p.2 ^ 2) / 2) * |Real.exp (-(p.1 * p.2)) - 1| / |p.1 * p.2|
        = Real.exp (-(p.1 ^ 2 + 2 * p.2 ^ 2) / 2) *
            (|Real.exp (-(p.1 * p.2)) - 1| / |p.1 * p.2|) := mul_div_assoc _ _ _
      _ ≤ Real.exp (-(p.1 ^ 2 + 2 * p.2 ^ 2) / 2) * Real.exp |p.1 * p.2| :=
          mul_le_mul_of_nonneg_left hexp_bd (Real.exp_pos _).le
      _ = Real.exp (-(p.1 ^ 2 + 2 * p.2 ^ 2) / 2 + |p.1 * p.2|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 8 : ℝ) * p.1 ^ 2 + -(1 / 3 : ℝ) * p.2 ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ = Real.exp (-(1 / 8 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 3 : ℝ) * p.2 ^ 2) := Real.exp_add _ _

private lemma gaussianReal_zero_Ioi_real {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = 1 / 2 := by
  let γ : Measure ℝ := gaussianReal 0 v
  have hsym : γ.real (Set.Iio 0) = γ.real (Set.Ioi 0) := by
    have hmap : (γ.map (fun x : ℝ ↦ -x)).real (Set.Ioi 0) = γ.real (Set.Iio 0) := by
      rw [MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1; ext x; simp
    rw [← hmap, show γ.map (fun x : ℝ ↦ -x) = γ by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)]
  have hnull : γ {(0 : ℝ)} = 0 := (nullSingletonClass_gaussianReal (μ := 0) hv).measure_singleton 0
  have hdiff : γ.real (Set.Iio 0) = γ.real (Set.Iic 0) := by
    rw [measureReal_def, measureReal_def, show Set.Iio (0 : ℝ) = Set.Iic 0 \ {(0 : ℝ)} from by
        ext x; simp [lt_iff_le_and_ne], measure_sdiff_null hnull]
  have hcompl : γ.real (Set.Iic 0) = 1 - γ.real (Set.Ioi 0) := by
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  linarith

/-- Correlated bivariate Gaussian witness: `cov[1_{0 < Z₁}, 1_{0 < Z₁ + Z₂}] = 1 / 8 > 0` and the
exact Fourier bound `abs_cov_indicator_gt_le_of_integrable` holds nontrivially. -/
theorem cov_indicator_gt_gaussian_correlated_pos :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    cov[Set.indicator {p : ℝ × ℝ | 0 < p.1} 1,
        Set.indicator {p : ℝ × ℝ | 0 < p.1 + p.2} 1; P] = 1 / 8 ∧
      0 < cov[Set.indicator {p : ℝ × ℝ | 0 < p.1} 1,
          Set.indicator {p : ℝ × ℝ | 0 < p.1 + p.2} 1; P] ∧
      |cov[Set.indicator {p : ℝ × ℝ | 0 < p.1} 1,
          Set.indicator {p : ℝ × ℝ | 0 < p.1 + p.2} 1; P]| ≤
        (4 * Real.pi ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
          ‖charFunDiff P Prod.fst (fun q : ℝ × ℝ ↦ q.1 + q.2) p.1 p.2‖ / |p.1 * p.2| := by
  let γ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := γ.prod γ
  have hγ_pos : γ.real (Set.Ioi 0) = 1 / 2 := gaussianReal_zero_Ioi_real one_ne_zero
  have hγ_neg : γ.real (Set.Iio 0) = 1 / 2 := by
    have hmap : (γ.map Neg.neg).real (Set.Ioi 0) = γ.real (Set.Iio 0) := by
      rw [MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1; ext x; simp
    rw [← hmap, show γ.map Neg.neg = γ by simpa using gaussianReal_map_neg (μ := 0) (v := 1),
      hγ_pos]
  have hP_pos_fst : P.real {p : ℝ × ℝ | 0 < p.1} = 1 / 2 := by
    rw [show {p : ℝ × ℝ | 0 < p.1} = Set.Ioi 0 ×ˢ Set.univ from by ext p; simp,
      measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, hγ_pos]
  have hind : Prod.fst ⟂ᵢ[P] Prod.snd :=
    indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable
  have hlaw1 : HasLaw Prod.fst γ P :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod]; simp [γ]⟩
  have hlaw2 : HasLaw Prod.snd γ P :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod]; simp [γ]⟩
  have hmap_sum : P.map (fun p : ℝ × ℝ ↦ p.1 + p.2) = gaussianReal 0 2 := by
    change P.map (Prod.fst + Prod.snd) = gaussianReal 0 2
    simpa [show (0 : ℝ) + 0 = 0 by norm_num, show (1 : NNReal) + 1 = 2 by norm_num] using
      gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2
  have hm_add : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := by fun_prop
  have hP_pos_sum : P.real {p : ℝ × ℝ | 0 < p.1 + p.2} = 1 / 2 := by
    rw [show {p : ℝ × ℝ | 0 < p.1 + p.2} = (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Ioi 0 from rfl,
      ← MeasureTheory.map_measureReal_apply hm_add measurableSet_Ioi, hmap_sum,
      gaussianReal_zero_Ioi_real (by norm_num)]
  have hm_sum_zero : P {p : ℝ × ℝ | p.1 + p.2 = 0} = 0 := by
    rw [show {p : ℝ × ℝ | p.1 + p.2 = 0} = (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {(0 : ℝ)} from rfl,
      ← Measure.map_apply hm_add (measurableSet_singleton 0), hmap_sum]
    exact (nullSingletonClass_gaussianReal (μ := 0) (by norm_num)).measure_singleton 0
  have hm_snd_zero : P {p : ℝ × ℝ | p.2 = 0} = 0 := by
    rw [show {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} from by ext p; simp, Measure.prod_prod,
      (nullSingletonClass_gaussianReal (μ := 0) one_ne_zero).measure_singleton 0, mul_zero]
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, -p.1)
  have hP_map_T : P.map T = P := by
    have h1 : (γ.prod γ).map (Prod.map Neg.neg Neg.neg) = γ.prod γ := by
      rw [← Measure.map_prod_map γ γ measurable_neg measurable_neg,
        show γ.map Neg.neg = γ by simpa using gaussianReal_map_neg (μ := 0) (v := 1)]
    rw [show P = γ.prod γ from rfl,
      show T = Prod.swap ∘ Prod.map Neg.neg Neg.neg from by ext p <;> rfl,
      ← Measure.map_map measurable_swap (measurable_neg.prodMap measurable_neg),
      h1, Measure.prod_swap]
  let W₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0 ∧ 0 < p.1 + p.2}
  let W₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0 ∧ p.1 + p.2 < 0}
  have hm_W₁ : MeasurableSet W₁ := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const hm_add))
  have hm_W₂ : MeasurableSet W₂ := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt hm_add measurable_const))
  have hW_eq : P.real W₂ = P.real W₁ := by
    rw [show W₁ = T ⁻¹' W₂ from by
        ext p; simp only [T, W₁, W₂, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩,
      ← MeasureTheory.map_measureReal_apply (by fun_prop : Measurable T) hm_W₂, hP_map_T]
  have hW₁_val : P.real W₁ = 1 / 8 := by
    have hdisj : Disjoint W₁ W₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [W₁, W₂, Set.mem_ofPred_eq] at h1 h2; linarith [h1.2.2, h2.2.2]
    have hunion : W₁ ∪ W₂ = (Set.Ioi 0 ×ˢ Set.Iio 0) \ {p : ℝ × ℝ | p.1 + p.2 = 0} := by
      ext p; simp only [W₁, W₂, Set.mem_union, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioi,
        Set.mem_Iio, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.elim (fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, by linarith⟩)
          (fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, by linarith⟩),
        fun ⟨⟨a, b⟩, c⟩ ↦ (lt_or_gt_of_ne c).elim (fun h ↦ Or.inr ⟨a, b, h⟩)
          (fun h ↦ Or.inl ⟨a, b, h⟩)⟩
    have hbox : P.real (Set.Ioi 0 ×ˢ Set.Iio 0) = 1 / 4 := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hγ_pos, hγ_neg]; norm_num
    have hsdiff : P (W₁ ∪ W₂) = P (Set.Ioi 0 ×ˢ Set.Iio 0) := by
      rw [hunion]; exact measure_sdiff_null hm_sum_zero
    have hsum : P.real W₁ + P.real W₂ = P.real (W₁ ∪ W₂) := (measureReal_union hdisj hm_W₂).symm
    have hsum2 : P.real (W₁ ∪ W₂) = P.real (Set.Ioi 0 ×ˢ Set.Iio 0) := by
      simp only [measureReal_def, hsdiff]
    linarith
  have hm_fst : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hm_sum : MeasurableSet {p : ℝ × ℝ | 0 < p.1 + p.2} :=
    measurableSet_lt measurable_const hm_add
  have hjoint_val : P.real {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} = 3 / 8 := by
    have hpos_box : P.real (Set.Ioi 0 ×ˢ Set.Ioi 0) = 1 / 4 := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, hγ_pos]
      norm_num
    have hdisj : Disjoint (Set.Ioi 0 ×ˢ Set.Ioi 0) W₁ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [W₁, Set.mem_prod, Set.mem_Ioi, Set.mem_ofPred_eq] at h1 h2; linarith [h1.2, h2.2.1]
    have hunion_eq : P ((Set.Ioi 0 ×ˢ Set.Ioi 0) ∪ W₁) =
        P {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} := Eq.symm <| measure_congr <|
      ae_eq_set.mpr ⟨measure_mono_null (fun p hp ↦ by
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
            Set.mem_Ioi, W₁, not_or, not_and, not_lt] at hp ⊢
          rcases lt_trichotomy p.2 0 with h | h | h
          · exact absurd h (fun hneg ↦ (hp.2.2 hp.1.1 hneg).not_gt hp.1.2)
          · exact h
          · exact absurd h (fun hpos ↦ (hp.2.1 hp.1.1).not_gt hpos)) hm_snd_zero,
        measure_mono_null (fun p hp ↦ by
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hp
          rcases hp.1 with h | ⟨h1, _, h3⟩
          · simp only [Set.mem_prod, Set.mem_Ioi] at h; exact absurd ⟨h.1, by linarith⟩ hp.2
          · exact absurd ⟨h1, h3⟩ hp.2) measure_empty⟩
    rw [show P.real {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} =
        P.real (Set.Ioi 0 ×ˢ Set.Ioi 0) + P.real W₁ from by
      rw [← measureReal_union hdisj hm_W₁, measureReal_def, measureReal_def, hunion_eq]]
    linarith
  have hcov_eq : cov[Set.indicator {p : ℝ × ℝ | 0 < p.1} 1,
      Set.indicator {p : ℝ × ℝ | 0 < p.1 + p.2} 1; P] = 1 / 8 := by
    have hm1 : P[Set.indicator {p : ℝ × ℝ | 0 < p.1} (1 : (ℝ × ℝ) → ℝ) *
        Set.indicator {p : ℝ × ℝ | 0 < p.1 + p.2} (1 : (ℝ × ℝ) → ℝ)] =
        P.real {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.1 + p.2} := by
      rw [show (Set.indicator {p : ℝ × ℝ | 0 < p.1} (1 : (ℝ × ℝ) → ℝ) *
          Set.indicator {p : ℝ × ℝ | 0 < p.1 + p.2} (1 : (ℝ × ℝ) → ℝ)) =
          Set.indicator ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.1 + p.2}) 1 from by
        ext p; by_cases h1 : 0 < p.1 <;> by_cases h2 : 0 < p.1 + p.2 <;> simp [h1, h2],
        integral_indicator_one (hm_fst.inter hm_sum)]; rfl
    rw [covariance_eq_sub (memLp_indicator_gt measurable_fst 0) (memLp_indicator_gt hm_add 0),
      show Set.indicator {ω : ℝ × ℝ | 0 < Prod.fst ω} (1 : (ℝ × ℝ) → ℝ) =
        Set.indicator {p : ℝ × ℝ | 0 < p.1} 1 from rfl,
      hm1, integral_indicator_one hm_fst, integral_indicator_one hm_sum,
      hP_pos_fst, hP_pos_sum, hjoint_val]
    norm_num
  exact ⟨hcov_eq, by linarith, abs_cov_indicator_gt_le_of_integrable measurable_fst
    (measurable_fst.add measurable_snd) integrable_gaussian_correlated_charFunDiff_div 0 0⟩

/-- Exact `charFunDiff` for identical Rademacher random variables `X = Y = id`. -/
theorem rademacher_self_charFunDiff_eq (s₁ s₂ : ℝ) :
    charFunDiff TauCeti.Probability.rademacherMeasure id id s₁ s₂ =
      ((-(Real.sin s₁ * Real.sin s₂) : ℝ) : ℂ) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hcf (s : ℝ) : ∫ x : ℝ, Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) ∂P =
      ((Real.cos s : ℝ) : ℂ) := by
    rw [show (∫ x : ℝ, Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) ∂P) = charFun P s from by
      rw [charFun_apply_real]; congr 1; ext x; congr 1; push_cast; ring]
    exact TauCeti.Probability.charFun_rademacherMeasure s
  rw [charFunDiff_def]
  change (∫ x : ℝ, Complex.exp (Complex.I * ((s₁ * x + s₂ * x : ℝ) : ℂ)) ∂P) -
      (∫ x : ℝ, Complex.exp (Complex.I * ((s₁ * x : ℝ) : ℂ)) ∂P) *
        (∫ x : ℝ, Complex.exp (Complex.I * ((s₂ * x : ℝ) : ℂ)) ∂P) = _
  rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * ((s₁ * x + s₂ * x : ℝ) : ℂ))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (((s₁ + s₂) * x : ℝ) : ℂ)) from by
    ext x; congr 2; push_cast; ring,
    hcf (s₁ + s₂), hcf s₁, hcf s₂, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Real.cos_add]
  congr 1; ring

private lemma abs_sin_add_nat_mul_pi (t : ℝ) (k : ℕ) :
    |Real.sin (t + (k : ℝ) * Real.pi)| = |Real.sin t| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, abs_neg, ih]

private lemma not_integrable_abs_sin_div : ¬ Integrable (fun s : ℝ ↦ |Real.sin s / s|) volume := by
  intro hint
  let g : ℝ → ℝ := fun s ↦ |Real.sin s / s|
  let I : ℕ → Set ℝ := fun k ↦
    Set.Ioc ((k : ℝ) * Real.pi + Real.pi / 6) ((k : ℝ) * Real.pi + Real.pi / 2)
  have hI_disj_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Disjoint (I k₁) (I k₂) := fun {k₁ k₂} hlt ↦
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
      have hk : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
      have hpi := Real.pi_pos; nlinarith [hs1.2, hs2.1]
  have hI_disj : (Set.univ : Set ℕ).PairwiseDisjoint I := fun k₁ _ k₂ _ hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ hI_disj_lt h) (fun h ↦ (hI_disj_lt h).symm)
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (6 : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹ ≤ ∫ s : ℝ, g s := by
    intro N
    have hterm (k : ℕ) : (6 : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹ ≤ ∫ s in I k, g s := by
      rw [show (6 : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹ =
          ∫ _ in I k, ((2 * Real.pi)⁻¹ * (k + 1 : ℝ)⁻¹ : ℝ) from by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          show (k : ℝ) * Real.pi + Real.pi / 2 - ((k : ℝ) * Real.pi + Real.pi / 6) =
            Real.pi / 3 by ring,
          ENNReal.toReal_ofReal (by positivity [Real.pi_pos])]
        field_simp [Real.pi_ne_zero]; ring]
      refine setIntegral_mono_on (integrableOn_const (hs := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) hint.integrableOn
        measurableSet_Ioc fun s hs ↦ ?_
      have hpi := Real.pi_pos
      have hs_pos : 0 < s := by have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [hs.1]
      have hs_le : s ≤ ((k : ℝ) + 1) * Real.pi := by nlinarith [hs.2]
      let t : ℝ := s - (k : ℝ) * Real.pi
      have hsin_ge : 1 / 2 ≤ |Real.sin s| := by
        rw [show s = t + (k : ℝ) * Real.pi by dsimp [t]; ring, abs_sin_add_nat_mul_pi]
        have hmono : Real.sin (Real.pi / 6) ≤ Real.sin t := Real.monotoneOn_sin
          ⟨by linarith, by linarith⟩ ⟨by dsimp [t]; linarith [hs.1], by dsimp [t]; linarith [hs.2]⟩
          (by dsimp [t]; linarith [hs.1])
        rw [Real.sin_pi_div_six] at hmono; exact hmono.trans (le_abs_self _)
      dsimp only [g]; rw [abs_div, abs_of_pos hs_pos]
      exact (show (2 * Real.pi)⁻¹ * (k + 1 : ℝ)⁻¹ = (1 / 2) / (((k : ℝ) + 1) * Real.pi) by
        field_simp [Real.pi_ne_zero]).trans_le (div_le_div₀ (by positivity) hsin_ge hs_pos hs_le)
    calc ∑ k ∈ Finset.range N, (6 : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.range N, ∫ s in I k, g s := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∫ s in ⋃ k ∈ Finset.range N, I k, g s := by
          rw [← integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
            (hI_disj.subset (Set.subset_univ _)) (fun _ _ ↦ hint.integrableOn)]
      _ ≤ ∫ s : ℝ, g s := setIntegral_le_integral hint (.of_forall fun _ ↦ abs_nonneg _)
  have hsab : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      summable_of_sum_range_le (c := 6 * ∫ s : ℝ, g s) (fun _ ↦ by positivity) fun N ↦ by
        have h := hsum_le N; rw [← Finset.mul_sum] at h; linarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hsab)

/-- Discrete Rademacher sharpness witness: when `X = Y = id` under
`TauCeti.Probability.rademacherMeasure`, `‖charFunDiff‖ / |s₁ * s₂|` fails to be integrable on
`ℝ × ℝ`. -/
theorem not_integrable_rademacher_self_charFunDiff_div :
    ¬ Integrable (fun p : ℝ × ℝ ↦
      ‖charFunDiff TauCeti.Probability.rademacherMeasure id id p.1 p.2‖ / |p.1 * p.2|) := by
  intro hint
  rw [show (fun p : ℝ × ℝ ↦
        ‖charFunDiff TauCeti.Probability.rademacherMeasure id id p.1 p.2‖ / |p.1 * p.2|) =
      fun p : ℝ × ℝ ↦ |Real.sin p.1 / p.1| * |Real.sin p.2 / p.2| from by
    ext p; rw [rademacher_self_charFunDiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_mul, abs_div, abs_div, div_mul_div_comm]] at hint
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |Real.sin p.1 / p.1| * |Real.sin p.2 / p.2|)
      (volume.prod volume) := hint
  have hslice := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.1
  have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun y : ℝ ↦ |Real.sin x / x| * |Real.sin y / y|) volume := by
    by_contra hnone; push Not at hnone; rw [ae_iff] at hslice
    have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; simp
    exact hpos.ne' (measure_mono_null (fun x hx ↦ hnone x hx) hslice)
  obtain ⟨x, hx, hxint⟩ := hex
  have hgx_pos : 0 < |Real.sin x / x| := abs_pos.mpr (div_pos
    (Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (by linarith [Real.two_le_pi])⟩) hx.1).ne'
  refine not_integrable_abs_sin_div ((hxint.const_mul (|Real.sin x / x|)⁻¹).congr
    (.of_forall fun y ↦ ?_))
  dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hgx_pos.ne', one_mul]

/-- Positive level-set covariance for the discrete Rademacher `X = Y = id` witness at threshold
`0`: `cov[1_{0 < X}, 1_{0 < X}; rademacherMeasure] = 1 / 4 > 0`. -/
theorem cov_indicator_gt_rademacher_self_pos :
    cov[Set.indicator {x : ℝ | 0 < x} 1, Set.indicator {x : ℝ | 0 < x} 1;
        TauCeti.Probability.rademacherMeasure] = 1 / 4 ∧
      0 < cov[Set.indicator {x : ℝ | 0 < x} 1, Set.indicator {x : ℝ | 0 < x} 1;
        TauCeti.Probability.rademacherMeasure] := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hcov : cov[Set.indicator {x : ℝ | 0 < x} 1, Set.indicator {x : ℝ | 0 < x} 1; P] = 1 / 4 := by
    change cov[Set.indicator {x : ℝ | 0 < id x} 1, Set.indicator {x : ℝ | 0 < id x} 1; P] = 1 / 4
    rw [covariance_eq_sub (memLp_indicator_gt measurable_id 0) (memLp_indicator_gt measurable_id 0),
      show (Set.indicator {x : ℝ | 0 < id x} (1 : ℝ → ℝ) *
        Set.indicator {x : ℝ | 0 < id x} (1 : ℝ → ℝ)) = Set.indicator {x : ℝ | 0 < id x} 1 from by
        ext x; by_cases hx : 0 < x <;> simp [hx],
      show ∫ x : ℝ, Set.indicator {x : ℝ | 0 < id x} (1 : ℝ → ℝ) x ∂P = 1 / 2 from by
        rw [TauCeti.Probability.integral_rademacherMeasure]; simp]
    norm_num
  exact ⟨hcov, by linarith⟩

end Witnesses

end ProbabilityTheory
