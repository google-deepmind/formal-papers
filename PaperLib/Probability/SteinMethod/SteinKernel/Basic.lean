module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Univariate Stein Kernels and Covariance Integration by Parts

Foundational theory of the univariate Stein tail integral and Stein kernel of a real Lebesgue
probability density `p : ℝ → ℝ`:

1. **Definitions & basic API**: `steinTailIntegral`, `steinKernel`, linearity, complementary
   lower-tail identity, limits at `±∞`, global continuity, differentiability at continuity points,
   and Borel measurability.
2. **Covariance integration-by-parts formula**: unconditional improper-integral limit over
   `atBot ×ˢ atTop`, Bochner-integral covariance identity (both globally and on open support
   intervals), automatic integrability under finite weighted first moments (including `β = id`
   with finite second moment), and a standard Cauchy sharpness counterexample showing the Bochner
   integrability hypothesis cannot be dropped.
3. **Stein kernel properties**: universal nonnegativity, strict positivity under positive tails,
   Stein integration by parts, variance identity, Pearson-class ODE identification, Gaussian
   evaluation (`gaussianPDFReal m v`), affine equivariance, and Gaussian non-vacuity witnesses.

## Main declarations

* `ProbabilityTheory.steinTailIntegral`, `ProbabilityTheory.steinKernel`
* `ProbabilityTheory.tendsto_intervalIntegral_deriv_mul_steinTailIntegral`,
  `ProbabilityTheory.integral_deriv_mul_steinTailIntegral_eq_cov`,
  `ProbabilityTheory.integral_deriv_mul_steinTailIntegral_eq_on`,
  `ProbabilityTheory.integrable_deriv_mul_steinTailIntegral_of_bdd_deriv`,
  `ProbabilityTheory.exists_not_integrable_deriv_mul_steinTailIntegral_cauchy`
* `ProbabilityTheory.steinTailIntegral_id_nonneg`, `ProbabilityTheory.steinKernel_nonneg`,
  `ProbabilityTheory.steinKernel_pos_of_pos_tails`,
  `ProbabilityTheory.integral_deriv_mul_steinKernel_mul_eq`,
  `ProbabilityTheory.integral_steinKernel_mul_eq_variance`,
  `ProbabilityTheory.steinKernel_eq_of_hasDerivAt_mul`,
  `ProbabilityTheory.steinKernel_gaussianPDFReal`, `ProbabilityTheory.steinKernel_affine`
* `ProbabilityTheory.steinKernel_gaussianPDFReal_zero_one_witness`,
  `ProbabilityTheory.steinKernel_gaussianPDFReal_affine_witness`

## References

* Nguyen Tien Dung, *Rates of Fisher information convergence in the central limit theorem for
  nonlinear statistics*, arXiv:2205.14446 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal Interval NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definitions and Basic API -/

section Definitions

/-- The Stein tail integral `T_p(β)(x) = ∫ y in Ioi x, (β y - ∫ u, β u * p u) * p y`. -/
def steinTailIntegral (p β : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi x, (β y - ∫ u, β u * p u) * p y

/-- The univariate Stein kernel `τ_p(x) = T_p(id)(x) / p x`, guarded by `0` where `p x = 0`. -/
def steinKernel (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  steinTailIntegral p id x / p x

/-- Definitional equation for `steinTailIntegral`. -/
lemma steinTailIntegral_def (p β : ℝ → ℝ) (x : ℝ) :
    steinTailIntegral p β x = ∫ y in Ioi x, (β y - ∫ u, β u * p u) * p y := rfl

/-- Definitional equation for `steinKernel`. -/
lemma steinKernel_def (p : ℝ → ℝ) (x : ℝ) :
    steinKernel p x = steinTailIntegral p id x / p x := rfl

@[simp]
theorem steinTailIntegral_zero (p : ℝ → ℝ) : steinTailIntegral p 0 = 0 := by
  ext x; simp [steinTailIntegral_def]

@[simp]
theorem steinTailIntegral_zero_left (β : ℝ → ℝ) : steinTailIntegral 0 β = 0 := by
  ext x; simp [steinTailIntegral_def]

@[simp]
theorem steinKernel_zero : steinKernel 0 = 0 := by
  ext x; simp [steinKernel_def]

@[simp]
theorem steinTailIntegral_const {p : ℝ → ℝ} (hp1 : ∫ u, p u = 1) (c : ℝ) :
    steinTailIntegral p (fun _ ↦ c) = 0 := by
  funext x
  have hmean : (∫ u, c * p u) = c := by rw [integral_const_mul, hp1, mul_one]
  simp [steinTailIntegral_def, hmean]

/-- Multiplying `β` by a scalar scales `steinTailIntegral p β` by the same scalar. -/
theorem steinTailIntegral_const_mul (p : ℝ → ℝ) (c : ℝ) (β : ℝ → ℝ) (x : ℝ) :
    steinTailIntegral p (fun y ↦ c * β y) x = c * steinTailIntegral p β x := by
  simp only [steinTailIntegral_def]
  have hmean : (∫ u, (c * β u) * p u) = c * ∫ u, β u * p u := by
    rw [← integral_const_mul]; congr 1; ext u; ring
  rw [hmean, show (fun y ↦ (c * β y - c * ∫ u, β u * p u) * p y) =
      fun y ↦ c * ((β y - ∫ u, β u * p u) * p y) by ext y; ring, integral_const_mul]

/-- Negating `β` negates `steinTailIntegral p β`. -/
theorem steinTailIntegral_neg (p β : ℝ → ℝ) (x : ℝ) :
    steinTailIntegral p (fun y ↦ -β y) x = -steinTailIntegral p β x := by
  simpa [neg_one_mul] using steinTailIntegral_const_mul p (-1) β x

private lemma integrable_centered_mul {p β : ℝ → ℝ} (hp : Integrable p volume)
    (hβ : Integrable (fun u ↦ β u * p u) volume) :
    Integrable (fun y ↦ (β y - ∫ u, β u * p u) * p y) volume := by
  rw [show (fun y ↦ (β y - ∫ u, β u * p u) * p y) =
    fun y ↦ β y * p y - (∫ u, β u * p u) * p y by ext y; ring]
  exact hβ.sub (hp.const_mul _)

private lemma integral_centered_mul_eq_zero {p β : ℝ → ℝ} (hp : Integrable p volume)
    (hp1 : ∫ u, p u = 1) (hβ : Integrable (fun u ↦ β u * p u) volume) :
    ∫ y, (β y - ∫ u, β u * p u) * p y = 0 := by
  rw [show (fun y ↦ (β y - ∫ u, β u * p u) * p y) =
      fun y ↦ β y * p y - (∫ u, β u * p u) * p y by ext y; ring,
    integral_sub hβ (hp.const_mul _), integral_const_mul, hp1, mul_one, sub_self]

/-- `steinTailIntegral p` is additive on functions integrable against `p`. -/
theorem steinTailIntegral_add {p β₁ β₂ : ℝ → ℝ} (hp : Integrable p volume)
    (h₁ : Integrable (fun u ↦ β₁ u * p u) volume)
    (h₂ : Integrable (fun u ↦ β₂ u * p u) volume) (x : ℝ) :
    steinTailIntegral p (fun y ↦ β₁ y + β₂ y) x =
      steinTailIntegral p β₁ x + steinTailIntegral p β₂ x := by
  have hmean : ∫ u, (β₁ u + β₂ u) * p u = (∫ u, β₁ u * p u) + ∫ u, β₂ u * p u := by
    rw [← integral_add h₁ h₂]; congr 1; ext u; ring
  simp only [steinTailIntegral_def, hmean]
  rw [← integral_add ((integrable_centered_mul hp h₁).integrableOn)
    ((integrable_centered_mul hp h₂).integrableOn)]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring

/-- `steinTailIntegral p` commutes with subtraction on functions integrable against `p`. -/
theorem steinTailIntegral_sub {p β₁ β₂ : ℝ → ℝ} (hp : Integrable p volume)
    (h₁ : Integrable (fun u ↦ β₁ u * p u) volume)
    (h₂ : Integrable (fun u ↦ β₂ u * p u) volume) (x : ℝ) :
    steinTailIntegral p (fun y ↦ β₁ y - β₂ y) x =
      steinTailIntegral p β₁ x - steinTailIntegral p β₂ x := by
  have h₂' : Integrable (fun u ↦ (-β₂ u) * p u) volume := by simpa [neg_mul] using h₂.neg
  simpa [sub_eq_add_neg, steinTailIntegral_neg] using steinTailIntegral_add hp h₁ h₂' x

/-- Complementary lower-tail representation of `steinTailIntegral`. -/
theorem steinTailIntegral_eq_neg_Iic {p β : ℝ → ℝ} (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume) (x : ℝ) :
    steinTailIntegral p β x = -∫ y in Iic x, (β y - ∫ u, β u * p u) * p y := by
  have hsum := integral_add_compl (s := Ioi x) measurableSet_Ioi (integrable_centered_mul hp hβ)
  rw [compl_Ioi, integral_centered_mul_eq_zero hp hp1 hβ] at hsum
  rw [steinTailIntegral_def]; linarith

/-- As `x → +∞`, `steinTailIntegral p β x → 0`. -/
theorem tendsto_steinTailIntegral_atTop {p β : ℝ → ℝ} (hp : Integrable p volume)
    (hβ : Integrable (fun u ↦ β u * p u) volume) :
    Tendsto (steinTailIntegral p β) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  have heq : steinTailIntegral p β = fun x ↦ ∫ y, (Ioi x).indicator f y := by
    ext x; rw [steinTailIntegral_def, integral_indicator measurableSet_Ioi]
  rw [heq, ← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (.of_forall fun x ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun x ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
  filter_upwards with y
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop y).mono fun x hx ↦ ?_)
  dsimp only; rw [Set.indicator_of_notMem (by simp [hx])]

/-- As `x → -∞`, `steinTailIntegral p β x → 0`. -/
theorem tendsto_steinTailIntegral_atBot {p β : ℝ → ℝ} (hp : Integrable p volume)
    (hp1 : ∫ u, p u = 1) (hβ : Integrable (fun u ↦ β u * p u) volume) :
    Tendsto (steinTailIntegral p β) atBot (𝓝 0) := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  have heq : steinTailIntegral p β = fun x ↦ -∫ y, (Iic x).indicator f y := by
    ext x; rw [steinTailIntegral_eq_neg_Iic hp hp1 hβ, integral_indicator measurableSet_Iic]
  rw [heq, ← neg_zero]
  refine Tendsto.neg ?_
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (.of_forall fun x ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (.of_forall fun x ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
  filter_upwards with y
  refine tendsto_const_nhds.congr' ((eventually_lt_atBot y).mono fun x hx ↦ ?_)
  dsimp only; rw [Set.indicator_of_notMem (by simp [hx])]

/-- `steinTailIntegral p β` is everywhere continuous on `ℝ` whenever `p` and `β * p` are
integrable. -/
theorem continuous_steinTailIntegral {p β : ℝ → ℝ} (hp : Integrable p volume)
    (hβ : Integrable (fun u ↦ β u * p u) volume) :
    Continuous (steinTailIntegral p β) := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  have heq : steinTailIntegral p β = fun x ↦ ∫ y, (Ioi x).indicator f y := by
    ext x; rw [steinTailIntegral_def, integral_indicator measurableSet_Ioi]
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    (.of_forall fun x ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun x ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₀)] with y (hy : y ≠ x₀)
  rcases lt_or_gt_of_ne hy with hyx | hxy
  · refine tendsto_const_nhds.congr' (Eventually.mono (Ioi_mem_nhds hyx) fun x hx ↦ ?_)
    dsimp only; rw [Set.indicator_of_notMem (by simp [hyx.le]),
      Set.indicator_of_notMem (by simp [(mem_Ioi.mp hx).le])]
  · refine tendsto_const_nhds.congr' (Eventually.mono (Iio_mem_nhds hxy) fun x hx ↦ ?_)
    dsimp only; rw [Set.indicator_of_mem (mem_Ioi.mpr hx), Set.indicator_of_mem (mem_Ioi.mpr hxy)]

/-- At any continuity point of `β * p` and `p`, `steinTailIntegral p β` is differentiable with
derivative `-(β x - ∫ u, β u * p u) * p x`. -/
theorem hasDerivAt_steinTailIntegral {p β : ℝ → ℝ} (hp : Integrable p volume)
    (hβ : Integrable (fun u ↦ β u * p u) volume) {x : ℝ}
    (hcont_βp : ContinuousAt (fun y ↦ β y * p y) x) (hcont_p : ContinuousAt p x) :
    HasDerivAt (steinTailIntegral p β) (-(β x - ∫ u, β u * p u) * p x) x := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  have hcont_f : ContinuousAt f x := by
    rw [show f = fun y ↦ β y * p y - (∫ u, β u * p u) * p y by ext y; ring]
    exact hcont_βp.sub (continuousAt_const.mul hcont_p)
  have hd := (hf.integrableOn (s := Ioi (x - 1))).hasDerivAt_integral_Ioi hcont_f (sub_one_lt x)
  exact (hd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by simp [f]; ring)

/-- `steinTailIntegral p β` is Borel measurable whenever `p` and `β` are Borel measurable. -/
@[fun_prop]
theorem measurable_steinTailIntegral {p β : ℝ → ℝ} (hp : Measurable p) (hβ : Measurable β) :
    Measurable (steinTailIntegral p β) := by
  rw [show steinTailIntegral p β =
      fun x ↦ ∫ y, if x < y then (β y - ∫ u, β u * p u) * p y else 0 from
    funext fun x ↦ by rw [steinTailIntegral_def, ← integral_indicator measurableSet_Ioi]; rfl]
  have hm : Measurable (fun q : ℝ × ℝ ↦
      if q.1 < q.2 then (β q.2 - ∫ u, β u * p u) * p q.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((hβ.comp measurable_snd).sub measurable_const).mul (hp.comp measurable_snd))
      measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- `steinKernel p` is Borel measurable whenever `p` is Borel measurable. -/
@[fun_prop]
theorem measurable_steinKernel {p : ℝ → ℝ} (hp : Measurable p) : Measurable (steinKernel p) :=
  (measurable_steinTailIntegral hp measurable_id).div hp

end Definitions

/-! ### 2. Covariance Integration-by-Parts Identity and Automatic Integrability -/

section CovarianceIBP

private lemma intervalIntegral_deriv_mul_steinTailIntegral_eq {p β α : ℝ → ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume) {a b : ℝ} (hab : a ≤ b)
    (hα_diff : ∀ x ∈ Icc a b, DifferentiableAt ℝ α x)
    (hα'_cont : ContinuousOn (deriv α) (Icc a b)) :
    ∫ x in a..b, deriv α x * steinTailIntegral p β x =
      ∫ y, (β y - ∫ u, β u * p u) * p y * α (min (max y a) b) := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hα'_cont
  have hK0 : 0 ≤ K := (norm_nonneg (deriv α a)).trans (hK a ⟨le_rfl, hab⟩)
  let g : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then deriv α q.1 * f q.2 else 0
  have hg_aem : AEStronglyMeasurable g ((volume.restrict (Ioc a b)).prod volume) := by
    have hprod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ deriv α q.1 * f q.2)
        ((volume.restrict (Ioc a b)).prod volume) :=
      (((hα'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact (hprod.indicator (measurableSet_lt measurable_fst measurable_snd)).congr
      (ae_of_all _ fun q ↦ by simp [g, Set.indicator_apply])
  have hg_int : Integrable g ((volume.restrict (Ioc a b)).prod volume) := by
    refine (integrable_prod_iff hg_aem).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      have hg_x : AEStronglyMeasurable (fun y ↦ g (x, y)) volume :=
        ((hf.aestronglyMeasurable.const_mul (deriv α x)).indicator
          (measurableSet_Ioi (a := x))).congr (ae_of_all _ fun y ↦ by
            change (Ioi x).indicator (fun z ↦ deriv α x * f z) y = g (x, y)
            simp [g, Set.indicator_apply])
      refine (hf.const_mul (deriv α x)).mono hg_x (ae_of_all _ fun y ↦ ?_)
      simp only [g]; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · have hdom : Integrable (fun _ : ℝ ↦ K * ∫ y, ‖f y‖) (volume.restrict (Ioc a b)) :=
        integrableOn_const (by simp)
      refine hdom.mono' hg_aem.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hf.norm.const_mul K) (ae_of_all _ fun y ↦ ?_)
      simp only [g]; split_ifs
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
      · rw [norm_zero]; exact mul_nonneg hK0 (norm_nonneg _)
  have hfub := (integral_prod_symm g hg_int).symm.trans (integral_prod g hg_int)
  have hlhs : ∫ x in a..b, deriv α x * steinTailIntegral p β x = ∫ x in Ioc a b, ∫ y, g (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp only [steinTailIntegral_def, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    congr 1; ext y; simp [g, Set.indicator_apply, f]
  have hrhs_inner (y : ℝ) : ∫ x in Ioc a b, g (x, y) = f y * (α (min (max y a) b) - α a) := by
    rw [show (fun x ↦ g (x, y)) = fun x ↦ f y * (Iio y).indicator (deriv α) x by
      ext x; simp only [g, Set.indicator_apply, mem_Iio]; split_ifs <;> ring, integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Ioc, Set.indicator_indicator,
      integral_indicator (measurableSet_Ioc.inter measurableSet_Iio)]
    have hae : (Ioc a b ∩ Iio y : Set ℝ) =ᵐ[volume] Ioc a (min b y) := by
      have heq : (Ioc a b ∩ Iic y : Set ℝ) = Ioc a (min b y) := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; tauto
      rw [← heq]; exact (Filter.EventuallyEqSet.rfl).inter (Iio_ae_eq_Iic (a := y))
    rw [setIntegral_congr_set hae]
    rcases le_or_gt y a with hya | hay
    · rw [Ioc_eq_empty (not_lt.mpr (min_le_of_right_le hya)), setIntegral_empty,
        max_eq_right hya, min_eq_left hab, sub_self]
    · have hsub : Icc a (min b y) ⊆ Icc a b := Icc_subset_Icc_right (min_le_left _ _)
      rw [← intervalIntegral.integral_of_le (le_min hab hay.le),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx ↦ (hα_diff x (hsub (by rwa [uIcc_of_le (le_min hab hay.le)] at hx))).hasDerivAt)
          ((hα'_cont.mono hsub).intervalIntegrable_of_Icc (le_min hab hay.le)),
        max_eq_left hay.le, min_comm b y]
  rw [hlhs, ← hfub]
  have hint_bnd : Integrable (fun y ↦ f y * α (min (max y a) b)) volume := by
    have hα_cont : ContinuousOn α (Icc a b) :=
      fun x hx ↦ (hα_diff x hx).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
    have hclamp : Continuous (fun y : ℝ ↦ min (max y a) b) :=
      (continuous_id.max continuous_const).min continuous_const
    have hmem : ∀ y, min (max y a) b ∈ Icc a b :=
      fun y ↦ ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
    exact (hf.bdd_mul (hα_cont.comp_continuous hclamp hmem).aestronglyMeasurable
      (ae_of_all _ fun y ↦ hM _ (hmem y))).congr (ae_of_all _ fun y ↦ mul_comm _ _)
  have hint_a : Integrable (fun y ↦ f y * α a) volume :=
    (hf.const_mul (α a)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [show (∫ y, ∫ x in Ioc a b, g (x, y)) = ∫ y, (f y * α (min (max y a) b) - f y * α a) from
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hrhs_inner y]; ring),
    integral_sub hint_bnd hint_a,
    show (fun y ↦ f y * α a) = fun y ↦ α a * f y from funext fun y ↦ mul_comm _ _,
    integral_const_mul, integral_centered_mul_eq_zero hp hp1 hβ, mul_zero, sub_zero]

/-- **Improper covariance integration by parts**: for `p` integrable with `∫ p = 1`, `β * p`
integrable, and bounded `C¹` `α`, the interval integrals `∫ x in a..b, deriv α x * T_p(β)(x)`
converge as `(a, b) → atBot ×ˢ atTop` to `∫ x, α x * (β x - μ_β) * p x`. -/
theorem tendsto_intervalIntegral_deriv_mul_steinTailIntegral_uncentered {p β α : ℝ → ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (hα : ContDiff ℝ 1 α) {M : ℝ} (hM : ∀ x, |α x| ≤ M) :
    Tendsto (fun ab : ℝ × ℝ ↦ ∫ x in ab.1..ab.2, deriv α x * steinTailIntegral p β x)
      (atBot ×ˢ atTop) (𝓝 (∫ x, α x * (β x - ∫ u, β u * p u) * p x)) := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  rw [show ∫ x, α x * (β x - ∫ u, β u * p u) * p x = ∫ y, f y * α y from
    integral_congr_ae (ae_of_all _ fun y ↦ by simp only [f]; ring)]
  have htend : Tendsto (fun ab : ℝ × ℝ ↦ ∫ y, f y * α (min (max y ab.1) ab.2))
      (atBot ×ˢ atTop) (𝓝 (∫ y, f y * α y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * ‖f y‖)
      (.of_forall fun ab ↦ hf.aestronglyMeasurable.mul (hα.continuous.comp
        ((continuous_id.max continuous_const).min continuous_const)).aestronglyMeasurable)
      (.of_forall fun ab ↦ ae_of_all _ fun y ↦ by
        simp_rw [norm_mul, Real.norm_eq_abs]; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)) (hf.norm.const_mul M) ?_
    filter_upwards with y
    refine tendsto_const_nhds.congr'
      (((eventually_le_atBot y).prod_mk (eventually_ge_atTop y)).mono fun ab ⟨h1, h2⟩ ↦ ?_)
    dsimp only; rw [max_eq_left h1, min_eq_left h2]
  refine htend.congr'
    ((((eventually_le_atBot (0 : ℝ)).prod_mk (eventually_ge_atTop (0 : ℝ))).mono
      fun _ ⟨h1, h2⟩ ↦ h1.trans h2).mono fun ab hab ↦ ?_)
  exact (intervalIntegral_deriv_mul_steinTailIntegral_eq hp hp1 hβ hab
    (fun x _ ↦ hα.differentiable one_ne_zero x) (hα.continuous_deriv le_rfl).continuousOn).symm

/-- **Improper covariance integration by parts (centered covariance form)**: as
`(a, b) → atBot ×ˢ atTop`, `∫ x in a..b, deriv α x * T_p(β)(x)` converges to
`∫ x, (α x - ∫ u, α u * p u) * (β x - ∫ u, β u * p u) * p x`. -/
theorem tendsto_intervalIntegral_deriv_mul_steinTailIntegral {p β α : ℝ → ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (hα : ContDiff ℝ 1 α) {M : ℝ} (hM : ∀ x, |α x| ≤ M) :
    Tendsto (fun ab : ℝ × ℝ ↦ ∫ x in ab.1..ab.2, deriv α x * steinTailIntegral p β x)
      (atBot ×ˢ atTop)
      (𝓝 (∫ x, (α x - ∫ u, α u * p u) * (β x - ∫ u, β u * p u) * p x)) := by
  have hα_int : Integrable (fun x ↦ α x * (β x - ∫ u, β u * p u) * p x) volume :=
    ((integrable_centered_mul hp hβ).bdd_mul hα.continuous.aestronglyMeasurable
      (ae_of_all _ hM)).congr (ae_of_all _ fun x ↦ by ring)
  have heq : ∫ x, (α x - ∫ u, α u * p u) * (β x - ∫ u, β u * p u) * p x =
      ∫ x, α x * (β x - ∫ u, β u * p u) * p x := by
    rw [show (fun x ↦ (α x - ∫ u, α u * p u) * (β x - ∫ u, β u * p u) * p x) =
        fun x ↦ α x * (β x - ∫ u, β u * p u) * p x -
          (∫ u, α u * p u) * ((β x - ∫ u, β u * p u) * p x) by ext x; ring,
      integral_sub hα_int ((integrable_centered_mul hp hβ).const_mul _),
      integral_const_mul, integral_centered_mul_eq_zero hp hp1 hβ, mul_zero, sub_zero]
  rw [heq]
  exact tendsto_intervalIntegral_deriv_mul_steinTailIntegral_uncentered hp hp1 hβ hα hM

/-- **Bochner covariance integration by parts**: when `deriv α * steinTailIntegral p β` is
integrable on `ℝ`, its Bochner integral equals `∫ x, α x * (β x - μ_β) * p x`. -/
theorem integral_deriv_mul_steinTailIntegral_eq {p β α : ℝ → ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (hα : ContDiff ℝ 1 α) {M : ℝ} (hM : ∀ x, |α x| ≤ M)
    (hint : Integrable (fun x ↦ deriv α x * steinTailIntegral p β x) volume) :
    ∫ x, deriv α x * steinTailIntegral p β x =
      ∫ x, α x * (β x - ∫ u, β u * p u) * p x :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_fst tendsto_snd)
    (tendsto_intervalIntegral_deriv_mul_steinTailIntegral_uncentered hp hp1 hβ hα hM)

/-- **Bochner covariance integration by parts (centered covariance form)**: when
`deriv α * steinTailIntegral p β` is integrable on `ℝ`, its Bochner integral equals
`∫ x, (α x - μ_α) * (β x - μ_β) * p x`. -/
theorem integral_deriv_mul_steinTailIntegral_eq_cov {p β α : ℝ → ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (hα : ContDiff ℝ 1 α) {M : ℝ} (hM : ∀ x, |α x| ≤ M)
    (hint : Integrable (fun x ↦ deriv α x * steinTailIntegral p β x) volume) :
    ∫ x, deriv α x * steinTailIntegral p β x =
      ∫ x, (α x - ∫ u, α u * p u) * (β x - ∫ u, β u * p u) * p x :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint tendsto_fst tendsto_snd)
    (tendsto_intervalIntegral_deriv_mul_steinTailIntegral hp hp1 hβ hα hM)

private lemma exists_lower_seq_of_open_ordConnected {I : Set ℝ} (hopen : IsOpen I)
    (hconn : Set.OrdConnected I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ a : ℕ → ℝ, (∀ m, a m ≤ x₀) ∧ (∀ m, a m ∈ I) ∧ ∀ x ∈ I, ∀ᶠ m in atTop, a m < x := by
  by_cases hbdd : BddBelow I
  · set L := sInf I
    have hL_lt : ∀ x ∈ I, L < x := fun x hx ↦ lt_of_le_of_ne (csInf_le hbdd hx) fun h ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen L (h ▸ hx)
      have hmem : L - δ / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show L - δ / 2 - L = -(δ / 2) by ring, abs_neg,
          abs_of_pos (by positivity)]; linarith)
      linarith [csInf_le hbdd hmem]
    have hle (m : ℕ) : L + (x₀ - L) / (m + 2 : ℝ) ≤ x₀ := by
      have : (x₀ - L) / (m + 2 : ℝ) ≤ x₀ - L :=
        div_le_self (sub_nonneg.mpr (hL_lt x₀ hx₀).le) (by linarith)
      linarith
    refine ⟨fun m ↦ L + (x₀ - L) / (m + 2 : ℝ), hle, fun m ↦ ?_, fun x hx ↦ ?_⟩
    · have hlt : L < L + (x₀ - L) / (m + 2 : ℝ) := by
        linarith [div_pos (sub_pos.mpr (hL_lt x₀ hx₀)) (by positivity : (0 : ℝ) < m + 2)]
      obtain ⟨y, hyI, hylt⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hlt
      exact hconn.out hyI hx₀ ⟨hylt.le, hle m⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt ((x₀ - L) / (x - L))
      filter_upwards [eventually_ge_atTop N] with m hm
      have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (x₀ - L) / (m + 2 : ℝ) < x - L := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 2)]
        have := (div_lt_iff₀ (sub_pos.mpr (hL_lt x hx))).mp (hN.trans_le hm')
        nlinarith [sub_pos.mpr (hL_lt x hx)]
      linarith
  · refine ⟨fun m ↦ x₀ - (m : ℝ), fun m ↦ sub_le_self x₀ (Nat.cast_nonneg m), fun m ↦ ?_,
      fun x _ ↦ ?_⟩
    · obtain ⟨y, hyI, hylt⟩ := not_bddBelow_iff.mp hbdd (x₀ - (m : ℝ))
      exact hconn.out hyI hx₀ ⟨hylt.le, sub_le_self x₀ (Nat.cast_nonneg m)⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (x₀ - x)
      filter_upwards [eventually_ge_atTop N] with m hm
      have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
      linarith

private lemma exists_exhausting_Icc_of_open_ordConnected {I : Set ℝ} (hopen : IsOpen I)
    (hconn : Set.OrdConnected I) (hne : I.Nonempty) :
    ∃ a b : ℕ → ℝ, (∀ m, a m ≤ b m) ∧ (∀ m, Icc (a m) (b m) ⊆ I) ∧
      (∀ x ∈ I, ∀ᶠ m in atTop, x ∈ Ioc (a m) (b m)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a, hax0, haI, ha_ev⟩ := exists_lower_seq_of_open_ordConnected hopen hconn hx₀
  have hneg_conn : Set.OrdConnected (Neg.neg ⁻¹' I) := ⟨fun _ hu _ hv _ hz ↦
    hconn.out hv hu ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  obtain ⟨c, hcx0, hcI, hc_ev⟩ := exists_lower_seq_of_open_ordConnected
    (hopen.preimage continuous_neg) hneg_conn (show -x₀ ∈ Neg.neg ⁻¹' I by simpa using hx₀)
  refine ⟨a, fun m ↦ -c m, fun m ↦ (hax0 m).trans (le_neg.mp (hcx0 m)),
    fun m ↦ hconn.out (haI m) (by simpa using hcI m), fun x hx ↦ ?_⟩
  filter_upwards [ha_ev x hx, hc_ev (-x) (by simpa using hx)] with m h1 h2
  exact ⟨h1, by linarith⟩

/-- **Bochner covariance integration by parts on an open support interval**: if `I` is an open
order-connected set with `p = 0` a.e. outside `I`, `α` is bounded `C¹` on `I`, `β * p` is
integrable, and `deriv α * steinTailIntegral p β` is integrable on `I`, then
`∫ x in I, deriv α x * steinTailIntegral p β x = ∫ x, α x * (β x - μ_β) * p x`. -/
theorem integral_deriv_mul_steinTailIntegral_eq_on {p β α : ℝ → ℝ} {I : Set ℝ}
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hI_open : IsOpen I) (hI_conn : Set.OrdConnected I)
    (hp_supp : ∀ᵐ y, y ∉ I → p y = 0)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (hα : ContDiffOn ℝ 1 α I) {M : ℝ} (hM : ∀ x ∈ I, |α x| ≤ M)
    (hint : IntegrableOn (fun x ↦ deriv α x * steinTailIntegral p β x) I volume) :
    ∫ x in I, deriv α x * steinTailIntegral p β x =
      ∫ x, α x * (β x - ∫ u, β u * p u) * p x := by
  have hI_ne : I.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hae0 : p =ᵐ[volume] fun _ ↦ (0 : ℝ) := hp_supp.mono fun y hy ↦ hy (by simp [hempty])
    have h0 : ∫ u, p u = 0 := by rw [integral_congr_ae hae0, integral_zero]
    linarith
  obtain ⟨a, b, hab, hsub, hev⟩ := exists_exhausting_Icc_of_open_ordConnected hI_open hI_conn hI_ne
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  have hα_diff : ∀ x ∈ I, DifferentiableAt ℝ α x := fun x hx ↦
    (hα.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds hx)
  have hα'_cont : ContinuousOn (deriv α) I :=
    ((contDiffOn_one_iff_derivWithin hI_open.uniqueDiffOn).mp hα).2.congr
      fun x hx ↦ (derivWithin_of_isOpen hI_open hx).symm
  have hstep (m : ℕ) : ∫ x in Ioc (a m) (b m), deriv α x * steinTailIntegral p β x =
      ∫ y, f y * α (min (max y (a m)) (b m)) := by
    rw [← intervalIntegral.integral_of_le (hab m)]
    exact intervalIntegral_deriv_mul_steinTailIntegral_eq hp hp1 hβ (hab m)
      (fun x hx ↦ hα_diff x (hsub m hx)) (hα'_cont.mono (hsub m))
  let h : ℝ → ℝ := fun x ↦ deriv α x * steinTailIntegral p β x
  have hlhs_tend : Tendsto (fun m : ℕ ↦ ∫ x in Ioc (a m) (b m), h x)
      atTop (𝓝 (∫ x in I, h x)) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    rw [← integral_indicator hI_open.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖I.indicator h x‖)
      (fun m ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr
        (hint.mono_set (Ioc_subset_Icc_self.trans (hsub m)))).aestronglyMeasurable)
      ((integrable_indicator_iff hI_open.measurableSet).mpr hint).norm
      (fun m ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ Ioc (a m) (b m)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub m (Ioc_subset_Icc_self hx))]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
      (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ I
        · exact tendsto_const_nhds.congr' ((hev x hx).mono fun m hm ↦ by
            dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hm])
        · exact tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ by
            dsimp only
            rw [Set.indicator_of_notMem fun hm ↦ hx (hsub m (Ioc_subset_Icc_self hm)),
              Set.indicator_of_notMem hx]))
  have hrhs_tend : Tendsto (fun m : ℕ ↦ ∫ y, f y * α (min (max y (a m)) (b m)))
      atTop (𝓝 (∫ y, α y * f y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ M * ‖f y‖)
      (fun m ↦ hf.aestronglyMeasurable.mul (((hα.continuousOn.mono (hsub m)).comp_continuous
        ((continuous_id.max continuous_const).min continuous_const) fun y ↦
          ⟨le_min (le_max_right _ _) (hab m), min_le_right _ _⟩).aestronglyMeasurable))
      (hf.norm.const_mul M)
      (fun m ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left
          (hM _ (hsub m ⟨le_min (le_max_right _ _) (hab m), min_le_right _ _⟩)) (abs_nonneg _))
      (hp_supp.mono fun y hy0 ↦ by
        by_cases hy : y ∈ I
        · exact tendsto_const_nhds.congr' ((hev y hy).mono fun m hm ↦ by
            dsimp only; rw [max_eq_left hm.1.le, min_eq_left hm.2, mul_comm])
        · simp [f, hy0 hy])
  exact (tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun m ↦ (hstep m).symm)).trans
    (integral_congr_ae (ae_of_all _ fun y ↦ by simp only [f]; ring))

/-- `steinTailIntegral p β` is Lebesgue-integrable on `ℝ` whenever `p`, `β * p`, `|y| * p`,
and `|y| * |β| * p` are integrable and `p ≥ 0`. -/
theorem integrable_steinTailIntegral {p β : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (h_yβp : Integrable (fun y ↦ |y| * |β y| * p y) volume) :
    Integrable (steinTailIntegral p β) volume := by
  let f : ℝ → ℝ := fun y ↦ (β y - ∫ u, β u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp hβ
  have hcont : Continuous (steinTailIntegral p β) := continuous_steinTailIntegral hp hβ
  have h_yf : Integrable (fun y ↦ |y| * |f y|) volume := by
    refine (h_yβp.add (h_yp.const_mul |∫ u, β u * p u|)).mono'
      (continuous_abs.aestronglyMeasurable.mul hf.aestronglyMeasurable.norm)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hle : |f y| ≤ |β y| * p y + |∫ u, β u * p u| * p y := by
      simp only [f, abs_mul, abs_of_nonneg (hp_nn y)]
      exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (hp_nn y)).trans_eq (add_mul _ _ _)
    rw [Pi.add_apply]; exact (mul_le_mul_of_nonneg_left hle (abs_nonneg y)).trans_eq (by ring)
  let g₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hg₀_meas : Measurable g₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg₀ : f =ᵐ[volume] g₀ := hf.aestronglyMeasurable.ae_eq_mk
  have h_yg₀' : ∫⁻ y, ‖g₀ y‖ₑ * ‖y‖ₑ < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) h_yf.hasFiniteIntegral
    refine lintegral_congr_ae (hfg₀.mono fun y hy ↦ ?_)
    simp only [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs, hy]
    rw [ENNReal.ofReal_mul (abs_nonneg y), mul_comm]
  have hpos : ∫⁻ x in Ici (0 : ℝ), ‖steinTailIntegral p β x‖ₑ ≤ ∫⁻ y, ‖g₀ y‖ₑ * ‖y‖ₑ := by
    calc ∫⁻ x in Ici (0 : ℝ), ‖steinTailIntegral p β x‖ₑ
      _ ≤ ∫⁻ x in Ici (0 : ℝ), ∫⁻ y in Ioi x, ‖f y‖ₑ :=
        setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun x _ ↦
          eNorm_integral_le_lintegral_eNorm _)
      _ = ∫⁻ x in Ici (0 : ℝ), ∫⁻ y, (Ioi x).indicator (fun y ↦ ‖g₀ y‖ₑ) y :=
        setLIntegral_congr_fun measurableSet_Ici fun x _ ↦ by
          rw [lintegral_indicator measurableSet_Ioi]
          exact lintegral_congr_ae (ae_restrict_of_ae (hfg₀.mono fun y hy ↦ by simp [hy]))
      _ = ∫⁻ y, ∫⁻ x in Ici (0 : ℝ), (Ioi x).indicator (fun y ↦ ‖g₀ y‖ₑ) y :=
        lintegral_lintegral_swap <| (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (hg₀_meas.eNorm.comp measurable_snd) measurable_const).aemeasurable.congr
          (ae_of_all _ fun q ↦ by
            change (if q.1 < q.2 then ‖g₀ q.2‖ₑ else 0) = (Ioi q.1).indicator (fun y ↦ ‖g₀ y‖ₑ) q.2
            simp [Set.indicator_apply])
      _ ≤ ∫⁻ y, ‖g₀ y‖ₑ * ‖y‖ₑ := lintegral_mono fun y ↦ by
        rw [show (fun x ↦ (Ioi x).indicator (fun z ↦ ‖g₀ z‖ₑ) y) =
              (Iio y).indicator (fun _ ↦ ‖g₀ y‖ₑ) by ext x; simp [Set.indicator_apply],
          setLIntegral_indicator measurableSet_Iio, setLIntegral_const, inter_comm,
          show Ici (0 : ℝ) ∩ Iio y = Ico 0 y by ext x; simp, Real.volume_Ico, sub_zero]
        gcongr; simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self y)
  have hneg : ∫⁻ x in Iio (0 : ℝ), ‖steinTailIntegral p β x‖ₑ ≤ ∫⁻ y, ‖g₀ y‖ₑ * ‖y‖ₑ := by
    calc ∫⁻ x in Iio (0 : ℝ), ‖steinTailIntegral p β x‖ₑ
      _ ≤ ∫⁻ x in Iio (0 : ℝ), ∫⁻ y in Iic x, ‖f y‖ₑ :=
        setLIntegral_mono_ae' measurableSet_Iio (ae_of_all _ fun x _ ↦ by
          rw [steinTailIntegral_eq_neg_Iic hp hp1 hβ, eNorm_neg]
          exact eNorm_integral_le_lintegral_eNorm _)
      _ = ∫⁻ x in Iio (0 : ℝ), ∫⁻ y, (Iic x).indicator (fun y ↦ ‖g₀ y‖ₑ) y :=
        setLIntegral_congr_fun measurableSet_Iio fun x _ ↦ by
          rw [lintegral_indicator measurableSet_Iic]
          exact lintegral_congr_ae (ae_restrict_of_ae (hfg₀.mono fun y hy ↦ by simp [hy]))
      _ = ∫⁻ y, ∫⁻ x in Iio (0 : ℝ), (Iic x).indicator (fun y ↦ ‖g₀ y‖ₑ) y :=
        lintegral_lintegral_swap <| (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          (hg₀_meas.eNorm.comp measurable_snd) measurable_const).aemeasurable.congr
          (ae_of_all _ fun q ↦ by
            change (if q.2 ≤ q.1 then ‖g₀ q.2‖ₑ else 0) = (Iic q.1).indicator (fun y ↦ ‖g₀ y‖ₑ) q.2
            simp [Set.indicator_apply])
      _ ≤ ∫⁻ y, ‖g₀ y‖ₑ * ‖y‖ₑ := lintegral_mono fun y ↦ by
        rw [show (fun x ↦ (Iic x).indicator (fun z ↦ ‖g₀ z‖ₑ) y) =
              (Ici y).indicator (fun _ ↦ ‖g₀ y‖ₑ) by ext x; simp [Set.indicator_apply],
          setLIntegral_indicator measurableSet_Ici, setLIntegral_const, inter_comm,
          show Iio (0 : ℝ) ∩ Ici y = Ico y 0 by ext x; simp [and_comm], Real.volume_Ico, zero_sub]
        gcongr; simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (neg_le_abs y)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    ← lintegral_add_compl (fun x ↦ ‖steinTailIntegral p β x‖ₑ) measurableSet_Ici, compl_Ici]
  exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hpos h_yg₀', lt_of_le_of_lt hneg h_yg₀'⟩

/-- **Automatic integrability criterion** for `deriv α * steinTailIntegral p β`: if `deriv α` is
bounded and `|y| * p y`, `|y| * |β y| * p y`, and `β * p` are integrable with `p ≥ 0`, then
`deriv α * steinTailIntegral p β` is integrable on `ℝ`. -/
theorem integrable_deriv_mul_steinTailIntegral_of_bdd_deriv {p β α : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hβ : Integrable (fun u ↦ β u * p u) volume)
    (h_yp : Integrable (fun y ↦ |y| * p y) volume)
    (h_yβp : Integrable (fun y ↦ |y| * |β y| * p y) volume)
    (hα : ContDiff ℝ 1 α) {B : ℝ} (hB : ∀ x, |deriv α x| ≤ B) :
    Integrable (fun x ↦ deriv α x * steinTailIntegral p β x) volume :=
  (integrable_steinTailIntegral hp_nn hp hp1 hβ h_yp h_yβp).bdd_mul
    (hα.continuous_deriv le_rfl).aestronglyMeasurable (ae_of_all _ fun x ↦ hB x)

private lemma integrable_abs_mul_of_integrable_sq_mul {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume) :
    Integrable (fun y ↦ |y| * p y) volume := by
  refine (hp.add h_sq).mono' (continuous_abs.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp_nn y)), Pi.add_apply]
  have h1 : |y| ≤ 1 + y ^ 2 := by
    rcases le_or_gt |y| 1 with hy | hy <;> nlinarith [sq_abs y, abs_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_right h1 (hp_nn y)]

/-- Specialization of `integrable_deriv_mul_steinTailIntegral_of_bdd_deriv` to `β = id` under
finite second moment `∫ y^2 * p y < ∞`. -/
theorem integrable_deriv_mul_steinTailIntegral_id_of_bdd_deriv {p α : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hα : ContDiff ℝ 1 α) {B : ℝ} (hB : ∀ x, |deriv α x| ≤ B) :
    Integrable (fun x ↦ deriv α x * steinTailIntegral p id x) volume := by
  have h_yp := integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have h_idp : Integrable (fun y ↦ id y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  have h_yyp : Integrable (fun y ↦ |y| * |id y| * p y) volume :=
    h_sq.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [id_eq, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg y)])
  exact integrable_deriv_mul_steinTailIntegral_of_bdd_deriv hp_nn hp hp1 h_idp h_yp h_yyp hα hB

private lemma cauchy_steinTailIntegral_ge {x : ℝ} (hx : 1 ≤ x) :
    let p : ℝ → ℝ := fun t ↦ (π * (1 + t ^ 2))⁻¹
    let β : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
    (2 * π * x)⁻¹ ≤ steinTailIntegral p β x := by
  intro p β
  have hp_nn : ∀ t, 0 ≤ p t := fun t ↦ inv_nonneg.mpr (by positivity)
  have hp_int : Integrable p volume :=
    (integrable_inv_one_add_sq.const_mul π⁻¹).congr (ae_of_all _ fun t ↦ by simp [p, mul_comm])
  have hmean : ∫ u, β u * p u = 0 := by
    have hneg : ∫ u, β (-u) * p (-u) = -∫ u, β u * p u := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
      rcases lt_or_gt_of_ne hu with hu0 | hu0
      · simp [p, β, hu0.not_ge, (neg_pos.mpr hu0).le]
      · simp [p, β, hu0.le, not_le.mpr (neg_lt_zero.mpr hu0)]
    rw [integral_neg_eq_self (fun u ↦ β u * p u)] at hneg; linarith
  have hrew : steinTailIntegral p β x = ∫ y in Ioi x, p y := by
    rw [steinTailIntegral_def, hmean]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 ≤ y := by linarith [mem_Ioi.mp hy]
    simp [β, hy0]
  rw [hrew]
  have hsub : ∀ R ≥ x, (2 * π * x)⁻¹ - (2 * π * R)⁻¹ ≤ ∫ y in Ioi x, p y := by
    intro R hR
    have hi : IntervalIntegrable (fun y : ℝ ↦ (2 * π * y ^ 2)⁻¹) volume x R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
        ((ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ by
          have : 1 ≤ y := hx.trans hy.1; positivity).integrableOn_Icc)
    have hint_Ioc : ∫ y in x..R, (2 * π * y ^ 2)⁻¹ ≤ ∫ y in x..R, p y := by
      refine intervalIntegral.integral_mono_on hR hi
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hp_int.integrableOn.mono_set Ioc_subset_Ioi_self)) fun y hy ↦ ?_
      have : 1 ≤ y := hx.trans hy.1
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      have hsq : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsq pi_pos.le]
    have heval : ∫ y in x..R, (2 * π * y ^ 2)⁻¹ = (2 * π * x)⁻¹ - (2 * π * R)⁻¹ := by
      have hd : ∀ y ∈ [[x, R]], HasDerivAt (fun t ↦ -(2 * π * t)⁻¹) ((2 * π * y ^ 2)⁻¹) y := by
        intro y hy; rw [uIcc_of_le hR] at hy
        have hy0 : y ≠ 0 := by linarith [hx, hy.1]
        refine (((hasDerivAt_id y).const_mul (2 * π)).inv
          (mul_ne_zero (by positivity) hy0)).neg.congr_deriv ?_
        dsimp only [id_eq]; field_simp [pi_ne_zero, hy0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
    have hmono : ∫ y in x..R, p y ≤ ∫ y in Ioi x, p y := by
      rw [intervalIntegral.integral_of_le hR]
      exact setIntegral_mono_set hp_int.integrableOn (ae_of_all _ hp_nn)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
  have htend : Tendsto (fun R : ℝ ↦ (2 * π * x)⁻¹ - (2 * π * R)⁻¹) atTop (𝓝 ((2 * π * x)⁻¹ - 0)) :=
    tendsto_const_nhds.sub (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * π by positivity))).congr
        fun R ↦ by dsimp only [id_eq]; rw [one_div])
  rw [sub_zero] at htend
  exact le_of_tendsto htend (eventually_ge_atTop x |>.mono hsub)

/-- **Sharpness counterexample**: for the standard Cauchy density `p x = (π (1 + x²))⁻¹`,
`α x = sin x`, and `β x = if 0 ≤ x then 1 else -1`, `α` is bounded `C¹` with bounded derivative
and `β * p` is integrable, yet `deriv α * steinTailIntegral p β` is not integrable on `ℝ`. -/
theorem exists_not_integrable_deriv_mul_steinTailIntegral_cauchy :
    ∃ (p α β : ℝ → ℝ),
      (∀ x, 0 ≤ p x) ∧ Integrable p volume ∧ (∫ u, p u = 1) ∧
      ContDiff ℝ 1 α ∧ (∃ M, ∀ x, |α x| ≤ M) ∧ (∃ B, ∀ x, |deriv α x| ≤ B) ∧
      Integrable (fun u ↦ β u * p u) volume ∧
      ¬ Integrable (fun x ↦ deriv α x * steinTailIntegral p β x) volume := by
  let p : ℝ → ℝ := fun x ↦ (π * (1 + x ^ 2))⁻¹
  let α : ℝ → ℝ := Real.sin
  let β : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ inv_nonneg.mpr (by positivity)
  have hp_int : Integrable p volume :=
    (integrable_inv_one_add_sq.const_mul π⁻¹).congr (ae_of_all _ fun x ↦ by simp [p, mul_comm])
  have hp_one : ∫ u, p u = 1 := by
    simp only [p, mul_inv]
    rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ pi_ne_zero]
  have hβ_int : Integrable (fun u ↦ β u * p u) volume := by
    refine hp_int.mono' (Measurable.aestronglyMeasurable
      ((Measurable.ite measurableSet_Ici measurable_const measurable_const).mul (by fun_prop)))
      (ae_of_all _ fun u ↦ ?_)
    have hβ1 : |β u| = 1 := by simp only [β]; split_ifs <;> norm_num
    simp [Real.norm_eq_abs, abs_of_nonneg (hp_nn u), hβ1]
  refine ⟨p, α, β, hp_nn, hp_int, hp_one, contDiff_sin, ⟨1, abs_sin_le_one⟩,
    ⟨1, fun x ↦ by simpa [α, Real.deriv_sin] using abs_cos_le_one x⟩, hβ_int, fun hint ↦ ?_⟩
  let I : ℕ → Set ℝ := fun n ↦ Icc (2 * π * n - π / 3) (2 * π * n + π / 3)
  have hdisj_lt {m n : ℕ} (hlt : m < n) : Disjoint (I m) (I n) :=
    Set.disjoint_left.mpr fun x hx hy ↦ by
      have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      nlinarith [hx.2, hy.1, pi_pos]
  have hdisj : Pairwise fun m n ↦ Disjoint (I m) (I n) :=
    fun _ _ hmn ↦ (lt_or_gt_of_ne hmn).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
  have hpiece : ∀ n : ℕ, 1 ≤ n →
      (60 * (n : ℝ))⁻¹ ≤ ∫ x in I n, ‖deriv α x * steinTailIntegral p β x‖ := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcos_ge : ∀ x ∈ I n, (1 / 2 : ℝ) ≤ Real.cos x := by
      intro x hx
      rw [show Real.cos x = Real.cos (x - 2 * π * n) by
          conv_lhs =>
            rw [show x = (x - 2 * π * n) + n * (2 * π) by ring, Real.cos_add_nat_mul_two_pi],
        ← Real.cos_pi_div_three]
      rcases le_or_gt 0 (x - 2 * π * n) with ht | ht
      · exact Real.strictAntiOn_cos.antitoneOn ⟨ht, by linarith [hx.2, pi_pos]⟩
          ⟨by positivity, by linarith [pi_pos]⟩ (by linarith [hx.2])
      · rw [← Real.cos_neg (x - 2 * π * n)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [hx.1, pi_pos]⟩
          ⟨by positivity, by linarith [pi_pos]⟩ (by linarith [hx.1])
    have hlow : ∀ x ∈ I n, (40 * π * n)⁻¹ ≤ ‖deriv α x * steinTailIntegral p β x‖ := by
      intro x hx
      have hx1 : 1 ≤ x := by nlinarith [hx.1, Real.pi_gt_three]
      have hx10 : x ≤ 10 * n := by nlinarith [hx.2, Real.pi_lt_four]
      have htau : (20 * π * n)⁻¹ ≤ steinTailIntegral p β x :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [pi_pos]) |>.trans
          (cauchy_steinTailIntegral_ge hx1)
      rw [show deriv α x = Real.cos x by simp [α, Real.deriv_sin], Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith [hcos_ge x hx]),
        abs_of_nonneg (by linarith [htau, show (0 : ℝ) < (20 * π * n)⁻¹ by positivity])]
      exact (show (40 * π * n)⁻¹ = (1 / 2 : ℝ) * (20 * π * n)⁻¹ by ring).trans_le
        (mul_le_mul (hcos_ge x hx) htau (by positivity) (by linarith [hcos_ge x hx]))
    have hconst : ∫ _ in I n, (40 * π * (n : ℝ))⁻¹ = (2 * π / 3) * (40 * π * n)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
        max_eq_left (by linarith [pi_pos] : 0 ≤ (2 * π * n + π / 3) - (2 * π * n - π / 3))]; ring
    calc (60 * (n : ℝ))⁻¹ = (2 * π / 3) * (40 * π * n)⁻¹ := by field_simp [pi_ne_zero]; ring
      _ = ∫ _ in I n, (40 * π * (n : ℝ))⁻¹ := hconst.symm
      _ ≤ ∫ x in I n, ‖deriv α x * steinTailIntegral p β x‖ :=
        setIntegral_mono_on (integrableOn_const (by simp [I, Real.volume_Icc]))
          hint.norm.integrableOn measurableSet_Icc hlow
  have hsum_le (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, (60 * (n : ℝ))⁻¹) ≤
      ∫ x, ‖deriv α x * steinTailIntegral p β x‖ := calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∫ x in I n, ‖deriv α x * steinTailIntegral p β x‖ :=
      Finset.sum_le_sum fun n hn ↦ hpiece n (Finset.mem_Icc.mp hn).1
    _ = ∫ x in ⋃ n ∈ Finset.Icc 1 N, I n, ‖deriv α x * steinTailIntegral p β x‖ := by
      rw [integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Icc)
        (fun m _ n _ hmn ↦ hdisj hmn) (fun _ _ ↦ hint.norm.integrableOn)]
    _ ≤ ∫ x, ‖deriv α x * steinTailIntegral p β x‖ :=
      setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
  have htend_div : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (60 * (n : ℝ))⁻¹) atTop atTop := by
    have hrew (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (60 * (n : ℝ))⁻¹ =
        (60 : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1) := by
      rw [Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; field_simp; ring
    simp_rw [hrew]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num)
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop.mp htend_div ((∫ x, ‖deriv α x * steinTailIntegral p β x‖) + 1)).exists
  linarith [hsum_le N]

end CovarianceIBP

/-! ### 3. Stein Kernel Properties, Pearson Evaluation, and Affine Equivariance -/

section SteinKernelProperties

/-- For any density `p ≥ 0` with `∫ p = 1` and finite first moment, `steinTailIntegral p id x ≥ 0`
for every `x : ℝ`. -/
theorem steinTailIntegral_id_nonneg {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) (x : ℝ) :
    0 ≤ steinTailIntegral p id x := by
  have hxp' : Integrable (fun y ↦ id y * p y) volume := hxp
  rcases le_or_gt (∫ u, u * p u) x with hμ | hμ
  · rw [steinTailIntegral_def]
    exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (sub_nonneg.mpr (hμ.trans (mem_Ioi.mp hy).le)) (hp_nn y)
  · rw [steinTailIntegral_eq_neg_Iic hp hp1 hxp', ← integral_neg]
    refine setIntegral_nonneg measurableSet_Iic fun y hy ↦ ?_
    rw [show -((id y - ∫ u, id u * p u) * p y) = ((∫ u, u * p u) - y) * p y by simp; ring]
    exact mul_nonneg (sub_nonneg.mpr ((mem_Iic.mp hy).trans hμ.le)) (hp_nn y)

/-- The univariate Stein kernel `steinKernel p x` is everywhere nonnegative on `ℝ`. -/
theorem steinKernel_nonneg {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) (x : ℝ) :
    0 ≤ steinKernel p x :=
  div_nonneg (steinTailIntegral_id_nonneg hp_nn hp hp1 hxp x) (hp_nn x)

/-- If both tail masses `∫ y in Ioi x, p y` and `∫ y in Iic x, p y` are strictly positive, then
`0 < steinTailIntegral p id x`. -/
theorem steinTailIntegral_id_pos_of_pos_tails {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) {x : ℝ}
    (hpos_top : 0 < ∫ y in Ioi x, p y) (hpos_bot : 0 < ∫ y in Iic x, p y) :
    0 < steinTailIntegral p id x := by
  refine lt_of_le_of_ne (steinTailIntegral_id_nonneg hp_nn hp hp1 hxp x) (Ne.symm fun h0 ↦ ?_)
  have hxp' : Integrable (fun y ↦ id y * p y) volume := hxp
  have hf := integrable_centered_mul hp hxp'
  rcases le_or_gt (∫ u, u * p u) x with hμ | hμ
  · rw [steinTailIntegral_def] at h0
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi x)] fun y ↦ (id y - ∫ u, id u * p u) * p y :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (hμ.trans (mem_Ioi.mp hy).le)) (hp_nn y)
    have hp0 : p =ᵐ[volume.restrict (Ioi x)] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hf.integrableOn).mp h0,
        ae_restrict_mem measurableSet_Ioi] with y hy hy_mem
      exact (mul_eq_zero.mp hy).resolve_left
        (sub_pos.mpr (hμ.trans_lt (mem_Ioi.mp hy_mem))).ne'
    linarith [show ∫ y in Ioi x, p y = 0 by rw [integral_congr_ae hp0]; simp]
  · rw [steinTailIntegral_eq_neg_Iic hp hp1 hxp', ← integral_neg] at h0
    have hnn : 0 ≤ᵐ[volume.restrict (Iic x)] fun y ↦ -((id y - ∫ u, id u * p u) * p y) :=
      (ae_restrict_mem measurableSet_Iic).mono fun y hy ↦ by
        dsimp only; rw [Pi.zero_apply,
          show -((id y - ∫ u, id u * p u) * p y) = ((∫ u, u * p u) - y) * p y by simp; ring]
        exact mul_nonneg (sub_nonneg.mpr ((mem_Iic.mp hy).trans hμ.le)) (hp_nn y)
    have hp0 : p =ᵐ[volume.restrict (Iic x)] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hf.neg.integrableOn).mp h0,
        ae_restrict_mem measurableSet_Iic] with y hy hy_mem
      rw [show -((id y - ∫ u, id u * p u) * p y) = ((∫ u, u * p u) - y) * p y by simp; ring] at hy
      exact (mul_eq_zero.mp hy).resolve_left (sub_pos.mpr ((mem_Iic.mp hy_mem).trans_lt hμ)).ne'
    linarith [show ∫ y in Iic x, p y = 0 by rw [integral_congr_ae hp0]; simp]

/-- If both tail masses at `x` and `p x` are strictly positive, then `0 < steinKernel p x`. -/
theorem steinKernel_pos_of_pos_tails {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) {x : ℝ} (hpx : 0 < p x)
    (hpos_top : 0 < ∫ y in Ioi x, p y) (hpos_bot : 0 < ∫ y in Iic x, p y) :
    0 < steinKernel p x :=
  div_pos (steinTailIntegral_id_pos_of_pos_tails hp_nn hp hp1 hxp hpos_top hpos_bot) hpx

/-- Almost-everywhere identity `steinKernel p x * p x = steinTailIntegral p id x` under
`∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0`. -/
theorem ae_steinKernel_mul_eq_steinTailIntegral {p : ℝ → ℝ}
    (hp_ae : ∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0) :
    ∀ᵐ x, steinKernel p x * p x = steinTailIntegral p id x := by
  filter_upwards [hp_ae] with x hx
  by_cases h0 : p x = 0 <;> simp [steinKernel_def, h0, hx]

/-- **Stein integration by parts**: for bounded `C¹` `φ` with bounded derivative and finite second
moment, `∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - ∫ u, u * p u) * p x`. -/
theorem integral_deriv_mul_steinKernel_mul_eq {p φ : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hp_ae : ∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0)
    (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    {B : ℝ} (hB : ∀ x, |deriv φ x| ≤ B) :
    ∫ x, deriv φ x * steinKernel p x * p x = ∫ x, φ x * (x - ∫ u, u * p u) * p x := by
  have h_yp := integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have hxp : Integrable (fun y ↦ id y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  have hint := integrable_deriv_mul_steinTailIntegral_id_of_bdd_deriv hp_nn hp hp1 h_sq hφ hB
  have hae : (fun x ↦ deriv φ x * steinKernel p x * p x) =ᵐ[volume]
      fun x ↦ deriv φ x * steinTailIntegral p id x :=
    (ae_steinKernel_mul_eq_steinTailIntegral hp_ae).mono fun x hx ↦ by
      dsimp only; rw [mul_assoc, hx]
  rw [integral_congr_ae hae]
  simpa only [id_eq] using integral_deriv_mul_steinTailIntegral_eq hp hp1 hxp hφ hM hint

/-- **Variance identity**: integrating `steinKernel p` against `p` recovers the variance
`∫ x, (x - ∫ u, u * p u) ^ 2 * p x`. -/
theorem integral_steinKernel_mul_eq_variance {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hp_ae : ∀ᵐ x, p x = 0 → steinTailIntegral p id x = 0) :
    ∫ x, steinKernel p x * p x = ∫ x, (x - ∫ u, u * p u) ^ 2 * p x := by
  have h_yp := integrable_abs_mul_of_integrable_sq_mul hp_nn hp h_sq
  have hxp : Integrable (fun y ↦ y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  have h_yyp : Integrable (fun y ↦ |y| * |id y| * p y) volume :=
    h_sq.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [id_eq, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg y)])
  have hint_T := integrable_steinTailIntegral hp_nn hp hp1 hxp h_yp h_yyp
  let μ : ℝ := ∫ u, u * p u
  have h_fub (R : ℝ) (hR : 0 ≤ R) :
      ∫ x in (-R)..R, steinTailIntegral p id x = ∫ y, (y - μ) * p y * min (max y (-R)) R := by
    have h := intervalIntegral_deriv_mul_steinTailIntegral_eq hp hp1 hxp (a := -R) (b := R)
      (by linarith) (fun x _ ↦ differentiableAt_id)
      (by simpa [deriv_id'] using continuousOn_const (c := (1 : ℝ)))
    rw [show (∫ y, (y - μ) * p y * min (max y (-R)) R) =
        ∫ y, (y - ∫ u, u * p u) * p y * id (min (max y (-R)) R) from rfl, ← h]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      change steinTailIntegral p (fun u ↦ u) x = deriv id x * steinTailIntegral p (fun u ↦ u) x
      rw [deriv_id, one_mul]
  have h_lhs : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, steinTailIntegral p id x) atTop
      (𝓝 (∫ x, steinTailIntegral p id x)) :=
    intervalIntegral_tendsto_integral hint_T tendsto_neg_atTop_atBot tendsto_id
  have h_dom : Integrable (fun y ↦ |y| * |(y - μ) * p y|) volume := by
    refine (h_sq.add (h_yp.const_mul |μ|)).mono'
      (continuous_abs.aestronglyMeasurable.mul
        ((integrable_centered_mul hp hxp).aestronglyMeasurable.norm)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have h1 : |(y - μ) * p y| ≤ |y| * p y + |μ| * p y := by
      rw [abs_mul, abs_of_nonneg (hp_nn y)]
      exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (hp_nn y)).trans_eq (add_mul _ _ _)
    calc |y| * |(y - μ) * p y| ≤ |y| * (|y| * p y + |μ| * p y) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
      _ = y ^ 2 * p y + |μ| * (|y| * p y) := by rw [mul_add, ← mul_assoc, ← sq_abs]; ring
  have h_rhs : Tendsto (fun R : ℝ ↦ ∫ y, (y - μ) * p y * min (max y (-R)) R) atTop
      (𝓝 (∫ y, (y - μ) * p y * y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |y| * |(y - μ) * p y|)
      (.of_forall fun R ↦ (integrable_centered_mul hp hxp).aestronglyMeasurable.mul
        (((continuous_id.max continuous_const).min continuous_const).aestronglyMeasurable))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ae_of_all _ fun y ↦ ?_) h_dom ?_
    · rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
      · exact (le_min (neg_abs_le y) (by linarith [abs_nonneg y])).trans
          (min_le_min (le_max_left _ _) le_rfl)
      · exact (min_le_left _ _).trans (max_le (le_abs_self y) (by linarith [abs_nonneg y]))
    · filter_upwards with y
      have hev : ∀ᶠ R : ℝ in atTop, (y - μ) * p y * y = (y - μ) * p y * min (max y (-R)) R :=
        (eventually_ge_atTop |y|).mono fun R hR ↦ by
          rw [max_eq_left (by linarith [neg_abs_le y]), min_eq_left (by linarith [le_abs_self y])]
      exact tendsto_const_nhds.congr' hev
  have h_eq1 : ∫ x, steinTailIntegral p id x = ∫ y, (y - μ) * p y * y :=
    tendsto_nhds_unique h_lhs
      (h_rhs.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ (h_fub R hR).symm))
  have h_eq2 : ∫ y, (y - μ) * p y * y = ∫ y, (y - μ) ^ 2 * p y := by
    have hint_mul : Integrable (fun y ↦ (y - μ) * p y * y) volume :=
      h_dom.mono' ((integrable_centered_mul hp hxp).aestronglyMeasurable.mul
        continuous_id.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm])
    have hsub : (fun y ↦ (y - μ) ^ 2 * p y) =
        fun y ↦ (y - μ) * p y * y - μ * ((y - μ) * p y) := by ext y; ring
    have hzero : ∫ y, (y - μ) * p y = 0 := integral_centered_mul_eq_zero hp hp1 hxp
    rw [hsub, integral_sub hint_mul ((integrable_centered_mul hp hxp).const_mul μ),
      integral_const_mul, hzero, mul_zero, sub_zero]
  rw [integral_congr_ae (ae_steinKernel_mul_eq_steinTailIntegral hp_ae), h_eq1, h_eq2]

/-- **Pearson-class identification (tail form)**: if
`HasDerivAt (fun t ↦ q t * p t) (-(x - ∫ u, u * p u) * p x) x` for all `x` and
`q x * p x → 0` as `x → +∞`, then `steinTailIntegral p id x = q x * p x`. -/
theorem steinTailIntegral_id_eq_of_hasDerivAt_mul {p q : ℝ → ℝ}
    (hp : Integrable p volume) (hxp : Integrable (fun y ↦ y * p y) volume)
    (hd : ∀ x, HasDerivAt (fun t ↦ q t * p t) (-(x - ∫ u, u * p u) * p x) x)
    (htop : Tendsto (fun x ↦ q x * p x) atTop (𝓝 0)) (x : ℝ) :
    steinTailIntegral p id x = q x * p x := by
  let f : ℝ → ℝ := fun y ↦ (y - ∫ u, u * p u) * p y
  have hf : Integrable f volume := integrable_centered_mul hp (by simpa using hxp)
  have heq (R : ℝ) : ∫ y in x..R, f y = q x * p x - q R * p R := by
    have hneg : ∫ y in x..R, (-f y) = q R * p R - q x * p x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hd y).congr_deriv (by simp [f]; ring)) hf.neg.intervalIntegrable
    rw [intervalIntegral.integral_neg] at hneg; linarith
  have htend_rhs : Tendsto (fun R : ℝ ↦ q x * p x - q R * p R) atTop (𝓝 (q x * p x - 0)) :=
    tendsto_const_nhds.sub htop
  rw [sub_zero] at htend_rhs
  simpa [steinTailIntegral_def, f] using tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi x hf.integrableOn tendsto_id)
    (htend_rhs.congr fun R ↦ (heq R).symm)

/-- **Pearson-class identification**: if `HasDerivAt (fun t ↦ q t * p t) (-(x - μ) * p x) x`
for all `x` and `q x * p x → 0` as `x → +∞`, then `steinKernel p x = q x` wherever `p x ≠ 0`. -/
theorem steinKernel_eq_of_hasDerivAt_mul {p q : ℝ → ℝ}
    (hp : Integrable p volume) (hxp : Integrable (fun y ↦ y * p y) volume)
    (hd : ∀ x, HasDerivAt (fun t ↦ q t * p t) (-(x - ∫ u, u * p u) * p x) x)
    (htop : Tendsto (fun x ↦ q x * p x) atTop (𝓝 0)) {x : ℝ} (hpx : p x ≠ 0) :
    steinKernel p x = q x := by
  rw [steinKernel_def, steinTailIntegral_id_eq_of_hasDerivAt_mul hp hxp hd htop x,
    mul_div_cancel_right₀ _ hpx]

private lemma integrable_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y ↦ y * gaussianPDFReal m v y) volume := by
  have hint : Integrable (id : ℝ → ℝ) (gaussianReal m v) :=
    memLp_id_gaussianReal 1 |>.integrable le_rfl
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hint
  exact hint.congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ u, u * gaussianPDFReal m v u = m := by
  have hmean : ∫ u, u ∂gaussianReal m v = m := integral_id_gaussianReal
  rw [gaussianReal_of_var_ne_zero m hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF m v) (ae_of_all _ fun u ↦ gaussianPDF_lt_top)] at hmean
  simpa [gaussianPDFReal, smul_eq_mul, mul_comm] using hmean

/-- **Gaussian Stein kernel**: for `v ≠ 0`, `steinKernel (gaussianPDFReal m v) x = v`. -/
theorem steinKernel_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    steinKernel (gaussianPDFReal m v) x = (v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hd : ∀ t, HasDerivAt (fun s ↦ (v : ℝ) * gaussianPDFReal m v s)
      (-(t - ∫ u, u * gaussianPDFReal m v u) * gaussianPDFReal m v t) t := fun t ↦
    ((TauCeti.Probability.hasDerivAt_gaussianPDFReal m v t).const_mul (v : ℝ)).congr_deriv
      (by rw [integral_mul_gaussianPDFReal m hv]; field_simp [hv_pos.ne'])
  have htop : Tendsto (fun t ↦ (v : ℝ) * gaussianPDFReal m v t) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - m) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -m))
    have hdiv : Tendsto (fun t : ℝ ↦ (t - m) ^ 2 / (2 * (v : ℝ))) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub).atTop_div_const (by positivity)
    have hquad : Tendsto (fun t : ℝ ↦ -(t - m) ^ 2 / (2 * (v : ℝ))) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hdiv).congr fun t ↦ by dsimp [Function.comp]; ring
    simp only [gaussianPDFReal_def]
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hquad))
  exact steinKernel_eq_of_hasDerivAt_mul (integrable_gaussianPDFReal m v)
    (integrable_mul_gaussianPDFReal m hv) hd htop (gaussianPDFReal_pos m v x hv).ne'

/-- **Affine equivariance** of the Stein kernel: for `a > 0`, `b : ℝ`, the pushforward density
`p_ab y = a⁻¹ * p ((y - b) / a)` satisfies `steinKernel p_ab (a * x + b) = a ^ 2 * steinKernel p x`.
-/
theorem steinKernel_affine {p : ℝ → ℝ} (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    steinKernel (fun y ↦ a⁻¹ * p ((y - b) / a)) (a * x + b) = a ^ 2 * steinKernel p x := by
  let pab : ℝ → ℝ := fun y ↦ a⁻¹ * p ((y - b) / a)
  have hchg (F : ℝ → ℝ) : ∫ y, F y = a * ∫ u, F (a * u + b) := by
    have hmul : ∫ u, F (a * u + b) = a⁻¹ * ∫ z, F (z + b) := by
      simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr ha)] using
        Measure.integral_comp_mul_left (fun z ↦ F (z + b)) a
    rw [integral_add_right_eq_self F b] at hmul
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hmean : ∫ y, y * pab y = a * (∫ u, u * p u) + b := by
    rw [hchg (fun y ↦ y * pab y), show (fun u ↦ (a * u + b) * pab (a * u + b)) =
        fun u ↦ u * p u + (b / a) * p u by
      ext u; simp only [pab, add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
      field_simp [ha.ne'], integral_add hxp (hp.const_mul _), integral_const_mul, hp1]
    field_simp [ha.ne']
  have htail : steinTailIntegral pab id (a * x + b) = a * steinTailIntegral p id x := by
    rw [steinTailIntegral_def, ← integral_indicator measurableSet_Ioi,
      hchg ((Ioi (a * x + b)).indicator (fun y ↦ (id y - ∫ u, id u * pab u) * pab y))]
    congr 1; rw [steinTailIntegral_def, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hmem : a * u + b ∈ Ioi (a * x + b) ↔ u ∈ Ioi x := by
      simp only [mem_Ioi]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    simp only [Set.indicator_apply, hmem]; split_ifs
    · simp only [id_eq, hmean, pab, add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
      field_simp [ha.ne']; ring
    · rfl
  rw [steinKernel_def, htail, show a⁻¹ * p ((a * x + b - b) / a) = a⁻¹ * p x by
    simp [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne'], steinKernel_def]
  field_simp [ha.ne']

end SteinKernelProperties


/-! ### 4. Gaussian Non-Vacuity Witnesses -/

section Witnesses

/-- Standard Gaussian witness (`N(0, 1)`): `steinKernel` is identically `1`, strictly positive,
and satisfies the variance identity `∫ x, steinKernel p x * p x = 1`. -/
theorem steinKernel_gaussianPDFReal_zero_one_witness (x : ℝ) :
    steinKernel (gaussianPDFReal 0 1) x = 1 ∧
      0 < steinKernel (gaussianPDFReal 0 1) x ∧
      ∫ y, steinKernel (gaussianPDFReal 0 1) y * gaussianPDFReal 0 1 y = 1 := by
  have hval (y : ℝ) : steinKernel (gaussianPDFReal 0 1) y = 1 := by
    simpa using steinKernel_gaussianPDFReal 0 one_ne_zero y
  refine ⟨hval x, by linarith [hval x], ?_⟩
  rw [show (fun y ↦ steinKernel (gaussianPDFReal 0 1) y * gaussianPDFReal 0 1 y) =
      gaussianPDFReal 0 1 from funext fun y ↦ by rw [hval y, one_mul],
    integral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- Shifted and scaled Gaussian witness (`N(m, σ²)` for `σ > 0`): verifies strict positivity,
affine equivariance, and variance identity. -/
theorem steinKernel_gaussianPDFReal_affine_witness (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    0 < steinKernel (gaussianPDFReal m v) x ∧
      steinKernel (fun y ↦ σ⁻¹ * gaussianPDFReal 0 1 ((y - m) / σ)) (σ * x + m) =
        σ ^ 2 * steinKernel (gaussianPDFReal 0 1) x ∧
      ∫ y, steinKernel (gaussianPDFReal m v) y * gaussianPDFReal m v y = σ ^ 2 := by
  intro v
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hval (y : ℝ) : steinKernel (gaussianPDFReal m v) y = σ ^ 2 := by
    rw [steinKernel_gaussianPDFReal m hv y]; rfl
  refine ⟨by rw [hval x]; positivity, steinKernel_affine (integrable_gaussianPDFReal 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    (integrable_mul_gaussianPDFReal 0 one_ne_zero) hσ m x, ?_⟩
  rw [show (fun y ↦ steinKernel (gaussianPDFReal m v) y * gaussianPDFReal m v y) =
      fun y ↦ σ ^ 2 * gaussianPDFReal m v y from funext fun y ↦ by rw [hval y],
    integral_const_mul, integral_gaussianPDFReal_eq_one m hv, mul_one]


end Witnesses

end ProbabilityTheory
