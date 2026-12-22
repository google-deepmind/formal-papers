module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Exponential.Measurability
public import TauCeti.Probability.Distributions.Gamma.Measurability
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments

/-!
# Continuous-Observation Gamma--Exponential Conjugate Bayes Disintegration

For a shape-rate prior $\mathrm{Gamma}(a, r)$ ($a, r > 0$) on the exponential rate parameter
$\lambda > 0$ and the clamped exponential likelihood kernel $\kappa_{\mathrm{Exp}} \colon
\mathbb{R} \leadsto \mathbb{R}$ sending $\lambda > 0$ to $\mathrm{Exp}(\lambda)$ and
$\lambda \le 0$ to $\delta_0$, mixing $\mathrm{Gamma}(a, r)$ against $\kappa_{\mathrm{Exp}}$
yields the Lomax / generalized Pareto predictive law $\mathrm{GPD}(r / a, 1 / a)$ on
$(0, \infty)$. Bayes' theorem reverses the joint law $\mathrm{Gamma}(a, r) \otimes
\kappa_{\mathrm{Exp}}$ into $\mathrm{GPD}(r / a, 1 / a) \otimes \kappa^\ast_{\mathrm{GE}, a, r}$,
where $\kappa^\ast_{\mathrm{GE}, a, r}(t) = \mathrm{Gamma}(a + 1, r + t)$ for $t \ge 0$,
identifying regular conditional posteriors on $\mathbb{R}$, Diaconis--Ylvisaker affine mean
updates for $\lambda^{-1}$, total expectations, permutation-invariant sequential updates, and
closed-form expectations of truncated linear payoffs $\max(1 - t / d, 0)$.

## Main declarations

- `ProbabilityTheory.clampedExpKernel`, `ProbabilityTheory.gammaExpPosteriorKernel`,
  `ProbabilityTheory.gammaExpUpdate`, `ProbabilityTheory.gammaExpSeqUpdate`.
- `ProbabilityTheory.generalizedParetoPDFReal_div_inv_eq`,
  `ProbabilityTheory.generalizedParetoPDFReal_div_inv_eq_integral`,
  `ProbabilityTheory.map_swap_compProd_gammaMeasure_clampedExpKernel`,
  `ProbabilityTheory.bind_gammaMeasure_clampedExpKernel`,
  `ProbabilityTheory.snd_compProd_gammaMeasure_clampedExpKernel`.
- `ProbabilityTheory.map_eq_generalizedParetoMeasure_of_map_prod_eq_compProd`,
  `ProbabilityTheory.condDistrib_ae_eq_gammaExpPosteriorKernel`,
  `ProbabilityTheory.integral_id_gammaExpPosteriorKernel`,
  `ProbabilityTheory.variance_id_gammaExpPosteriorKernel`,
  `ProbabilityTheory.integral_inv_gammaExpPosteriorKernel`,
  `ProbabilityTheory.integral_inv_gammaExpPosteriorKernel_eq_affine`,
  `ProbabilityTheory.integral_generalizedParetoMeasure_integral_gammaExpPosteriorKernel`,
  `ProbabilityTheory.integral_generalizedParetoMeasure_integral_id_gammaExpPosteriorKernel`.
- `ProbabilityTheory.integral_max_one_sub_div_generalizedParetoMeasure_eq_integral_Ioi`,
  `ProbabilityTheory.integral_max_one_sub_div_generalizedParetoMeasure`,
  `ProbabilityTheory.integral_max_one_sub_div_generalizedParetoMeasure_one`,
  `ProbabilityTheory.integral_max_one_sub_div_generalizedParetoMeasure_pos`,
  `ProbabilityTheory.integral_max_one_sub_div_generalizedParetoMeasure_lt_one`,
  `ProbabilityTheory.integral_gammaMeasure_integral_clampedExpKernel_max_one_sub_div`.
- `ProbabilityTheory.gammaExpPosteriorKernel_ne_prior_witness`.

## References

* Anni Sapountzi, Sandjai Bhulai, Ilja Cornelisz, Chris van Klaveren, *Personalized Stopping
  Rules in Bayesian Adaptive Mastery Assessment*, arXiv:2103.03766 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Clamped exponential likelihood kernel and Gamma posterior kernel -/

section Kernels

/-- Clamped exponential likelihood kernel $\kappa_{\mathrm{Exp}} \colon \mathbb{R} \leadsto
\mathbb{R}$ mapping $\lambda > 0$ to $\mathrm{Exp}(\lambda)$ and $\lambda \le 0$ to the Dirac
fallback $\delta_0$, making it a Markov kernel everywhere on $\mathbb{R}$. -/
noncomputable def clampedExpKernel : Kernel ℝ ℝ where
  toFun lam := if 0 < lam then expMeasure lam else Measure.dirac 0
  measurable' := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    TauCeti.Probability.measurable_expMeasure measurable_const

/-- Definitional kernel equality for `ProbabilityTheory.clampedExpKernel`. -/
theorem clampedExpKernel_def :
    clampedExpKernel =
      ⟨fun lam ↦ if 0 < lam then expMeasure lam else Measure.dirac 0,
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          TauCeti.Probability.measurable_expMeasure measurable_const⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.clampedExpKernel` at rate $\lambda$. -/
@[simp, grind =]
theorem clampedExpKernel_apply (lam : ℝ) :
    clampedExpKernel lam = if 0 < lam then expMeasure lam else Measure.dirac 0 := rfl

/-- Evaluation of `ProbabilityTheory.clampedExpKernel` at a strictly positive rate $\lambda > 0$
as $\mathrm{Exp}(\lambda)$. -/
@[simp high]
theorem clampedExpKernel_apply_of_pos {lam : ℝ} (hlam : 0 < lam) :
    clampedExpKernel lam = expMeasure lam := by
  rw [clampedExpKernel_apply, ite_eq_left hlam]

/-- Evaluation of `ProbabilityTheory.clampedExpKernel` at a nonpositive rate $\lambda \le 0$ as
the Dirac fallback $\delta_0$. -/
theorem clampedExpKernel_apply_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    clampedExpKernel lam = Measure.dirac 0 := by
  rw [clampedExpKernel_apply, ite_eq_right (not_lt.mpr hlam)]

/-- `clampedExpKernel` is a Markov kernel on all of $\mathbb{R}$. -/
instance instIsMarkovKernelClampedExpKernel : IsMarkovKernel clampedExpKernel where
  isProbabilityMeasure lam := by
    by_cases hlam : 0 < lam
    · rw [clampedExpKernel_apply_of_pos hlam]
      exact isProbabilityMeasure_expMeasure hlam
    · rw [clampedExpKernel_apply_of_nonpos (not_lt.mp hlam)]
      infer_instance

/-- Gamma--exponential conjugate posterior kernel $\kappa^\ast_{\mathrm{GE}, a, r} \colon
\mathbb{R} \leadsto \mathbb{R}$ mapping $t \ge 0$ to $\mathrm{Gamma}(a + 1, r + t)$ and $t < 0$
to the prior fallback $\mathrm{Gamma}(a, r)$. -/
noncomputable def gammaExpPosteriorKernel (a r : ℝ) : Kernel ℝ ℝ where
  toFun t := if 0 ≤ t then gammaMeasure (a + 1) (r + t) else gammaMeasure a r
  measurable' := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    have h : (fun t : ℝ ↦ gammaMeasure (a + 1) (r + t)) =
        (fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2) ∘ fun t : ℝ ↦ (a + 1, r + t) := rfl
    rw [h]
    exact TauCeti.Probability.measurable_gammaMeasure.comp (by fun_prop)

/-- Definitional kernel equality for `ProbabilityTheory.gammaExpPosteriorKernel`. -/
theorem gammaExpPosteriorKernel_def (a r : ℝ) :
    gammaExpPosteriorKernel a r =
      ⟨fun t ↦ if 0 ≤ t then gammaMeasure (a + 1) (r + t) else gammaMeasure a r, by
        refine Measurable.ite measurableSet_Ici ?_ measurable_const
        have h : (fun t : ℝ ↦ gammaMeasure (a + 1) (r + t)) =
            (fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2) ∘ fun t : ℝ ↦ (a + 1, r + t) := rfl
        rw [h]
        exact TauCeti.Probability.measurable_gammaMeasure.comp (by fun_prop)⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gammaExpPosteriorKernel` at observation $t$. -/
@[simp, grind =]
theorem gammaExpPosteriorKernel_apply (a r t : ℝ) :
    gammaExpPosteriorKernel a r t =
      if 0 ≤ t then gammaMeasure (a + 1) (r + t) else gammaMeasure a r := rfl

/-- Evaluation of `ProbabilityTheory.gammaExpPosteriorKernel` at $t \ge 0$ as
$\mathrm{Gamma}(a + 1, r + t)$. -/
@[simp high]
theorem gammaExpPosteriorKernel_apply_of_nonneg (a r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    gammaExpPosteriorKernel a r t = gammaMeasure (a + 1) (r + t) := by
  rw [gammaExpPosteriorKernel_apply, ite_eq_left ht]

/-- Evaluation of `ProbabilityTheory.gammaExpPosteriorKernel` at $t < 0$ as the fallback
$\mathrm{Gamma}(a, r)$. -/
theorem gammaExpPosteriorKernel_apply_of_neg (a r : ℝ) {t : ℝ} (ht : t < 0) :
    gammaExpPosteriorKernel a r t = gammaMeasure a r := by
  rw [gammaExpPosteriorKernel_apply, ite_eq_right (not_le.mpr ht)]

/-- For shape $a > 0$ and rate $r > 0$, `gammaExpPosteriorKernel a r` is a Markov kernel. -/
theorem isMarkovKernel_gammaExpPosteriorKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsMarkovKernel (gammaExpPosteriorKernel a r) where
  isProbabilityMeasure t := by
    by_cases ht : 0 ≤ t
    · rw [gammaExpPosteriorKernel_apply_of_nonneg a r ht]
      exact isProbabilityMeasure_gammaMeasure (by linarith) (by linarith)
    · rw [gammaExpPosteriorKernel_apply_of_neg a r (not_le.mp ht)]
      exact isProbabilityMeasure_gammaMeasure ha hr

/-- Single-observation gamma--exponential parameter update $(a, r), t \mapsto (a + 1, r + t)$. -/
def gammaExpUpdate (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (p.1 + 1, p.2 + t)

/-- Definitional equality for `ProbabilityTheory.gammaExpUpdate`. -/
theorem gammaExpUpdate_def (p : ℝ × ℝ) (t : ℝ) : gammaExpUpdate p t = (p.1 + 1, p.2 + t) := rfl

/-- First coordinate (incremented shape $a + 1$) of `ProbabilityTheory.gammaExpUpdate`. -/
@[simp, grind =]
theorem gammaExpUpdate_fst (p : ℝ × ℝ) (t : ℝ) : (gammaExpUpdate p t).1 = p.1 + 1 := rfl

/-- Second coordinate (updated rate $r + t$) of `ProbabilityTheory.gammaExpUpdate`. -/
@[simp, grind =]
theorem gammaExpUpdate_snd (p : ℝ × ℝ) (t : ℝ) : (gammaExpUpdate p t).2 = p.2 + t := rfl

/-- Evaluation of `ProbabilityTheory.gammaExpUpdate` on an explicit pair $(a, r)$. -/
@[simp, grind =]
theorem gammaExpUpdate_mk (a r t : ℝ) : gammaExpUpdate (a, r) t = (a + 1, r + t) := rfl

/-- Sequential gamma--exponential parameter update folding `gammaExpUpdate` along $L$. -/
def gammaExpSeqUpdate (p : ℝ × ℝ) (L : List ℝ) : ℝ × ℝ := L.foldl gammaExpUpdate p

/-- Definitional equality for `ProbabilityTheory.gammaExpSeqUpdate`. -/
theorem gammaExpSeqUpdate_def (p : ℝ × ℝ) (L : List ℝ) :
    gammaExpSeqUpdate p L = L.foldl gammaExpUpdate p := rfl

/-- Folding `ProbabilityTheory.gammaExpSeqUpdate` over an empty observation list leaves the
parameters unchanged. -/
@[simp, grind =]
theorem gammaExpSeqUpdate_nil (p : ℝ × ℝ) : gammaExpSeqUpdate p [] = p := rfl

/-- Cons step for `ProbabilityTheory.gammaExpSeqUpdate`. -/
@[simp, grind =]
theorem gammaExpSeqUpdate_cons (p : ℝ × ℝ) (t : ℝ) (L : List ℝ) :
    gammaExpSeqUpdate p (t :: L) = gammaExpSeqUpdate (gammaExpUpdate p t) L := rfl

/-- Batch composition law for `ProbabilityTheory.gammaExpSeqUpdate` over concatenated observation
lists. -/
@[simp]
theorem gammaExpSeqUpdate_append (p : ℝ × ℝ) (L₁ L₂ : List ℝ) :
    gammaExpSeqUpdate p (L₁ ++ L₂) = gammaExpSeqUpdate (gammaExpSeqUpdate p L₁) L₂ := by
  simp only [gammaExpSeqUpdate_def, List.foldl_append]

/-- Closed-form batch formula for `ProbabilityTheory.gammaExpSeqUpdate` along observation list
$L$. -/
theorem gammaExpSeqUpdate_eq (p : ℝ × ℝ) (L : List ℝ) :
    gammaExpSeqUpdate p L = (p.1 + (L.length : ℝ), p.2 + L.sum) := by
  induction L generalizing p with
  | nil => simp
  | cons t tl ih =>
    rw [gammaExpSeqUpdate_cons, ih]
    ext <;> simp only [gammaExpUpdate_fst, gammaExpUpdate_snd, List.length_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_one] <;> ring

/-- Closed-form batch formula for `ProbabilityTheory.gammaExpSeqUpdate` on an explicit pair
$(a, r)$. -/
@[simp]
theorem gammaExpSeqUpdate_mk (a r : ℝ) (L : List ℝ) :
    gammaExpSeqUpdate (a, r) L = (a + (L.length : ℝ), r + L.sum) :=
  gammaExpSeqUpdate_eq (a, r) L

/-- Permutation invariance of `ProbabilityTheory.gammaExpSeqUpdate` along observation lists. -/
theorem gammaExpSeqUpdate_eq_of_perm {L₁ L₂ : List ℝ} (h : L₁.Perm L₂) (p : ℝ × ℝ) :
    gammaExpSeqUpdate p L₁ = gammaExpSeqUpdate p L₂ := by
  rw [gammaExpSeqUpdate_eq, gammaExpSeqUpdate_eq, h.sum_eq, h.length_eq]

/-- A single nonnegative step `gammaExpUpdate (a, r) t` produces
`gammaExpPosteriorKernel a r t`. -/
theorem gammaMeasure_gammaExpUpdate (a r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    gammaMeasure (gammaExpUpdate (a, r) t).1 (gammaExpUpdate (a, r) t).2 =
      gammaExpPosteriorKernel a r t := by
  rw [gammaExpPosteriorKernel_apply_of_nonneg a r ht, gammaExpUpdate_fst, gammaExpUpdate_snd]

/-- Iterating `gammaExpUpdate` along $L$ produces $\mathrm{Gamma}(a + |L|, r + \sum L)$. -/
theorem gammaMeasure_gammaExpSeqUpdate (a r : ℝ) (L : List ℝ) :
    gammaMeasure (gammaExpSeqUpdate (a, r) L).1 (gammaExpSeqUpdate (a, r) L).2 =
      gammaMeasure (a + (L.length : ℝ)) (r + L.sum) := by
  rw [gammaExpSeqUpdate_mk]

/-- Permutation invariance of the sequential gamma--exponential posterior law along $L$. -/
theorem gammaMeasure_gammaExpSeqUpdate_eq_of_perm {L₁ L₂ : List ℝ} (h : L₁.Perm L₂) (p : ℝ × ℝ) :
    gammaMeasure (gammaExpSeqUpdate p L₁).1 (gammaExpSeqUpdate p L₁).2 =
      gammaMeasure (gammaExpSeqUpdate p L₂).1 (gammaExpSeqUpdate p L₂).2 := by
  rw [gammaExpSeqUpdate_eq_of_perm h p]

end Kernels

/-! ### Lomax / generalized Pareto predictive density and Bayes joint reversal -/

section PredictiveAndReversal

/-- Closed-form Lomax density for $\mathrm{GPD}(r / a, 1 / a)$ on $(0, \infty)$:
$(a / (r + t)) (r / (r + t))^a$. -/
theorem generalizedParetoPDFReal_div_inv_eq {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) :
    TauCeti.Probability.generalizedParetoPDFReal (r / a) (1 / a) t =
      (a / (r + t)) * (r / (r + t)) ^ a := by
  have hs : 0 < r / a := div_pos hr ha
  have hxi : (1 / a : ℝ) ≠ 0 := (one_div_pos.mpr ha).ne'
  have hrt : 0 < r + t := add_pos hr ht
  have hbase_eq : 1 + (1 / a) * t / (r / a) = (r + t) / r := by
    field_simp [ha.ne', hr.ne']
  have hbase : 0 < 1 + (1 / a) * t / (r / a) := by
    rw [hbase_eq]; exact div_pos hrt hr
  rw [TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hxi ht hbase, hbase_eq]
  have hexp : -(1 / a)⁻¹ - 1 = -(a + 1) := by field_simp [ha.ne']; ring
  rw [hexp, Real.rpow_neg (div_pos hrt hr).le, Real.div_rpow hrt.le hr.le,
    Real.div_rpow hr.le hrt.le, Real.rpow_add hrt, Real.rpow_add hr]
  simp only [Real.rpow_one]
  field_simp [ha.ne', hr.ne', hrt.ne', (Real.rpow_pos_of_pos hr a).ne',
    (Real.rpow_pos_of_pos hrt a).ne']

/-- Exponential-Gamma mixture representation of the Lomax predictive density on $(0, \infty)$. -/
theorem generalizedParetoPDFReal_div_inv_eq_integral {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) :
    TauCeti.Probability.generalizedParetoPDFReal (r / a) (1 / a) t =
      ∫ lam in Ioi 0, lam * Real.exp (-(lam * t)) * gammaPDFReal a r lam := by
  have hrt : 0 < r + t := add_pos hr ht
  have ha1 : 0 < a + 1 := by linarith
  have hcongr : ∀ lam ∈ Ioi (0 : ℝ),
      lam * Real.exp (-(lam * t)) * gammaPDFReal a r lam =
        (r ^ a / Real.Gamma a) * (lam ^ ((a + 1) - 1) * Real.exp (-((r + t) * lam))) := by
    intro lam hlam
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.out.le]
    have hpow : lam * lam ^ (a - 1) = lam ^ ((a + 1) - 1) := by
      have : lam ^ (a - 1) * lam ^ (1 : ℝ) = lam ^ (a - 1 + 1) :=
        (Real.rpow_add hlam.out _ _).symm
      rw [Real.rpow_one] at this
      calc
        lam * lam ^ (a - 1) = lam ^ (a - 1) * lam := by ring
        _ = lam ^ (a - 1 + 1) := this
        _ = lam ^ ((a + 1) - 1) := by congr 1; ring
    have hexp : Real.exp (-(lam * t)) * Real.exp (-(r * lam)) =
        Real.exp (-((r + t) * lam)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      lam * Real.exp (-(lam * t)) * (r ^ a / Real.Gamma a * lam ^ (a - 1) * Real.exp (-(r * lam))) =
          (r ^ a / Real.Gamma a) * ((lam * lam ^ (a - 1)) *
            (Real.exp (-(lam * t)) * Real.exp (-(r * lam)))) := by ring
      _ = (r ^ a / Real.Gamma a) * (lam ^ ((a + 1) - 1) * Real.exp (-((r + t) * lam))) := by
        rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha1 hrt, Real.Gamma_add_one ha.ne',
    generalizedParetoPDFReal_div_inv_eq ha hr ht, one_div, Real.inv_rpow hrt.le,
    Real.div_rpow hr.le hrt.le, Real.rpow_add hrt, Real.rpow_one]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', hrt.ne', (Real.rpow_pos_of_pos hrt a).ne']

private lemma generalizedParetoMeasure_eq_withDensity_restrict_Ioi (s ξ : ℝ) :
    TauCeti.Probability.generalizedParetoMeasure s ξ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (TauCeti.Probability.generalizedParetoPDF s ξ) := by
  have hae : ∀ᵐ t ∂TauCeti.Probability.generalizedParetoMeasure s ξ, t ∈ Ioi (0 : ℝ) :=
    (TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure s ξ).mono
      fun _ h ↦ h.1
  rw [← restrict_withDensity measurableSet_Ioi,
    ← TauCeti.Probability.generalizedParetoMeasure_eq_withDensity,
    Measure.restrict_eq_self_of_ae_mem hae]

private lemma gammaPDF_mul_exponentialPDF_eq {a r lam t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 < lam) (ht : 0 < t) :
    gammaPDF a r lam * exponentialPDF lam t =
      TauCeti.Probability.generalizedParetoPDF (r / a) (1 / a) t *
        gammaPDF (a + 1) (r + t) lam := by
  have hrt : 0 < r + t := add_pos hr ht
  have hgp_nn : 0 ≤ (a / (r + t)) * (r / (r + t)) ^ a := by positivity
  have hpdf1_nn : 0 ≤ r ^ a / Real.Gamma a * lam ^ (a - 1) * Real.exp (-(r * lam)) := by
    rw [← TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le]
    exact gammaPDFReal_nonneg ha hr lam
  rw [gammaPDF_of_nonneg hlam.le, exponentialPDF_of_nonneg ht.le,
    TauCeti.Probability.generalizedParetoPDF_eq_ofReal,
    generalizedParetoPDFReal_div_inv_eq ha hr ht, gammaPDF_of_nonneg hlam.le,
    ← ENNReal.ofReal_mul hpdf1_nn, ← ENNReal.ofReal_mul hgp_nn]
  congr 1
  have hpow : lam ^ (a - 1) * lam = lam ^ ((a + 1) - 1) := by
    have : lam ^ (a - 1) * lam ^ (1 : ℝ) = lam ^ (a - 1 + 1) :=
      (Real.rpow_add hlam _ _).symm
    rw [Real.rpow_one] at this
    rw [this]; congr 1; ring
  have hexp : Real.exp (-(r * lam)) * Real.exp (-(lam * t)) =
      Real.exp (-((r + t) * lam)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.Gamma_add_one ha.ne', Real.div_rpow hr.le hrt.le,
    Real.rpow_add hrt, Real.rpow_one]
  calc
    r ^ a / Real.Gamma a * lam ^ (a - 1) * Real.exp (-(r * lam)) * (lam * Real.exp (-(lam * t))) =
        r ^ a / Real.Gamma a * ((lam ^ (a - 1) * lam) *
          (Real.exp (-(r * lam)) * Real.exp (-(lam * t)))) := by ring
    _ = r ^ a / Real.Gamma a * (lam ^ ((a + 1) - 1) * Real.exp (-((r + t) * lam))) := by
        rw [hpow, hexp]
    _ = a / (r + t) * (r ^ a / (r + t) ^ a) *
          ((r + t) ^ a * (r + t) / (a * Real.Gamma a) *
            lam ^ ((a + 1) - 1) * Real.exp (-((r + t) * lam))) := by
        field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne', hrt.ne',
          (Real.rpow_pos_of_pos hrt a).ne']

/-- Exact continuous-observation Bayes joint reversal for the gamma--exponential hierarchy:
for $a, r > 0$,
$(\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Exp}}).\mathrm{map}\,\mathrm{Prod.swap} =
\mathrm{GPD}(r / a, 1 / a) \otimes \kappa^\ast_{\mathrm{GE}, a, r}$. -/
theorem map_swap_compProd_gammaMeasure_clampedExpKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r ⊗ₘ clampedExpKernel).map Prod.swap =
      TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) ⊗ₘ
        gammaExpPosteriorKernel a r := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hr ha) (1 / a)
  let _ := isMarkovKernel_gammaExpPosteriorKernel ha hr
  apply Measure.ext_prod
  intro B A hB hA
  rw [Measure.map_apply measurable_swap (hB.prod hA), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r,
    generalizedParetoMeasure_eq_withDensity_restrict_Ioi (r / a) (1 / a),
    setLIntegral_withDensity_eq_setLIntegral_mul _ (TauCeti.Probability.measurable_gammaPDF a r)
      (clampedExpKernel.measurable_coe hB) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (TauCeti.Probability.measurable_generalizedParetoPDF (r / a) (1 / a))
      ((gammaExpPosteriorKernel a r).measurable_coe hA) hB]
  let μ₁ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).restrict A
  let μ₂ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).restrict B
  have hIoi₁ : ∀ᵐ lam ∂μ₁, lam ∈ Ioi (0 : ℝ) :=
    ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_Ioi)
  have hIoi₂ : ∀ᵐ t ∂μ₂, t ∈ Ioi (0 : ℝ) :=
    ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_Ioi)
  have hlhs_congr :
      (∫⁻ lam, gammaPDF a r lam * clampedExpKernel lam B ∂μ₁) =
        ∫⁻ lam, (∫⁻ t, gammaPDF a r lam * exponentialPDF lam t ∂μ₂) ∂μ₁ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hIoi₁] with lam hlam
    rw [clampedExpKernel_apply_of_pos hlam.out,
      TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi lam,
      withDensity_apply _ hB]
    have hexp_meas : Measurable (exponentialPDF lam) := by
      change Measurable (gammaPDF 1 lam)
      exact TauCeti.Probability.measurable_gammaPDF 1 lam
    exact (lintegral_const_mul _ hexp_meas).symm
  have hrhs_congr :
      (∫⁻ t, TauCeti.Probability.generalizedParetoPDF (r / a) (1 / a) t *
          gammaExpPosteriorKernel a r t A ∂μ₂) =
        ∫⁻ t, (∫⁻ lam, TauCeti.Probability.generalizedParetoPDF (r / a) (1 / a) t *
          gammaPDF (a + 1) (r + t) lam ∂μ₁) ∂μ₂ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hIoi₂] with t ht
    rw [gammaExpPosteriorKernel_apply_of_nonneg a r ht.out.le,
      TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (a + 1) (r + t),
      withDensity_apply _ hA]
    exact (lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF (a + 1) (r + t))).symm
  change (∫⁻ lam, gammaPDF a r lam * clampedExpKernel lam B ∂μ₁) =
    ∫⁻ t, TauCeti.Probability.generalizedParetoPDF (r / a) (1 / a) t *
      gammaExpPosteriorKernel a r t A ∂μ₂
  rw [hlhs_congr, hrhs_congr]
  have hmeas_lhs : Measurable (Function.uncurry fun lam t ↦
      gammaPDF a r lam * exponentialPDF lam t) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ gammaPDF a r p.1 :=
      (TauCeti.Probability.measurable_gammaPDF a r).comp measurable_fst
    have h2 : Measurable fun p : ℝ × ℝ ↦ exponentialPDF p.1 p.2 := by
      have : (fun p : ℝ × ℝ ↦ exponentialPDF p.1 p.2) =
          (fun q : (ℝ × ℝ) × ℝ ↦ gammaPDF q.1.1 q.1.2 q.2) ∘
            (fun p : ℝ × ℝ ↦ (((1 : ℝ), p.1), p.2)) := rfl
      rw [this]
      exact TauCeti.Probability.measurable_uncurry_gammaPDF.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact h1.mul h2
  rw [lintegral_lintegral_swap hmeas_lhs.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hIoi₂] with t ht
  refine lintegral_congr_ae ?_
  filter_upwards [hIoi₁] with lam hlam
  exact gammaPDF_mul_exponentialPDF_eq ha hr hlam.out ht.out

/-- Second marginal of $\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Exp}}$ ($a, r > 0$) is
the generalized Pareto law $\mathrm{GPD}(r / a, 1 / a)$. -/
theorem snd_compProd_gammaMeasure_clampedExpKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r ⊗ₘ clampedExpKernel).snd =
      TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hr ha) (1 / a)
  let _ := isMarkovKernel_gammaExpPosteriorKernel ha hr
  have hfst := congrArg Measure.fst (map_swap_compProd_gammaMeasure_clampedExpKernel ha hr)
  rw [Measure.fst_compProd] at hfst
  rw [← hfst, Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]
  rfl

/-- Mixing `clampedExpKernel` against `gammaMeasure a r` ($a, r > 0$) yields
$\mathrm{GPD}(r / a, 1 / a)$. -/
theorem bind_gammaMeasure_clampedExpKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r).bind clampedExpKernel =
      TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  rw [← Measure.snd_compProd, snd_compProd_gammaMeasure_clampedExpKernel ha hr]

end PredictiveAndReversal

/-! ### Posterior moments, Diaconis--Ylvisaker formulas, total expectation, and `condDistrib` -/

section MomentsAndCondDistrib

private lemma integral_integral_of_map_swap_compProd_eq_cont
    {Θ K E : Type*} [MeasurableSpace Θ] [MeasurableSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : Measure Θ} [SFinite π] {κ : Kernel Θ K} [IsMarkovKernel κ]
    {m : Measure K} [SFinite m] {κ' : Kernel K Θ} [IsSFiniteKernel κ']
    (hrev : (π ⊗ₘ κ).map Prod.swap = m ⊗ₘ κ') {f : Θ → E} (hf : Integrable f π) :
    ∫ k, (∫ θ, f θ ∂κ' k) ∂m = ∫ θ, f θ ∂π := by
  have hfst : (π ⊗ₘ κ).fst = π := Measure.fst_compProd π κ
  have hf_fst_meas : Integrable f (π ⊗ₘ κ).fst := hfst.symm ▸ hf
  have hf_swap : Integrable (fun w : K × Θ ↦ f w.2) ((π ⊗ₘ κ).map Prod.swap) := by
    change Integrable (fun w : K × Θ ↦ f w.2) ((π ⊗ₘ κ).map MeasurableEquiv.prodComm)
    rw [MeasurableEquiv.prodComm.measurableEmbedding.integrable_map_iff]
    exact (integrable_map_measure hf_fst_meas.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hf_fst_meas
  have hf_rev : Integrable (fun w : K × Θ ↦ f w.2) (m ⊗ₘ κ') := hrev ▸ hf_swap
  rw [← Measure.integral_compProd hf_rev, ← hrev]
  change ∫ w, f w.2 ∂((π ⊗ₘ κ).map MeasurableEquiv.prodComm) = _
  rw [MeasurableEquiv.prodComm.measurableEmbedding.integral_map]
  exact (integral_map measurable_fst.aemeasurable hf_fst_meas.aestronglyMeasurable).symm.trans
    (congrArg (fun μ ↦ ∫ θ, f θ ∂μ) hfst)

/-- If $(\Lambda, T)$ has joint law $\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Exp}}$
($a, r > 0$), then $T$ has marginal law $\mathrm{GPD}(r / a, 1 / a)$. -/
theorem map_eq_generalizedParetoMeasure_of_map_prod_eq_compProd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ T : Ω → ℝ}
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hΛ : AEMeasurable Λ P) (hT : AEMeasurable T P)
    (hjoint : P.map (fun ω ↦ (Λ ω, T ω)) = gammaMeasure a r ⊗ₘ clampedExpKernel) :
    P.map T = TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) := by
  rw [← Measure.snd_map_prodMk₀ hΛ hT, hjoint, snd_compProd_gammaMeasure_clampedExpKernel ha hr]

/-- Under $(\Lambda, T) \sim \mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Exp}}$ ($a, r > 0$),
`condDistrib Λ T P` agrees $\mathrm{GPD}(r / a, 1 / a)$-almost everywhere with
`gammaExpPosteriorKernel a r`. -/
theorem condDistrib_ae_eq_gammaExpPosteriorKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Λ T : Ω → ℝ}
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hΛ : AEMeasurable Λ P) (hT : AEMeasurable T P)
    (hjoint : P.map (fun ω ↦ (Λ ω, T ω)) = gammaMeasure a r ⊗ₘ clampedExpKernel) :
    condDistrib Λ T P =ᵐ[TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a)]
      gammaExpPosteriorKernel a r := by
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hr ha) (1 / a)
  let _ := isMarkovKernel_gammaExpPosteriorKernel ha hr
  have hPT : P.map T = TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) :=
    map_eq_generalizedParetoMeasure_of_map_prod_eq_compProd ha hr hΛ hT hjoint
  have hswap : P.map (fun ω ↦ (T ω, Λ ω)) = P.map T ⊗ₘ gammaExpPosteriorKernel a r := by
    rw [show P.map (fun ω ↦ (T ω, Λ ω)) = (P.map (fun ω ↦ (Λ ω, T ω))).map Prod.swap by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hΛ.prodMk hT)]; rfl,
      hjoint, map_swap_compProd_gammaMeasure_clampedExpKernel ha hr, hPT]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hT hΛ hswap
  rwa [hPT] at hae

/-- Posterior mean under `gammaExpPosteriorKernel a r t` for $a, r > 0$ and $t \ge 0$. -/
theorem integral_id_gammaExpPosteriorKernel {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ lam, lam ∂gammaExpPosteriorKernel a r t = (a + 1) / (r + t) := by
  rw [gammaExpPosteriorKernel_apply_of_nonneg a r ht,
    TauCeti.Probability.integral_id_gammaMeasure (by linarith) (by linarith)]

/-- Posterior variance under `gammaExpPosteriorKernel a r t` for $a, r > 0$ and $t \ge 0$. -/
theorem variance_id_gammaExpPosteriorKernel {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    variance id (gammaExpPosteriorKernel a r t) = (a + 1) / (r + t) ^ 2 := by
  rw [gammaExpPosteriorKernel_apply_of_nonneg a r ht,
    TauCeti.Probability.variance_id_gammaMeasure (by linarith) (by linarith)]

/-- Posterior mean of $\lambda^{-1}$ under `gammaExpPosteriorKernel a r t` for $a, r > 0$ and
$t \ge 0$. -/
theorem integral_inv_gammaExpPosteriorKernel {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ lam, lam⁻¹ ∂gammaExpPosteriorKernel a r t = (r + t) / a := by
  have h1 : ((1 : ℕ) : ℝ) < a + 1 := by simp [ha]
  have hinv := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := a + 1)
    (r := r + t) (by linarith) 1 h1
  simp only [pow_one, Nat.cast_one, add_sub_cancel_right] at hinv
  rw [gammaExpPosteriorKernel_apply_of_nonneg a r ht, hinv, Real.Gamma_add_one ha.ne']
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']

/-- Diaconis--Ylvisaker affine convex-combination formula for the posterior mean of $\lambda^{-1}$
when $a > 1$, $r > 0$, and $t \ge 0$. -/
theorem integral_inv_gammaExpPosteriorKernel_eq_affine {a r t : ℝ}
    (ha : 1 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ lam, lam⁻¹ ∂gammaExpPosteriorKernel a r t =
      ((a - 1) / a) * (r / (a - 1)) + (1 / a) * t := by
  have ha0 : 0 < a := by linarith
  have ham1 : a - 1 ≠ 0 := by linarith
  rw [integral_inv_gammaExpPosteriorKernel ha0 hr ht]
  field_simp [ha0.ne', ham1]

/-- Law of total expectation for the gamma--exponential--generalized-Pareto hierarchy ($a, r > 0$)
and any $\mathrm{Gamma}(a, r)$-integrable observable $f$. -/
theorem integral_generalizedParetoMeasure_integral_gammaExpPosteriorKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {f : ℝ → E} (hf : Integrable f (gammaMeasure a r)) :
    ∫ t, (∫ lam, f lam ∂gammaExpPosteriorKernel a r t)
        ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) =
      ∫ lam, f lam ∂gammaMeasure a r := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hr ha) (1 / a)
  let _ := isMarkovKernel_gammaExpPosteriorKernel ha hr
  exact integral_integral_of_map_swap_compProd_eq_cont
    (map_swap_compProd_gammaMeasure_clampedExpKernel ha hr) hf

/-- Law of total expectation specialized to $f = \mathrm{id}$ for the
gamma--exponential--generalized-Pareto hierarchy ($a, r > 0$). -/
theorem integral_generalizedParetoMeasure_integral_id_gammaExpPosteriorKernel
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t, (∫ lam, lam ∂gammaExpPosteriorKernel a r t)
        ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) = a / r := by
  have hint : Integrable (fun lam : ℝ ↦ lam) (gammaMeasure a r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  rw [integral_generalizedParetoMeasure_integral_gammaExpPosteriorKernel ha hr hint,
    TauCeti.Probability.integral_id_gammaMeasure ha hr]

/-- Exact first-moment integrability threshold $a > 1$ for the Lomax predictive law
$\mathrm{GPD}(r / a, 1 / a)$. -/
theorem integrable_id_generalizedParetoMeasure_div_inv_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable id (TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a)) ↔ 1 < a := by
  rw [TauCeti.Probability.integrable_id_generalizedParetoMeasure_iff (div_pos hr ha),
    div_lt_one ha]

/-- Predictive mean $r / (a - 1)$ of $\mathrm{GPD}(r / a, 1 / a)$ when $a > 1$ and $r > 0$. -/
theorem integral_id_generalizedParetoMeasure_div_inv {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    ∫ t, t ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) = r / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have h1a : 1 / a < 1 := (div_lt_one ha0).mpr ha
  rw [TauCeti.Probability.integral_id_generalizedParetoMeasure (div_pos hr ha0) h1a]
  field_simp [ha0.ne', (by linarith : a - 1 ≠ 0)]

/-- Law of total expectation for $\lambda^{-1}$ when $a > 1$ and $r > 0$. -/
theorem integral_generalizedParetoMeasure_integral_inv_gammaExpPosteriorKernel
    {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    ∫ t, (∫ lam, lam⁻¹ ∂gammaExpPosteriorKernel a r t)
        ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) = r / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have hint : Integrable (fun lam : ℝ ↦ lam⁻¹) (gammaMeasure a r) := by
    simpa only [pow_one] using
      (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff ha0 hr 1).mpr
        (by exact_mod_cast ha)
  have hval := TauCeti.Probability.integral_inv_pow_gammaMeasure hr 1
    (by exact_mod_cast ha)
  simp only [pow_one, Nat.cast_one] at hval
  have hGa : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
    calc
      Real.Gamma a = Real.Gamma ((a - 1) + 1) := by congr 1; ring
      _ = (a - 1) * Real.Gamma (a - 1) := Real.Gamma_add_one (by linarith)
  rw [integral_generalizedParetoMeasure_integral_gammaExpPosteriorKernel ha0 hr hint, hval, hGa]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < a - 1)).ne']

end MomentsAndCondDistrib

/-! ### Truncated linear payoff expectation under the Lomax predictive law -/

section TruncatedPayoff

/-- Integrability of the capped linear payoff $t \mapsto \max(1 - t / d, 0)$ under
$\mathrm{GPD}(r / a, 1 / a)$ for all $a, r, d > 0$. -/
theorem integrable_max_one_sub_div_generalizedParetoMeasure
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    Integrable (fun t ↦ max (1 - t / d) 0)
      (TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hr ha) (1 / a)
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
    (r / a) (1 / a)] with t ht
  have hle : 1 - t / d ≤ 1 := sub_le_self 1 (div_nonneg ht.1.le hd.le)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le hle zero_le_one

private lemma integral_max_one_sub_div_generalizedParetoMeasure_eq_intervalIntegral
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) =
      ∫ t in (0 : ℝ)..d, (1 - t / d) * ((a / (r + t)) * (r / (r + t)) ^ a) := by
  rw [TauCeti.Probability.integral_generalizedParetoMeasure_eq]
  simp_rw [smul_eq_mul]
  have hcompl : ∀ t ∉ Ioc (0 : ℝ) d,
      TauCeti.Probability.generalizedParetoPDFReal (r / a) (1 / a) t * max (1 - t / d) 0 = 0 := by
    intro t ht
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [TauCeti.Probability.generalizedParetoPDFReal_of_nonpos ht0, zero_mul]
    · have htd : d < t := by
        by_contra hle
        exact ht ⟨ht0, not_lt.mp hle⟩
      have hsub : 1 - t / d ≤ 0 := sub_nonpos.mpr ((one_le_div hd).mpr htd.le)
      rw [max_eq_right hsub, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le hd.le]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [uIoc_of_le hd.le] at ht
  have hsub : 0 ≤ 1 - t / d := sub_nonneg.mpr ((div_le_one hd).mpr ht.2)
  rw [max_eq_left hsub, generalizedParetoPDFReal_div_inv_eq ha hr ht.1, mul_comm]

/-- Set-integral representation of the capped linear payoff expectation on $(0, \infty)$ for
$a, r > 0$. -/
theorem integral_max_one_sub_div_generalizedParetoMeasure_eq_integral_Ioi
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) =
      ∫ t in Ioi 0, max (1 - t / d) 0 * ((a / (r + t)) * (r / (r + t)) ^ a) := by
  rw [TauCeti.Probability.integral_generalizedParetoMeasure_eq]
  simp_rw [smul_eq_mul]
  have hcompl : ∀ t ∉ Ioi (0 : ℝ),
      TauCeti.Probability.generalizedParetoPDFReal (r / a) (1 / a) t * max (1 - t / d) 0 = 0 := by
    intro t ht
    rw [TauCeti.Probability.generalizedParetoPDFReal_of_nonpos (not_lt.mp ht), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [generalizedParetoPDFReal_div_inv_eq ha hr ht, mul_comm]

/-- Closed-form capped linear payoff expectation under $\mathrm{GPD}(r / a, 1 / a)$ for
$a \ne 1$ ($a, r, d > 0$). -/
theorem integral_max_one_sub_div_generalizedParetoMeasure
    {a r d : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hr : 0 < r) (hd : 0 < d) :
    ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) =
      1 - (r / (d * (a - 1))) * (1 - (r / (r + d)) ^ (a - 1)) := by
  rw [integral_max_one_sub_div_generalizedParetoMeasure_eq_intervalIntegral ha hr hd]
  let F : ℝ → ℝ := fun t ↦
    -((d + r) / d) * r ^ a * (r + t) ^ (-a) + (a * r ^ a / (d * (a - 1))) * (r + t) ^ (1 - a)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) d,
      HasDerivAt F ((1 - t / d) * ((a / (r + t)) * (r / (r + t)) ^ a)) t := by
    intro t ht
    rw [uIcc_of_le hd.le] at ht
    have hrt : 0 < r + t := add_pos_of_pos_of_nonneg hr ht.1
    have h1 : HasDerivAt (fun x ↦ r + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add r
    have h2 : HasDerivAt (fun x ↦ (r + x) ^ (-a)) ((-a) * (r + t) ^ (-a - 1)) t := by
      convert (h1.rpow_const (p := -a) (Or.inl hrt.ne')) using 1
      ring
    have h3 : HasDerivAt (fun x ↦ (r + x) ^ (1 - a)) ((1 - a) * (r + t) ^ (1 - a - 1)) t := by
      convert (h1.rpow_const (p := 1 - a) (Or.inl hrt.ne')) using 1
      ring
    convert ((h2.const_mul (-((d + r) / d) * r ^ a)).add
      (h3.const_mul (a * r ^ a / (d * (a - 1))))) using 1
    have hexp1 : 1 - a - 1 = -a := by ring
    have hpow_step : (r + t) ^ (-a) = (r + t) * (r + t) ^ (-a - 1) := by
      have : (r + t) ^ (1 : ℝ) * (r + t) ^ (-a - 1) = (r + t) ^ (1 + (-a - 1)) :=
        (Real.rpow_add hrt _ _).symm
      rw [Real.rpow_one] at this
      rw [this]; congr 1; ring
    have hpow_neg : (r + t) ^ (-a - 1) = ((r + t) ^ a * (r + t))⁻¹ := by
      rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hrt.le, Real.rpow_add hrt, Real.rpow_one]
    rw [hexp1, hpow_step, hpow_neg, Real.div_rpow hr.le hrt.le]
    field_simp [hd.ne', hrt.ne', (sub_ne_zero.mpr ha1), (Real.rpow_pos_of_pos hrt a).ne']
    ring
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t / d) * ((a / (r + t)) * (r / (r + t)) ^ a)) volume 0 d := by
    refine ContinuousOn.intervalIntegrable_of_Icc hd.le ?_
    have hc1 : ContinuousOn (fun t : ℝ ↦ 1 - t / d) (Icc 0 d) :=
      continuousOn_const.sub (continuousOn_id.div_const d)
    have hc2 : ContinuousOn (fun t : ℝ ↦ a / (r + t)) (Icc 0 d) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t (ht : t ∈ Icc (0 : ℝ) d) ↦ (add_pos_of_pos_of_nonneg hr ht.1).ne')
    have hc3 : ContinuousOn (fun t : ℝ ↦ (r / (r + t)) ^ a) (Icc 0 d) :=
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t (ht : t ∈ Icc (0 : ℝ) d) ↦ (add_pos_of_pos_of_nonneg hr ht.1).ne')).rpow_const
        (fun t (ht : t ∈ Icc (0 : ℝ) d) ↦
          Or.inl (div_pos hr (add_pos_of_pos_of_nonneg hr ht.1)).ne')
    exact hc1.mul (hc2.mul hc3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrd : 0 < r + d := add_pos hr hd
  dsimp only [F]
  rw [add_zero, Real.rpow_neg hr.le, show (1 - a : ℝ) = -(a - 1) by ring, Real.rpow_neg hr.le,
    Real.rpow_neg hrd.le, Real.rpow_neg hrd.le, Real.div_rpow hr.le hrd.le]
  have hrpow_sum : r ^ (a - 1) * r = r ^ a := by
    have h := (Real.rpow_add hr (a - 1) 1).symm
    rwa [Real.rpow_one, sub_add_cancel] at h
  have hrdpow_sum : (r + d) ^ (a - 1) * (r + d) = (r + d) ^ a := by
    have h := (Real.rpow_add hrd (a - 1) 1).symm
    rwa [Real.rpow_one, sub_add_cancel] at h
  rw [← hrpow_sum, ← hrdpow_sum]
  field_simp [hd.ne', hr.ne', hrd.ne', (sub_ne_zero.mpr ha1),
    (Real.rpow_pos_of_pos hr (a - 1)).ne', (Real.rpow_pos_of_pos hrd (a - 1)).ne']
  ring

/-- Closed-form capped linear payoff expectation under $\mathrm{GPD}(r, 1)$ (i.e. $a = 1$,
$r, d > 0$). -/
theorem integral_max_one_sub_div_generalizedParetoMeasure_one
    {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure r 1 =
      1 - (r / d) * Real.log (1 + d / r) := by
  have h1 : TauCeti.Probability.generalizedParetoMeasure r 1 =
      TauCeti.Probability.generalizedParetoMeasure (r / 1) (1 / 1) := by simp
  rw [h1, integral_max_one_sub_div_generalizedParetoMeasure_eq_intervalIntegral one_pos hr hd]
  let G : ℝ → ℝ := fun t ↦ -((d + r) / d) * r * (r + t)⁻¹ - (r / d) * Real.log (r + t)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) d,
      HasDerivAt G ((1 - t / d) * ((1 / (r + t)) * (r / (r + t)) ^ (1 : ℝ))) t := by
    intro t ht
    rw [uIcc_of_le hd.le] at ht
    have hrt : 0 < r + t := add_pos_of_pos_of_nonneg hr ht.1
    have h1d : HasDerivAt (fun x ↦ r + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add r
    have hinv : HasDerivAt (fun x ↦ (r + x)⁻¹) (-(r + t) ^ 2)⁻¹ t := by
      convert h1d.inv hrt.ne' using 1
      field_simp [hrt.ne']
    have hlog : HasDerivAt (fun x ↦ Real.log (r + x)) (r + t)⁻¹ t := by
      convert h1d.log hrt.ne' using 1
      ring
    convert ((hinv.const_mul (-((d + r) / d) * r)).sub (hlog.const_mul (r / d))) using 1
    rw [Real.rpow_one]
    field_simp [hd.ne', hrt.ne']
    ring
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t / d) * ((1 / (r + t)) * (r / (r + t)) ^ (1 : ℝ))) volume 0 d := by
    refine ContinuousOn.intervalIntegrable_of_Icc hd.le ?_
    have hc1 : ContinuousOn (fun t : ℝ ↦ 1 - t / d) (Icc 0 d) :=
      continuousOn_const.sub (continuousOn_id.div_const d)
    have hc2 : ContinuousOn (fun t : ℝ ↦ 1 / (r + t)) (Icc 0 d) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t (ht : t ∈ Icc (0 : ℝ) d) ↦ (add_pos_of_pos_of_nonneg hr ht.1).ne')
    have hc3' : ContinuousOn (fun t : ℝ ↦ r / (r + t)) (Icc 0 d) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t (ht : t ∈ Icc (0 : ℝ) d) ↦ (add_pos_of_pos_of_nonneg hr ht.1).ne')
    have hc3 : ContinuousOn (fun t : ℝ ↦ (r / (r + t)) ^ (1 : ℝ)) (Icc 0 d) := by
      simpa only [Real.rpow_one] using hc3'
    exact hc1.mul (hc2.mul hc3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrd : 0 < r + d := add_pos hr hd
  have hlog_eq : Real.log (r + d) - Real.log r = Real.log (1 + d / r) := by
    rw [← Real.log_div hrd.ne' hr.ne']
    congr 1
    field_simp [hr.ne']
  dsimp only [G]
  rw [add_zero]
  calc
    -((d + r) / d) * r * (r + d)⁻¹ - r / d * Real.log (r + d) -
        (-((d + r) / d) * r * r⁻¹ - r / d * Real.log r) =
        (1 + r / d - r / d) - (r / d) * (Real.log (r + d) - Real.log r) := by
        field_simp [hd.ne', hr.ne', hrd.ne']; ring
    _ = 1 - (r / d) * Real.log (1 + d / r) := by rw [hlog_eq]; ring

/-- Strict positivity of the capped linear payoff expectation under $\mathrm{GPD}(r / a, 1 / a)$
for $a, r, d > 0$. -/
theorem integral_max_one_sub_div_generalizedParetoMeasure_pos
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    0 < ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) := by
  let μ := TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a)
  have hint := integrable_max_one_sub_div_generalizedParetoMeasure ha hr hd
  rw [integral_pos_iff_support_of_nonneg (f := fun t : ℝ ↦ max (1 - t / d) 0)
    (fun _ ↦ le_max_right _ _) hint]
  have hmem : d / 2 ∈ μ.support := by
    rw [TauCeti.Probability.support_generalizedParetoMeasure (div_pos hr ha) (1 / a),
      ite_eq_left (one_div_pos.mpr ha).le]
    exact (half_pos hd).le
  have hpos : 0 < μ (Ioo 0 d) :=
    (Measure.mem_support_iff_forall (d / 2)).mp hmem (Ioo 0 d)
      (isOpen_Ioo.mem_nhds ⟨half_pos hd, half_lt_self hd⟩)
  refine hpos.trans_le (measure_mono fun t ht ↦ ?_)
  rw [Function.mem_support, ne_eq, max_eq_right_iff, not_le, sub_pos, div_lt_one hd]
  exact ht.2

/-- Strict upper bound $< 1$ on the capped linear payoff expectation under
$\mathrm{GPD}(r / a, 1 / a)$ for $a, r, d > 0$. -/
theorem integral_max_one_sub_div_generalizedParetoMeasure_lt_one
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) < 1 := by
  let μ := TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure (div_pos hr ha) (1 / a)
  have hf := integrable_max_one_sub_div_generalizedParetoMeasure ha hr hd
  have hg : Integrable (fun t ↦ 1 - max (1 - t / d) 0) μ := (integrable_const 1).sub hf
  have hpos_ae : ∀ᵐ t ∂μ, 0 < 1 - max (1 - t / d) 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
      (r / a) (1 / a)] with t ht
    rw [sub_pos, max_lt_iff]
    exact ⟨sub_lt_self 1 (div_pos ht.1 hd), one_pos⟩
  have hpos : 0 < ∫ t, (1 - max (1 - t / d) 0) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (f := fun t : ℝ ↦ 1 - max (1 - t / d) 0)
      (hpos_ae.mono fun _ h ↦ h.le) hg]
    have hsupp : μ (Function.support (fun t ↦ 1 - max (1 - t / d) 0)) = 1 := by
      have hae : ∀ᵐ t ∂μ, t ∈ Function.support (fun t ↦ 1 - max (1 - t / d) 0) :=
        hpos_ae.mono fun _ h ↦ ne_of_gt h
      rw [← measure_univ (μ := μ)]
      exact measure_congr (Filter.eventuallyEqSet_univ.mpr hae)
    rw [hsupp]; exact one_pos
  rw [integral_sub (integrable_const 1) hf, integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- Iterated conditional expectation representation of the capped linear payoff expectation across
the prior $\mathrm{Gamma}(a, r)$ and likelihood `clampedExpKernel`. -/
theorem integral_gammaMeasure_integral_clampedExpKernel_max_one_sub_div
    {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    ∫ lam, (∫ t, max (1 - t / d) 0 ∂clampedExpKernel lam) ∂gammaMeasure a r =
      ∫ t, max (1 - t / d) 0 ∂TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  have hf_snd : Integrable (fun p : ℝ × ℝ ↦ max (1 - p.2 / d) 0)
      (gammaMeasure a r ⊗ₘ clampedExpKernel) := by
    have hsnd : (gammaMeasure a r ⊗ₘ clampedExpKernel).snd =
        TauCeti.Probability.generalizedParetoMeasure (r / a) (1 / a) :=
      snd_compProd_gammaMeasure_clampedExpKernel ha hr
    have hmeas_int : Integrable (fun t ↦ max (1 - t / d) 0)
        ((gammaMeasure a r ⊗ₘ clampedExpKernel).map Prod.snd) := by
      rw [← Measure.snd, hsnd]
      exact integrable_max_one_sub_div_generalizedParetoMeasure ha hr hd
    exact (integrable_map_measure hmeas_int.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hmeas_int
  rw [← Measure.integral_compProd hf_snd]
  change ∫ p, max (1 - p.2 / d) 0 ∂(gammaMeasure a r ⊗ₘ clampedExpKernel) = _
  rw [← integral_map measurable_snd.aemeasurable
    (by fun_prop : Continuous fun t : ℝ ↦ max (1 - t / d) 0).aestronglyMeasurable]
  change ∫ t, max (1 - t / d) 0 ∂(gammaMeasure a r ⊗ₘ clampedExpKernel).snd = _
  rw [snd_compProd_gammaMeasure_clampedExpKernel ha hr]

end TruncatedPayoff

/-! ### Non-vacuity and sharpness witnesses -/

section Witness

/-- Non-vacuity and heavy-tail sharpness witness on $\mathbb{R}$: under $\mathrm{Gamma}(1, 1)$,
observing $t = 2$ updates the posterior to $\mathrm{Gamma}(2, 3)$ with mean $2 / 3 \ne 1$, while
the predictive law $\mathrm{GPD}(1, 1)$ is a probability measure whose mean fails to exist,
contrasting with $(a, r) = (2, 1)$ where $\mathrm{GPD}(1 / 2, 1 / 2)$ has finite mean $1$. -/
theorem gammaExpPosteriorKernel_ne_prior_witness :
    gammaExpPosteriorKernel 1 1 2 = gammaMeasure 2 3 ∧
      ∫ lam, lam ∂gammaExpPosteriorKernel 1 1 2 = 2 / 3 ∧
      gammaExpPosteriorKernel 1 1 2 ≠ gammaMeasure 1 1 ∧
      IsProbabilityMeasure (TauCeti.Probability.generalizedParetoMeasure 1 1) ∧
      ¬ Integrable id (TauCeti.Probability.generalizedParetoMeasure 1 1) ∧
      ∫ t, t ∂TauCeti.Probability.generalizedParetoMeasure (1 / 2) (1 / 2) = 1 := by
  have hpost : gammaExpPosteriorKernel 1 1 2 = gammaMeasure 2 3 := by
    rw [gammaExpPosteriorKernel_apply_of_nonneg 1 1 (by norm_num)]
    norm_num
  have hmean : ∫ lam, lam ∂gammaExpPosteriorKernel 1 1 2 = 2 / 3 := by
    rw [integral_id_gammaExpPosteriorKernel one_pos one_pos (by norm_num)]
    norm_num
  have hne : gammaExpPosteriorKernel 1 1 2 ≠ gammaMeasure 1 1 := by
    intro hEq
    have hc := congrArg (fun μ : Measure ℝ ↦ ∫ lam, lam ∂μ) hEq
    simp only [hmean, TauCeti.Probability.integral_id_gammaMeasure one_pos one_pos] at hc
    norm_num at hc
  have hprob : IsProbabilityMeasure (TauCeti.Probability.generalizedParetoMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure one_pos 1
  have hnotint : ¬ Integrable id (TauCeti.Probability.generalizedParetoMeasure 1 1) := by
    rw [TauCeti.Probability.integrable_id_generalizedParetoMeasure_iff one_pos]
    exact lt_irrefl 1
  have hmean2 : ∫ t, t ∂TauCeti.Probability.generalizedParetoMeasure (1 / 2) (1 / 2) = 1 := by
    rw [integral_id_generalizedParetoMeasure_div_inv (a := 2) (r := 1) one_lt_two one_pos]
    norm_num
  exact ⟨hpost, hmean, hne, hprob, hnotint, hmean2⟩

end Witness

end ProbabilityTheory
