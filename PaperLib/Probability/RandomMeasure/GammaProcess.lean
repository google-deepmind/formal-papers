module

public import PaperLib.Probability.RandomMeasure.CompletelyRandom
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Heterogeneous Gamma Processes and Small-Ball Estimates

Spatial **gamma processes** $\Gamma(\alpha, \beta; \mu)$ on arbitrary measurable spaces `(X, 𝒜)`
with measurable shape density `α : X → ℝ`, heterogeneous rate function `β : X → ℝ`, and base
measure `μ : Measure X`: Frullani/Gamma Lévy–Khintchine integral, Gamma Lévy intensity, Laplace
functional, law uniqueness, complete randomness, constructive existence via Poisson Lévy–Itô jump
integrals, expected measure, disjoint-partition independence, constant-rate `gammaMeasure`
marginals, residual intensity splitting, 1D Gamma interval lower bounds, heterogeneous small-ball
lower bounds, and `[Nontrivial]` witnesses on `ℝ`.

## Main declarations

- Frullani / Gamma Lévy integrals: `lintegral_one_sub_exp_mul_inv_exp_neg_Ioi`,
  `integral_one_sub_exp_mul_inv_exp_neg_Ioi`, `lintegral_one_sub_expNeg_mul_gammaKernel`.
- Gamma Lévy intensity: `gammaProcessLevyDensity`, `gammaLevyIntensity`,
  `sigmaFinite_gammaLevyIntensity`, `lintegral_gammaLevyIntensity`.
- Heterogeneous Gamma processes: `gammaProcessLaplace`, `IsGammaProcess`,
  `IsGammaProcess.isProbabilityMeasure`, `IsGammaProcess.measurable`,
  `IsGammaProcess.laplaceFunctional_eq`, `IsGammaProcess.map_eq`,
  `IsGammaProcess.of_identDistrib`, `IsGammaProcess.isCompletelyRandomMeasure`,
  `gammaProcessLaw`, `isProbabilityMeasure_gammaProcessLaw`, `isGammaProcess_gammaProcessLaw`,
  `join_gammaProcessLaw`.
- Marginals and small-ball estimates: `IsGammaProcess.iIndepFun_toReal_apply`,
  `IsGammaProcess.ae_lt_top`, `IsGammaProcess.hasLaw_toReal_apply`,
  `IsGammaProcess.hasLaw_pi_toReal_apply`, `gammaResidualIntensity`,
  `gammaLevyIntensity_eq_add_residual`, `gammaResidualIntensity_univ_le`,
  `isFiniteMeasure_gammaResidualIntensity`, `IsGammaProcess.map_eq_add_residual`,
  `gammaMeasure_Icc_ge`, `gammaMeasure_Icc_pos`, `IsGammaProcess.smallBall_lower_bound`,
  `IsGammaProcess.smallBall_pos`.
- Witnesses on `ℝ`: `exists_isGammaProcess_real`, `not_isGammaProcess_const_real`.

## References

* Claudia Kirch, Alexander Meier, Renate Meyer, Yifu Tang, *Asymptotic considerations in a
  Bayesian linear model with nonparametrically modelled time series innovations*,
  arXiv:2409.16207 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Frullani / Gamma Lévy–Khintchine Integral -/
section FrullaniIntegral

private lemma coe_expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hx, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (Real.exp_nonneg _)]

private lemma hasDerivAt_neg_inv_exp_add (β s : ℝ) (hs : s ≠ 0) :
    ∀ u : ℝ, HasDerivAt (fun x ↦ -s⁻¹ * Real.exp (-((β + x) * s)))
      (Real.exp (-((β + u) * s))) u := by
  intro u
  have h1 : HasDerivAt (fun x : ℝ ↦ -((β + x) * s)) (-s) u := by
    convert (((hasDerivAt_id u).const_add β).mul_const s).neg using 1 <;> [ext; skip] <;> simp
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-((β + x) * s)))
      (Real.exp (-((β + u) * s)) * (-s)) u := h1.exp
  convert h2.const_mul (-s⁻¹) using 1
  field_simp [hs]

/-- **Frullani / Gamma Lévy–Khintchine integral** in `ℝ≥0∞`: for `t ≥ 0` and `β > 0`,
`∫⁻ s in (0, ∞), ENNReal.ofReal ((1 - exp (-t s)) * s⁻¹ * exp (-β s)) =`
`ENNReal.ofReal (log (1 + t / β))`. -/
theorem lintegral_one_sub_exp_mul_inv_exp_neg_Ioi {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) :
    ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-(t * s))) * s⁻¹ * Real.exp (-(β * s))) ∂volume =
      ENNReal.ofReal (Real.log (1 + t / β)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero,
      lintegral_zero, zero_div, add_zero, Real.log_one]
  let μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  let μ₂ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (-((β + p.1) * p.2)))
  have hF : Measurable F := by fun_prop
  have htonelli := lintegral_prod_symm F hF.aemeasurable (μ := μ₁) (ν := μ₂)
  rw [lintegral_prod F hF.aemeasurable] at htonelli
  have hlhs : ∫⁻ u, ∫⁻ s, F (u, s) ∂μ₂ ∂μ₁ = ENNReal.ofReal (Real.log (1 + t / β)) := by
    have hinner : ∀ u ∈ Ioc (0 : ℝ) t,
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((β + u) * s))) ∂volume =
          ENNReal.ofReal ((β + u)⁻¹) := by
      intro u hu
      have hbu : 0 < β + u := add_pos hβ hu.1
      have hint : IntegrableOn (fun s ↦ Real.exp (-((β + u) * s))) (Ioi (0 : ℝ)) volume := by
        simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(β + u)) (neg_lt_zero.mpr hbu) 0
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun s ↦ (Real.exp_pos _).le)]
      have heval : ∫ s in Ioi (0 : ℝ), Real.exp (-(β + u) * s) = (β + u)⁻¹ := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hbu) 0, mul_zero, Real.exp_zero,
          neg_div_neg_eq, one_div]
      simpa only [neg_mul] using congrArg ENNReal.ofReal heval
    have hcongr : ∫⁻ u in Ioc (0 : ℝ) t, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-((β + u) * s))) ∂volume ∂volume =
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal ((β + u)⁻¹) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc hinner
    have hint_inv : IntegrableOn (fun u ↦ (β + u)⁻¹) (Ioc (0 : ℝ) t) volume := by
      refine ContinuousOn.integrableOn_Icc (f := fun u ↦ (β + u)⁻¹) ?_
        |>.mono_set Ioc_subset_Icc_self
      exact (continuousOn_const.add continuousOn_id).inv₀ fun u hu ↦
        (add_pos_of_pos_of_nonneg hβ hu.1).ne'
    have heval_inv : ∫ u in Ioc (0 : ℝ) t, (β + u)⁻¹ = Real.log (1 + t / β) := by
      rw [← intervalIntegral.integral_of_le ht_pos.le]
      have hshift := intervalIntegral.integral_comp_add_left (fun v : ℝ ↦ v⁻¹) β (a := 0) (b := t)
      simp only [add_zero] at hshift
      rw [hshift, integral_inv_of_pos hβ (add_pos hβ ht_pos)]
      congr 1
      field_simp [hβ.ne']
    rw [show ∫⁻ u, ∫⁻ s, F (u, s) ∂μ₂ ∂μ₁ =
        ∫⁻ u in Ioc (0 : ℝ) t, ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((β + u) * s))) ∂volume ∂volume from rfl,
      hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_inv
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (ae_of_all _ fun u hu ↦ inv_nonneg.mpr (add_pos hβ hu.1).le)),
      heval_inv]
  have hrhs : ∫⁻ s, ∫⁻ u, F (u, s) ∂μ₁ ∂μ₂ =
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-(t * s))) * s⁻¹ * Real.exp (-(β * s))) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs
    have hc_u : Continuous fun u : ℝ ↦ Real.exp (-((β + u) * s)) := by fun_prop
    have hint_u : IntegrableOn (fun u ↦ Real.exp (-((β + u) * s))) (Ioc (0 : ℝ) t) volume :=
      hc_u.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_neg_inv_exp_add β s hs0 u) (hc_u.intervalIntegrable 0 t)
    rw [← intervalIntegral.integral_of_le ht_pos.le, hftc]
    congr 1
    have hexp_split : Real.exp (-((β + t) * s)) = Real.exp (-(t * s)) * Real.exp (-(β * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_zero, hexp_split]
    ring
  rw [← hrhs, ← htonelli, hlhs]

/-- Real Bochner `setIntegral` form of the Frullani / Gamma Lévy–Khintchine identity. -/
theorem integral_one_sub_exp_mul_inv_exp_neg_Ioi {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-(t * s))) * s⁻¹ * Real.exp (-(β * s)))
        (Ioi (0 : ℝ)) volume ∧
      ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(t * s))) * s⁻¹ * Real.exp (-(β * s)) =
        Real.log (1 + t / β) := by
  let g : ℝ → ℝ := fun s ↦ (1 - Real.exp (-(t * s))) * s⁻¹ * Real.exp (-(β * s))
  have hg_nn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h1e : 0 ≤ 1 - Real.exp (-(t * s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hs.le)))
    exact mul_nonneg (mul_nonneg h1e (inv_nonneg.mpr hs.le)) (Real.exp_pos _).le
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hg_nn, lintegral_one_sub_exp_mul_inv_exp_neg_Ioi ht hβ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hg_int hg_nn
  rw [lintegral_one_sub_exp_mul_inv_exp_neg_Ioi ht hβ] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn)
    (Real.log_nonneg (by rw [le_add_iff_nonneg_right]; positivity))).mp heq

/-- Frullani evaluation in the `ENNReal.expNeg` / `Real.toNNReal` form matching
`gammaLevyIntensity`. -/
theorem lintegral_one_sub_expNeg_mul_gammaKernel {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) :
    ∫⁻ s in Ioi (0 : ℝ),
        (1 - (ENNReal.expNeg ((s.toNNReal : ℝ≥0∞) * ENNReal.ofReal t) : ℝ≥0∞)) *
          ENNReal.ofReal (α * s⁻¹ * Real.exp (-(β * s))) ∂volume =
      ENNReal.ofReal (α * Real.log (1 + t / β)) := by
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ (1 - (ENNReal.expNeg ((s.toNNReal : ℝ≥0∞) * ENNReal.ofReal t) : ℝ≥0∞)) *
        ENNReal.ofReal (α * s⁻¹ * Real.exp (-(β * s))))
      (fun s : ℝ ↦ ENNReal.ofReal α *
        ENNReal.ofReal ((1 - Real.exp (-(t * s))) * s⁻¹ * Real.exp (-(β * s))))
      (Ioi (0 : ℝ)) := by
    intro s hs
    dsimp only
    have hs_pos : 0 < s := hs
    have hmul : (s.toNNReal : ℝ≥0∞) * ENNReal.ofReal t = ENNReal.ofReal (t * s) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal s hs_pos.le,
        ← ENNReal.ofReal_mul hs_pos.le, mul_comm s t]
    have hexp_le : Real.exp (-(t * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hs_pos.le))
    have h1e_nn : 0 ≤ 1 - Real.exp (-(t * s)) := sub_nonneg.mpr hexp_le
    rw [hmul, coe_expNeg_ofReal (mul_nonneg ht hs_pos.le), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.exp_nonneg _),
      show α * s⁻¹ * Real.exp (-(β * s)) = α * (s⁻¹ * Real.exp (-(β * s))) by ring,
      ENNReal.ofReal_mul hα.le, ← mul_assoc, mul_comm (ENNReal.ofReal (1 - Real.exp (-(t * s)))),
      mul_assoc, ← ENNReal.ofReal_mul h1e_nn, ← mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ (by fun_prop), lintegral_one_sub_exp_mul_inv_exp_neg_Ioi ht hβ,
    ← ENNReal.ofReal_mul hα.le]

end FrullaniIntegral

/-! ### Section 2: Gamma Lévy Density and Intensity Measure -/
section LevyIntensity

variable {X : Type*}

/-- Gamma Lévy density `α(x) * s⁻¹ * exp (-β(x) * s)` on `X × (0, ∞)`, extended by `0` outside
`0 < s`, `0 < α(x)`, `0 < β(x)`. -/
def gammaProcessLevyDensity (α β : X → ℝ) (p : X × ℝ≥0) : ℝ≥0∞ :=
  if 0 < (p.2 : ℝ) ∧ 0 < α p.1 ∧ 0 < β p.1 then
    ENNReal.ofReal (α p.1 * (p.2 : ℝ)⁻¹ * Real.exp (-(β p.1 * (p.2 : ℝ)))) else 0

/-- Defining equation for `ProbabilityTheory.gammaProcessLevyDensity`. -/
theorem gammaProcessLevyDensity_def (α β : X → ℝ) (p : X × ℝ≥0) :
    gammaProcessLevyDensity α β p = if 0 < (p.2 : ℝ) ∧ 0 < α p.1 ∧ 0 < β p.1 then
      ENNReal.ofReal (α p.1 * (p.2 : ℝ)⁻¹ * Real.exp (-(β p.1 * (p.2 : ℝ)))) else 0 := (rfl)

/-- On positive jump size, shape, and rate, `gammaProcessLevyDensity` equals the closed Gamma Lévy
formula. -/
@[simp]
theorem gammaProcessLevyDensity_of_pos {α β : X → ℝ} {x : X} {s : ℝ≥0}
    (hs : 0 < (s : ℝ)) (hα : 0 < α x) (hβ : 0 < β x) :
    gammaProcessLevyDensity α β (x, s) =
      ENNReal.ofReal (α x * (s : ℝ)⁻¹ * Real.exp (-(β x * (s : ℝ)))) := by
  rw [gammaProcessLevyDensity_def, ite_eq_left ⟨hs, hα, hβ⟩]

/-- At jump size `0`, `gammaProcessLevyDensity` vanishes. -/
@[simp]
theorem gammaProcessLevyDensity_zero_snd (α β : X → ℝ) (x : X) :
    gammaProcessLevyDensity α β (x, 0) = 0 := by
  rw [gammaProcessLevyDensity_def]; simp

variable [MeasurableSpace X]

/-- `gammaProcessLevyDensity α β` is measurable whenever `α` and `β` are measurable. -/
@[fun_prop]
theorem measurable_gammaProcessLevyDensity {α β : X → ℝ} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (gammaProcessLevyDensity α β) := by
  have hm1 : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) :=
    NNReal.continuous_coe.measurable.comp measurable_snd
  have hmα : Measurable fun p : X × ℝ≥0 ↦ α p.1 := hα.comp measurable_fst
  have hmβ : Measurable fun p : X × ℝ≥0 ↦ β p.1 := hβ.comp measurable_fst
  have hS : MeasurableSet {p : X × ℝ≥0 | 0 < (p.2 : ℝ) ∧ 0 < α p.1 ∧ 0 < β p.1} :=
    (measurableSet_lt measurable_const hm1).inter
      ((measurableSet_lt measurable_const hmα).inter (measurableSet_lt measurable_const hmβ))
  exact Measurable.ite hS
    (ENNReal.measurable_ofReal.comp ((hmα.mul hm1.inv).mul (hmβ.mul hm1).neg.exp))
    measurable_const

/-- Gamma Lévy intensity measure on `X × ℝ≥0`. -/
def gammaLevyIntensity (α β : X → ℝ) (μ : Measure X) : Measure (X × ℝ≥0) :=
  (μ.prod (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal)).withDensity
    (gammaProcessLevyDensity α β)

/-- Defining equation for `ProbabilityTheory.gammaLevyIntensity`. -/
theorem gammaLevyIntensity_def (α β : X → ℝ) (μ : Measure X) :
    gammaLevyIntensity α β μ =
      (μ.prod (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal)).withDensity
        (gammaProcessLevyDensity α β) := (rfl)

private lemma sigmaFinite_map_toNNReal_Ioi :
    SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Iic (n : ℝ≥0)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
        Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
      have hsub : Real.toNNReal ⁻¹' Iic (n : ℝ≥0) ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) (n : ℝ) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc,
          Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast, and_comm]
      rw [hsub, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    spanning := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      exact ⟨n, by exact_mod_cast hn⟩ }⟩⟩

/-- The Gamma Lévy intensity `gammaLevyIntensity α β μ` is `σ`-finite whenever `μ` is `σ`-finite.
-/
instance sigmaFinite_gammaLevyIntensity {α β : X → ℝ} {μ : Measure X} [SigmaFinite μ] :
    SigmaFinite (gammaLevyIntensity α β μ) := by
  let : SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal) :=
    sigmaFinite_map_toNNReal_Ioi
  rw [gammaLevyIntensity_def]
  exact SigmaFinite.withDensity_of_ne_top' fun p ↦ by
    rw [gammaProcessLevyDensity_def]
    split_ifs <;> [exact ENNReal.ofReal_ne_top; exact ENNReal.zero_ne_top]

/-- General Tonelli formula for `gammaLevyIntensity α β μ` without positivity assumptions. -/
theorem lintegral_gammaLevyIntensity_eq {α β : X → ℝ} {μ : Measure X}
    (hα : Measurable α) (hβ : Measurable β) {F : X × ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂gammaLevyIntensity α β μ =
      ∫⁻ s, ∫⁻ u in Ioi (0 : ℝ),
        F (s, u.toNNReal) * gammaProcessLevyDensity α β (s, u.toNNReal) ∂volume ∂μ := by
  rw [gammaLevyIntensity_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaProcessLevyDensity hα hβ) hF,
    lintegral_prod _ ((measurable_gammaProcessLevyDensity hα hβ).mul hF).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  have hms : Measurable fun u : ℝ≥0 ↦ gammaProcessLevyDensity α β (s, u) * F (s, u) :=
    ((measurable_gammaProcessLevyDensity hα hβ).comp measurable_prodMk_left).mul
      (hF.comp measurable_prodMk_left)
  simp only [Pi.mul_apply]
  rw [lintegral_map hms measurable_real_toNNReal]
  exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _

/-- Almost-everywhere positive Tonelli integration formula for `gammaLevyIntensity α β μ`. -/
theorem lintegral_gammaLevyIntensity_ae {α β : X → ℝ} {μ : Measure X}
    (hα : Measurable α) (hβ : Measurable β) (hpos : ∀ᵐ s ∂μ, 0 < α s ∧ 0 < β s)
    {F : X × ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂gammaLevyIntensity α β μ =
      ∫⁻ s, ∫⁻ u in Ioi (0 : ℝ),
        F (s, u.toNNReal) * ENNReal.ofReal (α s * u⁻¹ * Real.exp (-(β s * u))) ∂volume ∂μ := by
  rw [lintegral_gammaLevyIntensity_eq hα hβ hF]
  refine lintegral_congr_ae (hpos.mono fun s hs ↦ ?_)
  exact setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    have hu0 : (0 : ℝ) < (u.toNNReal : ℝ) := by rwa [Real.coe_toNNReal u hu.le]
    rw [gammaProcessLevyDensity_of_pos hu0 hs.1 hs.2, Real.coe_toNNReal u hu.le]

/-- Tonelli integration formula for `gammaLevyIntensity α β μ` under everywhere-positive `α, β`.
-/
theorem lintegral_gammaLevyIntensity {α β : X → ℝ} {μ : Measure X}
    (hα : Measurable α) (hβ : Measurable β)
    (hαPos : ∀ s, 0 < α s) (hβPos : ∀ s, 0 < β s)
    {F : X × ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂gammaLevyIntensity α β μ =
      ∫⁻ s, ∫⁻ u in Ioi (0 : ℝ),
        F (s, u.toNNReal) * ENNReal.ofReal (α s * u⁻¹ * Real.exp (-(β s * u))) ∂volume ∂μ :=
  lintegral_gammaLevyIntensity_ae hα hβ (ae_of_all _ fun s ↦ ⟨hαPos s, hβPos s⟩) hF

end LevyIntensity

/-! ### Section 3: Gamma Process Laplace Functional, Predicate, and Constructive Existence -/
section GammaProcessDef

variable {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]

/-- Theoretical Laplace functional of the heterogeneous gamma process `Γ(α, β; μ)`. -/
def gammaProcessLaplace (α β : X → ℝ) (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.expNeg
    (∫⁻ p, 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞) ∂gammaLevyIntensity α β μ)

/-- Defining equation for `ProbabilityTheory.gammaProcessLaplace`. -/
theorem gammaProcessLaplace_def (α β : X → ℝ) (μ : Measure X) (f : X → ℝ≥0∞) :
    gammaProcessLaplace α β μ f =
      ENNReal.expNeg
        (∫⁻ p, 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞)
          ∂gammaLevyIntensity α β μ) := (rfl)

/-- `gammaProcessLaplace` evaluates to `1` at the zero test function. -/
@[simp]
theorem gammaProcessLaplace_zero (α β : X → ℝ) (μ : Measure X) :
    gammaProcessLaplace α β μ 0 = 1 := by
  simp [gammaProcessLaplace_def]

/-- Closed-form evaluation of `gammaProcessLaplace` at an indicator of a finite nonnegative value.
-/
theorem gammaProcessLaplace_indicator_ofReal {α β : X → ℝ} {μ : Measure X}
    (hα : Measurable α) (hβ : Measurable β) {A : Set X} (hA : MeasurableSet A)
    (hpos : ∀ᵐ x ∂μ.restrict A, 0 < α x ∧ 0 < β x) {t : ℝ} (ht : 0 ≤ t) :
    gammaProcessLaplace α β μ (A.indicator (fun _ ↦ ENNReal.ofReal t)) =
      (ENNReal.expNeg (∫⁻ x in A, ENNReal.ofReal (α x * Real.log (1 + t / β x)) ∂μ) : ℝ≥0∞) := by
  rw [gammaProcessLaplace_def]
  have hF : Measurable fun p : X × ℝ≥0 ↦
      1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * A.indicator (fun _ ↦ ENNReal.ofReal t) p.1) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
        ((measurable_const.indicator hA).comp measurable_fst))))
  rw [lintegral_gammaLevyIntensity_eq hα hβ hF]
  have hout : (∫⁻ s, ∫⁻ u in Ioi (0 : ℝ),
      (1 - (ENNReal.expNeg ((u.toNNReal : ℝ≥0∞) * A.indicator (fun _ ↦ ENNReal.ofReal t) s)
        : ℝ≥0∞)) * gammaProcessLevyDensity α β (s, u.toNNReal) ∂volume ∂μ) =
      ∫⁻ x in A, ENNReal.ofReal (α x * Real.log (1 + t / β x)) ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ s ∂μ, s ∈ A → 0 < α s ∧ 0 < β s := (ae_restrict_iff' hA).mp hpos
    filter_upwards [hae] with s hs
    by_cases hsA : s ∈ A
    · obtain ⟨hsα, hsβ⟩ := hs hsA
      have hcongr : Set.EqOn
          (fun u : ℝ ↦ (1 - (ENNReal.expNeg ((u.toNNReal : ℝ≥0∞) *
              A.indicator (fun _ ↦ ENNReal.ofReal t) s) : ℝ≥0∞)) *
            gammaProcessLevyDensity α β (s, u.toNNReal))
          (fun u : ℝ ↦ (1 - (ENNReal.expNeg ((u.toNNReal : ℝ≥0∞) * ENNReal.ofReal t) : ℝ≥0∞)) *
            ENNReal.ofReal (α s * u⁻¹ * Real.exp (-(β s * u))))
          (Ioi (0 : ℝ)) := fun u hu ↦ by
        dsimp only
        have hu0 : (0 : ℝ) < (u.toNNReal : ℝ) := by rwa [Real.coe_toNNReal u hu.le]
        rw [indicator_of_mem hsA, gammaProcessLevyDensity_of_pos hu0 hsα hsβ,
          Real.coe_toNNReal u hu.le]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
        lintegral_one_sub_expNeg_mul_gammaKernel hsα hsβ ht, indicator_of_mem hsA]
    · have hzero : Set.EqOn
          (fun u : ℝ ↦ (1 - (ENNReal.expNeg ((u.toNNReal : ℝ≥0∞) *
              A.indicator (fun _ ↦ ENNReal.ofReal t) s) : ℝ≥0∞)) *
            gammaProcessLevyDensity α β (s, u.toNNReal))
          (fun _ ↦ (0 : ℝ≥0∞)) (Ioi (0 : ℝ)) := fun u _ ↦ by
        dsimp only; rw [indicator_of_notMem hsA]; simp
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero, indicator_of_notMem hsA]
  rw [hout]

/-- Closed-form evaluation of `gammaProcessLaplace` on a constant-rate set. -/
theorem gammaProcessLaplace_indicator_ofReal_const_rate {α β : X → ℝ} {μ : Measure X}
    (hα : Measurable α) (hβ : Measurable β) {A : Set X} (hA : MeasurableSet A)
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hαPos : ∀ᵐ x ∂μ.restrict A, 0 < α x) (hβEq : ∀ᵐ x ∂μ.restrict A, β x = β₀)
    (hαInt : IntegrableOn α A μ) {t : ℝ} (ht : 0 ≤ t) :
    gammaProcessLaplace α β μ (A.indicator (fun _ ↦ ENNReal.ofReal t)) =
      ENNReal.ofReal ((1 + t / β₀) ^ (- ∫ x in A, α x ∂μ)) := by
  have hpos : ∀ᵐ x ∂μ.restrict A, 0 < α x ∧ 0 < β x := by
    filter_upwards [hαPos, hβEq] with x hxα hxβ
    exact ⟨hxα, hxβ.symm ▸ hβ₀⟩
  rw [gammaProcessLaplace_indicator_ofReal hα hβ hA hpos ht]
  have hlog_nn : 0 ≤ Real.log (1 + t / β₀) :=
    Real.log_nonneg (by rw [le_add_iff_nonneg_right]; positivity)
  have hcongr : (fun x ↦ ENNReal.ofReal (α x * Real.log (1 + t / β x))) =ᵐ[μ.restrict A]
      fun x ↦ ENNReal.ofReal (Real.log (1 + t / β₀)) * ENNReal.ofReal (α x) := by
    filter_upwards [hαPos, hβEq] with x hxα hxβ
    rw [hxβ, ← ENNReal.ofReal_mul hlog_nn, mul_comm]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ hα.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hαInt (hαPos.mono fun _ h ↦ h.le),
    ← ENNReal.ofReal_mul hlog_nn]
  have ha_nn : 0 ≤ ∫ x in A, α x ∂μ := integral_nonneg_of_ae (hαPos.mono fun _ h ↦ h.le)
  rw [coe_expNeg_ofReal (mul_nonneg hlog_nn ha_nn)]
  congr 1
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring

/-- Predicate characterizing a heterogeneous **gamma process** `Γ(α, β; μ)` via its
Laplace functional. -/
def IsGammaProcess (P : Measure Ω) (Φ : Ω → Measure X) (α β : X → ℝ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure P ∧ Measurable Φ ∧
    ∀ f : X → ℝ≥0∞, Measurable f → P.laplaceFunctional Φ f = gammaProcessLaplace α β μ f

/-- Defining characterization of `ProbabilityTheory.IsGammaProcess`. -/
theorem isGammaProcess_def (P : Measure Ω) (Φ : Ω → Measure X) (α β : X → ℝ) (μ : Measure X) :
    IsGammaProcess P Φ α β μ ↔
      IsProbabilityMeasure P ∧ Measurable Φ ∧
        ∀ f : X → ℝ≥0∞, Measurable f → P.laplaceFunctional Φ f = gammaProcessLaplace α β μ f :=
  (Iff.rfl)

/-- Logical characterization of `ProbabilityTheory.IsGammaProcess`. -/
@[simp, grind =]
theorem isGammaProcess_iff {P : Measure Ω} {Φ : Ω → Measure X} {α β : X → ℝ} {μ : Measure X} :
    IsGammaProcess P Φ α β μ ↔
      IsProbabilityMeasure P ∧ Measurable Φ ∧
        ∀ f : X → ℝ≥0∞, Measurable f → P.laplaceFunctional Φ f = gammaProcessLaplace α β μ f :=
  (Iff.rfl)

section GammaProcessAPI

variable {P : Measure Ω} {Q : Measure Ω'} {Φ : Ω → Measure X} {Φ' : Ω' → Measure X}
  {α β : X → ℝ} {μ : Measure X}

/-- The underlying sample measure of a gamma process is a probability measure. -/
theorem IsGammaProcess.isProbabilityMeasure (h : IsGammaProcess P Φ α β μ) :
    IsProbabilityMeasure P := (isGammaProcess_iff.mp h).1

/-- A gamma process is Giry-measurable. -/
@[fun_prop]
theorem IsGammaProcess.measurable (h : IsGammaProcess P Φ α β μ) : Measurable Φ :=
  (isGammaProcess_iff.mp h).2.1

/-- Laplace functional identity for a gamma process. -/
theorem IsGammaProcess.laplaceFunctional_eq (h : IsGammaProcess P Φ α β μ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional Φ f = gammaProcessLaplace α β μ f :=
  (isGammaProcess_iff.mp h).2.2 f hf

/-- **Law uniqueness of the heterogeneous gamma process.** -/
theorem IsGammaProcess.map_eq (hΦ : IsGammaProcess P Φ α β μ)
    (hΦ' : IsGammaProcess Q Φ' α β μ) : P.map Φ = Q.map Φ' := by
  let := hΦ.isProbabilityMeasure
  exact Measure.map_eq_of_laplaceFunctional_eq hΦ.measurable.aemeasurable
    hΦ'.measurable.aemeasurable fun f hf ↦
      (hΦ.laplaceFunctional_eq hf).trans (hΦ'.laplaceFunctional_eq hf).symm

/-- Being a gamma process is invariant under equality in distribution. -/
theorem IsGammaProcess.of_identDistrib (hΦ : IsGammaProcess P Φ α β μ) (hΦ' : Measurable Φ')
    (hlaw : IdentDistrib Φ Φ' P Q) : IsGammaProcess Q Φ' α β μ := by
  let := hΦ.isProbabilityMeasure
  let := (hlaw.hasLaw (hasLaw_map hΦ.measurable.aemeasurable)).isProbabilityMeasure
  exact isGammaProcess_iff.mpr ⟨inferInstance, hΦ', fun f hf ↦
    (hlaw.laplaceFunctional_eq hf).symm.trans (hΦ.laplaceFunctional_eq hf)⟩

/-- Modifying a gamma process on a `P`-null set preserves the gamma-process property. -/
theorem IsGammaProcess.congr (hΦ : IsGammaProcess P Φ α β μ) {Ψ : Ω → Measure X}
    (hΨ : Measurable Ψ) (hΦΨ : Φ =ᵐ[P] Ψ) : IsGammaProcess P Ψ α β μ :=
  hΦ.of_identDistrib hΨ (.of_ae_eq hΦ.measurable.aemeasurable hΦΨ)

omit [MeasurableSpace X] in
private lemma disjoint_indicator_sum_one_sub_expNeg {n : ℕ} {A : Fin n → Set X}
    (hd : Pairwise (Disjoint on A)) (f : Fin n → X → ℝ≥0∞) (p : X × ℝ≥0) :
    1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * ∑ k, (A k).indicator (f k) p.1) : ℝ≥0∞) =
      ∑ k, (1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * (A k).indicator (f k) p.1) : ℝ≥0∞)) := by
  by_cases hmem : ∃ k : Fin n, p.1 ∈ A k
  · obtain ⟨k₀, hk₀⟩ := hmem
    have hnot (k : Fin n) (hk : k ≠ k₀) : p.1 ∉ A k := fun h ↦ (hd hk).le_bot ⟨h, hk₀⟩
    have hsum : (∑ k, (A k).indicator (f k) p.1) = f k₀ p.1 := by
      rw [Finset.sum_eq_single k₀] <;> simp_all
    rw [hsum, Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hk; simp [hnot k hk]
    · simp
  · push Not at hmem
    simp [hmem]

/-- **Complete randomness of every heterogeneous gamma process.** -/
theorem IsGammaProcess.isCompletelyRandomMeasure (hΦ : IsGammaProcess P Φ α β μ) :
    IsCompletelyRandomMeasure P Φ := by
  let := hΦ.isProbabilityMeasure
  refine isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator hΦ.measurable
    fun n A hA hd f hf ↦ ?_
  rw [hΦ.laplaceFunctional_eq (Finset.measurable_fun_sum _ fun k _ ↦ (hf k).indicator (hA k))]
  simp_rw [hΦ.laplaceFunctional_eq ((hf _).indicator (hA _)), gammaProcessLaplace_def]
  simp_rw [disjoint_indicator_sum_one_sub_expNeg hd f]
  have hm (k : Fin n) : Measurable fun p : X × ℝ≥0 ↦
      1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * (A k).indicator (f k) p.1) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul
        (((hf k).indicator (hA k)).comp measurable_fst))))
  rw [lintegral_finsetSum Finset.univ fun k _ ↦ hm k, ENNReal.expNeg_sum,
    ENNReal.ofNNReal_finsetProd]

end GammaProcessAPI

/-- Canonical constructive law of the heterogeneous gamma process `Γ(α, β; μ)` on `Measure X`. -/
def gammaProcessLaw (α β : X → ℝ) (μ : Measure X) [SigmaFinite μ] : Measure (Measure X) :=
  (gammaLevyIntensity α β μ).poissonLaw.map (Measure.levyItoJumpMeasure 0)

/-- Defining equation for `ProbabilityTheory.gammaProcessLaw`. -/
theorem gammaProcessLaw_def (α β : X → ℝ) (μ : Measure X) [SigmaFinite μ] :
    gammaProcessLaw α β μ =
      (gammaLevyIntensity α β μ).poissonLaw.map (Measure.levyItoJumpMeasure 0) := (rfl)

/-- `gammaProcessLaw` is a probability measure on `Measure X`. -/
instance isProbabilityMeasure_gammaProcessLaw (α β : X → ℝ) (μ : Measure X) [SigmaFinite μ] :
    IsProbabilityMeasure (gammaProcessLaw α β μ) :=
  (Measure.isProbabilityMeasure_map_iff (Measure.measurable_levyItoJumpMeasure 0).aemeasurable).mpr
    inferInstance

/-- **Constructive existence of the heterogeneous gamma process.** -/
theorem isGammaProcess_gammaProcessLaw (α β : X → ℝ) (μ : Measure X) [SigmaFinite μ] :
    IsGammaProcess (gammaProcessLaw α β μ) id α β μ := by
  refine isGammaProcess_iff.mpr ⟨inferInstance, measurable_id, fun f hf ↦ ?_⟩
  have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun g hg ↦ Measure.laplaceFunctional_poissonLaw (gammaLevyIntensity α β μ) hg
  rw [gammaProcessLaw_def,
    Measure.laplaceFunctional_map _ (Measure.measurable_levyItoJumpMeasure 0) measurable_id hf,
    gammaProcessLaplace_def]
  simpa only [Function.comp_def, id_eq, lintegral_zero_measure, zero_add] using
    hpois.laplaceFunctional_levyItoJumpMeasure 0 hf

/-- **Mean (intensity) measure of `gammaProcessLaw α β μ`:** `𝔼[Φ] = (α / β) · μ`. -/
theorem join_gammaProcessLaw {α β : X → ℝ} {μ : Measure X} [SigmaFinite μ]
    (hα : Measurable α) (hβ : Measurable β)
    (hαPos : ∀ x, 0 < α x) (hβPos : ∀ x, 0 < β x) :
    (gammaProcessLaw α β μ).join = μ.withDensity (fun x ↦ ENNReal.ofReal (α x / β x)) := by
  have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun g hg ↦ Measure.laplaceFunctional_poissonLaw (gammaLevyIntensity α β μ) hg
  have hbind : (gammaProcessLaw α β μ).join =
      Measure.levyItoJumpMeasure 0 (gammaLevyIntensity α β μ) := by
    rw [gammaProcessLaw_def, Measure.join_eq_bind, Measure.bind_map
      (Measure.measurable_levyItoJumpMeasure 0).aemeasurable measurable_id.aemeasurable]
    simpa using hpois.bind_levyItoJumpMeasure 0
  ext A hA
  have hF_m : Measurable fun p : X × ℝ≥0 ↦
      (A ×ˢ (univ : Set ℝ≥0)).indicator (fun q : X × ℝ≥0 ↦ (q.2 : ℝ≥0∞)) p :=
    (measurable_coe_nnreal_ennreal.comp measurable_snd).indicator (hA.prod MeasurableSet.univ)
  rw [hbind, Measure.levyItoJumpMeasure_apply 0 _ hA, FunLike.coe_zero, Pi.zero_apply, zero_add,
    ← lintegral_indicator (hA.prod MeasurableSet.univ),
    lintegral_gammaLevyIntensity hα hβ hαPos hβPos hF_m,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ (A ×ˢ (univ : Set ℝ≥0)).indicator (fun q : X × ℝ≥0 ↦ (q.2 : ℝ≥0∞))
          (x, u.toNNReal) * ENNReal.ofReal (α x * u⁻¹ * Real.exp (-(β x * u))))
        (fun u : ℝ ↦ ENNReal.ofReal (α x * Real.exp (-(β x * u))))
        (Ioi (0 : ℝ)) := fun u hu ↦ by
      dsimp only
      rw [indicator_of_mem (⟨hx, mem_univ _⟩ : (x, u.toNNReal) ∈ A ×ˢ univ),
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal u hu.le,
        ← ENNReal.ofReal_mul hu.le]
      congr 1; field_simp [hu.ne']
    have hint : IntegrableOn (fun u ↦ α x * Real.exp (-(β x * u))) (Ioi (0 : ℝ)) volume := by
      have h0 : IntegrableOn (fun u ↦ Real.exp (-(β x) * u)) (Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hβPos x)) 0
      exact (h0.const_mul (α x)).congr (ae_of_all _ fun u ↦ by dsimp only; rw [neg_mul])
    have heval : ∫ u in Ioi (0 : ℝ), α x * Real.exp (-(β x * u)) = α x / β x := by
      rw [integral_const_mul, show (fun u : ℝ ↦ Real.exp (-(β x * u))) =
        fun u ↦ Real.exp (-(β x) * u) by ext; ring_nf,
        integral_exp_mul_Ioi (neg_lt_zero.mpr (hβPos x)) 0, mul_zero, Real.exp_zero]
      field_simp [(hβPos x).ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun u ↦ mul_nonneg (hαPos x).le (Real.exp_pos _).le),
      heval]
  · rw [indicator_of_notMem hx]
    have hzero : Set.EqOn
        (fun u : ℝ ↦ (A ×ˢ (univ : Set ℝ≥0)).indicator (fun q : X × ℝ≥0 ↦ (q.2 : ℝ≥0∞))
          (x, u.toNNReal) * ENNReal.ofReal (α x * u⁻¹ * Real.exp (-(β x * u))))
        (fun _ ↦ (0 : ℝ≥0∞)) (Ioi (0 : ℝ)) := fun u _ ↦ by
      dsimp only
      rw [indicator_of_notMem (fun h : (x, u.toNNReal) ∈ A ×ˢ univ ↦ hx h.1), zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]

end GammaProcessDef

/-! ### Section 4: Partition Independence and Constant-Rate Gamma Marginals -/
section Marginals

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {Φ : Ω → Measure X} {α β : X → ℝ} {μ : Measure X}

/-- On any finite pairwise disjoint measurable family, the real evaluations `(Φ ω (A i)).toReal`
of a gamma process are mutually independent. -/
theorem IsGammaProcess.iIndepFun_toReal_apply
    (hΦ : IsGammaProcess P Φ α β μ) {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    iIndepFun (fun i ω ↦ (Φ ω (A i)).toReal) P :=
  (hΦ.isCompletelyRandomMeasure.iIndepFun hA hd).comp
    (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)

/-- On any measurable set `A` where `α` is integrable and `β` is bounded below by `β₀ > 0` a.e.,
the evaluation `Φ ω A` is almost surely finite. -/
theorem IsGammaProcess.ae_lt_top (hΦ : IsGammaProcess P Φ α β μ)
    (hα : Measurable α) (hβ : Measurable β) {A : Set X} (hA : MeasurableSet A)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hαInt : IntegrableOn α A μ)
    (hpos : ∀ᵐ x ∂μ.restrict A, 0 < α x ∧ β₀ ≤ β x) :
    ∀ᵐ ω ∂P, Φ ω A < ∞ := by
  let := hΦ.isProbabilityMeasure
  have hS : MeasurableSet {ω : Ω | Φ ω A < ∞} :=
    measurableSet_lt ((Measure.measurable_coe hA).comp hΦ.measurable) measurable_const
  suffices hprob : P {ω | Φ ω A < ∞} = 1 by
    rw [ae_iff]
    have hc : {ω | ¬ Φ ω A < ∞} = {ω | Φ ω A < ∞}ᶜ := rfl
    rw [hc, prob_compl_eq_one_sub hS, hprob, tsub_self]
  refine le_antisymm prob_le_one ?_
  have hbound (n : ℕ) :
      ENNReal.ofReal ((1 + (1 / ((n : ℝ) + 1)) / β₀) ^ (- ∫ x in A, α x ∂μ)) ≤
        P {ω | Φ ω A < ∞} := by
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht : 0 < t := by positivity
    have hpos' : ∀ᵐ x ∂μ.restrict A, 0 < α x ∧ 0 < β x :=
      hpos.mono fun _ hx ↦ ⟨hx.1, hβ₀.trans_le hx.2⟩
    have hlog_le : ∫⁻ x in A, ENNReal.ofReal (α x * Real.log (1 + t / β x)) ∂μ ≤
        ∫⁻ x in A, ENNReal.ofReal (α x * Real.log (1 + t / β₀)) ∂μ := by
      refine lintegral_mono_ae (hpos.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
      have hxβ : 0 < β x := hβ₀.trans_le hx.2
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hx.1.le
      exact add_le_add_right (div_le_div_of_nonneg_left ht.le hβ₀ hx.2) 1
    have hlap_ge :
        ENNReal.ofReal ((1 + t / β₀) ^ (- ∫ x in A, α x ∂μ)) ≤
          P.laplaceFunctional Φ (A.indicator fun _ ↦ ENNReal.ofReal t) := by
      rw [hΦ.laplaceFunctional_eq (measurable_const.indicator hA),
        gammaProcessLaplace_indicator_ofReal hα hβ hA hpos' ht.le,
        ← gammaProcessLaplace_indicator_ofReal_const_rate hα measurable_const hA hβ₀
          (hpos.mono fun _ h ↦ h.1) (ae_of_all _ fun _ ↦ rfl) hαInt ht.le,
        gammaProcessLaplace_indicator_ofReal hα measurable_const hA
          (hpos.mono fun _ h ↦ ⟨h.1, hβ₀⟩) ht.le]
      exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hlog_le)
    refine hlap_ge.trans ?_
    rw [Measure.laplaceFunctional_indicator_const P Φ hA, ← one_mul (P {ω | Φ ω A < ∞}),
      ← lintegral_indicator_const hS]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : Φ ω A < ∞
    · rw [indicator_of_mem hω]
      exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    · have htop : Φ ω A = ∞ := top_le_iff.mp (not_lt.mp hω)
      rw [indicator_of_notMem hω, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne',
        ENNReal.expNeg_top, ENNReal.coe_zero]
  have htend_real : Tendsto
      (fun n : ℕ ↦ (1 + (1 / ((n : ℝ) + 1)) / β₀) ^ (- ∫ x in A, α x ∂μ))
      atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 + (1 / ((n : ℝ) + 1)) / β₀) atTop (𝓝 1) := by
      simpa only [zero_div, add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.div_const β₀)
    simpa only [Real.one_rpow] using
      hbase.rpow tendsto_const_nhds (Or.inl one_ne_zero)
  have htend : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((1 + (1 / ((n : ℝ) + 1)) / β₀) ^ (- ∫ x in A, α x ∂μ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- **Constant-rate Gamma marginal law:** if `β = β₀ > 0` a.e. on `A` and
`0 < a = ∫ x in A, α x ∂μ < ∞`, then `(Φ ω A).toReal` has law `gammaMeasure a β₀` under `P`. -/
theorem IsGammaProcess.hasLaw_toReal_apply
    (hΦ : IsGammaProcess P Φ α β μ) (hα : Measurable α) (hβ : Measurable β)
    {A : Set X} (hA : MeasurableSet A) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hαPos : ∀ᵐ x ∂μ.restrict A, 0 < α x) (hβEq : ∀ᵐ x ∂μ.restrict A, β x = β₀)
    (ha : 0 < ∫ x in A, α x ∂μ) :
    HasLaw (fun ω ↦ (Φ ω A).toReal) (gammaMeasure (∫ x in A, α x ∂μ) β₀) P := by
  let := hΦ.isProbabilityMeasure
  let a : ℝ := ∫ x in A, α x ∂μ
  have hαInt : IntegrableOn α A μ := by
    by_contra h
    rw [integral_undef h] at ha
    exact lt_irrefl 0 ha
  have hpos : ∀ᵐ x ∂μ.restrict A, 0 < α x ∧ β₀ ≤ β x := by
    filter_upwards [hαPos, hβEq] with x hxα hxβ
    exact ⟨hxα, hxβ.ge⟩
  have hae_lt : ∀ᵐ ω ∂P, Φ ω A < ∞ := hΦ.ae_lt_top hα hβ hA hβ₀ hαInt hpos
  let Z : Ω → ℝ≥0 := fun ω ↦ (Φ ω A).toNNReal
  have hZ_m : Measurable Z :=
    ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hA).comp hΦ.measurable)
  have hZ_ae : ∀ᵐ ω ∂P, (Z ω : ℝ≥0∞) = Φ ω A :=
    hae_lt.mono fun _ hω ↦ ENNReal.coe_toNNReal hω.ne
  let := isProbabilityMeasure_gammaMeasure ha hβ₀
  have hmap_nn : P.map Z = (gammaMeasure a β₀).map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hlhs : ∫ x, Real.exp (-t * (x : ℝ)) ∂(P.map Z) = (1 + t / β₀) ^ (-a) := by
      rw [integral_map hZ_m.aemeasurable (by fun_prop)]
      have hint : Integrable (fun ω ↦ Real.exp (-t * (Z ω : ℝ))) P :=
        Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
            exact neg_nonpos.mpr (mul_nonneg ht (NNReal.coe_nonneg _)))
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        hint.aestronglyMeasurable]
      have hcongr : (fun ω ↦ ENNReal.ofReal (Real.exp (-t * (Z ω : ℝ)))) =ᵐ[P]
          fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal t * Φ ω A) : ℝ≥0∞) := by
        filter_upwards [hZ_ae] with ω hω
        rw [neg_mul, ← coe_expNeg_ofReal (mul_nonneg ht (NNReal.coe_nonneg _)),
          ENNReal.ofReal_mul ht, ENNReal.ofReal_coe_nnreal, hω]
      rw [lintegral_congr_ae hcongr, ← Measure.laplaceFunctional_indicator_const P Φ hA,
        hΦ.laplaceFunctional_eq (measurable_const.indicator hA),
        gammaProcessLaplace_indicator_ofReal_const_rate hα hβ hA hβ₀ hαPos hβEq hαInt ht,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]
    have hrhs : ∫ x, Real.exp (-t * (x : ℝ)) ∂((gammaMeasure a β₀).map Real.toNNReal) =
        (1 + t / β₀) ^ (-a) := by
      rw [integral_map measurable_real_toNNReal.aemeasurable (by fun_prop)]
      have hcongr : (fun y : ℝ ↦ Real.exp (-t * (y.toNNReal : ℝ))) =ᵐ[gammaMeasure a β₀]
          fun y ↦ Real.exp ((-t) * id y) := by
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a β₀] with y hy
        rw [Real.coe_toNNReal y hy.le, id_eq, neg_mul]
      rw [integral_congr_ae hcongr, ← mgf,
        TauCeti.Probability.mgf_id_gammaMeasure ha hβ₀ (by linarith)]
      congr 1; ring
    exact hlhs.trans hrhs.symm
  have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hmap_real : P.map (fun ω ↦ (Φ ω A).toReal) = gammaMeasure a β₀ := by
    have heq1 : P.map (fun ω ↦ (Φ ω A).toReal) = (P.map Z).map ((↑) : ℝ≥0 → ℝ) := by
      rw [Measure.map_map hcoe hZ_m]; rfl
    have heq2 :
        ((gammaMeasure a β₀).map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = gammaMeasure a β₀ := by
      rw [Measure.map_map hcoe measurable_real_toNNReal]
      nth_rw 2 [← Measure.map_id (μ := gammaMeasure a β₀)]
      exact Measure.map_congr (TauCeti.Probability.ae_pos_gammaMeasure a β₀ |>.mono fun y hy ↦
        Real.coe_toNNReal y hy.le)
    rw [heq1, hmap_nn, heq2]
  exact ⟨((Measure.measurable_coe hA).comp hΦ.measurable).ennreal_toReal.aemeasurable, hmap_real⟩

/-- Joint product-Gamma law on a finite pairwise disjoint measurable family with constant rate
`β₀ > 0`. -/
theorem IsGammaProcess.hasLaw_pi_toReal_apply
    (hΦ : IsGammaProcess P Φ α β μ) (hα : Measurable α) (hβ : Measurable β)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (Disjoint on A)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hαPos : ∀ j, ∀ᵐ x ∂μ.restrict (A j), 0 < α x)
    (hβEq : ∀ j, ∀ᵐ x ∂μ.restrict (A j), β x = β₀)
    (ha : ∀ j, 0 < ∫ x in A j, α x ∂μ) :
    HasLaw (fun ω j ↦ (Φ ω (A j)).toReal)
      (Measure.pi fun j ↦ gammaMeasure (∫ x in A j, α x ∂μ) β₀) P :=
  (hΦ.iIndepFun_toReal_apply hA hd).hasLaw_pi fun j ↦
    hΦ.hasLaw_toReal_apply hα hβ (hA j) hβ₀ (hαPos j) (hβEq j) (ha j)

end Marginals

/-! ### Section 5: Intensity Splitting, 1D Gamma Bound, and Heterogeneous Small-Ball Estimate -/
section SmallBall

variable {X : Type*}

/-- Residual Gamma Lévy density `γ(α, β) - γ(α, g₁)` truncated to `g₀ ≤ α, β ≤ g₁`. -/
def gammaResidualDensity (α β : X → ℝ) (g₀ g₁ : ℝ) (p : X × ℝ≥0) : ℝ≥0∞ :=
  if 0 < (p.2 : ℝ) ∧ g₀ ≤ α p.1 ∧ α p.1 ≤ g₁ ∧ g₀ ≤ β p.1 ∧ β p.1 ≤ g₁ then
    ENNReal.ofReal (α p.1 * (p.2 : ℝ)⁻¹ *
      (Real.exp (-(β p.1 * (p.2 : ℝ))) - Real.exp (-(g₁ * (p.2 : ℝ))))) else 0

/-- Defining equation for `ProbabilityTheory.gammaResidualDensity`. -/
theorem gammaResidualDensity_def (α β : X → ℝ) (g₀ g₁ : ℝ) (p : X × ℝ≥0) :
    gammaResidualDensity α β g₀ g₁ p =
      if 0 < (p.2 : ℝ) ∧ g₀ ≤ α p.1 ∧ α p.1 ≤ g₁ ∧ g₀ ≤ β p.1 ∧ β p.1 ≤ g₁ then
        ENNReal.ofReal (α p.1 * (p.2 : ℝ)⁻¹ *
          (Real.exp (-(β p.1 * (p.2 : ℝ))) - Real.exp (-(g₁ * (p.2 : ℝ))))) else 0 := (rfl)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- `gammaResidualDensity α β g₀ g₁` is measurable whenever `α` and `β` are measurable. -/
@[fun_prop]
theorem measurable_gammaResidualDensity {α β : X → ℝ} (hα : Measurable α) (hβ : Measurable β)
    (g₀ g₁ : ℝ) : Measurable (gammaResidualDensity α β g₀ g₁) := by
  have hm1 : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) :=
    NNReal.continuous_coe.measurable.comp measurable_snd
  have hmα : Measurable fun p : X × ℝ≥0 ↦ α p.1 := hα.comp measurable_fst
  have hmβ : Measurable fun p : X × ℝ≥0 ↦ β p.1 := hβ.comp measurable_fst
  have hS : MeasurableSet
      {p : X × ℝ≥0 | 0 < (p.2 : ℝ) ∧ g₀ ≤ α p.1 ∧ α p.1 ≤ g₁ ∧ g₀ ≤ β p.1 ∧ β p.1 ≤ g₁} :=
    (measurableSet_lt measurable_const hm1).inter
      ((measurableSet_le measurable_const hmα).inter ((measurableSet_le hmα measurable_const).inter
        ((measurableSet_le measurable_const hmβ).inter (measurableSet_le hmβ measurable_const))))
  exact Measurable.ite hS
    (ENNReal.measurable_ofReal.comp ((hmα.mul hm1.inv).mul
      ((hmβ.mul hm1).neg.exp.sub ((measurable_const.mul hm1).neg.exp))))
    measurable_const

/-- Residual Lévy intensity measure on `X × ℝ≥0` splitting `γ(α, β)` above `γ(α, g₁)`. -/
def gammaResidualIntensity (α β : X → ℝ) (g₀ g₁ : ℝ) (μ : Measure X) : Measure (X × ℝ≥0) :=
  (μ.prod (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal)).withDensity
    (gammaResidualDensity α β g₀ g₁)

/-- Defining equation for `ProbabilityTheory.gammaResidualIntensity`. -/
theorem gammaResidualIntensity_def (α β : X → ℝ) (g₀ g₁ : ℝ) (μ : Measure X) :
    gammaResidualIntensity α β g₀ g₁ μ =
      (μ.prod (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal)).withDensity
        (gammaResidualDensity α β g₀ g₁) := (rfl)

/-- `gammaResidualIntensity` is `σ`-finite whenever `μ` is `σ`-finite. -/
instance sigmaFinite_gammaResidualIntensity {α β : X → ℝ} {g₀ g₁ : ℝ} {μ : Measure X}
    [SigmaFinite μ] : SigmaFinite (gammaResidualIntensity α β g₀ g₁ μ) := by
  let : SigmaFinite (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal) :=
    sigmaFinite_map_toNNReal_Ioi
  rw [gammaResidualIntensity_def]
  exact SigmaFinite.withDensity_of_ne_top' fun p ↦ by
    rw [gammaResidualDensity_def]
    split_ifs <;> [exact ENNReal.ofReal_ne_top; exact ENNReal.zero_ne_top]

/-- **Intensity splitting:** when `0 < g₀ ≤ g₁` and `g₀ ≤ α, β ≤ g₁` hold `μ`-a.e.,
`gammaLevyIntensity α β μ` splits as `gammaLevyIntensity α (fun _ ↦ g₁) μ` plus
`gammaResidualIntensity α β g₀ g₁ μ`. -/
theorem gammaLevyIntensity_eq_add_residual {α β : X → ℝ} {μ : Measure X}
    (hα : Measurable α) (hβ : Measurable β) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁)
    (hαBnd : ∀ᵐ x ∂μ, g₀ ≤ α x ∧ α x ≤ g₁) (hβBnd : ∀ᵐ x ∂μ, g₀ ≤ β x ∧ β x ≤ g₁) :
    gammaLevyIntensity α β μ =
      gammaLevyIntensity α (fun _ ↦ g₁) μ + gammaResidualIntensity α β g₀ g₁ μ := by
  let ν₀ := ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal
  let S : Set X := {x | g₀ ≤ α x ∧ α x ≤ g₁ ∧ g₀ ≤ β x ∧ β x ≤ g₁}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const hα).inter ((measurableSet_le hα measurable_const).inter
      ((measurableSet_le measurable_const hβ).inter (measurableSet_le hβ measurable_const)))
  have hS_ae : μ Sᶜ = 0 := by
    rw [show Sᶜ = {x | ¬ (g₀ ≤ α x ∧ α x ≤ g₁ ∧ g₀ ≤ β x ∧ β x ≤ g₁)} from rfl, ← ae_iff]
    filter_upwards [hαBnd, hβBnd] with x hxα hxβ
    exact ⟨hxα.1, hxα.2, hxβ.1, hxβ.2⟩
  have hprod_null : (μ.prod ν₀) (Sᶜ ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, hS_ae, zero_mul]
  have hae : (fun p ↦ gammaProcessLevyDensity α (fun _ ↦ g₁) p +
      gammaResidualDensity α β g₀ g₁ p) =ᵐ[μ.prod ν₀] gammaProcessLevyDensity α β := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hprod_null
    by_contra hpS
    apply hp
    have hx : p.1 ∈ S := by simpa using hpS
    rcases hx with ⟨hα0, hα1, hβ0, hβ1⟩
    have hαp : 0 < α p.1 := hg₀.trans_le hα0
    have hβp : 0 < β p.1 := hg₀.trans_le hβ0
    have hg1p : 0 < g₁ := hg₀.trans_le hg₀₁
    by_cases hs : 0 < (p.2 : ℝ)
    · rw [gammaProcessLevyDensity_def, gammaProcessLevyDensity_def, gammaResidualDensity_def,
        ite_eq_left ⟨hs, hαp, hg1p⟩, ite_eq_left ⟨hs, hα0, hα1, hβ0, hβ1⟩,
        ite_eq_left ⟨hs, hαp, hβp⟩]
      have h1 : 0 ≤ α p.1 * (p.2 : ℝ)⁻¹ * Real.exp (-(g₁ * (p.2 : ℝ))) := by positivity
      have h2 : 0 ≤ α p.1 * (p.2 : ℝ)⁻¹ *
          (Real.exp (-(β p.1 * (p.2 : ℝ))) - Real.exp (-(g₁ * (p.2 : ℝ)))) :=
        mul_nonneg (mul_nonneg hαp.le (inv_nonneg.mpr hs.le))
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hβ1 hs.le))))
      rw [← ENNReal.ofReal_add h1 h2]
      congr 1
      ring
    · rw [gammaProcessLevyDensity_def, gammaProcessLevyDensity_def, gammaResidualDensity_def,
        ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.1),
        ite_eq_right (fun h ↦ hs h.1), add_zero]
  rw [gammaLevyIntensity_def, gammaLevyIntensity_def, gammaResidualIntensity_def,
    ← withDensity_add_left (measurable_gammaProcessLevyDensity hα measurable_const)]
  exact (withDensity_congr_ae hae).symm

/-- **Finite total mass of the residual intensity:** bounded above by
`ENNReal.ofReal ((μ.real Set.univ) * g₁ * Real.log (g₁ / g₀))`. -/
theorem gammaResidualIntensity_univ_le {α β : X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hα : Measurable α) (hβ : Measurable β) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁) :
    gammaResidualIntensity α β g₀ g₁ μ Set.univ ≤
      ENNReal.ofReal ((μ.real Set.univ) * g₁ * Real.log (g₁ / g₀)) := by
  have hg1 : 0 < g₁ := hg₀.trans_le hg₀₁
  let ν₀ := ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).map Real.toNNReal
  rw [gammaResidualIntensity_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_gammaResidualDensity hα hβ g₀ g₁).aemeasurable]
  have hinner (x : X) :
      (∫⁻ s, gammaResidualDensity α β g₀ g₁ (x, s) ∂ν₀) ≤
        ENNReal.ofReal (g₁ * Real.log (g₁ / g₀)) := by
    rw [lintegral_map (f := fun s : ℝ≥0 ↦ gammaResidualDensity α β g₀ g₁ (x, s))
      ((measurable_gammaResidualDensity hα hβ g₀ g₁).comp measurable_prodMk_left)
      measurable_real_toNNReal]
    have hpt : Set.EqOn
        (fun s : ℝ ↦ gammaResidualDensity α β g₀ g₁ (x, s.toNNReal))
        (fun s : ℝ ↦ if g₀ ≤ α x ∧ α x ≤ g₁ ∧ g₀ ≤ β x ∧ β x ≤ g₁ then
          ENNReal.ofReal (α x * s⁻¹ * (Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)))) else 0)
        (Ioi (0 : ℝ)) := fun s hs ↦ by
      dsimp only
      rw [gammaResidualDensity_def, Real.coe_toNNReal s hs.le]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩)
      · exact False.elim (h1 ⟨hs, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩)
      · rfl
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
    by_cases hx : g₀ ≤ α x ∧ α x ≤ g₁ ∧ g₀ ≤ β x ∧ β x ≤ g₁
    · have hite : (∫⁻ s in Ioi (0 : ℝ),
          if g₀ ≤ α x ∧ α x ≤ g₁ ∧ g₀ ≤ β x ∧ β x ≤ g₁ then
            ENNReal.ofReal (α x * s⁻¹ * (Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)))) else 0) =
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (α x * s⁻¹ * (Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)))) :=
        setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ite_eq_left hx
      rw [hite]
      have hmono : ∀ s ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (α x * s⁻¹ * (Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)))) ≤
            ENNReal.ofReal g₁ * ENNReal.ofReal
              ((1 - Real.exp (-((g₁ - g₀) * s))) * s⁻¹ * Real.exp (-(g₀ * s))) := by
        intro s hs
        rw [← ENNReal.ofReal_mul hg1.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdif_eq : (1 - Real.exp (-((g₁ - g₀) * s))) * s⁻¹ * Real.exp (-(g₀ * s)) =
            s⁻¹ * (Real.exp (-(g₀ * s)) - Real.exp (-(g₁ * s))) := by
          have hexp : Real.exp (-((g₁ - g₀) * s)) * Real.exp (-(g₀ * s)) =
              Real.exp (-(g₁ * s)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (1 - Real.exp (-((g₁ - g₀) * s))) * s⁻¹ * Real.exp (-(g₀ * s))
              = s⁻¹ * (Real.exp (-(g₀ * s)) -
                  Real.exp (-((g₁ - g₀) * s)) * Real.exp (-(g₀ * s))) := by ring
            _ = _ := by rw [hexp]
        rw [hdif_eq]
        have hexp_le : Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)) ≤
            Real.exp (-(g₀ * s)) - Real.exp (-(g₁ * s)) :=
          sub_le_sub_right (Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_right hx.2.2.1 hs.le))) _
        have hexp_nn : 0 ≤ Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_right hx.2.2.2 hs.le)))
        have hs_inv_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
        calc α x * s⁻¹ * (Real.exp (-(β x * s)) - Real.exp (-(g₁ * s)))
            ≤ g₁ * s⁻¹ * (Real.exp (-(β x * s)) - Real.exp (-(g₁ * s))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2.1 hs_inv_nn) hexp_nn
          _ ≤ g₁ * s⁻¹ * (Real.exp (-(g₀ * s)) - Real.exp (-(g₁ * s))) :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hg1.le hs_inv_nn)
          _ = g₁ * (s⁻¹ * (Real.exp (-(g₀ * s)) - Real.exp (-(g₁ * s)))) := by ring
      refine (setLIntegral_mono' measurableSet_Ioi hmono).trans_eq ?_
      rw [lintegral_const_mul _ (by fun_prop),
        lintegral_one_sub_exp_mul_inv_exp_neg_Ioi (sub_nonneg.mpr hg₀₁) hg₀,
        ← ENNReal.ofReal_mul hg1.le]
      rw [show 1 + (g₁ - g₀) / g₀ = g₁ / g₀ by field_simp [hg₀.ne']; ring]
    · simp only [hx, ↓reduceIte, lintegral_zero, zero_le]
  calc (∫⁻ x, ∫⁻ s, gammaResidualDensity α β g₀ g₁ (x, s) ∂ν₀ ∂μ)
      ≤ ∫⁻ _, ENNReal.ofReal (g₁ * Real.log (g₁ / g₀)) ∂μ := lintegral_mono hinner
    _ = ENNReal.ofReal (g₁ * Real.log (g₁ / g₀)) * μ Set.univ := by rw [lintegral_const]
    _ = ENNReal.ofReal ((μ.real Set.univ) * g₁ * Real.log (g₁ / g₀)) := by
        have hlog_nn : 0 ≤ Real.log (g₁ / g₀) := Real.log_nonneg ((one_le_div hg₀).mpr hg₀₁)
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def,
          ← ENNReal.ofReal_mul (mul_nonneg hg1.le hlog_nn), mul_comm (g₁ * Real.log (g₁ / g₀)),
          mul_assoc]

/-- The residual Gamma Lévy intensity is a finite measure whenever `μ` is finite and
`0 < g₀ ≤ g₁`. -/
theorem isFiniteMeasure_gammaResidualIntensity {α β : X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hα : Measurable α) (hβ : Measurable β) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁) :
    IsFiniteMeasure (gammaResidualIntensity α β g₀ g₁ μ) :=
  ⟨(gammaResidualIntensity_univ_le hα hβ hg₀ hg₀₁).trans_lt ENNReal.ofReal_lt_top⟩

/-- Concrete 1D lower bound for the Gamma measure of `[u, v]` when `0 ≤ u < v`. -/
theorem gammaMeasure_Icc_ge {a r u v : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 0 ≤ u) (huv : u < v) :
    (v - u) / 2 * (r ^ a / Real.Gamma a *
        min (((u + v) / 2) ^ (a - 1)) (v ^ (a - 1)) * Real.exp (-(r * v))) ≤
      (gammaMeasure a r).real (Icc u v) := by
  let := isProbabilityMeasure_gammaMeasure ha hr
  let m : ℝ := (u + v) / 2
  have hm_u : u < m := by dsimp [m]; linarith
  have hm_v : m < v := by dsimp [m]; linarith
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hv_pos : 0 < v := by linarith
  refine le_trans ?_ (measureReal_mono (Icc_subset_Icc_left hm_u.le))
  rw [measureReal_def, gammaMeasure, withDensity_apply _ measurableSet_Icc]
  have hint : IntegrableOn (gammaPDFReal a r) (Icc m v) volume :=
    (TauCeti.Probability.integrable_gammaPDFReal ha hr).integrableOn
  rw [show (∫⁻ x in Icc m v, gammaPDF a r x) = ∫⁻ x in Icc m v, ENNReal.ofReal (gammaPDFReal a r x)
      from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ gammaPDFReal_nonneg ha hr _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gammaPDFReal_nonneg ha hr _)]
  let c : ℝ := r ^ a / Real.Gamma a * min (m ^ (a - 1)) (v ^ (a - 1)) * Real.exp (-(r * v))
  have hc_le : ∀ x ∈ Icc m v, c ≤ gammaPDFReal a r x := by
    intro x hx
    have hx_pos : 0 < x := hm_pos.trans_le hx.1
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx_pos.le]
    have hexp : Real.exp (-(r * v)) ≤ Real.exp (-(r * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.2 hr.le))
    have hpow : min (m ^ (a - 1)) (v ^ (a - 1)) ≤ x ^ (a - 1) := by
      rcases le_total 1 a with ha1 | ha1
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hm_pos.le hx.1 (sub_nonneg.mpr ha1))
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (sub_nonpos.mpr ha1))
    have hconst : 0 ≤ r ^ a / Real.Gamma a := by
      exact div_nonneg (Real.rpow_nonneg hr.le a) (Real.Gamma_pos_of_pos ha).le
    have hmin_nn : 0 ≤ min (m ^ (a - 1)) (v ^ (a - 1)) :=
      le_min (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hv_pos.le _)
    calc c = r ^ a / Real.Gamma a * min (m ^ (a - 1)) (v ^ (a - 1)) * Real.exp (-(r * v)) := rfl
      _ ≤ r ^ a / Real.Gamma a * (x ^ (a - 1)) * Real.exp (-(r * v)) := by
          gcongr
      _ ≤ r ^ a / Real.Gamma a * (x ^ (a - 1)) * Real.exp (-(r * x)) := by
          gcongr
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Icc m v) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hmono := setIntegral_mono_on hint_c hint measurableSet_Icc hc_le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hm_v.le] at hmono
  simpa only [m, show v - (u + v) / 2 = (v - u) / 2 by ring] using hmono

/-- Any closed interval `[u, v]` with `0 ≤ u < v` has strictly positive `gammaMeasure a r` mass.
-/
theorem gammaMeasure_Icc_pos {a r u v : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 0 ≤ u) (huv : u < v) :
    0 < (gammaMeasure a r).real (Icc u v) := by
  have hm_pos : 0 < (u + v) / 2 := by linarith
  have hv_pos : 0 < v := by linarith
  have hpos_lb : 0 < (v - u) / 2 * (r ^ a / Real.Gamma a *
      min (((u + v) / 2) ^ (a - 1)) (v ^ (a - 1)) * Real.exp (-(r * v))) :=
    mul_pos (by linarith) (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hr a)
      (Real.Gamma_pos_of_pos ha)) (lt_min (Real.rpow_pos_of_pos hm_pos _)
      (Real.rpow_pos_of_pos hv_pos _))) (Real.exp_pos _))
  exact hpos_lb.trans_le (gammaMeasure_Icc_ge ha hr hu huv)

/-- **Superposition splitting in law:** under `[IsFiniteMeasure μ]`, `0 < g₀ ≤ g₁`, and
`g₀ ≤ α, β ≤ g₁` `μ`-a.e., the law of a heterogeneous gamma process `Γ(α, β; μ)` equals the
convolution of `gammaProcessLaw α (fun _ ↦ g₁) μ` and the Poisson Lévy–Itô jump law of
`gammaResidualIntensity α β g₀ g₁ μ`. -/
theorem IsGammaProcess.map_eq_add_residual
    {P : Measure Ω} {Φ : Ω → Measure X} {α β : X → ℝ} {μ : Measure X}
    (hΦ : IsGammaProcess P Φ α β μ) [IsFiniteMeasure μ]
    (hα : Measurable α) (hβ : Measurable β) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁)
    (hαBnd : ∀ᵐ x ∂μ, g₀ ≤ α x ∧ α x ≤ g₁) (hβBnd : ∀ᵐ x ∂μ, g₀ ≤ β x ∧ β x ≤ g₁) :
    P.map Φ = ((gammaProcessLaw α (fun _ ↦ g₁) μ).prod
        ((gammaResidualIntensity α β g₀ g₁ μ).poissonLaw.map (Measure.levyItoJumpMeasure 0))).map
      (fun q : Measure X × Measure X ↦ q.1 + q.2) := by
  let := hΦ.isProbabilityMeasure
  let ν_res := gammaResidualIntensity α β g₀ g₁ μ
  let P₁ : Measure (Measure X) := gammaProcessLaw α (fun _ ↦ g₁) μ
  let P_res : Measure (Measure X) := ν_res.poissonLaw.map (Measure.levyItoJumpMeasure 0)
  let := isProbabilityMeasure_gammaProcessLaw α (fun _ ↦ g₁) μ
  have hP_res_prob : IsProbabilityMeasure P_res :=
    (Measure.isProbabilityMeasure_map_iff
      (Measure.measurable_levyItoJumpMeasure 0).aemeasurable).mpr inferInstance
  refine Measure.map_eq_of_laplaceFunctional_eq hΦ.measurable.aemeasurable
    (measurable_fst.add measurable_snd).aemeasurable fun f hf ↦ ?_
  have hind : IndepFun (Prod.fst : Measure X × Measure X → Measure X) Prod.snd (P₁.prod P_res) :=
    indepFun_prod measurable_id measurable_id
  rw [hΦ.laplaceFunctional_eq hf,
    hind.laplaceFunctional_add measurable_fst measurable_snd hf,
    show (P₁.prod P_res).laplaceFunctional Prod.fst f = P₁.laplaceFunctional id f by
      simpa [Measure.laplaceFunctional_def] using
        (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P_res)).lintegral_comp
          (Measure.measurable_expNeg_lintegral measurable_id hf),
    show (P₁.prod P_res).laplaceFunctional Prod.snd f = P_res.laplaceFunctional id f by
      simpa [Measure.laplaceFunctional_def] using
        (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P_res)).lintegral_comp
          (Measure.measurable_expNeg_lintegral measurable_id hf),
    (isGammaProcess_gammaProcessLaw α (fun _ ↦ g₁) μ).laplaceFunctional_eq hf]
  have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun g hg ↦ Measure.laplaceFunctional_poissonLaw ν_res hg
  rw [Measure.laplaceFunctional_map _ (Measure.measurable_levyItoJumpMeasure 0)
      measurable_id hf]
  have hres_lap := hpois.laplaceFunctional_levyItoJumpMeasure 0 hf
  simp only [id_eq, lintegral_zero_measure, zero_add] at hres_lap
  dsimp only [Function.comp_def, id_eq]
  rw [hres_lap, gammaProcessLaplace_def, gammaProcessLaplace_def, ← ENNReal.coe_mul,
    ← ENNReal.expNeg_add]
  have hF_m :
      Measurable fun p : X × ℝ≥0 ↦ 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hf.comp measurable_fst))))
  rw [← lintegral_add_measure, ← gammaLevyIntensity_eq_add_residual hα hβ hg₀ hg₀₁ hαBnd hβBnd]

/-- **Heterogeneous small-ball lower bound:** for `[IsFiniteMeasure μ]`, `0 < g₀ ≤ g₁`, and
`g₀ ≤ α, β ≤ g₁` `μ`-a.e., the probability that `(Φ ω (A j)).toReal` stays within `δ` of `w j`
for all `j : Fin k` on pairwise disjoint measurable sets `A j` is bounded below by the
rate-`g₁` product of Gamma interval probabilities penalized by `exp (-μ(X) * g₁ * log(g₁ / g₀))`.
-/
theorem IsGammaProcess.smallBall_lower_bound
    {P : Measure Ω} {Φ : Ω → Measure X} {α β : X → ℝ} {μ : Measure X}
    (hΦ : IsGammaProcess P Φ α β μ) [IsFiniteMeasure μ]
    (hα : Measurable α) (hβ : Measurable β) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁)
    (hαBnd : ∀ᵐ x ∂μ, g₀ ≤ α x ∧ α x ≤ g₁)
    (hβBnd : ∀ᵐ x ∂μ, g₀ ≤ β x ∧ β x ≤ g₁)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (Disjoint on A)) (w : Fin k → ℝ) (δ : ℝ) :
    Real.exp (-((μ.real Set.univ) * g₁ * Real.log (g₁ / g₀))) *
        ∏ j : Fin k, (gammaMeasure (∫ x in A j, α x ∂μ) g₁).real (Icc (w j - δ) (w j + δ)) ≤
      P.real {ω | ∀ j : Fin k, |(Φ ω (A j)).toReal - w j| ≤ δ} := by
  classical
  let := hΦ.isProbabilityMeasure
  have hg1 : 0 < g₁ := hg₀.trans_le hg₀₁
  let E : Set (Measure X) := {η : Measure X | ∀ j : Fin k, |(η (A j)).toReal - w j| ≤ δ}
  have hE_eq : E = ⋂ j : Fin k, (fun η : Measure X ↦ (η (A j)).toReal) ⁻¹'
      Icc (w j - δ) (w j + δ) := by
    ext η
    simp only [E, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Icc, abs_sub_le_iff,
      sub_le_iff_le_add]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hE_m : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Icc.preimage (Measure.measurable_coe (hA j)).ennreal_toReal
  let ν_res := gammaResidualIntensity α β g₀ g₁ μ
  let P₁ : Measure (Measure X) := gammaProcessLaw α (fun _ ↦ g₁) μ
  let P_res : Measure (Measure X) := ν_res.poissonLaw.map (Measure.levyItoJumpMeasure 0)
  let := isProbabilityMeasure_gammaProcessLaw α (fun _ ↦ g₁) μ
  have hP_res_prob : IsProbabilityMeasure P_res :=
    (Measure.isProbabilityMeasure_map_iff
      (Measure.measurable_levyItoJumpMeasure 0).aemeasurable).mpr inferInstance
  have hmap_eq : P.map Φ = (P₁.prod P_res).map (fun q : Measure X × Measure X ↦ q.1 + q.2) :=
    hΦ.map_eq_add_residual hα hβ hg₀ hg₀₁ hαBnd hβBnd
  let Z₀ : Set (Measure X) := {η : Measure X | η Set.univ = 0}
  have hZ₀_m : MeasurableSet Z₀ :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  have hpres_zero :
      ENNReal.ofReal (Real.exp (-((μ.real Set.univ) * g₁ * Real.log (g₁ / g₀)))) ≤ P_res Z₀ := by
    have hsub : {M : Measure (X × ℝ≥0) | M Set.univ = 0} ⊆
        (Measure.levyItoJumpMeasure 0) ⁻¹' Z₀ := by
      intro M hM
      rw [mem_preimage, mem_ofPred_eq, Measure.measure_univ_eq_zero.mp hM,
        Measure.levyItoJumpMeasure_zero_right]
      simp
    have hvoid : ν_res.poissonLaw {M : Measure (X × ℝ≥0) | M Set.univ = 0} =
        (ENNReal.expNeg (ν_res Set.univ) : ℝ≥0∞) := by
      have htop := Measure.laplaceFunctional_indicator_top (P := ν_res.poissonLaw)
        measurable_id MeasurableSet.univ
      simp only [id_eq] at htop
      rw [← htop, Measure.laplaceFunctional_poissonLaw _
        (measurable_const.indicator MeasurableSet.univ)]
      have hconst : (fun p : X × ℝ≥0 ↦ 1 - (ENNReal.expNeg
          ((Set.univ : Set (X × ℝ≥0)).indicator (fun _ ↦ ∞) p) : ℝ≥0∞)) = fun _ ↦ 1 := by
        ext; simp
      rw [hconst, lintegral_one]
    have hlog_nn : 0 ≤ (μ.real Set.univ) * g₁ * Real.log (g₁ / g₀) :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hg1.le)
        (Real.log_nonneg ((one_le_div hg₀).mpr hg₀₁))
    rw [← coe_expNeg_ofReal hlog_nn, Measure.map_apply (Measure.measurable_levyItoJumpMeasure 0)
      hZ₀_m]
    refine le_trans (ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
      (gammaResidualIntensity_univ_le hα hβ hg₀ hg₀₁))) ?_
    rw [← hvoid]
    exact measure_mono hsub
  have hprod_lb : P₁ E * P_res Z₀ ≤ P {ω | ∀ j : Fin k, |(Φ ω (A j)).toReal - w j| ≤ δ} := by
    have hpre : {ω | ∀ j : Fin k, |(Φ ω (A j)).toReal - w j| ≤ δ} = Φ ⁻¹' E := rfl
    rw [hpre, ← Measure.map_apply hΦ.measurable hE_m, hmap_eq,
      Measure.map_apply (f := fun q : Measure X × Measure X ↦ q.1 + q.2)
        (measurable_fst.add measurable_snd) hE_m]
    refine le_trans (le_of_eq (Measure.prod_prod E Z₀).symm) (measure_mono fun q hq ↦ ?_)
    rcases hq with ⟨hq1, hq2⟩
    have hq2' : q.2 = 0 := Measure.measure_univ_eq_zero.mp hq2
    simpa only [mem_preimage, hq2', add_zero] using hq1
  by_cases hzero : ∃ j : Fin k, ∫ x in A j, α x ∂μ ≤ 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have ha_j0 : ∫ x in A j₀, α x ∂μ = 0 := by
      have hαNonneg : ∀ᵐ x ∂μ.restrict (A j₀), 0 ≤ α x := by
        filter_upwards [ae_restrict_of_ae hαBnd] with x hx
        exact hg₀.le.trans hx.1
      exact le_antisymm hj₀ (integral_nonneg_of_ae hαNonneg)
    have hgm_zero : gammaMeasure (∫ x in A j₀, α x ∂μ) g₁ = 0 := by
      ext s _
      rw [ha_j0, gammaMeasure, withDensity_apply' _ _]
      simp [gammaPDF_eq]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hgm_zero]), mul_zero]
    exact measureReal_nonneg
  · push Not at hzero
    have hP1 : IsGammaProcess P₁ id α (fun _ ↦ g₁) μ := isGammaProcess_gammaProcessLaw α _ μ
    have hindep := hP1.iIndepFun_toReal_apply hA hd
    have hlaw (j : Fin k) :
        HasLaw (fun η : Measure X ↦ (η (A j)).toReal)
          (gammaMeasure (∫ x in A j, α x ∂μ) g₁) P₁ :=
      hP1.hasLaw_toReal_apply hα measurable_const (hA j) hg1
        ((ae_restrict_of_ae hαBnd).mono fun _ h ↦ hg₀.trans_le h.1)
        (ae_of_all _ fun _ ↦ rfl) (hzero j)
    have hP1_E : P₁ E = ∏ j : Fin k,
        gammaMeasure (∫ x in A j, α x ∂μ) g₁ (Icc (w j - δ) (w j + δ)) := by
      have hset : E = ⋂ j ∈ Finset.univ, (fun η : Measure X ↦ (η (A j)).toReal) ⁻¹'
          Icc (w j - δ) (w j + δ) := by
        rw [hE_eq]; simp only [Finset.mem_univ, iInter_true]
      rw [hset]
      have hmul := hindep.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun j ↦ Icc (w j - δ) (w j + δ)) (fun _ _ ↦ measurableSet_Icc)
      simp only [id_eq] at hmul
      rw [hmul]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Measure.map_apply (Measure.measurable_coe (hA j)).ennreal_toReal
          measurableSet_Icc, (hlaw j).map_eq]
    have hreal_lb := ENNReal.toReal_mono (measure_ne_top P _)
      ((mul_le_mul' (le_of_eq hP1_E.symm) hpres_zero).trans hprod_lb)
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] at hreal_lb
    simpa only [measureReal_def] using hreal_lb

/-- Strict positivity of the small-ball probability when each cell `A j` has `μ (A j) > 0`. -/
theorem IsGammaProcess.smallBall_pos
    {P : Measure Ω} {Φ : Ω → Measure X} {α β : X → ℝ} {μ : Measure X}
    (hΦ : IsGammaProcess P Φ α β μ) [IsFiniteMeasure μ]
    (hα : Measurable α) (hβ : Measurable β) {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁)
    (hαBnd : ∀ᵐ x ∂μ, g₀ ≤ α x ∧ α x ≤ g₁)
    (hβBnd : ∀ᵐ x ∂μ, g₀ ≤ β x ∧ β x ≤ g₁)
    {k : ℕ} {A : Fin k → Set X} (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (Disjoint on A)) (hμA : ∀ j, 0 < μ (A j))
    (w : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw_lo : ∀ j, 0 ≤ w j - δ) :
    0 < P.real {ω | ∀ j : Fin k, |(Φ ω (A j)).toReal - w j| ≤ δ} := by
  have hg1 : 0 < g₁ := hg₀.trans_le hg₀₁
  have hprod_pos : 0 < Real.exp (-((μ.real Set.univ) * g₁ * Real.log (g₁ / g₀))) *
      ∏ j : Fin k, (gammaMeasure (∫ x in A j, α x ∂μ) g₁).real (Icc (w j - δ) (w j + δ)) := by
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun j _ ↦ ?_)
    have hαInt : IntegrableOn α (A j) μ := by
      refine IntegrableOn.of_bound (measure_lt_top _ _) hα.aestronglyMeasurable
        (max (|g₀|) (|g₁|)) ?_
      filter_upwards [ae_restrict_of_ae hαBnd] with x hx
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_max_left (|g₀|) (|g₁|))).trans ((neg_abs_le g₀).trans hx.1),
        hx.2.trans ((le_abs_self g₁).trans (le_max_right _ _))⟩
    have ha_pos : 0 < ∫ x in A j, α x ∂μ := by
      have hle : g₀ * μ.real (A j) ≤ ∫ x in A j, α x ∂μ := by
        have hc : IntegrableOn (fun _ : X ↦ g₀) (A j) μ :=
          integrableOn_const (measure_ne_top μ _)
        have hmono := setIntegral_mono_ae_restrict hc hαInt
          ((ae_restrict_of_ae hαBnd).mono fun _ h ↦ h.1)
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
      have hμPos : 0 < μ.real (A j) := ENNReal.toReal_pos (hμA j).ne' (measure_ne_top μ _)
      exact (mul_pos hg₀ hμPos).trans_le hle
    exact gammaMeasure_Icc_pos ha_pos hg1 (hw_lo j) (by linarith)
  exact hprod_pos.trans_le (hΦ.smallBall_lower_bound hα hβ hg₀ hg₀₁ hαBnd hβBnd hA hd w δ)

end SmallBall

/-! ### Section 6: Domain-Authentic `[Nontrivial]` Witnesses on `ℝ` -/
section RealWitnesses

/-- Positive `[Nontrivial]` existence witness on `ℝ` for a heterogeneous gamma process. -/
theorem exists_isGammaProcess_real :
    ∃ P : Measure (Measure ℝ),
      IsGammaProcess P id (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
  ⟨gammaProcessLaw (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)),
    isGammaProcess_gammaProcessLaw _ _ _⟩

private lemma volume_Icc_zero_one :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- Negative separation witness on `ℝ`: a point-mass law at `volume.restrict [0, 1]` is not a
gamma process with `α = 1`, `β = 1`, and `μ = volume.restrict [0, 1]`. -/
theorem not_isGammaProcess_const_real :
    ¬ IsGammaProcess (Measure.dirac ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))) id
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
        ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  intro h
  have h1 := h.laplaceFunctional_eq (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [Measure.laplaceFunctional_def, lintegral_dirac' _ (Measure.measurable_expNeg_lintegral
      measurable_id measurable_const), id_eq, lintegral_const, volume_Icc_zero_one, one_mul] at h1
  have hind : (fun _ : ℝ ↦ (1 : ℝ≥0∞)) =
      (Set.univ : Set ℝ).indicator fun _ ↦ ENNReal.ofReal 1 := by
    ext; simp
  rw [hind, gammaProcessLaplace_indicator_ofReal_const_rate measurable_const measurable_const
      MeasurableSet.univ one_pos (ae_of_all _ fun _ ↦ one_pos) (ae_of_all _ fun _ ↦ rfl)
      (integrableOn_const (by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp)) zero_le_one,
    Measure.restrict_univ, setIntegral_const, smul_eq_mul,
    show (volume : Measure ℝ).real (Icc (0 : ℝ) 1) = 1 by
      rw [Real.volume_real_Icc_of_le zero_le_one]; norm_num,
    one_mul] at h1
  have h2 : (ENNReal.expNeg 1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-1)) := by
    simpa only [ENNReal.ofReal_one] using coe_expNeg_ofReal zero_le_one
  rw [h2] at h1
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at hreal
  norm_num [Real.rpow_neg_one] at hreal
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr
      (lt_trans (by norm_num) Real.exp_one_gt_d9)
  linarith

end RealWitnesses

end ProbabilityTheory
