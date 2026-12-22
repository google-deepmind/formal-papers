module

public import PaperLib.Probability.Kernel.BivariateDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Conditional Density Kernels, Planar Sum Conditioning, and Quantile Confidence Intervals

This module develops normalized conditional Lebesgue densities, regularized conditional density
Markov kernels, regular conditional distribution disintegration under
`ProbabilityTheory.HasBivariatePDF`, planar sum conditioning for $(X, X + Y)$ and $(X + Y, X)$
under general and nonnegative-quadrant joint densities, and monotone quantile right-inverse
probability-$p$ confidence interval identities.

## Main declarations

- `ProbabilityTheory.condPDF`, `ProbabilityTheory.condDensityCDF`,
  `ProbabilityTheory.condDensitySurvival`: normalized conditional density, conditional cumulative
  distribution, and conditional survival functions of $g : \mathbb{R} \to \mathbb{R} \to
  \mathbb{R}$.
- `ProbabilityTheory.regularizedCondDensity`, `ProbabilityTheory.condDensityKernel`,
  `ProbabilityTheory.instIsMarkovKernelCondDensityKernel`: Borel product-measurable regularized
  kernel density $k_g$ with unit fiber integrals and Markov transition kernel $\kappa_g$.
- `ProbabilityTheory.HasBivariatePDF.map_prod_eq_compProd_condDensityKernel`,
  `ProbabilityTheory.HasBivariatePDF.condDistrib_ae_eq_withDensity_condPDF`,
  `ProbabilityTheory.HasBivariatePDF.condExp_comp_ae_eq_integral_condPDF`: regular conditional
  distribution disintegration and conditional expectation integral formula.
- `ProbabilityTheory.HasBivariatePDF.condDistrib_add_right_ae_eq_withDensity`,
  `ProbabilityTheory.HasBivariatePDF.condDistrib_fst_given_add_ae_eq_div_Icc`: conditional
  distributions of $X + Y$ given $X$ and of $X$ given $X + Y$.
- `ProbabilityTheory.strictMonoOn_of_strictMonoOn_of_rightInv`,
  `ProbabilityTheory.setIntegral_Icc_symmetric_quantile_eq`,
  `ProbabilityTheory.setIntegral_Icc_eq_sub_of_ordConnected`: quantile right-inverse monotonicity
  and exact probability-$p$ confidence interval identities.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal Topology

section ConditionalDensityDefs

/-- Normalized conditional Lebesgue density $g(u, v) / \int_{\mathbb{R}} g(u, t)\,dt$ when
$t \mapsto g(u, t)$ is Lebesgue integrable with nonzero integral, and $0$ otherwise. -/
noncomputable def condPDF (g : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := by
  classical
  exact if Integrable (g u) volume ∧ ∫ t, g u t ≠ 0 then g u v / ∫ t, g u t else 0

/-- Definitional unfolding of `ProbabilityTheory.condPDF`. -/
lemma condPDF_def (g : ℝ → ℝ → ℝ) (u v : ℝ) : condPDF g u v = by
    classical exact if Integrable (g u) volume ∧ ∫ t, g u t ≠ 0 then g u v / ∫ t, g u t else 0 :=
  rfl

/-- Formula for `condPDF` when $g(u, \cdot)$ is Lebesgue integrable with nonzero integral. -/
theorem condPDF_of_integrable_of_integral_ne_zero {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hint : Integrable (g u) volume) (hne : ∫ t, g u t ≠ 0) (v : ℝ) :
    condPDF g u v = g u v / ∫ t, g u t := by rw [condPDF_def]; exact ite_eq_left ⟨hint, hne⟩

/-- When $t \mapsto g(u, t)$ is not Lebesgue integrable, `ProbabilityTheory.condPDF g u v = 0`. -/
theorem condPDF_of_not_integrable {g : ℝ → ℝ → ℝ} {u : ℝ} (h : ¬ Integrable (g u) volume)
    (v : ℝ) : condPDF g u v = 0 := by rw [condPDF_def]; exact ite_eq_right fun hc ↦ h hc.1

/-- When $\int_{\mathbb{R}} g(u, t)\,dt = 0$, `ProbabilityTheory.condPDF g u v = 0`. -/
theorem condPDF_of_integral_eq_zero {g : ℝ → ℝ → ℝ} {u : ℝ} (h : ∫ t, g u t = 0) (v : ℝ) :
    condPDF g u v = 0 := by rw [condPDF_def]; exact ite_eq_right fun hc ↦ hc.2 h

/-- Regularized kernel density $g^+(u, v) / \int g^+(u, t)\,dt$ on measurable positive-finite
fibers of $g^+ = \max(g, 0)$, with unit-interval fallback $\mathbf{1}_{[0, 1]}(v)$ otherwise. -/
noncomputable def regularizedCondDensity (g : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := by
  classical
  exact if Measurable (Function.uncurry g) ∧
      Integrable (fun t ↦ max (g u t) 0) volume ∧ 0 < ∫ t, max (g u t) 0
    then max (g u v) 0 / ∫ t, max (g u t) 0
    else (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) v

/-- Definitional unfolding of `ProbabilityTheory.regularizedCondDensity`. -/
lemma regularizedCondDensity_def (g : ℝ → ℝ → ℝ) (u v : ℝ) :
    regularizedCondDensity g u v = by
      classical
      exact if Measurable (Function.uncurry g) ∧
          Integrable (fun t ↦ max (g u t) 0) volume ∧ 0 < ∫ t, max (g u t) 0
        then max (g u v) 0 / ∫ t, max (g u t) 0
        else (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) v := rfl

/-- Formula for `regularizedCondDensity` on measurable positive-finite fibers of $g^+$. -/
theorem regularizedCondDensity_of_measurable_of_integrable_of_pos {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) {u : ℝ}
    (hint : Integrable (fun t ↦ max (g u t) 0) volume)
    (hpos : 0 < ∫ t, max (g u t) 0) (v : ℝ) :
    regularizedCondDensity g u v = max (g u v) 0 / ∫ t, max (g u t) 0 := by
  rw [regularizedCondDensity_def]; exact ite_eq_left ⟨hg, hint, hpos⟩

/-- Fallback formula $\mathbf{1}_{[0, 1]}(v)$ for `regularizedCondDensity`. -/
theorem regularizedCondDensity_of_not {g : ℝ → ℝ → ℝ} {u : ℝ}
    (h : ¬ (Measurable (Function.uncurry g) ∧
      Integrable (fun t ↦ max (g u t) 0) volume ∧ 0 < ∫ t, max (g u t) 0)) (v : ℝ) :
    regularizedCondDensity g u v = (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) v := by
  rw [regularizedCondDensity_def]; exact ite_eq_right h

private lemma integrable_and_pos_iff_lintegral {h : ℝ → ℝ} (hm : Measurable h)
    (hnn : ∀ t, 0 ≤ h t) :
    (Integrable h volume ∧ 0 < ∫ t, h t) ↔
      0 < ∫⁻ t, ENNReal.ofReal (h t) ∧ (∫⁻ t, ENNReal.ofReal (h t)) < ⊤ := by
  have hint_iff : Integrable h volume ↔ (∫⁻ t, ENNReal.ofReal (h t)) < ⊤ := by
    rw [Integrable, and_iff_right hm.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  constructor
  · rintro ⟨hint, hpos⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
    exact ⟨hof ▸ ENNReal.ofReal_pos.mpr hpos, hint_iff.mp hint⟩
  · rintro ⟨hpos, hlt⟩
    have hint := hint_iff.mpr hlt
    have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
    exact ⟨hint, ENNReal.ofReal_pos.mp (hof.symm ▸ hpos)⟩

/-- Uncurried `ProbabilityTheory.regularizedCondDensity g` is Borel measurable on
$\mathbb{R} \times \mathbb{R}$ for every $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem measurable_uncurry_regularizedCondDensity (g : ℝ → ℝ → ℝ) :
    Measurable (Function.uncurry (regularizedCondDensity g)) := by
  classical
  have hfb : Measurable (fun p : ℝ × ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2) :=
    (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  by_cases hg : Measurable (Function.uncurry g)
  · have hgpos : Measurable (fun p : ℝ × ℝ ↦ max (g p.1 p.2) 0) := hg.max measurable_const
    have hlint : Measurable (fun u : ℝ ↦ ∫⁻ t, ENNReal.ofReal (max (g u t) 0)) :=
      Measurable.lintegral_prod_right' hgpos.ennreal_ofReal
    let S : Set ℝ := {u | 0 < ∫⁻ t, ENNReal.ofReal (max (g u t) 0) ∧
      (∫⁻ t, ENNReal.ofReal (max (g u t) 0)) < ⊤}
    have hSP : MeasurableSet (S ×ˢ (univ : Set ℝ)) :=
      ((measurableSet_lt measurable_const hlint).inter
        (measurableSet_lt hlint measurable_const)).prod MeasurableSet.univ
    have hnum : Measurable (fun p : ℝ × ℝ ↦
        max (g p.1 p.2) 0 / (∫⁻ t, ENNReal.ofReal (max (g p.1 t) 0)).toReal) :=
      hgpos.div ((hlint.comp measurable_fst).ennreal_toReal)
    have heq : Function.uncurry (regularizedCondDensity g) =
        fun p : ℝ × ℝ ↦ if p ∈ S ×ˢ (univ : Set ℝ) then
          max (g p.1 p.2) 0 / (∫⁻ t, ENNReal.ofReal (max (g p.1 t) 0)).toReal
        else (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      ext ⟨u, v⟩; rw [Function.uncurry_apply_pair]
      have hm_u : Measurable (fun t ↦ max (g u t) 0) :=
        (hg.comp measurable_prodMk_left).max measurable_const
      have hiff_u := integrable_and_pos_iff_lintegral hm_u fun t ↦ le_max_right (g u t) 0
      by_cases hu : u ∈ S
      · have hc := hiff_u.mpr hu
        rw [regularizedCondDensity_of_measurable_of_integrable_of_pos hg hc.1 hc.2,
          ite_eq_left (show (u, v) ∈ S ×ˢ (univ : Set ℝ) from ⟨hu, trivial⟩),
          ← ofReal_integral_eq_lintegral_ofReal hc.1
            (Eventually.of_forall fun t ↦ le_max_right (g u t) 0),
          ENNReal.toReal_ofReal hc.2.le]
      · rw [regularizedCondDensity_of_not (fun h ↦ hu (hiff_u.mp h.2)),
          ite_eq_right (show (u, v) ∉ S ×ˢ (univ : Set ℝ) from fun hm ↦ hu hm.1)]
    rw [heq]; exact Measurable.ite hSP hnum hfb
  · have heq : Function.uncurry (regularizedCondDensity g) =
        fun p : ℝ × ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
      ext ⟨u, v⟩
      rw [Function.uncurry_apply_pair, regularizedCondDensity_of_not fun hc ↦ hg hc.1]
    rw [heq]; exact hfb

/-- `ProbabilityTheory.regularizedCondDensity` is everywhere nonnegative. -/
theorem regularizedCondDensity_nonneg (g : ℝ → ℝ → ℝ) (u v : ℝ) :
    0 ≤ regularizedCondDensity g u v := by
  by_cases hc : Measurable (Function.uncurry g) ∧
      Integrable (fun t ↦ max (g u t) 0) volume ∧ 0 < ∫ t, max (g u t) 0
  · rw [regularizedCondDensity_of_measurable_of_integrable_of_pos hc.1 hc.2.1 hc.2.2]
    exact div_nonneg (le_max_right _ _) hc.2.2.le
  · rw [regularizedCondDensity_of_not hc]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) v

/-- Every fiber of `regularizedCondDensity` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_regularizedCondDensity (g : ℝ → ℝ → ℝ) (u : ℝ) :
    Integrable (regularizedCondDensity g u) volume := by
  by_cases hc : Measurable (Function.uncurry g) ∧
      Integrable (fun t ↦ max (g u t) 0) volume ∧ 0 < ∫ t, max (g u t) 0
  · rw [show regularizedCondDensity g u = fun v ↦ max (g u v) 0 / ∫ t, max (g u t) 0 from
      funext (regularizedCondDensity_of_measurable_of_integrable_of_pos hc.1 hc.2.1 hc.2.2)]
    exact hc.2.1.div_const _
  · rw [show regularizedCondDensity g u = (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) from
      funext (regularizedCondDensity_of_not hc)]
    exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc

/-- Every fiber of `ProbabilityTheory.regularizedCondDensity` integrates to $1$ on $\mathbb{R}$. -/
theorem integral_regularizedCondDensity (g : ℝ → ℝ → ℝ) (u : ℝ) :
    ∫ v, regularizedCondDensity g u v = 1 := by
  by_cases hc : Measurable (Function.uncurry g) ∧
      Integrable (fun t ↦ max (g u t) 0) volume ∧ 0 < ∫ t, max (g u t) 0
  · simp_rw [regularizedCondDensity_of_measurable_of_integrable_of_pos hc.1 hc.2.1 hc.2.2]
    rw [integral_div, div_self hc.2.2.ne']
  · simp_rw [regularizedCondDensity_of_not hc]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]

/-- Markov transition kernel $\kappa_g$ on $\mathbb{R}$ weighted by
`ProbabilityTheory.regularizedCondDensity g` with respect to Lebesgue measure. -/
noncomputable def condDensityKernel (g : ℝ → ℝ → ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity (fun u v ↦ ENNReal.ofReal (regularizedCondDensity g u v))

/-- Definitional unfolding of `ProbabilityTheory.condDensityKernel`. -/
lemma condDensityKernel_def (g : ℝ → ℝ → ℝ) :
    condDensityKernel g = (Kernel.const ℝ volume).withDensity
      (fun u v ↦ ENNReal.ofReal (regularizedCondDensity g u v)) := rfl

/-- Evaluation of `ProbabilityTheory.condDensityKernel g` at $u$. -/
@[simp, grind =]
theorem condDensityKernel_apply (g : ℝ → ℝ → ℝ) (u : ℝ) :
    condDensityKernel g u =
      volume.withDensity (fun v ↦ ENNReal.ofReal (regularizedCondDensity g u v)) := by
  have hm : Measurable (Function.uncurry
      fun u v ↦ ENNReal.ofReal (regularizedCondDensity g u v)) :=
    (measurable_uncurry_regularizedCondDensity g).ennreal_ofReal
  rw [condDensityKernel_def, Kernel.withDensity_apply _ hm u, Kernel.const_apply]

/-- Lebesgue set-lintegral evaluation of `condDensityKernel g u B` for measurable $B$. -/
theorem condDensityKernel_apply_measurableSet (g : ℝ → ℝ → ℝ) (u : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    condDensityKernel g u B = ∫⁻ v in B, ENNReal.ofReal (regularizedCondDensity g u v) := by
  rw [condDensityKernel_apply, withDensity_apply _ hB]

/-- `ProbabilityTheory.condDensityKernel g` is a Markov transition kernel for every $g$. -/
instance instIsMarkovKernelCondDensityKernel (g : ℝ → ℝ → ℝ) :
    IsMarkovKernel (condDensityKernel g) := by
  refine ⟨fun u ↦ ⟨?_⟩⟩
  rw [condDensityKernel_apply_measurableSet g u MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_regularizedCondDensity g u)
      (Eventually.of_forall (regularizedCondDensity_nonneg g u)),
    integral_regularizedCondDensity, ENNReal.ofReal_one]

/-- Conditional cumulative distribution function `∫ t in Iic v, condPDF g u t`. -/
noncomputable def condDensityCDF (g : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ t in Iic v, condPDF g u t

/-- Function-level unfolding of `ProbabilityTheory.condDensityCDF`. -/
lemma condDensityCDF_def (g : ℝ → ℝ → ℝ) :
    condDensityCDF g = fun u v ↦ ∫ t in Iic v, condPDF g u t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.condDensityCDF`. -/
@[simp, grind =] lemma condDensityCDF_apply (g : ℝ → ℝ → ℝ) (u v : ℝ) :
    condDensityCDF g u v = ∫ t in Iic v, condPDF g u t := rfl

/-- Conditional survival function `∫ t in Ioi v, condPDF g u t`. -/
noncomputable def condDensitySurvival (g : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := ∫ t in Ioi v, condPDF g u t

/-- Function-level unfolding of `ProbabilityTheory.condDensitySurvival`. -/
lemma condDensitySurvival_def (g : ℝ → ℝ → ℝ) :
    condDensitySurvival g = fun u v ↦ ∫ t in Ioi v, condPDF g u t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.condDensitySurvival`. -/
@[simp, grind =] lemma condDensitySurvival_apply (g : ℝ → ℝ → ℝ) (u v : ℝ) :
    condDensitySurvival g u v = ∫ t in Ioi v, condPDF g u t := rfl

end ConditionalDensityDefs

section FiberPropertiesAndDisintegration

/-- Whenever $t \mapsto g(u, t)$ is Lebesgue integrable, `condPDF g u` is Lebesgue integrable. -/
theorem integrable_condPDF {g : ℝ → ℝ → ℝ} {u : ℝ} (hint : Integrable (g u) volume) :
    Integrable (condPDF g u) volume := by
  by_cases hne : ∫ t, g u t ≠ 0
  · rw [show condPDF g u = fun v ↦ g u v / ∫ t, g u t from
      funext (condPDF_of_integrable_of_integral_ne_zero hint hne)]
    exact hint.div_const _
  · push Not at hne
    rw [show condPDF g u = 0 from funext (condPDF_of_integral_eq_zero hne)]
    exact integrable_zero _ _ _

/-- On integrable fibers with positive integral, `condPDF g u` integrates to $1$. -/
theorem integral_condPDF_eq_one {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hint : Integrable (g u) volume) (hpos : 0 < ∫ t, g u t) :
    ∫ v, condPDF g u v = 1 := by
  simp_rw [condPDF_of_integrable_of_integral_ne_zero hint hpos.ne']
  rw [integral_div, div_self hpos.ne']

/-- Partition of unity `condDensityCDF g u v + condDensitySurvival g u v = 1` on positive fibers. -/
theorem condDensityCDF_add_condDensitySurvival_eq_one {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hint : Integrable (g u) volume) (hpos : 0 < ∫ t, g u t) (v : ℝ) :
    condDensityCDF g u v + condDensitySurvival g u v = 1 := by
  have hint_c := integrable_condPDF hint
  rw [condDensityCDF_apply, condDensitySurvival_apply,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_c.integrableOn hint_c.integrableOn,
    Iic_union_Ioi, setIntegral_univ, integral_condPDF_eq_one hint hpos]

/-- If $g(u, t) \ge 0$ for all $t \in \mathbb{R}$, then `condPDF g u v ≥ 0`. -/
theorem condPDF_nonneg {g : ℝ → ℝ → ℝ} {u : ℝ} (hnn : ∀ t, 0 ≤ g u t) (v : ℝ) :
    0 ≤ condPDF g u v := by
  by_cases hc : Integrable (g u) volume ∧ ∫ t, g u t ≠ 0
  · rw [condPDF_of_integrable_of_integral_ne_zero hc.1 hc.2]
    exact div_nonneg (hnn v) (integral_nonneg hnn)
  · rw [condPDF_def, ite_eq_right hc]

/-- If $g(u, t) \ge 0$ for all $t \in \mathbb{R}$, then `condDensityCDF g u v ≥ 0`. -/
theorem condDensityCDF_nonneg {g : ℝ → ℝ → ℝ} {u : ℝ} (hnn : ∀ t, 0 ≤ g u t) (v : ℝ) :
    0 ≤ condDensityCDF g u v :=
  setIntegral_nonneg measurableSet_Iic fun t _ ↦ condPDF_nonneg hnn t

/-- If $g(u, t) \ge 0$ for all $t \in \mathbb{R}$, then `condDensitySurvival g u v ≥ 0`. -/
theorem condDensitySurvival_nonneg {g : ℝ → ℝ → ℝ} {u : ℝ} (hnn : ∀ t, 0 ≤ g u t) (v : ℝ) :
    0 ≤ condDensitySurvival g u v :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦ condPDF_nonneg hnn t

/-- Upper bound `condDensityCDF g u v ≤ 1` on nonnegative integrable positive-mass fibers. -/
theorem condDensityCDF_le_one {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hint : Integrable (g u) volume) (hpos : 0 < ∫ t, g u t) (hnn : ∀ t, 0 ≤ g u t) (v : ℝ) :
    condDensityCDF g u v ≤ 1 := by
  linarith [condDensityCDF_add_condDensitySurvival_eq_one hint hpos v,
    condDensitySurvival_nonneg hnn v]

/-- Upper bound `condDensitySurvival g u v ≤ 1` on nonnegative integrable positive-mass fibers. -/
theorem condDensitySurvival_le_one {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hint : Integrable (g u) volume) (hpos : 0 < ∫ t, g u t) (hnn : ∀ t, 0 ≤ g u t) (v : ℝ) :
    condDensitySurvival g u v ≤ 1 := by
  linarith [condDensityCDF_add_condDensitySurvival_eq_one hint hpos v,
    condDensityCDF_nonneg hnn v]

/-- For measurable $g \ge 0$ and integrable positive-mass $g(u, \cdot)$, `condDensityKernel g u` has
Lebesgue density `condPDF g u`. -/
theorem condDensityKernel_apply_eq_withDensity_condPDF {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (hnn : ∀ x y, 0 ≤ g x y) {u : ℝ}
    (hint : Integrable (g u) volume) (hpos : 0 < ∫ t, g u t) :
    condDensityKernel g u = volume.withDensity (fun v ↦ ENNReal.ofReal (condPDF g u v)) := by
  rw [condDensityKernel_apply]
  congr 1; ext v; congr 1
  have hmax : ∀ t, max (g u t) 0 = g u t := fun t ↦ max_eq_left (hnn u t)
  have hint' : Integrable (fun t ↦ max (g u t) 0) volume := by simpa only [hmax] using hint
  have hpos' : 0 < ∫ t, max (g u t) 0 := by simpa only [hmax] using hpos
  rw [regularizedCondDensity_of_measurable_of_integrable_of_pos hg hint' hpos',
    condPDF_of_integrable_of_integral_ne_zero hint hpos.ne']
  simp only [hmax]

variable {Ω : Type*} [MeasurableSpace Ω] {U V : Ω → ℝ} {P : Measure Ω} {g : ℝ → ℝ → ℝ}

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, $g(u, \cdot)$ is
Lebesgue integrable with positive integral for $P_U$-almost every $u \in \mathbb{R}$. -/
theorem HasBivariatePDF.ae_map_integrable_and_integral_pos [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P), Integrable (g u) volume ∧ 0 < ∫ t, g u t := by
  let S : Set ℝ := {u | 0 < ∫⁻ t, ENNReal.ofReal (g u t) ∧
    (∫⁻ t, ENNReal.ofReal (g u t)) < ⊤}
  have hlint : Measurable (fun u : ℝ ↦ ∫⁻ t, ENNReal.ofReal (g u t)) :=
    Measurable.lintegral_prod_right' h.measurable_ofReal_uncurry
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const hlint).inter (measurableSet_lt hlint measurable_const)
  have hiff : ∀ u, (Integrable (g u) volume ∧ 0 < ∫ t, g u t) ↔ u ∈ S := fun u ↦
    integrable_and_pos_iff_lintegral (h.measurable_uncurry.comp measurable_prodMk_left) (h.nonneg u)
  have hcompl : Measure.map U P Sᶜ = 0 := by
    rw [h.map_fst_eq_withDensity, withDensity_apply _ hS_meas.compl]
    have hzero : ∀ u ∈ Sᶜ, ENNReal.ofReal (∫ t, g u t) = 0 := fun u hu ↦ by
      have hnot : ¬ (Integrable (g u) volume ∧ 0 < ∫ t, g u t) := fun hc ↦ hu ((hiff u).mp hc)
      by_cases hint : Integrable (g u) volume
      · exact ENNReal.ofReal_of_nonpos (not_lt.mp fun hpos ↦ hnot ⟨hint, hpos⟩)
      · rw [integral_undef hint, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hS_meas.compl hzero, lintegral_zero]
  filter_upwards [mem_ae_iff.mpr hcompl] with u hu using (hiff u).mpr hu

/-- Joint law disintegration $P_{(U, V)} = P_U \otimes \kappa_g$ under `HasBivariatePDF`. -/
theorem HasBivariatePDF.map_prod_eq_compProd_condDensityKernel [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    Measure.map (fun ω ↦ (U ω, V ω)) P = (Measure.map U P) ⊗ₘ condDensityKernel g := by
  refine Measure.ext fun E hE ↦ ?_
  rw [h.map_eq_withDensity, withDensity_apply _ hE, ← lintegral_indicator hE,
    Measure.compProd_apply hE, Measure.volume_eq_prod,
    lintegral_prod _ (h.measurable_ofReal_uncurry.indicator hE).aemeasurable]
  have hmeas_rhs : Measurable (fun u : ℝ ↦ condDensityKernel g u (Prod.mk u ⁻¹' E)) :=
    Kernel.measurable_kernel_prodMk_left hE
  have hm_fst := h.integrable_marginal_fst.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [h.map_fst_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul₀ hm_fst hmeas_rhs.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_integrable_right] with u hu
  have hslice_meas : MeasurableSet (Prod.mk u ⁻¹' E) := measurable_prodMk_left hE
  rw [Pi.mul_apply, condDensityKernel_apply, withDensity_apply _ hslice_meas]
  have hlhs : (∫⁻ v, E.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.1 p.2)) (u, v)) =
      ∫⁻ v in Prod.mk u ⁻¹' E, ENNReal.ofReal (g u v) := by
    rw [← lintegral_indicator hslice_meas]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : (u, v) ∈ E
    · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ Prod.mk u ⁻¹' E from hv)]
    · rw [indicator_of_notMem hv, indicator_of_notMem (show v ∉ Prod.mk u ⁻¹' E from hv)]
  rw [hlhs]
  by_cases hpos : 0 < ∫ t, g u t
  · have hmax : ∀ t, max (g u t) 0 = g u t := fun t ↦ max_eq_left (h.nonneg u t)
    have hreg : ∀ v, regularizedCondDensity g u v = g u v / ∫ t, g u t := fun v ↦ by
      have hint' : Integrable (fun t ↦ max (g u t) 0) volume := by simpa only [hmax] using hu
      have hpos' : 0 < ∫ t, max (g u t) 0 := by simpa only [hmax] using hpos
      have hm := h.measurable_uncurry
      rw [regularizedCondDensity_of_measurable_of_integrable_of_pos hm hint' hpos']
      simp only [hmax]
    simp_rw [hreg]
    have hpull : (∫⁻ v in Prod.mk u ⁻¹' E, ENNReal.ofReal (g u v / ∫ t, g u t)) =
        ENNReal.ofReal ((∫ t, g u t)⁻¹) * ∫⁻ v in Prod.mk u ⁻¹' E, ENNReal.ofReal (g u v) := by
      have hcongr : ∀ v, ENNReal.ofReal (g u v / ∫ t, g u t) =
          ENNReal.ofReal ((∫ t, g u t)⁻¹) * ENNReal.ofReal (g u v) := fun v ↦ by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
      simp_rw [hcongr]
      exact lintegral_const_mul _ (h.measurable_uncurry.comp measurable_prodMk_left).ennreal_ofReal
    rw [hpull, ← mul_assoc, ← ENNReal.ofReal_mul (integral_nonneg (h.nonneg u)),
      mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
  · have heq0 : ∫ t, g u t = 0 := le_antisymm (not_lt.mp hpos) (integral_nonneg (h.nonneg u))
    rw [heq0, ENNReal.ofReal_zero, zero_mul]
    have hae0 : g u =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (h.nonneg u) hu).mp heq0
    have hl0 : ∫⁻ v, ENNReal.ofReal (g u v) = 0 := by
      have hc : (fun v ↦ ENNReal.ofReal (g u v)) =ᵐ[volume] fun _ ↦ 0 := by
        filter_upwards [hae0] with v hv; simp [hv]
      rw [lintegral_congr_ae hc, lintegral_zero]
    exact nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq hl0)

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space,
`condDistrib V U P =ᵐ[Measure.map U P] condDensityKernel g`. -/
theorem HasBivariatePDF.condDistrib_ae_eq_condDensityKernel [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    condDistrib V U P =ᵐ[Measure.map U P] condDensityKernel g :=
  condDistrib_ae_eq_of_measure_eq_compProd h.measurable_left.aemeasurable
    h.measurable_right.aemeasurable h.map_prod_eq_compProd_condDensityKernel

/-- Under `HasBivariatePDF` on a finite measure space, `condDistrib V U P u` has Lebesgue density
`condPDF g u` for $P_U$-almost every $u$. -/
theorem HasBivariatePDF.condDistrib_ae_eq_withDensity_condPDF [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P),
      condDistrib V U P u = volume.withDensity (fun v ↦ ENNReal.ofReal (condPDF g u v)) := by
  filter_upwards [h.condDistrib_ae_eq_condDensityKernel, h.ae_map_integrable_and_integral_pos]
    with u hker ⟨hint, hpos⟩
  rw [hker, condDensityKernel_apply_eq_withDensity_condPDF h.measurable_uncurry h.nonneg hint hpos]

/-- Set probability formula `(condDistrib V U P u).real B = ∫ t in B, condPDF g u t` $P_U$-a.e. -/
theorem HasBivariatePDF.condDistrib_real_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P), ∀ {B : Set ℝ}, MeasurableSet B →
      (condDistrib V U P u).real B = ∫ t in B, condPDF g u t := by
  filter_upwards [h.condDistrib_ae_eq_withDensity_condPDF, h.ae_map_integrable_and_integral_pos]
    with u hwd ⟨hint, _⟩ B hB
  rw [hwd]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (condPDF_nonneg (h.nonneg u))) hB.nullMeasurableSet
    (integrable_condPDF hint).integrableOn.aemeasurable

/-- Cumulative probability `(condDistrib V U P u).real (Iic v) = condDensityCDF g u v` $P_U$-a.e. -/
theorem HasBivariatePDF.condDistrib_real_Iic_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) : ∀ᵐ u ∂(Measure.map U P), ∀ v : ℝ,
      (condDistrib V U P u).real (Iic v) = condDensityCDF g u v := by
  filter_upwards [h.condDistrib_real_ae_eq] with u hu v using hu measurableSet_Iic

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, Mathlib's Stieltjes
`condCDF` of $P_{(U, V)}$ agrees $P_U$-almost everywhere with `condDensityCDF g`. -/
theorem HasBivariatePDF.condCDF_map_prod_ae_eq_condDensityCDF [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P), ∀ v : ℝ,
      condCDF (Measure.map (fun ω ↦ (U ω, V ω)) P) u v = condDensityCDF g u v := by
  let ρ := Measure.map (fun ω ↦ (U ω, V ω)) P
  let η := (isCondKernelCDF_condCDF ρ).toKernel
  let κ : Kernel ℝ ℝ := Kernel.comap η (fun u ↦ ((), u)) measurable_prodMk_left
  have hfst : ρ.fst = Measure.map U P := Measure.fst_map_prodMk h.measurable_left h.measurable_right
  have hκ_eq : ρ = Measure.map U P ⊗ₘ κ := by
    have hdis := compProd_toKernel (isCondKernelCDF_condCDF ρ)
    have h1 : Measure.map U P ⊗ₘ κ = (Kernel.const Unit ρ.fst ⊗ₖ η) () := by
      rw [Measure.compProd, ← hfst]
      have hpk : Kernel.prodMkLeft Unit κ = η := by ext ⟨_, u⟩; rfl
      rw [hpk]
    rw [h1, hdis, Kernel.const_apply]
  have hae : condDistrib V U P =ᵐ[Measure.map U P] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd h.measurable_left.aemeasurable
      h.measurable_right.aemeasurable hκ_eq
  filter_upwards [hae, h.condDistrib_real_Iic_ae_eq] with u hu hiic v
  have hval : (condDistrib V U P u).real (Iic v) = condCDF ρ u v := by
    rw [hu, measureReal_def, Kernel.comap_apply, IsCondKernelCDF.toKernel_Iic,
      ENNReal.toReal_ofReal (condCDF_nonneg ρ u v)]
  exact hval.symm.trans (hiic v)

/-- Tail probability `(condDistrib V U P u).real (Ioi v) = condDensitySurvival g u v` $P_U$-a.e. -/
theorem HasBivariatePDF.condDistrib_real_Ioi_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) : ∀ᵐ u ∂(Measure.map U P), ∀ v : ℝ,
      (condDistrib V U P u).real (Ioi v) = condDensitySurvival g u v := by
  filter_upwards [h.condDistrib_real_ae_eq] with u hu v using hu measurableSet_Ioi

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, for $P_U$-almost every
$u$, $\varphi \in L^1(\nu_{V \mid U}(u))$ iff $v \mapsto \varphi(v)\,\mathrm{condPDF}\,g\,u\,v$
is Lebesgue integrable. -/
theorem HasBivariatePDF.integrable_condDistrib_ae_iff [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P), ∀ φ : ℝ → ℝ,
      Integrable φ (condDistrib V U P u) ↔
        Integrable (fun v ↦ φ v * condPDF g u v) volume := by
  filter_upwards [h.condDistrib_ae_eq_withDensity_condPDF, h.ae_map_integrable_and_integral_pos]
    with u hwd ⟨hint, _⟩ φ
  rw [hwd, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (integrable_condPDF hint).aestronglyMeasurable.aemeasurable
    (ae_of_all _ (condPDF_nonneg (h.nonneg u)))]
  exact integrable_congr (ae_of_all _ fun v ↦ mul_comm (condPDF g u v) (φ v))

/-- Fiber integral `∫ v, φ v ∂(condDistrib V U P u) = ∫ v, φ v * condPDF g u v` $P_U$-a.e. -/
theorem HasBivariatePDF.integral_condDistrib_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P), ∀ φ : ℝ → ℝ,
      ∫ v, φ v ∂(condDistrib V U P u) = ∫ v, φ v * condPDF g u v := by
  filter_upwards [h.condDistrib_ae_eq_withDensity_condPDF, h.ae_map_integrable_and_integral_pos]
    with u hwd ⟨hint, _⟩ φ
  rw [hwd, TauCeti.MeasureTheory.integral_withDensity_ofReal
    (integrable_condPDF hint).aestronglyMeasurable.aemeasurable
    (ae_of_all _ (condPDF_nonneg (h.nonneg u)))]
  exact integral_congr_ae (ae_of_all _ fun v ↦ mul_comm (condPDF g u v) (φ v))

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, for $P_U$-almost every
$u$, $\varphi \in L^1(\nu_{V \mid U}(u))$ implies product integrability and the fiber integral
identity. -/
theorem HasBivariatePDF.integral_condDistrib_of_integrable_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) :
    ∀ᵐ u ∂(Measure.map U P), ∀ φ : ℝ → ℝ, Integrable φ (condDistrib V U P u) →
      Integrable (fun v ↦ φ v * condPDF g u v) volume ∧
        ∫ v, φ v ∂(condDistrib V U P u) = ∫ v, φ v * condPDF g u v := by
  filter_upwards [h.integral_condDistrib_ae_eq, h.integrable_condDistrib_ae_iff]
    with u hint_eq hint_iff φ hφ
  exact ⟨(hint_iff φ).mp hφ, hint_eq φ⟩

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, for Borel measurable
$\varphi$ with $\varphi \circ V \in L^1(P)$, $P[\varphi \circ V \mid \sigma(U)] =^\mathrm{ae}
\omega \mapsto \int \varphi(v)\,\mathrm{condPDF}\,g\,(U\,\omega)\,v\,dv$. -/
theorem HasBivariatePDF.condExp_comp_ae_eq_integral_condPDF [IsFiniteMeasure P]
    (h : HasBivariatePDF U V P g) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_int : Integrable (φ ∘ V) P) :
    P[φ ∘ V | MeasurableSpace.comap U inferInstance] =ᵐ[P]
      fun ω ↦ ∫ v, φ v * condPDF g (U ω) v := by
  have hce := condExp_ae_eq_integral_condDistrib h.measurable_left h.measurable_right.aemeasurable
    hφ.stronglyMeasurable hφ_int
  have hint_ae : ∀ᵐ ω ∂P,
      ∫ v, φ v ∂(condDistrib V U P (U ω)) = ∫ v, φ v * condPDF g (U ω) v := by
    filter_upwards [ae_of_ae_map h.measurable_left.aemeasurable h.integral_condDistrib_ae_eq]
      with ω hω
    exact hω φ
  exact hce.trans hint_ae

end FiberPropertiesAndDisintegration

section PlanarSumConditioning

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ}

/-- Shift identity `condPDF (fun u v ↦ f u (v - u)) x s = condPDF f x (s - x)`. -/
theorem condPDF_shear_right (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    condPDF (fun u v ↦ f u (v - u)) x s = condPDF f x (s - x) := by
  have hint_iff : Integrable (fun v ↦ f x (v - x)) volume ↔ Integrable (f x) volume := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [add_sub_cancel_right] using h.comp_add_right x
    · simpa only [sub_eq_add_neg] using h.comp_add_right (-x)
  have hint_eq : (∫ t, f x (t - x)) = ∫ t, f x t := integral_sub_right_eq_self (f x) x
  by_cases hc : Integrable (f x) volume ∧ ∫ t, f x t ≠ 0
  · rw [condPDF_of_integrable_of_integral_ne_zero (hint_iff.mpr hc.1) (hint_eq.symm ▸ hc.2),
      condPDF_of_integrable_of_integral_ne_zero hc.1 hc.2, hint_eq]
  · have hc' : ¬ (Integrable (fun v ↦ f x (v - x)) volume ∧ ∫ t, f x (t - x) ≠ 0) :=
      fun h ↦ hc ⟨hint_iff.mp h.1, hint_eq ▸ h.2⟩
    rw [condPDF_def, ite_eq_right hc', condPDF_def, ite_eq_right hc]

private lemma setIntegral_sub_right_eq {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (x : ℝ) (hmem : ∀ t : ℝ, t ∈ A ↔ t - x ∈ B) (h : ℝ → ℝ) :
    (∫ t in A, h (t - x)) = ∫ y in B, h y := by
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub_right_eq_self
    (μ := volume) (fun y : ℝ ↦ B.indicator h y) x]
  congr 1; ext t
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht, indicator_of_mem ((hmem t).mp ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt (hmem t).mpr ht)]

/-- Shift identity `condDensityCDF (fun u v ↦ f u (v - u)) x s = condDensityCDF f x (s - x)`. -/
theorem condDensityCDF_shear_right (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    condDensityCDF (fun u v ↦ f u (v - u)) x s = condDensityCDF f x (s - x) := by
  rw [condDensityCDF_apply, condDensityCDF_apply]; simp_rw [condPDF_shear_right]
  exact setIntegral_sub_right_eq measurableSet_Iic measurableSet_Iic x
    (fun _ ↦ (sub_le_sub_iff_right x).symm) (condPDF f x)

/-- Shift identity for `condDensitySurvival` of $g_1(u, v) = f(u, v - u)$. -/
theorem condDensitySurvival_shear_right (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    condDensitySurvival (fun u v ↦ f u (v - u)) x s = condDensitySurvival f x (s - x) := by
  rw [condDensitySurvival_apply, condDensitySurvival_apply]; simp_rw [condPDF_shear_right]
  exact setIntegral_sub_right_eq measurableSet_Ioi measurableSet_Ioi x
    (fun _ ↦ (sub_lt_sub_iff_right x).symm) (condPDF f x)

/-- Support vanishing `condPDF (fun u v ↦ f u (v - u)) x s = 0` for $x < 0$ or $s < x$. -/
theorem condPDF_shear_right_eq_zero_of_lt_or_lt
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {x s : ℝ} (hxs : x < 0 ∨ s < x) :
    condPDF (fun u v ↦ f u (v - u)) x s = 0 := by
  by_cases hc : Integrable (fun v ↦ f x (v - x)) volume ∧ ∫ t, f x (t - x) ≠ 0
  · rw [condPDF_of_integrable_of_integral_ne_zero hc.1 hc.2,
      shear_eq_zero_of_lt_or_lt hf_supp hxs, zero_div]
  · rw [condPDF_def, ite_eq_right hc]

/-- Truncation of `condDensityCDF` for $g_1(u, v) = f(u, v - u)$ to $[x, s]$ when $f$ is supported
on $[0, \infty)^2$. -/
theorem condDensityCDF_shear_right_eq_setIntegral_Icc
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) (x s : ℝ) :
    condDensityCDF (fun u v ↦ f u (v - u)) x s = ∫ t in Icc x s, condPDF f x (t - x) := by
  rw [condDensityCDF_apply, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Icc]
  congr 1; ext t
  by_cases htIic : t ∈ Iic s <;> by_cases htIcc : t ∈ Icc x s
  · rw [indicator_of_mem htIic, indicator_of_mem htIcc, condPDF_shear_right]
  · rw [indicator_of_mem htIic, indicator_of_notMem htIcc,
      condPDF_shear_right_eq_zero_of_lt_or_lt hf_supp
        (Or.inr (lt_of_not_ge fun hxt ↦ htIcc ⟨hxt, htIic⟩))]
  · exact False.elim (htIic htIcc.2)
  · rw [indicator_of_notMem htIic, indicator_of_notMem htIcc]

/-- Truncated convolution conditional density $f(x, s - x) / \int_{[0, s]} f(u, s - u)\,du$ when
$f$ vanishes outside $[0, \infty)^2$. -/
theorem condPDF_shear_left_of_integrable_of_pos
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {s : ℝ}
    (hint : Integrable (fun u ↦ f u (s - u)) volume)
    (hpos : 0 < ∫ u, f u (s - u)) (x : ℝ) :
    condPDF (fun s' u ↦ f u (s' - u)) s x =
      f x (s - x) / ∫ u in Icc 0 s, f u (s - u) := by
  rw [condPDF_of_integrable_of_integral_ne_zero hint hpos.ne',
    integral_shear_eq_setIntegral_Icc hf_supp s]

/-- Support vanishing `condPDF (fun s' u ↦ f u (s' - u)) s x = 0` for $x < 0$ or $s < x$. -/
theorem condPDF_shear_left_eq_zero_of_lt_or_lt
    (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) {s x : ℝ} (hxs : x < 0 ∨ s < x) :
    condPDF (fun s' u ↦ f u (s' - u)) s x = 0 := by
  by_cases hc : Integrable (fun u ↦ f u (s - u)) volume ∧ ∫ u, f u (s - u) ≠ 0
  · rw [condPDF_of_integrable_of_integral_ne_zero hc.1 hc.2,
      shear_eq_zero_of_lt_or_lt hf_supp hxs, zero_div]
  · rw [condPDF_def, ite_eq_right hc]

/-- Under `ProbabilityTheory.HasBivariatePDF X Y P f` on a finite measure space, for $P_X$-almost
every $x$, `condDistrib (fun ω ↦ X ω + Y ω) X P x` has Lebesgue density
$s \mapsto \mathrm{condPDF}\,f\,x\,(s - x)$. -/
theorem HasBivariatePDF.condDistrib_add_right_ae_eq_withDensity [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ x ∂(Measure.map X P),
      condDistrib (fun ω ↦ X ω + Y ω) X P x =
        volume.withDensity (fun s ↦ ENNReal.ofReal (condPDF f x (s - x))) := by
  filter_upwards [h.shear_add.condDistrib_ae_eq_withDensity_condPDF] with x hx
  rw [hx]; congr 1; ext s; rw [condPDF_shear_right]

/-- Under `ProbabilityTheory.HasBivariatePDF X Y P f` on a finite measure space, for $P_X$-almost
every $x$, `(condDistrib (fun ω ↦ X ω + Y ω) X P x).real (Iic s) = condDensityCDF f x (s - x)`. -/
theorem HasBivariatePDF.condDistrib_add_right_real_Iic_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ x ∂(Measure.map X P), ∀ s : ℝ,
      (condDistrib (fun ω ↦ X ω + Y ω) X P x).real (Iic s) = condDensityCDF f x (s - x) := by
  filter_upwards [h.shear_add.condDistrib_real_Iic_ae_eq] with x hx s
  rw [hx s, condDensityCDF_shear_right]

/-- Under `ProbabilityTheory.HasBivariatePDF X Y P f` on a finite measure space, for $P_X$-almost
every $x$, `(condDistrib (fun ω ↦ X ω + Y ω) X P x).real (Ioi s) = condDensitySurvival f x (s - x)`.
-/
theorem HasBivariatePDF.condDistrib_add_right_real_Ioi_ae_eq [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ x ∂(Measure.map X P), ∀ s : ℝ,
      (condDistrib (fun ω ↦ X ω + Y ω) X P x).real (Ioi s) = condDensitySurvival f x (s - x) := by
  filter_upwards [h.shear_add.condDistrib_real_Ioi_ae_eq] with x hx s
  rw [hx s, condDensitySurvival_shear_right]

/-- Truncated conditional CDF `(condDistrib (fun ω ↦ X ω + Y ω) X P x).real (Iic s) =
∫ t in Icc x s, condPDF f x (t - x)` $P_X$-a.e. under $[0, \infty)^2$ support. -/
theorem HasBivariatePDF.condDistrib_add_right_real_Iic_ae_eq_Icc [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) :
    ∀ᵐ x ∂(Measure.map X P), ∀ s : ℝ,
      (condDistrib (fun ω ↦ X ω + Y ω) X P x).real (Iic s) =
        ∫ t in Icc x s, condPDF f x (t - x) := by
  filter_upwards [h.shear_add.condDistrib_real_Iic_ae_eq] with x hx s
  rw [hx s, condDensityCDF_shear_right_eq_setIntegral_Icc hf_supp]

/-- Under `HasBivariatePDF X Y P f` on a finite measure space, $u \mapsto f(u, s - u)$ is
Lebesgue integrable with positive integral for $P_{X + Y}$-almost every $s$. -/
theorem HasBivariatePDF.ae_map_add_integrable_and_pos [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ s ∂(Measure.map (fun ω ↦ X ω + Y ω) P),
      Integrable (fun u ↦ f u (s - u)) volume ∧ 0 < ∫ u, f u (s - u) :=
  h.shear_add.swap.ae_map_integrable_and_integral_pos

/-- Under `HasBivariatePDF X Y P f` on a finite measure space, `condDistrib X (X + Y) P s` has
Lebesgue density `condPDF (fun s' u ↦ f u (s' - u)) s` for $P_{X + Y}$-almost every $s$. -/
theorem HasBivariatePDF.condDistrib_fst_given_add_ae_eq_withDensity [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ s ∂(Measure.map (fun ω ↦ X ω + Y ω) P),
      condDistrib X (fun ω ↦ X ω + Y ω) P s =
        volume.withDensity (fun x ↦ ENNReal.ofReal (condPDF (fun s' u ↦ f u (s' - u)) s x)) :=
  h.shear_add.swap.condDistrib_ae_eq_withDensity_condPDF

/-- Under `ProbabilityTheory.HasBivariatePDF X Y P f` supported on $[0, \infty)^2$ on a finite
measure space, for $P_{X + Y}$-almost every $s$, `condDistrib X (fun ω ↦ X ω + Y ω) P s` has
Lebesgue density $x \mapsto f(x, s - x) / \int_{[0, s]} f(u, s - u)\,du$. -/
theorem HasBivariatePDF.condDistrib_fst_given_add_ae_eq_div_Icc [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (hf_supp : ∀ x y, x < 0 ∨ y < 0 → f x y = 0) :
    ∀ᵐ s ∂(Measure.map (fun ω ↦ X ω + Y ω) P),
      condDistrib X (fun ω ↦ X ω + Y ω) P s =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (f x (s - x) / ∫ u in Icc 0 s, f u (s - u))) := by
  filter_upwards [h.condDistrib_fst_given_add_ae_eq_withDensity,
    h.ae_map_add_integrable_and_pos] with s hwd ⟨hint, hpos⟩
  rw [hwd]; congr 1; ext x; rw [condPDF_shear_left_of_integrable_of_pos hf_supp hint hpos x]

end PlanarSumConditioning

section ConditionalQuantileConfidenceBands

/-- If $F$ is strictly increasing on $s \subseteq \mathbb{R}$ and $Q : (0, 1) \to s$ satisfies
$F(Q(q)) = q$ on $(0, 1)$, then $Q$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_of_strictMonoOn_of_rightInv {s : Set ℝ} {F Q : ℝ → ℝ}
    (hF : StrictMonoOn F s) (hQ_mem : MapsTo Q (Ioo 0 1) s) (hFQ : EqOn (F ∘ Q) id (Ioo 0 1)) :
    StrictMonoOn Q (Ioo 0 1) := fun q₁ hq₁ q₂ hq₂ hlt ↦
  lt_of_not_ge fun hle ↦ by
    have h1 : F (Q q₁) = q₁ := hFQ hq₁; have h2 : F (Q q₂) = q₂ := hFQ hq₂
    linarith [hF.monotoneOn (hQ_mem hq₂) (hQ_mem hq₁) hle]

/-- If $S$ is strictly decreasing on $s \subseteq \mathbb{R}$ and $\bar{Q} : (0, 1) \to s$
satisfies $S(\bar{Q}(q)) = q$ on $(0, 1)$, then $\bar{Q}$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_of_strictAntiOn_of_rightInv {s : Set ℝ} {S Qbar : ℝ → ℝ}
    (hS : StrictAntiOn S s) (hQbar_mem : MapsTo Qbar (Ioo 0 1) s)
    (hSQbar : EqOn (S ∘ Qbar) id (Ioo 0 1)) : StrictAntiOn Qbar (Ioo 0 1) :=
  fun q₁ hq₁ q₂ hq₂ hlt ↦ lt_of_not_ge fun hle ↦ by
    have h1 : S (Qbar q₁) = q₁ := hSQbar hq₁; have h2 : S (Qbar q₂) = q₂ := hSQbar hq₂
    linarith [hS.antitoneOn (hQbar_mem hq₁) (hQbar_mem hq₂) hle]

/-- If $F$ is strictly increasing on $s$ with right inverse $Q$, $\bar{Q}$ is a right inverse of
$S$ into $s$, and $S = 1 - F$ on $s$, then $\bar{Q}(q) = Q(1 - q)$ on $(0, 1)$. -/
theorem rightInv_survival_eq_rightInv_cdf_one_sub {s : Set ℝ} {F S Q Qbar : ℝ → ℝ}
    (hF : StrictMonoOn F s) (hQ_mem : MapsTo Q (Ioo 0 1) s)
    (hFQ : EqOn (F ∘ Q) id (Ioo 0 1)) (hQbar_mem : MapsTo Qbar (Ioo 0 1) s)
    (hSQbar : EqOn (S ∘ Qbar) id (Ioo 0 1))
    (hSF : ∀ x ∈ s, S x = 1 - F x) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Qbar q = Q (1 - q) := by
  have h1q : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have hSq : S (Qbar q) = q := hSQbar hq
  have hFq : F (Qbar q) = 1 - q := by linarith [hSF (Qbar q) (hQbar_mem hq)]
  have hFQ1 : F (Q (1 - q)) = 1 - q := hFQ h1q
  exact hF.injOn (hQbar_mem hq) (hQ_mem h1q) (hFq.trans hFQ1.symm)

private lemma setIntegral_Iic_eq_one_sub_Ioi {h : ℝ → ℝ} (hh : Integrable h volume)
    (hh_one : ∫ t, h t = 1) (v : ℝ) :
    (∫ t in Iic v, h t) = 1 - ∫ t in Ioi v, h t := by
  have hsp := setIntegral_union (s := Iic v) (t := Ioi v) (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi hh.integrableOn hh.integrableOn
  rw [Iic_union_Ioi, setIntegral_univ, hh_one] at hsp
  linarith

/-- Interval integral difference $\int_{[u_1, u_2]} h = \int_{(-\infty, u_2]} h -
\int_{(-\infty, u_1]} h$ for $h \in L^1(\mathbb{R})$ and $u_1 \le u_2$. -/
theorem setIntegral_Icc_eq_setIntegral_Iic_sub {h : ℝ → ℝ} (hh : Integrable h volume)
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    (∫ t in Icc u₁ u₂, h t) = (∫ t in Iic u₂, h t) - ∫ t in Iic u₁, h t := by
  have hsplit := setIntegral_union (s := Iic u₁) (t := Ioc u₁ u₂) (Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc hh.integrableOn hh.integrableOn
  rw [Iic_union_Ioc_eq_Iic hu, integral_Ioc_eq_integral_Ioo,
    ← integral_Icc_eq_integral_Ioo] at hsplit
  linarith

private lemma half_sub_add_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (1 - p) / 2 ∈ Ioo (0 : ℝ) 1 ∧ (1 + p) / 2 ∈ Ioo (0 : ℝ) 1 ∧ (1 - p) / 2 < (1 + p) / 2 :=
  ⟨⟨by linarith [hp.2], by linarith [hp.1]⟩,
    ⟨by linarith [hp.1], by linarith [hp.2]⟩, by linarith [hp.1]⟩

/-- Symmetric probability-$p$ quantile interval $\int_{[Q((1 - p)/2),\, Q((1 + p)/2)]} h = p$ for
$h \in L^1(\mathbb{R})$. -/
theorem setIntegral_Icc_symmetric_quantile_eq {s : Set ℝ} {F Q h : ℝ → ℝ}
    (hh : Integrable h volume) (hF_eq : ∀ v ∈ s, F v = ∫ t in Iic v, h t)
    (hF_mono : StrictMonoOn F s) (hQ_mem : MapsTo Q (Ioo 0 1) s)
    (hFQ : EqOn (F ∘ Q) id (Ioo 0 1)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc (Q ((1 - p) / 2)) (Q ((1 + p) / 2)), h t) = p := by
  obtain ⟨hq1, hq2, hlt⟩ := half_sub_add_mem_Ioo hp
  have hQ_le := (strictMonoOn_of_strictMonoOn_of_rightInv hF_mono hQ_mem hFQ hq1 hq2 hlt).le
  rw [setIntegral_Icc_eq_setIntegral_Iic_sub hh hQ_le,
    ← hF_eq _ (hQ_mem hq2), ← hF_eq _ (hQ_mem hq1)]
  have h1 : F (Q ((1 - p) / 2)) = (1 - p) / 2 := hFQ hq1
  have h2 : F (Q ((1 + p) / 2)) = (1 + p) / 2 := hFQ hq2
  linarith

/-- One-sided probability-$p$ quantile confidence interval $[a, Q(p)]$ for $h \in L^1(\mathbb{R})$
when $a \in s$ satisfies $F(a) = 0$. -/
theorem setIntegral_Icc_left_quantile_eq {s : Set ℝ} {F Q h : ℝ → ℝ}
    (hh : Integrable h volume) (hF_eq : ∀ v ∈ s, F v = ∫ t in Iic v, h t)
    (hF_mono : StrictMonoOn F s) (hQ_mem : MapsTo Q (Ioo 0 1) s)
    (hFQ : EqOn (F ∘ Q) id (Ioo 0 1)) {a : ℝ} (ha : a ∈ s) (hFa : F a = 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc a (Q p), h t) = p := by
  have hQp : F (Q p) = p := hFQ hp
  have ha_le : a ≤ Q p := le_of_not_gt fun hgt ↦ by
    linarith [hF_mono (hQ_mem hp) ha hgt, hp.1]
  rw [setIntegral_Icc_eq_setIntegral_Iic_sub hh ha_le, ← hF_eq _ (hQ_mem hp), ← hF_eq a ha]
  linarith

/-- Symmetric probability-$p$ survival interval
$\int_{[\bar{Q}((1 + p)/2),\, \bar{Q}((1 - p)/2)]} h = p$ for unit-mass $h \in L^1(\mathbb{R})$. -/
theorem setIntegral_Icc_symmetric_survival_quantile_eq {s : Set ℝ} {S Qbar h : ℝ → ℝ}
    (hh : Integrable h volume) (hh_one : ∫ t, h t = 1)
    (hS_eq : ∀ v ∈ s, S v = ∫ t in Ioi v, h t)
    (hS_anti : StrictAntiOn S s) (hQbar_mem : MapsTo Qbar (Ioo 0 1) s)
    (hSQbar : EqOn (S ∘ Qbar) id (Ioo 0 1)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc (Qbar ((1 + p) / 2)) (Qbar ((1 - p) / 2)), h t) = p := by
  obtain ⟨hq1, hq2, hlt⟩ := half_sub_add_mem_Ioo hp
  have hQ_le :=
    (strictAntiOn_of_strictAntiOn_of_rightInv hS_anti hQbar_mem hSQbar hq1 hq2 hlt).le
  rw [setIntegral_Icc_eq_setIntegral_Iic_sub hh hQ_le,
    setIntegral_Iic_eq_one_sub_Ioi hh hh_one, setIntegral_Iic_eq_one_sub_Ioi hh hh_one,
    ← hS_eq _ (hQbar_mem hq1), ← hS_eq _ (hQbar_mem hq2)]
  have h1 : S (Qbar ((1 - p) / 2)) = (1 - p) / 2 := hSQbar hq1
  have h2 : S (Qbar ((1 + p) / 2)) = (1 + p) / 2 := hSQbar hq2
  linarith

/-- Dual one-sided probability-$p$ survival confidence interval $[a, \bar{Q}(1 - p)]$ for
$h \in L^1(\mathbb{R})$ with $\int_{\mathbb{R}} h = 1$ when $a \in s$ satisfies $S(a) = 1$. -/
theorem setIntegral_Icc_left_survival_quantile_eq {s : Set ℝ} {S Qbar h : ℝ → ℝ}
    (hh : Integrable h volume) (hh_one : ∫ t, h t = 1)
    (hS_eq : ∀ v ∈ s, S v = ∫ t in Ioi v, h t)
    (hS_anti : StrictAntiOn S s) (hQbar_mem : MapsTo Qbar (Ioo 0 1) s)
    (hSQbar : EqOn (S ∘ Qbar) id (Ioo 0 1)) {a : ℝ} (ha : a ∈ s) (hSa : S a = 1)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc a (Qbar (1 - p)), h t) = p := by
  have h1p : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hSp : S (Qbar (1 - p)) = 1 - p := hSQbar h1p
  have ha_le : a ≤ Qbar (1 - p) := le_of_not_gt fun hgt ↦ by
    linarith [hS_anti (hQbar_mem h1p) ha hgt, hp.1]
  rw [setIntegral_Icc_eq_setIntegral_Iic_sub hh ha_le,
    setIntegral_Iic_eq_one_sub_Ioi hh hh_one, setIntegral_Iic_eq_one_sub_Ioi hh hh_one,
    ← hS_eq _ (hQbar_mem h1p), ← hS_eq a ha]
  linarith

/-- On an order-connected $s \subseteq \mathbb{R}$, if $F$ is continuous on $s$ with derivative
$h$ on $\mathrm{int}(s)$, then $\int_{[u_1, u_2]} h = F(u_2) - F(u_1)$ for $u_1 \le u_2$ in $s$
with $h \in L^1([u_1, u_2])$. -/
theorem setIntegral_Icc_eq_sub_of_ordConnected {s : Set ℝ} (hs : s.OrdConnected)
    {F h : ℝ → ℝ} (hF_cont : ContinuousOn F s)
    (hF_deriv : ∀ x ∈ interior s, HasDerivAt F (h x) x)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ s) (hu₂ : u₂ ∈ s) (hu : u₁ ≤ u₂)
    (hh : IntegrableOn h (Icc u₁ u₂) volume) :
    (∫ t in Icc u₁ u₂, h t) = F u₂ - F u₁ := by
  have hsub : Icc u₁ u₂ ⊆ s := hs.out hu₁ hu₂
  have hint_sub : Ioo u₁ u₂ ⊆ interior s := by rw [← interior_Icc]; exact interior_mono hsub
  have hiv := (intervalIntegrable_iff_integrableOn_Icc_of_le hu eNorm_ne_top).mpr hh
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (hF_cont.mono hsub) (fun x hx ↦ hF_deriv x (hint_sub hx)) hiv
  rwa [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc] at hftc

/-- On an order-connected $s \subseteq \mathbb{R}$, if $S$ is continuous on $s$ with derivative
$-h$ on $\mathrm{int}(s)$, then $\int_{[u_1, u_2]} h = S(u_1) - S(u_2)$ for $u_1 \le u_2$ in $s$
with $h \in L^1([u_1, u_2])$. -/
theorem setIntegral_Icc_eq_sub_of_ordConnected_neg {s : Set ℝ} (hs : s.OrdConnected)
    {S h : ℝ → ℝ} (hS_cont : ContinuousOn S s)
    (hS_deriv : ∀ x ∈ interior s, HasDerivAt S (-h x) x)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ s) (hu₂ : u₂ ∈ s) (hu : u₁ ≤ u₂)
    (hh : IntegrableOn h (Icc u₁ u₂) volume) :
    (∫ t in Icc u₁ u₂, h t) = S u₁ - S u₂ := by
  have hneg := setIntegral_Icc_eq_sub_of_ordConnected hs hS_cont hS_deriv hu₁ hu₂ hu hh.neg
  linarith [show (∫ t in Icc u₁ u₂, -h t) = -∫ t in Icc u₁ u₂, h t from integral_neg h]

/-- Symmetric probability-$p$ quantile confidence interval $[Q((1 - p)/2),\, Q((1 + p)/2)]$ for
locally integrable $h$ on an order-connected $s \subseteq \mathbb{R}$ when $F$ has derivative $h$
on $\mathrm{int}(s)$. -/
theorem setIntegral_Icc_symmetric_quantile_of_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    {F Q h : ℝ → ℝ} (hF_cont : ContinuousOn F s)
    (hF_deriv : ∀ x ∈ interior s, HasDerivAt F (h x) x)
    (hh_loc : LocallyIntegrableOn h s volume) (hF_mono : StrictMonoOn F s)
    (hQ_mem : MapsTo Q (Ioo 0 1) s) (hFQ : EqOn (F ∘ Q) id (Ioo 0 1))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc (Q ((1 - p) / 2)) (Q ((1 + p) / 2)), h t) = p := by
  obtain ⟨hq1, hq2, hlt⟩ := half_sub_add_mem_Ioo hp
  have hQ_le := (strictMonoOn_of_strictMonoOn_of_rightInv hF_mono hQ_mem hFQ hq1 hq2 hlt).le
  have hh_int :=
    hh_loc.integrableOn_compact_subset (hs.out (hQ_mem hq1) (hQ_mem hq2)) isCompact_Icc
  rw [setIntegral_Icc_eq_sub_of_ordConnected hs hF_cont hF_deriv (hQ_mem hq1) (hQ_mem hq2)
    hQ_le hh_int]
  have h1 : F (Q ((1 - p) / 2)) = (1 - p) / 2 := hFQ hq1
  have h2 : F (Q ((1 + p) / 2)) = (1 + p) / 2 := hFQ hq2
  linarith

/-- One-sided probability-$p$ quantile confidence interval $[a, Q(p)]$ for locally integrable $h$
on an order-connected set $s \subseteq \mathbb{R}$ when $F(a) = 0$. -/
theorem setIntegral_Icc_left_quantile_of_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    {F Q h : ℝ → ℝ} (hF_cont : ContinuousOn F s)
    (hF_deriv : ∀ x ∈ interior s, HasDerivAt F (h x) x)
    (hh_loc : LocallyIntegrableOn h s volume) (hF_mono : StrictMonoOn F s)
    (hQ_mem : MapsTo Q (Ioo 0 1) s) (hFQ : EqOn (F ∘ Q) id (Ioo 0 1))
    {a : ℝ} (ha : a ∈ s) (hFa : F a = 0) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc a (Q p), h t) = p := by
  have hQp : F (Q p) = p := hFQ hp
  have ha_le : a ≤ Q p := le_of_not_gt fun hgt ↦ by
    linarith [hF_mono (hQ_mem hp) ha hgt, hp.1]
  have hh_int := hh_loc.integrableOn_compact_subset (hs.out ha (hQ_mem hp)) isCompact_Icc
  rw [setIntegral_Icc_eq_sub_of_ordConnected hs hF_cont hF_deriv ha (hQ_mem hp) ha_le hh_int]
  linarith

/-- Symmetric probability-$p$ survival confidence interval $[\bar{Q}((1 + p)/2),\,
\bar{Q}((1 - p)/2)]$ for locally integrable $h$ on an order-connected $s \subseteq \mathbb{R}$
when $S$ has derivative $-h$ on $\mathrm{int}(s)$. -/
theorem setIntegral_Icc_symmetric_survival_of_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    {S Qbar h : ℝ → ℝ} (hS_cont : ContinuousOn S s)
    (hS_deriv : ∀ x ∈ interior s, HasDerivAt S (-h x) x)
    (hh_loc : LocallyIntegrableOn h s volume) (hS_anti : StrictAntiOn S s)
    (hQbar_mem : MapsTo Qbar (Ioo 0 1) s) (hSQbar : EqOn (S ∘ Qbar) id (Ioo 0 1))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc (Qbar ((1 + p) / 2)) (Qbar ((1 - p) / 2)), h t) = p := by
  obtain ⟨hq1, hq2, hlt⟩ := half_sub_add_mem_Ioo hp
  have hQ_le :=
    (strictAntiOn_of_strictAntiOn_of_rightInv hS_anti hQbar_mem hSQbar hq1 hq2 hlt).le
  have hh_int :=
    hh_loc.integrableOn_compact_subset (hs.out (hQbar_mem hq2) (hQbar_mem hq1)) isCompact_Icc
  rw [setIntegral_Icc_eq_sub_of_ordConnected_neg hs hS_cont hS_deriv (hQbar_mem hq2)
    (hQbar_mem hq1) hQ_le hh_int]
  have h1 : S (Qbar ((1 - p) / 2)) = (1 - p) / 2 := hSQbar hq1
  have h2 : S (Qbar ((1 + p) / 2)) = (1 + p) / 2 := hSQbar hq2
  linarith

/-- Dual one-sided probability-$p$ survival confidence interval $[a, \bar{Q}(1 - p)]$ for locally
integrable $h$ on an order-connected set $s \subseteq \mathbb{R}$ when $S(a) = 1$. -/
theorem setIntegral_Icc_left_survival_of_hasDerivAt {s : Set ℝ} (hs : s.OrdConnected)
    {S Qbar h : ℝ → ℝ} (hS_cont : ContinuousOn S s)
    (hS_deriv : ∀ x ∈ interior s, HasDerivAt S (-h x) x)
    (hh_loc : LocallyIntegrableOn h s volume) (hS_anti : StrictAntiOn S s)
    (hQbar_mem : MapsTo Qbar (Ioo 0 1) s) (hSQbar : EqOn (S ∘ Qbar) id (Ioo 0 1))
    {a : ℝ} (ha : a ∈ s) (hSa : S a = 1) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Icc a (Qbar (1 - p)), h t) = p := by
  have h1p : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hSp : S (Qbar (1 - p)) = 1 - p := hSQbar h1p
  have ha_le : a ≤ Qbar (1 - p) := le_of_not_gt fun hgt ↦ by
    linarith [hS_anti (hQbar_mem h1p) ha hgt, hp.1]
  have hh_int := hh_loc.integrableOn_compact_subset (hs.out ha (hQbar_mem h1p)) isCompact_Icc
  rw [setIntegral_Icc_eq_sub_of_ordConnected_neg hs hS_cont hS_deriv ha (hQbar_mem h1p)
    ha_le hh_int]
  linarith

end ConditionalQuantileConfidenceBands

end ProbabilityTheory
