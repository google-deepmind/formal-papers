/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Equilibrium

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Equilibrium Renewal Excess Moments, Delayed Nonexplosion, and Finite-Horizon Count Bounds

This module develops quantitative moment, exponential-moment, and finite-horizon supremum tools for
stationary (equilibrium) and delayed renewal processes built on `TauCeti.Probability.Renewal`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Tonelli moment and exponential-moment identities for `equilibriumExcessLaw`**:
   - General Tonelli identity for `F.equilibriumExcessLaw` against any measurable `g : ℝ → ℝ≥0∞`.
   - Exact $L^q$ identity ($0 \le q$):
     $\mathbb{E}[\tau_1^q] = \mathbb{E}[\xi^{q+1}] / ((q + 1)\mathbb{E}[\xi])$.
   - Cramér exponential transfer: $\mathbb{E}[e^{\theta \xi}] < \infty \implies
     \mathbb{E}[e^{\theta' \tau_1}] \le (\theta' \mathbb{E}[\xi])^{-1} \mathbb{E}[e^{\theta \xi}]$
     for $0 < \theta' \le \theta$.
   - Stretched-exponential transfer ($\beta > 0$, $0 < \alpha' < \alpha$): explicit
     uniform bound on $\mathbb{E}[\exp(\alpha' \tau_1^\beta)]$ in terms of
     $\mathbb{E}[\exp(\alpha \xi^\beta)]$ and $\mathbb{E}[\xi]^{-1}$.
   - Layer-cake power, exponential, and stretched-exponential moment transfers under tail dominance
     by `F` plus `F.equilibriumExcessLaw`.
2. **Delayed nonexplosion and zero initial count**: if $T_0 \ge 0$ and $(T_{i+1})_{i \ge 0}$ are
   i.i.d. nonnegative increments not a.s. zero, then arrival times diverge a.s. and the natural
   renewal count is a.s. finite; if $T_0$ has the equilibrium excess law `F.equilibriumExcessLaw`,
   then $T_0 > 0$ a.s. and $N(0) = 0$ a.s.
3. **Finite-horizon deterministic counting supremum reductions**: bounding
   $\sup_{s \in [0, T]} (N(s) - \lambda s)$ and $\sup_{s \in [0, T]} (\lambda s - N(s))$ by finite
   maxima over $1 \le i \le \lceil \lambda T + a \rceil$ and
   $1 \le i \le \lfloor \lambda T \rfloor + 1$ of arrival-time deviations.

## Main results

* `MeasureTheory.Measure.lintegral_equilibriumExcessLaw_eq`,
  `MeasureTheory.Measure.lintegral_rpow_equilibriumExcessLaw`,
  `MeasureTheory.Measure.integrable_rpow_equilibriumExcessLaw`,
  `MeasureTheory.Measure.integral_rpow_equilibriumExcessLaw`,
  `MeasureTheory.Measure.lintegral_exp_mul_equilibriumExcessLaw_le`,
  `MeasureTheory.Measure.integrable_exp_mul_equilibriumExcessLaw`,
  `MeasureTheory.Measure.integral_exp_mul_equilibriumExcessLaw_le`,
  `MeasureTheory.Measure.lintegral_exp_mul_rpow_equilibriumExcessLaw_le`,
  `MeasureTheory.Measure.integrable_exp_mul_rpow_equilibriumExcessLaw`,
  `MeasureTheory.Measure.integral_exp_mul_rpow_equilibriumExcessLaw_le`: Tonelli integration,
  exact $L^q$ moments, and Cramér / stretched-exponential moment transfers for
  `F.equilibriumExcessLaw`.
* `MeasureTheory.Measure.lintegral_rpow_le_of_tail_le_add_equilibriumExcessLaw`,
  `MeasureTheory.Measure.lintegral_exp_mul_le_of_tail_le_add_equilibriumExcessLaw`,
  `MeasureTheory.Measure.lintegral_exp_mul_rpow_le_of_tail_le_add_equilibriumExcessLaw`:
  moment transfer inequalities under tail dominance by `F` plus `F.equilibriumExcessLaw`.
* `ProbabilityTheory.ae_tendsto_arrival_atTop_delayed`,
  `ProbabilityTheory.ae_renewalCount_lt_top_delayed`,
  `ProbabilityTheory.ae_renewalCountNat_zero_of_equilibrium`: almost-sure nonexplosion for delayed
  renewal processes and zero initial count under equilibrium initialization.
* `ProbabilityTheory.exists_le_arrival_sub_of_count_sub_ge`,
  `ProbabilityTheory.exists_lt_sub_arrival_of_sub_count_ge`: finite-horizon deterministic reductions
  from renewal counting deviations to finite maxima of arrival-time deviations.

## References

* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, 2003,
  `doi:10.1007/b97236`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* W. L. Smith, *II.—Asymptotic Renewal Theorems*, Proc. Roy. Soc. Edinburgh Sect. A 64 (1953),
  no. 1, 9–48, `doi:10.1017/s0080454100007305`.
* P. Ney, *A refinement of the coupling method in renewal theory*, Stochastic Process. Appl. 11
  (1981), no. 1, 11–26, `doi:10.1016/0304-4149(81)90018-1`.
* A. Puhalskii, *On tightness and exponential tightness in generalised Jackson networks*,
  arXiv:2511.00873 (2025) (source licensed under CC BY 4.0).

## Tags

renewal theory, equilibrium excess law, delayed renewal process, exponential moments
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### 1. Tonelli Formula and Moment Transfers for `equilibriumExcessLaw` -/

section EquilibriumTonelli

private lemma measurable_tail_gt (F : Measure ℝ≥0) :
    Measurable fun t : ℝ ↦ F {u : ℝ≥0 | t < (u : ℝ)} :=
  Antitone.measurable fun _ _ h ↦ measure_mono fun _ hu ↦ h.trans_lt hu

private lemma measurableSet_lt_prod :
    MeasurableSet {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)} :=
  measurableSet_lt measurable_fst (measurable_coe_nnreal_real.comp measurable_snd)

private lemma ae_pos_equilibriumExcessLaw (F : Measure ℝ≥0) :
    ∀ᵐ t ∂F.equilibriumExcessLaw, 0 < t := by
  rw [ae_iff, show {t : ℝ | ¬ 0 < t} = Set.Iic 0 by ext; simp, equilibriumExcessLaw_Iic_zero]

private lemma lintegral_coe_eq_ofReal_integral {F : Measure ℝ≥0}
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    (∫⁻ u, (u : ℝ≥0∞) ∂F) = ENNReal.ofReal (∫ u : ℝ≥0, (u : ℝ) ∂F) := by
  have h := ofReal_integral_eq_lintegral_ofReal hmean_int (ae_of_all _ fun u ↦ u.val_nonneg)
  have heq : (fun u : ℝ≥0 ↦ ENNReal.ofReal (u : ℝ)) = (fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) := by
    ext u; simp [ENNReal.ofReal_coe_nnreal]
  exact h ▸ heq ▸ rfl

private lemma lintegral_coe_ne_zero_of_integral_pos {F : Measure ℝ≥0}
    (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    (∫⁻ u, (u : ℝ≥0∞) ∂F) ≠ 0 := by
  rw [lintegral_coe_eq_ofReal_integral hmean_int]
  exact (ENNReal.ofReal_pos.mpr hmean_pos).ne'

private lemma lintegral_ofReal_lt_top_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf_nn : ∀ a, 0 ≤ f a) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂μ < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf_nn)]
  exact ENNReal.ofReal_lt_top

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (c * z)) (c * Real.exp (c * x)) x := by
  have hd := (Real.hasDerivAt_exp (c * x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)
  simpa [Function.comp_def, mul_comm] using hd

/-- General Tonelli identity for `F.equilibriumExcessLaw`: for any measurable
`g : ℝ → ℝ≥0∞` and probability measure `F` on `ℝ≥0`,
`∫⁻ t, g t ∂F.equilibriumExcessLaw` equals
`(∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * ∫⁻ u, (∫⁻ t in Ioo 0 (u : ℝ), g t) ∂F`. -/
theorem lintegral_equilibriumExcessLaw_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂F.equilibriumExcessLaw =
      (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ *
        ∫⁻ u : ℝ≥0, (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), g t) ∂F := by
  rw [equilibriumExcessLaw_def,
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_tail_gt F).const_mul _) hg]
  have hswap : ∫⁻ t in Set.Ioi (0 : ℝ),
      ((fun t ↦ (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * F {u : ℝ≥0 | t < (u : ℝ)}) * g) t =
      (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ *
        ∫⁻ t in Set.Ioi (0 : ℝ), F {u : ℝ≥0 | t < (u : ℝ)} * g t := by
    calc ∫⁻ t in Set.Ioi (0 : ℝ),
          ((fun t ↦ (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * F {u : ℝ≥0 | t < (u : ℝ)}) * g) t
        = ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * (F {u : ℝ≥0 | t < (u : ℝ)} * g t) :=
          setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            simp only [Pi.mul_apply, mul_assoc]
      _ = (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ *
            ∫⁻ t in Set.Ioi (0 : ℝ), F {u : ℝ≥0 | t < (u : ℝ)} * g t :=
          lintegral_const_mul _ ((measurable_tail_gt F).mul hg)
  rw [hswap]
  congr 1
  have hprod : ∫⁻ t in Set.Ioi (0 : ℝ), F {u : ℝ≥0 | t < (u : ℝ)} * g t =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (∫⁻ u : ℝ≥0, ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator (fun p ↦ g p.1)) (t, u) ∂F) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hind : (fun u : ℝ≥0 ↦
        ({p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator (fun p ↦ g p.1)) (t, u)) =
        ({u : ℝ≥0 | t < (u : ℝ)}).indicator (fun _ ↦ g t) := by
      ext u
      by_cases hu : t < (u : ℝ) <;> simp [hu]
    rw [hind, lintegral_indicator (measurableSet_lt measurable_const measurable_coe_nnreal_real),
      lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [hprod, lintegral_lintegral_swap]
  · refine lintegral_congr fun u ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext t
    by_cases ht0 : 0 < t <;> by_cases htu : t < (u : ℝ) <;> simp [ht0, htu]
  · exact ((hg.comp measurable_fst).indicator measurableSet_lt_prod).aemeasurable

/-- Exact $L^q$ `lintegral` identity for `F.equilibriumExcessLaw` ($0 \le q$):
`∫⁻ t, ENNReal.ofReal (t ^ q) ∂F.equilibriumExcessLaw` equals
`(∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * (ENNReal.ofReal (q + 1))⁻¹ *`
`∫⁻ u, ENNReal.ofReal ((u : ℝ) ^ (q + 1)) ∂F`. -/
theorem lintegral_rpow_equilibriumExcessLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ t, ENNReal.ofReal (t ^ q) ∂F.equilibriumExcessLaw =
      (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ *
        ((ENNReal.ofReal (q + 1))⁻¹ * ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (q + 1)) ∂F) := by
  have hg : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ q) :=
    (measurable_id.pow_const q).ennreal_ofReal
  rw [lintegral_equilibriumExcessLaw_eq F hg]
  congr 1
  have hinner : ∀ u : ℝ≥0,
      (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (t ^ q)) =
        (ENNReal.ofReal (q + 1))⁻¹ * ENNReal.ofReal ((u : ℝ) ^ (q + 1)) := fun u ↦ by
    have hq1 : q + 1 ≠ 0 := by linarith
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ q) volume 0 (u : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hIoo : ∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (t ^ q) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(u : ℝ), t ^ q) := by
      rw [intervalIntegral.integral_of_le u.coe_nonneg, integral_Ioc_eq_integral_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Set.Ioo_subset_Ioc_self)]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ rpow_nonneg ht.1.le q
    rw [hIoo, integral_rpow (Or.inl (by linarith)), zero_rpow hq1, sub_zero, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), ENNReal.ofReal_inv_of_pos (by linarith)]
  calc ∫⁻ u : ℝ≥0, (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (t ^ q)) ∂F
      = ∫⁻ u : ℝ≥0, (ENNReal.ofReal (q + 1))⁻¹ * ENNReal.ofReal ((u : ℝ) ^ (q + 1)) ∂F :=
        lintegral_congr hinner
    _ = (ENNReal.ofReal (q + 1))⁻¹ * ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (q + 1)) ∂F :=
        lintegral_const_mul _ (by fun_prop)

/-- For $q \ge 0$, if $\xi$ has finite positive mean and finite $(q + 1)$-th moment under `F`, then
`t ↦ t ^ q` is integrable under `F.equilibriumExcessLaw` with mean
`(∫ u, (u : ℝ) ^ (q + 1) ∂F) / ((q + 1) * ∫ u, (u : ℝ) ∂F)`. -/
theorem integrable_rpow_equilibriumExcessLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {q : ℝ} (hq : 0 ≤ q) (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F)
    (hmom_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ (q + 1)) F) :
    Integrable (fun t : ℝ ↦ t ^ q) F.equilibriumExcessLaw := by
  have hm_ne0 := lintegral_coe_ne_zero_of_integral_pos hmean_pos hmean_int
  have hmom_top :=
    lintegral_ofReal_lt_top_of_integrable hmom_int fun u ↦ rpow_nonneg u.val_nonneg (q + 1)
  have hlt : ∫⁻ t, ENNReal.ofReal (t ^ q) ∂F.equilibriumExcessLaw < ⊤ := by
    rw [lintegral_rpow_equilibriumExcessLaw F hq]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm_ne0))
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith))) hmom_top)
  refine ⟨(measurable_id.pow_const q).aestronglyMeasurable, ?_⟩
  have hae : ∀ᵐ t ∂F.equilibriumExcessLaw, ‖t ^ q‖ₑ = ENNReal.ofReal (t ^ q) := by
    filter_upwards [ae_pos_equilibriumExcessLaw F] with t ht
    rw [Real.eNorm_eq_ofReal (rpow_nonneg ht.le q)]
  rw [HasFiniteIntegral, lintegral_congr_ae hae]
  exact hlt

/-- Real-valued $L^q$ expectation formula under `F.equilibriumExcessLaw`. -/
theorem integral_rpow_equilibriumExcessLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {q : ℝ} (hq : 0 ≤ q) (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F)
    (hmom_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ (q + 1)) F) :
    ∫ t : ℝ, t ^ q ∂F.equilibriumExcessLaw =
      (∫ u : ℝ≥0, (u : ℝ) ^ (q + 1) ∂F) / ((q + 1) * ∫ u : ℝ≥0, (u : ℝ) ∂F) := by
  have hint := integrable_rpow_equilibriumExcessLaw F hq hmean_pos hmean_int hmom_int
  have hpos_ae : ∀ᵐ t ∂F.equilibriumExcessLaw, 0 ≤ t ^ q :=
    (ae_pos_equilibriumExcessLaw F).mono fun _ ht ↦ rpow_nonneg ht.le q
  have hmean_eq := lintegral_coe_eq_ofReal_integral hmean_int
  have hmom_eq : ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (q + 1)) ∂F =
      ENNReal.ofReal (∫ u : ℝ≥0, (u : ℝ) ^ (q + 1) ∂F) :=
    (ofReal_integral_eq_lintegral_ofReal hmom_int
      (ae_of_all _ fun u ↦ rpow_nonneg u.val_nonneg (q + 1))).symm
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hpos_ae
  rw [lintegral_rpow_equilibriumExcessLaw F hq, hmean_eq, hmom_eq,
    ← ENNReal.ofReal_inv_of_pos hmean_pos, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hmean_pos.le)] at h1
  have hnonneg : 0 ≤ (∫ u : ℝ≥0, (u : ℝ) ∂F)⁻¹ *
      ((q + 1)⁻¹ * ∫ u : ℝ≥0, (u : ℝ) ^ (q + 1) ∂F) :=
    mul_nonneg (inv_nonneg.mpr hmean_pos.le)
      (mul_nonneg (inv_nonneg.mpr (by linarith))
        (integral_nonneg fun u ↦ rpow_nonneg u.val_nonneg _))
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hpos_ae) hnonneg).mp h1
  rw [heq, div_eq_mul_inv, mul_inv]
  ring

/-- Cramér exponential moment transfer for `F.equilibriumExcessLaw`: for $0 < \theta' \le \theta$,
$\int e^{\theta' t}\,dF_{\mathrm{eq}}(t) \le
(\theta' \mathbb{E}_F[\xi])^{-1} \int e^{\theta u}\,dF(u)$. -/
theorem lintegral_exp_mul_equilibriumExcessLaw_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {θ θ' : ℝ} (hθ' : 0 < θ') (hθ_le : θ' ≤ θ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (θ' * t)) ∂F.equilibriumExcessLaw ≤
      (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ * (ENNReal.ofReal θ')⁻¹ *
        ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (θ * (u : ℝ))) ∂F := by
  have hg : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (θ' * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  rw [lintegral_equilibriumExcessLaw_eq F hg, mul_assoc]
  gcongr
  have hinner : ∀ u : ℝ≥0,
      (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (θ' * t))) ≤
        (ENNReal.ofReal θ')⁻¹ * ENNReal.ofReal (Real.exp (θ * (u : ℝ))) := fun u ↦ by
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (θ' * t)) volume 0 (u : ℝ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hIoo : ∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (θ' * t)) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(u : ℝ), Real.exp (θ' * t)) := by
      rw [intervalIntegral.integral_of_le u.coe_nonneg, integral_Ioc_eq_integral_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Set.Ioo_subset_Ioc_self)]
      exact ae_of_all _ fun _ ↦ (Real.exp_pos _).le
    have hval : ∫ t in (0 : ℝ)..(u : ℝ), Real.exp (θ' * t) =
        (Real.exp (θ' * (u : ℝ)) - 1) / θ' := by
      have hderiv : ∀ t ∈ Set.uIcc 0 (u : ℝ),
          HasDerivAt (fun x : ℝ ↦ Real.exp (θ' * x) / θ') (Real.exp (θ' * t)) t := fun t _ ↦ by
        simpa [mul_div_cancel_left₀ _ hθ'.ne'] using (hasDerivAt_exp_mul θ' t).div_const θ'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [mul_zero, Real.exp_zero, sub_div]
    rw [hIoo, hval, ← ENNReal.ofReal_inv_of_pos hθ',
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hθ'.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (Real.exp (θ' * (u : ℝ)) - 1) / θ'
        ≤ Real.exp (θ' * (u : ℝ)) / θ' :=
          div_le_div_of_nonneg_right (by linarith) hθ'.le
      _ = θ'⁻¹ * Real.exp (θ' * (u : ℝ)) := by rw [div_eq_inv_mul]
      _ ≤ θ'⁻¹ * Real.exp (θ * (u : ℝ)) := by gcongr
  calc ∫⁻ u : ℝ≥0, (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (θ' * t))) ∂F
      ≤ ∫⁻ u : ℝ≥0, (ENNReal.ofReal θ')⁻¹ * ENNReal.ofReal (Real.exp (θ * (u : ℝ))) ∂F :=
        lintegral_mono hinner
    _ = (ENNReal.ofReal θ')⁻¹ * ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (θ * (u : ℝ))) ∂F :=
        lintegral_const_mul _ (by fun_prop)

/-- Integrability of `t ↦ Real.exp (θ' * t)` under `F.equilibriumExcessLaw` whenever `0 < θ' ≤ θ`
and `u ↦ Real.exp (θ * u)` is `F`-integrable with `0 < ∫ u, (u : ℝ) ∂F`. -/
theorem integrable_exp_mul_equilibriumExcessLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {θ θ' : ℝ} (hθ' : 0 < θ') (hθ_le : θ' ≤ θ)
    (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F)
    (hexp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (θ * (u : ℝ))) F) :
    Integrable (fun t : ℝ ↦ Real.exp (θ' * t)) F.equilibriumExcessLaw := by
  have hm_ne0 := lintegral_coe_ne_zero_of_integral_pos hmean_pos hmean_int
  have hexp_lt := lintegral_ofReal_lt_top_of_integrable hexp_int fun _ ↦ (Real.exp_pos _).le
  have hlt : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (θ' * t)) ∂F.equilibriumExcessLaw < ⊤ :=
    (lintegral_exp_mul_equilibriumExcessLaw_le F hθ' hθ_le).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm_ne0))
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hθ'))) hexp_lt
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlt

/-- Real-valued Cramér exponential moment upper bound under `F.equilibriumExcessLaw`. -/
theorem integral_exp_mul_equilibriumExcessLaw_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {θ θ' : ℝ} (hθ' : 0 < θ') (hθ_le : θ' ≤ θ)
    (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F)
    (hexp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (θ * (u : ℝ))) F) :
    ∫ t : ℝ, Real.exp (θ' * t) ∂F.equilibriumExcessLaw ≤
      (∫ u : ℝ≥0, Real.exp (θ * (u : ℝ)) ∂F) / (θ' * ∫ u : ℝ≥0, (u : ℝ) ∂F) := by
  have hint := integrable_exp_mul_equilibriumExcessLaw F hθ' hθ_le hmean_pos hmean_int hexp_int
  have h1 := lintegral_exp_mul_equilibriumExcessLaw_le F hθ' hθ_le
  have hmean_eq := lintegral_coe_eq_ofReal_integral hmean_int
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hmean_eq, ← ENNReal.ofReal_inv_of_pos hmean_pos, ← ENNReal.ofReal_inv_of_pos hθ',
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hmean_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hmean_pos.le) (inv_nonneg.mpr hθ'.le))] at h1
  have hrhs_nn : 0 ≤ (∫ u : ℝ≥0, (u : ℝ) ∂F)⁻¹ * θ'⁻¹ *
      ∫ u : ℝ≥0, Real.exp (θ * (u : ℝ)) ∂F :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hmean_pos.le) (inv_nonneg.mpr hθ'.le))
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hle := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h1
  refine hle.trans_eq ?_
  rw [div_eq_mul_inv, mul_inv]
  ring

private lemma stretchedExpConst_nonneg {α α' : ℝ} (hα_lt : α' < α) (β : ℝ) :
    0 ≤ 1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊) :=
  add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_pos.mpr hα_lt).le _))

private lemma real_mul_exp_le_const_mul_exp_rpow {α α' β u : ℝ}
    (hα_lt : α' < α) (hβ0 : 0 < β) (hu : 0 ≤ u) :
    u * Real.exp (α' * u ^ β) ≤
      (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) * Real.exp (α * u ^ β) := by
  set k : ℕ := ⌈1 / β⌉₊
  have hkβ : 1 ≤ (k : ℝ) * β := by
    have hceil : 1 / β ≤ (k : ℝ) := Nat.le_ceil _
    calc (1 : ℝ) = (1 / β) * β := (one_div_mul_cancel hβ0.ne').symm
      _ ≤ (k : ℝ) * β := mul_le_mul_of_nonneg_right hceil hβ0.le
  set δ : ℝ := α - α'
  have hδ : 0 < δ := sub_pos.mpr hα_lt
  have hu_bd : u ≤ (1 + (Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * u ^ β) := by
    have hexp_ge : 1 ≤ Real.exp (δ * u ^ β) :=
      Real.one_le_exp (mul_nonneg hδ.le (rpow_nonneg hu β))
    by_cases hu1 : u ≤ 1
    · calc u ≤ 1 := hu1
        _ ≤ 1 * Real.exp (δ * u ^ β) := by linarith
        _ ≤ (1 + (Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * u ^ β) := by
            gcongr; exact le_add_of_nonneg_right (by positivity)
    · push Not at hu1
      have hpow : (δ * u ^ β) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (δ * u ^ β) :=
        Real.pow_div_factorial_le_exp _ (mul_nonneg hδ.le (rpow_nonneg hu β)) k
      have hu_rpow : u ≤ (u ^ β) ^ k := by
        rw [← rpow_natCast (u ^ β) k, ← rpow_mul hu]
        calc u = u ^ (1 : ℝ) := (rpow_one u).symm
          _ ≤ u ^ (β * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
      have hu_le2 : u ≤ ((Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * u ^ β) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ k)]
        rw [div_le_iff₀ (by positivity)] at hpow
        calc u * δ ^ k ≤ (u ^ β) ^ k * δ ^ k :=
              mul_le_mul_of_nonneg_right hu_rpow (pow_pos hδ k).le
          _ = (δ * u ^ β) ^ k := by rw [mul_pow]; ring
          _ ≤ Real.exp (δ * u ^ β) * (Nat.factorial k : ℝ) := hpow
          _ = (Nat.factorial k : ℝ) * Real.exp (δ * u ^ β) := mul_comm _ _
      calc u ≤ ((Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * u ^ β) := hu_le2
        _ ≤ (1 + (Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * u ^ β) := by
            gcongr; linarith
  calc u * Real.exp (α' * u ^ β)
      ≤ ((1 + (Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * u ^ β)) * Real.exp (α' * u ^ β) :=
        mul_le_mul_of_nonneg_right hu_bd (Real.exp_pos _).le
    _ = (1 + (Nat.factorial k : ℝ) / δ ^ k) * Real.exp (α * u ^ β) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [δ]
        ring

/-- Stretched-exponential moment transfer for `F.equilibriumExcessLaw`: for $\beta > 0$ and
$0 < \alpha' < \alpha$, $\int \exp(\alpha' t^\beta)\,dF_{\mathrm{eq}}(t) \le
C_{\alpha, \alpha', \beta} (\mathbb{E}_F[\xi])^{-1} \int \exp(\alpha u^\beta)\,dF(u)$. -/
theorem lintegral_exp_mul_rpow_equilibriumExcessLaw_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α α' β : ℝ} (hα' : 0 < α') (hα_lt : α' < α) (hβ0 : 0 < β) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (α' * t ^ β)) ∂F.equilibriumExcessLaw ≤
      (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ *
        ENNReal.ofReal (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) *
        ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (α * (u : ℝ) ^ β)) ∂F := by
  have hg' : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (α' * t ^ β)) :=
    ((measurable_id.pow_const β).const_mul α').exp.ennreal_ofReal
  rw [lintegral_equilibriumExcessLaw_eq F hg', mul_assoc]
  gcongr
  have hinner : ∀ u : ℝ≥0,
      (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (α' * t ^ β))) ≤
        ENNReal.ofReal (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) *
          ENNReal.ofReal (Real.exp (α * (u : ℝ) ^ β)) := fun u ↦ by
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) (u : ℝ),
        ENNReal.ofReal (Real.exp (α' * t ^ β)) ≤
          ENNReal.ofReal (Real.exp (α' * (u : ℝ) ^ β)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow ht.1.le ht.2.le hβ0.le) hα'.le
    have hIoo : ∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (α' * t ^ β)) ≤
        ENNReal.ofReal ((u : ℝ) * Real.exp (α' * (u : ℝ) ^ β)) := by
      calc ∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (α' * t ^ β))
          ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (α' * (u : ℝ) ^ β)) :=
            setLIntegral_mono' measurableSet_Ioo hpt
        _ = ENNReal.ofReal (Real.exp (α' * (u : ℝ) ^ β)) * volume (Set.Ioo (0 : ℝ) (u : ℝ)) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal (Real.exp (α' * (u : ℝ) ^ β)) * ENNReal.ofReal (u : ℝ) := by
            rw [Real.volume_Ioo, sub_zero]
        _ = ENNReal.ofReal ((u : ℝ) * Real.exp (α' * (u : ℝ) ^ β)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    refine hIoo.trans ?_
    rw [← ENNReal.ofReal_mul (stretchedExpConst_nonneg hα_lt β)]
    exact ENNReal.ofReal_le_ofReal (real_mul_exp_le_const_mul_exp_rpow hα_lt hβ0 u.val_nonneg)
  calc ∫⁻ u : ℝ≥0, (∫⁻ t in Set.Ioo (0 : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (α' * t ^ β))) ∂F
      ≤ ∫⁻ u : ℝ≥0,
          ENNReal.ofReal (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) *
            ENNReal.ofReal (Real.exp (α * (u : ℝ) ^ β)) ∂F := lintegral_mono hinner
    _ = ENNReal.ofReal (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) *
          ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (α * (u : ℝ) ^ β)) ∂F :=
        lintegral_const_mul _ (by fun_prop)

/-- Integrability of `t ↦ Real.exp (α' * t ^ β)` under `F.equilibriumExcessLaw`. -/
theorem integrable_exp_mul_rpow_equilibriumExcessLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α α' β : ℝ} (hα' : 0 < α') (hα_lt : α' < α) (hβ0 : 0 < β)
    (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F)
    (hexp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (α * (u : ℝ) ^ β)) F) :
    Integrable (fun t : ℝ ↦ Real.exp (α' * t ^ β)) F.equilibriumExcessLaw := by
  have hm_ne0 := lintegral_coe_ne_zero_of_integral_pos hmean_pos hmean_int
  have hexp_lt := lintegral_ofReal_lt_top_of_integrable hexp_int fun _ ↦ (Real.exp_pos _).le
  have hlt : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (α' * t ^ β)) ∂F.equilibriumExcessLaw < ⊤ :=
    (lintegral_exp_mul_rpow_equilibriumExcessLaw_le F hα' hα_lt hβ0).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm_ne0))
        ENNReal.ofReal_lt_top) hexp_lt
  refine ⟨((measurable_id.pow_const β).const_mul α').exp.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlt

/-- Real-valued stretched-exponential moment upper bound under `F.equilibriumExcessLaw`. -/
theorem integral_exp_mul_rpow_equilibriumExcessLaw_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α α' β : ℝ} (hα' : 0 < α') (hα_lt : α' < α) (hβ0 : 0 < β)
    (hmean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F)
    (hmean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F)
    (hexp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (α * (u : ℝ) ^ β)) F) :
    ∫ t : ℝ, Real.exp (α' * t ^ β) ∂F.equilibriumExcessLaw ≤
      (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) *
        (∫ u : ℝ≥0, Real.exp (α * (u : ℝ) ^ β) ∂F) / (∫ u : ℝ≥0, (u : ℝ) ∂F) := by
  have hint :=
    integrable_exp_mul_rpow_equilibriumExcessLaw F hα' hα_lt hβ0 hmean_pos hmean_int hexp_int
  have h1 := lintegral_exp_mul_rpow_equilibriumExcessLaw_le F hα' hα_lt hβ0
  have hmean_eq := lintegral_coe_eq_ofReal_integral hmean_int
  have hC_nn := stretchedExpConst_nonneg hα_lt β
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hmean_eq, ← ENNReal.ofReal_inv_of_pos hmean_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hmean_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hmean_pos.le) hC_nn)] at h1
  have hrhs_nn : 0 ≤ (∫ u : ℝ≥0, (u : ℝ) ∂F)⁻¹ *
      (1 + (Nat.factorial (⌈1 / β⌉₊) : ℝ) / (α - α') ^ (⌈1 / β⌉₊)) *
      ∫ u : ℝ≥0, Real.exp (α * (u : ℝ) ^ β) ∂F :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hmean_pos.le) hC_nn)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hle := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h1
  refine hle.trans_eq ?_
  ring

end EquilibriumTonelli

/-! ### 2. Moment Transfers Under Equilibrium Tail Dominance -/

section TailDominanceTransfers

private lemma lintegral_exp_mul_eq_univ_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_meas : AEMeasurable f μ) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (θ * f a)) ∂μ =
      μ Set.univ +
        ∫⁻ x in Set.Ioi (0 : ℝ),
          μ {a | x < f a} * ENNReal.ofReal (θ * Real.exp (θ * x)) := by
  have hcont : Continuous fun x : ℝ ↦ θ * Real.exp (θ * x) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hftc : ∀ y : ℝ, 0 ≤ y →
      ENNReal.ofReal (Real.exp (θ * y)) =
        1 + ENNReal.ofReal (∫ x in (0 : ℝ)..y, θ * Real.exp (θ * x)) := fun y hy ↦ by
    have hval : ∫ x in (0 : ℝ)..y, θ * Real.exp (θ * x) = Real.exp (θ * y) - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_exp_mul θ x)
        (hcont.intervalIntegrable _ _), mul_zero, Real.exp_zero]
    have hge1 : 1 ≤ Real.exp (θ * y) := Real.one_le_exp (mul_nonneg hθ.le hy)
    rw [hval, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hge1),
      add_sub_cancel]
  have hae : (fun a ↦ ENNReal.ofReal (Real.exp (θ * f a))) =ᵐ[μ]
      fun a ↦ 1 + ENNReal.ofReal (∫ x in (0 : ℝ)..f a, θ * Real.exp (θ * x)) := by
    filter_upwards [hf_nn] with a ha using hftc (f a) ha
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_one,
    lintegral_comp_eq_lintegral_meas_lt_mul μ hf_nn hf_meas
      (fun _ _ ↦ hcont.intervalIntegrable _ _)
      (ae_of_all _ fun x ↦ mul_nonneg hθ.le (Real.exp_pos _).le)]

private lemma lintegral_exp_mul_le_of_tail_le_add {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ)
    {f : α → ℝ} {g₁ : β → ℝ} {g₂ : γ → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f) (hf_meas : AEMeasurable f μ)
    (hg₁_nn : 0 ≤ᵐ[ν₁] g₁) (hg₁_meas : AEMeasurable g₁ ν₁)
    (hg₂_nn : 0 ≤ᵐ[ν₂] g₂) (hg₂_meas : AEMeasurable g₂ ν₂)
    {θ : ℝ} (hθ : 0 < θ)
    (htail : ∀ x : ℝ, 0 < x → μ {a | x < f a} ≤ ν₁ {b | x < g₁ b} + ν₂ {c | x < g₂ c}) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (θ * f a)) ∂μ ≤
      μ Set.univ + ∫⁻ b, ENNReal.ofReal (Real.exp (θ * g₁ b)) ∂ν₁ +
        ∫⁻ c, ENNReal.ofReal (Real.exp (θ * g₂ c)) ∂ν₂ := by
  have hμ := lintegral_exp_mul_eq_univ_add μ hf_nn hf_meas hθ
  have hν₁ := lintegral_exp_mul_eq_univ_add ν₁ hg₁_nn hg₁_meas hθ
  have hν₂ := lintegral_exp_mul_eq_univ_add ν₂ hg₂_nn hg₂_meas hθ
  rw [hμ, add_assoc]
  gcongr
  have hw : Measurable fun x : ℝ ↦ ENNReal.ofReal (θ * Real.exp (θ * x)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).measurable.ennreal_ofReal
  have hmν₁ : Measurable fun x : ℝ ↦ ν₁ {b | x < g₁ b} :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hb ↦ h.trans_lt hb
  calc ∫⁻ x in Set.Ioi (0 : ℝ),
        μ {a | x < f a} * ENNReal.ofReal (θ * Real.exp (θ * x))
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          (ν₁ {b | x < g₁ b} * ENNReal.ofReal (θ * Real.exp (θ * x)) +
            ν₂ {c | x < g₂ c} * ENNReal.ofReal (θ * Real.exp (θ * x))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        rw [← add_mul]
        gcongr
        exact htail x hx
    _ = (∫⁻ x in Set.Ioi (0 : ℝ),
            ν₁ {b | x < g₁ b} * ENNReal.ofReal (θ * Real.exp (θ * x))) +
          ∫⁻ x in Set.Ioi (0 : ℝ),
            ν₂ {c | x < g₂ c} * ENNReal.ofReal (θ * Real.exp (θ * x)) :=
        lintegral_add_left (hmν₁.mul hw) _
    _ ≤ ∫⁻ b, ENNReal.ofReal (Real.exp (θ * g₁ b)) ∂ν₁ +
          ∫⁻ c, ENNReal.ofReal (Real.exp (θ * g₂ c)) ∂ν₂ := by
        rw [hν₁, hν₂]
        gcongr <;> exact le_add_self

/-- Power-moment transfer from tail dominance by `F` plus `F.equilibriumExcessLaw`: for $q > 0$,
if $\mathbf{P}(X > x) \le F((x, \infty)) + F_{\mathrm{eq}}((x, \infty))$ for all $x \ge 0$, then
$\int X^q\,d\mathbf{P} \le \int u^q\,dF(u) + \int t^q\,dF_{\mathrm{eq}}(t)$. -/
theorem lintegral_rpow_le_of_tail_le_add_equilibriumExcessLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Measure ℝ≥0}
    {X : Ω → ℝ≥0} (hX : Measurable X) {q : ℝ} (hq : 0 < q)
    (htail : ∀ x : ℝ, 0 ≤ x →
      P {ω | x < (X ω : ℝ)} ≤
        F {u : ℝ≥0 | x < (u : ℝ)} + F.equilibriumExcessLaw (Set.Ioi x)) :
    ∫⁻ ω, ENNReal.ofReal ((X ω : ℝ) ^ q) ∂P ≤
      ∫⁻ u, ENNReal.ofReal ((u : ℝ) ^ q) ∂F +
        ∫⁻ t, ENNReal.ofReal (t ^ q) ∂F.equilibriumExcessLaw := by
  have hP := lintegral_rpow_eq_lintegral_meas_lt_mul P (f := fun ω ↦ (X ω : ℝ))
    (ae_of_all _ fun ω ↦ (X ω).val_nonneg) (measurable_coe_nnreal_real.comp hX).aemeasurable hq
  have hF := lintegral_rpow_eq_lintegral_meas_lt_mul F (f := fun u : ℝ≥0 ↦ (u : ℝ))
    (ae_of_all _ fun u ↦ u.val_nonneg) measurable_coe_nnreal_real.aemeasurable hq
  have hFeq := lintegral_rpow_eq_lintegral_meas_lt_mul F.equilibriumExcessLaw (f := id)
    ((ae_pos_equilibriumExcessLaw F).mono fun _ ht ↦ ht.le) aemeasurable_id hq
  simp only [id_eq] at hFeq
  rw [hP, hF, hFeq, ← mul_add]
  gcongr
  have hmeasF : Measurable fun x : ℝ ↦
      F {u : ℝ≥0 | x < (u : ℝ)} * ENNReal.ofReal (x ^ (q - 1)) :=
    (measurable_tail_gt F).mul ((measurable_id.pow_const (q - 1)).ennreal_ofReal)
  rw [← lintegral_add_left hmeasF]
  refine setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  calc P {ω | x < (X ω : ℝ)} * ENNReal.ofReal (x ^ (q - 1))
      ≤ (F {u : ℝ≥0 | x < (u : ℝ)} + F.equilibriumExcessLaw (Set.Ioi x)) *
          ENNReal.ofReal (x ^ (q - 1)) := by gcongr; exact htail x hx.le
    _ = F {u : ℝ≥0 | x < (u : ℝ)} * ENNReal.ofReal (x ^ (q - 1)) +
          F.equilibriumExcessLaw {a | x < a} * ENNReal.ofReal (x ^ (q - 1)) := by
        rw [add_mul]; rfl

/-- Exponential-moment transfer from tail dominance by `F` plus `F.equilibriumExcessLaw`
for $\theta' > 0$. -/
theorem lintegral_exp_mul_le_of_tail_le_add_equilibriumExcessLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Measure ℝ≥0}
    {X : Ω → ℝ≥0} (hX : Measurable X) {θ' : ℝ} (hθ' : 0 < θ')
    (htail : ∀ x : ℝ, 0 ≤ x →
      P {ω | x < (X ω : ℝ)} ≤
        F {u : ℝ≥0 | x < (u : ℝ)} + F.equilibriumExcessLaw (Set.Ioi x)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ' * (X ω : ℝ))) ∂P ≤
      P Set.univ + ∫⁻ u, ENNReal.ofReal (Real.exp (θ' * (u : ℝ))) ∂F +
        ∫⁻ t, ENNReal.ofReal (Real.exp (θ' * t)) ∂F.equilibriumExcessLaw :=
  lintegral_exp_mul_le_of_tail_le_add P F F.equilibriumExcessLaw
    (ae_of_all _ fun ω ↦ (X ω).val_nonneg) (measurable_coe_nnreal_real.comp hX).aemeasurable
    (ae_of_all _ fun u ↦ u.val_nonneg) measurable_coe_nnreal_real.aemeasurable
    ((ae_pos_equilibriumExcessLaw F).mono fun _ ht ↦ ht.le) aemeasurable_id hθ'
    fun x hx ↦ htail x hx.le

/-- Stretched-exponential moment transfer from tail dominance by `F` plus
`F.equilibriumExcessLaw` for $\alpha' > 0$ and $\beta > 0$. -/
theorem lintegral_exp_mul_rpow_le_of_tail_le_add_equilibriumExcessLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Measure ℝ≥0}
    {X : Ω → ℝ≥0} (hX : Measurable X) {α' β : ℝ} (hα' : 0 < α') (hβ : 0 < β)
    (htail : ∀ x : ℝ, 0 ≤ x →
      P {ω | x < (X ω : ℝ)} ≤
        F {u : ℝ≥0 | x < (u : ℝ)} + F.equilibriumExcessLaw (Set.Ioi x)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α' * (X ω : ℝ) ^ β)) ∂P ≤
      P Set.univ + ∫⁻ u, ENNReal.ofReal (Real.exp (α' * (u : ℝ) ^ β)) ∂F +
        ∫⁻ t, ENNReal.ofReal (Real.exp (α' * t ^ β)) ∂F.equilibriumExcessLaw := by
  have hrpow_iff : ∀ {x y : ℝ}, 0 < x → 0 ≤ y → (x < y ^ β ↔ x ^ (1 / β) < y) :=
    fun {x y} hx hy ↦ by
      constructor
      · intro hxy
        calc x ^ (1 / β) < (y ^ β) ^ (1 / β) :=
              Real.rpow_lt_rpow hx.le hxy (one_div_pos.mpr hβ)
          _ = y := by rw [← Real.rpow_mul hy, mul_one_div_cancel hβ.ne', Real.rpow_one]
      · intro hxy
        calc x = (x ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul hx.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
          _ < y ^ β := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le _) hxy hβ
  refine lintegral_exp_mul_le_of_tail_le_add P F F.equilibriumExcessLaw
    (f := fun ω ↦ (X ω : ℝ) ^ β) (g₁ := fun u : ℝ≥0 ↦ (u : ℝ) ^ β) (g₂ := fun t : ℝ ↦ t ^ β)
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (X ω).val_nonneg β)
    ((measurable_coe_nnreal_real.comp hX).pow_const β).aemeasurable
    (ae_of_all _ fun u ↦ Real.rpow_nonneg u.val_nonneg β)
    (measurable_coe_nnreal_real.pow_const β).aemeasurable
    ((ae_pos_equilibriumExcessLaw F).mono fun _ ht ↦ Real.rpow_nonneg ht.le β)
    (measurable_id.pow_const β).aemeasurable hα' fun x hx ↦ ?_
  have heqP : {ω | x < (X ω : ℝ) ^ β} = {ω | x ^ (1 / β) < (X ω : ℝ)} := by
    ext ω; exact hrpow_iff hx (X ω).val_nonneg
  have heqF : {u : ℝ≥0 | x < (u : ℝ) ^ β} = {u : ℝ≥0 | x ^ (1 / β) < (u : ℝ)} := by
    ext u; exact hrpow_iff hx u.val_nonneg
  have heqFeq : F.equilibriumExcessLaw {t : ℝ | x < t ^ β} =
      F.equilibriumExcessLaw (Set.Ioi (x ^ (1 / β))) := by
    refine measure_congr ?_
    filter_upwards [ae_pos_equilibriumExcessLaw F] with t ht
    exact hrpow_iff hx ht.le
  rw [heqP, heqF, heqFeq]
  exact htail (x ^ (1 / β)) (Real.rpow_nonneg hx.le _)

end TailDominanceTransfers

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 3. Delayed Nonexplosion and Equilibrium Initialization -/

section DelayedRenewal

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Delayed renewal processes with arbitrary nonnegative initial delay $T_0 \ge 0$ and nondegenerate
i.i.d. increments $(T_{i+1})_{i \ge 0}$ satisfy $\lim_{n\to\infty} \mathrm{arrival}\,T\,n = \infty$
almost surely. -/
theorem ae_tendsto_arrival_atTop_delayed {T : ℕ → Ω → ℝ≥0}
    (hindep : iIndepFun (fun i ↦ T (i + 1)) P)
    (hid : ∀ i, IdentDistrib (T (i + 1)) (T 1) P P)
    (hzero : P {ω | T 1 ω = 0} < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
  have hle : ∀ n : ℕ, arrival (fun i ↦ T (i + 1)) n ω ≤ arrival T (n + 1) ω := fun n ↦ by
    rw [arrival_def, arrival_def, Finset.sum_range_succ']
    exact le_self_add
  have hdiv : Tendsto (fun n ↦ arrival T (n + 1) ω) atTop atTop :=
    tendsto_atTop_mono hle hω
  exact (tendsto_add_atTop_iff_nat 1).mp hdiv

/-- For a delayed renewal process with nondegenerate i.i.d. increments, `renewalCount T t` is
almost surely finite simultaneously for all `t : ℝ≥0`. -/
theorem ae_renewalCount_lt_top_delayed {T : ℕ → Ω → ℝ≥0}
    (hindep : iIndepFun (fun i ↦ T (i + 1)) P)
    (hid : ∀ i, IdentDistrib (T (i + 1)) (T 1) P P)
    (hzero : P {ω | T 1 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, renewalCount T t ω < ⊤ := by
  filter_upwards [ae_tendsto_arrival_atTop_delayed hindep hid hzero] with ω hω t
  exact tendsto_arrival_atTop_iff.mp hω t

/-- If the initial delay `T 0` has an equilibrium excess law, then `T 0 > 0` a.s. and
`renewalCountNat T 0 = 0` a.s. -/
theorem ae_renewalCountNat_zero_of_equilibrium {T : ℕ → Ω → ℝ≥0} {F : Measure ℝ≥0}
    (h0 : HasLaw (fun ω ↦ (T 0 ω : ℝ)) F.equilibriumExcessLaw P) :
    ∀ᵐ ω ∂P, 0 < T 0 ω ∧ renewalCountNat T 0 ω = 0 := by
  have hpos : ∀ᵐ ω ∂P, 0 < (T 0 ω : ℝ) := by
    refine (h0.ae_iff measurableSet_Ioi.mem).mpr ?_
    change F.equilibriumExcessLaw {t : ℝ | t ∉ Set.Ioi 0} = 0
    rw [show {t : ℝ | t ∉ Set.Ioi 0} = Set.Iic 0 by ext; simp,
      Measure.equilibriumExcessLaw_Iic_zero]
  filter_upwards [hpos] with ω hω
  have ht0 : (0 : ℝ≥0) < T 0 ω := hω
  refine ⟨ht0, ?_⟩
  by_cases hlim : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · refine (renewalCountNat_eq_iff hlim).mpr ⟨by simp, ?_⟩
    simpa [arrival_def, Finset.sum_range_one] using ht0
  · exact renewalCountNat_eq_zero_of_not_tendsto T hlim 0

/-! ### 4. Finite-Horizon Deterministic Counting Supremum Reductions -/

/-- Deterministic finite-horizon upper deviation reduction for `renewalCountNat`: on a nonexplosive
path, if $N(s) - \lambda s \ge a > 0$ at some $s \in [0, T]$, then
$\max_{1 \le i \le N} (i - \lambda \tau_i) \ge a$ with $N = \lceil \lambda T + a \rceil \ge 1$. -/
theorem exists_le_arrival_sub_of_count_sub_ge {T : ℕ → ℝ≥0} {lam : ℝ} {t_max a : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t_max) (ha : 0 < a)
    (hlim : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ t_max)
    (hcount : a ≤ (renewalCountNat (fun n _ ↦ T n) s () : ℝ) - lam * (s : ℝ)) :
    1 ≤ ⌈lam * t_max + a⌉₊ ∧
      ∃ i ∈ Finset.Icc 1 ⌈lam * t_max + a⌉₊,
        a ≤ (i : ℝ) - lam * (∑ j ∈ Finset.range i, (T j : ℝ)) := by
  have hN_pos : 1 ≤ ⌈lam * t_max + a⌉₊ :=
    Nat.one_le_ceil_iff.mpr (by nlinarith)
  refine ⟨hN_pos, ?_⟩
  set k : ℕ := renewalCountNat (fun n _ ↦ T n) s ()
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq, Nat.cast_zero] at hcount
    have hmul : 0 ≤ lam * (s : ℝ) := mul_nonneg hlam s.val_nonneg
    linarith
  have hlim' : Tendsto (fun n ↦ arrival (fun n (_ : Unit) ↦ T n) n ()) atTop atTop := by
    simpa only [arrival_def] using hlim
  have hk_arr : (∑ j ∈ Finset.range k, (T j : ℝ)) ≤ (s : ℝ) := by
    have hle := arrival_renewalCountNat_le (T := fun n _ ↦ T n) (ω := ()) hlim' s
    rw [arrival_def] at hle
    exact_mod_cast hle
  set N : ℕ := ⌈lam * t_max + a⌉₊
  by_cases hkN : k ≤ N
  · refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hkN⟩, ?_⟩
    have h1 : lam * (∑ j ∈ Finset.range k, (T j : ℝ)) ≤ lam * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hk_arr hlam
    linarith
  · push Not at hkN
    refine ⟨N, Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩, ?_⟩
    have hN_le_k : N ≤ k := hkN.le
    have harr_N : (∑ j ∈ Finset.range N, (T j : ℝ)) ≤ (s : ℝ) := by
      have hmono : ∑ j ∈ Finset.range N, T j ≤ ∑ j ∈ Finset.range k, T j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hN_le_k)
      exact (show (∑ j ∈ Finset.range N, (T j : ℝ)) ≤ ∑ j ∈ Finset.range k, (T j : ℝ) by
        exact_mod_cast hmono).trans hk_arr
    have hN_ge : lam * t_max + a ≤ (N : ℝ) := Nat.le_ceil _
    nlinarith

/-- Deterministic finite-horizon lower deviation reduction for `renewalCountNat`: on a nonexplosive
path, if $\lambda s - N(s) \ge a > 0$ at some $s \in [0, T]$, then
$\max_{1 \le i \le \lfloor \lambda T \rfloor + 1} (\lambda \tau_i - (i - 1)) > a$. -/
theorem exists_lt_sub_arrival_of_sub_count_ge {T : ℕ → ℝ≥0} {lam : ℝ} {t_max a : ℝ}
    (hlam : 0 ≤ lam) (ha : 0 < a)
    (hlim : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ t_max)
    (hcount : a ≤ lam * (s : ℝ) - (renewalCountNat (fun n _ ↦ T n) s () : ℝ)) :
    ∃ i ∈ Finset.Icc 1 (⌊lam * t_max⌋₊ + 1),
      a < lam * (∑ j ∈ Finset.range i, (T j : ℝ)) - ((i : ℝ) - 1) := by
  set k : ℕ := renewalCountNat (fun n _ ↦ T n) s ()
  have hk_lt : (k : ℝ) < lam * t_max := by
    have h2 : lam * (s : ℝ) ≤ lam * t_max := mul_le_mul_of_nonneg_left hs hlam
    linarith
  have hk_le_floor : k ≤ ⌊lam * t_max⌋₊ :=
    Nat.le_floor hk_lt.le
  have hlim' : Tendsto (fun n ↦ arrival (fun n (_ : Unit) ↦ T n) n ()) atTop atTop := by
    simpa only [arrival_def] using hlim
  have hlt_arr : (s : ℝ) < ∑ j ∈ Finset.range (k + 1), (T j : ℝ) := by
    have h := lt_arrival_renewalCountNat_succ (T := fun n _ ↦ T n) (ω := ()) hlim' s
    rw [arrival_def] at h
    exact_mod_cast h
  have hlam_pos : 0 < lam := by
    by_contra h0
    have hle0 : lam = 0 := le_antisymm (not_lt.mp h0) hlam
    rw [hle0, zero_mul] at hcount
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hmul : lam * (s : ℝ) < lam * (∑ j ∈ Finset.range (k + 1), (T j : ℝ)) :=
    mul_lt_mul_of_pos_left hlt_arr hlam_pos
  push_cast
  linarith

end DelayedRenewal

end ProbabilityTheory
