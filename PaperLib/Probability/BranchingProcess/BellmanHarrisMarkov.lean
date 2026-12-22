module

public import PaperLib.Probability.BranchingProcess.BellmanHarrisRenewal
public import PaperLib.Probability.BranchingProcess.Extinction
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-Time and Continuous-Time Markov Bellman–Harris Specializations

This module specializes the Bellman–Harris mean and probability generating function theory from
`PaperLib.Probability.BranchingProcess.BellmanHarrisRenewal` to deterministic unit lifetimes and
exponential lifetimes:

1. **Discrete-time Galton–Watson specialization**:
   under `μ = Measure.dirac 1`, integer times $n \in \mathbb{N}$ recover $(G_\nu)^{\circ n}(s)$
   (`ProbabilityTheory.bhPGF_dirac_one_natCast`), the descendant law
   `ProbabilityTheory.gwDescendantMeasure` (`ProbabilityTheory.hasLaw_bhPopSize_dirac_one`), and
   mean $m(\nu)^n$ (`ProbabilityTheory.bhMean_dirac_one_natCast`).
2. **Continuous-time Markov branching specialization (`μ = nnrealExpMeasure r`, `r > 0`)**:
   singleton nullity (`ProbabilityTheory.instNullSingletonClassNnrealExpMeasure`), exponential tail
   `ProbabilityTheory.measureReal_Ioi_nnrealExpMeasure`, Lebesgue reduction
   `ProbabilityTheory.integral_Iic_nnrealExpMeasure`, exponential growth
   $M(t) = e^{(m(\nu) - 1) r t}$ (`ProbabilityTheory.bhMean_nnrealExpMeasure`), time continuity
   `ProbabilityTheory.continuous_bhPGF_nnrealExpMeasure`, the backward Kolmogorov ODE
   $F_t'(s) = r (G_\nu(F_t(s)) - F_t(s))$
   (`ProbabilityTheory.hasDerivWithinAt_bhPGF_nnrealExpMeasure`
   and `ProbabilityTheory.hasDerivAt_bhPGF_nnrealExpMeasure`), the branching semigroup composition
   law (`ProbabilityTheory.bhPGF_nnrealExpMeasure_add`), and exact equality with
   `ProbabilityTheory.binaryGWRiccatiPGF` for at-most-binary offspring.

## Main declarations

- `ProbabilityTheory.bhPGF_dirac_one_natCast`, `ProbabilityTheory.hasLaw_bhPopSize_dirac_one`,
  `ProbabilityTheory.bhMean_dirac_one_natCast`.
- `ProbabilityTheory.instNullSingletonClassNnrealExpMeasure`,
  `ProbabilityTheory.measureReal_Ioi_nnrealExpMeasure`,
  `ProbabilityTheory.integral_Iic_nnrealExpMeasure`.
- `ProbabilityTheory.bhMean_nnrealExpMeasure`,
  `ProbabilityTheory.continuous_bhPGF_nnrealExpMeasure`,
  `ProbabilityTheory.hasDerivWithinAt_bhPGF_nnrealExpMeasure`,
  `ProbabilityTheory.hasDerivAt_bhPGF_nnrealExpMeasure`,
  `ProbabilityTheory.bhPGF_nnrealExpMeasure_add`,
  `ProbabilityTheory.bhPGF_binaryOffspringMeasure_nnrealExpMeasure`,
  `ProbabilityTheory.exists_markov_binary_bhTreeMeasure_witness`.

## References

* Jan Lukas Igelbrink, Jasper Ischebeck, *Ancestral reproductive bias in continuous time
  branching trees under various sampling schemes*, arXiv:2309.05998 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

open TauCeti.Probability

section DiscreteTime

/-- Discrete-time specialization (`μ = Measure.dirac 1`): at integer times `n : ℕ`,
`bhPGF ν (Measure.dirac 1) n s = (pgf id ν)^[n] s` for `|s| ≤ 1`. -/
theorem bhPGF_dirac_one_natCast (ν : Measure ℕ) [HasFiniteOffspringMean ν] (n : ℕ) {s : ℝ}
    (hs : |s| ≤ 1) :
    bhPGF ν (Measure.dirac 1) (n : ℝ≥0) s = (TauCeti.Probability.pgf id ν)^[n] s := by
  have h0 : offspringMean ν * (Measure.dirac (1 : ℝ≥0)).real {0} < 1 := by
    have hdir : (Measure.dirac (1 : ℝ≥0)) {0} = 0 := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
    simp [Measure.real, hdir]
  induction n with
  | zero =>
    rw [Nat.cast_zero, bhPGF_eq_renewal ν (Measure.dirac 1) h0 0 hs]
    have hIoi : (Measure.dirac (1 : ℝ≥0)).real (Ioi 0) = 1 := by
      simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi]
    have hIic : (Measure.dirac (1 : ℝ≥0)) (Iic (0 : ℝ≥0)) = 0 := by
      simp [Measure.dirac_apply' _ measurableSet_Iic]
    rw [hIoi, mul_one, setIntegral_measure_zero _ hIic, add_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [Nat.cast_succ, bhPGF_eq_renewal ν (Measure.dirac 1) h0 ((n : ℝ≥0) + 1) hs]
    have hIoi : (Measure.dirac (1 : ℝ≥0)) (Ioi ((n : ℝ≥0) + 1)) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ioi]
      have hnot : (1 : ℝ≥0) ∉ Ioi ((n : ℝ≥0) + 1) := by simp [Set.mem_Ioi]
      simp [hnot]
    have hIoi_real : (Measure.dirac (1 : ℝ≥0)).real (Ioi ((n : ℝ≥0) + 1)) = 0 := by
      simp [Measure.real, hIoi]
    have hIic : ∫ x in Iic ((n : ℝ≥0) + 1),
        TauCeti.Probability.pgf id ν (bhPGF ν (Measure.dirac 1) ((n : ℝ≥0) + 1 - x) s)
        ∂Measure.dirac 1 =
        TauCeti.Probability.pgf id ν (bhPGF ν (Measure.dirac 1) (n : ℝ≥0) s) := by
      have hmem : (1 : ℝ≥0) ∈ Iic ((n : ℝ≥0) + 1) := by simp
      rw [← integral_indicator measurableSet_Iic, integral_dirac,
        Set.indicator_of_mem hmem, add_tsub_cancel_right]
    rw [hIoi_real, mul_zero, zero_add, hIic, ih, Function.iterate_succ_apply']

/-- At integer times `n : ℕ`, the discrete-time Bellman–Harris population `bhPopSize · n` under
`Measure.dirac 1` has law `ProbabilityTheory.gwDescendantMeasure ν n`. -/
theorem hasLaw_bhPopSize_dirac_one (ν : Measure ℕ) [HasFiniteOffspringMean ν] (n : ℕ) :
    HasLaw (fun ω ↦ bhPopSize ω (n : ℝ≥0)) (gwDescendantMeasure ν n)
      (bhTreeMeasure ν (Measure.dirac 1)) := by
  refine ⟨(measurable_bhPopSize (n : ℝ≥0)).aemeasurable, measure_eq_of_pgf_eqOn fun s hs ↦ ?_⟩
  rw [pgf_map (measurable_bhPopSize (n : ℝ≥0)).aemeasurable s, ← bhPGF_def,
    bhPGF_dirac_one_natCast ν n (abs_le.mpr ⟨hs.1.le, hs.2.le⟩),
    pgf_gwDescendantMeasure ν n (Ioo_subset_Icc_self hs)]

/-- Discrete-time Bellman–Harris mean at integer times:
`bhMean ν (Measure.dirac 1) n = (offspringMean ν) ^ n`. -/
theorem bhMean_dirac_one_natCast (ν : Measure ℕ) [HasFiniteOffspringMean ν] (n : ℕ) :
    bhMean ν (Measure.dirac 1) (n : ℝ≥0) = (offspringMean ν) ^ n := by
  have hlaw := hasLaw_bhPopSize_dirac_one ν n
  rw [bhMean_def, ← integral_map hlaw.aemeasurable (by fun_prop), hlaw.map_eq,
    ← offspringMean_def, offspringMean_gwDescendantMeasure]

end DiscreteTime

section ContinuousTimeMarkov

/-- For every rate `r`, `nnrealExpMeasure r` assigns measure zero to singletons on `ℝ≥0`. -/
instance instNullSingletonClassNnrealExpMeasure (r : ℝ) :
    NullSingletonClass (nnrealExpMeasure r) where
  measure_singleton x := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(x : ℝ)} = {x} := by ext y; simp
    rw [← hpre, ← Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton (x : ℝ)),
      nnrealExpMeasure_map_coe r]
    exact measure_singleton (x : ℝ)

/-- Tail probability of `nnrealExpMeasure r`:
`(nnrealExpMeasure r).real (Ioi t) = Real.exp (-r * (t : ℝ))` for `r > 0`. -/
theorem measureReal_Ioi_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    (nnrealExpMeasure r).real (Ioi t) = Real.exp (-r * (t : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi (t : ℝ) = Ioi t := by ext y; simp
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  rw [← hpre, ← map_measureReal_apply measurable_coe_nnreal_real measurableSet_Ioi,
    nnrealExpMeasure_map_coe r, measureReal_Ioi_expMeasure hr (t : ℝ)]
  simp [t.coe_nonneg]

/-- Evaluation of set integral over `Iic t` against `nnrealExpMeasure r` (`r > 0`) as an
ordinary interval integral over `[0, (t : ℝ)]`. -/
theorem integral_Iic_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (t : ℝ≥0) {f : ℝ≥0 → ℝ}
    (hf : Measurable f) :
    ∫ x in Iic t, f x ∂nnrealExpMeasure r =
      ∫ y in (0 : ℝ)..(t : ℝ), (r * Real.exp (-r * y)) * f y.toNNReal := by
  have hmap : ∫ x in Iic t, f x ∂nnrealExpMeasure r =
      ∫ y : ℝ, (Iic t).indicator f y.toNNReal ∂expMeasure r := by
    rw [← integral_indicator measurableSet_Iic, nnrealExpMeasure_def,
      integral_map measurable_real_toNNReal.aemeasurable
        (hf.indicator measurableSet_Iic).aestronglyMeasurable]
  rw [hmap, integral_expMeasure_eq_integral_Ioi hr]
  simp only [smul_eq_mul]
  have hcon : Set.EqOn
      (fun y : ℝ ↦ (r * Real.exp (-(r * y))) * (Iic t).indicator f y.toNNReal)
      (fun y : ℝ ↦ (Iic (t : ℝ)).indicator
        (fun y ↦ (r * Real.exp (-r * y)) * f y.toNNReal) y) (Ioi (0 : ℝ)) := by
    intro y hy
    by_cases hyt : y ≤ (t : ℝ)
    · have hy_nn : y.toNNReal ∈ Iic t := Real.toNNReal_le_iff_le_coe.mpr hyt
      simp [Set.mem_Iic.mpr hyt, hy_nn, neg_mul]
    · have hy_nn : y.toNNReal ∉ Iic t := fun h ↦ hyt (Real.toNNReal_le_iff_le_coe.mp h)
      simp [Set.mem_Iic, hyt, hy_nn]
  rw [setIntegral_congr_fun measurableSet_Ioi hcon, setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le t.coe_nonneg]

/-- Continuous-time Markov Bellman–Harris mean (`μ = nnrealExpMeasure r`, `r > 0`):
`bhMean ν (nnrealExpMeasure r) t = Real.exp ((offspringMean ν - 1) * r * t)`. -/
theorem bhMean_nnrealExpMeasure (ν : Measure ℕ) [HasFiniteOffspringMean ν] {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) :
    bhMean ν (nnrealExpMeasure r) t = Real.exp ((offspringMean ν - 1) * r * (t : ℝ)) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  let f : ℝ≥0 → ℝ := fun u ↦ Real.exp ((offspringMean ν - 1) * r * (u : ℝ))
  have hf_meas : Measurable f :=
    ((measurable_const.mul measurable_coe_nnreal_real)).exp
  have hf_bdd : ∀ T, ∃ C, ∀ u ≤ T, |f u| ≤ C := fun T ↦
    ⟨Real.exp (|offspringMean ν - 1| * r * (T : ℝ)), fun u hu ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (offspringMean ν - 1) * r * (u : ℝ) ≤ |offspringMean ν - 1| * r * (u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le) u.coe_nonneg
      exact h1.trans (mul_le_mul_of_nonneg_left hu
        (mul_nonneg (abs_nonneg _) hr.le))⟩
  refine (eq_bhMean_of_renewalEq ν (nnrealExpMeasure r) h0 hf_meas hf_bdd (fun u ↦ ?_) t).symm
  rw [measureReal_Ioi_nnrealExpMeasure hr u, renewalConv_def,
    integral_Iic_nnrealExpMeasure hr u (f := fun s ↦ f (u - s))
      (hf_meas.comp (measurable_const.sub measurable_id))]
  rcases eq_or_lt_of_le (offspringMean_nonneg ν) with hm0 | hm_pos
  · simp [f, ← hm0]
  · have hcon : EqOn (fun y : ℝ ↦ r * Real.exp (-r * y) * f (u - y.toNNReal))
        (fun y : ℝ ↦ (r * Real.exp ((offspringMean ν - 1) * r * (u : ℝ))) *
          Real.exp (-(offspringMean ν * r) * y)) (Ioc (0 : ℝ) (u : ℝ)) := fun y hy ↦ by
      have hsub : ((u - y.toNNReal : ℝ≥0) : ℝ) = (u : ℝ) - y := by
        rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hy.2),
          Real.coe_toNNReal y hy.1.le]
      dsimp [f]
      rw [hsub, mul_assoc, ← Real.exp_add]
      have harg : -r * y + (offspringMean ν - 1) * r * (u - y) =
          (offspringMean ν - 1) * r * (u : ℝ) + -(offspringMean ν * r) * y := by ring
      rw [harg, Real.exp_add]
      ring
    have hint_eq : ∫ y in (0 : ℝ)..(u : ℝ), r * Real.exp (-r * y) * f (u - y.toNNReal) =
        (r * Real.exp ((offspringMean ν - 1) * r * (u : ℝ))) *
          ∫ y in (0 : ℝ)..(u : ℝ), Real.exp (-(offspringMean ν * r) * y) := by
      rw [intervalIntegral.integral_of_le u.coe_nonneg,
        intervalIntegral.integral_of_le u.coe_nonneg,
        setIntegral_congr_fun measurableSet_Ioc hcon, integral_const_mul]
    have hftc : ∫ y in (0 : ℝ)..(u : ℝ), Real.exp (-(offspringMean ν * r) * y) =
        (1 - Real.exp (-(offspringMean ν * r) * (u : ℝ))) / (offspringMean ν * r) := by
      have hmr : offspringMean ν * r ≠ 0 := (mul_pos hm_pos hr).ne'
      have hderiv : ∀ y ∈ uIcc (0 : ℝ) (u : ℝ),
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-(offspringMean ν * r) * x) / (offspringMean ν * r))
            (Real.exp (-(offspringMean ν * r) * y)) y := fun y _ ↦ by
        convert ((((hasDerivAt_id' y).const_mul (-(offspringMean ν * r))).exp).neg).div_const
          (offspringMean ν * r) using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [mul_zero, Real.exp_zero]
      ring
    rw [hint_eq, hftc]
    have hmr : offspringMean ν * r ≠ 0 := (mul_pos hm_pos hr).ne'
    have hexp_sum : Real.exp ((offspringMean ν - 1) * r * (u : ℝ)) *
        Real.exp (-(offspringMean ν * r) * (u : ℝ)) = Real.exp (-r * (u : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    dsimp [f]
    symm
    calc Real.exp (-r * (u : ℝ)) + offspringMean ν *
          (r * Real.exp ((offspringMean ν - 1) * r * (u : ℝ)) *
            ((1 - Real.exp (-(offspringMean ν * r) * (u : ℝ))) / (offspringMean ν * r)))
        = Real.exp (-r * (u : ℝ)) + (Real.exp ((offspringMean ν - 1) * r * (u : ℝ)) -
            Real.exp ((offspringMean ν - 1) * r * (u : ℝ)) *
              Real.exp (-(offspringMean ν * r) * (u : ℝ))) := by
          field_simp [hmr]
      _ = Real.exp ((offspringMean ν - 1) * r * (u : ℝ)) := by rw [hexp_sum]; ring

private lemma bhPGF_real_integral_identity (ν : Measure ℕ) [HasFiniteOffspringMean ν] {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : |s| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    bhPGF ν (nnrealExpMeasure r) t.toNNReal s =
      Real.exp (-r * t) * (s + r * ∫ u in (0 : ℝ)..t,
        Real.exp (r * u) * TauCeti.Probability.pgf id ν
          (bhPGF ν (nnrealExpMeasure r) u.toNNReal s)) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  let F : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  have hPGF_m : Measurable fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν
      (bhPGF ν (nnrealExpMeasure r) (t.toNNReal - x) s) :=
    (continuousOn_pgf ν).domRestrict.measurable.comp
      (((measurable_bhPGF ν (nnrealExpMeasure r) s).comp
        (measurable_const.sub measurable_id)).codRestrict
          fun x ↦ abs_le.mp (abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hs))
  rw [bhPGF_eq_renewal ν (nnrealExpMeasure r) h0 t.toNNReal hs,
    measureReal_Ioi_nnrealExpMeasure hr t.toNNReal,
    integral_Iic_nnrealExpMeasure hr t.toNNReal hPGF_m]
  simp_rw [Real.coe_toNNReal t ht]
  have hcon : EqOn (fun y : ℝ ↦
      r * Real.exp (-r * y) * TauCeti.Probability.pgf id ν
        (bhPGF ν (nnrealExpMeasure r) (t.toNNReal - y.toNNReal) s))
      (fun y : ℝ ↦ r * Real.exp (-r * y) * TauCeti.Probability.pgf id ν (F (t - y)))
      (Ioc (0 : ℝ) t) := fun y hy ↦ by
    have hnn_eq : t.toNNReal - y.toNNReal = (t - y).toNNReal := by
      apply NNReal.coe_injective
      have hle : y.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hy.2
      rw [NNReal.coe_sub hle, Real.coe_toNNReal t ht, Real.coe_toNNReal y hy.1.le,
        Real.coe_toNNReal (t - y) (sub_nonneg.mpr hy.2)]
    simp only [F, hnn_eq]
  have hsub_int : ∫ x in (0 : ℝ)..t,
        r * Real.exp (-r * x) * TauCeti.Probability.pgf id ν (F (t - x)) =
      ∫ u in (0 : ℝ)..t,
        r * Real.exp (-r * (t - u)) * TauCeti.Probability.pgf id ν (F u) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ r * Real.exp (-r * (t - u)) * TauCeti.Probability.pgf id ν (F u)) t
      (a := (0 : ℝ)) (b := t)
    simpa only [sub_sub_cancel, sub_self, sub_zero] using hcomp
  rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc hcon,
    ← intervalIntegral.integral_of_le ht, hsub_int]
  have hpull : (fun u : ℝ ↦ r * Real.exp (-r * (t - u)) * TauCeti.Probability.pgf id ν (F u)) =
      fun u ↦ (Real.exp (-r * t) * r) * (Real.exp (r * u) * TauCeti.Probability.pgf id ν (F u)) :=
    funext fun u ↦ by
      have hexp : Real.exp (-r * (t - u)) = Real.exp (-r * t) * Real.exp (r * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
  rw [hpull, intervalIntegral.integral_const_mul]
  dsimp [F]
  ring

/-- For exponential lifetimes `nnrealExpMeasure r` (`r > 0`) and `|s| ≤ 1`,
`t ↦ bhPGF ν (nnrealExpMeasure r) t.toNNReal s` is globally continuous on `ℝ`. -/
theorem continuous_bhPGF_nnrealExpMeasure (ν : Measure ℕ) [HasFiniteOffspringMean ν] {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : |s| ≤ 1) :
    Continuous (fun t : ℝ ↦ bhPGF ν (nnrealExpMeasure r) t.toNNReal s) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let F : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  let φ : ℝ → ℝ := fun u ↦ Real.exp (r * u) * TauCeti.Probability.pgf id ν (F u)
  have hF_meas : Measurable F :=
    (measurable_bhPGF ν (nnrealExpMeasure r) s).comp measurable_real_toNNReal
  have hφ_meas : Measurable φ :=
    ((measurable_const.mul measurable_id).exp).mul
      ((continuousOn_pgf ν).domRestrict.measurable.comp
        (hF_meas.codRestrict
          fun u ↦ abs_le.mp (abs_bhPGF_le_one ν (nnrealExpMeasure r) u.toNNReal hs)))
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦ by
    let M : ℝ := Real.exp (r * max |a| |b|)
    have hbdd : ∀ u ∈ uIcc a b, ‖φ u‖ ≤ M := fun u hu ↦ by
      have hu_abs : |u| ≤ max |a| |b| := by
        rcases le_total a b with hab | hba
        · rw [uIcc_of_le hab] at hu
          exact abs_le.mpr ⟨(neg_le_neg (le_sup_left : |a| ≤ max |a| |b|)).trans
            (neg_abs_le a |>.trans hu.1), hu.2.trans (le_abs_self b |>.trans le_sup_right)⟩
        · rw [uIcc_of_ge hba] at hu
          exact abs_le.mpr ⟨(neg_le_neg (le_sup_right : |b| ≤ max |a| |b|)).trans
            (neg_abs_le b |>.trans hu.1), hu.2.trans (le_abs_self a |>.trans le_sup_left)⟩
      have hpgf_abs : |TauCeti.Probability.pgf id ν (F u)| ≤ 1 :=
        abs_pgf_le_one ν (abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hs)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (r * u) * |TauCeti.Probability.pgf id ν (F u)|
          ≤ Real.exp (r * u) * 1 := by gcongr
        _ = Real.exp (r * u) := mul_one _
        _ ≤ Real.exp (r * max |a| |b|) := by
            gcongr; exact (le_abs_self u).trans hu_abs
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
      hφ_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    exact hbdd u (uIoc_subset_uIcc hu)
  have hcont_int : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, φ u) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := Real.exp (r * (|t₀| + 1))
    have hM_pos : 0 < M := Real.exp_pos _
    refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (mul_pos two_pos hM_pos)), ?_⟩
    intro t ht
    have ht_lt1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have hsub : (∫ u in (0 : ℝ)..t, φ u) - ∫ u in (0 : ℝ)..t₀, φ u = ∫ u in t₀..t, φ u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 t₀) (hφ_int t₀ t)]
      ring
    rw [Real.dist_eq, hsub]
    have hle_M : ∀ u ∈ uIcc t₀ t, ‖φ u‖ ≤ M := fun u hu ↦ by
      have hu_le : u ≤ |t₀| + 1 := by
        have ht_le : t ≤ |t₀| + 1 := by linarith [(abs_lt.mp ht_lt1).2, le_abs_self t₀]
        have ht0_le : t₀ ≤ |t₀| + 1 := by linarith [le_abs_self t₀]
        rcases le_total t₀ t with h | h
        · rw [uIcc_of_le h] at hu; exact hu.2.trans ht_le
        · rw [uIcc_of_ge h] at hu; exact hu.2.trans ht0_le
      have hpgf_abs : |TauCeti.Probability.pgf id ν (F u)| ≤ 1 :=
        abs_pgf_le_one ν (abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hs)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hpgf_abs).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le hr.le))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
      fun u hu ↦ hle_M u (uIoc_subset_uIcc hu)
    rw [Real.norm_eq_abs] at hnorm
    have hlt_eps : M * |t - t₀| < ε := by
      have h1 : |t - t₀| < ε / (2 * M) := lt_of_lt_of_le ht (min_le_right _ _)
      calc M * |t - t₀| < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left h1 hM_pos
        _ = ε / 2 := by field_simp [hM_pos.ne']
        _ < ε := half_lt_self hε
    exact hnorm.trans_lt hlt_eps
  let H : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * (s + r * ∫ u in (0 : ℝ)..t, φ u)
  have hH_cont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_const.mul hcont_int))
  have hF_Ici : ContinuousOn F (Ici 0) :=
    hH_cont.continuousOn.congr fun t ht ↦ bhPGF_real_integral_identity ν hr hs ht
  have hF_Iic : ContinuousOn F (Iic 0) :=
    (continuousOn_const :
        ContinuousOn (fun _ : ℝ ↦ bhPGF ν (nnrealExpMeasure r) 0 s) (Iic 0)).congr
      fun t ht ↦ by simp [F, Real.toNNReal_of_nonpos ht]
  exact continuousOn_univ.mp <|
    (Iic_union_Ici (a := (0 : ℝ))).symm ▸ hF_Iic.union_of_isClosed hF_Ici isClosed_Iic isClosed_Ici

/-- Backward Kolmogorov differential equation for Markov Bellman–Harris processes
(`μ = nnrealExpMeasure r`, `r > 0`) on `Ici 0`:
`d/dt F_t(s) = r * (pgf id ν (F_t(s)) - F_t(s))`. -/
theorem hasDerivWithinAt_bhPGF_nnrealExpMeasure (ν : Measure ℕ) [HasFiniteOffspringMean ν]
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : |s| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s)
      (r * (TauCeti.Probability.pgf id ν (bhPGF ν (nnrealExpMeasure r) t.toNNReal s) -
        bhPGF ν (nnrealExpMeasure r) t.toNNReal s)) (Ici 0) t := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let F : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  let φ : ℝ → ℝ := fun u ↦ Real.exp (r * u) * TauCeti.Probability.pgf id ν (F u)
  have hF_cont : Continuous F := continuous_bhPGF_nnrealExpMeasure ν hr hs
  have hφ_cont : Continuous φ := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    exact (continuousOn_pgf ν).comp_continuous hF_cont
      fun u ↦ abs_le.mp (abs_bhPGF_le_one ν (nnrealExpMeasure r) u.toNNReal hs)
  let H : ℝ → ℝ := fun u ↦ Real.exp (-r * u) * (s + r * ∫ x in (0 : ℝ)..u, φ x)
  have hd_int : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, φ x) (φ t) t :=
    (hφ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd_H : HasDerivAt H
      (r * (TauCeti.Probability.pgf id ν (F t) - H t)) t := by
    have hprod := (((hasDerivAt_id' t).const_mul (-r)).exp).mul
      ((hd_int.const_mul r).const_add s)
    refine hprod.congr_deriv ?_
    dsimp [H]
    have hexp : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-r * t) * (-r * 1) * (s + r * ∫ x in (0 : ℝ)..t, φ x) +
          Real.exp (-r * t) * (r * φ t)
        = r * (Real.exp (-r * t) * Real.exp (r * t)) * TauCeti.Probability.pgf id ν (F t) -
            r * (Real.exp (-r * t) * (s + r * ∫ x in (0 : ℝ)..t, φ x)) := by
          dsimp [φ]; ring
      _ = r * (TauCeti.Probability.pgf id ν (F t) -
            Real.exp (-r * t) * (s + r * ∫ x in (0 : ℝ)..t, φ x)) := by
          rw [hexp]; ring
  have heq_H : ∀ u : ℝ, 0 ≤ u → F u = H u := fun u hu ↦ bhPGF_real_integral_identity ν hr hs hu
  rw [← heq_H t ht] at hd_H
  exact hd_H.hasDerivWithinAt.congr (fun u hu ↦ heq_H u hu) (heq_H t ht)

/-- Two-sided backward Kolmogorov derivative for Markov Bellman–Harris processes at `t > 0`. -/
theorem hasDerivAt_bhPGF_nnrealExpMeasure (ν : Measure ℕ) [HasFiniteOffspringMean ν]
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : |s| ≤ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s)
      (r * (TauCeti.Probability.pgf id ν (bhPGF ν (nnrealExpMeasure r) t.toNNReal s) -
        bhPGF ν (nnrealExpMeasure r) t.toNNReal s)) t :=
  (hasDerivWithinAt_bhPGF_nnrealExpMeasure ν hr hs ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma ode_eqOn_Icc_of_hasDerivWithinAt {T K : ℝ} (hT : 0 ≤ T)
    {f g f' g' : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt f (f' t) (Ioo 0 T) t)
    (hg' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt g (g' t) (Ioo 0 T) t)
    (hlip : ∀ t ∈ Ioo 0 T, |f' t - g' t| ≤ K * |f t - g t|) (h0 : f 0 = g 0) :
    EqOn f g (Icc 0 T) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) * (f t - g t) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hf_cont.sub hg_cont).pow 2)
  have hE_deriv : ∀ t ∈ interior (Icc 0 T),
      HasDerivWithinAt E
        (Real.exp (-2 * K * t) * (2 * (f t - g t) * (f' t - g' t) - 2 * K * (f t - g t) ^ 2))
        (interior (Icc 0 T)) t := fun t ht ↦ by
    rw [interior_Icc] at ht ⊢
    have hd_exp : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-2 * K * x))
        ((-2 * K) * Real.exp (-2 * K * t)) (Ioo 0 T) t :=
      (((hasDerivAt_id' t).const_mul (-2 * K)).exp).hasDerivWithinAt.congr_deriv (by ring)
    have hd_diff : HasDerivWithinAt (fun x ↦ f x - g x) (f' t - g' t) (Ioo 0 T) t :=
      (hf' t ht).sub (hg' t ht)
    have hd_sq : HasDerivWithinAt (fun x ↦ (f x - g x) ^ 2)
        (2 * (f t - g t) * (f' t - g' t)) (Ioo 0 T) t :=
      (hd_diff.pow 2).congr_deriv (by ring)
    exact (hd_exp.mul hd_sq).congr_deriv (by ring)
  have hE_nonpos : ∀ t ∈ interior (Icc 0 T),
      Real.exp (-2 * K * t) * (2 * (f t - g t) * (f' t - g' t) - 2 * K * (f t - g t) ^ 2) ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1 : 2 * (f t - g t) * (f' t - g' t) ≤ 2 * |f t - g t| * |f' t - g' t| := by
      calc 2 * (f t - g t) * (f' t - g' t)
          ≤ |2 * (f t - g t) * (f' t - g' t)| := le_abs_self _
        _ = 2 * |f t - g t| * |f' t - g' t| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have h2 : 2 * |f t - g t| * |f' t - g' t| ≤ 2 * K * (f t - g t) ^ 2 := by
      calc 2 * |f t - g t| * |f' t - g' t|
          ≤ 2 * |f t - g t| * (K * |f t - g t|) :=
            mul_le_mul_of_nonneg_left (hlip t ht) (mul_nonneg two_pos.le (abs_nonneg _))
        _ = 2 * K * (f t - g t) ^ 2 := by rw [← sq_abs (f t - g t)]; ring
    linarith
  have hanti : AntitoneOn E (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont hE_deriv hE_nonpos
  intro t ht
  have hE_le : E t ≤ E 0 := hanti (left_mem_Icc.mpr hT) ht ht.1
  have hE0 : E 0 = 0 := by simp [E, h0]
  rw [hE0] at hE_le
  have hsq : (f t - g t) ^ 2 ≤ 0 :=
    (mul_nonpos_iff.mp hE_le).elim (fun ⟨_, h⟩ ↦ h)
      (fun ⟨h, _⟩ ↦ absurd h (Real.exp_pos _).not_ge)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Continuous-time Markov branching semigroup composition law (`μ = nnrealExpMeasure r`, `r > 0`):
`bhPGF ν (nnrealExpMeasure r) (t₁ + t₂) s =`
`bhPGF ν (nnrealExpMeasure r) t₁ (bhPGF ν (nnrealExpMeasure r) t₂ s)`. -/
theorem bhPGF_nnrealExpMeasure_add (ν : Measure ℕ) [HasFiniteOffspringMean ν] {r : ℝ}
    (hr : 0 < r) (t₁ t₂ : ℝ≥0) {s : ℝ} (hs : |s| ≤ 1) :
    bhPGF ν (nnrealExpMeasure r) (t₁ + t₂) s =
      bhPGF ν (nnrealExpMeasure r) t₁ (bhPGF ν (nnrealExpMeasure r) t₂ s) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let s₂ := bhPGF ν (nnrealExpMeasure r) t₂ s
  have hs₂ : |s₂| ≤ 1 := abs_bhPGF_le_one ν (nnrealExpMeasure r) t₂ hs
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) (u + (t₂ : ℝ)).toNNReal s
  let g : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s₂
  have hf_cont : Continuous f :=
    (continuous_bhPGF_nnrealExpMeasure ν hr hs).comp (continuous_id.add continuous_const)
  have hg_cont : Continuous g := continuous_bhPGF_nnrealExpMeasure ν hr hs₂
  have hf' : ∀ u ∈ Ioo 0 (t₁ : ℝ),
      HasDerivWithinAt f (r * (TauCeti.Probability.pgf id ν (f u) - f u)) (Ioo 0 (t₁ : ℝ)) u :=
    fun u hu ↦ by
      have hu2 : 0 < u + (t₂ : ℝ) := add_pos_of_pos_of_nonneg hu.1 t₂.coe_nonneg
      have hda := (hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs hu2).comp u
        ((hasDerivAt_id' u).add_const (t₂ : ℝ))
      simpa only [Function.comp_def, id_eq, f, one_mul, mul_one] using hda.hasDerivWithinAt
  have hg' : ∀ u ∈ Ioo 0 (t₁ : ℝ),
      HasDerivWithinAt g (r * (TauCeti.Probability.pgf id ν (g u) - g u)) (Ioo 0 (t₁ : ℝ)) u :=
    fun u hu ↦ (hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs₂ hu.1).hasDerivWithinAt
  have h0 : f 0 = g 0 := by
    have hμ0 : (nnrealExpMeasure r) {0} = 0 := measure_singleton 0
    have h0_g : g 0 = s₂ := by
      simpa [g] using bhPGF_zero_of_null_zero ν (nnrealExpMeasure r) hμ0 hs₂
    simp only [f, zero_add, Real.toNNReal_coe, h0_g, s₂]
  have hlip : ∀ u ∈ Ioo 0 (t₁ : ℝ),
      |r * (TauCeti.Probability.pgf id ν (f u) - f u) -
        r * (TauCeti.Probability.pgf id ν (g u) - g u)| ≤
        (r * (offspringMean ν + 1)) * |f u - g u| := fun u _ ↦ by
    have hf_le : |f u| ≤ 1 := abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hs
    have hg_le : |g u| ≤ 1 := abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hs₂
    have hdiff : r * (TauCeti.Probability.pgf id ν (f u) - f u) -
        r * (TauCeti.Probability.pgf id ν (g u) - g u) =
        r * ((TauCeti.Probability.pgf id ν (f u) - TauCeti.Probability.pgf id ν (g u)) -
          (f u - g u)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hr]
    calc r * |(TauCeti.Probability.pgf id ν (f u) - TauCeti.Probability.pgf id ν (g u)) -
          (f u - g u)|
        ≤ r * (|TauCeti.Probability.pgf id ν (f u) - TauCeti.Probability.pgf id ν (g u)| +
            |f u - g u|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hr.le
      _ ≤ r * (offspringMean ν * |f u - g u| + |f u - g u|) := by
          gcongr; exact abs_pgf_sub_pgf_le ν hf_le hg_le
      _ = r * (offspringMean ν + 1) * |f u - g u| := by ring
  have heq := ode_eqOn_Icc_of_hasDerivWithinAt (t₁.coe_nonneg)
    hf_cont.continuousOn hg_cont.continuousOn hf' hg' hlip h0
    (right_mem_Icc.mpr t₁.coe_nonneg)
  simpa only [f, g, ← NNReal.coe_add, Real.toNNReal_coe] using heq

/-- Closed-form Riccati evaluation for continuous-time binary Bellman–Harris trees:
for `p₀ + p₁ + p₂ = 1` with `p₀, p₁, p₂ ≥ 0`, `r > 0`, and `s ∈ [0, 1]`,
`bhPGF (binaryOffspringMeasure p₀ p₁ p₂) (nnrealExpMeasure r) t s =`
`binaryGWRiccatiPGF (r * p₀) (r * p₂) t s`. -/
theorem bhPGF_binaryOffspringMeasure_nnrealExpMeasure {p₀ p₁ p₂ r : ℝ} (hp₀ : 0 ≤ p₀)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1) (hr : 0 < r) (t : ℝ≥0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    bhPGF (binaryOffspringMeasure p₀ p₁ p₂) (nnrealExpMeasure r) t s =
      binaryGWRiccatiPGF (r * p₀) (r * p₂) (t : ℝ) s := by
  have hν_prob := isProbabilityMeasure_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  have hν_mean := hasFiniteOffspringMean_binaryOffspringMeasure hp₀ hp₁ hp₂ hsum
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  let ν := binaryOffspringMeasure p₀ p₁ p₂
  let f : ℝ → ℝ := fun u ↦ bhPGF ν (nnrealExpMeasure r) u.toNNReal s
  let g : ℝ → ℝ := fun u ↦ binaryGWRiccatiPGF (r * p₀) (r * p₂) u s
  have hD_pos : ∀ u ∈ Icc 0 (t : ℝ),
      0 < 1 + (r * p₂) * binaryGWDriftFactor (r * p₀) (r * p₂) u * (1 - s) := by
    intro u hu
    have hphi : 0 ≤ binaryGWDriftFactor (r * p₀) (r * p₂) u := by
      rw [binaryGWDriftFactor_def]
      split_ifs with h
      · exact hu.1
      · rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hlt | hgt
        · exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le hu.1)))
            hlt.le
        · exact div_nonneg
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hgt.le hu.1))) hgt.le
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (mul_nonneg hr.le hp₂) hphi) (sub_nonneg.mpr hs.2))
  have hg_cont : ContinuousOn g (Icc 0 (t : ℝ)) := by
    have heq : g = fun u ↦ 1 - Real.exp ((r * p₂ - r * p₀) * u) * (1 - s) /
        (1 + (r * p₂) * (if r * p₂ = r * p₀ then u else
          (Real.exp ((r * p₂ - r * p₀) * u) - 1) / (r * p₂ - r * p₀)) * (1 - s)) := by
      funext u; simp [g, binaryGWRiccatiPGF_def, binaryGWDriftFactor_def]
    rw [heq]
    refine continuousOn_const.sub (ContinuousOn.div
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        continuousOn_const) ?_ fun u hu ↦ (hD_pos u hu).ne')
    refine continuousOn_const.add ((continuousOn_const.mul ?_).mul continuousOn_const)
    by_cases h : r * p₂ = r * p₀
    · simp only [h, ↓reduceIte]; exact continuousOn_id
    · simp only [h, ↓reduceIte]
      exact (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn).sub
        continuousOn_const).div_const _
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg_cont.norm).isBounded.exists_norm_le
  have hM_bdd : ∀ u ∈ Icc 0 (t : ℝ), |g u| ≤ M := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hM (‖g u‖) ⟨u, hu, rfl⟩
  let K : ℝ := r * (2 * p₂ * max 1 M + p₂ + p₀)
  have hf_cont : ContinuousOn f (Icc 0 (t : ℝ)) :=
    (continuous_bhPGF_nnrealExpMeasure ν hr hs_abs).continuousOn
  have hq : ∀ y : ℝ, r * (TauCeti.Probability.pgf id ν y - y) =
      (r * p₂) * y ^ 2 - (r * p₂ + r * p₀) * y + r * p₀ := fun y ↦ by
    rw [pgf_binaryOffspringMeasure hp₀ hp₁ hp₂ y]
    have hp1_eq : p₁ - 1 = -(p₀ + p₂) := by linarith
    calc r * (p₀ + p₁ * y + p₂ * y ^ 2 - y)
        = r * (p₀ + (p₁ - 1) * y + p₂ * y ^ 2) := by ring
      _ = r * (p₀ + -(p₀ + p₂) * y + p₂ * y ^ 2) := by rw [hp1_eq]
      _ = (r * p₂) * y ^ 2 - (r * p₂ + r * p₀) * y + r * p₀ := by ring
  have hf' : ∀ u ∈ Ioo 0 (t : ℝ),
      HasDerivWithinAt f ((r * p₂) * (f u) ^ 2 - (r * p₂ + r * p₀) * f u + r * p₀)
        (Ioo 0 (t : ℝ)) u := fun u hu ↦ by
    rw [← hq (f u)]
    exact (hasDerivAt_bhPGF_nnrealExpMeasure ν hr hs_abs hu.1).hasDerivWithinAt
  have hg' : ∀ u ∈ Ioo 0 (t : ℝ),
      HasDerivWithinAt g ((r * p₂) * (g u) ^ 2 - (r * p₂ + r * p₀) * g u + r * p₀)
        (Ioo 0 (t : ℝ)) u := fun u hu ↦
    (hasDerivAt_binaryGWRiccatiPGF (hD_pos u (Ioo_subset_Icc_self hu)).ne').hasDerivWithinAt
  have hlip : ∀ u ∈ Ioo 0 (t : ℝ),
      |((r * p₂) * (f u) ^ 2 - (r * p₂ + r * p₀) * f u + r * p₀) -
        ((r * p₂) * (g u) ^ 2 - (r * p₂ + r * p₀) * g u + r * p₀)| ≤ K * |f u - g u| := by
    intro u hu
    have hf_le : |f u| ≤ max 1 M :=
      (abs_bhPGF_le_one ν (nnrealExpMeasure r) _ hs_abs).trans (le_max_left 1 M)
    have hg_le : |g u| ≤ max 1 M :=
      (hM_bdd u (Ioo_subset_Icc_self hu)).trans (le_max_right 1 M)
    have hsum_abs : |f u + g u| ≤ 2 * max 1 M :=
      (abs_add_le _ _).trans (by linarith)
    have hdiff : ((r * p₂) * (f u) ^ 2 - (r * p₂ + r * p₀) * f u + r * p₀) -
        ((r * p₂) * (g u) ^ 2 - (r * p₂ + r * p₀) * g u + r * p₀) =
        r * ((p₂ * (f u + g u) - (p₂ + p₀)) * (f u - g u)) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hr]
    calc r * (|p₂ * (f u + g u) - (p₂ + p₀)| * |f u - g u|)
        ≤ r * ((p₂ * |f u + g u| + (p₂ + p₀)) * |f u - g u|) := by
          gcongr
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hp₂]
          · rw [abs_of_nonneg (add_nonneg hp₂ hp₀)]
      _ ≤ r * ((p₂ * (2 * max 1 M) + (p₂ + p₀)) * |f u - g u|) := by gcongr
      _ = K * |f u - g u| := by dsimp [K]; ring
  have h0 : f 0 = g 0 := by
    have h0_f : f 0 = s := by
      simpa [f] using bhPGF_zero_of_null_zero ν (nnrealExpMeasure r) (measure_singleton 0) hs_abs
    simp only [h0_f, g, binaryGWRiccatiPGF_zero]
  have heq := ode_eqOn_Icc_of_hasDerivWithinAt t.coe_nonneg hf_cont hg_cont hf' hg' hlip h0
    (right_mem_Icc.mpr t.coe_nonneg)
  simpa only [f, g, Real.toNNReal_coe] using heq

/-- Supercritical Markov binary non-vacuity witness connecting `bhTreeMeasure`,
`bhMean_nnrealExpMeasure`, `bhPGF_binaryOffspringMeasure_nnrealExpMeasure`, and
`binaryGWExtinctionProb`: for `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)` (`m = 3 / 2`) and
exponential rate `r = 2`, $M(t) = e^t$ and $F_t(0) = q_{1/2, 3/2}(t) \to 1 / 3 < 1$. -/
theorem exists_markov_binary_bhTreeMeasure_witness :
    ∃ (ν : Measure ℕ) (r : ℝ),
      IsSupercriticalOffspring ν ∧ 0 < r ∧
      (∀ t : ℝ≥0, bhMean ν (nnrealExpMeasure r) t = Real.exp (t : ℝ)) ∧
      (∀ t : ℝ≥0, bhPGF ν (nnrealExpMeasure r) t 0 =
        binaryGWExtinctionProb (1 / 2) (3 / 2) (t : ℝ)) ∧
      Tendsto (fun t : ℝ ↦ bhPGF ν (nnrealExpMeasure r) t.toNNReal 0) atTop (𝓝 (1 / 3 : ℝ)) := by
  let ν := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  have hν_sup : IsSupercriticalOffspring ν :=
    isSupercriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num)
  have hm : offspringMean ν = 3 / 2 := by simp [ν]; norm_num
  have hric : ∀ t : ℝ, 0 ≤ t →
      binaryGWRiccatiPGF (2 * (1 / 4)) (2 * (3 / 4)) t 0 =
        binaryGWExtinctionProb (1 / 2) (3 / 2) t := fun t ht ↦ by
    rw [binaryGWRiccatiPGF_def, binaryGWExtinctionProb_def]
    have hq1 : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
    have hq2 : (2 : ℝ) * (3 / 4) = 3 / 2 := by norm_num
    rw [hq1, hq2, sub_zero, mul_one, mul_one]
    have hne_rate : (3 / 2 : ℝ) ≠ 1 / 2 := by norm_num
    have hdrift_nonneg : 0 ≤ binaryGWDriftFactor (1 / 2) (3 / 2) t := by
      rw [binaryGWDriftFactor_def]
      simp only [hne_rate, ↓reduceIte]
      exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) ht)))
        (by norm_num)
    have hphi : (1 : ℝ) + 3 / 2 * binaryGWDriftFactor (1 / 2) (3 / 2) t ≠ 0 := by linarith
    have hphi2 : (2 : ℝ) + binaryGWDriftFactor (1 / 2) (3 / 2) t * 3 ≠ 0 := by linarith
    have hexp_eq : Real.exp ((3 / 2 - 1 / 2 : ℝ) * t) =
        1 + (3 / 2 - 1 / 2 : ℝ) * binaryGWDriftFactor (1 / 2) (3 / 2) t := by
      rw [binaryGWDriftFactor_def]
      simp only [hne_rate, ↓reduceIte]
      have hsub : (3 / 2 - 1 / 2 : ℝ) ≠ 0 := by norm_num
      field_simp [hsub]
      ring
    rw [hexp_eq]
    field_simp [hphi, hphi2]
    ring
  refine ⟨ν, 2, hν_sup, by norm_num, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [bhMean_nnrealExpMeasure ν (by norm_num) t, hm]
    congr 1; ring
  · rw [bhPGF_binaryOffspringMeasure_nnrealExpMeasure (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) t ⟨le_rfl, zero_le_one⟩]
    exact hric (t : ℝ) t.coe_nonneg
  · have htend := tendsto_binaryGWExtinctionProb_atTop (lam := 1 / 2) (beta := 3 / 2)
      (by norm_num) (by norm_num)
    have hmin : min (1 : ℝ) ((1 / 2) / (3 / 2)) = 1 / 3 := by norm_num
    rw [hmin] at htend
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [bhPGF_binaryOffspringMeasure_nnrealExpMeasure (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) t.toNNReal ⟨le_rfl, zero_le_one⟩, Real.coe_toNNReal t ht]
    exact (hric t ht).symm

end ContinuousTimeMarkov

end ProbabilityTheory
