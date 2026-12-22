module

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
public import PaperLib.Probability.VariationalSPDE.CylindricalNoise
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.BrownianMotion.Integrated
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.Sup

/-!
# Time-Weighted Wiener Increments, Integration by Parts, and Filtration Independence

First-order time-weighted Brownian increments, equidistant left-rectangle quadrature
approximations, Paley–Wiener–Zygmund integration by parts, centered Gaussian laws, and filtration
independence on `[0, ∞)` (`wienerIncrement`, `weightedWienerIncrement`,
`approxWeightedWienerIncrement`, `finiteDimWiener`).

## Main declarations

* `ProbabilityTheory.wienerIncrement`, `ProbabilityTheory.weightedWienerIncrement`,
  `ProbabilityTheory.approxWeightedWienerIncrement`, `ProbabilityTheory.finiteDimWiener`,
  `ProbabilityTheory.tendsto_approxWeightedWienerIncrement_of_continuousOn`
* `ProbabilityTheory.IsPreBrownianReal.weightedWienerIncrement_ae_eq_wienerIntegralL2_sub`,
  `ProbabilityTheory.IsPreBrownianReal.weightedWienerIncrement_ae_eq_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.hasLaw_weightedWienerIncrement`,
  `ProbabilityTheory.IsPreBrownianReal.hasLaw_approxWeightedWienerIncrement`,
  `ProbabilityTheory.IsPreBrownianReal.integral_wienerIncrement_mul_weightedWienerIncrement`
* `ProbabilityTheory.IsCylindricalPreBrownian.indep_iSup_comap_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.indep_iSup_comap_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.indepFun_weightedWienerIncrement`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.indepFun_approxWeightedWienerIncrement`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_mul_weightedWiener_eq_zero`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_mul_abs_pow_weightedWiener`
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Definitions, pathwise identities, and finite-dimensional linearity -/

section Definitions

variable {Ω E H : Type*}

/-- The raw Wiener increment `W t ω - W s ω` over `[s, t]`. -/
@[expose] public def wienerIncrement [Sub E] (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (ω : Ω) : E :=
  W t ω - W s ω

public theorem wienerIncrement_def [Sub E] (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) :
    wienerIncrement W s t = fun ω ↦ W t ω - W s ω := rfl

@[simp, grind =]
public theorem wienerIncrement_apply [Sub E] (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (ω : Ω) :
    wienerIncrement W s t ω = W t ω - W s ω := rfl

public theorem wienerIncrement_self [AddGroup E] (W : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :
    wienerIncrement W s s ω = 0 := sub_self (W s ω)

/-- Additivity of `wienerIncrement` over adjacent intervals. -/
public theorem wienerIncrement_add_wienerIncrement [AddCommGroup E] (W : ℝ≥0 → Ω → E)
    (s u t : ℝ≥0) (ω : Ω) :
    wienerIncrement W s u ω + wienerIncrement W u t ω = wienerIncrement W s t ω := by
  simp only [wienerIncrement_apply]; abel

section WeightedDef

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order time-weighted Wiener increment `((t : ℝ) - s) • W t ω - ∫ r in s..t, W r ω`. -/
@[expose] public def weightedWienerIncrement (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (ω : Ω) : E :=
  ((t : ℝ) - (s : ℝ)) • W t ω - ∫ r in (s : ℝ)..(t : ℝ), W r.toNNReal ω

public theorem weightedWienerIncrement_def (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) :
    weightedWienerIncrement W s t =
      fun ω ↦ ((t : ℝ) - (s : ℝ)) • W t ω - ∫ r in (s : ℝ)..(t : ℝ), W r.toNNReal ω := rfl

@[simp, grind =]
public theorem weightedWienerIncrement_apply (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (ω : Ω) :
    weightedWienerIncrement W s t ω =
      ((t : ℝ) - (s : ℝ)) • W t ω - ∫ r in (s : ℝ)..(t : ℝ), W r.toNNReal ω := rfl

public theorem weightedWienerIncrement_self (W : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :
    weightedWienerIncrement W s s ω = 0 := by simp [weightedWienerIncrement_apply]

/-- Integral-of-difference identity for `weightedWienerIncrement` under interval integrability. -/
public theorem weightedWienerIncrement_eq_integral_sub_of_intervalIntegrable [CompleteSpace E]
    {W : ℝ≥0 → Ω → E} {s t : ℝ≥0} {ω : Ω}
    (hint : IntervalIntegrable (fun r : ℝ ↦ W r.toNNReal ω) volume (s : ℝ) (t : ℝ)) :
    weightedWienerIncrement W s t ω = ∫ r in (s : ℝ)..(t : ℝ), (W t ω - W r.toNNReal ω) := by
  rw [weightedWienerIncrement_apply,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hint,
    intervalIntegral.integral_const]

/-- For continuous `r ↦ W r ω`, `weightedWienerIncrement W s t ω = ∫ r in s..t, (W t ω - W r ω)`. -/
public theorem weightedWienerIncrement_eq_integral_sub [CompleteSpace E]
    {W : ℝ≥0 → Ω → E} {s t : ℝ≥0} {ω : Ω} (hcont : Continuous (fun r ↦ W r ω)) :
    weightedWienerIncrement W s t ω = ∫ r in (s : ℝ)..(t : ℝ), (W t ω - W r.toNNReal ω) :=
  weightedWienerIncrement_eq_integral_sub_of_intervalIntegrable
    ((hcont.comp continuous_real_toNNReal).intervalIntegrable _ _)

end WeightedDef

section ApproxDef

variable [AddCommGroup E] [Module ℝ E]

/-- The `m`-point equidistant left-rectangle quadrature approximation to `weightedWienerIncrement`
(`m = 0` gives `((t : ℝ) - s) • W t ω`; guard `m ≠ 0`). -/
@[expose] public def approxWeightedWienerIncrement
    (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (m : ℕ) (ω : Ω) : E :=
  ((t : ℝ) - (s : ℝ)) • W t ω -
    (((t : ℝ) - (s : ℝ)) / m) • ∑ ℓ : Fin m, W (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω

public theorem approxWeightedWienerIncrement_def (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (m : ℕ) :
    approxWeightedWienerIncrement W s t m = fun ω ↦ ((t : ℝ) - (s : ℝ)) • W t ω -
      (((t : ℝ) - (s : ℝ)) / m) • ∑ ℓ : Fin m, W (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω := rfl

@[simp, grind =]
public theorem approxWeightedWienerIncrement_apply (W : ℝ≥0 → Ω → E) (s t : ℝ≥0) (m : ℕ) (ω : Ω) :
    approxWeightedWienerIncrement W s t m ω = ((t : ℝ) - (s : ℝ)) • W t ω -
      (((t : ℝ) - (s : ℝ)) / m) • ∑ ℓ : Fin m, W (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω := rfl

public theorem approxWeightedWienerIncrement_self (W : ℝ≥0 → Ω → E) (s : ℝ≥0) (m : ℕ) (ω : Ω) :
    approxWeightedWienerIncrement W s s m ω = 0 := by simp [approxWeightedWienerIncrement_apply]

/-- For `m ≠ 0`, `approxWeightedWienerIncrement W s t m ω` equals the scaled sum of increments. -/
public theorem approxWeightedWienerIncrement_eq_sum_sub (W : ℝ≥0 → Ω → E) (s t : ℝ≥0)
    {m : ℕ} (hm : m ≠ 0) (ω : Ω) :
    approxWeightedWienerIncrement W s t m ω = (((t : ℝ) - (s : ℝ)) / m) •
      ∑ ℓ : Fin m, (W t ω - W (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω) := by
  rw [approxWeightedWienerIncrement_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ m (W t ω), smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

end ApproxDef

section FiniteDim

variable {M : ℕ}

/-- Finite-dimensional Hilbert-space Wiener process `∑ j : Fin M, β j t ω • e j`. -/
@[expose] public def finiteDimWiener [AddCommMonoid H] [Module ℝ H]
    (β : Fin M → ℝ≥0 → Ω → ℝ) (e : Fin M → H) (t : ℝ≥0) (ω : Ω) : H := ∑ j : Fin M, β j t ω • e j

public theorem finiteDimWiener_def [AddCommMonoid H] [Module ℝ H]
    (β : Fin M → ℝ≥0 → Ω → ℝ) (e : Fin M → H) (t : ℝ≥0) :
    finiteDimWiener β e t = fun ω ↦ ∑ j : Fin M, β j t ω • e j := rfl

@[simp, grind =] public theorem finiteDimWiener_apply [AddCommMonoid H] [Module ℝ H]
    (β : Fin M → ℝ≥0 → Ω → ℝ) (e : Fin M → H) (t : ℝ≥0) (ω : Ω) :
    finiteDimWiener β e t ω = ∑ j : Fin M, β j t ω • e j := rfl

/-- Sample-path continuity of `finiteDimWiener` from coordinate path continuity. -/
public theorem continuous_finiteDimWiener [TopologicalSpace H] [AddCommMonoid H] [ContinuousAdd H]
    [Module ℝ H] [ContinuousSMul ℝ H] {β : Fin M → ℝ≥0 → Ω → ℝ} {e : Fin M → H} {ω : Ω}
    (hc : ∀ j : Fin M, Continuous (fun t ↦ β j t ω)) :
    Continuous (fun t ↦ finiteDimWiener β e t ω) := by
  simp_rw [finiteDimWiener_apply]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (hc j).smul continuous_const

/-- Linearity of `wienerIncrement` across `finiteDimWiener`. -/
public theorem wienerIncrement_finiteDimWiener [AddCommGroup H] [Module ℝ H]
    (β : Fin M → ℝ≥0 → Ω → ℝ) (e : Fin M → H) (s t : ℝ≥0) (ω : Ω) :
    wienerIncrement (finiteDimWiener β e) s t ω =
      ∑ j : Fin M, wienerIncrement (β j) s t ω • e j := by
  simp only [wienerIncrement_apply, finiteDimWiener_apply, ← Finset.sum_sub_distrib, sub_smul]

/-- Linearity of `approxWeightedWienerIncrement` across `finiteDimWiener`. -/
public theorem approxWeightedWienerIncrement_finiteDimWiener [AddCommGroup H] [Module ℝ H]
    (β : Fin M → ℝ≥0 → Ω → ℝ) (e : Fin M → H) (s t : ℝ≥0) (m : ℕ) (ω : Ω) :
    approxWeightedWienerIncrement (finiteDimWiener β e) s t m ω =
      ∑ j : Fin M, approxWeightedWienerIncrement (β j) s t m ω • e j := by
  simp only [approxWeightedWienerIncrement_apply, finiteDimWiener_apply, Finset.smul_sum, smul_smul,
    smul_eq_mul, Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_smul, ← sub_smul, Finset.mul_sum]

section FiniteDimNormed

variable [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {β : Fin M → ℝ≥0 → Ω → ℝ} (e : Fin M → H) {s t : ℝ≥0} {ω : Ω}

/-- Linearity of `weightedWienerIncrement` across `finiteDimWiener` under interval integrability. -/
public theorem weightedWienerIncrement_finiteDimWiener_of_intervalIntegrable
    (hint : ∀ j : Fin M, IntervalIntegrable (fun r : ℝ ↦ β j r.toNNReal ω) volume (s : ℝ) (t : ℝ)) :
    weightedWienerIncrement (finiteDimWiener β e) s t ω =
      ∑ j : Fin M, weightedWienerIncrement (β j) s t ω • e j := by
  simp only [weightedWienerIncrement_apply, finiteDimWiener_apply, Finset.smul_sum, smul_smul]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint j).smul_continuousOn continuousOn_const]
  simp_rw [intervalIntegral.integral_smul_const, ← Finset.sum_sub_distrib, ← sub_smul, smul_eq_mul]

/-- Linearity of `weightedWienerIncrement` across `finiteDimWiener` for continuous paths. -/
public theorem weightedWienerIncrement_finiteDimWiener
    (hcont : ∀ j : Fin M, Continuous (fun r ↦ β j r ω)) :
    weightedWienerIncrement (finiteDimWiener β e) s t ω =
      ∑ j : Fin M, weightedWienerIncrement (β j) s t ω • e j :=
  weightedWienerIncrement_finiteDimWiener_of_intervalIntegrable e fun j ↦
    ((hcont j).comp continuous_real_toNNReal).intervalIntegrable _ _

end FiniteDimNormed
end FiniteDim
end Definitions

/-! ### 2. Pathwise quadrature convergence -/

section PathwiseConvergence

private lemma equidistant_grid_le {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (ℓ : Fin m) :
    s + (ℓ : ℝ≥0) * ((t - s) / m) ≤ t := by
  have hm : (0 : ℝ≥0) < m := Nat.cast_pos.mpr (Fin.pos ℓ)
  have hℓ : (ℓ : ℝ≥0) ≤ m := by exact_mod_cast ℓ.isLt.le
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hℓ (by positivity)) s).trans_eq
    (by rw [mul_div_cancel₀ _ hm.ne', add_tsub_cancel_of_le hst])

private lemma equidistant_grid_end {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    s + (m : ℝ≥0) * ((t - s) / m) = t := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm), add_tsub_cancel_of_le hst]

private lemma tendsto_leftRiemannSum_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s t : ℝ≥0} (hst : s ≤ t) {f : ℝ → E} (hf : ContinuousOn f (Icc (s : ℝ) t)) :
    Tendsto (fun n : ℕ ↦ (((t : ℝ) - s) / (n + 1)) •
        ∑ ℓ : Fin (n + 1), f ((s : ℝ) + (ℓ : ℝ) * (((t : ℝ) - s) / (n + 1))))
      atTop (𝓝 (∫ r in (s : ℝ)..(t : ℝ), f r)) := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt; · simp
  have hlen : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst_lt)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * ((t : ℝ) - s))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) - s) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (ℓ : ℕ) : ℝ := (s : ℝ) + (ℓ : ℝ) * (((t : ℝ) - s) / ((n : ℝ) + 1))
  have hstep (ℓ : ℕ) : a (ℓ + 1) - a ℓ = ((t : ℝ) - s) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hle_a (ℓ : ℕ) : a ℓ ≤ a (ℓ + 1) :=
    by linarith [hstep ℓ, show 0 ≤ ((t : ℝ) - s) / ((n : ℝ) + 1) by positivity]
  have hstep_lt : ((t : ℝ) - s) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1]; have : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact ((div_lt_iff₀ hδ_pos).mp hN).trans_le (by nlinarith)
  have ha_mem (k : ℕ) (hk : k ≤ n + 1) : a k ∈ Icc (s : ℝ) t :=
    ⟨by dsimp [a]; linarith [show 0 ≤ (k : ℝ) * (((t : ℝ) - s) / (n + 1)) by positivity],
      (show a k ≤ (s : ℝ) + ((n : ℝ) + 1) * (((t : ℝ) - s) / ((n : ℝ) + 1)) by
        have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
        dsimp [a]; gcongr).trans_eq (by rw [mul_div_cancel₀ _ hn1.ne']; ring)⟩
  have hint_cell (ℓ : ℕ) (hℓ : ℓ < n + 1) : IntervalIntegrable f volume (a ℓ) (a (ℓ + 1)) :=
    (hf.mono (Icc_subset_Icc (ha_mem ℓ hℓ.le).1 (ha_mem (ℓ + 1) hℓ).2)).intervalIntegrable_of_Icc
      (hle_a ℓ)
  rw [dist_eq_norm, show (((t : ℝ) - s) / (n + 1)) • ∑ ℓ : Fin (n + 1), f (a ℓ) =
      ∑ ℓ ∈ Finset.range (n + 1), ∫ _ in a ℓ..a (ℓ + 1), f (a ℓ) by
    rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ f (a ℓ)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [intervalIntegral.integral_const, hstep ℓ],
    show ∫ r in (s : ℝ)..(t : ℝ), f r = ∑ ℓ ∈ Finset.range (n + 1), ∫ r in a ℓ..a (ℓ + 1), f r by
      rw [← show a 0 = s by simp [a],
        ← show a (n + 1) = t by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp; ring]
      exact (intervalIntegral.sum_integral_adjacent_intervals hint_cell).symm,
    ← Finset.sum_sub_distrib]
  have hcell (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a ℓ..a (ℓ + 1), f (a ℓ)) - ∫ r in a ℓ..a (ℓ + 1), f r‖ ≤
        (((t : ℝ) - s) / ((n : ℝ) + 1)) * (ε / (2 * ((t : ℝ) - s))) := by
    have hℓ_lt : ℓ < n + 1 := Finset.mem_range.mp hℓ
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hint_cell ℓ hℓ_lt)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a ℓ) (b := a (ℓ + 1)) (C := ε / (2 * ((t : ℝ) - s))) fun r hr ↦ by
        rw [uIoc_of_le (hle_a ℓ)] at hr
        exact dist_eq_norm (f (a ℓ)) (f r) ▸ (hδ (a ℓ) (ha_mem ℓ hℓ_lt.le) r
          ⟨(ha_mem ℓ hℓ_lt.le).1.trans hr.1.le, hr.2.trans (ha_mem (ℓ + 1) hℓ_lt).2⟩
          (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1.le)]
              linarith [hstep ℓ, hr.2])).le
    rwa [abs_of_nonneg (sub_nonneg.mpr (hle_a ℓ)), hstep ℓ, mul_comm] at hnorm
  calc
    ‖∑ ℓ ∈ Finset.range (n + 1),
        ((∫ _ in a ℓ..a (ℓ + 1), f (a ℓ)) - ∫ r in a ℓ..a (ℓ + 1), f r)‖
      ≤ ∑ ℓ ∈ Finset.range (n + 1),
          ‖(∫ _ in a ℓ..a (ℓ + 1), f (a ℓ)) - ∫ r in a ℓ..a (ℓ + 1), f r‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ℓ ∈ Finset.range (n + 1),
          (((t : ℝ) - s) / ((n : ℝ) + 1)) * (ε / (2 * ((t : ℝ) - s))) :=
        Finset.sum_le_sum hcell
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
    _ < ε := half_lt_self hε

/-- Equidistant left-rectangle approximations converge pointwise to `weightedWienerIncrement`
along every trajectory continuous on `Icc s t` (`s ≤ t`). -/
public theorem tendsto_approxWeightedWienerIncrement_of_continuousOn {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {W : ℝ≥0 → Ω → E}
    {s t : ℝ≥0} (hst : s ≤ t) {ω : Ω} (hcont : ContinuousOn (fun r ↦ W r ω) (Icc s t)) :
    Tendsto (fun n : ℕ ↦ approxWeightedWienerIncrement W s t (n + 1) ω)
      atTop (𝓝 (weightedWienerIncrement W s t ω)) := by
  have hlim := tendsto_leftRiemannSum_Icc hst
    (hcont.comp continuous_real_toNNReal.continuousOn fun r hr ↦
      ⟨NNReal.le_toNNReal_of_coe_le hr.1,
        (Real.toNNReal_le_toNNReal hr.2).trans_eq (Real.toNNReal_coe (r := t))⟩)
  simp_rw [show ∀ n : ℕ, approxWeightedWienerIncrement W s t (n + 1) ω =
      ((t : ℝ) - s) • W t ω - (((t : ℝ) - s) / (n + 1)) • ∑ ℓ : Fin (n + 1),
        ((fun r ↦ W r ω) ∘ Real.toNNReal) ((s : ℝ) + (ℓ : ℝ) * (((t : ℝ) - s) / (n + 1))) from
    fun n ↦ by
      simp only [approxWeightedWienerIncrement_apply, Nat.cast_add, Nat.cast_one,
        Function.comp_apply]
      congr 2; refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg (W · ω) (NNReal.eq ?_)
      have : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      rw [Real.coe_toNNReal _ (by positivity)]; simp [NNReal.coe_sub hst]]
  rw [weightedWienerIncrement_apply]
  exact tendsto_const_nhds.sub (by simpa only [Function.comp_def] using hlim)

/-- Equidistant left-rectangle approximations converge pointwise to `weightedWienerIncrement`
along every continuous sample path (`s ≤ t`). -/
public theorem tendsto_approxWeightedWienerIncrement {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ≥0 → Ω → E} {s t : ℝ≥0} (hst : s ≤ t) {ω : Ω} (hcont : Continuous (fun r ↦ W r ω)) :
    Tendsto (fun n : ℕ ↦ approxWeightedWienerIncrement W s t (n + 1) ω)
      atTop (𝓝 (weightedWienerIncrement W s t ω)) :=
  tendsto_approxWeightedWienerIncrement_of_continuousOn hst hcont.continuousOn

end PathwiseConvergence

/-! ### 3. Paley–Wiener–Zygmund integration by parts and centered Gaussian laws -/

section WienerIBP

private noncomputable def weightedKernelLp (s t : ℝ≥0) : Lp ℝ 2 (timeMeasure t) :=
  (MemLp.indicator (s := Set.Ioc s t) measurableSet_Ioc.nullMeasurableSet
    (IsPreBrownianReal.memLp_continuous_timeMeasure t
      (by fun_prop : Continuous fun u : ℝ≥0 ↦ (u : ℝ) - s))).toLp
    ((Set.Ioc s t).indicator fun u : ℝ≥0 ↦ (u : ℝ) - s)

private lemma coeFn_weightedKernelLp (s t : ℝ≥0) :
    ⇑(weightedKernelLp s t) =ᵐ[timeMeasure t]
      fun r : ℝ≥0 ↦ (Set.Ioc s t).indicator (fun u : ℝ≥0 ↦ (u : ℝ) - s) r :=
  MemLp.coeFn_toLp (MemLp.indicator (s := Set.Ioc s t) measurableSet_Ioc.nullMeasurableSet
    (IsPreBrownianReal.memLp_continuous_timeMeasure t
      (by fun_prop : Continuous fun u : ℝ≥0 ↦ (u : ℝ) - s)))

private lemma integral_timeMeasure_max_sub_pow {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) :
    ∫ r : ℝ≥0, (max 0 ((r : ℝ) - s)) ^ (k + 1) ∂timeMeasure t =
      ((t : ℝ) - s) ^ (k + 2) / ((k : ℝ) + 2) := by
  let g : ℝ → ℝ := fun r ↦ (max 0 (r - s)) ^ (k + 1)
  have hg : Continuous g := by unfold g; fun_prop
  rw [show (fun r : ℝ≥0 ↦ (max 0 ((r : ℝ) - s)) ^ (k + 1)) = fun r : ℝ≥0 ↦ g r from rfl,
    ← integral_map NNReal.continuous_coe.measurable.aemeasurable
      (map_coe_timeMeasure t ▸ hg.aestronglyMeasurable), map_coe_timeMeasure t,
    ← intervalIntegral.integral_of_le t.coe_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 s) (hg.intervalIntegrable s t),
    intervalIntegral.integral_congr (a := 0) (b := s) (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
      rw [uIcc_of_le s.coe_nonneg] at hr; simp [g, max_eq_left (sub_nonpos.mpr hr.2)],
    intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr (a := s) (b := t) (g := fun r ↦ (r - s) ^ (k + 1)) fun r hr ↦ by
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hr
      simp [g, max_eq_right (sub_nonneg.mpr hr.1)],
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (x - s) ^ (k + 2) / ((k : ℝ) + 2)) (fun r _ ↦
        ((((hasDerivAt_id' r).sub_const (s : ℝ)).pow (k + 2)).div_const ((k : ℝ) + 2)).congr_deriv
          (by
            have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
            simp only [Nat.cast_add, Nat.cast_ofNat, mul_one]
            exact mul_div_cancel_left₀ _ hne))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    sub_self, zero_pow (by positivity), zero_div, sub_zero]

private lemma ae_weightedKernelLp_eq_max_sub (s t : ℝ≥0) :
    ⇑(weightedKernelLp s t) =ᵐ[timeMeasure t] fun r : ℝ≥0 ↦ max 0 ((r : ℝ) - s) := by
  filter_upwards [coeFn_weightedKernelLp s t,
    (timeMeasure_def t) ▸ ae_restrict_mem measurableSet_Ioc] with r hr hrt
  rw [hr]; by_cases hrs : s < r
  · simp [show r ∈ Ioc s t from ⟨hrs, hrt.2⟩,
      max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs.le))]
  · simp [show r ∉ Ioc s t from fun h ↦ hrs h.1,
      max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_gt hrs)))]

private lemma norm_weightedKernelLp_sq {s t : ℝ≥0} (hst : s ≤ t) :
    ‖weightedKernelLp s t‖ ^ 2 = ((t : ℝ) - s) ^ 3 / 3 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae (g := fun r : ℝ≥0 ↦
      (max 0 ((r : ℝ) - s)) ^ 2) (by
    filter_upwards [ae_weightedKernelLp_eq_max_sub s t] with r hr
    rw [hr, RCLike.inner_apply, conj_trivial, pow_two]),
    integral_timeMeasure_max_sub_pow hst 1]; norm_num

private lemma sum_add_one_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℕ → E) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) • (X (k + 1) - X k) =
      (m : ℝ) • X m - ∑ k ∈ Finset.range m, X k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    simp only [smul_sub, add_smul, one_smul]; abel

private lemma six_mul_sum_range_add_one_sq (m : ℕ) :
    6 * ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private noncomputable def approxKernelLp (s t : ℝ≥0) (m : ℕ) : Lp ℝ 2 (timeMeasure t) :=
  ∑ k ∈ Finset.range m, indicatorConstLp 2
    (s := Ioc (s + (k : ℝ≥0) * ((t - s) / m)) (s + ((k + 1 : ℕ) : ℝ≥0) * ((t - s) / m)))
    measurableSet_Ioc (measure_ne_top _ _) ((((k : ℝ) + 1) * ((t : ℝ) - s)) / m)

private lemma norm_approxKernelLp_sq {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    ‖approxKernelLp s t m‖ ^ 2 =
      ((t : ℝ) - s) ^ 3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2) := by
  let τ : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * ((t - s) / m)
  have hτ_mono : Monotone τ := fun i j hij ↦ by dsimp [τ]; gcongr
  have hτm : τ m = t := equidistant_grid_end hst hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let w (k : ℕ) : Lp ℝ 2 (timeMeasure t) :=
    if k < m then indicatorConstLp 2 (s := Ioc (τ k) (τ (k + 1))) measurableSet_Ioc
      (measure_ne_top _ _) ((((k : ℝ) + 1) * ((t : ℝ) - s)) / m) else 0
  have horth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℝ = 0 := fun i j hij ↦ by
    by_cases hi : i < m <;> by_cases hj : j < m <;> simp only [w, hi, hj, ↓reduceIte]
    · have hdisj : Disjoint (Ioc (τ i) (τ (i + 1))) (Ioc (τ j) (τ (j + 1))) :=
        (lt_or_gt_of_ne hij).elim
          (fun h ↦ Set.disjoint_left.mpr fun _ hri hrj ↦
            hrj.1.not_ge (hri.2.trans (hτ_mono (Nat.succ_le_of_lt h))))
          (fun h ↦ Set.disjoint_left.mpr fun _ hri hrj ↦
            hri.1.not_ge (hrj.2.trans (hτ_mono (Nat.succ_le_of_lt h))))
      rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
        hdisj.inter_eq, measureReal_empty, zero_smul]
    all_goals simp
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
      ‖w k‖ ^ 2 = (((t : ℝ) - s) / m) ^ 3 * ((k : ℝ) + 1) ^ 2 := by
    have hkm : k < m := Finset.mem_range.mp hk
    simp only [w, hkm, ↓reduceIte]
    rw [← real_inner_self_eq_norm_sq,
      L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc,
      Set.inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      measureReal_def, timeMeasure_Ioc, min_eq_left (hτm ▸ hτ_mono hkm),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ_mono (Nat.le_succ k)))),
      show (τ (k + 1) : ℝ) - τ k = ((t : ℝ) - s) / m by
        simp only [τ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
          NNReal.coe_sub hst]; push_cast; ring]
    ring
  rw [show approxKernelLp s t m = ∑ k ∈ Finset.range m, w k from Finset.sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h).symm,
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _),
    Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  field_simp; linear_combination ((t : ℝ) - s) ^ 3 * six_mul_sum_range_add_one_sq m

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma ae_intervalIntegral_eq_sub_integratedBrownian
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∫ r in (s : ℝ)..(t : ℝ), B r.toNNReal ω =
      integratedBrownian B t ω - integratedBrownian B s ω := by
  filter_upwards [hc] with ω hcont
  have hint (a b : ℝ) : IntervalIntegrable (fun r : ℝ ↦ B r.toNNReal ω) volume a b :=
    (hcont.comp continuous_real_toNNReal).intervalIntegrable a b
  have h0st := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s t)
  simp only [integratedBrownian_apply]; linarith

namespace IsPreBrownianReal

/-- Pathwise `weightedWienerIncrement B s t` agrees `P`-almost surely with the Bochner `Lp ℝ 2 P`
difference `((t : ℝ) - s) • hB.toL2 t - ∫ u in s..t, hB.toL2 u.toNNReal`. -/
public theorem weightedWienerIncrement_ae_eq_toL2_sub_intervalIntegral
    (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) (s t : ℝ≥0) :
    weightedWienerIncrement B s t =ᵐ[P]
      ⇑(((t : ℝ) - s) • hB.toL2 t - ∫ u in (s : ℝ)..(t : ℝ), hB.toL2 u.toNNReal) := by
  let hBr : IsBrownianReal B P := ⟨hB, hc⟩
  let It : Lp ℝ 2 P := ∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal
  let Is : Lp ℝ 2 P := ∫ u in (0 : ℝ)..(s : ℝ), hB.toL2 u.toNNReal
  rw [eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hB.continuous_toL2_toNNReal.intervalIntegrable (μ := volume) 0 s)
    (hB.continuous_toL2_toNNReal.intervalIntegrable (μ := volume) s t))]
  filter_upwards [ae_intervalIntegral_eq_sub_integratedBrownian hc s t,
    hBr.integratedBrownian_ae_eq_toL2_integral t, hBr.integratedBrownian_ae_eq_toL2_integral s,
    Lp.coeFn_sub It Is, hB.coeFn_toL2 t, Lp.coeFn_smul ((t : ℝ) - s) (hB.toL2 t),
    Lp.coeFn_sub (((t : ℝ) - s) • hB.toL2 t) (It - Is)] with ω hw ht hs hsub hBt hsm h4
  rw [weightedWienerIncrement_apply, h4, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hBt,
    hsub, Pi.sub_apply, hw, ht, hs, smul_eq_mul]

/-- **Paley–Wiener–Zygmund integration by parts (difference form)**: `weightedWienerIncrement B s t`
agrees `P`-almost surely with `(hB.wienerIntegralL2 t φ_t) - (hB.wienerIntegralL2 s φ_s)`. -/
public theorem weightedWienerIncrement_ae_eq_wienerIntegralL2_sub
    (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) (s t : ℝ≥0) :
    weightedWienerIncrement B s t =ᵐ[P]
      ⇑(hB.wienerIntegralL2 t ((IsPreBrownianReal.memLp_continuous_timeMeasure t
            (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).toLp _) -
        hB.wienerIntegralL2 s ((IsPreBrownianReal.memLp_continuous_timeMeasure s
            (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).toLp _)) := by
  have hderiv : deriv (fun r : ℝ ↦ r - (s : ℝ)) = fun _ ↦ (1 : ℝ) :=
    funext fun r ↦ ((hasDerivAt_id r).sub_const (s : ℝ)).deriv
  have hcont : ContDiff ℝ 1 (fun r : ℝ ↦ r - (s : ℝ)) :=
    (contDiff_id : ContDiff ℝ 1 fun r : ℝ ↦ r).sub contDiff_const
  have hφu (u : ℝ≥0) := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral u hcont
    ((IsPreBrownianReal.memLp_continuous_timeMeasure u
      (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).coeFn_toLp)
  have hφt := hφu t; have hφs := hφu s
  simp only [hderiv, one_smul, sub_self, zero_smul, zero_sub] at hφt hφs
  rw [hφt, hφs, show (((t : ℝ) - s) • hB.toL2 t - ∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal) -
      -∫ u in (0 : ℝ)..(s : ℝ), hB.toL2 u.toNNReal =
      ((t : ℝ) - s) • hB.toL2 t - ∫ u in (s : ℝ)..(t : ℝ), hB.toL2 u.toNNReal by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hB.continuous_toL2_toNNReal.intervalIntegrable (μ := volume) 0 s)
      (hB.continuous_toL2_toNNReal.intervalIntegrable (μ := volume) s t)]; abel]
  exact hB.weightedWienerIncrement_ae_eq_toL2_sub_intervalIntegral hc s t

/-- **Paley–Wiener–Zygmund integration by parts (single-horizon indicator form)**: for `s ≤ t`,
`weightedWienerIncrement B s t =ᵐ[P] hB.wienerIntegralL2 t ((r - s) · 1_{(s, t]})`. -/
public theorem weightedWienerIncrement_ae_eq_wienerIntegralL2
    (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω))
    {s t : ℝ≥0} (hst : s ≤ t) {kLp : Lp ℝ 2 (timeMeasure t)} (hkLp : ⇑kLp =ᵐ[timeMeasure t]
      fun r : ℝ≥0 ↦ (Set.Ioc s t).indicator (fun u : ℝ≥0 ↦ (u : ℝ) - s) r) :
    weightedWienerIncrement B s t =ᵐ[P] ⇑(hB.wienerIntegralL2 t kLp) := by
  let φLp (u : ℝ≥0) : Lp ℝ 2 (timeMeasure u) := (IsPreBrownianReal.memLp_continuous_timeMeasure u
    (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).toLp _
  have hres_eq : hB.wienerIntegralL2 t (φLp t - kLp) = hB.wienerIntegralL2 s (φLp s) := by
    refine hB.wienerIntegralL2_restriction_eq hst (φLp s) ?_
    have hφs_res : ∀ᵐ r ∂timeMeasure t, r ∈ Ioc 0 s → ⇑(φLp s) r = (r : ℝ) - s := by
      rw [← ae_restrict_iff' measurableSet_Ioc, timeMeasure_restrict, min_eq_left hst]
      exact (IsPreBrownianReal.memLp_continuous_timeMeasure s
        (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (φLp t) kLp,
      (IsPreBrownianReal.memLp_continuous_timeMeasure t
        (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).coeFn_toLp,
      hkLp, hφs_res, (timeMeasure_def t) ▸ ae_restrict_mem measurableSet_Ioc]
      with r hrsub hrφt hrk hrφs hrt
    rw [hrsub, Pi.sub_apply, hrφt, hrk]; by_cases hrs : r ≤ s
    · rw [Set.indicator_of_notMem (fun h : r ∈ Ioc s t ↦ hrs.not_gt h.1), sub_zero,
        Set.indicator_of_mem (s := Set.Ioc 0 s) ⟨hrt.1, hrs⟩, hrφs ⟨hrt.1, hrs⟩]
    · rw [Set.indicator_of_mem (s := Set.Ioc s t) ⟨lt_of_not_ge hrs, hrt.2⟩, sub_self,
        Set.indicator_of_notMem (fun h : r ∈ Ioc 0 s ↦ hrs h.2)]
  rw [← show hB.wienerIntegralL2 t (φLp t) - hB.wienerIntegralL2 s (φLp s) =
      hB.wienerIntegralL2 t kLp by rw [← hres_eq, map_sub]; abel]
  exact hB.weightedWienerIncrement_ae_eq_wienerIntegralL2_sub hc s t

private lemma approxWeightedWienerIncrement_ae_eq_wienerIntegralL2
    (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    approxWeightedWienerIncrement B s t m =ᵐ[P]
      ⇑(hB.wienerIntegralL2 t (approxKernelLp s t m)) := by
  let τ : ℕ → ℝ≥0 := fun k ↦ s + (k : ℝ≥0) * ((t - s) / m)
  have hτ_mono : Monotone τ := fun i j hij ↦ by dsimp [τ]; gcongr
  have hτm : τ m = t := equidistant_grid_end hst hm
  rw [show hB.wienerIntegralL2 t (approxKernelLp s t m) =
      ((t : ℝ) - s) • hB.toL2 t - (((t : ℝ) - s) / m) • ∑ k ∈ Finset.range m, hB.toL2 (τ k) by
    rw [approxKernelLp, map_sum, show (∑ k ∈ Finset.range m, hB.wienerIntegralL2 t
        (indicatorConstLp 2 (s := Ioc (τ k) (τ (k + 1))) measurableSet_Ioc (measure_ne_top _ _)
          ((((k : ℝ) + 1) * ((t : ℝ) - s)) / m))) = (((t : ℝ) - s) / m) •
          ∑ k ∈ Finset.range m, ((k : ℝ) + 1) • (hB.toL2 (τ (k + 1)) - hB.toL2 (τ k)) by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_t : τ (k + 1) ≤ t := hτm ▸ hτ_mono (Finset.mem_range.mp hk)
      rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le t (hτ_mono (Nat.le_succ k)),
        min_eq_left hk_t, min_eq_left ((hτ_mono (Nat.le_succ k)).trans hk_t), smul_smul]
      congr 1; ring,
      sum_add_one_smul_sub (fun k ↦ hB.toL2 (τ k)) m, smul_sub, smul_smul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm), hτm]]
  let S : Lp ℝ 2 P := ∑ k ∈ Finset.range m, hB.toL2 (τ k)
  filter_upwards [Lp.coeFn_sub (((t : ℝ) - s) • hB.toL2 t) ((((t : ℝ) - s) / m) • S),
    Lp.coeFn_smul ((t : ℝ) - s) (hB.toL2 t), hB.coeFn_toL2 t, Lp.coeFn_smul (((t : ℝ) - s) / m) S,
    Lp.coeFn_finsetSum (Finset.range m) (fun k ↦ hB.toL2 (τ k)),
    ae_all_iff.mpr (fun k ↦ hB.coeFn_toL2 (τ k))] with ω hsub hsm1 hBt hsm2 hsum hτk
  rw [approxWeightedWienerIncrement_apply, hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul,
    hBt, hsm2, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_apply]
  simp_rw [hτk, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]; rfl

private lemma hasLaw_of_ae_eq_wienerIntegralL2 (hB : IsPreBrownianReal B P)
    {Y : Ω → ℝ} {t : ℝ≥0} {k : Lp ℝ 2 (timeMeasure t)}
    (hae : Y =ᵐ[P] ⇑(hB.wienerIntegralL2 t k)) {v : ℝ} (hv : 0 ≤ v) (hsq : ‖k‖ ^ 2 = v) :
    HasLaw Y (gaussianReal 0 v.toNNReal) P := by
  have hvar : ‖k‖₊ ^ 2 = v.toNNReal :=
    NNReal.eq (by rw [NNReal.coe_pow, coe_nnNorm, hsq, Real.coe_toNNReal v hv])
  exact (hvar ▸ hB.hasLaw_wienerIntegralL2 t k).congr hae

/-- For `s ≤ t`, `wienerIncrement B s t` has centered Gaussian law `N(0, t - s)`. -/
public theorem hasLaw_wienerIncrement (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (wienerIncrement B s t) (gaussianReal 0 (t - s)) P := hB.hasLaw_sub_of_le hst

/-- For continuous `B` and `s ≤ t`, `weightedWienerIncrement B s t` has law `N(0, (t - s)³ / 3)`. -/
public theorem hasLaw_weightedWienerIncrement (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (weightedWienerIncrement B s t)
      (gaussianReal 0 ((((t : ℝ) - s) ^ 3 / 3).toNNReal)) P :=
  have : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  hasLaw_of_ae_eq_wienerIntegralL2 hB
    (hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc hst (coeFn_weightedKernelLp s t))
    (by positivity) (norm_weightedKernelLp_sq hst)

/-- For `s ≤ t` and `m ≠ 0`, `approxWeightedWienerIncrement B s t m` has centered Gaussian law
`N(0, (t - s)³ (m + 1) (2 m + 1) / (6 m²))`. -/
public theorem hasLaw_approxWeightedWienerIncrement (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    HasLaw (approxWeightedWienerIncrement B s t m)
      (gaussianReal 0
        ((((t : ℝ) - s) ^ 3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (6 * (m : ℝ) ^ 2)).toNNReal))
      P :=
  have : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  hasLaw_of_ae_eq_wienerIntegralL2 hB
    (approxWeightedWienerIncrement_ae_eq_wienerIntegralL2 hB hst hm)
    (by positivity) (norm_approxKernelLp_sq hst hm)

/-- For continuous `B` and `s ≤ t`, `weightedWienerIncrement B s t` belongs to `Lᵖ(P)` (`p ≠ ∞`). -/
public theorem memLp_weightedWienerIncrement (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (weightedWienerIncrement B s t) p P :=
  (hB.hasLaw_weightedWienerIncrement hc hst).memLp (memLp_id_gaussianReal' p hp)

/-- `L²(P)` class equality for `weightedWienerIncrement B s t` and `hB.wienerIntegralL2 t kLp`. -/
public theorem toLp_weightedWienerIncrement_eq_wienerIntegralL2 (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {kLp : Lp ℝ 2 (timeMeasure t)} (hkLp : ⇑kLp =ᵐ[timeMeasure t]
      fun r : ℝ≥0 ↦ (Set.Ioc s t).indicator (fun u : ℝ≥0 ↦ (u : ℝ) - s) r) :
    (hB.memLp_weightedWienerIncrement hc hst (by simp)).toLp (weightedWienerIncrement B s t) =
      hB.wienerIntegralL2 t kLp :=
  Lp.ext ((MemLp.coeFn_toLp _).trans
    (hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc hst hkLp))

/-- `L²(P)` class equality for `weightedWienerIncrement B s t` against the difference of
`hB.wienerIntegralL2` on `[0, t]` and `[0, s]`. -/
public theorem toLp_weightedWienerIncrement_eq_wienerIntegralL2_sub (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    (hB.memLp_weightedWienerIncrement hc hst (by simp)).toLp (weightedWienerIncrement B s t) =
      hB.wienerIntegralL2 t ((IsPreBrownianReal.memLp_continuous_timeMeasure t
            (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).toLp _) -
        hB.wienerIntegralL2 s ((IsPreBrownianReal.memLp_continuous_timeMeasure s
            (by fun_prop : Continuous fun r : ℝ≥0 ↦ (r : ℝ) - s)).toLp _) :=
  Lp.ext ((MemLp.coeFn_toLp _).trans
    (hB.weightedWienerIncrement_ae_eq_wienerIntegralL2_sub hc s t))

/-- `approxWeightedWienerIncrement B s t m` belongs to `Lᵖ(P)` for every `p ≠ ∞`. -/
public theorem memLp_approxWeightedWienerIncrement (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (m : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (approxWeightedWienerIncrement B s t m) p P := by
  simp_rw [approxWeightedWienerIncrement_def, smul_eq_mul]
  exact ((hB.memLp_eval t hp).const_mul _).sub
    ((memLp_finsetSum (Finset.univ : Finset (Fin m)) fun ℓ _ ↦ hB.memLp_eval _ hp).const_mul _)

/-- Exact cross-covariance `E[(B_t - B_s) · weightedWienerIncrement B s t] = (t - s)² / 2`. -/
public theorem integral_wienerIncrement_mul_weightedWienerIncrement (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, wienerIncrement B s t ω * weightedWienerIncrement B s t ω ∂P =
      ((t : ℝ) - s) ^ 2 / 2 := by
  let indLp : Lp ℝ 2 (timeMeasure t) :=
    indicatorConstLp 2 (s := Ioc s t) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
  have hind_ae : wienerIncrement B s t =ᵐ[P] ⇑(hB.wienerIntegralL2 t indLp) := by
    rw [show hB.wienerIntegralL2 t indLp = hB.toL2 t - hB.toL2 s by
      simpa [indLp, min_eq_left hst] using hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le t hst 1]
    filter_upwards [Lp.coeFn_sub (hB.toL2 t) (hB.toL2 s), hB.coeFn_toL2 t, hB.coeFn_toL2 s]
      with ω hsub ht hs
    rw [wienerIncrement_apply, hsub, Pi.sub_apply, ht, hs]
  rw [integral_congr_ae (g := fun ω ↦ ⟪(hB.wienerIntegralL2 t indLp) ω,
      (hB.wienerIntegralL2 t (weightedKernelLp s t)) ω⟫_ℝ) (by
    filter_upwards [hind_ae,
      hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc hst (coeFn_weightedKernelLp s t)]
      with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]),
    ← L2.inner_def, hB.inner_wienerIntegralL2, L2.inner_def,
    integral_congr_ae (g := fun r : ℝ≥0 ↦ (max 0 ((r : ℝ) - s)) ^ 1) (by
      filter_upwards [indicatorConstLp_coeFn (μ := timeMeasure t) (p := 2) (hs := measurableSet_Ioc)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ)), ae_weightedKernelLp_eq_max_sub s t,
        (timeMeasure_def t) ▸ ae_restrict_mem measurableSet_Ioc] with r h1 h2 hrt
      rw [h1, h2, RCLike.inner_apply, conj_trivial, pow_one]; by_cases hrs : s < r
      · simp [show r ∈ Ioc s t from ⟨hrs, hrt.2⟩]
      · simp [max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (le_of_not_gt hrs)))]),
    integral_timeMeasure_max_sub_pow hst 0]; norm_num

/-- Every raw Wiener increment `wienerIncrement B s t` of a pre-Brownian motion has zero mean. -/
public theorem integral_wienerIncrement_eq_zero (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫ ω, wienerIncrement B s t ω ∂P = 0 := by
  simp_rw [wienerIncrement_apply]
  rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s),
    hB.integral_eval t, hB.integral_eval s, sub_self]

/-- For `m ≠ 0`, `approxWeightedWienerIncrement B s t m` has zero mean. -/
public theorem integral_approxWeightedWienerIncrement_eq_zero (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) {m : ℕ} (hm : m ≠ 0) : ∫ ω, approxWeightedWienerIncrement B s t m ω ∂P = 0 := by
  simp_rw [approxWeightedWienerIncrement_eq_sum_sub B s t hm, smul_eq_mul, integral_const_mul]
  rw [integral_finsetSum Finset.univ
    (f := fun (ℓ : Fin m) ω ↦ B t ω - B (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω)
    (fun ℓ _ ↦ (hB.integrable_eval t).sub (hB.integrable_eval _))]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
    hB.integral_wienerIncrement_eq_zero _ t)

/-- For continuous `B` and `s ≤ t`, `weightedWienerIncrement B s t` has zero mean. -/
public theorem integral_weightedWienerIncrement_eq_zero (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, weightedWienerIncrement B s t ω ∂P = 0 := by
  rw [integral_congr_ae (hB.weightedWienerIncrement_ae_eq_wienerIntegralL2 hc hst
    (coeFn_weightedKernelLp s t))]
  exact hB.integral_wienerIntegralL2_eq_zero t _

end IsPreBrownianReal

end WienerIBP

/-! ### 4. Measurability, independence from `ℱ s`, and product-expectation factorization -/

section CylindricalFiltration

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma comap_pi_sub_le_filtration (hβ : IsCylindricalPreBrownian ℱ β P)
    {u v : ℝ≥0} (huv : u ≤ v) :
    MeasurableSpace.comap (fun ω (j : κ) ↦ β j v ω - β j u ω) inferInstance ≤ ℱ v :=
  Measurable.comap_le (@measurable_pi_iff Ω κ _ (ℱ v) _ _ |>.mpr fun j ↦
    (hβ.adapted j v).sub ((hβ.adapted j).measurable_le huv))

/-- The σ-algebra generated by increment tuples `ω ↦ (fun j ↦ β j u ω - β j s ω)` for `u ∈ [s, t]`
is contained in `ℱ t`. -/
public theorem IsCylindricalPreBrownian.iSup_comap_sub_le
    (hβ : IsCylindricalPreBrownian ℱ β P) (s t : ℝ≥0) :
    (⨆ u ∈ Set.Icc s t,
      MeasurableSpace.comap (fun ω (j : κ) ↦ β j u ω - β j s ω) inferInstance) ≤ ℱ t :=
  iSup₂_le fun _ hu ↦ (comap_pi_sub_le_filtration hβ hu.1).trans (ℱ.mono hu.2)

/-- For any cylindrical pre-Brownian family `β`, the σ-algebra generated by all increment tuples
`ω ↦ (fun j ↦ β j u ω - β j s ω)` for `u ∈ [s, t]` is independent of `ℱ s`. -/
public theorem IsCylindricalPreBrownian.indep_iSup_comap_sub [IsProbabilityMeasure P]
    (hβ : IsCylindricalPreBrownian ℱ β P) (s t : ℝ≥0) :
    Indep (⨆ u ∈ Set.Icc s t,
      MeasurableSpace.comap (fun ω (j : κ) ↦ β j u ω - β j s ω) inferInstance) (ℱ s) P := by
  classical
  let mInc (u : ℝ≥0) := MeasurableSpace.comap (fun ω (j : κ) ↦ β j u ω - β j s ω) inferInstance
  let ℐ : Type _ := {F : Finset ℝ≥0 // (F : Set ℝ≥0) ⊆ Set.Icc s t}
  let mFin (F : ℐ) : MeasurableSpace Ω := ⨆ u ∈ F.val, mInc u
  rw [show (⨆ u ∈ Set.Icc s t, mInc u) = ⨆ F : ℐ, mFin F from
    le_antisymm (iSup₂_le fun u hu ↦ le_iSup_of_le ⟨{u}, by simpa using hu⟩
      (le_iSup₂_of_le u (Finset.mem_singleton_self u) le_rfl))
      (iSup_le fun F ↦ iSup₂_le fun u hu ↦ le_iSup₂_of_le u (F.property hu) le_rfl)]
  refine indep_iSup_of_directed_le (fun F ↦ ?_)
    (fun F ↦ iSup₂_le fun u _ ↦ Measurable.comap_le (measurable_pi_iff.mpr fun j ↦
      ((hβ.adapted j u).mono (ℱ.le u) le_rfl).sub ((hβ.adapted j s).mono (ℱ.le s) le_rfl)))
    (ℱ.le s) fun F₁ F₂ ↦
      ⟨⟨F₁.val ∪ F₂.val, (Finset.coe_union F₁.val F₂.val).symm ▸ Set.union_subset F₁.property
          F₂.property⟩,
        iSup₂_le fun u hu ↦ le_iSup₂_of_le u (Finset.mem_union_left _ hu) le_rfl,
        iSup₂_le fun u hu ↦ le_iSup₂_of_le u (Finset.mem_union_right _ hu) le_rfl⟩
  let G : Finset ℝ≥0 := insert s F.val
  have hn : 0 < G.card := Finset.card_pos.mpr ⟨s, Finset.mem_insert_self s F.val⟩
  let τ : Fin G.card ↪o ℝ≥0 := G.orderEmbOfFin rfl
  have hτ0 : τ ⟨0, hn⟩ = s := by
    obtain ⟨i₀, hi₀⟩ : s ∈ Set.range τ :=
      (Finset.range_orderEmbOfFin G rfl).symm ▸ Finset.mem_insert_self s F.val
    exact le_antisymm (hi₀ ▸ τ.monotone (Nat.zero_le _ : (⟨0, hn⟩ : Fin G.card) ≤ i₀))
      ((Finset.mem_insert.mp (G.orderEmbOfFin_mem rfl _)).elim (·.symm.le) (fun h ↦
          (F.property h).1))
  let stepMS (k : ℕ) : MeasurableSpace Ω :=
    if hk : k + 1 < G.card then MeasurableSpace.comap
      (fun ω (j : κ) ↦ β j (τ ⟨k + 1, hk⟩) ω - β j (τ ⟨k, Nat.lt_of_succ_lt hk⟩) ω) inferInstance
    else ⊥
  let prefixMS (k : ℕ) : MeasurableSpace Ω := ⨆ i ∈ Finset.range k, stepMS i
  have hprefix (k : ℕ) (hk : k < G.card) :
      Indep (prefixMS k) (ℱ s) P ∧ prefixMS k ≤ ℱ (τ ⟨k, hk⟩) := by
    induction k with
    | zero => rw [show prefixMS 0 = ⊥ by simp [prefixMS]]; exact ⟨indep_bot_left (ℱ s), bot_le⟩
    | succ k ih =>
      obtain ⟨ih_indep, ih_le⟩ := ih (Nat.lt_of_succ_lt hk)
      have hstep_ind : Indep (stepMS k) (ℱ (τ ⟨k, Nat.lt_of_succ_lt hk⟩)) P := by
        simp only [stepMS, hk, ↓reduceDIte]; exact hβ.indep_pi_sub (τ.monotone (Nat.le_succ k))
      have hstep_le : stepMS k ≤ ℱ (τ ⟨k + 1, hk⟩) := by
        simp only [stepMS, hk, ↓reduceDIte]
        exact comap_pi_sub_le_filtration hβ (τ.monotone (Nat.le_succ k))
      have hsplit : prefixMS (k + 1) = prefixMS k ⊔ stepMS k :=
        le_antisymm
          (iSup₂_le fun i hi ↦
            (lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).elim
              (fun hik ↦ le_trans (le_iSup₂ (f := fun j _ ↦ stepMS j) i
                (Finset.mem_range.mpr hik)) le_sup_left)
              (fun h ↦ h ▸ le_sup_right))
          (sup_le (iSup₂_le fun i hi ↦ le_iSup₂_of_le i
            (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self k))) le_rfl)
            (le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_self k)) le_rfl))
      rw [hsplit]
      exact ⟨ih_indep.sup_left (indep_of_indep_of_le_right hstep_ind
          (sup_le ih_le (ℱ.mono (hτ0 ▸ τ.monotone (Nat.zero_le _ : (⟨0, hn⟩ : Fin G.card) ≤ _)))))
        (ih_le.trans (ℱ.le _)) (hstep_le.trans (ℱ.le _)) (ℱ.le s),
        sup_le (ih_le.trans (ℱ.mono (τ.monotone (Nat.le_succ k)))) hstep_le⟩
  refine indep_of_indep_of_le_left (hprefix (G.card - 1) (Nat.sub_lt hn Nat.one_pos)).1
    (iSup₂_le fun u hu ↦ ?_)
  obtain ⟨i, hi⟩ : u ∈ Set.range τ :=
    (Finset.range_orderEmbOfFin G rfl).symm ▸ Finset.mem_insert_of_mem hu
  refine Measurable.comap_le
    (@measurable_pi_iff Ω κ _ (prefixMS (G.card - 1)) _ _ |>.mpr fun j ↦ ?_)
  let stepFn (r : ℕ) (ω : Ω) : ℝ :=
    if hr : r + 1 < G.card then β j (τ ⟨r + 1, hr⟩) ω - β j (τ ⟨r, Nat.lt_of_succ_lt hr⟩) ω else 0
  rw [show (fun ω ↦ β j u ω - β j s ω) = fun ω ↦ ∑ r ∈ Finset.range i.val, stepFn r ω by
    ext ω; rw [← hi, ← hτ0]
    have hsum := Finset.sum_range_sub (fun r ↦ if hr : r < G.card then β j
        (τ ⟨r, hr⟩) ω else 0) i.val
    simp only [i.isLt, hn, ↓reduceDIte] at hsum; rw [← hsum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 :=
      Nat.add_lt_of_lt_sub ((Finset.mem_range.mp hr).trans_le (Nat.le_sub_one_of_lt i.isLt))
    simp [stepFn, hr1, Nat.lt_of_succ_lt hr1]]
  refine (Finset.stronglyMeasurable_fun_sum (Finset.range i.val) fun r hr ↦ ?_).measurable
  have hr_lt : r < G.card - 1 := (Finset.mem_range.mp hr).trans_le (Nat.le_sub_one_of_lt i.isLt)
  have hr1 : r + 1 < G.card := Nat.add_lt_of_lt_sub hr_lt
  let tup (ω : Ω) (k : κ) : ℝ := β k (τ ⟨r + 1, hr1⟩) ω - β k (τ ⟨r, Nat.lt_of_succ_lt hr1⟩) ω
  have hterm : Measurable[stepMS r] (stepFn r) := by
    rw [show stepMS r = MeasurableSpace.comap tup inferInstance by simp [stepMS, hr1, tup],
      show stepFn r = (fun f : κ → ℝ ↦ f j) ∘ tup by ext ω; simp [stepFn, hr1, tup]]
    exact (measurable_pi_apply j).comp (comap_measurable tup)
  exact (hterm.mono (le_iSup₂_of_le r (Finset.mem_range.mpr hr_lt) le_rfl)
    le_rfl).stronglyMeasurable

/-- Coordinate `approxWeightedWienerIncrement` is strongly measurable with respect to the joint
increment σ-algebra on `[s, t]` (`s ≤ t`, `m ≠ 0`). -/
public theorem stronglyMeasurable_iSup_comap_approxWeightedWienerIncrement
    (β : κ → ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) (j : κ) :
    StronglyMeasurable[⨆ u ∈ Set.Icc s t,
        MeasurableSpace.comap (fun ω (k : κ) ↦ β k u ω - β k s ω) inferInstance]
      (approxWeightedWienerIncrement (β j) s t m) := by
  let ℐ := ⨆ u ∈ Set.Icc s t,
    MeasurableSpace.comap (fun ω (k : κ) ↦ β k u ω - β k s ω) inferInstance
  have hm_u (u : ℝ≥0) (hu : u ∈ Set.Icc s t) :
      StronglyMeasurable[ℐ] (fun ω ↦ β j u ω - β j s ω) :=
    ((measurable_pi_apply j).comp
      (comap_measurable (fun ω (k : κ) ↦ β k u ω - β k s ω))).stronglyMeasurable.mono
      (le_iSup₂_of_le u hu le_rfl)
  rw [show approxWeightedWienerIncrement (β j) s t m = fun ω ↦
      (((t : ℝ) - s) / m) * ∑ ℓ : Fin m,
        ((β j t ω - β j s ω) - (β j (s + (ℓ : ℝ≥0) * ((t - s) / m)) ω - β j s ω)) by
    ext ω; rw [approxWeightedWienerIncrement_eq_sum_sub (β j) s t hm ω, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun ℓ _ ↦
    (hm_u t ⟨hst, le_rfl⟩).sub (hm_u _ ⟨le_self_add, equidistant_grid_le hst ℓ⟩)).const_mul _

end CylindricalFiltration
end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section ScalarFilteredAndOrthogonality

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integral_mul_eq_zero_of_indepFun {s t : ℝ≥0} {Y X : Ω → ℝ}
    (hind : IndepFun X Y P) (hY_mean : ∫ ω, Y ω ∂P = 0)
    (hX : StronglyMeasurable[ℱ s] X) (hY : StronglyMeasurable[ℱ t] Y) :
    ∫ ω, X ω * Y ω ∂P = 0 := by
  rw [hind.integral_fun_mul_eq_mul_integral (hX.mono (ℱ.le s)).aestronglyMeasurable
    (hY.mono (ℱ.le t)).aestronglyMeasurable, hY_mean, mul_zero]

private lemma integral_mul_abs_pow_of_indep {f Y : Ω → ℝ} {s t : ℝ≥0}
    (hind : Indep (MeasurableSpace.comap Y inferInstance) (ℱ s) P) (hY : StronglyMeasurable[ℱ t] Y)
    (p : ℕ) (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * |Y ω| ^ p ∂P = (∫ ω, f ω ∂P) * ∫ ω, |Y ω| ^ p ∂P := by
  have hg := (continuous_abs.pow p).stronglyMeasurable.comp_measurable (comap_measurable Y)
  exact ((IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le hind.symm hf.measurable.comap_le
      hg.measurable.comap_le)).integral_fun_mul_eq_mul_integral
    (hf.mono (ℱ.le s)).aestronglyMeasurable
    (hg.mono (hY.mono (ℱ.le t)).measurable.comap_le).aestronglyMeasurable

/-- The σ-algebra generated by all increments `B u - B s` (`u ∈ [s, t]`) is independent of `ℱ s`. -/
public theorem indep_iSup_comap_sub (hB : IsFilteredPreBrownianReal ℱ B P) (s t : ℝ≥0) :
    Indep (⨆ u ∈ Set.Icc s t, MeasurableSpace.comap (fun ω ↦ B u ω - B s ω) inferInstance)
      (ℱ s) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine indep_of_indep_of_le_left
    ((isCylindricalPreBrownian_const_of_unique (κ := Unit) hB).indep_iSup_comap_sub s t)
    (iSup₂_le fun u hu ↦ le_iSup₂_of_le u hu ?_)
  rw [show (fun ω ↦ B u ω - B s ω) =
    (fun x : Unit → ℝ ↦ x ()) ∘ fun ω (_ : Unit) ↦ B u ω - B s ω from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le

/-- For `s ≤ t`, `wienerIncrement B s t` is `ℱ t`-strongly measurable. -/
public theorem stronglyMeasurable_wienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[ℱ t] (wienerIncrement B s t) :=
  (hB.adapted t).stronglyMeasurable.sub (hB.adapted.stronglyAdapted.stronglyMeasurable_le hst)

/-- For `s ≤ t`, `approxWeightedWienerIncrement B s t m` is `ℱ t`-strongly measurable. -/
public theorem stronglyMeasurable_approxWeighted (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    StronglyMeasurable[ℱ t] (approxWeightedWienerIncrement B s t m) := by
  simp_rw [approxWeightedWienerIncrement_def, smul_eq_mul]
  exact ((hB.adapted t).stronglyMeasurable.const_mul _).sub
    ((Finset.stronglyMeasurable_fun_sum Finset.univ fun ℓ _ ↦
      hB.adapted.stronglyAdapted.stronglyMeasurable_le
        (ProbabilityTheory.equidistant_grid_le hst ℓ)).const_mul _)

/-- For `s ≤ t` and continuous `B`, `weightedWienerIncrement B s t` is `ℱ t`-strongly measurable. -/
public theorem stronglyMeasurable_weightedWienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ ω, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[ℱ t] (weightedWienerIncrement B s t) :=
  stronglyMeasurable_of_tendsto atTop
    (fun n ↦ hB.stronglyMeasurable_approxWeighted hst (n + 1))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_approxWeightedWienerIncrement hst (hc ω))

/-- For `s ≤ t`, `wienerIncrement B s t` is independent of `ℱ s`. -/
public theorem indep_wienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (wienerIncrement B s t) inferInstance) (ℱ s) P := hB.indep_sub hst

/-- For `s ≤ t` and `m ≠ 0`, `approxWeightedWienerIncrement B s t m` is independent of `ℱ s`. -/
public theorem indep_approxWeightedWienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) :
    Indep (MeasurableSpace.comap (approxWeightedWienerIncrement B s t m) inferInstance)
      (ℱ s) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact indep_of_indep_of_le_left
    ((isCylindricalPreBrownian_const_of_unique (κ := Unit) hB).indep_iSup_comap_sub s t)
    (stronglyMeasurable_iSup_comap_approxWeightedWienerIncrement
      (fun _ : Unit ↦ B) hst hm ()).measurable.comap_le

/-- For `s ≤ t` and continuous paths, `weightedWienerIncrement B s t` is independent of `ℱ s`. -/
public theorem indep_weightedWienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ ω, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (weightedWienerIncrement B s t) inferInstance) (ℱ s) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact indep_of_indep_of_le_left
    ((isCylindricalPreBrownian_const_of_unique (κ := Unit) hB).indep_iSup_comap_sub s t)
    (stronglyMeasurable_of_tendsto atTop
      (fun n ↦ stronglyMeasurable_iSup_comap_approxWeightedWienerIncrement
        (fun _ : Unit ↦ B) hst (Nat.succ_ne_zero n) ())
      (tendsto_pi_nhds.mpr fun ω ↦
        tendsto_approxWeightedWienerIncrement hst (hc ω))).measurable.comap_le

section IndepFun

variable [MeasurableSpace E]

/-- Any `ℱ s`-measurable `X` is independent of `wienerIncrement B s t` (`s ≤ t`). -/
public theorem indepFun_wienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {X : Ω → E} (hX : Measurable[ℱ s] X) :
    IndepFun X (wienerIncrement B s t) P :=
  (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (hB.indep_wienerIncrement hst).symm hX.comap_le)

/-- Any `ℱ s`-measurable `X` is independent of `approxWeightedWienerIncrement B s t m` (`m ≠ 0`). -/
public theorem indepFun_approxWeightedWienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) {X : Ω → E} (hX : Measurable[ℱ s] X) :
    IndepFun X (approxWeightedWienerIncrement B s t m) P :=
  (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (hB.indep_approxWeightedWienerIncrement hst hm).symm hX.comap_le)

/-- Any `ℱ s`-measurable `X` is independent of `weightedWienerIncrement B s t` (`s ≤ t`). -/
public theorem indepFun_weightedWienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ ω, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {X : Ω → E} (hX : Measurable[ℱ s] X) :
    IndepFun X (weightedWienerIncrement B s t) P :=
  (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (hB.indep_weightedWienerIncrement hc hst).symm hX.comap_le)

end IndepFun

/-- An `ℱ s`-measurable `X : Ω → ℝ` is orthogonal to `wienerIncrement B s t` (`s ≤ t`). -/
public theorem integral_mul_wienerIncrement_eq_zero (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {X : Ω → ℝ} (hX : StronglyMeasurable[ℱ s] X) :
    ∫ ω, X ω * wienerIncrement B s t ω ∂P = 0 :=
  integral_mul_eq_zero_of_indepFun (hB.indepFun_wienerIncrement hst hX.measurable)
    (hB.toIsPreBrownianReal.integral_wienerIncrement_eq_zero s t) hX
    (hB.stronglyMeasurable_wienerIncrement hst)

/-- An `ℱ s`-measurable `X : Ω → ℝ` is orthogonal to `approxWeightedWienerIncrement B s t m`. -/
public theorem integral_mul_approxWeighted_eq_zero (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) {X : Ω → ℝ} (hX : StronglyMeasurable[ℱ s] X) :
    ∫ ω, X ω * approxWeightedWienerIncrement B s t m ω ∂P = 0 :=
  integral_mul_eq_zero_of_indepFun (hB.indepFun_approxWeightedWienerIncrement hst hm hX.measurable)
    (hB.toIsPreBrownianReal.integral_approxWeightedWienerIncrement_eq_zero s t hm) hX
    (hB.stronglyMeasurable_approxWeighted hst m)

/-- An `ℱ s`-measurable `X : Ω → ℝ` is orthogonal to `weightedWienerIncrement B s t` (`s ≤ t`). -/
public theorem integral_mul_weightedWiener_eq_zero (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ ω, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {X : Ω → ℝ} (hX : StronglyMeasurable[ℱ s] X) :
    ∫ ω, X ω * weightedWienerIncrement B s t ω ∂P = 0 :=
  integral_mul_eq_zero_of_indepFun (hB.indepFun_weightedWienerIncrement hc hst hX.measurable)
    (hB.toIsPreBrownianReal.integral_weightedWienerIncrement_eq_zero (.of_forall hc) hst) hX
    (hB.stronglyMeasurable_weightedWienerIncrement hc hst)

/-- Product-expectation factorization of `f` against `|wienerIncrement B s t| ^ p`. -/
public theorem integral_mul_abs_pow_wienerIncrement (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) (p : ℕ) {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * |wienerIncrement B s t ω| ^ p ∂P =
      (∫ ω, f ω ∂P) * ∫ ω, |wienerIncrement B s t ω| ^ p ∂P :=
  integral_mul_abs_pow_of_indep (hB.indep_wienerIncrement hst)
    (hB.stronglyMeasurable_wienerIncrement hst) p hf

/-- Product factorization of `f` against `|approxWeightedWienerIncrement B s t m| ^ p` (`m ≠ 0`). -/
public theorem integral_mul_abs_pow_approxWeighted (hB : IsFilteredPreBrownianReal ℱ B P)
    {s t : ℝ≥0} (hst : s ≤ t) {m : ℕ} (hm : m ≠ 0) (p : ℕ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * |approxWeightedWienerIncrement B s t m ω| ^ p ∂P =
      (∫ ω, f ω ∂P) * ∫ ω, |approxWeightedWienerIncrement B s t m ω| ^ p ∂P :=
  integral_mul_abs_pow_of_indep (hB.indep_approxWeightedWienerIncrement hst hm)
    (hB.stronglyMeasurable_approxWeighted hst m) p hf

/-- Product-expectation factorization of `f` against `|weightedWienerIncrement B s t| ^ p`. -/
public theorem integral_mul_abs_pow_weightedWiener (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ ω, Continuous (fun r ↦ B r ω)) {s t : ℝ≥0} (hst : s ≤ t) (p : ℕ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f) :
    ∫ ω, f ω * |weightedWienerIncrement B s t ω| ^ p ∂P =
      (∫ ω, f ω ∂P) * ∫ ω, |weightedWienerIncrement B s t ω| ^ p ∂P :=
  integral_mul_abs_pow_of_indep (hB.indep_weightedWienerIncrement hc hst)
    (hB.stronglyMeasurable_weightedWienerIncrement hc hst) p hf

end ScalarFilteredAndOrthogonality
end TauCeti.Probability.IsFilteredPreBrownianReal
end
