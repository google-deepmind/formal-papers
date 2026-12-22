module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# GARCH(1,1) Causal Perpetuity, Kesten Exponent, and Block Decomposition

Core GARCH(1,1) squared-volatility perpetuity `ProbabilityTheory.garchSqSeries`, volatility
`ProbabilityTheory.garchVol`, almost-sure convergence under moment contraction or Kesten's
logarithmic drift, strict stationarity, existence and uniqueness of the Kesten exponent
(`ProbabilityTheory.existsUnique_kestenExponent`), finite-block decomposition
(`ProbabilityTheory.garchBlock`, `ProbabilityTheory.garchScaleVec`,
`ProbabilityTheory.garchResidVec`), and the spectral measure
`ProbabilityTheory.garchSpectralMeasure`.

## Main declarations

- `ProbabilityTheory.garchFactor`, `ProbabilityTheory.garchSqSeries`, `ProbabilityTheory.garchVol`,
  `ProbabilityTheory.ae_summable_garchSqTerms_of_rpow_lt_one`,
  `ProbabilityTheory.ae_summable_garchSqTerms_of_integral_log_neg`,
  `ProbabilityTheory.ae_garchVol_sq_recurrence`,
  `ProbabilityTheory.identDistrib_garchVol_shift`,
  `ProbabilityTheory.isStationaryProcess_garchVol`.
- `ProbabilityTheory.kestenMomentFun`, `ProbabilityTheory.convexOn_kestenMomentFun`,
  `ProbabilityTheory.continuousOn_kestenMomentFun`,
  `ProbabilityTheory.existsUnique_kestenExponent`,
  `ProbabilityTheory.kestenMomentFun_lt_one_of_mem_Ioo`,
  `ProbabilityTheory.one_lt_kestenExponent_of_integral_lt_one`,
  `ProbabilityTheory.kestenLogMoment_pos`.
- `ProbabilityTheory.garchBlock`, `ProbabilityTheory.garchScaleVec`,
  `ProbabilityTheory.garchResidVec`, `ProbabilityTheory.garchSpectralMeasure`,
  `ProbabilityTheory.ae_garchBlock_sq_eq`, `ProbabilityTheory.ae_norm_garchBlock_sub_smul_le`,
  `ProbabilityTheory.indepFun_garchVol_neg_scale_resid`,
  `ProbabilityTheory.integrable_norm_garchScale_and_resid_rpow`.

## Source correspondence

Developed for the one-dimensional GARCH(1,1) volatility theory of Kesten (1973), Goldie (1991),
Basrak–Davis–Mikosch (2002), and Mikosch–Rezapour (2013) (`sec:garch-basic`).

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Causal GARCH(1,1) Perpetuity, Convergence, Recurrence, and Stationarity -/

section CausalProcess

variable {Ω : Type*}

/-- Multiplicative random coefficient $A_v(\omega) = \alpha_1 \xi_v(\omega)^2 + \beta_1$. -/
def garchFactor (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) : ℝ :=
  α₁ * (ξ v ω) ^ 2 + β₁

/-- Definitional unfolding of `ProbabilityTheory.garchFactor`. -/
theorem garchFactor_def (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    garchFactor α₁ β₁ ξ v ω = α₁ * (ξ v ω) ^ 2 + β₁ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchFactor`. -/
@[simp, grind =]
theorem garchFactor_apply (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    garchFactor α₁ β₁ ξ v ω = α₁ * (ξ v ω) ^ 2 + β₁ := rfl

/-- Lower bound `β₁ ≤ garchFactor α₁ β₁ ξ v ω` when `0 ≤ α₁`. -/
theorem garchFactor_ge {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    β₁ ≤ garchFactor α₁ β₁ ξ v ω :=
  le_add_of_nonneg_left (mul_nonneg hα₁ (sq_nonneg _))

/-- Strict positivity `0 < garchFactor α₁ β₁ ξ v ω` when `0 ≤ α₁` and `0 < β₁`. -/
theorem garchFactor_pos {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁)
    (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) : 0 < garchFactor α₁ β₁ ξ v ω :=
  lt_of_lt_of_le hβ₁ (garchFactor_ge hα₁ ξ v ω)

/-- Causal GARCH(1,1) squared-volatility perpetuity
$Z_v^2 = \alpha_0(1 + \sum_{k=0}^\infty \prod_{j=0}^k (\alpha_1 \xi_{v-1-j}^2 + \beta_1))$. -/
def garchSqSeries (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) : ℝ :=
  α₀ * (1 + ∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω)

/-- Definitional unfolding of `ProbabilityTheory.garchSqSeries`. -/
theorem garchSqSeries_def (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    garchSqSeries α₀ α₁ β₁ ξ v ω = α₀ * (1 + ∑' k : ℕ,
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchSqSeries`. -/
@[simp, grind =]
theorem garchSqSeries_apply (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    garchSqSeries α₀ α₁ β₁ ξ v ω = α₀ * (1 + ∑' k : ℕ,
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω) := rfl

/-- Causal GARCH(1,1) volatility process $Z_v = \sqrt{Z_v^2}$. -/
def garchVol (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) : ℝ :=
  Real.sqrt (garchSqSeries α₀ α₁ β₁ ξ v ω)

/-- Definitional unfolding of `ProbabilityTheory.garchVol`. -/
theorem garchVol_def (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    garchVol α₀ α₁ β₁ ξ v ω = Real.sqrt (garchSqSeries α₀ α₁ β₁ ξ v ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchVol`. -/
@[simp, grind =]
theorem garchVol_apply (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    garchVol α₀ α₁ β₁ ξ v ω = Real.sqrt (garchSqSeries α₀ α₁ β₁ ξ v ω) := rfl

private lemma garchTerm_nonneg {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    (ξ : ℤ → Ω → ℝ) (v : ℤ) (k : ℕ) (ω : Ω) :
    0 ≤ ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω :=
  Finset.prod_nonneg fun _ _ ↦ add_nonneg (mul_nonneg hα₁ (sq_nonneg _)) hβ₁

/-- Pointwise lower bound `α₀ ≤ garchSqSeries α₀ α₁ β₁ ξ v ω` when `0 ≤ α₀, α₁, β₁`. -/
theorem garchSqSeries_ge {α₀ α₁ β₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) : α₀ ≤ garchSqSeries α₀ α₁ β₁ ξ v ω := by
  have hts : 0 ≤ ∑' k : ℕ, ∏ j ∈ Finset.range (k + 1),
      garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω :=
    tsum_nonneg fun k ↦ garchTerm_nonneg hα₁ hβ₁ ξ v k ω
  rw [garchSqSeries_apply]; nlinarith

/-- Nonnegativity of `ProbabilityTheory.garchVol`. -/
theorem garchVol_nonneg (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    0 ≤ garchVol α₀ α₁ β₁ ξ v ω := Real.sqrt_nonneg _

/-- Exact squaring identity `(garchVol α₀ α₁ β₁ ξ v ω) ^ 2 = garchSqSeries α₀ α₁ β₁ ξ v ω`. -/
theorem garchVol_sq {α₀ α₁ β₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    (ξ : ℤ → Ω → ℝ) (v : ℤ) (ω : Ω) :
    (garchVol α₀ α₁ β₁ ξ v ω) ^ 2 = garchSqSeries α₀ α₁ β₁ ξ v ω :=
  Real.sq_sqrt (hα₀.trans (garchSqSeries_ge hα₀ hα₁ hβ₁ ξ v ω))

/-- Pointwise causal GARCH(1,1) recurrence identity whenever the perpetuity at `v - 1` converges. -/
theorem garchSqSeries_recurrence_of_summable {α₀ α₁ β₁ : ℝ} {ξ : ℤ → Ω → ℝ} {v : ℤ} {ω : Ω}
    (hs : Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - 1 - (j : ℤ)) ω)) :
    garchSqSeries α₀ α₁ β₁ ξ v ω =
      α₀ + garchSqSeries α₀ α₁ β₁ ξ (v - 1) ω * garchFactor α₁ β₁ ξ (v - 1) ω := by
  let A := garchFactor α₁ β₁ ξ
  let f : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range (k + 1), A (v - 1 - (j : ℤ)) ω
  have hf_succ (k : ℕ) : f (k + 1) =
      (∏ j ∈ Finset.range (k + 1), A (v - 1 - 1 - (j : ℤ)) ω) * A (v - 1) ω := by
    dsimp only [f]; rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp (by
    simp_rw [hf_succ]; exact hs.mul_right (A (v - 1) ω))
  have htsum_eq : ∑' k : ℕ, f k = A (v - 1) ω +
      (∑' k : ℕ, ∏ j ∈ Finset.range (k + 1), A (v - 1 - 1 - (j : ℤ)) ω) * A (v - 1) ω := by
    rw [hf_sum.tsum_eq_zero_add, show f 0 = A (v - 1) ω by simp [f]]
    congr 1; simp_rw [hf_succ, tsum_mul_right]
  rw [garchSqSeries_apply, garchSqSeries_apply, htsum_eq]; ring

section MeasurabilityAndConvergence

variable [MeasurableSpace Ω]

private lemma measurable_nonneg_tsum {f : ℕ → Ω → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k ω, 0 ≤ f k ω) : Measurable (fun ω ↦ ∑' k : ℕ, f k ω) := by
  have heq : (fun ω ↦ ∑' k : ℕ, f k ω) =
      fun ω ↦ (∑' k : ℕ, ENNReal.ofReal (f k ω)).toReal := by
    ext ω; by_cases hs : Summable (fun k ↦ f k ω)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf_nn k ω) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ hf_nn k ω)]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : ∑' k : ℕ, ENNReal.ofReal (f k ω) = ⊤ := by
        by_contra hne
        exact hs ((ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (hf_nn k ω))
      rw [htop, ENNReal.toReal_top]
  rw [heq]; simp_rw [tsum_eq_iSup_sum]
  exact (Measurable.iSup fun s ↦ s.measurable_fun_sum fun k _ ↦
    (hf_meas k).ennreal_ofReal).ennreal_toReal

/-- Measurability of `garchFactor α₁ β₁ ξ v`. -/
theorem measurable_garchFactor (α₁ β₁ : ℝ) {ξ : ℤ → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u))
    (v : ℤ) : Measurable (garchFactor α₁ β₁ ξ v) :=
  ((hξ v).pow_const 2 |>.const_mul α₁).add_const β₁

/-- Measurability of `garchSqSeries α₀ α₁ β₁ ξ v` when `0 ≤ α₁` and `0 ≤ β₁`. -/
theorem measurable_garchSqSeries (α₀ : ℝ) {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    {ξ : ℤ → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u)) (v : ℤ) :
    Measurable (garchSqSeries α₀ α₁ β₁ ξ v) :=
  (measurable_const.add (measurable_nonneg_tsum
    (fun _ ↦ Finset.measurable_fun_prod _ fun _ _ ↦ measurable_garchFactor α₁ β₁ hξ _)
    (fun k ω ↦ garchTerm_nonneg hα₁ hβ₁ ξ v k ω))).const_mul α₀

/-- Measurability of `garchVol α₀ α₁ β₁ ξ v` when `0 ≤ α₁` and `0 ≤ β₁`. -/
theorem measurable_garchVol (α₀ : ℝ) {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    {ξ : ℤ → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u)) (v : ℤ) :
    Measurable (garchVol α₀ α₁ β₁ ξ v) :=
  (measurable_garchSqSeries α₀ hα₁ hβ₁ hξ v).sqrt

lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  rw [Real.rpow_def_of_pos (Finset.prod_pos hf), Real.log_prod fun i hi ↦ (hf i hi).ne',
    Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi ↦ (Real.rpow_def_of_pos (hf i hi) r).symm

/-- Almost-sure convergence of the causal GARCH(1,1) perpetuity uniformly over all `v : ℤ` under
a fractional moment contraction `E[A₀ ^ s] < 1` (`0 < s ≤ 1`), including `α₁ + β₁ < 1` at
`s = 1`. -/
theorem ae_summable_garchSqTerms_of_rpow_lt_one {P : Measure Ω}
    {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ s) P)
    (hA_lt : ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P < 1) :
    ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω) := by
  have := hξ_ind.isProbabilityMeasure; rw [ae_all_iff]; intro v
  let A := garchFactor α₁ β₁ ξ
  have hA_pos : ∀ u ω, 0 < A u ω := garchFactor_pos hα₁ hβ₁ ξ
  have hmA : Measurable (fun x : ℝ ↦ α₁ * x ^ 2 + β₁) := by fun_prop
  set r : ℝ := ∫ ω, (A 0 ω) ^ s ∂P
  have hr_nn : 0 ≤ r := integral_nonneg fun ω ↦ Real.rpow_nonneg (hA_pos 0 ω).le s
  have hterm (k : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((∏ j ∈ Finset.range (k + 1), A (v - 1 - (j : ℤ)) ω) ^ s) ∂P =
        ENNReal.ofReal (r ^ (k + 1)) := by
    have hinj : Function.Injective (fun j : ℕ ↦ v - 1 - (j : ℤ)) := fun a b h ↦ by
      dsimp at h; omega
    have hX_ind : iIndepFun
        (fun (j : ℕ) (ω : Ω) ↦ ENNReal.ofReal ((A (v - 1 - (j : ℤ)) ω) ^ s)) P :=
      (hξ_ind.comp (fun _ x ↦ α₁ * x ^ 2 + β₁) (fun _ ↦ hmA)).precomp hinj |>.comp
        (fun _ a ↦ ENNReal.ofReal (a ^ s)) (fun _ ↦ by fun_prop)
    have hprod_eq (ω : Ω) :
        ENNReal.ofReal ((∏ j ∈ Finset.range (k + 1), A (v - 1 - (j : ℤ)) ω) ^ s) =
          ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal ((A (v - 1 - (j : ℤ)) ω) ^ s) := by
      rw [finset_prod_rpow_of_pos _ (fun _ _ ↦ hA_pos _ ω),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hA_pos _ ω).le s]
    simp_rw [hprod_eq]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (k + 1))
      (fun j ω ↦ ENNReal.ofReal ((A (v - 1 - (j : ℤ)) ω) ^ s)) hX_ind
      (fun j ↦ ((measurable_garchFactor α₁ β₁ hξ_meas _).pow_const s).ennreal_ofReal)]
    have hfac (j : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((A (v - 1 - (j : ℤ)) ω) ^ s) ∂P = ENNReal.ofReal r := by
      have hid : IdentDistrib (fun ω ↦ (A (v - 1 - (j : ℤ)) ω) ^ s)
          (fun ω ↦ (A 0 ω) ^ s) P P :=
        ((hξ_id (v - 1 - (j : ℤ)) 0).comp hmA).comp (measurable_id.pow_const s)
      rw [← ofReal_integral_eq_lintegral_ofReal (hid.integrable_iff.mpr hA_int)
        (ae_of_all P fun ω ↦ Real.rpow_nonneg (hA_pos _ ω).le s), hid.integral_eq]
    simp_rw [hfac, Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow hr_nn]
  have htsum_lt : ∫⁻ ω, ∑' k : ℕ,
      ENNReal.ofReal ((∏ j ∈ Finset.range (k + 1), A (v - 1 - (j : ℤ)) ω) ^ s) ∂P < ⊤ := by
    rw [lintegral_tsum fun k ↦ ((Finset.measurable_fun_prod _ fun j _ ↦
      measurable_garchFactor α₁ β₁ hξ_meas _).pow_const s).ennreal_ofReal.aemeasurable]
    rw [tsum_congr hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr_nn (k + 1))
      ((summable_geometric_of_lt_one hr_nn hA_lt).comp_injective Nat.succ_injective)]
    exact ENNReal.ofReal_lt_top
  have hens_meas : Measurable (fun ω ↦ ∑' k : ℕ,
      ENNReal.ofReal ((∏ j ∈ Finset.range (k + 1), A (v - 1 - (j : ℤ)) ω) ^ s)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun F ↦ F.measurable_fun_sum fun k _ ↦
      ((Finset.measurable_fun_prod _ fun _ _ ↦
        measurable_garchFactor α₁ β₁ hξ_meas _).pow_const s).ennreal_ofReal
  filter_upwards [ae_lt_top hens_meas htsum_lt.ne] with ω hω_lt
  have hsum_s : Summable (fun k : ℕ ↦
      (∏ j ∈ Finset.range (k + 1), A (v - 1 - (j : ℤ)) ω) ^ s) :=
    (ENNReal.summable_toReal hω_lt.ne).congr fun k ↦
      ENNReal.toReal_ofReal (Real.rpow_nonneg (garchTerm_nonneg hα₁ hβ₁.le ξ v k ω) s)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hsum_s.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one))
  refine (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le
    (fun k ↦ garchTerm_nonneg hα₁ hβ₁.le ξ v (k + K) ω) (fun k ↦ ?_)
    ((summable_nat_add_iff K).mpr hsum_s))
  have hx_lt1 : ∏ j ∈ Finset.range (k + K + 1), A (v - 1 - (j : ℤ)) ω ≤ 1 := by
    by_contra! hgt
    exact absurd (Real.one_le_rpow hgt.le hs0.le)
      (not_le_of_gt (hK (k + K) (Nat.le_add_left K k)))
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (Finset.prod_pos fun _ _ ↦ hA_pos _ ω) hx_lt1 hs1

/-- Almost-sure convergence of the causal GARCH(1,1) perpetuity uniformly over all `v : ℤ` under
Kesten's logarithmic drift condition `E[log A₀] < 0`, via the strong law of large numbers. -/
theorem ae_summable_garchSqTerms_of_integral_log_neg {P : Measure Ω}
    {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ}
    (_hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0) :
    ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω) := by
  rw [ae_all_iff]; intro v
  let A := garchFactor α₁ β₁ ξ
  have hA_pos : ∀ u ω, 0 < A u ω := garchFactor_pos hα₁ hβ₁ ξ
  let X : ℕ → Ω → ℝ := fun j ω ↦ Real.log (A (v - 1 - (j : ℤ)) ω)
  have hinj : Function.Injective (fun j : ℕ ↦ v - 1 - (j : ℤ)) := fun a b h ↦ by
    dsimp at h; omega
  have hm_log : Measurable (fun u : ℝ ↦ Real.log (α₁ * u ^ 2 + β₁)) := by fun_prop
  have hX0_id : IdentDistrib (X 0) (fun ω ↦ Real.log (A 0 ω)) P P := (hξ_id _ 0).comp hm_log
  have hslln := strong_law_ae_real X (hX0_id.integrable_iff.mpr hlog_int)
    (fun _ _ hij ↦ ((hξ_ind.precomp hinj).comp (fun _ ↦ fun u ↦ Real.log (α₁ * u ^ 2 + β₁))
      (fun _ ↦ hm_log)).indepFun hij) (fun _ ↦ (hξ_id _ _).comp hm_log)
  rw [hX0_id.integral_eq] at hslln
  filter_upwards [hslln] with ω hω
  set μ : ℝ := ∫ ω, Real.log (A 0 ω) ∂P
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hω.eventually (Iio_mem_nhds (by linarith : μ < μ / 2)))
  let r : ℝ := Real.exp (μ / 2)
  have hinjK : Function.Injective (fun k : ℕ ↦ k + K + 1) := fun a b h ↦ by dsimp at h; omega
  refine (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le
    (fun k ↦ garchTerm_nonneg hα₁ hβ₁.le ξ v (k + K) ω) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos (μ / 2)).le
      (Real.exp_lt_one_iff.mpr (by linarith : μ / 2 < 0))).comp_injective hinjK))
  have hpos_n : (0 : ℝ) < ((k + K + 1 : ℕ) : ℝ) := by positivity
  have hsum_le : ∑ j ∈ Finset.range (k + K + 1), X j ω ≤ (k + K + 1 : ℕ) * (μ / 2) :=
    ((div_lt_iff₀ hpos_n).mp (hK (k + K + 1) (by omega))).le.trans_eq (mul_comm _ _)
  have hprod_eq : ∏ j ∈ Finset.range (k + K + 1), A (v - 1 - (j : ℤ)) ω =
      Real.exp (∑ j ∈ Finset.range (k + K + 1), X j ω) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hA_pos _ ω)).symm
  rw [hprod_eq]
  refine (Real.exp_le_exp.mpr hsum_le).trans_eq ?_
  have heq_r : r ^ (k + K + 1) = Real.exp (((k + K + 1 : ℕ) : ℝ) * (μ / 2)) := by
    dsimp only [r]; rw [Real.exp_natCast_mul]
  exact heq_r.symm

/-- Almost-sure causal GARCH(1,1) volatility recurrence
$Z_v^2 = \alpha_0 + Z_{v-1}^2 (\alpha_1 \xi_{v-1}^2 + \beta_1)$ for all $v \in \mathbb{Z}$. -/
theorem ae_garchVol_sq_recurrence {P : Measure Ω} {α₀ α₁ β₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω)) :
    ∀ᵐ ω ∂P, ∀ v : ℤ, (garchVol α₀ α₁ β₁ ξ v ω) ^ 2 =
      α₀ + (garchVol α₀ α₁ β₁ ξ (v - 1) ω) ^ 2 * garchFactor α₁ β₁ ξ (v - 1) ω := by
  filter_upwards [haesum] with ω hω v
  rw [garchVol_sq hα₀ hα₁ hβ₁, garchVol_sq hα₀ hα₁ hβ₁]
  exact garchSqSeries_recurrence_of_summable (hω (v - 1))

private lemma identDistrib_shift_iid {P : Measure Ω} {ξ : ℤ → Ω → ℝ}
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (h : ℤ) :
    IdentDistrib (fun ω (u : ℤ) ↦ ξ (u + h) ω) (fun ω (u : ℤ) ↦ ξ u ω) P P :=
  IdentDistrib.pi (fun u ↦ hξ_id (u + h) u) (hξ_ind.precomp (fun a b hab ↦ by omega)) hξ_ind

/-- Shift invariance in law of the full $\mathbb{Z}$-indexed squared-volatility process
`(garchSqSeries α₀ α₁ β₁ ξ (v + h))_{v ∈ ℤ}`. -/
theorem identDistrib_garchSqSeries_shift {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (h : ℤ) :
    IdentDistrib (fun ω (v : ℤ) ↦ garchSqSeries α₀ α₁ β₁ ξ (v + h) ω)
      (fun ω (v : ℤ) ↦ garchSqSeries α₀ α₁ β₁ ξ v ω) P P := by
  have heq : (fun ω (v : ℤ) ↦ garchSqSeries α₀ α₁ β₁ ξ (v + h) ω) =
      (fun (x : ℤ → ℝ) (v : ℤ) ↦ garchSqSeries α₀ α₁ β₁ (fun u y ↦ y u) v x) ∘
        (fun ω (u : ℤ) ↦ ξ (u + h) ω) := by
    ext ω v; simp only [Function.comp_apply, garchSqSeries_apply, garchFactor_apply]
    congr 1; congr 1; exact tsum_congr fun k ↦ Finset.prod_congr rfl fun j _ ↦ by ring_nf
  rw [heq]
  exact (identDistrib_shift_iid hξ_ind hξ_id h).comp (measurable_pi_iff.mpr fun v ↦
    measurable_garchSqSeries α₀ hα₁ hβ₁ (fun u ↦ measurable_pi_apply u) v)

/-- Shift invariance in law of the full $\mathbb{Z}$-indexed GARCH(1,1) volatility process
`(garchVol α₀ α₁ β₁ ξ (v + h))_{v ∈ ℤ}`. -/
theorem identDistrib_garchVol_shift {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (h : ℤ) :
    IdentDistrib (fun ω (v : ℤ) ↦ garchVol α₀ α₁ β₁ ξ (v + h) ω)
      (fun ω (v : ℤ) ↦ garchVol α₀ α₁ β₁ ξ v ω) P P :=
  (identDistrib_garchSqSeries_shift α₀ hα₁ hβ₁ hξ_ind hξ_id h).comp
    (measurable_pi_iff.mpr fun v ↦ (measurable_pi_apply v).sqrt)

/-- The $\mathbb{N}$-indexed restriction `n ↦ garchVol α₀ α₁ β₁ ξ n` is strictly stationary in
the sense of `ProbabilityTheory.IsStationaryProcess`. -/
theorem isStationaryProcess_garchVol {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) :
    IsStationaryProcess (fun (n : ℕ) ω ↦ garchVol α₀ α₁ β₁ ξ n ω) P := by
  have := hξ_ind.isProbabilityMeasure
  have hm : ∀ n : ℕ, AEMeasurable (fun ω ↦ garchVol α₀ α₁ β₁ ξ n ω) P :=
    fun n ↦ (measurable_garchVol α₀ hα₁ hβ₁ hξ_meas n).aemeasurable
  refine (isStationaryProcess_iff_forall_map_processShift_eq hm).mpr fun m ↦ ?_
  have hpi : Measurable (fun (x : ℤ → ℝ) (n : ℕ) ↦ x (n : ℤ)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n : ℤ)
  have hcomp := ((identDistrib_garchVol_shift α₀ hα₁ hβ₁ hξ_ind hξ_id (m : ℤ)).comp hpi).map_eq
  have hsh : processShift (fun (n : ℕ) ω ↦ garchVol α₀ α₁ β₁ ξ n ω) m =
      fun ω (n : ℕ) ↦ garchVol α₀ α₁ β₁ ξ ((n : ℤ) + (m : ℤ)) ω := by
    ext ω n; rw [processShift_apply]; simp only [Nat.cast_add, add_comm (m : ℤ)]
  rw [hsh, pathLaw_def]
  exact hcomp

end MeasurabilityAndConvergence

end CausalProcess

/-! ### 2. Existence and Uniqueness of the Kesten Exponent -/

section KestenExponent

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Moment generating function $s \mapsto \mathbb{E}[A^s]$ of a positive random variable $A$. -/
def kestenMomentFun (A : Ω → ℝ) (P : Measure Ω) (s : ℝ) : ℝ := ∫ ω, (A ω) ^ s ∂P

/-- Definitional unfolding of `ProbabilityTheory.kestenMomentFun`. -/
theorem kestenMomentFun_def (A : Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    kestenMomentFun A P s = ∫ ω, (A ω) ^ s ∂P := rfl

/-- Pointwise evaluation of `ProbabilityTheory.kestenMomentFun`. -/
@[simp, grind =]
theorem kestenMomentFun_apply (A : Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    kestenMomentFun A P s = ∫ ω, (A ω) ^ s ∂P := rfl

lemma rpow_le_one_add_rpow {a s κ₀ : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hsκ : s ≤ κ₀) :
    a ^ s ≤ 1 + a ^ κ₀ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · by_cases hs : s = 0
    · simp [hs, Real.rpow_nonneg le_rfl]
    · rw [Real.zero_rpow hs]; positivity
  · rcases le_or_gt a 1 with ha1 | ha1
    · exact (Real.rpow_le_one ha ha1 hs0).trans (le_add_of_nonneg_right (Real.rpow_nonneg ha _))
    · exact (Real.rpow_le_rpow_of_exponent_le ha1.le hsκ).trans (le_add_of_nonneg_left zero_le_one)

/-- Integrability of $A^s$ for every $s \in [0, \kappa_0]$ when $A \ge 0$ and
$A^{\kappa_0} \in L^1(P)$. -/
theorem integrable_rpow_of_mem_Icc {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_nn : ∀ ω, 0 ≤ A ω) {κ₀ : ℝ}
    (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P) {s : ℝ} (hs : s ∈ Set.Icc 0 κ₀) :
    Integrable (fun ω ↦ (A ω) ^ s) P := by
  refine ((integrable_const 1).add hA_int).mono' (hA_meas.pow_const s).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA_nn ω) s)]
  exact rpow_le_one_add_rpow (hA_nn ω) hs.1 hs.2

/-- Value at $s = 0$: `kestenMomentFun A P 0 = 1` on any probability space. -/
theorem kestenMomentFun_zero (A : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    kestenMomentFun A P 0 = 1 := by simp [kestenMomentFun_apply]

/-- Convexity of `kestenMomentFun A P` on $[0, \kappa_0]$ when $A > 0$ and
$A^{\kappa_0} \in L^1(P)$. -/
theorem convexOn_kestenMomentFun {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω) {κ₀ : ℝ}
    (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P) :
    ConvexOn ℝ (Set.Icc 0 κ₀) (kestenMomentFun A P) := by
  refine ⟨convex_Icc 0 κ₀, fun s hs t ht a b ha hb hab ↦ ?_⟩
  have hIs := integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int hs
  have hIt := integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int ht
  have hIst := integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int
    ((convex_Icc 0 κ₀) hs ht ha hb hab)
  simp only [kestenMomentFun_apply, smul_eq_mul]
  rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add (hIs.const_mul a) (hIt.const_mul b)]
  refine integral_mono_ae hIst ((hIs.const_mul a).add (hIt.const_mul b)) (ae_of_all P fun ω ↦ ?_)
  have hpt := (convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ (Real.log (A ω)))).2
    (Set.mem_univ s) (Set.mem_univ t) ha hb hab
  simp only [Function.comp_apply, LinearMap.mulRight_apply, smul_eq_mul] at hpt
  dsimp only
  rw [Real.rpow_def_of_pos (hA_pos ω), Real.rpow_def_of_pos (hA_pos ω),
    Real.rpow_def_of_pos (hA_pos ω)]
  simpa only [add_mul, mul_comm (Real.log (A ω))] using hpt

/-- Continuity of `kestenMomentFun A P` on $[0, \kappa_0]$ when $A > 0$ and
$A^{\kappa_0} \in L^1(P)$. -/
theorem continuousOn_kestenMomentFun {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω) {κ₀ : ℝ}
    (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P) :
    ContinuousOn (kestenMomentFun A P) (Set.Icc 0 κ₀) := by
  refine fun s₀ _ ↦ ?_; rw [ContinuousWithinAt]
  refine tendsto_integral_filter_of_dominated_convergence (F := fun s ω ↦ (A ω) ^ s)
    (f := fun ω ↦ (A ω) ^ s₀) (l := 𝓝[Set.Icc 0 κ₀] s₀) (fun ω ↦ 1 + (A ω) ^ κ₀)
    (Eventually.of_forall fun s ↦ (hA_meas.pow_const s).aestronglyMeasurable) ?_
    ((integrable_const 1).add hA_int) (ae_of_all P fun ω ↦
      ((Real.continuous_const_rpow (hA_pos ω).ne').continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ae_of_all P fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA_pos ω).le _)]
    exact rpow_le_one_add_rpow (hA_pos ω).le hs.1 hs.2

private lemma abs_rpow_sub_one_div_le {a s κ₀ : ℝ} (ha : 0 < a)
    (hs0 : 0 < s) (hsκ : s ≤ κ₀ / 2) :
    |(a ^ s - 1) / s| ≤ |Real.log a| + (2 / κ₀) * a ^ κ₀ := by
  have hκ_pos : 0 < κ₀ := by linarith
  rcases le_or_gt a 1 with ha1 | ha1
  · have hexp : 1 - s * (-Real.log a) ≤ a ^ s := by
      rw [Real.rpow_def_of_pos ha]; linarith [Real.add_one_le_exp (Real.log a * s)]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.rpow_le_one ha.le ha1 hs0.le)) hs0.le),
      show -((a ^ s - 1) / s) = (1 - a ^ s) / s by ring, abs_of_nonpos (Real.log_nonpos ha.le ha1)]
    exact ((div_le_iff₀ hs0).mpr (by linarith)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.rpow_nonneg ha.le _)))
  · have h1 : a ^ s - 1 ≤ s * Real.log a * a ^ s := by
      rw [Real.rpow_def_of_pos ha]
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-(Real.log a * s))] :
          1 - Real.log a * s ≤ Real.exp (-(Real.log a * s))) (Real.exp_pos (Real.log a * s)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; nlinarith
    have h2 : (a ^ s - 1) / s ≤ Real.log a * a ^ (κ₀ / 2) :=
      ((div_le_iff₀ hs0).mpr (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1.le hsκ)
          (Real.log_pos ha1).le)
    have hu : (κ₀ / 2) * Real.log a ≤ a ^ (κ₀ / 2) := by
      rw [Real.rpow_def_of_pos ha, mul_comm (Real.log a)]
      linarith [Real.add_one_le_exp ((κ₀ / 2) * Real.log a)]
    have h3 : Real.log a ≤ (2 / κ₀) * a ^ (κ₀ / 2) := by
      have hdiv := (le_div_iff₀ (half_pos hκ_pos)).mpr
        (by linarith : Real.log a * (κ₀ / 2) ≤ a ^ (κ₀ / 2))
      exact hdiv.trans_eq (by ring)
    have h5 : Real.log a * a ^ (κ₀ / 2) ≤ (2 / κ₀) * a ^ κ₀ :=
      (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha.le _)).trans_eq <| by
        rw [mul_assoc, ← Real.rpow_add ha, add_halves]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow ha1.le hs0.le)) hs0.le)]
    exact (h2.trans h5).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Right-derivative limit `(kestenMomentFun A P s - 1) / s → ∫ log A ∂P` as `s → 0+`. -/
theorem tendsto_kestenMomentFun_sub_one_div_nhdsGT_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → ℝ} (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P) :
    Tendsto (fun s : ℝ ↦ (kestenMomentFun A P s - 1) / s) (𝓝[>] 0)
      (𝓝 (∫ ω, Real.log (A ω) ∂P)) := by
  have heq : ∀ s ∈ Set.Ioo (0 : ℝ) (κ₀ / 2),
      (kestenMomentFun A P s - 1) / s = ∫ ω, ((A ω) ^ s - 1) / s ∂P := fun s hs ↦ by
    have hIs := integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int
      ⟨hs.1.le, hs.2.le.trans (half_le_self hκ₀.le)⟩
    have hsub : ∫ ω, ((A ω) ^ s - 1) / s ∂P = (∫ ω, (A ω) ^ s ∂P - 1) / s := by
      rw [integral_div, integral_sub hIs (integrable_const (1 : ℝ)), integral_const]
      simp [Measure.real]
    rw [kestenMomentFun_apply, hsub]
  have hdct : Tendsto (fun s : ℝ ↦ ∫ ω, ((A ω) ^ s - 1) / s ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, Real.log (A ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ |Real.log (A ω)| + (2 / κ₀) * (A ω) ^ κ₀)
      (Eventually.of_forall fun s ↦
        (((hA_meas.pow_const s).sub_const 1).div_const s).aestronglyMeasurable)
      ?_ (hlog_int.abs.add (hA_int.const_mul (2 / κ₀))) ?_
    · refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Iio_mem_nhds (half_pos hκ₀)] with s hs_lt hs_pos
      exact ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_rpow_sub_one_div_le (hA_pos ω) (mem_Ioi.mp hs_pos) hs_lt.le
    · refine ae_of_all P fun ω ↦ ?_
      have hderiv := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (A ω))).exp
      simp only [id_eq, zero_mul, Real.exp_zero, one_mul] at hderiv
      have hderiv' : HasDerivAt (fun s : ℝ ↦ (A ω) ^ s) (Real.log (A ω)) 0 :=
        hderiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp only; rw [Real.rpow_def_of_pos (hA_pos ω), mul_comm])
      rw [hasDerivAt_iff_tendsto_slope] at hderiv'
      refine (hderiv'.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun s ↦ ?_
      rw [slope_def_field, sub_zero, Real.rpow_zero]
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hκ₀))] with s
    hs1 hs2
  exact (heq s ⟨hs1, hs2⟩).symm

private lemma convexOn_lt_one_between {s : Set ℝ} {f : ℝ → ℝ} (hcvx : ConvexOn ℝ s f)
    {x y z : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxz : x < z) (hzy : z < y)
    (hfx : f x ≤ 1) (hfy : f y ≤ 1) (hlt : f x < 1 ∨ f y < 1) : f z < 1 := by
  have hxy : 0 < y - x := by linarith
  have ha : 0 < (y - z) / (y - x) := div_pos (sub_pos.mpr hzy) hxy
  have hb : 0 < (z - x) / (y - x) := div_pos (sub_pos.mpr hxz) hxy
  have hab : (y - z) / (y - x) + (z - x) / (y - x) = 1 := by field_simp [hxy.ne']; ring
  have hcomb := hcvx.2 hx hy ha.le hb.le hab
  rw [show ((y - z) / (y - x)) • x + ((z - x) / (y - x)) • y = z by
    simp only [smul_eq_mul]; field_simp [hxy.ne']; ring, smul_eq_mul, smul_eq_mul] at hcomb
  rcases hlt with hfx' | hfy'
  · have h1 := mul_lt_mul_of_pos_left hfx' ha
    have h2 := mul_le_mul_of_nonneg_left hfy hb.le
    exact hcomb.trans_lt (by nlinarith)
  · have h1 := mul_le_mul_of_nonneg_left hfx ha.le
    have h2 := mul_lt_mul_of_pos_left hfy' hb
    exact hcomb.trans_lt (by nlinarith)

private lemma exists_kestenMomentFun_lt_one {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    (hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P) {b : ℝ} (hb : 0 < b) :
    ∃ s₀ ∈ Set.Ioo 0 b, kestenMomentFun A P s₀ < 1 := by
  have hderiv := tendsto_kestenMomentFun_sub_one_div_nhdsGT_zero hA_meas hA_pos hlog_int hκ₀ hA_int
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < s := eventually_mem_nhdsWithin
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < b := nhdsWithin_le_nhds (Iio_mem_nhds hb)
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (kestenMomentFun A P s - 1) / s < 0 :=
    hderiv.eventually (Iio_mem_nhds hlog_neg)
  obtain ⟨s₀, hs₀_gt, hs₀_lt, hs₀_neg⟩ := (h1.and (h2.and h3)).exists
  have hneg : kestenMomentFun A P s₀ - 1 < 0 :=
    ((div_neg_iff.mp hs₀_neg).resolve_left fun h ↦ by linarith [h.2]).1
  exact ⟨s₀, ⟨hs₀_gt, hs₀_lt⟩, by linarith⟩

/-- Existence and uniqueness of the Kesten exponent `α ∈ (0, κ₀)` solving `E[A ^ α] = 1` when
`A > 0`, `E[log A] < 0`, and `E[A ^ κ₀] ∈ (1, ∞)`. -/
theorem existsUnique_kestenExponent {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    (hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P)
    (hA_gt : 1 < ∫ ω, (A ω) ^ κ₀ ∂P) :
    ∃! α : ℝ, α ∈ Set.Ioo 0 κ₀ ∧ kestenMomentFun A P α = 1 := by
  obtain ⟨s₀, ⟨hs₀_gt0, hs₀_ltκ⟩, hφ_s₀⟩ :=
    exists_kestenMomentFun_lt_one hA_meas hA_pos hlog_int hlog_neg hκ₀ hA_int hκ₀
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc hs₀_ltκ.le
    ((continuousOn_kestenMomentFun hA_meas hA_pos hA_int).mono
      (Set.Icc_subset_Icc hs₀_gt0.le le_rfl))
    ⟨hφ_s₀.le, hA_gt.le⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hs₀_gt0 hα_Icc.1
  have hα_lt : α < κ₀ := lt_of_le_of_ne hα_Icc.2 fun h ↦ by
    rw [h, kestenMomentFun_apply] at hα_eq; linarith
  have hs₀_lt_α : s₀ < α := lt_of_le_of_ne hα_Icc.1 fun h ↦ by rw [← h] at hα_eq; linarith
  have hcvx := convexOn_kestenMomentFun hA_meas hA_pos hA_int
  refine ⟨α, ⟨⟨hα_pos, hα_lt⟩, hα_eq⟩, fun α' ⟨hα'_Ioo, hα'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy α' α with hlt | rfl | hgt
  · rcases le_or_gt α' s₀ with hle | hgt'
    · rcases eq_or_lt_of_le hle with rfl | hlt'
      · linarith
      · exact absurd hα'_eq (convexOn_lt_one_between hcvx ⟨le_rfl, hκ₀.le⟩
          ⟨hs₀_gt0.le, hs₀_ltκ.le⟩ hα'_Ioo.1 hlt' (by simp) hφ_s₀.le (Or.inr hφ_s₀)).ne
    · exact absurd hα'_eq (convexOn_lt_one_between hcvx ⟨hs₀_gt0.le, hs₀_ltκ.le⟩
        ⟨hα_pos.le, hα_lt.le⟩ hgt' hlt hφ_s₀.le hα_eq.le (Or.inl hφ_s₀)).ne
  · rfl
  · exact absurd hα_eq (convexOn_lt_one_between hcvx ⟨hs₀_gt0.le, hs₀_ltκ.le⟩
      ⟨hα'_Ioo.1.le, hα'_Ioo.2.le⟩ hs₀_lt_α hgt hφ_s₀.le hα'_eq.le (Or.inl hφ_s₀)).ne

/-- Sub-unit contraction `kestenMomentFun A P s < 1` for every `s ∈ (0, α)`. -/
theorem kestenMomentFun_lt_one_of_mem_Ioo {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    (hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun A P α = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 α) :
    kestenMomentFun A P s < 1 := by
  obtain ⟨s₀, ⟨hs₀_gt0, hs₀_lt⟩, hφ_s₀⟩ :=
    exists_kestenMomentFun_lt_one hA_meas hA_pos hlog_int hlog_neg hκ₀ hA_int (lt_min hs.1 hα.1)
  exact convexOn_lt_one_between (convexOn_kestenMomentFun hA_meas hA_pos hA_int)
    ⟨hs₀_gt0.le, (hs₀_lt.trans_le ((min_le_right _ _).trans hα.2.le)).le⟩
    ⟨hα.1.le, hα.2.le⟩ (lt_of_lt_of_le hs₀_lt (min_le_left _ _)) hs.2
    hφ_s₀.le hα_eq.le (Or.inl hφ_s₀)

/-- If `E[A] < 1` alongside the Kesten hypotheses, then `1 < α`. -/
theorem one_lt_kestenExponent_of_integral_lt_one {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → ℝ} (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    (hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun A P α = 1)
    (h1_le : 1 ≤ κ₀) (hA1_lt : ∫ ω, A ω ∂P < 1) : 1 < α := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [kestenMomentFun_apply] at hα_eq; simp only [Real.rpow_one] at hα_eq; linarith
  · have hφ1 : kestenMomentFun A P 1 < 1 := by
      simpa only [kestenMomentFun_apply, Real.rpow_one] using hA1_lt
    have hs₀ : α / 2 ∈ Set.Ioo 0 α := ⟨half_pos hα.1, half_lt_self hα.1⟩
    have hφs₀ := kestenMomentFun_lt_one_of_mem_Ioo hA_meas hA_pos hlog_int hlog_neg hκ₀ hA_int
      hα hα_eq hs₀
    exact (convexOn_lt_one_between (convexOn_kestenMomentFun hA_meas hA_pos hA_int)
      ⟨hs₀.1.le, hs₀.2.le.trans hα.2.le⟩ ⟨zero_le_one, h1_le⟩ hs₀.2 hlt
      hφs₀.le hφ1.le (Or.inr hφ1)).ne hα_eq

/-- Integrability of `A ^ s * log A` for `0 ≤ s < κ₀` under `log A ∈ L¹` and `A ^ κ₀ ∈ L¹`. -/
theorem integrable_rpow_mul_log {P : Measure Ω} {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    {κ₀ : ℝ} (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P)
    {s : ℝ} (hs0 : 0 ≤ s) (hsκ : s < κ₀) :
    Integrable (fun ω ↦ (A ω) ^ s * Real.log (A ω)) P := by
  have hδ : 0 < κ₀ - s := sub_pos.mpr hsκ
  refine (hlog_int.abs.add (hA_int.const_mul (κ₀ - s)⁻¹)).mono'
    ((hA_meas.pow_const s).mul hA_meas.log).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hA_pos ω).le s)]
  rcases le_or_gt (A ω) 1 with ha1 | ha1
  · exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one (hA_pos ω).le ha1 hs0)).trans (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg (hA_pos ω).le _)))
  · rw [abs_of_pos (Real.log_pos ha1)]
    have hu : (κ₀ - s) * Real.log (A ω) ≤ (A ω) ^ (κ₀ - s) := by
      rw [Real.rpow_def_of_pos (hA_pos ω), mul_comm (Real.log (A ω))]
      linarith [Real.add_one_le_exp ((κ₀ - s) * Real.log (A ω))]
    have h1 : Real.log (A ω) ≤ (κ₀ - s)⁻¹ * (A ω) ^ (κ₀ - s) := (le_inv_mul_iff₀ hδ).mpr hu
    have hmul : (A ω) ^ s * Real.log (A ω) ≤ (κ₀ - s)⁻¹ * (A ω) ^ κ₀ := by
      calc (A ω) ^ s * Real.log (A ω)
          ≤ (A ω) ^ s * ((κ₀ - s)⁻¹ * (A ω) ^ (κ₀ - s)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hA_pos ω).le s)
        _ = (κ₀ - s)⁻¹ * ((A ω) ^ s * (A ω) ^ (κ₀ - s)) := by ring
        _ = (κ₀ - s)⁻¹ * (A ω) ^ κ₀ := by rw [← Real.rpow_add (hA_pos ω), add_sub_cancel]
    exact hmul.trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Strict positivity `0 < ∫ ω, A ^ α * log A ∂P` at the Kesten exponent `α ∈ (0, κ₀)`. -/
theorem kestenLogMoment_pos {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hA_meas : Measurable A) (hA_pos : ∀ ω, 0 < A ω)
    (hlog_int : Integrable (fun ω ↦ Real.log (A ω)) P)
    (hlog_neg : ∫ ω, Real.log (A ω) ∂P < 0)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (A ω) ^ κ₀) P)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 κ₀) (hα_eq : kestenMomentFun A P α = 1) :
    0 < ∫ ω, (A ω) ^ α * Real.log (A ω) ∂P := by
  set s : ℝ := α / 2
  have hs : s ∈ Set.Ioo 0 α := ⟨half_pos hα.1, half_lt_self hα.1⟩
  have hφs := kestenMomentFun_lt_one_of_mem_Ioo hA_meas hA_pos hlog_int hlog_neg hκ₀ hA_int
    hα hα_eq hs
  have hIα := integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int
    ⟨hα.1.le, hα.2.le⟩
  have hIs := integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int
    ⟨hs.1.le, hs.2.le.trans hα.2.le⟩
  have hIlog := integrable_rpow_mul_log hA_meas hA_pos hlog_int hA_int hα.1.le hα.2
  have hpt : ∀ ω, (A ω) ^ α - (A ω) ^ s ≤ (α - s) * ((A ω) ^ α * Real.log (A ω)) := fun ω ↦ by
    have ha := hA_pos ω
    have h1 := Real.add_one_le_exp (-((α - s) * Real.log (A ω)))
    rw [show -((α - s) * Real.log (A ω)) = Real.log (A ω) * (-(α - s)) by ring,
      ← Real.rpow_def_of_pos ha] at h1
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (A ω) ^ (-(α - s)) ≤
      (α - s) * Real.log (A ω)) (Real.rpow_nonneg ha.le α)
    rw [mul_sub, mul_one, ← Real.rpow_add ha, show α + -(α - s) = s by ring] at hmul; linarith
  have hint := integral_mono (hIα.sub hIs) (hIlog.const_mul (α - s)) hpt
  dsimp only [Pi.sub_apply] at hint
  rw [show (∫ ω, ((A ω) ^ α - (A ω) ^ s) ∂P) = (∫ ω, (A ω) ^ α ∂P) - ∫ ω, (A ω) ^ s ∂P from
    integral_sub hIα hIs, integral_const_mul, ← kestenMomentFun_apply,
    ← kestenMomentFun_apply, hα_eq] at hint
  exact pos_of_mul_pos_right (by linarith) (sub_pos.mpr hs.2).le

end KestenExponent

/-! ### 3. Multivariate Regular Variation and Spectral Measure (Breiman Tail Transfer) -/

section MultivariateRV

variable {Ω : Type*}

/-- Finite block `(Z_{-m}, ..., Z_m)` of the GARCH(1,1) volatility process indexed by
`Fin (2 * m + 1)`, where coordinate `k` corresponds to time `(k : ℤ) - m`. -/
def garchBlock (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) : ℝ :=
  garchVol α₀ α₁ β₁ ξ ((k : ℤ) - m) ω

/-- Definitional unfolding of `ProbabilityTheory.garchBlock`. -/
theorem garchBlock_def (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) :
    garchBlock α₀ α₁ β₁ ξ m ω k = garchVol α₀ α₁ β₁ ξ ((k : ℤ) - m) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchBlock`. -/
@[simp, grind =]
theorem garchBlock_apply (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) :
    garchBlock α₀ α₁ β₁ ξ m ω k = garchVol α₀ α₁ β₁ ξ ((k : ℤ) - m) ω := rfl

/-- Multiplicative forward-product block
`R^m = (1, √A_{-m}, ..., √(A_{-m} ⋯ A_{m-1}))` indexed by `Fin (2 * m + 1)`. -/
def garchScaleVec (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) : ℝ :=
  Real.sqrt (∏ j ∈ Finset.range k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω)

/-- Definitional unfolding of `ProbabilityTheory.garchScaleVec`. -/
theorem garchScaleVec_def (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) :
    garchScaleVec α₁ β₁ ξ m ω k =
      Real.sqrt (∏ j ∈ Finset.range k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchScaleVec`. -/
@[simp, grind =]
theorem garchScaleVec_apply (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) :
    garchScaleVec α₁ β₁ ξ m ω k =
      Real.sqrt (∏ j ∈ Finset.range k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω) := rfl

/-- Residual additive block `W^m` in the unrolled squared-volatility recurrence
`Z_{-m + k}^2 = (R_k^m)^2 Z_{-m}^2 + W_k^m`. -/
def garchResidVec (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) : ℝ :=
  α₀ * ∑ r ∈ Finset.range k.val,
    ∏ j ∈ Finset.Ico (r + 1) k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω

/-- Definitional unfolding of `ProbabilityTheory.garchResidVec`. -/
theorem garchResidVec_def (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) :
    garchResidVec α₀ α₁ β₁ ξ m ω k = α₀ * ∑ r ∈ Finset.range k.val,
      ∏ j ∈ Finset.Ico (r + 1) k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchResidVec`. -/
@[simp, grind =]
theorem garchResidVec_apply (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (k : Fin (2 * m + 1)) :
    garchResidVec α₀ α₁ β₁ ξ m ω k = α₀ * ∑ r ∈ Finset.range k.val,
      ∏ j ∈ Finset.Ico (r + 1) k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω := rfl

/-- Spectral probability measure of the GARCH(1,1) block `(Z_{-m}, ..., Z_m)`:
`Θ^m(·) = E[‖R^m‖ ^ (2 * α) * 1_{R^m / ‖R^m‖ ∈ ·}] / E[‖R^m‖ ^ (2 * α)]`. -/
def garchSpectralMeasure [MeasurableSpace Ω] (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (P : Measure Ω)
    (m : ℕ) : Measure (Fin (2 * m + 1) → ℝ) :=
  ENNReal.ofReal ((∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) ∂P)⁻¹) •
    (P.withDensity (fun ω ↦ ENNReal.ofReal (‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)))).map
      (fun ω ↦ ‖garchScaleVec α₁ β₁ ξ m ω‖⁻¹ • garchScaleVec α₁ β₁ ξ m ω)

/-- Definitional unfolding of `ProbabilityTheory.garchSpectralMeasure`. -/
theorem garchSpectralMeasure_def [MeasurableSpace Ω] (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ)
    (P : Measure Ω) (m : ℕ) :
    garchSpectralMeasure α₁ β₁ α ξ P m =
      ENNReal.ofReal ((∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) ∂P)⁻¹) •
        (P.withDensity (fun ω ↦ ENNReal.ofReal (‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)))).map
          (fun ω ↦ ‖garchScaleVec α₁ β₁ ξ m ω‖⁻¹ • garchScaleVec α₁ β₁ ξ m ω) := rfl

/-- Lower bound `1 ≤ ‖garchScaleVec α₁ β₁ ξ m ω‖`. -/
theorem one_le_norm_garchScaleVec (α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    1 ≤ ‖garchScaleVec α₁ β₁ ξ m ω‖ := by
  have h0 : garchScaleVec α₁ β₁ ξ m ω 0 = 1 := by simp [garchScaleVec_apply]
  calc (1 : ℝ) = ‖garchScaleVec α₁ β₁ ξ m ω 0‖ := by rw [h0, norm_one]
    _ ≤ ‖garchScaleVec α₁ β₁ ξ m ω‖ := norm_le_pi_norm _ 0

section BlockDecomp

variable [MeasurableSpace Ω]

/-- Measurability of `garchBlock α₀ α₁ β₁ ξ m`. -/
theorem measurable_garchBlock (α₀ : ℝ) {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    {ξ : ℤ → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u)) (m : ℕ) :
    Measurable (garchBlock α₀ α₁ β₁ ξ m) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_garchVol α₀ hα₁ hβ₁ hξ _

/-- Measurability of `garchScaleVec α₁ β₁ ξ m`. -/
theorem measurable_garchScaleVec (α₁ β₁ : ℝ) {ξ : ℤ → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u))
    (m : ℕ) : Measurable (garchScaleVec α₁ β₁ ξ m) :=
  measurable_pi_iff.mpr fun _ ↦
    (Finset.measurable_fun_prod _ fun _ _ ↦ measurable_garchFactor α₁ β₁ hξ _).sqrt

/-- Measurability of `garchResidVec α₀ α₁ β₁ ξ m`. -/
theorem measurable_garchResidVec (α₀ α₁ β₁ : ℝ) {ξ : ℤ → Ω → ℝ} (hξ : ∀ u, Measurable (ξ u))
    (m : ℕ) : Measurable (garchResidVec α₀ α₁ β₁ ξ m) :=
  measurable_pi_iff.mpr fun _ ↦ (Finset.measurable_fun_sum _ fun _ _ ↦
    Finset.measurable_fun_prod _ fun _ _ ↦ measurable_garchFactor α₁ β₁ hξ _).const_mul α₀

omit [MeasurableSpace Ω] in
lemma garchSqSeries_unroll_nat {α₀ α₁ β₁ : ℝ} {ξ : ℤ → Ω → ℝ} {ω : Ω}
    (hω : ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω))
    (m : ℤ) (n : ℕ) :
    garchSqSeries α₀ α₁ β₁ ξ (-m + n) ω =
      (∏ j ∈ Finset.range n, garchFactor α₁ β₁ ξ (-m + j) ω) *
          garchSqSeries α₀ α₁ β₁ ξ (-m) ω +
        α₀ * ∑ r ∈ Finset.range n,
          ∏ j ∈ Finset.Ico (r + 1) n, garchFactor α₁ β₁ ξ (-m + j) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := garchSqSeries_recurrence_of_summable (α₀ := α₀) (v := -m + ((n + 1 : ℕ) : ℤ))
      (hω (-m + ((n + 1 : ℕ) : ℤ) - 1))
    rw [show -m + ((n + 1 : ℕ) : ℤ) - 1 = -m + n by push_cast; ring] at hrec
    rw [hrec, ih, Finset.prod_range_succ, Finset.sum_range_succ]
    simp only [Finset.Ico_self, Finset.prod_empty]
    have hsum_mul : (∑ r ∈ Finset.range n,
        ∏ j ∈ Finset.Ico (r + 1) n, garchFactor α₁ β₁ ξ (-m + j) ω) *
          garchFactor α₁ β₁ ξ (-m + n) ω =
        ∑ r ∈ Finset.range n,
          ∏ j ∈ Finset.Ico (r + 1) (n + 1), garchFactor α₁ β₁ ξ (-m + j) ω := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← Finset.prod_Ico_consecutive _ (Finset.mem_range.mp hr) (Nat.le_succ n),
        show Finset.Ico n (n + 1) = {n} by ext j; simp, Finset.prod_singleton]
    rw [add_mul, mul_assoc α₀, hsum_mul]; ring

/-- Almost-sure squared-block unrolling
`(garchBlock α₀ α₁ β₁ ξ m ω k)^2 = (garchScaleVec α₁ β₁ ξ m ω k * Z_{-m} ω)^2 + W_k^m`. -/
theorem ae_garchBlock_sq_eq {P : Measure Ω} {α₀ α₁ β₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω)) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ k : Fin (2 * m + 1), (garchBlock α₀ α₁ β₁ ξ m ω k) ^ 2 =
      (garchScaleVec α₁ β₁ ξ m ω k * garchVol α₀ α₁ β₁ ξ (-(m : ℤ)) ω) ^ 2 +
        garchResidVec α₀ α₁ β₁ ξ m ω k := by
  filter_upwards [haesum] with ω hω k
  have hsq : garchScaleVec α₁ β₁ ξ m ω k ^ 2 =
      ∏ j ∈ Finset.range k.val, garchFactor α₁ β₁ ξ (-(m : ℤ) + j) ω := by
    rw [garchScaleVec_apply]
    exact Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ add_nonneg (mul_nonneg hα₁ (sq_nonneg _)) hβ₁)
  rw [garchBlock_apply, garchVol_sq hα₀ hα₁ hβ₁, show (k : ℤ) - m = -(m : ℤ) + (k.val : ℤ) by ring,
    garchSqSeries_unroll_nat hω m k.val, mul_pow, hsq, garchVol_sq hα₀ hα₁ hβ₁, garchResidVec_apply]

/-- Almost-sure block perturbation bound `‖Z^m - Z_{-m} • R^m‖ ≤ ‖fun k ↦ √(W^m k)‖`. -/
theorem ae_norm_garchBlock_sub_smul_le {P : Measure Ω} {α₀ α₁ β₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω)) (m : ℕ) :
    ∀ᵐ ω ∂P,
      ‖garchBlock α₀ α₁ β₁ ξ m ω -
        garchVol α₀ α₁ β₁ ξ (-(m : ℤ)) ω • garchScaleVec α₁ β₁ ξ m ω‖ ≤
        ‖fun k : Fin (2 * m + 1) ↦ Real.sqrt (garchResidVec α₀ α₁ β₁ ξ m ω k)‖ := by
  filter_upwards [ae_garchBlock_sq_eq hα₀ hα₁ hβ₁ haesum m] with ω hω
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ ?_
  have hz : 0 ≤ garchBlock α₀ α₁ β₁ ξ m ω k := garchVol_nonneg _ _ _ _ _ _
  have hs : 0 ≤ garchScaleVec α₁ β₁ ξ m ω k * garchVol α₀ α₁ β₁ ξ (-(m : ℤ)) ω :=
    mul_nonneg (Real.sqrt_nonneg _) (garchVol_nonneg _ _ _ _ _ _)
  have hw : 0 ≤ garchResidVec α₀ α₁ β₁ ξ m ω k := mul_nonneg hα₀ (Finset.sum_nonneg
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ add_nonneg (mul_nonneg hα₁ (sq_nonneg _)) hβ₁)
  have hs_le_z : garchVol α₀ α₁ β₁ ξ (-(m : ℤ)) ω * garchScaleVec α₁ β₁ ξ m ω k ≤
      garchBlock α₀ α₁ β₁ ξ m ω k := by
    have hsq := Real.sqrt_le_sqrt (by linarith [hω k] :
      (garchScaleVec α₁ β₁ ξ m ω k * garchVol α₀ α₁ β₁ ξ (-(m : ℤ)) ω) ^ 2 ≤
        (garchBlock α₀ α₁ β₁ ξ m ω k) ^ 2)
    rw [Real.sqrt_sq hs, Real.sqrt_sq hz] at hsq; linarith
  have hdiff_le : |garchBlock α₀ α₁ β₁ ξ m ω k -
      garchVol α₀ α₁ β₁ ξ (-(m : ℤ)) ω * garchScaleVec α₁ β₁ ξ m ω k| ≤
      Real.sqrt (garchResidVec α₀ α₁ β₁ ξ m ω k) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs_le_z), ← Real.sqrt_sq (sub_nonneg.mpr hs_le_z)]
    exact Real.sqrt_le_sqrt (by nlinarith [hω k])
  exact hdiff_le.trans (by
    simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using
      norm_le_pi_norm (fun k ↦ Real.sqrt (garchResidVec α₀ α₁ β₁ ξ m ω k)) k)

omit [MeasurableSpace Ω] in
lemma measurable_garchVol_blockSigma (α₀ : ℝ) {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁)
    {ξ : ℤ → Ω → ℝ} (v : ℤ) :
    Measurable[TauCeti.Probability.blockSigma ξ {u : ℤ | u < v}]
      (garchVol α₀ α₁ β₁ ξ v) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {u : ℤ | u < v}
  have hm_f (j : ℕ) : Measurable (garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ))) := by
    have hj : v - 1 - (j : ℤ) ∈ {u : ℤ | u < v} := by simp; omega
    have hξj : Measurable (ξ (v - 1 - (j : ℤ))) :=
      TauCeti.Probability.measurable_blockSigma_of_mem hj
    exact ((hξj.pow_const 2).const_mul α₁).add_const β₁
  have hsum : Measurable (fun ω ↦ ∑' k : ℕ,
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω) :=
    measurable_nonneg_tsum
      (fun k ↦ Finset.measurable_fun_prod _ fun j _ ↦ hm_f j)
      (fun k ω ↦ garchTerm_nonneg hα₁ hβ₁ ξ v k ω)
  exact ((hsum.const_add 1).const_mul α₀).sqrt

omit [MeasurableSpace Ω] in
private lemma measurable_garchScale_resid_blockSigma (α₀ α₁ β₁ : ℝ) {ξ : ℤ → Ω → ℝ} (m : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ {u : ℤ | -(m : ℤ) ≤ u}]
      (fun ω ↦ (garchScaleVec α₁ β₁ ξ m ω, garchResidVec α₀ α₁ β₁ ξ m ω)) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {u : ℤ | -(m : ℤ) ≤ u}
  have hA_block (j : ℕ) : Measurable (garchFactor α₁ β₁ ξ (-(m : ℤ) + j)) := by
    have hj : -(m : ℤ) + j ∈ ({u : ℤ | -(m : ℤ) ≤ u} : Set ℤ) := by simp
    have hξj : Measurable (ξ (-(m : ℤ) + j)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem hj
    exact ((hξj.pow_const 2).const_mul α₁).add_const β₁
  have hR : Measurable (garchScaleVec α₁ β₁ ξ m) :=
    measurable_pi_iff.mpr fun _ ↦ (Finset.measurable_fun_prod _ fun j _ ↦ hA_block j).sqrt
  have hW : Measurable (garchResidVec α₀ α₁ β₁ ξ m) :=
    measurable_pi_iff.mpr fun _ ↦ (Finset.measurable_fun_sum _ fun _ _ ↦
      Finset.measurable_fun_prod _ fun j _ ↦ hA_block j).const_mul α₀
  exact hR.prodMk hW

/-- Independence of `Z_{-m}` and the forward innovation block `(R^m, W^m)`. -/
theorem indepFun_garchVol_neg_scale_resid {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P) (m : ℕ) :
    IndepFun (garchVol α₀ α₁ β₁ ξ (-(m : ℤ)))
      (fun ω ↦ (garchScaleVec α₁ β₁ ξ m ω, garchResidVec α₀ α₁ β₁ ξ m ω)) P :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hξ_ind.precomp Subtype.val_injective) (fun u _ ↦ hξ_meas u)
    (Set.disjoint_left.mpr fun u (huS : u < -(m : ℤ)) (huT : -(m : ℤ) ≤ u) ↦ huS.not_ge huT)
    (measurable_garchVol_blockSigma α₀ hα₁ hβ₁ (-(m : ℤ)))
    (measurable_garchScale_resid_blockSigma α₀ α₁ β₁ m)

lemma integrable_finset_prod_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX_int : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun ω ↦ ∏ i ∈ s, X i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod : (fun ω ↦ ∏ i ∈ insert a s, X i ω) = X a * ∏ i ∈ s, X i := by
      ext ω; simp [Finset.prod_insert ha, Finset.prod_apply]
    rw [hprod]
    have hih : Integrable (∏ i ∈ s, X i) P :=
      (ih fun i hi ↦ hX_int i (Finset.mem_insert_of_mem hi)).congr
        (ae_of_all P fun ω ↦ (Finset.prod_apply ω s X).symm)
    exact (hX_ind.indepFun_finsetProd_of_notMem hX_meas ha).symm.integrable_mul
      (hX_int a (Finset.mem_insert_self a s)) hih

private lemma norm_rpow_le_sum {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    {p : ℝ} (hp : 0 < p) : ‖f‖ ^ p ≤ ∑ k : Fin (n + 1), (f k) ^ p := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (f k) ^ p)
  have hM_nn : 0 ≤ M :=
    (Real.rpow_nonneg (hf 0) p).trans (Finset.le_sup' (fun k ↦ (f k) ^ p) (Finset.mem_univ 0))
  have hnorm_le : ‖f‖ ≤ M ^ p⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hM_nn _)).mpr fun k ↦ ?_
    rw [Real.norm_of_nonneg (hf k)]
    simpa [← Real.rpow_mul (hf k), mul_inv_cancel₀ hp.ne'] using Real.rpow_le_rpow
      (Real.rpow_nonneg (hf k) p) (Finset.le_sup' (fun k ↦ (f k) ^ p) (Finset.mem_univ k))
      (inv_nonneg.mpr hp.le)
  have hpow : ‖f‖ ^ p ≤ M := by
    simpa [← Real.rpow_mul hM_nn, inv_mul_cancel₀ hp.ne'] using
      Real.rpow_le_rpow (norm_nonneg f) hnorm_le hp.le
  exact hpow.trans (Finset.sup'_le _ _ fun k _ ↦
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hf j) p) (Finset.mem_univ k))

private lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ r, 0 ≤ f r)
    {κ : ℝ} (hκ : 0 < κ) :
    (∑ r ∈ s, f r) ^ κ ≤ (max s.card 1 : ℝ) ^ κ * ∑ r ∈ s, (f r) ^ κ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hκ.ne']
  · obtain ⟨r₁, hr₁⟩ := hne
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨r₁, hr₁⟩
    have hsum_le : ∑ r ∈ s, f r ≤ (s.card : ℝ) * s.sup' ⟨r₁, hr₁⟩ f := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f _ fun r hr ↦ Finset.le_sup' f hr
    have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hf _) hsum_le hκ.le
    rw [Real.mul_rpow (Nat.cast_nonneg _)
      ((hf r₁).trans (Finset.le_sup' f hr₁))] at hrpow
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨r₁, hr₁⟩ f
    have hsup_le : (s.sup' ⟨r₁, hr₁⟩ f) ^ κ ≤ ∑ r ∈ s, (f r) ^ κ := by
      rw [hr₀_eq]; exact Finset.single_le_sum (fun r _ ↦ Real.rpow_nonneg (hf r) κ) hr₀
    have hmax : (max s.card 1 : ℝ) = s.card := by exact_mod_cast max_eq_left hpos
    rw [hmax]
    exact hrpow.trans (mul_le_mul_of_nonneg_left hsup_le (Real.rpow_nonneg (Nat.cast_nonneg _) κ))

/-- Finite `2 * κ₀`-th moments of `‖garchScaleVec‖` and `‖√garchResidVec‖` whenever
`A₀ ^ κ₀ ∈ L¹(P)`. -/
theorem integrable_norm_garchScale_and_resid_rpow {P : Measure Ω} (α₀ : ℝ) {α₁ β₁ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (m : ℕ) :
    Integrable (fun ω ↦ ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * κ₀)) P ∧
      Integrable (fun ω ↦
        ‖fun k : Fin (2 * m + 1) ↦ Real.sqrt (garchResidVec α₀ α₁ β₁ ξ m ω k)‖ ^ (2 * κ₀)) P := by
  have := hξ_ind.isProbabilityMeasure
  let A := garchFactor α₁ β₁ ξ
  have hA_pos : ∀ u ω, 0 < A u ω := garchFactor_pos hα₁ hβ₁ ξ
  have hmA : Measurable (fun x : ℝ ↦ (α₁ * x ^ 2 + β₁) ^ κ₀) := by fun_prop
  have hIco_int (s : Finset ℤ) : Integrable (fun ω ↦ (∏ u ∈ s, A u ω) ^ κ₀) P := by
    have heq : (fun ω ↦ (∏ u ∈ s, A u ω) ^ κ₀) = fun ω ↦ ∏ u ∈ s, (A u ω) ^ κ₀ := by
      ext ω; exact finset_prod_rpow_of_pos s (fun u _ ↦ hA_pos u ω) κ₀
    rw [heq]
    exact integrable_finset_prod_of_iIndepFun s
      (hξ_ind.comp (fun _ x ↦ (α₁ * x ^ 2 + β₁) ^ κ₀) (fun _ ↦ hmA))
      (fun u ↦ (measurable_garchFactor α₁ β₁ hξ_meas u).pow_const κ₀)
      (fun u _ ↦ ((hξ_id u 0).comp hmA).integrable_iff.mpr hA_int)
  have hscale_k (k : Fin (2 * m + 1)) :
      Integrable (fun ω ↦ (garchScaleVec α₁ β₁ ξ m ω k) ^ (2 * κ₀)) P := by
    have heq : (fun ω ↦ (garchScaleVec α₁ β₁ ξ m ω k) ^ (2 * κ₀)) =
        fun ω ↦ (∏ u ∈ (Finset.range k.val).image (fun j : ℕ ↦ -(m : ℤ) + j), A u ω) ^ κ₀ := by
      ext ω; rw [garchScaleVec_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.prod_nonneg
        fun _ _ ↦ (hA_pos _ ω).le), show (1 / 2 : ℝ) * (2 * κ₀) = κ₀ by ring,
        Finset.prod_image (fun a _ b _ h ↦ by omega)]
    rw [heq]; exact hIco_int _
  have hresid_k (k : Fin (2 * m + 1)) :
      Integrable (fun ω ↦ (Real.sqrt (garchResidVec α₀ α₁ β₁ ξ m ω k)) ^ (2 * κ₀)) P := by
    refine ((integrable_finsetSum (Finset.range k.val) fun r _ ↦ hIco_int
      ((Finset.Ico (r + 1) k.val).image (fun j : ℕ ↦ -(m : ℤ) + j))).const_mul
      (α₀ ^ κ₀ * (max k.val 1 : ℝ) ^ κ₀)).mono'
      ((((measurable_pi_iff.mp (measurable_garchResidVec α₀ α₁ β₁ hξ_meas m)) k).sqrt.pow_const
        _).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    have hres_nn : 0 ≤ garchResidVec α₀ α₁ β₁ ξ m ω k := mul_nonneg hα₀ (Finset.sum_nonneg
      fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hA_pos _ ω).le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hres_nn, show (1 / 2 : ℝ) * (2 * κ₀) = κ₀ by ring, garchResidVec_apply,
      Real.mul_rpow hα₀ (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hA_pos _ ω).le)]
    have hbd := rpow_finset_sum_le (Finset.range k.val)
      (f := fun r ↦ ∏ j ∈ Finset.Ico (r + 1) k.val, A (-(m : ℤ) + j) ω)
      (fun r ↦ Finset.prod_nonneg fun _ _ ↦ (hA_pos _ ω).le) hκ₀
    rw [Finset.card_range] at hbd
    refine (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hα₀ κ₀)).trans_eq ?_
    rw [← mul_assoc]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.prod_image (fun a _ b _ h ↦ by omega)]
  refine ⟨(integrable_finsetSum Finset.univ fun k _ ↦ hscale_k k).mono'
    ((measurable_garchScaleVec α₁ β₁ hξ_meas m).norm.pow_const _).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_), (integrable_finsetSum Finset.univ fun k _ ↦ hresid_k k).mono'
    (((measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_iff.mp (measurable_garchResidVec α₀ α₁ β₁ hξ_meas m)) k).sqrt).norm.pow_const
        _).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)⟩ <;>
    exact (by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact norm_rpow_le_sum _ (fun _ ↦ Real.sqrt_nonneg _) (by linarith))

end BlockDecomp

end MultivariateRV

end ProbabilityTheory
