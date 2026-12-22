module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.Location
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Piecewise
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Scalar `Lᵖ` Maximum Entropy, Efroimovich's Inequality, and the Bayesian `Lᵖ` van Trees Bound

For `0 < p`, generalized Gaussian (exponential power) laws maximize Lebesgue differential entropy
among all Borel probability measures on `ℝ` with prescribed `p`-th absolute moment `∫ |x|ᵖ dP`,
attaining `log (C_ME(p) * (∫ |x|ᵖ dP)^{1/p})` where
`C_ME(p) = 2 * exp (1 / p) * Γ(1 / p) * p ^ (1 / p - 1)`. Combining this maximum-entropy bound
with Stam's Fisher-information isoperimetric inequality yields Efroimovich's `Lᵖ` Cramér–Rao
moment inequality for nonparametric Stein location Fisher information.

Pairing Efroimovich's inequality with Riesz `L²` score projection of the clamped estimation error
`max a (min b (θhat ω)) - θ` under a smooth compactly supported prior on `[a, b]` and a regular
Markov channel `κ : Kernel ℝ Ω` yields the scalar Bayesian `Lᵖ` van Trees inequality on arbitrary
measurable observation spaces, together with its specialization to the Tsybakov–Borovkov
cosine-squared prior on `[s₀ - r, s₀ + r]` (whose location Fisher information equals `π² / r²`)
and the univariate Gaussian shift channel.

## Main declarations

- `InformationTheory.lpMaxEntropyConst`, `InformationTheory.lpMaxEntropyConst_pos`,
  `InformationTheory.lpMaxEntropyConst_one`, `InformationTheory.lpMaxEntropyConst_two`: the scalar
  `Lᵖ` maximum-entropy constant `C_ME(p)` and its `p = 1, 2` evaluations.
- `InformationTheory.diffEntropy_le_log_lpMaxEntropyConst`,
  `InformationTheory.HasLocationScore.toReal_diffEntropy_le_log_lpMaxEntropyConst`,
  `InformationTheory.HasLocationScore.efroimovich_lp_cramer_rao`: `Lᵖ` maximum differential entropy
  and Efroimovich's `Lᵖ` Fisher-information moment inequality.
- `InformationTheory.cosineSqDensity`, `InformationTheory.cosineSqPriorMeasure`,
  `InformationTheory.isProbabilityMeasure_cosineSqPriorMeasure`,
  `InformationTheory.locationFisherInfo_cosineSqPriorMeasure`: the cosine-squared prior on
  `[s₀ - r, s₀ + r]` with exact location Fisher information `π² / r²`.
- `InformationTheory.IsRegularScoreChannel`, `InformationTheory.lp_van_trees_interval`,
  `InformationTheory.lp_van_trees_cosineSqPriorMeasure`,
  `InformationTheory.lp_van_trees_cosineSqPriorMeasure_iterated`: the scalar Bayesian `Lᵖ` van Trees
  inequality on compact intervals and under the cosine-squared prior.
- `InformationTheory.gaussianShiftKernel`, `InformationTheory.isRegularScoreChannel_gaussianReal`,
  `InformationTheory.lp_van_trees_gaussianShiftKernel`,
  `InformationTheory.lp_van_trees_gaussianShiftKernel_one`: Gaussian shift channel regularity and
  unit-variance `L²` specialization.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology InnerProductSpace

namespace InformationTheory

section LpMaxEntropy

/-- The scalar `Lᵖ` maximum-entropy constant
`C_ME(p) = 2 * exp (1 / p) * Γ(1 / p) * p ^ (1 / p - 1)`. -/
noncomputable def lpMaxEntropyConst (p : ℝ) : ℝ :=
  2 * Real.exp (1 / p) * Real.Gamma (1 / p) * p ^ (1 / p - 1)

/-- Definitional unfolding of `lpMaxEntropyConst`. -/
lemma lpMaxEntropyConst_def (p : ℝ) :
    lpMaxEntropyConst p = 2 * Real.exp (1 / p) * Real.Gamma (1 / p) * p ^ (1 / p - 1) := by rfl

/-- Strict positivity `0 < lpMaxEntropyConst p` for every `0 < p`. -/
theorem lpMaxEntropyConst_pos {p : ℝ} (hp : 0 < p) : 0 < lpMaxEntropyConst p := by
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp)
  have hrp : 0 < p ^ (1 / p - 1) := Real.rpow_pos_of_pos hp _
  rw [lpMaxEntropyConst_def]; positivity

/-- Laplace specialization `lpMaxEntropyConst 1 = 2 * exp 1`. -/
@[simp]
theorem lpMaxEntropyConst_one : lpMaxEntropyConst 1 = 2 * Real.exp 1 := by
  rw [lpMaxEntropyConst_def]; norm_num [Real.Gamma_one]

/-- Gaussian specialization `lpMaxEntropyConst 2 = √(2 * π * exp 1)`. -/
@[simp]
theorem lpMaxEntropyConst_two : lpMaxEntropyConst 2 = √(2 * Real.pi * Real.exp 1) := by
  rw [lpMaxEntropyConst_def, Real.Gamma_one_half_eq]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) = √2 := by
    calc (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2 - 1)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) + ((1 : ℝ) / 2 - 1)) :=
          (Real.rpow_add (by positivity : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by ring_nf
      _ = √2 := (Real.sqrt_eq_rpow 2).symm
  have hexp : Real.exp (1 / 2) = √(Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
  calc 2 * Real.exp (1 / 2) * √Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 2 - 1)
      = (2 * (2 : ℝ) ^ ((1 : ℝ) / 2 - 1)) * √Real.pi * Real.exp (1 / 2) := by ring
    _ = √2 * √Real.pi * √(Real.exp 1) := by rw [h2, hexp]
    _ = √(2 * Real.pi) * √(Real.exp 1) := by rw [← Real.sqrt_mul (by positivity)]
    _ = √(2 * Real.pi * Real.exp 1) := by rw [← Real.sqrt_mul (by positivity)]

private lemma integrable_exp_neg_abs_div_rpow {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ Real.exp (-|x / s| ^ p)) volume ∧
      ∫ x : ℝ, Real.exp (-|x / s| ^ p) = 2 * s * Real.Gamma (1 / p) / p := by
  have h0 : Integrable (fun y : ℝ ↦ Real.exp (-|y| ^ p)) volume := by
    simpa using (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hp (q := 0)).mpr (by norm_num)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-|x / s| ^ p)) volume := by
    simpa [div_eq_inv_mul] using h0.comp_mul_left' (inv_ne_zero hs.ne')
  have hval : ∫ x : ℝ, Real.exp (-|x / s| ^ p) = 2 * s * Real.Gamma (1 / p) / p := by
    rw [Measure.integral_comp_div (fun y : ℝ ↦ Real.exp (-|y| ^ p)) s, abs_of_pos hs, smul_eq_mul]
    have hgamma := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow hp (q := 0) (by norm_num)
    simp only [Real.rpow_zero, one_mul, zero_add] at hgamma
    rw [hgamma]; ring
  exact ⟨hint, hval⟩

private lemma klDiv_tilted_abs_rpow_eq {P : Measure ℝ} [IsProbabilityMeasure P] {p s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) P) :
    (klDiv P ((volume : Measure ℝ).tilted (fun x ↦ -|x / s| ^ p)) : EReal) =
      -diffEntropy P +
        (((s ^ (-p) * ∫ x, |x| ^ p ∂P +
            Real.log (2 * s * Real.Gamma (1 / p) / p)) : ℝ) : EReal) := by
  obtain ⟨hf_exp, hZ⟩ := integrable_exp_neg_abs_div_rpow hp hs
  have hfP_eq : (fun x : ℝ ↦ -|x / s| ^ p) = fun x : ℝ ↦ -(s ^ (-p) * |x| ^ p) := by
    ext x
    rw [abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg x) hs.le, div_eq_mul_inv,
      ← Real.rpow_neg hs.le, mul_comm]
  have hfP : Integrable (fun x : ℝ ↦ -|x / s| ^ p) P := hfP_eq ▸ (hp_int.const_mul (s ^ (-p))).neg
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := (volume : Measure ℝ)) (μ := P)
    hf_exp hfP
  have hint_P : ∫ x, -|x / s| ^ p ∂P = -(s ^ (-p) * ∫ x, |x| ^ p ∂P) := by
    rw [hfP_eq, integral_neg, integral_const_mul]
  rw [hZ, hint_P, probReal_univ, one_mul, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
    EReal.add_sub_cancel_right, sub_eq_add_neg, ← EReal.coe_neg, neg_neg, add_assoc,
    ← EReal.coe_add] at hbridge
  rw [diffEntropy_def, relDiffEntropy_def, neg_neg, hbridge]

/-- Any probability measure on `ℝ` with finite `p`-th absolute moment (`0 < p`) has
`diffEntropy P ≠ ⊤`. -/
theorem diffEntropy_ne_top_of_integrable_abs_rpow {P : Measure ℝ} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 0 < p) (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) P) :
    diffEntropy P ≠ ⊤ := by
  intro htop
  have hkl := klDiv_tilted_abs_rpow_eq hp one_pos hp_int
  have hnn : (0 : EReal) ≤
      (klDiv P ((volume : Measure ℝ).tilted (fun x ↦ -|x / 1| ^ p)) : EReal) :=
    EReal.coe_ennreal_nonneg _
  rw [hkl, htop] at hnn
  simp at hnn

private lemma lp_log_opt_scale {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    ((p * M) ^ (1 / p)) ^ (-p) * M +
        Real.log (2 * (p * M) ^ (1 / p) * Real.Gamma (1 / p) / p) =
      Real.log (lpMaxEntropyConst p * M ^ (1 / p)) := by
  have hpM : 0 < p * M := mul_pos hp hM
  have hexp_m1 : (1 / p) * (-p) = -1 := by field_simp [hp.ne']
  have hs_pow : ((p * M) ^ (1 / p)) ^ (-p) = (p * M)⁻¹ := by
    rw [← Real.rpow_mul hpM.le, hexp_m1, Real.rpow_neg_one]
  have hterm1 : ((p * M) ^ (1 / p)) ^ (-p) * M = 1 / p := by
    rw [hs_pow]; field_simp [hp.ne', hM.ne']
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp)
  have hp1 : 0 < p ^ (1 / p - 1) := Real.rpow_pos_of_pos hp _
  have hM1 : 0 < M ^ (1 / p) := Real.rpow_pos_of_pos hM _
  have harg : 2 * (p * M) ^ (1 / p) * Real.Gamma (1 / p) / p =
      2 * Real.Gamma (1 / p) * p ^ (1 / p - 1) * M ^ (1 / p) := by
    rw [Real.mul_rpow hp.le hM.le, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg_one]; ring
  rw [hterm1, harg]
  nth_rw 1 [← Real.log_exp (1 / p)]
  rw [← Real.log_mul (Real.exp_pos _).ne' (by positivity)]
  congr 1; rw [lpMaxEntropyConst_def]; ring

/-- **`Lᵖ` maximum differential entropy inequality** (`EReal` form): for every probability
measure `P` on `ℝ`, every `0 < p`, and `0 < ∫ |x|ᵖ dP < ∞`,
`diffEntropy P ≤ log (lpMaxEntropyConst p * (∫ |x|ᵖ dP) ^ (1 / p))`. -/
theorem diffEntropy_le_log_lpMaxEntropyConst {P : Measure ℝ} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 0 < p) (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) P)
    (hM : 0 < ∫ x, |x| ^ p ∂P) :
    diffEntropy P ≤
      (Real.log (lpMaxEntropyConst p * (∫ x, |x| ^ p ∂P) ^ (1 / p)) : EReal) := by
  set M := ∫ x, |x| ^ p ∂P
  set s := (p * M) ^ (1 / p)
  have hs : 0 < s := Real.rpow_pos_of_pos (mul_pos hp hM) _
  have hkl := klDiv_tilted_abs_rpow_eq hp hs hp_int
  rw [lp_log_opt_scale hp hM] at hkl
  have hnn : (0 : EReal) ≤ (klDiv P ((volume : Measure ℝ).tilted fun x ↦ -|x / s| ^ p) : EReal) :=
    EReal.coe_ennreal_nonneg _
  rw [hkl] at hnn
  rcases eq_bot_or_bot_lt (diffEntropy P) with hbot | hbot
  · rw [hbot]; exact bot_le
  · have htop : diffEntropy P ≠ ⊤ := diffEntropy_ne_top_of_integrable_abs_rpow hp hp_int
    lift diffEntropy P to ℝ using ⟨htop, hbot.ne'⟩ with h
    rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_nonneg] at hnn
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Under `HasLocationScore P ρ` and `MemLp id 2 P`, every integrable `p`-th absolute moment
(`0 < p`) is strictly positive. -/
theorem HasLocationScore.integral_abs_rpow_pos {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) {p : ℝ} (hp : 0 < p)
    (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) P) :
    0 < ∫ x, |x| ^ p ∂P := by
  let _ := hρ.isProbabilityMeasure
  have hac : P ≪ volume := by
    by_contra hnac
    exact hρ.diffEntropy_ne_bot h2
      (diffEntropy_def P ▸ relDiffEntropy_of_not_absolutelyContinuous hnac)
  have h0 : P ({0} : Set ℝ) = 0 := hac (measure_singleton 0)
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg x) p) hp_int]
  have hsupp : Function.support (fun x : ℝ ↦ |x| ^ p) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Function.mem_support, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun hx hx0 ↦ hx (by simp [hx0, Real.zero_rpow hp.ne']),
      fun hx ↦ (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'⟩
  rw [hsupp, prob_compl_eq_one_sub (measurableSet_singleton 0), h0, tsub_zero]
  exact zero_lt_one

/-- **`Lᵖ` maximum differential entropy inequality** (real form under Stein location score): for
`HasLocationScore P ρ`, `MemLp id 2 P`, and `0 < p` with integrable `|x|ᵖ`,
`(diffEntropy P).toReal ≤ log (lpMaxEntropyConst p * (∫ |x|ᵖ dP) ^ (1 / p))`. -/
theorem HasLocationScore.toReal_diffEntropy_le_log_lpMaxEntropyConst {P : Measure ℝ}
    {ρ : Lp ℝ 2 P} (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) {p : ℝ} (hp : 0 < p)
    (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) P) :
    (diffEntropy P).toReal ≤
      Real.log (lpMaxEntropyConst p * (∫ x, |x| ^ p ∂P) ^ (1 / p)) := by
  let _ := hρ.isProbabilityMeasure
  have hle := diffEntropy_le_log_lpMaxEntropyConst hp hp_int
    (hρ.integral_abs_rpow_pos h2 hp hp_int)
  lift diffEntropy P to ℝ using ⟨hρ.diffEntropy_ne_top h2, hρ.diffEntropy_ne_bot h2⟩ with h
  rw [EReal.toReal_coe]
  exact EReal.coe_le_coe_iff.mp hle

/-- **Efroimovich's `Lᵖ` Cramér–Rao moment inequality**: for any Borel measure `P` on `ℝ` with
Stein location score `ρ ∈ L²(P)`, finite second moment `MemLp id 2 P`, and integrable `p`-th
absolute moment (`0 < p`),
`(√(2πe) / C_ME(p)) ^ p * J(P) ^ (-p / 2) ≤ ∫ |x|ᵖ dP`. -/
theorem HasLocationScore.efroimovich_lp_cramer_rao {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) {p : ℝ} (hp : 0 < p)
    (hp_int : Integrable (fun x : ℝ ↦ |x| ^ p) P) :
    (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p *
        (locationFisherInfo P).toReal ^ (-(p / 2)) ≤
      ∫ x, |x| ^ p ∂P := by
  set M := ∫ x, |x| ^ p ∂P
  set J := (locationFisherInfo P).toReal
  set C := lpMaxEntropyConst p
  have hM : 0 < M := hρ.integral_abs_rpow_pos h2 hp hp_int
  have hJ : 0 < J := hρ.toReal_locationFisherInfo_pos
  have hC : 0 < C := lpMaxEntropyConst_pos hp
  have hMp : 0 < M ^ (1 / p) := Real.rpow_pos_of_pos hM _
  have hent := hρ.toReal_diffEntropy_le_log_lpMaxEntropyConst h2 hp hp_int
  have hexp : Real.exp (2 * (diffEntropy P).toReal) ≤ (C * M ^ (1 / p)) ^ 2 := by
    calc Real.exp (2 * (diffEntropy P).toReal)
        ≤ Real.exp (2 * Real.log (C * M ^ (1 / p))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (C * M ^ (1 / p)))) ^ 2 := by
          rw [mul_comm 2, Real.exp_mul, Real.rpow_two]
      _ = (C * M ^ (1 / p)) ^ 2 := by rw [Real.exp_log (mul_pos hC hMp)]
  have hstam : 2 * Real.pi * Real.exp 1 ≤ (C * M ^ (1 / p)) ^ 2 * J :=
    (hρ.two_pi_exp_one_le_exp_mul_locationFisherInfo h2).trans
      (mul_le_mul_of_nonneg_right hexp hJ.le)
  have hsqrt : √(2 * Real.pi * Real.exp 1) ≤ C * M ^ (1 / p) * √J := by
    calc √(2 * Real.pi * Real.exp 1)
        ≤ √((C * M ^ (1 / p)) ^ 2 * J) := Real.sqrt_le_sqrt hstam
      _ = C * M ^ (1 / p) * √J := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hC hMp).le]
  have hCJ : 0 < C * √J := mul_pos hC (Real.sqrt_pos.mpr hJ)
  have hbase : (√(2 * Real.pi * Real.exp 1) / C) * (√J)⁻¹ ≤ M ^ (1 / p) := by
    rw [show (√(2 * Real.pi * Real.exp 1) / C) * (√J)⁻¹ =
      √(2 * Real.pi * Real.exp 1) / (C * √J) by ring, div_le_iff₀ hCJ]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hbase hp.le
  have hlhs : ((√(2 * Real.pi * Real.exp 1) / C) * (√J)⁻¹) ^ p =
      (√(2 * Real.pi * Real.exp 1) / C) ^ p * J ^ (-(p / 2)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hJ.le, ← Real.rpow_mul hJ.le]
    congr 1; ring
  have hrhs : (M ^ (1 / p)) ^ p = M := by
    rw [← Real.rpow_mul hM.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

end LpMaxEntropy

section CosineSqPrior

/-- The Tsybakov–Borovkov cosine-squared probability density on `[s₀ - r, s₀ + r]`. -/
noncomputable def cosineSqDensity (s₀ r x : ℝ) : ℝ :=
  if x ∈ Set.Icc (s₀ - r) (s₀ + r) then
    (1 / r) * Real.cos (Real.pi * (x - s₀) / (2 * r)) ^ 2
  else 0

/-- Definitional unfolding of `cosineSqDensity`. -/
lemma cosineSqDensity_def (s₀ r x : ℝ) :
    cosineSqDensity s₀ r x =
      if x ∈ Set.Icc (s₀ - r) (s₀ + r) then
        (1 / r) * Real.cos (Real.pi * (x - s₀) / (2 * r)) ^ 2
      else 0 := by rfl

/-- Unconditional nonnegativity of `cosineSqDensity s₀ r x`. -/
theorem cosineSqDensity_nonneg (s₀ r x : ℝ) : 0 ≤ cosineSqDensity s₀ r x := by
  rw [cosineSqDensity_def]
  split_ifs with hx
  · exact mul_nonneg (one_div_nonneg.mpr (by linarith [hx.1, hx.2])) (sq_nonneg _)
  · exact le_rfl

/-- `cosineSqDensity s₀ r` vanishes outside `[s₀ - r, s₀ + r]`. -/
theorem cosineSqDensity_of_notMem_Icc {s₀ r x : ℝ} (hx : x ∉ Set.Icc (s₀ - r) (s₀ + r)) :
    cosineSqDensity s₀ r x = 0 := by simp [cosineSqDensity_def, hx]

/-- `cosineSqDensity s₀ r` vanishes at the left endpoint `s₀ - r` for `0 ≤ r`. -/
@[simp]
theorem cosineSqDensity_sub_radius (s₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cosineSqDensity s₀ r (s₀ - r) = 0 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [cosineSqDensity_def]
  · have hmem : s₀ - r ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨le_rfl, by linarith⟩
    simp only [cosineSqDensity_def, hmem, ↓reduceIte]
    have harg : Real.pi * (s₀ - r - s₀) / (2 * r) = -(Real.pi / 2) := by
      field_simp [hr_pos.ne']; ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_two]; ring

/-- `cosineSqDensity s₀ r` vanishes at the right endpoint `s₀ + r` for `0 ≤ r`. -/
@[simp]
theorem cosineSqDensity_add_radius (s₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    cosineSqDensity s₀ r (s₀ + r) = 0 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [cosineSqDensity_def]
  · have hmem : s₀ + r ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨by linarith, le_rfl⟩
    simp only [cosineSqDensity_def, hmem, ↓reduceIte]
    have harg : Real.pi * (s₀ + r - s₀) / (2 * r) = Real.pi / 2 := by
      field_simp [hr_pos.ne']; ring
    rw [harg, Real.cos_pi_div_two]; ring

private noncomputable def cosineSqFormula (s₀ r x : ℝ) : ℝ :=
  (1 / r) * Real.cos (Real.pi * (x - s₀) / (2 * r)) ^ 2

private noncomputable def cosineSqDerivFormula (s₀ r x : ℝ) : ℝ :=
  -(Real.pi / (2 * r ^ 2)) * Real.sin (Real.pi * (x - s₀) / r)

private lemma hasDerivAt_cosineSqFormula (s₀ : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (cosineSqFormula s₀ r) (cosineSqDerivFormula s₀ r x) x := by
  let u : ℝ → ℝ := fun y ↦ Real.pi * (y - s₀) / (2 * r)
  have hu : HasDerivAt u (Real.pi / (2 * r)) x := by
    have h2 := (((hasDerivAt_id x).sub_const s₀).const_mul Real.pi).div_const (2 * r)
    exact h2.congr_deriv (by ring)
  have hsq := ((Real.hasDerivAt_cos (u x)).comp x hu).pow 2
  refine ((hsq.const_mul (1 / r)) : HasDerivAt (cosineSqFormula s₀ r) _ x).congr_deriv ?_
  have h2u : 2 * u x = Real.pi * (x - s₀) / r := by dsimp [u]; field_simp [hr.ne']
  rw [Function.comp_apply, cosineSqDerivFormula, ← h2u, Real.sin_two_mul]; ring

private noncomputable def cosineSqDeriv (s₀ r x : ℝ) : ℝ :=
  if x ∈ Set.Icc (s₀ - r) (s₀ + r) then cosineSqDerivFormula s₀ r x else 0

private lemma cosineSqDerivFormula_endpoints (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    cosineSqDerivFormula s₀ r (s₀ - r) = 0 ∧ cosineSqDerivFormula s₀ r (s₀ + r) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [cosineSqDerivFormula]
    have harg : Real.pi * (s₀ - r - s₀) / r = -Real.pi := by field_simp [hr.ne']; ring
    rw [harg, Real.sin_neg, Real.sin_pi]; ring
  · simp only [cosineSqDerivFormula]
    have harg : Real.pi * (s₀ + r - s₀) / r = Real.pi := by field_simp [hr.ne']; ring
    rw [harg, Real.sin_pi]; ring

private lemma hasDerivAt_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (cosineSqDensity s₀ r) (cosineSqDeriv s₀ r x) x := by
  obtain ⟨hl0, hr0⟩ := cosineSqDerivFormula_endpoints s₀ hr
  rcases lt_trichotomy x (s₀ - r) with hlt | rfl | hgt
  · have heq : cosineSqDensity s₀ r =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦
        cosineSqDensity_of_notMem_Icc fun h ↦ hy.out.not_ge h.1
    have hx_not : x ∉ Set.Icc (s₀ - r) (s₀ + r) := fun h ↦ hlt.not_ge h.1
    simp only [cosineSqDeriv, hx_not, ↓reduceIte]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · have hx_mem : s₀ - r ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨le_rfl, by linarith⟩
    simp only [cosineSqDeriv, hx_mem, ↓reduceIte, hl0]
    have hleft : HasDerivWithinAt (cosineSqDensity s₀ r) 0 (Set.Iic (s₀ - r)) (s₀ - r) := by
      refine (hasDerivWithinAt_const (s₀ - r) (Set.Iic (s₀ - r)) (0 : ℝ)).congr
        (fun y hy ↦ ?_) (cosineSqDensity_sub_radius s₀ hr.le)
      rcases hy.out.eq_or_lt with rfl | hylt
      · exact cosineSqDensity_sub_radius s₀ hr.le
      · exact cosineSqDensity_of_notMem_Icc fun h ↦ hylt.not_ge h.1
    have hright : HasDerivWithinAt (cosineSqDensity s₀ r) 0 (Set.Ici (s₀ - r)) (s₀ - r) := by
      have hg : HasDerivWithinAt (cosineSqFormula s₀ r) 0 (Set.Ici (s₀ - r)) (s₀ - r) := by
        simpa [hl0] using (hasDerivAt_cosineSqFormula s₀ hr (s₀ - r)).hasDerivWithinAt
      have hev : cosineSqDensity s₀ r =ᶠ[𝓝[≥] (s₀ - r)] cosineSqFormula s₀ r :=
        Filter.eventually_of_mem (Icc_mem_nhdsGE (by linarith : s₀ - r < s₀ + r))
          fun y hy ↦ by simp [cosineSqDensity_def, cosineSqFormula, hy]
      exact hg.congr_of_eventuallyEq hev
        (by simp [cosineSqDensity_def, cosineSqFormula, hx_mem])
    simpa using hleft.union hright
  · rcases lt_trichotomy x (s₀ + r) with hmid | rfl | hhi
    · have heq : cosineSqDensity s₀ r =ᶠ[𝓝 x] cosineSqFormula s₀ r :=
        Filter.eventually_of_mem (Ioo_mem_nhds hgt hmid) fun y hy ↦ by
          simp [cosineSqDensity_def, cosineSqFormula, hy.1.le, hy.2.le]
      have hx_mem : x ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨hgt.le, hmid.le⟩
      simp only [cosineSqDeriv, hx_mem, ↓reduceIte]
      exact (hasDerivAt_cosineSqFormula s₀ hr x).congr_of_eventuallyEq heq
    · have hx_mem : s₀ + r ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨by linarith, le_rfl⟩
      simp only [cosineSqDeriv, hx_mem, ↓reduceIte, hr0]
      have hleft : HasDerivWithinAt (cosineSqDensity s₀ r) 0 (Set.Iic (s₀ + r)) (s₀ + r) := by
        have hg : HasDerivWithinAt (cosineSqFormula s₀ r) 0 (Set.Iic (s₀ + r)) (s₀ + r) := by
          simpa [hr0] using (hasDerivAt_cosineSqFormula s₀ hr (s₀ + r)).hasDerivWithinAt
        have hev : cosineSqDensity s₀ r =ᶠ[𝓝[≤] (s₀ + r)] cosineSqFormula s₀ r :=
          Filter.eventually_of_mem (Icc_mem_nhdsLE (by linarith : s₀ - r < s₀ + r))
            fun y hy ↦ by simp [cosineSqDensity_def, cosineSqFormula, hy]
        exact hg.congr_of_eventuallyEq hev
          (by simp [cosineSqDensity_def, cosineSqFormula, hx_mem])
      have hright : HasDerivWithinAt (cosineSqDensity s₀ r) 0 (Set.Ici (s₀ + r)) (s₀ + r) := by
        refine (hasDerivWithinAt_const (s₀ + r) (Set.Ici (s₀ + r)) (0 : ℝ)).congr
          (fun y hy ↦ ?_) (cosineSqDensity_add_radius s₀ hr.le)
        rcases hy.out.eq_or_lt with hyeq | hylt
        · rw [← hyeq]; exact cosineSqDensity_add_radius s₀ hr.le
        · exact cosineSqDensity_of_notMem_Icc fun h ↦ hylt.not_ge h.2
      simpa using hleft.union hright
    · have heq : cosineSqDensity s₀ r =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hhi) fun y hy ↦
          cosineSqDensity_of_notMem_Icc fun h ↦ hy.out.not_ge h.2
      have hx_not : x ∉ Set.Icc (s₀ - r) (s₀ + r) := fun h ↦ hhi.not_ge h.2
      simp only [cosineSqDeriv, hx_not, ↓reduceIte]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

private lemma continuous_cosineSqDeriv (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (cosineSqDeriv s₀ r) := by
  obtain ⟨hl0, hr0⟩ := cosineSqDerivFormula_endpoints s₀ hr
  have hg_cont : Continuous (cosineSqDerivFormula s₀ r) := by
    unfold cosineSqDerivFormula; fun_prop
  have h_on : ContinuousOn (Set.piecewise (Set.Icc (s₀ - r) (s₀ + r))
      (cosineSqDerivFormula s₀ r) (fun _ ↦ (0 : ℝ))) Set.univ := by
    refine ContinuousOn.piecewise ?_ hg_cont.continuousOn continuousOn_const
    intro a ⟨_, ha⟩
    rw [frontier_Icc (by linarith : s₀ - r ≤ s₀ + r)] at ha
    rcases ha with rfl | rfl <;> [exact hl0; exact hr0]
  have heq : cosineSqDeriv s₀ r = Set.piecewise (Set.Icc (s₀ - r) (s₀ + r))
      (cosineSqDerivFormula s₀ r) (fun _ ↦ (0 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (s₀ - r) (s₀ + r) <;> simp [cosineSqDeriv, Set.piecewise, hx]
  rwa [heq, ← continuousOn_univ]

/-- For `0 < r`, `cosineSqDensity s₀ r` is `C¹` on all of `ℝ`. -/
theorem contDiff_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 1 (cosineSqDensity s₀ r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_cosineSqDensity s₀ hr x).differentiableAt, ?_⟩
  rw [show deriv (cosineSqDensity s₀ r) = cosineSqDeriv s₀ r from
    funext fun x ↦ (hasDerivAt_cosineSqDensity s₀ hr x).deriv]
  exact continuous_cosineSqDeriv s₀ hr

/-- For `0 < r`, `cosineSqDensity s₀ r` is differentiable everywhere on `ℝ`. -/
theorem differentiable_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Differentiable ℝ (cosineSqDensity s₀ r) :=
  (contDiff_cosineSqDensity s₀ hr).differentiable one_ne_zero

/-- The cosine-squared density integrates to `1` over `ℝ` for every `0 < r`. -/
theorem integral_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, cosineSqDensity s₀ r x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ cosineSqDensity_of_notMem_Icc hx),
    ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by linarith : s₀ - r ≤ s₀ + r)]
  have hcongr : ∫ x in (s₀ - r)..(s₀ + r), cosineSqDensity s₀ r x =
      ∫ x in (s₀ - r)..(s₀ + r), cosineSqFormula s₀ r x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith : s₀ - r ≤ s₀ + r)] at hx
    simp [cosineSqDensity_def, cosineSqFormula, hx]
  rw [hcongr]
  let F : ℝ → ℝ :=
    fun x ↦ (x - s₀) / (2 * r) + Real.sin (Real.pi * (x - s₀) / r) / (2 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (s₀ - r) (s₀ + r), HasDerivAt F (cosineSqFormula s₀ r x) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ (y - s₀) / (2 * r)) (1 / (2 * r)) x := by
      simpa using ((hasDerivAt_id x).sub_const s₀).div_const (2 * r)
    have hlin : HasDerivAt (fun y ↦ Real.pi * (y - s₀) / r) (Real.pi / r) x :=
      ((((hasDerivAt_id x).sub_const s₀).const_mul Real.pi).div_const r).congr_deriv (by ring)
    have h2 := ((Real.hasDerivAt_sin _).comp x hlin).div_const (2 * Real.pi)
    refine (h1.add h2).congr_deriv ?_
    have h2u : Real.pi * (x - s₀) / r = 2 * (Real.pi * (x - s₀) / (2 * r)) := by
      field_simp [hr.ne']
    rw [cosineSqFormula, Real.cos_sq, h2u]; field_simp [hr.ne', Real.pi_ne_zero]
  have hint : IntervalIntegrable (cosineSqFormula s₀ r) volume (s₀ - r) (s₀ + r) :=
    (by unfold cosineSqFormula; fun_prop :
      Continuous (cosineSqFormula s₀ r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; dsimp [F]
  have ha1 : Real.pi * (s₀ + r - s₀) / r = Real.pi := by field_simp [hr.ne']; ring
  have ha2 : Real.pi * (s₀ - r - s₀) / r = -Real.pi := by field_simp [hr.ne']; ring
  rw [ha1, ha2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  field_simp [hr.ne', Real.pi_ne_zero]; ring

/-- `deriv (cosineSqDensity s₀ r)` is Lebesgue integrable on `ℝ` for `0 < r`. -/
theorem integrable_deriv_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (deriv (cosineSqDensity s₀ r)) volume := by
  rw [show deriv (cosineSqDensity s₀ r) = cosineSqDeriv s₀ r from
    funext fun x ↦ (hasDerivAt_cosineSqDensity s₀ hr x).deriv]
  refine (continuous_cosineSqDeriv s₀ hr).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := s₀ - r) (b := s₀ + r)) fun x hx ↦ ?_
  by_contra hnot
  exact hx (by simp [cosineSqDeriv, hnot])

private noncomputable def cosineSqFisherCore (s₀ r x : ℝ) : ℝ :=
  (Real.pi ^ 2 / r ^ 3) * Real.sin (Real.pi * (x - s₀) / (2 * r)) ^ 2

private lemma deriv_sq_div_cosineSqDensity_eq_indicator (s₀ : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (deriv (cosineSqDensity s₀ r) x) ^ 2 / cosineSqDensity s₀ r x =
      (Set.Ioo (s₀ - r) (s₀ + r)).indicator (cosineSqFisherCore s₀ r) x := by
  rw [(hasDerivAt_cosineSqDensity s₀ hr x).deriv]
  by_cases hx_oo : x ∈ Set.Ioo (s₀ - r) (s₀ + r)
  · have hx_cc : x ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨hx_oo.1.le, hx_oo.2.le⟩
    rw [Set.indicator_of_mem hx_oo]
    simp only [cosineSqDeriv, cosineSqDensity_def, hx_cc, ↓reduceIte, cosineSqDerivFormula,
      cosineSqFisherCore]
    set u := Real.pi * (x - s₀) / (2 * r)
    have h2u : Real.pi * (x - s₀) / r = 2 * u := by dsimp [u]; field_simp [hr.ne']
    have hu_mem : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have h2r : 0 < 2 * r := by positivity
      refine ⟨?_, ?_⟩
      · dsimp [u]; rw [lt_div_iff₀ h2r]; nlinarith [Real.pi_pos, hx_oo.1]
      · dsimp [u]; rw [div_lt_div_iff₀ h2r two_pos]; nlinarith [Real.pi_pos, hx_oo.2]
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu_mem
    rw [h2u, Real.sin_two_mul]; field_simp [hr.ne', hcos_pos.ne']
  · rw [Set.indicator_of_notMem hx_oo]
    by_cases hx_cc : x ∈ Set.Icc (s₀ - r) (s₀ + r)
    · have hend : x = s₀ - r ∨ x = s₀ + r := by
        rcases hx_cc.1.eq_or_lt with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr (hx_cc.2.eq_or_lt.resolve_right fun h2 ↦ hx_oo ⟨h1, h2⟩)
      rcases hend with rfl | rfl <;>
        simp [cosineSqDensity_sub_radius s₀ hr.le, cosineSqDensity_add_radius s₀ hr.le]
    · simp [cosineSqDeriv, cosineSqDensity_def, hx_cc]

/-- Integrability of `(deriv (cosineSqDensity s₀ r))² / cosineSqDensity s₀ r` on `ℝ` for `0 < r`. -/
theorem integrable_deriv_sq_div_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ (deriv (cosineSqDensity s₀ r) x) ^ 2 / cosineSqDensity s₀ r x) volume := by
  simp_rw [deriv_sq_div_cosineSqDensity_eq_indicator s₀ hr]
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact ((by unfold cosineSqFisherCore; fun_prop :
    Continuous (cosineSqFisherCore s₀ r)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self

/-- Exact Fisher-information integral `∫ (f')² / f = π² / r²` for `cosineSqDensity s₀ r`. -/
theorem integral_deriv_sq_div_cosineSqDensity (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, (deriv (cosineSqDensity s₀ r) x) ^ 2 / cosineSqDensity s₀ r x =
      Real.pi ^ 2 / r ^ 2 := by
  simp_rw [deriv_sq_div_cosineSqDensity_eq_indicator s₀ hr]
  rw [integral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : s₀ - r ≤ s₀ + r)]
  let G : ℝ → ℝ := fun x ↦
    (Real.pi ^ 2 / r ^ 2) *
      ((x - s₀) / (2 * r) - Real.sin (Real.pi * (x - s₀) / r) / (2 * Real.pi))
  have hG : ∀ x ∈ Set.uIcc (s₀ - r) (s₀ + r), HasDerivAt G (cosineSqFisherCore s₀ r x) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ (y - s₀) / (2 * r)) (1 / (2 * r)) x := by
      simpa using ((hasDerivAt_id x).sub_const s₀).div_const (2 * r)
    have hlin : HasDerivAt (fun y ↦ Real.pi * (y - s₀) / r) (Real.pi / r) x :=
      ((((hasDerivAt_id x).sub_const s₀).const_mul Real.pi).div_const r).congr_deriv (by ring)
    have h2 := ((Real.hasDerivAt_sin _).comp x hlin).div_const (2 * Real.pi)
    refine ((h1.sub h2).const_mul (Real.pi ^ 2 / r ^ 2)).congr_deriv ?_
    have h2u : Real.pi * (x - s₀) / r = 2 * (Real.pi * (x - s₀) / (2 * r)) := by
      field_simp [hr.ne']
    rw [cosineSqFisherCore, Real.sin_sq, Real.cos_sq, h2u, Real.cos_two_mul]
    field_simp [hr.ne', Real.pi_ne_zero]; ring
  have hint : IntervalIntegrable (cosineSqFisherCore s₀ r) volume (s₀ - r) (s₀ + r) :=
    (by unfold cosineSqFisherCore; fun_prop :
      Continuous (cosineSqFisherCore s₀ r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]; dsimp [G]
  have ha1 : Real.pi * (s₀ + r - s₀) / r = Real.pi := by field_simp [hr.ne']; ring
  have ha2 : Real.pi * (s₀ - r - s₀) / r = -Real.pi := by field_simp [hr.ne']; ring
  rw [ha1, ha2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  field_simp [hr.ne', Real.pi_ne_zero]; ring

/-- Borel prior measure on `ℝ` with Lebesgue density `cosineSqDensity s₀ r`. -/
noncomputable def cosineSqPriorMeasure (s₀ r : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cosineSqDensity s₀ r x)

/-- Definitional unfolding of `cosineSqPriorMeasure`. -/
lemma cosineSqPriorMeasure_def (s₀ r : ℝ) :
    cosineSqPriorMeasure s₀ r =
      volume.withDensity fun x ↦ ENNReal.ofReal (cosineSqDensity s₀ r x) := by rfl

/-- For `0 < r`, `cosineSqPriorMeasure s₀ r` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cosineSqPriorMeasure (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (cosineSqPriorMeasure s₀ r) := by
  rw [cosineSqPriorMeasure_def]
  exact (hasLocationScore_withDensity_of_differentiable
    (differentiable_cosineSqDensity s₀ hr) (cosineSqDensity_nonneg s₀ r)
    (integral_cosineSqDensity s₀ hr) (integrable_deriv_cosineSqDensity s₀ hr)
    (integrable_deriv_sq_div_cosineSqDensity s₀ hr)).isProbabilityMeasure

/-- `cosineSqPriorMeasure s₀ r` is almost-everywhere supported in `[s₀ - r, s₀ + r]`. -/
theorem ae_mem_Icc_cosineSqPriorMeasure (s₀ r : ℝ) :
    ∀ᵐ x ∂cosineSqPriorMeasure s₀ r, x ∈ Set.Icc (s₀ - r) (s₀ + r) := by
  rw [ae_iff, show {x : ℝ | x ∉ Set.Icc (s₀ - r) (s₀ + r)} = (Set.Icc (s₀ - r) (s₀ + r))ᶜ from rfl,
    cosineSqPriorMeasure_def, withDensity_apply _ isClosed_Icc.measurableSet.compl]
  have hzero : ∀ x ∈ (Set.Icc (s₀ - r) (s₀ + r))ᶜ,
      ENNReal.ofReal (cosineSqDensity s₀ r x) = 0 := fun x hx ↦ by
    rw [cosineSqDensity_of_notMem_Icc hx, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun isClosed_Icc.measurableSet.compl hzero, lintegral_zero]

/-- Stein location score of `cosineSqPriorMeasure s₀ r` in `L²`. -/
noncomputable def cosineSqLocationScore (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Lp ℝ 2 (cosineSqPriorMeasure s₀ r) :=
  densityLocationScore (cosineSqDensity s₀ r) (differentiable_cosineSqDensity s₀ hr)
    (cosineSqDensity_nonneg s₀ r) (integrable_deriv_sq_div_cosineSqDensity s₀ hr)

/-- For `0 < r`, `cosineSqPriorMeasure s₀ r` admits Stein score `cosineSqLocationScore`. -/
theorem hasLocationScore_cosineSqPriorMeasure (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasLocationScore (cosineSqPriorMeasure s₀ r) (cosineSqLocationScore s₀ hr) :=
  hasLocationScore_withDensity_of_differentiable
    (differentiable_cosineSqDensity s₀ hr) (cosineSqDensity_nonneg s₀ r)
    (integral_cosineSqDensity s₀ hr) (integrable_deriv_cosineSqDensity s₀ hr)
    (integrable_deriv_sq_div_cosineSqDensity s₀ hr)

/-- Exact location Fisher information `J(cosineSqPriorMeasure s₀ r) = π² / r²` for `0 < r`. -/
theorem locationFisherInfo_cosineSqPriorMeasure (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    locationFisherInfo (cosineSqPriorMeasure s₀ r) = ENNReal.ofReal (Real.pi ^ 2 / r ^ 2) := by
  rw [cosineSqPriorMeasure_def, locationFisherInfo_withDensity_of_differentiable
    (differentiable_cosineSqDensity s₀ hr) (cosineSqDensity_nonneg s₀ r)
    (integral_cosineSqDensity s₀ hr) (integrable_deriv_cosineSqDensity s₀ hr)
    (integrable_deriv_sq_div_cosineSqDensity s₀ hr),
    integral_deriv_sq_div_cosineSqDensity s₀ hr]

/-- Real location Fisher information `(locationFisherInfo ...).toReal = π² / r²` for `0 < r`. -/
theorem toReal_locationFisherInfo_cosineSqPriorMeasure (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    (locationFisherInfo (cosineSqPriorMeasure s₀ r)).toReal = Real.pi ^ 2 / r ^ 2 := by
  rw [locationFisherInfo_cosineSqPriorMeasure s₀ hr, ENNReal.toReal_ofReal (by positivity)]

end CosineSqPrior

section LpVanTrees

/-- Regularity of a scalar-parameter Markov observation channel `κ : Kernel ℝ Ω` on `[a, b]` with
score function `S : ℝ → Ω → ℝ`: joint measurability of `S`, zero mean, square-integrability with
a uniform `L²` bound on `[a, b]`, and differentiation of bounded measurable expectations. -/
structure IsRegularScoreChannel {Ω : Type*} [MeasurableSpace Ω]
    (a b : ℝ) (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (S : ℝ → Ω → ℝ) : Prop where
  /-- Joint measurability of `(θ, ω) ↦ S θ ω`. -/
  measurable_score : Measurable (Function.uncurry S)
  /-- Zero mean of `S θ` under `κ θ` for every `θ ∈ [a, b]`. -/
  integral_score_eq_zero : ∀ θ ∈ Set.Icc a b, ∫ ω, S θ ω ∂(κ θ) = 0
  /-- Square-integrability of `S θ` under `κ θ` for every `θ ∈ [a, b]`. -/
  integrable_score_sq : ∀ θ ∈ Set.Icc a b, Integrable (fun ω ↦ S θ ω ^ 2) (κ θ)
  /-- Uniform upper bound on `∫ ω, S θ ω ^ 2 ∂(κ θ)` over `θ ∈ [a, b]`. -/
  bddAbove_integral_score_sq : ∃ M : ℝ, ∀ θ ∈ Set.Icc a b, ∫ ω, S θ ω ^ 2 ∂(κ θ) ≤ M
  /-- Differentiation under `κ θ` for bounded measurable test statistics `g : Ω → ℝ`. -/
  hasDerivAt_integral :
    ∀ (g : Ω → ℝ), Measurable g → (∃ B, ∀ ω, |g ω| ≤ B) →
      ∀ θ ∈ Set.Icc a b,
        HasDerivAt (fun t ↦ ∫ ω, g ω ∂(κ t)) (∫ ω, g ω * S θ ω ∂(κ θ)) θ

/-- Restriction of `IsRegularScoreChannel` to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsRegularScoreChannel.mono {Ω : Type*} [MeasurableSpace Ω]
    {a b a' b' : ℝ} {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (h : IsRegularScoreChannel a b κ S) (ha : a ≤ a') (hb : b' ≤ b) :
    IsRegularScoreChannel a' b' κ S where
  measurable_score := h.measurable_score
  integral_score_eq_zero θ hθ := h.integral_score_eq_zero θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩
  integrable_score_sq θ hθ := h.integrable_score_sq θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩
  bddAbove_integral_score_sq :=
    let ⟨M, hM⟩ := h.bddAbove_integral_score_sq
    ⟨M, fun θ hθ ↦ hM θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩⟩
  hasDerivAt_integral g hg hB θ hθ :=
    h.hasDerivAt_integral g hg hB θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma abs_clampIcc_sub_le {a b θ : ℝ} (hθ : θ ∈ Set.Icc a b) (x : ℝ) :
    |clampIcc a b x - θ| ≤ |x - θ| := by
  have hab : a ≤ b := hθ.1.trans hθ.2
  dsimp [clampIcc]
  rcases le_total x a with hxa | hax
  · rw [min_eq_right (hxa.trans hab), max_eq_left hxa, abs_of_nonpos (by linarith [hθ.1]),
      abs_of_nonpos (by linarith [hθ.1])]; linarith
  · rcases le_total b x with hbx | hxb
    · rw [min_eq_left hbx, max_eq_right hab, abs_of_nonneg (by linarith [hθ.2]),
        abs_of_nonneg (by linarith [hθ.2])]; linarith
    · rw [min_eq_right hxb, max_eq_right hax]

private lemma abs_clampIcc_sub_le_diam {a b θ : ℝ} (hθ : θ ∈ Set.Icc a b) (x : ℝ) :
    |clampIcc a b x - θ| ≤ b - a := by
  have hc := clampIcc_mem_Icc (hθ.1.trans hθ.2) x
  exact abs_le.mpr ⟨by linarith [hc.1, hθ.2], by linarith [hc.2, hθ.1]⟩

private lemma density_endpoints_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : ∀ θ ∉ Set.Icc a b, f θ = 0) :
    f a = 0 ∧ f b = 0 := by
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto f (𝓝[<] a) (𝓝 (f a)) := (hf_cont.tendsto a).mono_left inf_le_left
    have h2 : Tendsto f (𝓝[<] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        (hf_supp x fun h ↦ hx.out.not_ge h.1).symm)
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto f (𝓝[>] b) (𝓝 (f b)) := (hf_cont.tendsto b).mono_left inf_le_left
    have h2 : Tendsto f (𝓝[>] b) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        (hf_supp x fun h ↦ hx.out.not_ge h.2).symm)
    exact tendsto_nhds_unique h1 h2

private lemma mul_deriv_div_self_of_nonneg {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (x : ℝ) :
    f x * (deriv f x / f x) = deriv f x := by
  by_cases hx : f x = 0
  · have hmin : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ hx.symm ▸ hf_nn y
    rw [hx, zero_mul, hmin.deriv_eq_zero]
  · exact mul_div_cancel₀ _ hx

private lemma integrable_score_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (hκ : IsRegularScoreChannel a b κ S) {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    Integrable (S θ) (κ θ) := by
  have hm : Measurable (S θ) := hκ.measurable_score.comp (measurable_const.prodMk measurable_id)
  refine ((hκ.integrable_score_sq θ hθ).add (integrable_const 1)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  nlinarith [sq_abs (S θ ω), abs_nonneg (S θ ω)]

private lemma hasDerivAt_channel_shifted_test {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (hκ : IsRegularScoreChannel a b κ S)
    {y : Ω → ℝ} (hy_meas : Measurable y) (hy_mem : ∀ ω, y ω ∈ Set.Icc a b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : ∀ z, |φ z| ≤ A) {B : ℝ} (hB : ∀ z, |deriv φ z| ≤ B)
    {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    HasDerivAt (fun t ↦ ∫ ω, φ (y ω - t) ∂(κ t))
      (-∫ ω, deriv φ (y ω - θ) ∂(κ θ) + ∫ ω, φ (y ω - θ) * S θ ω ∂(κ θ)) θ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set I₁ : ℝ := ∫ ω, deriv φ (y ω - θ) ∂(κ θ)
  set I₂ : ℝ := ∫ ω, φ (y ω - θ) * S θ ω ∂(κ θ)
  let E₁ : ℝ → ℝ := fun h ↦
    ∫ ω, (φ (y ω - (θ + h)) - φ (y ω - θ) + h * deriv φ (y ω - θ)) ∂(κ (θ + h))
  let E₂ : ℝ → ℝ := fun h ↦ -h * (∫ ω, deriv φ (y ω - θ) ∂(κ (θ + h)) - I₁)
  let E₃ : ℝ → ℝ := fun h ↦ ∫ ω, φ (y ω - θ) ∂(κ (θ + h)) - ∫ ω, φ (y ω - θ) ∂(κ θ) - h * I₂
  have hφ_meas : Measurable φ := hφ.continuous.measurable
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hdφ_meas : Measurable (deriv φ) := hdφ_cont.measurable
  have hsplit : ∀ h : ℝ,
      (∫ ω, φ (y ω - (θ + h)) ∂(κ (θ + h))) - (∫ ω, φ (y ω - θ) ∂(κ θ)) -
        h • (-I₁ + I₂) = E₁ h + E₂ h + E₃ h := by
    intro h
    have hi_shift : Integrable (fun ω ↦ φ (y ω - (θ + h))) (κ (θ + h)) :=
      Integrable.of_bound (hφ_meas.comp (hy_meas.sub_const _)).aestronglyMeasurable A
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hA _)
    have hi_base : Integrable (fun ω ↦ φ (y ω - θ)) (κ (θ + h)) :=
      Integrable.of_bound (hφ_meas.comp (hy_meas.sub_const _)).aestronglyMeasurable A
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hA _)
    have hi_der : Integrable (fun ω ↦ h * deriv φ (y ω - θ)) (κ (θ + h)) :=
      (Integrable.of_bound (hdφ_meas.comp (hy_meas.sub_const _)).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB _)).const_mul h
    have hE1 : E₁ h = (∫ ω, φ (y ω - (θ + h)) ∂(κ (θ + h))) -
        (∫ ω, φ (y ω - θ) ∂(κ (θ + h))) +
        h * ∫ ω, deriv φ (y ω - θ) ∂(κ (θ + h)) := by
      dsimp [E₁]
      rw [integral_add (f := fun ω ↦ φ (y ω - (θ + h)) - φ (y ω - θ))
          (g := fun ω ↦ h * deriv φ (y ω - θ)) (hi_shift.sub hi_base) hi_der,
        integral_sub hi_shift hi_base, integral_const_mul]
    rw [hE1]; dsimp only [E₂, E₃, I₁, I₂]; rw [smul_eq_mul]; ring
  have hE3 : E₃ =o[𝓝 0] fun h : ℝ ↦ h := by
    simpa [E₃, I₂, smul_eq_mul] using hasDerivAt_iff_isLittleO_nhds_zero.mp
      (hκ.hasDerivAt_integral (fun ω ↦ φ (y ω - θ))
        (hφ_meas.comp (hy_meas.sub_const θ)) ⟨A, fun ω ↦ hA _⟩ θ hθ)
  have hE2 : E₂ =o[𝓝 0] fun h : ℝ ↦ h := by
    let G : ℝ → ℝ := fun t ↦ ∫ ω, deriv φ (y ω - θ) ∂(κ t)
    have hG_cont : ContinuousAt G θ :=
      (hκ.hasDerivAt_integral (fun ω ↦ deriv φ (y ω - θ))
        (hdφ_meas.comp (hy_meas.sub_const θ)) ⟨B, fun ω ↦ hB _⟩ θ hθ).continuousAt
    have hadd : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
      have ht : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 (θ + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rwa [add_zero] at ht
    have htend : Tendsto (fun h : ℝ ↦ G (θ + h) - G θ) (𝓝 0) (𝓝 0) := by
      simpa using (hG_cont.tendsto.comp hadd).sub_const (G θ)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.tendsto_nhds.mp htend c hc] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [E₂, G, I₁] at hh ⊢
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  have hE1 : E₁ =o[𝓝 0] fun h : ℝ ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let K : Set ℝ := Set.Icc (-(b - a) - 1) ((b - a) + 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hdφ_cont.continuousOn) c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ_pos)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
    have hhδ : |h| < δ := lt_of_lt_of_le hh (min_le_right _ _)
    rcases eq_or_ne h 0 with rfl | hne
    · simp [E₁]
    · have hpt : ∀ ω : Ω,
          ‖φ (y ω - (θ + h)) - φ (y ω - θ) + h * deriv φ (y ω - θ)‖ ≤ c * ‖h‖ := by
        intro ω
        set z₀ := y ω - θ
        set z₁ := y ω - (θ + h)
        have hz₀_diam : |z₀| ≤ b - a :=
          abs_le.mpr ⟨by linarith [(hy_mem ω).1, hθ.2], by linarith [(hy_mem ω).2, hθ.1]⟩
        have hz₀_K : z₀ ∈ K := ⟨by linarith [(abs_le.mp hz₀_diam).1],
          by linarith [(abs_le.mp hz₀_diam).2]⟩
        have hdiff_φ : Differentiable ℝ φ := hφ.differentiable one_ne_zero
        have hmvt : ∃ ξ, |ξ - z₀| ≤ |h| ∧ φ z₁ - φ z₀ = -h * deriv φ ξ := by
          rcases lt_trichotomy z₁ z₀ with hlt | heq | hgt
          · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hlt hdiff_φ.continuous.continuousOn
              hdiff_φ.differentiableOn
            have hz10 : z₀ - z₁ = h := by dsimp [z₀, z₁]; ring
            refine ⟨ξ, abs_le.mpr ⟨by linarith [hξ.1, hξ.2, le_abs_self h, neg_le_abs h],
              by linarith [hξ.1, hξ.2, le_abs_self h, neg_le_abs h]⟩, ?_⟩
            rw [eq_div_iff (hz10 ▸ hne)] at hsl; linarith
          · exfalso; apply hne; dsimp [z₀, z₁] at heq; linarith
          · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope φ hgt hdiff_φ.continuous.continuousOn
              hdiff_φ.differentiableOn
            have hz10 : z₁ - z₀ = -h := by dsimp [z₀, z₁]; ring
            refine ⟨ξ, abs_le.mpr ⟨by linarith [hξ.1, hξ.2, le_abs_self h, neg_le_abs h],
              by linarith [hξ.1, hξ.2, le_abs_self h, neg_le_abs h]⟩, ?_⟩
            rw [eq_div_iff (hz10 ▸ neg_ne_zero.mpr hne)] at hsl; linarith
        obtain ⟨ξ, hξ_dist, hξ_eq⟩ := hmvt
        have hξ_K : ξ ∈ K := ⟨by linarith [(abs_le.mp hz₀_diam).1, (abs_le.mp hξ_dist).1, hh1],
          by linarith [(abs_le.mp hz₀_diam).2, (abs_le.mp hξ_dist).2, hh1]⟩
        have hd_lt : |deriv φ ξ - deriv φ z₀| < c := by
          simpa [Real.dist_eq] using hδ ξ hξ_K z₀ hz₀_K
            (by rw [Real.dist_eq]; exact lt_of_le_of_lt hξ_dist hhδ)
        rw [hξ_eq, show -h * deriv φ ξ + h * deriv φ z₀ = h * (deriv φ z₀ - deriv φ ξ) by ring]
        simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_sub_comm, mul_comm]
        exact mul_le_mul_of_nonneg_right hd_lt.le (abs_nonneg h)
      calc ‖E₁ h‖ ≤ c * ‖h‖ * (κ (θ + h)).real Set.univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ hpt)
        _ = c * ‖h‖ := by rw [probReal_univ, mul_one]
  simpa only [hsplit] using (hE1.add hE2).add hE3

private lemma l2_inner_eq_integral_mul' {α : Type*} [MeasurableSpace α] {m : Measure α}
    {u v : Lp ℝ 2 m} {U V : α → ℝ} (hu : (u : α → ℝ) =ᵐ[m] U) (hv : (v : α → ℝ) =ᵐ[m] V) :
    ⟪u, v⟫_ℝ = ∫ x, U x * V x ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hu.and hv).mono fun x ⟨hx, hy⟩ ↦ ?_)
  dsimp only; rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma jointChannelScore_memLp_and_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_supp : ∀ θ ∉ Set.Icc a b, f θ = 0) (hf_mass : ∫ θ, f θ = 1)
    (hf'_int : Integrable (deriv f) volume)
    (hJ_int : Integrable (fun θ ↦ (deriv f θ) ^ 2 / f θ) volume)
    {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (hκ : IsRegularScoreChannel a b κ S) :
    let μ := volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)
    ∃ hW : MemLp (fun q : ℝ × Ω ↦ S q.1 q.2 + deriv f q.1 / f q.1) 2 (μ ⊗ₘ κ),
      ‖hW.toLp (fun q : ℝ × Ω ↦ S q.1 q.2 + deriv f q.1 / f q.1)‖ ^ 2 =
        (∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂μ) + (locationFisherInfo μ).toReal := by
  intro μ
  have hμ_score := hasLocationScore_withDensity_of_differentiable
    hf_diff hf_nn hf_mass hf'_int hJ_int
  let _ : IsProbabilityMeasure μ := hμ_score.isProbabilityMeasure
  have hf_meas : Measurable f := hf_diff.continuous.measurable
  have hμ_ae_Icc : ∀ᵐ θ ∂μ, θ ∈ Set.Icc a b := by
    rw [ae_iff, show {θ : ℝ | θ ∉ Set.Icc a b} = (Set.Icc a b)ᶜ from rfl,
      withDensity_apply _ isClosed_Icc.measurableSet.compl]
    have h0 : ∀ θ ∈ (Set.Icc a b)ᶜ, ENNReal.ofReal (f θ) = 0 := fun θ hθ ↦ by
      rw [hf_supp θ hθ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun isClosed_Icc.measurableSet.compl h0, lintegral_zero]
  have hmp_fst : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  obtain ⟨M_S, hM_S⟩ := hκ.bddAbove_integral_score_sq
  have hS_sq_int_joint : Integrable (fun q : ℝ × Ω ↦ S q.1 q.2 ^ 2) (μ ⊗ₘ κ) := by
    have hsm : Measurable (fun q : ℝ × Ω ↦ S q.1 q.2 ^ 2) := hκ.measurable_score.pow_const 2
    rw [Measure.integrable_compProd_iff hsm.aestronglyMeasurable]
    refine ⟨hμ_ae_Icc.mono fun θ hθ ↦ hκ.integrable_score_sq θ hθ, ?_⟩
    refine Integrable.of_bound
      ((hsm.norm.stronglyMeasurable).integral_kernel_prod_right').aestronglyMeasurable
      (max M_S 0) (hμ_ae_Icc.mono fun θ hθ ↦ ?_)
    have h_eq : ∫ ω, ‖S θ ω ^ 2‖ ∂(κ θ) = ∫ ω, S θ ω ^ 2 ∂(κ θ) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [h_eq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hM_S θ hθ).trans (le_max_left _ _)
  have hS_memLp : MemLp (Function.uncurry S) 2 (μ ⊗ₘ κ) :=
    (memLp_two_iff_integrable_sq hκ.measurable_score.aestronglyMeasurable).mpr hS_sq_int_joint
  have hP_memLp_μ : MemLp (fun θ : ℝ ↦ deriv f θ / f θ) 2 μ :=
    ((memLp_densityLocationScore hf_diff hf_nn hJ_int).neg).congr_norm
      ((measurable_deriv f).div hf_meas).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by simp [neg_div])
  have hP_memLp : MemLp (fun q : ℝ × Ω ↦ deriv f q.1 / f q.1) 2 (μ ⊗ₘ κ) :=
    hP_memLp_μ.comp_measurePreserving hmp_fst
  let W_fn : ℝ × Ω → ℝ := fun q ↦ S q.1 q.2 + deriv f q.1 / f q.1
  have hW_memLp : MemLp W_fn 2 (μ ⊗ₘ κ) := hS_memLp.add hP_memLp
  refine ⟨hW_memLp, ?_⟩
  rw [MemLp.norm_toLp_sq hW_memLp]
  simp_rw [Real.norm_eq_abs, sq_abs]
  have hcross_int : Integrable (fun q : ℝ × Ω ↦ S q.1 q.2 * (deriv f q.1 / f q.1)) (μ ⊗ₘ κ) :=
    hS_memLp.integrable_mul hP_memLp
  have hP_sq_int : Integrable (fun q : ℝ × Ω ↦ (deriv f q.1 / f q.1) ^ 2) (μ ⊗ₘ κ) :=
    (memLp_two_iff_integrable_sq hP_memLp.aestronglyMeasurable).mp hP_memLp
  have hexpand : (fun q : ℝ × Ω ↦ W_fn q ^ 2) =
      fun q ↦ (S q.1 q.2 ^ 2 + 2 * (S q.1 q.2 * (deriv f q.1 / f q.1))) +
        (deriv f q.1 / f q.1) ^ 2 := by ext q; dsimp [W_fn]; ring
  have hcross_zero : ∫ q : ℝ × Ω, S q.1 q.2 * (deriv f q.1 / f q.1) ∂(μ ⊗ₘ κ) = 0 := by
    rw [Measure.integral_compProd hcross_int]
    refine integral_eq_zero_of_ae (hμ_ae_Icc.mono fun θ hθ ↦ ?_)
    dsimp only [Pi.zero_apply]
    simp_rw [mul_comm (S θ _) (deriv f θ / f θ)]
    rw [integral_const_mul, hκ.integral_score_eq_zero θ hθ, mul_zero]
  have hP_iter : ∫ q : ℝ × Ω, (deriv f q.1 / f q.1) ^ 2 ∂(μ ⊗ₘ κ) =
      (locationFisherInfo μ).toReal := by
    rw [Measure.integral_compProd hP_sq_int, hμ_score.toReal_locationFisherInfo_eq_integral_sq]
    refine integral_congr_ae ((densityLocationScore_ae_eq hf_diff hf_nn hJ_int).mono fun θ hθ ↦ ?_)
    dsimp only at hθ ⊢
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hθ]; ring
  rw [hexpand,
    integral_add (f := fun q : ℝ × Ω ↦ S q.1 q.2 ^ 2 + 2 * (S q.1 q.2 * (deriv f q.1 / f q.1)))
      (g := fun q ↦ (deriv f q.1 / f q.1) ^ 2)
      (hS_sq_int_joint.add (hcross_int.const_mul 2)) hP_sq_int,
    integral_add (f := fun q : ℝ × Ω ↦ S q.1 q.2 ^ 2)
      (g := fun q ↦ 2 * (S q.1 q.2 * (deriv f q.1 / f q.1)))
      hS_sq_int_joint (hcross_int.const_mul 2),
    integral_const_mul, hcross_zero, mul_zero, add_zero,
    Measure.integral_compProd hS_sq_int_joint, hP_iter]

private lemma integral_deriv_clamped_eq_joint_score {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_supp : ∀ θ ∉ Set.Icc a b, f θ = 0) (hf_mass : ∫ θ, f θ = 1)
    (hf'_int : Integrable (deriv f) volume)
    [IsProbabilityMeasure (volume.withDensity fun θ ↦ ENNReal.ofReal (f θ))]
    {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ} (hκ : IsRegularScoreChannel a b κ S)
    {y : Ω → ℝ} (hy_meas : Measurable y) (hy_mem : ∀ ω, y ω ∈ Set.Icc a b)
    (hW_memLp : MemLp (fun q : ℝ × Ω ↦ S q.1 q.2 + deriv f q.1 / f q.1) 2
      ((volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)) ⊗ₘ κ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : ℝ} (hA : ∀ z, |φ z| ≤ A) {B : ℝ} (hB : ∀ z, |deriv φ z| ≤ B) :
    ∫ z, deriv φ z ∂(((volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)) ⊗ₘ κ).map
        fun q : ℝ × Ω ↦ y q.2 - q.1) =
      ∫ q, φ (y q.2 - q.1) * (S q.1 q.2 + deriv f q.1 / f q.1)
        ∂((volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)) ⊗ₘ κ) := by
  set μ : Measure ℝ := volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)
  let Z : ℝ × Ω → ℝ := fun q ↦ y q.2 - q.1
  have hZ_meas : Measurable Z := (hy_meas.comp measurable_snd).sub measurable_fst
  have hf_meas : Measurable f := hf_diff.continuous.measurable
  have hf_int : Integrable f volume := by
    by_contra hni; rw [integral_undef hni] at hf_mass; exact zero_ne_one hf_mass
  obtain ⟨hfa0, hfb0⟩ := density_endpoints_eq_zero hf_diff.continuous hf_supp
  obtain ⟨M_S, hM_S⟩ := hκ.bddAbove_integral_score_sq
  have hφ_m : Measurable φ := hφ.continuous.measurable
  have hdφ_m : Measurable (deriv φ) := (hφ.continuous_deriv le_rfl).measurable
  let H : ℝ → ℝ := fun θ ↦ ∫ ω, φ (y ω - θ) ∂(κ θ)
  let A_fn : ℝ → ℝ := fun θ ↦ ∫ ω, deriv φ (y ω - θ) ∂(κ θ)
  let B_fn : ℝ → ℝ := fun θ ↦ ∫ ω, φ (y ω - θ) * S θ ω ∂(κ θ)
  let H' : ℝ → ℝ := fun θ ↦ -A_fn θ + B_fn θ
  have hH_deriv : ∀ θ ∈ Set.uIcc a b, HasDerivAt H (H' θ) θ := by
    rw [Set.uIcc_of_le hab.le]
    exact fun θ hθ ↦ hasDerivAt_channel_shifted_test hκ hy_meas hy_mem hφ hA hB hθ
  have hA_nn : 0 ≤ A := (abs_nonneg (φ 0)).trans (hA 0)
  have hA_bd_all : ∀ θ : ℝ, |A_fn θ| ≤ B := fun θ ↦ by
    have h1 := norm_integral_le_of_norm_le_const (μ := κ θ) (f := fun ω ↦ deriv φ (y ω - θ))
      (C := B) (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hB _)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h1
  have hH'_int : IntervalIntegrable H' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    have hH'_eq : Set.EqOn (deriv H) H' (Set.Icc a b) := fun θ hθ ↦ by
      rw [← Set.uIcc_of_le hab.le] at hθ; exact (hH_deriv θ hθ).deriv
    refine (Integrable.of_bound (measurable_deriv H).aestronglyMeasurable
      (B + A * (max M_S 0 + 1)) ?_).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ hH'_eq hθ)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [hH'_eq hθ, Real.norm_eq_abs]
    have hS1 : ∫ ω, |S θ ω| ∂(κ θ) ≤ max M_S 0 + 1 := by
      calc ∫ ω, |S θ ω| ∂(κ θ) ≤ ∫ ω, (S θ ω ^ 2 + 1) ∂(κ θ) :=
            integral_mono (integrable_score_of_sq hκ hθ).norm
              ((hκ.integrable_score_sq θ hθ).add (integrable_const 1))
              fun ω ↦ by dsimp; nlinarith [sq_abs (S θ ω), abs_nonneg (S θ ω)]
        _ = (∫ ω, S θ ω ^ 2 ∂(κ θ)) + 1 := by
            rw [integral_add (hκ.integrable_score_sq θ hθ) (integrable_const 1),
              integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ max M_S 0 + 1 := by linarith [hM_S θ hθ, le_max_left M_S 0]
    have hB_bd : |B_fn θ| ≤ A * (max M_S 0 + 1) := by
      calc |B_fn θ| ≤ ∫ ω, |φ (y ω - θ) * S θ ω| ∂(κ θ) := abs_integral_le_integral_abs
        _ ≤ ∫ ω, A * |S θ ω| ∂(κ θ) := by
            refine integral_mono ?_ ((integrable_score_of_sq hκ hθ).norm.const_mul A) fun _ ↦ ?_
            · exact (((integrable_score_of_sq hκ hθ).norm.const_mul A).mono'
                (((hφ_m.comp (hy_meas.sub_const θ)).mul (hκ.measurable_score.comp
                  (measurable_const.prodMk measurable_id))).norm).aestronglyMeasurable
                (ae_of_all _ fun _ ↦ by
                  simp_rw [Real.norm_eq_abs]; rw [abs_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)))
            · dsimp; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
        _ = A * ∫ ω, |S θ ω| ∂(κ θ) := integral_const_mul A _
        _ ≤ A * (max M_S 0 + 1) := mul_le_mul_of_nonneg_left hS1 hA_nn
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hA_bd_all θ])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ (hf_diff θ).hasDerivAt) hH_deriv hf'_int.intervalIntegrable hH'_int
  rw [hfa0, hfb0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs_int : Integrable (fun q : ℝ × Ω ↦ deriv φ (Z q)) (μ ⊗ₘ κ) :=
    Integrable.of_bound (hdφ_m.comp hZ_meas).aestronglyMeasurable B
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hB _)
  have hlhs : ∫ z, deriv φ z ∂((μ ⊗ₘ κ).map Z) = ∫ θ in a..b, f θ * A_fn θ := by
    rw [integral_map hZ_meas.aemeasurable hdφ_m.aestronglyMeasurable,
      Measure.integral_compProd hlhs_int,
      integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by simp [hf_supp θ hθ],
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab.le]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [A_fn, Z]; rw [ENNReal.toReal_ofReal (hf_nn θ)]
  have hrhs_int : Integrable (fun q : ℝ × Ω ↦ φ (Z q) * (S q.1 q.2 + deriv f q.1 / f q.1))
      (μ ⊗ₘ κ) :=
    (MemLp.of_bound (p := 2) (hφ_m.comp hZ_meas).aestronglyMeasurable A
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hA _)).integrable_mul hW_memLp
  have hrhs : ∫ q, φ (Z q) * (S q.1 q.2 + deriv f q.1 / f q.1) ∂(μ ⊗ₘ κ) =
      ∫ θ in a..b, ((f θ * H' θ + f θ * A_fn θ) + deriv f θ * H θ) := by
    rw [Measure.integral_compProd hrhs_int,
      integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by simp [hf_supp θ hθ],
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab.le]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hθ; dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (hf_nn θ)]
    have hφ_int_θ : Integrable (fun ω ↦ φ (y ω - θ)) (κ θ) :=
      Integrable.of_bound (hφ_m.comp (hy_meas.sub_const θ)).aestronglyMeasurable A
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hA _)
    have hφS_int_θ : Integrable (fun ω ↦ φ (y ω - θ) * S θ ω) (κ θ) :=
      ((integrable_score_of_sq hκ hθ).norm.const_mul A).mono'
        ((hφ_m.comp (hy_meas.sub_const θ)).mul
          (hκ.measurable_score.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _))
    have hsplit_ω : (fun ω ↦ φ (Z (θ, ω)) * (S θ ω + deriv f θ / f θ)) =
        fun ω ↦ φ (y ω - θ) * S θ ω + (deriv f θ / f θ) * φ (y ω - θ) := by ext ω; dsimp [Z]; ring
    rw [hsplit_ω, integral_add hφS_int_θ (hφ_int_θ.const_mul _), integral_const_mul,
      mul_add, ← mul_assoc, mul_deriv_div_self_of_nonneg hf_nn θ]
    dsimp [H', B_fn, H]; ring
  have hu1 : IntervalIntegrable (fun θ ↦ f θ * H' θ) volume a b :=
    hH'_int.continuousOn_mul hf_diff.continuous.continuousOn
  have hu2 : IntervalIntegrable (fun θ ↦ f θ * A_fn θ) volume a b := by
    have hA_sm : StronglyMeasurable A_fn :=
      ((hdφ_m.comp hZ_meas).stronglyMeasurable).integral_kernel_prod_right'
    refine ((hf_int.norm.const_mul B).mono'
      (hf_meas.stronglyMeasurable.mul hA_sm).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)).intervalIntegrable
    simp_rw [Real.norm_eq_abs]; rw [Pi.mul_apply, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA_bd_all θ) (abs_nonneg (f θ))
  have hu3 : IntervalIntegrable (fun θ ↦ deriv f θ * H θ) volume a b :=
    hf'_int.intervalIntegrable.mul_continuousOn
      (fun θ hθ ↦ (hH_deriv θ hθ).continuousAt.continuousWithinAt)
  rw [hlhs, hrhs,
    intervalIntegral.integral_add (f := fun θ ↦ f θ * H' θ + f θ * A_fn θ)
      (g := fun θ ↦ deriv f θ * H θ) (hu1.add hu2) hu3,
    intervalIntegral.integral_add (f := fun θ ↦ f θ * H' θ) (g := fun θ ↦ f θ * A_fn θ) hu1 hu2,
    hibp]; ring

/-- **Scalar Bayesian `Lᵖ` van Trees Inequality on `[a, b]`**: let `f : ℝ → ℝ` be a differentiable
probability density supported in `[a, b]` (`a < b`) with integrable `f'` and `(f')² / f`, let
`κ : Kernel ℝ Ω` be a Markov kernel satisfying `IsRegularScoreChannel a b κ S`, and let `0 < p`.
For every measurable estimator `θhat : Ω → ℝ` with finite `Lᵖ` Bayes risk under `μ ⊗ₘ κ`
(where `μ = f dθ`),
`(√(2πe) / C_ME(p)) ^ p * (∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂μ + J(μ)) ^ (-p / 2) ≤`
`∫ q, |θhat q.2 - q.1| ^ p ∂(μ ⊗ₘ κ)`. -/
theorem lp_van_trees_interval {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_nn : ∀ θ, 0 ≤ f θ)
    (hf_supp : ∀ θ ∉ Set.Icc a b, f θ = 0) (hf_mass : ∫ θ, f θ = 1)
    (hf'_int : Integrable (deriv f) volume)
    (hJ_int : Integrable (fun θ ↦ (deriv f θ) ^ 2 / f θ) volume)
    {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (hκ : IsRegularScoreChannel a b κ S) {p : ℝ} (hp : 0 < p)
    {θhat : Ω → ℝ} (hθhat : Measurable θhat)
    (h_risk : Integrable (fun q : ℝ × Ω ↦ |θhat q.2 - q.1| ^ p)
      ((volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)) ⊗ₘ κ)) :
    (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p *
        ((∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂(volume.withDensity fun θ ↦ ENNReal.ofReal (f θ))) +
          (locationFisherInfo (volume.withDensity fun θ ↦ ENNReal.ofReal (f θ))).toReal) ^
            (-(p / 2)) ≤
      ∫ q, |θhat q.2 - q.1| ^ p ∂((volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)) ⊗ₘ κ) := by
  set μ : Measure ℝ := volume.withDensity fun θ ↦ ENNReal.ofReal (f θ)
  let _ : IsProbabilityMeasure μ :=
    (hasLocationScore_withDensity_of_differentiable hf_diff hf_nn hf_mass
      hf'_int hJ_int).isProbabilityMeasure
  have hμ_ae_Icc : ∀ᵐ θ ∂μ, θ ∈ Set.Icc a b := by
    rw [ae_iff, show {θ : ℝ | θ ∉ Set.Icc a b} = (Set.Icc a b)ᶜ from rfl,
      withDensity_apply _ isClosed_Icc.measurableSet.compl]
    have h0 : ∀ θ ∈ (Set.Icc a b)ᶜ, ENNReal.ofReal (f θ) = 0 := fun θ hθ ↦ by
      rw [hf_supp θ hθ, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun isClosed_Icc.measurableSet.compl h0, lintegral_zero]
  let y : Ω → ℝ := fun ω ↦ clampIcc a b (θhat ω)
  have hy_meas : Measurable y := measurable_const.max (measurable_const.min hθhat)
  have hy_mem : ∀ ω, y ω ∈ Set.Icc a b := fun ω ↦ clampIcc_mem_Icc hab.le (θhat ω)
  let Z : ℝ × Ω → ℝ := fun q ↦ y q.2 - q.1
  have hZ_meas : Measurable Z := (hy_meas.comp measurable_snd).sub measurable_fst
  set P_Z : Measure ℝ := (μ ⊗ₘ κ).map Z
  have hmp_Z : MeasurePreserving Z (μ ⊗ₘ κ) P_Z := ⟨hZ_meas, rfl⟩
  let _ : IsProbabilityMeasure P_Z :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp_fst : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hq_ae_Icc : ∀ᵐ q ∂(μ ⊗ₘ κ), q.1 ∈ Set.Icc a b :=
    hmp_fst.quasiMeasurePreserving.ae hμ_ae_Icc
  have hZ_ae_bdd : ∀ᵐ z ∂P_Z, |z| ≤ b - a := by
    rw [ae_map_iff hZ_meas.aemeasurable (isClosed_le (by fun_prop) continuous_const).measurableSet]
    exact hq_ae_Icc.mono fun q hq ↦ abs_clampIcc_sub_le_diam hq (θhat q.2)
  have hZ_memLp2 : MemLp id 2 P_Z :=
    MemLp.of_bound aemeasurable_id.aestronglyMeasurable (b - a)
      (hZ_ae_bdd.mono fun z hz ↦ by rwa [Real.norm_eq_abs])
  have hZ_int_p : Integrable (fun z : ℝ ↦ |z| ^ p) P_Z :=
    Integrable.of_bound (by fun_prop) ((b - a) ^ p) (hZ_ae_bdd.mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) p)]
      exact Real.rpow_le_rpow (abs_nonneg z) hz hp.le)
  let W_fn : ℝ × Ω → ℝ := fun q ↦ S q.1 q.2 + deriv f q.1 / f q.1
  obtain ⟨hW_memLp, hW_norm_sq⟩ :=
    jointChannelScore_memLp_and_norm_sq hf_diff hf_nn hf_supp hf_mass hf'_int hJ_int hκ
  let W_L2 : Lp ℝ 2 (μ ⊗ₘ κ) := hW_memLp.toLp W_fn
  let pullZ : Lp ℝ 2 P_Z →ₗ[ℝ] Lp ℝ 2 (μ ⊗ₘ κ) :=
    Lp.compMeasurePreservingₗ (E := ℝ) (p := 2) ℝ Z hmp_Z
  have hpullZ_norm : ∀ g : Lp ℝ 2 P_Z, ‖pullZ g‖ = ‖g‖ :=
    fun g ↦ Lp.norm_compMeasurePreserving g hmp_Z
  let dualMap : Lp ℝ 2 P_Z →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ⟪pullZ g, W_L2⟫_ℝ
      map_add' := fun g₁ g₂ ↦ by rw [map_add, inner_add_left]
      map_smul' := fun c g ↦ by rw [map_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
  let L_Z : StrongDual ℝ (Lp ℝ 2 P_Z) :=
    dualMap.mkContinuous ‖W_L2‖ fun g ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (pullZ g) W_L2).trans_eq (by rw [hpullZ_norm g, mul_comm])
  let ρ_Z : Lp ℝ 2 P_Z := (InnerProductSpace.toDual ℝ (Lp ℝ 2 P_Z)).symm L_Z
  have hρ_Z_norm : ‖ρ_Z‖ ≤ ‖W_L2‖ := by
    rw [(InnerProductSpace.toDual ℝ (Lp ℝ 2 P_Z)).symm.norm_map]
    exact LinearMap.mkContinuous_norm_le dualMap (norm_nonneg W_L2) _
  have hρ_Z : HasLocationScore P_Z ρ_Z := by
    rw [hasLocationScore_iff]
    refine ⟨inferInstance, fun φ hφ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
    let g_φ : Lp ℝ 2 P_Z :=
      (MemLp.of_bound hφ.continuous.measurable.aestronglyMeasurable A
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hA z)).toLp φ
    have h_riesz : ∫ z, φ z * ρ_Z z ∂P_Z = ∫ q, φ (Z q) * W_fn q ∂(μ ⊗ₘ κ) := by
      have hin1 : ⟪g_φ, ρ_Z⟫_ℝ = ∫ z, φ z * ρ_Z z ∂P_Z :=
        l2_inner_eq_integral_mul' (MemLp.coeFn_toLp _) Filter.EventuallyEq.rfl
      have hpull_ae : (pullZ g_φ : ℝ × Ω → ℝ) =ᵐ[μ ⊗ₘ κ] fun q ↦ φ (Z q) :=
        (Lp.coeFn_compMeasurePreserving g_φ hmp_Z).trans
          (hmp_Z.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp _))
      have hin2 : ⟪pullZ g_φ, W_L2⟫_ℝ = ∫ q, φ (Z q) * W_fn q ∂(μ ⊗ₘ κ) :=
        l2_inner_eq_integral_mul' hpull_ae (MemLp.coeFn_toLp hW_memLp)
      rw [← hin1, real_inner_comm, show ⟪ρ_Z, g_φ⟫_ℝ = L_Z g_φ from
        InnerProductSpace.toDual_symm_apply, show L_Z g_φ = ⟪pullZ g_φ, W_L2⟫_ℝ from rfl, hin2]
    rw [h_riesz]
    exact integral_deriv_clamped_eq_joint_score hab hf_diff hf_nn hf_supp hf_mass hf'_int hκ
      hy_meas hy_mem hW_memLp hφ hA hB
  have hefr := hρ_Z.efroimovich_lp_cramer_rao hZ_memLp2 hp hZ_int_p
  have hJ_Z_pos : 0 < (locationFisherInfo P_Z).toReal := hρ_Z.toReal_locationFisherInfo_pos
  have hJ_Z_le : (locationFisherInfo P_Z).toReal ≤
      (∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂μ) + (locationFisherInfo μ).toReal := by
    rw [hρ_Z.toReal_locationFisherInfo, ← hW_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg ρ_Z) hρ_Z_norm 2
  have hpow_mono : ((∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂μ) + (locationFisherInfo μ).toReal) ^
        (-(p / 2)) ≤
      (locationFisherInfo P_Z).toReal ^ (-(p / 2)) :=
    Real.rpow_le_rpow_of_nonpos hJ_Z_pos hJ_Z_le (by linarith)
  have hclamp_risk : ∫ z, |z| ^ p ∂P_Z ≤ ∫ q, |θhat q.2 - q.1| ^ p ∂(μ ⊗ₘ κ) := by
    rw [integral_map hZ_meas.aemeasurable (by fun_prop)]
    have hZ_p_joint : Integrable (fun q : ℝ × Ω ↦ |Z q| ^ p) (μ ⊗ₘ κ) :=
      (integrable_map_measure (g := fun z : ℝ ↦ |z| ^ p) (f := Z)
        (by fun_prop) hZ_meas.aemeasurable).mp hZ_int_p
    refine integral_mono_ae hZ_p_joint h_risk (hq_ae_Icc.mono fun q hq ↦ ?_)
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_clampIcc_sub_le hq (θhat q.2)) hp.le
  have hC_nn : 0 ≤ (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p :=
    Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) (lpMaxEntropyConst_pos hp).le) p
  exact (mul_le_mul_of_nonneg_left hpow_mono hC_nn).trans (hefr.trans hclamp_risk)

/-- **Scalar Bayesian `Lᵖ` van Trees Inequality under the Cosine-Squared Prior**: for `0 < r`,
any Markov channel `κ : Kernel ℝ Ω` satisfying `IsRegularScoreChannel (s₀ - r) (s₀ + r) κ S`,
`0 < p`, and any measurable estimator `θhat : Ω → ℝ` with finite `Lᵖ` Bayes risk under
`cosineSqPriorMeasure s₀ r ⊗ₘ κ`,
`(√(2πe) / C_ME(p)) ^ p *`
`(∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r + π² / r²) ^ (-p / 2) ≤`
`∫ q, |θhat q.2 - q.1| ^ p ∂(cosineSqPriorMeasure s₀ r ⊗ₘ κ)`. -/
theorem lp_van_trees_cosineSqPriorMeasure {Ω : Type*} [MeasurableSpace Ω]
    (s₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (hκ : IsRegularScoreChannel (s₀ - r) (s₀ + r) κ S) {p : ℝ} (hp : 0 < p)
    {θhat : Ω → ℝ} (hθhat : Measurable θhat)
    (h_risk : Integrable (fun q : ℝ × Ω ↦ |θhat q.2 - q.1| ^ p) (cosineSqPriorMeasure s₀ r ⊗ₘ κ)) :
    (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p *
        ((∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r) +
          Real.pi ^ 2 / r ^ 2) ^ (-(p / 2)) ≤
      ∫ q, |θhat q.2 - q.1| ^ p ∂(cosineSqPriorMeasure s₀ r ⊗ₘ κ) := by
  have hvt := lp_van_trees_interval (by linarith : s₀ - r < s₀ + r)
    (differentiable_cosineSqDensity s₀ hr) (cosineSqDensity_nonneg s₀ r)
    (fun _ hθ ↦ cosineSqDensity_of_notMem_Icc hθ)
    (integral_cosineSqDensity s₀ hr) (integrable_deriv_cosineSqDensity s₀ hr)
    (integrable_deriv_sq_div_cosineSqDensity s₀ hr) hκ hp hθhat
    (by rwa [← cosineSqPriorMeasure_def])
  rwa [← cosineSqPriorMeasure_def, toReal_locationFisherInfo_cosineSqPriorMeasure s₀ hr] at hvt

/-- Iterated-integral form of `lp_van_trees_cosineSqPriorMeasure` under a pointwise
Fisher-information upper bound `I_max` on `[s₀ - r, s₀ + r]`. -/
theorem lp_van_trees_cosineSqPriorMeasure_iterated {Ω : Type*} [MeasurableSpace Ω]
    (s₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {S : ℝ → Ω → ℝ}
    (hκ : IsRegularScoreChannel (s₀ - r) (s₀ + r) κ S)
    {I_max : ℝ} (hI_max : ∀ θ ∈ Set.Icc (s₀ - r) (s₀ + r), ∫ ω, S θ ω ^ 2 ∂(κ θ) ≤ I_max)
    {p : ℝ} (hp : 0 < p) {θhat : Ω → ℝ} (hθhat : Measurable θhat)
    (h_risk : Integrable (fun q : ℝ × Ω ↦ |θhat q.2 - q.1| ^ p) (cosineSqPriorMeasure s₀ r ⊗ₘ κ)) :
    (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p *
        (I_max + Real.pi ^ 2 / r ^ 2) ^ (-(p / 2)) ≤
      ∫ θ, (∫ ω, |θhat ω - θ| ^ p ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r := by
  let _ : IsProbabilityMeasure (cosineSqPriorMeasure s₀ r) :=
    isProbabilityMeasure_cosineSqPriorMeasure s₀ hr
  have hvt := lp_van_trees_cosineSqPriorMeasure s₀ hr hκ hp hθhat h_risk
  rw [Measure.integral_compProd h_risk] at hvt
  have hS_sm : StronglyMeasurable (fun θ ↦ ∫ ω, S θ ω ^ 2 ∂(κ θ)) :=
    ((hκ.measurable_score.pow_const 2).stronglyMeasurable).integral_kernel_prod_right'
  have hS_int : Integrable (fun θ ↦ ∫ ω, S θ ω ^ 2 ∂(κ θ)) (cosineSqPriorMeasure s₀ r) :=
    Integrable.of_bound hS_sm.aestronglyMeasurable I_max
      ((ae_mem_Icc_cosineSqPriorMeasure s₀ r).mono fun θ hθ ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact hI_max θ hθ)
  have hmean_le : ∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r ≤ I_max := by
    calc ∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r
        ≤ ∫ _, I_max ∂cosineSqPriorMeasure s₀ r :=
          integral_mono_ae hS_int (integrable_const I_max)
            ((ae_mem_Icc_cosineSqPriorMeasure s₀ r).mono hI_max)
      _ = I_max := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hbase_pos : 0 < (∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r) +
      Real.pi ^ 2 / r ^ 2 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)
  have hpow : (I_max + Real.pi ^ 2 / r ^ 2) ^ (-(p / 2)) ≤
      ((∫ θ, (∫ ω, S θ ω ^ 2 ∂(κ θ)) ∂cosineSqPriorMeasure s₀ r) +
        Real.pi ^ 2 / r ^ 2) ^ (-(p / 2)) :=
    Real.rpow_le_rpow_of_nonpos hbase_pos (by linarith) (by linarith)
  have hC_nn : 0 ≤ (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p :=
    Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) (lpMaxEntropyConst_pos hp).le) p
  exact (mul_le_mul_of_nonneg_left hpow hC_nn).trans hvt

end LpVanTrees

section GaussianChannel

/-- The univariate Gaussian location-shift Markov kernel `θ ↦ gaussianReal θ v` on `ℝ`. -/
noncomputable def gaussianShiftKernel (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun θ := gaussianReal θ v
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

@[simp]
theorem gaussianShiftKernel_apply (v : ℝ≥0) (θ : ℝ) :
    gaussianShiftKernel v θ = gaussianReal θ v := by rfl

/-- `gaussianShiftKernel v` is a Markov kernel for every variance `v : ℝ≥0`. -/
instance instIsMarkovKernelGaussianShiftKernel (v : ℝ≥0) :
    IsMarkovKernel (gaussianShiftKernel v) :=
  ⟨fun θ ↦ by rw [gaussianShiftKernel_apply]; infer_instance⟩

private lemma hasDerivAt_gaussianPDFReal_mean {v : ℝ≥0} (hv : v ≠ 0) (x θ : ℝ) :
    HasDerivAt (fun t ↦ gaussianPDFReal t v x)
      (gaussianPDFReal θ v x * ((x - θ) / (v : ℝ))) θ := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hquad : HasDerivAt (fun t : ℝ ↦ -(x - t) ^ 2 / (2 * (v : ℝ)))
      ((x - θ) / (v : ℝ)) θ := by
    have h2 : HasDerivAt (fun t : ℝ ↦ -((x - t) ^ 2) / (2 * (v : ℝ)))
        (-(2 * (x - θ) ^ (2 - 1) * (-1)) / (2 * (v : ℝ))) θ :=
      ((((hasDerivAt_id θ).const_sub x).pow 2).neg).div_const (2 * (v : ℝ))
    exact h2.congr_deriv (by field_simp [hv_pos.ne']; ring)
  have hexp := ((Real.hasDerivAt_exp _).comp θ hquad).const_mul (√(2 * Real.pi * v))⁻¹
  have hfn : (fun y ↦ (√(2 * Real.pi * v))⁻¹ *
      (Real.exp ∘ fun t ↦ -(x - t) ^ 2 / (2 * (v : ℝ))) y) = fun t ↦ gaussianPDFReal t v x := by
    ext t; rw [Function.comp_apply, gaussianPDFReal_def]
  rw [hfn] at hexp
  exact hexp.congr_deriv (by rw [gaussianPDFReal_def]; ring)

private lemma gaussianPDFReal_le_of_dist_lt_one {v : ℝ≥0} (hv : v ≠ 0) {θ t : ℝ}
    (ht : t ∈ Metric.ball θ 1) (x : ℝ) :
    gaussianPDFReal t v x ≤
      √2 * Real.exp (1 / (2 * (v : ℝ))) * gaussianPDFReal θ (2 * v) x := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hsq : (x - θ) ^ 2 ≤ 2 * (x - t) ^ 2 + 2 := by
    have hdt : (t - θ) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp ht]
    nlinarith [sq_nonneg ((x - t) - (t - θ))]
  have hexp_le : -(x - t) ^ 2 / (2 * (v : ℝ)) ≤
      1 / (2 * (v : ℝ)) + (-(x - θ) ^ 2 / (2 * ((2 * v : ℝ≥0) : ℝ))) := by
    push_cast
    rw [show (2 : ℝ) * (2 * (v : ℝ)) = 4 * (v : ℝ) by ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ)),
      show (1 / (2 * (v : ℝ)) + -(x - θ) ^ 2 / (4 * (v : ℝ))) * (2 * (v : ℝ)) =
        1 - (x - θ) ^ 2 / 2 by field_simp [hv_pos.ne']; ring]
    linarith
  have hpref : (√(2 * Real.pi * v))⁻¹ = √2 * (√(2 * Real.pi * ((2 * v : ℝ≥0) : ℝ)))⁻¹ := by
    push_cast
    have hmul : √(2 * Real.pi * (2 * (v : ℝ))) = √2 * √(2 * Real.pi * v) := by
      rw [show 2 * Real.pi * (2 * (v : ℝ)) = 2 * (2 * Real.pi * v) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hmul]; field_simp [(Real.sqrt_pos.mpr two_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (v : ℝ))).ne']
  rw [gaussianPDFReal_def, gaussianPDFReal_def, hpref]
  calc √2 * (√(2 * Real.pi * ↑(2 * v)))⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * ↑v))
      ≤ √2 * (√(2 * Real.pi * ↑(2 * v)))⁻¹ *
          Real.exp (1 / (2 * (v : ℝ)) + (-(x - θ) ^ 2 / (2 * ↑(2 * v)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = √2 * Real.exp (1 / (2 * (v : ℝ))) *
          ((√(2 * Real.pi * ↑(2 * v)))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * ↑(2 * v)))) := by
        rw [Real.exp_add]; ring

/-- For `v ≠ 0` and every `[a, b]`, the univariate Gaussian shift channel `gaussianShiftKernel v`
satisfies `IsRegularScoreChannel a b` with linear score `(x - θ) / v`. -/
theorem isRegularScoreChannel_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsRegularScoreChannel a b (gaussianShiftKernel v) (fun θ x ↦ (x - θ) / (v : ℝ)) where
  measurable_score := (measurable_snd.sub measurable_fst).div_const (v : ℝ)
  integral_score_eq_zero θ _ := by
    rw [gaussianShiftKernel_apply]
    rw [← integral_congr_ae (gaussianLocationScore_ae_eq θ v)]
    exact (hasLocationScore_gaussianReal θ hv).integral_eq_zero
  integrable_score_sq θ _ := by
    rw [gaussianShiftKernel_apply]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_gaussianLocationScore θ v)
  bddAbove_integral_score_sq := ⟨(v : ℝ)⁻¹, fun θ _ ↦ by
    rw [gaussianShiftKernel_apply]
    have heq : ∫ x, ((x - θ) / (v : ℝ)) ^ 2 ∂gaussianReal θ v =
        (locationFisherInfo (gaussianReal θ v)).toReal := by
      rw [(hasLocationScore_gaussianReal θ hv).toReal_locationFisherInfo_eq_integral_sq]
      exact integral_congr_ae ((gaussianLocationScore_ae_eq θ v).symm.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx])
    rw [heq, locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal]⟩
  hasDerivAt_integral g hg hBg θ _ := by
    obtain ⟨B, hB⟩ := hBg
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hB_nn : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0)
    have hv2 : (2 * v : ℝ≥0) ≠ 0 := mul_ne_zero two_ne_zero hv
    let F : ℝ → ℝ → ℝ := fun t x ↦ gaussianPDFReal t v x * g x
    let F' : ℝ → ℝ → ℝ := fun t x ↦ gaussianPDFReal t v x * (g x * ((x - t) / (v : ℝ)))
    let C_dom : ℝ := B * (v : ℝ)⁻¹ * (√2 * Real.exp (1 / (2 * (v : ℝ))))
    let bound : ℝ → ℝ := fun x ↦ C_dom * (gaussianPDFReal θ (2 * v) x * (|x - θ| + 1))
    have h_int_abs : Integrable (fun x : ℝ ↦ |x - θ| + 1) (gaussianReal θ (2 * v)) :=
      (((memLp_id_gaussianReal' (μ := θ) (v := 2 * v) 2 (by norm_num)).sub
        (memLp_const θ)).integrable one_le_two).norm.add (integrable_const 1)
    have h_bound_int : Integrable bound volume := by
      have hpdf_int : Integrable (fun x ↦ gaussianPDFReal θ (2 * v) x * (|x - θ| + 1)) volume := by
        simpa [smul_eq_mul] using
          (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
            (μ := θ) (v := 2 * v) hv2).mp h_int_abs
      exact hpdf_int.const_mul C_dom
    have hF0_int : Integrable (F θ) volume :=
      ((integrable_gaussianPDFReal θ v).const_mul B).mono'
        ((measurable_gaussianPDFReal θ v).mul hg).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simp_rw [Real.norm_eq_abs]; dsimp [F]
          rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg θ v x), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB x) (gaussianPDFReal_nonneg θ v x))
    have hF'_meas : Measurable (F' θ) :=
      (measurable_gaussianPDFReal θ v).mul (hg.mul ((measurable_id.sub_const θ).div_const (v : ℝ)))
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound)
      (s := Metric.ball θ 1) (Metric.ball_mem_nhds θ one_pos)
      (Filter.Eventually.of_forall fun t ↦
        ((measurable_gaussianPDFReal t v).mul hg).aestronglyMeasurable)
      hF0_int hF'_meas.aestronglyMeasurable
      (ae_of_all _ fun x t ht ↦ by
        simp_rw [Real.norm_eq_abs]; dsimp [F', bound, C_dom]
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (gaussianPDFReal_nonneg t v x),
          abs_of_pos hv_pos]
        have hxt : |x - t| ≤ |x - θ| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          linarith [abs_sub_le x θ t, abs_sub_comm t θ]
        have h1 : |g x| * (|x - t| / (v : ℝ)) ≤ B * (v : ℝ)⁻¹ * (|x - θ| + 1) := by
          rw [div_eq_mul_inv, mul_comm (|x - t|) (v : ℝ)⁻¹, ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hB x) (inv_nonneg.mpr hv_pos.le))
            hxt (abs_nonneg _) (by positivity)
        have hpdf2 : 0 ≤ gaussianPDFReal θ (2 * v) x := gaussianPDFReal_nonneg θ (2 * v) x
        calc gaussianPDFReal t v x * (|g x| * (|x - t| / ↑v))
            ≤ (√2 * Real.exp (1 / (2 * ↑v)) * gaussianPDFReal θ (2 * v) x) *
                (B * (↑v)⁻¹ * (|x - θ| + 1)) :=
              mul_le_mul (gaussianPDFReal_le_of_dist_lt_one hv ht x) h1
                (by positivity) (by positivity)
          _ = B * (↑v)⁻¹ * (√2 * Real.exp (1 / (2 * ↑v))) *
                (gaussianPDFReal θ (2 * v) x * (|x - θ| + 1)) := by ring)
      h_bound_int
      (ae_of_all _ fun x t _ ↦ by
        have hd := (hasDerivAt_gaussianPDFReal_mean hv x t).mul_const (g x)
        exact (hd : HasDerivAt (F · x) _ t).congr_deriv (by dsimp [F']; ring))).2
    have hfun_eq : (fun t ↦ ∫ x, F t x) = fun t ↦ ∫ x, g x ∂(gaussianShiftKernel v t) := by
      ext t; rw [gaussianShiftKernel_apply, integral_gaussianReal_eq_integral_smul hv]; rfl
    have hval_eq : ∫ x, F' θ x =
        ∫ x, g x * ((x - θ) / (v : ℝ)) ∂(gaussianShiftKernel v θ) := by
      rw [gaussianShiftKernel_apply, integral_gaussianReal_eq_integral_smul hv]; rfl
    rwa [hfun_eq, hval_eq] at hdom

/-- **Bayesian `Lᵖ` van Trees Inequality for the Univariate Gaussian Shift Channel**: for `0 < r`,
`v ≠ 0`, `0 < p`, and any measurable estimator `θhat : ℝ → ℝ` with finite `Lᵖ` Bayes risk under
`cosineSqPriorMeasure s₀ r ⊗ₘ gaussianShiftKernel v`,
`(√(2πe) / C_ME(p)) ^ p * (v⁻¹ + π² / r²) ^ (-p / 2) ≤`
`∫ q, |θhat q.2 - q.1| ^ p ∂(cosineSqPriorMeasure s₀ r ⊗ₘ gaussianShiftKernel v)`. -/
theorem lp_van_trees_gaussianShiftKernel (s₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {v : ℝ≥0} (hv : v ≠ 0) {p : ℝ} (hp : 0 < p)
    {θhat : ℝ → ℝ} (hθhat : Measurable θhat)
    (h_risk : Integrable (fun q : ℝ × ℝ ↦ |θhat q.2 - q.1| ^ p)
      (cosineSqPriorMeasure s₀ r ⊗ₘ gaussianShiftKernel v)) :
    (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst p) ^ p *
        ((v : ℝ)⁻¹ + Real.pi ^ 2 / r ^ 2) ^ (-(p / 2)) ≤
      ∫ q, |θhat q.2 - q.1| ^ p ∂(cosineSqPriorMeasure s₀ r ⊗ₘ gaussianShiftKernel v) := by
  let _ : IsProbabilityMeasure (cosineSqPriorMeasure s₀ r) :=
    isProbabilityMeasure_cosineSqPriorMeasure s₀ hr
  have hvt := lp_van_trees_cosineSqPriorMeasure s₀ hr
    (isRegularScoreChannel_gaussianReal (s₀ - r) (s₀ + r) hv) hp hθhat h_risk
  have hfish : ∫ θ, (∫ x, ((x - θ) / (v : ℝ)) ^ 2 ∂gaussianShiftKernel v θ)
      ∂cosineSqPriorMeasure s₀ r = (v : ℝ)⁻¹ := by
    have hpt : ∀ θ : ℝ, ∫ x, ((x - θ) / (v : ℝ)) ^ 2 ∂gaussianShiftKernel v θ = (v : ℝ)⁻¹ := by
      intro θ; rw [gaussianShiftKernel_apply]
      have heq : ∫ x, ((x - θ) / (v : ℝ)) ^ 2 ∂gaussianReal θ v =
          (locationFisherInfo (gaussianReal θ v)).toReal := by
        rw [(hasLocationScore_gaussianReal θ hv).toReal_locationFisherInfo_eq_integral_sq]
        exact integral_congr_ae ((gaussianLocationScore_ae_eq θ v).symm.mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx])
      rw [heq, locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal]
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rwa [hfish] at hvt

/-- Unit-parameter `L²` specialization of `lp_van_trees_gaussianShiftKernel` at `s₀ = 0`, `r = 1`,
`v = 1`, `p = 2`, and `θhat = id`: `gaussianShiftKernel 1` satisfies `IsRegularScoreChannel (-1) 1`,
`|x - θ| ^ 2` is integrable under `cosineSqPriorMeasure 0 1 ⊗ₘ gaussianShiftKernel 1`, and
`0 < (1 + π²)⁻¹ ≤ ∫ q, |q.2 - q.1| ^ 2 ∂(cosineSqPriorMeasure 0 1 ⊗ₘ gaussianShiftKernel 1)`. -/
theorem lp_van_trees_gaussianShiftKernel_one :
    IsRegularScoreChannel (-1) 1 (gaussianShiftKernel 1) (fun θ x ↦ (x - θ) / (1 : ℝ)) ∧
      Integrable (fun q : ℝ × ℝ ↦ |q.2 - q.1| ^ (2 : ℝ))
        (cosineSqPriorMeasure 0 1 ⊗ₘ gaussianShiftKernel 1) ∧
      0 < (1 + Real.pi ^ 2)⁻¹ ∧
      (1 + Real.pi ^ 2)⁻¹ ≤
        ∫ q, |q.2 - q.1| ^ (2 : ℝ) ∂(cosineSqPriorMeasure 0 1 ⊗ₘ gaussianShiftKernel 1) := by
  let _ : IsProbabilityMeasure (cosineSqPriorMeasure 0 1) :=
    isProbabilityMeasure_cosineSqPriorMeasure 0 one_pos
  have hreg := isRegularScoreChannel_gaussianReal (-1) 1 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have h_risk : Integrable (fun q : ℝ × ℝ ↦ |q.2 - q.1| ^ (2 : ℝ))
      (cosineSqPriorMeasure 0 1 ⊗ₘ gaussianShiftKernel 1) := by
    rw [Measure.integrable_compProd_iff (by fun_prop : Measurable _).aestronglyMeasurable]
    have hslice : ∀ θ : ℝ, Integrable (fun x : ℝ ↦ |x - θ| ^ (2 : ℝ)) (gaussianReal θ 1) ∧
        ∫ x : ℝ, ‖|x - θ| ^ (2 : ℝ)‖ ∂gaussianReal θ 1 = 1 := fun θ ↦ by
      have heq_fn : (fun x : ℝ ↦ |x - θ| ^ (2 : ℝ)) = fun x ↦ (x - θ) ^ 2 := by
        ext x; rw [Real.rpow_two, sq_abs]
      have hint_θ : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) (gaussianReal θ 1) :=
        (memLp_two_iff_integrable_sq (by fun_prop)).mp
          ((memLp_id_gaussianReal' (μ := θ) (v := 1) 2 (by norm_num)).sub (memLp_const θ))
      have heq_pt : ∀ x : ℝ, ‖|x - θ| ^ (2 : ℝ)‖ = (x - θ) ^ 2 := fun x ↦ by
        rw [Real.rpow_two, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      refine ⟨heq_fn ▸ hint_θ, ?_⟩
      simp_rw [heq_pt]
      have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ 1 1
      simp only [mul_one, pow_one, Nat.reduceSub, Nat.doubleFactorial, Nat.cast_one] at hmom
      exact mod_cast hmom
    refine ⟨ae_of_all _ fun θ ↦ (hslice θ).1, ?_⟩
    simp_rw [gaussianShiftKernel_apply, (hslice _).2]; exact integrable_const 1
  have hvt := lp_van_trees_gaussianShiftKernel 0 one_pos (one_ne_zero : (1 : ℝ≥0) ≠ 0) two_pos
    measurable_id h_risk
  have hlhs : (√(2 * Real.pi * Real.exp 1) / lpMaxEntropyConst 2) ^ (2 : ℝ) *
      (((1 : ℝ≥0) : ℝ)⁻¹ + Real.pi ^ 2 / 1 ^ 2) ^ (-((2 : ℝ) / 2)) = (1 + Real.pi ^ 2)⁻¹ := by
    rw [lpMaxEntropyConst_two, div_self (Real.sqrt_pos.mpr (by positivity)).ne', Real.one_rpow,
      one_mul]; norm_num [Real.rpow_neg_one]
  rw [hlhs] at hvt
  exact ⟨by simpa using hreg, h_risk, inv_pos.mpr (by positivity), hvt⟩

end GaussianChannel

end InformationTheory
