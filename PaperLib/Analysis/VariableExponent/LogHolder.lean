module

public import PaperLib.Analysis.VariableExponent.Exponents
public import PaperLib.Analysis.VariableLebesgue.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Separation.Hausdorff

/-!
# Log-Hölder Continuous Variable Exponents and Indicator Sandwich Bounds

This module develops the log-Hölder continuity theory of variable exponents on normed spaces
`(E, μ)` together with Euclidean log-Hölder classes, Dalmasso–Scotto Gaussian decay classes,
Cruz-Uribe–Fiorenza tail modular bounds, and general measurable-set indicator sandwich bounds:

1. **Log-Hölder predicates and limit at infinity** (`IsLocalLogHolder`, `IsLogHolderAtInfinity`,
   `IsNekvindaLogHolderAtInfinity`, `varExpInfty`, `IsGlobalLogHolderVarExp`): equivalence with
   Nekvinda's two-point decay condition, continuity of locally log-Hölder exponents, pointwise
   range bounds `varExpMin μ p ≤ p x ≤ varExpMax μ p`, and limit-at-infinity bounds
   `varExpMin μ p ≤ varExpInfty p ≤ varExpMax μ p`.
2. **Algebraic and Lipschitz stability**: closure of `IsGlobalLogHolderVarExp` under constants,
   Lipschitz compositions on `[p_-, p_+]`, Hölder conjugation `conjVarExp`, Nakai–Sawano mixed
   exponents `nakaiSawanoExp`, constant rescaling `p / q₀`, and reciprocal shifts
   `1 / p₂ = 1 / p₁ - θ`.
3. **General indicator sandwich bounds**: sharp `min`/`max` power sandwich (pointwise and
   almost-everywhere) and positivity/finiteness for measurable set indicators in variable
   Lebesgue spaces on arbitrary measure spaces.
4. **Non-vacuity witnesses**: radial globally log-Hölder family
   `radialLogHolderVarExp c ε x = c + ε / (1 + ‖x‖ ^ 2)` with exact `varExpInfty = c`,
   `varExpMin = c`, and `varExpMax = c + ε`.
5. **Euclidean log-Hölder, Gaussian, and tail comparison theory** (`VariableLebesgue`): subset
   classes $LH_0(E)$, $LH_\infty(E)$, $LH(E)$, reciprocal class $\mathcal{P}_d^{\log}$,
   Dalmasso–Scotto Gaussian class $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$, Cruz-Uribe–Fiorenza
   modular tail inequalities, and bridges to `MeasureTheory` log-Hölder predicates.

## Main declarations

* `MeasureTheory.IsLocalLogHolder`, `MeasureTheory.IsLogHolderAtInfinity`,
  `MeasureTheory.IsNekvindaLogHolderAtInfinity`, `MeasureTheory.varExpInfty`,
  `MeasureTheory.IsGlobalLogHolderVarExp`,
  `MeasureTheory.isLogHolderAtInfinity_iff_isNekvindaLogHolderAtInfinity`,
  `MeasureTheory.continuous_of_isLocalLogHolder`: log-Hölder predicates and limit at infinity.
* `MeasureTheory.isGlobalLogHolderVarExp_const`,
  `MeasureTheory.IsGlobalLogHolderVarExp.comp_lipschitzOn`,
  `MeasureTheory.IsGlobalLogHolderVarExp.conjVarExp`,
  `MeasureTheory.IsGlobalLogHolderVarExp.nakaiSawanoExp`,
  `MeasureTheory.IsGlobalLogHolderVarExp.div_const`,
  `MeasureTheory.IsGlobalLogHolderVarExp.of_inv_sub_const`: stability of global log-Hölder
  exponents.
* `MeasureTheory.lintegral_indicator_one_div_rpow`,
  `MeasureTheory.eVarLpNorm_indicator_one_le_max_rpow_ae`,
  `MeasureTheory.min_rpow_le_eVarLpNorm_indicator_one_ae`,
  `MeasureTheory.eVarLpNorm_indicator_one_le_max_rpow`,
  `MeasureTheory.min_rpow_le_eVarLpNorm_indicator_one`,
  `MeasureTheory.eVarLpNorm_indicator_one_pos`,
  `MeasureTheory.eVarLpNorm_indicator_one_lt_top`: indicator modular and sandwich bounds.
* `MeasureTheory.radialLogHolderVarExp`,
  `MeasureTheory.isGlobalLogHolderVarExp_radialLogHolderVarExp`,
  `MeasureTheory.varExpInfty_radialLogHolderVarExp`,
  `MeasureTheory.varExpMin_radialLogHolderVarExp`,
  `MeasureTheory.varExpMax_radialLogHolderVarExp`: non-vacuity witnesses.
* `MeasureTheory.VariableLebesgue.IsLocalLogHolder`,
  `MeasureTheory.VariableLebesgue.IsLogHolderAtInf`,
  `MeasureTheory.VariableLebesgue.IsLogHolder`,
  `MeasureTheory.VariableLebesgue.MemPdLog`,
  `MeasureTheory.VariableLebesgue.MemPGammaInf`,
  `MeasureTheory.VariableLebesgue.MemPGammaInf.isLogHolderAtInf`,
  `MeasureTheory.VariableLebesgue.memPGammaInf_iff_exp_bounds`,
  `MeasureTheory.VariableLebesgue.rpow_le_exp_mul_rpow_add_tail`,
  `MeasureTheory.VariableLebesgue.rpow_expInf_le_exp_mul_rpow_add_tail`,
  `MeasureTheory.VariableLebesgue.integral_rpow_le_rpow_expInf_add_tail`,
  `MeasureTheory.VariableLebesgue.integral_rpow_expInf_le_rpow_add_tail`,
  `MeasureTheory.VariableLebesgue.isLogHolderAtInf_univ_iff`,
  `MeasureTheory.VariableLebesgue.IsLocalLogHolder.toMeasureTheory`,
  `MeasureTheory.VariableLebesgue.IsLocalLogHolder.continuous`,
  `MeasureTheory.VariableLebesgue.IsLogHolder.isGlobalLogHolderVarExp`: Euclidean classes,
  Dalmasso–Scotto characterization, tail comparison, and `MeasureTheory` bridges.

## References

* L. Diening, P. Harjulehto, P. Hästö, and M. Růžička (2011), variable-exponent Lebesgue and
  Sobolev spaces.
* D. V. Cruz-Uribe and A. Fiorenza (2013), variable Lebesgue spaces and harmonic analysis.
* L. Diening (2004), maximal function on generalized Lebesgue spaces.
* A. Nekvinda (2004), Hardy–Littlewood maximal operator and decay at infinity.
* E. Dalmasso and R. Scotto (2017), Gaussian variable-exponent harmonic analysis.
* Ferit Gurbuz, *The boundedness of rough generalized commutators with Lipschitz functions on
  homogeneous variable exponent Herz type spaces*, arXiv:2506.12164 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Log-Hölder Continuity Predicates and Limit at Infinity (`def:varlp-logholder`) -/

section LogHolderDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Local log-Hölder continuity (`p ∈ C^{\log}_{\mathrm{loc}}(E)`): there exists `C > 0` such that
`|p x - p y| ≤ C / (-Real.log ‖x - y‖)` whenever `0 < ‖x - y‖ ≤ 1 / 2`. -/
@[expose] def IsLocalLogHolder (p : E → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : E, 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
    |p x - p y| ≤ C / (-Real.log ‖x - y‖)

/-- Log-Hölder decay at infinity (`p ∈ C^{\log}_\infty(E)`): there exist `pInf : ℝ` and `C > 0`
such that `|p x - pInf| ≤ C / Real.log (Real.exp 1 + ‖x‖)` for all `x : E`. -/
@[expose] def IsLogHolderAtInfinity (p : E → ℝ) : Prop :=
  ∃ (pInf C : ℝ), 0 < C ∧ ∀ x : E, |p x - pInf| ≤ C / Real.log (Real.exp 1 + ‖x‖)

/-- Nekvinda's two-point log-Hölder decay condition at infinity: there exists `C > 0` such that
`|p y - p x| ≤ C / Real.log (Real.exp 1 + ‖x‖)` whenever `‖x‖ ≤ ‖y‖`. -/
@[expose] def IsNekvindaLogHolderAtInfinity (p : E → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : E, ‖x‖ ≤ ‖y‖ → |p y - p x| ≤ C / Real.log (Real.exp 1 + ‖x‖)

/-- Limit at infinity `p_∞ = lim_{‖x‖ → ∞} p(x)` along the cobounded filter `Bornology.cobounded E`.
-/
@[expose] noncomputable def varExpInfty (p : E → ℝ) : ℝ :=
  Filter.limUnder (Bornology.cobounded E) p

/-- Characterization of `MeasureTheory.IsLocalLogHolder`. -/
@[grind =] theorem isLocalLogHolder_iff {p : E → ℝ} :
    IsLocalLogHolder p ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x y : E, 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
        |p x - p y| ≤ C / (-Real.log ‖x - y‖) := Iff.rfl

/-- Characterization of `MeasureTheory.IsLogHolderAtInfinity`. -/
@[grind =] theorem isLogHolderAtInfinity_iff {p : E → ℝ} :
    IsLogHolderAtInfinity p ↔
      ∃ (pInf C : ℝ), 0 < C ∧ ∀ x : E,
        |p x - pInf| ≤ C / Real.log (Real.exp 1 + ‖x‖) := Iff.rfl

/-- Characterization of `MeasureTheory.IsNekvindaLogHolderAtInfinity`. -/
@[grind =] theorem isNekvindaLogHolderAtInfinity_iff {p : E → ℝ} :
    IsNekvindaLogHolderAtInfinity p ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x y : E, ‖x‖ ≤ ‖y‖ →
        |p y - p x| ≤ C / Real.log (Real.exp 1 + ‖x‖) := Iff.rfl

/-- Definitional unfolding of `MeasureTheory.varExpInfty`. -/
theorem varExpInfty_def (p : E → ℝ) :
    varExpInfty p = Filter.limUnder (Bornology.cobounded E) p := rfl

private lemma one_le_log_exp_one_add (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1 + t) := by
  have he : Real.exp 1 ≤ Real.exp 1 + t := le_add_of_nonneg_right ht
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)

private lemma log_exp_one_add_pos (t : ℝ) (ht : 0 ≤ t) :
    0 < Real.log (Real.exp 1 + t) :=
  zero_lt_one.trans_le (one_le_log_exp_one_add t ht)

private lemma neg_log_pos_of_le_half {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    0 < -Real.log t := by
  have h1 : Real.log t < 0 := Real.log_neg ht0 (lt_of_le_of_lt ht (by norm_num))
  linarith

/-- Any function satisfying the log-Hölder decay bound toward `pInf` converges to `pInf` along
`Bornology.cobounded E`. -/
theorem tendsto_of_abs_sub_le_div_log {p : E → ℝ} {pInf C : ℝ}
    (hbd : ∀ x : E, |p x - pInf| ≤ C / Real.log (Real.exp 1 + ‖x‖)) :
    Tendsto p (Bornology.cobounded E) (𝓝 pInf) := by
  have hlog : Tendsto (fun x : E ↦ Real.log (Real.exp 1 + ‖x‖))
      (Bornology.cobounded E) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_atTop_add_const_left _ (Real.exp 1) tendsto_norm_cobounded_atTop))
  have hdiv : Tendsto (fun x : E ↦ C / Real.log (Real.exp 1 + ‖x‖))
      (Bornology.cobounded E) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hdiv)
  intro x
  simpa [Real.norm_eq_abs] using hbd x

/-- Any `IsLogHolderAtInfinity` function converges to `varExpInfty p` along
`Bornology.cobounded E`. -/
theorem tendsto_varExpInfty {p : E → ℝ} (hp : IsLogHolderAtInfinity p) :
    Tendsto p (Bornology.cobounded E) (𝓝 (varExpInfty p)) := by
  by_cases hne : (Bornology.cobounded E).NeBot
  · obtain ⟨pInf, _, _, hbd⟩ := hp
    have ht := tendsto_of_abs_sub_le_div_log hbd
    rw [varExpInfty_def, ht.limUnder_eq]
    exact ht
  · rw [not_neBot.mp hne]
    exact tendsto_bot

/-- Any `IsLogHolderAtInfinity` function satisfies the decay estimate with `pInf = varExpInfty p`.
-/
theorem exists_abs_sub_varExpInfty_le {p : E → ℝ} (hp : IsLogHolderAtInfinity p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, |p x - varExpInfty p| ≤ C / Real.log (Real.exp 1 + ‖x‖) := by
  obtain ⟨pInf, C, hC, hbd⟩ := hp
  by_cases hne : (Bornology.cobounded E).NeBot
  · have heq : varExpInfty p = pInf := (tendsto_of_abs_sub_le_div_log hbd).limUnder_eq
    exact ⟨C, hC, heq ▸ hbd⟩
  · have hbot : Bornology.cobounded E = ⊥ := not_neBot.mp hne
    have hbdd : Bornology.IsBounded (Set.univ : Set E) :=
      Bornology.isBounded_univ.mpr (Bornology.cobounded_eq_bot_iff.mp hbot)
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : E)
    set M' : ℝ := max M 0
    have hlogM : 1 ≤ Real.log (Real.exp 1 + M') :=
      one_le_log_exp_one_add M' (le_max_right _ _)
    refine ⟨(C + |pInf - varExpInfty p|) * Real.log (Real.exp 1 + M'), by positivity, fun x ↦ ?_⟩
    have hxM : ‖x‖ ≤ M' := by
      have hx := hM (Set.mem_univ x)
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact hx.trans (le_max_left _ _)
    have hlogx_pos : 0 < Real.log (Real.exp 1 + ‖x‖) := log_exp_one_add_pos ‖x‖ (norm_nonneg x)
    have hlogx_le : Real.log (Real.exp 1 + ‖x‖) ≤ Real.log (Real.exp 1 + M') :=
      Real.log_le_log (by positivity) (by linarith)
    have hpx : |p x - pInf| ≤ C :=
      (hbd x).trans (div_le_self hC.le (one_le_log_exp_one_add ‖x‖ (norm_nonneg x)))
    have htri : |p x - varExpInfty p| ≤ C + |pInf - varExpInfty p| := by
      calc
        |p x - varExpInfty p| = |(p x - pInf) + (pInf - varExpInfty p)| := by ring_nf
        _ ≤ |p x - pInf| + |pInf - varExpInfty p| := abs_add_le _ _
        _ ≤ C + |pInf - varExpInfty p| := by linarith
    rw [le_div_iff₀ hlogx_pos]
    calc
      |p x - varExpInfty p| * Real.log (Real.exp 1 + ‖x‖)
        ≤ (C + |pInf - varExpInfty p|) * Real.log (Real.exp 1 + ‖x‖) := by gcongr
      _ ≤ (C + |pInf - varExpInfty p|) * Real.log (Real.exp 1 + M') := by gcongr

end LogHolderDefs

section UniquenessAndNekvinda

variable {E : Type*} [NormedAddCommGroup E]

/-- Every locally log-Hölder continuous function on a normed group is continuous. -/
theorem continuous_of_isLocalLogHolder {p : E → ℝ} (hp : IsLocalLogHolder p) : Continuous p := by
  obtain ⟨C, _, hloc⟩ := hp
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  set δ : ℝ := min (1 / 2) (Real.exp (-(C / ε)) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ0, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  rcases eq_or_ne y x with rfl | hyx
  · simpa using hε
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hhalf : ‖y - x‖ ≤ 1 / 2 := (hy.trans_le (min_le_left _ _)).le
  have hlt_exp : ‖y - x‖ < Real.exp (-(C / ε)) := by
    have h1 : ‖y - x‖ < Real.exp (-(C / ε)) / 2 := hy.trans_le (min_le_right _ _)
    linarith [Real.exp_pos (-(C / ε))]
  have hlog : Real.log ‖y - x‖ < -(C / ε) := by
    simpa [Real.log_exp] using Real.log_lt_log hpos hlt_exp
  have hneg_log : C / ε < -Real.log ‖y - x‖ := by linarith
  have hdiv_lt : C / (-Real.log ‖y - x‖) < ε := by
    rw [div_lt_iff₀ (neg_log_pos_of_le_half hpos hhalf)]
    have hmul := (div_lt_iff₀ hε).mp hneg_log
    linarith
  exact (hloc y x hpos hhalf).trans_lt hdiv_lt

section NontrivialSpace

variable [NormedSpace ℝ E] [Nontrivial E]

/-- Uniqueness of `varExpInfty p` from convergence along `Bornology.cobounded E`. -/
theorem varExpInfty_eq_of_tendsto {p : E → ℝ} {pInf : ℝ}
    (h : Tendsto p (Bornology.cobounded E) (𝓝 pInf)) : varExpInfty p = pInf :=
  h.limUnder_eq

/-- Uniqueness of `varExpInfty p` from a log-Hölder decay estimate toward `pInf`. -/
theorem varExpInfty_eq_of_abs_sub_le {p : E → ℝ} {pInf C : ℝ}
    (hbd : ∀ x : E, |p x - pInf| ≤ C / Real.log (Real.exp 1 + ‖x‖)) :
    varExpInfty p = pInf :=
  varExpInfty_eq_of_tendsto (tendsto_of_abs_sub_le_div_log hbd)

/-- Limit at infinity of a constant exponent equals the constant. -/
@[simp] theorem varExpInfty_const (q : ℝ) : varExpInfty (fun _ : E ↦ q) = q :=
  varExpInfty_eq_of_tendsto tendsto_const_nhds

/-- **Nekvinda's two-point characterization of log-Hölder decay at infinity**:
`IsLogHolderAtInfinity p ↔ IsNekvindaLogHolderAtInfinity p`. -/
theorem isLogHolderAtInfinity_iff_isNekvindaLogHolderAtInfinity {p : E → ℝ} :
    IsLogHolderAtInfinity p ↔ IsNekvindaLogHolderAtInfinity p := by
  constructor
  · rintro ⟨pInf, C, hC, hbd⟩
    refine ⟨2 * C, by linarith, fun x y hxy ↦ ?_⟩
    have hlogx : 0 < Real.log (Real.exp 1 + ‖x‖) := log_exp_one_add_pos ‖x‖ (norm_nonneg x)
    have hlog_le : Real.log (Real.exp 1 + ‖x‖) ≤ Real.log (Real.exp 1 + ‖y‖) :=
      Real.log_le_log (by positivity) (by linarith)
    have hdiv_le : C / Real.log (Real.exp 1 + ‖y‖) ≤ C / Real.log (Real.exp 1 + ‖x‖) :=
      div_le_div_of_nonneg_left hC.le hlogx hlog_le
    calc
      |p y - p x| = |(p y - pInf) - (p x - pInf)| := by ring_nf
      _ ≤ |p y - pInf| + |p x - pInf| := abs_sub _ _
      _ ≤ C / Real.log (Real.exp 1 + ‖y‖) + C / Real.log (Real.exp 1 + ‖x‖) :=
          add_le_add (hbd y) (hbd x)
      _ ≤ C / Real.log (Real.exp 1 + ‖x‖) + C / Real.log (Real.exp 1 + ‖x‖) := by linarith
      _ = 2 * C / Real.log (Real.exp 1 + ‖x‖) := by ring
  · rintro ⟨C, hC, hnek⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    set v : E := ‖v₀‖⁻¹ • v₀
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    let u : ℕ → E := fun k ↦ (k : ℝ) • v
    have hu_norm : ∀ k : ℕ, ‖u k‖ = (k : ℝ) := fun k ↦ by
      simp [u, norm_smul, hv_norm]
    have hdiv0 : Tendsto (fun k : ℕ ↦ C / Real.log (Real.exp 1 + (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_left _ (Real.exp 1) tendsto_natCast_atTop_atTop))
    have hcauchy : CauchySeq (fun k : ℕ ↦ p (u k)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiv0) ε hε
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → |p (u b) - p (u a)| < ε := fun a b ha hab ↦ by
        have h1 : |p (u b) - p (u a)| ≤ C / Real.log (Real.exp 1 + (a : ℝ)) := by
          have := hnek (u a) (u b) (by rw [hu_norm, hu_norm]; exact_mod_cast hab)
          rwa [hu_norm] at this
        have h2 := hN a ha
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg hC.le (log_exp_one_add_pos _ (Nat.cast_nonneg a)).le)] at h2
        exact h1.trans_lt h2
      rcases le_total m k with hmk | hkm
      · rw [abs_sub_comm]; exact hbound m k hm hmk
      · exact hbound k m hk hkm
    obtain ⟨pInf, hpInf⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨pInf, C, hC, fun x ↦ ?_⟩
    have htend : Tendsto (fun m : ℕ ↦ |p (u m) - p x|) atTop (𝓝 |pInf - p x|) :=
      (hpInf.sub_const (p x)).abs
    rw [abs_sub_comm]
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨⌈‖x‖⌉₊, fun m hm ↦ ?_⟩)
    exact hnek x (u m) (by rw [hu_norm]; exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hm))

end NontrivialSpace

end UniquenessAndNekvinda

section GlobalLogHolder

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Globally log-Hölder continuous admissible variable exponent (`p ∈ 𝒫^{\log}(E)`):
`IsVariableExponent μ p ∧ IsLocalLogHolder p ∧ IsLogHolderAtInfinity p`. -/
@[expose] def IsGlobalLogHolderVarExp (μ : Measure E) (p : E → ℝ) : Prop :=
  IsVariableExponent μ p ∧ IsLocalLogHolder p ∧ IsLogHolderAtInfinity p

/-- Characterization of `MeasureTheory.IsGlobalLogHolderVarExp`. -/
@[grind =] theorem isGlobalLogHolderVarExp_iff {μ : Measure E} {p : E → ℝ} :
    IsGlobalLogHolderVarExp μ p ↔
      IsVariableExponent μ p ∧ IsLocalLogHolder p ∧ IsLogHolderAtInfinity p := Iff.rfl

/-- Underlying `IsVariableExponent` property of a globally log-Hölder exponent. -/
theorem IsGlobalLogHolderVarExp.isVariableExponent {μ : Measure E} {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) : IsVariableExponent μ p := hp.1

/-- Underlying `IsLocalLogHolder` property of a globally log-Hölder exponent. -/
theorem IsGlobalLogHolderVarExp.isLocalLogHolder {μ : Measure E} {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) : IsLocalLogHolder p := hp.2.1

/-- Underlying `IsLogHolderAtInfinity` property of a globally log-Hölder exponent. -/
theorem IsGlobalLogHolderVarExp.isLogHolderAtInfinity {μ : Measure E} {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) : IsLogHolderAtInfinity p := hp.2.2

/-- Every globally log-Hölder variable exponent is continuous. -/
theorem IsGlobalLogHolderVarExp.continuous {μ : Measure E} {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) : Continuous p :=
  continuous_of_isLocalLogHolder hp.isLocalLogHolder

/-- Pointwise lower bound `varExpMin μ p ≤ p x` for any continuous admissible variable exponent
under `[μ.IsOpenPosMeasure]`. -/
theorem IsVariableExponent.varExpMin_le_of_continuous {μ : Measure E} [μ.IsOpenPosMeasure]
    {p : E → ℝ} (hp : IsVariableExponent μ p) (hcont : Continuous p) (x : E) :
    varExpMin μ p ≤ p x := by
  by_contra! hlt
  have hopen : IsOpen {y : E | p y < varExpMin μ p} := isOpen_lt hcont continuous_const
  exact (hopen.measure_ne_zero μ ⟨x, hlt⟩)
    (measure_mono_null (fun _ hy ↦ not_le.mpr hy)
      (ae_iff.mp (hp.ae_mem_Icc.mono fun _ hy ↦ hy.1)))

/-- Pointwise upper bound `p x ≤ varExpMax μ p` for any continuous admissible variable exponent
under `[μ.IsOpenPosMeasure]`. -/
theorem IsVariableExponent.le_varExpMax_of_continuous {μ : Measure E} [μ.IsOpenPosMeasure]
    {p : E → ℝ} (hp : IsVariableExponent μ p) (hcont : Continuous p) (x : E) :
    p x ≤ varExpMax μ p := by
  by_contra! hlt
  have hopen : IsOpen {y : E | varExpMax μ p < p y} := isOpen_lt continuous_const hcont
  exact (hopen.measure_ne_zero μ ⟨x, hlt⟩)
    (measure_mono_null (fun _ hy ↦ not_le.mpr hy)
      (ae_iff.mp (hp.ae_mem_Icc.mono fun _ hy ↦ hy.2)))

/-- Pointwise lower bound `varExpMin μ p ≤ p x` for a globally log-Hölder variable exponent. -/
theorem IsGlobalLogHolderVarExp.varExpMin_le_apply {μ : Measure E} [μ.IsOpenPosMeasure]
    {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p) (x : E) : varExpMin μ p ≤ p x :=
  hp.isVariableExponent.varExpMin_le_of_continuous hp.continuous x

/-- Pointwise upper bound `p x ≤ varExpMax μ p` for a globally log-Hölder variable exponent. -/
theorem IsGlobalLogHolderVarExp.apply_le_varExpMax {μ : Measure E} [μ.IsOpenPosMeasure]
    {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p) (x : E) : p x ≤ varExpMax μ p :=
  hp.isVariableExponent.le_varExpMax_of_continuous hp.continuous x

/-- Pointwise bound `1 ≤ p x` for a globally log-Hölder variable exponent. -/
theorem IsGlobalLogHolderVarExp.one_le_apply {μ : Measure E} [μ.IsOpenPosMeasure]
    {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p) (x : E) : 1 ≤ p x :=
  hp.isVariableExponent.one_le_varExpMin.trans (hp.varExpMin_le_apply x)

private lemma exists_abs_sub_varExpInfty_lt_of_pos [NormedSpace ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, varExpMin μ p ≤ p x ∧ p x ≤ varExpMax μ p ∧ |p x - varExpInfty p| < ε / 2 := by
  obtain ⟨C, _, hbd⟩ := exists_abs_sub_varExpInfty_le hinf
  set R : ℝ := Real.exp (2 * C / ε)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hne : ({x : E | R < ‖x‖}).Nonempty := by
    refine ⟨((R + 1) / ‖v₀‖) • v₀, ?_⟩
    have hR0 : 0 < R + 1 := by positivity
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR0 (norm_pos_iff.mpr hv₀)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]
    linarith
  have hpos : μ {x : E | R < ‖x‖} ≠ 0 :=
    (isOpen_lt continuous_const continuous_norm).measure_ne_zero μ hne
  have hex : ∃ x : E, R < ‖x‖ ∧ varExpMin μ p ≤ p x ∧ p x ≤ varExpMax μ p := by
    by_contra! hall
    have hsub : {x : E | R < ‖x‖} ⊆ {x : E | ¬(varExpMin μ p ≤ p x ∧ p x ≤ varExpMax μ p)} :=
      fun x hx ⟨h1, h2⟩ ↦ (hall x hx h1).not_ge h2
    exact hpos (measure_mono_null hsub (ae_iff.mp hp.ae_mem_Icc))
  obtain ⟨x, hxR, hmin, hmax⟩ := hex
  have hlog_gt : 2 * C / ε < Real.log (Real.exp 1 + ‖x‖) := by
    simpa [R, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
  have hdiv_lt : C / Real.log (Real.exp 1 + ‖x‖) < ε / 2 := by
    rw [div_lt_iff₀ (log_exp_one_add_pos ‖x‖ (norm_nonneg x))]
    linarith [(div_lt_iff₀ hε).mp hlog_gt]
  exact ⟨x, hmin, hmax, (hbd x).trans_lt hdiv_lt⟩

/-- Lower bound `varExpMin μ p ≤ varExpInfty p` for an admissible exponent with log-Hölder decay
at infinity under `[μ.IsOpenPosMeasure]`. -/
theorem IsVariableExponent.varExpMin_le_varExpInfty [NormedSpace ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p) :
    varExpMin μ p ≤ varExpInfty p := by
  by_contra! hlt
  obtain ⟨x, _, _, habs⟩ := exists_abs_sub_varExpInfty_lt_of_pos hp hinf (sub_pos.mpr hlt)
  linarith [(abs_lt.mp habs).2]

/-- Upper bound `varExpInfty p ≤ varExpMax μ p` for an admissible exponent with log-Hölder decay
at infinity under `[μ.IsOpenPosMeasure]`. -/
theorem IsVariableExponent.varExpInfty_le_varExpMax [NormedSpace ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ}
    (hp : IsVariableExponent μ p) (hinf : IsLogHolderAtInfinity p) :
    varExpInfty p ≤ varExpMax μ p := by
  by_contra! hlt
  obtain ⟨x, _, _, habs⟩ := exists_abs_sub_varExpInfty_lt_of_pos hp hinf (sub_pos.mpr hlt)
  linarith [(abs_lt.mp habs).1]

/-- Lower bound `varExpMin μ p ≤ varExpInfty p` for a globally log-Hölder variable exponent. -/
theorem IsGlobalLogHolderVarExp.varExpMin_le_varExpInfty [NormedSpace ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p) :
    varExpMin μ p ≤ varExpInfty p :=
  hp.isVariableExponent.varExpMin_le_varExpInfty hp.isLogHolderAtInfinity

/-- Upper bound `varExpInfty p ≤ varExpMax μ p` for a globally log-Hölder variable exponent. -/
theorem IsGlobalLogHolderVarExp.varExpInfty_le_varExpMax [NormedSpace ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p) :
    varExpInfty p ≤ varExpMax μ p :=
  hp.isVariableExponent.varExpInfty_le_varExpMax hp.isLogHolderAtInfinity

end GlobalLogHolder

/-! ### 2. Stability of Globally Log-Hölder Variable Exponents (`prop:varlp-logholder-stability`)
-/

section RealLipschitzHelpers

private lemma lipschitzOnWith_conj {a b : ℝ} (ha : 1 < a) :
    LipschitzOnWith (Real.toNNReal (1 / (a - 1) ^ 2)) (fun t : ℝ ↦ t / (t - 1)) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hs1 : 0 < s - 1 := sub_pos.mpr (ha.trans_le hs.1)
  have ht1 : 0 < t - 1 := sub_pos.mpr (ha.trans_le ht.1)
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have heq : s / (s - 1) - t / (t - 1) = -(s - t) / ((s - 1) * (t - 1)) := by
    field_simp [hs1.ne', ht1.ne']; ring
  rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hs1 ht1), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha1) ?_
  rw [sq]
  exact mul_le_mul (by linarith [hs.1]) (by linarith [ht.1]) ha1.le hs1.le

private lemma lipschitzOnWith_nakaiSawano {a b q : ℝ} (hq : b < q) :
    LipschitzOnWith (Real.toNNReal (q ^ 2 / (q - b) ^ 2))
      (fun t : ℝ ↦ t * q / (q - t)) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hsq : 0 < q - s := sub_pos.mpr (hs.2.trans_lt hq)
  have htq : 0 < q - t := sub_pos.mpr (ht.2.trans_lt hq)
  have hbq : 0 < q - b := sub_pos.mpr hq
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have heq : s * q / (q - s) - t * q / (q - t) = q ^ 2 * (s - t) / ((q - s) * (q - t)) := by
    field_simp [hsq.ne', htq.ne']; ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg q), abs_of_pos (mul_pos hsq htq),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg q) (abs_nonneg _)) (sq_pos_of_pos hbq) ?_
  rw [sq]
  exact mul_le_mul (by linarith [hs.2]) (by linarith [ht.2]) hbq.le hsq.le

private lemma lipschitzOnWith_div_const {a b q₀ : ℝ} (hq₀ : 0 < q₀) :
    LipschitzOnWith (Real.toNNReal q₀⁻¹) (fun t : ℝ ↦ t / q₀) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s _ t _
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hq₀.le), ← sub_div,
    abs_div, abs_of_pos hq₀, inv_mul_eq_div]

private lemma lipschitzOnWith_inv_sub_const {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθb : θ * b < 1) :
    LipschitzOnWith (Real.toNNReal (1 / (1 - θ * b) ^ 2))
      (fun t : ℝ ↦ t / (1 - θ * t)) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hs1 : 0 < 1 - θ * s := sub_pos.mpr ((mul_le_mul_of_nonneg_left hs.2 hθ0).trans_lt hθb)
  have ht1 : 0 < 1 - θ * t := sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hθ0).trans_lt hθb)
  have hb1 : 0 < 1 - θ * b := sub_pos.mpr hθb
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have heq : s / (1 - θ * s) - t / (1 - θ * t) =
      (s - t) / ((1 - θ * s) * (1 - θ * t)) := by
    rw [div_sub_div _ _ hs1.ne' ht1.ne']
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hs1 ht1), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hb1) ?_
  rw [sq]
  exact mul_le_mul
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hθ0) 1)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hθ0) 1) hb1.le hs1.le

end RealLipschitzHelpers

section Stability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Every constant exponent `q ≥ 1` is globally log-Hölder continuous. -/
theorem isGlobalLogHolderVarExp_const (μ : Measure E) {q : ℝ} (hq : 1 ≤ q) :
    IsGlobalLogHolderVarExp μ (fun _ : E ↦ q) :=
  ⟨isVariableExponent_const μ hq,
    ⟨1, zero_lt_one, fun _ _ h0 hhalf ↦ by
      simp only [sub_self, abs_zero]
      exact div_nonneg zero_le_one (neg_log_pos_of_le_half h0 hhalf).le⟩,
    ⟨q, 1, zero_lt_one, fun x ↦ by
      simp only [sub_self, abs_zero]
      exact div_nonneg zero_le_one (log_exp_one_add_pos ‖x‖ (norm_nonneg x)).le⟩⟩

private lemma eq_comp_inv_sub_const {μ : Measure E} [μ.IsOpenPosMeasure] {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hθ0 : 0 ≤ θ) (hθ : θ * varExpMax μ p₁ < 1)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ) :
    p₂ = (fun t : ℝ ↦ t / (1 - θ * t)) ∘ p₁ := by
  ext x
  have hx1 : 0 < p₁ x := zero_lt_one.trans_le (hp₁.one_le_apply x)
  have hden : 0 < 1 - θ * p₁ x :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left (hp₁.apply_le_varExpMax x) hθ0).trans_lt hθ)
  have hinv := congrArg (fun z : ℝ ↦ z⁻¹) (hrel x)
  simp only [one_div, inv_inv] at hinv
  rw [hinv, Function.comp_apply]
  field_simp [hx1.ne', hden.ne']

section LipschitzStability

variable [NormedSpace ℝ E] [Nontrivial E] {μ : Measure E} [μ.IsOpenPosMeasure]

/-- **Lipschitz composition stability**: if `p` is globally log-Hölder and `Φ` is Lipschitz on
`[varExpMin μ p, varExpMax μ p]` taking values in `[1, ∞)`, then `Φ ∘ p` is globally log-Hölder.
-/
theorem IsGlobalLogHolderVarExp.comp_lipschitzOn [BorelSpace E] {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) {Φ : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L Φ (Set.Icc (varExpMin μ p) (varExpMax μ p)))
    (hΦ1 : ∀ t ∈ Set.Icc (varExpMin μ p) (varExpMax μ p), 1 ≤ Φ t) :
    IsGlobalLogHolderVarExp μ (Φ ∘ p) := by
  have hmem : ∀ x : E, p x ∈ Set.Icc (varExpMin μ p) (varExpMax μ p) := fun x ↦
    ⟨hp.varExpMin_le_apply x, hp.apply_le_varExpMax x⟩
  have hinf_mem : varExpInfty p ∈ Set.Icc (varExpMin μ p) (varExpMax μ p) :=
    ⟨hp.varExpMin_le_varExpInfty, hp.varExpInfty_le_varExpMax⟩
  have hdist : ∀ s ∈ Set.Icc (varExpMin μ p) (varExpMax μ p),
      ∀ t ∈ Set.Icc (varExpMin μ p) (varExpMax μ p), |Φ s - Φ t| ≤ (L : ℝ) * |s - t| := by
    intro s hs t ht
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hL) s hs t ht
  set L' : ℝ := max (L : ℝ) 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_le : (L : ℝ) ≤ L' := le_max_left _ _
  obtain ⟨Cloc, hCloc, hloc⟩ := hp.isLocalLogHolder
  obtain ⟨Cinf, hCinf, hinf⟩ := exists_abs_sub_varExpInfty_le hp.isLogHolderAtInfinity
  have hloc' : IsLocalLogHolder (Φ ∘ p) := by
    refine ⟨L' * Cloc, mul_pos hL'_pos hCloc, fun x y h0 hhalf ↦ ?_⟩
    calc
      |Φ (p x) - Φ (p y)| ≤ (L : ℝ) * |p x - p y| := hdist _ (hmem x) _ (hmem y)
      _ ≤ L' * (Cloc / (-Real.log ‖x - y‖)) :=
          mul_le_mul hL_le (hloc x y h0 hhalf) (abs_nonneg _) hL'_pos.le
      _ = L' * Cloc / (-Real.log ‖x - y‖) := (mul_div_assoc _ _ _).symm
  have hinf' : IsLogHolderAtInfinity (Φ ∘ p) := by
    refine ⟨Φ (varExpInfty p), L' * Cinf, mul_pos hL'_pos hCinf, fun x ↦ ?_⟩
    calc
      |Φ (p x) - Φ (varExpInfty p)| ≤ (L : ℝ) * |p x - varExpInfty p| :=
        hdist _ (hmem x) _ hinf_mem
      _ ≤ L' * (Cinf / Real.log (Real.exp 1 + ‖x‖)) :=
          mul_le_mul hL_le (hinf x) (abs_nonneg _) hL'_pos.le
      _ = L' * Cinf / Real.log (Real.exp 1 + ‖x‖) := (mul_div_assoc _ _ _).symm
  set B : ℝ := Φ (varExpMin μ p) + L' * (varExpMax μ p - varExpMin μ p)
  have hmin_mem : varExpMin μ p ∈ Set.Icc (varExpMin μ p) (varExpMax μ p) :=
    ⟨le_rfl, hp.isVariableExponent.varExpMin_le_varExpMax⟩
  have hle_B : ∀ x : E, Φ (p x) ≤ B := fun x ↦ by
    have h1 := hdist (p x) (hmem x) (varExpMin μ p) hmin_mem
    have h2 : |p x - varExpMin μ p| = p x - varExpMin μ p :=
      abs_of_nonneg (sub_nonneg.mpr (hmem x).1)
    have h3 : Φ (p x) - Φ (varExpMin μ p) ≤ L' * (varExpMax μ p - varExpMin μ p) := by
      calc
        Φ (p x) - Φ (varExpMin μ p) ≤ |Φ (p x) - Φ (varExpMin μ p)| := le_abs_self _
        _ ≤ (L : ℝ) * (p x - varExpMin μ p) := h2 ▸ h1
        _ ≤ L' * (varExpMax μ p - varExpMin μ p) :=
            mul_le_mul hL_le (by linarith [(hmem x).2]) (sub_nonneg.mpr (hmem x).1) hL'_pos.le
    linarith
  have hvar : IsVariableExponent μ (Φ ∘ p) := by
    rw [isVariableExponent_iff, eVarExpMin_def, eVarExpMax_def]
    exact ⟨(continuous_of_isLocalLogHolder hloc').measurable.aemeasurable,
      (le_essInf_of_ae_le (1 : ℝ≥0∞) (Filter.Eventually.of_forall fun x ↦
        ENNReal.one_le_ofReal.mpr (hΦ1 (p x) (hmem x)))),
      (essSup_le_of_ae_le (ENNReal.ofReal B) (Filter.Eventually.of_forall fun x ↦
        ENNReal.ofReal_le_ofReal (hle_B x))).trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hvar, hloc', hinf'⟩

/-- Limit at infinity of a Lipschitz composition `Φ ∘ p` equals `Φ (varExpInfty p)`. -/
theorem varExpInfty_comp_lipschitzOn {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p)
    {Φ : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L Φ (Set.Icc (varExpMin μ p) (varExpMax μ p))) :
    varExpInfty (Φ ∘ p) = Φ (varExpInfty p) := by
  obtain ⟨Cinf, _, hinf⟩ := exists_abs_sub_varExpInfty_le hp.isLogHolderAtInfinity
  refine varExpInfty_eq_of_abs_sub_le (C := (L : ℝ) * Cinf) fun x ↦ ?_
  have h1 : |Φ (p x) - Φ (varExpInfty p)| ≤ (L : ℝ) * |p x - varExpInfty p| := by
    simpa [Real.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp hL) (p x)
      ⟨hp.varExpMin_le_apply x, hp.apply_le_varExpMax x⟩ (varExpInfty p)
      ⟨hp.varExpMin_le_varExpInfty, hp.varExpInfty_le_varExpMax⟩
  calc
    |(Φ ∘ p) x - Φ (varExpInfty p)| ≤ (L : ℝ) * |p x - varExpInfty p| := h1
    _ ≤ (L : ℝ) * (Cinf / Real.log (Real.exp 1 + ‖x‖)) := by gcongr; exact hinf x
    _ = (L : ℝ) * Cinf / Real.log (Real.exp 1 + ‖x‖) := (mul_div_assoc _ _ _).symm

/-- **Stability under Hölder conjugation**: if `p` is globally log-Hölder with `1 < varExpMin μ p`,
then `conjVarExp p` is globally log-Hölder. -/
theorem IsGlobalLogHolderVarExp.conjVarExp [BorelSpace E] {p : E → ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hmin : 1 < varExpMin μ p) :
    IsGlobalLogHolderVarExp μ (MeasureTheory.conjVarExp p) :=
  hp.comp_lipschitzOn (lipschitzOnWith_conj hmin) fun t ht ↦
    (one_lt_conjVarExp (p := id) (x := t) (hmin.trans_le ht.1)).le

/-- Limit at infinity of the conjugate variable exponent `conjVarExp p`. -/
theorem varExpInfty_conjVarExp {p : E → ℝ} (hp : IsGlobalLogHolderVarExp μ p)
    (hmin : 1 < varExpMin μ p) :
    varExpInfty (conjVarExp p) = varExpInfty p / (varExpInfty p - 1) :=
  varExpInfty_comp_lipschitzOn hp (lipschitzOnWith_conj hmin)

/-- **Stability under Nakai–Sawano exponent**: if `p` is globally log-Hölder and
`varExpMax μ p < q`, then `nakaiSawanoExp p q` is globally log-Hölder. -/
theorem IsGlobalLogHolderVarExp.nakaiSawanoExp [BorelSpace E] {p : E → ℝ} {q : ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hq : varExpMax μ p < q) :
    IsGlobalLogHolderVarExp μ (MeasureTheory.nakaiSawanoExp p q) :=
  hp.comp_lipschitzOn (lipschitzOnWith_nakaiSawano hq) fun t ht ↦
    (one_lt_nakaiSawanoExp (p := id) (x := t)
      (hp.isVariableExponent.one_le_varExpMin.trans ht.1) (ht.2.trans_lt hq)).le

/-- Limit at infinity of the Nakai–Sawano exponent `nakaiSawanoExp p q`. -/
theorem varExpInfty_nakaiSawanoExp {p : E → ℝ} {q : ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hq : varExpMax μ p < q) :
    varExpInfty (nakaiSawanoExp p q) = varExpInfty p * q / (q - varExpInfty p) :=
  varExpInfty_comp_lipschitzOn hp (lipschitzOnWith_nakaiSawano hq)

/-- **Stability under division by a positive constant**: if `p` is globally log-Hölder and
`0 < q₀ ≤ varExpMin μ p`, then `fun x ↦ p x / q₀` is globally log-Hölder. -/
theorem IsGlobalLogHolderVarExp.div_const [BorelSpace E] {p : E → ℝ} {q₀ : ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hq₀ : 0 < q₀) (hle : q₀ ≤ varExpMin μ p) :
    IsGlobalLogHolderVarExp μ (fun x ↦ p x / q₀) :=
  hp.comp_lipschitzOn (lipschitzOnWith_div_const hq₀) fun _ ht ↦
    (one_le_div hq₀).mpr (hle.trans ht.1)

/-- Limit at infinity of the rescaled exponent `fun x ↦ p x / q₀`. -/
theorem varExpInfty_div_const {p : E → ℝ} {q₀ : ℝ}
    (hp : IsGlobalLogHolderVarExp μ p) (hq₀ : 0 < q₀) :
    varExpInfty (fun x ↦ p x / q₀) = varExpInfty p / q₀ :=
  varExpInfty_comp_lipschitzOn hp (lipschitzOnWith_div_const hq₀)

/-- **Stability under reciprocal shift**: if `p₁` is globally log-Hölder, `0 ≤ θ`,
`θ * varExpMax μ p₁ < 1`, and `1 / p₂ x = 1 / p₁ x - θ` for all `x`, then `p₂` is globally
log-Hölder. -/
theorem IsGlobalLogHolderVarExp.of_inv_sub_const [BorelSpace E] {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hθ0 : 0 ≤ θ) (hθ : θ * varExpMax μ p₁ < 1)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ) :
    IsGlobalLogHolderVarExp μ p₂ := by
  rw [eq_comp_inv_sub_const hp₁ hθ0 hθ hrel]
  refine hp₁.comp_lipschitzOn (lipschitzOnWith_inv_sub_const hθ0 hθ) fun t ht ↦ ?_
  have ht1 : 1 ≤ t := hp₁.isVariableExponent.one_le_varExpMin.trans ht.1
  have hden : 0 < 1 - θ * t :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hθ0).trans_lt hθ)
  rw [one_le_div hden]
  have hθt : 0 ≤ θ * t := mul_nonneg hθ0 (zero_le_one.trans ht1)
  linarith

/-- Limit at infinity under a reciprocal shift `1 / p₂ x = 1 / p₁ x - θ`. -/
theorem varExpInfty_of_inv_sub_const {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hθ0 : 0 ≤ θ) (hθ : θ * varExpMax μ p₁ < 1)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ) :
    varExpInfty p₂ = varExpInfty p₁ / (1 - θ * varExpInfty p₁) := by
  rw [eq_comp_inv_sub_const hp₁ hθ0 hθ hrel]
  exact varExpInfty_comp_lipschitzOn hp₁ (lipschitzOnWith_inv_sub_const hθ0 hθ)

/-- Reciprocal limit-at-infinity identity `1 / varExpInfty p₂ = 1 / varExpInfty p₁ - θ`. -/
theorem one_div_varExpInfty_of_inv_sub_const {p₁ p₂ : E → ℝ} {θ : ℝ}
    (hp₁ : IsGlobalLogHolderVarExp μ p₁) (hθ0 : 0 ≤ θ) (hθ : θ * varExpMax μ p₁ < 1)
    (hrel : ∀ x : E, 1 / p₂ x = 1 / p₁ x - θ) :
    1 / varExpInfty p₂ = 1 / varExpInfty p₁ - θ := by
  rw [varExpInfty_of_inv_sub_const hp₁ hθ0 hθ hrel]
  have hinf_pos : 0 < varExpInfty p₁ :=
    (zero_lt_one.trans_le hp₁.isVariableExponent.one_le_varExpMin).trans_le
      hp₁.varExpMin_le_varExpInfty
  have hden : 0 < 1 - θ * varExpInfty p₁ :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hp₁.varExpInfty_le_varExpMax hθ0).trans_lt hθ)
  field_simp [hinf_pos.ne', hden.ne']

end LipschitzStability

end Stability

/-! ### 3. General Indicator Sandwich Bounds (`prop:varlp-indicator-sandwich`) -/

section IndicatorSandwich

variable {α : Type*} [MeasurableSpace α]

/-- Modular integral of a rescaled measurable indicator `S.indicator 1`. -/
theorem lintegral_indicator_one_div_rpow {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S) (η : ℝ≥0∞) :
    ∫⁻ x, (‖S.indicator (1 : α → ℝ) x‖ₑ / η) ^ p x ∂μ =
      ∫⁻ x in S, (η⁻¹) ^ p x ∂μ := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr_ae (hp.ae_pos.mono fun x hx ↦ ?_)
  by_cases hxS : x ∈ S
  · simp [hxS, one_div]
  · simp [hxS, ENNReal.zero_rpow_of_pos hx]

/-- Almost-everywhere indicator upper bound: if `a ≤ p x ≤ b` for `μ`-almost every `x ∈ S` on a
measurable set `S` with `0 < μ S < ⊤` and `0 < a ≤ b`, then
`eVarLpNorm p (S.indicator 1) μ ≤ max ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b))`. -/
theorem eVarLpNorm_indicator_one_le_max_rpow_ae {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hpae : ∀ᵐ x ∂μ.restrict S, a ≤ p x ∧ p x ≤ b) :
    eVarLpNorm p (S.indicator (1 : α → ℝ)) μ ≤ max ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b)) := by
  have hb : 0 < b := ha.trans_le hab
  set η : ℝ≥0∞ := max ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b))
  have hη0 : 0 < η := (ENNReal.rpow_pos hS0 hS_top).trans_le (le_max_left _ _)
  have hη_top : η < ⊤ := max_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_top)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_top)
  rw [eVarLpNorm_le_iff hp hη0 hη_top, lintegral_indicator_one_div_rpow hp hS]
  have hpt : ∀ᵐ x ∂μ.restrict S, (η⁻¹) ^ p x ≤ (μ S)⁻¹ := by
    filter_upwards [hpae] with x ⟨hax, hxb⟩
    have hpx0 : 0 < p x := ha.trans_le hax
    have hle_η : (μ S) ^ (1 / p x) ≤ η := by
      rcases le_total (μ S) 1 with hle1 | hge1
      · exact (ENNReal.rpow_le_rpow_of_exponent_ge hle1
          (one_div_le_one_div_of_le hpx0 hxb)).trans (le_max_right _ _)
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hge1
          (one_div_le_one_div_of_le ha hax)).trans (le_max_left _ _)
    have hm_le : μ S ≤ η ^ p x := by
      have h := ENNReal.rpow_le_rpow hle_η hpx0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpx0.ne', ENNReal.rpow_one] at h
    rw [ENNReal.inv_rpow]
    exact ENNReal.inv_le_inv.mpr hm_le
  refine (lintegral_mono_ae hpt).trans ?_
  rw [setLIntegral_const, ENNReal.inv_mul_cancel hS0.ne' hS_top]

/-- Almost-everywhere indicator lower bound: if `a ≤ p x ≤ b` for `μ`-almost every `x ∈ S` on a
measurable set `S` with `0 < μ S < ⊤` and `0 < a`, then
`min ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b)) ≤ eVarLpNorm p (S.indicator 1) μ`. -/
theorem min_rpow_le_eVarLpNorm_indicator_one_ae {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) {a b : ℝ} (ha : 0 < a)
    (hpae : ∀ᵐ x ∂μ.restrict S, a ≤ p x ∧ p x ≤ b) :
    min ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b)) ≤ eVarLpNorm p (S.indicator (1 : α → ℝ)) μ := by
  set η₀ : ℝ≥0∞ := min ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b))
  have hη₀0 : 0 < η₀ := lt_min (ENNReal.rpow_pos hS0 hS_top) (ENNReal.rpow_pos hS0 hS_top)
  have hη₀_top : η₀ < ⊤ :=
    (min_le_left _ _).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_top)
  rw [eVarLpNorm_eq_sInf]
  refine le_sInf fun η ⟨hη0, _, hint⟩ ↦ ?_
  rw [lintegral_indicator_one_div_rpow hp hS] at hint
  by_contra! hlt
  set t : ℝ≥0∞ := η / η₀
  have ht0 : 0 < t := ENNReal.div_pos hη0.ne' hη₀_top.ne
  have ht1 : t < 1 := (ENNReal.div_lt_iff (Or.inl hη₀0.ne') (Or.inl hη₀_top.ne)).mpr
    (by simpa using hlt)
  have hta_lt : t ^ a < 1 := by
    have := ENNReal.rpow_lt_rpow ht1 ha
    simpa [ENNReal.one_rpow] using this
  have hpt : ∀ᵐ x ∂μ.restrict S, (t ^ a)⁻¹ * (μ S)⁻¹ ≤ (η⁻¹) ^ p x := by
    filter_upwards [hpae] with x ⟨hax, hxb⟩
    have hpx0 : 0 < p x := ha.trans_le hax
    have hη₀_le : η₀ ≤ (μ S) ^ (1 / p x) := by
      rcases le_total (μ S) 1 with hle1 | hge1
      · exact (min_le_left _ _).trans
          (ENNReal.rpow_le_rpow_of_exponent_ge hle1 (one_div_le_one_div_of_le ha hax))
      · exact (min_le_right _ _).trans
          (ENNReal.rpow_le_rpow_of_exponent_le hge1 (one_div_le_one_div_of_le hpx0 hxb))
    have hη₀_pow : η₀ ^ p x ≤ μ S := by
      have h := ENNReal.rpow_le_rpow hη₀_le hpx0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpx0.ne', ENNReal.rpow_one] at h
    have ht_pow : t ^ p x ≤ t ^ a := ENNReal.rpow_le_rpow_of_exponent_ge ht1.le hax
    have hη_eq : η = t * η₀ := (ENNReal.div_mul_cancel hη₀0.ne' hη₀_top.ne).symm
    have hη_pow : η ^ p x ≤ t ^ a * μ S := by
      rw [hη_eq, ENNReal.mul_rpow_of_nonneg _ _ hpx0.le]
      exact mul_le_mul' ht_pow hη₀_pow
    rw [ENNReal.inv_rpow, ← ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos ht0
      (ht1.trans ENNReal.one_lt_top).ne).ne') (Or.inl (ENNReal.rpow_lt_top_of_nonneg ha.le
      (ht1.trans ENNReal.one_lt_top).ne).ne)]
    exact ENNReal.inv_le_inv.mpr hη_pow
  have hge : (t ^ a)⁻¹ ≤ 1 := by
    calc
      (t ^ a)⁻¹ = (t ^ a)⁻¹ * (μ S)⁻¹ * μ S := by
        rw [mul_assoc, ENNReal.inv_mul_cancel hS0.ne' hS_top, mul_one]
      _ = ∫⁻ _ in S, (t ^ a)⁻¹ * (μ S)⁻¹ ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S, (η⁻¹) ^ p x ∂μ := lintegral_mono_ae hpt
      _ ≤ 1 := hint
  have hgt1 : 1 < (t ^ a)⁻¹ := inv_one (G := ℝ≥0∞) ▸ ENNReal.inv_lt_inv.mpr hta_lt
  exact (hgt1.trans_le hge).false

/-- **General indicator upper bound**: if `a ≤ p x ≤ b` on a measurable set `S` of positive finite
measure (`0 < a`), then `eVarLpNorm p (S.indicator 1) μ ≤ max ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b))`.
-/
theorem eVarLpNorm_indicator_one_le_max_rpow {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) {a b : ℝ} (ha : 0 < a)
    (hpa : ∀ x ∈ S, a ≤ p x) (hpb : ∀ x ∈ S, p x ≤ b) :
    eVarLpNorm p (S.indicator (1 : α → ℝ)) μ ≤ max ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b)) := by
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hS0
    exact lt_irrefl 0 hS0
  obtain ⟨x₀, hx₀⟩ := hne
  exact eVarLpNorm_indicator_one_le_max_rpow_ae hp hS hS0 hS_top ha
    ((hpa x₀ hx₀).trans (hpb x₀ hx₀))
    (ae_restrict_of_forall_mem hS fun x hx ↦ ⟨hpa x hx, hpb x hx⟩)

/-- **General indicator lower bound**: if `a ≤ p x ≤ b` on a measurable set `S` of positive finite
measure (`0 < a`), then `min ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b)) ≤ eVarLpNorm p (S.indicator 1) μ`.
-/
theorem min_rpow_le_eVarLpNorm_indicator_one {μ : Measure α} {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) {a b : ℝ} (ha : 0 < a)
    (hpa : ∀ x ∈ S, a ≤ p x) (hpb : ∀ x ∈ S, p x ≤ b) :
    min ((μ S) ^ (1 / a)) ((μ S) ^ (1 / b)) ≤ eVarLpNorm p (S.indicator (1 : α → ℝ)) μ :=
  min_rpow_le_eVarLpNorm_indicator_one_ae hp hS hS0 hS_top ha
    (ae_restrict_of_forall_mem hS fun x hx ↦ ⟨hpa x hx, hpb x hx⟩)

/-- Strict positivity of `eVarLpNorm p (S.indicator 1) μ` for any measurable set `S` with
`0 < μ S < ⊤`. -/
theorem eVarLpNorm_indicator_one_pos {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) :
    0 < eVarLpNorm p (S.indicator (1 : α → ℝ)) μ := by
  have h := min_rpow_le_eVarLpNorm_indicator_one_ae hp hS hS0 hS_top
    (zero_lt_one.trans_le hp.one_le_varExpMin) (ae_restrict_of_ae hp.ae_mem_Icc)
  exact (lt_min (ENNReal.rpow_pos hS0 hS_top) (ENNReal.rpow_pos hS0 hS_top)).trans_le h

/-- Finiteness of `eVarLpNorm p (S.indicator 1) μ` for any measurable set `S` with `0 < μ S < ⊤`. -/
theorem eVarLpNorm_indicator_one_lt_top {μ : Measure α} [NeZero μ] {p : α → ℝ}
    (hp : IsVariableExponent μ p) {S : Set α} (hS : MeasurableSet S)
    (hS0 : 0 < μ S) (hS_top : μ S ≠ ⊤) :
    eVarLpNorm p (S.indicator (1 : α → ℝ)) μ < ⊤ := by
  have hmin0 : 0 ≤ 1 / varExpMin μ p :=
    div_nonneg zero_le_one (zero_le_one.trans hp.one_le_varExpMin)
  have hmax0 : 0 ≤ 1 / varExpMax μ p :=
    div_nonneg zero_le_one (zero_le_one.trans hp.one_le_varExpMax)
  have h := eVarLpNorm_indicator_one_le_max_rpow_ae hp hS hS0 hS_top
    (zero_lt_one.trans_le hp.one_le_varExpMin) hp.varExpMin_le_varExpMax
    (ae_restrict_of_ae hp.ae_mem_Icc)
  exact h.trans_lt (max_lt
    (ENNReal.rpow_lt_top_of_nonneg hmin0 hS_top)
    (ENNReal.rpow_lt_top_of_nonneg hmax0 hS_top))

end IndicatorSandwich

/-! ### 4. Non-Vacuity Witnesses: Radial Globally Log-Hölder Family -/

section NonVacuityWitness

/-- Radial globally log-Hölder variable exponent `p(x) = c + ε / (1 + ‖x‖ ^ 2)`. -/
@[expose] noncomputable def radialLogHolderVarExp {E : Type*} [SeminormedAddCommGroup E]
    (c ε : ℝ) (x : E) : ℝ :=
  c + ε / (1 + ‖x‖ ^ 2)

/-- Definitional unfolding of `MeasureTheory.radialLogHolderVarExp`. -/
theorem radialLogHolderVarExp_def {E : Type*} [SeminormedAddCommGroup E] (c ε : ℝ) :
    radialLogHolderVarExp (E := E) c ε = fun x : E ↦ c + ε / (1 + ‖x‖ ^ 2) := rfl

/-- Pointwise evaluation of `MeasureTheory.radialLogHolderVarExp`. -/
@[simp, grind =] theorem radialLogHolderVarExp_apply {E : Type*} [SeminormedAddCommGroup E]
    (c ε : ℝ) (x : E) :
    radialLogHolderVarExp c ε x = c + ε / (1 + ‖x‖ ^ 2) := rfl

private lemma radialLogHolderVarExp_abs_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {c ε : ℝ} (hε : 0 < ε) (x : E) :
    |radialLogHolderVarExp c ε x - c| ≤ 2 * ε / Real.log (Real.exp 1 + ‖x‖) := by
  have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖x‖) := log_exp_one_add_pos ‖x‖ (norm_nonneg x)
  have hlog_le : Real.log (Real.exp 1 + ‖x‖) ≤ 1 + ‖x‖ := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hfac : Real.exp 1 + ‖x‖ = Real.exp 1 * (1 + ‖x‖ / Real.exp 1) := by
      field_simp [(Real.exp_pos 1).ne']
    rw [hfac, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hsub : Real.log (1 + ‖x‖ / Real.exp 1) ≤ ‖x‖ / Real.exp 1 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖x‖ / Real.exp 1 by positivity)]
    have hdiv : ‖x‖ / Real.exp 1 ≤ ‖x‖ := div_le_self (norm_nonneg x) he1
    linarith
  have hquad : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  rw [radialLogHolderVarExp_apply, add_sub_cancel_left, abs_of_pos (div_pos hε hden),
    div_le_div_iff₀ hden hlog_pos]
  nlinarith

/-- For `1 ≤ c` and `0 < ε`, `radialLogHolderVarExp c ε` is a globally log-Hölder variable
exponent on any normed space with Borel measure `μ`. -/
theorem isGlobalLogHolderVarExp_radialLogHolderVarExp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    IsGlobalLogHolderVarExp μ (radialLogHolderVarExp c ε) := by
  have hcont : Continuous (radialLogHolderVarExp (E := E) c ε) :=
    continuous_const.add
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2)) fun _ ↦ by positivity)
  have hmem : ∀ x : E, c ≤ radialLogHolderVarExp c ε x ∧ radialLogHolderVarExp c ε x ≤ c + ε :=
    fun x ↦ by
      rw [radialLogHolderVarExp_apply]
      have h1 : 0 ≤ ε / (1 + ‖x‖ ^ 2) := by positivity
      have h2 : ε / (1 + ‖x‖ ^ 2) ≤ ε :=
        div_le_self hε.le (le_add_of_nonneg_right (sq_nonneg ‖x‖))
      exact ⟨by linarith, by linarith⟩
  have hvar : IsVariableExponent μ (radialLogHolderVarExp c ε) := by
    rw [isVariableExponent_iff, eVarExpMin_def, eVarExpMax_def]
    exact ⟨hcont.measurable.aemeasurable,
      (ENNReal.one_le_ofReal.mpr hc).trans
        (le_essInf_of_ae_le _ (Filter.Eventually.of_forall fun x ↦
          ENNReal.ofReal_le_ofReal (hmem x).1)),
      (essSup_le_of_ae_le (ENNReal.ofReal (c + ε)) (Filter.Eventually.of_forall fun x ↦
        ENNReal.ofReal_le_ofReal (hmem x).2)).trans_lt ENNReal.ofReal_lt_top⟩
  have hloc : IsLocalLogHolder (radialLogHolderVarExp (E := E) c ε) := by
    refine ⟨2 * ε, by linarith, fun x y h0 hhalf ↦ ?_⟩
    have hdx : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hdy : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hdiff : radialLogHolderVarExp c ε x - radialLogHolderVarExp c ε y =
        ε * (‖y‖ ^ 2 - ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
      simp only [radialLogHolderVarExp_apply]; field_simp [hdx.ne', hdy.ne']; ring
    have hlip : |radialLogHolderVarExp c ε x - radialLogHolderVarExp c ε y| ≤ 2 * ε * ‖x - y‖ := by
      rw [hdiff, abs_div, abs_mul, abs_of_pos hε, abs_of_pos (mul_pos hdx hdy),
        show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
      have hnorm : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        simpa [norm_sub_rev] using abs_norm_sub_norm_le y x
      have hsum : ‖y‖ + ‖x‖ ≤ 2 * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
        have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
        have hy1 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
        nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      rw [div_le_iff₀ (mul_pos hdx hdy)]
      calc
        ε * (|‖y‖ - ‖x‖| * (‖y‖ + ‖x‖))
          ≤ ε * (‖x - y‖ * (2 * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)))) := by gcongr
        _ = 2 * ε * ‖x - y‖ * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by ring
    have hneg_log : 0 < -Real.log ‖x - y‖ := neg_log_pos_of_le_half h0 hhalf
    have ht_le : ‖x - y‖ ≤ 1 / (-Real.log ‖x - y‖) := by
      rw [le_div_iff₀ hneg_log]
      have hlog_inv : -Real.log ‖x - y‖ ≤ ‖x - y‖⁻¹ := by
        rw [← Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h0)]
      calc
        ‖x - y‖ * (-Real.log ‖x - y‖) ≤ ‖x - y‖ * ‖x - y‖⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ h0.ne'
    calc
      |radialLogHolderVarExp c ε x - radialLogHolderVarExp c ε y|
        ≤ 2 * ε * ‖x - y‖ := hlip
      _ ≤ 2 * ε * (1 / (-Real.log ‖x - y‖)) := by gcongr
      _ = 2 * ε / (-Real.log ‖x - y‖) := by ring
  exact ⟨hvar, hloc, ⟨c, 2 * ε, by linarith, radialLogHolderVarExp_abs_sub_le hε⟩⟩

/-- Exact limit at infinity `varExpInfty (radialLogHolderVarExp c ε) = c` on any nontrivial real
normed space. -/
theorem varExpInfty_radialLogHolderVarExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c ε : ℝ} (hε : 0 < ε) :
    varExpInfty (radialLogHolderVarExp (E := E) c ε) = c :=
  varExpInfty_eq_of_abs_sub_le (radialLogHolderVarExp_abs_sub_le hε)

/-- Exact essential minimum `varExpMin μ (radialLogHolderVarExp c ε) = c`. -/
theorem varExpMin_radialLogHolderVarExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
    {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    varExpMin μ (radialLogHolderVarExp c ε) = c := by
  have hp := isGlobalLogHolderVarExp_radialLogHolderVarExp μ hc hε
  refine le_antisymm
    (hp.varExpMin_le_varExpInfty.trans_eq (varExpInfty_radialLogHolderVarExp hε))
    (hp.isVariableExponent.le_varExpMin_iff.mpr (Filter.Eventually.of_forall fun x ↦ by
      rw [radialLogHolderVarExp_apply]; linarith [show 0 ≤ ε / (1 + ‖x‖ ^ 2) by positivity]))

/-- Exact essential maximum `varExpMax μ (radialLogHolderVarExp c ε) = c + ε`. -/
theorem varExpMax_radialLogHolderVarExp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
    {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    varExpMax μ (radialLogHolderVarExp c ε) = c + ε := by
  have hp := isGlobalLogHolderVarExp_radialLogHolderVarExp μ hc hε
  refine le_antisymm
    (hp.isVariableExponent.varExpMax_le_iff.mpr (Filter.Eventually.of_forall fun x ↦ by
      rw [radialLogHolderVarExp_apply]
      linarith [div_le_self hε.le (le_add_of_nonneg_right (sq_nonneg ‖x‖))])) ?_
  have h0 := hp.apply_le_varExpMax (0 : E)
  simpa [radialLogHolderVarExp_apply] using h0

end NonVacuityWitness

/-! ### 5. Euclidean Log-Hölder Classes, Dalmasso–Scotto Class, and Tail Comparison -/

namespace VariableLebesgue

section LogHolderDefs

variable {d : ℕ}

/-- Local log-Hölder continuity $\alpha \in LH_0(E)$ on a subset $E \subseteq \mathbb{R}^d$:
there exists $C_1 > 0$ such that $|\alpha(x) - \alpha(y)| \le C_1 / \log(e + 1 / \|x - y\|)$
for all $x, y \in E$. -/
@[expose] def IsLocalLogHolder (E : Set (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x ∈ E, ∀ y ∈ E,
    |α x - α y| ≤ C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖)

/-- Definitional unfolding of `IsLocalLogHolder`. -/
lemma isLocalLogHolder_def (E : Set (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLocalLogHolder E α = (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x ∈ E, ∀ y ∈ E,
      |α x - α y| ≤ C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖)) := rfl

@[grind =]
lemma isLocalLogHolder_iff {E : Set (EuclideanSpace ℝ (Fin d))}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLocalLogHolder E α ↔ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x ∈ E, ∀ y ∈ E,
      |α x - α y| ≤ C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖) := Iff.rfl

/-- Log-Hölder continuity at infinity $\alpha \in LH_\infty(E)$ on a subset
$E \subseteq \mathbb{R}^d$: there exist $\alpha_\infty \in \mathbb{R}$ and $C_2 > 0$ such that
$|\alpha(x) - \alpha_\infty| \le C_2 / \log(e + \|x\|)$ for all $x \in E$. -/
@[expose] def IsLogHolderAtInf (E : Set (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ αInf : ℝ, ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x ∈ E,
    |α x - αInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖)

/-- Definitional unfolding of `IsLogHolderAtInf`. -/
lemma isLogHolderAtInf_def (E : Set (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLogHolderAtInf E α = (∃ αInf : ℝ, ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x ∈ E,
      |α x - αInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖)) := rfl

@[grind =]
lemma isLogHolderAtInf_iff {E : Set (EuclideanSpace ℝ (Fin d))}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLogHolderAtInf E α ↔ ∃ αInf : ℝ, ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x ∈ E,
      |α x - αInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖) := Iff.rfl

/-- Global log-Hölder continuity $\alpha \in LH(E)$: both local log-Hölder continuity
($LH_0(E)$) and log-Hölder decay at infinity ($LH_\infty(E)$). -/
@[expose] def IsLogHolder (E : Set (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsLocalLogHolder E α ∧ IsLogHolderAtInf E α

/-- Definitional unfolding of `IsLogHolder`. -/
lemma isLogHolder_def (E : Set (EuclideanSpace ℝ (Fin d)))
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLogHolder E α = (IsLocalLogHolder E α ∧ IsLogHolderAtInf E α) := rfl

@[grind =]
lemma isLogHolder_iff {E : Set (EuclideanSpace ℝ (Fin d))}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLogHolder E α ↔ IsLocalLogHolder E α ∧ IsLogHolderAtInf E α := Iff.rfl

/-- Reciprocal log-Hölder exponent class $\mathcal{P}_d^{\log}(\mathbb{R}^d)$: exponents $p$
for which $x \mapsto 1 / p(x)$ belongs to $LH(\mathbb{R}^d)$. -/
@[expose] def MemPdLog (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsLogHolder Set.univ (fun x ↦ 1 / p x)

/-- Definitional unfolding of `MemPdLog`. -/
lemma memPdLog_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemPdLog p = IsLogHolder Set.univ (fun x ↦ 1 / p x) := rfl

@[grind =]
lemma memPdLog_iff {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemPdLog p ↔ IsLogHolder Set.univ (fun x ↦ 1 / p x) := Iff.rfl

/-- Subset monotonicity of local log-Hölder continuity. -/
lemma IsLocalLogHolder.mono {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLocalLogHolder E₂ α) (hsub : E₁ ⊆ E₂) :
    IsLocalLogHolder E₁ α :=
  let ⟨C₁, hC₁, hbd⟩ := h
  ⟨C₁, hC₁, fun x hx y hy ↦ hbd x (hsub hx) y (hsub hy)⟩

/-- Subset monotonicity of log-Hölder continuity at infinity. -/
lemma IsLogHolderAtInf.mono {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    {α : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLogHolderAtInf E₂ α) (hsub : E₁ ⊆ E₂) :
    IsLogHolderAtInf E₁ α :=
  let ⟨αInf, C₂, hC₂, hbd⟩ := h
  ⟨αInf, C₂, hC₂, fun x hx ↦ hbd x (hsub hx)⟩

/-- Every constant function is locally log-Hölder continuous. -/
lemma isLocalLogHolder_const (E : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsLocalLogHolder E (fun _ ↦ c) :=
  ⟨1, zero_lt_one, fun x _ y _ ↦ by
    simpa only [sub_self, abs_zero] using
      div_nonneg zero_le_one (log_exp_one_add_pos (1 / ‖x - y‖) (by positivity)).le⟩

/-- Every constant function is log-Hölder continuous at infinity. -/
lemma isLogHolderAtInf_const (E : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsLogHolderAtInf E (fun _ ↦ c) :=
  ⟨c, 1, zero_lt_one, fun x _ ↦ by
    simpa only [sub_self, abs_zero] using
      div_nonneg zero_le_one (log_exp_one_add_pos ‖x‖ (norm_nonneg x)).le⟩

/-- Every constant function is globally log-Hölder continuous. -/
lemma isLogHolder_const (E : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsLogHolder E (fun _ ↦ c) :=
  ⟨isLocalLogHolder_const E c, isLogHolderAtInf_const E c⟩

end LogHolderDefs

section PGammaInf

variable {d : ℕ}

/-- Dalmasso–Scotto Gaussian exponent class $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$:
exponents $p$ admitting $p_\infty \ge 1$ and $C_{\gamma_d} > 0$ such that
$|p(x) - p_\infty| \le C_{\gamma_d} / \|x\|^2$ for all $x \ne 0$. -/
@[expose] def MemPGammaInf (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ pInf : ℝ, 1 ≤ pInf ∧ ∃ Cγ : ℝ, 0 < Cγ ∧
    ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → |p x - pInf| ≤ Cγ / ‖x‖ ^ 2

/-- Definitional unfolding of `MemPGammaInf`. -/
lemma memPGammaInf_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemPGammaInf p = (∃ pInf : ℝ, 1 ≤ pInf ∧ ∃ Cγ : ℝ, 0 < Cγ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → |p x - pInf| ≤ Cγ / ‖x‖ ^ 2) := rfl

@[grind =]
lemma memPGammaInf_iff {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemPGammaInf p ↔ ∃ pInf : ℝ, 1 ≤ pInf ∧ ∃ Cγ : ℝ, 0 < Cγ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → |p x - pInf| ≤ Cγ / ‖x‖ ^ 2 := Iff.rfl

/-- Every constant exponent $c \ge 1$ belongs to $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$. -/
lemma memPGammaInf_const {c : ℝ} (hc : 1 ≤ c) :
    MemPGammaInf (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  ⟨c, hc, 1, zero_lt_one, fun _ _ ↦ by simp⟩

private lemma log_exp_add_le_exp_add {r : ℝ} (hr : 0 ≤ r) :
    Real.log (Real.exp 1 + r) ≤ Real.exp 1 + r := by
  linarith [Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hr)]

/-- Every uniformly bounded exponent $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ is
log-Hölder continuous at infinity ($LH_\infty(\mathbb{R}^d)$). -/
theorem MemPGammaInf.isLogHolderAtInf {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemPGammaInf p) {M : ℝ} (hbd : ∀ x, |p x| ≤ M) :
    IsLogHolderAtInf Set.univ p := by
  obtain ⟨pInf, _, Cγ, hCγ, hdecay⟩ := hp
  let C₂ : ℝ := max (Cγ * (Real.exp 1 + 1)) ((|M| + |pInf| + 1) * (Real.exp 1 + 1))
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (mul_pos hCγ (by positivity)) (le_max_left _ _)
  refine ⟨pInf, C₂, hC₂, fun x _ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖x‖) := log_exp_one_add_pos ‖x‖ (norm_nonneg x)
  rw [le_div_iff₀ hlog_pos]
  by_cases hx1 : 1 ≤ ‖x‖
  · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hx1).ne'
    have hlog_le : Real.log (Real.exp 1 + ‖x‖) ≤ (Real.exp 1 + 1) * ‖x‖ ^ 2 := by
      have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      have hlin : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
      calc Real.log (Real.exp 1 + ‖x‖) ≤ Real.exp 1 + ‖x‖ := log_exp_add_le_exp_add (norm_nonneg x)
        _ ≤ (Real.exp 1 + 1) * ‖x‖ ^ 2 := by nlinarith [Real.exp_pos 1]
    calc |p x - pInf| * Real.log (Real.exp 1 + ‖x‖)
        ≤ (Cγ / ‖x‖ ^ 2) * ((Real.exp 1 + 1) * ‖x‖ ^ 2) :=
          mul_le_mul (hdecay x hx0) hlog_le hlog_pos.le (by positivity)
      _ = Cγ * (Real.exp 1 + 1) := by field_simp
      _ ≤ C₂ := le_max_left _ _
  · push Not at hx1
    have hdiff : |p x - pInf| ≤ |M| + |pInf| + 1 := by
      have hsub : |p x - pInf| ≤ |p x| + |pInf| := abs_sub _ _
      linarith [hbd x, le_abs_self M]
    have hlog_le : Real.log (Real.exp 1 + ‖x‖) ≤ Real.exp 1 + 1 :=
      (log_exp_add_le_exp_add (norm_nonneg x)).trans (by linarith)
    exact (mul_le_mul hdiff hlog_le hlog_pos.le (by positivity)).trans (le_max_right _ _)

/-- **Dalmasso–Scotto exponential weight equivalence** (Dalmasso & Scotto 2017, Lemma 2.5):
in positive dimension $d \ge 1$, for an exponent $p$ bounded in $[p_{\min}, p_{\max}]$ with
$1 < p_{\min} \le p_{\max} < \infty$, $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ holds
if and only if there exist $p_\infty > 1$ and constants $C_1, C_2 \ge 1$ such that
$C_1^{-1} \le e^{-\|x\|^2 (p(x)/p_\infty - 1)} \le C_1$ and
$C_2^{-1} \le e^{-\|x\|^2 (p'(x)/p'_\infty - 1)} \le C_2$ for all $x \in \mathbb{R}^d$. -/
theorem memPGammaInf_iff_exp_bounds [NeZero d] {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {pMin pMax : ℝ} (hpMin : 1 < pMin) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    MemPGammaInf p ↔
      ∃ pInf : ℝ, 1 < pInf ∧ ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          C₁⁻¹ ≤ Real.exp (-‖x‖ ^ 2 * (p x / pInf - 1)) ∧
          Real.exp (-‖x‖ ^ 2 * (p x / pInf - 1)) ≤ C₁ ∧
          C₂⁻¹ ≤ Real.exp (-‖x‖ ^ 2 * (conjExponent p x / (pInf / (pInf - 1)) - 1)) ∧
          Real.exp (-‖x‖ ^ 2 * (conjExponent p x / (pInf / (pInf - 1)) - 1)) ≤ C₂ := by
  constructor
  · rintro ⟨pInf, _, Cγ, hCγ, hdecay⟩
    have hpInf_gt : 1 < pInf := by
      by_contra! hpInf_le1
      let R : ℝ := Real.sqrt (2 * Cγ / (pMin - 1)) + 1
      have hR_pos : 0 < R := by positivity
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      let x0 : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single i0 1
      have hx0_norm : ‖x0‖ = R := by simp [x0, norm_smul, Real.norm_of_nonneg hR_pos.le]
      have hx0_ne : x0 ≠ 0 := norm_ne_zero_iff.mp (hx0_norm ▸ hR_pos.ne')
      have hsq_gt : 2 * Cγ / (pMin - 1) < ‖x0‖ ^ 2 := by
        rw [hx0_norm]
        have hsqrt_nn : 0 ≤ Real.sqrt (2 * Cγ / (pMin - 1)) := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt
          (show 0 ≤ 2 * Cγ / (pMin - 1) from div_nonneg (by positivity) (sub_pos.mpr hpMin).le)]
      have hCγ_lt : Cγ / ‖x0‖ ^ 2 < (pMin - 1) / 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos (hx0_norm ▸ hR_pos))]
        linarith [(div_lt_iff₀ (sub_pos.mpr hpMin)).mp hsq_gt]
      linarith [hdecay x0 hx0_ne, (hbd x0).1, le_abs_self (p x0 - pInf)]
    have hpInf_pos : 0 < pInf := zero_lt_one.trans hpInf_gt
    have hpInf_sub : 0 < pInf - 1 := sub_pos.mpr hpInf_gt
    let C₁ : ℝ := Real.exp (Cγ / pInf)
    let C₂ : ℝ := Real.exp (Cγ / (pMin - 1))
    have hC₁ : 1 ≤ C₁ := Real.one_le_exp (by positivity)
    have hC₂ : 1 ≤ C₂ := Real.one_le_exp (by positivity)
    refine ⟨pInf, hpInf_gt, C₁, C₂, hC₁, hC₂, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [inv_le_one_of_one_le₀ hC₁, hC₁, inv_le_one_of_one_le₀ hC₂, hC₂]
    · have hx_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hpx_sub : 0 < p x - 1 := sub_pos.mpr (hpMin.trans_le (hbd x).1)
      have h1 : |‖x‖ ^ 2 * (p x / pInf - 1)| ≤ Cγ / pInf := by
        rw [abs_mul, abs_of_pos hx_sq,
          show p x / pInf - 1 = (p x - pInf) / pInf by field_simp, abs_div, abs_of_pos hpInf_pos]
        calc ‖x‖ ^ 2 * (|p x - pInf| / pInf)
            ≤ ‖x‖ ^ 2 * ((Cγ / ‖x‖ ^ 2) / pInf) := by gcongr; exact hdecay x hx0
          _ = Cγ / pInf := by field_simp
      have h2 : |‖x‖ ^ 2 * (conjExponent p x / (pInf / (pInf - 1)) - 1)| ≤ Cγ / (pMin - 1) := by
        have hrew2 : conjExponent p x / (pInf / (pInf - 1)) - 1 =
            (pInf - p x) / (pInf * (p x - 1)) := by
          rw [conjExponent_apply]; field_simp [hpInf_pos.ne', hpInf_sub.ne', hpx_sub.ne']; ring
        rw [abs_mul, abs_of_pos hx_sq, hrew2, abs_div, abs_sub_comm,
          abs_of_pos (mul_pos hpInf_pos hpx_sub)]
        have hden : (pMin - 1) * 1 ≤ (p x - 1) * pInf := by nlinarith [(hbd x).1]
        calc ‖x‖ ^ 2 * (|p x - pInf| / (pInf * (p x - 1)))
            ≤ ‖x‖ ^ 2 * ((Cγ / ‖x‖ ^ 2) / (pMin - 1)) := by
              gcongr
              · exact hdecay x hx0
              · linarith
          _ = Cγ / (pMin - 1) := by field_simp
      rcases abs_le.mp h1 with ⟨h1l, h1r⟩
      rcases abs_le.mp h2 with ⟨h2l, h2r⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
      · exact Real.exp_le_exp.mpr (by linarith)
      · rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
      · exact Real.exp_le_exp.mpr (by linarith)
  · rintro ⟨pInf, hpInf, C₁, _, hC₁, _, hbounds⟩
    have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
    have hpInf_pos : 0 < pInf := zero_lt_one.trans hpInf
    refine ⟨pInf, hpInf.le, pInf * Real.log C₁ + 1, by
      have : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁; positivity, fun x hx0 ↦ ?_⟩
    obtain ⟨hlo, hhi, _, _⟩ := hbounds x
    have hhi_log : -‖x‖ ^ 2 * (p x / pInf - 1) ≤ Real.log C₁ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hhi
    have hlo_log : -Real.log C₁ ≤ -‖x‖ ^ 2 * (p x / pInf - 1) := by
      simpa [Real.log_inv, Real.log_exp] using Real.log_le_log (inv_pos.mpr hC₁_pos) hlo
    have hx_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    rw [le_div_iff₀ hx_sq]
    have habs : |p x - pInf| = pInf * |p x / pInf - 1| := by
      rw [show p x / pInf - 1 = (p x - pInf) / pInf by field_simp, abs_div,
        abs_of_pos hpInf_pos, mul_div_cancel₀ _ hpInf_pos.ne']
    have hprod : ‖x‖ ^ 2 * |p x - pInf| ≤ pInf * Real.log C₁ := by
      rw [habs, ← mul_assoc, mul_comm (‖x‖ ^ 2) pInf, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hpInf_pos.le
      rw [← abs_of_pos hx_sq, ← abs_mul, abs_le]
      constructor <;> linarith
    linarith

end PGammaInf

section CruzUribeTail

variable {d : ℕ}

/-- Pointwise modular tail comparison (Cruz-Uribe & Fiorenza 2013, Lemma 3.26, first bound):
if $0 < \rho_{\min} \le \rho(y)$ and $|\rho(y) - \rho_\infty| \le C_2 / \log(e + \|y\|)$,
then $F(y)^{\rho(y)} \le e^{C_2 N} F(y)^{\rho_\infty} + (e + \|y\|)^{-N \rho_{\min}}$ whenever
$0 \le F(y) \le 1$ and $N > 0$. -/
theorem rpow_le_exp_mul_rpow_add_tail {ρInf C₂ N ρMin : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 < N)
    (hρMin : 0 < ρMin) {ρ_y F_y : ℝ} (hρ_lo : ρMin ≤ ρ_y)
    (hF0 : 0 ≤ F_y) (hF1 : F_y ≤ 1) {y : EuclideanSpace ℝ (Fin d)}
    (hdecay : |ρ_y - ρInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖)) :
    F_y ^ ρ_y ≤ Real.exp (C₂ * N) * F_y ^ ρInf + ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin := by
  let R_y : ℝ := (Real.exp 1 + ‖y‖) ^ (-N)
  have hbase_ge1 : 1 ≤ Real.exp 1 + ‖y‖ := by linarith [Real.one_le_exp zero_le_one, norm_nonneg y]
  have hbase_pos : 0 < Real.exp 1 + ‖y‖ := zero_lt_one.trans_le hbase_ge1
  have hR_pos : 0 < R_y := Real.rpow_pos_of_pos hbase_pos (-N)
  have hR_le1 : R_y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1 (by linarith)
  by_cases hFR : F_y ≤ R_y
  · have h1 : F_y ^ ρ_y ≤ R_y ^ ρ_y := Real.rpow_le_rpow hF0 hFR (hρMin.trans_le hρ_lo).le
    have h2 : R_y ^ ρ_y ≤ R_y ^ ρMin := Real.rpow_le_rpow_of_exponent_ge hR_pos hR_le1 hρ_lo
    linarith [mul_nonneg (Real.exp_pos (C₂ * N)).le (Real.rpow_nonneg hF0 ρInf)]
  · push Not at hFR
    have hF_pos : 0 < F_y := hR_pos.trans hFR
    have hlog_F_le : Real.log F_y ≤ 0 := Real.log_nonpos hF0 hF1
    have hlog_F_ge : -N * Real.log (Real.exp 1 + ‖y‖) ≤ Real.log F_y :=
      (Real.log_rpow hbase_pos (-N)) ▸ Real.log_le_log hR_pos hFR.le
    have hlog_base_pos : 0 < Real.log (Real.exp 1 + ‖y‖) := log_exp_one_add_pos ‖y‖ (norm_nonneg y)
    have hexp_diff : (ρ_y - ρInf) * Real.log F_y ≤ C₂ * N := by
      have habs_log : |Real.log F_y| ≤ N * Real.log (Real.exp 1 + ‖y‖) := by
        rw [abs_of_nonpos hlog_F_le]; linarith
      calc (ρ_y - ρInf) * Real.log F_y ≤ |(ρ_y - ρInf) * Real.log F_y| := le_abs_self _
        _ = |ρ_y - ρInf| * |Real.log F_y| := abs_mul _ _
        _ ≤ (C₂ / Real.log (Real.exp 1 + ‖y‖)) * (N * Real.log (Real.exp 1 + ‖y‖)) :=
            mul_le_mul hdecay habs_log (abs_nonneg _) (div_nonneg hC₂ hlog_base_pos.le)
        _ = C₂ * N := by field_simp [hlog_base_pos.ne']
    have hpow_eq : F_y ^ ρ_y = Real.exp ((ρ_y - ρInf) * Real.log F_y) * F_y ^ ρInf := by
      rw [Real.rpow_def_of_pos hF_pos, Real.rpow_def_of_pos hF_pos, ← Real.exp_add]; congr 1; ring
    have hmain : F_y ^ ρ_y ≤ Real.exp (C₂ * N) * F_y ^ ρInf :=
      hpow_eq ▸ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_diff)
        (Real.rpow_nonneg hF0 ρInf)
    linarith [Real.rpow_nonneg hR_pos.le ρMin]

/-- Pointwise modular tail comparison (Cruz-Uribe & Fiorenza 2013, Lemma 3.26, second bound):
under the hypotheses of `rpow_le_exp_mul_rpow_add_tail`,
$F(y)^{\rho_\infty} \le e^{C_2 N} F(y)^{\rho(y)} + (e + \|y\|)^{-N \rho_{\min}}$. -/
theorem rpow_expInf_le_exp_mul_rpow_add_tail {ρInf C₂ N ρMin : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 < N)
    (hρMin : 0 < ρMin) {ρ_y F_y : ℝ} (hρInf_lo : ρMin ≤ ρInf)
    (hF0 : 0 ≤ F_y) (hF1 : F_y ≤ 1) {y : EuclideanSpace ℝ (Fin d)}
    (hdecay : |ρ_y - ρInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖)) :
    F_y ^ ρInf ≤ Real.exp (C₂ * N) * F_y ^ ρ_y + ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin :=
  rpow_le_exp_mul_rpow_add_tail hC₂ hN hρMin hρInf_lo hF0 hF1 (by rwa [abs_sub_comm])

private lemma integral_le_exp_mul_add_tail {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) {f g R : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict E)) (hf_nn : ∀ y ∈ E, 0 ≤ f y)
    (hg_int : Integrable g (volume.restrict E)) (hR_int : Integrable R (volume.restrict E))
    (hpt : ∀ᵐ y ∂volume.restrict E, f y ≤ c * g y + R y) :
    ∫ y in E, f y ≤ (c * ∫ y in E, g y) + ∫ y in E, R y := by
  have hrhs : Integrable (fun y ↦ c * g y + R y) (volume.restrict E) :=
    (hg_int.const_mul c).add hR_int
  have hfl : Integrable f (volume.restrict E) := by
    refine hrhs.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem hE, hpt] with y hy hle
    rwa [Real.norm_of_nonneg (hf_nn y hy)]
  calc ∫ y in E, f y ≤ ∫ y in E, (c * g y + R y) := integral_mono_ae hfl hrhs hpt
    _ = (c * ∫ y in E, g y) + ∫ y in E, R y := by
        rw [integral_add (hg_int.const_mul c) hR_int, integral_const_mul]

/-- Integrated modular tail comparison (Cruz-Uribe & Fiorenza 2013, Lemma 3.26, first bound):
for any measurable set $E \subseteq \mathbb{R}^d$ and any function $F$ with $0 \le F(y) \le 1$ on
$E$, $\int_E F(y)^{\rho(y)} \, dy \le e^{C_2 N} \int_E F(y)^{\rho_\infty} \, dy +
\int_E R(y)^{\rho_-} \, dy$. -/
theorem integral_rpow_le_rpow_expInf_add_tail {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρInf C₂ N ρMin : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 < N) (hρMin : 0 < ρMin)
    (hdecay : ∀ y, |ρ y - ρInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖))
    (hρ_lo : ∀ y, ρMin ≤ ρ y) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : AEStronglyMeasurable (fun y ↦ F y ^ ρ y) (volume.restrict E))
    (hF_bounds : ∀ y ∈ E, 0 ≤ F y ∧ F y ≤ 1)
    (hint_inf : Integrable (fun y ↦ F y ^ ρInf) (volume.restrict E))
    (hint_tail : Integrable (fun y ↦ ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin) (volume.restrict E)) :
    ∫ y in E, F y ^ ρ y ≤
      (Real.exp (C₂ * N) * ∫ y in E, F y ^ ρInf) +
        ∫ y in E, ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin :=
  integral_le_exp_mul_add_tail hE hF_meas (fun y hy ↦ Real.rpow_nonneg (hF_bounds y hy).1 _)
    hint_inf hint_tail ((ae_restrict_mem hE).mono fun y hy ↦
      rpow_le_exp_mul_rpow_add_tail hC₂ hN hρMin (hρ_lo y)
        (hF_bounds y hy).1 (hF_bounds y hy).2 (hdecay y))

/-- Integrated modular tail comparison (Cruz-Uribe & Fiorenza 2013, Lemma 3.26, second bound):
under the hypotheses of `integral_rpow_le_rpow_expInf_add_tail`,
$\int_E F(y)^{\rho_\infty} \, dy \le e^{C_2 N} \int_E F(y)^{\rho(y)} \, dy +
\int_E R(y)^{\rho_-} \, dy$. -/
theorem integral_rpow_expInf_le_rpow_add_tail {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρInf C₂ N ρMin : ℝ} (hC₂ : 0 ≤ C₂) (hN : 0 < N) (hρMin : 0 < ρMin)
    (hρInf_lo : ρMin ≤ ρInf) (hdecay : ∀ y, |ρ y - ρInf| ≤ C₂ / Real.log (Real.exp 1 + ‖y‖))
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : AEStronglyMeasurable (fun y ↦ F y ^ ρInf) (volume.restrict E))
    (hF_bounds : ∀ y ∈ E, 0 ≤ F y ∧ F y ≤ 1)
    (hint_var : Integrable (fun y ↦ F y ^ ρ y) (volume.restrict E))
    (hint_tail : Integrable (fun y ↦ ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin) (volume.restrict E)) :
    ∫ y in E, F y ^ ρInf ≤
      (Real.exp (C₂ * N) * ∫ y in E, F y ^ ρ y) +
        ∫ y in E, ((Real.exp 1 + ‖y‖) ^ (-N)) ^ ρMin :=
  integral_le_exp_mul_add_tail hE hF_meas (fun y hy ↦ Real.rpow_nonneg (hF_bounds y hy).1 _)
    hint_var hint_tail ((ae_restrict_mem hE).mono fun y hy ↦
      rpow_expInf_le_exp_mul_rpow_add_tail hC₂ hN hρMin hρInf_lo
        (hF_bounds y hy).1 (hF_bounds y hy).2 (hdecay y))

end CruzUribeTail

section Bridges

/-- Equivalence between `VariableLebesgue.IsLogHolderAtInf Set.univ α` and
`MeasureTheory.IsLogHolderAtInfinity α`. -/
theorem isLogHolderAtInf_univ_iff {d : ℕ} {α : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLogHolderAtInf Set.univ α ↔ MeasureTheory.IsLogHolderAtInfinity α :=
  ⟨fun ⟨pInf, C, hC, h⟩ ↦ ⟨pInf, C, hC, fun x ↦ h x (mem_univ x)⟩,
    fun ⟨pInf, C, hC, h⟩ ↦ ⟨pInf, C, hC, fun x _ ↦ h x⟩⟩

/-- Global Euclidean local log-Hölder continuity implies `MeasureTheory.IsLocalLogHolder`. -/
theorem IsLocalLogHolder.toMeasureTheory {d : ℕ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLocalLogHolder Set.univ α) : MeasureTheory.IsLocalLogHolder α := by
  obtain ⟨C₁, hC₁, hbd⟩ := h
  refine ⟨C₁, hC₁, fun x y h0 hhalf ↦ (hbd x (mem_univ x) y (mem_univ y)).trans ?_⟩
  have hlog : -Real.log ‖x - y‖ ≤ Real.log (Real.exp 1 + 1 / ‖x - y‖) := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (one_div_pos.mpr h0) (le_add_of_nonneg_left (Real.exp_pos 1).le)
  exact div_le_div_of_nonneg_left hC₁.le (neg_log_pos_of_le_half h0 hhalf) hlog

/-- Every globally locally log-Hölder function on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem IsLocalLogHolder.continuous {d : ℕ} {α : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLocalLogHolder Set.univ α) : Continuous α :=
  continuous_of_isLocalLogHolder h.toMeasureTheory

/-- Every globally log-Hölder function on `EuclideanSpace ℝ (Fin d)` bounded below by `1` is a
globally log-Hölder admissible variable exponent `MeasureTheory.IsGlobalLogHolderVarExp μ p`. -/
theorem IsLogHolder.isGlobalLogHolderVarExp {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hLH : IsLogHolder Set.univ p) (hp1 : ∀ x, 1 ≤ p x) :
    MeasureTheory.IsGlobalLogHolderVarExp μ p := by
  obtain ⟨pInf, C₂, hC₂, hbd⟩ := hLH.2
  have hp_le : ∀ x : EuclideanSpace ℝ (Fin d), p x ≤ pInf + C₂ := fun x ↦ by
    have hx := (hbd x (mem_univ x)).trans
      (div_le_self hC₂.le (one_le_log_exp_one_add ‖x‖ (norm_nonneg x)))
    linarith [(abs_le.mp hx).2]
  have hvar : IsVariableExponent μ p := by
    rw [isVariableExponent_iff, eVarExpMin_def, eVarExpMax_def]
    exact ⟨hLH.1.continuous.measurable.aemeasurable,
      le_essInf_of_ae_le _ (Eventually.of_forall fun x ↦ ENNReal.one_le_ofReal.mpr (hp1 x)),
      (essSup_le_of_ae_le (ENNReal.ofReal (pInf + C₂)) (Eventually.of_forall fun x ↦
        ENNReal.ofReal_le_ofReal (hp_le x))).trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hvar, hLH.1.toMeasureTheory, isLogHolderAtInf_univ_iff.mp hLH.2⟩

end Bridges

end VariableLebesgue

end MeasureTheory
