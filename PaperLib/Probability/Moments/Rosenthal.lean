module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic

/-!
# Rosenthal's Inequality for Real Exponents `p ≥ 2`

This module proves the full real-`p` (`p ≥ 2`) Rosenthal inequality for finite sums of mutually
independent centered real-valued random variables with the optimal asymptotic order `O(p / log p)`,
defines the exact Rosenthal constant `rosenthalConst p` and optimal order constant
`rosenthalOrderConst`, and supplies nontrivial Rademacher and centering-sharpness witnesses:

- **Constants**: `rosenthalConst p` (supremum over finite product probability spaces on `Fin n → ℝ`
  of centered `L^p` coordinate variables), `rosenthalOrderScale p = p / (exp 1 * log p)`,
  `rosenthalOrderConst = ⨆ (p ≥ 2), rosenthalConst p / rosenthalOrderScale p`, and the explicit
  (under standard Lean axioms) constant `rosenthalExplicitConst = 600`.
- **Core real-`p` proof**: Pythagorean `L²` identity `iIndepFun.eLpNorm_sum_two_eq`, normalization,
  truncation at level `1` into centered bounded summands (controlled by Bennett concentration from
  `PaperLib.Probability.Concentration.Bennett`) and heavy-tail summands (controlled by Bernoulli
  support decoupling and Poissonian Chernoff tails), integrated via a unified layer-cake bound.
- **Exact constant API & witnesses**: universe-polymorphic transfer `eLpNorm_sum_le_rosenthalConst`,
  finiteness (`rosenthalConst_lt_top`, `rosenthalOrderConst_lt_top`), `rosenthalConst_two`,
  `one_le_rosenthalConst`, `rosenthalOrderConst_pos`, `eLpNorm_sum_le_rosenthalOrderConst`, and
  `exists_nontrivial_rosenthal_witness`.

## Main declarations

- `ProbabilityTheory.rosenthalConst`, `ProbabilityTheory.rosenthalConst_def`,
  `ProbabilityTheory.rosenthalOrderScale`, `ProbabilityTheory.rosenthalOrderScale_def`,
  `ProbabilityTheory.rosenthalOrderScale_exp_one`, `ProbabilityTheory.rosenthalOrderScale_pos`,
  `ProbabilityTheory.rosenthalOrderConst`, `ProbabilityTheory.rosenthalOrderConst_def`,
  `ProbabilityTheory.rosenthalExplicitConst`, `ProbabilityTheory.rosenthalExplicitConst_def`,
  `ProbabilityTheory.rosenthalExplicitConst_pos`.
- `ProbabilityTheory.iIndepFun.eLpNorm_sum_two_eq`,
  `ProbabilityTheory.eLpNorm_sum_le_explicit_rosenthal`,
  `ProbabilityTheory.eLpNorm_sum_le_rosenthalConst`,
  `ProbabilityTheory.rosenthalConst_le_explicit`, `ProbabilityTheory.rosenthalConst_lt_top`,
  `ProbabilityTheory.rosenthalOrderConst_lt_top`,
  `ProbabilityTheory.rosenthalConst_le_rosenthalOrderConst_mul`,
  `ProbabilityTheory.eLpNorm_sum_le_rosenthalOrderConst`,
  `ProbabilityTheory.one_le_rosenthalConst`, `ProbabilityTheory.rosenthalConst_two`,
  `ProbabilityTheory.rosenthalOrderConst_pos`.
- `ProbabilityTheory.exists_nontrivial_rosenthal_witness`.

## References

* M. R. Formica, E. Ostrovsky, L. Sirota, *Generalization and refinement of Khintchin's
  inequality*, arXiv:2110.01996 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Exact Rosenthal constant and optimal order scale -/

section Definitions

/-- Exact Rosenthal constant at exponent `p`, defined as the supremum over all finite product
probability measures on `Fin n → ℝ` of centered `L^p` coordinate random variables. -/
noncomputable def rosenthalConst (p : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (ν : Fin n → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (ν i))
    (_ : ∀ i, ∫ x, x ∂(ν i) = 0) (_ : ∀ i, MemLp id (ENNReal.ofReal p) (ν i)),
    eLpNorm (fun x : Fin n → ℝ ↦ ∑ i, x i) (ENNReal.ofReal p) (Measure.pi ν) /
      max (eLpNorm (fun x : Fin n → ℝ ↦ ∑ i, x i) 2 (Measure.pi ν))
          ((∑ i, (eLpNorm id (ENNReal.ofReal p) (ν i)) ^ p) ^ (1 / p))

/-- Definitional unfolding of `rosenthalConst`. -/
theorem rosenthalConst_def (p : ℝ) :
    rosenthalConst p =
      ⨆ (n : ℕ) (ν : Fin n → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (ν i))
        (_ : ∀ i, ∫ x, x ∂(ν i) = 0) (_ : ∀ i, MemLp id (ENNReal.ofReal p) (ν i)),
        eLpNorm (fun x : Fin n → ℝ ↦ ∑ i, x i) (ENNReal.ofReal p) (Measure.pi ν) /
          max (eLpNorm (fun x : Fin n → ℝ ↦ ∑ i, x i) 2 (Measure.pi ν))
              ((∑ i, (eLpNorm id (ENNReal.ofReal p) (ν i)) ^ p) ^ (1 / p)) := rfl

/-- Optimal asymptotic Rosenthal scale `p / (e * log p)` for `p ≥ 2`. -/
noncomputable def rosenthalOrderScale (p : ℝ) : ℝ :=
  p / (Real.exp 1 * Real.log p)

/-- Definitional unfolding of `rosenthalOrderScale`. -/
theorem rosenthalOrderScale_def (p : ℝ) :
    rosenthalOrderScale p = p / (Real.exp 1 * Real.log p) := rfl

/-- `rosenthalOrderScale` attains its normalized value `1` at `p = e`. -/
@[simp, grind =]
theorem rosenthalOrderScale_exp_one : rosenthalOrderScale (Real.exp 1) = 1 := by
  rw [rosenthalOrderScale_def, Real.log_exp, mul_one, div_self (Real.exp_pos 1).ne']

/-- `rosenthalOrderScale p` is strictly positive for all `p ≥ 2`. -/
theorem rosenthalOrderScale_pos {p : ℝ} (hp : 2 ≤ p) : 0 < rosenthalOrderScale p := by
  rw [rosenthalOrderScale_def]
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  positivity

/-- Optimal order constant `⨆ (p ≥ 2), rosenthalConst p / ENNReal.ofReal (rosenthalOrderScale p)`
capturing the sharp `O(p / log p)` growth of `rosenthalConst p` across all real `p ≥ 2`. -/
noncomputable def rosenthalOrderConst : ℝ≥0∞ :=
  ⨆ (p : ℝ) (_ : 2 ≤ p), rosenthalConst p / ENNReal.ofReal (rosenthalOrderScale p)

/-- Definitional unfolding of `rosenthalOrderConst`. -/
theorem rosenthalOrderConst_def :
    rosenthalOrderConst =
      ⨆ (p : ℝ) (_ : 2 ≤ p), rosenthalConst p / ENNReal.ofReal (rosenthalOrderScale p) := rfl

/-- Explicit numerical constant multiplying `rosenthalOrderScale p` in the pure-proof in Lean with
standard axioms of
Rosenthal's inequality for all real `p ≥ 2`. -/
def rosenthalExplicitConst : ℝ := 600

/-- Definitional unfolding of `rosenthalExplicitConst`. -/
theorem rosenthalExplicitConst_def : rosenthalExplicitConst = 600 := rfl

/-- `rosenthalExplicitConst` is strictly positive. -/
theorem rosenthalExplicitConst_pos : 0 < rosenthalExplicitConst := by
  rw [rosenthalExplicitConst_def]; norm_num

end Definitions

/-! ### Elementary analytic inequalities and unified tail-to-moment bound -/

section TailToMoment

private lemma exp_one_lt_three : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

private lemma three_lt_log_32 : (3 : ℝ) < Real.log 32 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 32)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
  have hlt : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 := by gcongr; exact exp_one_lt_three
  linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]

private lemma log_le_half {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr two_lt_exp_one.le
  have hstep := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 2)
  rw [Real.log_div hu.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hstep; linarith

private lemma exp_one_le_div_log {p : ℝ} (hp : 1 < p) : Real.exp 1 ≤ p / Real.log p := by
  have hp_pos : 0 < p := by linarith
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < p / Real.exp 1)
  rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
  rw [le_div_iff₀ (Real.log_pos hp), mul_comm]
  exact (le_div_iff₀ (Real.exp_pos 1)).mp (by linarith)

private lemma log_sq_le_four_mul {p : ℝ} (hp : 1 ≤ p) : Real.log p ^ 2 ≤ 4 * p := by
  have hp_pos : 0 < p := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
  rw [Real.log_sqrt hp_pos.le] at h1
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg hp
  have h3 : Real.log p ^ 2 ≤ (2 * √p) ^ 2 := by gcongr; linarith
  rw [mul_pow, Real.sq_sqrt hp_pos.le] at h3; linarith

private lemma bennettRate_le_mul_bennettRate_div {v a : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (ha : 0 ≤ a) : bennettRate a ≤ v * bennettRate (a / v) := by
  let s : ℝ := Real.log (1 + a)
  have h1 : bennettRate a = s * a - bennettPhi s :=
    (mul_sub_bennettPhi_log_one_add (u := a) (by linarith)).symm
  have h2 : s * a - bennettPhi s ≤ v * (s * (a / v) - bennettPhi s) := by
    have hphi : 0 ≤ bennettPhi s := bennettPhi_nonneg s
    have : v * (s * (a / v) - bennettPhi s) = s * a - v * bennettPhi s := by field_simp [hv0.ne']
    nlinarith
  exact h1.le.trans (h2.trans (mul_le_mul_of_nonneg_left
    (mul_sub_bennettPhi_le_bennettRate (div_nonneg ha hv0.le) s) hv0.le))

private lemma rpow_sum_le_sum_rpow_mul_one_add_card {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, v i) ^ p ≤
      ∑ i ∈ s, v i ^ p *
        (1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0) ^ (p - 1) := by
  let t : Finset ι := s.filter fun i ↦ 0 < v i
  have hsum_eq : ∑ i ∈ s, v i = ∑ i ∈ t, v i := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ s) fun i his hit ↦ ?_
    simp only [t, Finset.mem_filter, his, true_and, not_lt] at hit
    exact le_antisymm hit (hv i his)
  have hcard : ∀ i ∈ t,
      (t.card : ℝ) = 1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0 := fun i hit ↦ by
    have htot : (t.card : ℝ) = ∑ j ∈ s, if 0 < v j then (1 : ℝ) else 0 := by
      simp [t, Finset.sum_boole]
    rw [htot, ← Finset.add_sum_erase s _ (Finset.mem_filter.mp hit).1,
      ite_eq_left (Finset.mem_filter.mp hit).2]
  rw [hsum_eq]
  calc (∑ i ∈ t, v i) ^ p
      ≤ (t.card : ℝ) ^ (p - 1) * ∑ i ∈ t, v i ^ p :=
        Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg t hp fun i hi ↦ (Finset.mem_filter.mp hi).2.le
    _ = ∑ i ∈ t, v i ^ p *
          (1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0) ^ (p - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_comm, hcard i hi]
    _ ≤ ∑ i ∈ s, v i ^ p *
          (1 + ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0) ^ (p - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) fun i his _ ↦ ?_
        have hnn : 0 ≤ ∑ j ∈ s.erase i, if 0 < v j then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        exact mul_nonneg (Real.rpow_nonneg (hv i his) p) (Real.rpow_nonneg (by linarith) (p - 1))

private lemma tail_integrand_le_exp_neg {p t : ℝ} (hp : 2 ≤ p)
    (ht : 32 * (p / Real.log p) < t) :
    t ^ (p - 1) * Real.exp (-(1 / 2) * t * (Real.log t - 1)) ≤
      (32 * (p / Real.log p)) ^ (p - 1) * Real.exp (-t) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  set t₀ : ℝ := 32 * (p / Real.log p)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht_pos : 0 < t := ht₀_pos.trans ht
  have hlogt_ge : 3 + 2 * (p / t₀) ≤ Real.log t := by
    have h1 := Real.log_le_log ht₀_pos ht.le
    have h2 : Real.log t₀ = Real.log 32 + Real.log p - Real.log (Real.log p) := by
      dsimp only [t₀]
      rw [Real.log_mul (by norm_num) (div_ne_zero hp_pos.ne' hlogp_pos.ne'),
        Real.log_div hp_pos.ne' hlogp_pos.ne']; ring
    have h3 := log_le_half hlogp_pos
    have h4 : p / t₀ = Real.log p / 32 := by dsimp only [t₀]; field_simp [hp_pos.ne', hlogp_pos.ne']
    linarith [three_lt_log_32]
  have hpow_le : t ^ (p - 1) ≤ t₀ ^ (p - 1) * Real.exp ((p / t₀) * t) := by
    have hsplit : t ^ (p - 1) = t₀ ^ (p - 1) * (t / t₀) ^ (p - 1) := by
      rw [← Real.mul_rpow ht₀_pos.le (div_nonneg ht_pos.le ht₀_pos.le),
        mul_div_cancel₀ t ht₀_pos.ne']
    have hexp : (t / t₀) ^ (p - 1) ≤ Real.exp ((p / t₀) * t) := by
      refine (Real.rpow_le_rpow_of_exponent_le ((one_le_div ht₀_pos).mpr ht.le)
        (by linarith : p - 1 ≤ p)).trans ?_
      rw [Real.rpow_def_of_pos (div_pos ht_pos ht₀_pos)]
      refine Real.exp_le_exp.mpr ?_
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht_pos ht₀_pos)
      have : (t / t₀) * p = (p / t₀) * t := by ring
      nlinarith
    rw [hsplit]; exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht₀_pos.le _)
  calc t ^ (p - 1) * Real.exp (-(1 / 2) * t * (Real.log t - 1))
      ≤ t₀ ^ (p - 1) *
          (Real.exp ((p / t₀) * t) * Real.exp (-(1 / 2) * t * (Real.log t - 1))) := by
        rw [← mul_assoc]; gcongr
    _ ≤ t₀ ^ (p - 1) * Real.exp (-t) := by
        gcongr; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)

/-- Unified layer-cake tail-to-moment bound: any nonnegative random variable with Poissonian tail
`μ.real {t ≤ U} ≤ 2 * exp (-(1/2) * t * (log t - 1))` for all `t ≥ 1` has `L^p` norm at most
`64 * (p / log p)` for all `p ≥ 2`. -/
private lemma eLpNorm_le_of_poissonian_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (hU_nn : 0 ≤ᵐ[μ] U) (hU_meas : AEMeasurable U μ)
    (htail : ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | t ≤ U ω} ≤ 2 * Real.exp (-(1 / 2) * t * (Real.log t - 1))) :
    eLpNorm U (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (64 * (p / Real.log p)) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  set t₀ : ℝ := 32 * (p / Real.log p)
  have ht₀_ge : 1 ≤ t₀ := by
    have := two_lt_exp_one.le.trans (exp_one_le_div_log (p := p) (by linarith))
    dsimp only [t₀]; nlinarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hI1 : ENNReal.ofReal p *
      ∫⁻ t in Ioc (0 : ℝ) t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (t₀ ^ p) := by
    have hcalc : ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t₀ ^ p / p) := by
      have hint := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t₀)
        (r := p - 1) (by linarith)
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t₀)] fun t : ℝ ↦ t ^ (p - 1) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg ht.1.le (p - 1)
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
        ← intervalIntegral.integral_of_le ht₀_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < p - 1))]
      simp [Real.zero_rpow hp_pos.ne']
    calc ENNReal.ofReal p *
          ∫⁻ t in Ioc (0 : ℝ) t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioc (0 : ℝ) t₀, ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr; exact (mul_le_mul_of_nonneg_right prob_le_one bot_le).trans_eq (one_mul _)
      _ = ENNReal.ofReal (t₀ ^ p) := by
          rw [hcalc, ← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']
  have hI2 : ENNReal.ofReal p *
      ∫⁻ t in Ioi t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (t₀ ^ p) := by
    have hexp_int : ∫⁻ t in Ioi t₀, ENNReal.ofReal (Real.exp (-t)) =
        ENNReal.ofReal (Real.exp (-t₀)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi t₀)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi]
    have hstep : ∫⁻ t in Ioi t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-t₀)) := by
      calc ∫⁻ t in Ioi t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ∫⁻ t in Ioi t₀,
              ENNReal.ofReal (2 * t₀ ^ (p - 1)) * ENNReal.ofReal (Real.exp (-t)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
            have hmeas : μ {ω | t ≤ U ω} ≤
                ENNReal.ofReal (2 * Real.exp (-(1 / 2) * t * (Real.log t - 1))) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
              exact ENNReal.ofReal_le_ofReal (htail t (ht₀_ge.trans ht.le))
            calc μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1))
                ≤ ENNReal.ofReal (2 * (t ^ (p - 1) *
                    Real.exp (-(1 / 2) * t * (Real.log t - 1)))) := by
                  refine (mul_le_mul_of_nonneg_right hmeas bot_le).trans_eq ?_
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal (2 * (t₀ ^ (p - 1) * Real.exp (-t))) :=
                  ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (tail_integrand_le_exp_neg hp ht) (by norm_num))
              _ = ENNReal.ofReal (2 * t₀ ^ (p - 1)) * ENNReal.ofReal (Real.exp (-t)) := by
                  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-t₀)) := by
            rw [lintegral_const_mul _ (by fun_prop), hexp_int, ← ENNReal.ofReal_mul (by positivity)]
    have hsmall : 2 * p * t₀ ^ (p - 1) * Real.exp (-t₀) ≤ t₀ ^ p := by
      have hpow : t₀ ^ p = t₀ ^ (p - 1) * t₀ := by rw [← Real.rpow_add_one ht₀_pos.ne']; ring_nf
      have h2p : 2 * p = t₀ * (Real.log p / 16) := by
        dsimp only [t₀]; field_simp [hlogp_pos.ne']; ring
      have hlog_le_t₀ : Real.log p / 16 ≤ t₀ := by
        have hsq := log_sq_le_four_mul (by linarith : 1 ≤ p)
        dsimp only [t₀]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16),
          show 32 * (p / Real.log p) * 16 = 512 * p / Real.log p by ring,
          le_div_iff₀ hlogp_pos]; nlinarith
      have hcoeff : (Real.log p / 16) * Real.exp (-t₀) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos t₀)).mpr
          (hlog_le_t₀.trans (by linarith [Real.add_one_le_exp t₀]))
      rw [show 2 * p * t₀ ^ (p - 1) * Real.exp (-t₀) =
        t₀ ^ p * ((Real.log p / 16) * Real.exp (-t₀)) by rw [hpow, h2p]; ring]
      nlinarith [Real.rpow_nonneg ht₀_pos.le p]
    calc ENNReal.ofReal p * ∫⁻ t in Ioi t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ENNReal.ofReal (2 * t₀ ^ (p - 1) * Real.exp (-t₀)) := by gcongr
      _ = ENNReal.ofReal (2 * p * t₀ ^ (p - 1) * Real.exp (-t₀)) := by
          rw [← ENNReal.ofReal_mul hp_pos.le]; congr 1; ring
      _ ≤ ENNReal.ofReal (t₀ ^ p) := ENNReal.ofReal_le_ofReal hsmall
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ ≤ ENNReal.ofReal ((2 * t₀) ^ p) := by
    have h2pow : 2 * t₀ ^ p ≤ (2 * t₀) ^ p := by
      rw [Real.mul_rpow (by norm_num) ht₀_pos.le]
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 ≤ p)
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg ht₀_pos.le p)
    calc ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ
        = (ENNReal.ofReal p *
            ∫⁻ t in Ioc (0 : ℝ) t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1))) +
          (ENNReal.ofReal p *
            ∫⁻ t in Ioi t₀, μ {ω | t ≤ U ω} * ENNReal.ofReal (t ^ (p - 1))) := by
          rw [lintegral_rpow_eq_lintegral_meas_le_mul μ hU_nn hU_meas hp_pos,
            ← Ioc_union_Ioi_eq_Ioi ht₀_pos.le,
            lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), mul_add]
      _ ≤ ENNReal.ofReal (t₀ ^ p) + ENNReal.ofReal (t₀ ^ p) := add_le_add hI1 hI2
      _ ≤ ENNReal.ofReal ((2 * t₀) ^ p) := by
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg ht₀_pos.le p) (Real.rpow_nonneg ht₀_pos.le p),
            ← two_mul]; exact ENNReal.ofReal_le_ofReal h2pow
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hU_meas.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hcongr : (∫⁻ ω, ‖U ω‖ₑ ^ p ∂μ) = ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hU_nn] with ω hω
    rw [Real.eNorm_eq_ofReal hω, ENNReal.ofReal_rpow_of_nonneg hω hp_pos.le]
  rw [hcongr]
  calc (∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal ((2 * t₀) ^ p)) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal (64 * (p / Real.log p)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        dsimp only [t₀]; congr 1; ring

end TailToMoment

/-! ### Pythagorean `L²` identity and core (under standard Lean axioms) Rosenthal proof -/

section CoreRosenthal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma eLpNorm_sq_eq_ofReal_variance {f : Ω → ℝ}
    (hf : MemLp f 2 μ) (hmf : ∫ ω, f ω ∂μ = 0) :
    (eLpNorm f 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (variance f μ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
    variance_eq_integral hf.aemeasurable, hmf]
  simp only [sub_zero]
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1; norm_cast; exact sq_abs _

/-- **Pythagorean `L²` identity for independent centered sums**: if `(X i)` is mutually
independent on a probability space `(Ω, μ)` with `∫ X i = 0` and `X i ∈ L²(μ)` for `i ∈ s`, then
`eLpNorm (∑ i ∈ s, X i) 2 μ = (∑ i ∈ s, (eLpNorm (X i) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)`. -/
theorem iIndepFun.eLpNorm_sum_two_eq [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hL2 : ∀ i ∈ s, MemLp (X i) 2 μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ =
      (∑ i ∈ s, (eLpNorm (X i) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hsum_L2 : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ := memLp_finsetSum s hL2
  have hsum_mean : ∫ ω, (∑ i ∈ s, X i ω) ∂μ = 0 := by
    rw [integral_finsetSum s fun i hi ↦ (hL2 i hi).integrable one_le_two]
    exact Finset.sum_eq_zero hmean
  have hvar_sum : variance (fun ω ↦ ∑ i ∈ s, X i ω) μ = ∑ i ∈ s, variance (X i) μ := by
    rw [show (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i by ext; simp]
    exact IndepFun.variance_sum hL2 fun i _ j _ hij ↦ h_indep.indepFun hij
  have hsum_sq : (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ) ^ (2 : ℝ) =
      ∑ i ∈ s, (eLpNorm (X i) 2 μ) ^ (2 : ℝ) := by
    rw [eLpNorm_sq_eq_ofReal_variance hsum_L2 hsum_mean, hvar_sum,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ variance_nonneg _ _]
    exact Finset.sum_congr rfl fun i hi ↦
      (eLpNorm_sq_eq_ofReal_variance (hL2 i hi) (hmean i hi)).symm
  rw [← hsum_sq, ← ENNReal.rpow_mul]; norm_num

private lemma sum_integral_sq_le_one [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hL2 : ∀ i ∈ s, MemLp (X i) 2 μ) (hnorm : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ≤ 1) :
    ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ 1 := by
  have hsum_sq := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
  rw [h_indep.eLpNorm_sum_two_eq hmean hL2, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.one_rpow] at hsum_sq
  refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
    ENNReal.ofReal_one]
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hsum_sq
  rw [eLpNorm_sq_eq_ofReal_variance (hL2 i hi) (hmean i hi),
    variance_eq_integral (hL2 i hi).aemeasurable, hmean i hi]; simp

private lemma max_rosenthal_lt_top [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι} {p : ℝ}
    (hp : 2 ≤ p) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
      ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) < ⊤ := by
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  exact max_lt (memLp_finsetSum s fun i hi ↦ (hLp i hi).mono_exponent h2le).eLpNorm_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.sum_lt_top.mpr fun i hi ↦
      ENNReal.rpow_lt_top_of_nonneg hp_pos.le (hLp i hi).eLpNorm_lt_top.ne).ne)

private lemma eLpNorm_sum_eq_zero_of_max_eq_zero {X : ι → Ω → ℝ} {s : Finset ι} {p : ℝ}
    (hM0 : max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
      ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) = 0) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ = 0 := by
  have h2 : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ = 0 :=
    le_antisymm ((le_max_left _ _).trans hM0.le) bot_le
  rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h2), eLpNorm_zero]

private lemma eLpNorm_bounded_truncation_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ)
    (hL2_sum : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ ≤ 1) :
    let Y : ι → Ω → ℝ := fun i ω ↦
      (if |X i ω| ≤ 1 then X i ω else 0) - ∫ ω', (if |X i ω'| ≤ 1 then X i ω' else 0) ∂μ
    eLpNorm (fun ω ↦ ∑ i ∈ s, Y i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (64 * (p / Real.log p)) := by
  intro Y
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ :=
    fun i hi ↦ (hLp i hi).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hvX := sum_integral_sq_le_one h_indep hmean hL2 hL2_sum
  let T : ι → Ω → ℝ := fun i ω ↦ if |X i ω| ≤ 1 then X i ω else 0
  have hT_m : Measurable (fun x : ℝ ↦ if |x| ≤ 1 then x else 0) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_id measurable_const
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ (if |x| ≤ 1 then x else 0) - ∫ ω', T i ω' ∂μ)
      fun _ ↦ hT_m.sub measurable_const
  have hT_ae : ∀ i ∈ s, AEMeasurable (T i) μ :=
    fun i hi ↦ hT_m.comp_aemeasurable (hL2 i hi).aemeasurable
  have hT_bdd : ∀ i ∈ s, ∀ ω, |T i ω| ≤ 1 := fun i _ ω ↦ by
    dsimp only [T]; split_ifs with h <;> [exact h; simp]
  have hT_int : ∀ i ∈ s, Integrable (T i) μ := fun i hi ↦
    Integrable.of_bound (hT_ae i hi).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa using hT_bdd i hi ω)
  have hY_ae : ∀ i ∈ s, AEMeasurable (Y i) μ := fun i hi ↦ (hT_ae i hi).sub aemeasurable_const
  have hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0 := fun i hi ↦ by
    dsimp only [Y]
    rw [integral_sub (hT_int i hi) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, |Y i ω| ≤ 2 := fun i hi ↦ Eventually.of_forall fun ω ↦ by
    have hc : |∫ ω', T i ω' ∂μ| ≤ 1 := abs_integral_le_integral_abs.trans <|
      (integral_mono (hT_int i hi).abs (integrable_const 1) (hT_bdd i hi)).trans_eq (by simp)
    dsimp only [Y]; linarith [abs_sub (T i ω) (∫ ω', T i ω' ∂μ), hT_bdd i hi ω]
  have hY_L2 : ∀ i ∈ s, MemLp (Y i) 2 μ := fun i hi ↦
    MemLp.of_bound (hY_ae i hi).aestronglyMeasurable 2 (by simpa using hY_bdd i hi)
  have hY_var_le : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ 1 := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hvX
    have hT_L2 : MemLp (T i) 2 μ := MemLp.of_bound (hT_ae i hi).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa using hT_bdd i hi ω)
    set c : ℝ := ∫ ω', T i ω' ∂μ
    have h1 : Integrable (fun ω ↦ T i ω ^ 2 - 2 * c * T i ω) μ :=
      hT_L2.integrable_sq.sub ((hT_int i hi).const_mul (2 * c))
    have hexp : ∫ ω, Y i ω ^ 2 ∂μ = ∫ ω, T i ω ^ 2 ∂μ - c ^ 2 := by
      rw [show (fun ω ↦ Y i ω ^ 2) = fun ω ↦ (T i ω ^ 2 - 2 * c * T i ω) + c ^ 2 by
        ext ω; dsimp only [Y, T, c]; ring, integral_add h1 (integrable_const _),
        integral_sub hT_L2.integrable_sq ((hT_int i hi).const_mul (2 * c)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [c]; ring
    have hT2_le : ∫ ω, T i ω ^ 2 ∂μ ≤ ∫ ω, X i ω ^ 2 ∂μ :=
      integral_mono hT_L2.integrable_sq (hL2 i hi).integrable_sq fun ω ↦ by
        dsimp only [T]; split_ifs <;> [exact le_rfl; simpa using sq_nonneg (X i ω)]
    linarith [sq_nonneg c]
  have hS_ae : AEMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) μ := Finset.aemeasurable_fun_sum s hY_ae
  have htail : ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | t ≤ |∑ i ∈ s, Y i ω|} ≤ 2 * Real.exp (-(1 / 2) * t * (Real.log t - 1)) := by
    intro t ht
    set v : ℝ := ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ
    rcases (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt
      with hv0 | hv_pos
    · have hup := hY_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hY_L2 hv0.symm
        (by linarith : 0 < t)
      have hneg : iIndepFun (fun i ω ↦ -Y i ω) μ :=
        hY_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      have hlo := hneg.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun i hi ↦ (hY_L2 i hi).neg) (by simpa [neg_sq] using hv0.symm) (by linarith : 0 < t)
      simp only [Finset.sum_neg_distrib] at hlo
      exact (TauCeti.measureReal_le_abs_le_add.trans_eq (by rw [hup, hlo, add_zero])).trans
        (by positivity)
    · have hben := hY_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hY_ae hY_mean
        hY_bdd (by norm_num : (0 : ℝ) < 2) hv_pos (by linarith : 0 ≤ t)
      have hrate1 := bennettRate_le_mul_bennettRate_div hv_pos hY_var_le (by linarith : 0 ≤ 2 * t)
      have hrate2 : 2 * t * (Real.log t - 1) ≤ bennettRate (2 * t) := by
        rw [bennettRate_def]
        have hlog_le := Real.log_le_log (by linarith : 0 < t) (by linarith : t ≤ 1 + 2 * t)
        have hmul : 2 * t * Real.log t ≤ (1 + 2 * t) * Real.log (1 + 2 * t) :=
          (mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans
            (mul_le_mul_of_nonneg_right (by linarith) ((Real.log_nonneg ht).trans hlog_le))
        linarith
      refine hben.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [show -(v / 2 ^ 2) * bennettRate (2 * t / v) = -(1 / 4) * (v * bennettRate (2 * t / v)) by
        ring]; linarith
  rw [eLpNorm_congr_norm_ae hS_ae.aestronglyMeasurable hS_ae.norm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simp)]
  exact eLpNorm_le_of_poissonian_tail hp (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hS_ae.norm htail

private lemma eLpNorm_bernoulli_sum_le [IsProbabilityMeasure μ] {I : ι → Ω → ℝ}
    {t : Finset ι} {p : ℝ} (hp : 2 ≤ p) (hI_indep : iIndepFun I μ)
    (hI_meas : ∀ j ∈ t, AEMeasurable (I j) μ) (hI_val : ∀ j ∈ t, ∀ ω, I j ω = 0 ∨ I j ω = 1)
    (hsum_le : ∑ j ∈ t, ∫ ω, I j ω ∂μ ≤ 1) :
    eLpNorm (fun ω ↦ ∑ j ∈ t, I j ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (64 * (p / Real.log p)) := by
  have hI_nn : ∀ j ∈ t, ∀ ω, 0 ≤ I j ω := fun j hj ω ↦ by
    rcases hI_val j hj ω with h | h <;> linarith
  have hI_le1 : ∀ j ∈ t, ∀ ω, I j ω ≤ 1 := fun j hj ω ↦ by
    rcases hI_val j hj ω with h | h <;> linarith
  have hI_int : ∀ j ∈ t, Integrable (I j) μ := fun j hj ↦
    Integrable.of_bound (hI_meas j hj).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hI_nn j hj ω)]; exact hI_le1 j hj ω)
  have hN_meas : AEMeasurable (fun ω ↦ ∑ j ∈ t, I j ω) μ := Finset.aemeasurable_fun_sum t hI_meas
  refine eLpNorm_le_of_poissonian_tail hp
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun j hj ↦ hI_nn j hj ω) hN_meas fun u hu ↦ ?_
  set lam : ℝ := Real.log u
  have hlam : 0 ≤ lam := Real.log_nonneg hu
  have hN_bdd : ∀ᵐ ω ∂μ, ∑ j ∈ t, I j ω ≤ t.card := Eventually.of_forall fun ω ↦ by
    simpa using Finset.sum_le_card_nsmul t (fun j ↦ I j ω) (1 : ℝ) fun j hj ↦ hI_le1 j hj ω
  have hchernoff := measure_ge_le_exp_mul_mgf u hlam
    (integrable_exp_mul_of_le lam (t.card : ℝ) hlam hN_meas hN_bdd)
  have hmgf_sum : mgf (fun ω ↦ ∑ j ∈ t, I j ω) μ lam ≤ Real.exp (Real.exp lam - 1) := by
    rw [hI_indep.mgf_sum_of_aemeasurable hI_meas]
    calc ∏ j ∈ t, mgf (I j) μ lam
        ≤ ∏ j ∈ t, Real.exp ((Real.exp lam - 1) * ∫ ω, I j ω ∂μ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j hj ↦ by
            have hpt : (fun ω ↦ Real.exp (lam * I j ω)) =
                fun ω ↦ 1 + (Real.exp lam - 1) * I j ω := by
              ext ω; rcases hI_val j hj ω with h | h <;> simp [h]
            rw [mgf, hpt, integral_add (integrable_const 1) ((hI_int j hj).const_mul _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
            linarith [Real.add_one_le_exp ((Real.exp lam - 1) * ∫ ω, I j ω ∂μ)]
      _ = Real.exp ((Real.exp lam - 1) * ∑ j ∈ t, ∫ ω, I j ω ∂μ) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (Real.exp lam - 1) := by
          have : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
          exact Real.exp_le_exp.mpr (by nlinarith)
  have hrate_cmp : (1 / 2) * u * (Real.log u - 1) ≤ u * Real.log u - u + 1 := by
    have hbr := bennettRate_nonneg (u := u - 1) (by linarith)
    rw [bennettRate_def, show 1 + (u - 1) = u by ring] at hbr; linarith
  have hbound1 : Real.exp (-lam * u) * Real.exp (Real.exp lam - 1) =
      Real.exp (-(u * Real.log u - u + 1)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [lam]; rw [Real.exp_log (by linarith)]; ring
  calc μ.real {ω | u ≤ ∑ j ∈ t, I j ω}
      ≤ Real.exp (-(u * Real.log u - u + 1)) :=
        (hchernoff.trans (mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le)).trans_eq hbound1
    _ ≤ Real.exp (-(1 / 2) * u * (Real.log u - 1)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 2 * Real.exp (-(1 / 2) * u * (Real.log u - 1)) := by
        linarith [Real.exp_pos (-(1 / 2) * u * (Real.log u - 1))]

private lemma lintegral_one_add_bernoulli_rpow_le [IsProbabilityMeasure μ] {I : ι → Ω → ℝ}
    {t : Finset ι} {p : ℝ} (hp : 2 ≤ p) (hI_indep : iIndepFun I μ)
    (hI_meas : ∀ j ∈ t, AEMeasurable (I j) μ) (hI_val : ∀ j ∈ t, ∀ ω, I j ω = 0 ∨ I j ω = 1)
    (hsum_le : ∑ j ∈ t, ∫ ω, I j ω ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ t, I j ω) ^ (p - 1)) ∂μ ≤
      ENNReal.ofReal ((65 * (p / Real.log p)) ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have h1le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  have hratio_ge1 : 1 ≤ p / Real.log p :=
    (by linarith [two_lt_exp_one] : (1 : ℝ) ≤ Real.exp 1).trans (exp_one_le_div_log (by linarith))
  let N : Ω → ℝ := fun ω ↦ ∑ j ∈ t, I j ω
  have hN_ae : AEMeasurable N μ := Finset.aemeasurable_fun_sum t hI_meas
  have hN_Lp := eLpNorm_bernoulli_sum_le hp hI_indep hI_meas hI_val hsum_le
  have h1N_Lp : eLpNorm (fun ω ↦ 1 + N ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (65 * (p / Real.log p)) := by
    have h1norm : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal p) μ = 1 := by
      rw [eLpNorm_const (1 : ℝ) hp0 (NeZero.ne μ)]; simp
    calc eLpNorm (fun ω ↦ 1 + N ω) (ENNReal.ofReal p) μ
        ≤ eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal p) μ +
            eLpNorm N (ENNReal.ofReal p) μ := eLpNorm_add_le h1le_p
      _ ≤ ENNReal.ofReal (1 + 64 * (p / Real.log p)) := by
          rw [h1norm, ← ENNReal.ofReal_one, ENNReal.ofReal_add zero_le_one (by positivity)]
          gcongr
      _ ≤ ENNReal.ofReal (65 * (p / Real.log p)) := ENNReal.ofReal_le_ofReal (by linarith)
  have h1N_aesm : AEStronglyMeasurable (fun ω ↦ 1 + N ω) μ :=
    aestronglyMeasurable_const.add hN_ae.aestronglyMeasurable
  have h1N_pow := ENNReal.rpow_le_rpow h1N_Lp hp_pos.le
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top h1N_aesm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at h1N_pow
  refine (lintegral_mono fun ω ↦ ?_).trans h1N_pow
  have hN_nn : 0 ≤ N ω := Finset.sum_nonneg fun j hj ↦ by
    rcases hI_val j hj ω with h | h <;> linarith
  have hge1 : 1 ≤ 1 + N ω := by linarith
  rw [Real.eNorm_eq_ofReal (by linarith), ENNReal.ofReal_rpow_of_nonneg (by linarith) hp_pos.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))

private lemma eLpNorm_heavy_abs_sum_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ)
    (hLp_sum : (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤ 1) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, if 1 < |X i ω| then |X i ω| else 0) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (65 * (p / Real.log p)) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hsum_rpow_le : ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ p) ∂μ ≤ 1 := by
    have hpow := ENNReal.rpow_le_rpow hLp_sum hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hpow
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top (hLp i hi).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    exact lintegral_mono fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  let V : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then |X i ω| else 0
  let I : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then 1 else 0
  have hset_m : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const measurable_norm
  have hV_m : Measurable (fun x : ℝ ↦ if 1 < |x| then |x| else 0) :=
    Measurable.ite hset_m measurable_norm measurable_const
  have hI_m : Measurable (fun x : ℝ ↦ if 1 < |x| then (1 : ℝ) else 0) :=
    Measurable.ite hset_m measurable_const measurable_const
  have hV_ae : ∀ i ∈ s, AEMeasurable (V i) μ :=
    fun i hi ↦ hV_m.comp_aemeasurable (hLp i hi).aemeasurable
  have hI_ae : ∀ i ∈ s, AEMeasurable (I i) μ :=
    fun i hi ↦ hI_m.comp_aemeasurable (hLp i hi).aemeasurable
  have hI_nn : ∀ j ω, 0 ≤ I j ω := fun j ω ↦ by dsimp only [I]; split_ifs <;> norm_num
  have hV_nn : ∀ j ω, 0 ≤ V j ω := fun j ω ↦ by dsimp only [V]; split_ifs <;> positivity
  have hI_indep : iIndepFun I μ := h_indep.comp (fun _ x ↦ if 1 < |x| then 1 else 0) fun _ ↦ hI_m
  have hI_int_sum : ∑ j ∈ s, ∫ ω, I j ω ∂μ ≤ 1 := by
    have hI_int : ∀ j ∈ s, Integrable (I j) μ := fun j hj ↦
      Integrable.of_bound (hI_ae j hj).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by dsimp only [I]; split_ifs <;> norm_num)
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg (hI_nn j), ENNReal.ofReal_one]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hsum_rpow_le
    rw [ofReal_integral_eq_lintegral_ofReal (hI_int j hj) (Eventually.of_forall (hI_nn j))]
    refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
    dsimp only [I]; split_ifs with h
    · exact Real.one_le_rpow h.le hp_pos.le
    · exact Real.rpow_nonneg (abs_nonneg _) p
  have hN_moment : ∀ i ∈ s,
      ∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ ≤
        ENNReal.ofReal ((65 * (p / Real.log p)) ^ p) := fun i _ ↦
    lintegral_one_add_bernoulli_rpow_le hp hI_indep
      (fun j hj ↦ hI_ae j (Finset.mem_of_mem_erase hj))
      (fun j _ ω ↦ by dsimp only [I]; split_ifs <;> simp)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i s)
        fun j _ _ ↦ integral_nonneg (hI_nn j)).trans hI_int_sum)
  have hφ1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const p)
  have hφ2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((1 + y) ^ (p - 1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_id).pow_const (p - 1))
  have hV_lint : ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ ≤
      ENNReal.ofReal ((65 * (p / Real.log p)) ^ p) := by
    have hpt : ∀ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ≤
        ∑ i ∈ s, ENNReal.ofReal (V i ω ^ p) *
          ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) := fun ω ↦ by
      have hineq := rpow_sum_le_sum_rpow_mul_one_add_card s (fun i ↦ V i ω) (p := p)
        (by linarith) fun i _ ↦ hV_nn i ω
      have hI_eq : ∀ j, (if 0 < V j ω then (1 : ℝ) else 0) = I j ω := fun j ↦ by
        by_cases h : 1 < |X j ω| <;> simp [V, I, h, lt_trans zero_lt_one]
      simp only [hI_eq] at hineq
      refine (ENNReal.ofReal_le_ofReal hineq).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hV_nn i ω) p)
        (Real.rpow_nonneg
          (by have hnn : 0 ≤ ∑ j ∈ s.erase i, I j ω := Finset.sum_nonneg fun j _ ↦ hI_nn j ω
              linarith) (p - 1))]
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (hV_nn i ω) p)
    have hindep_term : ∀ i ∈ s,
        ∫⁻ ω, ENNReal.ofReal (V i ω ^ p) *
            ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ =
          (∫⁻ ω, ENNReal.ofReal (V i ω ^ p) ∂μ) *
            (∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ) := fun i hi ↦ by
      let g : s → ℝ → ℝ := fun j x ↦
        if j.val = i then (if 1 < |x| then |x| else 0) else (if 1 < |x| then 1 else 0)
      have hg_m : ∀ j : s, Measurable (g j) := fun j ↦ by
        dsimp only [g]; split_ifs <;> [exact hV_m; exact hI_m]
      have hg_ae : ∀ j : s, AEMeasurable (g j ∘ X j.val) μ :=
        fun j ↦ (hg_m j).comp_aemeasurable (hLp j.val j.property).aemeasurable
      have hind_raw := ((h_indep.precomp Subtype.val_injective).comp g
        hg_m).indepFun_finsetSum_of_notMem₀ hg_ae (Finset.notMem_erase (⟨i, hi⟩ : s) Finset.univ)
      have hsum_eq : (∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : s), g j ∘ X j.val) =
          fun ω ↦ ∑ j ∈ s.erase i, I j ω := by
        ext ω; simp only [Finset.sum_apply, Function.comp_apply]
        refine Finset.sum_nbij Subtype.val
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.property⟩)
          (fun _ _ _ _ hab ↦ Subtype.ext hab)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).2⟩,
            by simp [Subtype.ext_iff, (Finset.mem_erase.mp hj).1], rfl⟩)
          (fun j hj ↦ by
            have hne : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            simp [g, I, hne])
      have hV_eq : g ⟨i, hi⟩ ∘ X (⟨i, hi⟩ : s).val = V i := by ext ω; simp [g, V]
      rw [hsum_eq, hV_eq] at hind_raw
      exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
        (hφ1.comp_aemeasurable (hV_ae i hi))
        (hφ2.comp_aemeasurable (Finset.aemeasurable_fun_sum (s.erase i)
          fun j hj ↦ hI_ae j (Finset.mem_of_mem_erase hj)))
        (hind_raw.symm.comp hφ1 hφ2)
    calc ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ
        ≤ ∫⁻ ω, ∑ i ∈ s, ENNReal.ofReal (V i ω ^ p) *
            ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ := lintegral_mono hpt
      _ = ∑ i ∈ s, (∫⁻ ω, ENNReal.ofReal (V i ω ^ p) ∂μ) *
            (∫⁻ ω, ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1)) ∂μ) := by
          rw [lintegral_finsetSum' s (f := fun i ω ↦ ENNReal.ofReal (V i ω ^ p) *
              ENNReal.ofReal ((1 + ∑ j ∈ s.erase i, I j ω) ^ (p - 1))) fun i hi ↦
            (hφ1.comp_aemeasurable (hV_ae i hi)).mul
              (hφ2.comp_aemeasurable (Finset.aemeasurable_fun_sum (s.erase i)
                fun j hj ↦ hI_ae j (Finset.mem_of_mem_erase hj)))]
          exact Finset.sum_congr rfl hindep_term
      _ ≤ (∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ p) ∂μ) *
            ENNReal.ofReal ((65 * (p / Real.log p)) ^ p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul' ?_ (hN_moment i hi)
          refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
          dsimp only [V]; split_ifs
          · exact le_rfl
          · rw [Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (abs_nonneg _) p
      _ ≤ ENNReal.ofReal ((65 * (p / Real.log p)) ^ p) := by
          calc _ ≤ 1 * ENNReal.ofReal ((65 * (p / Real.log p)) ^ p) := by gcongr
            _ = _ := one_mul _
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top
      (Finset.aemeasurable_fun_sum s hV_ae).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hcongr : (∫⁻ ω, ‖∑ i ∈ s, V i ω‖ₑ ^ p ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ := lintegral_congr fun ω ↦ by
    have hnn : 0 ≤ ∑ i ∈ s, V i ω := Finset.sum_nonneg fun i _ ↦ hV_nn i ω
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le]
  rw [hcongr]
  calc (∫⁻ ω, ENNReal.ofReal ((∑ i ∈ s, V i ω) ^ p) ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal ((65 * (p / Real.log p)) ^ p)) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal (65 * (p / Real.log p)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma eLpNorm_heavy_truncation_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ)
    (hLp_sum : (∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤ 1) :
    let Z : ι → Ω → ℝ := fun i ω ↦
      (if 1 < |X i ω| then X i ω else 0) - ∫ ω', (if 1 < |X i ω'| then X i ω' else 0) ∂μ
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (130 * (p / Real.log p)) := by
  intro Z
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have h1le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  let W : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then X i ω else 0
  let V : ι → Ω → ℝ := fun i ω ↦ if 1 < |X i ω| then |X i ω| else 0
  have hset_m : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const measurable_norm
  have hW_ae : ∀ i ∈ s, AEMeasurable (W i) μ := fun i hi ↦
    (Measurable.ite hset_m measurable_id measurable_const).comp_aemeasurable (hLp i hi).aemeasurable
  have hV_ae : ∀ i ∈ s, AEMeasurable (V i) μ := fun i hi ↦
    (Measurable.ite hset_m measurable_norm measurable_const).comp_aemeasurable
      (hLp i hi).aemeasurable
  have hW_int : ∀ i ∈ s, Integrable (W i) μ := fun i hi ↦
    ((hLp i hi).integrable h1le_p).mono (hW_ae i hi).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [W]; split_ifs <;> simp)
  have hV_int : ∀ i ∈ s, Integrable (V i) μ := fun i hi ↦ (hW_int i hi).abs.congr
    (Eventually.of_forall fun ω ↦ by dsimp only [W, V]; split_ifs <;> simp)
  have hV_bound := eLpNorm_heavy_abs_sum_le hp h_indep hLp hLp_sum
  set c : ℝ := ∑ i ∈ s, ∫ ω', W i ω' ∂μ
  have hZ_sum_eq : (fun ω ↦ ∑ i ∈ s, Z i ω) = (fun ω ↦ ∑ i ∈ s, W i ω) + fun _ ↦ -c := by
    ext ω; simp only [Z, W, c, Pi.add_apply, Finset.sum_sub_distrib]; ring
  have hW_le_V : eLpNorm (fun ω ↦ ∑ i ∈ s, W i ω) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ s, V i ω) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_real (Finset.aemeasurable_fun_sum s hW_ae).aestronglyMeasurable fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by dsimp only [W, V]; split_ifs <;> simp)
  have hc_le_V : eLpNorm (fun _ : Ω ↦ -c) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ s, V i ω) (ENNReal.ofReal p) μ := by
    have habs_c : |c| ≤ ∫ ω, (∑ i ∈ s, V i ω) ∂μ := by
      rw [integral_finsetSum s hV_int]
      calc |∑ i ∈ s, ∫ ω', W i ω' ∂μ| ≤ ∑ i ∈ s, ∫ ω', |W i ω'| ∂μ :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs)
        _ = ∑ i ∈ s, ∫ ω', V i ω' ∂μ := Finset.sum_congr rfl fun i _ ↦
            integral_congr_ae (Eventually.of_forall fun ω' ↦ by
              dsimp only [W, V]; split_ifs <;> simp)
    have hV_sum_nn : 0 ≤ᵐ[μ] fun ω ↦ ∑ i ∈ s, V i ω :=
      Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦ by
        dsimp only [V]; split_ifs <;> positivity
    calc eLpNorm (fun _ : Ω ↦ -c) (ENNReal.ofReal p) μ = ENNReal.ofReal |c| := by
          rw [eLpNorm_const (-c) hp0 (NeZero.ne μ)]; simp [Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (∫ ω, (∑ i ∈ s, V i ω) ∂μ) := ENNReal.ofReal_le_ofReal habs_c
      _ = ∫⁻ ω, ‖∑ i ∈ s, V i ω‖ₑ ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum s hV_int) hV_sum_nn]
          exact lintegral_congr_ae (hV_sum_nn.mono fun _ hω ↦ (Real.eNorm_eq_ofReal hω).symm)
      _ = eLpNorm (fun ω ↦ ∑ i ∈ s, V i ω) 1 μ := by
          rw [eLpNorm_one_eq_lintegral_eNorm
            (Finset.aemeasurable_fun_sum s hV_ae).aestronglyMeasurable]
      _ ≤ eLpNorm (fun ω ↦ ∑ i ∈ s, V i ω) (ENNReal.ofReal p) μ :=
          eLpNorm_le_eLpNorm_of_exponent_le h1le_p
  calc eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) (ENNReal.ofReal p) μ
      ≤ eLpNorm (fun ω ↦ ∑ i ∈ s, W i ω) (ENNReal.ofReal p) μ +
          eLpNorm (fun _ ↦ -c) (ENNReal.ofReal p) μ := hZ_sum_eq ▸ eLpNorm_add_le h1le_p
    _ ≤ ENNReal.ofReal (65 * (p / Real.log p)) + ENNReal.ofReal (65 * (p / Real.log p)) :=
        add_le_add (hW_le_V.trans hV_bound) (hc_le_V.trans hV_bound)
    _ = ENNReal.ofReal (130 * (p / Real.log p)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- **Explicit (under standard Lean axioms) Rosenthal inequality for all real `p ≥ 2`**: for any
finite family of
mutually independent centered `L^p` random variables on a probability space `(Ω, μ)`,
`‖∑ i ∈ s, X i‖_p ≤ 600 * (p / (e * log p)) *
  max ‖∑ i ∈ s, X i‖_2 ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_sum_le_explicit_rosenthal [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
            ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have h1le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  set M : ℝ≥0∞ := max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
    ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p))
  have hM_lt_top : M < ⊤ := max_rosenthal_lt_top hp hLp
  by_cases hM0 : M = 0
  · rw [eLpNorm_sum_eq_zero_of_max_eq_zero hM0]; exact bot_le
  · set c : ℝ := M.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hM0 hM_lt_top.ne
    have hM_eq : M = ENNReal.ofReal c := (ENNReal.ofReal_toReal hM_lt_top.ne).symm
    let X' : ι → Ω → ℝ := fun i ω ↦ c⁻¹ * X i ω
    have hX'_indep : iIndepFun X' μ :=
      h_indep.comp (fun _ x ↦ c⁻¹ * x) fun _ ↦ measurable_const.mul measurable_id
    have hX'_mean : ∀ i ∈ s, ∫ ω, X' i ω ∂μ = 0 := fun i hi ↦ by
      dsimp only [X']; rw [integral_const_mul, hmean i hi, mul_zero]
    have hX'_Lp : ∀ i ∈ s, MemLp (X' i) (ENNReal.ofReal p) μ := fun i hi ↦ (hLp i hi).const_mul c⁻¹
    have hinv_M : ENNReal.ofReal c⁻¹ * M = 1 := by
      rw [hM_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one]
    have hX'_L2 : eLpNorm (fun ω ↦ ∑ i ∈ s, X' i ω) 2 μ ≤ 1 := by
      rw [show (fun ω ↦ ∑ i ∈ s, X' i ω) = c⁻¹ • fun ω ↦ ∑ i ∈ s, X i ω by
        ext ω; simp [X', Finset.mul_sum], eLpNorm_const_smul,
        Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) bot_le).trans_eq hinv_M
    have hX'_Lp_sum : (∑ i ∈ s, (eLpNorm (X' i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) ≤ 1 := by
      have hterm : ∀ i ∈ s, (eLpNorm (X' i) (ENNReal.ofReal p) μ) ^ p =
          ENNReal.ofReal c⁻¹ ^ p * (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p := fun i _ ↦ by
        rw [show X' i = c⁻¹ • X i from rfl, eLpNorm_const_smul,
          Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le), ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) bot_le).trans_eq hinv_M
    let Y : ι → Ω → ℝ := fun i ω ↦
      (if |X' i ω| ≤ 1 then X' i ω else 0) - ∫ ω', (if |X' i ω'| ≤ 1 then X' i ω' else 0) ∂μ
    let Z : ι → Ω → ℝ := fun i ω ↦
      (if 1 < |X' i ω| then X' i ω else 0) - ∫ ω', (if 1 < |X' i ω'| then X' i ω' else 0) ∂μ
    have hsplit : (fun ω ↦ ∑ i ∈ s, X' i ω) =
        (fun ω ↦ ∑ i ∈ s, Y i ω) + fun ω ↦ ∑ i ∈ s, Z i ω := by
      ext ω; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpt : ∀ ω', (if |X' i ω'| ≤ 1 then X' i ω' else 0) +
          (if 1 < |X' i ω'| then X' i ω' else 0) = X' i ω' := fun ω' ↦ by
        by_cases h : |X' i ω'| ≤ 1 <;> [simp [h, not_lt.mpr h]; simp [h, lt_of_not_ge h]]
      have hT_int : Integrable (fun ω' ↦ if |X' i ω'| ≤ 1 then X' i ω' else 0) μ :=
        ((hX'_Lp i hi).integrable h1le_p).mono
          ((Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
            measurable_const).comp_aemeasurable (hX'_Lp i hi).aemeasurable).aestronglyMeasurable
          (Eventually.of_forall fun ω' ↦ by split_ifs <;> simp)
      have hW_int : Integrable (fun ω' ↦ if 1 < |X' i ω'| then X' i ω' else 0) μ :=
        ((hX'_Lp i hi).integrable h1le_p).mono
          ((Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id
            measurable_const).comp_aemeasurable (hX'_Lp i hi).aemeasurable).aestronglyMeasurable
          (Eventually.of_forall fun ω' ↦ by split_ifs <;> simp)
      have hint_sum : (∫ ω', (if |X' i ω'| ≤ 1 then X' i ω' else 0) ∂μ) +
          (∫ ω', (if 1 < |X' i ω'| then X' i ω' else 0) ∂μ) = 0 := by
        rw [← integral_add hT_int hW_int]; simpa only [hpt] using hX'_mean i hi
      dsimp only [Y, Z]; linarith [hpt ω]
    have hconst : 194 * (p / Real.log p) ≤ rosenthalExplicitConst * rosenthalOrderScale p := by
      rw [rosenthalExplicitConst_def, rosenthalOrderScale_def,
        show 600 * (p / (Real.exp 1 * Real.log p)) =
          (600 / Real.exp 1) * (p / Real.log p) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [exp_one_lt_three]
    have hX'_bound : eLpNorm (fun ω ↦ ∑ i ∈ s, X' i ω) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) := by
      calc eLpNorm (fun ω ↦ ∑ i ∈ s, X' i ω) (ENNReal.ofReal p) μ
          ≤ eLpNorm (fun ω ↦ ∑ i ∈ s, Y i ω) (ENNReal.ofReal p) μ +
              eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) (ENNReal.ofReal p) μ :=
            hsplit ▸ eLpNorm_add_le h1le_p
        _ ≤ ENNReal.ofReal (64 * (p / Real.log p)) + ENNReal.ofReal (130 * (p / Real.log p)) :=
            add_le_add (eLpNorm_bounded_truncation_le hp hX'_indep hX'_mean hX'_Lp hX'_L2)
              (eLpNorm_heavy_truncation_le hp hX'_indep hX'_Lp hX'_Lp_sum)
        _ = ENNReal.ofReal (194 * (p / Real.log p)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) :=
            ENNReal.ofReal_le_ofReal hconst
    rw [show (fun ω ↦ ∑ i ∈ s, X i ω) = c • fun ω ↦ ∑ i ∈ s, X' i ω by
        ext ω; simp [X', Finset.mul_sum, mul_inv_cancel_left₀ hc_pos.ne'],
      eLpNorm_const_smul, Real.eNorm_eq_ofReal hc_pos.le, ← hM_eq, mul_comm]
    gcongr

end CoreRosenthal

/-! ### Exact constant transfer, finiteness, evaluations, and corollaries -/

section ExactConstants

/-- **Universe-polymorphic Rosenthal inequality with the exact constant `rosenthalConst p`**:
for any probability space `(Ω, μ)`, any `p ≥ 2`, and any finite mutually independent centered
`L^p` family `(X i)_{i ∈ s}`, the `L^p` norm of the sum is bounded by `rosenthalConst p` times
`max ‖∑ i ∈ s, X i‖_2 ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_sum_le_rosenthalConst {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι} {p : ℝ}
    (hp : 2 ≤ p) (h_indep : iIndepFun X μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ ≤
      rosenthalConst p *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
            ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) := by
  set M : ℝ≥0∞ := max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
    ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p))
  have hM_lt_top : M < ⊤ := max_rosenthal_lt_top hp hLp
  by_cases hM0 : M = 0
  · rw [eLpNorm_sum_eq_zero_of_max_eq_zero hM0]; exact bot_le
  · let e : Fin s.card ≃ s := s.equivFin.symm
    let Y : Fin s.card → Ω → ℝ := fun k ↦ X (e k).val
    let ν : Fin s.card → Measure ℝ := fun k ↦ μ.map (Y k)
    have hY_ae : ∀ k, AEMeasurable (Y k) μ := fun k ↦ (hLp (e k).val (e k).property).aemeasurable
    have hν_prob : ∀ k, IsProbabilityMeasure (ν k) :=
      fun k ↦ (Measure.isProbabilityMeasure_map_iff (hY_ae k)).mpr inferInstance
    have hν_mean : ∀ k, ∫ x, x ∂(ν k) = 0 := fun k ↦ by
      change ∫ x, id x ∂(μ.map (Y k)) = 0
      rw [integral_map (hY_ae k) aestronglyMeasurable_id]; exact hmean (e k).val (e k).property
    have hν_eLp : ∀ k, eLpNorm id (ENNReal.ofReal p) (ν k) =
        eLpNorm (Y k) (ENNReal.ofReal p) μ :=
      fun k ↦ eLpNorm_map_measure aestronglyMeasurable_id (hY_ae k)
    have hν_Lp : ∀ k, MemLp id (ENNReal.ofReal p) (ν k) := fun k ↦ by
      rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (by linarith)), hν_eLp k]
      exact (hLp (e k).val (e k).property).eLpNorm_lt_top
    have hpi_eq : μ.map (fun ω k ↦ Y k ω) = Measure.pi ν :=
      (h_indep.precomp (Subtype.val_injective.comp e.injective)).map_fun_eq_pi_map hY_ae
    have hsum_eLp : ∀ q : ℝ≥0∞,
        eLpNorm (fun x : Fin s.card → ℝ ↦ ∑ k, x k) q (Measure.pi ν) =
          eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) q μ := fun q ↦ by
      rw [← hpi_eq, eLpNorm_map_measure
        (by fun_prop : Continuous fun x : Fin s.card → ℝ ↦ ∑ k, x k).aestronglyMeasurable
        (AEMeasurable.of_eval hY_ae)]
      exact eLpNorm_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [← Finset.sum_attach s fun i ↦ X i ω]
        exact Fintype.sum_equiv e (fun k ↦ Y k ω) (fun x ↦ X x.val ω) fun _ ↦ rfl)
    have hsum_rpow : ∑ k : Fin s.card, (eLpNorm id (ENNReal.ofReal p) (ν k)) ^ p =
        ∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p := by
      simp_rw [hν_eLp]
      rw [← Finset.sum_attach s fun i ↦ (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hdiv_le : eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ / M ≤
        rosenthalConst p := by
      rw [rosenthalConst_def]
      refine le_trans ?_ (le_iSup_of_le s.card (le_iSup_of_le ν
        (le_iSup_of_le hν_prob (le_iSup_of_le hν_mean (le_iSup_of_le hν_Lp le_rfl)))))
      rw [hsum_eLp (ENNReal.ofReal p), hsum_eLp 2, hsum_rpow]
    calc eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ
        = eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ / M * M :=
          (ENNReal.div_mul_cancel hM0 hM_lt_top.ne).symm
      _ ≤ rosenthalConst p * M := by gcongr

/-- Upper bound on the exact Rosenthal constant by the explicit `O(p / log p)` bound for `p ≥ 2`. -/
theorem rosenthalConst_le_explicit {p : ℝ} (hp : 2 ≤ p) :
    rosenthalConst p ≤ ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale p) := by
  rw [rosenthalConst_def]
  refine iSup_le fun n ↦ iSup_le fun ν ↦ iSup_le fun hprob ↦ iSup_le fun hmean ↦
    iSup_le fun hLp ↦ ?_
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) (Measure.pi ν) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmean' : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, x i ∂(Measure.pi ν) = 0 := fun i _ ↦ by
    have hmp := measurePreserving_eval ν i
    change ∫ x, id (Function.eval i x) ∂(Measure.pi ν) = 0
    rw [← integral_map hmp.aemeasurable aestronglyMeasurable_id, hmp.map_eq]; exact hmean i
  have heLp' : ∀ i : Fin n,
      eLpNorm (fun x : Fin n → ℝ ↦ x i) (ENNReal.ofReal p) (Measure.pi ν) =
        eLpNorm id (ENNReal.ofReal p) (ν i) := fun i ↦ by
    have hmp := measurePreserving_eval ν i
    rw [← hmp.map_eq, eLpNorm_map_measure aestronglyMeasurable_id hmp.aemeasurable]; rfl
  have hLp' : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MemLp (fun x : Fin n → ℝ ↦ x i) (ENNReal.ofReal p) (Measure.pi ν) := fun i _ ↦ by
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (by linarith)), heLp' i]
    exact (hLp i).eLpNorm_lt_top
  have hbound := eLpNorm_sum_le_explicit_rosenthal hp hindep hmean' hLp'
  simp_rw [heLp'] at hbound
  exact ENNReal.div_le_of_le_mul hbound

/-- The exact Rosenthal constant `rosenthalConst p` is finite for every `p ≥ 2`. -/
theorem rosenthalConst_lt_top {p : ℝ} (hp : 2 ≤ p) : rosenthalConst p < ⊤ :=
  (rosenthalConst_le_explicit hp).trans_lt ENNReal.ofReal_lt_top

/-- The optimal Rosenthal order constant `rosenthalOrderConst` is finite. -/
theorem rosenthalOrderConst_lt_top : rosenthalOrderConst < ⊤ := by
  have hle : rosenthalOrderConst ≤ ENNReal.ofReal rosenthalExplicitConst := by
    rw [rosenthalOrderConst_def]
    refine iSup_le fun p ↦ iSup_le fun hp ↦ ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul rosenthalExplicitConst_pos.le]
    exact rosenthalConst_le_explicit hp
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For every `p ≥ 2`,
`rosenthalConst p ≤ rosenthalOrderConst * ENNReal.ofReal (rosenthalOrderScale p)`. -/
theorem rosenthalConst_le_rosenthalOrderConst_mul {p : ℝ} (hp : 2 ≤ p) :
    rosenthalConst p ≤ rosenthalOrderConst * ENNReal.ofReal (rosenthalOrderScale p) := by
  have hs0 : ENNReal.ofReal (rosenthalOrderScale p) ≠ 0 := by simp [rosenthalOrderScale_pos hp]
  have hdiv : rosenthalConst p / ENNReal.ofReal (rosenthalOrderScale p) ≤ rosenthalOrderConst := by
    rw [rosenthalOrderConst_def]; exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  calc rosenthalConst p
      = rosenthalConst p / ENNReal.ofReal (rosenthalOrderScale p) *
          ENNReal.ofReal (rosenthalOrderScale p) :=
        (ENNReal.div_mul_cancel hs0 ENNReal.ofReal_ne_top).symm
    _ ≤ rosenthalOrderConst * ENNReal.ofReal (rosenthalOrderScale p) := by gcongr

/-- **Optimal-order Rosenthal inequality for all real `p ≥ 2`**: for any finite family of mutually
independent centered `L^p` random variables on a probability space `(Ω, μ)`,
`‖∑ i ∈ s, X i‖_p ≤ rosenthalOrderConst * rosenthalOrderScale p *
  max ‖∑ i ∈ s, X i‖_2 ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_sum_le_rosenthalOrderConst {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι} {p : ℝ}
    (hp : 2 ≤ p) (h_indep : iIndepFun X μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) μ ≤
      rosenthalOrderConst * ENNReal.ofReal (rosenthalOrderScale p) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ)
            ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p)) := by
  refine (eLpNorm_sum_le_rosenthalConst hp h_indep hmean hLp).trans ?_
  have := rosenthalConst_le_rosenthalOrderConst_mul hp; gcongr

private lemma eLpNorm_id_rademacherMeasure {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    eLpNorm (id : ℝ → ℝ) q rademacherMeasure = 1 := by
  have hnorm : ∀ᵐ x ∂rademacherMeasure, ‖(id : ℝ → ℝ) x‖ = ‖(1 : ℝ)‖ :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono fun x hx ↦ by
      rcases hx with rfl | rfl <;> simp
  rw [eLpNorm_congr_norm_ae aestronglyMeasurable_id aestronglyMeasurable_const hnorm,
    eLpNorm_const (1 : ℝ) hq0 (NeZero.ne rademacherMeasure)]; simp

/-- For every `p ≥ 2`, `1 ≤ rosenthalConst p` (witnessed by a single Rademacher variable). -/
theorem one_le_rosenthalConst {p : ℝ} (hp : 2 ≤ p) : 1 ≤ rosenthalConst p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
  let ν : Fin 1 → Measure ℝ := fun _ ↦ rademacherMeasure
  have hprob : ∀ i : Fin 1, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  have hmean : ∀ i : Fin 1, ∫ x, x ∂(ν i) = 0 := fun _ ↦ integral_id_rademacherMeasure
  have heLp_p : ∀ i : Fin 1, eLpNorm id (ENNReal.ofReal p) (ν i) = 1 :=
    fun _ ↦ eLpNorm_id_rademacherMeasure hp0
  have hLp : ∀ i : Fin 1, MemLp id (ENNReal.ofReal p) (ν i) := fun i ↦ by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, heLp_p i]; exact ENNReal.one_lt_top
  have hsum_eval : ∀ q : ℝ≥0∞, q ≠ 0 →
      eLpNorm (fun x : Fin 1 → ℝ ↦ ∑ i, x i) q (Measure.pi ν) = 1 := fun q hq0 ↦ by
    have hmp := measurePreserving_eval ν 0
    have hfn : (fun x : Fin 1 → ℝ ↦ ∑ i, x i) = id ∘ fun x : Fin 1 → ℝ ↦ x 0 := by ext x; simp
    rw [hfn, ← eLpNorm_map_measure aestronglyMeasurable_id hmp.aemeasurable, hmp.map_eq]
    exact eLpNorm_id_rademacherMeasure hq0
  rw [rosenthalConst_def]
  refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le ν
    (le_iSup_of_le hprob (le_iSup_of_le hmean (le_iSup_of_le hLp le_rfl)))))
  rw [hsum_eval (ENNReal.ofReal p) hp0, hsum_eval 2 (by norm_num)]; simp [heLp_p]

/-- At `p = 2`, the exact Rosenthal constant equals `1`. -/
@[simp, grind =]
theorem rosenthalConst_two : rosenthalConst 2 = 1 := by
  refine le_antisymm ?_ (one_le_rosenthalConst le_rfl)
  rw [rosenthalConst_def]
  refine iSup_le fun n ↦ iSup_le fun ν ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_max_left _ _)

/-- The optimal Rosenthal order constant `rosenthalOrderConst` is strictly positive. -/
theorem rosenthalOrderConst_pos : 0 < rosenthalOrderConst := by
  have hle : rosenthalConst 2 / ENNReal.ofReal (rosenthalOrderScale 2) ≤ rosenthalOrderConst := by
    rw [rosenthalOrderConst_def]; exact le_iSup_of_le 2 (le_iSup_of_le le_rfl le_rfl)
  refine lt_of_lt_of_le ?_ hle
  rw [rosenthalConst_two]; exact ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top

end ExactConstants

/-! ### Non-vacuity and centering-sharpness witnesses -/

section Witnesses

/-- **Nontrivial Rosenthal witness and centering sharpness**:
1. On the nontrivial two-coordinate Rademacher product space
   `(Fin 2 → ℝ, Measure.pi (fun _ ↦ rademacherMeasure))`, the coordinate variables are mutually
   independent, centered, and in `L^p` for every `p ≥ 2`, with strictly positive sum `L^p` norm
   satisfying the exact Rosenthal bound.
2. Centering cannot be dropped from Rosenthal's inequality: on `(ℝ, rademacherMeasure)`, for every
   `p ≥ 2` and every finite constant `C < ⊤`, there exists `n : ℕ` for which the mutually
   independent constant variables `X i ≡ 1` (`i : Fin n`) satisfy `MemLp` yet violate the
   Rosenthal bound with root-sum-of-squares `L²` term `(∑ ‖X i‖_2 ^ 2) ^ (1 / 2)`. -/
theorem exists_nontrivial_rosenthal_witness :
    (∃ (μ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure μ) (X : Fin 2 → (Fin 2 → ℝ) → ℝ),
      iIndepFun X μ ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      ∀ p : ℝ, 2 ≤ p →
        (∀ i, MemLp (X i) (ENNReal.ofReal p) μ) ∧
        0 < eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) μ ∧
        eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) μ ≤
          rosenthalConst p *
            max (eLpNorm (fun ω ↦ ∑ i, X i ω) 2 μ)
                ((∑ i, (eLpNorm (X i) (ENNReal.ofReal p) μ) ^ p) ^ (1 / p))) ∧
    (∀ p : ℝ, 2 ≤ p → ∀ C : ℝ≥0∞, C < ⊤ →
      ∃ (n : ℕ) (X : Fin n → ℝ → ℝ),
        iIndepFun X rademacherMeasure ∧
        (∀ i, MemLp (X i) (ENNReal.ofReal p) rademacherMeasure) ∧
        C * max ((∑ i, (eLpNorm (X i) 2 rademacherMeasure) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
                ((∑ i, (eLpNorm (X i) (ENNReal.ofReal p) rademacherMeasure) ^ p) ^ (1 / p)) <
          eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) rademacherMeasure) := by
  refine ⟨?_, ?_⟩
  · let ν : Fin 2 → Measure ℝ := fun _ ↦ rademacherMeasure
    let μ : Measure (Fin 2 → ℝ) := Measure.pi ν
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    have hindep : iIndepFun X μ := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
      have hmp := measurePreserving_eval ν i
      change ∫ ω, id (Function.eval i ω) ∂(Measure.pi ν) = 0
      rw [← integral_map hmp.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
      exact integral_id_rademacherMeasure
    have heLp_q : ∀ (q : ℝ≥0∞), q ≠ 0 → ∀ i : Fin 2, eLpNorm (X i) q μ = 1 := fun q hq0 i ↦ by
      have hmp := measurePreserving_eval ν i
      change eLpNorm (id ∘ Function.eval i) q (Measure.pi ν) = 1
      rw [← eLpNorm_map_measure aestronglyMeasurable_id hmp.aemeasurable, hmp.map_eq]
      exact eLpNorm_id_rademacherMeasure hq0
    refine ⟨μ, inferInstance, X, hindep, hmean, fun p hp ↦ ?_⟩
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
    have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    have hLp : ∀ i : Fin 2, MemLp (X i) (ENNReal.ofReal p) μ := fun i ↦ by
      rw [memLp_iff_eLpNorm_of_ne_zero hp0, heLp_q (ENNReal.ofReal p) hp0 i]
      exact ENNReal.one_lt_top
    have hpos : 0 < eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) μ := by
      refine lt_of_lt_of_le ?_ (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) h2le)
      rw [hindep.eLpNorm_sum_two_eq (s := Finset.univ)
        (fun i _ ↦ hmean i) (fun i _ ↦ (hLp i).mono_exponent h2le)]
      simp only [heLp_q 2 (by norm_num), ENNReal.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
      exact ENNReal.rpow_pos (by norm_num) (by norm_num)
    exact ⟨hLp, hpos, eLpNorm_sum_le_rosenthalConst hp hindep (fun i _ ↦ hmean i) (fun i _ ↦ hLp i)⟩
  · intro p hp C hC_lt_top
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
    obtain ⟨m, hm⟩ := exists_nat_gt C.toReal
    let n : ℕ := (m + 1) ^ 2
    have hn_pos : (0 : ℝ) < n := by positivity
    let X : Fin n → ℝ → ℝ := fun _ _ ↦ 1
    have hindep : iIndepFun X rademacherMeasure := by
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ ?_
      by_cases hall : ∀ i ∈ S, (1 : ℝ) ∈ sets i
      · have hL : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
        have hR : ∀ i ∈ S, rademacherMeasure (X i ⁻¹' sets i) = 1 := fun i hi ↦ by
          rw [show X i ⁻¹' sets i = Set.univ by ext ω; simp [X, hall i hi], measure_univ]
        rw [hL, measure_univ, Finset.prod_eq_one hR]
      · push Not at hall
        obtain ⟨i₀, hi₀S, hi₀⟩ := hall
        have hL : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨i₀, hi₀S, hi₀⟩
        have hzero : rademacherMeasure (X i₀ ⁻¹' sets i₀) = 0 := by
          rw [show X i₀ ⁻¹' sets i₀ = ∅ by ext ω; simp [X, hi₀], measure_empty]
        rw [hL, measure_empty, Finset.prod_eq_zero hi₀S hzero]
    have hLp : ∀ i : Fin n, MemLp (X i) (ENNReal.ofReal p) rademacherMeasure :=
      fun _ ↦ memLp_const 1
    have hX_norm : ∀ (q : ℝ≥0∞), q ≠ 0 → ∀ i : Fin n, eLpNorm (X i) q rademacherMeasure = 1 :=
      fun q hq0 i ↦ by
        rw [show X i = fun _ ↦ (1 : ℝ) from rfl, eLpNorm_const _ hq0 (NeZero.ne _)]; simp
    have hsum_val : eLpNorm (fun ω ↦ ∑ i : Fin n, X i ω) (ENNReal.ofReal p) rademacherMeasure =
        ENNReal.ofReal (n : ℝ) := by
      rw [show (fun ω : ℝ ↦ ∑ i : Fin n, X i ω) = fun _ ↦ (n : ℝ) by ext; simp [X],
        eLpNorm_const (n : ℝ) hp0 (NeZero.ne _)]; simp
    have hmax_eq :
        max ((∑ i : Fin n, (eLpNorm (X i) 2 rademacherMeasure) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
            ((∑ i : Fin n, (eLpNorm (X i) (ENNReal.ofReal p) rademacherMeasure) ^ p) ^ (1 / p)) =
          ENNReal.ofReal ((m : ℝ) + 1) := by
      simp only [hX_norm 2 (by norm_num), hX_norm (ENNReal.ofReal p) hp0, ENNReal.one_rpow,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by simp
      have h12 : (ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((m : ℝ) + 1) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hn_pos.le (by norm_num)]
        congr 1; dsimp only [n]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h1p : (ENNReal.ofReal (n : ℝ)) ^ (1 / p) ≤ (ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow_of_exponent_le ?_ (one_div_le_one_div_of_le (by norm_num) hp)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m))
      rw [hcast, max_eq_left h1p, h12]
    refine ⟨n, X, hindep, hLp, ?_⟩
    rw [hsum_val, hmax_eq, ← ENNReal.ofReal_toReal hC_lt_top.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr ?_
    have hmul : C.toReal * ((m : ℝ) + 1) < ((m : ℝ) + 1) * ((m : ℝ) + 1) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    dsimp only [n]; push_cast; linarith [sq ((m : ℝ) + 1)]

end Witnesses

end ProbabilityTheory
