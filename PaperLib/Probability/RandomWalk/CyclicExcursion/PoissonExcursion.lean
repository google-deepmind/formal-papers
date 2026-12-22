module

public import PaperLib.Combinatorics.ParkingFunction.BfsBijection
public import PaperLib.Probability.RandomWalk.CyclicExcursion.CyclicLemma
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Conditioned Poisson(1) Walk Excursions and Local Tail Estimates

Analytic and probabilistic infrastructure for centered unit-rate Poisson random walks
`S_k = ∑_{i < k} (X_i - 1)` conditioned on the ballot excursion event `Combinatorics.excursionEvent`
(`τ_{-1} = n + 1`):

1. **Two-sided Borel weight bounds and ratio asymptotics**:
   two-sided `m ^ (-3/2)` envelopes for `Combinatorics.borelWeight m` (`1 ≤ m`) and the adjacent
   ratio limit `borelWeight (m + 1) / borelWeight m → 1`
   (`Combinatorics.tendsto_borelWeight_succ_div`).
2. **Local peak, Janson left-tail, Bennett upper-tail, and fourth-moment bounds**:
   * unimodal peak bound `(poissonMeasure r).real {k} ≤ r ^ (-1/2)` (`1 ≤ r`);
   * Janson left-tail local bound `(poissonMeasure r).real {k} ≤ r ^ (-1/2) * exp (-m^2 / (4r))`
     for `(k : ℤ) - r = -m`;
   * Bennett/Bernstein square-root upper tail `(poissonMeasure k).real {m | x ≤ m - k} ≤
     exp (1/4) * exp (-x / (4 * √k))` (`1 ≤ k`, `0 ≤ x`);
   * exact fourth central moment bound `∫ k, (k - r)^4 ∂(poissonMeasure r) ≤ 4 * r^2` (`1 ≤ r`).
3. **Excursion split factorization**:
   deterministic-time factorization `ProbabilityTheory.prob_cond_excursion_centeredPoissonWalk_eq`
   of `(P[| excursionEvent X]).real {ω | centeredPoissonWalk X k ω = d}` into
   `nonnegPoissonBridgeProb k d * excursionSuffixHitProb (n - k) d / borelWeight (n + 1)` together
   with `ProbabilityTheory.excursionSuffixHitProb_le_janson`.

## Main declarations

- `Combinatorics.borelWeight_le_inv_sqrt_two_pi_mul`,
  `Combinatorics.borelWeight_le_rpow_neg_three_halves`,
  `Combinatorics.borelWeight_ge_const_mul`,
  `Combinatorics.tendsto_borelWeight_succ_div`,
  `Combinatorics.tendsto_borelWeight_sub_add_one_div`.
- `ProbabilityTheory.poissonMeasure_real_singleton_le_self`,
  `ProbabilityTheory.poissonMeasure_real_singleton_le_inv_sqrt`,
  `ProbabilityTheory.poissonMeasure_real_sub_eq_le_inv_sqrt`,
  `ProbabilityTheory.poissonMeasure_real_singleton_le_janson`,
  `ProbabilityTheory.poissonMeasure_real_sub_ge_le_exp_sqrt`,
  `ProbabilityTheory.integral_sub_pow_four_poissonMeasure_le`.
- `ProbabilityTheory.centeredPoissonWalk`, `ProbabilityTheory.poissonPiMeasure`,
  `ProbabilityTheory.nonnegPoissonBridgeProb`, `ProbabilityTheory.excursionSuffixHitProb`,
  `ProbabilityTheory.nonnegPoissonBridgeProb_zero_eq`,
  `ProbabilityTheory.excursionSuffixHitProb_le_janson`,
  `ProbabilityTheory.map_pi_eq_poissonPiMeasure`,
  `ProbabilityTheory.prob_cond_excursion_centeredPoissonWalk_eq`.

## References

* Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking functions*,
  arXiv:2108.08661 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Two-sided `m ^ (-3/2)` envelopes and ratio asymptotics for `Combinatorics.borelWeight` -/

namespace Combinatorics

/-- Robbins–Stirling non-strict upper bound `borelWeight m ≤ (2 * π) ^ (-1/2) * m ^ (-3/2)` for
`1 ≤ m`. -/
theorem borelWeight_le_inv_sqrt_two_pi_mul {m : ℕ} (hm : 1 ≤ m) :
    borelWeight m ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
  (borelWeight_lt_stirling hm).le

/-- Unit-constant upper bound `borelWeight m ≤ m ^ (-3/2)` for `1 ≤ m`. -/
theorem borelWeight_le_rpow_neg_three_halves {m : ℕ} (hm : 1 ≤ m) :
    borelWeight m ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.two_le_pi])
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  calc borelWeight m ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
        borelWeight_le_inv_sqrt_two_pi_mul hm
    _ ≤ 1 * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    _ = (m : ℝ) ^ (-(3 / 2 : ℝ)) := one_mul _

/-- Uniform two-sided lower envelope `c * m ^ (-3/2) ≤ borelWeight m` across all `1 ≤ m`. -/
theorem borelWeight_ge_const_mul :
    ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ borelWeight m := by
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 12 : ℝ)), by positivity, fun m hm ↦ ?_⟩
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp : Real.exp (-(1 / 12 : ℝ)) ≤ Real.exp (-(1 / (12 * (m : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : 1 / (12 * (m : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 12 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 12 : ℝ)) := by
          ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(1 / (12 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ borelWeight m := (stirling_mul_exp_lt_borelWeight hm).le

private lemma tendsto_borelWeight_div_stirling :
    Tendsto (fun m : ℕ ↦ borelWeight m / ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))))
      atTop (nhds 1) := by
  obtain ⟨C, hC_pos, hC⟩ := borelWeight_asymptotic
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hzero : Tendsto (fun m : ℕ ↦ C * (Real.sqrt (2 * Real.pi)) * (m : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (C * Real.sqrt (2 * Real.pi))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpi_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  rw [Real.norm_eq_abs, show borelWeight m / ((Real.sqrt (2 * Real.pi))⁻¹ *
      (m : ℝ) ^ (-(3 / 2 : ℝ))) - 1 =
      (borelWeight m - (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))) by
      field_simp [hden_pos.ne'], abs_div, abs_of_pos hden_pos]
  calc |borelWeight m - (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))| /
        ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)))
      ≤ (C * (m : ℝ) ^ (-(5 / 2 : ℝ))) /
          ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
          div_le_div_of_nonneg_right (hC m hm) hden_pos.le
    _ = C * Real.sqrt (2 * Real.pi) * (m : ℝ)⁻¹ := by
          have hrpow : (m : ℝ) ^ (-(5 / 2 : ℝ)) = (m : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]
            congr 1; norm_num
          have hpow0 : (m : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          rw [hrpow]
          field_simp [hpi_pos.ne', hpow0]

/-- Adjacent ratio limit `borelWeight (m + 1) / borelWeight m → 1` as `m → ∞`. -/
theorem tendsto_borelWeight_succ_div :
    Tendsto (fun m : ℕ ↦ borelWeight (m + 1) / borelWeight m) atTop (nhds 1) := by
  let S : ℕ → ℝ := fun m ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))
  have h1 : Tendsto (fun m : ℕ ↦ borelWeight (m + 1) / S (m + 1)) atTop (nhds 1) :=
    tendsto_borelWeight_div_stirling.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ ↦ (borelWeight m / S m)⁻¹) atTop (nhds 1) := by
    rw [← inv_one]
    exact tendsto_borelWeight_div_stirling.inv₀ one_ne_zero
  have hbase : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds.add hinv).congr' (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0])
  have h3 : Tendsto (fun m : ℕ ↦ S (m + 1) / S m) atTop (nhds 1) := by
    simpa [S] using (hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl one_ne_zero)).congr' (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hpi0 : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [Real.div_rpow (by positivity) hm_pos.le]
      field_simp [hpi0]
      push_cast
      rfl)
  simpa using ((h1.mul h2).mul h3).congr' (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hb0 : borelWeight m ≠ 0 := (borelWeight_pos hm).ne'
    have hS0 : S m ≠ 0 := by dsimp only [S]; positivity
    have hS1 : S (m + 1) ≠ 0 := by dsimp only [S]; positivity
    field_simp [hb0, hS0, hS1])

/-- Delayed ratio limit `borelWeight (n - a + 1) / borelWeight (n + 1) → 1` as `n → ∞` for every
fixed `a : ℕ`. -/
theorem tendsto_borelWeight_sub_add_one_div (a : ℕ) :
    Tendsto (fun n : ℕ ↦ borelWeight (n - a + 1) / borelWeight (n + 1)) atTop (nhds 1) := by
  induction a with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with n
    simp [(borelWeight_pos (Nat.succ_pos n)).ne']
  | succ a ih =>
    have hidx : Tendsto (fun n : ℕ ↦ n - (a + 1) + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat (a + 1))
    have hshift :
        Tendsto (fun n : ℕ ↦ (borelWeight ((n - (a + 1) + 1) + 1) /
          borelWeight (n - (a + 1) + 1))⁻¹) atTop (nhds (1 : ℝ)⁻¹) :=
      (tendsto_borelWeight_succ_div.comp hidx).inv₀ one_ne_zero
    rw [inv_one] at hshift
    have hmul := hshift.mul ih
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with n hn
    have h1 : n - a + 1 = (n - (a + 1) + 1) + 1 := by omega
    have hb1 : borelWeight (n - (a + 1) + 1) ≠ 0 := (borelWeight_pos (by omega)).ne'
    have hb2 : borelWeight ((n - (a + 1) + 1) + 1) ≠ 0 := (borelWeight_pos (by omega)).ne'
    rw [h1]
    field_simp [hb1, hb2]

end Combinatorics

/-! ### 2. Local peak, Janson left-tail, Bennett upper-tail, and fourth-moment Poisson bounds -/

namespace ProbabilityTheory

section PoissonLocalBounds

private lemma poissonMeasure_real_singleton_nat (r k : ℕ) :
    (poissonMeasure (r : ℝ≥0)).real {k} =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [measureReal_def, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  simp

private lemma poissonMeasure_real_singleton_le_succ_of_lt {r k : ℕ} (hk : k < r) :
    (poissonMeasure (r : ℝ≥0)).real {k} ≤ (poissonMeasure (r : ℝ≥0)).real {k + 1} := by
  rw [poissonMeasure_real_singleton_nat, poissonMeasure_real_singleton_nat]
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnonneg : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (k.factorial : ℝ) := by positivity
  calc Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
      = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
    _ ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (k.factorial : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hk1_le hnonneg
    _ = Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k * (r : ℝ)) * (k.factorial : ℝ) := by ring

private lemma poissonMeasure_real_singleton_succ_le_of_ge {r k : ℕ} (hk : r ≤ k) :
    (poissonMeasure (r : ℝ≥0)).real {k + 1} ≤ (poissonMeasure (r : ℝ≥0)).real {k} := by
  rw [poissonMeasure_real_singleton_nat, poissonMeasure_real_singleton_nat]
  have hr_le : (r : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ k + 1)
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnonneg : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (k.factorial : ℝ) := by positivity
  calc Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k * (r : ℝ)) * (k.factorial : ℝ)
      = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (k.factorial : ℝ) * (r : ℝ) := by ring
    _ ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hr_le hnonneg
    _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring

private lemma poissonMeasure_real_singleton_le_add {r k d : ℕ} (hkd : k + d ≤ r) :
    (poissonMeasure (r : ℝ≥0)).real {k} ≤ (poissonMeasure (r : ℝ≥0)).real {k + d} := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).trans (poissonMeasure_real_singleton_le_succ_of_lt (by omega))

/-- **Unimodal mode bound for `poissonMeasure`**: for any integer rate `r : ℕ`, every singleton
mass `(poissonMeasure r).real {k}` is bounded above by the diagonal mass
`(poissonMeasure r).real {r}`. -/
theorem poissonMeasure_real_singleton_le_self (r k : ℕ) :
    (poissonMeasure (r : ℝ≥0)).real {k} ≤ (poissonMeasure (r : ℝ≥0)).real {r} := by
  rcases le_total k r with hkr | hrk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
    exact poissonMeasure_real_singleton_le_add le_rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
    induction d with
    | zero => simp
    | succ d ih =>
      exact (poissonMeasure_real_singleton_succ_le_of_ge (Nat.le_add_right r d)).trans
        (ih (Nat.le_add_right r d))

private lemma poissonMeasure_real_singleton_self_le_inv_sqrt_two_pi {r : ℕ} (hr : 1 ≤ r) :
    (poissonMeasure (r : ℝ≥0)).real {r} ≤ (Real.sqrt (2 * Real.pi * (r : ℝ)))⁻¹ := by
  rw [poissonMeasure_real_singleton_nat]
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hrob := Real.stirling_robbins_lt_factorial hr
  have hexp_ge : 1 ≤ Real.exp (1 / (12 * (r : ℝ) + 1)) := Real.one_le_exp (by positivity)
  have hmain_pos : 0 < Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r := by
    positivity
  have hfac_ge : Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r ≤
      (r.factorial : ℝ) := by
    calc Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r
        = Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r *
            Real.exp (1 / (12 * (r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hexp_ge hmain_pos.le
      _ ≤ (r.factorial : ℝ) := hrob.le
  have hpow_eq : Real.exp (-(r : ℝ)) * (r : ℝ) ^ r = ((r : ℝ) / Real.exp 1) ^ r := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg, div_eq_inv_mul]
  rw [hpow_eq, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)),
    inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr (by positivity))]
  exact hfac_ge

/-- **Local peak bound for `poissonMeasure`**: for `1 ≤ r` and any `k : ℕ`,
`(poissonMeasure r).real {k} ≤ r ^ (-1/2)`. -/
theorem poissonMeasure_real_singleton_le_inv_sqrt {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (poissonMeasure (r : ℝ≥0)).real {k} ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.two_le_pi])
  calc (poissonMeasure (r : ℝ≥0)).real {k}
      ≤ (poissonMeasure (r : ℝ≥0)).real {r} := poissonMeasure_real_singleton_le_self r k
    _ ≤ (Real.sqrt (2 * Real.pi * (r : ℝ)))⁻¹ :=
          poissonMeasure_real_singleton_self_le_inv_sqrt_two_pi hr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (r : ℝ))⁻¹ := by
          rw [Real.sqrt_mul (by positivity), mul_inv]
    _ ≤ 1 * (Real.sqrt (r : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h2pi)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [one_mul, Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]

/-- **Centered Poisson point-mass bound**: for `1 ≤ r` and any `x : ℤ`,
`(poissonMeasure r).real {k : ℕ | (k : ℤ) - r = x} ≤ r ^ (-1/2)`. -/
theorem poissonMeasure_real_sub_eq_le_inv_sqrt {r : ℕ} (hr : 1 ≤ r) (x : ℤ) :
    (poissonMeasure (r : ℝ≥0)).real {k : ℕ | (k : ℤ) - (r : ℤ) = x} ≤
      (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hsub : ({k : ℕ | (k : ℤ) - (r : ℤ) = x} : Set ℕ).Subsingleton := by
    intro k₁ hk₁ k₂ hk₂
    simp only [Set.mem_ofPred_eq] at hk₁ hk₂
    omega
  rcases hsub.eq_empty_or_singleton with hemp | ⟨k₀, hsing⟩
  · rw [hemp, measureReal_empty]
    exact Real.rpow_nonneg (Nat.cast_nonneg r) _
  · rw [hsing]
    exact poissonMeasure_real_singleton_le_inv_sqrt hr k₀

private lemma poissonMeasure_real_singleton_sub_eq_prod {r m : ℕ} (hm : m ≤ r) :
    (poissonMeasure (r : ℝ≥0)).real {r - m} =
      (poissonMeasure (r : ℝ≥0)).real {r} *
        ∏ j ∈ Finset.range m, (((r - j : ℕ) : ℝ) / (r : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
    rw [poissonMeasure_real_singleton_nat, poissonMeasure_real_singleton_nat]
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hrm : (r - m : ℕ) = (r - (m + 1)) + 1 := by omega
    have hrm_pos : (0 : ℝ) < ((r - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - m)
    have hfac : ((r - m).factorial : ℝ) =
        ((r - m : ℕ) : ℝ) * ((r - (m + 1)).factorial : ℝ) := by
      conv_lhs => rw [hrm, Nat.factorial_succ, Nat.cast_mul]
      rw [hrm]
    have hpow : (r : ℝ) ^ (r - m) = (r : ℝ) ^ (r - (m + 1)) * (r : ℝ) := by
      rw [hrm, pow_succ]
    have hfac0 : ((r - (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, hpow]
    field_simp [hr_pos.ne', hrm_pos.ne', hfac0]

/-- **Janson's left-tail local bound** for Poisson distributions: for `1 ≤ r`, `m : ℕ`, and
`k : ℕ` satisfying `(k : ℤ) - (r : ℤ) = -(m : ℤ)`,
`(poissonMeasure r).real {k} ≤ r ^ (-1/2) * exp (-m^2 / (4r))`. -/
theorem poissonMeasure_real_singleton_le_janson {r : ℕ} (hr : 1 ≤ r) {m k : ℕ}
    (hk : (k : ℤ) - (r : ℤ) = -(m : ℤ)) :
    (poissonMeasure (r : ℝ≥0)).real {k} ≤
      (r : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(m : ℝ) ^ 2 / (4 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hmr : m ≤ r := by omega
  have hkr : k = r - m := by omega
  subst hkr
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.sub_zero, Nat.cast_zero, neg_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      Real.exp_zero, mul_one]
    exact poissonMeasure_real_singleton_le_inv_sqrt hr r
  rcases eq_or_ne m 1 with rfl | hm1
  · have h2pi_ge : (4 / 3 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-((1 : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ))) := by
      simp only [Nat.cast_one, one_pow]
      have hle : (1 : ℝ) / (4 * (r : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr])
      have harg : -(1 / 4 : ℝ) ≤ -1 / (4 * (r : ℝ)) := by
        rw [neg_div]
        exact neg_le_neg hle
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ)), Real.exp_le_exp.mpr harg]
    calc (poissonMeasure (r : ℝ≥0)).real {r - 1}
        ≤ (poissonMeasure (r : ℝ≥0)).real {r} := poissonMeasure_real_singleton_le_self r (r - 1)
      _ ≤ (Real.sqrt (2 * Real.pi * (r : ℝ)))⁻¹ :=
            poissonMeasure_real_singleton_self_le_inv_sqrt_two_pi hr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (r : ℝ))⁻¹ := by
            rw [Real.sqrt_mul (by positivity), mul_inv]
      _ ≤ (3 / 4 : ℝ) * (Real.sqrt (r : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith
      _ ≤ Real.exp (-((1 : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ))) * (Real.sqrt (r : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hexp_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (r : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ))) := by
            rw [Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow, mul_comm]
  · have hm2 : 2 ≤ m := by omega
    have hprod_le : (∏ j ∈ Finset.range m, (((r - j : ℕ) : ℝ) / (r : ℝ))) ≤
        Real.exp (-(m : ℝ) ^ 2 / (4 * (r : ℝ))) := by
      have hterm : ∀ j ∈ Finset.range m,
          (((r - j : ℕ) : ℝ) / (r : ℝ)) ≤ Real.exp (-((j : ℝ) / (r : ℝ))) := by
        intro j hj
        have hjr : j ≤ r := (Finset.mem_range.mp hj).le.trans hmr
        have heq : (((r - j : ℕ) : ℝ) / (r : ℝ)) = -((j : ℝ) / (r : ℝ)) + 1 := by
          rw [Nat.cast_sub hjr]; field_simp [hr_pos.ne']; ring
        rw [heq]
        exact Real.add_one_le_exp _
      have hprod1 : (∏ j ∈ Finset.range m, (((r - j : ℕ) : ℝ) / (r : ℝ))) ≤
          ∏ j ∈ Finset.range m, Real.exp (-((j : ℝ) / (r : ℝ))) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hterm
      rw [← Real.exp_sum] at hprod1
      refine hprod1.trans (Real.exp_le_exp.mpr ?_)
      have hsum_nat : 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
        rw [mul_comm, Finset.sum_range_id_mul_two]
      have hsum_real : 2 * (∑ j ∈ Finset.range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hcastR : ((2 * ∑ j ∈ Finset.range m, j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) :=
          congrArg Nat.cast hsum_nat
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hcastR
        exact hcastR
      have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hquad : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith
      have hsum_ge : (m : ℝ) ^ 2 / 4 ≤ ∑ j ∈ Finset.range m, (j : ℝ) := by linarith
      have hdiv_ge : (m : ℝ) ^ 2 / (4 * (r : ℝ)) ≤
          (∑ j ∈ Finset.range m, (j : ℝ)) / (r : ℝ) := by
        rw [show (m : ℝ) ^ 2 / (4 * (r : ℝ)) = ((m : ℝ) ^ 2 / 4) / (r : ℝ) by ring]
        exact div_le_div_of_nonneg_right hsum_ge hr_pos.le
      calc ∑ j ∈ Finset.range m, -((j : ℝ) / (r : ℝ))
          = -((∑ j ∈ Finset.range m, (j : ℝ)) / (r : ℝ)) := by
              rw [Finset.sum_neg_distrib, Finset.sum_div]
        _ ≤ -((m : ℝ) ^ 2 / (4 * (r : ℝ))) := neg_le_neg hdiv_ge
        _ = -(m : ℝ) ^ 2 / (4 * (r : ℝ)) := (neg_div _ _).symm
    rw [poissonMeasure_real_singleton_sub_eq_prod hmr]
    exact mul_le_mul (poissonMeasure_real_singleton_le_inv_sqrt hr r) hprod_le
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg r) _)

/-- **Poisson square-root upper-tail bound**: for `1 ≤ k` and `0 ≤ x`,
`(poissonMeasure k).real {m : ℕ | x ≤ (m : ℝ) - k} ≤ exp (1 / 4) * exp (-x / (4 * √k))`. -/
theorem poissonMeasure_real_sub_ge_le_exp_sqrt {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (poissonMeasure (k : ℝ≥0)).real {m : ℕ | x ≤ (m : ℝ) - (k : ℝ)} ≤
      Real.exp (1 / 4) * Real.exp (-x / (4 * Real.sqrt (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by simpa using Real.sqrt_le_sqrt hk_ge1
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by linarith
  have hben := poissonMeasure_real_sub_ge_le (r := (k : ℝ≥0)) (by exact_mod_cast hk) hx
  set u : ℝ := x / (k : ℝ)
  have hu : 0 ≤ u := div_nonneg hx hk_pos.le
  have hrate : u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u := bernstein_rate_le_bennettRate hu
  have hbern_eq : (k : ℝ) * (u ^ 2 / (2 * (1 + u / 3))) =
      x ^ 2 / (2 * ((k : ℝ) + x / 3)) := by
    dsimp only [u]; field_simp [hk_pos.ne']
  have hexp_cmp : x / (4 * Real.sqrt (k : ℝ)) - 1 / 4 ≤ x ^ 2 / (2 * ((k : ℝ) + x / 3)) := by
    have hden_pos : 0 < 2 * ((k : ℝ) + x / 3) := by linarith
    have hden2_pos : 0 < 4 * Real.sqrt (k : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    rcases le_or_gt x (k : ℝ) with hxk | hkx
    · have hden_le : 2 * ((k : ℝ) + x / 3) ≤ (8 / 3 : ℝ) * (k : ℝ) := by linarith
      have h1 : (x / (4 * Real.sqrt (k : ℝ)) - 1 / 4) * (2 * ((k : ℝ) + x / 3)) ≤
          (x / (4 * Real.sqrt (k : ℝ))) * ((8 / 3 : ℝ) * (k : ℝ)) -
            (1 / 4 : ℝ) * (2 * (k : ℝ)) := by
        nlinarith [div_nonneg hx hden2_pos.le]
      have hsqrt_mul : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := Real.div_sqrt
      have h2 : (x / (4 * Real.sqrt (k : ℝ))) * ((8 / 3 : ℝ) * (k : ℝ)) =
          (2 / 3 : ℝ) * x * Real.sqrt (k : ℝ) := by
        calc (x / (4 * Real.sqrt (k : ℝ))) * ((8 / 3 : ℝ) * (k : ℝ))
            = (2 / 3 : ℝ) * x * ((k : ℝ) / Real.sqrt (k : ℝ)) := by ring
          _ = (2 / 3 : ℝ) * x * Real.sqrt (k : ℝ) := by rw [hsqrt_mul]
      have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have h3 : (2 / 3 : ℝ) * x * Real.sqrt (k : ℝ) - (1 / 2 : ℝ) * (k : ℝ) ≤ x ^ 2 := by
        nlinarith [sq_nonneg (x - (1 / 3 : ℝ) * Real.sqrt (k : ℝ))]
      linarith
    · have hden_le : 2 * ((k : ℝ) + x / 3) ≤ (8 / 3 : ℝ) * x := by linarith
      have h4sqrt : (8 / 3 : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by linarith
      have h1 : (x / (4 * Real.sqrt (k : ℝ)) - 1 / 4) * (2 * ((k : ℝ) + x / 3)) ≤
          (x / (4 * Real.sqrt (k : ℝ))) * ((8 / 3 : ℝ) * x) := by
        nlinarith [div_nonneg hx hden2_pos.le]
      have h2 : (x / (4 * Real.sqrt (k : ℝ))) * ((8 / 3 : ℝ) * x) ≤ x ^ 2 := by
        rw [show (x / (4 * Real.sqrt (k : ℝ))) * ((8 / 3 : ℝ) * x) =
          ((8 / 3 : ℝ) / (4 * Real.sqrt (k : ℝ))) * x ^ 2 by ring]
        exact mul_le_of_le_one_left (sq_nonneg x) ((div_le_one hden2_pos).mpr h4sqrt)
      linarith
  calc (poissonMeasure (k : ℝ≥0)).real {m : ℕ | x ≤ (m : ℝ) - (k : ℝ)}
      ≤ Real.exp (-((k : ℝ) * bennettRate u)) := by simpa [neg_mul] using hben
    _ ≤ Real.exp (-((k : ℝ) * (u ^ 2 / (2 * (1 + u / 3))))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hrate hk_pos.le))
    _ = Real.exp (-(x ^ 2 / (2 * ((k : ℝ) + x / 3)))) := by rw [hbern_eq]
    _ ≤ Real.exp (-(x / (4 * Real.sqrt (k : ℝ)) - 1 / 4)) :=
        Real.exp_le_exp.mpr (neg_le_neg hexp_cmp)
    _ = Real.exp (1 / 4) * Real.exp (-x / (4 * Real.sqrt (k : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma descFactorial_nat_cast_eq (k m : ℕ) :
    (k.descFactorial m : ℝ) = ∏ j ∈ Finset.range m, ((k : ℝ) - (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt (m + 1) k with hm1 | hkm
    · rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih,
        Nat.cast_sub (by omega : m ≤ k), mul_comm]
    · have hzero1 : k.descFactorial (m + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkm
      rw [hzero1, Nat.cast_zero, Finset.prod_range_succ]
      rcases eq_or_lt_of_le (by omega : k ≤ m) with rfl | hlt
      · simp
      · have hzero2 : k.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
        rw [← ih, hzero2, Nat.cast_zero, zero_mul]

private lemma integral_descFactorial_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    ∫ k : ℕ, (k.descFactorial m : ℝ) ∂(poissonMeasure r) = (r : ℝ) ^ m := by
  have hsum := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r m
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul]
  exact hsum.tsum_eq

/-- **Fourth central moment bound for `poissonMeasure`**: for `1 ≤ r`,
`∫ k : ℕ, ((k : ℝ) - r) ^ 4 ∂(poissonMeasure r) ≤ 4 * r ^ 2`. -/
theorem integral_sub_pow_four_poissonMeasure_le {r : ℕ} (hr : 1 ≤ r) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 4 ∂(poissonMeasure (r : ℝ≥0)) ≤ 4 * (r : ℝ) ^ 2 := by
  let μ := poissonMeasure (r : ℝ≥0)
  have hint_pow : ∀ m : ℕ, Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) μ := fun m ↦ by
    simpa [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r : ℝ≥0) (m : ℝ)
  have hint_desc : ∀ m : ℕ, Integrable (fun k : ℕ ↦ (k.descFactorial m : ℝ)) μ := fun m ↦ by
    refine (hint_pow m).mono' (Measurable.of_discrete.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.descFactorial_le_pow k m
  let c3 : ℝ := 6 - 4 * (r : ℝ)
  let c2 : ℝ := 7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2
  let c1 : ℝ := 1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3
  let c0 : ℝ := (r : ℝ) ^ 4
  have hpoly : ∀ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 4 =
      (k.descFactorial 4 : ℝ) + c3 * (k.descFactorial 3 : ℝ) +
        c2 * (k.descFactorial 2 : ℝ) + c1 * (k.descFactorial 1 : ℝ) + c0 := by
    intro k
    have hd1 : (k.descFactorial 1 : ℝ) = (k : ℝ) := by
      rw [descFactorial_nat_cast_eq, Finset.prod_range_one]; simp
    have hd2 : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [descFactorial_nat_cast_eq, Finset.prod_range_succ, Finset.prod_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
    have hd3 : (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      rw [descFactorial_nat_cast_eq, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
    have hd4 : (k.descFactorial 4 : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
      rw [descFactorial_nat_cast_eq, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hd1, hd2, hd3, hd4]
    dsimp only [c3, c2, c1, c0]
    ring
  have h1 : Integrable (fun k : ℕ ↦ (k.descFactorial 4 : ℝ) + c3 * (k.descFactorial 3 : ℝ)) μ :=
    (hint_desc 4).add ((hint_desc 3).const_mul c3)
  have h2 : Integrable (fun k : ℕ ↦ (k.descFactorial 4 : ℝ) + c3 * (k.descFactorial 3 : ℝ) +
      c2 * (k.descFactorial 2 : ℝ)) μ :=
    h1.add ((hint_desc 2).const_mul c2)
  have h3 : Integrable (fun k : ℕ ↦ (k.descFactorial 4 : ℝ) + c3 * (k.descFactorial 3 : ℝ) +
      c2 * (k.descFactorial 2 : ℝ) + c1 * (k.descFactorial 1 : ℝ)) μ :=
    h2.add ((hint_desc 1).const_mul c1)
  simp_rw [hpoly]
  rw [integral_add h3 (integrable_const c0), integral_add h2 ((hint_desc 1).const_mul c1),
      integral_add h1 ((hint_desc 2).const_mul c2),
      integral_add (hint_desc 4) ((hint_desc 3).const_mul c3),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      integral_descFactorial_poissonMeasure, integral_descFactorial_poissonMeasure,
      integral_descFactorial_poissonMeasure, integral_descFactorial_poissonMeasure]
  simp only [probReal_univ, one_smul]
  have halg : ((r : ℝ≥0) : ℝ) ^ 4 + c3 * ((r : ℝ≥0) : ℝ) ^ 3 +
      c2 * ((r : ℝ≥0) : ℝ) ^ 2 + c1 * ((r : ℝ≥0) : ℝ) ^ 1 + c0 =
      (r : ℝ) + 3 * (r : ℝ) ^ 2 := by
    dsimp only [c3, c2, c1, c0]
    simp only [NNReal.coe_natCast, pow_one]
    ring
  rw [halg]
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

end PoissonLocalBounds

/-! ### 3. Centered Poisson(1) walk, product splits, excursion moments, and boundary limit -/

section CenteredPoissonWalk

/-- Clamped centered partial sum `S_k = ∑_{i < k} (X_i - 1)` for `X : Fin (n + 1) → Ω → ℕ`. -/
def centeredPoissonWalk {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) (k : ℕ) (ω : Ω) : ℤ :=
  walkPrefixSum (fun i : Fin (n + 1) ↦ (X i ω : ℤ) - 1) k

/-- Definitional unfolding of `ProbabilityTheory.centeredPoissonWalk`. -/
theorem centeredPoissonWalk_def {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) (k : ℕ) (ω : Ω) :
    centeredPoissonWalk X k ω = walkPrefixSum (fun i : Fin (n + 1) ↦ (X i ω : ℤ) - 1) k :=
  rfl

/-- At time `0`, `centeredPoissonWalk X 0 ω = 0`. -/
@[simp, grind =]
theorem centeredPoissonWalk_zero {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) (ω : Ω) :
    centeredPoissonWalk X 0 ω = 0 :=
  walkPrefixSum_zero _

/-- One-step recurrence for `centeredPoissonWalk` before `n + 1`. -/
theorem centeredPoissonWalk_succ {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) {k : ℕ}
    (hk : k < n + 1) (ω : Ω) :
    centeredPoissonWalk X (k + 1) ω = centeredPoissonWalk X k ω + ((X ⟨k, hk⟩ ω : ℤ) - 1) :=
  walkPrefixSum_succ _ hk

/-- At full horizon `n + 1`, `centeredPoissonWalk X (n + 1) ω = ∑ i, ((X i ω : ℤ) - 1)`. -/
@[simp, grind =]
theorem centeredPoissonWalk_self {Ω : Type*} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ) (ω : Ω) :
    centeredPoissonWalk X (n + 1) ω = ∑ i : Fin (n + 1), ((X i ω : ℤ) - 1) :=
  walkPrefixSum_self _

/-- Measurability of `centeredPoissonWalk X k` when each `X i` is measurable. -/
@[fun_prop]
theorem measurable_centeredPoissonWalk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (centeredPoissonWalk X k) :=
  (measurable_walkPrefixSum k).comp
    (measurable_pi_iff.mpr fun i ↦
      (Measurable.of_discrete (f := fun u : ℕ ↦ (u : ℤ) - 1)).comp (hX i))

private lemma walkPrefixSum_nat_sub_one_eq {m : ℕ} (c : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) k =
      ((∑ r : Fin m with r.val < k, c r : ℕ) : ℤ) - (k : ℤ) := by
  rw [walkPrefixSum_def]
  have hsum1 : (∑ r : Fin m, if r.val < k then ((c r : ℤ) - 1) else 0) =
      (∑ r : Fin m, if r.val < k then (c r : ℤ) else 0) -
        (∑ r : Fin m, if r.val < k then (1 : ℤ) else 0) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  have hsum2 : (∑ r : Fin m, if r.val < k then (c r : ℤ) else 0) =
      ((∑ r : Fin m with r.val < k, c r : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_filter]
  have hsum3 : (∑ r : Fin m, if r.val < k then (1 : ℤ) else 0) = (k : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun r : Fin m ↦ r.val < k) =
        (Finset.range k).attachFin fun j hj ↦ lt_of_lt_of_le (Finset.mem_range.mp hj) hk := by
      ext r; simp [Finset.mem_range]
    rw [hfilt, Finset.card_attachFin, Finset.card_range]
  rw [hsum1, hsum2, hsum3]

private lemma excursionEvent_iff_isFirstHitNeg_one {Ω : Type*} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} {ω : Ω} :
    ω ∈ Combinatorics.excursionEvent X ↔
      IsFirstHitNeg (fun r : Fin (n + 1) ↦ (X r ω : ℤ) - 1) 1 := by
  rw [Combinatorics.mem_excursionEvent, isFirstHitNeg_iff, walkPrefixSum_self]
  constructor
  · rintro ⟨hbal, hsum⟩
    refine ⟨fun k hk1 hkn ↦ ?_, ?_⟩
    · have hk1' : k - 1 < n := by omega
      have hb := hbal ⟨k - 1, hk1'⟩
      have hidx : (⟨k - 1, hk1'⟩ : Fin n).val + 1 = k := by simp; omega
      rw [hidx] at hb
      have hfilt_eq : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.val < k) =
          Finset.univ.filter (· ≤ (⟨k - 1, hk1'⟩ : Fin n).castSucc) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc]
        omega
      rw [walkPrefixSum_nat_sub_one_eq (fun r ↦ X r ω) hkn.le, hfilt_eq]
      have hbZ : (k : ℤ) ≤
          ((∑ i ∈ Finset.univ.filter (· ≤ (⟨k - 1, hk1'⟩ : Fin n).castSucc), X i ω : ℕ) : ℤ) := by
        exact_mod_cast hb
      linarith
    · simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, mul_one]
      have htot : ∑ i : Fin (n + 1), (X i ω : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      push_cast
      linarith
  · rintro ⟨hpre, htot⟩
    have hsumZ : ∑ i : Fin (n + 1), (X i ω : ℤ) = (n : ℤ) := by
      simp_rw [sub_eq_add_neg] at htot
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_neg, mul_one] at htot
      push_cast at htot
      linarith
    refine ⟨fun k ↦ ?_, by exact_mod_cast hsumZ⟩
    have hkn1 : k.val + 1 ≤ n + 1 := Nat.add_le_add_right k.isLt.le 1
    have hp := hpre (k.val + 1) (Nat.succ_pos k.val) (Nat.add_lt_add_right k.isLt 1)
    have hfilt_eq : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.val < k.val + 1) =
        Finset.univ.filter (· ≤ k.castSucc) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc]
      omega
    rw [walkPrefixSum_nat_sub_one_eq (fun r ↦ X r ω) hkn1, hfilt_eq] at hp
    exact_mod_cast (show ((k.val + 1 : ℕ) : ℤ) ≤
      ((∑ i ∈ Finset.univ.filter (· ≤ k.castSucc), X i ω : ℕ) : ℤ) by linarith)

/-- On `Combinatorics.excursionEvent X`, `0 ≤ centeredPoissonWalk X k ω` for all `k ≤ n`. -/
theorem centeredPoissonWalk_nonneg_of_mem_excursionEvent {Ω : Type*} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} {ω : Ω} (hω : ω ∈ Combinatorics.excursionEvent X)
    {k : ℕ} (hk : k ≤ n) : 0 ≤ centeredPoissonWalk X k ω := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hhit := (excursionEvent_iff_isFirstHitNeg_one.mp hω).1 k hkpos (Nat.lt_succ_of_le hk)
    rw [centeredPoissonWalk_def]
    omega

/-- On `Combinatorics.excursionEvent X`, `centeredPoissonWalk X k ω + k ≤ n` for all `k ≤ n`. -/
theorem centeredPoissonWalk_add_le_of_mem_excursionEvent {Ω : Type*} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} {ω : Ω} (hω : ω ∈ Combinatorics.excursionEvent X)
    {k : ℕ} (hk : k ≤ n) : centeredPoissonWalk X k ω + (k : ℤ) ≤ (n : ℤ) := by
  rw [centeredPoissonWalk_def, walkPrefixSum_nat_sub_one_eq _ (hk.trans (Nat.le_succ n))]
  have hle_sum : ∑ i : Fin (n + 1) with i.val < k, X i ω ≤ ∑ i : Fin (n + 1), X i ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
  have htot : ∑ i : Fin (n + 1), X i ω = n := (Combinatorics.mem_excursionEvent.mp hω).2
  have hleZ : ((∑ i : Fin (n + 1) with i.val < k, X i ω : ℕ) : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast hle_sum.trans_eq htot
  linarith

/-- On `Combinatorics.excursionEvent X`, `centeredPoissonWalk X (n + 1) ω = -1`. -/
theorem centeredPoissonWalk_n_add_one_eq_neg_one_of_mem_excursionEvent {Ω : Type*} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} {ω : Ω} (hω : ω ∈ Combinatorics.excursionEvent X) :
    centeredPoissonWalk X (n + 1) ω = -1 :=
  (excursionEvent_iff_isFirstHitNeg_one.mp hω).2

/-- On `Combinatorics.excursionEvent X`, `centeredPoissonWalk X n ω = 0`. -/
theorem centeredPoissonWalk_n_eq_zero_of_mem_excursionEvent {Ω : Type*} {n : ℕ}
    {X : Fin (n + 1) → Ω → ℕ} {ω : Ω} (hω : ω ∈ Combinatorics.excursionEvent X) :
    centeredPoissonWalk X n ω = 0 := by
  have h1 := centeredPoissonWalk_succ X (Nat.lt_succ_self n) ω
  rw [centeredPoissonWalk_n_add_one_eq_neg_one_of_mem_excursionEvent hω] at h1
  have h2 := centeredPoissonWalk_nonneg_of_mem_excursionEvent hω le_rfl
  have h3 : (0 : ℤ) ≤ (X ⟨n, Nat.lt_succ_self n⟩ ω : ℤ) := Nat.cast_nonneg _
  omega

/-- Canonical product of `m` independent unit-rate Poisson distributions on `Fin m → ℕ`. -/
noncomputable def poissonPiMeasure (m : ℕ) : Measure (Fin m → ℕ) :=
  Measure.pi fun _ : Fin m ↦ poissonMeasure 1

/-- Definitional unfolding of `ProbabilityTheory.poissonPiMeasure`. -/
theorem poissonPiMeasure_def (m : ℕ) :
    poissonPiMeasure m = Measure.pi fun _ : Fin m ↦ poissonMeasure 1 :=
  rfl

instance isProbabilityMeasure_poissonPiMeasure (m : ℕ) :
    IsProbabilityMeasure (poissonPiMeasure m) := by
  rw [poissonPiMeasure_def]
  infer_instance

/-- Singleton probability formula for `ProbabilityTheory.poissonPiMeasure`. -/
theorem poissonPiMeasure_real_singleton (m : ℕ) (c : Fin m → ℕ) :
    (poissonPiMeasure m).real {c} =
      Real.exp (-(m : ℝ)) / ∏ i : Fin m, ((c i).factorial : ℝ) := by
  rw [poissonPiMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm : ∀ i : Fin m, (poissonMeasure 1 {c i}).toReal =
      Real.exp (-1) / ((c i).factorial : ℝ) := fun i ↦ by
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]; simp
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_natCast_mul]
  congr 2
  ring

/-- Splitting `poissonPiMeasure (k + m)` into independent prefix and suffix blocks via
`finSumFinEquiv`. -/
theorem poissonPiMeasure_map_finSumFinEquiv (k m : ℕ) :
    (poissonPiMeasure (k + m)).map
        (fun c : Fin (k + m) → ℕ ↦
          (fun i : Fin k ↦ c (finSumFinEquiv (Sum.inl i)),
           fun j : Fin m ↦ c (finSumFinEquiv (Sum.inr j)))) =
      (poissonPiMeasure k).prod (poissonPiMeasure m) := by
  let e : (Fin k → ℕ) × (Fin m → ℕ) ≃ (Fin (k + m) → ℕ) :=
    { toFun := fun p t ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm t)
      invFun := fun c ↦
        (fun i ↦ c (finSumFinEquiv (Sum.inl i)), fun j ↦ c (finSumFinEquiv (Sum.inr j)))
      left_inv := fun ⟨u, v⟩ ↦ by ext i <;> simp
      right_inv := fun c ↦ by
        ext t
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective t
        cases s <;> simp }
  have hprob : IsProbabilityMeasure ((poissonPiMeasure (k + m)).map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete.aemeasurable)).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun ⟨u, v⟩ ↦ ?_
  have hpre : ((fun c : Fin (k + m) → ℕ ↦
        (fun i : Fin k ↦ c (finSumFinEquiv (Sum.inl i)),
         fun j : Fin m ↦ c (finSumFinEquiv (Sum.inr j)))) ⁻¹'
      ({(u, v)} : Set ((Fin k → ℕ) × (Fin m → ℕ)))) = {e (u, v)} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; exact (e.apply_symm_apply c).symm,
      fun h ↦ by rw [h]; exact e.symm_apply_apply (u, v)⟩
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    hpre, ← measureReal_def, poissonPiMeasure_real_singleton,
    measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, poissonPiMeasure_real_singleton,
    poissonPiMeasure_real_singleton]
  have hprod_fac : (∏ t : Fin (k + m), (((e (u, v) t).factorial : ℝ))) =
      (∏ i : Fin k, ((u i).factorial : ℝ)) * (∏ j : Fin m, ((v j).factorial : ℝ)) := by
    rw [(Fintype.prod_equiv finSumFinEquiv
        (fun s : Fin k ⊕ Fin m ↦ (((Sum.elim u v s).factorial : ℝ)))
        (fun t : Fin (k + m) ↦ (((e (u, v) t).factorial : ℝ)))
        (fun s ↦ by simp [e])).symm]
    simp [Fintype.prod_sum_type]
  have hexp : Real.exp (-((k + m : ℕ) : ℝ)) = Real.exp (-(k : ℝ)) * Real.exp (-(m : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hprod_fac, hexp, div_mul_div_comm]

/-- The coordinate sum on `poissonPiMeasure m` has distribution `poissonMeasure m`. -/
theorem hasLaw_sum_poissonPiMeasure (m : ℕ) :
    HasLaw (fun c : Fin m → ℕ ↦ ∑ i : Fin m, c i) (poissonMeasure (m : ℝ≥0))
      (poissonPiMeasure m) := by
  induction m with
  | zero =>
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [Nat.cast_zero, TauCeti.Probability.poissonMeasure_zero]
    refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hk : k = 0
    · subst hk
      have hpre : ((fun _ : Fin 0 → ℕ ↦ (0 : ℕ)) ⁻¹' ({0} : Set ℕ)) = Set.univ := by ext; simp
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
        hpre, ← measureReal_def, probReal_univ, measureReal_def,
        Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton 0)]
      simp
    · have hpre : ((fun _ : Fin 0 → ℕ ↦ (0 : ℕ)) ⁻¹' ({k} : Set ℕ)) = ∅ := by
        ext; simp [Ne.symm hk]
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        hpre, measure_empty, ENNReal.toReal_zero, measureReal_def,
        Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton k)]
      simp [Ne.symm hk]
  | succ m ih =>
    have hsplit := poissonPiMeasure_map_finSumFinEquiv m 1
    let addSum : (Fin m → ℕ) × (Fin 1 → ℕ) → ℕ := fun p ↦ (∑ i : Fin m, p.1 i) + p.2 0
    have hcomp : (fun c : Fin (m + 1) → ℕ ↦ ∑ i : Fin (m + 1), c i) =
        addSum ∘ (fun c : Fin (m + 1) → ℕ ↦
          (fun i : Fin m ↦ c (finSumFinEquiv (Sum.inl i)),
           fun j : Fin 1 ↦ c (finSumFinEquiv (Sum.inr j)))) := by
      ext c
      dsimp only [Function.comp_def, addSum]
      rw [← Fintype.sum_equiv finSumFinEquiv
        (fun s : Fin m ⊕ Fin 1 ↦ Sum.elim (fun i ↦ c (finSumFinEquiv (Sum.inl i)))
          (fun j ↦ c (finSumFinEquiv (Sum.inr j))) s)
        (fun i : Fin (m + 1) ↦ c i) (fun s ↦ by cases s <;> rfl),
        Fintype.sum_sum_type, Fin.sum_univ_one]
      simp
    have h1 : HasLaw (fun p : (Fin m → ℕ) × (Fin 1 → ℕ) ↦ ∑ i : Fin m, p.1 i)
        (poissonMeasure (m : ℝ≥0)) ((poissonPiMeasure m).prod (poissonPiMeasure 1)) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      change Measure.map ((fun u : Fin m → ℕ ↦ ∑ i : Fin m, u i) ∘ Prod.fst)
        ((poissonPiMeasure m).prod (poissonPiMeasure 1)) = _
      rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod]
      simp [ih.map_eq]
    have h2 : HasLaw (fun p : (Fin m → ℕ) × (Fin 1 → ℕ) ↦ p.2 0)
        (poissonMeasure (1 : ℝ≥0)) ((poissonPiMeasure m).prod (poissonPiMeasure 1)) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      change Measure.map ((fun v : Fin 1 → ℕ ↦ v 0) ∘ Prod.snd)
        ((poissonPiMeasure m).prod (poissonPiMeasure 1)) = _
      rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_snd_prod]
      simp only [measure_univ, one_smul]
      refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
      have hpre : ((fun v : Fin 1 → ℕ ↦ v 0) ⁻¹' ({k} : Set ℕ)) = {fun _ : Fin 1 ↦ k} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ congrFun h 0⟩
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        hpre, ← measureReal_def, poissonPiMeasure_real_singleton,
        show (poissonMeasure (1 : ℝ≥0)).real {k} =
          (poissonMeasure ((1 : ℕ) : ℝ≥0)).real {k} by simp,
        poissonMeasure_real_singleton_nat 1 k]
      simp
    have hind : IndepFun (fun p : (Fin m → ℕ) × (Fin 1 → ℕ) ↦ ∑ i : Fin m, p.1 i)
        (fun p : (Fin m → ℕ) × (Fin 1 → ℕ) ↦ p.2 0)
        ((poissonPiMeasure m).prod (poissonPiMeasure 1)) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      change ((poissonPiMeasure m).prod (poissonPiMeasure 1)).map
          (Prod.map (fun u : Fin m → ℕ ↦ ∑ i : Fin m, u i) (fun v : Fin 1 → ℕ ↦ v 0)) =
        (((poissonPiMeasure m).prod (poissonPiMeasure 1)).map
          ((fun u : Fin m → ℕ ↦ ∑ i : Fin m, u i) ∘ Prod.fst)).prod
          (((poissonPiMeasure m).prod (poissonPiMeasure 1)).map
            ((fun v : Fin 1 → ℕ ↦ v 0) ∘ Prod.snd))
      rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_fst_prod, Measure.map_snd_prod]
      simp only [measure_univ, one_smul]
      symm
      exact Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete
    have hsum_prod : HasLaw addSum (poissonMeasure ((m + 1 : ℕ) : ℝ≥0))
        ((poissonPiMeasure m).prod (poissonPiMeasure 1)) := by
      have hadd := hind.hasLaw_add_poissonMeasure h1 h2
      have hcast : ((m : ℝ≥0) + (1 : ℝ≥0)) = ((m + 1 : ℕ) : ℝ≥0) := by norm_cast
      rwa [hcast] at hadd
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hsplit]
    exact hsum_prod.map_eq

/-- Centered sum probability identity on `poissonPiMeasure m`: for any `x : ℤ`,
`(poissonPiMeasure m).real {c | ∑ i, (c i - 1) = x} = (poissonMeasure m).real {u | u - m = x}`. -/
theorem prob_sum_sub_eq_poissonPiMeasure (m : ℕ) (x : ℤ) :
    (poissonPiMeasure m).real {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = x} =
      (poissonMeasure (m : ℝ≥0)).real {u : ℕ | (u : ℤ) - (m : ℤ) = x} := by
  have hev : {c : Fin m → ℕ | ∑ i : Fin m, ((c i : ℤ) - 1) = x} =
      (fun c : Fin m → ℕ ↦ ∑ i : Fin m, c i) ⁻¹' {u : ℕ | (u : ℤ) - (m : ℤ) = x} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    simp_rw [sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg, mul_one, ← Nat.cast_sum]
  rw [hev, measureReal_def,
    ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    (hasLaw_sum_poissonPiMeasure m).map_eq, ← measureReal_def]

/-- Probability under `poissonPiMeasure m` that the centered Poisson walk remains nonnegative on
`1 ≤ j ≤ m` and terminates at level `d : ℕ`. -/
noncomputable def nonnegPoissonBridgeProb (m d : ℕ) : ℝ :=
  (poissonPiMeasure m).real
    {c : Fin m → ℕ |
      (∀ j, 1 ≤ j → j ≤ m → 0 ≤ walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) j) ∧
        walkPrefixSum (fun r : Fin m ↦ (c r : ℤ) - 1) m = (d : ℤ)}

/-- Probability under `poissonPiMeasure (a + 1)` that the centered Poisson walk first hits
`-(d + 1)` at step `a + 1`. -/
noncomputable def excursionSuffixHitProb (a d : ℕ) : ℝ :=
  (poissonPiMeasure (a + 1)).real
    {y : Fin (a + 1) → ℕ |
      IsFirstHitNeg (fun r : Fin (a + 1) ↦ (y r : ℤ) - 1) ((d : ℤ) + 1)}

/-- Nonnegativity of `ProbabilityTheory.nonnegPoissonBridgeProb`. -/
theorem nonnegPoissonBridgeProb_nonneg (m d : ℕ) : 0 ≤ nonnegPoissonBridgeProb m d :=
  measureReal_nonneg

/-- Nonnegativity of `ProbabilityTheory.excursionSuffixHitProb`. -/
theorem excursionSuffixHitProb_nonneg (a d : ℕ) : 0 ≤ excursionSuffixHitProb a d :=
  measureReal_nonneg

/-- Exact bridge identity at level `0`: `nonnegPoissonBridgeProb m 0 = exp 1 * borelWeight (m + 1)`.
-/
theorem nonnegPoissonBridgeProb_zero_eq (m : ℕ) :
    nonnegPoissonBridgeProb m 0 = Real.exp 1 * Combinatorics.borelWeight (m + 1) := by
  let Xm : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hbw : (poissonPiMeasure (m + 1)).real (Combinatorics.excursionEvent Xm) =
      Combinatorics.borelWeight (m + 1) :=
    Combinatorics.prob_poisson_excursion_eq_borelWeight
      (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin (m + 1) ↦ poissonMeasure 1) i).map_eq⟩)
  let A : Set (Fin m → ℕ) :=
    {u : Fin m → ℕ |
      (∀ j, 1 ≤ j → j ≤ m → 0 ≤ walkPrefixSum (fun r : Fin m ↦ (u r : ℤ) - 1) j) ∧
        walkPrefixSum (fun r : Fin m ↦ (u r : ℤ) - 1) m = 0}
  let B : Set (Fin 1 → ℕ) := {v : Fin 1 → ℕ | v 0 = 0}
  let split : (Fin (m + 1) → ℕ) → (Fin m → ℕ) × (Fin 1 → ℕ) := fun c ↦
    (fun i : Fin m ↦ c (finSumFinEquiv (Sum.inl i)),
     fun j : Fin 1 ↦ c (finSumFinEquiv (Sum.inr j)))
  have hev : Combinatorics.excursionEvent Xm = split ⁻¹' (A ×ˢ B) := by
    ext c
    rw [excursionEvent_iff_isFirstHitNeg_one, isFirstHitNeg_iff]
    simp only [Set.mem_preimage, Set.mem_prod, A, B, split, Set.mem_ofPred_eq]
    have hpref : ∀ j ≤ m,
        walkPrefixSum (fun r : Fin (m + 1) ↦ (Xm r c : ℤ) - 1) j =
          walkPrefixSum (fun r : Fin m ↦ (c (finSumFinEquiv (Sum.inl r)) : ℤ) - 1) j := by
      intro j hj
      rw [walkPrefixSum_nat_sub_one_eq _ (hj.trans (Nat.le_succ m)),
        walkPrefixSum_nat_sub_one_eq _ hj]
      congr 2
      exact_mod_cast (Finset.sum_bij (fun r _ ↦ (finSumFinEquiv (Sum.inl r) : Fin (m + 1)))
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h))
        (fun i hi ↦ by
          have hilt : i.val < m := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hj
          refine ⟨⟨i.val, hilt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, ?_⟩
          ext; simp)
        (fun _ _ ↦ rfl)).symm
    have hlast_eq : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (m + 1)) =
        ⟨m, Nat.lt_succ_self m⟩ := by
      ext; simp
    constructor
    · rintro ⟨h1, htot⟩
      have hm_le : ∀ j, 1 ≤ j → j ≤ m →
          0 ≤ walkPrefixSum (fun r : Fin m ↦ (c (finSumFinEquiv (Sum.inl r)) : ℤ) - 1) j := by
        intro j hj1 hjm
        have hp := h1 j hj1 (Nat.lt_succ_of_le hjm)
        rw [hpref j hjm] at hp
        omega
      have htot' := htot
      rw [walkPrefixSum_succ _ (Nat.lt_succ_self m), hpref m le_rfl] at htot'
      dsimp only [Xm] at htot'
      rw [← hlast_eq] at htot'
      have hm0 :
          0 ≤ walkPrefixSum (fun r : Fin m ↦ (c (finSumFinEquiv (Sum.inl r)) : ℤ) - 1) m := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp
        · exact hm_le m hmpos le_rfl
      have hc0 : (0 : ℤ) ≤ (c (finSumFinEquiv (Sum.inr 0)) : ℤ) := Nat.cast_nonneg _
      have hlast0 : c (finSumFinEquiv (Sum.inr 0)) = 0 := by omega
      have hsm0 :
          walkPrefixSum (fun r : Fin m ↦ (c (finSumFinEquiv (Sum.inl r)) : ℤ) - 1) m = 0 := by
        omega
      exact ⟨⟨hm_le, hsm0⟩, hlast0⟩
    · rintro ⟨⟨hm_le, hsm0⟩, hv0⟩
      refine ⟨fun j hj1 hjm1 ↦ ?_, ?_⟩
      · rw [hpref j (Nat.lt_succ_iff.mp hjm1)]
        have := hm_le j hj1 (Nat.lt_succ_iff.mp hjm1)
        omega
      · rw [walkPrefixSum_succ _ (Nat.lt_succ_self m), hpref m le_rfl, hsm0]
        dsimp only [Xm]
        rw [← hlast_eq, hv0]
        simp
  have hB : (poissonPiMeasure 1).real B = Real.exp (-1) := by
    have hB_eq : B = {fun _ : Fin 1 ↦ (0 : ℕ)} := by
      ext v
      simp only [B, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ congrFun h 0⟩
    rw [hB_eq, poissonPiMeasure_real_singleton]
    simp
  have hprod : (poissonPiMeasure (m + 1)).real (Combinatorics.excursionEvent Xm) =
      nonnegPoissonBridgeProb m 0 * Real.exp (-1) := by
    rw [hev, measureReal_def,
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      poissonPiMeasure_map_finSumFinEquiv m 1, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hB]
    rfl
  rw [hprod] at hbw
  calc nonnegPoissonBridgeProb m 0
      = (nonnegPoissonBridgeProb m 0 * Real.exp (-1)) * Real.exp 1 := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp 1 * Combinatorics.borelWeight (m + 1) := by rw [hbw, mul_comm]

/-- Janson upper bound on `ProbabilityTheory.excursionSuffixHitProb a d`. -/
theorem excursionSuffixHitProb_le_janson (a d : ℕ) :
    excursionSuffixHitProb a d ≤
      ((d + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))) := by
  have ha1 : 1 ≤ a + 1 := Nat.succ_pos a
  have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast ha1
  have hcyc := prob_isFirstHitNeg_eq_mul_prob_sum (P := poissonPiMeasure (a + 1)) ha1
    (ξ := fun r : Fin (a + 1) ↦ fun y : Fin (a + 1) → ℕ ↦ (y r : ℤ) - 1)
    Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun y r ↦ by have : (0 : ℤ) ≤ y r := Nat.cast_nonneg _; omega)
    (fun r ↦ by
      have hperm : (fun y : Fin (a + 1) → ℕ ↦ cyclicShiftFin (fun i ↦ (y i : ℤ) - 1) r) =
          (fun y : Fin (a + 1) → ℕ ↦ fun i ↦ (y i : ℤ) - 1) ∘
            (fun y : Fin (a + 1) → ℕ ↦ cyclicShiftFin y r) := rfl
      rw [hperm, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      refine congrArg (Measure.map _) ?_
      let μ_shift : Measure (Fin (a + 1) → ℕ) :=
        (poissonPiMeasure (a + 1)).map (fun y : Fin (a + 1) → ℕ ↦ cyclicShiftFin y r)
      have hprob : IsProbabilityMeasure μ_shift :=
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
      change μ_shift = poissonPiMeasure (a + 1)
      refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
      have hpre :
          ((fun y : Fin (a + 1) → ℕ ↦ cyclicShiftFin y r) ⁻¹' ({c} : Set (Fin (a + 1) → ℕ))) =
            {cyclicShiftFin c (-r)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, cyclicShiftFin_add, add_neg_cancel, cyclicShiftFin_zero],
          fun h ↦ by rw [h, cyclicShiftFin_add, neg_add_cancel, cyclicShiftFin_zero]⟩
      dsimp only [μ_shift]
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c),
        hpre, ← measureReal_def, poissonPiMeasure_real_singleton, poissonPiMeasure_real_singleton]
      congr 1
      exact Fintype.prod_equiv (cyclicShiftFinPerm (-r)) _ _ fun _ ↦ rfl)
    (m := d + 1) (Nat.succ_pos d)
  have hsum_eq : (poissonPiMeasure (a + 1)).real
      {y : Fin (a + 1) → ℕ | ∑ r : Fin (a + 1), ((y r : ℤ) - 1) = -((d + 1 : ℕ) : ℤ)} =
      (poissonMeasure ((a + 1 : ℕ) : ℝ≥0)).real
        {u : ℕ | (u : ℤ) - ((a + 1 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ)} :=
    prob_sum_sub_eq_poissonPiMeasure (a + 1) (-((d + 1 : ℕ) : ℤ))
  have hjanson : (poissonMeasure ((a + 1 : ℕ) : ℝ≥0)).real
      {u : ℕ | (u : ℤ) - ((a + 1 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ)} ≤
      ((a + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))) := by
    have hsub :
        ({u : ℕ | (u : ℤ) - ((a + 1 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ)} : Set ℕ).Subsingleton := by
      intro u₁ hu₁ u₂ hu₂
      simp only [Set.mem_ofPred_eq] at hu₁ hu₂
      omega
    rcases hsub.eq_empty_or_singleton with hemp | ⟨u₀, hsing⟩
    · rw [hemp, measureReal_empty]
      positivity
    · have hu₀ : (u₀ : ℤ) - ((a + 1 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) := by
        have hmem : u₀ ∈ ({u₀} : Set ℕ) := rfl
        rw [← hsing] at hmem
        exact hmem
      rw [hsing]
      exact poissonMeasure_real_singleton_le_janson ha1 hu₀
  have hex_eq : excursionSuffixHitProb a d =
      (poissonPiMeasure (a + 1)).real
        {y : Fin (a + 1) → ℕ |
          IsFirstHitNeg (fun r : Fin (a + 1) ↦ (y r : ℤ) - 1) ((d + 1 : ℕ) : ℤ)} := by
    dsimp only [excursionSuffixHitProb]
    push_cast
    rfl
  rw [← hex_eq, mul_comm] at hcyc
  have hcyc' : excursionSuffixHitProb a d =
      (((d + 1 : ℕ) : ℝ) * (poissonPiMeasure (a + 1)).real
        {ω : Fin (a + 1) → ℕ | ∑ i : Fin (a + 1), ((ω i : ℤ) - 1) = -((d + 1 : ℕ) : ℤ)}) /
        ((a + 1 : ℕ) : ℝ) :=
    (eq_div_iff ha_pos.ne').mpr hcyc
  rw [hcyc', hsum_eq]
  calc (((d + 1 : ℕ) : ℝ) * (poissonMeasure ((a + 1 : ℕ) : ℝ≥0)).real
          {u : ℕ | (u : ℤ) - ((a + 1 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ)}) / ((a + 1 : ℕ) : ℝ)
      ≤ (((d + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))))) /
            ((a + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjanson (by positivity)) ha_pos.le
    _ = ((d + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))) := by
          have hrpow : ((a + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / ((a + 1 : ℕ) : ℝ) =
              ((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ha_pos]
            congr 1; norm_num
          calc (((d + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))))) /
                  ((a + 1 : ℕ) : ℝ)
              = ((d + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / ((a + 1 : ℕ) : ℝ)) *
                  Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))) := by ring
            _ = ((d + 1 : ℕ) : ℝ) * (((a + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
                  Real.exp (-((d + 1 : ℕ) : ℝ) ^ 2 / (4 * ((a + 1 : ℕ) : ℝ))) := by rw [hrpow]

/-- Joint pushforward of `m` mutually independent `Poisson(1)` random variables equals
`ProbabilityTheory.poissonPiMeasure m`. -/
theorem map_pi_eq_poissonPiMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : Fin m → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    P.map (fun ω i ↦ X i ω) = poissonPiMeasure m := by
  let _ := hindep.isProbabilityMeasure
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable).mp hindep,
    poissonPiMeasure_def]
  congr 1
  funext i
  exact (hlaw i).map_eq

private lemma prob_excursion_and_walk_eq_pi {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (d : ℕ) :
    (poissonPiMeasure (n + 1)).real
        (Combinatorics.excursionEvent (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) ∩
          {c : Fin (n + 1) → ℕ |
            centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) k c =
              (d : ℤ)}) =
      nonnegPoissonBridgeProb k d * excursionSuffixHitProb (n - k) d := by
  let a := n - k
  have hka : k + (a + 1) = n + 1 := by omega
  let e : Fin (k + (a + 1)) ≃ Fin (n + 1) := finCongr hka
  let split : (Fin (n + 1) → ℕ) → (Fin k → ℕ) × (Fin (a + 1) → ℕ) := fun c ↦
    (fun i : Fin k ↦ c (e (finSumFinEquiv (Sum.inl i))),
     fun j : Fin (a + 1) ↦ c (e (finSumFinEquiv (Sum.inr j))))
  have hmap_split : (poissonPiMeasure (n + 1)).map split =
      (poissonPiMeasure k).prod (poissonPiMeasure (a + 1)) := by
    let reidx : (Fin (n + 1) → ℕ) → (Fin (k + (a + 1)) → ℕ) := fun c t ↦ c (e t)
    have hcomp : split =
        (fun c' : Fin (k + (a + 1)) → ℕ ↦
          (fun i : Fin k ↦ c' (finSumFinEquiv (Sum.inl i)),
           fun j : Fin (a + 1) ↦ c' (finSumFinEquiv (Sum.inr j)))) ∘ reidx := rfl
    have hmap_re : (poissonPiMeasure (n + 1)).map reidx = poissonPiMeasure (k + (a + 1)) := by
      let reEquiv : (Fin (n + 1) → ℕ) ≃ (Fin (k + (a + 1)) → ℕ) :=
        { toFun := reidx
          invFun := fun c' r ↦ c' (e.symm r)
          left_inv := fun c ↦ by ext r; simp [reidx]
          right_inv := fun c' ↦ by ext t; simp [reidx] }
      have hprob : IsProbabilityMeasure ((poissonPiMeasure (n + 1)).map reidx) :=
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
          inferInstance
      refine Measure.ext_of_measureReal_singleton fun c' ↦ ?_
      have hpre : reidx ⁻¹' ({c'} : Set (Fin (k + (a + 1)) → ℕ)) = {reEquiv.symm c'} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h]; exact (reEquiv.symm_apply_apply c).symm,
          fun h ↦ by rw [h]; exact reEquiv.apply_symm_apply c'⟩
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton c'),
        hpre, ← measureReal_def, poissonPiMeasure_real_singleton, poissonPiMeasure_real_singleton]
      have hfac : (∏ r : Fin (n + 1), (((reEquiv.symm c' r).factorial : ℝ))) =
          ∏ t : Fin (k + (a + 1)), ((c' t).factorial : ℝ) :=
        (Fintype.prod_equiv e (fun t ↦ (((reEquiv.symm c' (e t)).factorial : ℝ)))
          (fun r ↦ (((reEquiv.symm c' r).factorial : ℝ))) (fun _ ↦ rfl)).symm.trans
          (Finset.prod_congr rfl fun t _ ↦ by simp [reEquiv])
      rw [hfac, show ((n + 1 : ℕ) : ℝ) = ((k + (a + 1) : ℕ) : ℝ) by exact_mod_cast hka.symm]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_re,
      poissonPiMeasure_map_finSumFinEquiv k (a + 1)]
  let A : Set (Fin k → ℕ) :=
    {u : Fin k → ℕ |
      (∀ j, 1 ≤ j → j ≤ k → 0 ≤ walkPrefixSum (fun r : Fin k ↦ (u r : ℤ) - 1) j) ∧
        walkPrefixSum (fun r : Fin k ↦ (u r : ℤ) - 1) k = (d : ℤ)}
  let B : Set (Fin (a + 1) → ℕ) :=
    {v : Fin (a + 1) → ℕ |
      IsFirstHitNeg (fun r : Fin (a + 1) ↦ (v r : ℤ) - 1) ((d : ℤ) + 1)}
  have hev :
      (Combinatorics.excursionEvent (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) ∩
        {c : Fin (n + 1) → ℕ |
          centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) k c =
            (d : ℤ)}) =
      split ⁻¹' (A ×ˢ B) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, A, B, split, Set.mem_ofPred_eq]
    rw [excursionEvent_iff_isFirstHitNeg_one, isFirstHitNeg_iff, isFirstHitNeg_iff]
    have hpref : ∀ j ≤ k,
        centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) j c =
          walkPrefixSum (fun r : Fin k ↦ (c (e (finSumFinEquiv (Sum.inl r))) : ℤ) - 1) j := by
      intro j hj
      rw [centeredPoissonWalk_def, walkPrefixSum_nat_sub_one_eq _ (by omega),
        walkPrefixSum_nat_sub_one_eq _ hj]
      congr 2
      exact_mod_cast (Finset.sum_bij (fun r _ ↦ (e (finSumFinEquiv (Sum.inl r)) : Fin (n + 1)))
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hval : (e (finSumFinEquiv (Sum.inl r)) : Fin (n + 1)).val = r.val := by simp [e]
          rw [hval]; exact (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (e.injective h)))
        (fun i hi ↦ by
          have hilt : i.val < k := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hj
          refine ⟨⟨i.val, hilt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, ?_⟩
          ext; simp [e])
        (fun _ _ ↦ rfl)).symm
    have hsuff : ∀ t ≤ a + 1,
        centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) (k + t) c =
          centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) k c +
            walkPrefixSum (fun r : Fin (a + 1) ↦ (c (e (finSumFinEquiv (Sum.inr r))) : ℤ) - 1)
              t := by
      intro t ht
      rw [centeredPoissonWalk_def, centeredPoissonWalk_def,
        walkPrefixSum_nat_sub_one_eq _ (by omega),
        walkPrefixSum_nat_sub_one_eq _ (by omega),
        walkPrefixSum_nat_sub_one_eq _ ht]
      have hsum_split : (∑ r : Fin (n + 1) with r.val < k + t, c r) =
          (∑ r : Fin (n + 1) with r.val < k, c r) +
            ∑ j : Fin (a + 1) with j.val < t, c (e (finSumFinEquiv (Sum.inr j))) := by
        have hdisj : Disjoint (Finset.univ.filter fun r : Fin (n + 1) ↦ r.val < k)
            (Finset.univ.filter fun r : Fin (n + 1) ↦ k ≤ r.val ∧ r.val < k + t) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion : (Finset.univ.filter fun r : Fin (n + 1) ↦ r.val < k + t) =
            (Finset.univ.filter fun r : Fin (n + 1) ↦ r.val < k) ∪
              (Finset.univ.filter fun r : Fin (n + 1) ↦ k ≤ r.val ∧ r.val < k + t) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        symm
        refine Finset.sum_bij (fun j _ ↦ (e (finSumFinEquiv (Sum.inr j)) : Fin (n + 1)))
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hval : (e (finSumFinEquiv (Sum.inr j)) : Fin (n + 1)).val = k + j.val := by
                simp [e]
            have hjt : j.val < t := (Finset.mem_filter.mp hj).2
            omega⟩)
          (fun _ _ _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective (e.injective h)))
          (fun r hr ↦ by
            have hbounds := (Finset.mem_filter.mp hr).2
            have hjlt : r.val - k < a + 1 := by omega
            refine ⟨⟨r.val - k, hjlt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            ext; simp [e]; omega)
          (fun _ _ ↦ rfl)
      have hsum_splitZ : ((∑ r : Fin (n + 1) with r.val < k + t, c r : ℕ) : ℤ) =
          ((∑ r : Fin (n + 1) with r.val < k, c r : ℕ) : ℤ) +
            ((∑ j : Fin (a + 1) with j.val < t, c (e (finSumFinEquiv (Sum.inr j))) : ℕ) : ℤ) := by
        exact_mod_cast hsum_split
      push_cast [hsum_splitZ]
      ring
    constructor
    · rintro ⟨⟨h1, htot⟩, hSk⟩
      refine ⟨⟨fun j hj1 hjk ↦ ?_, ?_⟩, ⟨fun t ht1 hta ↦ ?_, ?_⟩⟩
      · have hp := h1 j hj1 (by omega)
        change -1 < centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) j c
          at hp
        rw [hpref j hjk] at hp
        omega
      · rw [← hpref k le_rfl]
        exact hSk
      · have hp := h1 (k + t) (by omega) (by omega)
        change -1 < centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i)
          (k + t) c at hp
        rw [hsuff t hta.le, hSk] at hp
        omega
      · have htot' : centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i)
            (k + (a + 1)) c = -1 := by
          rw [hka]
          exact htot
        rw [hsuff (a + 1) le_rfl, hSk] at htot'
        omega
    · rintro ⟨⟨hm_le, hSk⟩, ⟨hsuff_pos, hsuff_tot⟩⟩
      have hSk' : centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) k c =
          (d : ℤ) := (hpref k le_rfl).trans hSk
      refine ⟨⟨fun m hm1 hmn1 ↦ ?_, ?_⟩, hSk'⟩
      · rcases le_or_gt m k with hmk | hkm
        · change -1 < centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) m c
          rw [hpref m hmk]
          have := hm_le m hm1 hmk
          omega
        · have ht1 : 1 ≤ m - k := by omega
          have hta : m - k < a + 1 := by omega
          have hp := hsuff_pos (m - k) ht1 hta
          have hstep := hsuff (m - k) hta.le
          rw [show k + (m - k) = m by omega, hSk'] at hstep
          change -1 < centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) m c
          omega
      · have hstep := hsuff (a + 1) le_rfl
        have hstep_eq :
            centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i) (n + 1) c =
              centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i)
                (k + (a + 1)) c := by
          rw [hka]
        have htot' : centeredPoissonWalk (fun (i : Fin (n + 1)) (c : Fin (n + 1) → ℕ) ↦ c i)
            (n + 1) c = -1 := by
          rw [hstep_eq, hstep, hSk', hsuff_tot]
          ring
        exact htot'
  rw [hev, measureReal_def,
    ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    hmap_split, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rfl

/-- **Excursion split formula at time `k`**: for `1 ≤ k ≤ n` and `d : ℕ`,
`P_n(S_k = d) = (nonnegPoissonBridgeProb k d * excursionSuffixHitProb (n - k) d) /
  borelWeight (n + 1)`.
-/
theorem prob_cond_excursion_centeredPoissonWalk_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (d : ℕ) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (P[| Combinatorics.excursionEvent X]).real
        {ω | centeredPoissonWalk X k ω = (d : ℤ)} =
      (nonnegPoissonBridgeProb k d * excursionSuffixHitProb (n - k) d) /
        Combinatorics.borelWeight (n + 1) := by
  let _ := hindep.isProbabilityMeasure
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hXae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hnull_s : NullMeasurableSet {ω | centeredPoissonWalk X k ω = (d : ℤ)}
      (P.restrict (Combinatorics.excursionEvent X)) := by
    have heq : {ω | centeredPoissonWalk X k ω = (d : ℤ)} =
        (fun ω i ↦ X i ω) ⁻¹' {c | centeredPoissonWalk canonX k c = (d : ℤ)} := by
      ext ω; simp [centeredPoissonWalk_def, canonX]
    rw [heq]
    exact (hXae.mono_measure Measure.restrict_le_self).nullMeasurableSet_preimage
      MeasurableSet.of_discrete
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ hnull_s, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, inv_mul_eq_div,
    Combinatorics.prob_poisson_excursion_eq_borelWeight hindep hlaw]
  congr 1
  have hpre : ({ω | centeredPoissonWalk X k ω = (d : ℤ)} ∩ Combinatorics.excursionEvent X) =
      (fun ω i ↦ X i ω) ⁻¹'
        (Combinatorics.excursionEvent canonX ∩ {c | centeredPoissonWalk canonX k c = (d : ℤ)}) := by
    ext ω
    simp [Combinatorics.mem_excursionEvent, centeredPoissonWalk_def, canonX, and_comm]
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hXae MeasurableSet.of_discrete,
    map_pi_eq_poissonPiMeasure hindep hlaw, ← measureReal_def]
  exact prob_excursion_and_walk_eq_pi hk1 hkn d

end CenteredPoissonWalk

end ProbabilityTheory

