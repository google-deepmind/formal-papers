module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.BorelCantelli.KochenStone
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Exponential Contraction Drift, Sub-Convex MGF Averaging, and Asymptotic Tail Bounds

This module develops four reusable tools under standard Lean axioms for discrete-time
exponential-moment and contraction-drift arguments:

1. **Geometric contraction drift recurrences** (`PaperLib.Real` and
   `PaperLib.ProbabilityTheory`): closed-form and threshold bounds for real sequences satisfying
   `u (k + 1) ≤ α * u k + β` from `s`, lifted to conditional-expectation drift
   `P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β` on finite measure and probability spaces.
2. **Convex and sharp sub-convex exponential MGF averaging** (`PaperLib.ProbabilityTheory`): Jensen
   averaging for exact convex weights (`∑ i ∈ s, a i = 1`, arbitrary `C`), sharp sub-convex
   weights (`∑ i ∈ s, a i ≤ 1`, `1 ≤ C` or `1 < C`, covering `s = ∅`), `L¹`-normalized
   absolute-sum bounds, and sharpness counterexamples for `C ≤ 1` and `C < 1`.
3. **Parameterized exponential power and convex secant bounds** (`PaperLib.Real`): general
   Bernoulli-exponential power estimates `(1 + u) ^ s ≤ Real.exp ((s : ℝ) * u)`, convex secant
   bounds for `Real.exp α - 1` on `[0, c]`, and shifted binomial MGF inequalities
   `(1 + a * (Real.exp α - 1)) ^ s ≤ Real.exp (a * (s : ℝ) * (Real.exp α - 1))` and
   `Real.exp (2 * a * (s : ℝ) * α)` on `[0, 1]`.
4. **Asymptotic normalizing-sequence and polylogarithmic Borel–Cantelli bridge**: almost-sure
   eventual bounds, `EReal` limsup bounds, and real limsup bounds (`IsBoundedUnder` /
   `IsCoboundedUnder`) for any eventually positive normalizing sequence `w : ℕ → ℝ`, together with
   specializations at scales `(Real.logb b n) ^ p` (`1 < b`) and `(Real.log n) ^ p` and
   logarithmic exponential-decay summability (`PaperLib.Real.summable_exp_neg_mul_logb`,
   `PaperLib.Real.summable_exp_neg_mul_log`).

## Main declarations

* `PaperLib.Real.le_geom_sum_of_step_le_from`,
  `PaperLib.Real.le_geom_sum_of_step_le`,
  `PaperLib.Real.le_of_step_le_from`,
  `PaperLib.Real.lt_of_step_le_from`,
  `PaperLib.Real.lt_of_step_le_from_of_lt`,
  `PaperLib.Real.lt_of_step_le_from_of_pos_of_lt`
* `PaperLib.Real.one_add_pow_le_exp_mul`,
  `PaperLib.Real.exp_sub_one_le_div_mul`,
  `PaperLib.Real.one_add_mul_exp_sub_one_pow_le_exp`,
  `PaperLib.Real.one_add_mul_exp_sub_one_pow_le_exp_of_le_one`,
  `PaperLib.Real.summable_exp_neg_mul_logb`,
  `PaperLib.Real.summable_exp_neg_mul_log`
* `PaperLib.ProbabilityTheory.integral_succ_le_of_condExp_le_of_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.integral_le_geom_sum_of_condExp_le_from_of_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.integral_le_of_condExp_le_from_of_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.integral_lt_of_condExp_le_from_of_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.integral_lt_of_condExp_le_from_of_lt_of_isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.integral_le_geom_sum_of_condExp_le_from`,
  `PaperLib.ProbabilityTheory.integral_le_geom_sum_of_condExp_le`,
  `PaperLib.ProbabilityTheory.integral_le_of_condExp_le_from`,
  `PaperLib.ProbabilityTheory.integral_lt_of_condExp_le_from`,
  `PaperLib.ProbabilityTheory.integral_lt_of_condExp_le_from_of_lt`
* `PaperLib.ProbabilityTheory.integral_exp_mul_sum_le_of_sum_eq_one`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sum_lt_of_sum_eq_one`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sum_le_of_sum_le_one`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_sum_lt_of_sum_le_one`,
  `PaperLib.ProbabilityTheory.integral_exp_div_mul_abs_sum_le`,
  `PaperLib.ProbabilityTheory.integral_exp_div_mul_abs_sum_lt`,
  `PaperLib.ProbabilityTheory.not_integral_exp_mul_subconvex_lt_of_le_one`,
  `PaperLib.ProbabilityTheory.not_integral_exp_mul_subconvex_le_of_lt_one`
* `PaperLib.ProbabilityTheory.ae_forall_pos_eventually_div_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_ereal_limsup_div_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_limsup_real_div_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_limsup_real_div_le_of_nonneg_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_forall_pos_eventually_div_logb_pow_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_ereal_limsup_div_logb_pow_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_limsup_real_div_logb_pow_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_limsup_real_div_logb_pow_le_of_nonneg_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_forall_pos_eventually_div_log_pow_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_ereal_limsup_div_log_pow_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_limsup_real_div_log_pow_le_of_tail_bound`,
  `PaperLib.ProbabilityTheory.ae_limsup_real_div_log_pow_le_of_nonneg_of_tail_bound`

## References

* B. Hajek, *Hitting-time and occupation-time bounds implied by drift analysis with applications*,
  Adv. in Appl. Probab. 14 (1982), no. 3, 502–525, `doi:10.1017/s0001867800020619`.
* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511813658`.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993,
  `doi:10.1007/978-1-4471-3267-7`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.Real

/-! ### Geometric contraction drift recurrences -/

section GeometricContractionDrift

/-- Closed-form geometric-series bound from index `s ≤ n` for a real sequence satisfying
`u (k + 1) ≤ α * u k + β` with `0 ≤ α` and `α ≠ 1`. -/
theorem le_geom_sum_of_step_le_from {u : ℕ → ℝ} {α β : ℝ} {s n : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≠ 1) (hsn : s ≤ n)
    (hstep : ∀ k, s ≤ k → k < n → u (k + 1) ≤ α * u k + β) :
    u n ≤ (1 - α ^ (n - s)) * (β / (1 - α)) + α ^ (n - s) * u s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsn
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (Nat.le_add_right s d) fun k hsk hk ↦
      hstep k hsk (lt_trans hk (Nat.lt_succ_self _))
    have hcur := hstep (s + d) (Nat.le_add_right s d) (Nat.lt_succ_self _)
    have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    calc u (s + (d + 1)) = u ((s + d) + 1) := by ring_nf
      _ ≤ α * u (s + d) + β := hcur
      _ ≤ α * ((1 - α ^ d) * (β / (1 - α)) + α ^ d * u s) + β :=
          add_le_add_left (mul_le_mul_of_nonneg_left hprev hα0) β
      _ = (1 - α ^ (d + 1)) * (β / (1 - α)) + α ^ (d + 1) * u s := by
          field_simp
          ring

/-- Closed-form geometric-series bound from `0` for `u (k + 1) ≤ α * u k + β`. -/
theorem le_geom_sum_of_step_le {u : ℕ → ℝ} {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≠ 1) (n : ℕ)
    (hstep : ∀ k < n, u (k + 1) ≤ α * u k + β) :
    u n ≤ (1 - α ^ n) * (β / (1 - α)) + α ^ n * u 0 := by
  simpa only [Nat.sub_zero] using
    le_geom_sum_of_step_le_from hα0 hα1 (Nat.zero_le n) fun k _ hk ↦ hstep k hk

/-- Invariant upper bound under affine contraction drift for `0 ≤ α < 1`, `u s ≤ M`, and
`β / (1 - α) ≤ M`. -/
theorem le_of_step_le_from {u : ℕ → ℝ} {α β M : ℝ} {s : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hstep : ∀ k, s ≤ k → u (k + 1) ≤ α * u k + β)
    (hus : u s ≤ M) (hM : β / (1 - α) ≤ M) :
    ∀ n, s ≤ n → u n ≤ M := fun n hsn ↦ by
  have hgeom := le_geom_sum_of_step_le_from hα0 hα1.ne hsn fun k hsk _ ↦ hstep k hsk
  have h1 : (1 - α ^ (n - s)) * (β / (1 - α)) ≤ (1 - α ^ (n - s)) * M :=
    mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr (pow_le_one₀ hα0 hα1.le))
  have h2 : α ^ (n - s) * u s ≤ α ^ (n - s) * M :=
    mul_le_mul_of_nonneg_left hus (pow_nonneg hα0 _)
  linarith

/-- Strict threshold preservation at later times `n > s` for `0 ≤ α < 1`, `u s ≤ M`, and
`β < (1 - α) * M`. -/
theorem lt_of_step_le_from {u : ℕ → ℝ} {α β M : ℝ} {s : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hstep : ∀ k, s ≤ k → u (k + 1) ≤ α * u k + β)
    (hus : u s ≤ M) (hM : β < (1 - α) * M) :
    ∀ n, s < n → u n < M := fun n hsn ↦ by
  have hgeom := le_geom_sum_of_step_le_from hα0 hα1.ne hsn.le fun k hsk _ ↦ hstep k hsk
  have hpow_lt : α ^ (n - s) < 1 := pow_lt_one₀ hα0 hα1 (Nat.sub_pos_of_lt hsn).ne'
  have hMdiv : β / (1 - α) < M := (div_lt_iff₀ (sub_pos.mpr hα1)).mpr (by linarith)
  have h1 : (1 - α ^ (n - s)) * (β / (1 - α)) < (1 - α ^ (n - s)) * M :=
    mul_lt_mul_of_pos_left hMdiv (sub_pos.mpr hpow_lt)
  have h2 : α ^ (n - s) * u s ≤ α ^ (n - s) * M :=
    mul_le_mul_of_nonneg_left hus (pow_nonneg hα0 _)
  linarith

/-- Strict threshold preservation for all `n ≥ s` when `0 ≤ α < 1`, `u s < M`, and
`β < (1 - α) * M`. -/
theorem lt_of_step_le_from_of_lt {u : ℕ → ℝ} {α β M : ℝ} {s : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hstep : ∀ k, s ≤ k → u (k + 1) ≤ α * u k + β)
    (hus : u s < M) (hM : β < (1 - α) * M) :
    ∀ n, s ≤ n → u n < M := fun n hsn ↦ by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · exact hus
  · exact lt_of_step_le_from hα0 hα1 hstep hus.le hM n hlt

/-- Strict threshold preservation for all `n ≥ s` when `0 < α < 1`, `u s < M`, and
`β / (1 - α) ≤ M`. -/
theorem lt_of_step_le_from_of_pos_of_lt {u : ℕ → ℝ} {α β M : ℝ} {s : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hstep : ∀ k, s ≤ k → u (k + 1) ≤ α * u k + β)
    (hus : u s < M) (hM : β / (1 - α) ≤ M) :
    ∀ n, s ≤ n → u n < M := fun n hsn ↦ by
  have hgeom := le_geom_sum_of_step_le_from hα0.le hα1.ne hsn fun k hsk _ ↦ hstep k hsk
  have h1 : (1 - α ^ (n - s)) * (β / (1 - α)) ≤ (1 - α ^ (n - s)) * M :=
    mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr (pow_le_one₀ hα0.le hα1.le))
  have h2 : α ^ (n - s) * u s < α ^ (n - s) * M :=
    mul_lt_mul_of_pos_left hus (pow_pos hα0 _)
  linarith

end GeometricContractionDrift

/-! ### Parameterized exponential power and convex secant bounds -/

section ExponentialPowerBounds

/-- Elementary Bernoulli–exponential power inequality: for `-1 ≤ u` and `s : ℕ`,
`(1 + u) ^ s ≤ Real.exp ((s : ℝ) * u)`. -/
theorem one_add_pow_le_exp_mul {u : ℝ} (hu : -1 ≤ u) (s : ℕ) :
    (1 + u) ^ s ≤ Real.exp ((s : ℝ) * u) := by
  have hbase : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow : (1 + u) ^ s ≤ Real.exp u ^ s := pow_le_pow_left₀ (by linarith) hbase s
  rwa [← Real.exp_natCast_mul] at hpow

/-- Convex secant upper bound for `Real.exp α - 1` on `[0, c]`: for `0 < c` and `0 ≤ α ≤ c`,
`Real.exp α - 1 ≤ ((Real.exp c - 1) / c) * α`. -/
theorem exp_sub_one_le_div_mul {c α : ℝ} (hc : 0 < c) (hα0 : 0 ≤ α) (hαc : α ≤ c) :
    Real.exp α - 1 ≤ ((Real.exp c - 1) / c) * α := by
  have hw0 : 0 ≤ 1 - α / c := sub_nonneg.mpr ((div_le_one hc).mpr hαc)
  have hw1 : 0 ≤ α / c := div_nonneg hα0 hc.le
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ c) hw0 hw1 (by ring)
  have hpt : (1 - α / c) • (0 : ℝ) + (α / c) • c = α := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ α hc.ne'
  rw [hpt] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
  have hrhs : (1 - α / c) + (α / c) * Real.exp c - 1 = ((Real.exp c - 1) / c) * α := by
    field_simp [hc.ne']
    ring
  linarith

/-- Parameterized binomial-to-exponential MGF upper bound: whenever `-1 ≤ a * (Real.exp α - 1)`
and `s : ℕ`, `(1 + a * (Real.exp α - 1)) ^ s ≤ Real.exp (a * (s : ℝ) * (Real.exp α - 1))`. -/
theorem one_add_mul_exp_sub_one_pow_le_exp {a α : ℝ}
    (ha : -1 ≤ a * (Real.exp α - 1)) (s : ℕ) :
    (1 + a * (Real.exp α - 1)) ^ s ≤ Real.exp (a * (s : ℝ) * (Real.exp α - 1)) := by
  simpa only [mul_assoc, mul_left_comm (s : ℝ) a] using one_add_pow_le_exp_mul ha s

/-- Linearized exponential MGF bound on `[0, 1]`: for `0 ≤ a`, `0 ≤ α ≤ 1`, and `s : ℕ`,
`(1 + a * (Real.exp α - 1)) ^ s ≤ Real.exp (2 * a * (s : ℝ) * α)`. -/
theorem one_add_mul_exp_sub_one_pow_le_exp_of_le_one {a α : ℝ}
    (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : ℕ) :
    (1 + a * (Real.exp α - 1)) ^ s ≤ Real.exp (2 * a * (s : ℝ) * α) := by
  have hexp_nonneg : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα0)
  have hbase := one_add_mul_exp_sub_one_pow_le_exp (a := a) (α := α)
    (by linarith [mul_nonneg ha hexp_nonneg]) s
  have hsec : Real.exp α - 1 ≤ 2 * α := by
    have h := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hα0])
    rw [abs_of_nonneg hα0] at h
    exact (abs_le.mp h).2
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hmul : a * (s : ℝ) * (Real.exp α - 1) ≤ a * (s : ℝ) * (2 * α) :=
    mul_le_mul_of_nonneg_left hsec (by positivity)
  linarith

end ExponentialPowerBounds

/-! ### Logarithmic exponential-decay summability -/

section LogarithmicSummability

/-- Summability criterion for base-`b` (`1 < b`) logarithmic exponential decay: whenever
`Real.log b < r`, `n ↦ C * Real.exp (-r * Real.logb b n)` is summable on `ℕ`. -/
theorem summable_exp_neg_mul_logb {b : ℝ} (hb : 1 < b) {r : ℝ} (hr : Real.log b < r)
    (C : ℝ) : Summable (fun n : ℕ ↦ C * Real.exp (-r * Real.logb b n)) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hexp_lt : -r / Real.log b < -1 := by rw [div_lt_iff₀ hlogb]; linarith
  have hrpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (-r / Real.log b))) :=
    Real.summable_nat_rpow.mpr hexp_lt
  have hshift : Summable (fun k : ℕ ↦ Real.exp (-r * Real.logb b ((k + 1 : ℕ) : ℝ))) := by
    refine ((summable_nat_add_iff 1).mpr hrpow).congr fun k ↦ ?_
    have hk0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [Real.rpow_def_of_pos hk0, Real.logb]
    congr 1
    ring
  exact ((summable_nat_add_iff 1).mp hshift).mul_left C

/-- Summability criterion for natural-logarithmic exponential decay: whenever `1 < r`,
`n ↦ C * Real.exp (-r * Real.log n)` is summable on `ℕ`. -/
theorem summable_exp_neg_mul_log {r : ℝ} (hr : 1 < r) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * Real.exp (-r * Real.log n)) := by
  have h := summable_exp_neg_mul_logb (b := Real.exp 1)
    (Real.one_lt_exp_iff.mpr one_pos) (by simpa only [Real.log_exp] using hr) C
  simpa only [Real.logb, Real.log_exp, div_one] using h

end LogarithmicSummability

end PaperLib.Real

namespace PaperLib.ProbabilityTheory

/-! ### Conditional-expectation contraction drift -/

section CondExpDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Single-step expectation recurrence on a finite measure space from an almost-sure conditional
expectation drift inequality `P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β`. -/
theorem integral_succ_le_of_condExp_le_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {α β : ℝ} {k : ℕ}
    (hXk : Integrable (X k) P) (hXsucc : Integrable (X (k + 1)) P)
    (hcond : P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β) :
    ∫ ω, X (k + 1) ω ∂P ≤ α * ∫ ω, X k ω ∂P + β * P.real Set.univ := by
  have hint_rhs : Integrable (fun ω ↦ α * X k ω + β) P :=
    (hXk.const_mul α).add (integrable_const β)
  have hce : ∫ ω, P[X (k + 1) | ℱ k] ω ∂P = ∫ ω, X (k + 1) ω ∂P := by
    simpa only [setIntegral_univ] using setIntegral_condExp (ℱ.le k) hXsucc MeasurableSet.univ
  calc ∫ ω, X (k + 1) ω ∂P
      = ∫ ω, P[X (k + 1) | ℱ k] ω ∂P := hce.symm
    _ ≤ ∫ ω, (α * X k ω + β) ∂P := integral_mono_ae integrable_condExp hint_rhs hcond
    _ = α * ∫ ω, X k ω ∂P + β * P.real Set.univ := by
        rw [integral_add (hXk.const_mul α) (integrable_const β), integral_const_mul,
          integral_const, smul_eq_mul, mul_comm (P.real Set.univ) β]

/-- Finite-measure geometric-series expectation bound from `s ≤ n` under conditional-expectation
contraction drift. -/
theorem integral_le_geom_sum_of_condExp_le_from_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {α β : ℝ} {s n : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≠ 1) (hsn : s ≤ n)
    (hX_int : ∀ k, s ≤ k → k ≤ n → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → k < n → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β) :
    ∫ ω, X n ω ∂P ≤
      (1 - α ^ (n - s)) * ((β * P.real Set.univ) / (1 - α)) +
        α ^ (n - s) * ∫ ω, X s ω ∂P :=
  PaperLib.Real.le_geom_sum_of_step_le_from (u := fun k ↦ ∫ ω, X k ω ∂P) hα0 hα1 hsn
    fun k hsk hkn ↦
      integral_succ_le_of_condExp_le_of_isFiniteMeasure
        (hX_int k hsk hkn.le) (hX_int (k + 1) (Nat.le_succ_of_le hsk) hkn) (hcond k hsk hkn)

/-- Finite-measure invariant expectation bound under conditional-expectation contraction drift. -/
theorem integral_le_of_condExp_le_from_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {α β M : ℝ} {s : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hX_int : ∀ k, s ≤ k → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β)
    (hXs : ∫ ω, X s ω ∂P ≤ M) (hM : (β * P.real Set.univ) / (1 - α) ≤ M) :
    ∀ n, s ≤ n → ∫ ω, X n ω ∂P ≤ M :=
  PaperLib.Real.le_of_step_le_from hα0 hα1
    (fun k hk ↦ integral_succ_le_of_condExp_le_of_isFiniteMeasure
      (hX_int k hk) (hX_int (k + 1) (Nat.le_succ_of_le hk)) (hcond k hk))
    hXs hM

/-- Finite-measure strict expectation bound for `n > s` under conditional-expectation
contraction drift. -/
theorem integral_lt_of_condExp_le_from_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {α β M : ℝ} {s : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hX_int : ∀ k, s ≤ k → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β)
    (hXs : ∫ ω, X s ω ∂P ≤ M) (hM : β * P.real Set.univ < (1 - α) * M) :
    ∀ n, s < n → ∫ ω, X n ω ∂P < M :=
  PaperLib.Real.lt_of_step_le_from hα0 hα1
    (fun k hk ↦ integral_succ_le_of_condExp_le_of_isFiniteMeasure
      (hX_int k hk) (hX_int (k + 1) (Nat.le_succ_of_le hk)) (hcond k hk))
    hXs hM

/-- Finite-measure strict expectation bound for all `n ≥ s` under conditional-expectation
contraction drift when `∫ ω, X s ω ∂P < M`. -/
theorem integral_lt_of_condExp_le_from_of_lt_of_isFiniteMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {α β M : ℝ} {s : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hX_int : ∀ k, s ≤ k → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β)
    (hXs : ∫ ω, X s ω ∂P < M) (hM : β * P.real Set.univ < (1 - α) * M) :
    ∀ n, s ≤ n → ∫ ω, X n ω ∂P < M :=
  PaperLib.Real.lt_of_step_le_from_of_lt hα0 hα1
    (fun k hk ↦ integral_succ_le_of_condExp_le_of_isFiniteMeasure
      (hX_int k hk) (hX_int (k + 1) (Nat.le_succ_of_le hk)) (hcond k hk))
    hXs hM

/-- Probability-space geometric-series expectation bound from `s ≤ n` under conditional-expectation
contraction drift `P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β`. -/
theorem integral_le_geom_sum_of_condExp_le_from [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {α β : ℝ} {s n : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≠ 1) (hsn : s ≤ n)
    (hX_int : ∀ k, s ≤ k → k ≤ n → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → k < n → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β) :
    ∫ ω, X n ω ∂P ≤ (1 - α ^ (n - s)) * (β / (1 - α)) + α ^ (n - s) * ∫ ω, X s ω ∂P := by
  simpa only [probReal_univ, mul_one] using
    integral_le_geom_sum_of_condExp_le_from_of_isFiniteMeasure hα0 hα1 hsn hX_int hcond

/-- Probability-space geometric-series expectation bound from time `0`. -/
theorem integral_le_geom_sum_of_condExp_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≠ 1) (n : ℕ)
    (hX_int : ∀ k ≤ n, Integrable (X k) P)
    (hcond : ∀ k < n, P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β) :
    ∫ ω, X n ω ∂P ≤ (1 - α ^ n) * (β / (1 - α)) + α ^ n * ∫ ω, X 0 ω ∂P := by
  simpa only [Nat.sub_zero] using
    integral_le_geom_sum_of_condExp_le_from hα0 hα1 (Nat.zero_le n)
      (fun k _ hk ↦ hX_int k hk) (fun k _ hk ↦ hcond k hk)

/-- Probability-space invariant expectation bound under conditional-expectation contraction
drift. -/
theorem integral_le_of_condExp_le_from [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {α β M : ℝ} {s : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hX_int : ∀ k, s ≤ k → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β)
    (hXs : ∫ ω, X s ω ∂P ≤ M) (hM : β / (1 - α) ≤ M) :
    ∀ n, s ≤ n → ∫ ω, X n ω ∂P ≤ M := by
  simpa only [probReal_univ, mul_one] using
    integral_le_of_condExp_le_from_of_isFiniteMeasure hα0 hα1 hX_int hcond hXs
      (by simpa only [probReal_univ, mul_one] using hM)

/-- Probability-space strict expectation bound for `n > s` under conditional-expectation
contraction drift. -/
theorem integral_lt_of_condExp_le_from [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {α β M : ℝ} {s : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hX_int : ∀ k, s ≤ k → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β)
    (hXs : ∫ ω, X s ω ∂P ≤ M) (hM : β < (1 - α) * M) :
    ∀ n, s < n → ∫ ω, X n ω ∂P < M :=
  integral_lt_of_condExp_le_from_of_isFiniteMeasure hα0 hα1 hX_int hcond hXs
    (by simpa only [probReal_univ, mul_one] using hM)

/-- Probability-space strict expectation bound for all `n ≥ s` under conditional-expectation
contraction drift when `∫ ω, X s ω ∂P < M`. -/
theorem integral_lt_of_condExp_le_from_of_lt [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {α β M : ℝ} {s : ℕ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hX_int : ∀ k, s ≤ k → Integrable (X k) P)
    (hcond : ∀ k, s ≤ k → P[X (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ α * X k ω + β)
    (hXs : ∫ ω, X s ω ∂P < M) (hM : β < (1 - α) * M) :
    ∀ n, s ≤ n → ∫ ω, X n ω ∂P < M :=
  integral_lt_of_condExp_le_from_of_lt_of_isFiniteMeasure hα0 hα1 hX_int hcond hXs
    (by simpa only [probReal_univ, mul_one] using hM)

end CondExpDrift

/-! ### Convex and sharp sub-convex exponential MGF averaging -/

section ConvexAndSubconvexMGF

private lemma aestronglyMeasurable_exp_mul_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c : ℝ}
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * X i ω)) P) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P := by
  have hterm : ∀ i ∈ s, AEStronglyMeasurable (fun ω ↦ a i * (c * X i ω)) P := fun i hi ↦
    (Real.aemeasurable_of_aemeasurable_exp
      (hX_int i hi).aemeasurable).aestronglyMeasurable.const_mul (a i)
  have hsum : AEStronglyMeasurable (fun ω ↦ c * ∑ i ∈ s, a i * X i ω) P := by
    simpa only [Finset.mul_sum, mul_left_comm] using Finset.aestronglyMeasurable_fun_sum s hterm
  exact Real.continuous_exp.comp_aestronglyMeasurable hsum

private lemma exp_mul_sum_le_of_sum_eq_one {ι : Type*} {s : Finset ι} {a x : ι → ℝ} {c : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1) :
    Real.exp (c * ∑ i ∈ s, a i * x i) ≤ ∑ i ∈ s, a i * Real.exp (c * x i) := by
  have hlin : c * ∑ i ∈ s, a i * x i = ∑ i ∈ s, a i • (c * x i) := by
    simp only [smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [hlin]
  simpa only [smul_eq_mul] using
    convexOn_exp.map_sum_le ha hsum (fun _ _ ↦ Set.mem_univ _)

private lemma exp_mul_sum_le_of_sum_le_one {ι : Type*} {s : Finset ι} {a x : ι → ℝ} {c : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1) :
    Real.exp (c * ∑ i ∈ s, a i * x i) ≤
      (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * Real.exp (c * x i) := by
  have hlin : c * ∑ i ∈ s, a i * x i =
      (1 - ∑ i ∈ s, a i) • (0 : ℝ) + ∑ i ∈ s, a i • (c * x i) := by
    simp only [smul_eq_mul, mul_zero, zero_add, Finset.mul_sum, mul_left_comm]
  rw [hlin]
  have hj := convexOn_exp.map_add_sum_le ha (by linarith) (fun _ _ ↦ Set.mem_univ _)
    (sub_nonneg.mpr hsum) (Set.mem_univ (0 : ℝ)) (p := fun i ↦ c * x i)
  simpa only [smul_eq_mul, Real.exp_zero, mul_one] using hj

private lemma integral_sum_mul_exp {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c : ℝ}
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * X i ω)) P) :
    ∫ ω, ∑ i ∈ s, a i * Real.exp (c * X i ω) ∂P =
      ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P := by
  rw [integral_finsetSum s fun i hi ↦ (hX_int i hi).const_mul (a i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Exact convex exponential MGF averaging (`∑ i ∈ s, a i = 1`) on an arbitrary measure space,
without any restriction on `C`. Proves both integrability and the integral bound. -/
theorem integral_exp_mul_sum_le_of_sum_eq_one {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c C : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1)
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * X i ω)) P)
    (hX_bd : ∀ i ∈ s, ∫ ω, Real.exp (c * X i ω) ∂P ≤ C) :
    Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P ∧
      ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P ≤ C := by
  have hint_g : Integrable (fun ω ↦ ∑ i ∈ s, a i * Real.exp (c * X i ω)) P :=
    integrable_finsetSum s fun i hi ↦ (hX_int i hi).const_mul (a i)
  have hint_f : Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P := by
    refine hint_g.mono' (aestronglyMeasurable_exp_mul_sum hX_int) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_mul_sum_le_of_sum_eq_one ha hsum
  refine ⟨hint_f, ?_⟩
  calc ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P
      ≤ ∫ ω, ∑ i ∈ s, a i * Real.exp (c * X i ω) ∂P :=
        integral_mono hint_f hint_g fun ω ↦ exp_mul_sum_le_of_sum_eq_one ha hsum
    _ = ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P := integral_sum_mul_exp hX_int
    _ ≤ ∑ i ∈ s, a i * C :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX_bd i hi) (ha i hi)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Strict exact convex exponential MGF averaging (`∑ i ∈ s, a i = 1`) on an arbitrary measure
space, without any restriction on `C`. Nonnegativity and `∑ i ∈ s, a i = 1` automatically force
`s.Nonempty` and `∃ j ∈ s, 0 < a j`. -/
theorem integral_exp_mul_sum_lt_of_sum_eq_one {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c C : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1)
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * X i ω)) P)
    (hX_bd : ∀ i ∈ s, ∫ ω, Real.exp (c * X i ω) ∂P < C) :
    Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P ∧
      ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P < C := by
  have hint_g : Integrable (fun ω ↦ ∑ i ∈ s, a i * Real.exp (c * X i ω)) P :=
    integrable_finsetSum s fun i hi ↦ (hX_int i hi).const_mul (a i)
  have hint_f : Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P :=
    (integral_exp_mul_sum_le_of_sum_eq_one ha hsum hX_int fun i hi ↦ (hX_bd i hi).le).1
  have hex_pos : ∃ j ∈ s, 0 < a j := by
    by_contra! hnonpos
    have hzero : ∑ i ∈ s, a i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnonpos i hi) (ha i hi)
    linarith
  obtain ⟨j, hj, haj⟩ := hex_pos
  refine ⟨hint_f, ?_⟩
  calc ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P
      ≤ ∫ ω, ∑ i ∈ s, a i * Real.exp (c * X i ω) ∂P :=
        integral_mono hint_f hint_g fun ω ↦ exp_mul_sum_le_of_sum_eq_one ha hsum
    _ = ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P := integral_sum_mul_exp hX_int
    _ < ∑ i ∈ s, a i * C :=
        Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hX_bd i hi).le (ha i hi))
          ⟨j, hj, mul_lt_mul_of_pos_left (hX_bd j hj) haj⟩
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Sharp sub-convex exponential MGF averaging (`∑ i ∈ s, a i ≤ 1`, covering `s = ∅`) on a
probability space under `1 ≤ C`. Proves both integrability and the integral bound. -/
theorem integral_exp_mul_sum_le_of_sum_le_one {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c C : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1) (hC : 1 ≤ C)
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * X i ω)) P)
    (hX_bd : ∀ i ∈ s, ∫ ω, Real.exp (c * X i ω) ∂P ≤ C) :
    Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P ∧
      ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P ≤ C := by
  have hint_sum : Integrable (fun ω ↦ ∑ i ∈ s, a i * Real.exp (c * X i ω)) P :=
    integrable_finsetSum s fun i hi ↦ (hX_int i hi).const_mul (a i)
  have hint_g :
      Integrable (fun ω ↦ (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * Real.exp (c * X i ω)) P :=
    (integrable_const _).add hint_sum
  have hint_f : Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P := by
    refine hint_g.mono' (aestronglyMeasurable_exp_mul_sum hX_int) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_mul_sum_le_of_sum_le_one ha hsum
  refine ⟨hint_f, ?_⟩
  calc ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P
      ≤ ∫ ω, (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * Real.exp (c * X i ω) ∂P :=
        integral_mono hint_f hint_g fun ω ↦ exp_mul_sum_le_of_sum_le_one ha hsum
    _ = (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P := by
        rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_sum_mul_exp hX_int]
    _ ≤ (1 - ∑ i ∈ s, a i) * C + ∑ i ∈ s, a i * C := by
        have hrem : (1 - ∑ i ∈ s, a i) * 1 ≤ (1 - ∑ i ∈ s, a i) * C :=
          mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hsum)
        have hbd : ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P ≤ ∑ i ∈ s, a i * C :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX_bd i hi) (ha i hi)
        linarith
    _ = C := by rw [← Finset.sum_mul]; ring

/-- Sharp strict sub-convex exponential MGF averaging (`∑ i ∈ s, a i ≤ 1`, covering `s = ∅`) on a
probability space under `1 < C`. Proves both integrability and the strict integral bound. -/
theorem integral_exp_mul_sum_lt_of_sum_le_one {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c C : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≤ 1) (hC : 1 < C)
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * X i ω)) P)
    (hX_bd : ∀ i ∈ s, ∫ ω, Real.exp (c * X i ω) ∂P < C) :
    Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P ∧
      ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P < C := by
  rcases eq_or_lt_of_le hsum with heq | hlt
  · exact integral_exp_mul_sum_lt_of_sum_eq_one ha heq hX_int hX_bd
  · have hint_sum : Integrable (fun ω ↦ ∑ i ∈ s, a i * Real.exp (c * X i ω)) P :=
      integrable_finsetSum s fun i hi ↦ (hX_int i hi).const_mul (a i)
    have hint_g :
        Integrable (fun ω ↦ (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * Real.exp (c * X i ω)) P :=
      (integrable_const _).add hint_sum
    have hint_f : Integrable (fun ω ↦ Real.exp (c * ∑ i ∈ s, a i * X i ω)) P :=
      (integral_exp_mul_sum_le_of_sum_le_one ha hsum hC.le hX_int
        fun i hi ↦ (hX_bd i hi).le).1
    refine ⟨hint_f, ?_⟩
    calc ∫ ω, Real.exp (c * ∑ i ∈ s, a i * X i ω) ∂P
        ≤ ∫ ω, (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * Real.exp (c * X i ω) ∂P :=
          integral_mono hint_f hint_g fun ω ↦ exp_mul_sum_le_of_sum_le_one ha hsum
      _ = (1 - ∑ i ∈ s, a i) + ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P := by
          rw [integral_add (integrable_const _) hint_sum, integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_sum_mul_exp hX_int]
      _ < (1 - ∑ i ∈ s, a i) * C + ∑ i ∈ s, a i * C := by
          have hrem : (1 - ∑ i ∈ s, a i) * 1 < (1 - ∑ i ∈ s, a i) * C :=
            mul_lt_mul_of_pos_left hC (sub_pos.mpr hlt)
          have hbd : ∑ i ∈ s, a i * ∫ ω, Real.exp (c * X i ω) ∂P ≤ ∑ i ∈ s, a i * C :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hX_bd i hi).le (ha i hi)
          linarith
      _ = C := by rw [← Finset.sum_mul]; ring

private lemma integrable_exp_div_mul_abs_sum_of_nonpos {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ}
    {c M : ℝ} (hc : c ≤ 0) (hM : 0 < M) (hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P) :
    Integrable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P ∧
      ∫ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ∂P ≤ 1 := by
  have hpt : ∀ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ≤ 1 := fun ω ↦
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc hM.le) (abs_nonneg _))
  have hint : Integrable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P :=
    Integrable.of_bound hmeas 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ∂P
      ≤ ∫ _, (1 : ℝ) ∂P := integral_mono hint (integrable_const 1) hpt
    _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma abs_sum_mul_le_rescaled {ι : Type*} {s : Finset ι} {a x : ι → ℝ} {c M : ℝ}
    (hc : 0 ≤ c) (hM : 0 < M) :
    (c / M) * |∑ i ∈ s, a i * x i| ≤ c * ∑ i ∈ s, (|a i| / M) * |x i| := by
  have htri : |∑ i ∈ s, a i * x i| ≤ ∑ i ∈ s, |a i| * |x i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
  refine (mul_le_mul_of_nonneg_left htri (div_nonneg hc hM.le)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma aestronglyMeasurable_exp_div_mul_abs_sum {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c M : ℝ}
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P) :
    AEStronglyMeasurable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P :=
  Real.continuous_exp.comp_aestronglyMeasurable
    ((continuous_abs.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ (hX_meas i hi).const_mul (a i))).const_mul
      (c / M))

/-- Non-strict `L¹`-normalized absolute-sum exponential MGF bound on a probability space: if
`∑ i ∈ s, |a i| ≤ M` with `0 < M`, `1 ≤ C`, and each `X i` is a.e. strongly measurable with
`∫ ω, exp (c * |X i ω|) ∂P ≤ C`, then `exp ((c / M) * |∑ i ∈ s, a i * X i|)` is integrable with
expectation at most `C`. -/
theorem integral_exp_div_mul_abs_sum_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c M C : ℝ}
    (hM : 0 < M) (hC : 1 ≤ C) (ha : ∑ i ∈ s, |a i| ≤ M)
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * |X i ω|)) P)
    (hX_bd : ∀ i ∈ s, ∫ ω, Real.exp (c * |X i ω|) ∂P ≤ C) :
    Integrable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P ∧
      ∫ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ∂P ≤ C := by
  have hmeas := aestronglyMeasurable_exp_div_mul_abs_sum (a := a) (c := c) (M := M) hX_meas
  by_cases hc : 0 ≤ c
  · have hw0 : ∀ i ∈ s, 0 ≤ |a i| / M := fun i _ ↦ div_nonneg (abs_nonneg _) hM.le
    have hw1 : ∑ i ∈ s, |a i| / M ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hM).mpr ha
    obtain ⟨hint_rhs, hbd_rhs⟩ := integral_exp_mul_sum_le_of_sum_le_one
      (X := fun i ω ↦ |X i ω|) hw0 hw1 hC hX_int hX_bd
    have hpt : ∀ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ≤
        Real.exp (c * ∑ i ∈ s, (|a i| / M) * |X i ω|) := fun ω ↦
      Real.exp_le_exp.mpr (abs_sum_mul_le_rescaled hc hM)
    have hint_lhs : Integrable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P :=
      hint_rhs.mono' hmeas (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
    exact ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hpt).trans hbd_rhs⟩
  · obtain ⟨hint_lhs, hbd1⟩ := integrable_exp_div_mul_abs_sum_of_nonpos (le_of_not_ge hc) hM hmeas
    exact ⟨hint_lhs, hbd1.trans hC⟩

/-- Strict `L¹`-normalized absolute-sum exponential MGF bound on a probability space: if
`∑ i ∈ s, |a i| ≤ M` with `0 < M`, `1 < C`, and each `X i` is a.e. strongly measurable with
`∫ ω, exp (c * |X i ω|) ∂P < C`, then `exp ((c / M) * |∑ i ∈ s, a i * X i|)` is integrable with
expectation strictly less than `C`. -/
theorem integral_exp_div_mul_abs_sum_lt {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {a : ι → ℝ} {X : ι → Ω → ℝ} {c M C : ℝ}
    (hM : 0 < M) (hC : 1 < C) (ha : ∑ i ∈ s, |a i| ≤ M)
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hX_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (c * |X i ω|)) P)
    (hX_bd : ∀ i ∈ s, ∫ ω, Real.exp (c * |X i ω|) ∂P < C) :
    Integrable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P ∧
      ∫ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ∂P < C := by
  have hmeas := aestronglyMeasurable_exp_div_mul_abs_sum (a := a) (c := c) (M := M) hX_meas
  by_cases hc : 0 ≤ c
  · have hw0 : ∀ i ∈ s, 0 ≤ |a i| / M := fun i _ ↦ div_nonneg (abs_nonneg _) hM.le
    have hw1 : ∑ i ∈ s, |a i| / M ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hM).mpr ha
    obtain ⟨hint_rhs, hbd_rhs⟩ := integral_exp_mul_sum_lt_of_sum_le_one
      (X := fun i ω ↦ |X i ω|) hw0 hw1 hC hX_int hX_bd
    have hpt : ∀ ω, Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|) ≤
        Real.exp (c * ∑ i ∈ s, (|a i| / M) * |X i ω|) := fun ω ↦
      Real.exp_le_exp.mpr (abs_sum_mul_le_rescaled hc hM)
    have hint_lhs : Integrable (fun ω ↦ Real.exp ((c / M) * |∑ i ∈ s, a i * X i ω|)) P :=
      (integral_exp_div_mul_abs_sum_le hM hC.le ha hX_meas hX_int fun i hi ↦ (hX_bd i hi).le).1
    exact ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hpt).trans_lt hbd_rhs⟩
  · obtain ⟨hint_lhs, hbd1⟩ := integrable_exp_div_mul_abs_sum_of_nonpos (le_of_not_ge hc) hM hmeas
    exact ⟨hint_lhs, hbd1.trans_lt hC⟩

/-- Sharpness counterexample on a fair Bernoulli space refuting unguarded strict sub-convexity of
exponential MGFs whenever `0 < C ≤ 1` and `∑ i, a i < 1`, with non-constant random variables. -/
theorem not_integral_exp_mul_subconvex_lt_of_le_one {C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1) :
    ∃ (P : Measure Bool) (a : Fin 2 → ℝ) (X : Fin 2 → Bool → ℝ) (c : ℝ),
      IsProbabilityMeasure P ∧ (∀ i, 0 ≤ a i) ∧ ∑ i, a i < 1 ∧ (∀ i, X i true ≠ X i false) ∧
        (∀ i, Integrable (fun ω ↦ Real.exp (c * X i ω)) P) ∧
        (∀ i, ∫ ω, Real.exp (c * X i ω) ∂P < C) ∧
        C ≤ ∫ ω, Real.exp (c * ∑ i, a i * X i ω) ∂P := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then Real.log (C / 4) else Real.log (C / 2)
  refine ⟨P, 0, X, 1, inferInstance, fun _ ↦ le_rfl, by simp, fun _ heq ↦ ?_,
    fun _ ↦ integrable_bernoulliMeasure _ _ _ _, fun _ ↦ ?_, ?_⟩
  · have hlog := congrArg Real.exp heq
    simp only [X, ↓reduceIte, Bool.false_eq_true] at hlog
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hlog
    linarith
  · rw [integral_bernoulliMeasure]
    simp only [X, ↓reduceIte, Bool.false_eq_true, one_mul, smul_eq_mul]
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)]
    linarith
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, Real.exp_zero,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact hC1

/-- Positive-weight sharpness counterexample showing that for every `0 < C < 1`, even the
non-strict sub-convex MGF inequality fails with strictly positive weights `a i > 0` summing to
less than `1` and non-constant random variables. -/
theorem not_integral_exp_mul_subconvex_le_of_lt_one {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    ∃ (P : Measure Bool) (a : Fin 2 → ℝ) (X : Fin 2 → Bool → ℝ) (c : ℝ),
      IsProbabilityMeasure P ∧ (∀ i, 0 < a i) ∧ ∑ i, a i < 1 ∧ (∀ i, X i true ≠ X i false) ∧
        (∀ i, Integrable (fun ω ↦ Real.exp (c * X i ω)) P) ∧
        (∀ i, ∫ ω, Real.exp (c * X i ω) ∂P < C) ∧
        C < ∫ ω, Real.exp (c * ∑ i, a i * X i ω) ∂P := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then Real.log (C / 4) else Real.log (5 * C / 4)
  let g : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (Real.exp (2 * t * Real.log (C / 4)) + Real.exp (2 * t * Real.log (5 * C / 4)))
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 1 := by simp [g]; norm_num
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), C < g t :=
    hg_cont.continuousAt.eventually (by rw [hg0]; exact lt_mem_nhds hC1)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_gt⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_mem : dist δ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hgt : C < g δ := hδ₀_gt hδ_mem
  let a : Fin 2 → ℝ := fun _ ↦ δ
  refine ⟨P, a, X, 1, inferInstance, fun _ ↦ hδ_pos, ?_, fun _ heq ↦ ?_,
    fun _ ↦ integrable_bernoulliMeasure _ _ _ _, fun _ ↦ ?_, ?_⟩
  · simp only [a, Fin.sum_univ_two]
    linarith
  · have hlog := congrArg Real.exp heq
    simp only [X, ↓reduceIte, Bool.false_eq_true] at hlog
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hlog
    linarith
  · rw [integral_bernoulliMeasure]
    simp only [X, ↓reduceIte, Bool.false_eq_true, one_mul, smul_eq_mul]
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)]
    linarith
  · rw [integral_bernoulliMeasure]
    simp only [a, X, Fin.sum_univ_two, ↓reduceIte, Bool.false_eq_true, one_mul, smul_eq_mul]
    refine hgt.trans_eq ?_
    dsimp only [g]
    ring_nf

end ConvexAndSubconvexMGF

/-! ### Asymptotic normalizing-sequence and polylogarithmic Borel–Cantelli bridge -/

section TailBorelCantelli

private lemma tsum_measure_div_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {c : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n) :
    ∀ ε : ℝ, 0 < ε → (∑' n, P {ω | c + ε < X n ω / w n}) ≠ ∞ := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hw
  obtain ⟨N₀, a, ha_sum, ha_le⟩ := htail ε hε
  let M : ℕ := max N₀ N₁
  have hshift_le : ∀ k : ℕ, P.real {ω | c + ε < X (k + M) ω / w (k + M)} ≤ a (k + M) :=
    fun k ↦ by
      have hk0 : N₀ ≤ k + M := (le_max_left N₀ N₁).trans (Nat.le_add_left M k)
      have hk1 : N₁ ≤ k + M := (le_max_right N₀ N₁).trans (Nat.le_add_left M k)
      have hset : {ω | c + ε < X (k + M) ω / w (k + M)} =
          {ω | (c + ε) * w (k + M) < X (k + M) ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        exact lt_div_iff₀ (hN₁ (k + M) hk1)
      rw [hset]
      exact ha_le (k + M) hk0
  have hsum_shift : Summable (fun k : ℕ ↦ P.real {ω | c + ε < X (k + M) ω / w (k + M)}) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hshift_le
      ((summable_nat_add_iff M).mpr ha_sum)
  have hsum : Summable (fun n : ℕ ↦ P.real {ω | c + ε < X n ω / w n}) :=
    (summable_nat_add_iff M).mp hsum_shift
  exact (tsum_measure_ne_top_iff_summable_measureReal _).mpr hsum

/-- Almost-sure eventual asymptotic upper bound relative to any eventually positive normalizing
sequence `w : ℕ → ℝ` under a finite measure. -/
theorem ae_forall_pos_eventually_div_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {c : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, X n ω / w n ≤ c + ε := by
  have htsum := tsum_measure_div_ne_top hw htail
  have hgrid : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∀ᶠ n in atTop, X n ω / w n ≤ c + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards
        [ae_eventually_notMem (htsum (1 / ((k : ℝ) + 1)) (by positivity))] with _ hω
      exact hω.mono fun _ hn ↦ le_of_not_gt hn
  filter_upwards [hgrid] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk' : 1 / ((k : ℝ) + 1) < ε := by simpa only [one_div] using hk
  exact (hω k).mono fun _ hn ↦ hn.trans (by linarith)

/-- Extended-real asymptotic limsup upper bound relative to any eventually positive normalizing
sequence `w : ℕ → ℝ`. -/
theorem ae_ereal_limsup_div_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {c : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / w n) ∧
      limsup (fun n ↦ ((X n ω / w n : ℝ) : EReal)) atTop ≤ (c : EReal) :=
  _root_.ProbabilityTheory.ae_isBoundedUnder_and_ereal_limsup_le_of_tsum_ne_top
    (tsum_measure_div_ne_top hw htail)

/-- Real-valued asymptotic limsup upper bound with explicit `IsBoundedUnder` and
`IsCoboundedUnder` proofs relative to any eventually positive normalizing sequence `w : ℕ → ℝ`. -/
theorem ae_limsup_real_div_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {c : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n)
    (hlower : ∀ᵐ ω ∂P, ∃ m : ℝ, ∃ᶠ n : ℕ in atTop, m * w n ≤ X n ω) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / w n) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / w n) ∧
      limsup (fun n ↦ X n ω / w n) atTop ≤ c := by
  filter_upwards [_root_.ProbabilityTheory.ae_limsup_le_of_tsum_ne_top
    (tsum_measure_div_ne_top hw htail), hlower] with ω ⟨hbdd, hle_imp⟩ ⟨m, hm_freq⟩
  have hfreq_ge : ∃ᶠ n : ℕ in atTop, m ≤ X n ω / w n :=
    (hm_freq.and_eventually hw).mono fun n ⟨hmn, hwn⟩ ↦ (le_div_iff₀ hwn).mpr hmn
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / w n) :=
    IsCoboundedUnder.of_frequently_ge hfreq_ge
  exact ⟨hbdd, hcob, hle_imp hcob⟩

/-- Specialization of `ae_limsup_real_div_le_of_tail_bound` for almost-everywhere nonnegative
sequences `∀ n, 0 ≤ᵐ[P] X n`. -/
theorem ae_limsup_real_div_le_of_nonneg_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {c : ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n)
    (hnonneg : ∀ n, 0 ≤ᵐ[P] X n) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / w n) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / w n) ∧
      limsup (fun n ↦ X n ω / w n) atTop ≤ c := by
  refine ae_limsup_real_div_le_of_tail_bound hw htail ?_
  filter_upwards [ae_all_iff.mpr hnonneg] with ω hω
  exact ⟨0, Frequently.of_forall fun (n : ℕ) ↦ by
    simpa only [zero_mul, Pi.zero_apply] using hω n⟩

private lemma eventually_logb_pow_pos {b : ℝ} (hb : 1 < b) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < (Real.logb b n) ^ p :=
  (eventually_ge_atTop 2).mono fun _ hn ↦
    pow_pos (Real.logb_pos hb (by exact_mod_cast (by omega : 1 < _))) p

private lemma eventually_log_pow_pos (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < (Real.log n) ^ p :=
  (eventually_ge_atTop 2).mono fun _ hn ↦
    pow_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < _))) p

private lemma tail_bound_drop_guard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n) :
    ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → P.real {ω | (c + ε) * w n < X n ω} ≤ a n := fun ε hε ↦ by
  obtain ⟨N₀, a, ha_sum, ha_le⟩ := htail ε hε
  exact ⟨max N₀ 2, a, ha_sum, fun n hn ↦
    ha_le n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)⟩

/-- Almost-sure eventual polylogarithmic upper bound at arbitrary base `1 < b` under a finite
measure, guarding `n = 0, 1` where `Real.logb b n = 0`. -/
theorem ae_forall_pos_eventually_div_logb_pow_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {b : ℝ} (hb : 1 < b) {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.logb b n) ^ p < X n ω} ≤ a n) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, X n ω / (Real.logb b n) ^ p ≤ c + ε :=
  ae_forall_pos_eventually_div_le_of_tail_bound (eventually_logb_pow_pos hb p)
    (tail_bound_drop_guard htail)

/-- Extended-real polylogarithmic limsup upper bound at arbitrary base `1 < b`. -/
theorem ae_ereal_limsup_div_logb_pow_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {b : ℝ} (hb : 1 < b) {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.logb b n) ^ p < X n ω} ≤ a n) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.logb b n) ^ p) ∧
      limsup (fun n ↦ ((X n ω / (Real.logb b n) ^ p : ℝ) : EReal)) atTop ≤ (c : EReal) :=
  ae_ereal_limsup_div_le_of_tail_bound (eventually_logb_pow_pos hb p)
    (tail_bound_drop_guard htail)

/-- Real-valued polylogarithmic limsup upper bound at arbitrary base `1 < b` with explicit
`IsBoundedUnder` and `IsCoboundedUnder` proofs, guarding `n = 0, 1`. -/
theorem ae_limsup_real_div_logb_pow_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {b : ℝ} (hb : 1 < b) {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.logb b n) ^ p < X n ω} ≤ a n)
    (hlower : ∀ᵐ ω ∂P, ∃ m : ℝ, ∃ᶠ n : ℕ in atTop, m * (Real.logb b n) ^ p ≤ X n ω) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.logb b n) ^ p) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.logb b n) ^ p) ∧
      limsup (fun n ↦ X n ω / (Real.logb b n) ^ p) atTop ≤ c :=
  ae_limsup_real_div_le_of_tail_bound (eventually_logb_pow_pos hb p)
    (tail_bound_drop_guard htail) hlower

/-- Specialization of `ae_limsup_real_div_logb_pow_le_of_tail_bound` for almost-everywhere
nonnegative sequences `∀ n, 0 ≤ᵐ[P] X n`. -/
theorem ae_limsup_real_div_logb_pow_le_of_nonneg_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {b : ℝ} (hb : 1 < b) {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.logb b n) ^ p < X n ω} ≤ a n)
    (hnonneg : ∀ n, 0 ≤ᵐ[P] X n) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.logb b n) ^ p) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.logb b n) ^ p) ∧
      limsup (fun n ↦ X n ω / (Real.logb b n) ^ p) atTop ≤ c :=
  ae_limsup_real_div_le_of_nonneg_of_tail_bound (eventually_logb_pow_pos hb p)
    (tail_bound_drop_guard htail) hnonneg

/-- Almost-sure eventual natural-polylogarithmic upper bound under a finite measure, guarding
`n = 0, 1` where `Real.log n = 0`. -/
theorem ae_forall_pos_eventually_div_log_pow_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.log n) ^ p < X n ω} ≤ a n) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, X n ω / (Real.log n) ^ p ≤ c + ε :=
  ae_forall_pos_eventually_div_le_of_tail_bound (eventually_log_pow_pos p)
    (tail_bound_drop_guard htail)

/-- Extended-real natural-polylogarithmic limsup upper bound. -/
theorem ae_ereal_limsup_div_log_pow_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.log n) ^ p < X n ω} ≤ a n) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.log n) ^ p) ∧
      limsup (fun n ↦ ((X n ω / (Real.log n) ^ p : ℝ) : EReal)) atTop ≤ (c : EReal) :=
  ae_ereal_limsup_div_le_of_tail_bound (eventually_log_pow_pos p)
    (tail_bound_drop_guard htail)

/-- Real-valued natural-polylogarithmic limsup upper bound with explicit `IsBoundedUnder` and
`IsCoboundedUnder` proofs, guarding `n = 0, 1`. -/
theorem ae_limsup_real_div_log_pow_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.log n) ^ p < X n ω} ≤ a n)
    (hlower : ∀ᵐ ω ∂P, ∃ m : ℝ, ∃ᶠ n : ℕ in atTop, m * (Real.log n) ^ p ≤ X n ω) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.log n) ^ p) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.log n) ^ p) ∧
      limsup (fun n ↦ X n ω / (Real.log n) ^ p) atTop ≤ c :=
  ae_limsup_real_div_le_of_tail_bound (eventually_log_pow_pos p)
    (tail_bound_drop_guard htail) hlower

/-- Specialization of `ae_limsup_real_div_log_pow_le_of_tail_bound` for almost-everywhere
nonnegative sequences `∀ n, 0 ≤ᵐ[P] X n`. -/
theorem ae_limsup_real_div_log_pow_le_of_nonneg_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ} {c : ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ (N₀ : ℕ) (a : ℕ → ℝ),
      Summable a ∧ ∀ n, N₀ ≤ n → 2 ≤ n →
        P.real {ω | (c + ε) * (Real.log n) ^ p < X n ω} ≤ a n)
    (hnonneg : ∀ n, 0 ≤ᵐ[P] X n) :
    ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.log n) ^ p) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω / (Real.log n) ^ p) ∧
      limsup (fun n ↦ X n ω / (Real.log n) ^ p) atTop ≤ c :=
  ae_limsup_real_div_le_of_nonneg_of_tail_bound (eventually_log_pow_pos p)
    (tail_bound_drop_guard htail) hnonneg

end TailBorelCantelli

end PaperLib.ProbabilityTheory

end
