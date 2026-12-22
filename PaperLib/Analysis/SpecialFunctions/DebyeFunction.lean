module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.ZetaValues

/-!
# Complex Debye Function, Bernoulli Asymptotics, and Dilogarithm Evaluation

This module develops the complex Debye function $D(w) = \int_0^w \frac{u \, du}{e^u - 1}$ on the
disk $\{w \in \mathbb{C} : \|w\| < 2\pi\}$, its Bernoulli power series expansion, the exact
asymptotics and universal factorial bound for even Bernoulli numbers, the Maximon--Kuznetsov
identity $\mathrm{Li}_2(z) = D(-\log(1 - z))$ relating the complex dilogarithm to the Debye
function, the sharp logarithmic bound $\|\log(1 - z)\| \le \pi / 3$ and $O(6^{-2n})$ termwise
decay on $\Omega_1 = \{z \in \mathbb{C} : \|z\| \le 1,\ \mathrm{Re}(z) \le 1/2\}$, and the
$\Omega_2 \to \Omega_1$ reflection reduction.

## Main declarations

* `Complex.debyeIntegrand`, `Complex.debyeIntegrand_def`, `Complex.debyeIntegrand_zero`,
  `Complex.debyeIntegrand_of_ne_zero`, `Complex.hasSum_debyeIntegrand`,
  `Complex.continuousOn_debyeIntegrand_ball`, `Complex.differentiableOn_debyeIntegrand_ball`:
  the holomorphic integrand $u / (e^u - 1)$ with removable singularity $1$ at $0$, its Bernoulli
  series, and holomorphy on `Metric.ball 0 (2 * Real.pi)`.
* `Complex.tendsto_abs_bernoulli_even_div`, `Complex.abs_bernoulli_even_div_factorial_le`:
  exact asymptotic behavior $|B_{2(n+1)}| \sim 2 (2(n+1))! (2\pi)^{-2(n+1)}$ and universal upper
  bound $|B_{2(n+1)}| / (2(n+1))! \le (\pi^2 / 3) / (2\pi)^{2(n+1)}$.
* `Complex.debye`, `Complex.debye_def`, `Complex.debye_zero`, `Complex.hasSum_debye_all`,
  `Complex.hasSum_debye`, `Complex.hasDerivAt_debye`, `Complex.differentiableOn_debye_ball`:
  the complex Debye function $D(w)$, its full and even-Bernoulli power series, derivative
  $D'(w) = w / (e^w - 1)$, and holomorphy on `Metric.ball 0 (2 * Real.pi)`.
* `Complex.polylog_two_eq_debye_neg_log`: the dilogarithm--Debye identity
  $\mathrm{Li}_2(z) = D(-\log(1 - z))$ whenever $1 - z \in \mathbb{C} \setminus (-\infty, 0]$
  and $\|\log(1 - z)\| < 2\pi$.
* `Complex.norm_log_one_sub_le_pi_div_three`, `Complex.norm_log_one_sub_exp_pi_div_three_mul_I`:
  sharp bound $\|\log(1 - z)\| \le \pi / 3$ on $\Omega_1$ and attainment at $e^{i\pi/3}$.
* `Complex.polylog_two_eq_debye_on_omega1`, `Complex.norm_debye_term_le_on_omega1`,
  `Complex.debye_term_isBigO_on_omega1`, `Complex.omega2_reflection_mem_omega1`,
  `Complex.polylog_two_reflection_on_omega2`: dilogarithm evaluation via the Debye series on
  $\Omega_1$, explicit $O(6^{-2n})$ term decay, and reflection reduction from $\Omega_2$ to
  $\Omega_1$.

## References

* Alexey Kuznetsov, *Computing the Barnes $G$-function and the gamma function in the entire
  complex plane*, arXiv:2109.12061 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Debye Integrand Definition -/

/-- The Debye integrand $u / (e^u - 1)$ with removable singularity filled by $1$ at $u = 0$. -/
noncomputable def debyeIntegrand (u : ℂ) : ℂ :=
  if u = 0 then 1 else u / (Complex.exp u - 1)

/-- Definitional unfolding of `Complex.debyeIntegrand`. -/
theorem debyeIntegrand_def (u : ℂ) :
    debyeIntegrand u = if u = 0 then 1 else u / (Complex.exp u - 1) :=
  rfl

/-- Value of `Complex.debyeIntegrand` at the origin. -/
@[simp, grind =]
theorem debyeIntegrand_zero : debyeIntegrand 0 = 1 := by
  simp [debyeIntegrand_def]

/-- Off the origin, `Complex.debyeIntegrand u` equals `u / (Complex.exp u - 1)`. -/
@[grind =]
theorem debyeIntegrand_of_ne_zero {u : ℂ} (hu : u ≠ 0) :
    debyeIntegrand u = u / (Complex.exp u - 1) := by
  simp [debyeIntegrand_def, hu]

/-! ### Even Bernoulli Number Asymptotics and Universal Bound -/

private lemma abs_bernoulli_even_eq (n : ℕ) :
    |(bernoulli (2 * (n + 1)) : ℝ)| =
      (-1 : ℝ) ^ (n + 1 + 1) * (bernoulli (2 * (n + 1)) : ℝ) := by
  have hpos : (0 : ℝ) < (-1 : ℝ) ^ (n + 1 + 1) * (bernoulli (2 * (n + 1)) : ℝ) := by
    exact_mod_cast TauCeti.neg_one_pow_mul_bernoulli_two_mul_pos (k := n + 1) (Nat.succ_ne_zero n)
  rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma abs_bernoulli_even_div_eq_tsum (n : ℕ) :
    |(bernoulli (2 * (n + 1)) : ℝ)| /
        (2 * ((2 * (n + 1)).factorial : ℝ) * (2 * Real.pi) ^ (-(2 * (n + 1) : ℤ))) =
      ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * (n + 1)) := by
  have hzeta := hasSum_zeta_nat (k := n + 1) (Nat.succ_ne_zero n)
  rw [hzeta.tsum_eq, abs_bernoulli_even_eq]
  have h2pow : (2 : ℝ) ^ (2 * (n + 1)) = 2 * (2 : ℝ) ^ (2 * (n + 1) - 1) := by
    have hsub : 2 * (n + 1) = 1 + (2 * (n + 1) - 1) := by omega
    conv_lhs => rw [hsub, pow_add, pow_one]
  have hzpow : (2 * Real.pi) ^ (-(2 * (n + 1) : ℤ)) =
      ((2 * Real.pi) ^ (2 * (n + 1)))⁻¹ := by
    rw [show -(2 * (n + 1) : ℤ) = -((2 * (n + 1) : ℕ) : ℤ) by push_cast; rfl,
      zpow_neg, zpow_natCast]
  rw [hzpow, mul_pow, h2pow]
  have hfac : ((2 * (n + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n : (2 : ℝ) ^ (2 * (n + 1) - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpi : Real.pi ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp [hfac, h2n, hpi]

/-- Exact asymptotic normalization of the even Bernoulli numbers:
$|B_{2(n+1)}| / (2 (2(n+1))! (2\pi)^{-2(n+1)}) \to 1$ as $n \to \infty$. -/
theorem tendsto_abs_bernoulli_even_div :
    Filter.Tendsto
      (fun n : ℕ ↦ |(bernoulli (2 * (n + 1)) : ℝ)| /
        (2 * ((2 * (n + 1)).factorial : ℝ) * (2 * Real.pi) ^ (-(2 * (n + 1) : ℤ))))
      Filter.atTop (nhds 1) := by
  simp_rw [abs_bernoulli_even_div_eq_tsum]
  have hlo : ∀ n : ℕ, 1 ≤ ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * (n + 1)) := fun n ↦ by
    have hs := (hasSum_zeta_nat (k := n + 1) (Nat.succ_ne_zero n)).summable
    have h1 := hs.le_tsum 1 fun _ _ ↦ by positivity
    simpa using h1
  have hhi : ∀ n : ℕ, ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * (n + 1)) ≤
      1 + (Real.pi ^ 2 / 6) * (1 / 4 : ℝ) ^ n := fun n ↦ by
    have hs := (hasSum_zeta_nat (k := n + 1) (Nat.succ_ne_zero n)).summable
    have hs2 := hs.sum_add_tsum_nat_add 2
    have hsum2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ (2 * (n + 1)) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [zero_pow (by omega : 2 * (n + 1) ≠ 0)]
    rw [← hs2, hsum2]
    refine add_le_add le_rfl ?_
    have hs_tail : Summable fun i : ℕ ↦ (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ (2 * (n + 1)) :=
      (summable_nat_add_iff 2).mpr hs
    have hs_tail2 : Summable fun i : ℕ ↦ (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
    have hsum_tail2_le : ∑' i : ℕ, (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      have hsplit := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
      rw [hasSum_zeta_two.tsum_eq] at hsplit
      have hnn : 0 ≤ ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hterm_le : ∀ i : ℕ, (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ (2 * (n + 1)) ≤
        (1 / 4 : ℝ) ^ n * ((1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2) := fun i ↦ by
      have hge2 : (2 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
      have hpow2 : (4 : ℝ) ^ n ≤ ((i + 2 : ℕ) : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n by norm_num, ← pow_mul]
        exact pow_le_pow_left₀ (by positivity) hge2 (2 * n)
      have hsplit : ((i + 2 : ℕ) : ℝ) ^ (2 * (n + 1)) =
          ((i + 2 : ℕ) : ℝ) ^ (2 * n) * ((i + 2 : ℕ) : ℝ) ^ 2 := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      have hden : (4 : ℝ) ^ n * ((i + 2 : ℕ) : ℝ) ^ 2 ≤ ((i + 2 : ℕ) : ℝ) ^ (2 * (n + 1)) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
      rw [one_div_pow, div_mul_div_comm, one_mul]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    have hle := hs_tail.tsum_le_tsum hterm_le (hs_tail2.mul_left _)
    rw [tsum_mul_left] at hle
    calc ∑' i : ℕ, (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ (2 * (n + 1))
        ≤ (1 / 4 : ℝ) ^ n * ∑' i : ℕ, (1 : ℝ) / ((i + 2 : ℕ) : ℝ) ^ 2 := hle
      _ ≤ (1 / 4 : ℝ) ^ n * (Real.pi ^ 2 / 6) := by gcongr
      _ = (Real.pi ^ 2 / 6) * (1 / 4 : ℝ) ^ n := by ring
  have hlim_hi : Filter.Tendsto (fun n : ℕ ↦ 1 + (Real.pi ^ 2 / 6) * (1 / 4 : ℝ) ^ n)
      Filter.atTop (nhds 1) := by
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hgeom)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_hi hlo hhi

/-- Universal factorial bound for even Bernoulli numbers:
$|B_{2(n+1)}| / (2(n+1))! \le (\pi^2 / 3) / (2\pi)^{2(n+1)}$ for every $n \in \mathbb{N}$. -/
theorem abs_bernoulli_even_div_factorial_le (n : ℕ) :
    |(bernoulli (2 * (n + 1)) : ℝ)| / ((2 * (n + 1)).factorial : ℝ) ≤
      (Real.pi ^ 2 / 3) / (2 * Real.pi) ^ (2 * (n + 1)) := by
  have hbound := TauCeti.abs_bernoulliFun_le_pi_sq_div_three_mul_factorial_div (2 * (n + 1))
    (Set.left_mem_Icc.mpr zero_le_one)
  rw [bernoulliFun_eval_zero] at hbound
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * (n + 1)).factorial : ℝ))]
  exact hbound.trans_eq (by ring)

/-! ### Power Series and Holomorphy of the Debye Integrand -/

private noncomputable def debyeIntegrandCoeff (n : ℕ) : ℂ :=
  (bernoulli n : ℂ) / (n.factorial : ℂ)

private lemma summable_norm_debyeIntegrandCoeff_mul_rpow {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * Real.pi) :
    Summable fun n : ℕ ↦ ‖debyeIntegrandCoeff n‖ * r ^ n := by
  let q : ℝ := r / (2 * Real.pi)
  have hq0 : 0 ≤ q := div_nonneg hr0 (by positivity)
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 hr
  have hgeom : Summable fun n : ℕ ↦ (Real.pi ^ 2 / 3) * q ^ (n + 2) :=
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective
      (add_left_injective 2)).mul_left (Real.pi ^ 2 / 3)
  rw [← summable_nat_add_iff 2]
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  dsimp only [debyeIntegrandCoeff]
  rcases Nat.even_or_odd (m + 2) with ⟨k, hk⟩ | hodd
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    have hm2 : m + 2 = 2 * (j + 1) := by omega
    rw [hm2, norm_div, Complex.norm_natCast,
      show (bernoulli (2 * (j + 1)) : ℂ) = (((bernoulli (2 * (j + 1)) : ℚ) : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hpow : r ^ (2 * (j + 1)) / (2 * Real.pi) ^ (2 * (j + 1)) = q ^ (2 * (j + 1)) := by
      rw [div_pow]
    calc |(bernoulli (2 * (j + 1)) : ℝ)| / ((2 * (j + 1)).factorial : ℝ) * r ^ (2 * (j + 1))
        ≤ (Real.pi ^ 2 / 3) / (2 * Real.pi) ^ (2 * (j + 1)) * r ^ (2 * (j + 1)) :=
          mul_le_mul_of_nonneg_right (abs_bernoulli_even_div_factorial_le j) (by positivity)
      _ = (Real.pi ^ 2 / 3) * (r ^ (2 * (j + 1)) / (2 * Real.pi) ^ (2 * (j + 1))) := by ring
      _ = (Real.pi ^ 2 / 3) * q ^ (2 * (j + 1)) := by rw [hpow]
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp only [Rat.cast_zero, zero_div, norm_zero, zero_mul]
    positivity

private lemma exp_sub_one_ne_zero_of_ne_zero_of_norm_lt {u : ℂ} (hu0 : u ≠ 0)
    (hu : ‖u‖ < 2 * Real.pi) : Complex.exp u - 1 ≠ 0 := by
  intro h
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hnorm : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hnorm] at hu
  have hn_lt : |(n : ℝ)| < 1 := by
    nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    have hlt : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := abs_lt.mp hn_lt
    have hlt' : -1 < n ∧ n < 1 := ⟨by exact_mod_cast hlt.1, by exact_mod_cast hlt.2⟩
    omega
  subst hn0
  simp at hu0

private lemma hasFPowerSeriesOnBall_ofScalars_two_pi {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hr : ∀ r : ℝ, 0 ≤ r → r < 2 * Real.pi → Summable fun n : ℕ ↦ ‖c n‖ * r ^ n)
    (hs : ∀ u : ℂ, ‖u‖ < 2 * Real.pi → HasSum (fun n : ℕ ↦ c n * u ^ n) (f u)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0
      (ENNReal.ofReal (2 * Real.pi)) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal (2 * Real.pi) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr_lt ↦ ?_
    have hr_real : (r : ℝ) < 2 * Real.pi := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hr_lt
    have hsum := hr r r.val_nonneg hr_real
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually
      (eventually_le_nhds zero_lt_one)))
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup' hne fun k ↦ ‖c k‖ * (r : ℝ) ^ k)
    refine FormalMultilinearSeries.le_radius_of_bound p C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    by_cases hn : n < N
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)
      exact (Finset.le_sup' (fun k ↦ ‖c k‖ * (r : ℝ) ^ k) hmem).trans (le_max_right _ _)
    · exact (hN n (not_lt.mp hn)).trans (le_max_left _ _)
  refine ⟨hrad, by simp [Real.pi_pos], fun {y} hy ↦ ?_⟩
  have hy_norm : ‖y‖ < 2 * Real.pi := by
    rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs y hy_norm

/-- Bernoulli power series expansion of `Complex.debyeIntegrand` on `‖u‖ < 2 * Real.pi`:
$\frac{u}{e^u - 1} = \sum_{n=0}^{\infty} \frac{B_n}{n!} u^n$. -/
theorem hasSum_debyeIntegrand {u : ℂ} (hu : ‖u‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) / (n.factorial : ℂ) * u ^ n) (debyeIntegrand u) := by
  change HasSum (fun n : ℕ ↦ debyeIntegrandCoeff n * u ^ n) (debyeIntegrand u)
  by_cases hu0 : u = 0
  · subst hu0
    rw [debyeIntegrand_zero]
    convert hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ debyeIntegrandCoeff n * (0 : ℂ) ^ n)
      fun n hn ↦ by rw [zero_pow hn, mul_zero]
    simp [debyeIntegrandCoeff]
  · let a : ℕ → ℂ := fun n ↦ debyeIntegrandCoeff n * u ^ n
    let b : ℕ → ℂ := fun n ↦ (if n = 0 then (0 : ℂ) else (n.factorial : ℂ)⁻¹) * u ^ n
    have ha_norm : Summable fun n : ℕ ↦ ‖a n‖ := by
      refine (summable_norm_debyeIntegrandCoeff_mul_rpow (norm_nonneg u) hu).congr fun n ↦ ?_
      simp [a, norm_pow]
    have hb_exp : HasSum b (Complex.exp u - 1) := by
      have hexp : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℂ)) (Complex.exp u) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp u
      have h1 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 (1 : ℂ)
      refine (hexp.sub h1).congr_fun fun n ↦ ?_
      by_cases hn : n = 0 <;> simp [b, hn, div_eq_inv_mul]
    have hb_norm : Summable fun n : ℕ ↦ ‖b n‖ := by
      refine (Real.summable_pow_div_factorial ‖u‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ ?_
      dsimp only [b]
      split_ifs
      · simp only [zero_mul, norm_zero]
        positivity
      · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
    rw [hb_exp.tsum_eq] at hcauchy
    have hcoeff : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), a k * b (n - k)) =
        if n = 1 then u else 0 := by
      intro n
      have hps : (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (bernoulliPowerSeries ℂ) *
            PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1)) =
          PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) := by
        rw [← bernoulliPowerSeries_mul_exp_sub_one ℂ, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          a k * b (n - k) =
            (PowerSeries.coeff k (bernoulliPowerSeries ℂ) *
              PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1)) * u ^ n := by
        intro k hk
        have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
        have hca : a k = PowerSeries.coeff k (bernoulliPowerSeries ℂ) * u ^ k := by
          simp [a, debyeIntegrandCoeff, bernoulliPowerSeries, div_eq_mul_inv]
        have hcb : b (n - k) = PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1) * u ^ (n - k) := by
          dsimp only [b]
          rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, eq_ratCast]
          push_cast
          by_cases h0 : n - k = 0 <;> simp [h0]
        rw [hca, hcb]
        calc (PowerSeries.coeff k (bernoulliPowerSeries ℂ) * u ^ k) *
              (PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1) * u ^ (n - k))
            = (PowerSeries.coeff k (bernoulliPowerSeries ℂ) *
                PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1)) * (u ^ k * u ^ (n - k)) := by
              ring
          _ = (PowerSeries.coeff k (bernoulliPowerSeries ℂ) *
                PowerSeries.coeff (n - k) (PowerSeries.exp ℂ - 1)) * u ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hkn]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hps, PowerSeries.coeff_X]
      split_ifs with hn1 <;> simp [hn1]
    simp_rw [hcoeff] at hcauchy
    have hprod : (∑' n : ℕ, a n) * (Complex.exp u - 1) = u :=
      hcauchy.unique (hasSum_ite_eq 1 u)
    have hne : Complex.exp u - 1 ≠ 0 := exp_sub_one_ne_zero_of_ne_zero_of_norm_lt hu0 hu
    have htsum : ∑' n : ℕ, a n = debyeIntegrand u := by
      rw [debyeIntegrand_of_ne_zero hu0, eq_div_iff hne]
      exact hprod
    rw [← htsum]
    exact ha_norm.of_norm.hasSum

private lemma hasFPowerSeriesOnBall_debyeIntegrand :
    HasFPowerSeriesOnBall debyeIntegrand
      (FormalMultilinearSeries.ofScalars ℂ debyeIntegrandCoeff) 0
      (ENNReal.ofReal (2 * Real.pi)) :=
  hasFPowerSeriesOnBall_ofScalars_two_pi
    (fun _ hr0 hr ↦ summable_norm_debyeIntegrandCoeff_mul_rpow hr0 hr)
    fun _ hu ↦ hasSum_debyeIntegrand hu

private lemma ball_zero_eq_eball_zero_two_pi :
    Metric.ball (0 : ℂ) (2 * Real.pi) =
      Metric.eball (0 : ℂ) (ENNReal.ofReal (2 * Real.pi)) := by
  ext u
  rw [Metric.mem_ball, dist_zero_right, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity), coe_nnNorm]

/-- `Complex.debyeIntegrand` is complex differentiable on `Metric.ball 0 (2 * Real.pi)`. -/
theorem differentiableOn_debyeIntegrand_ball :
    DifferentiableOn ℂ debyeIntegrand (Metric.ball 0 (2 * Real.pi)) := by
  rw [ball_zero_eq_eball_zero_two_pi]
  exact hasFPowerSeriesOnBall_debyeIntegrand.differentiableOn

/-- `Complex.debyeIntegrand` is continuous on `Metric.ball 0 (2 * Real.pi)`. -/
theorem continuousOn_debyeIntegrand_ball :
    ContinuousOn debyeIntegrand (Metric.ball 0 (2 * Real.pi)) :=
  differentiableOn_debyeIntegrand_ball.continuousOn

/-! ### Complex Debye Function, Power Series, and Derivative -/

/-- The complex Debye function $D(w) = \int_0^w \frac{u \, du}{e^u - 1}$, parameterized along the
straight segment $[0, 1] \ni t \mapsto t w$. -/
noncomputable def debye (w : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, debyeIntegrand ((t : ℂ) * w) * w

/-- Definitional unfolding of `Complex.debye`. -/
theorem debye_def (w : ℂ) :
    debye w = ∫ t : ℝ in (0 : ℝ)..1, debyeIntegrand ((t : ℂ) * w) * w :=
  rfl

/-- Value of `Complex.debye` at the origin. -/
@[simp, grind =]
theorem debye_zero : debye 0 = 0 := by
  simp [debye_def]

private noncomputable def debyeCoeff (n : ℕ) : ℂ :=
  match n with
  | 0 => 0
  | k + 1 => (bernoulli k : ℂ) / (((k + 1).factorial : ℝ) : ℂ)

private lemma integrable_debye_term (w : ℂ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ((Complex.continuous_ofReal.pow n).mul continuous_const).integrableOn_Ioc

private lemma integral_Ioc_ofReal_pow_unit (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ n = (1 : ℂ) / (n + 1 : ℂ) := by
  have hreal : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ^ n = (1 : ℝ) / (n + 1 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  have h := Complex.ofRealCLM.integral_comp_comm (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (φ := fun t : ℝ ↦ t ^ n) (continuous_pow n).integrableOn_Ioc
  simpa [hreal] using h

private lemma integral_norm_debye_term (w : ℂ) (n : ℕ) :
    ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1))‖ =
      ‖debyeIntegrandCoeff n‖ * ‖w‖ ^ (n + 1) / (n + 1 : ℝ) := by
  have hnorm : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1))‖ =
        t ^ n * (‖debyeIntegrandCoeff n‖ * ‖w‖ ^ (n + 1)) := by
    intro t ht
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht.1.le, norm_mul, norm_pow]
  have hreal : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ^ n = (1 : ℝ) / (n + 1 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioc hnorm, integral_mul_const, hreal]
  ring

/-- Full Bernoulli power series expansion of `Complex.debye` on `‖w‖ < 2 * Real.pi`:
$D(w) = \sum_{n=0}^{\infty} \frac{B_n}{(n + 1)!} w^{n + 1}$. -/
theorem hasSum_debye_all {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) / (((n + 1).factorial : ℝ) : ℂ) * w ^ (n + 1))
      (debye w) := by
  have hs_int : Summable fun n : ℕ ↦
      ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, ‖(t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1))‖ := by
    simp_rw [integral_norm_debye_term]
    have hbase := (summable_norm_debyeIntegrandCoeff_mul_rpow (norm_nonneg w) hw).mul_right ‖w‖
    refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    calc ‖debyeIntegrandCoeff n‖ * ‖w‖ ^ (n + 1) / (n + 1 : ℝ)
        ≤ ‖debyeIntegrandCoeff n‖ * ‖w‖ ^ (n + 1) / 1 := by gcongr
      _ = ‖debyeIntegrandCoeff n‖ * ‖w‖ ^ n * ‖w‖ := by rw [div_one, pow_succ, mul_assoc]
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) ↦ (t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1)))
    (integrable_debye_term w) hs_int
  have hterm : (fun n : ℕ ↦
      ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1))) =
      fun n : ℕ ↦ (bernoulli n : ℂ) / (((n + 1).factorial : ℝ) : ℂ) * w ^ (n + 1) := by
    funext n
    rw [integral_mul_const, integral_Ioc_ofReal_pow_unit]
    have hfac : (((n + 1).factorial : ℝ) : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp only [debyeIntegrandCoeff]
    rw [hfac]
    field_simp [hfac0, hn1]
  have hint : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1,
      ∑' n : ℕ, (t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1)) = debye w := by
    rw [debye_def, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htw : ‖(t : ℂ) * w‖ < 2 * Real.pi := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
      calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 2 * Real.pi := hw
    have hs := (hasSum_debyeIntegrand htw).mul_right w
    rw [← hs.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change (t : ℂ) ^ n * (debyeIntegrandCoeff n * w ^ (n + 1)) =
      debyeIntegrandCoeff n * ((t : ℂ) * w) ^ n * w
    rw [mul_pow, pow_succ]
    ring
  rwa [hterm, hint] at hsum_int

/-- Separated even-Bernoulli power series expansion of `Complex.debye` on `‖w‖ < 2 * Real.pi`:
$D(w) - \left(w - \frac{w^2}{4}\right) =
\sum_{n=0}^{\infty} \frac{B_{2(n+1)}}{(2n+3)!} w^{2n+3}$. -/
theorem hasSum_debye {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦
        (bernoulli (2 * (n + 1)) : ℂ) * w ^ (2 * (n + 1) + 1) /
          (((2 * (n + 1) + 1).factorial : ℝ) : ℂ))
      (debye w - (w - w ^ 2 / 4)) := by
  let f : ℕ → ℂ := fun n ↦ (bernoulli n : ℂ) / (((n + 1).factorial : ℝ) : ℂ) * w ^ (n + 1)
  have hall := hasSum_debye_all hw
  have hshift : HasSum (fun m : ℕ ↦ f (m + 2)) (debye w - ∑ i ∈ Finset.range 2, f i) :=
    (hasSum_nat_add_iff' 2).mpr hall
  have hf01 : ∑ i ∈ Finset.range 2, f i = w - w ^ 2 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [f]
    simp only [bernoulli_zero, bernoulli_one]
    push_cast
    ring
  rw [hf01] at hshift
  have hs_even : Summable fun n : ℕ ↦ f (2 * n + 2) :=
    hshift.summable.comp_injective fun a b hab ↦ by omega
  have hodd_zero : ∀ n : ℕ, f (2 * n + 1 + 2) = 0 := fun n ↦ by
    dsimp only [f]
    rw [bernoulli_eq_zero_of_odd (⟨n + 1, by omega⟩ : Odd (2 * n + 1 + 2)) (by omega)]
    simp
  have hcomb : HasSum (fun m : ℕ ↦ f (m + 2)) ((∑' n : ℕ, f (2 * n + 2)) + 0) :=
    hs_even.hasSum.even_add_odd (by simpa only [hodd_zero] using hasSum_zero)
  have heq : ∑' n : ℕ, f (2 * n + 2) = debye w - (w - w ^ 2 / 4) := by
    have := hshift.unique hcomb
    simpa using this.symm
  rw [← heq]
  refine hs_even.hasSum.congr_fun fun n ↦ ?_
  dsimp only [f]
  rw [show 2 * n + 2 = 2 * (n + 1) by omega]
  ring

private lemma hasFPowerSeriesOnBall_debye :
    HasFPowerSeriesOnBall debye (FormalMultilinearSeries.ofScalars ℂ debyeCoeff) 0
      (ENNReal.ofReal (2 * Real.pi)) := by
  refine hasFPowerSeriesOnBall_ofScalars_two_pi ?_ ?_
  · intro r hr0 hr
    rw [← summable_nat_add_iff 1]
    have hbase := summable_norm_debyeIntegrandCoeff_mul_rpow hr0 hr
    refine (hbase.mul_right r).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hfac : (((n + 1).factorial : ℝ) : ℂ) = ((n + 1 : ℝ) : ℂ) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    dsimp only [debyeCoeff, debyeIntegrandCoeff]
    rw [hfac, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), Complex.norm_natCast,
      norm_div, Complex.norm_natCast, pow_succ]
    have hinv : ((n + 1 : ℝ) * (n.factorial : ℝ))⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [show (0 : ℝ) < n.factorial by positivity])
    calc ‖(bernoulli n : ℂ)‖ / ((n + 1 : ℝ) * (n.factorial : ℝ)) * (r ^ n * r)
        = (‖(bernoulli n : ℂ)‖ * ((n + 1 : ℝ) * (n.factorial : ℝ))⁻¹) * (r ^ n * r) := by ring
      _ ≤ (‖(bernoulli n : ℂ)‖ * (n.factorial : ℝ)⁻¹) * (r ^ n * r) := by gcongr
      _ = ‖(bernoulli n : ℂ)‖ / (n.factorial : ℝ) * r ^ n * r := by ring
  · intro w hw
    have hsum := hasSum_debye_all hw
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [debyeCoeff, pow_zero, mul_one, sub_zero]
    exact hsum.congr_fun fun _ ↦ rfl

/-- `Complex.debye` is complex differentiable on `Metric.ball 0 (2 * Real.pi)`. -/
theorem differentiableOn_debye_ball :
    DifferentiableOn ℂ debye (Metric.ball 0 (2 * Real.pi)) := by
  rw [ball_zero_eq_eball_zero_two_pi]
  exact hasFPowerSeriesOnBall_debye.differentiableOn

/-- Complex derivative of `Complex.debye` on `‖w‖ < 2 * Real.pi`:
$D'(w) = \mathrm{debyeIntegrand}(w)$. -/
theorem hasDerivAt_debye {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) :
    HasDerivAt debye (debyeIntegrand w) w := by
  have hmem : w ∈ Metric.ball (0 : ℂ) (2 * Real.pi) := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hdiff : DifferentiableAt ℂ debye w :=
    differentiableOn_debye_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  refine hdiff.hasDerivAt.congr_deriv ?_
  have hy : ‖w‖ₑ < ENNReal.ofReal (2 * Real.pi) := by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact hw
  have hiter := hasFPowerSeriesOnBall_debye.iteratedDeriv_eq_tsum_descFactorial_mul_pow hy 1
  rw [iteratedDeriv_one] at hiter
  rw [hiter]
  have hsum : HasSum (fun k : ℕ ↦ (k.descFactorial 1 : ℂ) * debyeCoeff k * w ^ (k - 1))
      (debyeIntegrand w) := by
    have h0 : (0 : ℕ).descFactorial 1 = 0 := by decide
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    refine (hasSum_debyeIntegrand hw).congr_fun fun n ↦ ?_
    simp only [debyeCoeff, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      Nat.add_sub_cancel]
    have hfac : (((n + 1).factorial : ℝ) : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac]
    push_cast
    field_simp [hn1, hfac0]
  exact hsum.tsum_eq

/-! ### Maximon--Kuznetsov Dilogarithm--Debye Identity -/

/-- Exact identity between the principal complex dilogarithm and the complex Debye function:
$\mathrm{Li}_2(z) = D(-\log(1 - z))$ whenever $1 - z \in \mathbb{C} \setminus (-\infty, 0]$ and
$\|\log(1 - z)\| < 2\pi$. -/
theorem polylog_two_eq_debye_neg_log {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hlog : ‖Complex.log (1 - z)‖ < 2 * Real.pi) :
    TauCeti.Polylog.polylog 2 z = debye (-Complex.log (1 - z)) := by
  let w : ℂ := -Complex.log (1 - z)
  have hw_norm : ‖w‖ < 2 * Real.pi := by simpa [w] using hlog
  have harg_lt : |(1 - z).arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hz)⟩
  let γ : ℝ → ℂ := fun t ↦ 1 - Complex.exp (-((t : ℂ) * w))
  let F : ℝ → ℂ := fun t ↦ TauCeti.Polylog.polylog 2 (γ t) - debye ((t : ℂ) * w)
  have him_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(-((t : ℂ) * w)).im| < Real.pi := by
    intro t ht
    have him : (-((t : ℂ) * w)).im = t * (1 - z).arg := by
      simp [w, Complex.log_im]
    rw [him, abs_mul, abs_of_nonneg ht.1]
    calc t * |(1 - z).arg| ≤ 1 * |(1 - z).arg| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = |(1 - z).arg| := one_mul _
      _ < Real.pi := harg_lt
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htw_norm : ‖(t : ℂ) * w‖ < 2 * Real.pi := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
      calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 2 * Real.pi := hw_norm
    have hγ_deriv : HasDerivAt γ (w * Complex.exp (-((t : ℂ) * w))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * w)) (-w) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const w).fun_neg
      have hexp := ((Complex.hasDerivAt_exp (-((t : ℂ) * w))).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t hlin
      exact (hexp.const_sub (1 : ℂ)).congr_deriv (by simp [smul_eq_mul])
    have him_oo : (-((t : ℂ) * w)).im ∈ Set.Ioo (-Real.pi) Real.pi := abs_lt.mp (him_lt t ht)
    have h1γ : 1 - γ t ∈ Complex.slitPlane := by
      rw [show 1 - γ t = Complex.exp (-((t : ℂ) * w)) by simp [γ]]
      exact Complex.expOpenPartialHomeomorph.map_source him_oo
    have hlog_γ : Complex.log (1 - γ t) = -((t : ℂ) * w) := by
      rw [show 1 - γ t = Complex.exp (-((t : ℂ) * w)) by simp [γ]]
      exact Complex.log_exp him_oo.1 him_oo.2.le
    have hdebye_deriv :
        HasDerivAt (fun s : ℝ ↦ debye ((s : ℂ) * w)) (debyeIntegrand ((t : ℂ) * w) * w) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
      have hd := ((hasDerivAt_debye htw_norm).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hlin
      exact hd.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hpoly_deriv :
        HasDerivAt (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 (γ s))
          (debyeIntegrand ((t : ℂ) * w) * w) t := by
      by_cases hγ0 : γ t = 0
      · have hexp1 : Complex.exp (-((t : ℂ) * w)) = 1 := by
          have : 1 - Complex.exp (-((t : ℂ) * w)) = 0 := hγ0
          linear_combination -this
        have htw0 : (t : ℂ) * w = 0 := by
          have h := hlog_γ
          rw [show 1 - γ t = Complex.exp (-((t : ℂ) * w)) by simp [γ], hexp1,
            Complex.log_one] at h
          linear_combination h
        have hd0 : HasDerivAt (TauCeti.Polylog.polylog 2) 1 (γ t) := by
          rw [hγ0]
          exact TauCeti.Polylog.hasDerivAt_polylog_two_zero
        have hd := (hd0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_deriv
        refine hd.congr_deriv ?_
        rw [htw0, debyeIntegrand_zero]
        simp [smul_eq_mul]
      · have hd := ((TauCeti.Polylog.hasDerivAt_polylog_two h1γ hγ0).hasFDerivAt.restrictScalars
            ℝ).comp_hasDerivAt t hγ_deriv
        refine hd.congr_deriv ?_
        let u : ℂ := (t : ℂ) * w
        have hu0 : u ≠ 0 := by
          intro h0
          apply hγ0
          change 1 - Complex.exp (-u) = 0
          rw [h0, neg_zero, Complex.exp_zero, sub_self]
        have hexp_ne : Complex.exp u - 1 ≠ 0 := by
          intro he
          apply hγ0
          have he1 : Complex.exp u = 1 := sub_eq_zero.mp he
          have heneg : Complex.exp (-u) = 1 := by rw [Complex.exp_neg, he1, inv_one]
          change 1 - Complex.exp (-u) = 0
          rw [heneg, sub_self]
        have hexp_rel : Complex.exp (-u) * (Complex.exp u - 1) = 1 - Complex.exp (-u) := by
          rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        have h1m : 1 - Complex.exp (-u) ≠ 0 := hγ0
        have hquot : Complex.exp (-u) / (1 - Complex.exp (-u)) = 1 / (Complex.exp u - 1) := by
          rw [div_eq_div_iff h1m hexp_ne, one_mul, hexp_rel]
        rw [debyeIntegrand_of_ne_zero hu0, hlog_γ]
        simp only [ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        change w * Complex.exp (-u) * (-(-u) / (1 - Complex.exp (-u))) =
          u / (Complex.exp u - 1) * w
        calc w * Complex.exp (-u) * (-(-u) / (1 - Complex.exp (-u)))
            = u * w * (Complex.exp (-u) / (1 - Complex.exp (-u))) := by ring
          _ = u * w * (1 / (Complex.exp u - 1)) := by rw [hquot]
          _ = u / (Complex.exp u - 1) * w := by ring
    exact (hpoly_deriv.sub hdebye_deriv).congr_deriv (sub_self _)
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume 0 1 := intervalIntegrable_const
  have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint0
  rw [intervalIntegral.integral_zero] at hdiff
  have hF0 : F 0 = 0 := by simp [F, γ]
  have hF1 : F 1 = TauCeti.Polylog.polylog 2 z - debye (-Complex.log (1 - z)) := by
    have h1z0 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
    simp [F, γ, w, Complex.exp_log h1z0]
  rw [hF1, hF0, sub_zero] at hdiff
  exact (sub_eq_zero.mp hdiff.symm)

/-! ### Domain $\Omega_1$ Sharp Logarithm Bound, Series Decay, and $\Omega_2$ Reflection -/

/-- Sharp logarithmic domain bound on $\Omega_1$:
if $\|z\| \le 1$ and $\mathrm{Re}(z) \le 1/2$, then $\|\log(1 - z)\| \le \pi / 3$. -/
theorem norm_log_one_sub_le_pi_div_three {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re ≤ 1 / 2) :
    ‖Complex.log (1 - z)‖ ≤ Real.pi / 3 := by
  let w : ℂ := 1 - z
  have hw_re_ge : 1 / 2 ≤ w.re := by
    dsimp only [w]
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hw_re_pos : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_sq_le : ‖w‖ ^ 2 ≤ 2 * w.re := by
    have hz_sq : ‖1 - w‖ ^ 2 ≤ 1 := by
      have : 1 - w = z := by dsimp only [w]; ring
      rw [this]
      exact pow_le_one₀ (norm_nonneg z) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at hz_sq
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hz_sq
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  let a : ℝ := |w.arg|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha_lt : a < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have hw_re_eq : w.re = ‖w‖ * Real.cos a := by
    have hcos := Complex.cos_arg hw0
    rw [← Real.cos_abs w.arg] at hcos
    change Real.cos a = w.re / ‖w‖ at hcos
    rw [hcos, mul_div_cancel₀ _ hw_norm_pos.ne']
  have hcos_pos : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt⟩
  have hw_le : ‖w‖ ≤ 2 * Real.cos a := by
    rw [hw_re_eq] at hw_sq_le
    nlinarith
  have hcos_ge : 1 / 2 ≤ Real.cos a := by
    have hsq : (1 / 2 : ℝ) ≤ 2 * Real.cos a ^ 2 := by
      calc (1 / 2 : ℝ) ≤ w.re := hw_re_ge
        _ = ‖w‖ * Real.cos a := hw_re_eq
        _ ≤ (2 * Real.cos a) * Real.cos a := mul_le_mul_of_nonneg_right hw_le hcos_pos.le
        _ = 2 * Real.cos a ^ 2 := by ring
    nlinarith [hcos_pos]
  have ha_le : a ≤ Real.pi / 3 := by
    by_contra hlt
    push Not at hlt
    have hanti := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨ha0, by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_pi_div_three] at hanti
    linarith
  have hw_ge : (2 * Real.cos a)⁻¹ ≤ ‖w‖ := by
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    rw [hw_re_eq] at hw_re_ge
    linarith
  have hlog_abs : |Real.log ‖w‖| ≤ Real.log (2 * Real.cos a) := by
    have h2cos_ge1 : 1 ≤ 2 * Real.cos a := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * Real.cos a) := Real.log_nonneg h2cos_ge1
    refine abs_le.mpr ⟨?_, Real.log_le_log hw_norm_pos hw_le⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr (by positivity)) hw_ge
  let g : ℝ → ℝ := fun t ↦ (Real.log (2 * Real.cos t)) ^ 2 + t ^ 2
  have hg_mono : MonotoneOn g (Set.Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3)) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.pow (ContinuousOn.log ?_ ?_) 2)
        (continuous_pow 2).continuousOn
      · exact (continuous_const.mul Real.continuous_cos).continuousOn
      · intro t ht
        have hcos : 1 / 2 ≤ Real.cos t := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos]) ht.2
        linarith
    · intro t ht
      rw [interior_Icc] at ht
      have hcos : 1 / 2 ≤ Real.cos t := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos]) ht.2.le
      have h2cos_ne : 2 * Real.cos t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (2 * Real.cos u))
          ((-2 * Real.sin t) / (2 * Real.cos t)) t := by
        have h := ((Real.hasDerivAt_cos t).const_mul 2).log h2cos_ne
        exact h.congr_deriv (by ring)
      exact ((hd1.pow 2).add ((hasDerivAt_id t).pow 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hcos : 1 / 2 ≤ Real.cos t := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos]) ht.2.le
      have hcos_pos' : 0 < Real.cos t := by linarith
      have h2cos_ne : 2 * Real.cos t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (2 * Real.cos u))
          ((-2 * Real.sin t) / (2 * Real.cos t)) t := by
        have h := ((Real.hasDerivAt_cos t).const_mul 2).log h2cos_ne
        exact h.congr_deriv (by ring)
      have hdg : HasDerivAt g
          (2 * Real.log (2 * Real.cos t) ^ (2 - 1) * (-2 * Real.sin t / (2 * Real.cos t)) +
            2 * id t ^ (2 - 1) * 1) t :=
        (hd1.pow 2).add ((hasDerivAt_id t).pow 2)
      rw [hdg.deriv]
      have hsin_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos, ht.2])
      have hsin_le : Real.sin t ≤ t := Real.sin_le ht.1.le
      have hlog_nn : 0 ≤ Real.log (2 * Real.cos t) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * Real.cos t) ≤ Real.cos t := by
        rw [Real.log_mul two_ne_zero hcos_pos'.ne']
        have h1 := Real.log_le_sub_one_of_pos two_pos
        have h2 := Real.log_le_sub_one_of_pos hcos_pos'
        linarith
      have hprod : Real.sin t * Real.log (2 * Real.cos t) ≤ t * Real.cos t :=
        mul_le_mul hsin_le hlog_le hlog_nn ht.1.le
      have hdiv : Real.log (2 * Real.cos t) * (Real.sin t / Real.cos t) ≤ t := by
        rw [mul_div_assoc', div_le_iff₀ hcos_pos']
        linarith
      have hrew : 2 * Real.log (2 * Real.cos t) ^ (2 - 1) * (-2 * Real.sin t / (2 * Real.cos t)) +
          2 * id t ^ (2 - 1) * 1 =
          2 * (t - Real.log (2 * Real.cos t) * (Real.sin t / Real.cos t)) := by
        simp only [Nat.reduceSub, pow_one, id_eq]
        field_simp [hcos_pos'.ne']
        ring
      rw [hrew]
      linarith
  have hlog_sq_le : ‖Complex.log w‖ ^ 2 ≤ (Real.pi / 3) ^ 2 := by
    have hg_le : g a ≤ g (Real.pi / 3) :=
      hg_mono ⟨ha0, ha_le⟩ ⟨by positivity, le_rfl⟩ ha_le
    have hg_end : g (Real.pi / 3) = (Real.pi / 3) ^ 2 := by
      simp [g, Real.cos_pi_div_three]
    have hnorm_sq : ‖Complex.log w‖ ^ 2 ≤ g a := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.log_re, Complex.log_im]
      have h1 : Real.log ‖w‖ * Real.log ‖w‖ ≤ Real.log (2 * Real.cos a) ^ 2 := by
        rw [← sq, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.log ‖w‖)]) hlog_abs
      have h2 : w.arg * w.arg = a ^ 2 := by rw [← sq, ← sq_abs]
      dsimp only [g]
      linarith
    exact hnorm_sq.trans (hg_le.trans_eq hg_end)
  nlinarith [norm_nonneg (Complex.log w), Real.pi_pos]

/-- Sharpness witness for `Complex.norm_log_one_sub_le_pi_div_three`: at
$z = e^{i\pi/3} = \frac{1}{2} + \frac{\sqrt{3}}{2} i \in \Omega_1$,
$\|\log(1 - z)\| = \pi / 3$. -/
theorem norm_log_one_sub_exp_pi_div_three_mul_I :
    ‖Complex.log (1 - ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I))‖ = Real.pi / 3 := by
  have hexp : 1 - ((1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) =
      Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  rw [hexp, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
    Complex.norm_I, mul_one]

/-- On $\Omega_1 = \{z \in \mathbb{C} : \|z\| \le 1,\ \mathrm{Re}(z) \le 1/2\}$, the complex
dilogarithm equals the Debye function $D(-\log(1 - z))$. -/
theorem polylog_two_eq_debye_on_omega1 {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re ≤ 1 / 2) :
    TauCeti.Polylog.polylog 2 z = debye (-Complex.log (1 - z)) := by
  have hslit : 1 - z ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hlog : ‖Complex.log (1 - z)‖ < 2 * Real.pi :=
    (norm_log_one_sub_le_pi_div_three hz hre).trans_lt (by linarith [Real.pi_pos])
  exact polylog_two_eq_debye_neg_log hslit hlog

/-- Explicit geometric bound on the Debye series terms over $\Omega_1$:
for $\|z\| \le 1$, $\mathrm{Re}(z) \le 1/2$, and $n \in \mathbb{N}$, the $(n+1)$-st even-Bernoulli
term has norm at most $(\pi^3 / 9) / 6^{2(n+1)}$. -/
theorem norm_debye_term_le_on_omega1 {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re ≤ 1 / 2) (n : ℕ) :
    ‖(bernoulli (2 * (n + 1)) : ℂ) * (-Complex.log (1 - z)) ^ (2 * (n + 1) + 1) /
        (((2 * (n + 1) + 1).factorial : ℝ) : ℂ)‖ ≤
      (Real.pi ^ 3 / 9) / (6 : ℝ) ^ (2 * (n + 1)) := by
  have hlog := norm_log_one_sub_le_pi_div_three hz hre
  have hfac_le : ((2 * (n + 1)).factorial : ℝ) ≤ ((2 * (n + 1) + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  have hfac1_pos : (0 : ℝ) < ((2 * (n + 1) + 1).factorial : ℝ) := by positivity
  rw [norm_div, norm_mul, norm_pow, norm_neg,
    show (bernoulli (2 * (n + 1)) : ℂ) = (((bernoulli (2 * (n + 1)) : ℚ) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_of_nonneg hfac1_pos.le]
  have h1 : |(bernoulli (2 * (n + 1)) : ℝ)| * ‖Complex.log (1 - z)‖ ^ (2 * (n + 1) + 1) /
      ((2 * (n + 1) + 1).factorial : ℝ) ≤
      (|(bernoulli (2 * (n + 1)) : ℝ)| / ((2 * (n + 1)).factorial : ℝ)) *
        (Real.pi / 3) ^ (2 * (n + 1) + 1) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlog _) (abs_nonneg _))
      (by positivity) hfac_le
  refine h1.trans ?_
  calc (|(bernoulli (2 * (n + 1)) : ℝ)| / ((2 * (n + 1)).factorial : ℝ)) *
        (Real.pi / 3) ^ (2 * (n + 1) + 1)
      ≤ ((Real.pi ^ 2 / 3) / (2 * Real.pi) ^ (2 * (n + 1))) *
          (Real.pi / 3) ^ (2 * (n + 1) + 1) :=
        mul_le_mul_of_nonneg_right (abs_bernoulli_even_div_factorial_le n) (by positivity)
    _ = (Real.pi ^ 3 / 9) / (6 : ℝ) ^ (2 * (n + 1)) := by
        rw [pow_succ, div_pow, mul_pow,
          show (6 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (2 * (n + 1)) * (3 : ℝ) ^ (2 * (n + 1)) by
            rw [← mul_pow]; norm_num]
        have hpi : Real.pi ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
        have h2 : (2 : ℝ) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
        have h3 : (3 : ℝ) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hpi, h2, h3]
        ring

/-- Asymptotic $O(6^{-2n})$ decay of the Debye series terms on $\Omega_1$. -/
theorem debye_term_isBigO_on_omega1 {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : z.re ≤ 1 / 2) :
    (fun n : ℕ ↦
        (bernoulli (2 * (n + 1)) : ℂ) * (-Complex.log (1 - z)) ^ (2 * (n + 1) + 1) /
          (((2 * (n + 1) + 1).factorial : ℝ) : ℂ)) =O[Filter.atTop]
      fun n : ℕ ↦ (6 : ℝ) ^ (-(2 * (n : ℤ))) := by
  refine Asymptotics.IsBigO.of_bound (Real.pi ^ 3 / 324) (Filter.Eventually.of_forall fun n ↦ ?_)
  have hle := norm_debye_term_le_on_omega1 hz hre n
  have hnorm_rhs : ‖(6 : ℝ) ^ (-(2 * (n : ℤ)))‖ = (6 : ℝ) ^ (-(2 * (n : ℤ))) :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_rhs]
  refine hle.trans_eq ?_
  have hzpow : (6 : ℝ) ^ (-(2 * (n : ℤ))) = ((6 : ℝ) ^ (2 * n))⁻¹ := by
    rw [show -(2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
  rw [hzpow, show (6 : ℝ) ^ (2 * (n + 1)) = 36 * (6 : ℝ) ^ (2 * n) by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring]
  ring

/-- Reflection invariance between $\Omega_2$ and $\Omega_1$: if $\|z\| \le 1$ and
$\mathrm{Re}(z) > 1/2$, then $1 - z \in \Omega_1$. -/
theorem omega2_reflection_mem_omega1 {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : 1 / 2 < z.re) :
    ‖1 - z‖ ≤ 1 ∧ (1 - z).re ≤ 1 / 2 := by
  refine ⟨?_, by simp only [Complex.sub_re, Complex.one_re]; linarith⟩
  have hsq : ‖1 - z‖ ^ 2 ≤ 1 := by
    have hz_sq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (norm_nonneg z) hz
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith
  nlinarith [norm_nonneg (1 - z)]

/-- Euler reflection reduction for the complex dilogarithm on $\Omega_2 \setminus \{1\}$:
for $\|z\| \le 1$, $\mathrm{Re}(z) > 1/2$, and $z \ne 1$,
$\mathrm{Li}_2(z) = -\mathrm{Li}_2(1 - z) + \pi^2 / 6 - \log(1 - z) \log z$. -/
theorem polylog_two_reflection_on_omega2 {z : ℂ} (hz : ‖z‖ ≤ 1) (hre : 1 / 2 < z.re)
    (hz1 : z ≠ 1) :
    TauCeti.Polylog.polylog 2 z =
      -TauCeti.Polylog.polylog 2 (1 - z) + (Real.pi ^ 2 / 6 : ℂ) -
        Complex.log (1 - z) * Complex.log z := by
  have hz_slit : z ∈ Complex.slitPlane := Or.inl (by linarith)
  have h1z_slit : 1 - z ∈ Complex.slitPlane := by
    have hz_re_lt : z.re < 1 := by
      have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
      refine lt_of_le_of_ne hre_le fun h ↦ hz1 ?_
      have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have hp := pow_le_one₀ (n := 2) (norm_nonneg z) hz
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hp
      have him0 : z.im = 0 := by nlinarith
      exact Complex.ext h him0
    exact Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hrefl := TauCeti.Polylog.polylog_two_add_polylog_two_one_sub hz_slit h1z_slit
  linear_combination hrefl + mul_comm (Complex.log z) (Complex.log (1 - z))

end Complex
