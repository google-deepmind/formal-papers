module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.NumberTheory.CongruentPrimes.SquarefreeReciprocal
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.Monoid
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.UniformTotientSum

/-!
# Quantitative Riemann--Stieltjes Integration for Sono's Sieve

This module supplies the analytic, $W$-trick, and multidimensional Riemann--Stieltjes estimates
needed for the unconditional proof of Sono's multidimensional sieve asymptotic:

1. **$W$-trick growth and prime-shifted reciprocal sums**:
   `wTrickModulus_le_sq_log_log`, `tendsto_wTrickCutoff_atTop`, `prime_dvd_wTrickModulus_of_le`,
   `sqfreeTotientSum_sub_mul_prime_le`, and `exists_sqfreeTotientSum_wTrick_err`.
2. **Quantitative 1D and $d$-dimensional Stieltjes--Riemann-sum bounds**:
   `abs_sum_sqfreeCoprimeFinset_sub_integral_le` and `abs_sum_piFinset_sub_integral_le`.
3. **Smooth simplex profile regularity and deleted-coordinate cube bridges**:
   `exists_bound_and_lipschitz_of_contDiff_simplexRk`, `contDiff_supp_eq_zero_of_sum_ge_one`,
   `sonoIntegralI_eq_unitCube`, `equivFinPred`, and `integral_unitCubeHat_eq_unitCube`.

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory SemiprimeSieve
open scoped Topology

namespace PaperLib.SemiprimeSieve

/-! ### 1. $W$-trick growth bounds and prime-shifted reciprocal sums -/

/-- The $W$-trick cutoff $D_0(N) = \log\log\log N$ tends to $+\infty$ as $N \to \infty$. -/
theorem tendsto_wTrickCutoff_atTop : Tendsto wTrickCutoff atTop atTop := by
  have hfn : wTrickCutoff = fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ))) :=
    funext wTrickCutoff_def
  rw [hfn]
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1))

/-- Every prime $p \le \lfloor \log\log\log N \rfloor_+$ divides $W(N)$. -/
theorem prime_dvd_wTrickModulus_of_le {N p : ℕ} (hp : p.Prime)
    (hle : p ≤ ⌊wTrickCutoff N⌋₊) : p ∣ wTrickModulus N := by
  rw [wTrickModulus_def]
  have hmem : p ∈ (Finset.Icc 1 ⌊wTrickCutoff N⌋₊).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩
  simpa using Finset.dvd_prod_of_mem id hmem

/-- Quantitative upper bound $W(N) \le (\log\log N)^2$ for all $N \ge 16$. -/
theorem wTrickModulus_le_sq_log_log {N : ℕ} (hN : 16 ≤ N) :
    (wTrickModulus N : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := by
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hll_ge_1 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have he : Real.exp 1 < Real.log (N : ℝ) := by
      have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
      have hle : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN16
      linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) he).le
  have hlll_nn : 0 ≤ wTrickCutoff N := by
    rw [wTrickCutoff_def]; exact Real.log_nonneg hll_ge_1
  have hlogW : Real.log (wTrickModulus N : ℝ) ≤ Real.log 4 * wTrickCutoff N := by
    have hprod_log : Real.log (wTrickModulus N : ℝ) = Chebyshev.theta (⌊wTrickCutoff N⌋₊ : ℝ) := by
      rw [wTrickModulus_def, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.cast_prod,
        Real.log_prod]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨Nat.zero_le p, h2⟩, hp⟩,
          fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩⟩
      · intro p hp; exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [hprod_log]
    calc Chebyshev.theta (⌊wTrickCutoff N⌋₊ : ℝ)
        ≤ Real.log 4 * (⌊wTrickCutoff N⌋₊ : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ Real.log 4 * wTrickCutoff N :=
          mul_le_mul_of_nonneg_left (Nat.floor_le hlll_nn) (Real.log_nonneg (by norm_num))
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
  calc (wTrickModulus N : ℝ) = Real.exp (Real.log (wTrickModulus N : ℝ)) :=
        (Real.exp_log hW_pos).symm
    _ ≤ Real.exp (2 * wTrickCutoff N) :=
        Real.exp_le_exp.mpr (hlogW.trans (mul_le_mul_of_nonneg_right hlog4_le hlll_nn))
    _ = (Real.log (Real.log (N : ℝ))) ^ 2 := by
        rw [wTrickCutoff_def, show 2 * Real.log (Real.log (Real.log (N : ℝ))) =
          ((2 : ℕ) : ℝ) * Real.log (Real.log (Real.log (N : ℝ))) by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos (by linarith) 2)]

/-- For every $\alpha > 0$, $W(N) / (\log N)^\alpha \to 0$ as $N \to \infty$. -/
theorem tendsto_wTrickModulus_div_log_rpow_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (wTrickModulus N : ℝ) / (Real.log (N : ℝ)) ^ α) atTop (𝓝 0) := by
  have hlog_pow : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ α) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop (show 0 < α / 2 by positivity)
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (α / 2)) atTop (𝓝 0) := by
      simpa using h1.tendsto_div_nhds_zero
    have hsq := h2.pow 2
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (α / 2)) 2, ← Real.rpow_mul hx.le]
    congr 2; ring
  have hcomp := hlog_pow.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [eventually_ge_atTop 16] with N hN
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  · filter_upwards [eventually_ge_atTop 16] with N hN
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_le_div_of_nonneg_right (wTrickModulus_le_sq_log_log hN)
      (Real.rpow_pos_of_pos hlogN α).le

/-- For every $\alpha > 0$, $W(N) / N^\alpha \to 0$ as $N \to \infty$. -/
theorem tendsto_wTrickModulus_div_rpow_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (wTrickModulus N : ℝ) / (N : ℝ) ^ α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) / (N : ℝ) ^ α) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have h2 := tendsto_wTrickModulus_div_log_rpow_zero (α := 1) zero_lt_one
  have hmul : Tendsto (fun N : ℕ ↦
      ((wTrickModulus N : ℝ) / (Real.log (N : ℝ)) ^ (1 : ℝ)) *
        (Real.log (N : ℝ) / (N : ℝ) ^ α)) atTop (𝓝 (0 * 0)) := h2.mul h1
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  rw [Real.rpow_one]
  field_simp [hlog_ne]

/-- Uniform error bound for `Nat.sqfreeTotientSum (wTrickModulus N) y` with an explicit
$o(\log N)$ upper bound independent of $y \ge 1$. -/
theorem exists_sqfreeTotientSum_wTrick_err :
    ∃ E : ℕ → ℝ,
      (∀ N, 0 ≤ E N) ∧
      (∀ N, 16 ≤ N → ∀ y : ℝ, 1 ≤ y →
        |Nat.sqfreeTotientSum (wTrickModulus N) y -
          ((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log y| ≤ E N) ∧
      Tendsto (fun N : ℕ ↦ E N / Real.log (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_sqfreeTotientSum_sub_log_le_uniform
  let E : ℕ → ℝ := fun N ↦
    C * (((wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ))) + 1)
  refine ⟨E, fun N ↦ ?_, fun N hN y hy ↦ ?_, ?_⟩
  · have hW1 : (1 : ℝ) ≤ (wTrickModulus N : ℝ) := Nat.one_le_cast.mpr (wTrickModulus_pos N)
    have hlog : 0 ≤ Real.log (wTrickModulus N : ℝ) := Real.log_nonneg hW1
    dsimp [E]; positivity
  · have hW1 : 1 ≤ wTrickModulus N := wTrickModulus_pos N
    have hdiv_le : ((wTrickModulus N).divisors.card : ℝ) ≤ (wTrickModulus N : ℝ) := by
      exact_mod_cast Nat.card_divisors_le_self (wTrickModulus N)
    have hlog_nn : 0 ≤ Real.log (wTrickModulus N : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hW1)
    refine (hbound hW1 y hy).trans ?_
    dsimp [E]
    gcongr
  · have hW_sq :
        Tendsto (fun N : ℕ ↦ (wTrickModulus N : ℝ) ^ 2 / Real.log (N : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_wTrickModulus_div_log_rpow_zero (α := 1 / 2) (by norm_num)).pow 2
      simp only [zero_pow (by norm_num : 2 ≠ 0)] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with N hN
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [div_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hlog.le]
      norm_num
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hmaj : Tendsto (fun N : ℕ ↦
        C * (2 * ((wTrickModulus N : ℝ) ^ 2 / Real.log (N : ℝ)) +
          1 / Real.log (N : ℝ))) atTop (𝓝 0) := by
      simpa using ((hW_sq.const_mul 2).add h1).const_mul C
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hW1 : (1 : ℝ) ≤ (wTrickModulus N : ℝ) := Nat.one_le_cast.mpr (wTrickModulus_pos N)
      have hlogW : 0 ≤ Real.log (wTrickModulus N : ℝ) := Real.log_nonneg hW1
      dsimp [E]; positivity
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hW1 : (1 : ℝ) ≤ (wTrickModulus N : ℝ) := Nat.one_le_cast.mpr (wTrickModulus_pos N)
      have hlog_le : Real.log (wTrickModulus N : ℝ) ≤ (wTrickModulus N : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hnum : (wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ)) + 1 ≤
          2 * (wTrickModulus N : ℝ) ^ 2 + 1 := by nlinarith
      dsimp [E]
      calc C * ((wTrickModulus N : ℝ) * (1 + Real.log (wTrickModulus N : ℝ)) + 1) / Real.log (N : ℝ)
          ≤ C * (2 * (wTrickModulus N : ℝ) ^ 2 + 1) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hC.le) hlog.le
        _ = C * (2 * ((wTrickModulus N : ℝ) ^ 2 / Real.log (N : ℝ)) + 1 / Real.log (N : ℝ)) := by
            ring

/-- Monotonicity: multiplying the modulus $W$ by a prime $p$ can only decrease
`Nat.sqfreeTotientSum W x`. -/
theorem sqfreeTotientSum_sub_mul_prime_nonneg (W p : ℕ) (x : ℝ) :
    0 ≤ Nat.sqfreeTotientSum W x - Nat.sqfreeTotientSum (W * p) x := by
  rw [sub_nonneg, Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  intro u hu
  rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
  exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, h2, h3, h4.coprime_dvd_right (dvd_mul_right W p)⟩

/-- Exact prime-factor comparison: removing multiples of a prime $p$ from
`Nat.sqfreeTotientSum W x` changes the sum by at most $(p - 1)^{-1} S_W(x)$. -/
theorem sqfreeTotientSum_sub_mul_prime_le {W p : ℕ} (hp : p.Prime) (x : ℝ) :
    Nat.sqfreeTotientSum W x - Nat.sqfreeTotientSum (W * p) x ≤
      ((p - 1 : ℕ) : ℝ)⁻¹ * Nat.sqfreeTotientSum W x := by
  rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def]
  set S := Nat.sqfreeCoprimeFinset W ⌊x⌋₊
  set Sp := Nat.sqfreeCoprimeFinset (W * p) ⌊x⌋₊
  have hsub : Sp ⊆ S := fun u hu ↦ by
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, h2, h3, h4.coprime_dvd_right (dvd_mul_right W p)⟩
  have hsdiff : S \ Sp = S.filter (fun u ↦ p ∣ u) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_sqfreeCoprimeFinset_iff, S, Sp]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
      by_contra hndvd
      exact hnot ⟨h1, h2, h3, h4.mul_right (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hdvd⟩
      refine ⟨⟨h1, h2, h3, h4⟩, fun ⟨_, _, _, hcop⟩ ↦ ?_⟩
      have hcopP : u.Coprime p := hcop.coprime_dvd_right (dvd_mul_left p W)
      exact hp.not_isUnit (Nat.isUnit_iff.mpr
        (Nat.eq_one_of_dvd_one (hcopP ▸ Nat.dvd_gcd hdvd dvd_rfl)))
  have hdiff_eq : (∑ u ∈ S, (u.totient : ℝ)⁻¹) - ∑ u ∈ Sp, (u.totient : ℝ)⁻¹ =
      ∑ u ∈ S.filter (fun u ↦ p ∣ u), (u.totient : ℝ)⁻¹ := by
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
  have hinj : Set.InjOn (fun u : ℕ ↦ u / p) (S.filter (fun u ↦ p ∣ u) : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    rw [← Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
  have himg : (S.filter (fun u ↦ p ∣ u)).image (fun u : ℕ ↦ u / p) ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hpu⟩
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp huS with ⟨_, hle, hsq, hcop⟩
    have hdvd : u / p ∣ u := Nat.div_dvd_of_dvd hpu
    have hv_sq := hsq.squarefree_of_dvd hdvd
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr
      ⟨Nat.pos_of_ne_zero hv_sq.ne_zero, (Nat.div_le_self u p).trans hle,
        hv_sq, hcop.coprime_dvd_left hdvd⟩
  have hsum_eq :
      (∑ u ∈ S.filter (fun u ↦ p ∣ u), (u.totient : ℝ)⁻¹) =
      ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ v ∈ (S.filter (fun u ↦ p ∣ u)).image (fun u : ℕ ↦ u / p),
        (v.totient : ℝ)⁻¹ := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rcases Finset.mem_filter.mp hu with ⟨huS, hpu⟩
    have hsq := (Nat.mem_sqfreeCoprimeFinset_iff.mp huS).2.2.1
    have hmul : p * (u / p) = u := Nat.mul_div_cancel' hpu
    have hsq_mul : Squarefree (p * (u / p)) := by rw [hmul]; exact hsq
    have hcop : p.Coprime (u / p) := (Nat.squarefree_mul_iff.mp hsq_mul).1
    have htot : u.totient = (p - 1) * (u / p).totient := by
      conv_lhs => rw [← hmul]
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    rw [htot, Nat.cast_mul, mul_inv]
  rw [hdiff_eq, hsum_eq]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ### 2. Quantitative 1D and $d$-dimensional Stieltjes--Riemann-sum bounds -/

/-- The $d$-dimensional unit cube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)

theorem unitCube_def (d : ℕ) :
    unitCube d = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
  rw [unitCube]

private lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.pi_pi]
  simp

private lemma sqfreeTotientSum_sub_eq_sum_filter {W : ℕ} {a b : ℝ} (hab : a ≤ b) :
    Nat.sqfreeTotientSum W b - Nat.sqfreeTotientSum W a =
      ∑ u ∈ (Nat.sqfreeCoprimeFinset W ⌊b⌋₊).filter (fun u ↦ ⌊a⌋₊ < u), (u.totient : ℝ)⁻¹ := by
  rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def]
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hsub : Nat.sqfreeCoprimeFinset W ⌊a⌋₊ ⊆ Nat.sqfreeCoprimeFinset W ⌊b⌋₊ := fun u hu ↦ by
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, h2.trans hfl, h3, h4⟩
  have hsdiff : Nat.sqfreeCoprimeFinset W ⌊b⌋₊ \ Nat.sqfreeCoprimeFinset W ⌊a⌋₊ =
      (Nat.sqfreeCoprimeFinset W ⌊b⌋₊).filter (fun u ↦ ⌊a⌋₊ < u) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_sqfreeCoprimeFinset_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
      by_contra hle; push Not at hle
      exact hnot ⟨h1, hle, h3, h4⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hgt⟩
      exact ⟨⟨h1, h2, h3, h4⟩, fun ⟨_, hle, _, _⟩ ↦ by omega⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]

/-- Quantitative 1D Stieltjes--Riemann-sum approximation of
`∑_{u ∈ U_W(⌊X⌋₊)} g(log u / log X) / φ(u)` by `c * log X * ∫_0^1 g(t) dt` on an $m$-bin uniform
partition of $[0, 1]$. -/
theorem abs_sum_sqfreeCoprimeFinset_sub_integral_le {W m : ℕ} (hm : 1 ≤ m)
    {X c E M L : ℝ} (hX : 1 < X) (hc : 0 ≤ c) (hE : 0 ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hS : ∀ y : ℝ, 1 ≤ y → y ≤ X → |Nat.sqfreeTotientSum W y - c * Real.log y| ≤ E)
    {g : ℝ → ℝ} (hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ M)
    (hg_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g s - g t| ≤ L * |s - t|) :
    |(∑ u ∈ Nat.sqfreeCoprimeFinset W ⌊X⌋₊,
        g (Real.log (u : ℝ) / Real.log X) / (u.totient : ℝ)) -
      c * Real.log X * (∫ t in (0 : ℝ)..1, g t)| ≤
      (L / (m : ℝ)) * (Nat.sqfreeTotientSum W X + c * Real.log X) + 2 * (m : ℝ) * M * E := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hX_pos : 0 < X := zero_lt_one.trans hX
  let xPt : ℕ → ℝ := fun j ↦ X ^ ((j : ℝ) / (m : ℝ))
  have hxPt_ge1 : ∀ j : ℕ, 1 ≤ xPt j := fun j ↦
    Real.one_le_rpow hX.le (by positivity)
  have hxPt_leX : ∀ j ≤ m, xPt j ≤ X := fun j hj ↦ by
    dsimp [xPt]
    calc X ^ ((j : ℝ) / (m : ℝ)) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX.le ((div_le_one hm_pos).mpr (by exact_mod_cast hj))
      _ = X := Real.rpow_one X
  have hxPt_mono : ∀ j : ℕ, xPt j ≤ xPt (j + 1) := fun j ↦
    Real.rpow_le_rpow_of_exponent_le hX.le (by
      gcongr; exact_mod_cast Nat.le_succ j)
  have hlog_xPt : ∀ j : ℕ, Real.log (xPt j) = ((j : ℝ) / (m : ℝ)) * Real.log X := fun j ↦ by
    dsimp [xPt]; rw [Real.log_rpow hX_pos]
  let bin (j : ℕ) : Finset ℕ :=
    if j = 0 then Nat.sqfreeCoprimeFinset W ⌊xPt 1⌋₊
    else (Nat.sqfreeCoprimeFinset W ⌊xPt (j + 1)⌋₊).filter (fun u ↦ ⌊xPt j⌋₊ < u)
  have hbin_sub : ∀ j ∈ Finset.range m, bin j ⊆ Nat.sqfreeCoprimeFinset W ⌊X⌋₊ := by
    intro j hj
    have hj1 : j + 1 ≤ m := Finset.mem_range.mp hj
    have hfl : ⌊xPt (j + 1)⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (hxPt_leX (j + 1) hj1)
    dsimp only [bin]
    split_ifs with h0
    · subst h0
      intro u hu
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨h1, h2, h3, h4⟩
      exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, h2.trans hfl, h3, h4⟩
    · intro u hu
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp (Finset.mem_filter.mp hu).1 with ⟨h1, h2, h3, h4⟩
      exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨h1, h2.trans hfl, h3, h4⟩
  have hbin_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) bin := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (bin j₁) (bin j₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hj₂ hj₁ hne.symm hu₂ hu₁ (by omega)
    have hle1 : u ≤ ⌊xPt (j₁ + 1)⌋₊ := by
      dsimp only [bin] at hu₁
      split_ifs at hu₁ with h0
      · subst h0; exact (Nat.mem_sqfreeCoprimeFinset_iff.mp hu₁).2.1
      · exact (Nat.mem_sqfreeCoprimeFinset_iff.mp (Finset.mem_filter.mp hu₁).1).2.1
    have hgt2 : ⌊xPt j₂⌋₊ < u := by
      dsimp only [bin] at hu₂
      have hj₂0 : j₂ ≠ 0 := by omega
      simp only [hj₂0, ↓reduceIte, Finset.mem_filter] at hu₂
      exact hu₂.2
    have hmono_fl : ⌊xPt (j₁ + 1)⌋₊ ≤ ⌊xPt j₂⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le
        (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm_pos.le))
    omega
  have hbin_union : (Finset.range m).biUnion bin = Nat.sqfreeCoprimeFinset W ⌊X⌋₊ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hu⟩; exact hbin_sub j (Finset.mem_range.mpr hj) hu
    · intro hu
      have hui := Nat.mem_sqfreeCoprimeFinset_iff.mp hu
      have hxm : xPt m = X := by
        dsimp [xPt]; rw [div_self hm_pos.ne', Real.rpow_one]
      have hex : ∃ j < m, u ≤ ⌊xPt (j + 1)⌋₊ := by
        refine ⟨m - 1, Nat.sub_lt hm zero_lt_one, ?_⟩
        rw [Nat.sub_add_cancel hm, hxm]; exact hui.2.1
      classical
      let j₀ := Nat.find hex
      have hj₀ : j₀ < m ∧ u ≤ ⌊xPt (j₀ + 1)⌋₊ := Nat.find_spec hex
      refine ⟨j₀, hj₀.1, ?_⟩
      dsimp only [bin]
      split_ifs with h0
      · rw [h0] at hj₀
        exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨hui.1, hj₀.2, hui.2.2.1, hui.2.2.2⟩
      · refine Finset.mem_filter.mpr
          ⟨Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨hui.1, hj₀.2, hui.2.2.1, hui.2.2.2⟩, ?_⟩
        have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one)
        push Not at hmin
        have hltm : j₀ - 1 < m := lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one) hj₀.1
        have hnot : ⌊xPt (j₀ - 1 + 1)⌋₊ < u := hmin hltm
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hnot
  have hbin_wt : ∀ j ∈ Finset.range m,
      (∑ u ∈ bin j, (u.totient : ℝ)⁻¹) =
        if j = 0 then Nat.sqfreeTotientSum W (xPt 1)
        else Nat.sqfreeTotientSum W (xPt (j + 1)) - Nat.sqfreeTotientSum W (xPt j) := by
    intro j _
    dsimp only [bin]
    split_ifs with h0
    · rw [Nat.sqfreeTotientSum_def]
    · exact (sqfreeTotientSum_sub_eq_sum_filter (hxPt_mono j)).symm
  have hbin_wt_diff : ∀ j ∈ Finset.range m,
      |(∑ u ∈ bin j, (u.totient : ℝ)⁻¹) - c * Real.log X / (m : ℝ)| ≤ 2 * E := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [hbin_wt j hj]
    split_ifs with h0
    · subst h0
      have h1 := hS (xPt 1) (hxPt_ge1 1) (hxPt_leX 1 hm)
      rw [hlog_xPt 1, Nat.cast_one] at h1
      have heq : c * (1 / (m : ℝ) * Real.log X) = c * Real.log X / (m : ℝ) := by ring
      rw [heq] at h1
      linarith
    · have h1 := hS (xPt (j + 1)) (hxPt_ge1 (j + 1)) (hxPt_leX (j + 1) hj_lt)
      have h2 := hS (xPt j) (hxPt_ge1 j) (hxPt_leX j (le_of_lt hj_lt))
      have halg : Nat.sqfreeTotientSum W (xPt (j + 1)) - Nat.sqfreeTotientSum W (xPt j) -
            c * Real.log X / (m : ℝ) =
          (Nat.sqfreeTotientSum W (xPt (j + 1)) - c * Real.log (xPt (j + 1))) -
          (Nat.sqfreeTotientSum W (xPt j) - c * Real.log (xPt j)) := by
        rw [hlog_xPt (j + 1), hlog_xPt j, Nat.cast_add, Nat.cast_one]; ring
      rw [halg]
      exact (abs_sub _ _).trans (by linarith)
  have hbin_t_range : ∀ j ∈ Finset.range m, ∀ u ∈ bin j,
      Real.log (u : ℝ) / Real.log X ∈ Set.Icc ((j : ℝ) / (m : ℝ)) (((j : ℝ) + 1) / (m : ℝ)) := by
    intro j hj u hu
    have huS := hbin_sub j hj hu
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr (Nat.mem_sqfreeCoprimeFinset_iff.mp huS).1
    have hu_le : (u : ℝ) ≤ xPt (j + 1) := by
      have hle_fl : u ≤ ⌊xPt (j + 1)⌋₊ := by
        dsimp only [bin] at hu
        split_ifs at hu with h0
        · subst h0; exact (Nat.mem_sqfreeCoprimeFinset_iff.mp hu).2.1
        · exact (Nat.mem_sqfreeCoprimeFinset_iff.mp (Finset.mem_filter.mp hu).1).2.1
      exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by linarith [hxPt_ge1 (j + 1)]))
    have hu_ge : xPt j ≤ (u : ℝ) := by
      dsimp only [bin] at hu
      split_ifs at hu with h0
      · subst h0; dsimp [xPt]; simpa using hu1
      · have hgt : ⌊xPt j⌋₊ < u := (Finset.mem_filter.mp hu).2
        have hle' : xPt j < (⌊xPt j⌋₊ + 1 : ℕ) := by
          push_cast; exact Nat.lt_floor_add_one (xPt j)
        exact hle'.le.trans (Nat.cast_le.mpr hgt)
    constructor
    · rw [le_div_iff₀ hlogX, ← hlog_xPt j]
      exact Real.log_le_log (by linarith [hxPt_ge1 j]) hu_ge
    · rw [div_le_iff₀ hlogX, ← show Real.log (xPt (j + 1)) = (((j : ℝ) + 1) / (m : ℝ)) * Real.log X
        by rw [hlog_xPt (j + 1), Nat.cast_add, Nat.cast_one]]
      exact Real.log_le_log (by linarith) hu_le
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε / (L + 1), by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |g t - g s| ≤ L * |t - s| := hg_lip t ht s hs
      _ ≤ (L + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
  have hint_split : (∫ t in (0 : ℝ)..1, g t) =
      ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), g t := by
    have hind : ∀ n : ℕ, n ≤ m →
        (∫ t in (0 : ℝ)..((n : ℝ) / (m : ℝ)), g t) =
          ∑ j ∈ Finset.range n,
            ∫ t in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), g t := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn)]
        have hi1 : IntervalIntegrable g volume 0 ((n : ℝ) / (m : ℝ)) :=
          (hg_cont.mono (by
            rw [Set.uIcc_of_le (by positivity)]
            exact Set.Icc_subset_Icc_right ((div_le_one hm_pos).mpr
              (by exact_mod_cast Nat.le_of_succ_le hn)))).intervalIntegrable
        have hi2 : IntervalIntegrable g volume ((n : ℝ) / (m : ℝ)) (((n + 1 : ℕ) : ℝ) / (m : ℝ)) :=
          (hg_cont.mono (by
            rw [Set.uIcc_of_le (div_le_div_of_nonneg_right
              (by exact_mod_cast Nat.le_succ n) hm_pos.le)]
            exact Set.Icc_subset_Icc (by positivity) ((div_le_one hm_pos).mpr
              (by exact_mod_cast hn)))).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    simpa [div_self hm_pos.ne'] using hind m le_rfl
  rw [← hbin_union, Finset.sum_biUnion hbin_disj, hint_split, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbin_err : ∀ j ∈ Finset.range m,
      |(∑ u ∈ bin j, g (Real.log (u : ℝ) / Real.log X) / (u.totient : ℝ)) -
        c * Real.log X * ∫ t in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), g t| ≤
      (L / (m : ℝ)) * (∑ u ∈ bin j, (u.totient : ℝ)⁻¹) + 2 * M * E +
        c * Real.log X * (L / (m : ℝ) ^ 2) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    set a : ℝ := (j : ℝ) / (m : ℝ)
    set b : ℝ := ((j + 1 : ℕ) : ℝ) / (m : ℝ)
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast le_of_lt hj_lt)⟩
    have hb_le1 : b ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hj_lt)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le
    have hbma : b - a = 1 / (m : ℝ) := by
      dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]; ring
    have hp1 : |(∑ u ∈ bin j, g (Real.log (u : ℝ) / Real.log X) / (u.totient : ℝ)) -
        g a * (∑ u ∈ bin j, (u.totient : ℝ)⁻¹)| ≤
        (L / (m : ℝ)) * (∑ u ∈ bin j, (u.totient : ℝ)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      have ht := hbin_t_range j hj u hu
      have ht_mem : Real.log (u : ℝ) / Real.log X ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by positivity) ht.1, ht.2.trans (by
          have : (((j : ℝ) + 1) / (m : ℝ)) = b := by dsimp [b]; rw [Nat.cast_add, Nat.cast_one]
          linarith)⟩
      have hdiff : |Real.log (u : ℝ) / Real.log X - a| ≤ 1 / (m : ℝ) := by
        rw [abs_le]
        have h1 : 0 ≤ Real.log (u : ℝ) / Real.log X - a := sub_nonneg.mpr ht.1
        have h2 : Real.log (u : ℝ) / Real.log X - a ≤ 1 / (m : ℝ) := by
          have : (((j : ℝ) + 1) / (m : ℝ)) - a = 1 / (m : ℝ) := by dsimp [a]; ring
          linarith [ht.2]
        exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity], h2⟩
      rw [div_eq_mul_inv, ← sub_mul, abs_mul,
        abs_of_nonneg (a := (u.totient : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc |g (Real.log (u : ℝ) / Real.log X) - g a| * (u.totient : ℝ)⁻¹
          ≤ (L * |Real.log (u : ℝ) / Real.log X - a|) * (u.totient : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hg_lip _ ht_mem a ha_mem) (by positivity)
        _ ≤ (L * (1 / (m : ℝ))) * (u.totient : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hL) (by positivity)
        _ = L / (m : ℝ) * (u.totient : ℝ)⁻¹ := by ring
    have hp2 : |g a * (∑ u ∈ bin j, (u.totient : ℝ)⁻¹) -
        g a * (c * Real.log X / (m : ℝ))| ≤ 2 * M * E := by
      rw [← mul_sub, abs_mul]
      calc |g a| * |(∑ u ∈ bin j, (u.totient : ℝ)⁻¹) - c * Real.log X / (m : ℝ)|
          ≤ M * (2 * E) := mul_le_mul (hg_bd a ha_mem) (hbin_wt_diff j hj) (abs_nonneg _) hM
        _ = 2 * M * E := by ring
    have hp3 : |g a * (c * Real.log X / (m : ℝ)) -
        c * Real.log X * ∫ t in a..b, g t| ≤ c * Real.log X * (L / (m : ℝ) ^ 2) := by
      have hga_int : g a * (1 / (m : ℝ)) = ∫ _t in a..b, g a := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hbma, mul_comm]
      have hi_g : IntervalIntegrable g volume a b :=
        (hg_cont.mono (by
          rw [Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc (by positivity) hb_le1)).intervalIntegrable
      have halg : g a * (c * Real.log X / (m : ℝ)) - c * Real.log X * ∫ t in a..b, g t =
          c * Real.log X * ∫ t in a..b, (g a - g t) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hi_g, ← hga_int]; ring
      rw [halg, abs_mul, abs_of_nonneg (mul_nonneg hc hlogX.le)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hlogX.le)
      have hbd_int : ∀ t ∈ Set.Ioc a b, ‖g a - g t‖ ≤ L / (m : ℝ) := fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht.1.le, ht.2.trans hb_le1⟩
        have hdt : |a - t| ≤ 1 / (m : ℝ) := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hbma]
        exact (hg_lip a ha_mem t ht_mem).trans
          ((mul_le_mul_of_nonneg_left hdt hL).trans_eq (by ring))
      calc |∫ t in a..b, (g a - g t)| = ‖∫ t in a..b, (g a - g t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ (L / (m : ℝ)) * |b - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
              rw [Set.uIoc_of_le hab] at ht; exact hbd_int t ht
        _ = L / (m : ℝ) ^ 2 := by
            rw [hbma, abs_of_nonneg (by positivity)]; ring
    have htri := (abs_sub_le (∑ u ∈ bin j, g (Real.log (u : ℝ) / Real.log X) / (u.totient : ℝ))
      (g a * ∑ u ∈ bin j, (u.totient : ℝ)⁻¹) (c * Real.log X * ∫ t in a..b, g t)).trans
      (add_le_add hp1 ((abs_sub_le _ (g a * (c * Real.log X / (m : ℝ))) _).trans
        (add_le_add hp2 hp3)))
    linarith
  calc _ ≤ ∑ j ∈ Finset.range m,
          ((L / (m : ℝ)) * (∑ u ∈ bin j, (u.totient : ℝ)⁻¹) + 2 * M * E +
            c * Real.log X * (L / (m : ℝ) ^ 2)) := Finset.sum_le_sum hbin_err
    _ = (L / (m : ℝ)) * (∑ j ∈ Finset.range m, ∑ u ∈ bin j, (u.totient : ℝ)⁻¹) +
        (m : ℝ) * (2 * M * E) + (m : ℝ) * (c * Real.log X * (L / (m : ℝ) ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ = (L / (m : ℝ)) * (Nat.sqfreeTotientSum W X + c * Real.log X) + 2 * (m : ℝ) * M * E := by
        rw [← Finset.sum_biUnion hbin_disj, hbin_union, ← Nat.sqfreeTotientSum_def]
        field_simp [hm_pos.ne']; ring

private lemma integral_unitCube_succ {d : ℕ} {g : (Fin (d + 1) → ℝ) → ℝ}
    (hg : ContinuousOn g (unitCube (d + 1))) :
    (∫ u in unitCube (d + 1), g u) =
      ∫ t in (0 : ℝ)..1, ∫ v in unitCube d, g (Fin.cons t v) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hpre : e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ unitCube d) = unitCube (d + 1) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, unitCube, Set.mem_pi, Set.mem_univ, true_implies, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨h0, hs⟩ i
      refine Fin.cases h0 (fun j ↦ ?_) i
      simpa [Fin.tail] using hs j
    · intro hu; exact ⟨hu 0, fun j ↦ hu j.succ⟩
  have hsymm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := fun ⟨t, v⟩ ↦ by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
  have hcomp : ∫ u in unitCube (d + 1), g u =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ unitCube d, g (Fin.cons p.1 p.2) := by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2)) (Set.Icc (0 : ℝ) 1 ×ˢ unitCube d)
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun (by
      rw [hpre]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u _ ↦ ?_
    have hcons : Fin.cons (e u).1 (e u).2 = u := by rw [← hsymm, e.symm_apply_apply]
    rw [hcons]
  rw [hcomp]
  have hcomp_cont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ unitCube d) := by
    have hcont_cons : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
      continuous_pi fun i ↦
        Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
    refine hg.comp hcont_cons.continuousOn fun p hp ↦ ?_
    simp only [unitCube, Set.mem_pi, Set.mem_univ, true_implies]
    intro i; refine Fin.cases hp.1 (fun j ↦ hp.2 j (Set.mem_univ j)) i
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ unitCube d) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hint : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ unitCube d) (volume.prod volume) :=
    hcomp_cont.integrableOn_compact hcompact
  have hprod := MeasureTheory.setIntegral_prod
    (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2)) hint
  rw [show (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume from rfl, hprod,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Quantitative $d$-dimensional Stieltjes--Riemann-sum bound over the product box
$\mathcal{U}_W(\lfloor X \rfloor_+)^d$ for any bounded Lipschitz function on $[0, 1]^d$. -/
theorem abs_sum_piFinset_sub_integral_le {d W m : ℕ} (hm : 1 ≤ m)
    {X c E M L : ℝ} (hX : 1 < X) (hc : 0 ≤ c) (hE : 0 ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hS : ∀ y : ℝ, 1 ≤ y → y ≤ X → |Nat.sqfreeTotientSum W y - c * Real.log y| ≤ E)
    {g : (Fin d → ℝ) → ℝ}
    (hg_bd : ∀ u ∈ unitCube d, |g u| ≤ M)
    (hg_lip : ∀ u ∈ unitCube d, ∀ v ∈ unitCube d, |g u - g v| ≤ L * ‖u - v‖) :
    |(∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌊X⌋₊),
        g (fun i ↦ Real.log (u i : ℝ) / Real.log X) / ∏ i : Fin d, ((u i).totient : ℝ)) -
      (c * Real.log X) ^ d * (∫ v in unitCube d, g v)| ≤
      (d : ℝ) * (max (Nat.sqfreeTotientSum W X) (c * Real.log X)) ^ (d - 1) *
        ((L / (m : ℝ)) * (Nat.sqfreeTotientSum W X + c * Real.log X) + 2 * (m : ℝ) * M * E) := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  set A : ℝ := max (Nat.sqfreeTotientSum W X) (c * Real.log X)
  set Err1 : ℝ := (L / (m : ℝ)) * (Nat.sqfreeTotientSum W X + c * Real.log X) + 2 * (m : ℝ) * M * E
  have hA_nn : 0 ≤ A := le_trans (mul_nonneg hc hlogX.le) (le_max_right _ _)
  have hS_le_A : Nat.sqfreeTotientSum W X ≤ A := le_max_left _ _
  have hc_le_A : c * Real.log X ≤ A := le_max_right _ _
  have hErr1_nn : 0 ≤ Err1 := by
    have := Nat.sqfreeTotientSum_nonneg W X
    dsimp [Err1]; positivity
  induction d with
  | zero =>
    have hvol : volume (unitCube 0) = 1 := volume_unitCube 0
    have hint0 : ∫ v in unitCube 0, g v = g Fin.elim0 := by
      have hcongr : ∀ v ∈ unitCube 0, g v = g Fin.elim0 := fun v _ ↦ by
        congr 1; ext i; exact Fin.elim0 i
      rw [MeasureTheory.setIntegral_congr_fun (by simp [unitCube]) hcongr,
        MeasureTheory.setIntegral_const, Measure.real, hvol]
      simp
    have hsum0 : (∑ u ∈ Fintype.piFinset (fun _ : Fin 0 ↦ Nat.sqfreeCoprimeFinset W ⌊X⌋₊),
        g (fun i ↦ Real.log (u i : ℝ) / Real.log X) / ∏ i : Fin 0, ((u i).totient : ℝ)) =
        g Fin.elim0 := by
      have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦ Nat.sqfreeCoprimeFinset W ⌊X⌋₊) =
          {Fin.elim0} := by
        ext u
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim u Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
      rw [hpi0, Finset.sum_singleton]
      simp [Subsingleton.elim (fun i : Fin 0 ↦ Real.log ((Fin.elim0 i : ℕ) : ℝ) / Real.log X)
        Fin.elim0]
    rw [hsum0, hint0, pow_zero, one_mul, sub_self, abs_zero]
    simp
  | succ d ih =>
    have hg_cont : ContinuousOn g (unitCube (d + 1)) := by
      rw [Metric.continuousOn_iff]
      intro u hu ε hε
      refine ⟨ε / (L + 1), by positivity, fun v hv hdist ↦ ?_⟩
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hdist
      calc |g v - g u| ≤ L * ‖v - u‖ := hg_lip v hv u hu
        _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
    rw [integral_unitCube_succ hg_cont]
    set S := Nat.sqfreeCoprimeFinset W ⌊X⌋₊
    let h : ℝ → ℝ := fun t ↦ ∫ v in unitCube d, g (Fin.cons t v)
    have hvol_d : volume.real (unitCube d) = 1 := by
      rw [Measure.real, volume_unitCube d]; simp
    have hvol_lt : volume (unitCube d) < ⊤ := by
      rw [volume_unitCube d]; exact ENNReal.one_lt_top
    have hh_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ M := fun t ht ↦ by
      dsimp [h]
      calc |∫ v in unitCube d, g (Fin.cons t v)|
          = ‖∫ v in unitCube d, g (Fin.cons t v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ M * volume.real (unitCube d) :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt fun v hv ↦ by
              rw [Real.norm_eq_abs]
              exact hg_bd (Fin.cons t v) (by
                intro i _; exact Fin.cases ht (fun j ↦ hv j (Set.mem_univ j)) i)
        _ = M := by rw [hvol_d, mul_one]
    have hh_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h s - h t| ≤ L * |s - t| := by
      intro s hs t ht
      have hint_u : ∀ r ∈ Set.Icc (0 : ℝ) 1,
          IntegrableOn (fun v : Fin d → ℝ ↦ g (Fin.cons r v)) (unitCube d) := fun r hr ↦ by
        have hcr : ContinuousOn (fun v : Fin d → ℝ ↦ g (Fin.cons r v)) (unitCube d) :=
          hg_cont.comp (continuous_pi fun i ↦
            Fin.cases continuous_const (fun j ↦ continuous_apply j) i).continuousOn
            fun v hv i _ ↦ Fin.cases hr (fun j ↦ hv j (Set.mem_univ j)) i
        exact hcr.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      dsimp [h]
      rw [← MeasureTheory.integral_sub (hint_u s hs) (hint_u t ht)]
      calc |∫ v in unitCube d, (g (Fin.cons s v) - g (Fin.cons t v))|
          = ‖∫ v in unitCube d, (g (Fin.cons s v) - g (Fin.cons t v))‖ := (Real.norm_eq_abs _).symm
        _ ≤ (L * |s - t|) * volume.real (unitCube d) :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt fun v hv ↦ by
              rw [Real.norm_eq_abs]
              have hcs : Fin.cons (α := fun _ ↦ ℝ) s v ∈ unitCube (d + 1) :=
                fun i _ ↦ Fin.cases hs (fun j ↦ hv j (Set.mem_univ j)) i
              have hct : Fin.cons (α := fun _ ↦ ℝ) t v ∈ unitCube (d + 1) :=
                fun i _ ↦ Fin.cases ht (fun j ↦ hv j (Set.mem_univ j)) i
              have hnorm : ‖Fin.cons (α := fun _ ↦ ℝ) s v - Fin.cons (α := fun _ ↦ ℝ) t v‖ ≤
                  |s - t| := by
                rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
                intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
                · simp [Real.norm_eq_abs]
                · simp
              exact (hg_lip _ hcs _ hct).trans (mul_le_mul_of_nonneg_left hnorm hL)
        _ = L * |s - t| := by rw [hvol_d, mul_one]
    have hsum_split :
        (∑ u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ S),
          g (fun i ↦ Real.log (u i : ℝ) / Real.log X) / ∏ i : Fin (d + 1), ((u i).totient : ℝ)) =
        ∑ u₀ ∈ S, (u₀.totient : ℝ)⁻¹ *
          ∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
            g (Fin.cons (Real.log (u₀ : ℝ) / Real.log X)
              (fun j ↦ Real.log (v j : ℝ) / Real.log X)) /
              ∏ j : Fin d, ((v j).totient : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have h1 : ∀ p : ℕ × (Fin d → ℕ),
          (p.1.totient : ℝ)⁻¹ *
            (g (Fin.cons (Real.log (p.1 : ℝ) / Real.log X)
                (fun j ↦ Real.log (p.2 j : ℝ) / Real.log X)) /
              ∏ j : Fin d, ((p.2 j).totient : ℝ)) =
          g (fun i ↦ Real.log ((Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 i : ℕ) : ℝ) / Real.log X) /
            ∏ i : Fin (d + 1), ((Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 i).totient : ℝ) := fun p ↦ by
        rw [Fin.prod_univ_succ]
        have hfn :
            (fun i : Fin (d + 1) ↦
              Real.log ((Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 i : ℕ) : ℝ) / Real.log X) =
            Fin.cons (Real.log (p.1 : ℝ) / Real.log X)
              (fun j ↦ Real.log (p.2 j : ℝ) / Real.log X) := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hfn, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      simp_rw [h1]
      refine Finset.sum_nbij' (fun u ↦ (u 0, fun j ↦ u j.succ)) (fun p ↦ Fin.cons p.1 p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro u hu
        have hpi := Fintype.mem_piFinset.mp hu
        exact Finset.mem_product.mpr ⟨hpi 0, Fintype.mem_piFinset.mpr fun j ↦ hpi j.succ⟩
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Fintype.mem_piFinset.mpr fun i ↦ Fin.cases h1 (Fintype.mem_piFinset.mp h2) i
      · intro u _; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      · intro p _; exact Prod.ext rfl (funext fun _ ↦ rfl)
      · intro u _
        have hcons : Fin.cons (u 0) (fun j ↦ u j.succ) = u := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcons]
    rw [hsum_split]
    let mid : ℝ := (c * Real.log X) ^ d *
      ∑ u₀ ∈ S, h (Real.log (u₀ : ℝ) / Real.log X) / (u₀.totient : ℝ)
    have hpart1 :
        |(∑ u₀ ∈ S, (u₀.totient : ℝ)⁻¹ *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
              g (Fin.cons (Real.log (u₀ : ℝ) / Real.log X)
                (fun j ↦ Real.log (v j : ℝ) / Real.log X)) /
                ∏ j : Fin d, ((v j).totient : ℝ)) - mid| ≤
        Nat.sqfreeTotientSum W X * ((d : ℝ) * A ^ (d - 1) * Err1) := by
      dsimp only [mid]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ u₀ ∈ S,
          |(u₀.totient : ℝ)⁻¹ *
              (∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
                g (Fin.cons (Real.log (u₀ : ℝ) / Real.log X)
                  (fun j ↦ Real.log (v j : ℝ) / Real.log X)) /
                  ∏ j : Fin d, ((v j).totient : ℝ)) -
            (c * Real.log X) ^ d * (h (Real.log (u₀ : ℝ) / Real.log X) / (u₀.totient : ℝ))| ≤
          (u₀.totient : ℝ)⁻¹ * ((d : ℝ) * A ^ (d - 1) * Err1) := by
        intro u₀ hu₀
        have hu₀i := Nat.mem_sqfreeCoprimeFinset_iff.mp hu₀
        have ht0_mem : Real.log (u₀ : ℝ) / Real.log X ∈ Set.Icc (0 : ℝ) 1 := by
          have hu1 : (1 : ℝ) ≤ (u₀ : ℝ) := Nat.one_le_cast.mpr hu₀i.1
          have huX : (u₀ : ℝ) ≤ X :=
            (Nat.cast_le.mpr hu₀i.2.1).trans (Nat.floor_le (by linarith))
          exact ⟨div_nonneg (Real.log_nonneg hu1) hlogX.le,
            (div_le_one hlogX).mpr (Real.log_le_log (by linarith) huX)⟩
        have halg : (u₀.totient : ℝ)⁻¹ *
              (∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
                g (Fin.cons (Real.log (u₀ : ℝ) / Real.log X)
                  (fun j ↦ Real.log (v j : ℝ) / Real.log X)) /
                  ∏ j : Fin d, ((v j).totient : ℝ)) -
            (c * Real.log X) ^ d * (h (Real.log (u₀ : ℝ) / Real.log X) / (u₀.totient : ℝ)) =
            (u₀.totient : ℝ)⁻¹ *
              ((∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S),
                g (Fin.cons (Real.log (u₀ : ℝ) / Real.log X)
                  (fun j ↦ Real.log (v j : ℝ) / Real.log X)) /
                  ∏ j : Fin d, ((v j).totient : ℝ)) -
                (c * Real.log X) ^ d * h (Real.log (u₀ : ℝ) / Real.log X)) := by ring
        rw [halg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        refine mul_le_mul_of_nonneg_left (ih
          (g := fun v ↦ g (Fin.cons (Real.log (u₀ : ℝ) / Real.log X) v))
          (fun v hv ↦ hg_bd _ (fun i _ ↦ Fin.cases ht0_mem (fun j ↦ hv j (Set.mem_univ j)) i))
          (fun v₁ hv₁ v₂ hv₂ ↦ by
            have hnorm : ‖Fin.cons (α := fun _ ↦ ℝ) (Real.log (u₀ : ℝ) / Real.log X) v₁ -
                Fin.cons (α := fun _ ↦ ℝ) (Real.log (u₀ : ℝ) / Real.log X) v₂‖ ≤ ‖v₁ - v₂‖ := by
              rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
              intro i; refine Fin.cases (by simp) (fun j ↦ ?_) i
              simpa using norm_le_pi_norm (v₁ - v₂) j
            exact (hg_lip _ (fun i _ ↦ Fin.cases ht0_mem (fun j ↦ hv₁ j (Set.mem_univ j)) i)
              _ (fun i _ ↦ Fin.cases ht0_mem (fun j ↦ hv₂ j (Set.mem_univ j)) i)).trans
              (mul_le_mul_of_nonneg_left hnorm hL))) (inv_nonneg.mpr (Nat.cast_nonneg _))
      calc _ ≤ ∑ u₀ ∈ S, (u₀.totient : ℝ)⁻¹ * ((d : ℝ) * A ^ (d - 1) * Err1) :=
            Finset.sum_le_sum hterm
        _ = Nat.sqfreeTotientSum W X * ((d : ℝ) * A ^ (d - 1) * Err1) := by
            rw [← Finset.sum_mul, Nat.sqfreeTotientSum_def]
    have hpart2 :
        |mid - (c * Real.log X) ^ (d + 1) * ∫ t in (0 : ℝ)..1, h t| ≤
          (c * Real.log X) ^ d * Err1 := by
      dsimp only [mid]
      rw [show (c * Real.log X) ^ (d + 1) * ∫ t in (0 : ℝ)..1, h t =
        (c * Real.log X) ^ d * (c * Real.log X * ∫ t in (0 : ℝ)..1, h t) by ring,
        ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (mul_nonneg hc hlogX.le) d)]
      exact mul_le_mul_of_nonneg_left
        (abs_sum_sqfreeCoprimeFinset_sub_integral_le hm hX hc hE hM hL hS hh_bd hh_lip)
        (pow_nonneg (mul_nonneg hc hlogX.le) d)
    have htri := (abs_sub_le _ mid _).trans (add_le_add hpart1 hpart2)
    have hpow_le : Nat.sqfreeTotientSum W X * ((d : ℝ) * A ^ (d - 1) * Err1) ≤
        (d : ℝ) * A ^ d * Err1 := by
      cases d with
      | zero => simp
      | succ d' =>
        have h1 : Nat.sqfreeTotientSum W X * A ^ d' ≤ A * A ^ d' :=
          mul_le_mul_of_nonneg_right hS_le_A (pow_nonneg hA_nn d')
        have h2 : A * A ^ d' = A ^ (d' + 1) := by rw [pow_succ']
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Nat.cast_nonneg (d' + 1))) hErr1_nn
        calc _ = ((d' + 1 : ℕ) : ℝ) * (Nat.sqfreeTotientSum W X * A ^ d') * Err1 := by
              simp only [Nat.add_sub_cancel]; ring
          _ ≤ ((d' + 1 : ℕ) : ℝ) * A ^ (d' + 1) * Err1 := by
              simpa [Nat.cast_add, Nat.cast_one] using h3
    have hc_pow_le : (c * Real.log X) ^ d * Err1 ≤ A ^ d * Err1 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc hlogX.le) hc_le_A d) hErr1_nn
    calc _ ≤ (d : ℝ) * A ^ d * Err1 + A ^ d * Err1 := htri.trans (add_le_add hpow_le hc_pow_le)
      _ = ((d + 1 : ℕ) : ℝ) * A ^ ((d + 1) - 1) * Err1 := by
          simp [Nat.cast_add, Nat.cast_one]; ring

/-! ### 3. Smooth simplex profile regularity and deleted-coordinate cube bridges -/

/-- When `F` vanishes outside `simplexRk k`, `extendSimplex F = F` everywhere. -/
theorem extendSimplex_eq_self_of_supp {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0) : extendSimplex F = F := by
  ext u
  rw [extendSimplex_def]
  by_cases hu : u ∈ simplexRk k
  · simp [hu]
  · simp [hu, hF_supp u hu]

/-- A continuous function supported on `simplexRk k` vanishes whenever `∑ i, u i ≥ 1`
(assuming `1 ≤ k`). -/
theorem contDiff_supp_eq_zero_of_sum_ge_one {k : ℕ} (hk : 1 ≤ k) {F : (Fin k → ℝ) → ℝ}
    (hF_cont : Continuous F) (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0)
    {u : Fin k → ℝ} (hsum : 1 ≤ ∑ i : Fin k, u i) : F u = 0 := by
  by_cases hgt : 1 < ∑ i : Fin k, u i
  · exact hF_supp u fun hu ↦ by linarith [(simplexRk_def k ▸ hu).2]
  · have hseq : Tendsto (fun n : ℕ ↦ fun i : Fin k ↦ u i + (1 : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 u) := by
      rw [tendsto_pi_nhds]
      intro i
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hzero : ∀ n : ℕ, F (fun i : Fin k ↦ u i + (1 : ℝ) / ((n : ℝ) + 1)) = 0 := fun n ↦ by
      refine hF_supp _ fun hmem ↦ ?_
      have hle : (∑ i : Fin k, (u i + (1 : ℝ) / ((n : ℝ) + 1))) ≤ 1 :=
        (simplexRk_def k ▸ hmem).2
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hle
      have hpos : 0 < (k : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
        have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        positivity
      linarith
    have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (F u)) :=
      ((hF_cont.tendsto u).comp hseq).congr fun n ↦ hzero n
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Any smooth function $F \in C^\infty(\mathbb{R}^k)$ vanishing outside $\mathcal{R}_k$ is
globally bounded and globally Lipschitz on $\mathbb{R}^k$. -/
theorem exists_bound_and_lipschitz_of_contDiff_simplexRk {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F) (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ u, |F u| ≤ M) ∧ (∀ u v, |F u - F v| ≤ L * ‖u - v‖) := by
  have hcomp_S : IsCompact (simplexRk k) := by
    have hsub : simplexRk k ⊆ unitCube k := fun u hu i _ ↦ by
      have hu' := simplexRk_def k ▸ hu
      refine ⟨hu'.1 i, ?_⟩
      have hle : u i ≤ ∑ j : Fin k, u j :=
        Finset.single_le_sum (fun j _ ↦ hu'.1 j) (Finset.mem_univ i)
      exact hle.trans hu'.2
    have hcont_sum : Continuous (fun u : Fin k → ℝ ↦ ∑ i : Fin k, u i) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have heq : (fun u : Fin k → ℝ ↦ ∑ x ∈ Finset.cons a s ha, u x) =
            fun u ↦ u a + ∑ x ∈ s, u x := funext fun u ↦ Finset.sum_cons ha
        rw [heq]
        exact (continuous_apply a).add ih
    have hclosed : IsClosed (simplexRk k) := by
      rw [simplexRk_def]
      have hset : {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} =
          (⋂ i : Fin k, {u : Fin k → ℝ | (0 : ℝ) ≤ u i}) ∩
            {u : Fin k → ℝ | ∑ i : Fin k, u i ≤ 1} := by
        ext u; simp
      rw [hset]
      exact IsClosed.inter
        (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
        (isClosed_le hcont_sum continuous_const)
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  have htsupp : tsupport F ⊆ simplexRk k :=
    closure_minimal (fun u hu ↦ by by_contra h; exact hu (hF_supp u h)) hcomp_S.isClosed
  have hsupp_F : HasCompactSupport F := hcomp_S.of_isClosed_subset (isClosed_tsupport F) htsupp
  have hsupp_dF : HasCompactSupport (fderiv ℝ F) := hsupp_F.fderiv ℝ
  obtain ⟨M₀, hM₀⟩ := hsupp_F.exists_bound_of_continuous hF_smooth.continuous
  obtain ⟨L₀, hL₀⟩ := hsupp_dF.exists_bound_of_continuous
    (hF_smooth.continuous_fderiv (by simp))
  refine ⟨max 0 M₀, max 0 L₀, le_max_left _ _, le_max_left _ _, fun u ↦ ?_, fun u v ↦ ?_⟩
  · exact (Real.norm_eq_abs (F u) ▸ hM₀ u).trans (le_max_right _ _)
  · have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hF_smooth.differentiable (by simp) x)
      (fun x _ ↦ (hL₀ x).trans (le_max_right 0 L₀))
      convex_univ (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using hlip

/-- When $F$ vanishes outside $\mathcal{R}_k$, `sonoIntegralI k F` equals the integral over
$[0, 1]^k$. -/
theorem sonoIntegralI_eq_unitCube {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0) :
    sonoIntegralI k F = ∫ u in unitCube k, (F u) ^ 2 := by
  rw [sonoIntegralI_def]
  have hsub : simplexRk k ⊆ unitCube k := fun u hu i _ ↦ by
    have hu' := simplexRk_def k ▸ hu
    refine ⟨hu'.1 i, ?_⟩
    exact (Finset.single_le_sum (fun j _ ↦ hu'.1 j) (Finset.mem_univ i)).trans hu'.2
  exact (MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet hsub
    (Filter.Eventually.of_forall fun u hu ↦ by simp [hF_supp u hu.2])).symm

/-- Canonical equivalence $\mathrm{Fin}\,d \simeq \{i : \mathrm{Fin}\,(d+1) \mid i \ne m\}$
via `Fin.succAbove`. -/
noncomputable def equivFinPred {d : ℕ} (m : Fin (d + 1)) : Fin d ≃ {i : Fin (d + 1) // i ≠ m} :=
  Equiv.ofBijective (fun i : Fin d ↦ ⟨m.succAbove i, Fin.succAbove_ne m i⟩)
    ⟨fun _ _ h ↦ m.succAbove_right_injective (congrArg Subtype.val h),
      fun ⟨_, hi⟩ ↦ by obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact ⟨j, rfl⟩⟩

/-- Under `equivFinPred`, `insertCoord` coincides with `Fin.insertNth`. -/
theorem insertCoord_comp_equivFinPred {d : ℕ} (m : Fin (d + 1)) (v : Fin d → ℝ) (t : ℝ) :
    insertCoord m (fun j ↦ v ((equivFinPred m).symm j)) t = m.insertNth t v := by
  ext i
  by_cases hi : i = m
  · subst hi; simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [insertCoord_ne m _ t hi, Fin.insertNth_apply_succAbove]
    congr 1
    exact (equivFinPred m).symm_apply_apply j

/-- Change of variables identifying the integral over `unitCubeHat m` with the integral over
`unitCube d`. -/
theorem integral_unitCubeHat_eq_unitCube {d : ℕ} (m : Fin (d + 1))
    (g : ({i : Fin (d + 1) // i ≠ m} → ℝ) → ℝ) :
    (∫ uHat in unitCubeHat m, g uHat) =
      ∫ v in unitCube d, g (fun j ↦ v ((equivFinPred m).symm j)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (d + 1) // i ≠ m} ↦ ℝ) (equivFinPred m)
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : {i : Fin (d + 1) // i ≠ m} ↦ (volume : Measure ℝ)) (equivFinPred m)
  have heq_fun : ∀ v : Fin d → ℝ, e v = fun j ↦ v ((equivFinPred m).symm j) := fun v ↦ by
    ext j
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' unitCubeHat m = unitCube d := by
    ext v
    rw [Set.mem_preimage, heq_fun v, unitCubeHat_def, unitCube_def]
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hv i
      simpa using hv (equivFinPred m i)
    · intro hv j
      exact hv ((equivFinPred m).symm j)
  have hvol : (Measure.pi fun _ : {i : Fin (d + 1) // i ≠ m} ↦ (volume : Measure ℝ)) = volume := rfl
  have hvol2 : (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = volume := rfl
  rw [← hvol, ← hmp.setIntegral_preimage_emb e.measurableEmbedding g (unitCubeHat m), hpre, hvol2]
  exact MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun v _ ↦ by rw [heq_fun v]

/-- Rewriting `fiberA` via `Fin.insertNth` when `F` is supported on `simplexRk (d + 1)`. -/
theorem fiberA_comp_equivFinPred {d : ℕ} (m : Fin (d + 1)) {F : (Fin (d + 1) → ℝ) → ℝ}
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0) (v : Fin d → ℝ) :
    fiberA m F (fun j ↦ v ((equivFinPred m).symm j)) =
      ∫ t in (0 : ℝ)..1, F (m.insertNth t v) := by
  rw [fiberA_def, extendSimplex_eq_self_of_supp hF_supp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [insertCoord_comp_equivFinPred]

/-- Rewriting `fiberB` via `Fin.insertNth` when `F` is supported on `simplexRk (d + 1)`. -/
theorem fiberB_comp_equivFinPred {d : ℕ} (m : Fin (d + 1)) (θ' ξ : ℝ)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (v : Fin d → ℝ) :
    fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j)) =
      ∫ t in (0 : ℝ)..1, F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v) := by
  rw [fiberB_eq_integral_insertCoord, extendSimplex_eq_self_of_supp hF_supp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [insertCoord_comp_equivFinPred]

private lemma norm_insertNth_sub_le {d : ℕ} (m : Fin (d + 1)) (t₁ t₂ : ℝ) (v₁ v₂ : Fin d → ℝ) :
    ‖m.insertNth (α := fun _ ↦ ℝ) t₁ v₁ - m.insertNth (α := fun _ ↦ ℝ) t₂ v₂‖ ≤
      max |t₁ - t₂| ‖v₁ - v₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
  intro i
  by_cases hi : i = m
  · subst hi
    simp only [Pi.sub_apply, Fin.insertNth_apply_same, Real.norm_eq_abs]
    exact le_max_left _ _
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [Pi.sub_apply, Fin.insertNth_apply_succAbove]
    exact (norm_le_pi_norm (v₁ - v₂) j).trans (le_max_right _ _)

/-- Uniform bound and Lipschitz estimate for `fiberA` on `Fin d → ℝ`. -/
theorem fiberA_bound_and_lipschitz {d : ℕ} (m : Fin (d + 1)) {F : (Fin (d + 1) → ℝ) → ℝ}
    {M L : ℝ} (hL : 0 ≤ L) (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (hF_cont : Continuous F) (hF_bd : ∀ u, |F u| ≤ M)
    (hF_lip : ∀ u v, |F u - F v| ≤ L * ‖u - v‖) :
    (∀ v : Fin d → ℝ, |fiberA m F (fun j ↦ v ((equivFinPred m).symm j))| ≤ M) ∧
    (∀ v₁ v₂ : Fin d → ℝ,
      |fiberA m F (fun j ↦ v₁ ((equivFinPred m).symm j)) -
        fiberA m F (fun j ↦ v₂ ((equivFinPred m).symm j))| ≤ L * ‖v₁ - v₂‖) := by
  have hint : ∀ v : Fin d → ℝ, IntervalIntegrable (fun t : ℝ ↦ F (m.insertNth t v)) volume 0 1 := by
    intro v
    have hcont : Continuous (fun t : ℝ ↦ F (m.insertNth t v)) :=
      hF_cont.comp (continuous_pi fun i ↦ by
        by_cases hi : i = m
        · subst hi; simp only [Fin.insertNth_apply_same]; exact continuous_id
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [Fin.insertNth_apply_succAbove]; exact continuous_const)
    exact hcont.intervalIntegrable 0 1
  refine ⟨fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [fiberA_comp_equivFinPred m hF_supp]
    calc |∫ t in (0 : ℝ)..1, F (m.insertNth t v)|
        = ‖∫ t in (0 : ℝ)..1, F (m.insertNth t v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]; exact hF_bd _
      _ = M := by norm_num
  · rw [fiberA_comp_equivFinPred m hF_supp, fiberA_comp_equivFinPred m hF_supp,
      ← intervalIntegral.integral_sub (hint v₁) (hint v₂)]
    calc |∫ t in (0 : ℝ)..1, (F (m.insertNth t v₁) - F (m.insertNth t v₂))|
        = ‖∫ t in (0 : ℝ)..1, (F (m.insertNth t v₁) - F (m.insertNth t v₂))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (L * ‖v₁ - v₂‖) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]
            have hnorm : ‖m.insertNth (α := fun _ ↦ ℝ) t v₁ -
                m.insertNth (α := fun _ ↦ ℝ) t v₂‖ ≤ ‖v₁ - v₂‖ := by
              simpa using norm_insertNth_sub_le m t t v₁ v₂
            exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hnorm hL)
      _ = L * ‖v₁ - v₂‖ := by norm_num

/-- Uniform bound and Lipschitz estimates in both `v` and `ξ` for `fiberB` on `Fin d → ℝ`. -/
theorem fiberB_bound_and_lipschitz {d : ℕ} (m : Fin (d + 1)) {θ' : ℝ} (hθ' : 0 < θ')
    {F : (Fin (d + 1) → ℝ) → ℝ} {M L : ℝ} (hL : 0 ≤ L)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (hF_cont : Continuous F) (hF_bd : ∀ u, |F u| ≤ M)
    (hF_lip : ∀ u v, |F u - F v| ≤ L * ‖u - v‖) :
    (∀ (ξ : ℝ) (v : Fin d → ℝ),
      |fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j))| ≤ M) ∧
    (∀ (ξ : ℝ) (v₁ v₂ : Fin d → ℝ),
      |fiberB m θ' ξ F (fun j ↦ v₁ ((equivFinPred m).symm j)) -
        fiberB m θ' ξ F (fun j ↦ v₂ ((equivFinPred m).symm j))| ≤ L * ‖v₁ - v₂‖) ∧
    (∀ (ξ₁ ξ₂ : ℝ) (v : Fin d → ℝ),
      |fiberB m θ' ξ₁ F (fun j ↦ v ((equivFinPred m).symm j)) -
        fiberB m θ' ξ₂ F (fun j ↦ v ((equivFinPred m).symm j))| ≤
          (2 * L / θ') * |ξ₁ - ξ₂|) := by
  have hint : ∀ (ξ : ℝ) (v : Fin d → ℝ), IntervalIntegrable
      (fun t : ℝ ↦ F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v)) volume 0 1 := by
    intro ξ v
    have hcont : Continuous
        (fun t : ℝ ↦ F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v)) :=
      hF_cont.comp (continuous_pi fun i ↦ by
        by_cases hi : i = m
        · subst hi
          simp only [Fin.insertNth_apply_same]
          exact continuous_const.add (continuous_const.mul continuous_id)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp only [Fin.insertNth_apply_succAbove]
          exact continuous_const)
    exact hcont.intervalIntegrable 0 1
  refine ⟨fun ξ v ↦ ?_, fun ξ v₁ v₂ ↦ ?_, fun ξ₁ ξ₂ v ↦ ?_⟩
  · rw [fiberB_comp_equivFinPred m θ' ξ hF_supp]
    calc |∫ t in (0 : ℝ)..1, F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v)|
        = ‖∫ t in (0 : ℝ)..1, F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ M * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]; exact hF_bd _
      _ = M := by norm_num
  · rw [fiberB_comp_equivFinPred m θ' ξ hF_supp, fiberB_comp_equivFinPred m θ' ξ hF_supp,
      ← intervalIntegral.integral_sub (hint ξ v₁) (hint ξ v₂)]
    calc _ = ‖∫ t in (0 : ℝ)..1,
            (F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v₁) -
              F (m.insertNth (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v₂))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (L * ‖v₁ - v₂‖) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]
            have hnorm :
                ‖m.insertNth (α := fun _ ↦ ℝ) (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v₁ -
                  m.insertNth (α := fun _ ↦ ℝ) (2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t) v₂‖ ≤
                ‖v₁ - v₂‖ := by
              set c := 2 * ξ / θ' + (θ' - 2 * ξ) / θ' * t
              simpa using norm_insertNth_sub_le m c c v₁ v₂
            exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hnorm hL)
      _ = L * ‖v₁ - v₂‖ := by norm_num
  · rw [fiberB_comp_equivFinPred m θ' ξ₁ hF_supp, fiberB_comp_equivFinPred m θ' ξ₂ hF_supp,
      ← intervalIntegral.integral_sub (hint ξ₁ v) (hint ξ₂ v)]
    calc _ = ‖∫ t in (0 : ℝ)..1,
            (F (m.insertNth (2 * ξ₁ / θ' + (θ' - 2 * ξ₁) / θ' * t) v) -
              F (m.insertNth (2 * ξ₂ / θ' + (θ' - 2 * ξ₂) / θ' * t) v))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ((2 * L / θ') * |ξ₁ - ξ₂|) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
            rw [Real.norm_eq_abs]
            have hdiff : |(2 * ξ₁ / θ' + (θ' - 2 * ξ₁) / θ' * t) -
                (2 * ξ₂ / θ' + (θ' - 2 * ξ₂) / θ' * t)| ≤ (2 / θ') * |ξ₁ - ξ₂| := by
              have halg : (2 * ξ₁ / θ' + (θ' - 2 * ξ₁) / θ' * t) -
                  (2 * ξ₂ / θ' + (θ' - 2 * ξ₂) / θ' * t) =
                  (2 / θ') * (1 - t) * (ξ₁ - ξ₂) := by
                field_simp [hθ'.ne']; ring
              rw [halg, abs_mul, abs_mul, abs_of_pos (div_pos two_pos hθ'),
                abs_of_nonneg (by linarith [ht.2])]
              calc (2 / θ') * (1 - t) * |ξ₁ - ξ₂| ≤ (2 / θ') * 1 * |ξ₁ - ξ₂| :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
                      (abs_nonneg _)
                _ = (2 / θ') * |ξ₁ - ξ₂| := by ring
            have hnorm :
                ‖m.insertNth (α := fun _ ↦ ℝ) (2 * ξ₁ / θ' + (θ' - 2 * ξ₁) / θ' * t) v -
                  m.insertNth (α := fun _ ↦ ℝ) (2 * ξ₂ / θ' + (θ' - 2 * ξ₂) / θ' * t) v‖ ≤
                (2 / θ') * |ξ₁ - ξ₂| := by
              simpa using (norm_insertNth_sub_le m _ _ v v).trans (by
                simpa [abs_nonneg] using hdiff)
            exact (hF_lip _ _).trans ((mul_le_mul_of_nonneg_left hnorm hL).trans_eq (by ring))
      _ = (2 * L / θ') * |ξ₁ - ξ₂| := by norm_num

/-- Continuity in $\xi$ of the inner products
$\xi \mapsto \int_{[0,1]^{k-1}} A_m(u_{\widehat m}) B_{m,\xi}(u_{\widehat m})\,du_{\widehat m}$
and $\xi \mapsto \int_{[0,1]^{k-1}} B_{m,\xi}(u_{\widehat m})^2\,du_{\widehat m}$. -/
theorem continuous_fiber_inner_products {d : ℕ} (m : Fin (d + 1)) {θ' : ℝ} (hθ' : 0 < θ')
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0) :
    Continuous (fun ξ : ℝ ↦ ∫ uHat in unitCubeHat m, fiberA m F uHat * fiberB m θ' ξ F uHat) ∧
    Continuous (fun ξ : ℝ ↦ ∫ uHat in unitCubeHat m, (fiberB m θ' ξ F uHat) ^ 2) := by
  obtain ⟨M, L, hM, hL, hF_bd, hF_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  obtain ⟨hA_bd, hA_lip⟩ :=
    fiberA_bound_and_lipschitz m hL hF_supp hF_smooth.continuous hF_bd hF_lip
  obtain ⟨hB_bd, hB_lipV, hB_lipX⟩ :=
    fiberB_bound_and_lipschitz m hθ' hL hF_supp hF_smooth.continuous hF_bd hF_lip
  have hvol_d : volume.real (unitCube d) = 1 := by rw [Measure.real, volume_unitCube d]; simp
  have hvol_lt : volume (unitCube d) < ⊤ := by rw [volume_unitCube d]; exact ENNReal.one_lt_top
  have hcont_lip : ∀ (f : (Fin d → ℝ) → ℝ),
      (∀ v₁ v₂, |f v₁ - f v₂| ≤ L * ‖v₁ - v₂‖) → Continuous f := fun f hlip ↦ by
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / (L + 1), by positivity, fun w hw ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hw
    calc |f w - f v| ≤ L * ‖w - v‖ := hlip w v
      _ ≤ (L + 1) * ‖w - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
  have hcontA : Continuous (fun v : Fin d → ℝ ↦ fiberA m F (fun j ↦ v ((equivFinPred m).symm j))) :=
    hcont_lip _ hA_lip
  have hcontB : ∀ ξ,
      Continuous (fun v : Fin d → ℝ ↦ fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j))) :=
    fun ξ ↦ hcont_lip _ (hB_lipV ξ)
  have hcomp_cube : IsCompact (unitCube d) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  constructor
  · rw [Metric.continuous_iff]
    intro ξ₀ ε hε
    set K : ℝ := M * (2 * L / θ') + 1
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨ε / K, by positivity, fun ξ hξ ↦ ?_⟩
    rw [Real.dist_eq] at hξ ⊢
    rw [integral_unitCubeHat_eq_unitCube m, integral_unitCubeHat_eq_unitCube m]
    have hi1 : IntegrableOn (fun v : Fin d → ℝ ↦
        fiberA m F (fun j ↦ v ((equivFinPred m).symm j)) *
          fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j))) (unitCube d) :=
      (hcontA.mul (hcontB ξ)).continuousOn.integrableOn_compact hcomp_cube
    have hi2 : IntegrableOn (fun v : Fin d → ℝ ↦
        fiberA m F (fun j ↦ v ((equivFinPred m).symm j)) *
          fiberB m θ' ξ₀ F (fun j ↦ v ((equivFinPred m).symm j))) (unitCube d) :=
      (hcontA.mul (hcontB ξ₀)).continuousOn.integrableOn_compact hcomp_cube
    rw [← MeasureTheory.integral_sub hi1 hi2]
    calc |∫ v in unitCube d, _| = ‖∫ v in unitCube d, _‖ := (Real.norm_eq_abs _).symm
      _ ≤ (M * ((2 * L / θ') * |ξ - ξ₀|)) * volume.real (unitCube d) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt fun v _ ↦ by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
            exact mul_le_mul (hA_bd v) (hB_lipX ξ ξ₀ v) (abs_nonneg _) hM
      _ = M * (2 * L / θ') * |ξ - ξ₀| := by rw [hvol_d, mul_one]; ring
      _ ≤ K * |ξ - ξ₀| := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hξ hK
      _ = ε := by field_simp [hK.ne']
  · rw [Metric.continuous_iff]
    intro ξ₀ ε hε
    set K : ℝ := 2 * M * (2 * L / θ') + 1
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨ε / K, by positivity, fun ξ hξ ↦ ?_⟩
    rw [Real.dist_eq] at hξ ⊢
    rw [integral_unitCubeHat_eq_unitCube m, integral_unitCubeHat_eq_unitCube m]
    have hi1 : IntegrableOn (fun v : Fin d → ℝ ↦
        (fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j))) ^ 2) (unitCube d) :=
      ((hcontB ξ).pow 2).continuousOn.integrableOn_compact hcomp_cube
    have hi2 : IntegrableOn (fun v : Fin d → ℝ ↦
        (fiberB m θ' ξ₀ F (fun j ↦ v ((equivFinPred m).symm j))) ^ 2) (unitCube d) :=
      ((hcontB ξ₀).pow 2).continuousOn.integrableOn_compact hcomp_cube
    rw [← MeasureTheory.integral_sub hi1 hi2]
    calc |∫ v in unitCube d, _| = ‖∫ v in unitCube d, _‖ := (Real.norm_eq_abs _).symm
      _ ≤ (2 * M * ((2 * L / θ') * |ξ - ξ₀|)) * volume.real (unitCube d) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt fun v _ ↦ by
            rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
            have hadd : |fiberB m θ' ξ F (fun j ↦ v ((equivFinPred m).symm j)) +
                fiberB m θ' ξ₀ F (fun j ↦ v ((equivFinPred m).symm j))| ≤ 2 * M :=
              (abs_add_le _ _).trans (by linarith [hB_bd ξ v, hB_bd ξ₀ v])
            exact mul_le_mul hadd (hB_lipX ξ ξ₀ v) (abs_nonneg _) (by positivity)
      _ = 2 * M * (2 * L / θ') * |ξ - ξ₀| := by rw [hvol_d, mul_one]; ring
      _ ≤ K * |ξ - ξ₀| := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hξ hK
      _ = ε := by field_simp [hK.ne']

end PaperLib.SemiprimeSieve
