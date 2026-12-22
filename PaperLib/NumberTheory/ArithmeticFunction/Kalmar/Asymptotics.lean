module

public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.WienerIkehara.Variants

/-!
# Dirichlet Series and Kalmár's Asymptotic Formula for Ordered Factorizations

This module establishes the Coppersmith–Lowenstein pointwise polynomial bound
$f(n) \le n^\rho$ for Kalmár's ordered-factorization function
`ArithmeticFunction.orderedFactorization`, proves absolute convergence and the closed-form
identity $\sum_{n \ge 1} f(n) n^{-s} = (2 - \zeta(s))^{-1}$ for $\mathrm{Re}(s) > \rho$, proves
that $\zeta(s) - 2$ has no zeros on $\{\mathrm{Re}(s) \ge \rho\} \setminus \{\rho\}$ via the
$\mathbb{Q}$-linear independence of $\log 2$ and $\log 3$, and deduces Kalmár's asymptotic
formula $\sum_{1 \le n \le x} f(n) \sim \frac{x^\rho}{-\rho\,\zeta'(\rho)}$ via the
Wiener–Ikehara Tauberian theorem under standard Lean axioms.

## Main declarations

- `ArithmeticFunction.orderedFactorization_le_rpow_kalmarConstant`.
- `ArithmeticFunction.LSeriesSummable_orderedFactorization`,
  `ArithmeticFunction.LSeriesHasSum_orderedFactorization`,
  `ArithmeticFunction.LSeries_orderedFactorization_eq`.
- `Real.riemannZeta_ne_two_of_le_re_ne`.
- `Real.kalmarAsympConst`, `Real.kalmarAsympConst_def`, `Real.kalmarAsympConst_pos`.
- `Real.kalmarSum`, `Real.kalmarSum_def`, `Real.kalmarSum_of_lt_one`, `Real.kalmarSum_natCast`,
  `Real.kalmarSum_nonneg`, `Real.kalmarSum_mono`.
- `Real.tendsto_rpow_inv_mul_kalmarSum`, `Real.tendsto_kalmarSum_div_rpow`,
  `Real.kalmarSum_isBigO_rpow`.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Finset
open scoped Topology Real

/-! ### 1. Coppersmith–Lowenstein bound and Dirichlet series -/

namespace ArithmeticFunction

private lemma sum_properDivisors_eq_sum_divisors_erase_one {n : ℕ} (hn0 : n ≠ 0) (g : ℕ → ℝ) :
    ∑ m ∈ n.properDivisors, g m = ∑ d ∈ n.divisors.erase 1, g (n / d) := by
  refine Finset.sum_nbij' (fun m ↦ n / m) (fun d ↦ n / d) ?_ ?_
    (fun m hm ↦ Nat.div_div_self (Nat.mem_properDivisors.1 hm).1 hn0)
    (fun d hd ↦ Nat.div_div_self (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1 hn0)
    fun m hm ↦ by rw [Nat.div_div_self (Nat.mem_properDivisors.1 hm).1 hn0]
  · intro m hm; obtain ⟨hmdvd, _⟩ := Nat.mem_properDivisors.1 hm
    have hdm : n / m * m = n := Nat.div_mul_cancel hmdvd
    exact Finset.mem_erase.2 ⟨fun h1 ↦ (Nat.mem_properDivisors.1 hm).2.ne
      (by rwa [h1, one_mul] at hdm), Nat.mem_divisors.2 ⟨⟨m, by rw [hdm]⟩, hn0⟩⟩
  · intro d hd; have hdd := (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1
    have := Nat.pos_of_dvd_of_pos hdd (Nat.pos_of_ne_zero hn0)
    exact Nat.mem_properDivisors.2 ⟨Nat.div_dvd_of_dvd hdd, Nat.div_lt_self
      (Nat.pos_of_ne_zero hn0) (by have := (Finset.mem_erase.1 hd).1; omega)⟩

/-- **Coppersmith–Lowenstein pointwise bound**: for all `n : ℕ`,
`orderedFactorization n ≤ n ^ Real.kalmarConstant`. -/
theorem orderedFactorization_le_rpow_kalmarConstant (n : ℕ) :
    (orderedFactorization n : ℝ) ≤ (n : ℝ) ^ Real.kalmarConstant := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0; · simp [Real.rpow_nonneg]
    rcases eq_or_ne n 1 with rfl | hn1; · simp
    rw [orderedFactorization_eq_sum_properDivisors (by omega)]; push_cast
    rw [sum_properDivisors_eq_sum_divisors_erase_one hn0 (fun m ↦ (orderedFactorization m : ℝ))]
    have hd2 : ∀ d ∈ n.divisors.erase 1, 2 ≤ d := fun d hd ↦ by
      have h1 := (Finset.mem_erase.1 hd).1
      have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1
        (Nat.pos_of_ne_zero hn0); omega
    have hle_sum : ∑ d ∈ n.divisors.erase 1, (orderedFactorization (n / d) : ℝ) ≤
        (n : ℝ) ^ Real.kalmarConstant *
          ∑ d ∈ n.divisors.erase 1, (d : ℝ) ^ (-Real.kalmarConstant) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
      have hddvd := (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by have := hd2 d hd; omega)
      refine (ih (n / d) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (hd2 d hd))).trans_eq ?_
      rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ)
          by exact_mod_cast (Nat.mul_div_cancel' hddvd).symm,
        Real.mul_rpow hd_pos.le (Nat.cast_nonneg _), Real.rpow_neg hd_pos.le]; field_simp
    have htail : ∑ d ∈ n.divisors.erase 1, (d : ℝ) ^ (-Real.kalmarConstant) ≤ 1 := by
      rw [Finset.sum_nbij' (fun d ↦ d - 2) (fun k ↦ k + 2)
        (fun _ hd ↦ Finset.mem_image_of_mem _ hd)
        (fun k hk ↦ by
          rcases Finset.mem_image.1 hk with ⟨d, hd, rfl⟩
          have := hd2 d hd; rwa [show d - 2 + 2 = d by omega])
        (fun d hd ↦ by have := hd2 d hd; omega) (fun _ _ ↦ by omega)
        (fun d hd ↦ by have := hd2 d hd; rw [show d - 2 + 2 = d by omega])
        (g := fun k ↦ ((k + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant))]
      exact (Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one.summable.sum_le_tsum _ fun _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _).trans_eq
        Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one.tsum_eq
    exact (hle_sum.trans (mul_le_mul_of_nonneg_left htail
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (mul_one _)

private lemma sum_Icc_orderedFactorization_rpow_le {σ : ℝ}
    (hσ : Real.kalmarConstant < σ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-σ) ≤
      1 / (2 - (riemannZeta (σ : ℂ)).re) := by
  have hσ1 : 1 < σ := Real.one_lt_kalmarConstant.trans hσ
  have h2_pos : 0 < 2 - (riemannZeta (σ : ℂ)).re := sub_pos.mpr <| by
    simpa [Real.riemannZeta_kalmarConstant_re] using
      Real.strictAntiOn_riemannZeta_re Real.one_lt_kalmarConstant hσ1 hσ
  let S : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.Icc 1 M, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-σ)
  rcases eq_or_ne N 0 with rfl | hN0; · simp [h2_pos.le]
  have hsplit :
      S N = 1 + ∑ n ∈ Finset.Icc 2 N, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-σ) := by
    have hI : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show S N = ∑ n ∈ Finset.Icc 1 N, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-σ) from rfl,
      hI, Finset.sum_insert (by simp)]; simp
  have hdouble : ∑ n ∈ Finset.Icc 2 N, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-σ) =
      ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-σ) * S (N / d) := by
    have hinner : ∑ n ∈ Finset.Icc 2 N, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-σ) =
        ∑ n ∈ Finset.Icc 2 N, ∑ d ∈ n.divisors.erase 1,
          (d : ℝ) ^ (-σ) *
            ((orderedFactorization (n / d) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-σ)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [orderedFactorization_eq_sum_properDivisors (Finset.mem_Icc.1 hn).1]; push_cast
      rw [sum_properDivisors_eq_sum_divisors_erase_one (by have := (Finset.mem_Icc.1 hn).1; omega)
        (fun m ↦ (orderedFactorization m : ℝ)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) by exact_mod_cast
        (Nat.mul_div_cancel' (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1).symm,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
    rw [hinner]; simp_rw [S, Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 / p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.1⟩)
      (fun p hp ↦ by
        rcases Finset.mem_sigma.1 hp with ⟨hp1, hp2⟩
        obtain ⟨_, hp1_le⟩ := Finset.mem_Icc.1 hp1; have hp2_ne1 := (Finset.mem_erase.1 hp2).1
        have hddvd' := (Nat.mem_divisors.1 (Finset.mem_erase.1 hp2).2).1
        have hd_ge2 : 2 ≤ p.2 := by have := Nat.pos_of_dvd_of_pos hddvd' (by omega); omega
        exact Finset.mem_sigma.2
          ⟨Finset.mem_Icc.2 ⟨hd_ge2, (Nat.le_of_dvd (by omega) hddvd').trans hp1_le⟩,
           Finset.mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hddvd') (by omega),
             Nat.div_le_div_right hp1_le⟩⟩)
      (fun q hq ↦ by
        rcases Finset.mem_sigma.1 hq with ⟨hq1, hq2⟩
        obtain ⟨hd_ge2, _⟩ := Finset.mem_Icc.1 hq1; obtain ⟨_, hm_le⟩ := Finset.mem_Icc.1 hq2
        exact Finset.mem_sigma.2 ⟨Finset.mem_Icc.2
          ⟨by nlinarith, (Nat.mul_le_mul_left q.1 hm_le).trans (Nat.mul_div_le N q.1)⟩,
          Finset.mem_erase.2 ⟨ne_of_gt hd_ge2,
            Nat.mem_divisors.2 ⟨⟨q.2, rfl⟩, Nat.mul_ne_zero (by omega) (by omega)⟩⟩⟩)
      (fun p hp ↦ Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.1
        (Finset.mem_erase.1 (Finset.mem_sigma.1 hp).2).2).1) (heq_of_eq rfl))
      (fun q hq ↦ Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2
        (by have := (Finset.mem_Icc.1 (Finset.mem_sigma.1 hq).1).1; omega))))
      (fun _ _ ↦ rfl)
  have hzeta_sub : ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-σ) ≤ (riemannZeta (σ : ℂ)).re - 1 := by
    have hhas := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hσ1
    rw [← hasSum_nat_add_iff' 1,
      show ∑ i ∈ Finset.range 1, ((i : ℝ) + 1) ^ (-σ) = 1 by simp] at hhas
    have hsub : ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-σ) =
        ∑ k ∈ Finset.range (N - 1), (((k + 1 : ℕ) : ℝ) + 1) ^ (-σ) :=
      Finset.sum_nbij' (fun d ↦ d - 2) (fun k ↦ k + 2)
        (fun _ hd ↦ Finset.mem_range.2 (by obtain ⟨_, _⟩ := Finset.mem_Icc.1 hd; omega))
        (fun _ hk ↦ Finset.mem_Icc.2 (by have := Finset.mem_range.1 hk; omega))
        (fun _ hd ↦ by have := (Finset.mem_Icc.1 hd).1; omega) (fun _ _ ↦ by omega)
        (fun d hd ↦ by
          have := (Finset.mem_Icc.1 hd).1
          rw [show (((d - 2 + 1 : ℕ) : ℝ) + 1) = (d : ℝ)
            by exact_mod_cast (show d - 2 + 1 + 1 = d by omega)])
    rw [hsub]
    exact (hhas.summable.sum_le_tsum (Finset.range (N - 1)) fun _ _ ↦
      Real.rpow_nonneg (by positivity) _).trans_eq hhas.tsum_eq
  have hbound : S N ≤ 1 + ((riemannZeta (σ : ℂ)).re - 1) * S N :=
    calc S N = 1 + ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-σ) * S (N / d) := by rw [hsplit, hdouble]
      _ ≤ 1 + ∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-σ) * S N := by
          gcongr with d _
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
            fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = 1 + (∑ d ∈ Finset.Icc 2 N, (d : ℝ) ^ (-σ)) * S N := by rw [← Finset.sum_mul]
      _ ≤ 1 + ((riemannZeta (σ : ℂ)).re - 1) * S N := by gcongr
  rw [le_div_iff₀ h2_pos]; linarith

/-- For `Real.kalmarConstant < s.re`, the L-series of `orderedFactorization` is summable at
`s`. -/
theorem LSeriesSummable_orderedFactorization {s : ℂ} (hs : Real.kalmarConstant < s.re) :
    LSeriesSummable (fun n ↦ (orderedFactorization n : ℂ)) s := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_of_sum_range_le (c := 1 / (2 - (riemannZeta (s.re : ℂ)).re))
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, ‖LSeries.term (fun n ↦ (orderedFactorization n : ℂ)) s n‖
      ≤ ∑ n ∈ Finset.Icc 0 N, ‖LSeries.term (fun n ↦ (orderedFactorization n : ℂ)) s n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
            Finset.mem_Icc.2 ⟨Nat.zero_le _, (Finset.mem_range.1 hn).le⟩) fun _ _ _ ↦
              norm_nonneg _
    _ = ∑ n ∈ Finset.Icc 1 N, (orderedFactorization n : ℝ) * (n : ℝ) ^ (-s.re) := by
          rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
            Finset.sum_insert (by simp), LSeries.term_zero, norm_zero, zero_add, zero_add]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
          rw [LSeries.norm_term_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
            Complex.norm_natCast, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    _ ≤ 1 / (2 - (riemannZeta (s.re : ℂ)).re) := sum_Icc_orderedFactorization_rpow_le hs N

private lemma mul_two_sub_riemannZeta_eq_one {s : ℂ} (hs : Real.kalmarConstant < s.re) :
    (2 - riemannZeta s) * LSeries (fun n ↦ (orderedFactorization n : ℂ)) s = 1 := by
  have h1 : 1 < s.re := Real.one_lt_kalmarConstant.trans hs
  have hf := (LSeriesSummable_orderedFactorization hs).LSeriesHasSum
  have hconv := LSeriesHasSum_mul (f := (zeta : ArithmeticFunction ℂ))
    (g := (orderedFactorization : ArithmeticFunction ℂ))
    (by simpa using LSeriesHasSum_zeta h1) (by simpa using hf)
  have hrel : ∀ n : ℕ, n ≠ 0 → ((zeta * orderedFactorization : ArithmeticFunction ℕ) n : ℂ) =
      2 * (orderedFactorization n : ℂ) - LSeries.delta n := fun n _ ↦ by
    have hC := congrArg (Int.cast : ℤ → ℂ) (zeta_mul_orderedFactorization_int n)
    push_cast at hC; rw [hC, ArithmeticFunction.one_apply]
    by_cases hn1 : n = 1 <;> simp [hn1, LSeries.delta]
  have hconv' := (LSeriesHasSum_congr s _ fun {n} hn ↦ by
    simpa [ArithmeticFunction.natCoe_apply] using hrel n hn).mp hconv
  have h2f : LSeriesHasSum (fun n ↦ 2 * (orderedFactorization n : ℂ) - LSeries.delta n) s
      (2 * LSeries (fun n ↦ (orderedFactorization n : ℂ)) s - 1) := by
    have hdelta : LSeriesHasSum LSeries.delta s 1 := by
      rw [LSeriesHasSum_iff]
      refine ⟨LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
        (fun n _ ↦ by simp only [LSeries.delta]; split_ifs <;> simp) h1, by simp [LSeries_delta]⟩
    refine ((hf.const_smul (2 : ℂ)).sub hdelta).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp
    · simp [LSeries.term_of_ne_zero hn, smul_eq_mul]; ring
  linear_combination -(hconv'.LSeries_eq.symm.trans h2f.LSeries_eq)

/-- On `Real.kalmarConstant < s.re`, the Dirichlet series of `orderedFactorization` sums to
`(2 - riemannZeta s)⁻¹`. -/
theorem LSeriesHasSum_orderedFactorization {s : ℂ} (hs : Real.kalmarConstant < s.re) :
    LSeriesHasSum (fun n ↦ (orderedFactorization n : ℂ)) s (1 / (2 - riemannZeta s)) := by
  have hmul := mul_two_sub_riemannZeta_eq_one hs
  have hne : 2 - riemannZeta s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact (show LSeries (fun n ↦ (orderedFactorization n : ℂ)) s = 1 / (2 - riemannZeta s) by
    rw [eq_div_iff hne, mul_comm, hmul]) ▸ (LSeriesSummable_orderedFactorization hs).LSeriesHasSum

/-- Evaluation of `LSeries` of `orderedFactorization`: for `Real.kalmarConstant < s.re`,
`LSeries (fun n ↦ (orderedFactorization n : ℂ)) s = 1 / (2 - riemannZeta s)`. -/
theorem LSeries_orderedFactorization_eq {s : ℂ} (hs : Real.kalmarConstant < s.re) :
    LSeries (fun n ↦ (orderedFactorization n : ℂ)) s = 1 / (2 - riemannZeta s) :=
  (LSeriesHasSum_orderedFactorization hs).LSeries_eq

end ArithmeticFunction

/-! ### 2. Boundary non-vanishing and Kalmár's asymptotic formula -/

namespace Real

private lemma summable_nat_add_one_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    Summable fun n : ℕ ↦ ((n : ℂ) + 1) ^ (-w) :=
  ((summable_nat_add_iff 1).2 ((Complex.summable_one_div_nat_cpow).mpr hw)).congr fun n ↦ by
    push_cast; rw [one_div, Complex.cpow_neg]

private lemma false_of_intCast_mul_log {k l : ℤ} (hk : k ≠ 0)
    (h : (l : ℝ) * Real.log 2 = (k : ℝ) * Real.log 3) : False := by
  wlog hk_pos : 0 < k generalizing k l
  · exact this (k := -k) (l := -l) (neg_ne_zero.mpr hk) (by push_cast; linarith) (by omega)
  have hl_pos : 0 < l := by
    have h2 : 0 < (l : ℝ) * Real.log 2 :=
      h ▸ mul_pos (Int.cast_pos.mpr hk_pos) (Real.log_pos (by norm_num))
    have hl_real : (0 : ℝ) < l := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
    exact_mod_cast hl_real
  have hpow : (2 : ℝ) ^ l.natAbs = (3 : ℝ) ^ k.natAbs := by
    have hexp := congrArg Real.exp h
    rw [show (l : ℝ) = (l.natAbs : ℝ) from by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hl_pos.le],
      show (k : ℝ) = (k.natAbs : ℝ) from by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk_pos.le],
      Real.exp_natCast_mul, Real.exp_log (by norm_num), Real.exp_natCast_mul,
      Real.exp_log (by norm_num)] at hexp
    exact hexp
  have hdvd : 2 ∣ 3 ^ k.natAbs :=
    (by exact_mod_cast hpow : 2 ^ l.natAbs = 3 ^ k.natAbs) ▸
      dvd_pow_self 2 (Int.natAbs_pos.mpr (by omega)).ne'
  exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)) (by decide)

/-- Non-vanishing of `riemannZeta s - 2` on the closed half-plane `Real.kalmarConstant ≤ s.re`
away from `Real.kalmarConstant`: if `Real.kalmarConstant ≤ s.re` and
`s ≠ (Real.kalmarConstant : ℂ)`, then `riemannZeta s ≠ 2`. -/
theorem riemannZeta_ne_two_of_le_re_ne {s : ℂ} (hre : kalmarConstant ≤ s.re)
    (hne : s ≠ (kalmarConstant : ℂ)) : riemannZeta s ≠ 2 := by
  rcases hre.eq_or_lt with hre_eq | hre_lt
  · intro hz2
    have him : s.im ≠ 0 := fun h0 ↦ hne (Complex.ext (by simp [hre_eq]) (by simp [h0]))
    have hs1 : 1 < s.re := by linarith [one_lt_kalmarConstant]
    have hhas : HasSum (fun n : ℕ ↦ (((n : ℂ) + 1) ^ (-s)).re) 2 := by
      have htsum : ∑' n : ℕ, ((n : ℂ) + 1) ^ (-s) = 2 := by
        rw [← hz2, zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
        exact tsum_congr fun n ↦ by rw [one_div, Complex.cpow_neg]
      simpa [Function.comp_def] using
        (htsum ▸ (summable_nat_add_one_cpow_neg hs1).hasSum).map Complex.reCLM
          Complex.continuous_re
    rw [← hasSum_nat_add_iff' 1,
      show ∑ i ∈ Finset.range 1, (((i : ℂ) + 1) ^ (-s)).re = 1 by simp,
      show (2 : ℝ) - 1 = 1 by norm_num] at hhas
    have hhas' : HasSum (fun d : ℕ ↦ (((d + 2 : ℕ) : ℂ) ^ (-s)).re) 1 :=
      hhas.congr_fun fun d ↦ by push_cast; ring_nf
    have hcos_eq (d : ℕ) : (((d + 2 : ℕ) : ℂ) ^ (-s)).re =
        ((d + 2 : ℕ) : ℝ) ^ (-kalmarConstant) * Real.cos (s.im * Real.log (d + 2 : ℕ)) := by
      have hm : (0 : ℝ) < (d + 2 : ℕ) := Nat.cast_pos.2 (by omega)
      rw [show -s = ((-kalmarConstant : ℝ) : ℂ) + (-Complex.I * (s.im : ℂ))
          from Complex.ext (by simp [hre_eq]) (by simp),
        Complex.cpow_add _ _ (by exact_mod_cast hm.ne'),
        show ((d + 2 : ℕ) : ℂ) ^ ((-kalmarConstant : ℝ) : ℂ) =
          ((((d + 2 : ℕ) : ℝ) ^ (-kalmarConstant) : ℝ) : ℂ) by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hm.le],
        show ((d + 2 : ℕ) : ℂ) ^ (-Complex.I * (s.im : ℂ)) =
          Complex.exp (((-(s.im * Real.log (d + 2 : ℕ)) : ℝ) : ℂ) * Complex.I) by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hm.le]; congr 1; push_cast; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hle (d : ℕ) :
        (((d + 2 : ℕ) : ℂ) ^ (-s)).re ≤ ((d + 2 : ℕ) : ℝ) ^ (-kalmarConstant) :=
      hcos_eq d ▸ mul_le_of_le_one_right (rpow_nonneg (Nat.cast_nonneg _) _) (Real.cos_le_one _)
    have hcos_at (d : ℕ) : Real.cos (s.im * Real.log (d + 2 : ℕ)) = 1 := by
      have hd : (((d + 2 : ℕ) : ℂ) ^ (-s)).re = ((d + 2 : ℕ) : ℝ) ^ (-kalmarConstant) := by
        by_contra hne_d
        have hlt := hhas'.summable.tsum_lt_tsum hle (lt_of_le_of_ne (hle d) hne_d)
          hasSum_nat_rpow_neg_kalmarConstant_sub_one.summable
        rw [hhas'.tsum_eq, hasSum_nat_rpow_neg_kalmarConstant_sub_one.tsum_eq] at hlt
        exact lt_irrefl 1 hlt
      rw [hcos_eq d] at hd
      simpa using mul_left_cancel₀ (rpow_pos_of_pos (Nat.cast_pos.2 (by omega) :
        (0 : ℝ) < (d + 2 : ℕ)) (-kalmarConstant)).ne' (hd.trans (mul_one _).symm)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (by simpa using hcos_at 0)
    obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff _).mp (by simpa using hcos_at 1)
    have hk0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, Int.cast_zero, zero_mul] at hk
      exact (mul_eq_zero.mp hk.symm).elim him (Real.log_pos (by norm_num)).ne'
    have h1 : (l : ℝ) * (s.im * Real.log 2) = (k : ℝ) * (s.im * Real.log 3) := by
      rw [← hk, ← hl]; ring
    exact false_of_intCast_mul_log hk0 (mul_left_cancel₀ him
      (show s.im * ((l : ℝ) * Real.log 2) = s.im * ((k : ℝ) * Real.log 3)
        by linear_combination h1))
  · intro hz2; have hmul := ArithmeticFunction.mul_two_sub_riemannZeta_eq_one hre_lt
    rw [hz2, sub_self, zero_mul] at hmul; exact zero_ne_one hmul

/-- The leading constant in Kalmár's asymptotic formula:
`C = -1 / (ρ * (deriv riemannZeta ρ).re)`. -/
noncomputable def kalmarAsympConst : ℝ :=
  -1 / (kalmarConstant * (deriv riemannZeta (kalmarConstant : ℂ)).re)

/-- Unfolded definition of `Real.kalmarAsympConst`. -/
theorem kalmarAsympConst_def :
    kalmarAsympConst =
      -1 / (kalmarConstant * (deriv riemannZeta (kalmarConstant : ℂ)).re) := by rfl

/-- `Real.kalmarAsympConst` is strictly positive. -/
theorem kalmarAsympConst_pos : 0 < kalmarAsympConst :=
  div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg
    (zero_lt_one.trans one_lt_kalmarConstant) deriv_riemannZeta_kalmarConstant_re_lt_zero)

/-- The summatory function of Kalmár's ordered factorization function:
`kalmarSum x = ∑_{1 ≤ n ≤ ⌊x⌋₊} f(n)`. -/
noncomputable def kalmarSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.orderedFactorization n : ℝ)

/-- Unfolded definition of `Real.kalmarSum`. -/
theorem kalmarSum_def (x : ℝ) :
    kalmarSum x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.orderedFactorization n : ℝ) := by rfl

/-- `Real.kalmarSum` vanishes for `x < 1`. -/
@[simp] theorem kalmarSum_of_lt_one {x : ℝ} (hx : x < 1) : kalmarSum x = 0 := by
  simp [kalmarSum, Nat.floor_eq_zero.mpr hx]

/-- Evaluation of `Real.kalmarSum` at natural-number cutoffs. -/
@[simp] theorem kalmarSum_natCast (N : ℕ) :
    kalmarSum (N : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.orderedFactorization n : ℝ) := by
  simp [kalmarSum]

/-- `Real.kalmarSum` is everywhere nonnegative. -/
theorem kalmarSum_nonneg (x : ℝ) : 0 ≤ kalmarSum x :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `Real.kalmarSum` is monotone increasing on `ℝ`. -/
theorem kalmarSum_mono : Monotone kalmarSum := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun _ _ _ ↦ Nat.cast_nonneg _

/-- **Kalmár's Asymptotic Theorem**: `(x ^ ρ)⁻¹ * kalmarSum x → kalmarAsympConst` as `x → ∞`. -/
theorem tendsto_rpow_inv_mul_kalmarSum :
    Tendsto (fun x : ℝ ↦ (x ^ kalmarConstant)⁻¹ * kalmarSum x) atTop (𝓝 kalmarAsympConst) := by
  let ρ : ℂ := (kalmarConstant : ℂ); let h : ℂ → ℂ := fun s ↦ 2 - riemannZeta s
  let q : ℂ → ℂ := fun s ↦ (dslope h ρ s)⁻¹; let G : ℂ → ℂ := dslope q ρ
  let κ : ℝ := -1 / (deriv riemannZeta ρ).re
  have hρ_ne1 : ρ ≠ 1 := fun h1 ↦ by
    have := congrArg Complex.re h1; simp only [ρ, Complex.ofReal_re, Complex.one_re] at this
    linarith [one_lt_kalmarConstant]
  have hdslope_h_ρ_cast : dslope h ρ ρ = ((-(deriv riemannZeta ρ).re : ℝ) : ℂ) := by
    rw [dslope_same, show h = fun s ↦ 2 - riemannZeta s from rfl, deriv_const_sub]
    exact Complex.ext (by simp)
      (by simpa [ρ] using neg_eq_zero.mpr deriv_riemannZeta_kalmarConstant_im_eq_zero)
  have hdslope_h_ne : ∀ s : ℂ, kalmarConstant ≤ s.re → dslope h ρ s ≠ 0 := fun s hs ↦ by
    rcases eq_or_ne s ρ with rfl | hne
    · rw [hdslope_h_ρ_cast]
      exact_mod_cast neg_ne_zero.mpr deriv_riemannZeta_kalmarConstant_re_lt_zero.ne
    · rw [dslope_of_ne h hne, slope_def_field,
        show h s - h ρ = 2 - riemannZeta s by simp [h, ρ, riemannZeta_kalmarConstant]]
      exact div_ne_zero (sub_ne_zero.mpr (riemannZeta_ne_two_of_le_re_ne hs hne).symm)
        (sub_ne_zero.mpr hne)
  have hq_diff : DifferentiableAt ℂ q ρ :=
    ((analyticAt_const.sub (analyticOn_riemannZeta ρ hρ_ne1)).dslope ρ).differentiableAt.inv
      (hdslope_h_ne ρ le_rfl)
  have hq_cont : ContinuousOn q {s : ℂ | kalmarConstant ≤ s.re} := fun s hs ↦ by
    refine (?_ : ContinuousWithinAt (dslope h ρ) {z : ℂ | kalmarConstant ≤ z.re} s).inv₀
      (hdslope_h_ne s hs)
    rcases eq_or_ne s ρ with rfl | hne
    · exact (continuousAt_dslope_same.mpr ((differentiableAt_const (2 : ℂ)).sub
        (differentiableAt_riemannZeta hρ_ne1))).continuousWithinAt
    · rw [continuousWithinAt_dslope_of_ne hne]
      exact ((differentiableAt_const (2 : ℂ)).sub (differentiableAt_riemannZeta fun h1 ↦ by
        have := congrArg Complex.re h1; simp only [Complex.one_re] at this
        linarith [one_lt_kalmarConstant, Set.mem_ofPred_eq.mp hs]
        )).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G {s : ℂ | kalmarConstant ≤ s.re} := fun s hs ↦ by
    rcases eq_or_ne s ρ with rfl | hne
    · exact (continuousAt_dslope_same.mpr hq_diff).continuousWithinAt
    · rw [continuousWithinAt_dslope_of_ne hne]; exact hq_cont s hs
  have hGF : ∀ s : ℂ, kalmarConstant < s.re →
      G s = 1 / (2 - riemannZeta s) - (κ : ℂ) / (s - ρ) := fun s hs ↦ by
    have hne : s ≠ ρ := fun h1 ↦ by
      have := congrArg Complex.re h1; simp only [ρ, Complex.ofReal_re] at this; linarith
    have hq_s : q s = (s - ρ) / (2 - riemannZeta s) := by
      simp only [q, dslope_of_ne h hne, slope_def_field, h, ρ, riemannZeta_kalmarConstant,
        sub_self, sub_zero, inv_div]
    have hq_ρ : q ρ = (κ : ℂ) := by
      simp only [q, hdslope_h_ρ_cast, κ]; push_cast; rw [neg_div, one_div, inv_neg]
    rw [show G s = dslope q ρ s from rfl, dslope_of_ne q hne, slope_def_field, hq_s, hq_ρ,
      div_eq_mul_inv]; field_simp [sub_ne_zero.mpr hne]
  have hmain := TauCeti.LSeries.wienerIkehara_rpow
    (a := fun n ↦ (ArithmeticFunction.orderedFactorization n : ℝ))
    (F := fun s ↦ 1 / (2 - riemannZeta s)) (G := G) (κ := κ)
    (zero_lt_one.trans one_lt_kalmarConstant)
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (fun _ hs ↦ ArithmeticFunction.LSeriesHasSum_orderedFactorization hs) hG_cont hGF
  rwa [show κ / kalmarConstant = kalmarAsympConst by
    rw [kalmarAsympConst_def]; simp only [κ]; ring] at hmain

/-- Ratio form of Kalmár's Asymptotic Theorem:
`kalmarSum x / (kalmarAsympConst * x ^ kalmarConstant) → 1` as `x → ∞`. -/
theorem tendsto_kalmarSum_div_rpow :
    Tendsto (fun x : ℝ ↦ kalmarSum x / (kalmarAsympConst * x ^ kalmarConstant)) atTop (𝓝 1) := by
  have h := (div_self kalmarAsympConst_pos.ne') ▸ tendsto_rpow_inv_mul_kalmarSum.div_const
    kalmarAsympConst
  exact h.congr fun x ↦ by rw [inv_mul_eq_div, div_div, mul_comm (x ^ kalmarConstant) _]

/-- Big-O growth bound from Kalmár's Asymptotic Theorem:
`kalmarSum =O[atTop] fun x ↦ x ^ kalmarConstant`. -/
theorem kalmarSum_isBigO_rpow :
    kalmarSum =O[atTop] fun x : ℝ ↦ x ^ kalmarConstant := by
  have hbdd := tendsto_rpow_inv_mul_kalmarSum.isBigO_one ℝ
  refine ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ kalmarConstant) atTop).mul hbdd).congr'
    ?_ (Filter.Eventually.of_forall fun x ↦ by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [(rpow_pos_of_pos hx _).ne']

end Real
