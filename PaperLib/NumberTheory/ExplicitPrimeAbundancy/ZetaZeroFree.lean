module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.VinogradovExpSums
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.WeylExpSums
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Vinogradov-Type Zero-Free Region for the Riemann Zeta Function

Combines the Weyl/Kusmin–Landau exponential sum bounds (`WeylExpSums`) and the discrete-grid
Vinogradov exponential sum bound (`VinogradovExpSums`) with Euler–Maclaurin summation to establish
a logarithmic upper bound for `riemannZeta` in the Vinogradov strip
`s.re ≥ 1 - (Real.log |s.im|)^(-4/5)`, and then deduces a sub-logarithmic zero-free region via a
Blaschke–Borel–Carathéodory–Landau lemma and the 3-4-1 trigonometric inequality.

## Main Results
* `RiemannZeta.exists_norm_riemannZeta_le_log_vinogradov_strip`: logarithmic upper bound
  `‖riemannZeta s‖ ≤ C * Real.log |s.im|` on `1 - (Real.log |s.im|)^(-4/5) ≤ s.re ≤ 2`.
* `RiemannZeta.exists_vinogradov_zero_free_region`: sub-logarithmic zero-free region
  `1 - c / (Real.log (|s.im| + 3)) ^ α ≤ s.re → riemannZeta s ≠ 0` with `0 < α < 1`.
-/

@[expose] public section

open Complex Real Filter Finset Metric
open scoped Topology ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace RiemannZeta

/-! ### Section 1: Abel Summation, Dyadic Decomposition, and Logarithmic Strip Bound -/

private lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · have hIcc : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hm2 : (1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      rw [max_eq_left hm1] at ih; rw [max_eq_left hm2]
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        rw [← Real.log_div hpos.ne' hpos1.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos hpos1)
        refine (le_of_eq ?_).trans h1; push_cast; field_simp; ring
      linarith

private lemma abel_sum_Icc_eq {N M : ℕ} (hNM : N < M) (a : ℕ → ℝ) (b : ℕ → ℂ) :
    ∑ n ∈ Icc (N + 1) M, (a n : ℂ) * b n =
      (a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n) +
        ∑ n ∈ Ico (N + 1) M,
          ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k + 1) (Icc (N + 1) (N + 1 + k)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hIco : Ico (N + 1) (N + 1 + (k + 1)) =
        insert (N + 1 + k) (Ico (N + 1) (N + 1 + k)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), sum_insert (by simp), hIco, sum_insert (by simp),
      ih (by omega)]
    push_cast; ring

private lemma norm_sum_abel_antitone {N M : ℕ} {a : ℕ → ℝ} {b : ℕ → ℂ} {B : ℝ}
    (hNM : N < M) (haM : 0 ≤ a M)
    (hanti : ∀ n ∈ Ico (N + 1) M, a (n + 1) ≤ a n)
    (hS : ∀ m ∈ Icc (N + 1) M, ‖∑ n ∈ Icc (N + 1) m, b n‖ ≤ B) :
    ‖∑ n ∈ Icc (N + 1) M, (a n : ℂ) * b n‖ ≤ a (N + 1) * B := by
  rw [abel_sum_Icc_eq hNM a b]
  have htele : ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1)) = a (N + 1) - a M := by
    clear haM hanti hS
    obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Ico (N + 1) (N + 1 + (k + 1)) =
          insert (N + 1 + k) (Ico (N + 1) (N + 1 + k)) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, sum_insert (by simp), ih (by omega)]; ring
  calc ‖(a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n) +
          ∑ n ∈ Ico (N + 1) M,
            ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j)‖
      ≤ ‖(a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n)‖ +
          ‖∑ n ∈ Ico (N + 1) M,
            ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j)‖ :=
        norm_add_le _ _
    _ ≤ a M * B + ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1)) * B := by
        gcongr
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg haM]
          exact mul_le_mul_of_nonneg_left (hS M (mem_Icc.mpr ⟨by omega, le_rfl⟩)) haM
        · refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
          have hnn : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (hanti n hn)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            (hS n (mem_Icc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩)) hnn
    _ = (a M + ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1))) * B := by
        rw [← sum_mul]; ring
    _ = a (N + 1) * B := by rw [htele]; ring

private lemma norm_sum_dyadic_le {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) :
    ∀ (k A B : ℕ), 1 ≤ A → B ≤ 2 ^ k * A →
      (∀ N M : ℕ, A ≤ N → N < M → M ≤ 2 * N → M ≤ B →
        ‖∑ n ∈ Icc (N + 1) M, f n‖ ≤ C) →
      ‖∑ n ∈ Icc (A + 1) B, f n‖ ≤ (k : ℝ) * C
  | 0, A, B, _, hB, _ => by
      have hE : Icc (A + 1) B = ∅ := Icc_eq_empty (by simp at hB; omega)
      simp [hE]
  | k + 1, A, B, hA, hB, hblock => by
      by_cases hBA : B ≤ A
      · have hE : Icc (A + 1) B = ∅ := Icc_eq_empty (by omega)
        rw [hE, sum_empty, norm_zero]; positivity
      · by_cases h2A : B ≤ 2 * A
        · have h1 := hblock A B le_rfl (by omega) h2A le_rfl
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ k + 1)
          nlinarith
        · have hsplit : Icc (A + 1) B = Icc (A + 1) (2 * A) ∪ Icc (2 * A + 1) B := by
            ext x; simp only [mem_Icc, mem_union]; omega
          have hdisj : Disjoint (Icc (A + 1) (2 * A)) (Icc (2 * A + 1) B) := by
            rw [disjoint_left]; intro x h1 h2
            have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
          rw [hsplit, sum_union hdisj]
          have h1 : ‖∑ n ∈ Icc (A + 1) (2 * A), f n‖ ≤ C :=
            hblock A (2 * A) le_rfl (by omega) le_rfl (by omega)
          have h2 : ‖∑ n ∈ Icc (2 * A + 1) B, f n‖ ≤ (k : ℝ) * C :=
            norm_sum_dyadic_le hC k (2 * A) B (by omega)
              (by rw [pow_succ'] at hB; linarith)
              (fun N M hN hNM hM2N hMB ↦ hblock N M (by omega) hNM hM2N hMB)
          calc ‖(∑ n ∈ Icc (A + 1) (2 * A), f n) + ∑ n ∈ Icc (2 * A + 1) B, f n‖
              ≤ ‖∑ n ∈ Icc (A + 1) (2 * A), f n‖ +
                  ‖∑ n ∈ Icc (2 * A + 1) B, f n‖ :=
                norm_add_le _ _
            _ ≤ C + (k : ℝ) * C := add_le_add h1 h2
            _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring

private lemma cpow_neg_split {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (s.im : ℂ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : -s = (-s.re : ℂ) + (-(I * (s.im : ℂ))) := by
    apply Complex.ext <;> simp
  rw [hre, Complex.cpow_add _ _ hne, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow hn0.le, Complex.ofReal_neg]

private lemma norm_sum_cpow_neg_dyadic_le {t T_v : ℝ} {s : ℂ} {N M : ℕ}
    (ht_ge : 32 ≤ t) (ht_v : T_v ≤ t) (hs_im : s.im = t)
    (hs_lo : 1 - (Real.log t) ^ (-(4 / 5 : ℝ)) ≤ s.re)
    (hL20 : (20 : ℝ) ^ (5 / 4 : ℝ) ≤ Real.log t)
    (h1L : 1 + Real.log t ≤ t ^ (1 / 20 : ℝ))
    (hN_lo : Real.exp ((Real.log t) ^ (4 / 5 : ℝ)) ≤ N) (hN_hi : (N : ℝ) ≤ 2 * t ^ 2)
    (hNM : N < M) (hM2N : M ≤ 2 * N)
    (hvino : ∀ (t' : ℝ) (N' M' : ℕ), T_v ≤ t' →
      Real.exp ((Real.log t') ^ (4 / 5 : ℝ)) ≤ (N' : ℝ) →
      (N' : ℝ) ≤ t' ^ (3 / 5 : ℝ) → N' < M' → M' ≤ 2 * N' →
      ‖∑ n ∈ Icc (N' + 1) M', (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        4 * (N' : ℝ) ^ (1 - (Real.log t') ^ (-(4 / 5 : ℝ)))) :
    ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ 48 := by
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hL45_ge : (20 : ℝ) ≤ (Real.log t) ^ (4 / 5 : ℝ) := by
    calc (20 : ℝ) = ((20 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (Real.log t) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hL20 (by norm_num)
  have h1mσ_le : 1 - s.re ≤ 1 / 20 := by
    have h1 : (Real.log t) ^ (-(4 / 5 : ℝ)) ≤ 1 / 20 := by
      rw [Real.rpow_neg hL_pos.le, one_div]; exact inv_anti₀ (by norm_num) hL45_ge
    linarith
  have hσ_pos : 0 < s.re := by linarith
  have hN1 : (1 : ℝ) ≤ N := (Real.one_le_exp (by positivity)).trans hN_lo
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hNpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _)
      (Real.rpow_le_rpow hNpos.le (by exact_mod_cast (by omega : N ≤ N + 1)) hσ_pos.le)
  have hrew : ∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s) =
      ∑ n ∈ Icc (N + 1) M,
        (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) := by
    refine sum_congr rfl fun n hn ↦ ?_
    rw [cpow_neg_split (by have := (mem_Icc.mp hn).1; omega), hs_im]
  rw [hrew]
  have habel : ∀ B : ℝ, 0 ≤ B →
      (∀ m ∈ Icc (N + 1) M,
        ‖∑ n ∈ Icc (N + 1) m, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤ B) →
      ‖∑ n ∈ Icc (N + 1) M,
        (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
        (N : ℝ) ^ (-s.re) * B := fun B hB hS ↦ by
    have h1 := norm_sum_abel_antitone (a := fun n ↦ (n : ℝ) ^ (-s.re))
      (b := fun n ↦ (n : ℂ) ^ (-(I * (t : ℂ)))) hNM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (mem_Ico.mp hn).1; omega)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
          (Real.rpow_le_rpow hn_pos.le (by push_cast; linarith) hσ_pos.le)) hS
    exact h1.trans (mul_le_mul_of_nonneg_right hN1_le hB)
  by_cases h1 : (N : ℝ) ≤ t ^ (3 / 5 : ℝ)
  · refine (habel (4 * (N : ℝ) ^ (1 - (Real.log t) ^ (-(4 / 5 : ℝ)))) (by positivity)
      fun m hm ↦ hvino t N m ht_v hN_lo h1 (mem_Icc.mp hm).1
        ((mem_Icc.mp hm).2.trans hM2N)).trans ?_
    calc (N : ℝ) ^ (-s.re) * (4 * (N : ℝ) ^ (1 - (Real.log t) ^ (-(4 / 5 : ℝ))))
        = 4 * ((N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 - (Real.log t) ^ (-(4 / 5 : ℝ)))) := by ring
      _ = 4 * (N : ℝ) ^ (1 - (Real.log t) ^ (-(4 / 5 : ℝ)) - s.re) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ 4 * (N : ℝ) ^ (0 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
            (by norm_num)
      _ ≤ 48 := by norm_num
  · push Not at h1
    by_cases h2 : (N : ℝ) ≤ t
    · refine (habel (25 * (N : ℝ) * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) (by positivity)
        fun m hm ↦ norm_sum_cpow_neg_I_le_medium_large ht_ge h1.le h2 (mem_Icc.mp hm).1
          ((mem_Icc.mp hm).2.trans hM2N)).trans ?_
      have hN1s : (N : ℝ) ^ (1 - s.re) ≤ t ^ (1 / 20 : ℝ) :=
        calc (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 h1mσ_le
          _ ≤ t ^ (1 / 20 : ℝ) := Real.rpow_le_rpow hNpos.le h2 (by norm_num)
      calc (N : ℝ) ^ (-s.re) * (25 * (N : ℝ) * t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t))
          = 25 * ((N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 : ℝ)) *
              (t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) := by rw [Real.rpow_one]; ring
        _ = 25 * (N : ℝ) ^ (1 - s.re) * (t ^ (-(1 / 10 : ℝ)) * (1 + Real.log t)) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 25 * t ^ (1 / 20 : ℝ) * (t ^ (-(1 / 10 : ℝ)) * t ^ (1 / 20 : ℝ)) := by gcongr
        _ = 25 * (t ^ (1 / 20 : ℝ) * t ^ (-(1 / 10 : ℝ)) * t ^ (1 / 20 : ℝ)) := by ring
        _ = 25 * t ^ (0 : ℝ) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
        _ ≤ 48 := by norm_num
    · push Not at h2
      refine (habel (24 * (N : ℝ) / t) (by positivity)
        fun m hm ↦ norm_sum_cpow_neg_I_le_large (by linarith) h2.le
          ((mem_Icc.mp hm).2.trans hM2N)).trans ?_
      have hN1s : (N : ℝ) ^ (1 - s.re) ≤ 2 * t ^ (1 / 10 : ℝ) :=
        calc (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 h1mσ_le
          _ ≤ (2 * t ^ 2) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow hNpos.le hN_hi (by norm_num)
          _ = (2 : ℝ) ^ (1 / 20 : ℝ) * t ^ (1 / 10 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast t 2,
                ← Real.rpow_mul ht_pos.le]; norm_num
          _ ≤ 2 * t ^ (1 / 10 : ℝ) := by
              gcongr
              calc (2 : ℝ) ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                _ = 2 := Real.rpow_one _
      have ht_le : t ^ (1 / 10 : ℝ) ≤ t :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      calc (N : ℝ) ^ (-s.re) * (24 * (N : ℝ) / t)
          = 24 * ((N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 : ℝ)) / t := by rw [Real.rpow_one]; ring
        _ = 24 * (N : ℝ) ^ (1 - s.re) / t := by rw [← Real.rpow_add hNpos]; congr 3; ring
        _ ≤ 24 * (2 * t ^ (1 / 10 : ℝ)) / t := by gcongr
        _ ≤ 24 * (2 * t) / t := by gcongr
        _ = 48 := by field_simp [ht_pos.ne']; ring

private lemma norm_riemannZeta_le_vinogradov_pos {T_v : ℝ} {s' : ℂ}
    (ht_v : T_v ≤ s'.im) (ht100 : 100 ≤ s'.im)
    (hL20 : (20 : ℝ) ^ (5 / 4 : ℝ) ≤ Real.log s'.im)
    (h1L : 1 + Real.log s'.im ≤ s'.im ^ (1 / 20 : ℝ))
    (h4t : 4 * (2 + s'.im) ≤ s'.im ^ (3 / 2 : ℝ))
    (hσ_lo : 1 - (Real.log s'.im) ^ (-(4 / 5 : ℝ)) ≤ s'.re) (hσ_hi : s'.re ≤ 2)
    (hvino : ∀ (t' : ℝ) (N' M' : ℕ), T_v ≤ t' →
      Real.exp ((Real.log t') ^ (4 / 5 : ℝ)) ≤ (N' : ℝ) →
      (N' : ℝ) ≤ t' ^ (3 / 5 : ℝ) → N' < M' → M' ≤ 2 * N' →
      ‖∑ n ∈ Icc (N' + 1) M', (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        4 * (N' : ℝ) ^ (1 - (Real.log t') ^ (-(4 / 5 : ℝ)))) :
    ‖riemannZeta s'‖ ≤ 300 * Real.log s'.im := by
  set t : ℝ := s'.im; set σ : ℝ := s'.re; set L : ℝ := Real.log t
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL45_ge : (20 : ℝ) ≤ L ^ (4 / 5 : ℝ) :=
    calc (20 : ℝ) = ((20 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hL20 (by norm_num)
  have hL_ge20 : 20 ≤ L := by
    have hL1 : 1 ≤ L := by
      by_contra hlt; push Not at hlt
      have : L ^ (4 / 5 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow hL_pos.le hlt.le (by norm_num)).trans_eq (Real.one_rpow _)
      linarith
    have h1 : L ^ (4 / 5 : ℝ) ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    linarith
  have hLm45 : L ^ (-(4 / 5 : ℝ)) ≤ 1 / 20 := by
    rw [Real.rpow_neg hL_pos.le, one_div]; exact inv_anti₀ (by norm_num) hL45_ge
  have h1mσ : 1 - σ ≤ 1 / 20 := by linarith
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by linarith
  set N_tot : ℕ := ⌈t ^ 2⌉₊
  have hN_tot_ge : t ^ 2 ≤ (N_tot : ℝ) := Nat.le_ceil _
  have hN_tot_le : (N_tot : ℝ) ≤ 2 * t ^ 2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 2); nlinarith
  have hN_tot_1 : 1 ≤ N_tot := by
    have : (1 : ℝ) ≤ N_tot := by nlinarith
    exact_mod_cast this
  set N₁ : ℕ := ⌈Real.exp (L ^ (4 / 5 : ℝ))⌉₊
  have hN₁_ge : Real.exp (L ^ (4 / 5 : ℝ)) ≤ (N₁ : ℝ) := Nat.le_ceil _
  have hN₁_le : (N₁ : ℝ) ≤ 2 * Real.exp (L ^ (4 / 5 : ℝ)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (L ^ (4 / 5 : ℝ))).le
    have h2 : (1 : ℝ) ≤ Real.exp (L ^ (4 / 5 : ℝ)) := Real.one_le_exp (by positivity)
    linarith
  have hN₁_1 : 1 ≤ N₁ := by
    have : (1 : ℝ) ≤ N₁ := (Real.one_le_exp (by positivity)).trans hN₁_ge
    exact_mod_cast this
  have hN₁_le_tot : N₁ ≤ N_tot := by
    have h1 : 2 * Real.exp (L ^ (4 / 5 : ℝ)) ≤ t ^ 2 := by
      have hL45_le : L ^ (4 / 5 : ℝ) ≤ L :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      calc 2 * Real.exp (L ^ (4 / 5 : ℝ)) ≤ 2 * Real.exp L := by gcongr
        _ = 2 * t := by rw [Real.exp_log ht_pos]
        _ ≤ t ^ 2 := by nlinarith
    have : (N₁ : ℝ) ≤ (N_tot : ℝ) := hN₁_le.trans (h1.trans hN_tot_ge)
    exact_mod_cast this
  have hem : ‖riemannZeta s' - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s')‖ ≤ 10 := by
    have h1 := norm_riemannZeta_sub_sum_le hN_tot_1 (by linarith : 0 < s'.re) (by linarith)
    rw [abs_of_pos ht_pos] at h1
    have ht1 : (N_tot : ℝ) ^ (1 - σ) / t ≤ 2 := by
      have hp : (N_tot : ℝ) ^ (1 - σ) ≤ 2 * t :=
        calc (N_tot : ℝ) ^ (1 - σ) ≤ (N_tot : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
          _ ≤ (2 * t ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hN_tot_le (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * t := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast t 2,
                ← Real.rpow_mul ht_pos.le]; norm_num
          _ ≤ 2 * t := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one _)
      exact (div_le_iff₀ ht_pos).mpr (by linarith)
    have ht2 : ‖s'‖ / σ * (N_tot : ℝ) ^ (-σ) ≤ 8 := by
      have hs_norm : ‖s'‖ ≤ 2 + t := by
        calc ‖s'‖ ≤ |s'.re| + |s'.im| := Complex.norm_le_abs_re_add_abs_im s'
          _ = σ + t := by rw [abs_of_pos (by linarith), abs_of_pos ht_pos]
          _ ≤ 2 + t := by linarith
      have hNpow : (N_tot : ℝ) ^ (-σ) ≤ t ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg ht_pos.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) ?_
        calc t ^ (3 / 2 : ℝ) = (t ^ 2) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_num
          _ ≤ (N_tot : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hN_tot_ge (by norm_num)
          _ ≤ (N_tot : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by nlinarith) hσ_ge
      calc ‖s'‖ / σ * (N_tot : ℝ) ^ (-σ)
          ≤ (2 + t) / (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by gcongr; linarith
        _ = (2 * (2 + t)) * (t ^ (3 / 2 : ℝ))⁻¹ := by rw [Real.rpow_neg ht_pos.le]; ring
        _ ≤ t ^ (3 / 2 : ℝ) * (t ^ (3 / 2 : ℝ))⁻¹ := by gcongr; linarith
        _ ≤ 8 := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos ht_pos _).ne']; norm_num
    linarith
  have hinit : ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖ ≤ 16 * L := by
    have hterm : ∀ n ∈ Icc 1 N₁, ‖(n : ℂ) ^ (-s')‖ ≤ 6 / (n : ℝ) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      have h1 : (n : ℝ) ^ (1 - σ) ≤ 6 := by
        have h1mσ_le : 1 - σ ≤ L ^ (-(4 / 5 : ℝ)) := by linarith
        have hn_le : (n : ℝ) ≤ 2 * Real.exp (L ^ (4 / 5 : ℝ)) :=
          (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hN₁_le
        calc (n : ℝ) ^ (1 - σ)
            ≤ (n : ℝ) ^ (L ^ (-(4 / 5 : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) h1mσ_le
          _ ≤ (2 * Real.exp (L ^ (4 / 5 : ℝ))) ^ (L ^ (-(4 / 5 : ℝ))) :=
              Real.rpow_le_rpow hn_pos.le hn_le (by positivity)
          _ = (2 : ℝ) ^ (L ^ (-(4 / 5 : ℝ))) *
                (Real.exp (L ^ (4 / 5 : ℝ))) ^ (L ^ (-(4 / 5 : ℝ))) :=
              Real.mul_rpow (by norm_num) (Real.exp_pos _).le
          _ ≤ 2 * Real.exp 1 := by
              gcongr
              · exact (Real.rpow_le_rpow_of_exponent_le one_le_two
                  (by linarith : L ^ (-(4 / 5 : ℝ)) ≤ 1)).trans_eq (Real.rpow_one _)
              · rw [← Real.exp_mul, ← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
          _ ≤ 6 := by linarith [Real.exp_one_lt_d9]
      calc (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) / (n : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ 6 / (n : ℝ) := by gcongr
    have hlogN₁ : Real.log (max (N₁ : ℝ) 1) ≤ L + 1 := by
      rw [max_eq_left (Nat.one_le_cast.mpr hN₁_1)]
      have hL45_le : L ^ (4 / 5 : ℝ) ≤ L :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      calc Real.log (N₁ : ℝ) ≤ Real.log (2 * Real.exp (L ^ (4 / 5 : ℝ))) :=
            Real.log_le_log (by positivity) hN₁_le
        _ = Real.log 2 + L ^ (4 / 5 : ℝ) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 1 + L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = L + 1 := by ring
    calc ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖
        ≤ ∑ n ∈ Icc 1 N₁, ‖(n : ℂ) ^ (-s')‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 N₁, 6 / (n : ℝ) := sum_le_sum hterm
      _ = 6 * ∑ n ∈ Icc 1 N₁, (1 / (n : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun n _ ↦ by ring
      _ ≤ 6 * (1 + Real.log (max (N₁ : ℝ) 1)) := by
          gcongr; exact sum_inv_Icc_le_one_add_log N₁
      _ ≤ 6 * (2 + L) := by linarith
      _ ≤ 16 * L := by linarith
  have hdyad : ‖∑ n ∈ Icc (N₁ + 1) N_tot, (n : ℂ) ^ (-s')‖ ≤ 260 * L := by
    set k : ℕ := ⌈4 * L + 2⌉₊
    have hk_le : (k : ℝ) ≤ 4 * L + 3 := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L + 2); linarith
    have hN_tot_pow : N_tot ≤ 2 ^ k * N₁ := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hk_ge : 4 * L + 2 ≤ (k : ℝ) := Nat.le_ceil _
      have h2k : 2 * t ^ 2 ≤ (2 : ℝ) ^ k := by
        have h1 : Real.log (2 * t ^ 2) ≤ (k : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          have hlog2_le : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast; nlinarith
        calc 2 * t ^ 2 = Real.exp (Real.log (2 * t ^ 2)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
          _ = (2 : ℝ) ^ k := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      have hcast : (N_tot : ℝ) ≤ ((2 ^ k * N₁ : ℕ) : ℝ) := by
        push_cast; nlinarith [show (1 : ℝ) ≤ N₁ by exact_mod_cast hN₁_1]
      exact_mod_cast hcast
    have hd := norm_sum_dyadic_le (f := fun n ↦ (n : ℂ) ^ (-s'))
      (by norm_num : (0 : ℝ) ≤ 48)
      k N₁ N_tot hN₁_1 hN_tot_pow fun N M hN hNM hM2N hMB ↦
        norm_sum_cpow_neg_dyadic_le (by linarith) ht_v rfl hσ_lo hL20 h1L
          (hN₁_ge.trans (Nat.cast_le.mpr hN))
          ((Nat.cast_le.mpr (hNM.le.trans hMB)).trans hN_tot_le) hNM hM2N hvino
    linarith
  have hsplit : ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s') =
      (∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')) +
        ∑ n ∈ Icc (N₁ + 1) N_tot, (n : ℂ) ^ (-s') := by
    have hU : Icc 1 N_tot = Icc 1 N₁ ∪ Icc (N₁ + 1) N_tot := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hD : Disjoint (Icc 1 N₁) (Icc (N₁ + 1) N_tot) := by
      rw [disjoint_left]; intro x h1 h2; have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
    rw [hU, sum_union hD]
  have htri : ‖riemannZeta s'‖ ≤
      ‖riemannZeta s' - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s')‖ +
        ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖ +
        ‖∑ n ∈ Icc (N₁ + 1) N_tot, (n : ℂ) ^ (-s')‖ := by
    have h1 := norm_add_le (riemannZeta s' - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s'))
      (∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s'))
    rw [sub_add_cancel] at h1
    have h2 : ‖∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s')‖ ≤
        ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖ +
          ‖∑ n ∈ Icc (N₁ + 1) N_tot, (n : ℂ) ^ (-s')‖ := by
      rw [hsplit]; exact norm_add_le _ _
    linarith
  linarith

/-- Logarithmic upper bound for `riemannZeta s` in the Vinogradov strip
`1 - (Real.log |s.im|)^(-4/5) ≤ s.re ≤ 2` for sufficiently large `|s.im|`. -/
theorem exists_norm_riemannZeta_le_log_vinogradov_strip :
    ∃ T₀ : ℝ, 32 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      T₀ ≤ |s.im| → 1 - (Real.log |s.im|) ^ (-(4 / 5 : ℝ)) ≤ s.re → s.re ≤ 2 →
      ‖riemannZeta s‖ ≤ C * Real.log |s.im| := by
  obtain ⟨T_v, hTv, hvino⟩ := exists_norm_sum_cpow_neg_I_le_vinogradov
  have hev : ∀ᶠ t : ℝ in atTop,
      max T_v 100 ≤ t ∧
      (20 : ℝ) ^ (5 / 4 : ℝ) ≤ Real.log t ∧
      1 + Real.log t ≤ t ^ (1 / 20 : ℝ) ∧
      4 * (2 + t) ≤ t ^ (3 / 2 : ℝ) := by
    have hlog_o : ∀ᶠ t : ℝ in atTop, Real.log t ≤ t ^ (1 / 20 : ℝ) / 2 := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
      filter_upwards [ho.bound (show (0 : ℝ) < 1 / 2 by norm_num),
        eventually_ge_atTop (1 : ℝ)] with t ht ht1
      rw [Real.norm_of_nonneg (Real.log_nonneg ht1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht; linarith
    have h1_o : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ t ^ (1 / 20 : ℝ) / 2 := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_ge_atTop
        2] with t ht; linarith
    have h4_o : ∀ᶠ t : ℝ in atTop, (8 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop
        8] with t ht; exact ht
    filter_upwards [eventually_ge_atTop (max T_v 100),
      Real.tendsto_log_atTop.eventually_ge_atTop ((20 : ℝ) ^ (5 / 4 : ℝ)),
      hlog_o, h1_o, h4_o] with t ht hL hlo h1o h4o
    refine ⟨ht, hL, by linarith, ?_⟩
    have ht100 : 100 ≤ t := (le_max_right T_v 100).trans ht
    have ht_pos : 0 < t := by linarith
    calc 4 * (2 + t) ≤ 8 * t := by linarith
      _ ≤ t ^ (1 / 2 : ℝ) * t := mul_le_mul_of_nonneg_right h4o ht_pos.le
      _ = t ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add_one ht_pos.ne']; norm_num
  rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  have hT₀_32 : 32 ≤ T₀ := by
    have := (le_max_right T_v 100).trans (hT₀ T₀ le_rfl).1; linarith
  refine ⟨T₀, hT₀_32, 300, by norm_num, fun s hs_im hs_lo hs_hi ↦ ?_⟩
  have hpos : ∀ s' : ℂ, T₀ ≤ s'.im →
      1 - (Real.log s'.im) ^ (-(4 / 5 : ℝ)) ≤ s'.re → s'.re ≤ 2 →
      ‖riemannZeta s'‖ ≤ 300 * Real.log s'.im := fun s' ht_T₀ hσ_lo hσ_hi ↦ by
    rcases hT₀ s'.im ht_T₀ with ⟨ht_max, hL20, h1L, h4t⟩
    exact norm_riemannZeta_le_vinogradov_pos ((le_max_left T_v 100).trans ht_max)
      ((le_max_right T_v 100).trans ht_max) hL20 h1L h4t hσ_lo hσ_hi hvino
  rcases le_or_gt 0 s.im with h | h
  · rw [abs_of_nonneg h] at hs_im hs_lo ⊢; exact hpos s hs_im hs_lo hs_hi
  · have habs : |s.im| = -s.im := abs_of_neg h
    rw [habs] at hs_im hs_lo ⊢
    have hc := hpos (conj s) (by simpa using hs_im) (by simpa using hs_lo) (by simpa using hs_hi)
    simpa only [riemannZeta_conj, norm_conj, conj_im] using hc

/-! ### Section 2: Inverse Zeta, Pole Bound, 3-4-1 Inequality, and Blaschke–Landau Lemma -/

private lemma inv_norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  let fμ : ℕ → ℂ := fun n ↦ ((μ n : ℤ) : ℂ)
  have hmul : riemannZeta s * LSeries fμ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]; exact LSeries_one_mul_Lseries_moebius hs
  have hinv : (riemannZeta s)⁻¹ = LSeries fμ s :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  have hsumm_μ : Summable (LSeries.term fμ s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hsumm_re : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s.re) := by
    simpa only [one_div] using Real.summable_nat_rpow_inv.mpr hs
  have hterm_le : ∀ n : ℕ, ‖LSeries.term fμ s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ s.re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      have hμ : ‖fμ n‖ ≤ 1 := by
        dsimp only [fμ]; rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      exact div_le_div_of_nonneg_right hμ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hre_ne : (s.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hre_eq : ∑' n : ℕ, ((1 : ℝ) / (n : ℝ) ^ s.re) = (riemannZeta (s.re : ℂ)).re := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Complex.zero_cpow hre_ne, Real.zero_rpow (by linarith : s.re ≠ 0)]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    · have h1 := (LSeriesSummable_one_iff (s := (s.re : ℂ))).mpr (by simpa using hs)
      refine h1.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, Complex.zero_cpow hre_ne]
      · simp [LSeries.term_of_ne_zero hn]
  calc ‖LSeries fμ s‖ ≤ ∑' n : ℕ, ‖LSeries.term fμ s n‖ :=
        norm_tsum_le_tsum_norm hsumm_μ.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s.re := hsumm_μ.norm.tsum_le_tsum hterm_le hsumm_re
    _ = (riemannZeta (s.re : ℂ)).re := hre_eq
    _ ≤ ‖riemannZeta (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ 1 + 1 / (s.re - 1) := by
        simpa using norm_riemannZeta_le_one_add_inv (s := (s.re : ℂ)) (by simpa using hs)

private lemma exists_neg_re_logDeriv_real_le :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀ := by
  obtain ⟨C, hC, hpf⟩ := exists_norm_logDeriv_riemannZeta_sub_sum_le
  refine ⟨max 1 (C * Real.log 2), le_max_left _ _, fun σ hσ1 hσ2 ↦ ?_⟩
  have hmem : (σ : ℂ) ∈ closedBall ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : (σ : ℂ) - ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hne1 : (σ : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hζne : riemannZeta (σ : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simpa using hσ1.le)
  have hbd := hpf 0 (σ : ℂ) hmem hne1 hζne
  simp only [abs_zero, zero_add] at hbd
  set S := zetaZerosInClosedBall ((2 : ℂ) + ((0 : ℝ) : ℂ) * I) 4
  have hsum_nn : 0 ≤ (∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) / ((σ : ℂ) - ρ)).re := by
    rw [Complex.re_sum]
    refine sum_nonneg fun ρ hρ ↦ ?_
    have hρ0 : riemannZeta₁ ρ = 0 := (mem_zetaZerosInClosedBall.mp hρ).2
    have hρ_re : ρ.re < 1 := by
      rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hρ0 with h | h
      · linarith
      · linarith [h.2]
    have hsub_re : 0 < ((σ : ℂ) - ρ).re := by simp; linarith
    have hre : ((zetaZeroOrder ρ : ℂ) / ((σ : ℂ) - ρ)).re =
        (zetaZeroOrder ρ : ℝ) * (((σ : ℂ) - ρ).re / ‖(σ : ℂ) - ρ‖ ^ 2) := by
      rw [div_eq_mul_inv, Complex.inv_def, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
    rw [hre]; positivity
  have hre_le : -(logDeriv riemannZeta (σ : ℂ) + ((σ : ℂ) - 1)⁻¹ -
      ∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) / ((σ : ℂ) - ρ)).re ≤ C * Real.log 2 :=
    (neg_re _ ▸ Complex.re_le_norm _).trans (by rw [norm_neg]; exact hbd)
  have hinv_re : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show ((σ : ℂ) - 1)⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, one_div]
  simp only [sub_re, add_re, hinv_re] at hre_le
  linarith [le_max_right (1 : ℝ) (C * Real.log 2)]

private lemma three_four_one_logDeriv_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(logDeriv riemannZeta (σ : ℂ)).re) +
        4 * (-(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) +
        (-(logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re) := by
  let fΛ : ℕ → ℂ := fun n ↦ (Λ n : ℂ)
  have hterm_re : ∀ (y : ℝ) (n : ℕ),
      (LSeries.term fΛ ((σ : ℂ) + (y : ℂ) * I) n).re =
        if n = 0 then 0 else (Λ n : ℝ) * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n) := by
    intro y n
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte]
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv,
        ← Complex.cpow_neg, cpow_neg_split (Nat.pos_of_ne_zero hn) s]
      have hre_s : s.re = σ := by simp [s]
      have him_s : s.im = y := by simp [s]
      rw [hre_s, him_s]
      have hcexp : (n : ℂ) ^ (-(I * (y : ℂ))) =
          Complex.exp ((-(y * Real.log n) : ℝ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hn_pos.le]; congr 1; push_cast; ring
      dsimp only [fΛ]
      rw [hcexp, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hrep : ∀ y : ℝ,
      -(logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)).re =
        ∑' n : ℕ, if n = 0 then 0 else
          (Λ n : ℝ) * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n) := fun y ↦ by
    set s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hs : 1 < s.re := by simpa [s] using hσ
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have heq : -(logDeriv riemannZeta s) = LSeries fΛ s := by
      rw [hL, logDeriv_apply]; ring
    rw [show -(logDeriv riemannZeta s).re = (-(logDeriv riemannZeta s)).re by simp, heq]
    have hsumm : Summable (LSeries.term fΛ s) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    rw [LSeries, Complex.re_tsum hsumm]
    exact tsum_congr (hterm_re y)
  have hsumm_y : ∀ y : ℝ, Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n)) := by
    intro y
    have hs : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simpa using hσ
    exact (Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)).congr
      (hterm_re y)
  have h0 := hrep 0
  rw [ofReal_zero, zero_mul, add_zero] at h0
  rw [h0, hrep t, hrep (2 * t), ← tsum_mul_left, ← tsum_mul_left,
    ← ((hsumm_y 0).mul_left 3).tsum_add ((hsumm_y t).mul_left 4),
    ← (((hsumm_y 0).mul_left 3).add ((hsumm_y t).mul_left 4)).tsum_add (hsumm_y (2 * t))]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, zero_mul, Real.cos_zero, mul_one]
    have hcos : 3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n) =
        2 * (1 + Real.cos (t * Real.log n)) ^ 2 := by
      rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]; ring
    have hfac : 3 * ((Λ n : ℝ) * (n : ℝ) ^ (-σ)) +
        4 * ((Λ n : ℝ) * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n) =
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) *
          (2 * (1 + Real.cos (t * Real.log n)) ^ 2) := by
      rw [← hcos]; ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by positivity)

private lemma logDeriv_finset_prod_pow {S : Finset ℂ} {f : ℂ → ℂ → ℂ} {m : ℂ → ℕ}
    {z : ℂ}
    (hne : ∀ ρ ∈ S, f ρ z ≠ 0) (hd : ∀ ρ ∈ S, DifferentiableAt ℂ (f ρ) z) :
    logDeriv (fun w ↦ ∏ ρ ∈ S, (f ρ w) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) * logDeriv (f ρ) z := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hfa : (f a z) ^ m a ≠ 0 := pow_ne_zero _ (hne a (mem_cons_self a s))
    have hfs : (∏ ρ ∈ s, (f ρ z) ^ m ρ) ≠ 0 :=
      prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hne ρ (mem_cons_of_mem hρ))
    have hda : DifferentiableAt ℂ (fun w ↦ (f a w) ^ m a) z :=
      (hd a (mem_cons_self a s)).pow _
    have hds : DifferentiableAt ℂ (fun w ↦ ∏ ρ ∈ s, (f ρ w) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ hρ ↦ (hd ρ (mem_cons_of_mem hρ)).pow _
    have hfn : (fun w ↦ ∏ ρ ∈ cons a s has, (f ρ w) ^ m ρ) =
        (fun w ↦ (f a w) ^ m a) * (fun w ↦ ∏ ρ ∈ s, (f ρ w) ^ m ρ) := by
      ext w; simp only [prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs hda hds,
      ih (fun ρ hρ ↦ hne ρ (mem_cons_of_mem hρ)) (fun ρ hρ ↦ hd ρ (mem_cons_of_mem hρ)),
      sum_cons]
    congr 1
    rw [logDeriv_apply, logDeriv_apply]
    have hdp : HasDerivAt (fun w ↦ (f a w) ^ m a)
        ((m a : ℂ) * (f a z) ^ (m a - 1) * deriv (f a) z) z :=
      (hd a (mem_cons_self a s)).hasDerivAt.pow (m a)
    rw [hdp.deriv]
    rcases m a with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ]; field_simp [hne a (mem_cons_self a s)]

private lemma blaschke_factor_sphere_norm {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ sphere s₀ R) :
    ‖((R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀)))‖ = ‖z - ρ‖ := by
  have hw : ‖z - s₀‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hww : (z - s₀) * conj (z - s₀) = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; rfl
  have hconj : conj (z - ρ) = conj (z - s₀) - conj (ρ - s₀) := by
    rw [← map_sub]; congr 1; ring
  have hid : (R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀) = (z - s₀) * conj (z - ρ) := by
    rw [← hww, hconj]; ring
  rw [hid, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, hw, Complex.norm_conj, inv_mul_cancel_left₀ hR.ne']

private lemma meromorphicOrderAt_prod_sub_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]; rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      ((Differentiable.fun_finsetProd fun ρ _ ↦
        (differentiable_id.sub_const ρ).pow (m ρ)).analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza; simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq,
            hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]; rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza; simp [has]
    · simp only [mem_cons, hza, false_or, ↓reduceIte, zero_add]

/-- Blaschke–Borel–Carathéodory–Landau lemma: bounds `-Re(ζ'/ζ(s₀))` plus the positive
Blaschke-weighted contributions of all zeros in `closedBall s₀ (R / 2)` by `8 * log M / R`. -/
private lemma neg_re_logDeriv_riemannZeta_le_of_ball_bound
    {s₀ : ℂ} {R M : ℝ} (hs₀_re : 1 < s₀.re) (hs₀_im : 3 ≤ s₀.im)
    (hR_pos : 0 < R) (hR_le : R ≤ 1) (hM : 2 ≤ M)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖riemannZeta z / riemannZeta s₀‖ ≤ M) :
    -(logDeriv riemannZeta s₀).re +
      ∑ ρ ∈ zetaZerosInClosedBall s₀ (R / 2),
        (zetaZeroOrder ρ : ℝ) *
          ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) ≤
      8 * Real.log M / R := by
  set S : Finset ℂ := zetaZerosInClosedBall s₀ (R / 2)
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ zetaZeroOrder ρ
  set fD : ℂ → ℂ → ℂ := fun ρ z ↦
    (R : ℂ)⁻¹ * ((R : ℂ) ^ 2 - conj (ρ - s₀) * (z - s₀))
  set D : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (fD ρ z) ^ zetaZeroOrder ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  have hD_diff : Differentiable ℂ D :=
    Differentiable.fun_finsetProd fun ρ _ ↦
      ((differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.sub_const s₀))).const_mul _ |>.pow _
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ riemannZeta₁ z / P z) Set.univ
  have hqm : MeromorphicOn (fun z ↦ riemannZeta₁ z / P z) Set.univ :=
    fun z _ ↦ (analyticAt_riemannZeta₁ z).meromorphicAt.div (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hqord : ∀ z : ℂ, meromorphicOrderAt q z =
      if z ∈ S then 0 else ((zetaZeroOrder z : ℤ) : WithTop ℤ) := fun z ↦ by
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (Set.mem_univ z),
      fun_meromorphicOrderAt_div (analyticAt_riemannZeta₁ z).meromorphicAt
        (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_riemannZeta₁_eq z, meromorphicOrderAt_prod_sub_pow S zetaZeroOrder z]
    split_ifs <;> simp
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦
    (hqnf (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [hqord z]; split_ifs <;> simp
  have hq_diff : Differentiable ℂ q := fun z ↦ (hq_an z).differentiableAt
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  have hprod : ∀ z : ℂ, riemannZeta₁ z = P z * q z := fun z ↦ by
    have hge : riemannZeta₁ =ᶠ[𝓝[≠] z] fun w ↦ P w * q w := by
      have hPne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
        have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
          have : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
            nhdsWithin_le_nhds
              ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
          filter_upwards [this, self_mem_nhdsWithin] with w hw hne hwS
          exact hw ⟨hwS, hne⟩
        filter_upwards [hnot] with w hw using hP_ne_of_notMem w hw
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z), hPne]
        with w hqw hPw
      have hqw' : q w = riemannZeta₁ w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ hPw]
    exact (((analyticAt_riemannZeta₁ z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z)).continuousAt).mp hge).eq_of_nhds
  have hq_ne : ∀ z ∈ closedBall s₀ (R / 2), q z ≠ 0 := fun z hz ↦ by
    refine (hqnf (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hqord z]
    split_ifs with hzS
    · rfl
    · have hnz : riemannZeta₁ z ≠ 0 :=
        fun h0 ↦ hzS (mem_zetaZerosInClosedBall.mpr ⟨hz, h0⟩)
      simp [zetaZeroOrder_eq_zero_iff.mpr hnz]
  -- Define `g z := (z - 1)⁻¹ * D z * q z`, analytic on `closedBall s₀ R`.
  set g : ℂ → ℂ := fun z ↦ (z - 1)⁻¹ * D z * q z
  have hne1_ball : ∀ z ∈ closedBall s₀ R, z ≠ 1 := fun z hz hEq ↦ by
    subst hEq
    have h2 : |0 - s₀.im| ≤ R := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - s₀)
      simpa only [sub_im, one_im] using
        this.trans (by simpa [mem_closedBall, dist_eq_norm] using hz)
    linarith [(abs_le.mp h2).1]
  have hfD_ne : ∀ z ∈ closedBall s₀ R, ∀ ρ ∈ S, fD ρ z ≠ 0 := fun z hz ρ hρ ↦ by
    dsimp only [fD]
    refine mul_ne_zero (inv_ne_zero (by exact_mod_cast hR_pos.ne')) ?_
    have hzR : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hρR : ‖ρ - s₀‖ ≤ R / 2 := by
      simpa only [mem_closedBall, dist_eq_norm] using (mem_zetaZerosInClosedBall.mp hρ).1
    have hlt : ‖conj (ρ - s₀) * (z - s₀)‖ < ‖(R : ℂ) ^ 2‖ := by
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR_pos]
      nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
    intro h0; rw [sub_eq_zero.mp h0] at hlt; exact lt_irrefl _ hlt
  have hD_ne : ∀ z ∈ closedBall s₀ R, D z ≠ 0 := fun z hz ↦
    prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (hfD_ne z hz ρ hρ)
  have hg_diff : DifferentiableOn ℂ g (closedBall s₀ R) := fun z hz ↦ by
    have hsub1 : z - (1 : ℂ) ≠ 0 := sub_ne_zero.mpr (hne1_ball z hz)
    exact (((differentiableAt_id.sub_const (1 : ℂ)).inv hsub1).mul (hD_diff z) |>.mul
      (hq_diff z)).differentiableWithinAt
  have hgp_eq : ∀ z ∈ closedBall s₀ R, g z * P z = riemannZeta z * D z := fun z hz ↦ by
    have hz1 : z ≠ 1 := hne1_ball z hz
    dsimp only [g]
    rw [riemannZeta_eq_inv_sub_mul hz1, hprod z]; ring
  have hs₀_mem : s₀ ∈ closedBall s₀ R := mem_closedBall_self hR_pos.le
  have hs₀_notS : s₀ ∉ S := fun h ↦ by
    have h0 := (mem_zetaZerosInClosedBall.mp h).2
    exact (riemannZeta_ne_zero_of_one_le_re hs₀_re.le)
      ((riemannZeta₁_eq_zero_iff (hne1_ball s₀ hs₀_mem)).mp h0)
  have hPs₀_ne : P s₀ ≠ 0 := hP_ne_of_notMem s₀ hs₀_notS
  have hζs₀_ne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs₀_re.le
  have hgs₀_ne : g s₀ ≠ 0 := by
    have h1 := hgp_eq s₀ hs₀_mem
    intro h0; rw [h0, zero_mul] at h1
    exact mul_ne_zero hζs₀_ne (hD_ne s₀ hs₀_mem) h1.symm
  have hgs₀_ge : ‖riemannZeta s₀‖ ≤ ‖g s₀‖ := by
    have hP_le_D : ‖P s₀‖ ≤ ‖D s₀‖ := by
      rw [norm_prod, norm_prod]
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have hfD_s₀ : fD ρ s₀ = (R : ℂ) := by
        dsimp only [fD]
        simp [sq, inv_mul_cancel_left₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne')]
      rw [hfD_s₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hρR : ‖s₀ - ρ‖ ≤ R / 2 := by
        rw [norm_sub_rev]
        simpa only [mem_closedBall, dist_eq_norm] using (mem_zetaZerosInClosedBall.mp hρ).1
      linarith
    have h1 := congrArg norm (hgp_eq s₀ hs₀_mem)
    rw [norm_mul (g s₀) (P s₀), norm_mul (riemannZeta s₀) (D s₀)] at h1
    have hPpos : 0 < ‖P s₀‖ := norm_pos_iff.mpr hPs₀_ne
    nlinarith [norm_nonneg (riemannZeta s₀)]
  have hg_sphere : ∀ z ∈ sphere s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz ↦ by
    have hz_cl : z ∈ closedBall s₀ R := sphere_subset_closedBall hz
    have hz_notS : z ∉ S := fun h ↦ by
      have h1 : ‖z - s₀‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hz
      have h2 : ‖z - s₀‖ ≤ R / 2 := by
        simpa only [mem_closedBall, dist_eq_norm] using (mem_zetaZerosInClosedBall.mp h).1
      linarith
    have hPz_ne : P z ≠ 0 := hP_ne_of_notMem z hz_notS
    have hPD_eq : ‖D z‖ = ‖P z‖ := by
      rw [norm_prod, norm_prod]
      refine prod_congr rfl fun ρ _ ↦ ?_
      rw [norm_pow, norm_pow, blaschke_factor_sphere_norm hR_pos hz]
    have hgz_eq : ‖g z‖ = ‖riemannZeta z‖ := by
      have h1 := congrArg norm (hgp_eq z hz_cl)
      rw [norm_mul (g z) (P z), norm_mul (riemannZeta z) (D z), hPD_eq] at h1
      exact mul_right_cancel₀ (norm_pos_iff.mpr hPz_ne).ne' h1
    rw [hgz_eq]
    have hbd := hbound z hz_cl
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hζs₀_ne)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hgs₀_ge (by linarith))
  have hg_ball : ∀ z ∈ closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz ↦ by
    have hdiffcl : DiffContOnCl ℂ g (ball s₀ R) :=
      ⟨hg_diff.mono ball_subset_closedBall,
        hg_diff.continuousOn.mono (by rw [closure_ball s₀ hR_pos.ne'])⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffcl
      (fun w hw ↦ hg_sphere w (frontier_ball_subset_sphere hw))
      (by rwa [closure_ball s₀ hR_pos.ne'])
  have hg_ne_half : ∀ z ∈ ball s₀ (R / 2), g z ≠ 0 := fun z hz ↦ by
    have hz_cl : z ∈ closedBall s₀ (R / 2) := ball_subset_closedBall hz
    have hz_R : z ∈ closedBall s₀ R :=
      closedBall_subset_closedBall (by linarith) hz_cl
    dsimp only [g]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (hne1_ball z hz_R)))
      (hD_ne z hz_R)) (hq_ne z hz_cl)
  -- Obtain holomorphic logarithm `L` of `g` on `ball s₀ (R / 2)` and apply Borel–Carathéodory.
  have hsc : IsSimplyConnected (ball s₀ (R / 2)) := by
    have : ContractibleSpace (ball s₀ (R / 2)) := Metric.contractibleSpace_ball (by positivity)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (hg_diff.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    (by rintro ⟨z, hz, hz0⟩; exact hg_ne_half z hz hz0)
  set L₀ : ℂ → ℂ := fun w ↦ L (s₀ + w) - L s₀
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 (R / 2)) := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcomp : DifferentiableAt ℂ (fun u ↦ L (s₀ + u)) w :=
      ((hLd (s₀ + w) hsw).differentiableAt (isOpen_ball.mem_nhds hsw)).comp w
        (differentiableAt_id.const_add s₀)
    exact (hcomp.sub_const (L s₀)).differentiableWithinAt
  have hL₀_zero : L₀ 0 = 0 := by simp [L₀]
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hLeq' : ∀ z ∈ ball s₀ (R / 2), Complex.exp (L z) = g z := hLeq
  have hL₀_re : Set.MapsTo L₀ (ball 0 (R / 2)) {z | z.re ≤ Real.log M} := fun w hw ↦ by
    have hsw : s₀ + w ∈ ball s₀ (R / 2) := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hsw_R : s₀ + w ∈ closedBall s₀ R :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hsw)
    have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
    have hexp_eq : Complex.exp (L₀ w) = g (s₀ + w) / g s₀ := by
      dsimp only [L₀]; rw [Complex.exp_sub, hLeq' _ hsw, hLeq' _ hs₀_half]
    have hnorm_exp : Real.exp (L₀ w).re = ‖g (s₀ + w)‖ / ‖g s₀‖ := by
      rw [← Complex.norm_exp, hexp_eq, norm_div]
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    exact Real.log_le_log (div_pos (norm_pos_iff.mpr (hg_ne_half _ hsw))
      (norm_pos_iff.mpr hgs₀_ne))
      ((div_le_iff₀ (norm_pos_iff.mpr hgs₀_ne)).mpr (hg_ball _ hsw_R))
  have hL₀_sphere : ∀ w ∈ sphere (0 : ℂ) (R / 4), ‖L₀ w‖ ≤ 2 * Real.log M := by
    intro w hw
    have hwn : ‖w‖ = R / 4 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hw_ball : w ∈ ball (0 : ℂ) (R / 2) := by rw [mem_ball, dist_zero_right, hwn]; linarith
    have hbc := Complex.borelCaratheodory_zero hlogM_pos hL₀_diff hL₀_re (by positivity)
      hw_ball hL₀_zero
    rw [hwn] at hbc
    exact hbc.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hdiffcl_L₀ : DiffContOnCl ℂ L₀ (ball 0 (R / 4)) := by
    have hsub : closedBall (0 : ℂ) (R / 4) ⊆ ball (0 : ℂ) (R / 2) :=
      closedBall_subset_ball (by linarith)
    exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub),
      hL₀_diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) (by positivity)]; exact hsub)⟩
  have hderiv_bd : ‖deriv L₀ 0‖ ≤ 8 * Real.log M / R :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiffcl_L₀
      hL₀_sphere).trans_eq (by field_simp [hR_pos.ne']; ring)
  -- Identify `deriv L₀ 0 = logDeriv g s₀` via `g * P = ζ * D`.
  have hs₀_half : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by positivity)
  have hderiv_L₀ : deriv L₀ 0 = logDeriv g s₀ := by
    have h1 : HasDerivAt L (deriv L s₀) s₀ :=
      ((hLd s₀ hs₀_half).differentiableAt (isOpen_ball.mem_nhds hs₀_half)).hasDerivAt
    have h1' : HasDerivAt L (deriv L (s₀ + 0)) (s₀ + 0) := by simpa only [add_zero] using h1
    have h2 : HasDerivAt (fun w : ℂ ↦ s₀ + w) 1 0 := (hasDerivAt_id 0).const_add s₀
    have h3 : HasDerivAt L₀ (deriv L (s₀ + 0) * 1) 0 := (h1'.comp 0 h2).sub_const (L s₀)
    rw [h3.deriv, add_zero, mul_one]
    exact TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs₀_half
  have hlogDeriv_g : logDeriv g s₀ =
      logDeriv riemannZeta s₀ -
        ∑ ρ ∈ S,
          (zetaZeroOrder ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
    have hgp_nhds : (fun z ↦ g z * P z) =ᶠ[𝓝 s₀] (fun z ↦ riemannZeta z * D z) := by
      filter_upwards [closedBall_mem_nhds s₀ hR_pos] with z hz using hgp_eq z hz
    have hld_eq :
        logDeriv (fun z ↦ g z * P z) s₀ = logDeriv (fun z ↦ riemannZeta z * D z) s₀ := by
      rw [logDeriv_apply, logDeriv_apply, hgp_nhds.deriv_eq, hgp_nhds.eq_of_nhds]
    have hg_at : DifferentiableAt ℂ g s₀ :=
      (hg_diff.mono ball_subset_closedBall s₀ (mem_ball_self hR_pos)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hR_pos))
    have hζ_at : DifferentiableAt ℂ riemannZeta s₀ :=
      differentiableAt_riemannZeta (hne1_ball s₀ hs₀_mem)
    rw [show (fun z ↦ g z * P z) = g * P from rfl,
      show (fun z ↦ riemannZeta z * D z) = riemannZeta * D from rfl,
      logDeriv_mul s₀ hgs₀_ne hPs₀_ne hg_at (hP_diff s₀),
      logDeriv_mul s₀ hζs₀_ne (hD_ne s₀ hs₀_mem) hζ_at (hD_diff s₀)] at hld_eq
    have hld_P : logDeriv P s₀ = ∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) * (s₀ - ρ)⁻¹ := by
      have h1 := logDeriv_finset_prod_pow (S := S) (f := fun ρ w ↦ w - ρ) (m := zetaZeroOrder)
        (z := s₀) (fun ρ hρ ↦ sub_ne_zero.mpr fun h ↦ hs₀_notS (h ▸ hρ))
        (fun ρ _ ↦ differentiableAt_id.sub_const ρ)
      refine h1.trans (sum_congr rfl fun ρ _ ↦ ?_)
      have hd1 : HasDerivAt (fun w : ℂ ↦ w - ρ) 1 s₀ := (hasDerivAt_id s₀).sub_const ρ
      rw [logDeriv_apply, hd1.deriv, one_div]
    have hld_D : logDeriv D s₀ =
        ∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) * (conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
      have h1 := logDeriv_finset_prod_pow (S := S) (f := fD) (m := zetaZeroOrder) (z := s₀)
        (fun ρ hρ ↦ hfD_ne s₀ hs₀_mem ρ hρ)
        (fun ρ _ ↦ (((differentiableAt_const _).sub
          ((differentiableAt_const _).mul (differentiableAt_id.sub_const s₀))).const_mul _))
      refine h1.trans (sum_congr rfl fun ρ _ ↦ ?_)
      have hhd : HasDerivAt (fD ρ) ((R : ℂ)⁻¹ * (-conj (ρ - s₀))) s₀ := by
        have hsub : HasDerivAt (fun w : ℂ ↦ w - s₀) 1 s₀ :=
          (hasDerivAt_id s₀).sub_const s₀
        have hmul :
            HasDerivAt (fun w : ℂ ↦ conj (ρ - s₀) * (w - s₀)) (conj (ρ - s₀)) s₀ := by
          simpa only [mul_one] using hsub.const_mul (conj (ρ - s₀))
        have hdiff : HasDerivAt (fun w : ℂ ↦ (R : ℂ) ^ 2 - conj (ρ - s₀) * (w - s₀))
            (-conj (ρ - s₀)) s₀ := hmul.const_sub ((R : ℂ) ^ 2)
        exact hdiff.const_mul (R : ℂ)⁻¹
      have hfD_s₀ : fD ρ s₀ = (R : ℂ) := by
        dsimp only [fD]
        simp [sq, inv_mul_cancel_left₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne')]
      rw [logDeriv_apply, hhd.deriv, hfD_s₀, show -conj (ρ - s₀) = conj (s₀ - ρ) by
        rw [← map_neg, neg_sub]]
      congr 1; field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hR_pos.ne']
    rw [hld_P, hld_D] at hld_eq
    have hsub_sum : (∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) * (s₀ - ρ)⁻¹) -
        (∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) * (conj (s₀ - ρ) / (R : ℂ) ^ 2)) =
        ∑ ρ ∈ S,
          (zetaZeroOrder ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun ρ _ ↦ by ring
    linear_combination hld_eq - hsub_sum
  have hre_neg : -(logDeriv g s₀).re ≤ 8 * Real.log M / R := by
    calc -(logDeriv g s₀).re = (-deriv L₀ 0).re := by rw [hderiv_L₀, neg_re]
      _ ≤ ‖-deriv L₀ 0‖ := Complex.re_le_norm _
      _ = ‖deriv L₀ 0‖ := norm_neg _
      _ ≤ 8 * Real.log M / R := hderiv_bd
  have hre_sum :
      (∑ ρ ∈ S,
        (zetaZeroOrder ρ : ℂ) * ((s₀ - ρ)⁻¹ - conj (s₀ - ρ) / (R : ℂ) ^ 2)).re =
      ∑ ρ ∈ S, (zetaZeroOrder ρ : ℝ) *
        ((s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 - (s₀.re - ρ.re) / R ^ 2) := by
    rw [Complex.re_sum]; refine sum_congr rfl fun ρ _ ↦ ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, sub_re]
    congr 1
    have h1 : ((s₀ - ρ)⁻¹).re = (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 := by
      rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, sub_re, div_eq_mul_inv]
    have h2 : (conj (s₀ - ρ) / (R : ℂ) ^ 2).re = (s₀.re - ρ.re) / R ^ 2 := by
      rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.conj_re, sub_re, div_eq_mul_inv, mul_comm]
    rw [h1, h2]
  rw [hlogDeriv_g, sub_re, hre_sum] at hre_neg
  linarith

/-- Finite-box zero-free margin: for any height `T`, there exists `0 < δ ≤ 1/2` such that
`riemannZeta s ≠ 0` whenever `|s.im| ≤ T` and `1 - δ ≤ s.re`. -/
private lemma exists_zero_free_on_box (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s : ℂ, |s.im| ≤ T → 1 - δ ≤ s.re → riemannZeta s ≠ 0 := by
  set S : Finset ℂ := zetaZerosInBox 0 T
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨1 / 2, by norm_num, le_rfl, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 h0
    · have hmem : s ∈ S := mem_zetaZerosInBox.mpr ⟨h0, by linarith, by linarith, him⟩
      rw [hE] at hmem; exact Finset.notMem_empty s hmem
  · set M : Finset ℝ := S.image (fun ρ ↦ 1 - ρ.re)
    have hMne : M.Nonempty := hne.image _
    set m : ℝ := M.min' hMne
    have hm_pos : 0 < m := by
      rcases mem_image.mp (M.min'_mem hMne) with ⟨ρ, hρ, hEq⟩
      have hlt := (re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ).2; linarith
    refine ⟨min (1 / 2) (m / 2), by positivity, min_le_left _ _, fun s him hre h0 ↦ ?_⟩
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 h0
    · have hmem : s ∈ S := mem_zetaZerosInBox.mpr
        ⟨h0, by linarith [min_le_left (1 / 2 : ℝ) (m / 2)], by linarith, him⟩
      have hm_le : m ≤ 1 - s.re := M.min'_le _ (mem_image.mpr ⟨s, hmem, rfl⟩)
      linarith [min_le_right (1 / 2 : ℝ) (m / 2)]

private lemma ball_ratio_bound {T₀ C_ζ' γ : ℝ} (hT₀ : 32 ≤ T₀)
    (hγ_T₀ : T₀ + 1 ≤ γ) (hγ_100 : 100 ≤ γ)
    (hstrip : ∀ s : ℂ, T₀ ≤ |s.im| → 1 - (Real.log |s.im|) ^ (-(4 / 5 : ℝ)) ≤ s.re →
      s.re ≤ 2 → ‖riemannZeta s‖ ≤ C_ζ' * Real.log |s.im|)
    {R η : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 4) (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hR_eq : R = (1 / 2 : ℝ) * (Real.log (3 * γ)) ^ (-(4 / 5 : ℝ)))
    (hη_eq : η = (1 / 6400 : ℝ) * (Real.log (3 * γ)) ^ (-(9 / 10 : ℝ)))
    {t₀ : ℝ} (ht₀_lo : γ ≤ t₀) (ht₀_hi : t₀ ≤ 2 * γ)
    {z : ℂ} (hz : z ∈ closedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) R) :
    ‖riemannZeta z / riemannZeta (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I)‖ ≤
      12800 * max 1 C_ζ' * (Real.log (3 * γ)) ^ (19 / 10 : ℝ) := by
  set C_ζ : ℝ := max 1 C_ζ'
  set L : ℝ := Real.log (3 * γ)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I
  have hdist : ‖z - s₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hre_d : |z.re - (1 + η)| ≤ R := by
    have := Complex.abs_re_le_norm (z - s₀)
    simpa only [s₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using this.trans hdist
  have him_d : |z.im - t₀| ≤ R := by
    have := Complex.abs_im_le_norm (z - s₀)
    simpa only [s₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using this.trans hdist
  have hzim_lo : T₀ ≤ z.im := by linarith [(abs_le.mp him_d).1]
  have hzim_hi : z.im ≤ 3 * γ := by linarith [(abs_le.mp him_d).2]
  have hz_im_abs : |z.im| = z.im := abs_of_pos (by linarith)
  have hlog_z_le : Real.log |z.im| ≤ L := by
    rw [hz_im_abs]; exact Real.log_le_log (by linarith) hzim_hi
  have hz_re_lo : 1 - (Real.log |z.im|) ^ (-(4 / 5 : ℝ)) ≤ z.re := by
    have hlog_z_pos : 0 < Real.log |z.im| := by rw [hz_im_abs]; exact Real.log_pos (by linarith)
    have h1 : L ^ (-(4 / 5 : ℝ)) ≤ (Real.log |z.im|) ^ (-(4 / 5 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le, Real.rpow_neg hlog_z_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_z_pos _)
        (Real.rpow_le_rpow hlog_z_pos.le hlog_z_le (by norm_num))
    have h2 : R ≤ L ^ (-(4 / 5 : ℝ)) := by
      rw [hR_eq]; linarith [Real.rpow_pos_of_pos hL_pos (-(4 / 5 : ℝ))]
    linarith [(abs_le.mp hre_d).1]
  have hz_re_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_d).2]
  have hζz : ‖riemannZeta z‖ ≤ C_ζ * L :=
    (hstrip z (by rwa [hz_im_abs]) hz_re_lo hz_re_hi).trans
      (mul_le_mul (le_max_right 1 C_ζ') hlog_z_le
        (Real.log_nonneg (by rw [hz_im_abs]; linarith)) (by positivity))
  have hζs₀_inv : ‖(riemannZeta s₀)⁻¹‖ ≤ 2 / η := by
    have h1 := inv_norm_riemannZeta_le (s := s₀) (by simp [s₀]; linarith)
    have hs₀_re : s₀.re - 1 = η := by simp [s₀]
    rw [hs₀_re] at h1
    have h2 : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).mpr (by linarith)
    have h3 : (2 : ℝ) / η = 1 / η + 1 / η := by ring
    linarith
  rw [div_eq_mul_inv, norm_mul]
  calc ‖riemannZeta z‖ * ‖(riemannZeta s₀)⁻¹‖ ≤ (C_ζ * L) * (2 / η) :=
        mul_le_mul hζz hζs₀_inv (norm_nonneg _) (by positivity)
    _ = 12800 * C_ζ * L ^ (19 / 10 : ℝ) := by
        rw [hη_eq, Real.rpow_neg hL_pos.le, show (19 / 10 : ℝ) = 1 + 9 / 10 by norm_num,
          Real.rpow_add hL_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hL_pos (9 / 10 : ℝ)).ne']; ring

private lemma blaschke_term_nonneg {η R t₀ : ℝ} (hη : 0 < η) (hR : 0 < R) {r : ℂ}
    (hr : r ∈ zetaZerosInClosedBall (((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) (R / 2)) :
    0 ≤ (zetaZeroOrder r : ℝ) *
      ((1 + η - r.re) / ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ ^ 2 -
        (1 + η - r.re) / R ^ 2) := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have hr0 := (mem_zetaZerosInClosedBall.mp hr).2
  have hr_re : r.re < 1 := by
    rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hr0 with h | h
    · linarith
    · linarith [h.2]
  have hr_dist : ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ ≤ R / 2 := by
    rw [norm_sub_rev]
    simpa only [mem_closedBall, dist_eq_norm] using (mem_zetaZerosInClosedBall.mp hr).1
  have hne0 : 0 < ‖(((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r‖ := by
    rw [norm_pos_iff]; intro hEq
    have := congrArg Complex.re (sub_eq_zero.mp hEq); simp at this; linarith
  rw [sub_nonneg]
  exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hne0)
    (by nlinarith [norm_nonneg ((((1 + η : ℝ) : ℂ) + (t₀ : ℂ) * I) - r)])

private lemma zero_free_large_im {T₀ C_ζ' C₀ : ℝ} (hT₀ : 32 ≤ T₀)
    (hstrip : ∀ s : ℂ, T₀ ≤ |s.im| → 1 - (Real.log |s.im|) ^ (-(4 / 5 : ℝ)) ≤ s.re →
      s.re ≤ 2 → ‖riemannZeta s‖ ≤ C_ζ' * Real.log |s.im|)
    (hpole : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀)
    {ρ : ℂ} (hγ_T₀ : T₀ + 1 ≤ ρ.im) (hγ_100 : 100 ≤ ρ.im) (hβ_lt : ρ.re < 1)
    (hβ_lo : 1 - (1 / 166400 : ℝ) / (Real.log (ρ.im + 3)) ^ (9 / 10 : ℝ) ≤ ρ.re)
    (hR_le : (1 / 2 : ℝ) * (Real.log (3 * ρ.im)) ^ (-(4 / 5 : ℝ)) ≤ 1 / 4)
    (hη_le : (1 / 6400 : ℝ) * (Real.log (3 * ρ.im)) ^ (-(9 / 10 : ℝ)) ≤
      (1 / 16 : ℝ) * (Real.log (3 * ρ.im)) ^ (-(4 / 5 : ℝ)))
    (hkey : 3 * C₀ + 80 * (Real.log (12800 * max 1 C_ζ') +
      (19 / 10 : ℝ) * Real.log (Real.log (3 * ρ.im))) *
      (Real.log (3 * ρ.im)) ^ (4 / 5 : ℝ) ≤
      1600 * (Real.log (3 * ρ.im)) ^ (9 / 10 : ℝ)) :
    riemannZeta ρ ≠ 0 := by
  intro hζρ
  set C_ζ : ℝ := max 1 C_ζ'
  have hC_ζ1 : 1 ≤ C_ζ := le_max_left _ _
  set β : ℝ := ρ.re; set γ : ℝ := ρ.im; set L : ℝ := Real.log (3 * γ)
  have hL_ge : 1 ≤ L := by
    have : Real.exp 1 ≤ 3 * γ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (3 * γ) := Real.log_le_log (Real.exp_pos 1) this
  have hL_pos : 0 < L := by linarith
  set R : ℝ := (1 / 2 : ℝ) * L ^ (-(4 / 5 : ℝ))
  set η : ℝ := (1 / 6400 : ℝ) * L ^ (-(9 / 10 : ℝ))
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le_R : η ≤ R / 8 := by
    have : R / 8 = (1 / 16 : ℝ) * L ^ (-(4 / 5 : ℝ)) := by dsimp only [R]; ring
    rw [this]; exact hη_le
  have hη_half : η ≤ 1 / 2 := by linarith
  set M : ℝ := 12800 * C_ζ * L ^ (19 / 10 : ℝ)
  have hM_ge2 : 2 ≤ M := by
    have : (1 : ℝ) ≤ L ^ (19 / 10 : ℝ) := Real.one_le_rpow hL_ge (by norm_num)
    dsimp only [M]; nlinarith
  have hlogM_div : 40 * Real.log M / R =
      80 * (Real.log (12800 * C_ζ) + (19 / 10 : ℝ) * Real.log L) * L ^ (4 / 5 : ℝ) := by
    have h1 : Real.log M = Real.log (12800 * C_ζ) + (19 / 10 : ℝ) * Real.log L := by
      dsimp only [M]
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL_pos _).ne',
        Real.log_rpow hL_pos]
    rw [h1]; dsimp only [R]; rw [Real.rpow_neg hL_pos.le]; field_simp; ring
  have h1_4η : 1 / (4 * η) = 1600 * L ^ (9 / 10 : ℝ) := by
    dsimp only [η]; rw [Real.rpow_neg hL_pos.le]; field_simp; ring
  have hkey' : 3 * C₀ + 40 * Real.log M / R ≤ 1 / (4 * η) := by
    rw [hlogM_div, h1_4η]; exact hkey
  have h1mβ_le : 1 - β ≤ (1 / 13 : ℝ) * η := by
    have hlog3γ : L ≤ 2 * Real.log (γ + 3) := by
      have hsq : 3 * γ ≤ (γ + 3) ^ 2 := by nlinarith
      calc L = Real.log (3 * γ) := rfl
        _ ≤ Real.log ((γ + 3) ^ 2) := Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (γ + 3) := by rw [Real.log_pow]; norm_num
    have hpow : L ^ (9 / 10 : ℝ) ≤ 2 * (Real.log (γ + 3)) ^ (9 / 10 : ℝ) := by
      calc L ^ (9 / 10 : ℝ) ≤ (2 * Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow hL_pos.le hlog3γ (by norm_num)
        _ = (2 : ℝ) ^ (9 / 10 : ℝ) * (Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
            Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))
        _ ≤ 2 * (Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two
                (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
              (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hη_ge :
        (1 / 166400 : ℝ) / (Real.log (γ + 3)) ^ (9 / 10 : ℝ) ≤ (1 / 13 : ℝ) * η := by
      dsimp only [η]; rw [Real.rpow_neg hL_pos.le]
      have hpos' : 0 < (Real.log (γ + 3)) ^ (9 / 10 : ℝ) :=
        Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
      rw [show (1 / 13 : ℝ) * ((1 / 6400 : ℝ) * (L ^ (9 / 10 : ℝ))⁻¹) =
          (1 / 83200 : ℝ) / L ^ (9 / 10 : ℝ) by ring,
        div_le_div_iff₀ hpos' (Real.rpow_pos_of_pos hL_pos _)]
      linarith
    linarith
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (γ : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * I
  have hs₁_re : s₁.re = 1 + η := by simp [s₁]
  have hs₁_im : s₁.im = γ := by simp [s₁]
  have hs₂_re : s₂.re = 1 + η := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hbd1 := neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₁)
    (by linarith) (by linarith) hR_pos (by linarith) hM_ge2
    (fun z hz ↦ ball_ratio_bound hT₀ hγ_T₀ hγ_100 hstrip hR_pos hR_le hη_pos hη_half
      rfl rfl le_rfl (by linarith) hz)
  have hbd2 := neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₂)
    (by linarith) (by linarith) hR_pos (by linarith) hM_ge2
    (fun z hz ↦ ball_ratio_bound hT₀ hγ_T₀ hγ_100 hstrip hR_pos hR_le hη_pos hη_half
      rfl rfl (by linarith) le_rfl hz)
  have hs₁_sub : s₁ - ρ = ((1 + η - β : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₁, β, γ]
  have hdist_ρ : ‖s₁ - ρ‖ = 1 + η - β := by
    rw [hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hη_pos, hβ_lt])]
  have hρ_ne1 : ρ ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hρ_mem : ρ ∈ zetaZerosInClosedBall s₁ (R / 2) := by
    refine mem_zetaZerosInClosedBall.mpr ⟨?_, (riemannZeta₁_eq_zero_iff hρ_ne1).mpr hζρ⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist_ρ]
    linarith only [h1mβ_le, hη_le_R, hη_pos]
  have hterm_ρ : 15 / (16 * (1 + η - β)) ≤
      (zetaZeroOrder ρ : ℝ) *
        ((1 + η - ρ.re) / ‖s₁ - ρ‖ ^ 2 - (1 + η - ρ.re) / R ^ 2) := by
    have hord : (1 : ℝ) ≤ zetaZeroOrder ρ := by
      exact_mod_cast zetaZeroOrder_pos_of_eq_zero hζρ hρ_ne1
    rw [hdist_ρ]
    have hx_pos : 0 < 1 + η - β := by linarith only [hη_pos, hβ_lt]
    have hx_le : 1 + η - β ≤ R / 4 := by linarith only [h1mβ_le, hη_le_R, hη_pos]
    have h1 : 15 / (16 * (1 + η - β)) ≤
        (1 + η - β) / (1 + η - β) ^ 2 - (1 + η - β) / R ^ 2 := by
      have hsq : 16 * (1 + η - β) ^ 2 ≤ R ^ 2 := by nlinarith
      have hdiv : (1 + η - β) / R ^ 2 ≤ 1 / (16 * (1 + η - β)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by linarith only [hx_pos])]; linarith
      have hsimp : (1 + η - β) / (1 + η - β) ^ 2 = 1 / (1 + η - β) := by
        rw [sq]; field_simp [hx_pos.ne']
      rw [hsimp]
      have hdiff : 1 / (1 + η - β) - 1 / (16 * (1 + η - β)) = 15 / (16 * (1 + η - β)) := by
        field_simp [hx_pos.ne']; ring
      linarith only [hdiv, hdiff]
    exact h1.trans (le_mul_of_one_le_left
      ((div_nonneg (by norm_num) (by linarith only [hx_pos])).trans h1) hord)
  have hsingle : 15 / (16 * (1 + η - β)) ≤
      ∑ r ∈ zetaZerosInClosedBall s₁ (R / 2),
        (zetaZeroOrder r : ℝ) *
          ((1 + η - r.re) / ‖s₁ - r‖ ^ 2 - (1 + η - r.re) / R ^ 2) :=
    hterm_ρ.trans (single_le_sum (fun r hr ↦ blaschke_term_nonneg hη_pos hR_pos hr) hρ_mem)
  rw [hs₁_re] at hbd1
  rw [hs₂_re] at hbd2
  have h1_bd : -(logDeriv riemannZeta s₁).re ≤
      8 * Real.log M / R - 15 / (16 * (1 + η - β)) := by linarith only [hbd1, hsingle]
  have h2_bd : -(logDeriv riemannZeta s₂).re ≤ 8 * Real.log M / R := by
    have hnn := sum_nonneg fun r hr ↦ blaschke_term_nonneg (t₀ := 2 * γ) hη_pos hR_pos hr
    linarith only [hbd2, hnn]
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using
      hpole (1 + η) (by linarith only [hη_pos]) (by linarith only [hη_half])
  have h341 : 0 ≤ 3 * (-(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re) +
      4 * (-(logDeriv riemannZeta s₁).re) + (-(logDeriv riemannZeta s₂).re) :=
    three_four_one_logDeriv_nonneg (σ := 1 + η) (by linarith only [hη_pos]) γ
  have hcomb : 15 / (4 * (1 + η - β)) ≤ 13 / (4 * η) := by
    have h4 : 4 * (15 / (16 * (1 + η - β))) = 15 / (4 * (1 + η - β)) := by
      have hx : 1 + η - β ≠ 0 := by linarith only [hη_pos, hβ_lt]
      field_simp [hx]; ring
    have h3 : 3 * (1 / η) + 1 / (4 * η) = 13 / (4 * η) := by
      field_simp [hη_pos.ne']; ring
    have h5 : 40 * Real.log M / R = 4 * (8 * Real.log M / R) + 8 * Real.log M / R := by ring
    linarith only [h0_bd, h1_bd, h2_bd, h341, hkey', h4, h3, h5]
  rw [div_le_div_iff₀ (by linarith only [hη_pos, hβ_lt]) (by linarith only [hη_pos])] at hcomb
  linarith only [hcomb, h1mβ_le, hη_pos]

/-- Vinogradov-type sub-logarithmic zero-free region for `riemannZeta`: there exist constants
`c > 0` and `0 < α < 1` such that `riemannZeta s ≠ 0` whenever
`1 - c / (Real.log (|s.im| + 3)) ^ α ≤ s.re`. -/
theorem exists_vinogradov_zero_free_region :
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧
      ∀ s : ℂ, 1 - c / (Real.log (|s.im| + 3)) ^ α ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨T₀, hT₀, C_ζ', hC_ζ', hstrip⟩ := exists_norm_riemannZeta_le_log_vinogradov_strip
  obtain ⟨C₀, hC₀, hpole⟩ := exists_neg_re_logDeriv_real_le
  set C_ζ : ℝ := max 1 C_ζ'
  have hev : ∀ᶠ γ : ℝ in atTop,
      max (T₀ + 1) 100 ≤ γ ∧
      (1 / 2 : ℝ) * (Real.log (3 * γ)) ^ (-(4 / 5 : ℝ)) ≤ 1 / 4 ∧
      (1 / 6400 : ℝ) * (Real.log (3 * γ)) ^ (-(9 / 10 : ℝ)) ≤
        (1 / 16 : ℝ) * (Real.log (3 * γ)) ^ (-(4 / 5 : ℝ)) ∧
      3 * C₀ + 80 * (Real.log (12800 * C_ζ) + (19 / 10 : ℝ) * Real.log (Real.log (3 * γ))) *
        (Real.log (3 * γ)) ^ (4 / 5 : ℝ) ≤
        1600 * (Real.log (3 * γ)) ^ (9 / 10 : ℝ) := by
    have htL : Tendsto (fun γ : ℝ ↦ Real.log (3 * γ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
    have hR_ev : ∀ᶠ L : ℝ in atTop, (1 / 2 : ℝ) * L ^ (-(4 / 5 : ℝ)) ≤ 1 / 4 := by
      filter_upwards [(tendsto_rpow_neg_atTop
        (show (0 : ℝ) < 4 / 5 by norm_num)).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 2)] with L hL; linarith
    have hη_ev : ∀ᶠ L : ℝ in atTop,
        (1 / 6400 : ℝ) * L ^ (-(9 / 10 : ℝ)) ≤ (1 / 16 : ℝ) * L ^ (-(4 / 5 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      have h1 : L ^ (-(9 / 10 : ℝ)) ≤ L ^ (-(4 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      have hnn : 0 ≤ L ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg (by linarith) _
      linarith
    have hmain_ev : ∀ᶠ L : ℝ in atTop,
        3 * C₀ + 80 * (Real.log (12800 * C_ζ) + (19 / 10 : ℝ) * Real.log L) *
          L ^ (4 / 5 : ℝ) ≤ 1600 * L ^ (9 / 10 : ℝ) := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
      filter_upwards [ho.bound (show (0 : ℝ) < 1 by norm_num),
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop
          (max (|Real.log (12800 * C_ζ)| + 1) 1),
        (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop C₀,
        eventually_ge_atTop (1 : ℝ)] with L hLo hL10 hL90 hL1
      have hL_pos : 0 < L := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
        Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _), one_mul] at hLo
      have hconst : Real.log (12800 * C_ζ) ≤ L ^ (1 / 10 : ℝ) :=
        (le_abs_self _).trans (by linarith [le_max_left (|Real.log (12800 * C_ζ)| + 1) 1])
      have hnn10 : 0 ≤ L ^ (1 / 10 : ℝ) := Real.rpow_nonneg hL_pos.le _
      have hsum : Real.log (12800 * C_ζ) + (19 / 10 : ℝ) * Real.log L ≤
          3 * L ^ (1 / 10 : ℝ) := by linarith
      have hmul : 80 * (Real.log (12800 * C_ζ) + (19 / 10 : ℝ) * Real.log L) *
          L ^ (4 / 5 : ℝ) ≤ 240 * L ^ (9 / 10 : ℝ) := by
        calc _ ≤ 80 * (3 * L ^ (1 / 10 : ℝ)) * L ^ (4 / 5 : ℝ) := by gcongr
          _ = 240 * (L ^ (1 / 10 : ℝ) * L ^ (4 / 5 : ℝ)) := by ring
          _ = 240 * L ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      linarith
    filter_upwards [eventually_ge_atTop (max (T₀ + 1) 100),
      htL.eventually hR_ev, htL.eventually hη_ev, htL.eventually hmain_ev]
      with γ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases eventually_atTop.mp hev with ⟨T₁, hT₁⟩
  obtain ⟨δ_box, hδ_pos, _, hbox⟩ := exists_zero_free_on_box T₁
  set c : ℝ := min (1 / 166400 : ℝ) (δ_box * (Real.log 3) ^ (9 / 10 : ℝ))
  have hc_pos : 0 < c := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨c, 9 / 10, hc_pos, by norm_num, by norm_num, fun s hs_re ↦ ?_⟩
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · by_cases hsmall : |s.im| ≤ T₁
    · have hlog3 : Real.log 3 ≤ Real.log (|s.im| + 3) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
      have hpow_ge : (Real.log 3) ^ (9 / 10 : ℝ) ≤ (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) hlog3 (by norm_num)
      have hc_le : c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤ δ_box := by
        have hpos3 : 0 < (Real.log 3) ^ (9 / 10 : ℝ) :=
          Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
        calc c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ)
            ≤ (δ_box * (Real.log 3) ^ (9 / 10 : ℝ)) / (Real.log 3) ^ (9 / 10 : ℝ) :=
              div_le_div₀ (by positivity) (min_le_right _ _) hpos3 hpow_ge
          _ = δ_box := mul_div_cancel_right₀ _ hpos3.ne'
      exact hbox s hsmall (by linarith)
    · push Not at hsmall
      have hpos_im : ∀ ρ : ℂ, T₁ ≤ ρ.im → ρ.re < 1 →
          1 - (1 / 166400 : ℝ) / (Real.log (ρ.im + 3)) ^ (9 / 10 : ℝ) ≤ ρ.re →
          riemannZeta ρ ≠ 0 := fun ρ hγ_ge hβ_lt hβ_lo ↦ by
        rcases hT₁ ρ.im hγ_ge with ⟨hγ_max, hR_le, hη_le, hkey⟩
        exact zero_free_large_im hT₀ hstrip hpole ((le_max_left _ _).trans hγ_max)
          ((le_max_right _ _).trans hγ_max) hβ_lt hβ_lo hR_le hη_le hkey
      have hc_le' : c / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) ≤
          (1 / 166400 : ℝ) / (Real.log (|s.im| + 3)) ^ (9 / 10 : ℝ) :=
        div_le_div_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg s.im])) _)
      rcases le_or_gt 0 s.im with h | h
      · rw [abs_of_nonneg h] at hsmall hs_re hc_le'
        exact hpos_im s hsmall.le (by linarith) (by linarith)
      · have habs : |s.im| = -s.im := abs_of_neg h
        rw [habs] at hsmall hs_re hc_le'
        intro h0
        have h0c : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, h0, map_zero]
        exact hpos_im (conj s) (by simpa using hsmall.le) (by simpa using lt_of_not_ge h1)
          (by simpa using (by linarith :
            1 - (1 / 166400 : ℝ) / (Real.log (-s.im + 3)) ^ (9 / 10 : ℝ) ≤ s.re)) h0c

end RiemannZeta
