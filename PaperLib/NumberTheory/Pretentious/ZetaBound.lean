module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.VinogradovExpSums
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.WeylExpSums
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Sublogarithmic Vertical Bounds and Euler-Product Bridges for Zeta and Dirichlet L-Functions

Reusable analytic bounds for pretentious number theory:

1. A sublogarithmic Vinogradov vertical bound
   $\|\zeta(\sigma + it)\| \le C (\log |t|)^{4/5}$ for $1 \le \sigma \le 2$ and $|t| \ge T_0$,
   combining discrete-grid Vinogradov bounds with geometric dyadic decay, Weyl/Kusmin–Landau
   medium- and large-range bounds, and Euler–Maclaurin summation.
2. A uniform pole bound $\|\zeta(\sigma + it)\| \le K / |t|$ for $1 < \sigma \le 2$ and
   $0 < |t| \le T_0$, via compactness of $(s - 1)\zeta(s)$ around $s = 1$.
3. An unconditional Euler-product prime-sum bridge comparing
   $\log \|L(\psi, 1 + 1/\log x + it)\|$ (and its $\zeta$ specialization) against
   $\sum_{p \le x} \mathrm{Re}(\psi(p) p^{-it}) / p$ up to $O(1)$, plus the Mertens bound
   $\sum_{p \le x} (\log p) / p \le C \log x$.

## Main declarations

- `Pretentious.exists_norm_riemannZeta_le_log_rpow_four_fifths`
- `Pretentious.exists_norm_riemannZeta_le_div_abs_im`
- `Pretentious.exists_abs_sum_primes_re_sub_log_norm_LFunction_le`
- `Pretentious.exists_abs_sum_primes_re_sub_log_norm_riemannZeta_le`
- `Pretentious.exists_sum_primes_log_div_le`
-/

@[expose] public section

open Complex Real Filter Finset Metric
open scoped Topology ComplexConjugate

namespace Pretentious

/-! ### Section 1: Sublogarithmic Vinogradov Vertical Bound on `Re s ∈ [1, 2]` -/

private lemma sum_Icc_split {f : ℕ → ℂ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Icc a c, f n = (∑ n ∈ Icc a b, f n) + ∑ n ∈ Icc (b + 1) c, f n := by
  have hU : Icc a c = Icc a b ∪ Icc (b + 1) c := by
    ext x; simp only [mem_Icc, Finset.mem_union]; omega
  have hD : Disjoint (Icc a b) (Icc (b + 1) c) := by
    rw [disjoint_left]; intro x h1 h2; have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  rw [hU, sum_union hD]

private lemma abel_sum_Icc_eq {N M : ℕ} (hNM : N < M) (a : ℕ → ℝ) (b : ℕ → ℂ) :
    ∑ n ∈ Icc (N + 1) M, (a n : ℂ) * b n =
      (a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n) +
        ∑ n ∈ Ico (N + 1) M, ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j) := by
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
      ih (by omega), show N + 1 + (k + 1) = N + 1 + k + 1 by omega]
    push_cast; ring

private lemma norm_sum_abel_antitone {N M : ℕ} {a : ℕ → ℝ} {b : ℕ → ℂ} {B : ℝ}
    (hNM : N < M) (haM : 0 ≤ a M) (hanti : ∀ n ∈ Ico (N + 1) M, a (n + 1) ≤ a n)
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
      rw [hIco, sum_insert (by simp), ih (by omega), show N + 1 + (k + 1) = N + 1 + k + 1 by omega]
      ring
  calc ‖(a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n) +
          ∑ n ∈ Ico (N + 1) M, ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j)‖
      ≤ ‖(a M : ℂ) * (∑ n ∈ Icc (N + 1) M, b n)‖ +
          ‖∑ n ∈ Ico (N + 1) M, ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Icc (N + 1) n, b j)‖ :=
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
    _ = (a M + ∑ n ∈ Ico (N + 1) M, (a n - a (n + 1))) * B := by rw [← sum_mul]; ring
    _ = a (N + 1) * B := by rw [htele]; ring

private lemma norm_sum_dyadic_le {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) :
    ∀ (k A B : ℕ), 1 ≤ A → B ≤ 2 ^ k * A →
      (∀ N M : ℕ, A ≤ N → N < M → M ≤ 2 * N → M ≤ B → ‖∑ n ∈ Icc (N + 1) M, f n‖ ≤ C) →
      ‖∑ n ∈ Icc (A + 1) B, f n‖ ≤ (k : ℝ) * C
  | 0, A, B, _, hB, _ => by rw [Icc_eq_empty (by simp at hB; omega), sum_empty, norm_zero]; simp
  | k + 1, A, B, hA, hB, hblock => by
      by_cases hBA : B ≤ A
      · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]; positivity
      · by_cases h2A : B ≤ 2 * A
        · have h1 := hblock A B le_rfl (by omega) h2A le_rfl
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          nlinarith
        · rw [sum_Icc_split (by omega : A + 1 ≤ 2 * A) (by omega)]
          have h1 := hblock A (2 * A) le_rfl (by omega) le_rfl (by omega)
          have h2 := norm_sum_dyadic_le hC k (2 * A) B (by omega)
            (by rw [pow_succ'] at hB; linarith)
            (fun N M hN hNM hM2N hMB ↦ hblock N M (by omega) hNM hM2N hMB)
          have h3 := norm_add_le (∑ n ∈ Icc (A + 1) (2 * A), f n) (∑ n ∈ Icc (2 * A + 1) B, f n)
          push_cast; linarith

private lemma norm_sum_dyadic_geom_le {f : ℕ → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ (k A B : ℕ) (C : ℝ), 0 ≤ C → 1 ≤ A → B ≤ 2 ^ k * A →
      (∀ j M : ℕ, 2 ^ j * A < M → M ≤ 2 * (2 ^ j * A) → M ≤ B →
        ‖∑ n ∈ Icc (2 ^ j * A + 1) M, f n‖ ≤ C * r ^ j) →
      ‖∑ n ∈ Icc (A + 1) B, f n‖ ≤ C / (1 - r)
  | 0, A, B, C, hC, _, hB, _ => by
      rw [Icc_eq_empty (by simp at hB; omega), sum_empty, norm_zero]
      exact div_nonneg hC (by linarith)
  | k + 1, A, B, C, hC, hA, hB, hblock => by
      have h1r : 0 < 1 - r := by linarith
      by_cases hBA : B ≤ A
      · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]; exact div_nonneg hC h1r.le
      · by_cases h2A : B ≤ 2 * A
        · have h1 := hblock 0 B (by simpa using (by omega : A < B)) (by simpa using h2A) le_rfl
          simp only [pow_zero, one_mul, mul_one] at h1
          exact h1.trans ((le_div_iff₀ h1r).mpr (by nlinarith))
        · rw [sum_Icc_split (by omega : A + 1 ≤ 2 * A) (by omega)]
          have h1 : ‖∑ n ∈ Icc (A + 1) (2 * A), f n‖ ≤ C := by
            simpa only [pow_zero, one_mul, mul_one] using
              hblock 0 (2 * A) (by simpa using (by omega : A < 2 * A)) (by simp) (by omega)
          have h2 : ‖∑ n ∈ Icc (2 * A + 1) B, f n‖ ≤ (C * r) / (1 - r) :=
            norm_sum_dyadic_geom_le hr0 hr1 k (2 * A) B (C * r) (mul_nonneg hC hr0)
              (by omega) (by rw [pow_succ'] at hB; linarith) fun j M hlt hle hMB ↦ by
                have hpow : 2 ^ j * (2 * A) = 2 ^ (j + 1) * A := by ring
                rw [hpow] at hlt hle ⊢
                exact (hblock (j + 1) M hlt hle hMB).trans_eq (by rw [pow_succ']; ring)
          have h3 := norm_add_le (∑ n ∈ Icc (A + 1) (2 * A), f n) (∑ n ∈ Icc (2 * A + 1) B, f n)
          have hsum : C + (C * r) / (1 - r) = C / (1 - r) := by field_simp [h1r.ne']; ring
          linarith

private lemma cpow_neg_split {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (s.im : ℂ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : -s = (-s.re : ℂ) + (-(I * (s.im : ℂ))) := by apply Complex.ext <;> simp
  rw [hre, Complex.cpow_add _ _ hne, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow hn0.le, Complex.ofReal_neg]

private lemma norm_sum_cpow_neg_abel {s : ℂ} {N M : ℕ} {B : ℝ}
    (hσ : 0 < s.re) (hN : 1 ≤ N) (hNM : N < M) (hB : 0 ≤ B)
    (hS : ∀ m ∈ Icc (N + 1) M, ‖∑ n ∈ Icc (N + 1) m, (n : ℂ) ^ (-(I * (s.im : ℂ)))‖ ≤ B) :
    ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-s.re) * B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hNpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _)
      (Real.rpow_le_rpow hNpos.le (by exact_mod_cast (by omega : N ≤ N + 1)) hσ.le)
  rw [show ∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s) =
      ∑ n ∈ Icc (N + 1) M, (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (s.im : ℂ))) from
    sum_congr rfl fun n hn ↦ cpow_neg_split (by have := (mem_Icc.mp hn).1; omega) s]
  refine (norm_sum_abel_antitone (a := fun n ↦ (n : ℝ) ^ (-s.re))
    (b := fun n ↦ (n : ℂ) ^ (-(I * (s.im : ℂ)))) hNM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (mem_Ico.mp hn).1; omega)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le (by push_cast; linarith) hσ.le)) hS).trans
    (mul_le_mul_of_nonneg_right hN1_le hB)

private lemma norm_sum_cpow_neg_le_of_linear {s : ℂ} {N M : ℕ} {B : ℝ}
    (hσ : 1 ≤ s.re) (hN : 1 ≤ N) (hNM : N < M) (hB : 0 ≤ B)
    (hS : ∀ m ∈ Icc (N + 1) M,
      ‖∑ n ∈ Icc (N + 1) m, (n : ℂ) ^ (-(I * (s.im : ℂ)))‖ ≤ (N : ℝ) * B) :
    ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ B := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1s : (N : ℝ) ^ (-s.re + 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by linarith)).trans_eq
      (Real.rpow_zero _)
  calc ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s)‖
      ≤ (N : ℝ) ^ (-s.re) * ((N : ℝ) * B) :=
        norm_sum_cpow_neg_abel (by linarith) hN hNM (by positivity) hS
    _ = ((N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 : ℝ)) * B := by rw [Real.rpow_one]; ring
    _ = (N : ℝ) ^ (-s.re + 1) * B := by rw [← Real.rpow_add hN_pos]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hN1s hB
    _ = B := one_mul B

private lemma nat_le_two_pow_mul_of_log_le {A B k : ℕ} {X : ℝ} (hA : 1 ≤ A) (hX : 0 < X)
    (hBX : (B : ℝ) ≤ X) (hlog : Real.log X ≤ (k : ℝ) * Real.log 2) : B ≤ 2 ^ k * A := by
  have h2k : X ≤ (2 : ℝ) ^ k := by
    calc X = Real.exp (Real.log X) := (Real.exp_log hX).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = (2 : ℝ) ^ k := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have hcast : (B : ℝ) ≤ ((2 ^ k * A : ℕ) : ℝ) := by
    push_cast; nlinarith [show (1 : ℝ) ≤ A by exact_mod_cast hA]
  exact_mod_cast hcast

private lemma norm_sum_vinogradov_range_le {T_v : ℝ} {s' : ℂ}
    (ht_v : T_v ≤ s'.im) (ht100 : 100 ≤ s'.im) (hL45_ge : 20 ≤ (Real.log s'.im) ^ (4 / 5 : ℝ))
    (hσ_lo : 1 ≤ s'.re)
    (hvino : ∀ (t' : ℝ) (N' M' : ℕ), T_v ≤ t' →
      Real.exp ((Real.log t') ^ (4 / 5 : ℝ)) ≤ (N' : ℝ) →
      (N' : ℝ) ≤ t' ^ (3 / 5 : ℝ) → N' < M' → M' ≤ 2 * N' →
      ‖∑ n ∈ Icc (N' + 1) M', (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        4 * (N' : ℝ) ^ (1 - (Real.log t') ^ (-(4 / 5 : ℝ)))) :
    ‖∑ n ∈ Icc (⌈Real.exp ((Real.log s'.im) ^ (4 / 5 : ℝ))⌉₊ + 1) ⌈s'.im ^ (3 / 5 : ℝ)⌉₊,
      (n : ℂ) ^ (-s')‖ ≤ 16 * (Real.log s'.im) ^ (4 / 5 : ℝ) := by
  set t : ℝ := s'.im; set L : ℝ := Real.log t; set δ : ℝ := L ^ (-(4 / 5 : ℝ))
  set N₁ : ℕ := ⌈Real.exp (L ^ (4 / 5 : ℝ))⌉₊; set N₂ : ℕ := ⌈t ^ (3 / 5 : ℝ)⌉₊
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL_pos _
  have hδ_le : δ ≤ 1 / 20 := by
    rw [show δ = (L ^ (4 / 5 : ℝ))⁻¹ from Real.rpow_neg hL_pos.le _, one_div]
    exact inv_anti₀ (by norm_num) hL45_ge
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hN₁_ge : Real.exp (L ^ (4 / 5 : ℝ)) ≤ (N₁ : ℝ) := Nat.le_ceil _
  have hN₁_1 : 1 ≤ N₁ := by
    have : (1 : ℝ) ≤ N₁ := (Real.one_le_exp (by positivity)).trans hN₁_ge; exact_mod_cast this
  set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_exp : r = Real.exp (-(δ * Real.log 2)) := by
    dsimp only [r]; rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  have hu_pos : 0 < δ * Real.log 2 := mul_pos hδ_pos (by linarith)
  have hr1 : r < 1 := by rw [hr_exp]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : δ * Real.log 2 / 2 ≤ 1 - r := by
    set u : ℝ := δ * Real.log 2
    have hpos : 0 < 1 + u := by linarith
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp u])
    have hdiv : u / 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [hpos.ne']; ring]
      exact div_le_div_of_nonneg_left hu_pos.le hpos (by nlinarith)
    rw [hr_exp]; linarith
  have hgeom := norm_sum_dyadic_geom_le (f := fun n ↦ (n : ℂ) ^ (-s')) (by positivity) hr1
    N₂ N₁ N₂ 4 (by norm_num) hN₁_1
    ((Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_right _ hN₁_1)) fun j M hlt hle hMB ↦ by
      set N : ℕ := 2 ^ j * N₁
      have hN_1 : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos j) hN₁_1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_1
      have hN_lo : Real.exp (L ^ (4 / 5 : ℝ)) ≤ (N : ℝ) :=
        hN₁_ge.trans <| Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))
      have hab := norm_sum_cpow_neg_abel (by linarith) hN_1 hlt
        (by positivity : 0 ≤ 4 * (N : ℝ) ^ (1 - δ)) fun m hm ↦
          hvino t N m ht_v hN_lo (Nat.lt_ceil.mp (hlt.trans_le hMB)).le
            (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hle)
      have hNpow : (N : ℝ) ^ (-s'.re + (1 - δ)) ≤ r ^ j := by
        have hNcast : (N : ℝ) = (2 : ℝ) ^ j * (N₁ : ℝ) := by push_cast [N]; rfl
        have hN₁_pow : (N₁ : ℝ) ^ (-δ) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN₁_1) (by linarith)).trans_eq
            (Real.rpow_zero _)
        calc (N : ℝ) ^ (-s'.re + (1 - δ)) ≤ (N : ℝ) ^ (-δ) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN_1) (by linarith)
          _ = ((2 : ℝ) ^ j) ^ (-δ) * (N₁ : ℝ) ^ (-δ) := by
              rw [hNcast, Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ ((2 : ℝ) ^ j) ^ (-δ) * 1 := by gcongr
          _ = r ^ j := by
              rw [mul_one, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul two_pos.le,
                mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
      calc ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-s')‖
          ≤ (N : ℝ) ^ (-s'.re) * (4 * (N : ℝ) ^ (1 - δ)) := hab
        _ = 4 * (N : ℝ) ^ (-s'.re + (1 - δ)) := by rw [Real.rpow_add hN_pos]; ring
        _ ≤ 4 * r ^ j := by gcongr
  calc ‖∑ n ∈ Icc (N₁ + 1) N₂, (n : ℂ) ^ (-s')‖
      ≤ 4 / (1 - r) := hgeom
    _ ≤ 4 / (δ * Real.log 2 / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1mr
    _ = 8 / (δ * Real.log 2) := by ring
    _ ≤ 8 / (δ * (1 / 2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    _ = 16 * L ^ (4 / 5 : ℝ) := by
        rw [show δ = (L ^ (4 / 5 : ℝ))⁻¹ from Real.rpow_neg hL_pos.le _]; field_simp; ring

private lemma norm_sum_medium_large_range_le {s' : ℂ}
    (ht100 : 100 ≤ s'.im) (hL45 : 45 ≤ Real.log s'.im)
    (hLL : Real.log s'.im * (1 + Real.log s'.im) ≤ s'.im ^ (1 / 10 : ℝ)) (hσ_lo : 1 ≤ s'.re) :
    ‖∑ n ∈ Icc (⌈s'.im ^ (3 / 5 : ℝ)⌉₊ + 1) ⌈s'.im⌉₊, (n : ℂ) ^ (-s')‖ ≤ 100 := by
  set t : ℝ := s'.im; set L : ℝ := Real.log t
  set N₂ : ℕ := ⌈t ^ (3 / 5 : ℝ)⌉₊; set N₃ : ℕ := ⌈t⌉₊; set k₂ : ℕ := ⌈3 * L⌉₊
  have ht_pos : 0 < t := by linarith
  have hN₂_1 : 1 ≤ N₂ := by
    have : (1 : ℝ) ≤ N₂ := (Real.one_le_rpow (by linarith) (by norm_num)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hk₂_le : (k₂ : ℝ) ≤ 4 * L := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)]
  have hN₃_pow : N₃ ≤ 2 ^ k₂ * N₂ :=
    nat_le_two_pow_mul_of_log_le hN₂_1 (by positivity : 0 < 2 * t)
      (by linarith [Nat.ceil_lt_add_one ht_pos.le])
      (by rw [Real.log_mul two_pos.ne' ht_pos.ne']
          nlinarith [Nat.le_ceil (3 * L), Real.log_two_gt_d9, Real.log_two_lt_d9])
  have hd := norm_sum_dyadic_le (f := fun n ↦ (n : ℂ) ^ (-s'))
    (by positivity : 0 ≤ 25 * t ^ (-(1 / 10 : ℝ)) * (1 + L)) k₂ N₂ N₃ hN₂_1 hN₃_pow
    fun N M hN hNM hM2N hMB ↦ norm_sum_cpow_neg_le_of_linear hσ_lo (hN₂_1.trans hN) hNM
      (by positivity) fun m hm ↦ (RiemannZeta.norm_sum_cpow_neg_I_le_medium_large (by linarith)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)) ((Nat.lt_ceil.mp (hNM.trans_le hMB)).le)
        (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hM2N)).trans_eq (by ring)
  calc ‖∑ n ∈ Icc (N₂ + 1) N₃, (n : ℂ) ^ (-s')‖
      ≤ (k₂ : ℝ) * (25 * t ^ (-(1 / 10 : ℝ)) * (1 + L)) := hd
    _ ≤ (4 * L) * (25 * t ^ (-(1 / 10 : ℝ)) * (1 + L)) := by gcongr
    _ = 100 * (L * (1 + L) * t ^ (-(1 / 10 : ℝ))) := by ring
    _ ≤ 100 * (t ^ (1 / 10 : ℝ) * t ^ (-(1 / 10 : ℝ))) := by gcongr
    _ = 100 := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma norm_sum_large_range_le {s' : ℂ}
    (ht100 : 100 ≤ s'.im) (hL45 : 45 ≤ Real.log s'.im) (hσ_lo : 1 ≤ s'.re) :
    ‖∑ n ∈ Icc (⌈s'.im⌉₊ + 1) ⌈s'.im ^ 2⌉₊, (n : ℂ) ^ (-s')‖ ≤ 144 := by
  set t : ℝ := s'.im; set L : ℝ := Real.log t
  set N₃ : ℕ := ⌈t⌉₊; set N_tot : ℕ := ⌈t ^ 2⌉₊; set k₃ : ℕ := ⌈5 * L⌉₊
  have ht_pos : 0 < t := by linarith
  have hN₃_1 : 1 ≤ N₃ := by
    have : (1 : ℝ) ≤ N₃ := (by linarith : (1 : ℝ) ≤ t).trans (Nat.le_ceil _); exact_mod_cast this
  have hk₃_le : (k₃ : ℝ) ≤ 6 * L := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * L)]
  have hN_tot_pow : N_tot ≤ 2 ^ k₃ * N₃ :=
    nat_le_two_pow_mul_of_log_le hN₃_1 (by positivity : 0 < 2 * t ^ 2)
      (by nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 2)])
      (by rw [Real.log_mul two_pos.ne' (by positivity), Real.log_pow]
          push_cast; nlinarith [Nat.le_ceil (5 * L), Real.log_two_gt_d9, Real.log_two_lt_d9])
  have hd := norm_sum_dyadic_le (f := fun n ↦ (n : ℂ) ^ (-s'))
    (by positivity : 0 ≤ 24 / t) k₃ N₃ N_tot hN₃_1 hN_tot_pow
    fun N M hN hNM hM2N _ ↦ norm_sum_cpow_neg_le_of_linear hσ_lo (hN₃_1.trans hN) hNM
      (by positivity) fun m hm ↦ (RiemannZeta.norm_sum_cpow_neg_I_le_large (by linarith)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))
        ((mem_Icc.mp hm).2.trans hM2N)).trans_eq (by ring)
  calc ‖∑ n ∈ Icc (N₃ + 1) N_tot, (n : ℂ) ^ (-s')‖
      ≤ (k₃ : ℝ) * (24 / t) := hd
    _ ≤ (6 * L) * (24 / t) := by gcongr
    _ = 144 * (L / t) := by ring
    _ ≤ 144 * 1 := by
        gcongr; exact (div_le_one ht_pos).mpr (by linarith [Real.log_le_sub_one_of_pos ht_pos])
    _ = 144 := by ring

private lemma norm_riemannZeta_le_log_rpow_four_fifths_pos {T_v : ℝ} {s' : ℂ}
    (ht_v : T_v ≤ s'.im) (ht100 : 100 ≤ s'.im) (hL45 : 45 ≤ Real.log s'.im)
    (hLL : Real.log s'.im * (1 + Real.log s'.im) ≤ s'.im ^ (1 / 10 : ℝ))
    (hσ_lo : 1 ≤ s'.re) (hσ_hi : s'.re ≤ 2)
    (hvino : ∀ (t' : ℝ) (N' M' : ℕ), T_v ≤ t' →
      Real.exp ((Real.log t') ^ (4 / 5 : ℝ)) ≤ (N' : ℝ) →
      (N' : ℝ) ≤ t' ^ (3 / 5 : ℝ) → N' < M' → M' ≤ 2 * N' →
      ‖∑ n ∈ Icc (N' + 1) M', (n : ℂ) ^ (-(I * (t' : ℂ)))‖ ≤
        4 * (N' : ℝ) ^ (1 - (Real.log t') ^ (-(4 / 5 : ℝ)))) :
    ‖riemannZeta s'‖ ≤ 32 * (Real.log s'.im) ^ (4 / 5 : ℝ) := by
  set t : ℝ := s'.im; set σ : ℝ := s'.re; set L : ℝ := Real.log t
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := by linarith
  have hσ_pos : 0 < σ := by linarith
  have hL45_ge : (20 : ℝ) ≤ L ^ (4 / 5 : ℝ) := by
    have hpow : (20 : ℝ) ^ (5 : ℕ) ≤ L ^ (4 : ℕ) :=
      (show (20 : ℝ) ^ (5 : ℕ) ≤ (45 : ℝ) ^ (4 : ℕ) by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hL45 4)
    calc (20 : ℝ) = ((20 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L ^ (4 : ℕ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ = L ^ (4 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hL15_ge : (2 : ℝ) ≤ L ^ (1 / 5 : ℝ) := by
    calc (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  set N₁ : ℕ := ⌈Real.exp (L ^ (4 / 5 : ℝ))⌉₊
  set N₂ : ℕ := ⌈t ^ (3 / 5 : ℝ)⌉₊; set N₃ : ℕ := ⌈t⌉₊; set N_tot : ℕ := ⌈t ^ 2⌉₊
  have hN₁_1 : 1 ≤ N₁ := by
    have : (1 : ℝ) ≤ N₁ := (Real.one_le_exp (by positivity)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hN₁_le_N₂ : N₁ ≤ N₂ := Nat.ceil_mono <| by
    have hprod : L ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    calc Real.exp (L ^ (4 / 5 : ℝ)) ≤ Real.exp ((3 / 5 : ℝ) * L) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = t ^ (3 / 5 : ℝ) := by rw [Real.rpow_def_of_pos ht_pos]; congr 1; ring
  have hN₂_le_N₃ : N₂ ≤ N₃ :=
    Nat.ceil_mono <| (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by norm_num : (3 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hN₃_le_tot : N₃ ≤ N_tot := Nat.ceil_mono (by nlinarith)
  have hN₂_1 : 1 ≤ N₂ := hN₁_1.trans hN₁_le_N₂
  have hN₃_1 : 1 ≤ N₃ := hN₂_1.trans hN₂_le_N₃
  have hN_tot_1 : 1 ≤ N_tot := hN₃_1.trans hN₃_le_tot
  have hem : ‖riemannZeta s' - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s')‖ ≤ 2 := by
    have h1 := RiemannZeta.norm_riemannZeta_sub_sum_le hN_tot_1 hσ_pos (by linarith)
    rw [abs_of_pos ht_pos] at h1
    have hN_tot_ge : t ^ 2 ≤ (N_tot : ℝ) := Nat.le_ceil _
    have ht1 : (N_tot : ℝ) ^ (1 - σ) / t ≤ 1 := (div_le_iff₀ ht_pos).mpr <| by
      linarith [(Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith : 1 - σ ≤ 0)).trans_eq
        (Real.rpow_zero (N_tot : ℝ))]
    have ht2 : ‖s'‖ / σ * (N_tot : ℝ) ^ (-σ) ≤ 1 := by
      have hs_norm : ‖s'‖ ≤ 2 + t := by
        calc ‖s'‖ ≤ |s'.re| + |s'.im| := Complex.norm_le_abs_re_add_abs_im s'
          _ = σ + t := by rw [abs_of_pos hσ_pos, abs_of_pos ht_pos]
          _ ≤ 2 + t := by linarith
      have hNpow : (N_tot : ℝ) ^ (-σ) ≤ (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) <| hN_tot_ge.trans <|
          (Real.rpow_one (N_tot : ℝ)).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hσ_lo)
      calc ‖s'‖ / σ * (N_tot : ℝ) ^ (-σ) ≤ (2 + t) / 1 * (t ^ 2)⁻¹ := by gcongr
        _ = (2 + t) / t ^ 2 := by rw [div_one, div_eq_mul_inv]
        _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hinit : ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖ ≤ 2 * L ^ (4 / 5 : ℝ) := by
    have hterm : ∀ n ∈ Icc 1 N₁, ‖(n : ℂ) ^ (-s')‖ ≤ 1 / (n : ℝ) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re,
        Real.rpow_neg hn_pos.le, one_div]
      exact inv_anti₀ hn_pos <| (Real.rpow_one (n : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) hσ_lo)
    have hharm : ∑ n ∈ Icc 1 N₁, (1 / (n : ℝ)) ≤ 1 + Real.log (N₁ : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
        harmonic_le_one_add_log N₁
    have hlogN₁ : Real.log (N₁ : ℝ) ≤ 1 + L ^ (4 / 5 : ℝ) := by
      have hN₁_le : (N₁ : ℝ) ≤ 2 * Real.exp (L ^ (4 / 5 : ℝ)) := by
        linarith [Nat.ceil_lt_add_one (Real.exp_pos (L ^ (4 / 5 : ℝ))).le,
          Real.one_le_exp (by positivity : (0 : ℝ) ≤ L ^ (4 / 5 : ℝ))]
      calc Real.log (N₁ : ℝ) ≤ Real.log (2 * Real.exp (L ^ (4 / 5 : ℝ))) :=
            Real.log_le_log (by positivity) hN₁_le
        _ = Real.log 2 + L ^ (4 / 5 : ℝ) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 1 + L ^ (4 / 5 : ℝ) := by linarith [Real.log_two_lt_d9]
    calc ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖
        ≤ ∑ n ∈ Icc 1 N₁, ‖(n : ℂ) ^ (-s')‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 N₁, (1 / (n : ℝ)) := sum_le_sum hterm
      _ ≤ 1 + Real.log (N₁ : ℝ) := hharm
      _ ≤ 2 * L ^ (4 / 5 : ℝ) := by linarith
  have hvin : ‖∑ n ∈ Icc (N₁ + 1) N₂, (n : ℂ) ^ (-s')‖ ≤ 16 * L ^ (4 / 5 : ℝ) :=
    norm_sum_vinogradov_range_le ht_v ht100 hL45_ge hσ_lo hvino
  have hmed : ‖∑ n ∈ Icc (N₂ + 1) N₃, (n : ℂ) ^ (-s')‖ ≤ 100 :=
    norm_sum_medium_large_range_le ht100 hL45 hLL hσ_lo
  have hlarge : ‖∑ n ∈ Icc (N₃ + 1) N_tot, (n : ℂ) ^ (-s')‖ ≤ 144 :=
    norm_sum_large_range_le ht100 hL45 hσ_lo
  have hsplit : ‖∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s')‖ ≤
      ‖∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')‖ + ‖∑ n ∈ Icc (N₁ + 1) N₂, (n : ℂ) ^ (-s')‖ +
        ‖∑ n ∈ Icc (N₂ + 1) N₃, (n : ℂ) ^ (-s')‖ +
        ‖∑ n ∈ Icc (N₃ + 1) N_tot, (n : ℂ) ^ (-s')‖ := by
    rw [sum_Icc_split hN₃_1 hN₃_le_tot, sum_Icc_split hN₂_1 hN₂_le_N₃,
      sum_Icc_split hN₁_1 hN₁_le_N₂]
    have h1 := norm_add_le
      (((∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')) + ∑ n ∈ Icc (N₁ + 1) N₂, (n : ℂ) ^ (-s')) +
        ∑ n ∈ Icc (N₂ + 1) N₃, (n : ℂ) ^ (-s')) (∑ n ∈ Icc (N₃ + 1) N_tot, (n : ℂ) ^ (-s'))
    have h2 := norm_add_le
      ((∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')) + ∑ n ∈ Icc (N₁ + 1) N₂, (n : ℂ) ^ (-s'))
      (∑ n ∈ Icc (N₂ + 1) N₃, (n : ℂ) ^ (-s'))
    have h3 := norm_add_le
      (∑ n ∈ Icc 1 N₁, (n : ℂ) ^ (-s')) (∑ n ∈ Icc (N₁ + 1) N₂, (n : ℂ) ^ (-s'))
    linarith
  have h0 := norm_add_le (riemannZeta s' - ∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s'))
    (∑ n ∈ Icc 1 N_tot, (n : ℂ) ^ (-s'))
  rw [sub_add_cancel] at h0
  linarith

/-- Sublogarithmic Vinogradov vertical bound for `riemannZeta`: there exist `T₀ ≥ 32` and `C > 0`
such that `‖riemannZeta s‖ ≤ C * (Real.log |s.im|) ^ (4 / 5 : ℝ)` whenever `T₀ ≤ |s.im|` and
`1 ≤ s.re ≤ 2`. -/
theorem exists_norm_riemannZeta_le_log_rpow_four_fifths :
    ∃ T₀ : ℝ, 32 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      T₀ ≤ |s.im| → 1 ≤ s.re → s.re ≤ 2 →
      ‖riemannZeta s‖ ≤ C * (Real.log |s.im|) ^ (4 / 5 : ℝ) := by
  obtain ⟨T_v, _, hvino⟩ := RiemannZeta.exists_norm_sum_cpow_neg_I_le_vinogradov
  have hev : ∀ᶠ t : ℝ in atTop,
      max T_v 100 ≤ t ∧ 45 ≤ Real.log t ∧ Real.log t * (1 + Real.log t) ≤ t ^ (1 / 10 : ℝ) := by
    have hlog_o : ∀ᶠ t : ℝ in atTop, Real.log t ≤ t ^ (1 / 20 : ℝ) / 2 := by
      have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
      filter_upwards [ho.bound (show (0 : ℝ) < 1 / 2 by norm_num),
        eventually_ge_atTop (1 : ℝ)] with t ht ht1
      rw [Real.norm_of_nonneg (Real.log_nonneg ht1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at ht
      linarith
    have h1_o : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ t ^ (1 / 20 : ℝ) / 2 := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_ge_atTop
        2] with t ht
      linarith
    filter_upwards [eventually_ge_atTop (max T_v 100),
      Real.tendsto_log_atTop.eventually_ge_atTop (45 : ℝ), hlog_o, h1_o] with t ht hL hlo h1o
    have ht_pos : 0 < t := by linarith [(le_max_right T_v 100).trans ht]
    refine ⟨ht, hL, ?_⟩
    calc Real.log t * (1 + Real.log t) ≤ t ^ (1 / 20 : ℝ) * t ^ (1 / 20 : ℝ) := by nlinarith
      _ = t ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
  rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  refine ⟨T₀, by linarith [(le_max_right T_v 100).trans (hT₀ T₀ le_rfl).1],
    32, by norm_num, fun s hs_im hs_lo hs_hi ↦ ?_⟩
  have hpos : ∀ s' : ℂ, T₀ ≤ s'.im → 1 ≤ s'.re → s'.re ≤ 2 →
      ‖riemannZeta s'‖ ≤ 32 * (Real.log s'.im) ^ (4 / 5 : ℝ) := fun s' ht_T₀ hσ_lo hσ_hi ↦ by
    rcases hT₀ s'.im ht_T₀ with ⟨ht_max, hL45, hLL⟩
    exact norm_riemannZeta_le_log_rpow_four_fifths_pos ((le_max_left T_v 100).trans ht_max)
      ((le_max_right T_v 100).trans ht_max) hL45 hLL hσ_lo hσ_hi hvino
  rcases le_or_gt 0 s.im with h | h
  · rw [abs_of_nonneg h] at hs_im ⊢; exact hpos s hs_im hs_lo hs_hi
  · rw [abs_of_neg h] at hs_im ⊢
    have hc := hpos (conj s) (by simpa using hs_im) (by simpa using hs_lo) (by simpa using hs_hi)
    simpa only [riemannZeta_conj, norm_conj, conj_im] using hc

/-! ### Section 2: Uniform Pole Bound on `1 < Re s ≤ 2`, `0 < |Im s| ≤ T₀` -/

/-- Uniform pole bound for `riemannZeta` on the bounded strip `1 < s.re ≤ 2`, `0 < |s.im| ≤ T₀`:
there exists `K > 0` depending only on `T₀ > 0` such that `‖riemannZeta s‖ ≤ K / |s.im|`. -/
theorem exists_norm_riemannZeta_le_div_abs_im {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ,
      1 < s.re → s.re ≤ 2 → 0 < |s.im| → |s.im| ≤ T₀ →
      ‖riemannZeta s‖ ≤ K / |s.im| := by
  let f : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro s
    rcases eq_or_ne s 1 with rfl | hs
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
    · refine (show ContinuousAt (fun z : ℂ ↦ (z - 1) * riemannZeta z) s from
        (continuousAt_id.sub continuousAt_const).mul
          (differentiableAt_riemannZeta hs).continuousAt).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz; simp [f, hz]
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (1 : ℂ) (1 + T₀)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  refine ⟨max K₀ T₀, lt_max_of_lt_right hT₀, fun s hre1 hre2 him0 himT ↦ ?_⟩
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hre1
  have hmem : s ∈ closedBall (1 : ℂ) (1 + T₀) := by
    rw [mem_closedBall, Complex.dist_eq]
    calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      _ = |s.re - 1| + |s.im| := by simp
      _ = (s.re - 1) + |s.im| := by rw [abs_of_pos (by linarith)]
      _ ≤ 1 + T₀ := by linarith
  have hbound : ‖(s - 1) * riemannZeta s‖ ≤ max K₀ T₀ := by
    have h1 := hK₀ s hmem
    rw [show f s = (s - 1) * riemannZeta s from Function.update_of_ne hs1 _ _] at h1
    exact h1.trans (le_max_left _ _)
  have him_le : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
  rw [le_div_iff₀ him0]
  calc ‖riemannZeta s‖ * |s.im| ≤ ‖riemannZeta s‖ * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_left him_le (norm_nonneg _)
    _ = ‖(s - 1) * riemannZeta s‖ := by rw [norm_mul, mul_comm]
    _ ≤ max K₀ T₀ := hbound

/-! ### Section 3: Euler-Product Prime-Sum Bridge and Mertens Prime-Logarithm Bound -/

private lemma sum_primesLE_shell_one_div_le {x : ℝ} (hx : 3 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ Nat.primesLE ⌊x ^ (m + 1)⌋₊ \ Nat.primesLE ⌊x ^ m⌋₊, (1 / (p : ℝ)) ≤ 47 := by
  have hx1 : 1 ≤ x := by linarith
  have hxm_ge2 : 2 ≤ x ^ m :=
    (by linarith : (2 : ℝ) ≤ x).trans <| (pow_one x).symm.trans_le (pow_le_pow_right₀ hx1 hm)
  have hxm1_ge2 : 2 ≤ x ^ (m + 1) := hxm_ge2.trans (pow_le_pow_right₀ hx1 (by omega))
  have hsub : Nat.primesLE ⌊x ^ m⌋₊ ⊆ Nat.primesLE ⌊x ^ (m + 1)⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (pow_le_pow_right₀ hx1 (by omega))), hp.2⟩
  rw [Finset.sum_sdiff_eq_sub hsub]
  have h1 := abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hxm1_ge2)
  have h2 := abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hxm_ge2)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_diff : Real.log (Real.log (x ^ (m + 1))) - Real.log (Real.log (x ^ m)) ≤ 1 := by
    rw [Real.log_pow, Real.log_pow,
      ← Real.log_div (mul_pos (by positivity) hlogx).ne' (mul_pos hm_pos hlogx).ne',
      mul_div_mul_right _ _ hlogx.ne']
    have hratio : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]; push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
    exact (Real.log_le_log (by positivity) hratio).trans (by linarith [Real.log_two_lt_d9])
  linarith

private lemma sum_primesLE_tail_rpow_le {x : ℝ} (hx : 3 ≤ x) :
    ∀ k : ℕ,
      ∑ p ∈ Nat.primesLE ⌊x ^ (k + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊,
        (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤
      ∑ m ∈ Ico 1 (k + 1), 47 * (Real.exp (-1)) ^ m
  | 0 => by simp
  | k + 1 => by
      have hx1 : 1 ≤ x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hsub1 : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊x ^ (k + 1)⌋₊ := fun p hp ↦ by
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans (Nat.floor_mono (by
          simpa only [pow_one] using pow_le_pow_right₀ hx1 (by omega : 1 ≤ k + 1))), hp.2⟩
      have hsub2 : Nat.primesLE ⌊x ^ (k + 1)⌋₊ ⊆ Nat.primesLE ⌊x ^ (k + 2)⌋₊ := fun p hp ↦ by
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans (Nat.floor_mono (pow_le_pow_right₀ hx1 (by omega))), hp.2⟩
      have hU : Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x⌋₊ =
          (Nat.primesLE ⌊x ^ (k + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊) ∪
            (Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊) := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
        have := @hsub1 p; have := @hsub2 p; tauto
      have hD : Disjoint (Nat.primesLE ⌊x ^ (k + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊)
          (Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊) := by
        rw [disjoint_left]; intro p h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hIco : Ico 1 (k + 2) = insert (k + 1) (Ico 1 (k + 1)) := by
        ext m; simp only [mem_Ico, mem_insert]; omega
      rw [hU, sum_union hD, hIco, sum_insert (by simp)]
      have hih := sum_primesLE_tail_rpow_le hx k
      have hshell : ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
          (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 47 * (Real.exp (-1)) ^ (k + 1) := by
        have hterm : ∀ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
            (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤
              (Real.exp (-1)) ^ (k + 1) * (1 / (p : ℝ)) := fun p hp ↦ by
          rcases Finset.mem_sdiff.mp hp with ⟨hp2, hnp1⟩
          have hpr : p.Prime := (Nat.mem_primesLE.mp hp2).2
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
          have hgt : x ^ (k + 1) < (p : ℝ) := by
            by_contra hle; push Not at hle
            exact hnp1 (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hle, hpr⟩)
          have hpow_le : (p : ℝ) ^ (-(1 / Real.log x)) ≤ (Real.exp (-1)) ^ (k + 1) := by
            calc (p : ℝ) ^ (-(1 / Real.log x))
                ≤ (x ^ (k + 1)) ^ (-(1 / Real.log x)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le
                    (neg_nonpos.mpr (by positivity))
              _ = Real.exp (Real.log (x ^ (k + 1)) * (-(1 / Real.log x))) :=
                  Real.rpow_def_of_pos (by positivity) _
              _ = Real.exp (-((k + 1 : ℕ) : ℝ)) := by
                  rw [Real.log_pow]; congr 1; field_simp [hlogx.ne']
              _ = (Real.exp (-1)) ^ (k + 1) := by rw [← Real.exp_natCast_mul]; congr 1; ring
          calc (p : ℝ) ^ (-(1 + 1 / Real.log x))
              = (p : ℝ) ^ (-(1 / Real.log x)) * (p : ℝ) ^ (-(1 : ℝ)) := by
                rw [← Real.rpow_add hp_pos]; congr 1; ring
            _ = (p : ℝ) ^ (-(1 / Real.log x)) * (1 / (p : ℝ)) := by
                rw [Real.rpow_neg_one, ← one_div]
            _ ≤ (Real.exp (-1)) ^ (k + 1) * (1 / (p : ℝ)) := by gcongr
        calc ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
              (p : ℝ) ^ (-(1 + 1 / Real.log x))
            ≤ (Real.exp (-1)) ^ (k + 1) *
              ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊, (1 / (p : ℝ)) := by
                rw [mul_sum]; exact sum_le_sum hterm
          _ ≤ (Real.exp (-1)) ^ (k + 1) * 47 := by
                gcongr; exact sum_primesLE_shell_one_div_le hx (by omega)
          _ = 47 * (Real.exp (-1)) ^ (k + 1) := by ring
      linarith

private lemma tsum_primes_gt_rpow_le {x : ℝ} (hx : 3 ≤ x) :
    ∑' p : Nat.Primes, (if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
      else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) ≤ 47 / (1 - Real.exp (-1)) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1e : 0 < 1 - Real.exp (-1) := by linarith
  refine Real.tsum_le_of_sum_le (fun p ↦ by split_ifs <;> positivity) fun s ↦ ?_
  let s' := s.filter (fun p : Nat.Primes ↦ ¬ (p : ℕ) ≤ ⌊x⌋₊)
  rw [show ∑ p ∈ s, (if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) =
      ∑ p ∈ s', ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x)) by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : (p : ℕ) ≤ ⌊x⌋₊ <;> simp [h]]
  let P : ℕ := s'.sup (fun p : Nat.Primes ↦ (p : ℕ))
  have himg_sub : s'.image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆
      Nat.primesLE ⌊x ^ (P + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    intro n hn
    rcases mem_image.mp hn with ⟨p, hp, rfl⟩
    have hP_lt : (P : ℝ) ≤ x ^ (P + 1) := by
      have h2r : (P : ℝ) + 1 ≤ (2 : ℝ) ^ (P + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ x) (P + 1)]
    have hp_le : (p : ℕ) ≤ ⌊x ^ (P + 1)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr <|
      (Nat.cast_le.mpr (Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp)).trans hP_lt
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, p.prop⟩,
      fun h ↦ (mem_filter.mp hp).2 (Nat.mem_primesLE.mp h).1⟩
  have hinj : Set.InjOn (fun p : Nat.Primes ↦ (p : ℕ)) s' := fun _ _ _ _ h ↦ Subtype.ext h
  calc ∑ p ∈ s', ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))
      = ∑ n ∈ s'.image (fun p : Nat.Primes ↦ (p : ℕ)), (n : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        (Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 + 1 / Real.log x))) hinj).symm
    _ ≤ ∑ n ∈ Nat.primesLE ⌊x ^ (P + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊,
          (n : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ m ∈ Ico 1 (P + 1), 47 * (Real.exp (-1)) ^ m := sum_primesLE_tail_rpow_le hx P
    _ ≤ 47 * ∑ m ∈ range (P + 1), (Real.exp (-1)) ^ m := by
        rw [mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ mem_range.mpr (mem_Ico.mp hm).2) (fun _ _ _ ↦ by positivity)
    _ = 47 * ((1 - (Real.exp (-1)) ^ (P + 1)) / (1 - Real.exp (-1))) := by
        rw [geom_sum_eq he1.ne]; congr 1; field_simp [h1e.ne', (sub_ne_zero.mpr he1.ne)]; ring
    _ ≤ 47 / (1 - Real.exp (-1)) := by
        rw [mul_div_assoc']; gcongr; linarith [pow_nonneg (Real.exp_pos (-1)).le (P + 1)]

private lemma sum_primesLE_rpow_diff_le {x : ℝ} (hx : 3 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ) ≤ 8 := by
  have hlogx_gt1 : 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hx)
  have hlogx : 0 < Real.log x := by linarith
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ) ≤
        (Real.log (p : ℝ) / (p : ℝ)) / Real.log x := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    have h1 : 1 - (p : ℝ) ^ (-(1 / Real.log x)) ≤ Real.log (p : ℝ) / Real.log x := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h2 := Real.add_one_le_exp (Real.log (p : ℝ) * (-(1 / Real.log x)))
      have h3 : Real.log (p : ℝ) * (-(1 / Real.log x)) = -(Real.log (p : ℝ) / Real.log x) := by
        ring
      linarith
    calc (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ)
        ≤ (Real.log (p : ℝ) / Real.log x) / (p : ℝ) := by gcongr
      _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log x := by ring
  have hm := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le (by linarith : 2 ≤ x))).2
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ)
      ≤ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) / Real.log x := by
        rw [sum_div]; exact sum_le_sum hterm
    _ ≤ (Real.log x + 7) / Real.log x := by gcongr; linarith
    _ = 1 + 7 / Real.log x := by field_simp [hlogx.ne']
    _ ≤ 1 + 7 := by gcongr; exact (div_le_iff₀ hlogx).mpr (by linarith)
    _ = 8 := by norm_num

private lemma abs_sum_primesLE_sub_re_le {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (t : ℝ) {x : ℝ}
    (hx : 3 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊,
        (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re / (p : ℝ)) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        (ψ (p : ZMod Q) * (p : ℂ) ^ (-(1 + (1 / Real.log x : ℂ) + Complex.I * (t : ℂ)))).re|
      ≤ 8 := by
  set δ : ℝ := 1 / Real.log x; set s : ℂ := 1 + (δ : ℂ) + Complex.I * (t : ℂ)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := by positivity
  have hs_re : s.re = 1 + δ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  rw [show (1 + (1 / Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by simp [s, δ],
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun p hp ↦ ?_).trans (sum_primesLE_rpow_diff_le hx)
  have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp1 : 1 ≤ p := hpr.one_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hre_split : (ψ (p : ZMod Q) * (p : ℂ) ^ (-s)).re =
      (p : ℝ) ^ (-s.re) * (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
    have hcp := cpow_neg_split hp1 s; rw [hs_im] at hcp
    rw [hcp, ← mul_assoc, mul_comm (ψ (p : ZMod Q)), mul_assoc, Complex.re_ofReal_mul]
  have hpow_split : (p : ℝ) ^ (-s.re) = (p : ℝ) ^ (-δ) / (p : ℝ) := by
    rw [hs_re, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
  have hnn : 0 ≤ (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) :=
    div_nonneg (sub_nonneg.mpr <| (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp1)
      (by linarith)).trans_eq (Real.rpow_zero _)) hp_pos.le
  have hnorm_le1 : |(ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re| ≤ 1 := by
    calc |(ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re|
        ≤ ‖ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := Complex.abs_re_le_norm _
      _ = ‖ψ (p : ZMod Q)‖ * ‖(p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := norm_mul _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact ψ.norm_le_one _
          · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp
      _ = 1 := mul_one 1
  rw [show (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re / (p : ℝ) -
      (ψ (p : ZMod Q) * (p : ℂ) ^ (-s)).re =
      (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re *
        ((1 - (p : ℝ) ^ (-δ)) / (p : ℝ)) by rw [hre_split, hpow_split]; ring,
    abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn hnorm_le1

/-- Uniform Euler-product prime-sum bridge for Dirichlet L-functions: there exists an absolute
constant `C₀ ≥ 0` such that for every modulus `Q ≥ 1`, every Dirichlet character `ψ` mod `Q`,
every `t : ℝ`, and every `x ≥ 3`, the truncated prime sum
`∑_{p ≤ x} Re(ψ(p) p^{-it}) / p` differs from `Real.log ‖ψ.LFunction (1 + 1 / Real.log x + I * t)‖`
by at most `C₀`. -/
theorem exists_abs_sum_primes_re_sub_log_norm_LFunction_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (t : ℝ) {x : ℝ},
      3 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) -
        Real.log ‖ψ.LFunction (1 + 1 / Real.log x + Complex.I * t)‖| ≤ C₀ := by
  let C₂ : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ))
  have hC₂_nn : 0 ≤ C₂ := tsum_nonneg fun _ ↦ by positivity
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨C₂ + 8 + 47 / (1 - Real.exp (-1)), by positivity, fun {Q} _ ψ t {x} hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set δ : ℝ := 1 / Real.log x; set s : ℂ := 1 + (δ : ℂ) + Complex.I * (t : ℂ)
  rw [show (1 + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by simp [s, δ],
    ← Nat.primesLE_eq_filter_Icc_one]
  have hs_re : s.re = 1 + δ := by simp [s]
  have hs1 : 1 < s.re := by linarith [show 0 < δ by positivity]
  let z : Nat.Primes → ℂ := fun p ↦ ψ (p : ZMod Q) * (p : ℂ) ^ (-s)
  have hH := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow ψ hs1
  have hlog_eq : Real.log ‖ψ.LFunction s‖ = ∑' p : Nat.Primes, (-Complex.log (1 - z p)).re := by
    rw [ψ.LFunction_eq_LSeries hs1, ← DirichletCharacter.LSeries_eulerProduct_exp_log ψ hs1,
      Complex.norm_exp, Real.log_exp, Complex.re_tsum hH]
  have hz_norm : ∀ p : Nat.Primes, ‖z p‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := fun p ↦ by
    have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)
  have hz_norm_inv : ∀ p : Nat.Primes, ‖z p‖ ≤ ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) := fun p ↦
    (hz_norm p).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr p.prop.one_le)
      (by linarith))
  have hz_summ : Summable (fun p : Nat.Primes ↦ (z p).re) := Summable.of_abs <|
    (Nat.Primes.summable_rpow.mpr (by linarith)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun p ↦ (Complex.abs_re_le_norm (z p)).trans (hz_norm p))
  have hH_re : Summable (fun p : Nat.Primes ↦ (-Complex.log (1 - z p)).re) :=
    (Complex.hasSum_re hH.hasSum).summable
  have hdiff1 : |(∑' p : Nat.Primes, (-Complex.log (1 - z p)).re) -
      ∑' p : Nat.Primes, (z p).re| ≤ C₂ := by
    rw [← hH_re.tsum_sub hz_summ]
    have hpt : ∀ p : Nat.Primes,
        |(-Complex.log (1 - z p)).re - (z p).re| ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := fun p ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := Nat.cast_le.mpr p.prop.two_le
      have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
      have hz_half : ‖z p‖ ≤ 1 / 2 :=
        (hz_norm_inv p).trans (by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos hp2)
      calc |(-Complex.log (1 - z p)).re - (z p).re|
          = |(-Complex.log (1 - z p) - z p).re| := by simp
        _ ≤ ‖-Complex.log (1 - z p) - z p‖ := Complex.abs_re_le_norm _
        _ ≤ ‖z p‖ ^ 2 := Complex.norm_neg_log_one_sub_sub_le hz_half
        _ ≤ (((p : ℕ) : ℝ) ^ (-(1 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hz_norm_inv p) 2
        _ = ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
    calc |∑' p : Nat.Primes, ((-Complex.log (1 - z p)).re - (z p).re)|
        ≤ ∑' p : Nat.Primes, |(-Complex.log (1 - z p)).re - (z p).re| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hH_re.sub hz_summ).norm
      _ ≤ ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          (hH_re.sub hz_summ).abs.tsum_le_tsum hpt (Nat.Primes.summable_rpow.mpr (by norm_num))
  let S_le : Finset Nat.Primes := (Nat.primesLE ⌊x⌋₊).attach.map
    (⟨fun q ↦ ⟨q.val, (Nat.mem_primesLE.mp q.property).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩ :
      {q // q ∈ Nat.primesLE ⌊x⌋₊} ↪ Nat.Primes)
  have hmem_S_le : ∀ p : Nat.Primes, p ∈ S_le ↔ (p : ℕ) ≤ ⌊x⌋₊ := fun p ↦
    ⟨fun hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨q, _, hq⟩
      exact (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hq) ▸ (Nat.mem_primesLE.mp q.property).1,
      fun hle ↦ Finset.mem_map.mpr ⟨⟨p.val, Nat.mem_primesLE.mpr ⟨hle, p.prop⟩⟩, mem_attach _ _,
          rfl⟩⟩
  let f₁ : Nat.Primes → ℝ := fun p ↦ if p ∈ S_le then (z p).re else 0
  let f₂ : Nat.Primes → ℝ := fun p ↦ if p ∈ S_le then 0 else (z p).re
  have hf₁_summ : Summable f₁ :=
    summable_of_ne_finset_zero (s := S_le) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
  have hf₂_summ : Summable f₂ := by
    rw [show f₂ = fun p ↦ (z p).re - f₁ p by ext p; dsimp only [f₁, f₂]; split_ifs <;> ring]
    exact hz_summ.sub hf₁_summ
  have htsum_split : (∑' p : Nat.Primes, (z p).re) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (ψ (p : ZMod Q) * (p : ℂ) ^ (-s)).re) +
        ∑' p : Nat.Primes, f₂ p := by
    have hadd : (fun p : Nat.Primes ↦ (z p).re) = fun p ↦ f₁ p + f₂ p := by
      ext p; dsimp only [f₁, f₂]; split_ifs <;> ring
    have hf₁_eq : ∑' p : Nat.Primes, f₁ p = ∑ p ∈ S_le, (z p).re := by
      rw [tsum_eq_sum (s := S_le) (fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp)]
      exact sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp h
    have hS_eq : ∑ p ∈ S_le, (z p).re =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (ψ (p : ZMod Q) * (p : ℂ) ^ (-s)).re := by
      rw [Finset.sum_map]
      exact Finset.sum_attach (Nat.primesLE ⌊x⌋₊) fun n ↦ (ψ (n : ZMod Q) * (n : ℂ) ^ (-s)).re
    rw [hadd, hf₁_summ.tsum_add hf₂_summ, hf₁_eq, hS_eq]
  have hsmall := abs_sum_primesLE_sub_re_le ψ t hx
  rw [show (1 + (1 / Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by simp [s, δ]] at hsmall
  have htail : |∑' p : Nat.Primes, f₂ p| ≤ 47 / (1 - Real.exp (-1)) := by
    have hdom : Summable (fun p : Nat.Primes ↦ if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
        else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) := by
      have h0 : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) :=
        Nat.Primes.summable_rpow.mpr (by linarith [show 0 < 1 / Real.log x by positivity])
      exact h0.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity)
        (fun p ↦ by split_ifs <;> [positivity; exact le_rfl])
    have hpt : ∀ p : Nat.Primes, |f₂ p| ≤ if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
        else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x)) := fun p ↦ by
      dsimp only [f₂]
      by_cases h : (p : ℕ) ≤ ⌊x⌋₊
      · simp [h, (hmem_S_le p).mpr h]
      · simp only [h, ↓reduceIte, (hmem_S_le p).not.mpr h]
        exact (Complex.abs_re_le_norm (z p)).trans <| by simpa only [hs_re, δ] using hz_norm p
    calc |∑' p : Nat.Primes, f₂ p|
        ≤ ∑' p : Nat.Primes, |f₂ p| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf₂_summ.norm
      _ ≤ ∑' p : Nat.Primes, (if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
            else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) :=
          hf₂_summ.abs.tsum_le_tsum hpt hdom
      _ ≤ 47 / (1 - Real.exp (-1)) := tsum_primes_gt_rpow_le hx
  have h1 := abs_le.mp hdiff1; have h2 := abs_le.mp hsmall; have h3 := abs_le.mp htail
  rw [hlog_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Uniform Euler-product prime-sum bridge for `riemannZeta`: there exists an absolute constant
`C₀ ≥ 0` such that for all `t : ℝ` and `x ≥ 3`, the truncated prime sum
`∑_{p ≤ x} Re(p^{-it}) / p` differs from `Real.log ‖riemannZeta (1 + 1 / Real.log x + I * t)‖`
by at most `C₀`. -/
theorem exists_abs_sum_primes_re_sub_log_norm_riemannZeta_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          ((p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) -
        Real.log ‖riemannZeta (1 + 1 / Real.log x + Complex.I * t)‖| ≤ C₀ := by
  obtain ⟨C₀, hC₀, hL⟩ := exists_abs_sum_primes_re_sub_log_norm_LFunction_le
  refine ⟨C₀, hC₀, fun t {x} hx ↦ ?_⟩
  have h1 := hL (1 : DirichletCharacter ℂ 1) t hx
  rw [DirichletCharacter.LFunction_modOne_eq] at h1
  refine (le_of_eq ?_).trans h1
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 by
    rw [Subsingleton.elim (p : ZMod 1) 1, map_one], one_mul]

/-- Mertens prime-logarithm upper bound: there exists an absolute constant `C ≥ 0` such that
`∑_{p ≤ x} Real.log p / p ≤ C * Real.log x` for all `x ≥ 2`. -/
theorem exists_sum_primes_log_div_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, 2 ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ C * Real.log x := by
  refine ⟨15, by norm_num, fun {x} hx ↦ ?_⟩
  rw [← Nat.primesLE_eq_filter_Icc_one]
  have hm := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx)).2
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log two_pos hx)
  linarith

end Pretentious
