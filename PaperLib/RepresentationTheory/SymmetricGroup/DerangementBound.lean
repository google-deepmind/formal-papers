module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Derangements.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.Combinatorics.Young.FrobeniusHookLength
import PaperLib.RepresentationTheory.Symmetric.OuterInduction
import PaperLib.RepresentationTheory.SymmetricGroup.Giambelli
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Asymptotic Derangement Bound for Symmetric-Group Specht Characters

This module deduces the Larsen–Shalev asymptotic derangement character bound
$|\chi^\mu(\sigma)| \le \chi^\mu(1)^{1/2 + \varepsilon}$ uniformly across all partitions
$\mu \vdash n$ and all derangements $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$ for
sufficiently large $n$, combining the Giambelli determinant character bound
(`YoungDiagram.abs_spechtChar_derangement_le_giambelli`) with Frobenius-coordinate hook-length and
standard-tableau dimension lower bounds across single-hook, shallow-depth, intermediate-Durfee, and
large-Durfee diagram regimes.

## Main declarations

- `YoungDiagram.eventually_abs_spechtChar_derangement_le_rpow`: for every $\varepsilon > 0$ there
  exists $N \in \mathbb{N}$ such that $|\chi^\mu(\sigma)| \le \chi^\mu(1)^{1/2 + \varepsilon}$ for
  all $n \ge N$, all $\mu \vdash n$, and all $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$.
-/

public section

open scoped BigOperators Nat

namespace YoungDiagram

/-! ### 1. Elementary Analytic and Combinatorial Estimates -/

private lemma choose_mono_left_half {m u s : ℕ} (hus : u ≤ s) (hsm : 2 * s ≤ m) :
    m.choose u ≤ m.choose s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = u + d := ⟨s - u, (Nat.add_sub_of_le hus).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have hrec := Nat.choose_succ_right_eq m (u + d)
    have hle : u + d + 1 ≤ m - (u + d) := by omega
    have hmul : m.choose (u + d) * (u + d + 1) ≤ m.choose (u + d + 1) * (u + d + 1) :=
      (Nat.mul_le_mul_left _ hle).trans_eq hrec.symm
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma div_pow_le_exp {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a / (m : ℝ)) ^ m ≤ Real.exp a := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : a / (m : ℝ) ≤ Real.exp (a / (m : ℝ) - 1) := by
    have h := Real.add_one_le_exp (a / (m : ℝ) - 1); linarith
  calc (a / (m : ℝ)) ^ m
      ≤ (Real.exp (a / (m : ℝ) - 1)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp ((m : ℝ) * (a / (m : ℝ) - 1)) := (Real.exp_natCast_mul m _).symm
    _ ≤ Real.exp a := Real.exp_le_exp.mpr (by
        have hmul : (m : ℝ) * (a / (m : ℝ) - 1) = a - (m : ℝ) := by field_simp
        linarith)

private lemma prod_le_mean_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  let avg : ℝ := (∑ i ∈ s, f i) / (s.card : ℝ)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hsum_pos : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  have havg_pos : 0 < avg := div_pos hsum_pos hcard_pos
  have hprod_div : ∏ i ∈ s, (f i / avg) ≤ 1 := by
    calc ∏ i ∈ s, (f i / avg)
        ≤ ∏ i ∈ s, Real.exp (f i / avg - 1) :=
          Finset.prod_le_prod₀ (fun i hi ↦ div_nonneg (hf i hi).le havg_pos.le)
            fun i _ ↦ by have h := Real.add_one_le_exp (f i / avg - 1); linarith
      _ = Real.exp (∑ i ∈ s, (f i / avg - 1)) := (Real.exp_sum s _).symm
      _ = 1 := by
          have hdiv_avg : (∑ i ∈ s, f i) / avg = (s.card : ℝ) := by
            dsimp only [avg]
            rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hsum_pos.ne']
          have hsum_zero : ∑ i ∈ s, (f i / avg - 1) = 0 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
              mul_one, hdiv_avg, sub_self]
          rw [hsum_zero, Real.exp_zero]
  rwa [Finset.prod_div_distrib, Finset.prod_const, div_le_one (pow_pos havg_pos s.card)] at
    hprod_div

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 := Real.log_sqrt hx.le
  linarith

private lemma factorial_le_pow_self : ∀ d : ℕ, d.factorial ≤ d ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Nat.factorial_succ]
    calc (d + 1) * d.factorial
        ≤ (d + 1) * d ^ d := Nat.mul_le_mul_left _ (factorial_le_pow_self d)
      _ ≤ (d + 1) * (d + 1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ = (d + 1) ^ (d + 1) := (pow_succ' (d + 1) d).symm

private lemma hookDerangementPrefactor_sq_le (s : ℕ) :
    (hookDerangementPrefactor s) ^ 2 ≤ 2 * ((s : ℝ) + 1) ^ 2 := by
  rw [hookDerangementPrefactor_def]
  split_ifs with hs
  · have : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]

private lemma hookDerangementPrefactor_sq_le_exp (s : ℕ) :
    (hookDerangementPrefactor s) ^ 2 ≤ Real.exp (2 * (s : ℝ) + 2) := by
  have h1 := hookDerangementPrefactor_sq_le s
  have h2 : (s : ℝ) + 1 ≤ Real.exp (s : ℝ) := by
    have := Real.add_one_le_exp (s : ℝ); linarith
  have h3 : (2 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2; linarith
  have hsq : ((s : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (s : ℝ)) := by
    calc ((s : ℝ) + 1) ^ 2 ≤ (Real.exp (s : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = Real.exp (2 * (s : ℝ)) := by rw [← Real.exp_natCast_mul]; push_cast; rfl
  calc (hookDerangementPrefactor s) ^ 2
      ≤ 2 * ((s : ℝ) + 1) ^ 2 := h1
    _ ≤ Real.exp 2 * Real.exp (2 * (s : ℝ)) :=
        mul_le_mul h3 hsq (by positivity) (Real.exp_pos 2).le
    _ = Real.exp (2 * (s : ℝ) + 2) := by rw [← Real.exp_add, add_comm]

private lemma shift_prod_Ico (h : ℕ → ℕ) (a : ℕ) :
    ∀ b : ℕ, ∏ l ∈ Finset.Ico a b, h (l + 1) = ∏ j ∈ Finset.Ico (a + 1) (b + 1), h j
  | 0 => by simp
  | b + 1 => by
    by_cases hab : a ≤ b
    · rw [Finset.prod_Ico_succ_top hab,
        Finset.prod_Ico_succ_top (Nat.add_le_add_right hab 1), shift_prod_Ico h a b]
    · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
        Finset.prod_empty, Finset.prod_empty]

private lemma vandermonde_split_zero (f : ℕ → ℕ) (m : ℕ) :
    (∏ i ∈ Finset.range (m + 1), ∏ j ∈ Finset.Ico (i + 1) (m + 1), (f i - f j)) =
      (∏ k ∈ Finset.range m, (f 0 - f (k + 1))) *
        ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (f (k + 1) - f (l + 1)) := by
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · rw [← shift_prod_Ico (fun j ↦ f 0 - f j) 0 m, show Finset.Ico 0 m = Finset.range m by ext; simp]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (shift_prod_Ico (fun j ↦ f (k + 1) - f j) (k + 1) m).symm

private lemma frobenius_vandermonde_cast_eq (D : YoungDiagram) :
    (∏ i ∈ Finset.range D.durfee, ∏ j ∈ Finset.Ico (i + 1) D.durfee,
      (((D.frobeniusArm i - D.frobeniusArm j) *
        (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ)) =
    (((∏ i ∈ Finset.range D.durfee, ∏ j ∈ Finset.Ico (i + 1) D.durfee,
        (D.frobeniusArm i - D.frobeniusArm j)) *
      ∏ i ∈ Finset.range D.durfee, ∏ j ∈ Finset.Ico (i + 1) D.durfee,
        (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Nat.cast_mul _ _

/-! ### 2. Single-Hook (Durfee Rank 1) Regime -/

private lemma hookDerangementPrefactor_le_rpow_choose {ε' : ℝ} (hε' : 0 < ε')
    {a₀ b₀ : ℕ} (hb1 : 1 ≤ b₀) (hba : b₀ ≤ a₀)
    (hn : ⌈Real.exp (Real.log (4 * (16 / (ε' * Real.log 2)) ^ 2) / ε')⌉₊ + 4 ≤ a₀ + b₀) :
    hookDerangementPrefactor b₀ ≤ ((a₀ + b₀).choose b₀ : ℝ) ^ ε' := by
  have hch_pos : 0 < (a₀ + b₀).choose b₀ := Nat.choose_pos (by omega)
  have hf_pos : (0 : ℝ) < ((a₀ + b₀).choose b₀ : ℝ) := Nat.cast_pos.mpr hch_pos
  rcases eq_or_lt_of_le hb1 with hbeq1 | hb2
  · have hpref1 : hookDerangementPrefactor b₀ = 1 := by
      rw [← hbeq1, hookDerangementPrefactor_def]; simp
    rw [hpref1]
    exact Real.one_le_rpow (by exact_mod_cast hch_pos) hε'.le
  · have hpref4 : hookDerangementPrefactor b₀ ≤ 4 * (b₀ : ℝ) := by
      rw [hookDerangementPrefactor_def]
      have hnot : ¬ b₀ ≤ 1 := by omega
      simp only [hnot, ↓reduceIte]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hb_ge2 : (2 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb2
      nlinarith
    let B_cut : ℝ := (16 / (ε' * Real.log 2)) ^ 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases le_or_gt B_cut (b₀ : ℝ) with hbig | hsmall
    · have hf_pow : 2 ^ (b₀ - 1) ≤ (a₀ + b₀).choose b₀ :=
        (two_pow_sub_one_le_two_mul_choose b₀).trans (Nat.choose_mono b₀ (by omega))
      have hsqrt_b : 16 / (ε' * Real.log 2) ≤ Real.sqrt (b₀ : ℝ) := by
        have hle := Real.sqrt_le_sqrt hbig
        rwa [Real.sqrt_sq (by positivity)] at hle
      have hlog_4b : Real.log (4 * (b₀ : ℝ)) ≤ 4 * Real.sqrt (b₀ : ℝ) := by
        have h := log_le_two_mul_sqrt (by positivity : (0 : ℝ) < 4 * (b₀ : ℝ))
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = (2 : ℝ) by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
        linarith
      have hb_sub : (b₀ : ℝ) / 2 ≤ ((b₀ - 1 : ℕ) : ℝ) := by
        have : b₀ ≤ 2 * (b₀ - 1) := by omega
        have hc : (b₀ : ℝ) ≤ 2 * ((b₀ - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hstep1 : 4 * Real.sqrt (b₀ : ℝ) ≤ (ε' * Real.log 2 / 4) * (b₀ : ℝ) := by
        have hm0 : 16 ≤ Real.sqrt (b₀ : ℝ) * (ε' * Real.log 2) :=
          (div_le_iff₀ (mul_pos hε' hlog2_pos)).mp hsqrt_b
        have hm := mul_le_mul_of_nonneg_right hm0 (Real.sqrt_nonneg (b₀ : ℝ))
        have hsq_b : Real.sqrt (b₀ : ℝ) * (ε' * Real.log 2) * Real.sqrt (b₀ : ℝ) =
            (ε' * Real.log 2) * (b₀ : ℝ) := by
          calc Real.sqrt (b₀ : ℝ) * (ε' * Real.log 2) * Real.sqrt (b₀ : ℝ)
              = (ε' * Real.log 2) * (Real.sqrt (b₀ : ℝ) * Real.sqrt (b₀ : ℝ)) := by ring
            _ = (ε' * Real.log 2) * (b₀ : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg b₀)]
        rw [hsq_b] at hm
        linarith
      have hstep2 : ((b₀ - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((a₀ + b₀).choose b₀ : ℝ) := by
        have hle_cast : ((2 : ℝ) ^ (b₀ - 1)) ≤ ((a₀ + b₀).choose b₀ : ℝ) := by
          exact_mod_cast hf_pow
        have hlog_mono := Real.log_le_log (by positivity) hle_cast
        rwa [Real.log_pow] at hlog_mono
      have hlog_le : Real.log (4 * (b₀ : ℝ)) ≤ ε' * Real.log ((a₀ + b₀).choose b₀ : ℝ) := by
        have hhalf : (ε' * Real.log 2 / 4) * (b₀ : ℝ) ≤
            (ε' * Real.log 2) * ((b₀ : ℝ) / 2) := by
          have : 0 ≤ (ε' * Real.log 2) * (b₀ : ℝ) := by positivity
          linarith
        have hmul_sub : (ε' * Real.log 2) * ((b₀ : ℝ) / 2) ≤
            (ε' * Real.log 2) * ((b₀ - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hb_sub (mul_pos hε' hlog2_pos).le
        calc Real.log (4 * (b₀ : ℝ))
            ≤ 4 * Real.sqrt (b₀ : ℝ) := hlog_4b
          _ ≤ (ε' * Real.log 2 / 4) * (b₀ : ℝ) := hstep1
          _ ≤ (ε' * Real.log 2) * ((b₀ - 1 : ℕ) : ℝ) := hhalf.trans hmul_sub
          _ = ε' * (((b₀ - 1 : ℕ) : ℝ) * Real.log 2) := by ring
          _ ≤ ε' * Real.log ((a₀ + b₀).choose b₀ : ℝ) := mul_le_mul_of_nonneg_left hstep2 hε'.le
      refine hpref4.trans ?_
      rw [Real.rpow_def_of_pos hf_pos, ← Real.exp_log (by positivity : (0 : ℝ) < 4 * (b₀ : ℝ)),
        mul_comm (Real.log _) ε']
      exact Real.exp_le_exp.mpr hlog_le
    · have hf_lin : a₀ + b₀ ≤ (a₀ + b₀).choose b₀ := by
        have h1 : a₀ + b₀ ≤ (a₀ + b₀).choose 2 := by
          rw [Nat.choose_two_right]
          have hmul : (a₀ + b₀) * 2 ≤ (a₀ + b₀) * (a₀ + b₀ - 1) :=
            Nat.mul_le_mul_left (a₀ + b₀) (by omega)
          omega
        exact h1.trans (choose_mono_left_half hb2 (by omega))
      have hn_real : Real.exp (Real.log (4 * B_cut) / ε') ≤ ((a₀ + b₀ : ℕ) : ℝ) := by
        have hceil := Nat.le_ceil (Real.exp (Real.log (4 * B_cut) / ε'))
        have hnat : ⌈Real.exp (Real.log (4 * B_cut) / ε')⌉₊ ≤ a₀ + b₀ := by
          dsimp only [B_cut]; omega
        exact hceil.trans (Nat.cast_le.mpr hnat)
      have hf_real : Real.exp (Real.log (4 * B_cut) / ε') ≤ ((a₀ + b₀).choose b₀ : ℝ) :=
        hn_real.trans (Nat.cast_le.mpr hf_lin)
      have hrpow := Real.rpow_le_rpow (Real.exp_pos _).le hf_real hε'.le
      have hB_pos : 0 < 4 * B_cut := by dsimp only [B_cut]; positivity
      rw [← Real.exp_mul, div_mul_cancel₀ _ hε'.ne', Real.exp_log hB_pos] at hrpow
      exact (hpref4.trans (by linarith)).trans hrpow

private lemma abs_spechtChar_derangement_le_of_durfee_one {ε' : ℝ} (hε' : 0 < ε') {n : ℕ}
    (hn : ⌈Real.exp (Real.log (4 * (16 / (ε' * Real.log 2)) ^ 2) / ε')⌉₊ + 5 ≤ n)
    (μ : n.Partition) (hd : (ofPartition μ).durfee = 1)
    (hcol_le : (ofPartition μ).colLen 0 ≤ (ofPartition μ).rowLen 0)
    (hf2 : 2 ≤ TauCeti.spechtChar μ 1)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(TauCeti.spechtChar μ σ : ℝ)| ≤ (TauCeti.spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
  set D := ofPartition μ
  set a₀ := D.frobeniusArm 0
  set b₀ := D.frobeniusLeg 0
  have h00 : (0, 0) ∈ D := lt_durfee_iff.mp (by omega)
  have hr0 : D.rowLen 0 = a₀ + 1 := by
    have := mem_iff_lt_rowLen.mp h00
    have h := D.frobeniusArm_eq_rowLen_sub 0
    omega
  have hc0 : D.colLen 0 = b₀ + 1 := by
    have := mem_iff_lt_colLen.mp h00
    have h := D.frobeniusLeg_eq_colLen_sub 0
    omega
  have hba : b₀ ≤ a₀ := by omega
  have hn_eq : n = a₀ + b₀ + 1 := by
    have hfrob := D.card_eq_durfee_add_sum_frobenius
    rw [card_ofPartition μ, hd, Finset.sum_range_one] at hfrob
    omega
  let f_nat : ℕ := TauCeti.standardCount D
  have hf_eq : TauCeti.spechtChar μ 1 = (f_nat : ℤ) := by
    rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]
  have hb1 : 1 ≤ b₀ := by
    by_contra hlt
    have hsc1 : f_nat = 1 := TauCeti.standardCount_eq_one_of_colLen_le_one (by omega)
    omega
  have hf_choose : f_nat = (a₀ + b₀).choose b₀ := by
    have hfrob_prod := D.prod_hookLength_mul_prod_frobenius
    rw [hd] at hfrob_prod
    simp only [Finset.prod_range_one, Finset.Ico_self, Finset.prod_empty, mul_one] at hfrob_prod
    have hhlf := TauCeti.standardCount_mul_prod_hookLength D
    rw [card_ofPartition μ] at hhlf
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b₀ a₀)
    rw [Nat.add_sub_cancel_right] at hch
    have hprod_eq : f_nat * (a₀.factorial * b₀.factorial * (a₀ + b₀ + 1)) =
        (a₀ + b₀).choose b₀ * (a₀.factorial * b₀.factorial * (a₀ + b₀ + 1)) := by
      calc f_nat * (a₀.factorial * b₀.factorial * (a₀ + b₀ + 1))
          = f_nat * ∏ c ∈ D.cells, D.hookLength c := by rw [hfrob_prod]
        _ = n.factorial := hhlf
        _ = (a₀ + b₀ + 1) * (a₀ + b₀).factorial := by rw [hn_eq, Nat.factorial_succ]
        _ = (a₀ + b₀ + 1) * ((a₀ + b₀).choose b₀ * b₀.factorial * a₀.factorial) := by rw [← hch]
        _ = (a₀ + b₀).choose b₀ * (a₀.factorial * b₀.factorial * (a₀ + b₀ + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hprod_eq
  have hgiam := abs_spechtChar_derangement_le_giambelli μ hσ
  change |(TauCeti.spechtChar μ σ : ℝ)| *
      Real.sqrt (∏ i ∈ Finset.range D.durfee, ∏ j ∈ Finset.Ico (i + 1) D.durfee,
        (((D.frobeniusArm i - D.frobeniusArm j) *
          (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ)) ≤
    Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
      (∏ j ∈ Finset.range D.durfee, hookDerangementPrefactor (D.frobeniusLeg j)) *
      ∑ w : Equiv.Perm (Fin D.durfee),
        Real.sqrt (∏ i : Fin D.durfee, ∏ j ∈ Finset.univ.erase (w i),
          ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) at hgiam
  rw [hd] at hgiam
  have hsum1 : (∑ w : Equiv.Perm (Fin 1),
      Real.sqrt (∏ i : Fin 1, ∏ j ∈ Finset.univ.erase (w i),
        ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ))) = 1 := by
    rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)), Fin.prod_univ_one]
    have hem : (Finset.univ : Finset (Fin 1)).erase ((1 : Equiv.Perm (Fin 1)) 0) = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [hem, Finset.prod_empty, Real.sqrt_one]
  simp only [Finset.prod_range_one, Finset.Ico_self, Finset.prod_empty, Real.sqrt_one,
    mul_one] at hgiam
  rw [hsum1, mul_one] at hgiam
  have hpref : hookDerangementPrefactor b₀ ≤ (f_nat : ℝ) ^ ε' := by
    rw [hf_choose]
    exact hookDerangementPrefactor_le_rpow_choose hε' hb1 hba (by omega)
  have hf_pos : (0 : ℝ) < (f_nat : ℝ) := by
    have : 2 ≤ f_nat := by omega
    positivity
  have hcast1 : (TauCeti.spechtChar μ 1 : ℝ) = (f_nat : ℝ) := by exact_mod_cast hf_eq
  rw [hcast1] at hgiam ⊢
  rw [Real.rpow_add hf_pos, ← Real.sqrt_eq_rpow]
  exact hgiam.trans (mul_le_mul_of_nonneg_left hpref (Real.sqrt_nonneg _))

/-! ### 3. Shallow-Depth Regime ($4(n - \mu_0) \le n$, Durfee Rank $d \ge 2$) -/

private lemma shallow_depth_combinatorial_bounds {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee)
    (h4K : 4 * (n - (ofPartition μ).rowLen 0) ≤ n) :
    let D := ofPartition μ
    let d := D.durfee
    let m := d - 1
    let K := n - D.rowLen 0
    K = m + (∑ k ∈ Finset.range m, D.frobeniusArm (k + 1)) +
        (∑ j ∈ Finset.range d, D.frobeniusLeg j) ∧
      m * d ≤ K ∧
      0 < ∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) ∧
      (D.frobeniusArm 0 + D.frobeniusLeg 0 + 1) ^ m ≤
        4 ^ m * (∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1))) ∧
      ((m : ℝ) / 6) ^ (m ^ 2) *
        ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ) ≤
        (((∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
            (D.frobeniusArm i - D.frobeniusArm j)) *
          ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
            (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) := by
  intro D d m K
  change 2 ≤ d at hd2
  change 4 * K ≤ n at h4K
  have hm1 : 1 ≤ m := by omega
  have hd_eq : d = m + 1 := by omega
  have h00 : (0, 0) ∈ D := lt_durfee_iff.mp (by omega)
  have hr0 : D.rowLen 0 = D.frobeniusArm 0 + 1 := by
    have := mem_iff_lt_rowLen.mp h00
    have h := D.frobeniusArm_eq_rowLen_sub 0
    omega
  have hK_eq : K = m + (∑ k ∈ Finset.range m, D.frobeniusArm (k + 1)) +
      ∑ j ∈ Finset.range d, D.frobeniusLeg j := by
    have hfrob := D.card_eq_durfee_add_sum_frobenius
    rw [card_ofPartition μ, Finset.sum_add_distrib] at hfrob
    change n = d + ((∑ i ∈ Finset.range d, D.frobeniusArm i) +
      ∑ j ∈ Finset.range d, D.frobeniusLeg j) at hfrob
    have hsum_a : ∑ i ∈ Finset.range d, D.frobeniusArm i =
        (∑ k ∈ Finset.range m, D.frobeniusArm (k + 1)) + D.frobeniusArm 0 := by
      rw [hd_eq, Finset.sum_range_succ']
    rw [hsum_a] at hfrob
    omega
  have hmd_le_K : m * d ≤ K := by
    let sqPos := (Finset.Ico 1 d) ×ˢ (Finset.range d)
    have hsub : sqPos ⊆ D.cells.filter (fun c ↦ c.1 ≠ 0) := fun c hc ↦ by
      simp only [sqPos, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hc
      have hdd : (d - 1, d - 1) ∈ D := lt_durfee_iff.mp (by omega)
      exact Finset.mem_filter.mpr
        ⟨(mem_cells _).mpr (D.up_left_mem (by omega) (by omega) hdd), by omega⟩
    have hc_le := Finset.card_le_card hsub
    have hsq_c : sqPos.card = m * d := by
      simp only [sqPos, Finset.card_product, Nat.card_Ico, Finset.card_range]; rfl
    let emb0 : ℕ ↪ ℕ × ℕ := ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hR0 : (D.cells.filter fun c ↦ c.1 = 0) = (Finset.range (D.rowLen 0)).map emb0 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, mem_cells, Finset.mem_map, Finset.mem_range, emb0]
      exact ⟨fun ⟨hm, hi0⟩ ↦ ⟨j, mem_iff_lt_rowLen.mp (hi0 ▸ hm), Prod.ext hi0.symm rfl⟩,
        fun ⟨j', hj', heq⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨mem_iff_lt_rowLen.mpr hj', rfl⟩⟩
    have hpos_eq : (D.cells.filter fun c ↦ c.1 ≠ 0) =
        D.cells \ (D.cells.filter fun c ↦ c.1 = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hsq_c, hpos_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hR0,
      Finset.card_map, Finset.card_range] at hc_le
    change m * d ≤ D.card - D.rowLen 0 at hc_le
    rwa [card_ofPartition μ] at hc_le
  have hV0_pos : 0 < ∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) :=
    Finset.prod_pos fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hlt := D.frobeniusArm_lt_frobeniusArm (by omega : 0 < k + 1) (by omega)
      omega
  have hi0_le : (D.frobeniusArm 0 + D.frobeniusLeg 0 + 1) ^ m ≤
      4 ^ m * ∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) := by
    rw [show 4 ^ m * ∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) =
        ∏ k ∈ Finset.range m, (4 * (D.frobeniusArm 0 - D.frobeniusArm (k + 1))) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range],
      show (D.frobeniusArm 0 + D.frobeniusLeg 0 + 1) ^ m =
        ∏ _ ∈ Finset.range m, (D.frobeniusArm 0 + D.frobeniusLeg 0 + 1) by simp]
    refine Finset.prod_le_prod fun k hk ↦ ?_
    have hak : D.frobeniusArm (k + 1) ≤ ∑ x ∈ Finset.range m, D.frobeniusArm (x + 1) :=
      Finset.single_le_sum (f := fun x ↦ D.frobeniusArm (x + 1)) (fun _ _ ↦ Nat.zero_le _) hk
    have hb0_le : D.frobeniusLeg 0 ≤ ∑ j ∈ Finset.range d, D.frobeniusLeg j :=
      Finset.single_le_sum (f := D.frobeniusLeg) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega
  refine ⟨hK_eq, hmd_le_K, hV0_pos, hi0_le, ?_⟩
  let V_tail : ℕ := ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
    (D.frobeniusArm (k + 1) - D.frobeniusArm (l + 1))
  let V_b : ℕ := ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
    (D.frobeniusLeg i - D.frobeniusLeg j)
  have hVa_tail : ∏ r ∈ Finset.range m, r.factorial ≤ V_tail :=
    prod_factorial_le_vandermonde_of_strictAnti fun i j hij hjm ↦
      D.frobeniusArm_lt_frobeniusArm (by omega) (by omega)
  have hVb_low : ∏ r ∈ Finset.range (m + 1), r.factorial ≤ V_b := by
    dsimp only [V_b]; rw [hd_eq]
    exact prod_factorial_le_vandermonde_of_strictAnti fun i j hij hjd ↦
      D.frobeniusLeg_lt_frobeniusLeg hij (by omega)
  have hprod_ge : m.factorial ^ m ≤ V_tail * V_b * (2 ^ m) ^ m :=
    (pow_factorial_le_prod_factorial_mul m).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hVa_tail hVb_low))
  have hprod_R : (m.factorial : ℝ) ^ m ≤ ((V_tail * V_b : ℕ) : ℝ) * (2 : ℝ) ^ (m ^ 2) := by
    have hc : ((m.factorial ^ m : ℕ) : ℝ) ≤ ((V_tail * V_b * (2 ^ m) ^ m : ℕ) : ℝ) := by
      exact_mod_cast hprod_ge
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← pow_mul, ← sq] using hc
  have hstirl : ((m : ℝ) / 3) ^ (m ^ 2) ≤ (m.factorial : ℝ) ^ m := by
    rw [sq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_div_three_le_factorial m) m
  have htail_Vb : ((m : ℝ) / 6) ^ (m ^ 2) ≤ ((V_tail * V_b : ℕ) : ℝ) := by
    have hmul : ((m : ℝ) / 6) ^ (m ^ 2) * (2 : ℝ) ^ (m ^ 2) ≤
        ((V_tail * V_b : ℕ) : ℝ) * (2 : ℝ) ^ (m ^ 2) := by
      calc ((m : ℝ) / 6) ^ (m ^ 2) * (2 : ℝ) ^ (m ^ 2)
          = ((m : ℝ) / 3) ^ (m ^ 2) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (m.factorial : ℝ) ^ m := hstirl
        _ ≤ _ := hprod_R
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hsplit : (∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (D.frobeniusArm i - D.frobeniusArm j)) =
      (∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1))) * V_tail := by
    rw [hd_eq]; exact vandermonde_split_zero D.frobeniusArm m
  change _ ≤ (((∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (D.frobeniusArm i - D.frobeniusArm j)) * V_b : ℕ) : ℝ)
  rw [hsplit]
  calc ((m : ℝ) / 6) ^ (m ^ 2) *
        ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ)
      ≤ ((V_tail * V_b : ℕ) : ℝ) *
          ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right htail_Vb (by positivity)
    _ = _ := by simp only [Nat.cast_mul]; ring

private lemma perm_frobenius_prod_le_of_small_depth {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee)
    (h4K : 4 * (n - (ofPartition μ).rowLen 0) ≤ n)
    (w : Equiv.Perm (Fin (ofPartition μ).durfee)) :
    let D := ofPartition μ
    let d := D.durfee
    let K := n - D.rowLen 0
    (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
      ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
    (((∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
        (D.frobeniusArm i - D.frobeniusArm j)) *
      ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
        (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) * Real.exp (9 * (K : ℝ)) := by
  intro D d K
  obtain ⟨hK_eq, hmd_le_K, _, hi0_le, hV_low⟩ := shallow_depth_combinatorial_bounds μ hd2 h4K
  set m := d - 1
  have hd_orig : (ofPartition μ).durfee = d := rfl
  change 2 ≤ d at hd2
  change 4 * K ≤ n at h4K
  change K = m + (∑ k ∈ Finset.range m, D.frobeniusArm (k + 1)) +
    (∑ j ∈ Finset.range d, D.frobeniusLeg j) at hK_eq
  change m * d ≤ K at hmd_le_K
  change (D.frobeniusArm 0 + D.frobeniusLeg 0 + 1) ^ m ≤
    4 ^ m * (∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1))) at hi0_le
  have hm1 : 1 ≤ m := by omega
  have hd_eq : d = m + 1 := by omega
  have hsplit : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
        ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) =
      (∏ j ∈ Finset.univ.erase (w ⟨0, by omega⟩),
        ((D.frobeniusArm 0 + D.frobeniusLeg j + 1 : ℕ) : ℝ)) *
      ∏ k : Fin m, ∏ j ∈ Finset.univ.erase (w ⟨(k : ℕ) + 1, by omega⟩),
        ((D.frobeniusArm ((k : ℕ) + 1) + D.frobeniusLeg j + 1 : ℕ) : ℝ) := by
    let e : Fin (m + 1) ≃ Fin d := finCongr hd_eq.symm
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]; rfl
  have hp0 : (∏ j ∈ Finset.univ.erase (w ⟨0, by omega⟩),
        ((D.frobeniusArm 0 + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
      ((D.frobeniusArm 0 + D.frobeniusLeg 0 + 1 : ℕ) : ℝ) ^ m := by
    have hcard_er : ((Finset.univ : Finset (Fin d)).erase (w ⟨0, by omega⟩)).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc _ ≤ ∏ _ ∈ Finset.univ.erase (w ⟨0, by omega⟩),
            ((D.frobeniusArm 0 + D.frobeniusLeg 0 + 1 : ℕ) : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
            have hle : D.frobeniusLeg j ≤ D.frobeniusLeg 0 := by
              rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
              · rw [hj0]
              · exact (D.frobeniusLeg_lt_frobeniusLeg hjpos j.isLt).le
            exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hle _) 1
      _ = ((D.frobeniusArm 0 + D.frobeniusLeg 0 + 1 : ℕ) : ℝ) ^ m := by
          rw [Finset.prod_const, hcard_er]
  have hpm : (∏ k : Fin m, ∏ j ∈ Finset.univ.erase (w ⟨(k : ℕ) + 1, by omega⟩),
        ((D.frobeniusArm ((k : ℕ) + 1) + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
      ((K : ℝ) / (m : ℝ)) ^ (m ^ 2 + m) := by
    have hsub_prod : (∏ k : Fin m, ∏ j ∈ Finset.univ.erase (w ⟨(k : ℕ) + 1, by omega⟩),
          ((D.frobeniusArm ((k : ℕ) + 1) + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
        ∏ p ∈ Finset.range m ×ˢ Finset.range d,
          ((D.frobeniusArm (p.1 + 1) + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ) := by
      rw [Finset.prod_product,
        ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ ∏ j ∈ Finset.range d,
          ((D.frobeniusArm (k + 1) + D.frobeniusLeg j + 1 : ℕ) : ℝ)) m]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        fun k _ ↦ ?_
      rw [← Fin.prod_univ_eq_prod_range
        (fun j : ℕ ↦ ((D.frobeniusArm ((k : ℕ) + 1) + D.frobeniusLeg j + 1 : ℕ) : ℝ)) d]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
        (fun _ _ ↦ by positivity) fun _ _ _ ↦ by exact_mod_cast (by omega : 1 ≤ _)
    have hne_prod : (Finset.range m ×ˢ Finset.range d).Nonempty :=
      ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩⟩
    have hamgm := prod_le_mean_pow (Finset.range m ×ˢ Finset.range d) hne_prod
      (fun p ↦ ((D.frobeniusArm (p.1 + 1) + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ))
      (fun _ _ ↦ by positivity)
    have hsum_le : ∑ p ∈ Finset.range m ×ˢ Finset.range d,
          ((D.frobeniusArm (p.1 + 1) + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ) ≤
        (d : ℝ) * (K : ℝ) := by
      have hnat_sum : ∑ p ∈ Finset.range m ×ˢ Finset.range d,
            (D.frobeniusArm (p.1 + 1) + D.frobeniusLeg p.2 + 1) ≤ d * K := by
        rw [Finset.sum_product]
        have hinner : ∀ k, ∑ j ∈ Finset.range d,
            (D.frobeniusArm (k + 1) + D.frobeniusLeg j + 1) =
            d * (D.frobeniusArm (k + 1) + 1) + ∑ j ∈ Finset.range d, D.frobeniusLeg j := fun k ↦ by
          simp only [add_right_comm _ _ 1, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, smul_eq_mul]; ring
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one, mul_add]
        have hle_b := Nat.mul_le_mul_right (∑ j ∈ Finset.range d, D.frobeniusLeg j)
          (by omega : m ≤ d)
        have hK_mul : d * K = d * m + d * (∑ k ∈ Finset.range m, D.frobeniusArm (k + 1)) +
            d * (∑ j ∈ Finset.range d, D.frobeniusLeg j) := by rw [hK_eq]; ring
        omega
      exact_mod_cast hnat_sum
    have hcard_prod : (Finset.range m ×ˢ Finset.range d).card = m ^ 2 + m := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range, hd_eq]; ring
    have hmean_le : ((∑ p ∈ Finset.range m ×ˢ Finset.range d,
          ((D.frobeniusArm (p.1 + 1) + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ)) /
          ((Finset.range m ×ˢ Finset.range d).card : ℝ)) ≤ (K : ℝ) / (m : ℝ) := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      calc _ ≤ ((d : ℝ) * (K : ℝ)) / ((m : ℝ) * (d : ℝ)) :=
            div_le_div_of_nonneg_right hsum_le (mul_pos hm_pos hd_pos).le
        _ = (K : ℝ) / (m : ℝ) := by field_simp
    have hmean_nn : 0 ≤ (∑ p ∈ Finset.range m ×ˢ Finset.range d,
          ((D.frobeniusArm (p.1 + 1) + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ)) /
          ((Finset.range m ×ˢ Finset.range d).card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact hsub_prod.trans (hamgm.trans
      ((pow_le_pow_left₀ hmean_nn hmean_le _).trans_eq (by rw [hcard_prod])))
  have h4exp : (4 : ℝ) ^ m ≤ Real.exp (2 * (K : ℝ)) := by
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc (4 : ℝ) ^ m ≤ (Real.exp 2) ^ m := pow_le_pow_left₀ (by norm_num) h4_le m
      _ = Real.exp (2 * (m : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
      _ ≤ Real.exp (2 * (K : ℝ)) := Real.exp_le_exp.mpr (by
          have : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
          linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h7exp : ((K : ℝ) / (m : ℝ)) ^ (m ^ 2 + m) ≤
      ((m : ℝ) / 6) ^ (m ^ 2) * Real.exp (7 * (K : ℝ)) := by
    have hid_alg : ((K : ℝ) / (m : ℝ)) ^ (m ^ 2 + m) =
        ((m : ℝ) / 6) ^ (m ^ 2) *
          ((6 * (K : ℝ) / ((m ^ 2 : ℕ) : ℝ)) ^ (m ^ 2) * ((K : ℝ) / (m : ℝ)) ^ m) := by
      rw [pow_add, ← mul_assoc, ← mul_pow]; congr 1
      have : ((m : ℝ) / 6) * (6 * (K : ℝ) / ((m ^ 2 : ℕ) : ℝ)) = (K : ℝ) / (m : ℝ) := by
        push_cast; field_simp
      rw [this]
    rw [hid_alg]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hm_pos.le (by norm_num)) _)
    have he6 : (6 * (K : ℝ) / ((m ^ 2 : ℕ) : ℝ)) ^ (m ^ 2) ≤ Real.exp (6 * (K : ℝ)) :=
      div_pow_le_exp (by positivity) (by nlinarith : 1 ≤ m ^ 2)
    have he1 : ((K : ℝ) / (m : ℝ)) ^ m ≤ Real.exp (K : ℝ) := div_pow_le_exp (by positivity) hm1
    calc _ ≤ Real.exp (6 * (K : ℝ)) * Real.exp (K : ℝ) :=
          mul_le_mul he6 he1 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (7 * (K : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hi0_R : ((D.frobeniusArm 0 + D.frobeniusLeg 0 + 1 : ℕ) : ℝ) ^ m ≤
      Real.exp (2 * (K : ℝ)) *
        ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ) := by
    have hc : (((D.frobeniusArm 0 + D.frobeniusLeg 0 + 1) ^ m : ℕ) : ℝ) ≤
        ((4 ^ m * ∏ k ∈ Finset.range m,
          (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ) := by exact_mod_cast hi0_le
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right h4exp (Nat.cast_nonneg _))
  rw [hsplit]
  calc _ ≤ (Real.exp (2 * (K : ℝ)) *
            ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ)) *
          (((m : ℝ) / 6) ^ (m ^ 2) * Real.exp (7 * (K : ℝ))) :=
        mul_le_mul (hp0.trans hi0_R) (hpm.trans h7exp) (by positivity)
          (mul_nonneg (Real.exp_pos (2 * (K : ℝ))).le (Nat.cast_nonneg _))
    _ = (((m : ℝ) / 6) ^ (m ^ 2) *
          ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ)) *
          (Real.exp (2 * (K : ℝ)) * Real.exp (7 * (K : ℝ))) := by ring
    _ ≤ _ := by
        rw [← Real.exp_add, show 2 * (K : ℝ) + 7 * (K : ℝ) = 9 * (K : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hV_low (Real.exp_pos _).le

private lemma abs_spechtChar_derangement_le_exp_of_small_depth {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee)
    (h4K : 4 * (n - (ofPartition μ).rowLen 0) ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(TauCeti.spechtChar μ σ : ℝ)| ≤
      Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
        Real.exp (8 * ((n - (ofPartition μ).rowLen 0 : ℕ) : ℝ)) := by
  obtain ⟨hK_eq, hmd_le_K, hV0_pos, _, hV_low⟩ := shallow_depth_combinatorial_bounds μ hd2 h4K
  set D := ofPartition μ
  set d := D.durfee
  set K := n - D.rowLen 0
  set m := d - 1
  change K = m + (∑ k ∈ Finset.range m, D.frobeniusArm (k + 1)) +
    (∑ j ∈ Finset.range d, D.frobeniusLeg j) at hK_eq
  change m * d ≤ K at hmd_le_K
  have hm1 : 1 ≤ m := by omega
  have hd_eq : d = m + 1 := by omega
  have hK2 : 2 ≤ K := by
    have : 2 ≤ m * d := Nat.mul_le_mul hm1 hd2
    omega
  let V_prod : ℕ := (∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (D.frobeniusArm i - D.frobeniusArm j)) *
    ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (D.frobeniusLeg i - D.frobeniusLeg j)
  have hV_pos : 0 < (V_prod : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have : (0 : ℝ) < ((m : ℝ) / 6) ^ (m ^ 2) *
        ((∏ k ∈ Finset.range m, (D.frobeniusArm 0 - D.frobeniusArm (k + 1)) : ℕ) : ℝ) :=
      mul_pos (pow_pos (div_pos hm_pos (by norm_num)) _) (Nat.cast_pos.mpr hV0_pos)
    exact lt_of_lt_of_le this hV_low
  have hdfac_le : (d.factorial : ℝ) ≤ Real.exp (2 * (K : ℝ)) := by
    have h1 : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast factorial_le_pow_self d
    have h2 : (d : ℝ) ≤ Real.exp (d : ℝ) := by have := Real.add_one_le_exp (d : ℝ); linarith
    have hd_sq : (d : ℝ) ^ 2 ≤ 2 * (K : ℝ) := by
      have : d * d ≤ 2 * (m * d) := by
        calc d * d ≤ (2 * m) * d := Nat.mul_le_mul_right d (by omega : d ≤ 2 * m)
          _ = 2 * (m * d) := by ring
      have : d ^ 2 ≤ 2 * K := by rw [sq]; omega
      exact_mod_cast this
    calc (d.factorial : ℝ) ≤ (d : ℝ) ^ d := h1
      _ ≤ (Real.exp (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h2 d
      _ = Real.exp ((d : ℝ) ^ 2) := by rw [← Real.exp_natCast_mul, sq]
      _ ≤ Real.exp (2 * (K : ℝ)) := Real.exp_le_exp.mpr hd_sq
  have hpref_prod : ∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j) ≤
      Real.exp (3 * (K : ℝ) / 2) := by
    have hsq_prod : (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) ^ 2 ≤
        Real.exp (3 * (K : ℝ)) := by
      rw [← Finset.prod_pow]
      calc ∏ j ∈ Finset.range d, (hookDerangementPrefactor (D.frobeniusLeg j)) ^ 2
          ≤ ∏ j ∈ Finset.range d, Real.exp (2 * (D.frobeniusLeg j : ℝ) + 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              fun _ _ ↦ hookDerangementPrefactor_sq_le_exp _
        _ = Real.exp (∑ j ∈ Finset.range d, (2 * (D.frobeniusLeg j : ℝ) + 2)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (3 * (K : ℝ)) := Real.exp_le_exp.mpr (by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, ← Nat.cast_sum]
            have hsum_b : ∑ j ∈ Finset.range d, D.frobeniusLeg j + m ≤ K := by omega
            have hc1 : ((∑ j ∈ Finset.range d, D.frobeniusLeg j : ℕ) : ℝ) + (m : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast hsum_b
            have hc2 : (d : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hd_eq
            have hc3 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
            linarith)
    have hle := Real.sqrt_le_sqrt hsq_prod
    rw [Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦
      le_trans zero_le_one (one_le_hookDerangementPrefactor _)),
      Real.sqrt_eq_rpow, ← Real.exp_mul] at hle
    exact hle.trans_eq (by congr 1; ring)
  have hgiam := abs_spechtChar_derangement_le_giambelli μ hσ
  change |(TauCeti.spechtChar μ σ : ℝ)| * Real.sqrt _ ≤ _ at hgiam
  rw [frobenius_vandermonde_cast_eq D] at hgiam
  change |(TauCeti.spechtChar μ σ : ℝ)| * Real.sqrt (V_prod : ℝ) ≤ _ at hgiam
  have hsum_w : ∑ w : Equiv.Perm (Fin d),
        Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
          ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
      (d.factorial : ℝ) * (Real.sqrt (V_prod : ℝ) * Real.exp (9 * (K : ℝ) / 2)) := by
    have hterm : ∀ w : Equiv.Perm (Fin d),
        Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
          ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
        Real.sqrt (V_prod : ℝ) * Real.exp (9 * (K : ℝ) / 2) := fun w ↦ by
      have h := Real.sqrt_le_sqrt (perm_frobenius_prod_le_of_small_depth μ hd2 h4K w)
      change _ ≤ Real.sqrt ((V_prod : ℝ) * Real.exp (9 * (K : ℝ))) at h
      rw [Real.sqrt_mul hV_pos.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul] at h
      exact h.trans_eq (by congr 2; ring)
    refine (Finset.sum_le_sum fun w _ ↦ hterm w).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hmul_rhs : Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
        (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        ∑ w : Equiv.Perm (Fin d),
          Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
            ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
      (Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) * Real.exp (8 * (K : ℝ))) *
        Real.sqrt (V_prod : ℝ) := by
    calc _ ≤ Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) * Real.exp (3 * (K : ℝ) / 2) *
              (Real.exp (2 * (K : ℝ)) *
                (Real.sqrt (V_prod : ℝ) * Real.exp (9 * (K : ℝ) / 2))) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hpref_prod (Real.sqrt_nonneg _))
              (hsum_w.trans (mul_le_mul_of_nonneg_right hdfac_le (by positivity)))
              (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
            (Real.exp (3 * (K : ℝ) / 2) * Real.exp (2 * (K : ℝ)) * Real.exp (9 * (K : ℝ) / 2))) *
            Real.sqrt (V_prod : ℝ) := by ring
      _ = (Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) * Real.exp (8 * (K : ℝ))) *
            Real.sqrt (V_prod : ℝ) := by
          rw [← Real.exp_add, ← Real.exp_add,
            show 3 * (K : ℝ) / 2 + 2 * (K : ℝ) + 9 * (K : ℝ) / 2 = 8 * (K : ℝ) by ring]
  exact le_of_mul_le_mul_right (hgiam.trans hmul_rhs) (Real.sqrt_pos.mpr hV_pos)

/-! ### 4. Sub-Linear Exponential Bound for General Durfee Rank $d \ge 2$ -/

private lemma frobenius_vandermonde_lower_of_durfee_ge_two {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee) :
    let D := ofPartition μ
    let d := D.durfee
    ((d : ℝ) / 6) ^ (d ^ 2) ≤
      (((∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
          (D.frobeniusArm i - D.frobeniusArm j)) *
        ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
          (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) * (d : ℝ) ^ d := by
  intro D d
  change 2 ≤ d at hd2
  set m := d - 1
  have hd_eq : d = m + 1 := by omega
  let V_a : ℕ := ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
    (D.frobeniusArm i - D.frobeniusArm j)
  let V_b : ℕ := ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
    (D.frobeniusLeg i - D.frobeniusLeg j)
  have hVa : ∏ r ∈ Finset.range d, r.factorial ≤ V_a :=
    prod_factorial_le_vandermonde_of_strictAnti fun i j hij hjd ↦
      D.frobeniusArm_lt_frobeniusArm hij hjd
  have hVb : ∏ r ∈ Finset.range d, r.factorial ≤ V_b :=
    prod_factorial_le_vandermonde_of_strictAnti fun i j hij hjd ↦
      D.frobeniusLeg_lt_frobeniusLeg hij hjd
  have hpair := pow_factorial_le_prod_factorial_mul m
  have hsplit_d : ∏ r ∈ Finset.range d, r.factorial =
      (∏ r ∈ Finset.range m, r.factorial) * m.factorial := by
    rw [hd_eq, Finset.prod_range_succ]
  have hm_pow : m.factorial ^ d ≤ V_a * V_b * (2 ^ m) ^ m := by
    calc m.factorial ^ d
        = m.factorial * m.factorial ^ m := by rw [hd_eq, pow_succ']
      _ ≤ m.factorial * ((∏ r ∈ Finset.range m, r.factorial) *
            (∏ r ∈ Finset.range (m + 1), r.factorial) * (2 ^ m) ^ m) :=
          Nat.mul_le_mul_left _ hpair
      _ = (∏ r ∈ Finset.range d, r.factorial) *
            (∏ r ∈ Finset.range d, r.factorial) * (2 ^ m) ^ m := by
          rw [← hd_eq, hsplit_d]; ring
      _ ≤ V_a * V_b * (2 ^ m) ^ m := Nat.mul_le_mul_right _ (Nat.mul_le_mul hVa hVb)
  have hd_mfac : d ^ d * m.factorial ^ d = d.factorial ^ d := by
    rw [← mul_pow, hd_eq, Nat.factorial_succ]
  have h2_le : (2 ^ m) ^ m ≤ 2 ^ (d ^ 2) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hnat_bound : d.factorial ^ d ≤ V_a * V_b * d ^ d * 2 ^ (d ^ 2) := by
    calc d.factorial ^ d = d ^ d * m.factorial ^ d := hd_mfac.symm
      _ ≤ d ^ d * (V_a * V_b * (2 ^ m) ^ m) := Nat.mul_le_mul_left _ hm_pow
      _ ≤ d ^ d * (V_a * V_b * 2 ^ (d ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2_le)
      _ = V_a * V_b * d ^ d * 2 ^ (d ^ 2) := by ring
  have hstirl : ((d : ℝ) / 3) ^ (d ^ 2) ≤ (d.factorial : ℝ) ^ d := by
    rw [sq, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_div_three_le_factorial d) d
  have hmul : ((d : ℝ) / 6) ^ (d ^ 2) * (2 : ℝ) ^ (d ^ 2) ≤
      (((V_a * V_b : ℕ) : ℝ) * (d : ℝ) ^ d) * (2 : ℝ) ^ (d ^ 2) := by
    calc ((d : ℝ) / 6) ^ (d ^ 2) * (2 : ℝ) ^ (d ^ 2)
        = ((d : ℝ) / 3) ^ (d ^ 2) := by rw [← mul_pow]; congr 1; ring
      _ ≤ (d.factorial : ℝ) ^ d := hstirl
      _ ≤ _ := by
        have hc : ((d.factorial ^ d : ℕ) : ℝ) ≤
            ((V_a * V_b * d ^ d * 2 ^ (d ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat_bound
        simpa [Nat.cast_mul, Nat.cast_pow] using hc
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma perm_frobenius_prod_le_of_durfee_ge_two {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee)
    (w : Equiv.Perm (Fin (ofPartition μ).durfee)) :
    let D := ofPartition μ
    let d := D.durfee
    (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
      ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
    (((∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
        (D.frobeniusArm i - D.frobeniusArm j)) *
      ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
        (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) *
      (d : ℝ) ^ d * ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2) := by
  intro D d
  have hV_low := frobenius_vandermonde_lower_of_durfee_ge_two μ hd2
  change 2 ≤ d at hd2
  have hsub_all : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
        ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
      ∏ p ∈ Finset.range d ×ˢ Finset.range d,
        ((D.frobeniusArm p.1 + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ) := by
    rw [Finset.prod_product,
      ← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ ∏ j ∈ Finset.range d,
        ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) d]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      fun i _ ↦ ?_
    rw [← Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) d]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
      (fun _ _ ↦ by positivity) fun _ _ _ ↦ by exact_mod_cast (by omega : 1 ≤ _)
  have hne : (Finset.range d ×ˢ Finset.range d).Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩⟩
  have hamgm := prod_le_mean_pow (Finset.range d ×ˢ Finset.range d) hne
    (fun p ↦ ((D.frobeniusArm p.1 + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ)) (fun _ _ ↦ by positivity)
  have hsum_eq : ∑ p ∈ Finset.range d ×ˢ Finset.range d,
        ((D.frobeniusArm p.1 + D.frobeniusLeg p.2 + 1 : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := by
    have hnat : ∑ p ∈ Finset.range d ×ˢ Finset.range d,
          (D.frobeniusArm p.1 + D.frobeniusLeg p.2 + 1) = d * n := by
      rw [Finset.sum_product]
      have hinner : ∀ i, ∑ j ∈ Finset.range d, (D.frobeniusArm i + D.frobeniusLeg j + 1) =
          d * (D.frobeniusArm i + 1) + ∑ j ∈ Finset.range d, D.frobeniusLeg j := fun i ↦ by
        simp only [add_right_comm _ _ 1, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
        ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
      have hfrob := D.card_eq_durfee_add_sum_frobenius
      rw [card_ofPartition μ, Finset.sum_add_distrib] at hfrob
      change n = d + ((∑ i ∈ Finset.range d, D.frobeniusArm i) +
        ∑ j ∈ Finset.range d, D.frobeniusLeg j) at hfrob
      rw [hfrob]; ring
    exact_mod_cast hnat
  have hcard_sq : (Finset.range d ×ˢ Finset.range d).card = d ^ 2 := by
    rw [Finset.card_product, Finset.card_range, ← sq]
  rw [hsum_eq, hcard_sq] at hamgm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hmean_eq : ((d : ℝ) * (n : ℝ)) / ((d ^ 2 : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := by
    push_cast; field_simp
  rw [hmean_eq] at hamgm
  have hid_alg : ((n : ℝ) / (d : ℝ)) ^ (d ^ 2) =
      ((d : ℝ) / 6) ^ (d ^ 2) * ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2) := by
    rw [← mul_pow]; congr 1; field_simp
  exact (hsub_all.trans hamgm).trans
    ((le_of_eq hid_alg).trans (mul_le_mul_of_nonneg_right hV_low (by positivity)))

private lemma durfee_ge_two_prefactor_and_log_bound {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee) :
    let D := ofPartition μ
    let d := D.durfee
    d ≤ n ∧
      (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) ^ 2 ≤
        (n : ℝ) ^ (3 * d) ∧
      (n : ℝ) ^ (6 * d) * ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2) ≤
        Real.exp (6 * (d : ℝ) * Real.sqrt (n : ℝ) +
          24 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
  intro D d
  change 2 ≤ d at hd2
  have hd_sq_le : d ^ 2 ≤ n := by
    have hsub : Finset.range d ×ˢ Finset.range d ⊆ D.cells := fun c hc ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
      have hdd : (d - 1, d - 1) ∈ D := lt_durfee_iff.mp (by omega)
      exact (mem_cells _).mpr (D.up_left_mem (by omega) (by omega) hdd)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, ← sq] at hc
    change d ^ 2 ≤ D.card at hc
    rwa [card_ofPartition μ] at hc
  have hn4 : 4 ≤ n := by nlinarith
  have hd_le_n : d ≤ n := by nlinarith
  have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (by exact_mod_cast hd_sq_le : ((d : ℝ) ^ 2) ≤ (n : ℝ))
    rwa [Real.sqrt_sq (by positivity)] at h
  have hpref_sq : (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) ^ 2 ≤
      (n : ℝ) ^ (3 * d) := by
    rw [← Finset.prod_pow]
    calc ∏ j ∈ Finset.range d, (hookDerangementPrefactor (D.frobeniusLeg j)) ^ 2
        ≤ ∏ _ ∈ Finset.range d, ((n : ℝ) ^ 3) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ by
            have hjj : (j, j) ∈ D := lt_durfee_iff.mp (Finset.mem_range.mp hj)
            have hj_col : j < D.colLen j := mem_iff_lt_colLen.mp hjj
            have hcol_le : D.colLen j ≤ n := by
              have h0 : D.colLen j ≤ D.colLen 0 := D.colLen_anti 0 j (Nat.zero_le _)
              have hsub0 : (Finset.range (D.colLen 0)).map
                  ⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ⊆ D.cells := fun x hx ↦ by
                rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
                exact (mem_cells _).mpr (mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))
              have hc0 := Finset.card_le_card hsub0
              rw [Finset.card_map, Finset.card_range] at hc0
              change D.colLen 0 ≤ D.card at hc0
              rw [card_ofPartition μ] at hc0
              omega
            have hbj_R : (D.frobeniusLeg j : ℝ) + 1 ≤ (n : ℝ) := by
              have : D.frobeniusLeg j + 1 ≤ n := by rw [frobeniusLeg_eq_colLen_sub]; omega
              exact_mod_cast this
            have hn_R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
            have hsq_s := hookDerangementPrefactor_sq_le (D.frobeniusLeg j)
            have hsq_n : ((D.frobeniusLeg j : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hbj_R 2
            have h2n3 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
              have : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
              simpa [pow_succ'] using this
            linarith
      _ = (n : ℝ) ^ (3 * d) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  refine ⟨hd_le_n, hpref_sq, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog1 : ((d ^ 2 : ℕ) : ℝ) * Real.log ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ≤
      6 * (d : ℝ) * Real.sqrt (n : ℝ) := by
    have h := log_le_two_mul_sqrt (by positivity : 0 < (6 * (n : ℝ)) / ((d : ℝ) ^ 2))
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)] at h
    have hsqrt6 : Real.sqrt 6 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (d ^ 2))
    have hsimp : ((d ^ 2 : ℕ) : ℝ) * (2 * (Real.sqrt 6 * Real.sqrt (n : ℝ) / (d : ℝ))) =
        2 * Real.sqrt 6 * (d : ℝ) * Real.sqrt (n : ℝ) := by push_cast; field_simp
    rw [hsimp] at hm
    have hm6 := mul_le_mul_of_nonneg_right hsqrt6
      (mul_nonneg hd_pos.le (Real.sqrt_nonneg (n : ℝ)))
    linarith
  have hlog2 : ((6 * d : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      24 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hln1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_sqrt hn_pos.le]; ring
    have hln2 := log_le_two_mul_sqrt (Real.sqrt_pos.mpr hn_pos)
    have hln_le : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by linarith
    have hd6 : ((6 * d : ℕ) : ℝ) ≤ 6 * Real.sqrt (n : ℝ) := by push_cast; linarith
    have hln_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc ((6 * d : ℕ) : ℝ) * Real.log (n : ℝ)
        ≤ (6 * Real.sqrt (n : ℝ)) * (4 * Real.sqrt (Real.sqrt (n : ℝ))) :=
          mul_le_mul hd6 hln_le hln_nn (by positivity)
      _ = 24 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by ring
  rw [← Real.exp_log (by positivity : 0 < (n : ℝ) ^ (6 * d)), Real.log_pow,
    ← Real.exp_log (by positivity : 0 < ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2)),
    Real.log_pow, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by push_cast at hlog1 hlog2 ⊢; linarith)

private lemma abs_spechtChar_derangement_le_of_durfee_ge_two {n : ℕ} (μ : n.Partition)
    (hd2 : 2 ≤ (ofPartition μ).durfee)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(TauCeti.spechtChar μ σ : ℝ)| ≤
      Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
        Real.exp (3 * ((ofPartition μ).durfee : ℝ) * Real.sqrt (n : ℝ) +
          12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
  obtain ⟨hd_le_n, hpref_sq, hlog_bound⟩ := durfee_ge_two_prefactor_and_log_bound μ hd2
  set D := ofPartition μ
  set d := D.durfee
  change d ≤ n at hd_le_n
  change (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) ^ 2 ≤
    (n : ℝ) ^ (3 * d) at hpref_sq
  change (n : ℝ) ^ (6 * d) * ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2) ≤
    Real.exp (6 * (d : ℝ) * Real.sqrt (n : ℝ) +
      24 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) at hlog_bound
  let V_prod : ℕ := (∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (D.frobeniusArm i - D.frobeniusArm j)) *
    ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (D.frobeniusLeg i - D.frobeniusLeg j)
  have hV_pos : 0 < (V_prod : ℝ) := by
    have hV_low := frobenius_vandermonde_lower_of_durfee_ge_two μ hd2
    have hpos : 0 < (V_prod : ℝ) * (d : ℝ) ^ d := lt_of_lt_of_le (by positivity) hV_low
    exact (mul_pos_iff_of_pos_right (by positivity)).mp hpos
  let E_half := Real.exp (3 * (d : ℝ) * Real.sqrt (n : ℝ) +
    12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))
  have hterm_sq : ∀ w : Equiv.Perm (Fin d),
      ((d.factorial : ℝ) * (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
          ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ))) ^ 2 ≤
      (V_prod : ℝ) * E_half ^ 2 := fun w ↦ by
    have hPw : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
          ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
        (V_prod : ℝ) * (d : ℝ) ^ d * ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2) :=
      perm_frobenius_prod_le_of_durfee_ge_two μ hd2 w
    have hdfac_sq : (d.factorial : ℝ) ^ 2 ≤ (d : ℝ) ^ (2 * d) := by
      rw [pow_mul', ← Nat.cast_pow, ← Nat.cast_pow]
      exact_mod_cast Nat.pow_le_pow_left (factorial_le_pow_self d) 2
    have hd_pow_n : (d : ℝ) ^ (3 * d) ≤ (n : ℝ) ^ (3 * d) :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hd_le_n) (3 * d)
    have hd_pow_add : (d : ℝ) ^ (2 * d) * (d : ℝ) ^ d = (d : ℝ) ^ (3 * d) := by
      rw [← pow_add]; congr 1; omega
    have hn_pow_add : (n : ℝ) ^ (3 * d) * (n : ℝ) ^ (3 * d) = (n : ℝ) ^ (6 * d) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    calc _ ≤ (d : ℝ) ^ (2 * d) * (n : ℝ) ^ (3 * d) *
              ((V_prod : ℝ) * (d : ℝ) ^ d *
                ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2)) :=
          mul_le_mul (mul_le_mul hdfac_sq hpref_sq (by positivity) (by positivity)) hPw
            (by positivity) (by positivity)
      _ = (V_prod : ℝ) * (((d : ℝ) ^ (2 * d) * (d : ℝ) ^ d) * (n : ℝ) ^ (3 * d) *
            ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2)) := by ring
      _ = (V_prod : ℝ) * ((d : ℝ) ^ (3 * d) * (n : ℝ) ^ (3 * d) *
            ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2)) := by rw [hd_pow_add]
      _ ≤ (V_prod : ℝ) * (((n : ℝ) ^ (3 * d) * (n : ℝ) ^ (3 * d)) *
            ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hd_pow_n (by positivity)) (by positivity)) hV_pos.le
      _ = (V_prod : ℝ) * ((n : ℝ) ^ (6 * d) *
            ((6 * (n : ℝ)) / ((d : ℝ) ^ 2)) ^ (d ^ 2)) := by rw [hn_pow_add]
      _ ≤ (V_prod : ℝ) * E_half ^ 2 := by
          refine mul_le_mul_of_nonneg_left (hlog_bound.trans_eq ?_) hV_pos.le
          dsimp only [E_half]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hgiam := abs_spechtChar_derangement_le_giambelli μ hσ
  change |(TauCeti.spechtChar μ σ : ℝ)| * Real.sqrt _ ≤ _ at hgiam
  rw [frobenius_vandermonde_cast_eq D] at hgiam
  change |(TauCeti.spechtChar μ σ : ℝ)| * Real.sqrt (V_prod : ℝ) ≤ _ at hgiam
  have hrhs_le : Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
        (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        ∑ w : Equiv.Perm (Fin d),
          Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
            ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
      (Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) * E_half) * Real.sqrt (V_prod : ℝ) := by
    have hterm : ∀ w : Equiv.Perm (Fin d),
        (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
          Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
            ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) ≤
        (Real.sqrt (V_prod : ℝ) * E_half) / (d.factorial : ℝ) := fun w ↦ by
      have hsq := Real.sqrt_le_sqrt (hterm_sq w)
      rw [Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (one_le_hookDerangementPrefactor _)))
        (Real.sqrt_nonneg _)), Real.sqrt_mul hV_pos.le,
        Real.sqrt_sq (Real.exp_pos _).le] at hsq
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ)),
        mul_comm _ (d.factorial : ℝ), ← mul_assoc]
    rw [mul_assoc, Finset.mul_sum]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hterm w
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))] at hsum_le
    calc _ ≤ Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) * (Real.sqrt (V_prod : ℝ) * E_half) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right (hgiam.trans hrhs_le) (Real.sqrt_pos.mpr hV_pos)

/-! ### 5. Synthesis of Diagram Regimes -/

private lemma abs_spechtChar_derangement_le_rpow_of_small_depth
    {ε' γ : ℝ} (hε' : 0 < ε') (hγ_le4 : γ ≤ 1 / 32)
    (hγ_exp : γ ≤ 1 / (4 * Real.exp (8 / ε')))
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) (ν : n.Partition)
    (hd2 : 2 ≤ (ofPartition ν).durfee) (hf2 : 2 ≤ TauCeti.spechtChar ν 1)
    (hK_small : ((n - (ofPartition ν).rowLen 0 : ℕ) : ℝ) ≤ γ * (n : ℝ))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(TauCeti.spechtChar ν σ : ℝ)| ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
  set D := ofPartition ν
  set d := D.durfee
  set K := n - D.rowLen 0
  have hf_nat_eq : (TauCeti.spechtChar ν 1 : ℝ) = (TauCeti.standardCount D : ℝ) := by
    rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]; rfl
  have hf_pos : 0 < (TauCeti.spechtChar ν 1 : ℝ) := by
    have : (2 : ℝ) ≤ (TauCeti.spechtChar ν 1 : ℝ) := by exact_mod_cast hf2
    linarith
  have h4K_real : 4 * (K : ℝ) ≤ (n : ℝ) := by nlinarith
  have h4K : 4 * K ≤ n := by exact_mod_cast h4K_real
  have hK_ge1 : 1 ≤ K := by
    have h10 : (1, 0) ∈ D := by
      have hdd : (d - 1, d - 1) ∈ D := lt_durfee_iff.mp (by omega)
      exact D.up_left_mem (by omega) (Nat.zero_le _) hdd
    let emb0 : ℕ ↪ ℕ × ℕ := ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hsub : insert (1, 0) ((Finset.range (D.rowLen 0)).map emb0) ⊆ D.cells := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_cells _).mpr h10
      · rcases Finset.mem_map.mp hx' with ⟨j, hj, rfl⟩
        exact (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
    have hnot : (1, 0) ∉ (Finset.range (D.rowLen 0)).map emb0 := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
      exact absurd (Prod.mk.inj hj).1 (by decide)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_range] at hc
    change D.rowLen 0 + 1 ≤ D.card at hc
    rw [card_ofPartition ν] at hc
    omega
  have hsc_low := D.standardCount_ge_pow_of_sub_rowLen_le
    (by rw [card_ofPartition ν]; exact hK_ge1) (by rw [card_ofPartition ν]; exact h4K)
  rw [card_ofPartition ν] at hsc_low
  have hbase_ge : Real.exp (8 / ε') ≤ (n : ℝ) / (4 * (K : ℝ)) := by
    have h4γ : 4 * γ ≤ 1 / Real.exp (8 / ε') := by
      have hrew : (1 : ℝ) / (4 * Real.exp (8 / ε')) = (1 / Real.exp (8 / ε')) / 4 := by ring
      linarith [hγ_exp, hrew]
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
    have h1 : 4 * (K : ℝ) * Real.exp (8 / ε') ≤ 4 * (γ * (n : ℝ)) * Real.exp (8 / ε') :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : 4 * (γ * (n : ℝ)) * Real.exp (8 / ε') ≤ (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h4γ (mul_nonneg hn_pos.le (Real.exp_pos (8 / ε')).le)
      have hsimp : (1 / Real.exp (8 / ε')) * ((n : ℝ) * Real.exp (8 / ε')) = (n : ℝ) := by
        field_simp
      linarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hf_exp : Real.exp (8 * (K : ℝ)) ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ε' := by
    have hp : Real.exp ((8 / ε') * (K : ℝ)) ≤ (TauCeti.spechtChar ν 1 : ℝ) := by
      rw [hf_nat_eq, mul_comm (8 / ε'), Real.exp_natCast_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hbase_ge K).trans hsc_low
    have hr := Real.rpow_le_rpow (Real.exp_pos _).le hp hε'.le
    have hexp_eq : ((8 / ε') * (K : ℝ)) * ε' = 8 * (K : ℝ) := by
      have hne := hε'.ne'; field_simp
    rwa [← Real.exp_mul, hexp_eq] at hr
  have hg := abs_spechtChar_derangement_le_exp_of_small_depth ν hd2 h4K hσ
  rw [Real.rpow_add hf_pos, ← Real.sqrt_eq_rpow]
  exact hg.trans (mul_le_mul_of_nonneg_left hf_exp (Real.sqrt_nonneg _))

private lemma abs_spechtChar_derangement_le_rpow_of_medium_durfee
    {ε' γ : ℝ} (hε' : 0 < ε') (hγ_pos : 0 < γ) (hγ_le32 : γ ≤ 1 / 32)
    {n : ℕ} (hn_32 : 32 / γ ≤ (n : ℝ)) (hn_pos : 0 < (n : ℝ))
    (ν : n.Partition) (hcol_le : (ofPartition ν).colLen 0 ≤ (ofPartition ν).rowLen 0)
    (hd2 : 2 ≤ (ofPartition ν).durfee) (hf2 : 2 ≤ TauCeti.spechtChar ν 1)
    (hK_large : γ * (n : ℝ) < ((n - (ofPartition ν).rowLen 0 : ℕ) : ℝ))
    (h12_sub : 12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) ≤
      (ε' * γ * Real.log 2 / 32 / 2) * (n : ℝ))
    (hd_small : ((ofPartition ν).durfee : ℝ) ≤ (ε' * γ * Real.log 2 / 32 / 6) * Real.sqrt (n : ℝ))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(TauCeti.spechtChar ν σ : ℝ)| ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
  set D := ofPartition ν
  set d := D.durfee
  set K := n - D.rowLen 0
  let c₁ : ℝ := ε' * γ * Real.log 2 / 32
  let η : ℝ := c₁ / 6
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf_nat_eq : (TauCeti.spechtChar ν 1 : ℝ) = (TauCeti.standardCount D : ℝ) := by
    rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]; rfl
  have hf_pos : 0 < (TauCeti.spechtChar ν 1 : ℝ) := by
    have : (2 : ℝ) ≤ (TauCeti.spechtChar ν 1 : ℝ) := by exact_mod_cast hf2
    linarith
  have hE_le : 3 * (d : ℝ) * Real.sqrt (n : ℝ) +
      12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) ≤ c₁ * (n : ℝ) := by
    have h3d : 3 * (d : ℝ) * Real.sqrt (n : ℝ) ≤ (c₁ / 2) * (n : ℝ) := by
      have hd_eta : (d : ℝ) ≤ η * Real.sqrt (n : ℝ) := by dsimp only [η, c₁]; exact hd_small
      calc 3 * (d : ℝ) * Real.sqrt (n : ℝ)
          ≤ 3 * (η * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = 3 * η * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (c₁ / 2) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]; dsimp only [η]; ring
    dsimp only [c₁] at h3d ⊢
    linarith
  let k' : ℕ := ⌊γ * (n : ℝ) / 16⌋₊
  have h2_le : (2 : ℝ) ≤ γ * (n : ℝ) / 16 := by
    have := (div_le_iff₀ hγ_pos).mp hn_32; linarith
  have hk'_ge1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hk'_real : γ * (n : ℝ) / 32 ≤ (k' : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (γ * (n : ℝ) / 16)
    linarith
  have h2pow_sc : (2 : ℝ) ^ k' ≤ (TauCeti.standardCount D : ℝ) := by
    have hk'_le_K : k' ≤ K := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ γ * (n : ℝ) / 16)
      have : (k' : ℝ) ≤ (K : ℝ) := by linarith
      exact_mod_cast this
    rcases le_or_gt (γ * (n : ℝ) / 2) (D.rowLen 0 : ℝ) with hr_big | hr_small
    · have hk0 : D.rowLen 0 ≤ D.rowLen 0 + k' := Nat.le_add_right _ _
      have hk1_c : D.rowLen 0 + k' ≤ D.card := by
        rw [card_ofPartition ν]
        have : 0 < K := lt_of_lt_of_le (by omega) hk'_le_K
        omega
      obtain ⟨ξ, hξ_le, hξ_card, hξ_row⟩ := D.exists_le_card_eq_rowLen_zero_eq hk0 hk1_c
      have hsub_ξ : ξ.card - ξ.rowLen 0 = k' := by rw [hξ_card, hξ_row]; omega
      have h8k : 8 * (k' : ℝ) ≤ (D.rowLen 0 : ℝ) := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ γ * (n : ℝ) / 16)
        linarith
      have h4k_ξ : 4 * (ξ.card - ξ.rowLen 0) ≤ ξ.card := by
        rw [hsub_ξ, hξ_card]
        have : 8 * k' ≤ D.rowLen 0 := by exact_mod_cast h8k
        omega
      have hξ_low := ξ.standardCount_ge_pow_of_sub_rowLen_le
        (by rw [hsub_ξ]; exact hk'_ge1) h4k_ξ
      rw [hsub_ξ, hξ_card] at hξ_low
      have hbase2 : (2 : ℝ) ≤ ((D.rowLen 0 + k' : ℕ) : ℝ) / (4 * (k' : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; push_cast; linarith
      exact (pow_le_pow_left₀ (by norm_num) hbase2 k').trans
        (hξ_low.trans (Nat.cast_le.mpr (standardCount_mono hξ_le)))
    · have hr12 : 12 * D.rowLen 0 ≤ D.card := by
        rw [card_ofPartition ν]
        have : 12 * (D.rowLen 0 : ℝ) ≤ (n : ℝ) := by nlinarith
        exact_mod_cast this
      have hc12 : 12 * D.colLen 0 ≤ D.card := (Nat.mul_le_mul_left 12 hcol_le).trans hr12
      have h2n := D.standardCount_ge_two_pow_of_small_edges hr12 hc12
      rw [card_ofPartition ν] at h2n
      exact (pow_le_pow_right₀ (by norm_num) (hk'_le_K.trans (Nat.sub_le _ _))).trans h2n
  have hc1_le : Real.exp (c₁ * (n : ℝ)) ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ε' := by
    rw [hf_nat_eq, Real.rpow_def_of_pos (by linarith [hf_nat_eq] :
      0 < (TauCeti.standardCount D : ℝ))]
    apply Real.exp_le_exp.mpr
    have hlg := Real.log_le_log (by positivity) h2pow_sc
    rw [Real.log_pow] at hlg
    have hm1 := mul_le_mul_of_nonneg_right hk'_real (mul_pos hlog2_pos hε').le
    have hm2 := mul_le_mul_of_nonneg_right hlg hε'.le
    dsimp only [c₁]
    linarith
  have hg := abs_spechtChar_derangement_le_of_durfee_ge_two ν hd2 hσ
  rw [Real.rpow_add hf_pos, ← Real.sqrt_eq_rpow]
  exact hg.trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr hE_le).trans hc1_le) (Real.sqrt_nonneg _))

private lemma abs_spechtChar_derangement_le_rpow_of_large_durfee
    {ε' η : ℝ} (hε' : 0 < ε') (hη_pos : 0 < η)
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) (hsqrt4_ge1 : 1 ≤ Real.sqrt (Real.sqrt (n : ℝ)))
    (hsqrt_exp : 6 * Real.exp (16 / (ε' * η ^ 2)) / η ≤ Real.sqrt (n : ℝ))
    (ν : n.Partition) (hd2 : 2 ≤ (ofPartition ν).durfee) (hf2 : 2 ≤ TauCeti.spechtChar ν 1)
    (hd_large : η * Real.sqrt (n : ℝ) < ((ofPartition ν).durfee : ℝ))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    |(TauCeti.spechtChar ν σ : ℝ)| ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
  set D := ofPartition ν
  set d := D.durfee
  have hf_nat_eq : (TauCeti.spechtChar ν 1 : ℝ) = (TauCeti.standardCount D : ℝ) := by
    rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]; rfl
  have hf_pos : 0 < (TauCeti.spechtChar ν 1 : ℝ) := by
    have : (2 : ℝ) ≤ (TauCeti.spechtChar ν 1 : ℝ) := by exact_mod_cast hf2
    linarith
  have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsub : Finset.range d ×ˢ Finset.range d ⊆ D.cells := fun c hc ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
      have hdd : (d - 1, d - 1) ∈ D := lt_durfee_iff.mp (by omega)
      exact (mem_cells _).mpr (D.up_left_mem (by omega) (by omega) hdd)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, ← sq] at hc
    change d ^ 2 ≤ D.card at hc
    rw [card_ofPartition ν] at hc
    have hs := Real.sqrt_le_sqrt (by exact_mod_cast hc : ((d : ℝ) ^ 2) ≤ (n : ℝ))
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hE15 : 3 * (d : ℝ) * Real.sqrt (n : ℝ) +
      12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) ≤ 15 * (n : ℝ) := by
    have h3 : 3 * (d : ℝ) * Real.sqrt (n : ℝ) ≤ 3 * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hd_le_sqrt (Real.sqrt_nonneg (n : ℝ))
      rw [Real.mul_self_sqrt hn_pos.le] at hm; linarith
    have h12 : 12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) ≤ 12 * (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt4_ge1
        (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (Real.sqrt_nonneg (Real.sqrt (n : ℝ))))
      rw [mul_one, mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _),
        Real.mul_self_sqrt hn_pos.le] at hm
      linarith
    linarith
  have hd6_ge : Real.exp (16 / (ε' * η ^ 2)) ≤ (d : ℝ) / 6 := by
    have hm := (div_le_iff₀ hη_pos).mp hsqrt_exp
    linarith
  have hdsq_ge : η ^ 2 * (n : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) := by
    have hm := pow_le_pow_left₀ (by positivity) hd_large.le 2
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at hm
    exact_mod_cast hm
  have h16_le : Real.exp (16 * (n : ℝ)) ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ε' := by
    have hp1 : Real.exp ((16 / ε') * (n : ℝ)) ≤ ((d : ℝ) / 6) ^ (d ^ 2) := by
      calc Real.exp ((16 / ε') * (n : ℝ))
          = Real.exp ((16 / (ε' * η ^ 2)) * (η ^ 2 * (n : ℝ))) := by
            congr 1; field_simp
        _ ≤ Real.exp ((16 / (ε' * η ^ 2)) * ((d ^ 2 : ℕ) : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdsq_ge (by positivity))
        _ = (Real.exp (16 / (ε' * η ^ 2))) ^ (d ^ 2) := by
            rw [mul_comm, Real.exp_natCast_mul]
        _ ≤ ((d : ℝ) / 6) ^ (d ^ 2) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hd6_ge (d ^ 2)
    have hp2 : Real.exp ((16 / ε') * (n : ℝ)) ≤ (TauCeti.spechtChar ν 1 : ℝ) := by
      rw [hf_nat_eq]; exact hp1.trans D.standardCount_ge_of_durfee
    have hr := Real.rpow_le_rpow (Real.exp_pos _).le hp2 hε'.le
    rw [← Real.exp_mul] at hr
    refine (le_of_eq ?_).trans hr
    congr 1
    have hne := hε'.ne'; field_simp
  have hg := abs_spechtChar_derangement_le_of_durfee_ge_two ν hd2 hσ
  rw [Real.rpow_add hf_pos, ← Real.sqrt_eq_rpow]
  exact hg.trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (by linarith)).trans h16_le) (Real.sqrt_nonneg _))

/-- **Asymptotic Derangement Character Bound** (Larsen–Shalev 2008, *Invent. Math.* **174**,
Theorem 1.2(i)): for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that for all
$n \ge N$, every partition $\mu \vdash n$, and every derangement
$\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$,
$\lvert \chi^\mu(\sigma) \rvert \le \chi^\mu(1)^{1/2 + \varepsilon}$. -/
theorem eventually_abs_spechtChar_derangement_le_rpow :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      ∀ (μ : n.Partition) {σ : Equiv.Perm (Fin n)}, σ ∈ derangements (Fin n) →
        |(TauCeti.spechtChar μ σ : ℝ)| ≤
          (TauCeti.spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let γ : ℝ := min (1 / 32) (1 / (4 * Real.exp (8 / ε')))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le32 : γ ≤ 1 / 32 := min_le_left _ _
  have hγ_exp : γ ≤ 1 / (4 * Real.exp (8 / ε')) := min_le_right _ _
  let c₁ : ℝ := ε' * γ * Real.log 2 / 32
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁_pos : 0 < c₁ := by positivity
  let η : ℝ := c₁ / 6
  have hη_pos : 0 < η := by positivity
  let M₀ : ℝ := max 1 (max (24 / c₁) (6 * Real.exp (16 / (ε' * η ^ 2)) / η))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  let N₁ : ℕ := ⌈Real.exp (Real.log (4 * (16 / (ε' * Real.log 2)) ^ 2) / ε')⌉₊ + 5
  let N₂ : ℕ := max ⌈32 / γ⌉₊ ⌈M₀ ^ 4⌉₊ + 5
  refine ⟨max N₁ N₂, fun {n} hn μ {σ} hσ ↦ ?_⟩
  suffices hmain : ∀ (ν : n.Partition),
      (ofPartition ν).colLen 0 ≤ (ofPartition ν).rowLen 0 →
      |(TauCeti.spechtChar ν σ : ℝ)| ≤ (TauCeti.spechtChar ν 1 : ℝ) ^ ((1 : ℝ) / 2 + ε') by
    have hdeg_ge1 : (1 : ℝ) ≤ (TauCeti.spechtChar μ 1 : ℝ) := by
      exact_mod_cast TauCeti.spechtChar_one_pos μ
    have hexp_mono : (TauCeti.spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤
        (TauCeti.spechtChar μ 1 : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hdeg_ge1 (by linarith)
    rcases le_total ((ofPartition μ).colLen 0) ((ofPartition μ).rowLen 0) with hle | hge
    · exact (hmain μ hle).trans hexp_mono
    · have hconj_le : (ofPartition μ.conjugate).colLen 0 ≤ (ofPartition μ.conjugate).rowLen 0 := by
        simpa [ofPartition_conjugate] using hge
      have hres := hmain μ.conjugate hconj_le
      have habs_conj : |(TauCeti.spechtChar μ.conjugate σ : ℝ)| =
          |(TauCeti.spechtChar μ σ : ℝ)| := by
        rw [TauCeti.spechtChar_conjugate, Int.cast_mul, abs_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      have h1_conj : TauCeti.spechtChar μ.conjugate 1 = TauCeti.spechtChar μ 1 := by
        rw [TauCeti.spechtChar_conjugate, map_one, Units.val_one, one_mul]
      rw [habs_conj, h1_conj] at hres
      exact hres.trans hexp_mono
  intro ν hcol_le
  rcases lt_or_ge (TauCeti.spechtChar ν 1) 2 with hf1 | hf2
  · have hf_pos := TauCeti.spechtChar_one_pos ν
    have hfeq1 : TauCeti.spechtChar ν 1 = 1 := by omega
    have htriv := FDRep.norm_char_le_finrank (TauCeti.spechtModuleℂ ν) σ
    rw [TauCeti.character_spechtModuleℂ_intCast, Complex.norm_intCast,
      TauCeti.finrank_spechtModuleℂ, ← Int.cast_natCast (R := ℝ), ← TauCeti.spechtChar_one,
      hfeq1, Int.cast_one] at htriv
    rwa [hfeq1, Int.cast_one, Real.one_rpow]
  set D := ofPartition ν
  set d := D.durfee
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h00 : (0, 0) ∉ D := fun h ↦ hd0 (Nat.succ_le_of_lt (lt_durfee_iff.mpr h))
    have hr0 : D.rowLen 0 = 0 := by
      by_contra hpos; exact h00 (mem_iff_lt_rowLen.mpr (by omega))
    have hsc1 : TauCeti.standardCount D = 1 :=
      TauCeti.standardCount_eq_one_of_rowLen_le_one (by omega)
    have : TauCeti.spechtChar ν 1 = 1 := by
      rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule, hsc1]; rfl
    omega
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · exact abs_spechtChar_derangement_le_of_durfee_one hε'_pos
      ((le_max_left N₁ N₂).trans hn) ν hd1.symm hcol_le hf2 hσ
  · have hn_N2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hn_32 : 32 / γ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (by omega : N₂ - 5 ≤ n)))
    have hn_M0 : M₀ ^ 4 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (by omega : N₂ - 5 ≤ n)))
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_M0
    rcases le_or_gt ((n - D.rowLen 0 : ℕ) : ℝ) (γ * (n : ℝ)) with hK_small | hK_large
    · exact abs_spechtChar_derangement_le_rpow_of_small_depth hε'_pos hγ_le32 hγ_exp
        hn_pos ν hd2 hf2 hK_small hσ
    · have hsqrt_n : M₀ ^ 2 ≤ Real.sqrt (n : ℝ) := by
        have h := Real.sqrt_le_sqrt hn_M0
        rwa [show M₀ ^ 4 = (M₀ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
      have hsqrt4_n : M₀ ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
        have h := Real.sqrt_le_sqrt hsqrt_n
        rwa [Real.sqrt_sq (by positivity)] at h
      have h12_sub : 12 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) ≤
          (c₁ / 2) * (n : ℝ) := by
        have hM_c1 : 24 / c₁ ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
          (le_max_left _ _).trans ((le_max_right _ _).trans hsqrt4_n)
        have h12_le : 12 ≤ (c₁ / 2) * Real.sqrt (Real.sqrt (n : ℝ)) := by
          have := (div_le_iff₀ hc₁_pos).mp hM_c1; linarith
        have hm := mul_le_mul_of_nonneg_left h12_le
          (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (Real.sqrt_nonneg (Real.sqrt (n : ℝ))))
        have hsimp : Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) *
            ((c₁ / 2) * Real.sqrt (Real.sqrt (n : ℝ))) = (c₁ / 2) * (n : ℝ) := by
          calc _ = (c₁ / 2) * (Real.sqrt (n : ℝ) *
                    (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)))) := by ring
            _ = (c₁ / 2) * (n : ℝ) := by
                rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt hn_pos.le]
        linarith
      rcases le_or_gt (d : ℝ) (η * Real.sqrt (n : ℝ)) with hd_small | hd_large
      · exact abs_spechtChar_derangement_le_rpow_of_medium_durfee hε'_pos hγ_pos hγ_le32
          hn_32 hn_pos ν hcol_le hd2 hf2 hK_large h12_sub hd_small hσ
      · have hsqrt_exp : 6 * Real.exp (16 / (ε' * η ^ 2)) / η ≤ Real.sqrt (n : ℝ) := by
          have h1 : 6 * Real.exp (16 / (ε' * η ^ 2)) / η ≤ M₀ :=
            (le_max_right _ _).trans (le_max_right _ _)
          have h2 : M₀ ≤ M₀ ^ 2 := by nlinarith
          exact (h1.trans h2).trans hsqrt_n
        exact abs_spechtChar_derangement_le_rpow_of_large_durfee hε'_pos hη_pos hn_pos
          (hM₀_ge1.trans hsqrt4_n) hsqrt_exp ν hd2 hf2 hd_large hσ

end YoungDiagram
