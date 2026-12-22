module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.LandauPageZeros
import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import PaperLib.NumberTheory.Sieve.SharpBrunTitchmarsh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic

/-!
# Smooth Shifted Primes in Arithmetic Progressions

This module proves Pomerance's positive-proportion lower bound for primes `q ≤ Y` in a fixed
coprime residue class `q ≡ c [MOD W]` such that `q - 1` is `Y ^ (23 / 50)`-smooth, i.e., every
prime factor `r ∣ q - 1` satisfies `r ≤ Y ^ (23 / 50)`.

## Main results

- `PaperLib.Nat.exists_card_smoothShiftedPrimesMod_Icc_ge`: for every `W ≥ 1` and `c` coprime to
  `W`,
  there exist `c₀ > 0` and `Y₀ ≥ 4` such that for all `Y ≥ Y₀`, at least `c₀ * (Y / Real.log Y)`
  primes `q ≤ Y` satisfy `q ≡ c [MOD W]` and `r ≤ Y ^ (23 / 50)` for all `r ∈ (q - 1).primeFactors`.
- `PaperLib.Nat.exists_card_smoothShiftedPrimesMod_ge`: the same positive-proportion lower bound
  restricted
  to primes `q` in the upper range `Y / (Real.log Y) ^ 2 < q ≤ Y`.
- `PaperLib.Nat.card_smoothShiftedPrimesMod_Icc_four_one_one`: concrete non-vacuity witness at `Y =
  4`,
  `W = 1`, `c = 1`.

## Proof strategy

Following Pomerance (1980), we subtract from `Nat.primeCountingMod Y W c` the count of primes
`q ≤ Y` with `q ≡ c [MOD W]` for which `q - 1` has a prime factor `r > Y ^ (23 / 50)`. For large
`Y`, every such prime `r` is coprime to `W`, so the Chinese Remainder Theorem reduces the count
for each `r` to `Nat.primeCountingMod Y (r * W) c_r`. Partitioning `r ∈ (Y ^ (23 / 50), Y]` at
`Q₁ = √Y / (W * (log Y)^B)` and `√Y`:
1. `(Y ^ (23 / 50), Q₁]` is bounded via Bombieri–Vinogradov (`LogIntegralEquidistribution`) and
   Mertens' second theorem (`MeisselMertens`), contributing `≤ 0.0875` of the main term.
2. `(Q₁, √Y]` is bounded via Brun–Titchmarsh (`SharpBrunTitchmarsh`) and Mertens' second theorem,
   contributing `≤ 0.0005` of the main term.
3. `(√Y, Y]` is split at `β = 61 / 100` into a weighted Chebyshev double-counting sum (bounded
   using Siegel–Walfisz, Bombieri–Vinogradov, and Mertens' first theorem, contributing `≤ 0.8230`)
   and a 22-interval Brun–Titchmarsh integral estimate on `(√Y, Y ^ (61 / 100)]` (contributing
   `≤ 0.0856`).

The total excluded proportion is `≤ 0.9966 < 0.999`, leaving a positive proportion of primes
under standard Lean axioms.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Nat
open scoped Topology

namespace PaperLib.Nat

/-! ### Private Helpers: Prime Ranges, CRT, and Elementary Bounds -/

private noncomputable def primeRange (A B : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊B⌋₊).filter fun r : ℕ ↦ A < (r : ℝ)

private lemma mem_primeRange {A B : ℝ} {r : ℕ} :
    r ∈ primeRange A B ↔ (r ≤ ⌊B⌋₊ ∧ r.Prime) ∧ A < (r : ℝ) := by
  simp only [primeRange, Finset.mem_filter, Nat.mem_primesLE]

private lemma sum_union_le_of_nonneg {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f),
    Finset.sum_nonneg fun x (_ : x ∈ s ∩ t) ↦ hf x]

private lemma sum_biUnion_le_of_nonneg {ι : Type*} (s : Finset ι)
    (t : ι → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx ↦ hf a (Finset.mem_insert_self _ _) x (Finset.mem_inter.1 hx).1
    linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f),
      ih fun i hi x hx ↦ hf i (Finset.mem_insert_of_mem hi) x hx]

private noncomputable def crtResidue (W c r : ℕ) : ℕ :=
  if h : r.Coprime W then (Nat.chineseRemainder h 1 c).val else 0

private lemma crtResidue_modEq_one {W c r : ℕ} (h : r.Coprime W) :
    crtResidue W c r ≡ 1 [MOD r] := by
  unfold crtResidue; split_ifs; exact (Nat.chineseRemainder h 1 c).property.1

private lemma crtResidue_modEq_c {W c r : ℕ} (h : r.Coprime W) :
    crtResidue W c r ≡ c [MOD W] := by
  unfold crtResidue; split_ifs; exact (Nat.chineseRemainder h 1 c).property.2

private lemma crtResidue_isCoprime {W c r : ℕ} (hc : c.Coprime W) (h : r.Coprime W) :
    IsCoprime (crtResidue W c r : ℤ) ((r * W : ℕ) : ℤ) := by
  have h1 : (crtResidue W c r).Coprime r := by
    rw [Nat.Coprime, (crtResidue_modEq_one h).gcd_eq]; exact Nat.gcd_one_left r
  have h2 : (crtResidue W c r).Coprime W := by
    rw [Nat.Coprime, (crtResidue_modEq_c h).gcd_eq]; exact hc
  exact (h1.mul_right h2).isCoprime

private lemma prime_coprime_of_lt {W r : ℕ} (hW : 1 ≤ W) (hr : r.Prime) (hWr : W < r) :
    r.Coprime W :=
  hr.coprime_iff_not_dvd.2 fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma modEq_one_iff_dvd_sub_one {q r : ℕ} (hq : 1 ≤ q) :
    q ≡ 1 [MOD r] ↔ r ∣ q - 1 :=
  Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hq)

private lemma card_primes_mod_eq_primeCountingMod (Y : ℝ) (W c : ℕ) :
    ((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W]).card =
      Nat.primeCountingMod Y W (c : ℤ) := by
  rw [Nat.primeCountingMod_def]; congr 1; ext q
  simp only [Finset.mem_filter, Int.natCast_modEq_iff]

private lemma card_primes_mod_dvd_eq_primeCountingMod (Y : ℝ) {W c r : ℕ} (hrW : r.Coprime W) :
    ((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W] ∧ r ∣ q - 1).card =
      Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) := by
  rw [Nat.primeCountingMod_def]; congr 1; ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Int.natCast_modEq_iff]
  refine ⟨fun ⟨⟨hq1, hqY⟩, hqp, hqc, hdvd⟩ ↦ ⟨⟨hq1, hqY⟩, hqp, ?_⟩,
    fun ⟨⟨hq1, hqY⟩, hqp, hqcr⟩ ↦ ?_⟩
  · rw [← Nat.modEq_and_modEq_iff_modEq_mul hrW]
    exact ⟨((modEq_one_iff_dvd_sub_one hq1).2 hdvd).trans (crtResidue_modEq_one hrW).symm,
      hqc.trans (crtResidue_modEq_c hrW).symm⟩
  · rw [← Nat.modEq_and_modEq_iff_modEq_mul hrW] at hqcr
    exact ⟨⟨hq1, hqY⟩, hqp, hqcr.2.trans (crtResidue_modEq_c hrW),
      (modEq_one_iff_dvd_sub_one hq1).1 (hqcr.1.trans (crtResidue_modEq_one hrW))⟩

private lemma card_bad_le_sum_primeCountingMod {W c : ℕ} (hW : 1 ≤ W) {Y : ℝ}
    (hWY : (W : ℝ) < Y ^ (23 / 50 : ℝ)) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q ≡ c [MOD W] ∧
          ∃ r ∈ (q - (1 : ℕ)).primeFactors, Y ^ (23 / 50 : ℝ) < (r : ℝ)).card : ℝ) ≤
      ∑ r ∈ primeRange (Y ^ (23 / 50 : ℝ)) Y,
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ) := by
  let S_bad := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ q ≡ c [MOD W] ∧ ∃ r ∈ (q - (1 : ℕ)).primeFactors, Y ^ (23 / 50 : ℝ) < (r : ℝ)
  have hsub : S_bad ⊆ (primeRange (Y ^ (23 / 50 : ℝ)) Y).biUnion fun r ↦
      (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W] ∧ r ∣ q - 1 := by
    intro q hq
    simp only [S_bad, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hq1, hqY⟩, hqp, hqc, r, hr_mem, hr_gt⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd : r ∣ q - 1 := Nat.dvd_of_mem_primeFactors hr_mem
    have hq_pos : 0 < q - 1 := by have := hqp.two_le; omega
    have hr_le : r ≤ ⌊Y⌋₊ := le_trans (Nat.le_of_dvd hq_pos hr_dvd) (by omega)
    refine Finset.mem_biUnion.2 ⟨r, mem_primeRange.2 ⟨⟨hr_le, hr_prime⟩, hr_gt⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq1, hqY⟩, hqp, hqc, hr_dvd⟩
  have hcast : (S_bad.card : ℝ) ≤
      ∑ r ∈ primeRange (Y ^ (23 / 50 : ℝ)) Y, (((Finset.Icc 1 ⌊Y⌋₊).filter
        fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W] ∧ r ∣ q - 1).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcast.trans_eq (Finset.sum_congr rfl fun r hr ↦ ?_)
  rcases mem_primeRange.1 hr with ⟨⟨_, hrp⟩, hr_gt⟩
  have hWr : W < r := by exact_mod_cast hWY.trans hr_gt
  rw [card_primes_mod_dvd_eq_primeCountingMod Y (prime_coprime_of_lt hW hrp hWr)]

private lemma sum_inv_pred_primes_Ioc_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ r ∈ primeRange A B, (1 / ((r - 1 : ℕ) : ℝ)) ≤
      (1 + 2 / A) * (Real.log (Real.log B / Real.log A) + 30 / Real.log A) := by
  have hA0 : 0 < A := by linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hdiff_set : primeRange A B = Nat.primesLE ⌊B⌋₊ \ Nat.primesLE ⌊A⌋₊ := by
    ext r
    simp only [mem_primeRange, Finset.mem_sdiff, Nat.mem_primesLE]
    refine ⟨fun ⟨h1, hAr⟩ ↦ ⟨h1, fun ⟨hrA, _⟩ ↦ by linarith [(Nat.le_floor_iff hA0.le).1 hrA]⟩,
      fun ⟨h1, hnot⟩ ↦ ⟨h1, ?_⟩⟩
    by_contra hle; push Not at hle; exact hnot ⟨Nat.le_floor hle, h1.2⟩
  have hsum_inv : ∑ r ∈ primeRange A B, (1 / (r : ℝ)) =
      EulerProduct.mertensSecondSum B - EulerProduct.mertensSecondSum A := by
    rw [hdiff_set, Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hAB)),
      EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
  have hM_A := abs_le.1
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hA)
  have hM_B := abs_le.1
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le (hA.trans hAB))
  have h15 : 15 / Real.log B ≤ 15 / Real.log A :=
    div_le_div_of_nonneg_left (by norm_num) hlogA_pos (Real.log_le_log hA0 hAB)
  have h30 : 30 / Real.log A = 15 / Real.log A + 15 / Real.log A := by ring
  have hsum_inv_le : ∑ r ∈ primeRange A B, (1 / (r : ℝ)) ≤
      Real.log (Real.log B / Real.log A) + 30 / Real.log A := by
    rw [hsum_inv, Real.log_div hlogB_pos.ne' hlogA_pos.ne', h30]; linarith
  have hterm : ∀ r ∈ primeRange A B,
      (1 / ((r - 1 : ℕ) : ℝ)) ≤ (1 + 2 / A) * (1 / (r : ℝ)) := by
    intro r hr
    rcases mem_primeRange.1 hr with ⟨⟨_, hrp⟩, hAr⟩
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrp.two_le
    rw [Nat.cast_sub (by have := hrp.two_le; omega), Nat.cast_one,
      mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiv_ge : 1 ≤ 2 / A * ((r : ℝ) - 1) := by
      rw [div_mul_eq_mul_div, one_le_div hA0]; linarith
    nlinarith
  exact ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum])).trans
    (mul_le_mul_of_nonneg_left hsum_inv_le (by positivity))

private lemma eventually_log_mul_exp_neg_sqrt_log_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, Real.log Y * Real.exp (-c * Real.sqrt (Real.log Y)) ≤ ε := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((max 1 (27 / (c ^ 3 * ε))) ^ 2))] with Y hY
  set u := Real.sqrt (Real.log Y)
  have hM_pos : 0 < max 1 (27 / (c ^ 3 * ε)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_ge : max 1 (27 / (c ^ 3 * ε)) ≤ u := by
    rw [← Real.sqrt_sq hM_pos.le]; exact Real.sqrt_le_sqrt hY
  have hu_pos : 0 < u := lt_of_lt_of_le hM_pos hu_ge
  have hexp_ge : (c * u / 3) ^ 3 ≤ Real.exp (c * u) := by
    have h3 := pow_le_pow_left₀ (by positivity)
      (show c * u / 3 ≤ Real.exp (c * u / 3) by linarith [Real.add_one_le_exp (c * u / 3)]) 3
    rwa [← Real.exp_natCast_mul, show (3 : ℕ) * (c * u / 3) = c * u by push_cast; ring] at h3
  have hexp_neg : Real.exp (-c * u) ≤ 27 / (c ^ 3 * u ^ 3) := by
    rw [show -c * u = -(c * u) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith [show 27 * (c * u / 3) ^ 3 = c ^ 3 * u ^ 3 by ring,
      mul_le_mul_of_nonneg_left hexp_ge (show (0 : ℝ) ≤ 27 by norm_num)]
  have h27 : 27 / (c ^ 3 * u) ≤ ε := by
    have hge2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hu_ge)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlogY : Real.log Y = u ^ 2 := (Real.sq_sqrt (by nlinarith)).symm
  rw [hlogY]
  exact ((mul_le_mul_of_nonneg_left hexp_neg (by positivity)).trans_eq
    (by field_simp [hu_pos.ne', hc.ne'])).trans h27

private lemma eventually_log_log_div_log_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, Real.log (Real.log Y) / Real.log Y ≤ ε := by
  have hlim : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  exact (hlim.comp Real.tendsto_log_atTop).eventually (Iic_mem_nhds hε)

private lemma eventually_rpow_log_le_rpow {α B C : ℝ} (hα : 0 < α) :
    ∀ᶠ Y : ℝ in atTop, C * (Real.log Y) ^ B ≤ Y ^ α := by
  have hmul : Tendsto (fun Y : ℝ ↦ C * ((Real.log Y) ^ B / Y ^ α)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop B hα).tendsto_div_nhds_zero.const_mul C
  filter_upwards [hmul.eventually (Iic_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)]
    with Y hY hY1
  have h1 : C * (Real.log Y) ^ B / Y ^ α ≤ 1 := by simpa [mul_div_assoc] using hY
  rwa [div_le_one (Real.rpow_pos_of_pos (by linarith) α)] at h1

private lemma eventually_logIntegral_bounds :
    ∀ᶠ Y : ℝ in atTop,
      (1 - 1 / 2000 : ℝ) * (Y / Real.log Y) ≤ TauCeti.Real.logIntegral Y ∧
      TauCeti.Real.logIntegral Y ≤ (1 + 1 / 1000 : ℝ) * (Y / Real.log Y) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (200000 : ℝ))] with Y hY4 hlog
  have hli := Real.abs_logIntegralPow_sub_div_le_of_mem_Icc (β := 1) (by norm_num) (by norm_num) hY4
  rw [Real.logIntegralPow_one_eq_logIntegral, Real.rpow_one, one_mul, abs_le] at hli
  have hlog_pos : 0 < Real.log Y := by linarith
  have hstep : 100 / Real.log Y ≤ 1 / 2000 := by
    rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
  have herr : 100 * (Y / Real.log Y ^ 2) ≤ (1 / 2000 : ℝ) * (Y / Real.log Y) :=
    (mul_le_mul_of_nonneg_right hstep (by positivity)).trans_eq' (by field_simp [hlog_pos.ne'])
  constructor <;> linarith

/-! ### Private Main Term, Range 1, and Range 2 Bounds -/

private lemma eventually_main_term_ge {W c : ℕ} (hW : 1 ≤ W) (hc : c.Coprime W) :
    ∀ᶠ Y : ℝ in atTop,
      (999 / 1000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) ≤
        (Nat.primeCountingMod Y W (c : ℤ) : ℝ) := by
  obtain ⟨c₃, hc₃_pos, hSW⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, hC_pos, hSW1⟩ := hSW 1 zero_lt_one
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (W : ℝ)),
    eventually_logIntegral_bounds,
    eventually_log_mul_exp_neg_sqrt_log_le hc₃_pos
      (show (0 : ℝ) < 1 / (2000 * C * (W.totient : ℝ)) by positivity)]
    with Y hY4 hWlog hli hdecay
  have hlog_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hSW_Y := abs_le.1 (hSW1 Y (by linarith) W hW (by simpa using hWlog) (c : ℤ) hc.isCoprime)
  have hmul : C * (W.totient : ℝ) *
      (Real.log Y * Real.exp (-c₃ * Real.sqrt (Real.log Y))) ≤ 1 / 2000 :=
    (mul_le_mul_of_nonneg_left hdecay (by positivity)).trans_eq
      (by field_simp [hC_pos.ne', htot_pos.ne'])
  have herr_le : C * Y * Real.exp (-c₃ * Real.sqrt (Real.log Y)) ≤
      (1 / 2000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) :=
    (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq'
      (by field_simp [htot_pos.ne', hlog_pos.ne'])
  have hli_div : (1 - 1 / 2000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) ≤
      TauCeti.Real.logIntegral Y / (W.totient : ℝ) := by
    simpa [mul_div_assoc, div_div, mul_comm] using div_le_div_of_nonneg_right hli.1 htot_pos.le
  linarith

private lemma totient_mul_prime_cast {W r : ℕ} (hrp : r.Prime) (hrW : r.Coprime W) :
    ((r * W).totient : ℝ) = ((r - 1 : ℕ) : ℝ) * (W.totient : ℝ) := by
  rw [Nat.totient_mul hrW, Nat.totient_prime hrp, Nat.cast_mul]

private lemma sqrt_div_le_sqrt {W : ℕ} (hW : 1 ≤ W) {Y B : ℝ}
    (hlog : 1 ≤ Real.log Y) (hB : 0 ≤ B) :
    Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B) ≤ Real.sqrt Y := by
  have h1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have h2 : (1 : ℝ) ≤ (Real.log Y) ^ B := Real.one_le_rpow hlog hB
  exact (div_le_iff₀ (by positivity)).2
    (le_mul_of_one_le_right (Real.sqrt_nonneg Y) (by nlinarith))

private lemma sqrt_div_ge_of_rpow_le {W : ℕ} (hW : 1 ≤ W) {Y B K : ℝ}
    (hY : 1 ≤ Y) (hlog : 0 < Real.log Y)
    (hbig : K * (W : ℝ) * (Real.log Y) ^ B ≤ Y ^ (1 / 4 : ℝ)) :
    K ≤ Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B) := by
  have hY_pos : 0 < Y := by linarith
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hsqrt : Real.sqrt Y = Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]; norm_num
  refine (le_div_iff₀ (by positivity)).2 ?_
  calc
    K * ((W : ℝ) * (Real.log Y) ^ B) = K * (W : ℝ) * (Real.log Y) ^ B := by ring
    _ ≤ Y ^ (1 / 4 : ℝ) := hbig
    _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hY (by norm_num))
    _ = Real.sqrt Y := hsqrt.symm

private lemma log_sqrt_div_eq {W : ℕ} (hW : 1 ≤ W) {Y B : ℝ}
    (hY : 0 < Y) (hlog : 0 < Real.log Y) :
    Real.log (Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)) =
      (1 / 2 : ℝ) * Real.log Y - Real.log (W : ℝ) - B * Real.log (Real.log Y) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  rw [Real.log_div (Real.sqrt_pos.2 hY).ne' (by positivity), Real.log_sqrt hY.le,
    Real.log_mul hW_pos.ne' (Real.rpow_pos_of_pos hlog _).ne', Real.log_rpow hlog]; ring

private lemma bv_sum_err_le {W : ℕ} (hW : 1 ≤ W) {Y B C_BV M : ℝ}
    (hY2 : 2 ≤ Y) (hM : 0 < M) (hlog_sq : C_BV * (W.totient : ℝ) * M ≤ (Real.log Y) ^ (2 : ℝ))
    (hBV : ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt Y / (Real.log Y) ^ B⌋₊,
      Nat.maxPrimeCountingLiModErrorInterval Y q ≤ C_BV * Y / (Real.log Y) ^ (3 : ℝ))
    (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r ∧ r ≤ ⌊Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)⌋₊) :
    (∑ r ∈ S, Nat.maxPrimeCountingLiModErrorInterval Y (r * W)) ≤
      (1 / M) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hlog_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  set Q₁ := Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)
  have hmaps : ∀ r ∈ S, r * W ∈ Finset.Icc 1 ⌊Real.sqrt Y / (Real.log Y) ^ B⌋₊ := fun r hr ↦ by
    rcases hS r hr with ⟨hr1, hrQ1⟩
    have hQ1_nn : 0 ≤ Q₁ := by
      by_contra hlt; push Not at hlt; rw [Nat.floor_of_nonpos hlt.le] at hrQ1; omega
    have hrQ1_r : (r : ℝ) ≤ Q₁ := (Nat.le_floor_iff hQ1_nn).1 hrQ1
    have hQ1W : Q₁ * (W : ℝ) = Real.sqrt Y / (Real.log Y) ^ B := by
      dsimp [Q₁]; field_simp [hW_pos.ne']
    exact Finset.mem_Icc.2 ⟨Nat.mul_pos (by omega) (by omega),
      Nat.le_floor (by push_cast; nlinarith)⟩
  have hsub : (∑ r ∈ S, Nat.maxPrimeCountingLiModErrorInterval Y (r * W)) ≤
      ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt Y / (Real.log Y) ^ B⌋₊,
        Nat.maxPrimeCountingLiModErrorInterval Y d := by
    rw [← Finset.sum_image (f := fun d ↦ Nat.maxPrimeCountingLiModErrorInterval Y d)
      (g := (· * W)) fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps)
      fun d _ _ ↦ Nat.maxPrimeCountingLiModErrorInterval_nonneg Y d
  have hpow3 : (Real.log Y) ^ (3 : ℝ) = Real.log Y * (Real.log Y) ^ (2 : ℝ) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hlog_pos, Real.rpow_one]
  have hlog2_pos : 0 < (Real.log Y) ^ (2 : ℝ) := Real.rpow_pos_of_pos hlog_pos 2
  have hfrac : C_BV / (Real.log Y) ^ (2 : ℝ) ≤ 1 / (M * (W.totient : ℝ)) := by
    rw [div_le_div_iff₀ hlog2_pos (by positivity)]; linarith
  refine (hsub.trans hBV).trans ?_
  calc
    C_BV * Y / (Real.log Y) ^ (3 : ℝ) = (C_BV / (Real.log Y) ^ (2 : ℝ)) * (Y / Real.log Y) := by
      rw [hpow3]; field_simp [hlog_pos.ne', hlog2_pos.ne']
    _ ≤ (1 / (M * (W.totient : ℝ))) * (Y / Real.log Y) :=
      mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = (1 / M) * (Y / ((W.totient : ℝ) * Real.log Y)) := by ring

private lemma eventually_range1_le {W c : ℕ} (hW : 1 ≤ W) (hc : c.Coprime W)
    {B C_BV : ℝ} (hB : 0 < B)
    (hBV : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C_BV * x / (Real.log x) ^ (3 : ℝ)) :
    ∀ᶠ Y : ℝ in atTop,
      (∑ r ∈ primeRange (Y ^ (23 / 50 : ℝ)) (Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)),
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (875 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 50)).eventually
      (eventually_gt_atTop (max 2000 (W : ℝ))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1000000 : ℝ)),
    eventually_logIntegral_bounds,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (C_BV * (W.totient : ℝ) * 10000))]
    with Y hY4 hY23 hlog hli hBV_small
  set Q₁ := Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)
  set R₁ := primeRange (Y ^ (23 / 50 : ℝ)) Q₁
  have hY_pos : 0 < Y := by linarith
  have hlog_pos : 0 < Real.log Y := by linarith
  have hW_lt : (W : ℝ) < Y ^ (23 / 50 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hY23
  have h2000_lt : (2000 : ℝ) < Y ^ (23 / 50 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hY23
  have hQ₁_le_sqrt : Q₁ ≤ Real.sqrt Y := sqrt_div_le_sqrt hW (by linarith) hB.le
  have hpt : ∀ r ∈ R₁, (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ) ≤
      TauCeti.Real.logIntegral Y / (((r - 1 : ℕ) : ℝ) * (W.totient : ℝ)) +
        Nat.maxPrimeCountingLiModErrorInterval Y (r * W) := fun r hr ↦ by
    rcases mem_primeRange.1 hr with ⟨⟨_, hrp⟩, hr_gt⟩
    have hrW : r.Coprime W := prime_coprime_of_lt hW hrp (by exact_mod_cast hW_lt.trans hr_gt)
    have habs := abs_le.1
      (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
        (x := Y) (y := Y) (by linarith) le_rfl (Nat.mul_pos hrp.pos (by omega))
        (crtResidue_isCoprime hc hrW))
    rw [totient_mul_prime_cast hrp hrW] at habs; linarith
  have hsum_split : (∑ r ∈ R₁, (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (TauCeti.Real.logIntegral Y / (W.totient : ℝ)) * (∑ r ∈ R₁, 1 / ((r - 1 : ℕ) : ℝ)) +
      ∑ r ∈ R₁, Nat.maxPrimeCountingLiModErrorInterval Y (r * W) := by
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at h1
    exact h1.trans_eq (by
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hBV_err := bv_sum_err_le hW (by linarith) (M := 10000) (by norm_num) hBV_small
    (hBV Y (by linarith) _ le_rfl) R₁ fun r hr ↦
      ⟨(mem_primeRange.1 hr).1.2.one_le, (mem_primeRange.1 hr).1.1⟩
  have hsum_inv_R₁ : (∑ r ∈ R₁, 1 / ((r - 1 : ℕ) : ℝ)) ≤
      (1 + 1 / 1000 : ℝ) * (2 / 23 + 1 / 10000 : ℝ) := by
    have hR₁_sub : R₁ ⊆ primeRange (Y ^ (23 / 50 : ℝ)) (Real.sqrt Y) := fun r hr ↦ by
      rcases mem_primeRange.1 hr with ⟨⟨h1, h2⟩, h3⟩
      exact mem_primeRange.2 ⟨⟨h1.trans (Nat.floor_mono hQ₁_le_sqrt), h2⟩, h3⟩
    have h23_le : Y ^ (23 / 50 : ℝ) ≤ Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hM := (Finset.sum_le_sum_of_subset_of_nonneg hR₁_sub fun _ _ _ ↦ by positivity).trans
      (sum_inv_pred_primes_Ioc_le (by linarith) h23_le)
    rw [show Real.log (Real.sqrt Y) / Real.log (Y ^ (23 / 50 : ℝ)) = 25 / 23 by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hY_pos, Real.log_rpow hY_pos]
      field_simp [hlog_pos.ne']; norm_num] at hM
    have hlog_ub : Real.log (25 / 23 : ℝ) ≤ 2 / 23 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 / 23 by norm_num)]
    have h30_ub : 30 / Real.log (Y ^ (23 / 50 : ℝ)) ≤ 1 / 10000 := by
      rw [Real.log_rpow hY_pos, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2_ub : 2 / Y ^ (23 / 50 : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hnn : 0 ≤ Real.log (25 / 23 : ℝ) + 30 / Real.log (Y ^ (23 / 50 : ℝ)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 25 / 23 by norm_num)
      have : 0 ≤ 30 / Real.log (Y ^ (23 / 50 : ℝ)) := by rw [Real.log_rpow hY_pos]; positivity
      linarith
    exact hM.trans (mul_le_mul (by linarith) (by linarith) hnn (by norm_num))
  have hli_div : TauCeti.Real.logIntegral Y / (W.totient : ℝ) ≤
      (1 + 1 / 1000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
    simpa [mul_div_assoc, div_div, mul_comm] using div_le_div_of_nonneg_right hli.2 htot_pos.le
  have hmain := mul_le_mul hli_div hsum_inv_R₁ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by positivity)
  have hnum : (1 + 1 / 1000 : ℝ) * ((1 + 1 / 1000 : ℝ) * (2 / 23 + 1 / 10000 : ℝ)) +
      1 / 10000 ≤ 875 / 10000 := by norm_num
  have hfac_nn : 0 ≤ Y / ((W.totient : ℝ) * Real.log Y) := by positivity
  exact (show _ ≤ ((1 + 1 / 1000 : ℝ) * ((1 + 1 / 1000 : ℝ) * (2 / 23 + 1 / 10000 : ℝ)) +
      1 / 10000) * (Y / ((W.totient : ℝ) * Real.log Y)) by linarith).trans
    (mul_le_mul_of_nonneg_right hnum hfac_nn)

private lemma eventually_range2_le {W c : ℕ} (hW : 1 ≤ W) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ Y : ℝ in atTop,
      (∑ r ∈ primeRange (Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)) (Real.sqrt Y),
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (5 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
  obtain ⟨Y_BT, _, hBT⟩ := Nat.primeCountingMod_le_two_add_eps_mul (ε := 1 / 2) (by norm_num)
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (eventually_ge_atTop (max Y_BT (W : ℝ))),
    eventually_rpow_log_le_rpow (α := 1 / 4) (B := B) (C := max 2 (W : ℝ) * (W : ℝ)) (by norm_num),
    eventually_log_log_div_log_le (ε := 1 / (400000 * B)) (by positivity),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 40000000 (40000000 * Real.log (W : ℝ) + 40000000)))]
    with Y hY4 hYquarter hQ1_big hll hlog
  set Q₁ := Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)
  set R₂ := primeRange Q₁ (Real.sqrt Y)
  have hY_pos : 0 < Y := by linarith
  have h40m : 40000000 ≤ Real.log Y := (le_max_left _ _).trans hlog
  have hlog_pos : 0 < Real.log Y := by linarith
  have hQ₁_ge_max : max 2 (W : ℝ) ≤ Q₁ := sqrt_div_ge_of_rpow_le hW (by linarith) hlog_pos hQ1_big
  have hQ₁_ge2 : 2 ≤ Q₁ := (le_max_left _ _).trans hQ₁_ge_max
  have hQ₁_le_sqrt : Q₁ ≤ Real.sqrt Y := sqrt_div_le_sqrt hW (by linarith) hB.le
  have hpt : ∀ r ∈ R₂, (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ) ≤
      10 * (Y / ((W.totient : ℝ) * Real.log Y)) * (1 / ((r - 1 : ℕ) : ℝ)) := fun r hr ↦ by
    rcases mem_primeRange.1 hr with ⟨⟨hr_fl, hrp⟩, hQ₁_lt⟩
    have hrW : r.Coprime W := prime_coprime_of_lt hW hrp
      (by exact_mod_cast lt_of_le_of_lt ((le_max_right _ _).trans hQ₁_ge_max) hQ₁_lt)
    have hr_le : (r : ℝ) ≤ Real.sqrt Y := (Nat.le_floor_iff (Real.sqrt_nonneg Y)).1 hr_fl
    have hY_div_ge : Y ^ (1 / 4 : ℝ) ≤ Y / ((r * W : ℕ) : ℝ) := by
      have hrW_pos : (0 : ℝ) < ((r * W : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hrp.pos (by omega)
      have hprod_le : ((r * W : ℕ) : ℝ) ≤ Y ^ (3 / 4 : ℝ) := by
        push_cast
        exact (mul_le_mul hr_le ((le_max_right _ _).trans hYquarter) hW_pos.le
          (Real.sqrt_nonneg Y)).trans_eq
          (by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]; norm_num)
      rw [le_div_iff₀ hrW_pos]
      exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq
        (by rw [← Real.rpow_add hY_pos]; norm_num)
    have hBT_r := hBT (r * W) (Nat.mul_pos hrp.pos (by omega)) (crtResidue W c r : ℤ) Y
      (((le_max_left _ _).trans hYquarter).trans hY_div_ge)
    have hlog_div : (1 / 4 : ℝ) * Real.log Y ≤ Real.log (Y / ((r * W : ℕ) : ℝ)) := by
      rw [← Real.log_rpow hY_pos]; exact Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hY_div_ge
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
      have := hrp.two_le; exact_mod_cast (show 0 < r - 1 by omega)
    rw [totient_mul_prime_cast hrp hrW] at hBT_r
    have hstep := div_le_div_of_nonneg_left hY_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hlog_div (show 0 ≤ ((r - 1 : ℕ) : ℝ) * (W.totient : ℝ) by
        positivity))
    exact (hBT_r.trans (mul_le_mul_of_nonneg_left hstep (by norm_num))).trans_eq
      (by field_simp [htot_pos.ne', hlog_pos.ne', hr1_pos.ne']; ring)
  have hlogQ₁_eq := log_sqrt_div_eq hW (B := B) hY_pos hlog_pos
  have hWlog_small : Real.log (W : ℝ) ≤ (1 / 40000000 : ℝ) * Real.log Y := by
    linarith [(le_max_right _ _).trans hlog]
  have hBlog_small : B * Real.log (Real.log Y) ≤ (1 / 400000 : ℝ) * Real.log Y :=
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog_pos).1 hll) hB.le).trans_eq
      (by field_simp [hB.ne'])
  have hlogQ₁_ge : (1 / 4 : ℝ) * Real.log Y ≤ Real.log Q₁ := by rw [hlogQ₁_eq]; linarith
  have hlogQ₁_pos : 0 < Real.log Q₁ := by linarith
  have hsum_inv_le : (∑ r ∈ R₂, 1 / ((r - 1 : ℕ) : ℝ)) ≤ 5 / 100000 := by
    have hM := sum_inv_pred_primes_Ioc_le hQ₁_ge2 hQ₁_le_sqrt
    have hfac : 1 + 2 / Q₁ ≤ 2 := by linarith [(div_le_one (by linarith)).2 hQ₁_ge2]
    have hrat_ub : Real.log (Real.log (Real.sqrt Y) / Real.log Q₁) ≤
        (Real.log (W : ℝ) + B * Real.log (Real.log Y)) / Real.log Q₁ := by
      have hdiff : Real.log (Real.sqrt Y) / Real.log Q₁ - 1 =
          (Real.log (W : ℝ) + B * Real.log (Real.log Y)) / Real.log Q₁ := by
        rw [Real.log_sqrt hY_pos.le, div_sub_one hlogQ₁_pos.ne', hlogQ₁_eq]; ring
      linarith [Real.log_le_sub_one_of_pos
        (show 0 < Real.log (Real.sqrt Y) / Real.log Q₁ by rw [Real.log_sqrt hY_pos.le]; positivity)]
    have hbr_le : Real.log (Real.log (Real.sqrt Y) / Real.log Q₁) + 30 / Real.log Q₁ ≤
        5 / 200000 := by
      have hnn : 0 ≤ Real.log (W : ℝ) + B * Real.log (Real.log Y) + 30 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (W : ℝ) by exact_mod_cast hW)
        have := Real.log_nonneg (show (1 : ℝ) ≤ Real.log Y by linarith); positivity
      calc
        Real.log (Real.log (Real.sqrt Y) / Real.log Q₁) + 30 / Real.log Q₁
            ≤ (Real.log (W : ℝ) + B * Real.log (Real.log Y) + 30) / Real.log Q₁ := by
              rw [add_div]; linarith
        _ ≤ (Real.log (W : ℝ) + B * Real.log (Real.log Y) + 30) / ((1 / 4 : ℝ) * Real.log Y) :=
              div_le_div_of_nonneg_left hnn (by positivity) hlogQ₁_ge
        _ ≤ ((5 / 800000 : ℝ) * Real.log Y) / ((1 / 4 : ℝ) * Real.log Y) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 5 / 200000 := by field_simp [hlog_pos.ne']; norm_num
    have hbr_nn : 0 ≤ Real.log (Real.log (Real.sqrt Y) / Real.log Q₁) + 30 / Real.log Q₁ := by
      have h1 : 1 ≤ Real.log (Real.sqrt Y) / Real.log Q₁ :=
        (one_le_div hlogQ₁_pos).2 (Real.log_le_log (by linarith) hQ₁_le_sqrt)
      linarith [Real.log_nonneg h1, show 0 ≤ 30 / Real.log Q₁ by positivity]
    exact (hM.trans (mul_le_mul hfac hbr_le hbr_nn (by norm_num))).trans_eq (by norm_num)
  exact ((Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum])).trans
    ((mul_le_mul_of_nonneg_left hsum_inv_le (by positivity)).trans_eq (by ring))

/-! ### Private Range 3: Chebyshev Double-Counting and Brun–Titchmarsh Integral -/

private lemma sum_log_primeFactors_le_log {q : ℕ} (hq : q.Prime) :
    ∑ r ∈ (q - 1).primeFactors, Real.log (r : ℝ) ≤ Real.log (q : ℝ) := by
  have hprod_le : ∏ r ∈ (q - 1).primeFactors, r ≤ q - 1 :=
    Nat.le_of_dvd (by have := hq.two_le; omega) (Nat.prod_primeFactors_dvd (q - 1))
  have hprod_pos : (0 : ℝ) < ∏ r ∈ (q - 1).primeFactors, (r : ℝ) :=
    Finset.prod_pos fun r hr ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
  rw [← Real.log_prod fun r hr ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero]
  refine Real.log_le_log hprod_pos ?_
  have hcast : ((∏ r ∈ (q - 1).primeFactors, r : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hprod_le
  rw [Nat.cast_prod] at hcast
  have hle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  linarith

private lemma sum_log_primeCountingMod_disjoint_le (Y : ℝ) {W c : ℕ}
    {R_lo R_hi : Finset ℕ} (hdisj : Disjoint R_lo R_hi)
    (hlo : ∀ r ∈ R_lo, r.Prime ∧ r.Coprime W)
    (hhi : ∀ r ∈ R_hi, r.Prime ∧ r.Coprime W) :
    (∑ r ∈ R_lo, Real.log (r : ℝ) *
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) +
      (∑ r ∈ R_hi, Real.log (r : ℝ) *
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      Chebyshev.thetaIntMod Y W (c : ℤ) := by
  let P := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W]
  have htheta : Chebyshev.thetaIntMod Y W (c : ℤ) = ∑ q ∈ P, Real.log (q : ℝ) := by
    rw [Chebyshev.thetaIntMod_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp only [P, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Int.natCast_modEq_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩
  have hswap : ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ r.Coprime W) →
      (∑ r ∈ R, Real.log (r : ℝ) *
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) =
      ∑ q ∈ P, ∑ r ∈ R.filter (fun r ↦ r ∣ q - 1), Real.log (r : ℝ) := by
    intro R hR
    calc
      ∑ r ∈ R, Real.log (r : ℝ) * (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)
          = ∑ r ∈ R, Real.log (r : ℝ) * ((P.filter fun q ↦ r ∣ q - 1).card : ℝ) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have heq : P.filter (fun q ↦ r ∣ q - 1) =
                (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W] ∧ r ∣ q - 1 := by
              ext q; simp only [P, Finset.mem_filter]; tauto
            rw [heq, card_primes_mod_dvd_eq_primeCountingMod Y (hR r hr).2]
      _ = ∑ r ∈ R, ∑ q ∈ P, if r ∣ q - 1 then Real.log (r : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ q ∈ P, ∑ r ∈ R.filter (fun r ↦ r ∣ q - 1), Real.log (r : ℝ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  rw [hswap R_lo hlo, hswap R_hi hhi, htheta, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hqp : q.Prime := (Finset.mem_filter.1 hq).2.1
  have hq1_ne : q - 1 ≠ 0 := by have := hqp.two_le; omega
  rw [← Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hsub : R_lo.filter (fun r ↦ r ∣ q - 1) ∪ R_hi.filter (fun r ↦ r ∣ q - 1) ⊆
      (q - 1).primeFactors := by
    intro r hr
    simp only [Finset.mem_union, Finset.mem_filter] at hr
    rw [Nat.mem_primeFactors]
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(hlo r h1).1, h2, hq1_ne⟩
    · exact ⟨(hhi r h1).1, h2, hq1_ne⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ ?_).trans
    (sum_log_primeFactors_le_log hqp)
  exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_le)

private lemma eventually_chebyshev_range3_le {W c : ℕ} (hW : 1 ≤ W) (hc : c.Coprime W)
    {B C_BV : ℝ} (hB : 0 < B)
    (hBV : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C_BV * x / (Real.log x) ^ (3 : ℝ)) :
    ∀ᶠ Y : ℝ in atTop,
      ((61 / 100 : ℝ) * Real.log Y)⁻¹ *
        (∑ r ∈ primeRange (Real.sqrt Y) Y,
          Real.log (r : ℝ) * (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (8230 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
  obtain ⟨c_sw, hc_sw_pos, hSW_th⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod_exp_error
  obtain ⟨C_sw, hC_sw_pos, hSW_th1⟩ := hSW_th 1 zero_lt_one
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  let K_W : ℝ := ∑ p ∈ Nat.primesLE W, Real.log (p : ℝ) / (p : ℝ)
  filter_upwards [eventually_ge_atTop (max 4 ((W : ℝ) ^ 2 + 1)),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max (W : ℝ) (8000 * (Real.log (W : ℝ) + 7 + K_W + 1)))),
    eventually_logIntegral_bounds,
    eventually_rpow_log_le_rpow (α := 1 / 4) (B := B) (C := 2 * (W : ℝ)) (by norm_num),
    eventually_log_log_div_log_le (ε := 1 / (8000 * B)) (by positivity),
    eventually_log_mul_exp_neg_sqrt_log_le hc_sw_pos
      (show (0 : ℝ) < 1 / (1000 * C_sw * (W.totient : ℝ)) by positivity),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (C_BV * (W.totient : ℝ) * 2000))]
    with Y hY_big hlog hli hQ1_big hll_Y hsw_Y hBV_small
  set Q₁ := Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)
  set R_lo := (Nat.primesLE ⌊Q₁⌋₊).filter fun r : ℕ ↦ W < r
  set R_hi := primeRange (Real.sqrt Y) Y
  have hY4 : 4 ≤ Y := (le_max_left _ _).trans hY_big
  have hY_pos : 0 < Y := by linarith
  have hlogW_le : (W : ℝ) ≤ Real.log Y := (le_max_left _ _).trans hlog
  have hlog_ge1 : 1 ≤ Real.log Y := le_trans (by exact_mod_cast hW) hlogW_le
  have hlog_pos : 0 < Real.log Y := by linarith
  have hQ₁_ge2 : 2 ≤ Q₁ := sqrt_div_ge_of_rpow_le hW (by linarith) hlog_pos hQ1_big
  have hQ₁_le_sqrt : Q₁ ≤ Real.sqrt Y := sqrt_div_le_sqrt hW hlog_ge1 hB.le
  have hdisj : Disjoint R_lo R_hi := Finset.disjoint_left.2 fun r hr_lo hr_hi ↦ by
    simp only [R_lo, Finset.mem_filter, Nat.mem_primesLE] at hr_lo
    linarith [(Nat.le_floor_iff (by linarith)).1 hr_lo.1.1, (mem_primeRange.1 hr_hi).2, hQ₁_le_sqrt]
  have hlo_cop : ∀ r ∈ R_lo, r.Prime ∧ r.Coprime W := fun r hr ↦ by
    simp only [R_lo, Finset.mem_filter, Nat.mem_primesLE] at hr
    exact ⟨hr.1.2, prime_coprime_of_lt hW hr.1.2 hr.2⟩
  have hhi_cop : ∀ r ∈ R_hi, r.Prime ∧ r.Coprime W := fun r hr ↦ by
    rcases mem_primeRange.1 hr with ⟨⟨_, hrp⟩, hr_gt⟩
    have hW_lt : (W : ℝ) < Real.sqrt Y := by
      rw [← Real.sqrt_sq hW_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [(le_max_right _ _).trans hY_big])
    exact ⟨hrp, prime_coprime_of_lt hW hrp (by exact_mod_cast hW_lt.trans hr_gt)⟩
  have hdouble := sum_log_primeCountingMod_disjoint_le Y (c := c) hdisj hlo_cop hhi_cop
  have htheta_ub : Chebyshev.thetaIntMod Y W (c : ℤ) ≤
      (1 + 1 / 1000 : ℝ) * (Y / (W.totient : ℝ)) := by
    have hSW_Y := abs_le.1 (hSW_th1 Y (by linarith) W hW (by simpa using hlogW_le)
      (c : ℤ) hc.isCoprime)
    have hexp_le : Real.exp (-c_sw * Real.sqrt (Real.log Y)) ≤
        1 / (1000 * C_sw * (W.totient : ℝ)) :=
      (le_mul_of_one_le_left (Real.exp_pos _).le hlog_ge1).trans hsw_Y
    have herr : C_sw * Y * Real.exp (-c_sw * Real.sqrt (Real.log Y)) ≤
        (1 / 1000 : ℝ) * (Y / (W.totient : ℝ)) :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
        (by field_simp [hC_sw_pos.ne', htot_pos.ne'])
    linarith
  have hlo_lb : (1 / 2 - 1 / 1000 : ℝ) * (Y / (W.totient : ℝ)) ≤
      ∑ r ∈ R_lo, Real.log (r : ℝ) *
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ) := by
    have hpt : ∀ r ∈ R_lo,
        (TauCeti.Real.logIntegral Y / (W.totient : ℝ)) * (Real.log (r : ℝ) / (r : ℝ)) -
          Real.log Y * Nat.maxPrimeCountingLiModErrorInterval Y (r * W) ≤
        Real.log (r : ℝ) * (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ) :=
      fun r hr ↦ by
        rcases hlo_cop r hr with ⟨hrp, hrW⟩
        simp only [R_lo, Finset.mem_filter, Nat.mem_primesLE] at hr
        have habs := abs_le.1
          (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
            (x := Y) (y := Y) (by linarith) le_rfl (Nat.mul_pos hrp.pos (by omega))
            (crtResidue_isCoprime hc hrW))
        rw [totient_mul_prime_cast hrp hrW] at habs
        have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hrp.one_le)
        have hlogr_le : Real.log (r : ℝ) ≤ Real.log Y := by
          refine Real.log_le_log (by exact_mod_cast hrp.pos) ?_
          have hr_le : (r : ℝ) ≤ Q₁ := (Nat.le_floor_iff (by linarith)).1 hr.1.1
          have hsqrt_le : Real.sqrt Y ≤ Y := by rw [Real.sqrt_le_left hY_pos.le]; nlinarith
          linarith
        have hli_nn : 0 ≤ TauCeti.Real.logIntegral Y := by
          linarith [hli.1, show (0 : ℝ) ≤ (1 - 1 / 2000 : ℝ) * (Y / Real.log Y) by positivity]
        have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
          have := hrp.two_le; exact_mod_cast (show 0 < r - 1 by omega)
        have hinv_ge : (1 : ℝ) / (r : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hr1_pos (by exact_mod_cast Nat.sub_le r 1)
        have h1 := mul_le_mul_of_nonneg_left hinv_ge
          (show 0 ≤ Real.log (r : ℝ) * (TauCeti.Real.logIntegral Y / (W.totient : ℝ)) by
            positivity)
        have hmain_ge :
            (TauCeti.Real.logIntegral Y / (W.totient : ℝ)) * (Real.log (r : ℝ) / (r : ℝ)) ≤
            Real.log (r : ℝ) *
              (TauCeti.Real.logIntegral Y / (((r - 1 : ℕ) : ℝ) * (W.totient : ℝ))) := by
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
        have herr_le := mul_le_mul_of_nonneg_right hlogr_le
          (Nat.maxPrimeCountingLiModErrorInterval_nonneg Y (r * W))
        have hmul := mul_le_mul_of_nonneg_left habs.1 hlogr_nn
        linarith
    have hsum_ge := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
    have hmert1 : (1 / 2 - 1 / 4000 : ℝ) * Real.log Y ≤
        ∑ r ∈ R_lo, Real.log (r : ℝ) / (r : ℝ) := by
      have hM1 := abs_le.1 (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hQ₁_ge2)
      have hsub_u : Nat.primesLE ⌊Q₁⌋₊ ⊆ R_lo ∪ Nat.primesLE W := fun r hr ↦ by
        rw [Finset.mem_union]
        by_cases hWr : W < r
        · exact Or.inl (Finset.mem_filter.2 ⟨hr, hWr⟩)
        · exact Or.inr (Nat.mem_primesLE.2 ⟨by omega, (Nat.mem_primesLE.1 hr).2⟩)
      have hnn_all : ∀ r : ℕ, 0 ≤ Real.log (r : ℝ) / (r : ℝ) := fun r ↦ by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr0))
            (by positivity)
      have hle_sum : ∑ r ∈ Nat.primesLE ⌊Q₁⌋₊, Real.log (r : ℝ) / (r : ℝ) ≤
          (∑ r ∈ R_lo, Real.log (r : ℝ) / (r : ℝ)) + K_W :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun r _ _ ↦ hnn_all r).trans
          (sum_union_le_of_nonneg hnn_all)
      have hlogQ₁_eq := log_sqrt_div_eq hW (B := B) hY_pos hlog_pos
      have hBlog : B * Real.log (Real.log Y) ≤ (1 / 8000 : ℝ) * Real.log Y :=
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog_pos).1 hll_Y) hB.le).trans_eq
          (by field_simp [hB.ne'])
      have hconst : Real.log (W : ℝ) + 7 + K_W ≤ (1 / 8000 : ℝ) * Real.log Y := by
        linarith [(le_max_right _ _).trans hlog]
      linarith
    have hBV_err : Real.log Y * (∑ r ∈ R_lo, Nat.maxPrimeCountingLiModErrorInterval Y (r * W)) ≤
        (1 / 2000 : ℝ) * (Y / (W.totient : ℝ)) := by
      have hbase := bv_sum_err_le hW (by linarith) (M := 2000) (by norm_num) hBV_small
        (hBV Y (by linarith) _ le_rfl) R_lo fun r hr ↦ by
          simp only [R_lo, Finset.mem_filter, Nat.mem_primesLE] at hr
          exact ⟨hr.1.2.one_le, hr.1.1⟩
      exact (mul_le_mul_of_nonneg_left hbase hlog_pos.le).trans_eq (by field_simp [hlog_pos.ne'])
    have hli_div : (1 - 1 / 2000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) ≤
        TauCeti.Real.logIntegral Y / (W.totient : ℝ) := by
      simpa [mul_div_assoc, div_div, mul_comm] using div_le_div_of_nonneg_right hli.1 htot_pos.le
    have hmain_prod : (1 / 2 - 1 / 2000 : ℝ) * (Y / (W.totient : ℝ)) ≤
        (TauCeti.Real.logIntegral Y / (W.totient : ℝ)) *
          (∑ r ∈ R_lo, Real.log (r : ℝ) / (r : ℝ)) := by
      have hli_nn : 0 ≤ TauCeti.Real.logIntegral Y / (W.totient : ℝ) :=
        le_trans (mul_nonneg (by norm_num) (by positivity)) hli_div
      calc
        (1 / 2 - 1 / 2000 : ℝ) * (Y / (W.totient : ℝ))
            ≤ (1 - 1 / 2000 : ℝ) * (1 / 2 - 1 / 4000 : ℝ) * (Y / (W.totient : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 - 1 / 2000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) *
              ((1 / 2 - 1 / 4000 : ℝ) * Real.log Y) := by field_simp [hlog_pos.ne']
        _ ≤ _ := mul_le_mul hli_div hmert1 (mul_nonneg (by norm_num) hlog_pos.le) hli_nn
    linarith
  have hS_Cheb : (∑ r ∈ R_hi, Real.log (r : ℝ) *
      (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (1 / 2 + 1 / 500 : ℝ) * (Y / (W.totient : ℝ)) := by linarith
  calc
    ((61 / 100 : ℝ) * Real.log Y)⁻¹ * (∑ r ∈ R_hi, Real.log (r : ℝ) *
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ))
        ≤ ((61 / 100 : ℝ) * Real.log Y)⁻¹ * ((1 / 2 + 1 / 500 : ℝ) * (Y / (W.totient : ℝ))) :=
          mul_le_mul_of_nonneg_left hS_Cheb (inv_nonneg.2 (by positivity))
    _ = ((1 / 2 + 1 / 500 : ℝ) / (61 / 100 : ℝ)) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
          field_simp [hlog_pos.ne', htot_pos.ne']
    _ ≤ (8230 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma rat_brunTitchmarsh_sum_le :
    (∑ k ∈ Finset.range 22, ((22 - k : ℚ) / (((99 - k : ℚ) * (100 + k : ℚ))))) ≤
      258 / 10000 := by
  norm_num [Finset.sum_range_succ]

private lemma primeRange_subset_biUnion_steps {Y : ℝ} (hY : 1 ≤ Y) (m : ℕ) :
    primeRange (Y ^ ((100 : ℝ) / 200)) (Y ^ ((100 + (m : ℝ)) / 200)) ⊆
      (Finset.range m).biUnion fun k ↦
        primeRange (Y ^ ((100 + (k : ℝ)) / 200)) (Y ^ ((101 + (k : ℝ)) / 200)) := by
  induction m with
  | zero =>
    intro r hr
    rcases mem_primeRange.1 hr with ⟨⟨hr_fl, _⟩, hr_gt⟩
    have hr_le : (r : ℝ) ≤ Y ^ ((100 + ((0 : ℕ) : ℝ)) / 200) :=
      (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).1 hr_fl
    simp only [Nat.cast_zero, add_zero] at hr_le; linarith
  | succ m ih =>
    intro r hr
    rcases mem_primeRange.1 hr with ⟨⟨hr_fl, hrp⟩, hr_gt⟩
    have hr_le_succ : (r : ℝ) ≤ Y ^ ((100 + ((m + 1 : ℕ) : ℝ)) / 200) :=
      (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)).1 hr_fl
    by_cases hle : (r : ℝ) ≤ Y ^ ((100 + (m : ℝ)) / 200)
    · exact Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.range_mono (Nat.le_succ m))
        (ih (mem_primeRange.2 ⟨⟨Nat.le_floor hle, hrp⟩, hr_gt⟩))
    · push Not at hle
      refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m), ?_⟩
      rw [show (100 + ((m + 1 : ℕ) : ℝ)) / 200 = (101 + (m : ℝ)) / 200 by push_cast; ring]
        at hr_le_succ
      exact mem_primeRange.2 ⟨⟨Nat.le_floor hr_le_succ, hrp⟩, hle⟩

private lemma eventually_brunTitchmarsh_range3_le {W c : ℕ} (hW : 1 ≤ W) :
    ∀ᶠ Y : ℝ in atTop,
      (∑ r ∈ primeRange (Real.sqrt Y) (Y ^ (61 / 100 : ℝ)),
        (1 - Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y)) *
          (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (856 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
  obtain ⟨Y_BT, _, hBT⟩ := Nat.primeCountingMod_le_two_add_eps_mul (ε := 1 / 1000) (by norm_num)
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  filter_upwards [eventually_ge_atTop (4000000 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 100)).eventually
      (eventually_ge_atTop (max (Y_BT * (W : ℝ)) ((W : ℝ) + 1))),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max (2000 * Real.log (W : ℝ)) 20000000))]
    with Y hY4M hY39 hlog
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlog20M : 20000000 ≤ Real.log Y := (le_max_right _ _).trans hlog
  have hlog_pos : 0 < Real.log Y := by linarith
  have hsqrt_ge : 2000 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2000)]; exact Real.sqrt_le_sqrt (by linarith)
  have hW_lt_sqrt : (W : ℝ) < Real.sqrt Y := by
    have h1 : (W : ℝ) + 1 ≤ Y ^ (39 / 100 : ℝ) := (le_max_right _ _).trans hY39
    have h2 : Y ^ (39 / 100 : ℝ) ≤ Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith
  have hlogW_le : Real.log (W : ℝ) ≤ (1 / 2000 : ℝ) * Real.log Y := by
    linarith [(le_max_left _ _).trans hlog]
  let f : ℕ → ℝ := fun r ↦
    (1 - Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y)) *
      (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)
  have hf_nn : ∀ k ∈ Finset.range 22,
      ∀ r ∈ primeRange (Y ^ ((100 + (k : ℝ)) / 200)) (Y ^ ((101 + (k : ℝ)) / 200)), 0 ≤ f r :=
    fun k hk r hr ↦ by
      rcases mem_primeRange.1 hr with ⟨⟨hr_fl, hrp⟩, _⟩
      have hk21 : (k : ℝ) ≤ 21 := by
        exact_mod_cast (show k ≤ 21 by have := Finset.mem_range.1 hk; omega)
      have hr_le : (r : ℝ) ≤ Y ^ ((101 + (k : ℝ)) / 200) :=
        (Nat.le_floor_iff (Real.rpow_nonneg hY_pos.le _)).1 hr_fl
      have hlogr_le : Real.log (r : ℝ) ≤ (61 / 100 : ℝ) * Real.log Y := by
        calc
          Real.log (r : ℝ) ≤ ((101 + (k : ℝ)) / 200) * Real.log Y := by
            rw [← Real.log_rpow hY_pos]; exact Real.log_le_log (by exact_mod_cast hrp.pos) hr_le
          _ ≤ (61 / 100 : ℝ) * Real.log Y := mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
      exact mul_nonneg (sub_nonneg.2 ((div_le_one (by positivity)).2 hlogr_le)) (Nat.cast_nonneg _)
  have hbiUnion_le : (∑ r ∈ primeRange (Real.sqrt Y) (Y ^ (61 / 100 : ℝ)), f r) ≤
      ∑ k ∈ Finset.range 22,
        ∑ r ∈ primeRange (Y ^ ((100 + (k : ℝ)) / 200)) (Y ^ ((101 + (k : ℝ)) / 200)), f r := by
    rw [show primeRange (Real.sqrt Y) (Y ^ (61 / 100 : ℝ)) =
        primeRange (Y ^ ((100 : ℝ) / 200)) (Y ^ ((100 + ((22 : ℕ) : ℝ)) / 200)) by
      rw [Real.sqrt_eq_rpow]; congr 2 <;> norm_num]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (primeRange_subset_biUnion_steps hY1 22)
      fun r hr _ ↦ ?_).trans
      (sum_biUnion_le_of_nonneg (Finset.range 22) _ fun k hk r hr ↦ hf_nn k hk r hr)
    rcases Finset.mem_biUnion.1 hr with ⟨k, hk, hrk⟩; exact hf_nn k hk r hrk
  have hstep_k : ∀ k ∈ Finset.range 22,
      (∑ r ∈ primeRange (Y ^ ((100 + (k : ℝ)) / 200)) (Y ^ ((101 + (k : ℝ)) / 200)), f r) ≤
      ((201 / 100 : ℝ) * ((100 / 61 : ℝ) *
          ((22 - (k : ℝ)) / ((99 - (k : ℝ)) * (100 + (k : ℝ))))) + 1 / 44000) *
        (Y / ((W.totient : ℝ) * Real.log Y)) := fun k hk ↦ by
    have hk21 : (k : ℝ) ≤ 21 := by
      exact_mod_cast (show k ≤ 21 by have := Finset.mem_range.1 hk; omega)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    set a_k : ℝ := (100 + (k : ℝ)) / 200
    set b_k : ℝ := (101 + (k : ℝ)) / 200
    set I_k := primeRange (Y ^ a_k) (Y ^ b_k)
    have ha_ge : (1 / 2 : ℝ) ≤ a_k := by dsimp [a_k]; linarith
    have hb_le : b_k ≤ 61 / 100 := by dsimp [b_k]; linarith
    have ha_le_b : a_k ≤ b_k := by dsimp [a_k, b_k]; linarith
    have hYa_ge : 2000 ≤ Y ^ a_k :=
      hsqrt_ge.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hY1 ha_ge)
    have hpt_r : ∀ r ∈ I_k, f r ≤
        ((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k))) *
          (Y / ((W.totient : ℝ) * Real.log Y)) * (1 / ((r - 1 : ℕ) : ℝ)) := fun r hr ↦ by
      rcases mem_primeRange.1 hr with ⟨⟨hr_fl, hrp⟩, hr_gt⟩
      have hr_le : (r : ℝ) ≤ Y ^ b_k := (Nat.le_floor_iff (Real.rpow_nonneg hY_pos.le _)).1 hr_fl
      have hrW : r.Coprime W := prime_coprime_of_lt hW hrp (by
        have hsqrt_le : Real.sqrt Y ≤ Y ^ a_k := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hY1 ha_ge
        exact_mod_cast (hW_lt_sqrt.trans_le hsqrt_le).trans hr_gt)
      have hwt_le : 1 - Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y) ≤
          1 - a_k / (61 / 100 : ℝ) := by
        have hlogr_ge : a_k * Real.log Y ≤ Real.log (r : ℝ) := by
          rw [← Real.log_rpow hY_pos]
          exact Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hr_gt.le
        have hdiv : a_k / (61 / 100 : ℝ) ≤ Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y) := by
          rw [show a_k / (61 / 100 : ℝ) = (a_k * Real.log Y) / ((61 / 100 : ℝ) * Real.log Y) by
            field_simp [hlog_pos.ne']]
          exact div_le_div_of_nonneg_right hlogr_ge (by positivity)
        linarith
      have hYBT_le : Y_BT ≤ Y / ((r * W : ℕ) : ℝ) := by
        have hrW_pos : (0 : ℝ) < ((r * W : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hrp.pos (by omega)
        rw [le_div_iff₀ hrW_pos]
        have hr_le61 : (r : ℝ) ≤ Y ^ (61 / 100 : ℝ) :=
          hr_le.trans (Real.rpow_le_rpow_of_exponent_le hY1 hb_le)
        calc
          Y_BT * ((r * W : ℕ) : ℝ) = (Y_BT * (W : ℝ)) * (r : ℝ) := by push_cast; ring
          _ ≤ Y ^ (39 / 100 : ℝ) * Y ^ (61 / 100 : ℝ) :=
            mul_le_mul ((le_max_left _ _).trans hY39) hr_le61 (by positivity) (by positivity)
          _ = Y := by rw [← Real.rpow_add hY_pos]; norm_num
      have hBT_r := hBT (r * W) (Nat.mul_pos hrp.pos (by omega)) (crtResidue W c r : ℤ) Y hYBT_le
      rw [totient_mul_prime_cast hrp hrW] at hBT_r
      have hlog_div : (779 / 780 : ℝ) * (1 - b_k) * Real.log Y ≤
          Real.log (Y / ((r * W : ℕ) : ℝ)) := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrp.pos
        have hlog_r_le : Real.log (r : ℝ) ≤ b_k * Real.log Y := by
          rw [← Real.log_rpow hY_pos]; exact Real.log_le_log hr_pos hr_le
        have hlog_rw : Real.log (Y / ((r * W : ℕ) : ℝ)) =
            Real.log Y - Real.log (r : ℝ) - Real.log (W : ℝ) := by
          push_cast
          rw [Real.log_div hY_pos.ne' (by positivity), Real.log_mul hr_pos.ne' hW_pos.ne']; ring
        have hfac_le : (779 / 780 : ℝ) * (1 - b_k) ≤ 1 - b_k - 1 / 2000 := by linarith
        rw [hlog_rw]; nlinarith
      have h1mb_pos : 0 < 1 - b_k := by linarith
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        have := hrp.two_le; exact_mod_cast (show 0 < r - 1 by omega)
      have hBT_clean : (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ) ≤
          ((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) / (1 - b_k)) *
            (Y / ((W.totient : ℝ) * Real.log Y)) * (1 / ((r - 1 : ℕ) : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_left hY_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hlog_div (show 0 ≤ ((r - 1 : ℕ) : ℝ) * (W.totient : ℝ) by
            positivity))
        exact (hBT_r.trans (mul_le_mul_of_nonneg_left hdiv (by norm_num))).trans_eq
          (by field_simp [htot_pos.ne', hlog_pos.ne', hr1_pos.ne', h1mb_pos.ne'])
      exact (mul_le_mul hwt_le hBT_clean (Nat.cast_nonneg _)
        (show 0 ≤ 1 - a_k / (61 / 100 : ℝ) by dsimp [a_k]; linarith)).trans_eq (by ring)
    have hM_k : (∑ r ∈ I_k, 1 / ((r - 1 : ℕ) : ℝ)) ≤
        (1 + 1 / 1000 : ℝ) * (1 / (100 + (k : ℝ)) + 60 / Real.log Y) := by
      have hM := sum_inv_pred_primes_Ioc_le (by linarith : 2 ≤ Y ^ a_k)
        (Real.rpow_le_rpow_of_exponent_le hY1 ha_le_b)
      rw [show Real.log (Y ^ b_k) / Real.log (Y ^ a_k) = b_k / a_k by
        rw [Real.log_rpow hY_pos, Real.log_rpow hY_pos]; field_simp [hlog_pos.ne']] at hM
      have hlog_ub : Real.log (b_k / a_k) ≤ 1 / (100 + (k : ℝ)) := by
        have hsub : b_k / a_k - 1 = 1 / (100 + (k : ℝ)) := by
          dsimp [a_k, b_k]; field_simp [show (100 + (k : ℝ)) ≠ 0 by linarith]; ring
        linarith [Real.log_le_sub_one_of_pos (show 0 < b_k / a_k by dsimp [a_k, b_k]; positivity)]
      have h30_ub : 30 / Real.log (Y ^ a_k) ≤ 60 / Real.log Y := by
        rw [Real.log_rpow hY_pos]
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right ha_ge hlog_pos.le)).trans_eq (by ring)
      have h2_ub : 2 / Y ^ a_k ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hbr_nn : 0 ≤ Real.log (b_k / a_k) + 30 / Real.log (Y ^ a_k) := by
        have h1 : 0 ≤ Real.log (b_k / a_k) := Real.log_nonneg ((one_le_div (by linarith)).2 ha_le_b)
        have h2 : 0 ≤ 30 / Real.log (Y ^ a_k) := by rw [Real.log_rpow hY_pos]; positivity
        linarith
      exact hM.trans (mul_le_mul (by linarith) (by linarith) hbr_nn (by norm_num))
    have hcoeff_id : (1 - a_k / (61 / 100 : ℝ)) / (1 - b_k) * (1 / (100 + (k : ℝ))) =
        (100 / 61 : ℝ) * ((22 - (k : ℝ)) / ((99 - (k : ℝ)) * (100 + (k : ℝ)))) := by
      rw [show 1 - a_k / (61 / 100 : ℝ) = (22 - (k : ℝ)) / 122 by dsimp [a_k]; ring,
        show 1 - b_k = (99 - (k : ℝ)) / 200 by dsimp [b_k]; ring]
      field_simp [show (99 - (k : ℝ)) ≠ 0 by linarith, show (100 + (k : ℝ)) ≠ 0 by linarith]; ring
    have hwt_nn : 0 ≤ (1 - a_k / (61 / 100 : ℝ)) / (1 - b_k) :=
      div_nonneg (by dsimp [a_k]; linarith) (by linarith)
    have hratio_le3 : (1 - a_k / (61 / 100 : ℝ)) / (1 - b_k) ≤ 3 := by
      rw [div_le_iff₀ (show 0 < 1 - b_k by linarith)]; dsimp [a_k, b_k]; linarith
    have herr_k : (201 / 100 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k)) *
        (60 / Real.log Y) ≤ 1 / 44000 := by
      have h60 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 60 by norm_num) (by norm_num) hlog20M
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hratio_le3 (by norm_num)) h60
        (by positivity) (by norm_num)).trans (by norm_num)
    have hprod_le :
        ((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k))) *
          ((1 + 1 / 1000 : ℝ) * (1 / (100 + (k : ℝ)) + 60 / Real.log Y)) ≤
        (201 / 100 : ℝ) * ((100 / 61 : ℝ) *
          ((22 - (k : ℝ)) / ((99 - (k : ℝ)) * (100 + (k : ℝ))))) + 1 / 44000 := by
      have hstep1 := mul_le_mul_of_nonneg_right
        (show (2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) * (1 + 1 / 1000 : ℝ) ≤ 201 / 100 by norm_num)
        (mul_nonneg hwt_nn (show 0 ≤ 1 / (100 + (k : ℝ)) + 60 / Real.log Y by positivity))
      linarith [show ((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) *
          ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k))) *
          ((1 + 1 / 1000 : ℝ) * (1 / (100 + (k : ℝ)) + 60 / Real.log Y)) =
          ((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) * (1 + 1 / 1000 : ℝ)) *
          (((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k)) * (1 / (100 + (k : ℝ)) + 60 / Real.log Y)) by
            ring,
        show (201 / 100 : ℝ) * (((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k)) *
          (1 / (100 + (k : ℝ)) + 60 / Real.log Y)) =
          (201 / 100 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k) * (1 / (100 + (k : ℝ)))) +
          (201 / 100 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k)) * (60 / Real.log Y) by ring]
    calc
      ∑ r ∈ I_k, f r
          ≤ ((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k))) *
              (Y / ((W.totient : ℝ) * Real.log Y)) * (∑ r ∈ I_k, 1 / ((r - 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_r
      _ ≤ (((2 + 1 / 1000 : ℝ) * (780 / 779 : ℝ) * ((1 - a_k / (61 / 100 : ℝ)) / (1 - b_k))) *
            ((1 + 1 / 1000 : ℝ) * (1 / (100 + (k : ℝ)) + 60 / Real.log Y))) *
            (Y / ((W.totient : ℝ) * Real.log Y)) :=
          (mul_le_mul_of_nonneg_left hM_k (by positivity)).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod_le (by positivity)
  have hreal_rat :
      (∑ k ∈ Finset.range 22, ((22 - (k : ℝ)) / ((99 - (k : ℝ)) * (100 + (k : ℝ))))) ≤
      258 / 10000 := by
    have hq : ((∑ k ∈ Finset.range 22,
        ((22 - k : ℚ) / (((99 - k : ℚ) * (100 + k : ℚ)))) : ℚ) : ℝ) ≤ (258 / 10000 : ℚ) := by
      exact_mod_cast rat_brunTitchmarsh_sum_le
    simpa [Rat.cast_sum] using hq
  calc
    ∑ r ∈ primeRange (Real.sqrt Y) (Y ^ (61 / 100 : ℝ)), f r
        ≤ ∑ k ∈ Finset.range 22,
            (((201 / 100 : ℝ) * ((100 / 61 : ℝ) *
              ((22 - (k : ℝ)) / ((99 - (k : ℝ)) * (100 + (k : ℝ))))) + 1 / 44000) *
              (Y / ((W.totient : ℝ) * Real.log Y))) :=
          hbiUnion_le.trans (Finset.sum_le_sum hstep_k)
    _ = ((201 / 100 : ℝ) * (100 / 61 : ℝ) *
            (∑ k ∈ Finset.range 22, ((22 - (k : ℝ)) / ((99 - (k : ℝ)) * (100 + (k : ℝ))))) +
          22 * (1 / 44000 : ℝ)) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          congr 1; rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]; norm_num
    _ ≤ ((201 / 100 : ℝ) * (100 / 61 : ℝ) * (258 / 10000 : ℝ) + 22 * (1 / 44000 : ℝ)) *
          (Y / ((W.totient : ℝ) * Real.log Y)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left hreal_rat
            (show (0 : ℝ) ≤ (201 / 100 : ℝ) * (100 / 61 : ℝ) by norm_num)]
    _ ≤ (856 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma range3_split_le {W c : ℕ} {Y : ℝ} (hY : 4 ≤ Y) :
    (∑ r ∈ primeRange (Real.sqrt Y) Y,
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) ≤
      (∑ r ∈ primeRange (Real.sqrt Y) (Y ^ (61 / 100 : ℝ)),
        (1 - Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y)) *
          (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) +
      ((61 / 100 : ℝ) * Real.log Y)⁻¹ *
        (∑ r ∈ primeRange (Real.sqrt Y) Y,
          Real.log (r : ℝ) * (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) := by
  have hY_pos : 0 < Y := by linarith
  have hlog_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  set R_hi := primeRange (Real.sqrt Y) Y
  set R_bt := primeRange (Real.sqrt Y) (Y ^ (61 / 100 : ℝ))
  have hsub : R_bt ⊆ R_hi := fun r hr ↦ by
    rcases mem_primeRange.1 hr with ⟨⟨h1, h2⟩, h3⟩
    have h61 : Y ^ (61 / 100 : ℝ) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one Y)
    exact mem_primeRange.2 ⟨⟨h1.trans (Nat.floor_mono h61), h2⟩, h3⟩
  rw [Finset.mul_sum, show (∑ r ∈ R_bt,
      (1 - Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y)) *
        (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)) =
      ∑ r ∈ R_hi, if r ∈ R_bt then
        (1 - Real.log (r : ℝ) / ((61 / 100 : ℝ) * Real.log Y)) *
          (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)
      else 0 by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext r; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hsub h, h⟩,
      (·.2)⟩)
      fun _ _ ↦ rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  split_ifs with hmem
  · exact le_of_eq (by ring)
  · rw [zero_add]
    rcases mem_primeRange.1 hr with ⟨⟨_, hrp⟩, hr_gt⟩
    have hgt : Y ^ (61 / 100 : ℝ) < (r : ℝ) := by
      by_contra hle; push Not at hle; exact hmem (mem_primeRange.2 ⟨⟨Nat.le_floor hle, hrp⟩, hr_gt⟩)
    have hlog_ge : (61 / 100 : ℝ) * Real.log Y ≤ Real.log (r : ℝ) := by
      rw [← Real.log_rpow hY_pos]; exact Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hgt.le
    have h1_le : 1 ≤ ((61 / 100 : ℝ) * Real.log Y)⁻¹ * Real.log (r : ℝ) := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hlog_ge
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) h1_le).trans_eq (by ring)

/-! ### Public Main Theorems -/

/-- Positive-proportion lower bound (Pomerance, 1980) for primes `q ≤ Y` in a fixed coprime
residue class `q ≡ c [MOD W]` whose shifted value `q - 1` is `Y ^ (23 / 50)`-smooth. -/
theorem exists_card_smoothShiftedPrimesMod_Icc_ge {W c : ℕ} (hW : 1 ≤ W) (hc : c.Coprime W) :
    ∃ c₀ > (0 : ℝ), ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      c₀ * (Y / Real.log Y) ≤
        (((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q ≡ c [MOD W] ∧
            ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)).card : ℝ) := by
  obtain ⟨B, hB_pos, C_BV, _, hBV⟩ :=
    Nat.exists_bombieri_vinogradov_primeCountingMod 3 (by norm_num)
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hev : ∀ᶠ Y : ℝ in atTop,
      (1 / (500 * (W.totient : ℝ))) * (Y / Real.log Y) ≤
        (((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q ≡ c [MOD W] ∧
            ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)).card : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 50)).eventually
        (eventually_gt_atTop (W : ℝ)),
      eventually_main_term_ge hW hc, eventually_range1_le hW hc hB_pos hBV,
      eventually_range2_le (c := c) hW hB_pos, eventually_chebyshev_range3_le hW hc hB_pos hBV,
      eventually_brunTitchmarsh_range3_le (c := c) hW]
      with Y hY4 hWY hmain hR1 hR2 hCheb hBT
    set Q₁ := Real.sqrt Y / ((W : ℝ) * (Real.log Y) ^ B)
    let P := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q ≡ c [MOD W]
    let S_good := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q ≡ c [MOD W] ∧ ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)
    let S_bad := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q ≡ c [MOD W] ∧ ∃ r ∈ (q - (1 : ℕ)).primeFactors, Y ^ (23 / 50 : ℝ) < (r : ℝ)
    have hsplit_card : S_good.card + S_bad.card = Nat.primeCountingMod Y W (c : ℤ) := by
      rw [← card_primes_mod_eq_primeCountingMod Y W c]
      have hdisj_gb : Disjoint S_good S_bad := Finset.disjoint_left.2 fun q hqg hqb ↦ by
        simp only [S_good, S_bad, Finset.mem_filter] at hqg hqb
        rcases hqb.2.2.2 with ⟨r, hr_mem, hr_gt⟩; linarith [hqg.2.2.2 r hr_mem]
      have hunion : S_good ∪ S_bad = P := by
        ext q; simp only [S_good, S_bad, P, Finset.mem_union, Finset.mem_filter]
        by_cases hall : ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)
        · tauto
        · push Not at hall; tauto
      rw [← Finset.card_union_of_disjoint hdisj_gb, hunion]
    have hsplit_real : (S_good.card : ℝ) + (S_bad.card : ℝ) =
        (Nat.primeCountingMod Y W (c : ℤ) : ℝ) := by exact_mod_cast hsplit_card
    let g : ℕ → ℝ := fun r ↦ (Nat.primeCountingMod Y (r * W) (crtResidue W c r : ℤ) : ℝ)
    have hgnn : ∀ r, 0 ≤ g r := fun r ↦ Nat.cast_nonneg _
    have hR_sub : primeRange (Y ^ (23 / 50 : ℝ)) Y ⊆
        primeRange (Y ^ (23 / 50 : ℝ)) Q₁ ∪ primeRange Q₁ (Real.sqrt Y) ∪
          primeRange (Real.sqrt Y) Y := fun r hr ↦ by
      rcases mem_primeRange.1 hr with ⟨⟨h1, h2⟩, h3⟩
      simp only [Finset.mem_union, mem_primeRange]
      by_cases hc1 : (r : ℝ) ≤ Q₁
      · exact Or.inl (Or.inl ⟨⟨Nat.le_floor hc1, h2⟩, h3⟩)
      · push Not at hc1
        by_cases hc2 : (r : ℝ) ≤ Real.sqrt Y
        · exact Or.inl (Or.inr ⟨⟨Nat.le_floor hc2, h2⟩, hc1⟩)
        · push Not at hc2; exact Or.inr ⟨⟨h1, h2⟩, hc2⟩
    have hbad_le : (S_bad.card : ℝ) ≤
        (∑ r ∈ primeRange (Y ^ (23 / 50 : ℝ)) Q₁, g r) +
        (∑ r ∈ primeRange Q₁ (Real.sqrt Y), g r) +
        (∑ r ∈ primeRange (Real.sqrt Y) Y, g r) := by
      have h1 := (card_bad_le_sum_primeCountingMod (c := c) hW hWY).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun r _ _ ↦ hgnn r)
      linarith [sum_union_le_of_nonneg (s := primeRange (Y ^ (23 / 50 : ℝ)) Q₁ ∪
          primeRange Q₁ (Real.sqrt Y)) (t := primeRange (Real.sqrt Y) Y) hgnn,
        sum_union_le_of_nonneg (s := primeRange (Y ^ (23 / 50 : ℝ)) Q₁)
          (t := primeRange Q₁ (Real.sqrt Y)) hgnn]
    have hR3_le : (∑ r ∈ primeRange (Real.sqrt Y) Y, g r) ≤
        (856 / 10000 + 8230 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by
      linarith [range3_split_le (W := W) (c := c) hY4]
    have hfac_nn : 0 ≤ Y / ((W.totient : ℝ) * Real.log Y) := by
      have : 0 < Real.log Y := Real.log_pos (by linarith); positivity
    calc
      (1 / (500 * (W.totient : ℝ))) * (Y / Real.log Y)
          = (20 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) := by ring
      _ ≤ (24 / 10000 : ℝ) * (Y / ((W.totient : ℝ) * Real.log Y)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hfac_nn
      _ ≤ (S_good.card : ℝ) := by linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.1 hev
  exact ⟨1 / (500 * (W.totient : ℝ)), by positivity, max 4 Y₁, le_max_left _ _,
    fun Y hY ↦ hY₁ Y ((le_max_right _ _).trans hY)⟩

/-- Positive-proportion lower bound for `Y ^ (23 / 50)`-smooth shifted primes `q` in a fixed
coprime residue class `q ≡ c [MOD W]` restricted to `Y / (Real.log Y) ^ 2 < q ≤ Y`. -/
theorem exists_card_smoothShiftedPrimesMod_ge {W c : ℕ} (hW : 1 ≤ W) (hc : c.Coprime W) :
    ∃ c₀ > (0 : ℝ), ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      c₀ * (Y / Real.log Y) ≤
        (((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ Y / (Real.log Y) ^ 2 < (q : ℝ) ∧ q ≡ c [MOD W] ∧
            ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)).card : ℝ) := by
  obtain ⟨c₁, hc₁_pos, Y₁, hY₁4, hIcc⟩ := exists_card_smoothShiftedPrimesMod_Icc_ge hW hc
  refine ⟨c₁ / 2, by positivity, max Y₁ (Real.exp (2 / c₁)),
    hY₁4.trans (le_max_left _ _), fun Y hY ↦ ?_⟩
  have hY_ge1 : Y₁ ≤ Y := (le_max_left _ _).trans hY
  have hY4 : 4 ≤ Y := hY₁4.trans hY_ge1
  have hlog_ge : 2 / c₁ ≤ Real.log Y :=
    (Real.le_log_iff_exp_le (by linarith)).2 ((le_max_right _ _).trans hY)
  have hlog_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  let S_all := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ q ≡ c [MOD W] ∧ ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)
  let S_hi := (Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ Y / (Real.log Y) ^ 2 < (q : ℝ) ∧ q ≡ c [MOD W] ∧
      ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)
  let S_lo := Finset.Icc 1 ⌊Y / (Real.log Y) ^ 2⌋₊
  have hsub : S_all ⊆ S_hi ∪ S_lo := fun q hq ↦ by
    simp only [S_all, S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    by_cases hgt : Y / (Real.log Y) ^ 2 < (q : ℝ)
    · exact Or.inl ⟨hq.1, hq.2.1, hgt, hq.2.2.1, hq.2.2.2⟩
    · push Not at hgt; exact Or.inr ⟨hq.1.1, Nat.le_floor hgt⟩
  have hcard : (S_all.card : ℝ) ≤ (S_hi.card : ℝ) + (S_lo.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hlo_card : (S_lo.card : ℝ) ≤ Y / (Real.log Y) ^ 2 := by
    rw [show S_lo.card = ⌊Y / (Real.log Y) ^ 2⌋₊ by simp [S_lo, Nat.card_Icc]]
    exact Nat.floor_le (by positivity)
  have hlo_small : Y / (Real.log Y) ^ 2 ≤ (c₁ / 2) * (Y / Real.log Y) := by
    have hinv : 1 / Real.log Y ≤ c₁ / 2 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]; linarith [(div_le_iff₀ hc₁_pos).1 hlog_ge]
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq' (by field_simp [hlog_pos.ne'])
  linarith [hIcc Y hY_ge1]

/-- Concrete non-vacuity witness at `Y = 4`, `W = 1`, `c = 1` via `q = 2`. -/
theorem card_smoothShiftedPrimesMod_Icc_four_one_one :
    1 ≤ ((Finset.Icc 1 ⌊(4 : ℝ)⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q ≡ 1 [MOD 1] ∧
        ∀ r ∈ (q - (1 : ℕ)).primeFactors, (r : ℝ) ≤ (4 : ℝ) ^ (23 / 50 : ℝ)).card := by
  refine Finset.card_pos.2 ⟨2, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by norm_num, by norm_num⟩, Nat.prime_two, Nat.modEq_one, by simp⟩

end PaperLib.Nat

end
