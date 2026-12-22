module

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.CompositeConductorBV
public import PaperLib.NumberTheory.Sieve.GallagherMeanValue
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Supremum Composite-Modulus Bombieri–Vinogradov Theorem Against $\mathrm{Li}(y) / \varphi(q)$

Combining the pointwise composite-modulus Bombieri–Vinogradov theorem
(`Chebyshev.exists_sum_Icc_maxPsiModError_le`) with Gallagher's one-step logarithmic Riesz
de-smoothing (`LargeSieve.exists_sum_maxRieszLogError_zero_le`) and continuous Abel summation
against `TauCeti.Real.logIntegral`, this module establishes the unconditional supremum
Bombieri–Vinogradov theorem for primes in arithmetic progressions across all composite moduli
$1 \le q \le Q$ ($Q \le \sqrt{z} / (\log z)^B$) under standard Lean axioms.

## Main declarations

- `Nat.maxPrimeCountingLiModError`: maximum coprime supremum progression error
  $E_{\pi, \mathrm{Li}}^*(z; q)$ for `Nat.primeCountingMod y q a` relative to
  `TauCeti.Real.logIntegral y / q.totient` over $y \in [2, z]$, together with its complete API and
  full-range bound for all $y \le z$.
- `LargeSieve.exists_sum_Icc_maxRieszLogError_vonMangoldt_zero_le`: supremum composite-modulus
  Bombieri–Vinogradov bound for `LargeSieve.maxRieszLogError` at smoothing order $0$ and weight
  `ArithmeticFunction.vonMangoldt`.
- `Nat.maxPrimeCountingLiModError_le_maxRieszLogError_add`: continuous Abel transfer from
  `LargeSieve.maxRieszLogError` to `Nat.maxPrimeCountingLiModError`.
- `Nat.exists_sum_Icc_maxPrimeCountingLiModError_le`,
  `Nat.exists_sum_subset_maxPrimeCountingLiModError_le`,
  `Nat.exists_sum_Ioc_maxPrimeCountingLiModError_le`: supremum composite-modulus
  Bombieri–Vinogradov theorems for `Nat.maxPrimeCountingLiModError` on $[1, Q]$, arbitrary subsets,
  and intervals $(Q_1, Q_2]$.
- `Nat.maxPrimeCountingLiModError_three_four_pos`,
  `Nat.exists_gt_sum_Icc_maxPrimeCountingLiModError_of_unbounded_level`: composite-modulus
  non-vacuity witness at $q = 4$ and level-of-distribution sharpness on $Q$.

## References

* Yuchen Ding, *On a conjecture of R. M. Murty and V. K. Murty*, arXiv:2208.06704 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory ArithmeticFunction

/-! ### Maximum coprime supremum progression error against `TauCeti.Real.logIntegral` -/

/-- Maximum coprime supremum progression error $E_{\pi, \mathrm{Li}}^*(z; q)$ for
`Nat.primeCountingMod y q a` relative to `TauCeti.Real.logIntegral y / q.totient` over
$y \in [2, z]$ (and $0$ when $q = 0$ or $z < 2$). -/
noncomputable def Nat.maxPrimeCountingLiModError (z : ℝ) (q : ℕ) : ℝ :=
  if z < 2 then 0
  else ((((Finset.range q).filter (fun a ↦ Nat.Coprime a q)).sup fun a : ℕ ↦
    Real.toNNReal (sSup ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
      TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 z)) : NNReal) : ℝ)

/-- Definitional equation for `Nat.maxPrimeCountingLiModError`. -/
theorem Nat.maxPrimeCountingLiModError_def (z : ℝ) (q : ℕ) :
    Nat.maxPrimeCountingLiModError z q =
      if z < 2 then 0
      else ((((Finset.range q).filter (fun a ↦ Nat.Coprime a q)).sup fun a : ℕ ↦
        Real.toNNReal (sSup ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
          TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 z)) : NNReal) : ℝ) := by rfl

/-- At modulus $q = 0$, `Nat.maxPrimeCountingLiModError` vanishes. -/
@[simp, grind =]
theorem Nat.maxPrimeCountingLiModError_zero_right (z : ℝ) :
    Nat.maxPrimeCountingLiModError z 0 = 0 := by
  rw [Nat.maxPrimeCountingLiModError_def]; split_ifs <;> simp

/-- For $z < 2$, `Nat.maxPrimeCountingLiModError z q` vanishes. -/
@[simp, grind =]
theorem Nat.maxPrimeCountingLiModError_of_lt_two {z : ℝ} (hz : z < 2) (q : ℕ) :
    Nat.maxPrimeCountingLiModError z q = 0 := by
  rw [Nat.maxPrimeCountingLiModError_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

/-- Evaluation formula for `Nat.maxPrimeCountingLiModError` when $2 \le z$. -/
theorem Nat.maxPrimeCountingLiModError_of_two_le {z : ℝ} (hz : 2 ≤ z) (q : ℕ) :
    Nat.maxPrimeCountingLiModError z q =
      ((((Finset.range q).filter (fun a ↦ Nat.Coprime a q)).sup fun a : ℕ ↦
        Real.toNNReal (sSup ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
          TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 z)) : NNReal) : ℝ) := by
  rw [Nat.maxPrimeCountingLiModError_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)]

/-- Nonnegativity of `Nat.maxPrimeCountingLiModError`. -/
@[simp]
theorem Nat.maxPrimeCountingLiModError_nonneg (z : ℝ) (q : ℕ) :
    0 ≤ Nat.maxPrimeCountingLiModError z q := by
  rw [Nat.maxPrimeCountingLiModError_def]; split_ifs <;> [exact le_rfl; exact NNReal.coe_nonneg _]

/-- The image of $[2, z]$ under $y \mapsto |\pi(y; q, a) - \mathrm{Li}(y) / \varphi(q)|$ is bounded
above. -/
theorem Nat.bddAbove_abs_primeCountingMod_sub_logIntegral_image_Icc (z : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y ↦ |(Nat.primeCountingMod y q a : ℝ) -
      TauCeti.Real.logIntegral y / q.totient|) '' Set.Icc 2 z) := by
  refine ⟨(Nat.primeCountingMod z q a : ℝ) + (max z 2 - 2) / Real.log 2, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyz⟩, rfl⟩; dsimp only
  have hpi_le : (Nat.primeCountingMod y q a : ℝ) ≤ Nat.primeCountingMod z q a :=
    Nat.cast_le.mpr (Nat.primeCountingMod_mono hyz q a)
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral y := TauCeti.Real.logIntegral_nonneg hy2
  have hli_le : TauCeti.Real.logIntegral y ≤ (max z 2 - 2) / Real.log 2 := by
    rw [TauCeti.Real.logIntegral_def]
    have h1 := TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hy2
    simp only [pow_one] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (sub_le_sub_right (hyz.trans (le_max_left z 2)) 2) (Real.log_pos one_lt_two).le)
  have hdiv_le : TauCeti.Real.logIntegral y / q.totient ≤ (max z 2 - 2) / Real.log 2 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp only [Nat.totient_zero, Nat.cast_zero, div_zero]
      exact div_nonneg (sub_nonneg.mpr (le_max_right z 2)) (Real.log_pos one_lt_two).le
    · exact (_root_.div_le_self hli_nn
        (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq_pos))).trans hli_le
  have hdiv_nn : 0 ≤ TauCeti.Real.logIntegral y / q.totient := div_nonneg hli_nn (Nat.cast_nonneg _)
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hdiv_nn]; linarith)

private lemma primeCountingMod_congr_modEq (y : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    Nat.primeCountingMod y q a = Nat.primeCountingMod y q b := by
  rw [Nat.primeCountingMod_eq_primeCountMod, Nat.primeCountingMod_eq_primeCountMod,
    (ZMod.intCast_eq_intCast_iff a b q).mpr hab]

private lemma primeCountingMod_of_lt_two {y : ℝ} (hy : y < 2) (q : ℕ) (a : ℤ) :
    Nat.primeCountingMod y q a = 0 := by
  rw [Nat.primeCountingMod_def, card_eq_zero, filter_eq_empty_iff]
  intro p hp ⟨hpr, _⟩
  have hfl : ⌊y⌋₊ ≤ 1 := by
    by_contra hc; push Not at hc
    have hy0 : 0 ≤ y := by
      by_contra hn; simp [Nat.floor_of_nonpos (le_of_not_ge hn)] at hc
    have h2 : (2 : ℝ) ≤ y := (by norm_num : (2 : ℝ) ≤ (2 : ℕ)).trans ((Nat.le_floor_iff hy0).mp hc)
    linarith
  exact absurd ((mem_Icc.mp hp).2.trans hfl) (not_le.mpr hpr.one_lt)

/-- Pointwise bound $|\pi(y; q, a) - \mathrm{Li}(y) / \varphi(q)| \le E_{\pi, \mathrm{Li}}^*(z; q)$
for $2 \le y \le z$, $q \ge 1$, and $a \in \mathbb{Z}$ coprime to $q$. -/
theorem Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError {z y : ℝ}
    (hy2 : 2 ≤ y) (hyz : y ≤ z) {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |(Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / q.totient| ≤
      Nat.maxPrimeCountingLiModError z q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := Chebyshev.exists_mem_range_coprime_modEq hq hc
  rw [← primeCountingMod_congr_modEq y q hr_mod,
    Nat.maxPrimeCountingLiModError_of_two_le (hy2.trans hyz) q]
  set f : ℕ → ℝ := fun b ↦ sSup ((fun t ↦ |(Nat.primeCountingMod t q b : ℝ) -
    TauCeti.Real.logIntegral t / q.totient|) '' Set.Icc 2 z)
  have hpt : |(Nat.primeCountingMod y q r : ℝ) - TauCeti.Real.logIntegral y / q.totient| ≤ f r :=
    le_csSup (Nat.bddAbove_abs_primeCountingMod_sub_logIntegral_image_Icc z q r)
      ⟨y, ⟨hy2, hyz⟩, rfl⟩
  have hcoe := NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun b ↦ Real.toNNReal (f b)) hr_mem)
  rw [Real.coe_toNNReal _ ((abs_nonneg _).trans hpt)] at hcoe
  exact hpt.trans hcoe

/-- Full-range pointwise bound $|\pi(y; q, a) - \mathrm{Li}(\max(y, 2)) / \varphi(q)| \le
E_{\pi, \mathrm{Li}}^*(z; q)$ for all $y \le z$, $q \ge 1$, and $\gcd(a, q) = 1$. -/
theorem Nat.abs_primeCountingMod_sub_logIntegral_max_le_maxPrimeCountingLiModError {z y : ℝ}
    (hyz : y ≤ z) {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hc : IsCoprime a (q : ℤ)) :
    |(Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral (max y 2) / q.totient| ≤
      Nat.maxPrimeCountingLiModError z q := by
  by_cases hy2 : 2 ≤ y
  · rw [max_eq_left hy2]
    exact Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError hy2 hyz hq hc
  · rw [max_eq_right (le_of_not_ge hy2), primeCountingMod_of_lt_two (not_le.mp hy2) q a,
      TauCeti.Real.logIntegral_two, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    exact Nat.maxPrimeCountingLiModError_nonneg z q

/-- Upper-bound criterion for `Nat.maxPrimeCountingLiModError` when $z \ge 2$. -/
theorem Nat.maxPrimeCountingLiModError_le {z B : ℝ} (hz : 2 ≤ z) (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), ∀ y ∈ Set.Icc 2 z,
      |(Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / q.totient| ≤ B) :
    Nat.maxPrimeCountingLiModError z q ≤ B := by
  rw [Nat.maxPrimeCountingLiModError_of_two_le hz q, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  refine csSup_le ⟨_, ⟨2, ⟨le_rfl, hz⟩, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; exact h a ha y hy

/-! ### Gallagher one-step Riesz de-smoothing for `ArithmeticFunction.vonMangoldt` -/

namespace LargeSieve

private lemma rieszLogSum_vonMangoldt_zero_eq_psiIntMod (q a : ℕ) (u : ℝ) :
    rieszLogSum (fun n ↦ vonMangoldt n) 0 q a u = Chebyshev.psiIntMod u q a := by
  by_cases hu : u < 1
  · rw [rieszLogSum_of_lt_one _ 0 q a hu, Chebyshev.psiIntMod_def, Nat.floor_eq_zero.mpr hu]
    simp
  · rw [rieszLogSum_zero _ q a (not_lt.mp hu), Chebyshev.psiIntMod_def]
    refine sum_congr (ext fun m ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, mem_Icc, mem_Ioc, Int.natCast_modEq_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩

private lemma sum_Icc_one_div_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext m; simp [mem_Icc]; omega,
      sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hexp := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
    rw [show -(1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) by
      push_cast; field_simp [hk1_pos.ne']; ring] at hexp
    have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
    rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
    linarith

private lemma intervalIntegrable_abs_psiError_div (q a : ℕ) {y₁ y₂ : ℝ}
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    IntervalIntegrable
      (fun u ↦ |(rieszLogSum (fun n ↦ vonMangoldt n) 0 q a u - (q.totient : ℝ)⁻¹ * u) / u|)
      volume y₁ y₂ := by
  have h1 := intervalIntegrable_rieszLogSum_div (fun n ↦ vonMangoldt n) 0 q a hy₁ hy
  have h2 : IntervalIntegrable (fun u : ℝ ↦ ((q.totient : ℝ)⁻¹ * u) / u) volume y₁ y₂ :=
    (intervalIntegrable_const (c := (q.totient : ℝ)⁻¹)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le hy] at hu; field_simp [show u ≠ 0 by linarith [hu.1]]
  exact ((h1.sub h2).congr fun u _ ↦ (sub_div _ _ _).symm).abs

private lemma maxRieszLogError_vonMangoldt_one_le {q : ℕ} (hq : 1 ≤ q) {X : ℝ} (hX : 1 ≤ X) :
    maxRieszLogError (fun n ↦ vonMangoldt n) ((q.totient : ℝ)⁻¹) 1 q X ≤
      (q.totient : ℝ)⁻¹ +
        ∑ k ∈ Icc 1 ⌊X⌋₊,
          (Chebyshev.maxPsiModError (k : ℝ) q +
            (|Chebyshev.psi (k : ℝ) - k| + 1) / q.totient) / (k : ℝ) := by
  let w₀ : ℕ → ℝ := fun n ↦ vonMangoldt n
  let μ : ℝ := (q.totient : ℝ)⁻¹
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; positivity
  let step (k : ℕ) : ℝ :=
    (Chebyshev.maxPsiModError (k : ℝ) q + (|Chebyshev.psi (k : ℝ) - k| + 1) / q.totient) / (k : ℝ)
  have hstep_nn : ∀ k, 0 ≤ step k := fun k ↦ div_nonneg (add_nonneg
    (Chebyshev.maxPsiModError_nonneg _ _) (div_nonneg (by positivity) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)
  rw [maxRieszLogError_eq_sup' w₀ μ 1 hq (by linarith), sup'_le_iff]
  intro a ha
  have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (mem_filter.mp ha).2.isCoprime
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ⟨ht0, htX⟩, rfl⟩; dsimp only
  by_cases ht1 : t < 1
  · rw [rieszLogError_of_nonneg w₀ μ 1 q a ht0, rieszLogSum_of_lt_one w₀ 1 q a ht1, zero_sub,
      abs_neg, abs_mul, abs_of_nonneg hμ_nn, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_right hμ_nn ht1.le).trans
      (le_add_of_nonneg_right (sum_nonneg fun k _ ↦ hstep_nn k))
  · have h1t : 1 ≤ t := not_lt.mp ht1
    have herr_eq : rieszLogError w₀ μ 1 q a t =
        -μ + ∫ u in (1 : ℝ)..t, (rieszLogSum w₀ 0 q a u - μ * u) / u := by
      have hint1 := integral_rieszLogSum_div w₀ 0 q a le_rfl h1t
      rw [rieszLogSum_succ_one] at hint1
      have hcongr : (∫ u in (1 : ℝ)..t, (rieszLogSum w₀ 0 q a u - μ * u) / u) =
          ∫ u in (1 : ℝ)..t, (rieszLogSum w₀ 0 q a u / u - μ) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le h1t] at hu
          rw [sub_div, mul_div_cancel_right₀ μ (by linarith [hu.1] : u ≠ 0)]
      have hsub := intervalIntegral.integral_sub
        (intervalIntegrable_rieszLogSum_div w₀ 0 q a le_rfl h1t)
        (intervalIntegrable_const (c := μ))
      rw [rieszLogError_of_nonneg w₀ μ 1 q a ht0, hcongr, hsub, hint1,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [herr_eq]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg, abs_of_nonneg hμ_nn]) ?_)
    let g : ℝ → ℝ := fun u ↦ |(rieszLogSum w₀ 0 q a u - μ * u) / u|
    let N : ℕ := ⌊X⌋₊
    have ht_N1 : t ≤ (N : ℝ) + 1 := htX.trans (Nat.lt_floor_add_one X).le
    have hint_mono : (∫ u in (1 : ℝ)..t, g u) ≤ ∫ u in (1 : ℝ)..((N : ℝ) + 1), g u :=
      intervalIntegral.integral_mono_interval le_rfl h1t ht_N1
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_abs_psiError_div q a le_rfl (h1t.trans ht_N1))
    have hsum_adj : (∫ u in (1 : ℝ)..((N : ℝ) + 1), g u) =
        ∑ k ∈ Icc 1 N, ∫ u in (k : ℝ)..((k : ℝ) + 1), g u := by
      have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := g)
        (a := fun k : ℕ ↦ (k : ℝ) + 1) (n := N) fun k _ ↦
          intervalIntegrable_abs_psiError_div q a (by linarith [Nat.cast_nonneg (α := ℝ) k])
            (by push_cast; linarith)
      simp only [Nat.cast_zero, zero_add] at h1
      rw [← h1, show Icc 1 N = (range N).map ⟨(· + 1), add_left_injective 1⟩ by
        ext m; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩,
        sum_map]
      exact sum_congr rfl fun k _ ↦ by simp only [Function.Embedding.coeFn_mk]; push_cast; rfl
    refine (intervalIntegral.abs_integral_le_integral_abs h1t).trans (hint_mono.trans ?_)
    rw [hsum_adj]
    refine sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ (k : ℝ) + 1 := by rw [ae_iff]; simp
    have hae : g ≤ᵐ[volume.restrict (Set.Icc (k : ℝ) ((k : ℝ) + 1))] fun _ ↦ step k := by
      refine (ae_restrict_iff' measurableSet_Icc).mpr (hne.mono fun u hu hmem ↦ ?_)
      have hu_lt : u < (k : ℝ) + 1 := lt_of_le_of_ne hmem.2 hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hmem.1
      have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff hu_pos.le).mpr ⟨hmem.1, hu_lt⟩
      have hpsi_mod : rieszLogSum w₀ 0 q a u = Chebyshev.psiIntMod (k : ℝ) q a := by
        rw [rieszLogSum_vonMangoldt_zero_eq_psiIntMod, Chebyshev.psiIntMod_def,
          Chebyshev.psiIntMod_def, hfl, Nat.floor_natCast]
      have hnum : |rieszLogSum w₀ 0 q a u - μ * u| ≤
          Chebyshev.maxPsiModError (k : ℝ) q +
            (|Chebyshev.psi (k : ℝ) - k| + 1) / q.totient := by
        rw [hpsi_mod, show Chebyshev.psiIntMod (k : ℝ) q a - μ * u =
          (Chebyshev.psiIntMod (k : ℝ) q a - Chebyshev.psi (k : ℝ) / q.totient) +
            ((Chebyshev.psi (k : ℝ) - k) - (u - k)) / q.totient by dsimp [μ]; ring]
        have h1 := Chebyshev.abs_psiIntMod_sub_le_maxPsiModError (k : ℝ) hq ha_cop
        have hu_sub : |u - (k : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [hmem.1])]; linarith [hu_lt]
        have h2 : |(Chebyshev.psi (k : ℝ) - k) - (u - k)| ≤ |Chebyshev.psi (k : ℝ) - k| + 1 :=
          (abs_sub _ _).trans (by linarith [hu_sub])
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        rw [abs_div, show |(q.totient : ℝ)| = q.totient from abs_of_nonneg (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      have hnum_nn : 0 ≤ Chebyshev.maxPsiModError (k : ℝ) q +
          (|Chebyshev.psi (k : ℝ) - k| + 1) / q.totient := (abs_nonneg _).trans hnum
      dsimp only [g, step]
      rw [abs_div, abs_of_pos hu_pos]
      exact (div_le_div_of_nonneg_right hnum hu_pos.le).trans
        (div_le_div_of_nonneg_left hnum_nn hk_pos hmem.1)
    have hint_le := intervalIntegral.integral_mono_ae_restrict (by linarith)
      (intervalIntegrable_abs_psiError_div q a (Nat.one_le_cast.mpr hk1) (by linarith))
      intervalIntegrable_const hae
    rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hint_le

private lemma maxPsiModError_nat_le_trivial {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    Chebyshev.maxPsiModError (n : ℝ) q ≤ ((n : ℝ) / q.totient + 1) * Real.log n := by
  have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_le_q : (q.totient : ℝ) ≤ q := Nat.cast_le.mpr (Nat.totient_le q)
  refine Chebyshev.maxPsiModError_le (by positivity) fun a ha ↦ ?_
  have ha_lt : a < q := mem_range.mp (mem_filter.mp ha).1
  have hcard : ((Ioc 0 n).filter (fun m : ℕ ↦ (m : ℤ) ≡ (a : ℤ) [ZMOD q])).card ≤
      n / q + 1 := by
    rw [← card_range (n / q + 1)]
    refine Finset.card_le_card_of_injOn (fun m ↦ m / q) ?_ ?_
    · intro m hm
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hm).1).2))
    · intro m₁ hm₁ m₂ hm₂ hdiv
      have hmod1 : m₁ ≡ a [MOD q] := Int.natCast_modEq_iff.mp (mem_filter.mp hm₁).2
      have hmod2 : m₂ ≡ a [MOD q] := Int.natCast_modEq_iff.mp (mem_filter.mp hm₂).2
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt] at hmod1 hmod2
      dsimp only at hdiv
      rw [← Nat.div_add_mod m₁ q, ← Nat.div_add_mod m₂ q, hdiv, hmod1, hmod2]
  have hpsi_mod_le : Chebyshev.psiIntMod (n : ℝ) q a ≤ ((n : ℝ) / q.totient + 1) * Real.log n := by
    rw [Chebyshev.psiIntMod_def, Nat.floor_natCast]
    have hsum : (∑ m ∈ (Ioc 0 n).filter (fun m : ℕ ↦ (m : ℤ) ≡ (a : ℤ) [ZMOD q]), vonMangoldt m) ≤
        ((n / q + 1 : ℕ) : ℝ) * Real.log n := by
      refine (sum_le_card_nsmul _ _ (Real.log n) fun m hm ↦ ?_).trans ?_
      · exact vonMangoldt_le_log.trans (Real.log_le_log
          (Nat.cast_pos.mpr (mem_Ioc.mp (mem_filter.mp hm).1).1)
          (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2))
      · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlog_nn
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hlog_nn)
    push_cast
    linarith [Nat.cast_div_le (m := n) (n := q) (α := ℝ),
      div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) htot_pos htot_le_q]
  have hpsi_le : Chebyshev.psi (n : ℝ) / q.totient ≤ ((n : ℝ) / q.totient + 1) * Real.log n := by
    have h1 : Chebyshev.psi (n : ℝ) ≤ (n : ℝ) * Real.log n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n),
        ArithmeticFunction.map_zero, zero_add]
      exact (sum_le_sum (g := fun _ ↦ Real.log n) fun m hm ↦
        vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hm).1)
          (Nat.cast_le.mpr (mem_Ioc.mp hm).2))).trans_eq (by simp)
    exact (div_le_div_of_nonneg_right h1 htot_pos.le).trans
      (by rw [mul_div_right_comm]; linarith)
  have hnn1 : 0 ≤ Chebyshev.psiIntMod (n : ℝ) q a := by
    rw [Chebyshev.psiIntMod_def]; exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hnn2 : 0 ≤ Chebyshev.psi (n : ℝ) / q.totient :=
    div_nonneg (Chebyshev.psi_nonneg _) htot_pos.le
  rw [abs_le]; constructor <;> linarith

private lemma rpow_log_le_mul_rpow {s : ℝ} (hs : 0 < s) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 3 ≤ z → (Real.log z) ^ R ≤ K * z ^ s := by
  let m : ℕ := ⌈max R 0⌉₊
  have hm_ge : R ≤ (m : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
  refine ⟨(m.factorial : ℝ) / s ^ m, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hrpow : (Real.log z) ^ R ≤ (Real.log z) ^ m := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
  have hexp := Real.pow_div_factorial_le_exp (s * Real.log z) (by positivity) m
  rw [mul_pow, show Real.exp (s * Real.log z) = z ^ s by
    rw [Real.rpow_def_of_pos hz_pos, mul_comm]] at hexp
  have hpow : (Real.log z) ^ m ≤ ((m.factorial : ℝ) / s ^ m) * z ^ s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs m), mul_comm]
    exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp).trans_eq (mul_comm _ _)
  exact hrpow.trans hpow

private lemma pnt_step_sum_le {A C_pnt K_aux z : ℝ} (hA : 0 < A) (hC_pnt : 0 < C_pnt)
    (hK_aux : 0 < K_aux) (hz : 3 ≤ z)
    (hPNT : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C_pnt * x / (Real.log x) ^ (2 * A + 5))
    (haux : (Real.log z) ^ (2 * A + 7) ≤ K_aux * Real.sqrt z)
    {N N₀ : ℕ} (hN1 : 1 ≤ N) (hN_le_3z : (N : ℝ) ≤ 3 * z)
    (hN₀_le : (N₀ : ℝ) ≤ z / (Real.log z) ^ (2 * A + 6))
    (htail : ∀ n ∈ Ioc N₀ N, 3 ≤ (n : ℝ) ∧ Real.log z / 2 ≤ Real.log n) :
    (8 * Real.log z) * (1 + ∑ n ∈ Icc 1 N, (|Chebyshev.psi (n : ℝ) - n| + 1) / (n : ℝ)) ≤
      (32 * K_aux + 48 + 24 * C_pnt * (2 : ℝ) ^ (2 * A + 5)) * z /
        (Real.log z) ^ (2 * A + 3) := by
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hlog_pos : 0 < Real.log z := by linarith
  have hsqrt_le_z : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨hz_pos.le, by nlinarith⟩
  have hlogN_le : Real.log N ≤ 2 * Real.log z := by
    have h3z_sq : 3 * z ≤ z ^ 2 := by nlinarith
    exact (Real.log_le_log (Nat.cast_pos.mpr hN1) (hN_le_3z.trans h3z_sq)).trans_eq
      (by rw [Real.log_pow]; ring)
  have harm_N : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ≤ 3 * Real.log z := by
    linarith [sum_Icc_one_div_le_one_add_log hN1]
  have hsum_split : (∑ n ∈ Icc 1 N, (|Chebyshev.psi (n : ℝ) - n| + 1) / (n : ℝ)) ≤
      3 * Real.log z + (∑ n ∈ Icc 1 N₀, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) +
      (∑ n ∈ Ioc N₀ N, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) := by
    have hsub : Icc 1 N ⊆ Icc 1 N₀ ∪ Ioc N₀ N := fun n hn ↦ by
      simp only [mem_Icc, mem_union, mem_Ioc] at hn ⊢; omega
    have hsp : (∑ n ∈ Icc 1 N, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) ≤
        (∑ n ∈ Icc 1 N₀, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) +
        (∑ n ∈ Ioc N₀ N, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
        (sum_union (s₁ := Icc 1 N₀) (s₂ := Ioc N₀ N) (disjoint_left.mpr fun n h1 h2 ↦ by
          have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega))
    simp_rw [add_div]; rw [sum_add_distrib]; linarith
  have hpnt_head : (∑ n ∈ Icc 1 N₀, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) ≤
      2 * (N₀ : ℝ) * Real.log z := by
    have hper : ∀ n ∈ Icc 1 N₀, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ) ≤ 2 * Real.log z :=
      fun n hn ↦ by
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        have hn_z : (n : ℝ) ≤ z := ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hN₀_le).trans
          (div_le_self hz_pos.le (Real.one_le_rpow hlog1 (by positivity)))
        have hpsi_le : Chebyshev.psi (n : ℝ) ≤ (n : ℝ) * Real.log z := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
            ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), ArithmeticFunction.map_zero, zero_add]
          exact (sum_le_sum (g := fun _ ↦ Real.log z) fun m hm ↦
            vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hm).1)
              ((Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans hn_z))).trans_eq (by simp)
        have habs : |Chebyshev.psi (n : ℝ) - n| ≤ 2 * (n : ℝ) * Real.log z := by
          rw [abs_le]; constructor <;> nlinarith [Chebyshev.psi_nonneg (n : ℝ),
            Nat.one_le_cast (α := ℝ).mpr hn1]
        exact (div_le_div_of_nonneg_right habs (Nat.cast_nonneg n)).trans_eq
          (by field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)])
    have hns := sum_le_card_nsmul _ _ _ hper
    rw [Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul] at hns
    exact hns.trans_eq (by ring)
  have hpnt_tail : (∑ n ∈ Ioc N₀ N, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ)) ≤
      3 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z / (Real.log z) ^ (2 * A + 5) := by
    have hper : ∀ n ∈ Ioc N₀ N, |Chebyshev.psi (n : ℝ) - n| / (n : ℝ) ≤
        C_pnt * (2 : ℝ) ^ (2 * A + 5) / (Real.log z) ^ (2 * A + 5) := fun n hn ↦ by
      rcases htail n hn with ⟨hn3, hlogn_lo⟩
      have hn_pos : (0 : ℝ) < n := by linarith
      have h1 : |Chebyshev.psi (n : ℝ) - n| / (n : ℝ) ≤ C_pnt / (Real.log n) ^ (2 * A + 5) :=
        (div_le_div_of_nonneg_right (hPNT n hn3) hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
      have h2 : (Real.log z / 2) ^ (2 * A + 5) ≤ (Real.log n) ^ (2 * A + 5) :=
        Real.rpow_le_rpow (by positivity) hlogn_lo (by positivity)
      refine h1.trans ((div_le_div_of_nonneg_left hC_pnt.le (by positivity) h2).trans_eq ?_)
      rw [Real.div_rpow hlog_pos.le zero_le_two, div_div_eq_mul_div]
    have hcard_tail : ((Ioc N₀ N).card : ℝ) ≤ 3 * z :=
      (Nat.cast_le.mpr ((Nat.card_Ioc N₀ N).le.trans (Nat.sub_le _ _))).trans hN_le_3z
    have hns := sum_le_card_nsmul _ _ _ hper
    rw [nsmul_eq_mul] at hns
    exact (hns.trans (mul_le_mul_of_nonneg_right hcard_tail (by positivity))).trans_eq (by ring)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos (2 * A + 3))]
  have h1 : (8 * Real.log z) * (1 + 3 * Real.log z) * (Real.log z) ^ (2 * A + 3) ≤
      32 * K_aux * z := by
    have hquad : (8 * Real.log z) * (1 + 3 * Real.log z) ≤ 32 * (Real.log z) ^ 2 := by nlinarith
    calc (8 * Real.log z) * (1 + 3 * Real.log z) * (Real.log z) ^ (2 * A + 3)
        ≤ 32 * (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
      _ ≤ 32 * (Real.log z) ^ (2 * A + 7) := by
          rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hlog_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)) (by norm_num)
      _ ≤ 32 * (K_aux * Real.sqrt z) := mul_le_mul_of_nonneg_left haux (by norm_num)
      _ ≤ 32 * K_aux * z := by nlinarith
  have h2 : (8 * Real.log z) * (2 * (N₀ : ℝ) * Real.log z) * (Real.log z) ^ (2 * A + 3) ≤
      48 * z := by
    have hrw : (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) ≤ (Real.log z) ^ (2 * A + 6) := by
      rw [← Real.rpow_two, ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hN₀_mul : (N₀ : ℝ) * (Real.log z) ^ (2 * A + 6) ≤ z :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos (2 * A + 6))).mp hN₀_le
    calc (8 * Real.log z) * (2 * (N₀ : ℝ) * Real.log z) * (Real.log z) ^ (2 * A + 3)
        = 16 * ((N₀ : ℝ) * ((Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3))) := by ring
      _ ≤ 16 * ((N₀ : ℝ) * (Real.log z) ^ (2 * A + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrw (Nat.cast_nonneg N₀))
            (by norm_num)
      _ ≤ 48 * z := by linarith
  have h3 : (8 * Real.log z) *
      (3 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z / (Real.log z) ^ (2 * A + 5)) *
      (Real.log z) ^ (2 * A + 3) ≤ 24 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z := by
    have hrw : (Real.log z) ^ (2 * A + 5) =
        Real.log z * Real.log z * (Real.log z) ^ (2 * A + 3) := by
      rw [show 2 * A + 5 = (1 + 1) + (2 * A + 3) by ring, Real.rpow_add hlog_pos,
        Real.rpow_add hlog_pos, Real.rpow_one]
    rw [hrw]
    have hle : Real.log z * (Real.log z) ^ (2 * A + 3) ≤
        Real.log z * Real.log z * (Real.log z) ^ (2 * A + 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    calc (8 * Real.log z) *
            (3 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z /
              (Real.log z * Real.log z * (Real.log z) ^ (2 * A + 3))) *
            (Real.log z) ^ (2 * A + 3)
        = 24 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z *
            ((Real.log z * (Real.log z) ^ (2 * A + 3)) /
              (Real.log z * Real.log z * (Real.log z) ^ (2 * A + 3))) := by ring
      _ ≤ 24 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hle) (by positivity)
      _ = 24 * C_pnt * (2 : ℝ) ^ (2 * A + 5) * z := mul_one _
  have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (hsum_split.trans (add_le_add (add_le_add le_rfl hpnt_head) hpnt_tail)) 1)
    (by positivity : 0 ≤ 8 * Real.log z)) (Real.rpow_nonneg hlog_pos.le (2 * A + 3))
  linarith [h1, h2, h3, htot]

private lemma bv_step_sum_le {A B₁ C₁ K_aux z : ℝ} (hA : 0 < A) (hC₁ : 0 < C₁)
    (hK_aux : 0 < K_aux) (hz : 3 ≤ z)
    (hBV : ∀ x : ℝ, 3 ≤ x → ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B₁ →
      (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError x q) ≤ C₁ * x / (Real.log x) ^ (2 * A + 5))
    (haux : (Real.log z) ^ (2 * A + 7) ≤ K_aux * Real.sqrt z)
    {Q N N₀ : ℕ} (hQ_sqrt : (Q : ℝ) ≤ Real.sqrt z)
    (htot_sum : ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 8 * Real.log z)
    (hN1 : 1 ≤ N) (hN_le_3z : (N : ℝ) ≤ 3 * z) (hN₀_le_N : N₀ ≤ N)
    (hN₀_le : (N₀ : ℝ) ≤ z / (Real.log z) ^ (2 * A + 6))
    (htail : ∀ n ∈ Ioc N₀ N,
      3 ≤ (n : ℝ) ∧ Real.log z / 2 ≤ Real.log n ∧ (Q : ℝ) ≤ Real.sqrt n / (Real.log n) ^ B₁) :
    (∑ n ∈ Icc 1 N, (1 / (n : ℝ)) * ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
      (64 * K_aux + 48 + 3 * C₁ * (2 : ℝ) ^ (2 * A + 5)) * z /
        (Real.log z) ^ (2 * A + 3) := by
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hlog_pos : 0 < Real.log z := by linarith
  have hlogN_le : Real.log N ≤ 2 * Real.log z := by
    have h3z_sq : 3 * z ≤ z ^ 2 := by nlinarith
    exact (Real.log_le_log (Nat.cast_pos.mpr hN1) (hN_le_3z.trans h3z_sq)).trans_eq
      (by rw [Real.log_pow]; ring)
  have harm_N : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ≤ 3 * Real.log z := by
    linarith [sum_Icc_one_div_le_one_add_log hN1]
  have hsp : (∑ n ∈ Icc 1 N, (1 / (n : ℝ)) *
      ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
      (∑ n ∈ Icc 1 N₀, (1 / (n : ℝ)) * ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) +
      (∑ n ∈ Ioc N₀ N, (1 / (n : ℝ)) * ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) := by
    have hsub : Icc 1 N ⊆ Icc 1 N₀ ∪ Ioc N₀ N := fun n hn ↦ by
      simp only [mem_Icc, mem_union, mem_Ioc] at hn ⊢; omega
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ Chebyshev.maxPsiModError_nonneg _ _)).trans_eq
      (sum_union (disjoint_left.mpr fun n h1 h2 ↦ by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega))
  have hbv_head : (∑ n ∈ Icc 1 N₀, (1 / (n : ℝ)) *
      ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
      16 * (N₀ : ℝ) * (Real.log z) ^ 2 + 6 * (Q : ℝ) * (Real.log z) ^ 2 := by
    have hper : ∀ n ∈ Icc 1 N₀, (1 / (n : ℝ)) *
        (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
        16 * (Real.log z) ^ 2 + (2 * (Q : ℝ) * Real.log z) * (1 / (n : ℝ)) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlogn : Real.log n ≤ 2 * Real.log z :=
        (Real.log_le_log hn_pos (Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans hN₀_le_N))).trans
          hlogN_le
      have hq_sum : (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
          ((n : ℝ) * (8 * Real.log z) + (Q : ℝ)) * (2 * Real.log z) := by
        have h1 : (∑ q ∈ Icc 1 Q, ((n : ℝ) / q.totient + 1)) =
            (n : ℝ) * (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) + (Q : ℝ) := by
          rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul,
            mul_one, mul_sum]
          exact congrArg (· + (Q : ℝ)) (sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _)
        calc (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q)
            ≤ ∑ q ∈ Icc 1 Q, ((n : ℝ) / q.totient + 1) * (2 * Real.log z) :=
              sum_le_sum fun q hq ↦ (maxPsiModError_nat_le_trivial hn1 (mem_Icc.mp hq).1).trans
                (mul_le_mul_of_nonneg_left hlogn (by positivity))
          _ = ((n : ℝ) * (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) + (Q : ℝ)) * (2 * Real.log z) := by
              rw [← sum_mul, h1]
          _ ≤ ((n : ℝ) * (8 * Real.log z) + (Q : ℝ)) * (2 * Real.log z) :=
              mul_le_mul_of_nonneg_right
                (add_le_add (mul_le_mul_of_nonneg_left htot_sum hn_pos.le) le_rfl)
                (by positivity)
      exact (mul_le_mul_of_nonneg_left hq_sum (by positivity)).trans_eq
        (by field_simp [hn_pos.ne']; ring)
    have hharm0 : ∑ n ∈ Icc 1 N₀, 1 / (n : ℝ) ≤ 3 * Real.log z :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hN₀_le_N)
        fun _ _ _ ↦ by positivity).trans harm_N
    calc (∑ n ∈ Icc 1 N₀, (1 / (n : ℝ)) * ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q)
        ≤ ∑ n ∈ Icc 1 N₀, (16 * (Real.log z) ^ 2 + (2 * (Q : ℝ) * Real.log z) * (1 / (n : ℝ))) :=
          sum_le_sum hper
      _ = 16 * (N₀ : ℝ) * (Real.log z) ^ 2 +
            (2 * (Q : ℝ) * Real.log z) * ∑ n ∈ Icc 1 N₀, 1 / (n : ℝ) := by
          rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul,
            ← mul_sum]; ring
      _ ≤ 16 * (N₀ : ℝ) * (Real.log z) ^ 2 + 6 * (Q : ℝ) * (Real.log z) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hharm0 (by positivity : 0 ≤ 2 * (Q : ℝ) * Real.log z)
          linarith
  have hbv_tail : (∑ n ∈ Ioc N₀ N, (1 / (n : ℝ)) *
      ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
      3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z / (Real.log z) ^ (2 * A + 5) := by
    have hper : ∀ n ∈ Ioc N₀ N, (1 / (n : ℝ)) *
        (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
        C₁ * (2 : ℝ) ^ (2 * A + 5) / (Real.log z) ^ (2 * A + 5) := fun n hn ↦ by
      rcases htail n hn with ⟨hn3, hlogn_lo, hQ_n⟩
      have hn_pos : (0 : ℝ) < n := by linarith
      have h1 : (1 / (n : ℝ)) * (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q) ≤
          C₁ / (Real.log n) ^ (2 * A + 5) :=
        (mul_le_mul_of_nonneg_left (hBV n hn3 Q hQ_n) (by positivity)).trans_eq
          (by field_simp [hn_pos.ne'])
      have h2 : (Real.log z / 2) ^ (2 * A + 5) ≤ (Real.log n) ^ (2 * A + 5) :=
        Real.rpow_le_rpow (by positivity) hlogn_lo (by positivity)
      refine h1.trans ((div_le_div_of_nonneg_left hC₁.le (by positivity) h2).trans_eq ?_)
      rw [Real.div_rpow hlog_pos.le zero_le_two, div_div_eq_mul_div]
    have hcard_tail : ((Ioc N₀ N).card : ℝ) ≤ 3 * z :=
      (Nat.cast_le.mpr ((Nat.card_Ioc N₀ N).le.trans (Nat.sub_le _ _))).trans hN_le_3z
    have hns := sum_le_card_nsmul _ _ _ hper
    rw [nsmul_eq_mul] at hns
    exact (hns.trans (mul_le_mul_of_nonneg_right hcard_tail (by positivity))).trans_eq (by ring)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos (2 * A + 3))]
  have hb1 : 16 * (N₀ : ℝ) * (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) ≤ 48 * z := by
    have hrw : (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) ≤ (Real.log z) ^ (2 * A + 6) := by
      rw [← Real.rpow_two, ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hN₀_mul : (N₀ : ℝ) * (Real.log z) ^ (2 * A + 6) ≤ z :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos (2 * A + 6))).mp hN₀_le
    calc 16 * (N₀ : ℝ) * (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3)
        = 16 * ((N₀ : ℝ) * ((Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3))) := by ring
      _ ≤ 16 * ((N₀ : ℝ) * (Real.log z) ^ (2 * A + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrw (Nat.cast_nonneg N₀))
            (by norm_num)
      _ ≤ 48 * z := by linarith
  have hb2 : 6 * (Q : ℝ) * (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) ≤ 64 * K_aux * z := by
    have h1 : (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) ≤ (Real.log z) ^ (2 * A + 7) := by
      rw [← Real.rpow_two, ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have h2 : (Q : ℝ) * ((Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3)) ≤
        Real.sqrt z * (K_aux * Real.sqrt z) :=
      mul_le_mul hQ_sqrt (h1.trans haux) (by positivity) (Real.sqrt_nonneg z)
    have h2' : (Q : ℝ) * ((Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3)) ≤ K_aux * z :=
      h2.trans_eq (by rw [mul_left_comm, Real.mul_self_sqrt hz_pos.le])
    have h6 := mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 6)
    have hKz : 0 ≤ K_aux * z := by positivity
    linarith [show 6 * ((Q : ℝ) * ((Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3))) =
      6 * (Q : ℝ) * (Real.log z) ^ 2 * (Real.log z) ^ (2 * A + 3) by ring]
  have hb3 : (3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z / (Real.log z) ^ (2 * A + 5)) *
      (Real.log z) ^ (2 * A + 3) ≤ 3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z := by
    have hle : (Real.log z) ^ (2 * A + 3) ≤ (Real.log z) ^ (2 * A + 5) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    calc (3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z / (Real.log z) ^ (2 * A + 5)) *
            (Real.log z) ^ (2 * A + 3)
        = 3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z *
            ((Real.log z) ^ (2 * A + 3) / (Real.log z) ^ (2 * A + 5)) := by ring
      _ ≤ 3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hle) (by positivity)
      _ = 3 * C₁ * (2 : ℝ) ^ (2 * A + 5) * z := mul_one _
  have htot := mul_le_mul_of_nonneg_right (hsp.trans (add_le_add hbv_head hbv_tail))
    (Real.rpow_nonneg hlog_pos.le (2 * A + 3))
  linarith [hb1, hb2, hb3, htot]

private lemma sum_Icc_maxRieszLogError_one_large_le {A B₁ C₁ C_pnt K_aux z : ℝ}
    (hA : 0 < A) (hB₁ : 0 < B₁) (hC₁ : 0 < C₁) (hC_pnt : 0 < C_pnt) (hK_aux : 0 < K_aux)
    (hz : 3 ≤ z)
    (hBV : ∀ x : ℝ, 3 ≤ x → ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B₁ →
      (∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError x q) ≤ C₁ * x / (Real.log x) ^ (2 * A + 5))
    (hPNT : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C_pnt * x / (Real.log x) ^ (2 * A + 5))
    (haux : (Real.log z) ^ (2 * A + 7) ≤ K_aux * Real.sqrt z)
    (hlarge1 : 4 * (Real.log z) ^ (2 * A + 6) ≤ Real.sqrt z)
    (hlarge2 : (2 : ℝ) ^ B₁ ≤ Real.log z)
    {Q : ℕ} (hQ_pos : 0 < Q)
    (hQ_le : (Q : ℝ) ≤ Real.sqrt z / (Real.log z) ^ (B₁ + (2 * A + 6) / 2 + 1)) :
    (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n) ((q.totient : ℝ)⁻¹) 1 q
      (Real.exp 1 * z)) ≤
      (96 * K_aux + 96 + 3 * (C₁ + 8 * C_pnt) * (2 : ℝ) ^ (2 * A + 5)) * z /
        (Real.log z) ^ (2 * A + 3) := by
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hlog_pos : 0 < Real.log z := by linarith
  let A₁ : ℝ := 2 * A + 6
  let X : ℝ := Real.exp 1 * z
  let N : ℕ := ⌊X⌋₊
  have hX_ge1 : 1 ≤ X := by dsimp [X]; nlinarith [Real.one_le_exp zero_le_one]
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hX_ge1
  have hN_le_3z : (N : ℝ) ≤ 3 * z :=
    (Nat.floor_le (by positivity)).trans (by dsimp [X]; nlinarith [Real.exp_one_lt_three])
  have hlogN_le : Real.log N ≤ 2 * Real.log z := by
    have h3z_sq : 3 * z ≤ z ^ 2 := by nlinarith
    exact (Real.log_le_log (Nat.cast_pos.mpr hN1) (hN_le_3z.trans h3z_sq)).trans_eq
      (by rw [Real.log_pow]; ring)
  have hQ_sqrt : (Q : ℝ) ≤ Real.sqrt z :=
    hQ_le.trans (div_le_self (Real.sqrt_nonneg z) (Real.one_le_rpow hlog1 (by positivity)))
  have hsqrt_le_z : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨hz_pos.le, by nlinarith⟩
  have htot_sum : ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 8 * Real.log z := by
    have h1 : (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) = Nat.reciprocalTotientSum Q := by
      rw [Nat.reciprocalTotientSum_def]; simp_rw [one_div]
    rw [h1]
    linarith [Nat.reciprocalTotientSum_le hQ_pos,
      Real.log_le_log (Nat.cast_pos.mpr hQ_pos) (hQ_sqrt.trans hsqrt_le_z)]
  let N₀ : ℕ := ⌊z / (Real.log z) ^ A₁⌋₊
  have hz_div_ge : 4 * Real.sqrt z ≤ z / (Real.log z) ^ A₁ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A₁)]
    calc 4 * Real.sqrt z * (Real.log z) ^ A₁
        = Real.sqrt z * (4 * (Real.log z) ^ A₁) := by ring
      _ ≤ Real.sqrt z * Real.sqrt z := mul_le_mul_of_nonneg_left hlarge1 (Real.sqrt_nonneg z)
      _ = z := Real.mul_self_sqrt hz_pos.le
  have hsqrt_ge1 : 1 ≤ Real.sqrt z := Real.one_le_sqrt.mpr (by linarith)
  have hN₀_ge4 : 4 ≤ N₀ := Nat.le_floor (by push_cast; linarith)
  have hN₀_le : (N₀ : ℝ) ≤ z / (Real.log z) ^ A₁ := Nat.floor_le (by positivity)
  have hN₀_le_N : N₀ ≤ N := Nat.floor_mono
    ((div_le_self hz_pos.le (Real.one_le_rpow hlog1 (by positivity))).trans
      (by dsimp [X]; nlinarith [Real.one_le_exp zero_le_one]))
  have hstep_sum : (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n)
      ((q.totient : ℝ)⁻¹) 1 q X) ≤
      (8 * Real.log z) *
        (1 + ∑ n ∈ Icc 1 N, (|Chebyshev.psi (n : ℝ) - n| + 1) / (n : ℝ)) +
      ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) * ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q := by
    refine (sum_le_sum fun q hq ↦ maxRieszLogError_vonMangoldt_one_le (mem_Icc.mp hq).1
      hX_ge1).trans ?_
    rw [sum_add_distrib, sum_comm (s := Icc 1 Q) (t := Icc 1 N)]
    have hrw : (∑ n ∈ Icc 1 N, ∑ q ∈ Icc 1 Q,
        (Chebyshev.maxPsiModError (n : ℝ) q +
          (|Chebyshev.psi (n : ℝ) - n| + 1) / q.totient) / (n : ℝ)) =
        (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) *
          (∑ n ∈ Icc 1 N, (|Chebyshev.psi (n : ℝ) - n| + 1) / (n : ℝ)) +
        ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) * ∑ q ∈ Icc 1 Q, Chebyshev.maxPsiModError (n : ℝ) q := by
      simp_rw [add_div, sum_add_distrib]
      rw [add_comm]; congr 1
      · symm; rw [mul_add, mul_sum, mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine sum_congr rfl fun n _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun q _ ↦ by ring
        · refine sum_congr rfl fun n _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun q _ ↦ by ring
      · refine sum_congr rfl fun n _ ↦ ?_
        rw [mul_sum]; exact sum_congr rfl fun q _ ↦ by ring
    rw [hrw]
    have hnn : 0 ≤ 1 + ∑ n ∈ Icc 1 N, (|Chebyshev.psi (n : ℝ) - n| + 1) / (n : ℝ) :=
      add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ by positivity)
    linarith [mul_le_mul_of_nonneg_right htot_sum hnn]
  have htail_props : ∀ n ∈ Ioc N₀ N, 3 ≤ (n : ℝ) ∧
      Real.log z / 2 ≤ Real.log n ∧ (Q : ℝ) ≤ Real.sqrt n / (Real.log n) ^ B₁ := fun n hn ↦ by
    rcases mem_Ioc.mp hn with ⟨hn_gt, hnN⟩
    have hn_div : z / (Real.log z) ^ A₁ < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn_gt)
    have hn_ge_sqrt : Real.sqrt z ≤ (n : ℝ) := by linarith
    have hn3 : 3 ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    have hlogn_lo : Real.log z / 2 ≤ Real.log n := by
      rw [← Real.log_sqrt hz_pos.le]
      exact Real.log_le_log (Real.sqrt_pos.mpr hz_pos) hn_ge_sqrt
    have hlogn_hi : Real.log n ≤ 2 * Real.log z :=
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hnN)).trans hlogN_le
    have hpow_logn : (Real.log n) ^ B₁ ≤ (Real.log z) ^ (B₁ + 1) := by
      calc (Real.log n) ^ B₁ ≤ (2 * Real.log z) ^ B₁ :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogn_hi hB₁.le
        _ = (2 : ℝ) ^ B₁ * (Real.log z) ^ B₁ := Real.mul_rpow zero_le_two hlog_pos.le
        _ ≤ Real.log z * (Real.log z) ^ B₁ := mul_le_mul_of_nonneg_right hlarge2 (by positivity)
        _ = (Real.log z) ^ (B₁ + 1) := by rw [Real.rpow_add hlog_pos, Real.rpow_one, mul_comm]
    have hsqrt_div : Real.sqrt z / (Real.log z) ^ (A₁ / 2) ≤ Real.sqrt n := by
      have h1 : Real.sqrt (z / (Real.log z) ^ A₁) ≤ Real.sqrt n := Real.sqrt_le_sqrt hn_div.le
      rwa [Real.sqrt_div hz_pos.le, Real.sqrt_eq_rpow ((Real.log z) ^ A₁),
        ← Real.rpow_mul hlog_pos.le, show A₁ * (1 / 2) = A₁ / 2 by ring] at h1
    have hQ_n : (Q : ℝ) ≤ Real.sqrt n / (Real.log n) ^ B₁ := by
      have hB_eq : (Real.log z) ^ (B₁ + A₁ / 2 + 1) =
          (Real.log z) ^ (A₁ / 2) * (Real.log z) ^ (B₁ + 1) := by
        rw [show B₁ + A₁ / 2 + 1 = A₁ / 2 + (B₁ + 1) by ring, Real.rpow_add hlog_pos]
      have h1 : Real.sqrt z / (Real.log z) ^ (B₁ + A₁ / 2 + 1) =
          (Real.sqrt z / (Real.log z) ^ (A₁ / 2)) / (Real.log z) ^ (B₁ + 1) := by
        rw [hB_eq, div_div]
      exact (hQ_le.trans_eq h1).trans (div_le_div₀ (Real.sqrt_nonneg n) hsqrt_div
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B₁) hpow_logn)
    exact ⟨hn3, hlogn_lo, hQ_n⟩
  exact hstep_sum.trans ((add_le_add
    (pnt_step_sum_le hA hC_pnt hK_aux hz hPNT haux hN1 hN_le_3z hN₀_le
      fun n hn ↦ ⟨(htail_props n hn).1, (htail_props n hn).2.1⟩)
    (bv_step_sum_le hA hC₁ hK_aux hz hBV haux hQ_sqrt htot_sum hN1 hN_le_3z hN₀_le_N hN₀_le
      htail_props)).trans_eq (by ring))

/-- **Supremum composite-modulus Bombieri–Vinogradov bound for `LargeSieve.maxRieszLogError`** at
smoothing order $0$ and weight `ArithmeticFunction.vonMangoldt`: for every $A > 0$, there exist
$B > 0$ and $C > 0$ such that for all $z \ge 3$ and $Q \le \sqrt{z} / (\log z)^B$,
$\sum_{q=1}^Q E_0(z; \Lambda, \varphi(q)^{-1}, q) \le C z / (\log z)^A$. -/
theorem exists_sum_Icc_maxRieszLogError_vonMangoldt_zero_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 3 ≤ z →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B →
        (∑ q ∈ Finset.Icc 1 Q,
          LargeSieve.maxRieszLogError (fun n ↦ ArithmeticFunction.vonMangoldt n)
            ((q.totient : ℝ)⁻¹) 0 q z) ≤
          C * z / (Real.log z) ^ A := by
  let A₁ : ℝ := 2 * A + 6
  obtain ⟨B₁, hB₁_pos, C₁, hC₁_pos, hBV⟩ :=
    Chebyshev.exists_sum_Icc_maxPsiModError_le (2 * A + 5) (by positivity)
  obtain ⟨C_pnt, hC_pnt_pos, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error (2 * A + 5)
  obtain ⟨C_gal, hC_gal_pos, hGal⟩ := exists_sum_maxRieszLogError_zero_le 1
  obtain ⟨K_aux, hK_aux_pos, hK_aux⟩ := rpow_log_le_mul_rpow (s := 1 / 2) (by norm_num) (2 * A + 7)
  have haux_sqrt : ∀ z : ℝ, 3 ≤ z → (Real.log z) ^ (2 * A + 7) ≤ K_aux * Real.sqrt z :=
    fun z hz ↦ by simpa [Real.sqrt_eq_rpow] using hK_aux z hz
  let L₀ : ℝ := max 4 (max (4 * K_aux) ((2 : ℝ) ^ B₁))
  have hL₀_pos : 0 < L₀ := lt_max_of_lt_left (by norm_num)
  let B : ℝ := B₁ + A₁ / 2 + 1
  let C_E1 : ℝ := 96 * K_aux + 96 + 3 * (C₁ + 8 * C_pnt) * (2 : ℝ) ^ (2 * A + 5)
  let C_big : ℝ := C_gal * (8 + C_E1)
  let C_small : ℝ := 2 * Real.exp L₀ * L₀ ^ (A + 1)
  refine ⟨B, by positivity, ⟨max C_big C_small, lt_max_of_lt_left (by positivity),
    fun z hz Q hQ_le ↦ ?_⟩⟩
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hlog_pos : 0 < Real.log z := by linarith
  rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
  · simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]; positivity
  have hQ_sqrt : (Q : ℝ) ≤ Real.sqrt z :=
    hQ_le.trans (div_le_self (Real.sqrt_nonneg z) (Real.one_le_rpow hlog1 (by positivity)))
  have hsqrt_le_z : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨hz_pos.le, by nlinarith⟩
  by_cases hsmall : Real.log z ≤ L₀
  · have hz_exp : z ≤ Real.exp L₀ := by
      rw [← Real.exp_log hz_pos]; exact Real.exp_le_exp.mpr hsmall
    have hper_q : ∀ q ∈ Icc 1 Q,
        maxRieszLogError (fun n ↦ vonMangoldt n) ((q.totient : ℝ)⁻¹) 0 q z ≤
          2 * z * Real.log z := fun q hq ↦ by
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      rw [maxRieszLogError_eq_sup' _ _ 0 hq1 hz_pos.le, sup'_le_iff]
      intro a _
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, hz_pos.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨y, ⟨hy0, hyz⟩, rfl⟩; dsimp only
      rw [rieszLogError_of_nonneg _ _ 0 q a hy0]
      have hr_le : rieszLogSum (fun n ↦ vonMangoldt n) 0 q a y ≤ z * Real.log z := by
        refine (rieszLogSum_mono (fun _ ↦ vonMangoldt_nonneg) 0 q a hyz).trans ?_
        rw [rieszLogSum_zero _ q a (by linarith)]
        calc (∑ m ∈ (Icc 1 ⌊z⌋₊).filter (fun m ↦ m ≡ a [MOD q]), vonMangoldt m)
            ≤ ∑ _m ∈ Icc 1 ⌊z⌋₊, Real.log z :=
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
                vonMangoldt_nonneg).trans (sum_le_sum fun m hm ↦
                  vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hm).1)
                    ((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le hz_pos.le))))
          _ ≤ z * Real.log z := by
              simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.floor_le hz_pos.le) hlog_pos.le
      have hr_nn : 0 ≤ rieszLogSum (fun n ↦ vonMangoldt n) 0 q a y :=
        rieszLogSum_nonneg (fun _ ↦ vonMangoldt_nonneg) 0 q a y
      have hmu_le : (q.totient : ℝ)⁻¹ * y ≤ z * Real.log z := by
        have h1 : (q.totient : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1))
        nlinarith
      have hmu_nn : 0 ≤ (q.totient : ℝ)⁻¹ * y := by positivity
      rw [abs_le]; constructor <;> linarith
    have hsum_q : (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n)
        ((q.totient : ℝ)⁻¹) 0 q z) ≤ (Q : ℝ) * (2 * z * Real.log z) :=
      (sum_le_card_nsmul _ _ _ hper_q).trans_eq (by simp)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    have hpow_le : Real.log z * (Real.log z) ^ A ≤ L₀ ^ (A + 1) := by
      rw [show A + 1 = 1 + A by ring, Real.rpow_add hL₀_pos, Real.rpow_one]
      exact mul_le_mul hsmall (Real.rpow_le_rpow hlog_pos.le hsmall hA.le)
        (by positivity) hL₀_pos.le
    have hQ_exp : (Q : ℝ) ≤ Real.exp L₀ := (hQ_sqrt.trans hsqrt_le_z).trans hz_exp
    calc (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n) ((q.totient : ℝ)⁻¹) 0 q z) *
            (Real.log z) ^ A
        ≤ (Q : ℝ) * (2 * z * Real.log z) * (Real.log z) ^ A :=
          mul_le_mul_of_nonneg_right hsum_q (by positivity)
      _ = 2 * z * ((Q : ℝ) * (Real.log z * (Real.log z) ^ A)) := by ring
      _ ≤ 2 * z * (Real.exp L₀ * L₀ ^ (A + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hQ_exp hpow_le (by positivity) (by positivity))
            (by positivity)
      _ = C_small * z := by dsimp [C_small]; ring
      _ ≤ max C_big C_small * z := mul_le_mul_of_nonneg_right (le_max_right _ _) hz_pos.le
  · push Not at hsmall
    have h4K : 4 * K_aux < Real.log z :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hsmall
    have hlarge2 : (2 : ℝ) ^ B₁ ≤ Real.log z :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hsmall).le
    have hlarge1 : 4 * (Real.log z) ^ A₁ ≤ Real.sqrt z := by
      have h1 := haux_sqrt z hz
      rw [show 2 * A + 7 = 1 + A₁ by dsimp [A₁]; ring, Real.rpow_add hlog_pos,
        Real.rpow_one] at h1
      have h2 : 4 * K_aux * (Real.log z) ^ A₁ ≤ Real.log z * (Real.log z) ^ A₁ :=
        mul_le_mul_of_nonneg_right h4K.le (by positivity)
      nlinarith [Real.sqrt_nonneg z]
    let lam : ℝ := ((Real.log z) ^ (A + 1))⁻¹
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hlog1 (by positivity))
    have hstep_gal := hGal (Icc 1 Q) (w := fun n ↦ vonMangoldt n) (fun _ ↦ vonMangoldt_nonneg)
      (μ := fun q ↦ (q.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity) hz_pos.le hlam_pos hlam_le
    dsimp only [lam] at hstep_gal
    simp only [show 1 * (1 + 1) / 2 = 1 by decide, pow_one, inv_inv] at hstep_gal
    have htot_sum : ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 8 * Real.log z := by
      have h1 : (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) = Nat.reciprocalTotientSum Q := by
        rw [Nat.reciprocalTotientSum_def]; simp_rw [one_div]
      rw [h1]
      linarith [Nat.reciprocalTotientSum_le hQ_pos,
        Real.log_le_log (Nat.cast_pos.mpr hQ_pos) (hQ_sqrt.trans hsqrt_le_z)]
    have h1_gal : ((Real.log z) ^ (A + 1))⁻¹ * z * (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹) ≤
        8 * z / (Real.log z) ^ A := by
      calc ((Real.log z) ^ (A + 1))⁻¹ * z * (∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹)
          ≤ ((Real.log z) ^ (A + 1))⁻¹ * z * (8 * Real.log z) :=
            mul_le_mul_of_nonneg_left htot_sum (by positivity)
        _ = 8 * z / (Real.log z) ^ A := by
            rw [Real.rpow_add hlog_pos, Real.rpow_one]; field_simp
    have hE1 := sum_Icc_maxRieszLogError_one_large_le hA hB₁_pos hC₁_pos hC_pnt_pos hK_aux_pos
      hz hBV hPNT (haux_sqrt z hz) hlarge1 hlarge2 hQ_pos hQ_le
    have h2_gal : (Real.log z) ^ (A + 1) *
        (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n)
          ((q.totient : ℝ)⁻¹) 1 q (Real.exp 1 * z)) ≤
        C_E1 * z / (Real.log z) ^ A := by
      calc (Real.log z) ^ (A + 1) *
              (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n)
                ((q.totient : ℝ)⁻¹) 1 q (Real.exp 1 * z))
          ≤ (Real.log z) ^ (A + 1) * (C_E1 * z / (Real.log z) ^ (2 * A + 3)) :=
            mul_le_mul_of_nonneg_left hE1 (by positivity)
        _ = C_E1 * z / (Real.log z) ^ (A + 2) := by
            have hrw : (Real.log z) ^ (2 * A + 3) =
                (Real.log z) ^ (A + 1) * (Real.log z) ^ (A + 2) := by
              rw [show 2 * A + 3 = (A + 1) + (A + 2) by ring, Real.rpow_add hlog_pos]
            rw [hrw]; field_simp
        _ ≤ C_E1 * z / (Real.log z) ^ A :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos A)
              (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))
    calc (∑ q ∈ Icc 1 Q, maxRieszLogError (fun n ↦ vonMangoldt n) ((q.totient : ℝ)⁻¹) 0 q z)
        ≤ C_gal * (8 * z / (Real.log z) ^ A + C_E1 * z / (Real.log z) ^ A) :=
          hstep_gal.trans (mul_le_mul_of_nonneg_left (add_le_add h1_gal h2_gal) hC_gal_pos.le)
      _ = C_big * z / (Real.log z) ^ A := by dsimp [C_big]; ring
      _ ≤ max C_big C_small * z / (Real.log z) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hz_pos.le) (by positivity)

end LargeSieve

/-! ### Continuous Abel transfer and supremum Bombieri–Vinogradov theorem for `π - Li / φ` -/

private lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
  have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hd := (Real.hasDerivAt_inv_log (by positivity : t ≠ 0) ht.ne' (by linarith : t ≠ -1)).neg
  convert hd using 1; field_simp

private lemma continuousOn_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact ((continuousOn_id' _).mul ((Real.continuousOn_log.mono fun t ht ↦
    (by linarith [ht.1] : t ≠ 0)).pow 2)).inv₀ fun t ht ↦
      (mul_pos (by linarith [ht.1]) (pow_pos (Real.log_pos (lt_of_lt_of_le ha ht.1)) 2)).ne'

private lemma integral_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t * (Real.log t) ^ 2)⁻¹) = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ -(Real.log u)⁻¹)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht; exact hasDerivAt_neg_inv_log (lt_of_lt_of_le ha ht.1))
    (continuousOn_inv_mul_log_sq ha hab).intervalIntegrable
  linarith

private noncomputable def primeIndTerm (p : ℕ) (t : ℝ) : ℝ :=
  (if (p : ℝ) ≤ t then Real.log p else 0) * (t * (Real.log t) ^ 2)⁻¹

private lemma intervalIntegrable_primeIndTerm_left {p : ℕ} (hp : p.Prime) :
    IntervalIntegrable (primeIndTerm p) volume 2 (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (p : ℝ) := by rw [ae_iff]; simp
  exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (hne.mono fun t ht hmem ↦ by
      rw [Set.uIoc_of_le hp2] at hmem; dsimp [primeIndTerm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hmem.2 ht) (not_lt.mpr h),
        zero_mul]))

private lemma intervalIntegrable_primeIndTerm_right {p : ℕ} (hp : p.Prime) {y : ℝ}
    (hpy : (p : ℝ) ≤ y) :
    IntervalIntegrable (primeIndTerm p) volume (p : ℝ) y := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ((continuousOn_inv_mul_log_sq (lt_of_lt_of_le one_lt_two hp2)
    hpy).intervalIntegrable.const_mul (Real.log p)).congr fun t ht ↦ by
      rw [Set.uIoc_of_le hpy] at ht; dsimp [primeIndTerm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1.le h]

private lemma intervalIntegrable_primeIndTerm {p : ℕ} (hp : p.Prime) {y : ℝ} (hpy : (p : ℝ) ≤ y) :
    IntervalIntegrable (primeIndTerm p) volume 2 y :=
  (intervalIntegrable_primeIndTerm_left hp).trans (intervalIntegrable_primeIndTerm_right hp hpy)

private lemma integral_primeIndTerm {p : ℕ} (hp : p.Prime) {y : ℝ} (hpy : (p : ℝ) ≤ y) :
    (∫ t in (2 : ℝ)..y, primeIndTerm p t) = 1 - Real.log p / Real.log y := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (p : ℝ) := by rw [ae_iff]; simp
  have h_left : (∫ t in (2 : ℝ)..(p : ℝ), primeIndTerm p t) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hne.mono fun t ht hmem ↦ by
      rw [Set.uIoc_of_le hp2] at hmem; dsimp [primeIndTerm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hmem.2 ht) (not_lt.mpr h),
        zero_mul]), intervalIntegral.integral_zero]
  have h_right : (∫ t in (p : ℝ)..y, primeIndTerm p t) = 1 - Real.log p / Real.log y := by
    have hcongr : (∫ t in (p : ℝ)..y, primeIndTerm p t) =
        ∫ t in (p : ℝ)..y, Real.log p * (t * (Real.log t) ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hpy] at ht; dsimp [primeIndTerm]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_inv_mul_log_sq (lt_of_lt_of_le one_lt_two hp2) hpy]
    have hlp : Real.log p ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two hp2)).ne'
    have hly : Real.log y ≠ 0 := (Real.log_pos (lt_of_lt_of_le one_lt_two (hp2.trans hpy))).ne'
    field_simp [hlp, hly]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_primeIndTerm_left hp) (intervalIntegrable_primeIndTerm_right hp hpy),
    h_left, zero_add, h_right]

private lemma primeCountingMod_eq_thetaIntMod_div_log_add_integral {y : ℝ} (hy2 : 2 ≤ y)
    (q : ℕ) (a : ℤ) :
    IntervalIntegrable (fun t ↦ Chebyshev.thetaIntMod t q a / (t * (Real.log t) ^ 2))
      volume 2 y ∧
      (Nat.primeCountingMod y q a : ℝ) =
        Chebyshev.thetaIntMod y q a / Real.log y +
          ∫ t in (2 : ℝ)..y, Chebyshev.thetaIntMod t q a / (t * (Real.log t) ^ 2) := by
  let S := (Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])
  have hS_props : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y := fun p hp ↦
    ⟨(mem_filter.mp hp).2.1,
      (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have htheta_eq : ∀ t ∈ Set.uIcc 2 y,
      Chebyshev.thetaIntMod t q a / (t * (Real.log t) ^ 2) = ∑ p ∈ S, primeIndTerm p t := by
    intro t ht; rw [Set.uIcc_of_le hy2] at ht
    rw [Chebyshev.thetaIntMod_def]
    have hfilt : (Ioc 0 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) =
        S.filter (fun p : ℕ ↦ (p : ℝ) ≤ t) := by
      ext p; simp only [S, mem_filter, mem_Ioc, mem_Icc]
      have hfl : p ≤ ⌊t⌋₊ ↔ (p : ℝ) ≤ t := Nat.le_floor_iff (by linarith [ht.1])
      exact ⟨fun ⟨⟨hp0, hpt⟩, hpr, hm⟩ ↦ ⟨⟨⟨by omega, hpt.trans (Nat.floor_mono ht.2)⟩, hpr, hm⟩,
          hfl.mp hpt⟩,
        fun ⟨⟨⟨hp1, _⟩, hpr, hm⟩, hpt⟩ ↦ ⟨⟨by omega, hfl.mpr hpt⟩, hpr, hm⟩⟩
    rw [hfilt, sum_filter, div_eq_mul_inv, sum_mul]; rfl
  have hint_sum := IntervalIntegrable.sum S fun p hp ↦
    intervalIntegrable_primeIndTerm (hS_props p hp).1 (hS_props p hp).2
  rw [Finset.sum_fn] at hint_sum
  have hint : IntervalIntegrable (fun t ↦ Chebyshev.thetaIntMod t q a / (t * (Real.log t) ^ 2))
      volume 2 y := hint_sum.congr fun t ht ↦
        (htheta_eq t (Set.uIoc_subset_uIcc ht)).symm
  refine ⟨hint, ?_⟩
  have hcard_S : (Nat.primeCountingMod y q a : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by
    rw [Nat.primeCountingMod_def]; simp [S]
  have htheta_S : Chebyshev.thetaIntMod y q a = ∑ p ∈ S, Real.log p := by
    rw [Chebyshev.thetaIntMod_def]
    refine sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [S, mem_filter, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩
  have hint_val : (∫ t in (2 : ℝ)..y, Chebyshev.thetaIntMod t q a / (t * (Real.log t) ^ 2)) =
      (Nat.primeCountingMod y q a : ℝ) - Chebyshev.thetaIntMod y q a / Real.log y := by
    rw [intervalIntegral.integral_congr htheta_eq,
      intervalIntegral.integral_finsetSum fun p hp ↦
        intervalIntegrable_primeIndTerm (hS_props p hp).1 (hS_props p hp).2,
      sum_congr rfl fun p hp ↦ integral_primeIndTerm (hS_props p hp).1 (hS_props p hp).2,
      sum_sub_distrib, ← sum_div, hcard_S, htheta_S]
  linarith

/-- **Continuous Abel transfer** from `LargeSieve.maxRieszLogError` at smoothing order $0$ to
`Nat.maxPrimeCountingLiModError`: for $z \ge 2$ and $q \ge 1$,
$E_{\pi, \mathrm{Li}}^*(z; q) \le 2 E_0(z; \Lambda, \varphi(q)^{-1}, q) + 4\sqrt{z}\log z +
4 / \varphi(q)$. -/
theorem Nat.maxPrimeCountingLiModError_le_maxRieszLogError_add {z : ℝ} (hz : 2 ≤ z)
    {q : ℕ} (hq : 1 ≤ q) :
    Nat.maxPrimeCountingLiModError z q ≤
      2 * LargeSieve.maxRieszLogError (fun n ↦ ArithmeticFunction.vonMangoldt n)
            ((q.totient : ℝ)⁻¹) 0 q z +
        4 * Real.sqrt z * Real.log z + 4 / (q.totient : ℝ) := by
  let w₀ : ℕ → ℝ := fun n ↦ vonMangoldt n
  let E₀ : ℝ := LargeSieve.maxRieszLogError w₀ ((q.totient : ℝ)⁻¹) 0 q z
  have hE₀_nn : 0 ≤ E₀ := LargeSieve.maxRieszLogError_nonneg _ _ _ _ _
  have hlogz_nn : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let M : ℝ := E₀ + 2 * Real.sqrt z * Real.log z
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  refine Nat.maxPrimeCountingLiModError_le hz (by positivity) fun a ha y ⟨hy2, hyz⟩ ↦ ?_
  have ha_cop : Nat.Coprime a q := (mem_filter.mp ha).2
  let R_θ : ℝ → ℝ := fun t ↦ Chebyshev.thetaIntMod t q a - t / q.totient
  have hR_bd : ∀ t ∈ Set.Icc 2 z, |R_θ t| ≤ M := fun t ⟨ht2, htz⟩ ↦ by
    have hr0 : Chebyshev.psiIntMod t q a - t / q.totient =
        LargeSieve.rieszLogError w₀ ((q.totient : ℝ)⁻¹) 0 q a t := by
      rw [LargeSieve.rieszLogError_of_nonneg w₀ _ 0 q a (by linarith),
        LargeSieve.rieszLogSum_vonMangoldt_zero_eq_psiIntMod]; ring
    have h1 : |Chebyshev.psiIntMod t q a - t / q.totient| ≤ E₀ := by
      rw [hr0]; exact LargeSieve.abs_rieszLogError_le_maxRieszLogError w₀ _ 0 hq ha_cop
        ⟨by linarith, htz⟩
    have hlo : 0 ≤ Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a :=
      sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod t q a)
    have hhi : Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a ≤
        2 * Real.sqrt z * Real.log z :=
      (Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta t q a).trans
        ((Chebyshev.psi_sub_theta_le (by linarith)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htz) zero_le_two)
            (Real.log_le_log (by linarith) htz) (Real.log_nonneg (by linarith)) (by positivity)))
    rw [show R_θ t = (Chebyshev.psiIntMod t q a - t / q.totient) -
      (Chebyshev.psiIntMod t q a - Chebyshev.thetaIntMod t q a) by dsimp [R_θ]; ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlo]; dsimp [M]; linarith)
  obtain ⟨hint_θ, hpi_abel⟩ := primeCountingMod_eq_thetaIntMod_div_log_add_integral hy2 q a
  have hint_main : IntervalIntegrable
      (fun t : ℝ ↦ (t / q.totient) / (t * (Real.log t) ^ 2)) volume 2 y :=
    ((TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two
      (lt_of_lt_of_le one_lt_two hy2)).const_mul ((q.totient : ℝ)⁻¹)).congr fun t ht ↦ by
      rw [Set.uIoc_of_le hy2] at ht; field_simp [show t ≠ 0 by linarith [ht.1]]
  have hint_li_eq : (∫ t in (2 : ℝ)..y, (Real.log t ^ 2)⁻¹) / q.totient =
      ∫ t in (2 : ℝ)..y, (t / q.totient) / (t * (Real.log t) ^ 2) := by
    rw [div_eq_mul_inv, mul_comm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hy2] at ht; field_simp [show t ≠ 0 by linarith [ht.1]]
  have hdiff_eq : (Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / q.totient =
      R_θ y / Real.log y + 2 / ((q.totient : ℝ) * Real.log 2) +
        ∫ t in (2 : ℝ)..y, R_θ t / (t * (Real.log t) ^ 2) := by
    have hcongr_R : (∫ t in (2 : ℝ)..y, R_θ t / (t * (Real.log t) ^ 2)) =
        ∫ t in (2 : ℝ)..y,
          (Chebyshev.thetaIntMod t q a / (t * (Real.log t) ^ 2) -
            (t / q.totient) / (t * (Real.log t) ^ 2)) :=
      intervalIntegral.integral_congr fun _ _ ↦ sub_div _ _ _
    rw [hpi_abel, TauCeti.Real.logIntegral_eq_div_log_sub_add hy2, add_div, sub_div, hint_li_eq,
      hcongr_R, intervalIntegral.integral_sub hint_θ hint_main]
    dsimp [R_θ]; field_simp [htot_pos.ne']; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_inv_le : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlog2_pos zero_lt_two]; linarith [Real.log_two_gt_d9]
  have hlogy_pos : 0 < Real.log y := Real.log_pos (lt_of_lt_of_le one_lt_two hy2)
  have hint_R : |∫ t in (2 : ℝ)..y, R_θ t / (t * (Real.log t) ^ 2)| ≤
      M * ((Real.log 2)⁻¹ - (Real.log y)⁻¹) := by
    have h1 := (hint_θ.sub hint_main).congr fun _ _ ↦ (sub_div _ _ _).symm
    refine (intervalIntegral.abs_integral_le_integral_abs hy2).trans ?_
    refine (intervalIntegral.integral_mono_on hy2 h1.abs
      ((continuousOn_inv_mul_log_sq one_lt_two hy2).intervalIntegrable.const_mul M)
      fun t ht ↦ ?_).trans_eq ?_
    · have hpos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos (by linarith [ht.1]) (pow_pos (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)) 2)
      rw [abs_div, abs_of_pos hpos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hR_bd t ⟨ht.1, ht.2.trans hyz⟩) (inv_nonneg.mpr hpos.le)
    · rw [intervalIntegral.integral_const_mul, integral_inv_mul_log_sq one_lt_two hy2]
  rw [hdiff_eq]
  have ht1 : |R_θ y / Real.log y| ≤ M * (Real.log y)⁻¹ := by
    rw [abs_div, abs_of_pos hlogy_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hR_bd y ⟨hy2, hyz⟩) (by positivity)
  have ht2 : |2 / ((q.totient : ℝ) * Real.log 2)| ≤ 4 / (q.totient : ℝ) := by
    rw [abs_of_pos (by positivity), show 2 / ((q.totient : ℝ) * Real.log 2) =
      (2 / (q.totient : ℝ)) * (Real.log 2)⁻¹ by ring]
    exact (mul_le_mul_of_nonneg_left hlog2_inv_le (by positivity)).trans_eq (by ring)
  calc |R_θ y / Real.log y + 2 / ((q.totient : ℝ) * Real.log 2) +
          ∫ t in (2 : ℝ)..y, R_θ t / (t * (Real.log t) ^ 2)|
      ≤ M * (Real.log y)⁻¹ + 4 / (q.totient : ℝ) + M * ((Real.log 2)⁻¹ - (Real.log y)⁻¹) :=
        ((abs_add_le _ _).trans (_root_.add_le_add (abs_add_le _ _) le_rfl)).trans
          (_root_.add_le_add (_root_.add_le_add ht1 ht2) hint_R)
    _ = M * (Real.log 2)⁻¹ + 4 / (q.totient : ℝ) := by ring
    _ ≤ M * 2 + 4 / (q.totient : ℝ) :=
        _root_.add_le_add (mul_le_mul_of_nonneg_left hlog2_inv_le hM_nn) le_rfl
    _ = 2 * E₀ + 4 * Real.sqrt z * Real.log z + 4 / (q.totient : ℝ) := by dsimp [M]; ring

/-- **Supremum composite-modulus Bombieri–Vinogradov theorem for
`Nat.maxPrimeCountingLiModError`**: for every $A > 0$, there exist $B > 0$ and $C > 0$ such that
for all $z \ge 3$ and all $Q \le \sqrt{z} / (\log z)^B$,
$\sum_{q=1}^Q E_{\pi, \mathrm{Li}}^*(z; q) \le C z / (\log z)^A$. -/
theorem Nat.exists_sum_Icc_maxPrimeCountingLiModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 3 ≤ z →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B →
        (∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError z q) ≤ C * z / (Real.log z) ^ A := by
  obtain ⟨B₀, hB₀_pos, C₀, hC₀_pos, hRiesz⟩ :=
    LargeSieve.exists_sum_Icc_maxRieszLogError_vonMangoldt_zero_le A hA
  obtain ⟨K_log, hK_log_pos, hK_log⟩ := LargeSieve.rpow_log_le_mul_rpow zero_lt_one (A + 1)
  let B : ℝ := max B₀ (A + 1)
  refine ⟨B, lt_max_of_lt_left hB₀_pos,
    ⟨2 * C₀ + 4 + 32 * K_log, by positivity, fun z hz Q hQ_le ↦ ?_⟩⟩
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hlog_pos : 0 < Real.log z := by linarith
  rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
  · simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty]; positivity
  have hQ_B₀ : (Q : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B₀ :=
    hQ_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg z)
      (Real.rpow_pos_of_pos hlog_pos B₀) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)))
  have hQ_A1 : (Q : ℝ) ≤ Real.sqrt z / (Real.log z) ^ (A + 1) :=
    hQ_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg z)
      (Real.rpow_pos_of_pos hlog_pos (A + 1))
      (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)))
  have hQ_z : (Q : ℝ) ≤ z := (hQ_A1.trans (_root_.div_le_self (Real.sqrt_nonneg z)
    (Real.one_le_rpow hlog1 (by positivity)))).trans
    (Real.sqrt_le_iff.mpr ⟨hz_pos.le, by nlinarith [hz]⟩)
  have ht1 : 2 * (∑ q ∈ Icc 1 Q, LargeSieve.maxRieszLogError (fun n ↦ vonMangoldt n)
      ((q.totient : ℝ)⁻¹) 0 q z) ≤ (2 * C₀) * z / (Real.log z) ^ A :=
    (mul_le_mul_of_nonneg_left (hRiesz z hz Q hQ_B₀) zero_le_two).trans_eq (by ring)
  have ht2 : (Q : ℝ) * (4 * Real.sqrt z * Real.log z) ≤ 4 * z / (Real.log z) ^ A :=
    (mul_le_mul_of_nonneg_right hQ_A1 (by positivity)).trans_eq (by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz_pos.le
      field_simp; nlinarith)
  have ht3 : (∑ q ∈ Icc 1 Q, 4 / (q.totient : ℝ)) ≤ (32 * K_log) * z / (Real.log z) ^ A := by
    have hrec : (∑ q ∈ Icc 1 Q, 4 / (q.totient : ℝ)) ≤ 32 * Real.log z := by
      have heq : (∑ q ∈ Icc 1 Q, 4 / (q.totient : ℝ)) = 4 * Nat.reciprocalTotientSum Q := by
        rw [Nat.reciprocalTotientSum_def, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [heq]
      linarith [Nat.reciprocalTotientSum_le hQ_pos,
        Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQ_z]
    have hlog_z := hK_log z hz
    rw [Real.rpow_one] at hlog_z
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    calc (∑ q ∈ Icc 1 Q, 4 / (q.totient : ℝ)) * (Real.log z) ^ A
        ≤ 32 * (Real.log z) ^ (A + 1) := by
          rw [show A + 1 = 1 + A by ring, Real.rpow_add hlog_pos, Real.rpow_one]
          exact (mul_le_mul_of_nonneg_right hrec (by positivity)).trans_eq (by ring)
      _ ≤ 32 * (K_log * z) := mul_le_mul_of_nonneg_left hlog_z (by norm_num)
      _ = 32 * K_log * z := by ring
  calc (∑ q ∈ Icc 1 Q, Nat.maxPrimeCountingLiModError z q)
      ≤ ∑ q ∈ Icc 1 Q, (2 * LargeSieve.maxRieszLogError (fun n ↦ vonMangoldt n)
            ((q.totient : ℝ)⁻¹) 0 q z +
          4 * Real.sqrt z * Real.log z + 4 / (q.totient : ℝ)) :=
        sum_le_sum fun q hq ↦
          Nat.maxPrimeCountingLiModError_le_maxRieszLogError_add (by linarith) (mem_Icc.mp hq).1
    _ = 2 * (∑ q ∈ Icc 1 Q, LargeSieve.maxRieszLogError (fun n ↦ vonMangoldt n)
            ((q.totient : ℝ)⁻¹) 0 q z) +
          (Q : ℝ) * (4 * Real.sqrt z * Real.log z) +
          (∑ q ∈ Icc 1 Q, 4 / (q.totient : ℝ)) := by
        simp [sum_add_distrib, ← mul_sum]
    _ ≤ (2 * C₀ + 4 + 32 * K_log) * z / (Real.log z) ^ A :=
        (_root_.add_le_add (_root_.add_le_add ht1 ht2) ht3).trans_eq (by ring)

/-- Subset specialization of `Nat.exists_sum_Icc_maxPrimeCountingLiModError_le` for any finite set
of moduli $S \subseteq [1, Q]$. -/
theorem Nat.exists_sum_subset_maxPrimeCountingLiModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 3 ≤ z →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B →
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 Q →
          (∑ q ∈ S, Nat.maxPrimeCountingLiModError z q) ≤ C * z / (Real.log z) ^ A := by
  obtain ⟨B, hB, C, hC, hmain⟩ := Nat.exists_sum_Icc_maxPrimeCountingLiModError_le A hA
  refine ⟨B, hB, ⟨C, hC, fun z hz Q hQ S hS ↦ ?_⟩⟩
  exact (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦
    Nat.maxPrimeCountingLiModError_nonneg _ _).trans (hmain z hz Q hQ)

/-- Interval specialization of `Nat.exists_sum_Icc_maxPrimeCountingLiModError_le` over any modulus
interval $d \in (Q_1, Q_2]$ with $Q_2 \le \sqrt{z} / (\log z)^B$. -/
theorem Nat.exists_sum_Ioc_maxPrimeCountingLiModError_le (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 3 ≤ z →
      ∀ Q₁ Q₂ : ℕ, (Q₂ : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B →
        (∑ d ∈ Finset.Ioc Q₁ Q₂, Nat.maxPrimeCountingLiModError z d) ≤
          C * z / (Real.log z) ^ A := by
  obtain ⟨B, hB, C, hC, hsub⟩ := Nat.exists_sum_subset_maxPrimeCountingLiModError_le A hA
  refine ⟨B, hB, ⟨C, hC, fun z hz Q₁ Q₂ hQ₂ ↦ hsub z hz Q₂ hQ₂ (Ioc Q₁ Q₂) fun d hd ↦ ?_⟩⟩
  exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩

/-! ### Concrete composite-modulus non-vacuity and level-of-distribution sharpness -/

/-- Concrete composite-modulus non-vacuity witness: at $z = 3$ and composite modulus $q = 4$, $4$ is
not prime while `Nat.maxPrimeCountingLiModError 3 4` is strictly positive. -/
theorem Nat.maxPrimeCountingLiModError_three_four_pos :
    ¬ Nat.Prime 4 ∧ 0 < Nat.maxPrimeCountingLiModError 3 4 := by
  refine ⟨by decide, ?_⟩
  have hpi0 : Nat.primeCountingMod 3 4 1 = 0 := by
    rw [Nat.primeCountingMod_def, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]
    decide
  have hli_pos : 0 < TauCeti.Real.logIntegral 3 :=
    lt_of_lt_of_le
      (_root_.div_pos (by norm_num : (0 : ℝ) < 3 - 2) (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
      (TauCeti.Real.le_logIntegral (by norm_num : (2 : ℝ) ≤ 3))
  have hle := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
    (by norm_num : (2 : ℝ) ≤ 3) le_rfl (by decide : 1 ≤ 4) isCoprime_one_left
  rw [hpi0, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (_root_.div_pos hli_pos (by norm_num))] at hle
  exact lt_of_lt_of_le (_root_.div_pos hli_pos (by norm_num)) hle

/-- Hypothesis sharpness of the level-of-distribution bound $Q \le \sqrt{z} / (\log z)^B$: at
$z = 3$, for every $A, C \in \mathbb{R}$, omitting the upper bound on $Q$ allows
$\sum_{q=1}^Q E_{\pi, \mathrm{Li}}^*(3; q)$ to strictly exceed $C \cdot 3 / (\log 3)^A$. -/
theorem Nat.exists_gt_sum_Icc_maxPrimeCountingLiModError_of_unbounded_level (A C : ℝ) :
    ∃ Q : ℕ, C * 3 / (Real.log 3) ^ A <
      ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModError 3 q := by
  have hli_le2 : TauCeti.Real.logIntegral 3 ≤ 2 := by
    rw [TauCeti.Real.logIntegral_def]
    have h1 := TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two (by norm_num : (2 : ℝ) ≤ 3)
    simp only [pow_one] at h1
    exact h1.trans ((div_le_iff₀ (Real.log_pos one_lt_two)).mpr
      (by linarith [Real.log_two_gt_d9] : (3 : ℝ) - 2 ≤ 2 * Real.log 2))
  have hpow_lb : ∀ m : ℕ, 4 ≤ m → (1 / 2 : ℝ) ≤ Nat.maxPrimeCountingLiModError 3 (2 ^ m) :=
    fun m hm ↦ by
      have hq16 : 16 ≤ 2 ^ m := Nat.pow_le_pow_right Nat.two_pos hm
      have hcop : IsCoprime (3 : ℤ) ((2 ^ m : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact IsCoprime.pow_right ⟨-1, 2, by norm_num⟩
      have hpi1 : Nat.primeCountingMod 3 (2 ^ m) 3 = 1 := by
        rw [Nat.primeCountingMod_def, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]
        have hfilt :
            (Icc 1 3).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 3 [ZMOD ((2 ^ m : ℕ) : ℤ)]) =
              {3} := by
          ext p; simp only [mem_filter, mem_Icc, mem_singleton, Int.modEq_iff_dvd]
          constructor
          · rintro ⟨⟨_, _⟩, _, k, hk⟩
            have : (16 : ℤ) ≤ (2 ^ m : ℕ) := by exact_mod_cast hq16
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hk; omega
          · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, Nat.prime_three, 0, by simp⟩
        rw [hfilt, card_singleton]
      have htot_ge : (8 : ℝ) ≤ (2 ^ m).totient := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        exact_mod_cast (by simpa using Nat.pow_le_pow_right Nat.two_pos (by omega : 3 ≤ m - 1) :
          8 ≤ 2 ^ (m - 1) * (2 - 1))
      have hdiv_le : TauCeti.Real.logIntegral 3 / (2 ^ m).totient ≤ 1 / 4 :=
        (div_le_div_of_nonneg_left (TauCeti.Real.logIntegral_nonneg (by norm_num))
          (by norm_num) htot_ge).trans
          ((div_le_div_of_nonneg_right hli_le2 (by norm_num)).trans_eq (by norm_num))
      have hle := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
        (by norm_num : (2 : ℝ) ≤ 3) le_rfl (by omega : 1 ≤ 2 ^ m) hcop
      rw [hpi1, Nat.cast_one] at hle
      linarith [le_abs_self (1 - TauCeti.Real.logIntegral 3 / (2 ^ m).totient)]
  let target : ℝ := max (C * 3 / (Real.log 3) ^ A) 0
  let M : ℕ := ⌈2 * target⌉₊ + 1
  refine ⟨2 ^ (M + 3), ?_⟩
  have hsub : (Icc 4 (M + 3)).image (2 ^ ·) ⊆ Icc 1 (2 ^ (M + 3)) := fun q hq ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨Nat.one_le_pow m 2 Nat.two_pos,
      Nat.pow_le_pow_right Nat.two_pos (mem_Icc.mp hm).2⟩
  have hM_gt : C * 3 / (Real.log 3) ^ A < (M : ℝ) * (1 / 2) := by
    have h1 : 2 * target < (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (2 * target)]
    linarith [le_max_left (C * 3 / (Real.log 3) ^ A) 0]
  calc C * 3 / (Real.log 3) ^ A
      < ∑ _m ∈ Icc 4 (M + 3), (1 / 2 : ℝ) := by
        rwa [sum_const, Nat.card_Icc, show M + 3 + 1 - 4 = M by omega, nsmul_eq_mul]
    _ ≤ ∑ q ∈ (Icc 4 (M + 3)).image (2 ^ ·), Nat.maxPrimeCountingLiModError 3 q :=
        (sum_le_sum fun m hm ↦ hpow_lb m (mem_Icc.mp hm).1).trans_eq
          (sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective le_rfl h).symm
    _ ≤ ∑ q ∈ Icc 1 (2 ^ (M + 3)), Nat.maxPrimeCountingLiModError 3 q :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.maxPrimeCountingLiModError_nonneg _ _
