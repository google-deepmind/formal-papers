/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import PaperLib.NumberTheory.ColossallyAbundant.Basic
import PaperLib.NumberTheory.ColossallyAbundant.ChebyshevJump
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import PaperLib.NumberTheory.LSeries.MellinLandau
import PaperLib.NumberTheory.LSeries.ZetaMellinIdentities
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.NumberTheory.Mertens.CofinalCutoff
import TauCeti.NumberTheory.Mertens.EulerProductBound
import TauCeti.NumberTheory.Mertens.Rescaling
import TauCeti.NumberTheory.Mertens.ThetaTransfer
import TauCeti.NumberTheory.Mertens.Totient

/-!
# Robin's Oscillation Theorem for Colossally Abundant Numbers under `¬ RiemannHypothesis`

This module proves, solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that if `RiemannHypothesis` fails then arbitrarily large colossally abundant
numbers violate Robin's inequality: for every $M \in \mathbb{N}$ there exists a colossally
abundant integer $n \ge M$ with $G(n) > e^{\gamma}$.

## Proof Overview

Suppose `¬ RiemannHypothesis` and yet $G(n) \le e^{\gamma}$ for all colossally abundant
$n \ge M_0$. Extract an off-line zero $\rho_0 \in \mathbb{C}$ of $\zeta$ with
$1/2 < \mathrm{Re} \rho_0 < 1$, and set $b := (1/2 + \mathrm{Re}\rho_0)/2$.

1. **Colossally abundant comparison function**: evaluating $G(M_1(q)) \le e^{\gamma}$ at the
   canonical prime-entry jump $M_1(q)$ for the largest prime $q \le x$, using the Chebyshev jump
   upper bound $\log M_1(q) \le \theta(q) + C_0 \sqrt{q}$, Bertrand's postulate $x/2 < q \le x$,
   and an elementary $O(1/\sqrt{q})$ bound on the Euler-product defect
   $\sum_{p \le q} -\log(1 - p^{-(v_p(M_1(q))+1)})$, produces a constant $C_3 > 0$ and threshold
   $X_1 \ge 100$ such that for all $x \ge X_1$,
   $$h(x) := \frac{C_3}{\sqrt{x}} + \gamma + \log\log x
     - \sum_{2 \le n \le \lfloor x \rfloor} \frac{\Lambda(n)}{n\log n}
     + \frac{\psi(x) - x}{x\log x} \ge 0.$$
   By Mertens's second theorem and Chebyshev's upper bound, $h(x) = O(1/\log x) \to 0$.
2. **Mellin decomposition and Landau continuation**: using the Mellin-transform and Dirichlet-series
   identities in `PaperLib.NumberTheory.LSeries.ZetaMellinIdentities`, $(s - 1) I(s)$ decomposes
   into a term holomorphic on $\mathrm{Re} s > 1/2$ plus primitives of $-W(s) + E_1(s)$ and
   $s^{-1} W(s) + s^{-1} + E_2(s)$ (where $W = \zeta_1'/\zeta_1$), extending $I$ holomorphically
   across $s = 1$ onto a zero-free rectangle around $[b, 2]$ and thence to
   $\{b < \mathrm{Re} s\}$ by the integral Landau theorem
   `PaperLib.LSeries.integrableOn_and_differentiableOn_mellin_of_nonneg`.
3. **Singularity contradiction at $\rho_0$**: differentiating $(s - 1) I(s)$ twice and clearing
   denominators by $s^2 \zeta_1(s)^2$ extends an identity of holomorphic functions to $\rho_0$,
   contradicting `PaperLib.LSeries.false_of_second_deriv_identity`.

## Main Results

- `PaperLib.ArithmeticFunction.exists_ca_robinQuotient_gt_of_not_rh`: if `¬ RiemannHypothesis`,
  then for every $M \in \mathbb{N}$ there exists a colossally abundant $n \ge M$ with
  $e^{\gamma} < G(n)$.

## References

- G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, 187–213, Théorème 2.
- J. C. Lagarias (2002), *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math.
  Monthly 109 (6), 534–543, DOI `10.1080/00029890.2002.11919883`.
- Y.-J. Choie, N. Lichiardopol, P. Moree, and P. Solé (2007), *On Robin's criterion for the
  Riemann hypothesis*, J. Théor. Nombres Bordeaux 19 (2), 357–372,
  DOI `10.5802/jtnb.591`.
- G. Tenenbaum (2015), *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics 163, AMS, Chapter II.1, Theorem 1.7.
-/

public section

open Filter Finset MeasureTheory Set Topology Complex
open scoped ArithmeticFunction.vonMangoldt

namespace PaperLib.ArithmeticFunction

open PaperLib.LSeries

/-! ### 1. Elementary CA Prime-Entry Tail Bound and Comparison Function -/

private lemma norm_ofReal_cpow_eq {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

/-- Lower bound on the critical parameter: `1 / (2 * p ^ k * log p) ≤ caCriticalParam p k`
for every prime `p` and `k ≥ 1`. -/
private lemma inv_two_mul_pow_mul_log_le_caCriticalParam {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    1 / (2 * (p : ℝ) ^ k * Real.log (p : ℝ)) ≤ Nat.caCriticalParam p k := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  have hpk1_gt : (p : ℝ) < (p : ℝ) ^ (k + 1) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ < (p : ℝ) ^ (k + 1) := pow_lt_pow_right₀ (by linarith) (by omega)
  have hnum_pos : 0 < (p : ℝ) ^ (k + 1) - 1 := by linarith
  have hden_pos : 0 < (p : ℝ) ^ (k + 1) - (p : ℝ) := by linarith
  have hlog_ge : ((p : ℝ) - 1) / ((p : ℝ) ^ (k + 1) - 1) ≤
      Real.log (((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ (k + 1) - (p : ℝ))) := by
    have hinv : Real.log (((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ (k + 1) - (p : ℝ))) =
        -Real.log (((p : ℝ) ^ (k + 1) - (p : ℝ)) / ((p : ℝ) ^ (k + 1) - 1)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hden_pos hnum_pos)
    have h2 : 1 - ((p : ℝ) ^ (k + 1) - (p : ℝ)) / ((p : ℝ) ^ (k + 1) - 1) =
        ((p : ℝ) - 1) / ((p : ℝ) ^ (k + 1) - 1) := by
      field_simp [hnum_pos.ne']
      ring
    linarith
  have hfrac_ge : 1 / (2 * (p : ℝ) ^ k) ≤ ((p : ℝ) - 1) / ((p : ℝ) ^ (k + 1) - 1) := by
    rw [div_le_div_iff₀ (by positivity) hnum_pos]
    have hpow : (p : ℝ) ^ (k + 1) = (p : ℝ) ^ k * (p : ℝ) := pow_succ (p : ℝ) k
    nlinarith
  rw [Nat.caCriticalParam_def, div_le_div_iff₀ (by positivity) hlogp]
  have hle : 1 / (2 * (p : ℝ) ^ k) ≤
      Real.log (((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ (k + 1) - (p : ℝ))) :=
    hfrac_ge.trans hlog_ge
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hle hlogp.le]

/-- Telescoping bound `∑ n ∈ Icc (K + 1) N, (n : ℝ)⁻¹ ^ 2 ≤ 1 / K` for `1 ≤ K`. -/
private lemma sum_Icc_inv_sq_le {K N : ℕ} (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc (K + 1) N, ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (K : ℝ) := by
  have htele : ∀ m : ℕ, ∑ n ∈ Finset.Icc (K + 1) (K + m),
      (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / (K : ℝ) - 1 / ((K + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub : Finset.Icc (K + 1) (K + (m + 1)) =
          insert (K + m + 1) (Finset.Icc (K + 1) (K + m)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      have hcast : ((K + m + 1 : ℕ) : ℝ) - 1 = ((K + m : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      push_cast
      ring
  by_cases hKN : N ≤ K
  · have hemp : Finset.Icc (K + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hKN
    set m := N - K
    have hNm : N = K + m := by omega
    rw [hNm]
    calc ∑ n ∈ Finset.Icc (K + 1) (K + m), ((n : ℝ) ^ 2)⁻¹
        ≤ ∑ n ∈ Finset.Icc (K + 1) (K + m), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn2 : 2 ≤ n := by
            have := (Finset.mem_Icc.mp hn).1
            omega
          have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have h1 : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
            ring
          rw [h1, one_div]
          exact inv_anti₀ (by nlinarith) (by nlinarith)
      _ = 1 / (K : ℝ) - 1 / ((K + m : ℕ) : ℝ) := htele m
      _ ≤ 1 / (K : ℝ) := by
          have : 0 ≤ 1 / ((K + m : ℕ) : ℝ) := by positivity
          linarith

/-- Prime factors of `caPrimeEntryJump q` coincide with `primesLE q`. -/
private lemma primeFactors_caPrimeEntryJump {q : ℕ} (hq : q.Prime) :
    (Nat.caPrimeEntryJump q).primeFactors = Nat.primesLE q := by
  set M₁ := Nat.caPrimeEntryJump q
  have hM₁_ca : M₁.IsColossallyAbundant := Nat.isColossallyAbundant_caPrimeEntryJump hq
  have hM₁_gpf : M₁.greatestPrimeFactor = q := Nat.greatestPrimeFactor_caPrimeEntryJump hq
  have hM₁_ge2 : 2 ≤ M₁ := by
    have hdvd : q ∣ M₁ := by
      rw [show M₁ = q * Nat.caPrimeEntryBase q from Nat.caPrimeEntryJump_def q]
      exact dvd_mul_right q _
    exact hq.two_le.trans (Nat.le_of_dvd hM₁_ca.pos hdvd)
  ext p
  simp only [Nat.mem_primesLE]
  constructor
  · intro hp
    exact ⟨hM₁_gpf ▸ Nat.le_greatestPrimeFactor_of_mem_primeFactors hp,
      Nat.prime_of_mem_primeFactors hp⟩
  · rintro ⟨hpq, hp⟩
    exact Nat.mem_primeFactors_of_prime_le_greatestPrimeFactor hM₁_ca hM₁_ge2 hp
      (hM₁_gpf.symm ▸ hpq)

/-- Elementary Euler-product defect bound for the canonical prime-entry jump `caPrimeEntryJump q`:
for every prime `q ≥ 5`,
`∑ p ∈ (caPrimeEntryJump q).primeFactors, -log(1 - 1 / p^(v_p(M₁(q)) + 1)) ≤ 8 / √q`. -/
private lemma sum_neg_log_defect_caPrimeEntryJump_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∑ p ∈ (Nat.caPrimeEntryJump q).primeFactors,
      -Real.log (1 - 1 / (p : ℝ) ^ ((Nat.caPrimeEntryJump q).factorization p + 1)) ≤
        8 / Real.sqrt (q : ℝ) := by
  set M₁ := Nat.caPrimeEntryJump q
  have hM₁_at : Nat.IsColossallyAbundantAt (Nat.caCriticalParam q 1) M₁ :=
    Nat.isColossallyAbundantAt_caPrimeEntryJump hq
  have hM₁_pf : M₁.primeFactors = Nat.primesLE q := primeFactors_caPrimeEntryJump hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hsqq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hterm : ∀ p ∈ M₁.primeFactors,
      -Real.log (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1)) ≤
        2 * (1 / (p : ℝ) ^ (M₁.factorization p + 1)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hap : 1 ≤ M₁.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization M₁ ▸ hp))
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpow4 : (4 : ℝ) ≤ (p : ℝ) ^ (M₁.factorization p + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
        _ ≤ (p : ℝ) ^ (M₁.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    set u : ℝ := 1 / (p : ℝ) ^ (M₁.factorization p + 1)
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 4 := by
      dsimp only [u]
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      exact hpow4
    have h1mu : 0 < 1 - u := by linarith
    have hlog : -Real.log (1 - u) = Real.log (1 + u / (1 - u)) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [h1mu.ne']
      ring
    rw [hlog]
    have hle1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u / (1 - u))
    have hle2 : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ h1mu]
      nlinarith
    linarith
  set K : ℕ := ⌊Real.sqrt (q : ℝ)⌋₊
  have hK2 : 2 ≤ K := Nat.le_floor (by
    have h4 : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    push_cast
    rw [← h4]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ q)))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_le_sq : (K : ℝ) ≤ Real.sqrt (q : ℝ) := Nat.floor_le hsqq_pos.le
  have hsq_le_2K : Real.sqrt (q : ℝ) ≤ 2 * (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (q : ℝ))
    have hK_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  have hsum_split :
      ∑ p ∈ M₁.primeFactors, (1 / (p : ℝ) ^ (M₁.factorization p + 1)) ≤ 4 / Real.sqrt (q : ℝ) := by
    rw [hM₁_pf, ← Finset.sum_filter_add_sum_filter_not (Nat.primesLE q) (fun p ↦ p ≤ K)]
    have hsmall : ∑ p ∈ (Nat.primesLE q).filter (fun p ↦ p ≤ K),
        (1 / (p : ℝ) ^ (M₁.factorization p + 1)) ≤ 2 / Real.sqrt (q : ℝ) := by
      have hbound : ∀ p ∈ (Nat.primesLE q).filter (fun p ↦ p ≤ K),
          1 / (p : ℝ) ^ (M₁.factorization p + 1) ≤ 2 / (q : ℝ) := by
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).1
        have hpq : p ≤ q := (Nat.mem_primesLE.mp hmem).1
        have hpr : p.Prime := (Nat.mem_primesLE.mp hmem).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
        have hlog_le : Real.log (p : ℝ) ≤ Real.log (q : ℝ) :=
          Real.log_le_log hp_pos (by exact_mod_cast hpq)
        have hcrit_le : Nat.caCriticalParam p (M₁.factorization p + 1) ≤ Nat.caCriticalParam q 1 :=
          ((Nat.isColossallyAbundantAt_iff_factorization hM₁_at.pos).mp hM₁_at p hpr).2
        have hcrit_lt : Nat.caCriticalParam q 1 < 1 / ((q : ℝ) * Real.log (q : ℝ)) :=
          Nat.caCriticalParam_one_lt_inv_mul_log hq
        have hlow := inv_two_mul_pow_mul_log_le_caCriticalParam hpr
          (by omega : 1 ≤ M₁.factorization p + 1)
        have hineq : 1 / (2 * (p : ℝ) ^ (M₁.factorization p + 1) * Real.log (p : ℝ)) ≤
            1 / ((q : ℝ) * Real.log (q : ℝ)) := (hlow.trans hcrit_le).trans hcrit_lt.le
        have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (M₁.factorization p + 1) := pow_pos hp_pos _
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hineq
        rw [div_le_div_iff₀ hpk_pos hq_pos]
        nlinarith [mul_le_mul_of_nonneg_left hlog_le hpk_pos.le]
      have hcard : ((Nat.primesLE q).filter (fun p ↦ p ≤ K)).card ≤ K := by
        have hsub : (Nat.primesLE q).filter (fun p ↦ p ≤ K) ⊆ Finset.Icc 1 K := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hm, hpK⟩
          exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hm).2.pos, hpK⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ∑ p ∈ (Nat.primesLE q).filter (fun p ↦ p ≤ K),
            (1 / (p : ℝ) ^ (M₁.factorization p + 1))
          ≤ ∑ _p ∈ (Nat.primesLE q).filter (fun p ↦ p ≤ K), (2 / (q : ℝ)) :=
            Finset.sum_le_sum hbound
        _ = (((Nat.primesLE q).filter (fun p ↦ p ≤ K)).card : ℝ) * (2 / (q : ℝ)) := by simp
        _ ≤ (K : ℝ) * (2 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ Real.sqrt (q : ℝ) * (2 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_le_sq (by positivity)
        _ = 2 / Real.sqrt (q : ℝ) := by
            have hsq2 : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
              Real.mul_self_sqrt hq_pos.le
            field_simp [hsqq_pos.ne', hq_pos.ne']
            linarith
    have hlarge : ∑ p ∈ (Nat.primesLE q).filter (fun p ↦ ¬ p ≤ K),
        (1 / (p : ℝ) ^ (M₁.factorization p + 1)) ≤ 2 / Real.sqrt (q : ℝ) := by
      have hsub : (Nat.primesLE q).filter (fun p ↦ ¬ p ≤ K) ⊆ Finset.Icc (K + 1) q := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hm, hgt⟩
        exact Finset.mem_Icc.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).1⟩
      calc ∑ p ∈ (Nat.primesLE q).filter (fun p ↦ ¬ p ≤ K),
            (1 / (p : ℝ) ^ (M₁.factorization p + 1))
          ≤ ∑ p ∈ (Nat.primesLE q).filter (fun p ↦ ¬ p ≤ K), ((p : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hm := (Finset.mem_filter.mp hp).1
            have hpr := (Nat.mem_primesLE.mp hm).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
            have hmem_pf : p ∈ M₁.primeFactors := hM₁_pf.symm ▸ hm
            have hap : 1 ≤ M₁.factorization p :=
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
                (Nat.support_factorization M₁ ▸ hmem_pf))
            rw [one_div]
            exact inv_anti₀ (pow_pos hp_pos 2)
              (pow_le_pow_right₀ (by exact_mod_cast hpr.one_lt.le) (by omega))
        _ ≤ ∑ n ∈ Finset.Icc (K + 1) q, ((n : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ 1 / (K : ℝ) := sum_Icc_inv_sq_le (by omega)
        _ ≤ 2 / Real.sqrt (q : ℝ) := by
            rw [div_le_div_iff₀ hK_pos hsqq_pos]
            linarith
    calc _ ≤ 2 / Real.sqrt (q : ℝ) + 2 / Real.sqrt (q : ℝ) := add_le_add hsmall hlarge
      _ = 4 / Real.sqrt (q : ℝ) := by ring
  calc ∑ p ∈ M₁.primeFactors,
        -Real.log (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1))
      ≤ ∑ p ∈ M₁.primeFactors, 2 * (1 / (p : ℝ) ^ (M₁.factorization p + 1)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ p ∈ M₁.primeFactors, (1 / (p : ℝ) ^ (M₁.factorization p + 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (4 / Real.sqrt (q : ℝ)) := mul_le_mul_of_nonneg_left hsum_split zero_le_two
    _ = 8 / Real.sqrt (q : ℝ) := by ring

/-- The comparison function
`h(x) = C / √x + γ + log(log x) - ∑_{2 ≤ n ≤ x} Λ(n)/(n log n) + (ψ(x) - x)/(x log x)`. -/
private noncomputable def robinAux (C x : ℝ) : ℝ :=
  C / Real.sqrt x + Real.eulerMascheroniConstant + Real.log (Real.log x) -
    vonMangoldtLogSum x + (Chebyshev.psi x - x) / (x * Real.log x)

private lemma measurable_robinAux (C : ℝ) : Measurable (robinAux C) := by
  unfold robinAux
  have h1 : Measurable (fun x : ℝ ↦ C / Real.sqrt x) :=
    measurable_const.div Real.continuous_sqrt.measurable
  have h2 : Measurable (fun x : ℝ ↦ Real.log (Real.log x)) :=
    Real.measurable_log.comp Real.measurable_log
  have h3 : Measurable vonMangoldtLogSum := monotone_vonMangoldtLogSum.measurable
  have h4 : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  have h5 : Measurable (fun x : ℝ ↦ (Chebyshev.psi x - x) / (x * Real.log x)) :=
    (h4.sub measurable_id).div (measurable_id.mul Real.measurable_log)
  exact (((h1.add measurable_const).add h2).sub h3).add h5

/-- Triple-log bound for `M₁ ≥ 50` with `log M₁ ≤ ψ(x) + C₀ √x` and `x ≥ 100`. -/
private lemma log_log_log_sub_log_log_le {x C₀ : ℝ} {M₁ : ℕ}
    (hx100 : 100 ≤ x) (hC₀ : 0 < C₀) (hM₁50 : 50 ≤ M₁)
    (hlogM₁_le : Real.log (M₁ : ℝ) ≤ Chebyshev.psi x + C₀ * Real.sqrt x) :
    Real.log (Real.log (Real.log (M₁ : ℝ))) - Real.log (Real.log x) ≤
      (Chebyshev.psi x - x) / (x * Real.log x) + C₀ / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hM₁_r : (50 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁50
  have hlogM₁_gt_e : Real.exp 1 < Real.log (M₁ : ℝ) := by
    have hexp_sq : Real.exp (Real.exp 1) < (M₁ : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr h1
      have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      have h3 : Real.exp 3 < 27 := by
        have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]
        nlinarith [Real.exp_pos 1, hsq]
      linarith
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp_sq
  have hlogM₁_pos : 0 < Real.log (M₁ : ℝ) := (Real.exp_pos 1).trans hlogM₁_gt_e
  have hllM₁_pos : 0 < Real.log (Real.log (M₁ : ℝ)) :=
    zero_lt_one.trans (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlogM₁_gt_e)
  set v : ℝ := Chebyshev.psi x + C₀ * Real.sqrt x
  have hv_gt_e : Real.exp 1 < v := hlogM₁_gt_e.trans_le hlogM₁_le
  have hv_pos : 0 < v := (Real.exp_pos 1).trans hv_gt_e
  have hlogv_pos : 0 < Real.log v :=
    zero_lt_one.trans (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hv_gt_e)
  have hllM₁_le_llv : Real.log (Real.log (Real.log (M₁ : ℝ))) ≤ Real.log (Real.log v) :=
    Real.log_le_log hllM₁_pos (Real.log_le_log hlogM₁_pos hlogM₁_le)
  have hlogv_le : Real.log v ≤ Real.log x + (Chebyshev.psi x - x) / x + C₀ / Real.sqrt x := by
    have h1 : Real.log v = Real.log x + Real.log (v / x) := by
      rw [Real.log_div hv_pos.ne' hx_pos.ne']; ring
    have h2 := Real.log_le_sub_one_of_pos (div_pos hv_pos hx_pos)
    have h3 : v / x - 1 = (Chebyshev.psi x - x) / x + C₀ / Real.sqrt x := by
      dsimp only [v]
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hx_pos.ne', hsqx_pos.ne']
      nlinarith
    linarith
  have h1 : Real.log (Real.log v) - Real.log (Real.log x) = Real.log (Real.log v / Real.log x) :=
    (Real.log_div hlogv_pos.ne' hlogx_pos.ne').symm
  have h2 := Real.log_le_sub_one_of_pos (div_pos hlogv_pos hlogx_pos)
  have h3 : Real.log v / Real.log x - 1 ≤
      (Chebyshev.psi x - x) / (x * Real.log x) + (C₀ / Real.sqrt x) / Real.log x := by
    rw [sub_le_iff_le_add]
    have hdiv := div_le_div_of_nonneg_right hlogv_le hlogx_pos.le
    have hsimp : (Real.log x + (Chebyshev.psi x - x) / x + C₀ / Real.sqrt x) / Real.log x =
        1 + (Chebyshev.psi x - x) / (x * Real.log x) + (C₀ / Real.sqrt x) / Real.log x := by
      field_simp [hlogx_pos.ne', hx_pos.ne', hsqx_pos.ne']
    linarith
  have h4 : (C₀ / Real.sqrt x) / Real.log x ≤ C₀ / Real.sqrt x :=
    div_le_self (by positivity) hlogx_ge1
  linarith

/-- Lower bound `vonMangoldtLogSum x - 12 / √x ≤ log I(caPrimeEntryJump q)`. -/
private lemma log_abundancyIndex_caPrimeEntryJump_ge {x : ℝ} {q : ℕ}
    (hx_pos : 0 < x) (hq : q.Prime) (hq5 : 5 ≤ q) (hx_lt_2q : x < 2 * (q : ℝ))
    (hprimes_eq : Nat.primesLE q = Nat.primesLE ⌊x⌋₊) :
    vonMangoldtLogSum x - 12 / Real.sqrt x ≤
      Real.log ((Nat.caPrimeEntryJump q).abundancyIndex : ℝ) := by
  set M₁ := Nat.caPrimeEntryJump q
  have hM₁_pos : 0 < M₁ := (Nat.isColossallyAbundant_caPrimeEntryJump hq).pos
  have hM₁_pf : M₁.primeFactors = Nat.primesLE q := primeFactors_caPrimeEntryJump hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hsqq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlogI_eq : Real.log (M₁.abundancyIndex : ℝ) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)) -
        ∑ p ∈ M₁.primeFactors, -Real.log (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1)) := by
    rw [Nat.cast_abundancyIndex_eq_abundancyEulerProd_mul hM₁_pos.ne']
    have hH_pos : 0 < M₁.abundancyEulerProd := Nat.abundancyEulerProd_pos M₁
    have hdef_pos : ∀ p ∈ M₁.primeFactors,
        0 < 1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpow2 : (2 : ℝ) ≤ (p : ℝ) ^ (M₁.factorization p + 1) := by
        calc (2 : ℝ) ≤ (p : ℝ) := hp2
          _ = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (M₁.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have : 1 / (p : ℝ) ^ (M₁.factorization p + 1) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; exact hpow2
      linarith
    have hprod_pos : 0 < ∏ p ∈ M₁.primeFactors, (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1)) :=
      Finset.prod_pos hdef_pos
    rw [Real.log_mul hH_pos.ne' hprod_pos.ne', Real.log_prod fun p hp ↦ (hdef_pos p hp).ne']
    have hneg : ∑ p ∈ M₁.primeFactors, Real.log (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1)) =
        -(∑ p ∈ M₁.primeFactors, -Real.log (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1))) := by
      rw [← Finset.sum_neg_distrib]; simp
    rw [hneg, ← sub_eq_add_neg]
    congr 1
    rw [Nat.abundancyEulerProd_def, Real.log_prod fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      exact (div_pos (by linarith) (by linarith)).ne']
    rw [hM₁_pf, hprimes_eq]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    rw [← Real.log_inv]
    congr 1
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hdef_le : ∑ p ∈ M₁.primeFactors,
      -Real.log (1 - 1 / (p : ℝ) ^ (M₁.factorization p + 1)) ≤ 12 / Real.sqrt x := by
    have h1 := sum_neg_log_defect_caPrimeEntryJump_le hq hq5
    have h2 : 8 / Real.sqrt (q : ℝ) ≤ 12 / Real.sqrt x := by
      rw [div_le_div_iff₀ hsqq_pos hsqx_pos]
      have hsq_sq : (8 * Real.sqrt x) ^ 2 ≤ (12 * Real.sqrt (q : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hx_pos.le, Real.sq_sqrt hq_pos.le]
        linarith
      nlinarith
    exact h1.trans h2
  have hvm_le : vonMangoldtLogSum x ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹) :=
    TauCeti.sum_Icc_vonMangoldt_div_mul_log_le_sum_primesLE_neg_log_one_sub_inv x
  linarith

/-- If every colossally abundant `n ≥ M₀` satisfies `G(n) ≤ exp γ`, then there exist `C₃ > 0`
and `X₁ ≥ 100` such that `robinAux C₃ x ≥ 0` for all `x ≥ X₁`. -/
private lemma exists_robinAux_nonneg_of_ca_robin_le {M₀ : ℕ}
    (hRobin : ∀ n : ℕ, M₀ ≤ n → n.IsColossallyAbundant →
      n.robinQuotient ≤ Real.exp Real.eulerMascheroniConstant) :
    ∃ C₃ X₁ : ℝ, 0 < C₃ ∧ 100 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x → 0 ≤ robinAux C₃ x := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Nat.exists_const_log_caPrimeEntryJump_le_theta_add_mul_sqrt
  refine ⟨C₀ + 12, max 100 (2 * (M₀ : ℝ) + 100), by linarith, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxM₀ : 2 * (M₀ : ℝ) + 100 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊
  have hN100 : 100 ≤ N := Nat.le_floor hx100
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨p₀, hp₀_pr, hp₀_gt, hp₀_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  have hp₀_mem : p₀ ∈ Nat.primesLE N := Nat.mem_primesLE.mpr ⟨by omega, hp₀_pr⟩
  set q : ℕ := (Nat.primesLE N).max' ⟨p₀, hp₀_mem⟩
  have hq_mem : q ∈ Nat.primesLE N := Finset.max'_mem _ _
  have hq_pr : q.Prime := (Nat.mem_primesLE.mp hq_mem).2
  have hq_le_N : q ≤ N := (Nat.mem_primesLE.mp hq_mem).1
  have hp₀_le_q : p₀ ≤ q := Finset.le_max' _ p₀ hp₀_mem
  have hq5 : 5 ≤ q := by omega
  have hq_le_x : (q : ℝ) ≤ x := (Nat.cast_le.mpr hq_le_N).trans hN_le_x
  have hx_lt_2q : x < 2 * (q : ℝ) := by
    have h1 : N + 1 ≤ 2 * q := by omega
    have h2 : (N : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast h1
    linarith
  have hprimes_eq : Nat.primesLE q = Nat.primesLE N := by
    ext p
    simp only [Nat.mem_primesLE]
    exact ⟨fun ⟨hpq, hp⟩ ↦ ⟨hpq.trans hq_le_N, hp⟩,
      fun ⟨hpN, hp⟩ ↦ ⟨Finset.le_max' _ p (Nat.mem_primesLE.mpr ⟨hpN, hp⟩), hp⟩⟩
  set M₁ : ℕ := Nat.caPrimeEntryJump q
  have hM₁_ca : M₁.IsColossallyAbundant := Nat.isColossallyAbundant_caPrimeEntryJump hq_pr
  have hM₁_pos : 0 < M₁ := hM₁_ca.pos
  have hq_le_M₁ : q ≤ M₁ := by
    have hdvd : q ∣ M₁ := by
      rw [show M₁ = q * Nat.caPrimeEntryBase q from Nat.caPrimeEntryJump_def q]
      exact dvd_mul_right q _
    exact Nat.le_of_dvd hM₁_pos hdvd
  have hM₀_le_M₁ : M₀ ≤ M₁ := by
    have h1 : (M₀ : ℝ) < (q : ℝ) := by linarith
    have h2 : M₀ < q := by exact_mod_cast h1
    omega
  have hM₁50 : 50 ≤ M₁ := by omega
  have hllM₁_pos : 0 < Real.log (Real.log (M₁ : ℝ)) := by
    have hM₁_r : (50 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁50
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have h3 : Real.exp 3 < 27 := by
      have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1, hsq]
    have hexp_lt : Real.exp (Real.exp 1) < (M₁ : ℝ) :=
      (Real.exp_lt_exp.mpr h1).trans (by linarith)
    have hlog_gt : Real.exp 1 < Real.log (M₁ : ℝ) :=
      (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp_lt
    exact zero_lt_one.trans (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlog_gt)
  have hlogI_le : Real.log (M₁.abundancyIndex : ℝ) ≤
      Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (M₁ : ℝ))) := by
    have hG := hRobin M₁ hM₀_le_M₁ hM₁_ca
    rw [Nat.robinQuotient_def, div_le_iff₀ hllM₁_pos] at hG
    have hI_pos : (0 : ℝ) < (M₁.abundancyIndex : ℝ) := by
      exact_mod_cast Nat.abundancyIndex_pos hM₁_pos
    have h := Real.log_le_log hI_pos hG
    rwa [Real.log_mul (Real.exp_pos _).ne' hllM₁_pos.ne', Real.log_exp] at h
  have hlogM₁_le : Real.log (M₁ : ℝ) ≤ Chebyshev.psi x + C₀ * Real.sqrt x := by
    have htheta_eq : Chebyshev.theta (q : ℝ) = Chebyshev.theta x := by
      rw [Chebyshev.theta_eq_theta_coe_floor x, Chebyshev.theta_eq_sum_primesLE_log q,
        Chebyshev.theta_eq_sum_primesLE_log N, hprimes_eq]
    have h1 := hC₀ q hq_pr (by omega)
    have h2 : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
    have h3 : Real.sqrt (q : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hq_le_x
    rw [htheta_eq] at h1
    nlinarith
  have htriple := log_log_log_sub_log_log_le hx100 hC₀_pos hM₁50 hlogM₁_le
  have hlow := log_abundancyIndex_caPrimeEntryJump_ge hx_pos hq_pr hq5 hx_lt_2q hprimes_eq
  unfold robinAux
  have hsplit : (C₀ + 12) / Real.sqrt x = C₀ / Real.sqrt x + 12 / Real.sqrt x := by ring
  linarith

/-- Uniform `O(1 / log x)` upper bound on `|robinAux C x|` for `x ≥ 100`. -/
private lemma exists_abs_robinAux_le_div_log (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 100 ≤ x → |robinAux C x| ≤ B / Real.log x := by
  obtain ⟨CM, hCM⟩ :=
    TauCeti.exists_abs_sum_Icc_vonMangoldt_div_mul_log_sub_log_log_sub_le
  set B : ℝ := 2 * |C| + |CM| + (Real.log 4 + 4) + 1
  refine ⟨B, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_le_2sq : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have h1 : |C / Real.sqrt x| ≤ 2 * |C| / Real.log x := by
    rw [abs_div, abs_of_pos hsq_pos, div_le_div_iff₀ hsq_pos hlog_pos]
    nlinarith [abs_nonneg C]
  have h2 : |Real.eulerMascheroniConstant + Real.log (Real.log x) - vonMangoldtLogSum x| ≤
      |CM| / Real.log x := by
    have h := hCM x (by linarith)
    have heq : Real.eulerMascheroniConstant + Real.log (Real.log x) - vonMangoldtLogSum x =
        -(vonMangoldtLogSum x - Real.log (Real.log x) - Real.eulerMascheroniConstant) := by ring
    rw [heq, abs_neg]
    exact h.trans (div_le_div_of_nonneg_right (le_abs_self CM) hlog_pos.le)
  have h3 : |(Chebyshev.psi x - x) / (x * Real.log x)| ≤ (Real.log 4 + 4) / Real.log x := by
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi_le := Chebyshev.psi_le_const_mul_self hx_pos.le
    have habs_psi : |Chebyshev.psi x - x| ≤ (Real.log 4 + 4) * x := by
      rw [abs_le]
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      constructor <;> nlinarith
    rw [abs_div, abs_of_pos (mul_pos hx_pos hlog_pos),
      div_le_div_iff₀ (mul_pos hx_pos hlog_pos) hlog_pos]
    nlinarith
  have hsplit : robinAux C x = C / Real.sqrt x +
      (Real.eulerMascheroniConstant + Real.log (Real.log x) - vonMangoldtLogSum x) +
      (Chebyshev.psi x - x) / (x * Real.log x) := by
    unfold robinAux; ring
  have htri : |robinAux C x| ≤ |C / Real.sqrt x| +
      |Real.eulerMascheroniConstant + Real.log (Real.log x) - vonMangoldtLogSum x| +
      |(Chebyshev.psi x - x) / (x * Real.log x)| := by
    rw [hsplit]
    have ha := abs_add_le
      (C / Real.sqrt x +
        (Real.eulerMascheroniConstant + Real.log (Real.log x) - vonMangoldtLogSum x))
      ((Chebyshev.psi x - x) / (x * Real.log x))
    have hb := abs_add_le (C / Real.sqrt x)
      (Real.eulerMascheroniConstant + Real.log (Real.log x) - vonMangoldtLogSum x)
    linarith
  have hsum : 2 * |C| / Real.log x + |CM| / Real.log x + (Real.log 4 + 4) / Real.log x ≤
      B / Real.log x := by
    have : 2 * |C| / Real.log x + |CM| / Real.log x + (Real.log 4 + 4) / Real.log x =
        (2 * |C| + |CM| + (Real.log 4 + 4)) / Real.log x := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by dsimp only [B]; linarith) hlog_pos.le
  linarith

/-! ### 2. Main Theorem: Robin's Oscillation under `¬ RiemannHypothesis` -/

/-- **Robin's oscillation theorem under `¬ RiemannHypothesis`** (proved unconditionally under
standard Lean axioms): if `RiemannHypothesis` fails, then for every threshold $M \in \mathbb{N}$
there exists a colossally abundant number $n \ge M$ satisfying $e^{\gamma} < G(n)$.

References:
- G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, 187–213, Théorème 2.
- J. C. Lagarias (2002), *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math.
  Monthly 109 (6), 534–543, DOI `10.1080/00029890.2002.11919883`. -/
theorem exists_ca_robinQuotient_gt_of_not_rh (hNRH : ¬ RiemannHypothesis) (M : ℕ) :
    ∃ n : ℕ, n.IsColossallyAbundant ∧ M ≤ n ∧
      Real.exp Real.eulerMascheroniConstant < n.robinQuotient := by
  by_contra hno
  push Not at hno
  have hRobin : ∀ n : ℕ, M ≤ n → n.IsColossallyAbundant →
      n.robinQuotient ≤ Real.exp Real.eulerMascheroniConstant := fun n hMn hca ↦ hno n hca hMn
  -- Step 1: Extract off-line zero ρ₀ of riemannZeta₁ with 1/2 < ρ₀.re < 1
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re] at hNRH
  push Not at hNRH
  obtain ⟨ρ₀, hρ₀_half, hρ₀_ne1, hζρ₀⟩ := hNRH
  have hρ₀_lt1 : ρ₀.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζρ₀
  have hζ₁ρ₀ : riemannZeta₁ ρ₀ = 0 := by
    have heq := riemannZeta_eq_inv_sub_mul hρ₀_ne1
    rw [hζρ₀] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ₀_ne1))
  set b : ℝ := (1 / 2 + ρ₀.re) / 2
  have hb_half : 1 / 2 < b := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt_ρ₀ : b < ρ₀.re := by dsimp only [b]; linarith
  have hb_lt1 : b < 1 := hb_lt_ρ₀.trans hρ₀_lt1
  -- Step 2: Construct nonnegative comparison function h = robinAux C₃ on [X₁, ∞)
  obtain ⟨C₃, X₁, hC₃_pos, hX₁_100, hh_nn⟩ := exists_robinAux_nonneg_of_ca_robin_le hRobin
  obtain ⟨B, hB_pos, hh_bdd⟩ := exists_abs_robinAux_le_div_log C₃
  have hX₁_10 : 10 ≤ X₁ := by linarith
  have hX₁_1 : 1 ≤ X₁ := by linarith
  have hX₁_pos : 0 < X₁ := by linarith
  have hlogX₁_gt1 : 1 < Real.log X₁ := by
    have : Real.exp 1 < X₁ := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  set h : ℝ → ℝ := robinAux C₃
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)) :=
    (measurable_robinAux C₃).aestronglyMeasurable
  set I : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s)
  -- Step 3: Define the three Mellin pieces and entire auxiliary functions
  set halfC : ℂ := ((1 / 2 : ℝ) : ℂ)
  set G₀ : ℂ → ℂ := fun s ↦ (C₃ : ℂ) * ((s - 1) / (s - halfC)) * (X₁ : ℂ) ^ (halfC - s)
  set A₁ : ℂ → ℂ := fun s ↦
    ((Real.eulerMascheroniConstant + Real.log (Real.log X₁) : ℝ) : ℂ) * (X₁ : ℂ) ^ (1 - s) +
      (s - 1) * ∫ t in Set.Ioc 1 X₁, (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s)
  set G₁ : ℂ → ℂ := fun s ↦
    A₁ s + (∫ t in Set.Ioi X₁, (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s)) -
      LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s
  set H : ℂ → ℂ := fun s ↦
    ∫ t in Set.Ioi X₁, (((Chebyshev.psi t - t) / (t * Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-s)
  set E₁ : ℂ → ℂ := fun s ↦ deriv A₁ s + ∫ t in Set.Ioc 1 X₁, (1 : ℂ) * (t : ℂ) ^ (-s)
  set E₂ : ℂ → ℂ := fun s ↦
    ∫ t in Set.Ioc 1 X₁, (((Chebyshev.psi t - t) / t : ℝ) : ℂ) * (t : ℂ) ^ (-s)
  have hA₁_int_entire : Differentiable ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioc 1 X₁, (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s)) := by
    intro s
    have hbdd : ∀ t ∈ Set.Ioc 1 X₁, |vonMangoldtLogSum t| ≤ vonMangoldtLogSum X₁ := fun t ht ↦ by
      rw [abs_of_nonneg (vonMangoldtLogSum_nonneg t)]
      exact monotone_vonMangoldtLogSum ht.2
    exact (hasDerivAt_integral_Ioc_mul_cpow_neg hX₁_1 (vonMangoldtLogSum_nonneg X₁)
      monotone_vonMangoldtLogSum.measurable.aestronglyMeasurable hbdd s).differentiableAt
  have hA₁_entire : Differentiable ℂ A₁ := by
    intro s
    have hc1 : DifferentiableAt ℂ (fun z : ℂ ↦ (X₁ : ℂ) ^ (1 - z)) s :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hX₁_pos.ne'))
    exact (hc1.const_mul _).add
      (((differentiableAt_id).sub (differentiableAt_const 1)).mul (hA₁_int_entire s))
  have hIoc_one_entire : Differentiable ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioc 1 X₁, (1 : ℂ) * (t : ℂ) ^ (-s)) := by
    intro s
    simpa using (hasDerivAt_integral_Ioc_mul_cpow_neg (g := fun _ : ℝ ↦ (1 : ℝ))
      hX₁_1 zero_le_one aestronglyMeasurable_const (fun _ _ ↦ by norm_num) s).differentiableAt
  have hE₁_entire : Differentiable ℂ E₁ := (hA₁_entire.deriv).add hIoc_one_entire
  have hE₂_entire : Differentiable ℂ E₂ := by
    intro s
    have hmeas_g : AEStronglyMeasurable (fun t : ℝ ↦ (Chebyshev.psi t - t) / t)
        (volume.restrict (Set.Ioc 1 X₁)) :=
      ((Chebyshev.psi_mono.measurable.sub measurable_id).div measurable_id).aestronglyMeasurable
    have hbdd_g : ∀ t ∈ Set.Ioc 1 X₁, |(Chebyshev.psi t - t) / t| ≤ Real.log 4 + 4 := fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      have hpsi_nn := Chebyshev.psi_nonneg t
      have hpsi_le := Chebyshev.psi_le_const_mul_self ht0.le
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le]
      have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      constructor <;> nlinarith
    exact (hasDerivAt_integral_Ioc_mul_cpow_neg hX₁_1 (by positivity) hmeas_g hbdd_g
      s).differentiableAt
  have hG₀_diff : DifferentiableOn ℂ G₀ {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hsub_ne : s - halfC ≠ 0 := by
      intro h0
      have := congr_arg Complex.re h0
      simp only [halfC, sub_re, ofReal_re, zero_re] at this
      have hhs : (1 / 2 : ℝ) < s.re := hs
      linarith
    have hc1 : DifferentiableAt ℂ (fun z : ℂ ↦ (z - 1) / (z - halfC)) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hsub_ne
    have hc2 : DifferentiableAt ℂ (fun z : ℂ ↦ (X₁ : ℂ) ^ (halfC - z)) s :=
      ((differentiableAt_const _).sub differentiableAt_id).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hX₁_pos.ne'))
    exact ((hc1.const_mul _).mul hc2).differentiableWithinAt
  -- Step 4: Verify (s - 1) * I s = G₀ s + G₁ s + (s - 1) * H s on 1 < s.re
  have hdecomp : ∀ s : ℂ, 1 < s.re → (s - 1) * I s = G₀ s + G₁ s + (s - 1) * H s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsub_half : s - halfC ≠ 0 := by
      intro h0
      have := congr_arg Complex.re h0
      simp only [halfC, sub_re, ofReal_re, zero_re] at this
      linarith
    have hint_0 : IntegrableOn (fun t : ℝ ↦ ((C₃ / Real.sqrt t : ℝ) : ℂ) * (t : ℂ) ^ (-s))
        (Set.Ioi X₁) := by
      have hr := integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1 / 2)) (by linarith) hX₁_pos
      refine (hr.const_mul C₃).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.div Real.continuous_sqrt.measurable)).aestronglyMeasurable).mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
            Or.inl (by simpa using (hX₁_pos.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
            measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hX₁_pos.trans (Set.mem_Ioi.mp ht)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          norm_ofReal_cpow_eq ht0, neg_re, Real.sqrt_eq_rpow]
        have hpow : (t ^ (1 / 2 : ℝ))⁻¹ * t ^ (-s.re) = t ^ (-(s.re + 1 / 2)) := by
          rw [← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]; congr 1; ring
        rw [div_eq_mul_inv, mul_assoc, hpow]
    have hint_γ : IntegrableOn (fun t : ℝ ↦ (Real.eulerMascheroniConstant : ℂ) * (t : ℂ) ^ (-s))
        (Set.Ioi X₁) :=
      (integrableOn_Ioi_cpow_of_lt (a := -s) (by simpa using hs) hX₁_pos).const_mul _
    have hint_ll : IntegrableOn (fun t : ℝ ↦ (Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s))
        (Set.Ioi X₁) := by
      set δ : ℝ := (s.re - 1) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + δ)) (by linarith) hX₁_pos).const_mul
        (1 / δ)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp Real.measurable_log)).aestronglyMeasurable).mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
            Or.inl (by simpa using (hX₁_pos.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
            measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htX : X₁ < t := Set.mem_Ioi.mp ht
        have ht0 : 0 < t := hX₁_pos.trans htX
        have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
        have hll_le : Real.log (Real.log t) ≤ t ^ δ / δ := by
          have h1 : Real.log (Real.log t) ≤ Real.log t :=
            (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogt)).trans (by linarith)
          have h2 : δ * Real.log t ≤ Real.exp (δ * Real.log t) := by
            linarith [Real.add_one_le_exp (δ * Real.log t)]
          rw [mul_comm, ← Real.rpow_def_of_pos ht0] at h2
          exact h1.trans ((le_div_iff₀ hδ).mpr (by linarith))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hlogt.le),
          norm_ofReal_cpow_eq ht0, neg_re]
        have hpow : t ^ (-s.re) = t ^ (-δ) * t ^ (-(1 + δ)) := by
          rw [← Real.rpow_add ht0]; congr 1; dsimp only [δ]; ring
        rw [hpow]
        have hcancel : (t ^ δ / δ) * (t ^ (-δ) * t ^ (-(1 + δ))) = 1 / δ * t ^ (-(1 + δ)) := by
          have hc : t ^ δ * t ^ (-δ) = 1 := by
            rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
          calc (t ^ δ / δ) * (t ^ (-δ) * t ^ (-(1 + δ)))
              = (1 / δ) * (t ^ δ * t ^ (-δ)) * t ^ (-(1 + δ)) := by ring
            _ = 1 / δ * t ^ (-(1 + δ)) := by rw [hc, mul_one]
        exact (mul_le_mul_of_nonneg_right hll_le (by positivity)).trans_eq hcancel
    have hint_vm_1 := integrableOn_vonMangoldtLogSum_mul_cpow_neg hs
    have hint_vm : IntegrableOn (fun t : ℝ ↦ (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s))
        (Set.Ioi X₁) := hint_vm_1.mono_set (Set.Ioi_subset_Ioi hX₁_1)
    have hint_H : IntegrableOn
        (fun t : ℝ ↦ (((Chebyshev.psi t - t) / (t * Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-s))
        (Set.Ioi X₁) := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -s.re) (by linarith) hX₁_pos).const_mul
        (Real.log 4 + 4)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          ((Chebyshev.psi_mono.measurable.sub measurable_id).div
            (measurable_id.mul Real.measurable_log))).aestronglyMeasurable).mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
            Or.inl (by simpa using (hX₁_pos.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
            measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htX : X₁ < t := Set.mem_Ioi.mp ht
        have ht0 : 0 < t := hX₁_pos.trans htX
        have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
        have hpsi_nn := Chebyshev.psi_nonneg t
        have hpsi_le := Chebyshev.psi_le_const_mul_self ht0.le
        have habs : |(Chebyshev.psi t - t) / (t * Real.log t)| ≤ Real.log 4 + 4 := by
          rw [abs_div, abs_of_pos (mul_pos ht0 (zero_lt_one.trans hlogt)),
            div_le_iff₀ (mul_pos ht0 (zero_lt_one.trans hlogt)), abs_le]
          have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
          constructor <;> nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re]
        exact mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg ht0.le _)
    have hI_split : I s =
        (∫ t in Set.Ioi X₁, ((C₃ / Real.sqrt t : ℝ) : ℂ) * (t : ℂ) ^ (-s)) +
        (∫ t in Set.Ioi X₁, (Real.eulerMascheroniConstant : ℂ) * (t : ℂ) ^ (-s)) +
        (∫ t in Set.Ioi X₁, (Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
        (∫ t in Set.Ioi X₁, (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s)) + H s := by
      dsimp only [I, H]
      have hcongr : (∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s)) =
          ∫ t in Set.Ioi X₁,
            (((((C₃ / Real.sqrt t : ℝ) : ℂ) * (t : ℂ) ^ (-s) +
              (Real.eulerMascheroniConstant : ℂ) * (t : ℂ) ^ (-s)) +
              (Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
              (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s)) +
              (((Chebyshev.psi t - t) / (t * Real.log t) : ℝ) : ℂ) * (t : ℂ) ^ (-s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [h, robinAux]
        push_cast
        ring
      have h1 := integral_add (((hint_0.add hint_γ).add hint_ll).sub hint_vm) hint_H
      have h2 := integral_sub ((hint_0.add hint_γ).add hint_ll) hint_vm
      have h3 := integral_add (hint_0.add hint_γ) hint_ll
      have h4 := integral_add hint_0 hint_γ
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
      rw [hcongr, h1, h2, h3, h4]
    have hterm0 : (s - 1) * (∫ t in Set.Ioi X₁, ((C₃ / Real.sqrt t : ℝ) : ℂ) * (t : ℂ) ^ (-s)) =
        G₀ s := by
      have hcongr : (∫ t in Set.Ioi X₁, ((C₃ / Real.sqrt t : ℝ) : ℂ) * (t : ℂ) ^ (-s)) =
          (C₃ : ℂ) * ∫ t in Set.Ioi X₁, (t : ℂ) ^ (-(s + halfC)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 < t := hX₁_pos.trans (Set.mem_Ioi.mp ht)
        have hsq : ((Real.sqrt t : ℝ) : ℂ)⁻¹ = (t : ℂ) ^ (-halfC) := by
          rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg ht0.le,
            Complex.ofReal_cpow ht0.le]
          simp [halfC]
        have hpow : (t : ℂ) ^ (-halfC) * (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + halfC)) := by
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
          congr 1; ring
        push_cast
        rw [div_eq_mul_inv, mul_assoc, hsq, hpow]
      rw [hcongr, integral_Ioi_cpow_of_lt (by
        simp only [halfC, neg_re, add_re, ofReal_re]; linarith) hX₁_pos]
      dsimp only [G₀]
      have h1 : -(s + halfC) + 1 = halfC - s := by
        dsimp only [halfC]; push_cast; ring
      have hden : halfC - s = -(s - halfC) := by ring
      rw [h1, hden]
      field_simp [hsub_half]
    have htermγ : (s - 1) * (∫ t in Set.Ioi X₁, (Real.eulerMascheroniConstant : ℂ) *
        (t : ℂ) ^ (-s)) = (Real.eulerMascheroniConstant : ℂ) * (X₁ : ℂ) ^ (1 - s) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simpa using hs) hX₁_pos]
      have h1 : -s + 1 = 1 - s := by ring
      have h2 : 1 - s = -(s - 1) := by ring
      rw [h1]
      field_simp [hsub1]
      rw [h2]
      ring
    have hterm_ll := mul_integral_log_log_cpow_neg hX₁_10 hs
    have hterm_vm : (s - 1) * (∫ t in Set.Ioi X₁, (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s)) =
        LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s -
          (s - 1) * ∫ t in Set.Ioc 1 X₁, (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 X₁ ∪ Set.Ioi X₁ :=
        (Set.Ioc_union_Ioi_eq_Ioi hX₁_1).symm
      have hsplit_vm := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_vm_1.mono_set Set.Ioc_subset_Ioi_self) hint_vm
      rw [← hunion] at hsplit_vm
      have hLS := LSeries_eulerLogCoeff_eq_mul_integral hs
      rw [hsplit_vm] at hLS
      linear_combination -hLS
    rw [hI_split]
    dsimp only [G₁, A₁]
    rw [Complex.ofReal_add]
    linear_combination hterm0 + htermγ + hterm_ll - hterm_vm
  -- Step 5: Compute exact derivatives of G₁ and H on 1 < s.re
  have hG₁_deriv : ∀ s : ℂ, 1 < s.re → HasDerivAt G₁ (-zetaOneLogDeriv s + E₁ s) s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hd_A₁ : HasDerivAt A₁ (deriv A₁ s) s := (hA₁_entire s).hasDerivAt
    have hd_inv : HasDerivAt (fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-z))
        (-(∫ t in Set.Ioi X₁, (1 : ℂ) * (t : ℂ) ^ (-s))) s := by
      have hg_meas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t)⁻¹)
          (volume.restrict (Set.Ioi X₁)) := Real.measurable_log.inv.aestronglyMeasurable
      have hg_bdd : ∀ t ∈ Set.Ioi X₁, |(Real.log t)⁻¹| ≤ 1 := fun t ht ↦ by
        have hlogt : 1 < Real.log t :=
          hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos (Set.mem_Ioi.mp ht))
        rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans hlogt))]
        exact inv_le_one_of_one_le₀ hlogt.le
      have hd := hasDerivAt_integral_Ioi_bounded_mul_cpow_neg hX₁_1 zero_le_one hg_meas hg_bdd hs
      have hfeq : (fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (((Real.log t)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (-z)) =
          fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-z) := by
        ext z
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [Complex.ofReal_inv]
      rw [hfeq] at hd
      convert hd using 2
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hlogt : Real.log t ≠ 0 :=
        (zero_lt_one.trans (hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos (Set.mem_Ioi.mp ht)))).ne'
      have hlogt_c : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogt
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hlogt_c]
    have hd_L := hasDerivAt_LSeries_eulerLogCoeff hs
    have hIoi_val : (∫ t in Set.Ioi X₁, (1 : ℂ) * (t : ℂ) ^ (-s)) =
        (X₁ : ℂ) ^ (1 - s) / (s - 1) := by
      simp_rw [one_mul]
      rw [integral_Ioi_cpow_of_lt (by simpa using hs) hX₁_pos]
      have h1 : -s + 1 = 1 - s := by ring
      have h2 : 1 - s = -(s - 1) := by ring
      rw [h1, h2, div_neg, neg_div, neg_neg]
    have hIoc_val : (∫ t in Set.Ioc 1 X₁, (1 : ℂ) * (t : ℂ) ^ (-s)) =
        (1 - (X₁ : ℂ) ^ (1 - s)) / (s - 1) := by
      simp_rw [one_mul]
      rw [← intervalIntegral.integral_of_le hX₁_1, integral_cpow]
      · rw [Complex.ofReal_one, Complex.one_cpow]
        have h1 : -s + 1 = 1 - s := by ring
        have h2 : 1 - s = -(s - 1) := by ring
        rw [h1, h2]
        field_simp [hsub1]
        ring
      · refine Or.inr ⟨?_, Set.notMem_uIcc_of_lt zero_lt_one (lt_of_lt_of_le zero_lt_one hX₁_1)⟩
        intro h0
        have := congr_arg Complex.re h0
        simp at this
        linarith
    have hcomb := (hd_A₁.fun_add hd_inv).fun_sub hd_L
    convert hcomb using 1
    dsimp only [E₁]
    rw [hIoi_val, hIoc_val]
    field_simp [hsub1]
    ring
  have hH_deriv : ∀ s : ℂ, 1 < s.re →
      HasDerivAt H (s⁻¹ * zetaOneLogDeriv s + s⁻¹ + E₂ s) s := by
    intro s hs
    have hg_meas : AEStronglyMeasurable (fun t : ℝ ↦ (Chebyshev.psi t - t) / (t * Real.log t))
        (volume.restrict (Set.Ioi X₁)) :=
      ((Chebyshev.psi_mono.measurable.sub measurable_id).div
        (measurable_id.mul Real.measurable_log)).aestronglyMeasurable
    have hg_bdd : ∀ t ∈ Set.Ioi X₁,
        |(Chebyshev.psi t - t) / (t * Real.log t)| ≤ Real.log 4 + 4 := fun t ht ↦ by
      have htX : X₁ < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := hX₁_pos.trans htX
      have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
      have hpsi_nn := Chebyshev.psi_nonneg t
      have hpsi_le := Chebyshev.psi_le_const_mul_self ht0.le
      rw [abs_div, abs_of_pos (mul_pos ht0 (zero_lt_one.trans hlogt)),
        div_le_iff₀ (mul_pos ht0 (zero_lt_one.trans hlogt)), abs_le]
      have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      constructor <;> nlinarith
    have hd := hasDerivAt_integral_Ioi_bounded_mul_cpow_neg hX₁_1 (by positivity) hg_meas hg_bdd hs
    have hsplit_psi :
        -(∫ t in Set.Ioi X₁,
            (((Chebyshev.psi t - t) / (t * Real.log t) : ℝ) : ℂ) * (Real.log t : ℂ) *
              (t : ℂ) ^ (-s)) =
          s⁻¹ * zetaOneLogDeriv s + s⁻¹ + E₂ s := by
      have hcongr_Ioi : (∫ t in Set.Ioi X₁,
            (((Chebyshev.psi t - t) / (t * Real.log t) : ℝ) : ℂ) * (Real.log t : ℂ) *
              (t : ℂ) ^ (-s)) =
          ∫ t in Set.Ioi X₁, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have htX : X₁ < t := Set.mem_Ioi.mp ht
        have ht0 : 0 < t := hX₁_pos.trans htX
        have hlogt : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
          (zero_lt_one.trans (hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX))).ne'
        have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have hpow : (t : ℂ) ^ (-(s + 1)) = (t : ℂ)⁻¹ * (t : ℂ) ^ (-s) := by
          rw [show -(s + 1) = (-1 : ℂ) + -s by ring, Complex.cpow_add _ _ htne,
            Complex.cpow_neg_one]
        rw [hpow]
        push_cast
        field_simp [hlogt, htne]
      have hcongr_Ioc : E₂ s =
          ∫ t in Set.Ioc 1 X₁, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        dsimp only [E₂]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have ht0 : 0 < t := zero_lt_one.trans ht.1
        have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have hpow : (t : ℂ) ^ (-(s + 1)) = (t : ℂ)⁻¹ * (t : ℂ) ^ (-s) := by
          rw [show -(s + 1) = (-1 : ℂ) + -s by ring, Complex.cpow_add _ _ htne,
            Complex.cpow_neg_one]
        rw [hpow]
        push_cast
        field_simp [htne]
      have hint_1 : IntegrableOn (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ) *
          (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
        refine ((integrableOn_Ioi_rpow_of_lt (a := -s.re) (by linarith) zero_lt_one).const_mul
          (Real.log 4 + 4)).mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.measurable.comp
            (Chebyshev.psi_mono.measurable.sub measurable_id)).aestronglyMeasurable).mul
            ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
              Or.inl (by simpa using (zero_lt_one.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
              measurableSet_Ioi)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
          have hpsi_nn := Chebyshev.psi_nonneg t
          have hpsi_le := Chebyshev.psi_le_const_mul_self ht0.le
          have habs : |Chebyshev.psi t - t| ≤ (Real.log 4 + 4) * t := by
            rw [abs_le]
            have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
            constructor <;> nlinarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re,
            add_re, one_re]
          have hpow : t * t ^ (-(s.re + 1)) = t ^ (-s.re) := by
            have := Real.rpow_add ht0 1 (-(s.re + 1))
            simpa [show (1 : ℝ) + -(s.re + 1) = -s.re by ring] using this.symm
          calc |Chebyshev.psi t - t| * t ^ (-(s.re + 1))
              ≤ ((Real.log 4 + 4) * t) * t ^ (-(s.re + 1)) :=
                mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg ht0.le _)
            _ = (Real.log 4 + 4) * t ^ (-s.re) := by rw [mul_assoc, hpow]
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 X₁ ∪ Set.Ioi X₁ :=
        (Set.Ioc_union_Ioi_eq_Ioi hX₁_1).symm
      have hsum := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_1.mono_set Set.Ioc_subset_Ioi_self) (hint_1.mono_set (Set.Ioi_subset_Ioi hX₁_1))
      rw [← hunion, integral_Ioi_psi_sub_id_mul_cpow hs] at hsum
      rw [hcongr_Ioi, hcongr_Ioc]
      linear_combination hsum
    rw [← hsplit_psi]
    exact hd
  -- Step 6: Holomorphic continuation on rectangle R = (b, 2) × (-ε, ε) and Landau's theorem
  obtain ⟨ε, hε, hζ₁_rect⟩ := exists_eps_riemannZeta₁_ne_zero_on_rect hb_pos
  set R : Set ℂ := {s : ℂ | b < s.re ∧ s.re < 2 ∧ -ε < s.im ∧ s.im < ε}
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hW_diff_R : DifferentiableOn ℂ zetaOneLogDeriv R := fun s hs ↦ by
    have hne : riemannZeta₁ s ≠ 0 := hζ₁_rect s hs.1 hs.2.1 (abs_lt.mpr hs.2.2)
    exact ((differentiable_riemannZeta₁.deriv s).fun_div (differentiable_riemannZeta₁ s)
      hne).differentiableWithinAt
  have hG₁'_diff_R : DifferentiableOn ℂ (fun s ↦ -zetaOneLogDeriv s + E₁ s) R :=
    hW_diff_R.neg.add hE₁_entire.differentiableOn
  have hH'_diff_R : DifferentiableOn ℂ (fun s ↦ s⁻¹ * zetaOneLogDeriv s + s⁻¹ + E₂ s) R := by
    have hinv : DifferentiableOn ℂ (fun s : ℂ ↦ s⁻¹) R := fun s hs ↦ by
      have hs0 : s ≠ 0 := fun h0 ↦ by
        simp only [R, Set.mem_ofPred, h0, zero_re] at hs
        linarith [hs.1]
      exact (differentiableAt_id.inv hs0).differentiableWithinAt
    exact ((hinv.mul hW_diff_R).add hinv).add hE₂_entire.differentiableOn
  have hz0_R : ((3 / 2 : ℝ) : ℂ) ∈ R := by
    simp only [R, Set.mem_ofPred, ofReal_re, ofReal_im]
    exact ⟨by linarith, by norm_num, by linarith, hε⟩
  obtain ⟨G₁_ext, hG₁_ext_z0, hG₁_ext_d⟩ :=
    exists_hasDerivAt_on_rect (G₁ ((3 / 2 : ℝ) : ℂ)) hz0_R hG₁'_diff_R
  obtain ⟨H_ext, hH_ext_z0, hH_ext_d⟩ :=
    exists_hasDerivAt_on_rect (H ((3 / 2 : ℝ) : ℂ)) hz0_R hH'_diff_R
  set R₁ : Set ℂ := {s : ℂ | 1 < s.re ∧ s.re < 2 ∧ -ε < s.im ∧ s.im < ε}
  have hz0_R₁ : ((3 / 2 : ℝ) : ℂ) ∈ R₁ := by
    simp only [R₁, Set.mem_ofPred, ofReal_re, ofReal_im]
    exact ⟨by norm_num, by norm_num, by linarith, hε⟩
  have hR₁_sub_R : R₁ ⊆ R := fun s hs ↦ ⟨hb_lt1.trans hs.1, hs.2⟩
  have hG₁_eq_R₁ : Set.EqOn G₁_ext G₁ R₁ :=
    eqOn_rect_of_hasDerivAt_eq hz0_R₁ hG₁_ext_z0
      (fun z hz ↦ hG₁_ext_d z (hR₁_sub_R hz)) (fun z hz ↦ hG₁_deriv z hz.1)
  have hH_eq_R₁ : Set.EqOn H_ext H R₁ :=
    eqOn_rect_of_hasDerivAt_eq hz0_R₁ hH_ext_z0
      (fun z hz ↦ hH_ext_d z (hR₁_sub_R hz)) (fun z hz ↦ hH_deriv z hz.1)
  set G_ext : ℂ → ℂ := fun s ↦ G₀ s + G₁_ext s + (s - 1) * H_ext s
  have hG_ext_diff : DifferentiableOn ℂ G_ext R := by
    have h1 : DifferentiableOn ℂ G₀ R := hG₀_diff.mono fun s hs ↦ hb_half.trans hs.1
    have h2 : DifferentiableOn ℂ G₁_ext R := fun s hs ↦
      (hG₁_ext_d s hs).differentiableAt.differentiableWithinAt
    have h3 : DifferentiableOn ℂ H_ext R := fun s hs ↦
      (hH_ext_d s hs).differentiableAt.differentiableWithinAt
    exact (h1.add h2).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul h3)
  have hG_ext_eq_R₁ : ∀ s ∈ R₁, G_ext s = (s - 1) * I s := fun s hs ↦ by
    dsimp only [G_ext]
    rw [hG₁_eq_R₁ hs, hH_eq_R₁ hs, hdecomp s hs.1]
  have h1_R : (1 : ℂ) ∈ R := by
    simp only [R, Set.mem_ofPred, one_re, one_im]
    exact ⟨hb_lt1, by norm_num, by linarith, hε⟩
  have hG_ext_one : G_ext 1 = 0 := by
    have hcont : ContinuousAt G_ext 1 :=
      (hG_ext_diff.differentiableAt (hR_open.mem_nhds h1_R)).continuousAt
    have hlim1 : Tendsto (fun σ : ℝ ↦ G_ext (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (G_ext 1)) :=
      hcont.tendsto.comp ((Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds)
    have hlim2 := tendsto_sub_one_mul_mellin_of_le_div_log hX₁_10 hB_pos hh_meas
      (fun t ht ↦ hh_bdd t (hX₁_100.trans ht))
    refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ hσ
    have hσR₁ : (σ : ℂ) ∈ R₁ := by
      simp only [R₁, Set.mem_ofPred, ofReal_re, ofReal_im]
      exact ⟨hσ.1, hσ.2, by linarith, hε⟩
    exact (hG_ext_eq_R₁ (σ : ℂ) hσR₁).symm
  set F : ℂ → ℂ := dslope G_ext 1
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | b < s.re ∧ s.re < 2 ∧ |s.im| < ε} := by
    have hReq : {s : ℂ | b < s.re ∧ s.re < 2 ∧ |s.im| < ε} = R := by
      ext s
      simp only [R, Set.mem_ofPred, abs_lt]
    rw [hReq]
    exact (Complex.differentiableOn_dslope (hR_open.mem_nhds h1_R)).mpr hG_ext_diff
  have hF_eq : ∀ s : ℂ, 1 < s.re → s.re < 2 → |s.im| < ε → F s = I s := by
    intro s hs1 hs2 him
    have hs_ne1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs1
    have hsR₁ : s ∈ R₁ := ⟨hs1, hs2, abs_lt.mp him⟩
    dsimp only [F]
    rw [dslope_of_ne _ hs_ne1, slope_def_field, hG_ext_eq_R₁ s hsR₁, hG_ext_one, sub_zero,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs_ne1)]
  have hint1 : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁) := by
    intro σ hσ
    refine ((integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) hX₁_pos).const_mul B).mono' ?_ ?_
    · exact hh_meas.mul ((ContinuousOn.aestronglyMeasurable
        (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (hX₁_pos.trans (Set.mem_Ioi.mp ht)).ne') measurableSet_Ioi))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htX : X₁ < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := hX₁_pos.trans htX
      have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
      rw [Real.norm_of_nonneg (mul_nonneg (hh_nn t htX.le) (Real.rpow_nonneg ht0.le _))]
      have hht : h t ≤ B :=
        (abs_le.mp ((hh_bdd t (hX₁_100.trans htX.le)).trans (div_le_self hB_pos.le hlogt.le))).2
      exact mul_le_mul_of_nonneg_right hht (Real.rpow_nonneg ht0.le _)
  have hI_diff_half : DifferentiableOn ℂ I {s : ℂ | b < s.re} :=
    (integrableOn_and_differentiableOn_mellin_of_nonneg hX₁_1 hε hh_meas
      (fun t ht ↦ hh_nn t (Set.mem_Ioi.mp ht).le) hint1 hF_diff hF_eq).2
  -- Step 7: Second-derivative identity extended to {s | b < s.re} by the identity theorem
  set J : ℂ → ℂ := deriv (deriv (fun s : ℂ ↦ (s - 1) * I s))
  set E_aux : ℂ → ℂ := fun s ↦ deriv G₀ s + E₁ s + (s - 1) / s + (s - 1) * E₂ s
  set E_tot : ℂ → ℂ := fun s ↦ s⁻¹ + E₂ s + deriv E_aux s
  have hU_open : IsOpen {s : ℂ | b < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {s : ℂ | b < s.re} :=
    (convex_halfSpace_re_gt b).isPreconnected
  have hU_sub_half : {s : ℂ | b < s.re} ⊆ {s : ℂ | 1 / 2 < s.re} := fun s hs ↦
    hb_half.trans hs
  have hE_aux_diff : DifferentiableOn ℂ E_aux {s : ℂ | b < s.re} := by
    have hdG₀ : DifferentiableOn ℂ (deriv G₀) {s : ℂ | b < s.re} :=
      (hG₀_diff.deriv (isOpen_lt continuous_const Complex.continuous_re)).mono hU_sub_half
    have hdiv : DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) / s) {s : ℂ | b < s.re} := fun s hs ↦ by
      have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; linarith
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).div differentiableAt_id
        hs0).differentiableWithinAt
    exact ((hdG₀.add hE₁_entire.differentiableOn).add hdiv).add
      ((differentiableOn_id.sub (differentiableOn_const 1)).mul hE₂_entire.differentiableOn)
  have hE_tot_diff : DifferentiableOn ℂ E_tot {s : ℂ | b < s.re} := by
    have hinv : DifferentiableOn ℂ (fun s : ℂ ↦ s⁻¹) {s : ℂ | b < s.re} := fun s hs ↦ by
      have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; linarith
      exact (differentiableAt_id.inv hs0).differentiableWithinAt
    exact (hinv.add hE₂_entire.differentiableOn).add (hE_aux_diff.deriv hU_open)
  have hJ_diff : DifferentiableOn ℂ J {s : ℂ | b < s.re} := by
    have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) * I s) {s : ℂ | b < s.re} :=
      (differentiableOn_id.sub (differentiableOn_const 1)).mul hI_diff_half
    exact (h1.deriv hU_open).deriv hU_open
  set LHS : ℂ → ℂ := fun s ↦ s ^ 2 * riemannZeta₁ s ^ 2 * J s
  set RHS : ℂ → ℂ := fun s ↦
    -s * (deriv (deriv riemannZeta₁) s * riemannZeta₁ s - deriv riemannZeta₁ s ^ 2) +
      (s + 1) * deriv riemannZeta₁ s * riemannZeta₁ s +
      s ^ 2 * riemannZeta₁ s ^ 2 * E_tot s
  have hLHS_an : AnalyticOnNhd ℂ LHS {s : ℂ | b < s.re} := by
    have hd : DifferentiableOn ℂ LHS {s : ℂ | b < s.re} :=
      (((differentiableOn_id.pow 2).mul (differentiable_riemannZeta₁.differentiableOn.pow 2)).mul
        hJ_diff)
    exact hd.analyticOnNhd hU_open
  have hRHS_an : AnalyticOnNhd ℂ RHS {s : ℂ | b < s.re} := by
    have hf0 := differentiable_riemannZeta₁.differentiableOn (s := {s : ℂ | b < s.re})
    have hf1 := differentiable_riemannZeta₁.deriv.differentiableOn (s := {s : ℂ | b < s.re})
    have hf2 := differentiable_riemannZeta₁.deriv.deriv.differentiableOn (s := {s : ℂ | b < s.re})
    have hd : DifferentiableOn ℂ RHS {s : ℂ | b < s.re} :=
      ((differentiableOn_id.neg.mul ((hf2.mul hf0).sub (hf1.pow 2))).add
        (((differentiableOn_id.add (differentiableOn_const 1)).mul hf1).mul hf0)).add
        (((differentiableOn_id.pow 2).mul (hf0.pow 2)).mul hE_tot_diff)
    exact hd.analyticOnNhd hU_open
  have heq_gt1 : ∀ s : ℂ, 1 < s.re → LHS s = RHS s := by
    have hU1_open : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hderiv1 : ∀ s : ℂ, 1 < s.re →
        deriv (fun z : ℂ ↦ (z - 1) * I z) s =
          -s⁻¹ * zetaOneLogDeriv s + H s + E_aux s := by
      intro s hs
      have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; linarith
      have hd_G₀ : HasDerivAt G₀ (deriv G₀ s) s :=
        (hG₀_diff.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show (1 / 2 : ℝ) < s.re by linarith))).hasDerivAt
      have hd_G₁ := hG₁_deriv s hs
      have hd_H := hH_deriv s hs
      have hd_sH : HasDerivAt (fun z : ℂ ↦ (z - 1) * H z)
          (1 * H s + (s - 1) * (s⁻¹ * zetaOneLogDeriv s + s⁻¹ + E₂ s)) s :=
        ((hasDerivAt_id s).sub_const 1).fun_mul hd_H
      have hd_sum := (hd_G₀.fun_add hd_G₁).fun_add hd_sH
      have hev : (fun z : ℂ ↦ (z - 1) * I z) =ᶠ[𝓝 s] fun z ↦ G₀ z + G₁ z + (z - 1) * H z := by
        filter_upwards [hU1_open.mem_nhds hs] with z hz
        exact hdecomp z hz
      rw [hev.deriv_eq, hd_sum.deriv]
      dsimp only [E_aux]
      field_simp [hs0]
      ring
    intro s hs
    have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; linarith
    have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs
    have hz1_ne : riemannZeta₁ s ≠ 0 := by
      have hz_ne := riemannZeta_ne_zero_of_one_le_re hs.le
      rw [riemannZeta_eq_inv_sub_mul hs1] at hz_ne
      exact right_ne_zero_of_mul hz_ne
    have hW_deriv : HasDerivAt zetaOneLogDeriv
        ((deriv (deriv riemannZeta₁) s * riemannZeta₁ s - deriv riemannZeta₁ s ^ 2) /
          riemannZeta₁ s ^ 2) s := by
      have h := (differentiable_riemannZeta₁.deriv s).hasDerivAt.fun_div
        (differentiable_riemannZeta₁ s).hasDerivAt hz1_ne
      have heq : (deriv (deriv riemannZeta₁) s * riemannZeta₁ s - deriv riemannZeta₁ s ^ 2) /
          riemannZeta₁ s ^ 2 =
          (deriv (deriv riemannZeta₁) s * riemannZeta₁ s -
            deriv riemannZeta₁ s * deriv riemannZeta₁ s) / riemannZeta₁ s ^ 2 := by
        ring
      rw [heq]
      exact h
    have hneg_inv : HasDerivAt (fun z : ℂ ↦ -z⁻¹) (s ^ 2)⁻¹ s := by
      have hdiv := (hasDerivAt_const s (-1 : ℂ)).fun_div (hasDerivAt_id' s) hs0
      have hfeq : (fun z : ℂ ↦ (-1 : ℂ) / z) = fun z : ℂ ↦ -z⁻¹ := by
        ext z; rw [neg_div, one_div]
      rw [hfeq] at hdiv
      have heq : (s ^ 2)⁻¹ = (0 * s - -1 * 1) / s ^ 2 := by
        field_simp [hs0]
        ring
      rw [heq]
      exact hdiv
    have hd_1 := hneg_inv.fun_mul hW_deriv
    have hd_H := hH_deriv s hs
    have hd_Eaux : HasDerivAt E_aux (deriv E_aux s) s :=
      (hE_aux_diff.differentiableAt (hU_open.mem_nhds (hb_lt1.trans hs))).hasDerivAt
    have hd_tot := (hd_1.fun_add hd_H).fun_add hd_Eaux
    have hev1 : deriv (fun z : ℂ ↦ (z - 1) * I z) =ᶠ[𝓝 s]
        fun z ↦ -z⁻¹ * zetaOneLogDeriv z + H z + E_aux z := by
      filter_upwards [hU1_open.mem_nhds hs] with z hz
      exact hderiv1 z hz
    have hJval : J s =
        (s ^ 2)⁻¹ * zetaOneLogDeriv s +
          -s⁻¹ * ((deriv (deriv riemannZeta₁) s * riemannZeta₁ s - deriv riemannZeta₁ s ^ 2) /
            riemannZeta₁ s ^ 2) +
          (s⁻¹ * zetaOneLogDeriv s + s⁻¹ + E₂ s) + deriv E_aux s := by
      dsimp only [J]
      exact hev1.deriv_eq.trans hd_tot.deriv
    dsimp only [LHS, RHS, E_tot]
    rw [hJval, zetaOneLogDeriv_def]
    field_simp [hs0, hz1_ne]
    ring
  have h2_mem : (2 : ℂ) ∈ {s : ℂ | b < s.re} := by
    simp only [Set.mem_ofPred, re_ofNat]
    linarith
  have hev_2 : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact heq_gt1 s hs
  have heq_U : Set.EqOn LHS RHS {s : ℂ | b < s.re} :=
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_conn h2_mem hev_2
  -- Step 8: Contradiction at ρ₀
  have hρ₀_ne0 : ρ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hρ₀_half; linarith
  have hf_not_zero : ¬ ∀ᶠ s in 𝓝 ρ₀, riemannZeta₁ s = 0 := by
    intro hzero
    have heq0 : Set.EqOn riemannZeta₁ (fun _ ↦ 0) Set.univ :=
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd
        isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (Set.mem_univ ρ₀) hzero
    have h1 := heq0 (Set.mem_univ (1 : ℂ))
    simp at h1
  exact false_of_second_deriv_identity differentiable_riemannZeta₁ hρ₀_ne0 hζ₁ρ₀ hf_not_zero
    (hJ_diff.differentiableAt (hU_open.mem_nhds hb_lt_ρ₀)).continuousAt
    (hE_tot_diff.differentiableAt (hU_open.mem_nhds hb_lt_ρ₀)).continuousAt
    (by
      filter_upwards [hU_open.mem_nhds hb_lt_ρ₀] with s hs
      exact heq_U hs)

end PaperLib.ArithmeticFunction
