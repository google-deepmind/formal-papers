/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ColossallyAbundant.ChebyshevJump
public import PaperLib.NumberTheory.ColossallyAbundant.TiedPrimeBridge
public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.ArithmeticFunction.LittlewoodOscillation
import PaperLib.NumberTheory.ArithmeticFunction.RamanujanAsymptotic
import PaperLib.NumberTheory.ArithmeticFunction.RamanujanEnvelopeTransfer
import PaperLib.NumberTheory.ArithmeticFunction.RobinOscillation

/-!
# Canonical Megatheorems, Wu's Second-Class Theorem, and Ramanujan–Nicolas Envelopes

This module completes the colossally abundant (CA) suite by proving Wu's standard Lean axioms
prime-entry jump dominance out of $\mathrm{CA3}$, Robin's unconditional oscillation theorem under
`¬ RiemannHypothesis`, and unconditional base-case and hypothesis-sharpness witnesses, stating
Robin's conditional divisor-sum inequality as a canonical missing-pillar `megatheorem`, proving
Littlewood's Chebyshev oscillation theorem and Ramanujan's conditional asymptotic formula for
$T(n)$ along colossally abundant numbers under standard Lean axioms from Ingham's
integrated explicit formula `PaperLib.LSeries.chebyshev_psi1_explicit_formula`, and deriving their
consequences—including both Nicolas's all-integer lower bound and the
Ramanujan–Musin CA upper envelope, the infinitude of $\mathrm{CA2}$, Wu's second-class equivalence
for `RiemannHypothesis`, and the conditional asymptotic concentration of Ramanujan's normalized
quantity $T(n)$ in $[c_1, c_2]$.

## Main declarations

- Standard Lean axioms Wu $\mathrm{CA3}$ jump dominance, Robin oscillation, & base/sharpness
  witnesses: `PaperLib.Nat.caPrimeEntryJump_dominates_of_isCA3`,
  `PaperLib.Nat.exists_ca_robinQuotient_gt_of_not_rh`,
  `PaperLib.Nat.riemannHypothesis_of_eventually_ca_robinQuotient_lt`,
  `PaperLib.Chebyshev.log_iterated_two_nonpos`,
  `PaperLib.Chebyshev.not_forall_exists_sq_le_theta`,
  `PaperLib.Nat.robinQuotient_prime_lt_exp_gamma`,
  `PaperLib.Nat.not_forall_ge_5040_robinQuotient_lt_exp_gamma`,
  `PaperLib.Nat.ramanujanT_5040_lt_zero`,
  `PaperLib.Nat.not_eventually_ramanujanT_le_c2_add_one`.
- Canonical missing-pillar megatheorem:
  `PaperLib.Nat.robin_divisor_sum_inequality`.
- Standard Lean axioms reductions from `PaperLib.LSeries.chebyshev_psi1_explicit_formula`:
  `PaperLib.Chebyshev.littlewood_theta_oscillation`,
  `PaperLib.ColossallyAbundant.ramanujan_ca_asymptotic_of_rh`.
- Ramanujan–Nicolas envelope consequences (standard Lean axioms):
  `PaperLib.Nat.ramanujan_ca_limsup_le_c2_of_rh`,
  `PaperLib.Nat.nicolas_ramanujanT_lower_bound_of_rh`,
  `PaperLib.Nat.strong_ramanujan_eventually_ge_c1_sub_of_rh`,
  `PaperLib.Nat.strong_ramanujan_liminf_ge_c1_of_rh`,
  `PaperLib.Nat.ramanujan_ca_eventually_mem_Icc_of_rh`.
- Oscillation & Wu class-infinitude consequences (standard Lean axioms):
  `PaperLib.Chebyshev.exists_theta_sub_gt_mul_sqrt`,
  `PaperLib.Chebyshev.exists_theta_sub_lt_neg_mul_sqrt`,
  `PaperLib.Nat.exists_caPrimeEntry_isCA3_ge`, `PaperLib.Nat.infinite_isCA3`,
  `PaperLib.Nat.infinite_isCA1_or_isCA2`,
  `PaperLib.Nat.exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3`,
  `PaperLib.Nat.infinite_isCA2`, `PaperLib.Nat.infinite_isCA2_gt_5040`.
- Robin & Wu `RiemannHypothesis` statements (`@[megatheorem_corollary]` on
  `robin_divisor_sum_inequality` equivalences):
  `PaperLib.Nat.forall_gt_5040_robinQuotient_lt_exp_gamma_iff_isCA2`,
  `PaperLib.Nat.riemannHypothesis_iff_robinQuotient_lt`,
  `PaperLib.Nat.riemannHypothesis_iff_ca_robinQuotient_lt`,
  `PaperLib.Nat.riemannHypothesis_iff_eventually_ca_robinQuotient_lt`,
  `PaperLib.Nat.exists_isCA2_robinQuotient_gt_of_not_rh`,
  `PaperLib.Nat.riemannHypothesis_iff_isCA2_robinQuotient_lt`,
  `PaperLib.Nat.riemannHypothesis_of_eventually_isCA2_robinQuotient_lt`,
  `PaperLib.Nat.riemannHypothesis_iff_eventually_isCA2_robinQuotient_lt`.

## References

- J. E. Littlewood (1914), *Sur la distribution des nombres premiers*, C. R. Acad. Sci. Paris 158,
  1869–1872.
- G. H. Hardy and J. E. Littlewood (1916), *Contributions to the theory of the Riemann
  zeta-function and the theory of the distribution of primes*, Acta Math. 41, 119–196,
  DOI `10.1007/bf02422942`.
- L. Alaoglu and P. Erdős (1944), *On highly composite and similar numbers*, Trans. Amer. Math.
  Soc. 56, 448–469, DOI `10.1090/s0002-9947-1944-0011087-2`.
- G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, 187–213, Théorèmes 1–2.
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- O. R. Musin (2020), *Ramanujan's theorem and highest abundant numbers*, Arnold Math. J. 6,
  119–130, Theorem 2.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, Theorem 1.1.
* Dmitry R. Leshchiner, Oleg R. Musin, James Thompson, *CA2 numbers and the Riemann hypothesis:
  a numerical investigation of Ramanujan's inequalities*, arXiv:2610.39120 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Filter Set
open scoped Topology

/-! ### 1. Wu `CA3` Jump Dominance and Base / Sharpness Witnesses (under standard Lean axioms) -/

namespace PaperLib.Nat

open _root_.Nat

/-- **Wu's standard Lean axioms $\mathrm{CA3}$ prime-entry jump dominance**: for every $N \in
  \mathrm{CA3}$
with $q = \mathrm{nextPrime}(P^+(N))$, the canonical prime-entry jump
$M_1(q) = \mathrm{caPrimeEntryJump}(q)$ satisfies $N < M_1(q)$,
$M_1(q) \in \mathrm{CA2} \cup \mathrm{CA3}$, $G(N) < G(M_1(q))$, and $M_1(q) \le K$ for every
colossally abundant $K > N$ with $K \notin \mathrm{CA3}$. -/
theorem caPrimeEntryJump_dominates_of_isCA3 {N : ℕ} (hN : N.IsCA3) :
    let q := nextPrime N.greatestPrimeFactor
    N < caPrimeEntryJump q ∧
      ((caPrimeEntryJump q).IsCA2 ∨ (caPrimeEntryJump q).IsCA3) ∧
      N.robinQuotient < (caPrimeEntryJump q).robinQuotient ∧
      ∀ K : ℕ, K.IsColossallyAbundant → N < K → ¬ K.IsCA3 → caPrimeEntryJump q ≤ K := by
  classical
  obtain ⟨hN_ca, hN2, hq_log⟩ := isCA3_def.mp hN
  set q := nextPrime N.greatestPrimeFactor
  have hq : q.Prime := nextPrime_prime N.greatestPrimeFactor
  have hlt_q : N.greatestPrimeFactor < q := lt_nextPrime N.greatestPrimeFactor
  have hq3 : 3 ≤ q := by
    have hg2 : 2 ≤ N.greatestPrimeFactor := (greatestPrimeFactor_prime hN2).two_le
    omega
  have hN3 : 3 ≤ N := by
    have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hlog1 : 1 < Real.log (N : ℝ) := by linarith [hq_log]
    have hexp_lt : Real.exp 1 < (N : ℝ) :=
      (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (by omega))).mp hlog1
    have h2 : (2 : ℝ) < (N : ℝ) := by linarith [Real.exp_one_gt_d9]
    have h2n : 2 < N := by exact_mod_cast h2
    omega
  have hq_ndvd : ¬ q ∣ N := fun hdvd ↦
    hlt_q.not_ge (le_greatestPrimeFactor_of_mem_primeFactors
      (mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩))
  have hfac0 : N.factorization q = 0 := factorization_eq_zero_of_not_dvd hq_ndvd
  obtain ⟨ε_N, _, hN_at⟩ := isColossallyAbundant_def.mp hN_ca
  set ε₀ := caCriticalParam q 1
  have hε₀_pos : 0 < ε₀ := caCriticalParam_pos hq le_rfl
  have hε₀_le : ε₀ ≤ ε_N := by
    have h := ((isColossallyAbundantAt_iff_factorization hN_at.pos).mp hN_at q hq).2
    rwa [hfac0, zero_add] at h
  set M₀ := caPrimeEntryBase q
  set M₁ := caPrimeEntryJump q
  have hM₀_at : IsColossallyAbundantAt ε₀ M₀ := isColossallyAbundantAt_caPrimeEntryBase hq
  have hM₁_at : IsColossallyAbundantAt ε₀ M₁ := isColossallyAbundantAt_caPrimeEntryJump hq
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₀_pos_r : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀_at.pos
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hratio : Real.exp 1 < (M₁ : ℝ) / (N : ℝ) := by
    rcases eq_or_lt_of_le hε₀_le with heq | hlt
    · have hN_at₀ : IsColossallyAbundantAt ε₀ N := heq ▸ hN_at
      obtain ⟨N₀, hN₀_at, hset⟩ := isColossallyAbundantAt_eq_image_powerset hε₀_pos
      have hM₀_eq_N₀ : M₀ = N₀ := by
        have h1 : M₀ ≤ N₀ := caPrimeEntryBase_le_of_isColossallyAbundantAt hq hN₀_at
        have hM₀_mem : M₀ ∈ {m : ℕ | IsColossallyAbundantAt ε₀ m} := hM₀_at
        rw [hset] at hM₀_mem
        obtain ⟨T₀, hT₀, hT₀_eq⟩ := hM₀_mem
        have hprod_pos : 0 < ∏ p ∈ T₀, p :=
          Finset.prod_pos fun p hp ↦ (hT₀ hp).1.pos
        have h2 : N₀ ≤ M₀ := by
          rw [← hT₀_eq]
          exact Nat.le_mul_of_pos_right N₀ hprod_pos
        omega
      rw [← hM₀_eq_N₀] at hset
      have hN_mem : N ∈ {m : ℕ | IsColossallyAbundantAt ε₀ m} := hN_at₀
      rw [hset] at hN_mem
      obtain ⟨T, hT_sub, hN_eq⟩ := hN_mem
      dsimp only at hN_eq
      have hq_tied : q ∈ caTiedPrimes ε₀ := ⟨hq, 1, le_rfl, rfl⟩
      have hq_not_T : q ∉ T := fun hqT ↦
        hq_ndvd (hN_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqT) M₀)
      have hins_sub : ((insert q T : Finset ℕ) : Set ℕ) ⊆ caTiedPrimes ε₀ := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpT
        · exact hq_tied
        · exact hT_sub hpT
      have hcard_le : (insert q T).card ≤ 2 := by
        have hnc := Set.ncard_le_ncard hins_sub (caTiedPrimes_finite hε₀_pos)
        rw [Set.ncard_coe_finset] at hnc
        exact hnc.trans (ncard_caTiedPrimes_le_two ε₀)
      rw [Finset.card_insert_of_notMem hq_not_T] at hcard_le
      have hT_cases : T.card = 0 ∨ T.card = 1 := by omega
      rcases hT_cases with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty, mul_one] at hN_eq
        have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        have hdiv : (M₁ : ℝ) / (N : ℝ) = (q : ℝ) := by
          rw [← hN_eq]
          simp only [M₁, M₀, caPrimeEntryJump_def, Nat.cast_mul]
          exact mul_div_cancel_right₀ (q : ℝ) hM₀_pos_r.ne'
        rw [hdiv]
        exact he_lt3.trans_le hq_r
      · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [Finset.prod_singleton] at hN_eq
        have hr_tied : r ∈ caTiedPrimes ε₀ := hT_sub (Finset.mem_singleton_self r)
        have hr : r.Prime := hr_tied.1
        have hr_dvd_N : r ∣ N := ⟨M₀, by linarith⟩
        have hr_lt_q : r < q :=
          (le_greatestPrimeFactor_of_mem_primeFactors
            (mem_primeFactors.mpr ⟨hr, hr_dvd_N, by omega⟩)).trans_lt hlt_q
        have h3r : 3 * r < q := three_mul_lt_of_mem_caTiedPrimes_one hq hr hr_lt_q hr_tied
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
        have h3r_r : (3 : ℝ) < (q : ℝ) / (r : ℝ) := by
          rw [lt_div_iff₀ hr_pos]
          exact_mod_cast h3r
        have hdiv : (M₁ : ℝ) / (N : ℝ) = (q : ℝ) / (r : ℝ) := by
          rw [show M₁ = q * M₀ from caPrimeEntryJump_def q, ← hN_eq, Nat.cast_mul, Nat.cast_mul]
          field_simp [hM₀_pos_r.ne', hr_pos.ne']
        rw [hdiv]
        exact he_lt3.trans h3r_r
    · have hN_le_M₀ : N ≤ M₀ := le_of_isColossallyAbundantAt_lt hlt hM₀_at hN_at
      have hN_le_r : (N : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hN_le_M₀
      have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hge_q : (q : ℝ) ≤ (M₁ : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos_r]
        simp only [M₁, caPrimeEntryJump_def, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hN_le_r (by positivity)
      exact he_lt3.trans_le (hq_r.trans hge_q)
  have hN_lt_M₁ : N < M₁ := by
    have h1 : (1 : ℝ) < (M₁ : ℝ) / (N : ℝ) := by linarith [Real.exp_one_gt_d9]
    have hlt_r : (N : ℝ) < (M₁ : ℝ) := by rwa [one_lt_div hN_pos_r] at h1
    exact_mod_cast hlt_r
  have hG_lt : N.robinQuotient < M₁.robinQuotient :=
    robinQuotient_lt_of_caScore_le_of_ratio_gt_exp_one hN3 hM₁_at.pos hq hq_log le_rfl
      (hM₁_at.le_caScore (by omega)) hratio
  have hM₁_23 : M₁.IsCA2 ∨ M₁.IsCA3 := by
    have hlog_lt : Real.log (N : ℝ) < Real.log (M₁ : ℝ) :=
      Real.log_lt_log hN_pos_r (by exact_mod_cast hN_lt_M₁)
    have hgpf_M₁ : M₁.greatestPrimeFactor = q := greatestPrimeFactor_caPrimeEntryJump hq
    rcases isCA1_or_isCA2_or_isCA3 (isColossallyAbundant_caPrimeEntryJump hq) (by omega) with
      h1 | h23
    · exfalso
      have hle := h1.2.2
      rw [hgpf_M₁] at hle
      linarith
    · exact h23
  refine ⟨hN_lt_M₁, hM₁_23, hG_lt, fun K hK hNK hK_not_ca3 ↦ ?_⟩
  have hPK_gt : N.greatestPrimeFactor < K.greatestPrimeFactor := by
    by_contra! hle_gpf
    have hnext_le : (nextPrime K.greatestPrimeFactor : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast nextPrime_mono hle_gpf
    have hlog_lt : Real.log (N : ℝ) < Real.log (K : ℝ) :=
      Real.log_lt_log hN_pos_r (by exact_mod_cast hNK)
    exact hK_not_ca3 ⟨hK, by omega, hnext_le.trans (hq_log.trans hlog_lt.le)⟩
  have hq_le_PK : q ≤ K.greatestPrimeFactor :=
    nextPrime_le_of_prime_gt (greatestPrimeFactor_prime (by omega)) hPK_gt
  have hq_dvd_K : q ∣ K :=
    dvd_of_mem_primeFactors
      (mem_primeFactors_of_prime_le_greatestPrimeFactor hK (by omega) hq hq_le_PK)
  exact caPrimeEntryJump_le_of_ca_dvd hq hK hq_dvd_K

end PaperLib.Nat

namespace PaperLib.Chebyshev

/-- **Positivity-threshold witness (under standard Lean axioms)**: at $x = 2$, the iterated
  logarithm
`Real.log (Real.log (Real.log 2))` is nonpositive (since $e^{-1} < \log 2 < 1$ implies
$|\log\log 2| < 1$), demonstrating why Littlewood's oscillation theorem requires a guard such as
$x \ge 27 > e^e$ to make $\log\log\log x > 0$. -/
theorem log_iterated_two_nonpos : Real.log (Real.log (Real.log 2)) ≤ 0 := by
  have hexp_inv : Real.exp (-1) < Real.log 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 1) two_pos).mpr (by linarith [Real.exp_one_gt_d9])
    linarith [Real.log_two_gt_d9]
  have hll_gt : -1 < Real.log (Real.log 2) := by
    have h := Real.log_lt_log (Real.exp_pos (-1)) hexp_inv
    rwa [Real.log_exp] at h
  have hll_lt : Real.log (Real.log 2) < 0 :=
    Real.log_neg (Real.log_pos one_lt_two) (by linarith [Real.log_two_lt_d9])
  rw [← neg_neg (Real.log (Real.log 2)), Real.log_neg_eq_log]
  exact (Real.log_neg (by linarith) (by linarith)).le

/-- **Oscillation-scale sharpness (under standard Lean axioms)**: Chebyshev's linear upper bound
  $\theta(x) \le
(\log 4) x$ rules out quadratic growth $\theta(x) \ge x^2$ for arbitrarily large $x \ge 27$. -/
theorem not_forall_exists_sq_le_theta :
    ¬ ∀ X₀ : ℝ, ∃ x : ℝ, max X₀ 27 ≤ x ∧ x ^ 2 ≤ _root_.Chebyshev.theta x := by
  intro h
  obtain ⟨x, hx_ge, hx_sq⟩ := h (Real.log 4 + 1)
  have hx1 : Real.log 4 + 1 ≤ x := (le_max_left _ _).trans hx_ge
  have hx27 : (27 : ℝ) ≤ x := (le_max_right _ _).trans hx_ge
  have hcheb : _root_.Chebyshev.theta x ≤ Real.log 4 * x :=
    _root_.Chebyshev.theta_le_log4_mul_x (by linarith)
  nlinarith

end PaperLib.Chebyshev

namespace PaperLib.Nat

open _root_.Nat

/-- **Unconditional Robin inequality on primes $p \ge 29$ (under standard Lean axioms)**: every
  prime $p \ge 29$
satisfies $G(p) < e^{\gamma}$ unconditionally under standard Lean axioms (since $p \ge 29 > 27 > e^3
> e^e$ gives
$\log\log p > 1$ while $I(p) = 1 + 1 / p \le 30 / 29 < 1.78 < e^{\gamma}$). -/
theorem robinQuotient_prime_lt_exp_gamma {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) :
    p.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hp_r : (29 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp29
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp3_lt : Real.exp 3 < (p : ℝ) := by
    have hpow : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he_lt3 (Real.exp_pos 1).le (by decide)
    have hexp3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_natCast_mul]; norm_num
    linarith
  have hlogp_gt3 : 3 < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mpr hexp3_lt
  have hllp_gt1 : 1 < Real.log (Real.log (p : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (he_lt3.trans hlogp_gt3)
  have hIp : (p.abundancyIndex : ℝ) = 1 + 1 / (p : ℝ) := by
    simpa [Finset.sum_range_succ] using hp.cast_abundancyIndex_pow_eq_geom_sum_real 1
  have hIp_le : (p.abundancyIndex : ℝ) ≤ 30 / 29 := by
    rw [hIp]
    have hinv : 1 / (p : ℝ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp_r
    linarith
  rw [robinQuotient_def, div_lt_iff₀ (by linarith)]
  nlinarith [Real.exp_eulerMascheroniConstant_gt]

/-- **Threshold sharpness for Robin's inequality (under standard Lean axioms)**: replacing the
strict threshold $5040 < n$ in `PaperLib.Nat.robin_divisor_sum_inequality` by $5040 \le n$ is
false unconditionally at $n = 5040$. -/
theorem not_forall_ge_5040_robinQuotient_lt_exp_gamma :
    ¬ ∀ n : ℕ, 5040 ≤ n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  intro h
  exact (h 5040 le_rfl).not_gt exp_eulerMascheroniConstant_lt_robinQuotient_5040

/-- **Eventual-threshold sharpness for Nicolas's lower bound (under standard Lean axioms)**: at $n =
  5040$,
$T(5040) < 0$ unconditionally, whereas under `RiemannHypothesis` the comparison function satisfies
$R(\log\log 5040) \ge c_1 > 0$, showing that eventual quantification in `Filter.atTop` cannot be
replaced by $C_0 = 0$ at $n = 5040$. -/
theorem ramanujanT_5040_lt_zero : (5040 : ℕ).ramanujanT < 0 := by
  rw [ramanujanT_eq_exp_sub_robinQuotient_mul (by decide), Nat.cast_ofNat]
  have hneg : Real.exp Real.eulerMascheroniConstant - (5040 : ℕ).robinQuotient < 0 :=
    sub_neg.mpr exp_eulerMascheroniConstant_lt_robinQuotient_5040
  have hlog1 : 1 < Real.log (5040 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have hll_pos : 0 < Real.log (Real.log (5040 : ℝ)) := Real.log_pos hlog1
  have hsq_pos : 0 < Real.sqrt (Real.log (5040 : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hll_pos) hsq_pos

/-- **Hypothesis sharpness (under standard Lean axioms) for Ramanujan's upper envelope**: dropping
  the hypothesis
`n.IsColossallyAbundant` from `PaperLib.Nat.ramanujan_ca_limsup_le_c2_of_rh` is false
unconditionally, since arbitrarily large primes $p$ satisfy $I(p) \le 2$ while
$(e^{\gamma} \log\log p - 2) \sqrt{\log p} \to +\infty$. -/
theorem not_eventually_ramanujanT_le_c2_add_one :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, n.ramanujanT ≤ Complex.ramanujanC2 + 1 := by
  intro hev
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  set B : ℕ := max N₀ (⌈Real.exp (Real.exp 4)⌉₊ + 3)
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes B
  have hp_le := hN₀ p ((le_max_left _ _).trans hBp)
  have hp_gt_exp : Real.exp (Real.exp 4) < (p : ℝ) := by
    have h1 : Real.exp (Real.exp 4) ≤ (⌈Real.exp (Real.exp 4)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp 4)⌉₊ : ℝ) + 3 ≤ (p : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hBp
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := (Real.exp_pos _).trans hp_gt_exp
  have hlogp_gt : Real.exp 4 < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mpr hp_gt_exp
  have hllp_gt : 4 < Real.log (Real.log (p : ℝ)) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos 4).trans hlogp_gt)).mpr hlogp_gt
  have hIp : (p.abundancyIndex : ℝ) = 1 + 1 / (p : ℝ) := by
    simpa [Finset.sum_range_succ] using hp.cast_abundancyIndex_pow_eq_geom_sum_real 1
  have hIp_le2 : (p.abundancyIndex : ℝ) ≤ 2 := by
    rw [hIp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
    linarith
  have hdiff_gt : 4 < p.robinDiff := by
    rw [robinDiff_def]
    nlinarith [Real.exp_eulerMascheroniConstant_gt]
  have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (p : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlogp_ge1
  have hT_gt4 : 4 < p.ramanujanT := by
    rw [ramanujanT_def]
    nlinarith
  linarith [Complex.ramanujanC2_lt]

end PaperLib.Nat

/-! ### 2. Canonical Missing-Pillar Megatheorem and Explicit-Formula Reductions -/

namespace PaperLib.Chebyshev

/-- **Littlewood's Chebyshev oscillation theorem**: there exists a constant $c > 0$ such that for
every threshold $X_0 \in \mathbb{R}$, Chebyshev's function $\theta(x) = \sum_{p \le x} \log p$
satisfies both $\theta(x_1) - x_1 > c \sqrt{x_1} \log\log\log x_1$ and
$\theta(x_2) - x_2 < -c \sqrt{x_2} \log\log\log x_2$ at points $x_1, x_2 \ge \max(X_0, 27)$.

Proved from `PaperLib.LSeries.chebyshev_psi1_explicit_formula` in
`PaperLib.NumberTheory.ArithmeticFunction.LittlewoodOscillation`.

References:
- J. E. Littlewood (1914), *Sur la distribution des nombres premiers*, C. R. Acad. Sci. Paris 158,
  1869–1872.
- G. H. Hardy and J. E. Littlewood (1916), *Contributions to the theory of the Riemann
  zeta-function and the theory of the distribution of primes*, Acta Math. 41, 119–196. -/
theorem littlewood_theta_oscillation :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℝ,
      (∃ x₁ : ℝ, max X₀ 27 ≤ x₁ ∧
        c * Real.sqrt x₁ * Real.log (Real.log (Real.log x₁)) <
          _root_.Chebyshev.theta x₁ - x₁) ∧
      (∃ x₂ : ℝ, max X₀ 27 ≤ x₂ ∧
        _root_.Chebyshev.theta x₂ - x₂ <
          -(c * Real.sqrt x₂ * Real.log (Real.log (Real.log x₂)))) :=
  PaperLib.ArithmeticFunction.littlewood_theta_oscillation

end PaperLib.Chebyshev

namespace PaperLib.Nat

open _root_.Nat

/-- **Robin's conditional divisor-sum inequality**: under `RiemannHypothesis`, every integer
$n > 5040$ satisfies $G(n) = \sigma_1(n) / (n \log\log n) < e^{\gamma}$.

Justification: proving Robin's inequality directly under `RiemannHypothesis` requires both
Schoenfeld-type explicit Chebyshev bounds with effective numerical constants (>5,000 LOC of
absent explicit-formula and contour-integration infrastructure) and certified numerical
verification across colossally abundant numbers up to the asymptotic threshold.

Reference:
- G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, 187–213, Théorème 1. -/
megatheorem robin_divisor_sum_inequality (hRH : RiemannHypothesis) {n : ℕ} (hn : 5040 < n) :
    n.robinQuotient < Real.exp Real.eulerMascheroniConstant

/-- **Robin's oscillation theorem under `¬ RiemannHypothesis`**: if
`RiemannHypothesis` fails, then for every threshold $M \in \mathbb{N}$ there exists a colossally
abundant number $n \ge M$ satisfying $e^{\gamma} < G(n)$.

Proved unconditionally under standard Lean axioms in
`PaperLib.NumberTheory.ArithmeticFunction.RobinOscillation`.

Reference:
- G. Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, 187–213, Théorème 2. -/
theorem exists_ca_robinQuotient_gt_of_not_rh (hNRH : ¬ RiemannHypothesis) (M : ℕ) :
    ∃ n : ℕ, n.IsColossallyAbundant ∧ M ≤ n ∧
      Real.exp Real.eulerMascheroniConstant < n.robinQuotient :=
  PaperLib.ArithmeticFunction.exists_ca_robinQuotient_gt_of_not_rh hNRH M

end PaperLib.Nat

namespace PaperLib.ColossallyAbundant

/-- **Ramanujan's conditional asymptotic formula on colossally abundant numbers**: under
`RiemannHypothesis`, there exists a constant $C_0 \ge 0$ such that all sufficiently large
colossally abundant numbers $n$ satisfy
$$|T(n) - R(\log\log n)| \le \frac{C_0}{\log\log n},$$
where $T(n) = (e^{\gamma} \log\log n - \sigma_1(n)/n)\sqrt{\log n}$ is Ramanujan's normalized
divisor-sum quantity and
$R(u) = e^{\gamma}(2(\sqrt{2} - 1) - \sum_{k=0}^{\infty} 2\cos(t_k u) / (1/4 + t_k^2))$
is the oscillatory zeta-zero comparison function.

Proved from `PaperLib.LSeries.chebyshev_psi1_explicit_formula` in
`PaperLib.NumberTheory.ArithmeticFunction.RamanujanAsymptotic`.

References:
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- O. R. Musin (2020), *Ramanujan's theorem and highest abundant numbers*, Arnold Math. J. 6,
  119–130, Theorem 2.
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, Theorem 1.1. -/
theorem ramanujan_ca_asymptotic_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      n.IsColossallyAbundant →
        |n.ramanujanT - Complex.ramanujanOscR (Real.log (Real.log (n : ℝ)))| ≤
          C₀ / Real.log (Real.log (n : ℝ)) :=
  PaperLib.ArithmeticFunction.ramanujan_ca_asymptotic_of_rh hRH

/-- **Hypothesis sharpness (under standard Lean axioms)** for `ramanujan_ca_asymptotic_of_rh`:
dropping `n.IsColossallyAbundant` makes the two-sided asymptotic false unconditionally (even
without assuming `RiemannHypothesis`), because `Complex.ramanujanOscR` is globally bounded while
primes satisfy $T(p) \to +\infty$. -/
private lemma not_ramanujan_asymptotic_without_ca :
    ¬ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n : ℕ in Filter.atTop,
        |n.ramanujanT - Complex.ramanujanOscR (Real.log (Real.log (n : ℝ)))| ≤
          C₀ / Real.log (Real.log (n : ℝ)) := by
  rintro ⟨C₀, hC₀, hev⟩
  have hsum_pos :
      Summable (fun k : ℕ ↦ 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)) := by
    simpa [div_eq_mul_inv] using
      Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.mul_left 2
  set S : ℝ := ∑' k : ℕ, 2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)
  set B : ℝ := Real.exp Real.eulerMascheroniConstant * (2 * (Real.sqrt 2 - 1) + S)
  have hR_le : ∀ u : ℝ, Complex.ramanujanOscR u ≤ B := by
    intro u
    rw [Complex.ramanujanOscR_def]
    have habs : |Complex.zetaZeroOscSum u| ≤ S := by
      have hle_norm :
          ‖∑' k : ℕ, Complex.zetaZeroOscTerm u k‖ ≤
            ∑' k : ℕ, ‖Complex.zetaZeroOscTerm u k‖ :=
        norm_tsum_le_tsum_norm (Complex.summable_zetaZeroOscTerm u).norm
      have hterm : ∀ k : ℕ, ‖Complex.zetaZeroOscTerm u k‖ ≤
          2 / (1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2) := by
        intro k
        rw [Real.norm_eq_abs, Complex.zetaZeroOscTerm_def, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : 0 < 1 / 4 + (Complex.zetaZeroPosOrd k) ^ 2)]
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.abs_cos_le_one (Complex.zetaZeroPosOrd k * u)])
          (by positivity)
      have htsum := (Complex.summable_zetaZeroOscTerm u).norm.tsum_le_tsum hterm hsum_pos
      rw [Complex.zetaZeroOscSum_def, ← Real.norm_eq_abs]
      exact hle_norm.trans htsum
    have hneg : -Complex.zetaZeroOscSum u ≤ S := by linarith [(abs_le.mp habs).1]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  set M : ℝ := max 4 (B + C₀ + 2)
  set K : ℕ := max N₀ (⌈Real.exp (Real.exp M)⌉₊ + 3)
  obtain ⟨p, hKp, hp⟩ := Nat.exists_infinite_primes K
  have hp_ge_N₀ : N₀ ≤ p := (le_max_left _ _).trans hKp
  have hp_bound := hN₀ p hp_ge_N₀
  have hp_gt_exp : Real.exp (Real.exp M) < (p : ℝ) := by
    have h1 : Real.exp (Real.exp M) ≤ (⌈Real.exp (Real.exp M)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp M)⌉₊ : ℝ) + 3 ≤ (p : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hKp
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := (Real.exp_pos _).trans hp_gt_exp
  have hlogp_gt : Real.exp M < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mpr hp_gt_exp
  have hllp_gt : M < Real.log (Real.log (p : ℝ)) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos M).trans hlogp_gt)).mpr hlogp_gt
  have hllp_gt4 : 4 < Real.log (Real.log (p : ℝ)) := (le_max_left 4 _).trans_lt hllp_gt
  have hIp : (p.abundancyIndex : ℝ) = 1 + 1 / (p : ℝ) := by
    simpa [Finset.sum_range_succ] using hp.cast_abundancyIndex_pow_eq_geom_sum_real 1
  have hIp_le2 : (p.abundancyIndex : ℝ) ≤ 2 := by
    rw [hIp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
    linarith
  have hdiff_gt : M < p.robinDiff := by
    rw [Nat.robinDiff_def]
    have hM4 : 4 ≤ M := le_max_left 4 _
    nlinarith [Real.exp_eulerMascheroniConstant_gt]
  have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
    have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left 4 _)
    linarith [Real.add_one_le_exp M]
  have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (p : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlogp_ge1
  have hT_gt : M < p.ramanujanT := by
    rw [Nat.ramanujanT_def]
    have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left 4 _)
    nlinarith
  have hdiv_le : C₀ / Real.log (Real.log (p : ℝ)) ≤ C₀ :=
    div_le_self hC₀ (by linarith)
  have hT_le : p.ramanujanT ≤ B + C₀ := by
    have h1 := (abs_le.mp hp_bound).2
    have h2 := hR_le (Real.log (Real.log (p : ℝ)))
    linarith
  have hM_ge : B + C₀ + 2 ≤ M := le_max_right 4 _
  linarith

end PaperLib.ColossallyAbundant

namespace PaperLib.Nat

open _root_.Nat

/-- **Ramanujan–Musin conditional upper envelope on colossally abundant numbers**: under
`RiemannHypothesis`, for every $\varepsilon > 0$, all sufficiently large colossally abundant
numbers $n$ satisfy $T(n) \le c_2 + \varepsilon$.

Derived from `PaperLib.ColossallyAbundant.ramanujan_ca_asymptotic_of_rh` and
`Complex.ramanujanOscR_le_ramanujanC2_of_rh`.

References:
- S. Ramanujan, annotated by J.-L. Nicolas and G. Robin (1997), *Highly composite numbers*,
  The Ramanujan Journal 1 (2), 119–153, §71, DOI `10.1023/a:1009764017495`.
- O. R. Musin (2020), *Ramanujan's theorem and highest abundant numbers*, Arnold Math. J. 6,
  119–130, Theorem 2. -/
theorem ramanujan_ca_limsup_le_c2_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, n.IsColossallyAbundant → n.ramanujanT ≤ Complex.ramanujanC2 + ε := by
  obtain ⟨C₀, _, hev⟩ := PaperLib.ColossallyAbundant.ramanujan_ca_asymptotic_of_rh hRH
  set A := max 1 (C₀ / ε)
  set N₁ : ℕ := ⌈Real.exp (Real.exp A)⌉₊ + 3
  filter_upwards [hev, Filter.eventually_ge_atTop N₁] with n hn_asymp hn_ge hca
  have hn_gt_exp : Real.exp (Real.exp A) < (n : ℝ) := by
    have h1 : Real.exp (Real.exp A) ≤ (⌈Real.exp (Real.exp A)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp A)⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn_gt_exp
  have hlogn_gt : Real.exp A < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hn_gt_exp
  have hlln_gt : A < Real.log (Real.log (n : ℝ)) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos A).trans hlogn_gt)).mpr hlogn_gt
  have hlln_gt1 : 1 < Real.log (Real.log (n : ℝ)) := (le_max_left 1 _).trans_lt hlln_gt
  have hdiv_lt : C₀ / Real.log (Real.log (n : ℝ)) < ε := by
    have h1 : C₀ / ε < Real.log (Real.log (n : ℝ)) := (le_max_right 1 _).trans_lt hlln_gt
    have h2 : C₀ < ε * Real.log (Real.log (n : ℝ)) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    exact (div_lt_iff₀ (by linarith)).mpr h2
  have hR_le := Complex.ramanujanOscR_le_ramanujanC2_of_rh hRH (Real.log (Real.log (n : ℝ)))
  have hT_le := (abs_le.mp (hn_asymp hca)).2
  linarith

/-- **Nicolas's conditional lower bound for Ramanujan's normalized quantity**: under
`RiemannHypothesis`, there exists a constant $C_0 \ge 0$ such that
$R(\log\log n) - C_0 / \log\log n \le T(n)$ holds for all sufficiently large integers $n$.

Derived from `PaperLib.ColossallyAbundant.ramanujan_ca_asymptotic_of_rh` via
`PaperLib.ArithmeticFunction.eventually_ramanujanT_ge_sub_of_ca_asymptotic`.

Reference:
- J.-L. Nicolas (2022), *The sum of divisors function and the Riemann hypothesis*, The Ramanujan
  Journal 58 (4), 1113–1157, Theorem 1.1. -/
theorem nicolas_ramanujanT_lower_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      Complex.ramanujanOscR (Real.log (Real.log (n : ℝ))) -
        C₀ / Real.log (Real.log (n : ℝ)) ≤ n.ramanujanT := by
  obtain ⟨C₀, hC₀, hev_ca⟩ := PaperLib.ColossallyAbundant.ramanujan_ca_asymptotic_of_rh hRH
  exact ⟨2 * C₀ + 2, by linarith,
    PaperLib.ArithmeticFunction.eventually_ramanujanT_ge_sub_of_ca_asymptotic
      (Complex.ramanujanC1_le_ramanujanOscR_of_rh hRH)
      (Complex.ramanujanOscR_le_ramanujanC2_of_rh hRH) hC₀ hev_ca⟩

end PaperLib.Nat

/-! ### 3. Proved `@[megatheorem_corollary]` Consequences -/

namespace PaperLib.Chebyshev

private lemma le_log_iterated_of_exp_iterated_le {B x : ℝ}
    (hx : Real.exp (Real.exp (Real.exp B)) ≤ x) :
    B ≤ Real.log (Real.log (Real.log x)) := by
  have h1 : Real.exp (Real.exp B) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have h2 : Real.exp B ≤ Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2

/-- Arbitrary-amplitude positive $\sqrt{x}$ oscillation of Chebyshev's $\theta(x) - x$: for every
$K \in \mathbb{R}$ and $X_0 \in \mathbb{R}$, there exists $x \ge \max(X_0, 27)$ with
$K \sqrt{x} < \theta(x) - x$. -/
theorem exists_theta_sub_gt_mul_sqrt (K : ℝ) (X₀ : ℝ) :
    ∃ x : ℝ, max X₀ 27 ≤ x ∧ K * Real.sqrt x < _root_.Chebyshev.theta x - x := by
  obtain ⟨c, hc, hosc⟩ := littlewood_theta_oscillation
  set B := max 1 ((|K| + 1) / c)
  set X₁ := max X₀ (Real.exp (Real.exp (Real.exp B)))
  obtain ⟨x, hx_ge, hx_gt⟩ := (hosc X₁).1
  have hx_X₀ : max X₀ 27 ≤ x :=
    (max_le_max_right 27 (le_max_left X₀ _)).trans hx_ge
  have hx27 : (27 : ℝ) ≤ x := (le_max_right _ _).trans hx_ge
  have hx_exp : Real.exp (Real.exp (Real.exp B)) ≤ x :=
    ((le_max_right X₀ _).trans (le_max_left _ 27)).trans hx_ge
  have hB_le : B ≤ Real.log (Real.log (Real.log x)) :=
    le_log_iterated_of_exp_iterated_le hx_exp
  have hK_lt : K < c * Real.log (Real.log (Real.log x)) := by
    have hdiv : (|K| + 1) / c ≤ Real.log (Real.log (Real.log x)) :=
      (le_max_right 1 _).trans hB_le
    have hmul : |K| + 1 ≤ c * Real.log (Real.log (Real.log x)) := by
      have := mul_le_mul_of_nonneg_left hdiv hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith [le_abs_self K]
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  refine ⟨x, hx_X₀, ?_⟩
  have hmul_sq := mul_lt_mul_of_pos_right hK_lt hsq_pos
  linarith

/-- Arbitrary-amplitude negative $\sqrt{x}$ oscillation of Chebyshev's $\theta(x) - x$: for every
$K \in \mathbb{R}$ and $X_0 \in \mathbb{R}$, there exists $x \ge \max(X_0, 27)$ with
$\theta(x) - x < -K \sqrt{x}$. -/
theorem exists_theta_sub_lt_neg_mul_sqrt (K : ℝ) (X₀ : ℝ) :
    ∃ x : ℝ, max X₀ 27 ≤ x ∧ _root_.Chebyshev.theta x - x < -(K * Real.sqrt x) := by
  obtain ⟨c, hc, hosc⟩ := littlewood_theta_oscillation
  set B := max 1 ((|K| + 1) / c)
  set X₁ := max X₀ (Real.exp (Real.exp (Real.exp B)))
  obtain ⟨x, hx_ge, hx_lt⟩ := (hosc X₁).2
  have hx_X₀ : max X₀ 27 ≤ x :=
    (max_le_max_right 27 (le_max_left X₀ _)).trans hx_ge
  have hx27 : (27 : ℝ) ≤ x := (le_max_right _ _).trans hx_ge
  have hx_exp : Real.exp (Real.exp (Real.exp B)) ≤ x :=
    ((le_max_right X₀ _).trans (le_max_left _ 27)).trans hx_ge
  have hB_le : B ≤ Real.log (Real.log (Real.log x)) :=
    le_log_iterated_of_exp_iterated_le hx_exp
  have hK_lt : K < c * Real.log (Real.log (Real.log x)) := by
    have hdiv : (|K| + 1) / c ≤ Real.log (Real.log (Real.log x)) :=
      (le_max_right 1 _).trans hB_le
    have hmul : |K| + 1 ≤ c * Real.log (Real.log (Real.log x)) := by
      have := mul_le_mul_of_nonneg_left hdiv hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith [le_abs_self K]
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  refine ⟨x, hx_X₀, ?_⟩
  have hmul_sq := mul_lt_mul_of_pos_right hK_lt hsq_pos
  linarith

end PaperLib.Chebyshev

namespace PaperLib.Nat

open _root_.Nat

private lemma two_mul_log_lt_sqrt_of_ge {x : ℝ} (hx : 6561 ≤ x) :
    2 * Real.log x < Real.sqrt x := by
  set u := Real.sqrt x
  set v := Real.sqrt u
  have hu_ge : 81 ≤ u := by
    have h81 : Real.sqrt 6561 = 81 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [← h81]
    exact Real.sqrt_le_sqrt hx
  have hv_ge : 9 ≤ v := by
    have h9 : Real.sqrt 81 = 9 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [← h9]
    exact Real.sqrt_le_sqrt hu_ge
  have hv_pos : 0 < v := by linarith
  have hv_sq : v ^ 2 = u := Real.sq_sqrt (by linarith)
  have hu_sq : u ^ 2 = x := Real.sq_sqrt (by linarith)
  have hx_pow : x = v ^ 4 := by rw [← hu_sq, ← hv_sq]; ring
  have hlogx : Real.log x = 4 * Real.log v := by
    rw [hx_pow, Real.log_pow]; norm_num
  have hlogv : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
  rw [hlogx]
  nlinarith

/-- Arbitrarily large prime-entry pairs in $\mathrm{CA3}$: for every $M \in \mathbb{N}$, there
exists a prime $q \ge 3$ such that $M \le M_0(q)$ and both $M_0(q) = \mathrm{caPrimeEntryBase}(q)$
and $M_1(q) = \mathrm{caPrimeEntryJump}(q)$ belong to $\mathrm{CA3}$. -/
theorem exists_caPrimeEntry_isCA3_ge (M : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ M ≤ caPrimeEntryBase q ∧
      (caPrimeEntryBase q).IsCA3 ∧ (caPrimeEntryJump q).IsCA3 := by
  classical
  set X₀ := max (6561 : ℝ) (Real.log ((M : ℝ) + 1))
  obtain ⟨x, hx_ge, hx_osc⟩ := PaperLib.Chebyshev.exists_theta_sub_gt_mul_sqrt 1 X₀
  have hx6561 : 6561 ≤ x := ((le_max_left _ _).trans (le_max_left X₀ 27)).trans hx_ge
  have hx_logM : Real.log ((M : ℝ) + 1) ≤ x :=
    ((le_max_right _ _).trans (le_max_left X₀ 27)).trans hx_ge
  have h2log_lt : 2 * Real.log x < Real.sqrt x := two_mul_log_lt_sqrt_of_ge hx6561
  set n := ⌊x⌋₊
  have hn6561 : 6561 ≤ n := Nat.le_floor hx6561
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h7_mem : 7 ∈ primesLE n := mem_primesLE.mpr ⟨by omega, by decide⟩
  set q' := (primesLE n).max' ⟨7, h7_mem⟩
  have hq'_mem : q' ∈ primesLE n := Finset.max'_mem _ _
  have hq'_pr : q'.Prime := (mem_primesLE.mp hq'_mem).2
  have hq'_le_n : q' ≤ n := (mem_primesLE.mp hq'_mem).1
  have h7_le_q' : 7 ≤ q' := Finset.le_max' _ 7 h7_mem
  set S := (primesLE n).erase q'
  have h5_mem_S : 5 ∈ S :=
    Finset.mem_erase.mpr ⟨by omega, mem_primesLE.mpr ⟨by omega, Nat.prime_five⟩⟩
  set q := S.max' ⟨5, h5_mem_S⟩
  have hq_mem_S : q ∈ S := Finset.max'_mem _ _
  have hq_ne_q' : q ≠ q' := (Finset.mem_erase.mp hq_mem_S).1
  have hq_mem_n : q ∈ primesLE n := (Finset.mem_erase.mp hq_mem_S).2
  have hq_pr : q.Prime := (mem_primesLE.mp hq_mem_n).2
  have h5_le_q : 5 ≤ q := Finset.le_max' _ 5 h5_mem_S
  have hq_lt_q' : q < q' := lt_of_le_of_ne (Finset.le_max' _ q hq_mem_n) hq_ne_q'
  have hnext_q : nextPrime q = q' := by
    rw [nextPrime_eq_iff]
    refine ⟨hq'_pr, hq_lt_q', fun r hqr hrq' hr_pr ↦ ?_⟩
    have hr_S : r ∈ S := Finset.mem_erase.mpr ⟨hrq'.ne, mem_primesLE.mpr ⟨by omega, hr_pr⟩⟩
    exact (Finset.le_max' S r hr_S).not_gt hqr
  have hS_eq : S = primesLE q := by
    ext p
    simp only [S, Finset.mem_erase, mem_primesLE]
    constructor
    · rintro ⟨hne, hpn, hp_pr⟩
      exact ⟨Finset.le_max' S p (Finset.mem_erase.mpr ⟨hne, mem_primesLE.mpr ⟨hpn, hp_pr⟩⟩),
        hp_pr⟩
    · rintro ⟨hpq, hp_pr⟩
      exact ⟨by omega, by omega, hp_pr⟩
  have htheta_eq : _root_.Chebyshev.theta x =
      _root_.Chebyshev.theta (q : ℝ) + Real.log (q' : ℝ) := by
    rw [_root_.Chebyshev.theta_eq_theta_coe_floor x,
      _root_.Chebyshev.theta_eq_sum_primesLE_log n,
      ← Finset.add_sum_erase _ _ hq'_mem]
    change Real.log (q' : ℝ) + ∑ p ∈ S, Real.log (p : ℝ) = _
    rw [hS_eq, ← _root_.Chebyshev.theta_eq_sum_primesLE_log q]
    ring
  have hq'_le_x : (q' : ℝ) ≤ x := (Nat.cast_le.mpr hq'_le_n).trans hn_le_x
  have hq_le_x : (q : ℝ) ≤ x := (Nat.cast_le.mpr (hq_lt_q'.le.trans hq'_le_n)).trans hn_le_x
  have hlog_q'_le : Real.log (q' : ℝ) ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr hq'_pr.pos) hq'_le_x
  have hlog_q_le : Real.log (q : ℝ) ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) hq_le_x
  have hbase_sand := theta_sub_log_le_log_caPrimeEntryBase hq_pr
  have hx_lt_logBase : x < Real.log (caPrimeEntryBase q : ℝ) := by
    linarith
  have hM₀_ge2 : 2 ≤ caPrimeEntryBase q := two_le_caPrimeEntryBase hq_pr (by omega)
  have hM_le : M ≤ caPrimeEntryBase q := by
    have hlt_r : ((M + 1 : ℕ) : ℝ) < (caPrimeEntryBase q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (Real.log_lt_log_iff (by positivity) (Nat.cast_pos.mpr (by omega))).mp
        (hx_logM.trans_lt hx_lt_logBase)
    have hlt_n : M + 1 < caPrimeEntryBase q := by exact_mod_cast hlt_r
    omega
  have hBase_ca3 : (caPrimeEntryBase q).IsCA3 := by
    refine ⟨isColossallyAbundant_caPrimeEntryBase hq_pr, hM₀_ge2, ?_⟩
    have hgpf_lt : (caPrimeEntryBase q).greatestPrimeFactor < q :=
      greatestPrimeFactor_caPrimeEntryBase_lt hq_pr (by omega)
    have hnext_le : nextPrime (caPrimeEntryBase q).greatestPrimeFactor ≤ q' :=
      (nextPrime_le_of_prime_gt hq_pr hgpf_lt).trans hq_lt_q'.le
    have hnext_le_r : (nextPrime (caPrimeEntryBase q).greatestPrimeFactor : ℝ) ≤ (q' : ℝ) := by
      exact_mod_cast hnext_le
    exact (hnext_le_r.trans hq'_le_x).trans hx_lt_logBase.le
  have hJump_ca3 : (caPrimeEntryJump q).IsCA3 := by
    have hM₁_gt : caPrimeEntryBase q < caPrimeEntryJump q := by
      rw [caPrimeEntryJump_def]
      exact lt_mul_of_one_lt_left (by omega) hq_pr.one_lt
    have hlog_lt : Real.log (caPrimeEntryBase q : ℝ) < Real.log (caPrimeEntryJump q : ℝ) :=
      Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hM₁_gt)
    refine ⟨isColossallyAbundant_caPrimeEntryJump hq_pr, by omega, ?_⟩
    rw [greatestPrimeFactor_caPrimeEntryJump hq_pr, hnext_q]
    exact (hq'_le_x.trans hx_lt_logBase.le).trans hlog_lt.le
  exact ⟨q, hq_pr, by omega, hM_le, hBase_ca3, hJump_ca3⟩

/-- Wu's class $\mathrm{CA3}$ is infinite. -/
theorem infinite_isCA3 : {n : ℕ | n.IsCA3}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨q, _, _, hle, hca3, _⟩ := exists_caPrimeEntry_isCA3_ge (a + 1)
  exact ⟨caPrimeEntryBase q, hca3, by omega⟩

/-- The union $\mathrm{CA1} \cup \mathrm{CA2}$ of Wu's first two classes is infinite. -/
theorem infinite_isCA1_or_isCA2 : {n : ℕ | n.IsCA1 ∨ n.IsCA2}.Infinite := by
  classical
  obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ := exists_const_log_caPrimeEntryJump_le_theta_add_mul_sqrt
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  obtain ⟨x, hx_ge, hx_osc⟩ :=
    PaperLib.Chebyshev.exists_theta_sub_lt_neg_mul_sqrt (C₀ + 1) (2 * ((M : ℝ) + 4))
  have hx27 : (27 : ℝ) ≤ x := (le_max_right _ _).trans hx_ge
  have hx_M : ((2 * (M + 4) : ℕ) : ℝ) ≤ x := by
    have hcast : ((2 * (M + 4) : ℕ) : ℝ) = 2 * ((M : ℝ) + 4) := by push_cast; ring
    rw [hcast]
    exact (le_max_left _ 27).trans hx_ge
  set n := ⌊x⌋₊
  have hn_M : 2 * (M + 4) ≤ n := Nat.le_floor hx_M
  have hn27 : 27 ≤ n := Nat.le_floor hx27
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h7_mem : 7 ∈ primesLE n := mem_primesLE.mpr ⟨by omega, by decide⟩
  set q := (primesLE n).max' ⟨7, h7_mem⟩
  have hq_mem : q ∈ primesLE n := Finset.max'_mem _ _
  have hq_pr : q.Prime := (mem_primesLE.mp hq_mem).2
  have hq_le_n : q ≤ n := (mem_primesLE.mp hq_mem).1
  obtain ⟨p, hp_pr, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hp_mem : p ∈ primesLE n := mem_primesLE.mpr ⟨by omega, hp_pr⟩
  have hp_le_q : p ≤ q := Finset.le_max' _ p hp_mem
  have hq_gt_M : M + 4 < q := by omega
  have hprimes_eq : primesLE q = primesLE n := by
    ext r
    simp only [mem_primesLE]
    exact ⟨fun ⟨hrq, hr⟩ ↦ ⟨hrq.trans hq_le_n, hr⟩,
      fun ⟨hrn, hr⟩ ↦ ⟨Finset.le_max' _ r (mem_primesLE.mpr ⟨hrn, hr⟩), hr⟩⟩
  have htheta_eq : _root_.Chebyshev.theta (q : ℝ) = _root_.Chebyshev.theta x := by
    rw [_root_.Chebyshev.theta_eq_theta_coe_floor x,
      _root_.Chebyshev.theta_eq_sum_primesLE_log q,
      _root_.Chebyshev.theta_eq_sum_primesLE_log n, hprimes_eq]
  have hx_lt_next : x < (nextPrime q : ℝ) := by
    by_contra! hle
    have hfl : nextPrime q ≤ n := Nat.le_floor hle
    have hmem : nextPrime q ∈ primesLE n := mem_primesLE.mpr ⟨hfl, nextPrime_prime q⟩
    exact (Finset.le_max' _ (nextPrime q) hmem).not_gt (lt_nextPrime q)
  have hq_le_x : (q : ℝ) ≤ x := (Nat.cast_le.mpr hq_le_n).trans hn_le_x
  have hsq_le : C₀ * Real.sqrt (q : ℝ) < (C₀ + 1) * Real.sqrt x := by
    have hle1 : C₀ * Real.sqrt (q : ℝ) ≤ C₀ * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_le_x) hC₀_pos.le
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hlog_jump_lt : Real.log (caPrimeEntryJump q : ℝ) < (nextPrime q : ℝ) := by
    have hb := hC₀_bound q hq_pr (by omega)
    rw [htheta_eq] at hb
    linarith
  set J := caPrimeEntryJump q
  have hJ_pos : 0 < caPrimeEntryBase q := (isColossallyAbundantAt_caPrimeEntryBase hq_pr).pos
  have hq_le_J : q ≤ J := Nat.le_mul_of_pos_right q hJ_pos
  have hJ_not_ca3 : ¬ J.IsCA3 := by
    intro h3
    have hge := h3.2.2
    rw [greatestPrimeFactor_caPrimeEntryJump hq_pr] at hge
    linarith
  rcases isCA1_or_isCA2_or_isCA3 (isColossallyAbundant_caPrimeEntryJump hq_pr) (by omega) with
    h1 | h2 | h3
  · exact ⟨J, Or.inl h1, by omega⟩
  · exact ⟨J, Or.inr h2, by omega⟩
  · exact absurd h3 hJ_not_ca3

/-- **Wu's forward jump from $\mathrm{CA3}$ to the least larger element of $\mathrm{CA2}$**: for
every $N \in \mathrm{CA3}$, there exists a least $M \in \mathrm{CA2}$ strictly greater than $N$,
and it satisfies $G(N) < G(M)$. -/
theorem exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3 {N : ℕ} (hN : N.IsCA3) :
    ∃ M : ℕ, IsLeast {K : ℕ | K.IsCA2 ∧ N < K} M ∧ N.robinQuotient < M.robinQuotient := by
  classical
  have hstep : ∀ B : ℕ, B.IsColossallyAbundant → N < B → ¬ B.IsCA3 →
      ∃ M : ℕ, M.IsCA2 ∧ N < M ∧ M ≤ B ∧ N.robinQuotient < M.robinQuotient := by
    intro B hB_ca hNB hB_not_ca3
    set S : Finset ℕ := (Finset.Icc N B).filter
      (fun K ↦ K.IsCA3 ∧ (N = K ∨ N.robinQuotient < K.robinQuotient))
    have hN_mem : N ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hNB.le⟩, hN, Or.inl rfl⟩
    set Kstar := S.max' ⟨N, hN_mem⟩
    have hKstar_mem : Kstar ∈ S := Finset.max'_mem S ⟨N, hN_mem⟩
    obtain ⟨hKstar_Icc, hKstar_ca3, hKstar_G⟩ := Finset.mem_filter.mp hKstar_mem
    obtain ⟨hNKstar, hKstarB⟩ := Finset.mem_Icc.mp hKstar_Icc
    have hKstar_lt_B : Kstar < B :=
      lt_of_le_of_ne hKstarB fun heq ↦ hB_not_ca3 (heq ▸ hKstar_ca3)
    obtain ⟨hKstar_lt_M, hM_23, hG_lt, hM_min⟩ := caPrimeEntryJump_dominates_of_isCA3 hKstar_ca3
    set Mstar := caPrimeEntryJump (nextPrime Kstar.greatestPrimeFactor)
    have hMstar_le_B : Mstar ≤ B := hM_min B hB_ca hKstar_lt_B hB_not_ca3
    have hNG_lt : N.robinQuotient < Mstar.robinQuotient := by
      rcases hKstar_G with heq | hlt
      · rw [heq]; exact hG_lt
      · exact hlt.trans hG_lt
    rcases hM_23 with hM_ca2 | hM_ca3
    · exact ⟨Mstar, hM_ca2, hNKstar.trans_lt hKstar_lt_M, hMstar_le_B, hNG_lt⟩
    · exfalso
      have hM_mem : Mstar ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(hNKstar.trans_lt hKstar_lt_M).le, hMstar_le_B⟩,
          hM_ca3, Or.inr hNG_lt⟩
      exact (Finset.le_max' S Mstar hM_mem).not_gt hKstar_lt_M
  obtain ⟨N₂, hN₂_12, hNN₂⟩ := infinite_isCA1_or_isCA2.exists_gt N
  have hN₂_ca : N₂.IsColossallyAbundant := hN₂_12.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hN₂_not3 : ¬ N₂.IsCA3 := hN₂_12.elim IsCA1.not_isCA3 IsCA2.not_isCA3
  obtain ⟨M₀, hM₀_ca2, hNM₀, _, _⟩ := hstep N₂ hN₂_ca hNN₂ hN₂_not3
  have hex : ∃ K : ℕ, K.IsCA2 ∧ N < K := ⟨M₀, hM₀_ca2, hNM₀⟩
  set M := Nat.find hex
  obtain ⟨hM_ca2, hNM⟩ := Nat.find_spec hex
  have hM_least : IsLeast {K : ℕ | K.IsCA2 ∧ N < K} M :=
    ⟨⟨hM_ca2, hNM⟩, fun K hK ↦ Nat.find_min' hex hK⟩
  obtain ⟨Mstar, hMstar_ca2, hNMstar, hMstar_le_M, hNG_lt⟩ :=
    hstep M hM_ca2.1 hNM hM_ca2.not_isCA3
  have hM_eq : Mstar = M := le_antisymm hMstar_le_M (Nat.find_min' hex ⟨hMstar_ca2, hNMstar⟩)
  exact ⟨M, hM_least, hM_eq ▸ hNG_lt⟩

/-- **Wu's Infinitude Theorem for $\mathrm{CA2}$**: the middle class $\mathrm{CA2}$ of colossally
abundant numbers is infinite. -/
theorem infinite_isCA2 : {n : ℕ | n.IsCA2}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨N, hN_ca3, haN⟩ := infinite_isCA3.exists_gt a
  obtain ⟨M, ⟨⟨hM_ca2, hNM⟩, _⟩, _⟩ := exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3 hN_ca3
  exact ⟨M, hM_ca2, haN.trans hNM⟩

/-- There are infinitely many elements of Wu's second class $\mathrm{CA2}$ strictly greater than
$5040$. -/
theorem infinite_isCA2_gt_5040 : {n : ℕ | n.IsCA2 ∧ 5040 < n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨M, hM_ca2, hgt⟩ := infinite_isCA2.exists_gt (max a 5040)
  exact ⟨M, ⟨hM_ca2, (le_max_right a 5040).trans_lt hgt⟩, (le_max_left a 5040).trans_lt hgt⟩

/-- **Wu's reduction of Robin's inequality to $\mathrm{CA2}$**: $G(n) < e^{\gamma}$ holds for all
integers $n > 5040$ if and only if it holds for all $n \in \mathrm{CA2}$ with $n > 5040$ (derived
via Littlewood's Chebyshev oscillation pillar). -/
theorem forall_gt_5040_robinQuotient_lt_exp_gamma_iff_isCA2 :
    (∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant) ↔
      (∀ n : ℕ, n.IsCA2 → 5040 < n →
        n.robinQuotient < Real.exp Real.eulerMascheroniConstant) := by
  rw [forall_gt_5040_robinQuotient_lt_exp_gamma_iff_ca]
  constructor
  · exact fun h n hca2 hn ↦ h n hca2.1 hn
  · intro hca2 N hN_ca hN5040
    rcases le_55440_or_720720_le_of_isColossallyAbundant hN_ca with hle | hge
    · exact robinQuotient_lt_exp_gamma_of_Ioo_5040_55440 hN5040 hle
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hca2 720720 isCA2_720720 (by decide)
      · rcases isCA1_or_isCA2_or_isCA3 hN_ca (by omega) with h1 | h2 | h3
        · obtain ⟨K, hBK, _, hK23, hNG⟩ :=
            exists_isCA2_or_isCA3_lt_and_robinQuotient_lt_of_isCA1 (ε₀ := 1 / 40)
              (by decide) isColossallyAbundantAt_720720
              (fun _ hm ↦ (eq_720720_of_isColossallyAbundantAt hm).ge)
              (fun h7 ↦ h7.not_isCA2 isCA2_720720) h1 hgt
          rcases hK23 with hK2 | hK3
          · exact hNG.trans (hca2 K hK2 (by omega))
          · obtain ⟨M, ⟨⟨hM2, hKM⟩, _⟩, hKG⟩ :=
              exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3 hK3
            exact (hNG.trans hKG).trans (hca2 M hM2 (by omega))
        · exact hca2 N h2 hN5040
        · obtain ⟨M, ⟨⟨hM2, hNM⟩, _⟩, hNG⟩ :=
            exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3 h3
          exact hNG.trans (hca2 M hM2 (by omega))

/-- **Robin's Criterion**: `RiemannHypothesis` holds if and only if $G(n) < e^{\gamma}$ for every
integer $n > 5040$. -/
@[megatheorem_corollary]
theorem riemannHypothesis_iff_robinQuotient_lt :
    RiemannHypothesis ↔
      ∀ n : ℕ, 5040 < n → n.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  constructor
  · exact fun hRH _ hn ↦ robin_divisor_sum_inequality hRH hn
  · intro hall
    by_contra hNRH
    obtain ⟨n, _, hn_ge, hn_gt⟩ := exists_ca_robinQuotient_gt_of_not_rh hNRH 5041
    exact (hall n (by omega)).not_gt hn_gt

/-- **Colossally abundant form of Robin's Criterion**: `RiemannHypothesis` holds if and only if
$G(n) < e^{\gamma}$ for every colossally abundant number $n > 5040$. -/
@[megatheorem_corollary]
theorem riemannHypothesis_iff_ca_robinQuotient_lt :
    RiemannHypothesis ↔
      ∀ n : ℕ, n.IsColossallyAbundant → 5040 < n →
        n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  riemannHypothesis_iff_robinQuotient_lt.trans forall_gt_5040_robinQuotient_lt_exp_gamma_iff_ca

/-- **Eventual colossally abundant sufficiency for Robin's Criterion**: if $G(n) < e^{\gamma}$ for
all sufficiently large colossally abundant numbers $n$, then `RiemannHypothesis` holds (using only
Robin's oscillation theorem `PaperLib.Nat.exists_ca_robinQuotient_gt_of_not_rh`, proved
unconditionally under standard Lean axioms). -/
theorem riemannHypothesis_of_eventually_ca_robinQuotient_lt :
    (∀ᶠ n : ℕ in Filter.atTop,
        n.IsColossallyAbundant → n.robinQuotient < Real.exp Real.eulerMascheroniConstant) →
      RiemannHypothesis := by
  intro hev
  by_contra hNRH
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn_ca, hn_ge, hn_gt⟩ := exists_ca_robinQuotient_gt_of_not_rh hNRH M
  exact (hM n hn_ge hn_ca).not_gt hn_gt

/-- **Eventual colossally abundant form of Robin's Criterion**: `RiemannHypothesis` holds if and
only if $G(n) < e^{\gamma}$ for all sufficiently large colossally abundant numbers $n$. -/
@[megatheorem_corollary]
theorem riemannHypothesis_iff_eventually_ca_robinQuotient_lt :
    RiemannHypothesis ↔
      ∀ᶠ n : ℕ in Filter.atTop,
        n.IsColossallyAbundant → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  ⟨fun hRH ↦
      (Filter.eventually_gt_atTop 5040).mono fun _ hn _ ↦ robin_divisor_sum_inequality hRH hn,
    riemannHypothesis_of_eventually_ca_robinQuotient_lt⟩

/-- **Wu's arbitrarily large $\mathrm{CA2}$ counterexamples under `¬ RiemannHypothesis`**: if
`RiemannHypothesis` fails, then for every threshold $M_0 \in \mathbb{N}$ there exists
$n \in \mathrm{CA2}$ with $M_0 \le n$ and $e^{\gamma} < G(n)$ (using only Littlewood's Chebyshev
oscillation theorem and Robin's oscillation theorem
`PaperLib.Nat.exists_ca_robinQuotient_gt_of_not_rh`). -/
theorem exists_isCA2_robinQuotient_gt_of_not_rh (hNRH : ¬ RiemannHypothesis) (M₀ : ℕ) :
    ∃ n : ℕ, n.IsCA2 ∧ M₀ ≤ n ∧ Real.exp Real.eulerMascheroniConstant < n.robinQuotient := by
  obtain ⟨q₀, hq₀, _, hB_ge, hB_ca3, _⟩ := exists_caPrimeEntry_isCA3_ge (max M₀ 3)
  set B := caPrimeEntryBase q₀
  have hM₀_le_B : M₀ ≤ B := (le_max_left M₀ 3).trans hB_ge
  have h3_le_B : 3 ≤ B := (le_max_right M₀ 3).trans hB_ge
  obtain ⟨N, hN_ca, hBN, hN_gt⟩ := exists_ca_robinQuotient_gt_of_not_rh hNRH (B + 1)
  rcases isCA1_or_isCA2_or_isCA3 hN_ca (by omega) with h1 | h2 | h3
  · obtain ⟨K, hBK, _, hK23, hNG⟩ :=
      exists_isCA2_or_isCA3_lt_and_robinQuotient_lt_of_isCA1 h3_le_B
        (isColossallyAbundantAt_caPrimeEntryBase hq₀)
        (fun _ hm ↦ caPrimeEntryBase_le_of_isColossallyAbundantAt hq₀ hm)
        (fun hB1 ↦ hB1.not_isCA3 hB_ca3) h1 (by omega)
    rcases hK23 with hK2 | hK3
    · exact ⟨K, hK2, hM₀_le_B.trans hBK, hN_gt.trans hNG⟩
    · obtain ⟨M, ⟨⟨hM2, hKM⟩, _⟩, hKG⟩ :=
        exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3 hK3
      exact ⟨M, hM2, (hM₀_le_B.trans hBK).trans hKM.le, (hN_gt.trans hNG).trans hKG⟩
  · exact ⟨N, h2, by omega, hN_gt⟩
  · obtain ⟨M, ⟨⟨hM2, hNM⟩, _⟩, hNG⟩ :=
      exists_isLeast_isCA2_gt_and_robinQuotient_lt_of_isCA3 h3
    exact ⟨M, hM2, by omega, hN_gt.trans hNG⟩

/-- **Wu's Theorem**: `RiemannHypothesis` holds if and only if $G(n) < e^{\gamma}$ for every
$n \in \mathrm{CA2}$ with $n > 5040$. -/
@[megatheorem_corollary]
theorem riemannHypothesis_iff_isCA2_robinQuotient_lt :
    RiemannHypothesis ↔
      ∀ n : ℕ, n.IsCA2 → 5040 < n →
        n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  riemannHypothesis_iff_robinQuotient_lt.trans forall_gt_5040_robinQuotient_lt_exp_gamma_iff_isCA2

/-- **Eventual $\mathrm{CA2}$ sufficiency for Robin's Criterion**: if $G(n) < e^{\gamma}$ for all
sufficiently large $n \in \mathrm{CA2}$, then `RiemannHypothesis` holds (using only Littlewood's
Chebyshev oscillation theorem and Robin's oscillation theorem). -/
theorem riemannHypothesis_of_eventually_isCA2_robinQuotient_lt :
    (∀ᶠ n : ℕ in Filter.atTop,
        n.IsCA2 → n.robinQuotient < Real.exp Real.eulerMascheroniConstant) →
      RiemannHypothesis := by
  intro hev
  by_contra hNRH
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn2, hMn, hngt⟩ := exists_isCA2_robinQuotient_gt_of_not_rh hNRH M₀
  exact (hM₀ n hMn hn2).not_gt hngt

/-- **Eventual form of Wu's Theorem**: `RiemannHypothesis` holds if and only if $G(n) < e^{\gamma}$
for all sufficiently large $n \in \mathrm{CA2}$. -/
@[megatheorem_corollary]
theorem riemannHypothesis_iff_eventually_isCA2_robinQuotient_lt :
    RiemannHypothesis ↔
      ∀ᶠ n : ℕ in Filter.atTop,
        n.IsCA2 → n.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  ⟨fun hRH ↦
      (Filter.eventually_gt_atTop 5040).mono fun _ hn _ ↦ robin_divisor_sum_inequality hRH hn,
    riemannHypothesis_of_eventually_isCA2_robinQuotient_lt⟩

/-- **Nicolas's strong Ramanujan inequality (eventual form)**: under `RiemannHypothesis`, for every
$\varepsilon > 0$, all sufficiently large integers $n$ satisfy $c_1 - \varepsilon \le T(n)$. -/
theorem strong_ramanujan_eventually_ge_c1_sub_of_rh (hRH : RiemannHypothesis) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Complex.ramanujanC1 - ε ≤ n.ramanujanT := by
  obtain ⟨C₀, _, hev⟩ := nicolas_ramanujanT_lower_bound_of_rh hRH
  set A := max 1 (C₀ / ε)
  set N₁ : ℕ := ⌈Real.exp (Real.exp A)⌉₊ + 3
  filter_upwards [hev, Filter.eventually_ge_atTop N₁] with n hn_nic hn_ge
  have hn_gt_exp : Real.exp (Real.exp A) < (n : ℝ) := by
    have h1 : Real.exp (Real.exp A) ≤ (⌈Real.exp (Real.exp A)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp A)⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn_gt_exp
  have hlogn_gt : Real.exp A < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hn_gt_exp
  have hlln_gt : A < Real.log (Real.log (n : ℝ)) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos A).trans hlogn_gt)).mpr hlogn_gt
  have hlln_gt1 : 1 < Real.log (Real.log (n : ℝ)) := (le_max_left 1 _).trans_lt hlln_gt
  have hdiv_lt : C₀ / Real.log (Real.log (n : ℝ)) < ε := by
    have h1 : C₀ / ε < Real.log (Real.log (n : ℝ)) := (le_max_right 1 _).trans_lt hlln_gt
    have h2 : C₀ < ε * Real.log (Real.log (n : ℝ)) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    exact (div_lt_iff₀ (by linarith)).mpr h2
  have hc1_le := Complex.ramanujanC1_le_ramanujanOscR_of_rh hRH (Real.log (Real.log (n : ℝ)))
  linarith

/-- **Nicolas's strong Ramanujan inequality (`liminf` form)**: under `RiemannHypothesis`,
$c_1 \le \liminf_{n \to \infty} T(n)$ in `EReal`. -/
theorem strong_ramanujan_liminf_ge_c1_of_rh (hRH : RiemannHypothesis) :
    (Complex.ramanujanC1 : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (n.ramanujanT : EReal)) Filter.atTop := by
  have heps : ∀ ε : ℝ, 0 < ε →
      ((Complex.ramanujanC1 - ε : ℝ) : EReal) ≤
        Filter.liminf (fun n : ℕ ↦ (n.ramanujanT : EReal)) Filter.atTop := fun ε hε ↦
    Filter.le_liminf_of_le (h :=
      (strong_ramanujan_eventually_ge_c1_sub_of_rh hRH hε).mono fun _ hn ↦
        EReal.coe_le_coe_iff.mpr hn)
  generalize hL : Filter.liminf (fun n : ℕ ↦ (n.ramanujanT : EReal)) Filter.atTop = L at heps ⊢
  induction L using EReal.rec with
  | bot =>
    exact absurd (heps 1 one_pos) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have hle := EReal.coe_le_coe_iff.mp (heps ((Complex.ramanujanC1 - r) / 2) (by linarith))
    linarith
  | top => exact le_top

/-- **Conditional asymptotic envelope $[c_1, c_2]$ on colossally abundant numbers**: under
`RiemannHypothesis`, for every $\varepsilon > 0$, all sufficiently large colossally abundant
numbers $n$ satisfy $c_1 - \varepsilon \le T(n) \le c_2 + \varepsilon$. -/
theorem ramanujan_ca_eventually_mem_Icc_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      n.IsColossallyAbundant →
        Complex.ramanujanC1 - ε ≤ n.ramanujanT ∧ n.ramanujanT ≤ Complex.ramanujanC2 + ε := by
  filter_upwards [strong_ramanujan_eventually_ge_c1_sub_of_rh hRH hε,
    ramanujan_ca_limsup_le_c2_of_rh hRH hε] with n hlo hhi hca
  exact ⟨hlo, hhi hca⟩

end PaperLib.Nat
