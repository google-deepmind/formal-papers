/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Canonical Prime-Entry CA Numbers, Chebyshev Sandwich, and Wu's CA3 Step-Increase Theorem

Layer 3 infrastructure (under standard Lean axioms) for prime-entry colossally abundant (CA) numbers
and Wu's
$\mathrm{CA3}$ analysis in `namespace Nat`:
* canonical prime-entry base and jump numbers `Nat.caPrimeEntryBase` ($M_0(q)$) and
  `Nat.caPrimeEntryJump` ($M_1(q) = q \cdot M_0(q)$), together with their maximality at
  `caCriticalParam q 1`, prime divisibility profile, greatest prime factor $q$, and universal
  minimality `Nat.caPrimeEntryJump_le_of_ca_dvd` among all CA multiples of $q$;
* the Chebyshev sandwich `Nat.theta_sub_log_le_log_caPrimeEntryBase` and
  `Nat.exists_const_log_caPrimeEntryJump_le_theta_add_mul_sqrt`, bounding $\log M_1(q)$ within
  $O(\sqrt{q})$ of Chebyshev's prime summatory function $\theta(q)$;
* Wu's tied-prime separation `Nat.three_mul_lt_of_mem_caTiedPrimes_one` ($3 r < q$ whenever
  $r < q$ is tied at $\varepsilon(q, 1)$), the general exponential-ratio Robin-quotient increase
  criterion `Nat.robinQuotient_lt_of_caScore_le_of_ratio_gt_exp_one`, and Wu's $\mathrm{CA3}$
  step-increase theorem `Nat.robinQuotient_lt_mul_prime_of_isCA3`.

## Main declarations

- Canonical prime-entry CA numbers: `Nat.caPrimeEntryBase`, `Nat.caPrimeEntryJump`,
  `Nat.isColossallyAbundantAt_caPrimeEntryBase`, `Nat.isColossallyAbundant_caPrimeEntryBase`,
  `Nat.caPrimeEntryBase_le_of_isColossallyAbundantAt`, `Nat.not_dvd_caPrimeEntryBase`,
  `Nat.dvd_caPrimeEntryBase_of_lt`, `Nat.two_le_caPrimeEntryBase`,
  `Nat.greatestPrimeFactor_caPrimeEntryBase_lt`, `Nat.isColossallyAbundantAt_caPrimeEntryJump`,
  `Nat.isColossallyAbundant_caPrimeEntryJump`, `Nat.greatestPrimeFactor_caPrimeEntryJump`,
  `Nat.caPrimeEntryJump_le_of_ca_dvd`.
- Chebyshev sandwich: `Nat.theta_sub_log_le_log_caPrimeEntryBase`,
  `Nat.exists_const_log_caPrimeEntryJump_le_theta_add_mul_sqrt`.
- Wu's CA3 separation & step increase: `Nat.three_mul_lt_of_mem_caTiedPrimes_one`,
  `Nat.robinQuotient_lt_of_caScore_le_of_ratio_gt_exp_one`,
  `Nat.robinQuotient_lt_mul_prime_of_isCA3`.

## References

* Dmitry R. Leshchiner, Oleg R. Musin, James Thompson, *CA2 numbers and the Riemann hypothesis:
  a numerical investigation of Ramanujan's inequalities*, arXiv:2610.39120 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset

section CanonicalPrimeEntry

/-- The least maximizer $M_0(q)$ of `caScore (caCriticalParam q 1)` when $q$ is prime, defaulting
to $1$ when $q$ is not prime. -/
noncomputable def caPrimeEntryBase (q : ℕ) : ℕ :=
  if q.Prime then sInf {m : ℕ | IsColossallyAbundantAt (caCriticalParam q 1) m} else 1

/-- Definitional unfolding of `Nat.caPrimeEntryBase`. -/
theorem caPrimeEntryBase_def (q : ℕ) :
    caPrimeEntryBase q =
      if q.Prime then sInf {m : ℕ | IsColossallyAbundantAt (caCriticalParam q 1) m} else 1 :=
  rfl

/-- When $q$ is not prime, `caPrimeEntryBase q = 1`. -/
@[simp]
theorem caPrimeEntryBase_of_not_prime {q : ℕ} (hq : ¬ q.Prime) :
    caPrimeEntryBase q = 1 := by
  simp [caPrimeEntryBase, hq]

/-- The canonical prime-entry colossally abundant jump number $M_1(q) = q \cdot M_0(q)$ at a
prime $q$. -/
noncomputable def caPrimeEntryJump (q : ℕ) : ℕ :=
  q * caPrimeEntryBase q

/-- Definitional unfolding of `Nat.caPrimeEntryJump`. -/
theorem caPrimeEntryJump_def (q : ℕ) :
    caPrimeEntryJump q = q * caPrimeEntryBase q := rfl

/-- For every prime $q$, `caPrimeEntryBase q` maximizes `caScore (caCriticalParam q 1)`. -/
theorem isColossallyAbundantAt_caPrimeEntryBase {q : ℕ} (hq : q.Prime) :
    IsColossallyAbundantAt (caCriticalParam q 1) (caPrimeEntryBase q) := by
  simp only [caPrimeEntryBase, hq, ↓reduceIte]
  obtain ⟨m, hm⟩ := exists_isColossallyAbundantAt (caCriticalParam_pos hq le_rfl)
  exact Nat.sInf_mem (s := {m : ℕ | IsColossallyAbundantAt (caCriticalParam q 1) m}) ⟨m, hm⟩

/-- For every prime $q$, `caPrimeEntryBase q` is colossally abundant. -/
theorem isColossallyAbundant_caPrimeEntryBase {q : ℕ} (hq : q.Prime) :
    (caPrimeEntryBase q).IsColossallyAbundant :=
  ⟨caCriticalParam q 1, caCriticalParam_pos hq le_rfl, isColossallyAbundantAt_caPrimeEntryBase hq⟩

/-- Minimality of `caPrimeEntryBase q` among all maximizers of `caScore (caCriticalParam q 1)`. -/
theorem caPrimeEntryBase_le_of_isColossallyAbundantAt {q m : ℕ} (hq : q.Prime)
    (hm : IsColossallyAbundantAt (caCriticalParam q 1) m) :
    caPrimeEntryBase q ≤ m := by
  simp only [caPrimeEntryBase, hq, ↓reduceIte]
  exact Nat.sInf_le hm

private lemma isColossallyAbundantAt_div_prime_of_dvd {q K : ℕ} (hq : q.Prime)
    (hK : IsColossallyAbundantAt (caCriticalParam q 1) K) (hdvd : q ∣ K) :
    K.factorization q = 1 ∧ IsColossallyAbundantAt (caCriticalParam q 1) (K / q) := by
  have hK_pos : 0 < K := hK.pos
  have hloc := (isColossallyAbundantAt_iff_factorization hK_pos).mp hK
  have hfac_ge : 1 ≤ K.factorization q :=
    (hq.pow_dvd_iff_le_factorization hK_pos.ne').mp (by simpa using hdvd)
  have hfac_eq : K.factorization q = 1 := by
    by_contra hne
    have hgt : 1 < K.factorization q := by omega
    have h1 := (hloc q hq).1 hfac_ge
    have h2 := caCriticalParam_strictAnti_right hq le_rfl hgt
    linarith
  have hdiv_pos : 0 < K / q := Nat.div_pos (Nat.le_of_dvd hK_pos hdvd) hq.pos
  have hmul_eq : q * (K / q) = K := Nat.mul_div_cancel' hdvd
  refine ⟨hfac_eq, (isColossallyAbundantAt_iff_factorization hdiv_pos).mpr fun p hp ↦ ?_⟩
  have hfac_sum : K.factorization p = q.factorization p + (K / q).factorization p := by
    conv_lhs => rw [← hmul_eq]
    rw [Nat.factorization_mul hq.ne_zero hdiv_pos.ne', add_apply]
  rcases eq_or_ne p q with rfl | hpq
  · have hq_self : p.factorization p = 1 := hq.factorization_self
    have hdiv_zero : (K / p).factorization p = 0 := by omega
    rw [hdiv_zero, zero_add]
    exact ⟨fun h ↦ by omega, le_rfl⟩
  · have hq_zero : q.factorization p = 0 := by
      simp [hq.factorization, hpq.symm]
    have hdiv_eq : (K / q).factorization p = K.factorization p := by omega
    rw [hdiv_eq]
    exact hloc p hp

/-- No prime $p \ge q$ divides `caPrimeEntryBase q`. -/
theorem not_dvd_caPrimeEntryBase {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≤ p) :
    ¬ p ∣ caPrimeEntryBase q := by
  intro hdvd
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · obtain ⟨_, hdiv⟩ := isColossallyAbundantAt_div_prime_of_dvd hq hN hdvd
    have hmin := caPrimeEntryBase_le_of_isColossallyAbundantAt hq hdiv
    have hlt_div : caPrimeEntryBase q / q < caPrimeEntryBase q :=
      Nat.div_lt_self hN.pos hq.one_lt
    omega
  · have hcrit : caCriticalParam p 1 < caCriticalParam q 1 :=
      caCriticalParam_strictAnti_left hq hp hlt le_rfl
    have hnot := not_mem_primeFactors_of_caCriticalParam_one_lt hN hp hcrit
    exact hnot (mem_primeFactors.mpr ⟨hp, hdvd, hN.ne_zero⟩)

/-- Every prime $p < q$ divides `caPrimeEntryBase q`. -/
theorem dvd_caPrimeEntryBase_of_lt {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p < q) :
    p ∣ caPrimeEntryBase q := by
  by_contra hndvd
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  have hfac0 : (caPrimeEntryBase q).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  have hle := ((isColossallyAbundantAt_iff_factorization hN.pos).mp hN p hp).2
  rw [hfac0, zero_add] at hle
  have hcrit : caCriticalParam q 1 < caCriticalParam p 1 :=
    caCriticalParam_strictAnti_left hp hq hpq le_rfl
  linarith

/-- For every prime $q \ge 3$, `2 ≤ caPrimeEntryBase q`. -/
theorem two_le_caPrimeEntryBase {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    2 ≤ caPrimeEntryBase q :=
  Nat.le_of_dvd (isColossallyAbundantAt_caPrimeEntryBase hq).pos
    (dvd_caPrimeEntryBase_of_lt hq Nat.prime_two (by omega))

/-- For every prime $q \ge 3$, the greatest prime factor of `caPrimeEntryBase q` is strictly
smaller than $q$. -/
theorem greatestPrimeFactor_caPrimeEntryBase_lt {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    (caPrimeEntryBase q).greatestPrimeFactor < q := by
  have h2 := two_le_caPrimeEntryBase hq hq3
  have hp : (caPrimeEntryBase q).greatestPrimeFactor.Prime := greatestPrimeFactor_prime h2
  have hdvd : (caPrimeEntryBase q).greatestPrimeFactor ∣ caPrimeEntryBase q :=
    greatestPrimeFactor_dvd h2
  by_contra! hge
  exact not_dvd_caPrimeEntryBase hq hp hge hdvd

/-- For every prime $q$, `caPrimeEntryJump q` maximizes `caScore (caCriticalParam q 1)`. -/
theorem isColossallyAbundantAt_caPrimeEntryJump {q : ℕ} (hq : q.Prime) :
    IsColossallyAbundantAt (caCriticalParam q 1) (caPrimeEntryJump q) := by
  rw [caPrimeEntryJump_def]
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  have hpos : 0 < q * caPrimeEntryBase q := mul_pos hq.pos hN.pos
  rw [isColossallyAbundantAt_iff_factorization hpos]
  intro p hp
  have hfac_sum :
      (q * caPrimeEntryBase q).factorization p =
        q.factorization p + (caPrimeEntryBase q).factorization p := by
    rw [Nat.factorization_mul hq.ne_zero hN.ne_zero, add_apply]
  rw [hfac_sum]
  rcases eq_or_ne p q with rfl | hpq
  · have hndvd : ¬ p ∣ caPrimeEntryBase p := not_dvd_caPrimeEntryBase hq hq le_rfl
    have hN0 : (caPrimeEntryBase p).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [hq.factorization_self, hN0, add_zero]
    exact ⟨fun _ ↦ le_rfl, (caCriticalParam_strictAnti_right hq le_rfl (by omega)).le⟩
  · have hq0 : q.factorization p = 0 := by
      simp [hq.factorization, hpq.symm]
    rw [hq0, zero_add]
    exact (isColossallyAbundantAt_iff_factorization hN.pos).mp hN p hp

/-- For every prime $q$, `caPrimeEntryJump q` is colossally abundant. -/
theorem isColossallyAbundant_caPrimeEntryJump {q : ℕ} (hq : q.Prime) :
    (caPrimeEntryJump q).IsColossallyAbundant :=
  ⟨caCriticalParam q 1, caCriticalParam_pos hq le_rfl, isColossallyAbundantAt_caPrimeEntryJump hq⟩

/-- For every prime $q$, the greatest prime factor of `caPrimeEntryJump q` is $q$. -/
theorem greatestPrimeFactor_caPrimeEntryJump {q : ℕ} (hq : q.Prime) :
    (caPrimeEntryJump q).greatestPrimeFactor = q := by
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  have hjump := isColossallyAbundantAt_caPrimeEntryJump hq
  have h2 : 2 ≤ caPrimeEntryJump q := by
    rw [caPrimeEntryJump_def]
    exact hq.two_le.trans (Nat.le_mul_of_pos_right q hN.pos)
  rw [greatestPrimeFactor_eq_iff h2]
  refine ⟨mem_primeFactors.mpr ⟨hq, ?_, hjump.ne_zero⟩, fun p hp ↦ ?_⟩
  · rw [caPrimeEntryJump_def]
    exact dvd_mul_right q (caPrimeEntryBase q)
  · have hp_pr : p.Prime := prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ q * caPrimeEntryBase q := by
      simpa [caPrimeEntryJump_def] using dvd_of_mem_primeFactors hp
    rcases hp_pr.dvd_mul.mp hp_dvd with hpq | hpN
    · exact ((prime_dvd_prime_iff_eq hp_pr hq).mp hpq).le
    · by_contra! hgt
      exact not_dvd_caPrimeEntryBase hq hp_pr hgt.le hpN

/-- Universal minimality of `caPrimeEntryJump q`: every colossally abundant integer $K$ divisible
by a prime $q$ satisfies `caPrimeEntryJump q ≤ K`. -/
theorem caPrimeEntryJump_le_of_ca_dvd {q K : ℕ} (hq : q.Prime) (hK : K.IsColossallyAbundant)
    (hdvd : q ∣ K) : caPrimeEntryJump q ≤ K := by
  obtain ⟨ε, _, hK_at⟩ := hK
  have hfac_ge : 1 ≤ K.factorization q :=
    (hq.pow_dvd_iff_le_factorization hK_at.ne_zero).mp (by simpa using hdvd)
  have hε_le : ε ≤ caCriticalParam q 1 := by
    have hloc := ((isColossallyAbundantAt_iff_factorization hK_at.pos).mp hK_at q hq).1 hfac_ge
    rcases eq_or_lt_of_le hfac_ge with heq | hgt
    · rwa [← heq] at hloc
    · exact hloc.trans (caCriticalParam_strictAnti_right hq le_rfl hgt).le
  rcases eq_or_lt_of_le hε_le with rfl | hlt
  · obtain ⟨_, hdiv⟩ := isColossallyAbundantAt_div_prime_of_dvd hq hK_at hdvd
    have hbase := caPrimeEntryBase_le_of_isColossallyAbundantAt hq hdiv
    rw [caPrimeEntryJump_def]
    calc q * caPrimeEntryBase q
        ≤ q * (K / q) := Nat.mul_le_mul_left q hbase
      _ = K := Nat.mul_div_cancel' hdvd
  · exact le_of_isColossallyAbundantAt_lt hlt hK_at (isColossallyAbundantAt_caPrimeEntryJump hq)

end CanonicalPrimeEntry

section ChebyshevSandwich

private lemma inv_mul_log_le_caCriticalParam_one {q : ℕ} (hq : q.Prime) :
    1 / (((q : ℝ) + 1) * Real.log (q : ℝ)) ≤ caCriticalParam q 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hratio_pos : 0 < (q : ℝ) / ((q : ℝ) + 1) := by positivity
  have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
  have hinv : (1 + 1 / (q : ℝ))⁻¹ = (q : ℝ) / ((q : ℝ) + 1) := by
    field_simp [hq_pos.ne']
  have hlog_ge : 1 / ((q : ℝ) + 1) ≤ Real.log (1 + 1 / (q : ℝ)) := by
    rw [← neg_le_neg_iff, ← Real.log_inv, hinv]
    have hsub : (q : ℝ) / ((q : ℝ) + 1) - 1 = -(1 / ((q : ℝ) + 1)) := by
      field_simp [hq_pos.ne']
      ring
    linarith
  rw [caCriticalParam_one hq, le_div_iff₀ hlogq]
  have hlhs : 1 / (((q : ℝ) + 1) * Real.log (q : ℝ)) * Real.log (q : ℝ) =
      1 / ((q : ℝ) + 1) := by
    field_simp [hlogq.ne']
  linarith

private lemma caCriticalParam_two_lt {p : ℕ} (hp : p.Prime) :
    caCriticalParam p 2 < 1 / ((p : ℝ) * ((p : ℝ) + 1) * Real.log (p : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hden : (p : ℝ) ^ 3 - (p : ℝ) ≠ 0 := by
    have : (p : ℝ) ^ 3 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hp0 hsub) hp1_ne
  have hratio : ((p : ℝ) ^ (2 + 1) - 1) / ((p : ℝ) ^ (2 + 1) - (p : ℝ)) =
      1 + 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    change ((p : ℝ) ^ 3 - 1) / ((p : ℝ) ^ 3 - (p : ℝ)) = 1 + 1 / ((p : ℝ) * ((p : ℝ) + 1))
    have hmul_ne : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := mul_ne_zero hp0 hp1_ne
    rw [one_add_div hmul_ne, div_eq_div_iff hden hmul_ne]
    ring
  have hx_pos : 0 < 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by positivity
  have hlog_lt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / ((p : ℝ) * ((p : ℝ) + 1)))
    (by linarith : 1 + 1 / ((p : ℝ) * ((p : ℝ) + 1)) ≠ 1)
  rw [caCriticalParam_def, hratio, div_lt_iff₀ hlogp]
  have hrhs : 1 / ((p : ℝ) * ((p : ℝ) + 1) * Real.log (p : ℝ)) * Real.log (p : ℝ) =
      1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
    field_simp [hp0, hp1_ne, hlogp.ne']
  linarith

private lemma caCriticalParam_lt_inv_pow_mul_log {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    caCriticalParam p a < 1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hpow_gt : (p : ℝ) < (p : ℝ) ^ (a + 1) := by
    simpa [pow_one] using pow_lt_pow_right₀ hp1 (by omega : 1 < a + 1)
  have hden_pos : 0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := by linarith
  have hratio : ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) =
      1 + ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) := by
    field_simp [hden_pos.ne']
    ring
  have hterm_pos : 0 < ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) :=
    _root_.div_pos (by linarith) hden_pos
  have hlog_lt := Real.log_lt_sub_one_of_pos
    (by linarith : 0 < 1 + ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)))
    (by linarith : 1 + ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) ≠ 1)
  have hpow_le : (p : ℝ) ≤ (p : ℝ) ^ a := by
    simpa [pow_one] using pow_le_pow_right₀ hp1.le ha
  have hbound : ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) ≤ 1 / (p : ℝ) ^ a := by
    rw [div_le_div_iff₀ hden_pos (pow_pos hp_pos a), _root_.pow_succ']
    nlinarith
  rw [caCriticalParam_def, hratio, div_lt_iff₀ hlogp]
  have hrhs : 1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) * Real.log (p : ℝ) = 1 / (p : ℝ) ^ a := by
    field_simp [(pow_pos hp_pos a).ne', hlogp.ne']
  linarith

private lemma primeFactors_caPrimeEntryBase_eq {q : ℕ} (hq : q.Prime) :
    (caPrimeEntryBase q).primeFactors = (primesLE q).erase q := by
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  ext p
  simp only [mem_erase, mem_primesLE, mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨?_, ?_, hp⟩
    · rintro rfl
      exact not_dvd_caPrimeEntryBase hq hp le_rfl hdvd
    · by_contra! hlt
      exact not_dvd_caPrimeEntryBase hq hp hlt.le hdvd
  · rintro ⟨hne, hpq, hp⟩
    exact ⟨hp, dvd_caPrimeEntryBase_of_lt hq hp (lt_of_le_of_ne hpq hne), hN.ne_zero⟩

private lemma log_caPrimeEntryBase_eq_sum {q : ℕ} (hq : q.Prime) :
    Real.log (caPrimeEntryBase q : ℝ) =
      ∑ p ∈ (primesLE q).erase q,
        ((caPrimeEntryBase q).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  have hprod : ∏ p ∈ (caPrimeEntryBase q).primeFactors, p ^ (caPrimeEntryBase q).factorization p =
      caPrimeEntryBase q := by
    simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hN.ne_zero
  conv_lhs => rw [← hprod]
  rw [Nat.cast_prod, Real.log_prod fun p hp ↦ by
    exact_mod_cast (pow_pos (prime_of_mem_primeFactors hp).pos _).ne',
    primeFactors_caPrimeEntryBase_eq hq]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Nat.cast_pow, Real.log_pow]

/-- Chebyshev lower sandwich for `caPrimeEntryBase q`: for every prime $q$,
$\theta(q) - \log q \le \log M_0(q)$. -/
theorem theta_sub_log_le_log_caPrimeEntryBase {q : ℕ} (hq : q.Prime) :
    Chebyshev.theta (q : ℝ) - Real.log (q : ℝ) ≤ Real.log (caPrimeEntryBase q : ℝ) := by
  have hq_mem : q ∈ primesLE q := mem_primesLE.mpr ⟨le_rfl, hq⟩
  have htheta : Chebyshev.theta (q : ℝ) - Real.log (q : ℝ) =
      ∑ p ∈ (primesLE q).erase q, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← Finset.add_sum_erase _ _ hq_mem]
    ring
  rw [htheta, log_caPrimeEntryBase_eq_sum hq]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_mem : p ∈ (caPrimeEntryBase q).primeFactors := by
    rw [primeFactors_caPrimeEntryBase_eq hq]
    exact hp
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp_mem
  have hfac_pos : (1 : ℝ) ≤ ((caPrimeEntryBase q).factorization p : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (support_factorization (caPrimeEntryBase q) ▸ hp_mem))
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
  simpa using mul_le_mul_of_nonneg_right hfac_pos hlogp_nonneg

private lemma prime_le_sqrt_three_mul_of_two_le_fac {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hfac : 2 ≤ (caPrimeEntryBase q).factorization p) :
    (p : ℝ) ≤ Real.sqrt (3 * (q : ℝ)) := by
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  have hloc := ((isColossallyAbundantAt_iff_factorization hN.pos).mp hN p hp).1 (by omega)
  have hle_two : caCriticalParam q 1 ≤ caCriticalParam p 2 := by
    rcases eq_or_lt_of_le hfac with heq | hgt
    · rwa [← heq] at hloc
    · exact hloc.trans (caCriticalParam_strictAnti_right hp (by decide) hgt).le
  have hinv_lt : 1 / (((q : ℝ) + 1) * Real.log (q : ℝ)) <
      1 / ((p : ℝ) * ((p : ℝ) + 1) * Real.log (p : ℝ)) :=
    (inv_mul_log_le_caCriticalParam_one hq).trans_lt (hle_two.trans_lt (caCriticalParam_two_lt hp))
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hprod_lt :
      (p : ℝ) * ((p : ℝ) + 1) * Real.log (p : ℝ) < ((q : ℝ) + 1) * Real.log (q : ℝ) :=
    (_root_.one_div_lt_one_div (by positivity) (by positivity)).mp hinv_lt
  by_contra! hgt
  have hsq_lt : 3 * (q : ℝ) < (p : ℝ) ^ 2 := by
    have hq_nonneg : (0 : ℝ) ≤ 3 * (q : ℝ) := by positivity
    have hpow := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hq_nonneg] at hpow
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hquad_gt : 2 * ((q : ℝ) + 1) < (p : ℝ) * ((p : ℝ) + 1) := by nlinarith
  have hlog_sq : Real.log (q : ℝ) < 2 * Real.log (p : ℝ) := by
    have hq_lt_sq : (q : ℝ) < (p : ℝ) ^ 2 := by linarith
    have hlog := Real.log_lt_log hq_pos hq_lt_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hcontr : ((q : ℝ) + 1) * Real.log (q : ℝ) <
      (p : ℝ) * ((p : ℝ) + 1) * Real.log (p : ℝ) := by
    have hhalf : Real.log (q : ℝ) / 2 < Real.log (p : ℝ) := by linarith
    have hmul := mul_lt_mul' hquad_gt.le hhalf (by positivity) (by positivity)
    linarith
  linarith

private lemma high_exp_prime_bounds {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime)
    (hfac : 3 ≤ (caPrimeEntryBase q).factorization p) :
    (p : ℝ) < 4 * (q : ℝ) ^ (3 / 8 : ℝ) ∧
      ((caPrimeEntryBase q).factorization p : ℝ) * Real.log (p : ℝ) ≤
        14 * (q : ℝ) ^ (1 / 8 : ℝ) := by
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  set a := (caPrimeEntryBase q).factorization p
  have hloc := ((isColossallyAbundantAt_iff_factorization hN.pos).mp hN p hp).1 (by omega)
  have hinv_lt : 1 / (((q : ℝ) + 1) * Real.log (q : ℝ)) <
      1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) :=
    (inv_mul_log_le_caCriticalParam_one hq).trans_lt
      (hloc.trans_lt (caCriticalParam_lt_inv_pow_mul_log hp (by omega)))
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hprod_lt : (p : ℝ) ^ a * Real.log (p : ℝ) < ((q : ℝ) + 1) * Real.log (q : ℝ) :=
    (_root_.one_div_lt_one_div (by positivity) (by positivity)).mp hinv_lt
  have hlogp_gt : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
    have h2 : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
    linarith [Real.log_two_gt_d9]
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hlogq_le : Real.log (q : ℝ) ≤ 8 * (q : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg q) (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  have hpow_lt : (p : ℝ) ^ a < 32 * (q : ℝ) ^ (9 / 8 : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (p : ℝ) ^ a < (p : ℝ) ^ a * Real.log (p : ℝ) := by
      have := mul_lt_mul_of_pos_left hlogp_gt (pow_pos hp_pos a)
      linarith
    have h2 : ((q : ℝ) + 1) * Real.log (q : ℝ) ≤
        (2 * (q : ℝ)) * (8 * (q : ℝ) ^ (1 / 8 : ℝ)) :=
      mul_le_mul (by linarith) hlogq_le hlogq.le (by positivity)
    have hrpow : (q : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) = (q : ℝ) ^ (9 / 8 : ℝ) := by
      calc (q : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ)
          = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) := by rw [Real.rpow_one]
        _ = (q : ℝ) ^ ((1 : ℝ) + 1 / 8) := (Real.rpow_add hq_pos 1 (1 / 8)).symm
        _ = (q : ℝ) ^ (9 / 8 : ℝ) := by norm_num
    linarith
  have hp3_lt : (p : ℝ) ^ 3 < (4 * (q : ℝ) ^ (3 / 8 : ℝ)) ^ 3 := by
    have hp3_le : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ a :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hfac
    have hq_cube : ((q : ℝ) ^ (3 / 8 : ℝ)) ^ 3 = (q : ℝ) ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      norm_num
    calc (p : ℝ) ^ 3 ≤ (p : ℝ) ^ a := hp3_le
      _ < 32 * (q : ℝ) ^ (9 / 8 : ℝ) := hpow_lt
      _ < 64 * (q : ℝ) ^ (9 / 8 : ℝ) := by
          have : 0 < (q : ℝ) ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos hq_pos _
          linarith
      _ = (4 * (q : ℝ) ^ (3 / 8 : ℝ)) ^ 3 := by rw [mul_pow, hq_cube]; norm_num
  have hp_lt_rpow : (p : ℝ) < 4 * (q : ℝ) ^ (3 / 8 : ℝ) := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by positivity) hge 3
    linarith
  have hlog_bound : (a : ℝ) * Real.log (p : ℝ) ≤ 14 * (q : ℝ) ^ (1 / 8 : ℝ) := by
    have hlog_lt : (a : ℝ) * Real.log (p : ℝ) < Real.log (32 * (q : ℝ) ^ (9 / 8 : ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (pow_pos hp_pos a) hpow_lt
    have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
      norm_num
    have hsplit : Real.log (32 * (q : ℝ) ^ (9 / 8 : ℝ)) =
        5 * Real.log 2 + (9 / 8 : ℝ) * Real.log (q : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hq_pos _).ne', h32,
        Real.log_rpow hq_pos]
    have hq_rpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  exact ⟨hp_lt_rpow, hlog_bound⟩

/-- Chebyshev upper sandwich for `caPrimeEntryJump q`: there exists a universal constant $C_0 > 0$
such that $\log M_1(q) \le \theta(q) + C_0 \sqrt{q}$ for every prime $q \ge 3$. -/
theorem exists_const_log_caPrimeEntryJump_le_theta_add_mul_sqrt :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ q : ℕ, q.Prime → 3 ≤ q →
        Real.log (caPrimeEntryJump q : ℝ) ≤ Chebyshev.theta (q : ℝ) + C₀ * Real.sqrt (q : ℝ) := by
  refine ⟨Real.log 4 * Real.sqrt 3 + 70, ?_, fun q hq hq3 ↦ ?_⟩
  · have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hN := isColossallyAbundantAt_caPrimeEntryBase hq
  have hq_mem : q ∈ primesLE q := mem_primesLE.mpr ⟨le_rfl, hq⟩
  have htheta : Chebyshev.theta (q : ℝ) =
      Real.log (q : ℝ) + ∑ p ∈ (primesLE q).erase q, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← Finset.add_sum_erase _ _ hq_mem]
  have hlogM : Real.log (caPrimeEntryJump q : ℝ) =
      Real.log (q : ℝ) + Real.log (caPrimeEntryBase q : ℝ) := by
    rw [caPrimeEntryJump_def, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hq.ne_zero) (Nat.cast_ne_zero.mpr hN.ne_zero)]
  let S := (primesLE q).erase q
  let a := (caPrimeEntryBase q).factorization
  have hdiff : Real.log (caPrimeEntryJump q : ℝ) - Chebyshev.theta (q : ℝ) =
      ∑ p ∈ S, ((a p : ℝ) - 1) * Real.log (p : ℝ) := by
    rw [hlogM, htheta, log_caPrimeEntryBase_eq_sum hq]
    have hsub : ∑ p ∈ S, (a p : ℝ) * Real.log (p : ℝ) - ∑ p ∈ S, Real.log (p : ℝ) =
        ∑ p ∈ S, ((a p : ℝ) - 1) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  let S₂ := S.filter (fun p ↦ 2 ≤ a p)
  let S₃ := S.filter (fun p ↦ 3 ≤ a p)
  have hdecomp : ∑ p ∈ S, ((a p : ℝ) - 1) * Real.log (p : ℝ) =
      ∑ p ∈ S₂, Real.log (p : ℝ) + ∑ p ∈ S₃, ((a p : ℝ) - 2) * Real.log (p : ℝ) := by
    have hsplit : ∀ p ∈ S, ((a p : ℝ) - 1) * Real.log (p : ℝ) =
        (if 2 ≤ a p then Real.log (p : ℝ) else 0) +
          (if 3 ≤ a p then ((a p : ℝ) - 2) * Real.log (p : ℝ) else 0) := fun p hp ↦ by
      have hp_mem : p ∈ (caPrimeEntryBase q).primeFactors := by
        rw [primeFactors_caPrimeEntryBase_eq hq]
        exact hp
      have ha1 : 1 ≤ a p := Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp (support_factorization (caPrimeEntryBase q) ▸ hp_mem))
      split_ifs with h2 h3
      · ring
      · have heq : a p = 2 := by omega
        rw [heq]; norm_num
      · omega
      · have heq : a p = 1 := by omega
        rw [heq]; norm_num
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
  have hS₂_bound : ∑ p ∈ S₂, Real.log (p : ℝ) ≤
      (Real.log 4 * Real.sqrt 3) * Real.sqrt (q : ℝ) := by
    have hsub : S₂ ⊆ primesLE ⌊Real.sqrt (3 * (q : ℝ))⌋₊ := fun p hp ↦ by
      have hpS := (Finset.mem_filter.mp hp).1
      have ha2 := (Finset.mem_filter.mp hp).2
      have hp_pr := prime_of_mem_primesLE (Finset.mem_of_mem_erase hpS)
      exact mem_primesLE.mpr
        ⟨Nat.le_floor (prime_le_sqrt_three_mul_of_two_le_fac hq hq3 hp_pr ha2), hp_pr⟩
    have hsum_le : ∑ p ∈ S₂, Real.log (p : ℝ) ≤
        ∑ p ∈ primesLE ⌊Real.sqrt (3 * (q : ℝ))⌋₊, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
    have htheta_sq : ∑ p ∈ primesLE ⌊Real.sqrt (3 * (q : ℝ))⌋₊, Real.log (p : ℝ) =
        Chebyshev.theta (Real.sqrt (3 * (q : ℝ))) :=
      (Chebyshev.theta_eq_sum_primesLE (Real.sqrt (3 * (q : ℝ)))).symm
    have hcheb := Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg (3 * (q : ℝ)))
    have hsq_mul : Real.sqrt (3 * (q : ℝ)) = Real.sqrt 3 * Real.sqrt (q : ℝ) :=
      Real.sqrt_mul (by norm_num) (q : ℝ)
    calc ∑ p ∈ S₂, Real.log (p : ℝ)
        ≤ Chebyshev.theta (Real.sqrt (3 * (q : ℝ))) := hsum_le.trans_eq htheta_sq
      _ ≤ Real.log 4 * Real.sqrt (3 * (q : ℝ)) := hcheb
      _ = (Real.log 4 * Real.sqrt 3) * Real.sqrt (q : ℝ) := by rw [hsq_mul]; ring
  have hS₃_bound : ∑ p ∈ S₃, ((a p : ℝ) - 2) * Real.log (p : ℝ) ≤ 70 * Real.sqrt (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    let R := Finset.range (⌊4 * (q : ℝ) ^ (3 / 8 : ℝ)⌋₊ + 1)
    have hsub : S₃ ⊆ R := fun p hp ↦ by
      have hpS := (Finset.mem_filter.mp hp).1
      have ha3 := (Finset.mem_filter.mp hp).2
      have hp_pr := prime_of_mem_primesLE (Finset.mem_of_mem_erase hpS)
      have hp_lt := (high_exp_prime_bounds hq hq3 hp_pr ha3).1
      exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_floor hp_lt.le) (Nat.lt_succ_self _))
    have hterm_le : ∀ p ∈ S₃, ((a p : ℝ) - 2) * Real.log (p : ℝ) ≤ 14 * (q : ℝ) ^ (1 / 8 : ℝ) :=
      fun p hp ↦ by
        have hpS := (Finset.mem_filter.mp hp).1
        have ha3 := (Finset.mem_filter.mp hp).2
        have hp_pr := prime_of_mem_primesLE (Finset.mem_of_mem_erase hpS)
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have hle1 : ((a p : ℝ) - 2) * Real.log (p : ℝ) ≤ (a p : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlogp
        exact hle1.trans (high_exp_prime_bounds hq hq3 hp_pr ha3).2
    have hsum1 : ∑ p ∈ S₃, ((a p : ℝ) - 2) * Real.log (p : ℝ) ≤
        (S₃.card : ℝ) * (14 * (q : ℝ) ^ (1 / 8 : ℝ)) := by
      have := Finset.sum_le_sum hterm_le
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hcard : (S₃.card : ℝ) ≤ 5 * (q : ℝ) ^ (3 / 8 : ℝ) := by
      have hc1 : S₃.card ≤ R.card := Finset.card_le_card hsub
      have hc2 : (R.card : ℝ) ≤ 4 * (q : ℝ) ^ (3 / 8 : ℝ) + 1 := by
        simp only [R, Finset.card_range, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) ^ (3 / 8 : ℝ))]
      have hge1 : (1 : ℝ) ≤ (q : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hq_r (by norm_num)
      exact (Nat.cast_le.mpr hc1).trans (by linarith)
    have hq_sqrt : (q : ℝ) ^ (3 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt (q : ℝ) := by
      rw [← Real.rpow_add hq_pos, Real.sqrt_eq_rpow]
      norm_num
    have hB_nonneg : (0 : ℝ) ≤ 14 * (q : ℝ) ^ (1 / 8 : ℝ) := by positivity
    calc ∑ p ∈ S₃, ((a p : ℝ) - 2) * Real.log (p : ℝ)
        ≤ (S₃.card : ℝ) * (14 * (q : ℝ) ^ (1 / 8 : ℝ)) := hsum1
      _ ≤ (5 * (q : ℝ) ^ (3 / 8 : ℝ)) * (14 * (q : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard hB_nonneg
      _ = 70 * ((q : ℝ) ^ (3 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = 70 * Real.sqrt (q : ℝ) := by rw [hq_sqrt]
  linarith

end ChebyshevSandwich

section WuCA3Step

private lemma caCriticalParam_lt_of_rat_sep {p a q b : ℕ} (r₁ s₁ r₂ s₂ : ℕ)
    (hp : p.Prime) (ha : 1 ≤ a) (hq : q.Prime) (hb : 1 ≤ b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h1 : (p ^ (a + 1) - 1) ^ s₁ ≤ p ^ r₁ * (p ^ (a + 1) - p) ^ s₁)
    (h2 : q ^ r₂ * (q ^ (b + 1) - q) ^ s₂ ≤ (q ^ (b + 1) - 1) ^ s₂)
    (hrat : (r₁ : ℝ) / (s₁ : ℝ) < (r₂ : ℝ) / (s₂ : ℝ)) :
    caCriticalParam p a < caCriticalParam q b :=
  ((caCriticalParam_le_rat_div_iff hp ha hs₁).mpr h1).trans_lt
    (hrat.trans_le ((rat_div_le_caCriticalParam_iff hq hb hs₂).mpr h2))

/-- **Wu's tied-prime separation**: if a prime $r < q$ belongs to
`caTiedPrimes (caCriticalParam q 1)`, then $3 r < q$. -/
theorem three_mul_lt_of_mem_caTiedPrimes_one {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hrq : r < q) (hmem : r ∈ caTiedPrimes (caCriticalParam q 1)) :
    3 * r < q := by
  rw [caTiedPrimes_def] at hmem
  obtain ⟨_, a, ha, heq⟩ := hmem
  have ha2 : 2 ≤ a := by
    by_contra! ha_lt
    have ha1 : a = 1 := by omega
    subst ha1
    have hlt := caCriticalParam_strictAnti_left hr hq hrq le_rfl
    linarith
  have hle_two : caCriticalParam q 1 ≤ caCriticalParam r 2 := by
    rw [← heq]
    rcases eq_or_lt_of_le ha2 with rfl | hgt
    · exact le_rfl
    · exact (caCriticalParam_strictAnti_right hr (by decide) hgt).le
  by_contra! hle_3r
  have hr_cases : r = 2 ∨ r = 3 ∨ 5 ≤ r := by
    have h2 := hr.two_le
    by_cases hlt5 : r < 5
    · interval_cases r
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hr (by decide)
    · exact Or.inr (Or.inr (by omega))
  rcases hr_cases with rfl | rfl | hr5
  · interval_cases q
    · have hsep : caCriticalParam 2 2 < caCriticalParam 3 1 :=
        caCriticalParam_lt_of_rat_sep 3 13 1 4 Nat.prime_two (by decide) Nat.prime_three
          (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · exact absurd hq (by decide)
    · rcases eq_or_lt_of_le ha2 with rfl | ha3
      · have hsep : caCriticalParam 5 1 < caCriticalParam 2 2 :=
          caCriticalParam_lt_of_rat_sep 1 8 1 5 Nat.prime_five (by decide) Nat.prime_two
            (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        linarith
      · have hsep : caCriticalParam 2 3 < caCriticalParam 5 1 :=
          caCriticalParam_lt_of_rat_sep 1 10 1 9 Nat.prime_two (by decide) Nat.prime_five
            (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        have h3 : caCriticalParam 2 a ≤ caCriticalParam 2 3 := by
          rcases eq_or_lt_of_le (by omega : 3 ≤ a) with rfl | hgt
          · exact le_rfl
          · exact (caCriticalParam_strictAnti_right Nat.prime_two (by decide) hgt).le
        linarith
    · exact absurd hq (by decide)
  · interval_cases q
    · exact absurd hq (by decide)
    · have hsep : caCriticalParam 3 2 < caCriticalParam 5 1 :=
        caCriticalParam_lt_of_rat_sep 1 13 1 10 Nat.prime_three (by decide) Nat.prime_five
          (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · exact absurd hq (by decide)
    · rcases eq_or_lt_of_le ha2 with rfl | ha3
      · have hsep : caCriticalParam 7 1 < caCriticalParam 3 2 :=
          caCriticalParam_lt_of_rat_sep 2 29 1 14 (by decide) (by decide) Nat.prime_three
            (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        linarith
      · have hsep : caCriticalParam 3 3 < caCriticalParam 7 1 :=
          caCriticalParam_lt_of_rat_sep 1 20 1 15 Nat.prime_three (by decide) (by decide)
            (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        have h3 : caCriticalParam 3 a ≤ caCriticalParam 3 3 := by
          rcases eq_or_lt_of_le (by omega : 3 ≤ a) with rfl | hgt
          · exact le_rfl
          · exact (caCriticalParam_strictAnti_right Nat.prime_three (by decide) hgt).le
        linarith
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
  · have hinv_lt : 1 / (((q : ℝ) + 1) * Real.log (q : ℝ)) <
        1 / ((r : ℝ) * ((r : ℝ) + 1) * Real.log (r : ℝ)) :=
      (inv_mul_log_le_caCriticalParam_one hq).trans_lt
        (hle_two.trans_lt (caCriticalParam_two_lt hr))
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast hr.one_lt)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hprod_lt : (r : ℝ) * ((r : ℝ) + 1) * Real.log (r : ℝ) <
        ((q : ℝ) + 1) * Real.log (q : ℝ) :=
      (_root_.one_div_lt_one_div (by positivity) (by positivity)).mp hinv_lt
    have hq_le_r : (q : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hle_3r
    have hlog_qr : Real.log (q : ℝ) ≤ Real.log (3 * (r : ℝ)) :=
      Real.log_le_log hq_pos hq_le_r
    have hlog5_gt : (8 / 5 : ℝ) < Real.log (r : ℝ) := by
      have h5 : Real.log 5 ≤ Real.log (r : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hr5)
      linarith [Real.log_five_gt_d9]
    have hlog3_lt : Real.log (3 * (r : ℝ)) < (15 / 8 : ℝ) * Real.log (r : ℝ) := by
      rw [Real.log_mul (by norm_num) hr_pos.ne']
      linarith [Real.log_three_lt_d9]
    have hr_r : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
    have hpoly : (3 * (r : ℝ) + 1) * (15 / 8 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) := by nlinarith
    have h1 : ((q : ℝ) + 1) * Real.log (q : ℝ) <
        (3 * (r : ℝ) + 1) * ((15 / 8 : ℝ) * Real.log (r : ℝ)) :=
      lt_of_le_of_lt
        (mul_le_mul (by linarith) hlog_qr hlogq.le (by positivity))
        (mul_lt_mul_of_pos_left hlog3_lt (by positivity))
    have h2 : (3 * (r : ℝ) + 1) * ((15 / 8 : ℝ) * Real.log (r : ℝ)) ≤
        (r : ℝ) * ((r : ℝ) + 1) * Real.log (r : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpoly hlogr.le
      linarith
    linarith

/-- **Exponential-ratio Robin-quotient increase criterion**: if $N \ge 3$, $M > 0$, $q$ is prime
with $q \le \log N$ and $\varepsilon(q, 1) \le \varepsilon$, $\mathrm{caScore}(\varepsilon, N) \le
\mathrm{caScore}(\varepsilon, M)$, and $M / N > e$, then $G(N) < G(M)$. -/
theorem robinQuotient_lt_of_caScore_le_of_ratio_gt_exp_one {ε : ℝ} {N M q : ℕ}
    (hN3 : 3 ≤ N) (hM : 0 < M) (hq : q.Prime) (hq_log : (q : ℝ) ≤ Real.log (N : ℝ))
    (hε : caCriticalParam q 1 ≤ ε) (hscore : caScore ε N ≤ caScore ε M)
    (hratio : Real.exp 1 < (M : ℝ) / (N : ℝ)) :
    N.robinQuotient < M.robinQuotient := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set x := Real.log (N : ℝ)
  set c := Real.log ((M : ℝ) / (N : ℝ))
  have hx_ge : (2 : ℝ) ≤ x := hq_r.trans hq_log
  have hx_pos : 0 < x := by linarith
  have hc_gt1 : 1 < c := (Real.lt_log_iff_exp_lt (_root_.div_pos hM_pos hN_pos)).mpr hratio
  have hc_pos : 0 < c := by linarith
  have hlogM_eq : Real.log (M : ℝ) = x + c := by
    simp only [x, c]
    rw [Real.log_div hM_pos.ne' hN_pos.ne']
    ring
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlogxc_pos : 0 < Real.log (x + c) := Real.log_pos (by linarith)
  have hstep1 : Real.log (x + c) / Real.log x ≤
      1 + Real.log (1 + c / (q : ℝ)) / Real.log (q : ℝ) := by
    have hcx_pos : 0 < c / x := _root_.div_pos hc_pos hx_pos
    have hcq_pos : 0 < c / (q : ℝ) := _root_.div_pos hc_pos hq_pos
    have hsplit : Real.log (x + c) / Real.log x = 1 + Real.log (1 + c / x) / Real.log x := by
      have hxc : x + c = x * (1 + c / x) := by field_simp [hx_pos.ne']
      rw [hxc, Real.log_mul hx_pos.ne' (by linarith), add_div, div_self hlogx_pos.ne']
    have hnum_le : Real.log (1 + c / x) ≤ Real.log (1 + c / (q : ℝ)) := by
      refine Real.log_le_log (by linarith) ?_
      have := div_le_div_of_nonneg_left hc_pos.le hq_pos hq_log
      linarith
    have hnum_nonneg : 0 ≤ Real.log (1 + c / x) := Real.log_nonneg (by linarith)
    have hnum_q_nonneg : 0 ≤ Real.log (1 + c / (q : ℝ)) := Real.log_nonneg (by linarith)
    have hden_le : Real.log (q : ℝ) ≤ Real.log x := Real.log_le_log hq_pos hq_log
    have hfrac : Real.log (1 + c / x) / Real.log x ≤
        Real.log (1 + c / (q : ℝ)) / Real.log (q : ℝ) :=
      div_le_div₀ hnum_q_nonneg hnum_le hlogq_pos hden_le
    linarith
  have hstep2 : Real.log (1 + c / (q : ℝ)) < c * Real.log (1 + 1 / (q : ℝ)) := by
    have h1q_pos : 0 < 1 / (q : ℝ) := one_div_pos.mpr hq_pos
    have hcq_pos : 0 < c / (q : ℝ) := _root_.div_pos hc_pos hq_pos
    set u := c * Real.log (1 + 1 / (q : ℝ))
    have hlog1q_pos : 0 < Real.log (1 + 1 / (q : ℝ)) := Real.log_pos (by linarith)
    have hu_pos : 0 < u := mul_pos hc_pos hlog1q_pos
    have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u) hu_pos.ne
      (show 0 < 1 - 1 / c by rw [sub_pos, div_lt_one hc_pos]; exact hc_gt1)
      (one_div_pos.mpr hc_pos) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hcomb : 1 / c * u = Real.log (1 + 1 / (q : ℝ)) := by
      simp only [u]
      field_simp [hc_pos.ne']
    rw [hcomb, Real.exp_log (by linarith)] at hconv
    have hexp_gt : 1 + c / (q : ℝ) < Real.exp u := by
      have hsub : 1 / (q : ℝ) < 1 / c * (Real.exp u - 1) := by linarith
      have hmul := mul_lt_mul_of_pos_left hsub hc_pos
      have hl : c * (1 / (q : ℝ)) = c / (q : ℝ) := by ring
      have hr : c * (1 / c * (Real.exp u - 1)) = Real.exp u - 1 := by
        field_simp [hc_pos.ne']
      linarith
    exact (Real.log_lt_iff_lt_exp (by linarith)).mpr hexp_gt
  have hstep3 : 1 + Real.log (1 + c / (q : ℝ)) / Real.log (q : ℝ) <
      ((M : ℝ) / (N : ℝ)) ^ ε := by
    have hdiv_lt : Real.log (1 + c / (q : ℝ)) / Real.log (q : ℝ) < c * caCriticalParam q 1 := by
      rw [caCriticalParam_one hq, mul_div_assoc']
      exact div_lt_div_of_pos_right hstep2 hlogq_pos
    have hce_pos : 0 < c * ε := mul_pos hc_pos ((caCriticalParam_pos hq le_rfl).trans_le hε)
    have hexp_eq : Real.exp (c * ε) = ((M : ℝ) / (N : ℝ)) ^ ε := by
      rw [Real.rpow_def_of_pos (_root_.div_pos hM_pos hN_pos)]
    calc 1 + Real.log (1 + c / (q : ℝ)) / Real.log (q : ℝ)
        < 1 + c * caCriticalParam q 1 := by linarith
      _ ≤ 1 + c * ε := by linarith [mul_le_mul_of_nonneg_left hε hc_pos.le]
      _ < Real.exp (c * ε) := by linarith [Real.add_one_lt_exp hce_pos.ne']
      _ = ((M : ℝ) / (N : ℝ)) ^ ε := hexp_eq
  have hscore_ratio : ((M : ℝ) / (N : ℝ)) ^ ε ≤
      (M.abundancyIndex : ℝ) / (N.abundancyIndex : ℝ) := by
    have hIN_pos : (0 : ℝ) < (N.abundancyIndex : ℝ) := by
      exact_mod_cast abundancyIndex_pos (by omega)
    have hIM_pos : (0 : ℝ) < (M.abundancyIndex : ℝ) := by exact_mod_cast abundancyIndex_pos hM
    have hrN_pos : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN_pos ε
    have hrM_pos : 0 < (M : ℝ) ^ ε := Real.rpow_pos_of_pos hM_pos ε
    rw [caScore_def, caScore_def] at hscore
    rw [Real.div_rpow hM_pos.le hN_pos.le, div_le_div_iff₀ hrN_pos hIN_pos]
    have hcross := (div_le_div_iff₀ hrN_pos hrM_pos).mp hscore
    linarith
  have hfinal : Real.log (Real.log (M : ℝ)) / Real.log (Real.log (N : ℝ)) <
      (M.abundancyIndex : ℝ) / (N.abundancyIndex : ℝ) := by
    calc Real.log (Real.log (M : ℝ)) / Real.log (Real.log (N : ℝ))
        = Real.log (x + c) / Real.log x := by rw [hlogM_eq]
      _ < (M.abundancyIndex : ℝ) / (N.abundancyIndex : ℝ) :=
          hstep1.trans_lt (hstep3.trans_le hscore_ratio)
  have hIN_pos : (0 : ℝ) < (N.abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (by omega)
  rw [robinQuotient_def, robinQuotient_def, div_lt_div_iff₀ hlogx_pos (by rwa [hlogM_eq])]
  have hcross := (div_lt_div_iff₀ hlogx_pos hIN_pos).mp hfinal
  rw [← hlogM_eq] at hlogxc_pos
  linarith

/-- **Wu's $\mathrm{CA3}$ step-increase theorem**: if $N \in \mathrm{CA3}$ and $r \ge 3$ is prime
such that both $N$ and $r N$ maximize `caScore ε`, then $G(N) < G(r N)$. -/
theorem robinQuotient_lt_mul_prime_of_isCA3 {ε : ℝ} {N r : ℕ} (hca3 : N.IsCA3) (hr : r.Prime)
    (hr3 : 3 ≤ r) (hN_ca : IsColossallyAbundantAt ε N)
    (hN'_ca : IsColossallyAbundantAt ε (r * N)) :
    N.robinQuotient < (r * N).robinQuotient := by
  have hca3' := isCA3_def.mp hca3
  set q := nextPrime N.greatestPrimeFactor
  have hq : q.Prime := nextPrime_prime N.greatestPrimeFactor
  have hlt_q : N.greatestPrimeFactor < q := lt_nextPrime N.greatestPrimeFactor
  have hN_pos : 0 < N := hN_ca.pos
  have hq_ge3 : 3 ≤ q := by
    have hg2 : 2 ≤ N.greatestPrimeFactor := (greatestPrimeFactor_prime hca3'.2.1).two_le
    omega
  have hN3 : 3 ≤ N := by
    have hlog_ge : Real.exp 1 < Real.log (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge3
      linarith [Real.exp_one_lt_three, hca3'.2.2]
    have h1 : 1 < Real.log (N : ℝ) := by
      have := Real.exp_one_gt_two
      linarith
    have hexp_lt : Real.exp 1 < (N : ℝ) :=
      (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hN_pos)).mp h1
    have h2 : (2 : ℝ) < (N : ℝ) := Real.exp_one_gt_two.trans hexp_lt
    have h2n : 2 < N := by exact_mod_cast h2
    omega
  have hq_not_mem : q ∉ N.primeFactors := fun hmem ↦
    hlt_q.not_ge (le_greatestPrimeFactor_of_mem_primeFactors hmem)
  have hfac0 : N.factorization q = 0 :=
    Finsupp.notMem_support_iff.mp (support_factorization N ▸ hq_not_mem)
  have hε : caCriticalParam q 1 ≤ ε := by
    have h := ((isColossallyAbundantAt_iff_factorization hN_pos).mp hN_ca q hq).2
    rwa [hfac0, zero_add] at h
  have hratio : Real.exp 1 < ((r * N : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
    have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    exact Real.exp_one_lt_three.trans_le hr_r
  exact robinQuotient_lt_of_caScore_le_of_ratio_gt_exp_one hN3 (mul_pos hr.pos hN_pos) hq
    hca3'.2.2 hε (hN'_ca.le_caScore hN_pos) hratio

end WuCA3Step

end Nat
