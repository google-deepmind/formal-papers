module

public import PaperLib.NumberTheory.GaussSum.Basic

import PaperLib.NumberTheory.GaussSum.LinearQuadratic

/-!
# Modulus and Nonvanishing Criterion for Generalized Quadratic Gauss Sums

This module establishes the exact archimedean modulus and complete nonvanishing criterion for
the generalized quadratic Gauss sum $G(a, b, q) = \sum_{n=0}^{q-1} \exp(2\pi i (a n^2 + b n) / q)$
for $a, b \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $\gcd(|a|, q) = 1$:
- when $q$ is odd, $\|G(a, b, q)\| = \sqrt{q}$;
- when $q$ is even and $(q / 2) \not\equiv b \pmod{2}$, $G(a, b, q) = 0$;
- when $q$ is even and $(q / 2) \equiv b \pmod{2}$, $\|G(a, b, q)\| = \sqrt{2 q}$.

Combining the odd and even regimes yields the unified norm evaluation
`GaussSum.norm_genQuadGaussSum`, the exact nonvanishing equivalence
`GaussSum.genQuadGaussSum_ne_zero_iff` for $q > 0$, and the uniform upper bound
`GaussSum.norm_genQuadGaussSum_le` for all $q \in \mathbb{N}$.

## Main declarations

- `GaussSum.norm_genQuadGaussSum_of_odd`: exact modulus $\|G(a, b, q)\| = \sqrt{q}$ for odd $q$
  with $\gcd(|a|, q) = 1$.
- `GaussSum.genQuadGaussSum_eq_zero_of_even_of_half_not_modEq`: vanishing $G(a, b, q) = 0$ for
  even $q$ with $\gcd(|a|, q) = 1$ and $(q / 2) \bmod 2 \ne b \bmod 2$.
- `GaussSum.norm_genQuadGaussSum_of_even_of_half_modEq`: exact modulus
  $\|G(a, b, q)\| = \sqrt{2 q}$ for even $q$ with $\gcd(|a|, q) = 1$ and
  $(q / 2) \bmod 2 = b \bmod 2$.
- `GaussSum.norm_genQuadGaussSum`: unified branch formula for $\|G(a, b, q)\|$ across all
  $q \in \mathbb{N}$ with $\gcd(|a|, q) = 1$.
- `GaussSum.genQuadGaussSum_ne_zero_iff`: complete nonvanishing equivalence
  $G(a, b, q) \ne 0 \iff \mathrm{Odd}(q) \lor (\mathrm{Even}(q) \land (q/2) \bmod 2 = b \bmod 2)$
  for $q > 0$ and $\gcd(|a|, q) = 1$.
- `GaussSum.norm_genQuadGaussSum_le`: uniform upper bound $\|G(a, b, q)\| \le \sqrt{2 q}$ for all
  $q \in \mathbb{N}$ with $\gcd(|a|, q) = 1$.

## References

* Sama Arjika, Manuel Calixto, Julio Guerrero, *Quantum statistical properties of multiphoton
  hypergeometric coherent states and the discrete circle representation*, arXiv:1910.08180
  (2019) (source licensed under CC0 1.0).
-/

public section

namespace GaussSum

open Complex Finset
open scoped Real

/-! ### Auxiliary norm and parity lemmas -/

private lemma genQuadGaussSum_two_right (a b : ℤ) :
    genQuadGaussSum a b 2 = 1 + exp (π * I * ((a + b : ℤ) : ℂ)) := by
  rw [genQuadGaussSum_def, show (2 : ℤ).natAbs = 2 from rfl, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Int.cast_zero, zero_pow two_ne_zero,
    one_pow, mul_zero, mul_one, add_zero, zero_div, exp_zero]
  congr 2; push_cast; ring

private lemma norm_one_add_I : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
  have hsq : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  exact ((Real.sqrt_eq_iff_eq_sq zero_le_two (norm_nonneg _)).mpr hsq.symm).symm

private lemma norm_kroneckerSym_two_pow_left {v : ℕ} {M : ℤ} (hM : Odd M) :
    ‖(TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) M : ℂ)‖ = 1 := by
  have hgcd : (((2 ^ v : ℕ) : ℤ)).gcd M = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact (Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr hM)).pow_left v
  have hne : TauCeti.kroneckerSym ((2 ^ v : ℕ) : ℤ) M ≠ 0 :=
    mt TauCeti.kroneckerSym_eq_zero_iff.mp (not_not.mpr hgcd)
  rcases TauCeti.kroneckerSym_trichotomy ((2 ^ v : ℕ) : ℤ) M with h0 | h1 | hm1
  · exact absurd h0 hne
  · rw [h1, Int.cast_one, norm_one]
  · rw [hm1, Int.cast_neg, Int.cast_one, norm_neg, norm_one]

private lemma odd_two_adic_ordCompl {q : ℕ} (hq : 0 < q) : Odd (ordCompl[2] q) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hq.ne'

private lemma half_emod_two_of_two_pow_mul {v m : ℕ} (hv : 1 ≤ v) (hm : Odd m) :
    (((2 ^ v * m : ℕ) : ℤ) / 2) % 2 = if v = 1 then 1 else 0 := by
  obtain ⟨r, rfl⟩ := hm
  rcases eq_or_ne v 1 with rfl | hv_ne
  · rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right hv_ne]
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
    have hhalf : (((2 ^ (k + 2) * (2 * r + 1) : ℕ) : ℤ) / 2) =
        2 * ((2 ^ k * (2 * r + 1) : ℕ) : ℤ) := by
      rw [show 2 ^ (k + 2) * (2 * r + 1) = 2 * (2 * (2 ^ k * (2 * r + 1))) by ring]
      push_cast
      exact Int.mul_ediv_cancel_left _ (by decide)
    rw [hhalf, Int.mul_emod_right]

/-! ### Case-by-case modulus and vanishing theorems -/

/-- Exact archimedean modulus for `GaussSum.genQuadGaussSum` at odd modulus $q$: if $q$ is odd and
$\gcd(|a|, q) = 1$, then $\|G(a, b, q)\| = \sqrt{q}$. -/
theorem norm_genQuadGaussSum_of_odd {a : ℤ} (b : ℤ) {q : ℕ} (hq : Odd q)
    (ha : Nat.Coprime a.natAbs q) :
    ‖genQuadGaussSum a b (q : ℤ)‖ = Real.sqrt q := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  have hlin : genQuadGaussSum a b (q : ℤ) = linQuadGaussSum a b q := by
    rw [genQuadGaussSum_natCast_eq_sum_zmod, linQuadGaussSum_eq_sum_stdAddChar]
    exact Fintype.sum_congr _ _ fun x ↦ by rw [add_comm]
  rw [hlin, norm_linQuadGaussSum_of_odd b hq ha]

/-- Vanishing criterion for `GaussSum.genQuadGaussSum` at even modulus $q$: if $q$ is even,
$\gcd(|a|, q) = 1$, and $(q / 2) \bmod 2 \ne b \bmod 2$, then $G(a, b, q) = 0$. -/
theorem genQuadGaussSum_eq_zero_of_even_of_half_not_modEq {a b : ℤ} {q : ℕ} (hq : Even q)
    (ha : Nat.Coprime a.natAbs q) (hb : (q / 2 : ℤ) % 2 ≠ b % 2) :
    genQuadGaussSum a b (q : ℤ) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
  set v : ℕ := q.factorization 2
  set m : ℕ := ordCompl[2] q
  have hdecomp : 2 ^ v * m = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hm_odd : Odd m := odd_two_adic_ordCompl hq_pos
  have hv1 : 1 ≤ v := by
    by_contra hlt
    have hv0 : v = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hdecomp
    rw [← hdecomp] at hq
    exact Nat.not_even_iff_odd.mpr hm_odd hq
  have ha_odd : Odd a := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
    (ha.coprime_dvd_right (even_iff_two_dvd.mp hq)))
  have hhalf := half_emod_two_of_two_pow_mul hv1 hm_odd
  rw [hdecomp] at hhalf
  rcases eq_or_ne v 1 with hv_eq | hv_ne
  · rw [ite_eq_left hv_eq] at hhalf
    have hbeven : Even b := Int.even_iff.mpr (by omega)
    have hcop_2m : Nat.Coprime (2 ^ v) m := (Nat.coprime_two_left.mpr hm_odd).pow_left v
    rw [← hdecomp, genQuadGaussSum_mul_right_nat a b hcop_2m, hv_eq, pow_one,
      show ((2 : ℕ) : ℤ) = 2 from rfl, genQuadGaussSum_two_right]
    have hm_oddZ : Odd (m : ℤ) := (Int.odd_natCast m).mpr hm_odd
    have hsum_odd : Odd (a * (m : ℤ) + b) := (ha_odd.mul hm_oddZ).add_even hbeven
    obtain ⟨k, hk⟩ := hsum_odd
    rw [hk, show π * I * ((2 * k + 1 : ℤ) : ℂ) = π * I + (k : ℂ) * (2 * π * I) by
        push_cast; ring,
      exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I]
    ring
  · rw [ite_eq_right hv_ne] at hhalf
    have hbodd : Odd b := Int.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
    have h4_dvd : (4 : ℤ) ∣ (q : ℤ) := by
      refine ⟨(2 ^ k * m : ℕ), ?_⟩
      rw [← hdecomp, hk]
      push_cast
      ring
    exact genQuadGaussSum_eq_zero_of_four_dvd_of_odd (Int.natCast_ne_zero.mpr hq0) h4_dvd hbodd

/-- Exact archimedean modulus for `GaussSum.genQuadGaussSum` at even modulus $q$: if $q$ is even,
$\gcd(|a|, q) = 1$, and $(q / 2) \bmod 2 = b \bmod 2$, then $\|G(a, b, q)\| = \sqrt{2 q}$. -/
theorem norm_genQuadGaussSum_of_even_of_half_modEq {a b : ℤ} {q : ℕ} (hq : Even q)
    (ha : Nat.Coprime a.natAbs q) (hb : (q / 2 : ℤ) % 2 = b % 2) :
    ‖genQuadGaussSum a b (q : ℤ)‖ = Real.sqrt (2 * q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
  set v : ℕ := q.factorization 2
  set m : ℕ := ordCompl[2] q
  have hdecomp : 2 ^ v * m = q := Nat.ordProj_mul_ordCompl_eq_self q 2
  have hm_odd : Odd m := odd_two_adic_ordCompl hq_pos
  have hv1 : 1 ≤ v := by
    by_contra hlt
    have hv0 : v = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hdecomp
    rw [← hdecomp] at hq
    exact Nat.not_even_iff_odd.mpr hm_odd hq
  have ha_odd : Odd a := Int.natAbs_odd.mp (Nat.coprime_two_right.mp
    (ha.coprime_dvd_right (even_iff_two_dvd.mp hq)))
  have hm_oddZ : Odd (m : ℤ) := (Int.odd_natCast m).mpr hm_odd
  have hM_odd : Odd (a * (m : ℤ)) := ha_odd.mul hm_oddZ
  have hcop_2m : Nat.Coprime (2 ^ v) m := (Nat.coprime_two_left.mpr hm_odd).pow_left v
  have ha_m : Nat.Coprime a.natAbs m := ha.coprime_dvd_right ⟨2 ^ v, by rw [mul_comm, hdecomp]⟩
  have ha2v_m : Nat.Coprime (a * ((2 ^ v : ℕ) : ℤ)).natAbs m := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact ha_m.mul_left hcop_2m
  have hodd_norm : ‖genQuadGaussSum (a * ((2 ^ v : ℕ) : ℤ)) b (m : ℤ)‖ = Real.sqrt m :=
    norm_genQuadGaussSum_of_odd b hm_odd ha2v_m
  have hdyadic_norm :
      ‖genQuadGaussSum (a * (m : ℤ)) b ((2 ^ v : ℕ) : ℤ)‖ = Real.sqrt (2 * (2 ^ v : ℕ)) := by
    have hhalf := half_emod_two_of_two_pow_mul hv1 hm_odd
    rw [hdecomp] at hhalf
    rcases eq_or_ne v 1 with hv_eq | hv_ne
    · rw [ite_eq_left hv_eq] at hhalf
      have hbodd : Odd b := Int.odd_iff.mpr (by omega)
      obtain ⟨k, hk⟩ := hM_odd.add_odd hbodd
      rw [hv_eq, pow_one, show ((2 : ℕ) : ℤ) = 2 from rfl, genQuadGaussSum_two_right, hk,
        show π * I * ((k + k : ℤ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring,
        exp_int_mul_two_pi_mul_I]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    · rw [ite_eq_right hv_ne] at hhalf
      have hv2 : 2 ≤ v := by omega
      obtain ⟨b₀, hb₀⟩ : Even b := Int.even_iff.mpr (by omega)
      have hb_eq : b = 2 * b₀ := by omega
      have : NeZero (2 ^ v) := ⟨by positivity⟩
      have hunit : IsUnit ((a * (m : ℤ) : ℤ) : ZMod (2 ^ v)) := by
        have habs : IsUnit ((a * (m : ℤ)).natAbs : ZMod (2 ^ v)) :=
          (ZMod.isUnit_iff_coprime _ (2 ^ v)).mpr
            ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hM_odd)).pow_right v)
        rcases Int.natAbs_eq (a * (m : ℤ)) with h | h <;> rw [h]
        · simpa using habs
        · simpa using habs.neg
      obtain ⟨u, hu⟩ := hunit
      let Mbar : ℤ := (((u⁻¹ : (ZMod (2 ^ v))ˣ) : ZMod (2 ^ v)).val : ℤ)
      have hinv : (a * (m : ℤ)) * Mbar ≡ 1 [ZMOD (2 ^ v : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp [Mbar, hu]
      rw [hb_eq, genQuadGaussSum_two_pow_even_linear hv2 hM_odd hinv b₀]
      simp only [norm_mul, norm_one_add_I, norm_modAddExp, mul_one, norm_inv,
        norm_oddGaussSign hM_odd, inv_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_kroneckerSym_two_pow_left hM_odd,
        ← Real.sqrt_mul zero_le_two]
  rw [← hdecomp, genQuadGaussSum_mul_right_nat a b hcop_2m, norm_mul, hdyadic_norm, hodd_norm,
    ← Real.sqrt_mul (by positivity)]
  push_cast
  ring_nf

/-! ### Unified modulus formula, nonvanishing criterion, and uniform bound -/

/-- Unified modulus formula for `GaussSum.genQuadGaussSum`: for all $a, b \in \mathbb{Z}$ and
$q \in \mathbb{N}$ with $\gcd(|a|, q) = 1$,
$\|G(a, b, q)\|$ equals $\sqrt{q}$ when $q$ is odd, $\sqrt{2 q}$ when $q$ is even and
$(q / 2) \bmod 2 = b \bmod 2$, and $0$ otherwise. -/
theorem norm_genQuadGaussSum {a : ℤ} (b : ℤ) {q : ℕ} (ha : Nat.Coprime a.natAbs q) :
    ‖genQuadGaussSum a b (q : ℤ)‖ =
      if q % 2 = 1 then Real.sqrt q
      else if (q / 2 : ℤ) % 2 = b % 2 then Real.sqrt (2 * q) else 0 := by
  by_cases hodd : q % 2 = 1
  · rw [ite_eq_left hodd]
    exact norm_genQuadGaussSum_of_odd b (Nat.odd_iff.mpr hodd) ha
  · have heven : Even q := Nat.even_iff.mpr (by omega)
    rw [ite_eq_right hodd]
    by_cases hb : (q / 2 : ℤ) % 2 = b % 2
    · rw [ite_eq_left hb]
      exact norm_genQuadGaussSum_of_even_of_half_modEq heven ha hb
    · rw [ite_eq_right hb, genQuadGaussSum_eq_zero_of_even_of_half_not_modEq heven ha hb,
        norm_zero]

/-- Complete nonvanishing criterion for `GaussSum.genQuadGaussSum`: for $q > 0$ and
$\gcd(|a|, q) = 1$, $G(a, b, q) \ne 0$ if and only if $q$ is odd or $q$ is even with
$(q / 2) \bmod 2 = b \bmod 2$. -/
theorem genQuadGaussSum_ne_zero_iff {a b : ℤ} {q : ℕ} (hq : 0 < q)
    (ha : Nat.Coprime a.natAbs q) :
    genQuadGaussSum a b (q : ℤ) ≠ 0 ↔ Odd q ∨ (Even q ∧ (q / 2 : ℤ) % 2 = b % 2) := by
  rw [← norm_ne_zero_iff, norm_genQuadGaussSum b ha]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  by_cases hodd : q % 2 = 1
  · have hq_odd : Odd q := Nat.odd_iff.mpr hodd
    rw [ite_eq_left hodd]
    simp [hq_odd, (Real.sqrt_pos.mpr hq_pos).ne']
  · have hq_even : Even q := Nat.even_iff.mpr (by omega)
    rw [ite_eq_right hodd]
    by_cases hb : (q / 2 : ℤ) % 2 = b % 2
    · rw [ite_eq_left hb]
      simp [hq_even, hb, hq.ne']
    · rw [ite_eq_right hb]
      simp [Nat.not_odd_iff_even.mpr hq_even, hb]

/-- Uniform archimedean upper bound for `GaussSum.genQuadGaussSum`: for all $a, b \in \mathbb{Z}$
and all $q \in \mathbb{N}$ with $\gcd(|a|, q) = 1$, $\|G(a, b, q)\| \le \sqrt{2 q}$. -/
theorem norm_genQuadGaussSum_le {a : ℤ} (b : ℤ) {q : ℕ} (ha : Nat.Coprime a.natAbs q) :
    ‖genQuadGaussSum a b (q : ℤ)‖ ≤ Real.sqrt (2 * q) := by
  rw [norm_genQuadGaussSum b ha]
  split_ifs
  · exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) q])
  · exact le_rfl
  · exact Real.sqrt_nonneg _

end GaussSum
