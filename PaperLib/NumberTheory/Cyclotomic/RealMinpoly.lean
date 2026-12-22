module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import PaperLib.NumberTheory.AlgebraicIntegers.CosineMinpoly
public import TauCeti.Analysis.Polynomial.L1Norm

import PaperLib.NumberTheory.Cyclotomic.Evaluation
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Minimal Polynomials of $2\cos(2\pi/n)$ and Cyclotomic $\ell^1$-Norm Bounds

Reusable theory for $\Psi_n = \mathrm{minpoly}\,\mathbb{Q}\,(2\cos(2\pi/n))$:
integrality and $\mathbb{Z} \to \mathbb{Q}$ descent, Lehmer's identity
$\Psi_n(z + z^{-1}) = z^{-\varphi(n)/2}\Phi_n(z)$, Watkins--Zeitlin factorization,
Galois conjugacy of $2\cos(2\pi a/d)$, discriminant bounds
$1 \le \lvert \mathrm{discr}(\Psi_n) \rvert \le n^{\varphi(n)/2}$,
Fouvry--Waldschmidt's $\ell^1$-norm bound $\|\Phi_n\|_1 \le n^{\tau(n)/2}$,
and divisor--totient asymptotic limits, with concrete witnesses at $n = 5, 6, 7$.

## Main declarations

- `Real.isIntegral_two_mul_cos_two_pi_mul_div`, `Real.isIntegral_two_mul_sin_two_pi_div`,
  `Polynomial.map_minpoly_int_two_mul_cos_two_pi_div`,
  `Polynomial.map_minpoly_int_two_mul_sin_two_pi_div`
- `Polynomial.natDegree_minpoly_two_mul_cos_two_pi_div`,
  `Polynomial.minpoly_two_mul_cos_two_pi_div_map_real`,
  `Polynomial.eval_minpoly_two_mul_cos_add_inv`,
  `Polynomial.minpoly_two_mul_cos_two_pi_mul_div_eq`
- `Polynomial.one_le_abs_discr_minpoly_int_two_mul_cos`,
  `Polynomial.abs_discr_minpoly_int_two_mul_cos_le`
- `Polynomial.l1Norm_cyclotomic_le`, `Polynomial.prod_l1Norm_cyclotomic_le`,
  `Nat.tendsto_card_divisors_sq_mul_log_div_totient`,
  `Nat.tendsto_card_divisors_mul_log_div_totient`,
  `Nat.tendsto_rpow_inv_half_totient_sub_one`

## References

* Anton Mosunov, *On the Area of the Fundamental Region of a Binary Form Associated with
  Algebraic Trigonometric Quantities*, arXiv:2012.13274 (2020) (source licensed under CC BY
  4.0).
-/

public section

open scoped ArithmeticFunction.Moebius BigOperators

/-! ### Section 1: Integrality and Minimal Polynomial Descent -/

section IntegralityAndDescent

namespace Real

/-- For every integer $a$ and nonzero natural number $n$, $2\cos(2\pi a / n)$ is integral
over $\mathbb{Z}$. -/
theorem isIntegral_two_mul_cos_two_pi_mul_div (a : ℤ) {n : ℕ} (hn : n ≠ 0) :
    IsIntegral ℤ (2 * Real.cos (2 * Real.pi * a / n)) := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [show 2 * Real.pi * (a : ℝ) / (n : ℝ) = ((2 * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) * Real.pi by
    push_cast; field_simp [hnQ]]
  exact Real.isIntegral_two_mul_cos_rat_mul_pi (2 * (a : ℚ) / (n : ℚ))

/-- For every nonzero natural number $n$, $2\sin(2\pi / n)$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_two_mul_sin_two_pi_div {n : ℕ} (hn : n ≠ 0) :
    IsIntegral ℤ (2 * Real.sin (2 * Real.pi / n)) := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [show 2 * Real.pi / (n : ℝ) = ((2 / (n : ℚ) : ℚ) : ℝ) * Real.pi by
    push_cast; field_simp [hnQ]]
  exact Real.isIntegral_two_mul_sin_rat_mul_pi (2 / (n : ℚ))

end Real

namespace Polynomial

/-- For $n \ne 0$, base change $\mathbb{Z}[X] \to \mathbb{Q}[X]$ maps
$\mathrm{minpoly}\,\mathbb{Z}\,(2\cos(2\pi/n))$ to
$\mathrm{minpoly}\,\mathbb{Q}\,(2\cos(2\pi/n))$. -/
theorem map_minpoly_int_two_mul_cos_two_pi_div {n : ℕ} (hn : n ≠ 0) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (Int.castRingHom ℚ) =
      minpoly ℚ (2 * Real.cos (2 * Real.pi / n)) :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
    (by simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 hn)).symm

/-- For $n \ne 0$, base change $\mathbb{Z}[X] \to \mathbb{Q}[X]$ maps
$\mathrm{minpoly}\,\mathbb{Z}\,(2\sin(2\pi/n))$ to
$\mathrm{minpoly}\,\mathbb{Q}\,(2\sin(2\pi/n))$. -/
theorem map_minpoly_int_two_mul_sin_two_pi_div {n : ℕ} (hn : n ≠ 0) :
    (minpoly ℤ (2 * Real.sin (2 * Real.pi / n))).map (Int.castRingHom ℚ) =
      minpoly ℚ (2 * Real.sin (2 * Real.pi / n)) :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
    (Real.isIntegral_two_mul_sin_two_pi_div hn)).symm

end Polynomial

end IntegralityAndDescent

/-! ### Section 2: Lehmer's Identity, Degree, Watkins--Zeitlin Product Formula, and Conjugacy -/

section LehmerAndWatkinsZeitlin

namespace Polynomial

private noncomputable def joukowskyLift {R : Type*} [CommRing R] (d : ℕ) (P : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (d + 1), C (P.coeff j) * (X ^ 2 + 1) ^ j * X ^ (d - j)

private lemma eval_joukowskyLift {K : Type*} [Field K] {d : ℕ} {P : K[X]}
    (hdeg : P.natDegree ≤ d) {z : K} (hz : z ≠ 0) :
    (joukowskyLift d P).eval z = z ^ d * P.eval (z + z⁻¹) := by
  rw [joukowskyLift, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [show z + z⁻¹ = (z ^ 2 + 1) * z⁻¹ by field_simp [hz], mul_pow, inv_pow,
    ← show z ^ d * (z ^ j)⁻¹ = z ^ (d - j) by
      rw [← pow_sub_mul_pow z hjd, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hz), mul_one]]
  ring

private lemma map_joukowskyLift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (P : R[X]) : (joukowskyLift d P).map f = joukowskyLift d (P.map f) := by
  simp [joukowskyLift, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]

private lemma joukowskyLift_monic {R : Type*} [CommRing R] [Nontrivial R] {P : R[X]}
    (hP : P.Monic) : (joukowskyLift P.natDegree P).Monic ∧
      (joukowskyLift P.natDegree P).natDegree = 2 * P.natDegree := by
  set d := P.natDegree
  have hsplit : joukowskyLift d P =
      (∑ j ∈ Finset.range d, C (P.coeff j) * (X ^ 2 + 1) ^ j * X ^ (d - j)) +
        (X ^ 2 + 1) ^ d := by
    rw [joukowskyLift, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      hP.coeff_natDegree, C_1, one_mul]
  have hsq_m : (X ^ 2 + 1 : R[X]).Monic := monic_X_pow_add (by compute_degree!)
  have hlead_deg : ((X ^ 2 + 1 : R[X]) ^ d).natDegree = 2 * d := by
    rw [hsq_m.natDegree_pow, show (X ^ 2 + 1 : R[X]).natDegree = 2 by compute_degree!, mul_comm]
  have hrest_deg : (∑ j ∈ Finset.range d, C (P.coeff j) * (X ^ 2 + 1) ^ j * X ^ (d - j)).degree <
      ((X ^ 2 + 1 : R[X]) ^ d).degree := by
    rw [degree_eq_natDegree (hsq_m.pow d).ne_zero, hlead_deg]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * d))).mpr ?_)
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    have hpow : ((X ^ 2 + 1 : R[X]) ^ j).natDegree ≤ 2 * j :=
      natDegree_pow_le.trans (calc j * (X ^ 2 + 1 : R[X]).natDegree
        ≤ j * 2 := Nat.mul_le_mul_left j (by compute_degree!)
        _ = 2 * j := mul_comm j 2)
    have h1 : (C (P.coeff j) * (X ^ 2 + 1) ^ j * X ^ (d - j)).natDegree < 2 * d := by
      have h2 := natDegree_mul_le (p := C (P.coeff j) * (X ^ 2 + 1) ^ j) (q := X ^ (d - j))
      have h3 := natDegree_mul_le (p := C (P.coeff j)) (q := (X ^ 2 + 1 : R[X]) ^ j)
      have h4 := natDegree_X_pow_le (R := R) (d - j); rw [natDegree_C] at h3; omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h1)
  rw [hsplit]
  exact ⟨(hsq_m.pow d).add_of_right hrest_deg,
    (natDegree_add_eq_right_of_degree_lt hrest_deg).trans hlead_deg⟩

private lemma eval_map_rat_complex_ofReal (P : ℚ[X]) (x : ℝ) :
    (P.map (algebraMap ℚ ℂ)).eval (x : ℂ) = (((P.map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) := by
  have hmap : P.map (algebraMap ℚ ℂ) = (P.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; rfl
  rw [hmap, ← Complex.coe_algebraMap, eval_map, ← aeval_def]
  simpa [aeval_def, eval_map] using (Polynomial.aeval_algebraMap_apply ℂ x (P.map (algebraMap ℚ ℝ)))

private lemma cyclotomic_dvd_joukowskyLift_minpoly_two_mul_cos {n : ℕ} (hn : 3 ≤ n) :
    cyclotomic n ℚ ∣ joukowskyLift (minpoly ℚ (2 * Real.cos (2 * Real.pi / n))).natDegree
      (minpoly ℚ (2 * Real.cos (2 * Real.pi / n))) := by
  set α : ℝ := 2 * Real.cos (2 * Real.pi / n)
  set P : ℚ[X] := minpoly ℚ α
  have hne : n ≠ 0 := by omega
  have hmon : P.Monic := minpoly.monic
    ((by simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 hne : IsIntegral ℤ α).tower_top)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hcos_coe : (α : ℂ) = ζ + ζ⁻¹ := by
    simpa [α, ζ, Nat.cast_one, mul_one] using
      Real.two_mul_cos_two_pi_div_eq_sub_add_inv (k := 1) hne
  have hlift_root : aeval ζ (joukowskyLift P.natDegree P) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_joukowskyLift,
      eval_joukowskyLift (hmon.natDegree_map _).le (Complex.exp_ne_zero _),
      ← hcos_coe, eval_map_rat_complex_ofReal]
    have hzero : (P.map (algebraMap ℚ ℝ)).eval α = 0 := by
      rw [← eval₂_eq_eval_map, ← aeval_def]; exact minpoly.aeval ℚ α
    rw [hzero, Complex.ofReal_zero, mul_zero]
  rw [cyclotomic_eq_minpoly_rat (Complex.isPrimitiveRoot_exp n hne) (by omega)]
  exact minpoly.dvd ℚ ζ hlift_root

/-- **Watkins--Zeitlin / Lehmer degree theorem**: for every integer $n \ge 3$, the minimal
polynomial of $2\cos(2\pi/n)$ over $\mathbb{Q}$ has degree $\varphi(n)/2$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div {n : ℕ} (hn : 3 ≤ n) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / n))).natDegree = n.totient / 2 := by
  simpa using Real.natDegree_minpoly_rat_two_mul_cos hn (Nat.coprime_one_left n)

/-- **Watkins--Zeitlin product formula**: for every integer $n \ge 3$, the minimal polynomial of
$2\cos(2\pi/n)$ splits completely over $\mathbb{R}$ as
$\prod_{1 \le k < (n + 1)/2,\, \gcd(k, n) = 1} (X - 2\cos(2\pi k/n))$. -/
theorem minpoly_two_mul_cos_two_pi_div_map_real {n : ℕ} (hn : 3 ≤ n) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / n))).map (algebraMap ℚ ℝ) =
      ∏ k ∈ (Finset.Ico 1 ((n + 1) / 2)).filter (fun k ↦ Nat.Coprime k n),
        (X - C (2 * Real.cos (2 * Real.pi * k / n))) := by
  simpa [Real.coprimeHalfFinset_def] using
    Real.map_minpoly_rat_two_mul_cos_eq_prod_linear hn (Nat.coprime_one_left n)

private lemma joukowskyLift_minpoly_two_mul_cos_eq_cyclotomic {n : ℕ} (hn : 3 ≤ n) :
    joukowskyLift (n.totient / 2) (minpoly ℚ (2 * Real.cos (2 * Real.pi / n))) =
      cyclotomic n ℚ := by
  have hmon : (minpoly ℚ (2 * Real.cos (2 * Real.pi / n))).Monic := minpoly.monic
    ((by simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 (by omega : n ≠ 0) :
      IsIntegral ℤ _).tower_top)
  have hdeg := natDegree_minpoly_two_mul_cos_two_pi_div hn
  have hlift := joukowskyLift_monic hmon
  have hdvd := cyclotomic_dvd_joukowskyLift_minpoly_two_mul_cos hn
  rw [hdeg] at hlift hdvd
  refine eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic n ℚ) hlift.1 hdvd ?_
  rw [hlift.2, natDegree_cyclotomic,
    Nat.mul_div_cancel' (Nat.totient_even (by omega : 2 < n)).two_dvd]

/-- **Lehmer's identity**: for every integer $n \ge 3$ and every nonzero complex number $z$,
$\Psi_n(z + z^{-1}) = z^{-\varphi(n)/2} \Phi_n(z)$. -/
theorem eval_minpoly_two_mul_cos_add_inv {n : ℕ} (hn : 3 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    ((minpoly ℚ (2 * Real.cos (2 * Real.pi / n))).map (algebraMap ℚ ℂ)).eval (z + z⁻¹) =
      z ^ (-(n.totient / 2 : ℤ)) * (Polynomial.cyclotomic n ℂ).eval z := by
  set α : ℝ := 2 * Real.cos (2 * Real.pi / n)
  set P : ℚ[X] := minpoly ℚ α
  set d : ℕ := n.totient / 2
  have hint : IsIntegral ℚ α :=
    (by simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 (by omega : n ≠ 0) :
      IsIntegral ℤ α).tower_top
  have hdeg : (P.map (algebraMap ℚ ℂ)).natDegree ≤ d := by
    rw [(minpoly.monic hint).natDegree_map, natDegree_minpoly_two_mul_cos_two_pi_div hn]
  have hlift := congrArg (fun f ↦ (f.map (algebraMap ℚ ℂ)).eval z)
    (joukowskyLift_minpoly_two_mul_cos_eq_cyclotomic hn)
  rw [map_joukowskyLift, eval_joukowskyLift hdeg hz, map_cyclotomic] at hlift
  have hcast_d : (-(n.totient / 2 : ℤ)) = -(d : ℤ) := by
    rcases Nat.totient_even (by omega : 2 < n) with ⟨m, hm⟩
    have : d = m := by dsimp [d]; omega
    rw [this, hm]; push_cast; omega
  rw [hcast_d, zpow_neg, zpow_natCast, ← hlift, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hz),
    one_mul]

/-- **Galois conjugacy of $2\cos(2\pi a/d)$**: for $d \ge 1$ and $a \in \mathbb{Z}$ with
$\gcd(|a|, d) = 1$, $\mathrm{minpoly}\,\mathbb{Q}\,(2\cos(2\pi a/d)) =
\mathrm{minpoly}\,\mathbb{Q}\,(2\cos(2\pi/d))$. -/
theorem minpoly_two_mul_cos_two_pi_mul_div_eq {d : ℕ} (hd : 1 ≤ d) {a : ℤ}
    (ha : Nat.Coprime a.natAbs d) :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * a / d)) =
      minpoly ℚ (2 * Real.cos (2 * Real.pi / d)) := by
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : 2 * Real.cos (2 * Real.pi * (a : ℝ) / (1 : ℕ)) = 2 := by
      rw [Nat.cast_one, div_one, show 2 * Real.pi * (a : ℝ) = (a : ℝ) * (2 * Real.pi) by ring]
      simp [Real.cos_int_mul_two_pi]
    rw [h1, Nat.cast_one, div_one, Real.cos_two_pi, mul_one]
  by_cases hd2 : d = 2
  · subst hd2
    rcases Int.natAbs_odd.mp (Nat.coprime_two_right.mp ha) with ⟨m, rfl⟩
    have h1 : 2 * Real.cos (2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) / (2 : ℕ)) = -2 := by
      rw [show 2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) =
        Real.pi + (m : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]; ring
    have h2 : 2 * Real.cos (2 * Real.pi / (2 : ℕ)) = -2 := by
      rw [show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]; ring
    rw [h1, h2]
  have hcos_abs : 2 * Real.cos (2 * Real.pi * (a : ℝ) / d) =
      2 * Real.cos (2 * Real.pi * (a.natAbs : ℝ) / d) := by
    rw [show ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    rcases le_total 0 (a : ℝ) with hnn | hnp
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_nonpos hnp,
        show 2 * Real.pi * -(a : ℝ) / (d : ℝ) = -(2 * Real.pi * (a : ℝ) / (d : ℝ)) by ring,
        Real.cos_neg]
  rw [hcos_abs]
  simpa using Real.minpoly_rat_two_mul_cos_eq_of_coprime (by omega) ha (Nat.coprime_one_left d)

end Polynomial

end LehmerAndWatkinsZeitlin

/-! ### Section 3: Discriminant Bounds for $\Psi_n$ -/

section DiscriminantBounds

namespace Polynomial

/-- For $n \ge 3$, $1 \le \lvert \mathrm{discr}(\mathrm{minpoly}\,\mathbb{Z}\,(2\cos(2\pi/n)))
\rvert$. -/
theorem one_le_abs_discr_minpoly_int_two_mul_cos {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ |(minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).discr| := by
  have hne : n ≠ 0 := by omega
  have hint : IsIntegral ℤ (2 * Real.cos (2 * Real.pi / n)) := by
    simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 hne
  have hsep : ((minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (algebraMap ℤ ℚ)).Separable := by
    change ((minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (Int.castRingHom ℚ)).Separable
    rw [map_minpoly_int_two_mul_cos_two_pi_div hne]
    simpa using Real.separable_minpoly_rat_two_mul_cos 1 n
  exact Int.one_le_abs (((minpoly.monic hint).discr_ne_zero_iff_separable_map ℚ).mpr hsep)

private lemma abs_discr_cyclotomic_le {n : ℕ} (hn : 2 ≤ n) :
    (|(cyclotomic n ℤ).discr| : ℝ) ≤ (n : ℝ) ^ n.totient := by
  have hpos : 0 < n := by omega
  have hne : n ≠ 0 := by omega
  let R : ℤ[X] := ∏ d ∈ n.properDivisors, cyclotomic d ℤ
  have hfac : cyclotomic n ℤ * R = X ^ n - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hpos ℤ, ← Nat.cons_self_properDivisors hne,
      Finset.prod_cons]
  have hPhi_mon : (cyclotomic n ℤ).Monic := cyclotomic.monic n ℤ
  have hR_mon : R.Monic := monic_prod_of_monic _ _ fun d _ ↦ cyclotomic.monic d ℤ
  have hR_deg : (cyclotomic n ℤ).natDegree + R.natDegree = n := by
    have h1 := hPhi_mon.natDegree_mul hR_mon
    rw [hfac, ← C_1, natDegree_X_pow_sub_C] at h1; exact h1.symm
  have hPhi_deg : (cyclotomic n ℤ).natDegree = n.totient := natDegree_cyclotomic n ℤ
  have htot_lt : n.totient < n := Nat.totient_lt n (by omega)
  have hres_lhs : (cyclotomic n ℤ).resultant (C (n : ℤ) * X ^ (n - 1))
      (cyclotomic n ℤ).natDegree (n - 1) =
      (n : ℤ) ^ n.totient * ((cyclotomic n ℤ).coeff 0) ^ (n - 1) *
        (-1 : ℤ) ^ (n.totient * (n - 1)) := by
    rw [resultant_C_mul_right, resultant_X_pow_right _ _ _ le_rfl, hPhi_deg]; ring
  have hres_rhs : (cyclotomic n ℤ).resultant
      ((cyclotomic n ℤ).derivative * R + cyclotomic n ℤ * R.derivative)
      (cyclotomic n ℤ).natDegree (n - 1) =
      (-1 : ℤ) ^ (n.totient * (n.totient - 1) / 2) * (cyclotomic n ℤ).discr *
        (cyclotomic n ℤ).resultant R := by
    have hbound1 : R.derivative.natDegree + (cyclotomic n ℤ).natDegree ≤ n - 1 := by
      have := natDegree_derivative_le R; omega
    have hbound2 : ((cyclotomic n ℤ).derivative * R).natDegree ≤ n - 1 := by
      have := natDegree_derivative_le (cyclotomic n ℤ); have := Nat.totient_pos.mpr hpos
      exact natDegree_mul_le.trans (by omega)
    rw [resultant_add_mul_right _ _ _ _ _ hbound1 le_rfl, hPhi_mon.resultant_of_le hbound2,
      ← hPhi_mon.resultant_of_le natDegree_mul_le, resultant_mul_right _ _ _ _ le_rfl,
      ← hPhi_mon.resultant_of_le (natDegree_derivative_le (cyclotomic n ℤ)),
      hPhi_mon.resultant_deriv, hPhi_deg]
  have hres_eq : (-1 : ℤ) ^ (n.totient * (n.totient - 1) / 2) * (cyclotomic n ℤ).discr *
      (cyclotomic n ℤ).resultant R =
      (n : ℤ) ^ n.totient * ((cyclotomic n ℤ).coeff 0) ^ (n - 1) *
        (-1 : ℤ) ^ (n.totient * (n - 1)) := by
    rw [← hres_rhs, ← derivative_mul, hfac, derivative_sub, derivative_X_pow, derivative_one,
      sub_zero, C_eq_natCast]; exact hres_lhs
  have hres_R_ne : (cyclotomic n ℤ).resultant R ≠ 0 := fun hzero ↦ by
    have hdiscr_xn : (X ^ n - 1 : ℤ[X]).discr = 0 := by
      rw [← hfac, hPhi_mon.discr_mul hR_mon, hzero]; simp
    rw [show (X ^ n - 1 : ℤ[X]).discr =
      (-1 : ℤ) ^ (n * (n - 1) / 2) * (n : ℤ) ^ n * (-1 : ℤ) ^ (n - 1) by
      simpa using discr_X_pow_sub_C (1 : ℤ) n] at hdiscr_xn
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by exact_mod_cast hne))) (pow_ne_zero _ (by norm_num)) hdiscr_xn
  have habs_eq :
      |(cyclotomic n ℤ).discr| * |(cyclotomic n ℤ).resultant R| = (n : ℤ) ^ n.totient := by
    have h := congrArg abs hres_eq
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_one,
      cyclotomic_coeff_zero ℤ (by omega : 1 < n)] at h
    rwa [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n)] at h
  have hle_int : |(cyclotomic n ℤ).discr| ≤ (n : ℤ) ^ n.totient :=
    calc |(cyclotomic n ℤ).discr| = |(cyclotomic n ℤ).discr| * 1 := (mul_one _).symm
      _ ≤ |(cyclotomic n ℤ).discr| * |(cyclotomic n ℤ).resultant R| :=
        mul_le_mul_of_nonneg_left (Int.one_le_abs hres_R_ne) (abs_nonneg _)
      _ = (n : ℤ) ^ n.totient := habs_eq
  exact_mod_cast hle_int

private lemma eval_derivative_joukowskyLift_of_eval_eq_zero {K : Type*} [Field K] {d : ℕ}
    {P : K[X]} (hdeg : P.natDegree ≤ d) {z : K} (hz : z ≠ 0) (hroot : P.eval (z + z⁻¹) = 0) :
    (joukowskyLift d P).derivative.eval z =
      z ^ d * (1 - z⁻¹ ^ 2) * P.derivative.eval (z + z⁻¹) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), joukowskyLift]; simp
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (C (P.coeff j) * (X ^ 2 + 1) ^ j * X ^ (d - j)).derivative.eval z =
        z ^ (d - 1) * (P.coeff j * ((j : K) * (z + z⁻¹) ^ (j - 1) * (z - z⁻¹) +
          (d : K) * (z + z⁻¹) ^ j)) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hderiv_j : (C (P.coeff j) * (X ^ 2 + 1) ^ j * X ^ (d - j)).derivative =
        C (P.coeff j) * ((C (j : K) * (X ^ 2 + 1) ^ (j - 1) * (C 2 * X)) * X ^ (d - j) +
          (X ^ 2 + 1) ^ j * (C ((d - j : ℕ) : K) * X ^ (d - j - 1))) := by
      rw [mul_assoc, derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul,
        derivative_pow, derivative_add, derivative_X_pow, derivative_one, add_zero,
        derivative_X_pow, C_eq_natCast, C_eq_natCast, C_ofNat]; ring
    rw [hderiv_j]
    simp only [eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_one, Nat.cast_sub hjd]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [Nat.cast_zero, zero_mul, Nat.sub_zero, pow_zero, mul_one, zero_add, sub_zero,
        one_mul]; ring
    · have h1 : (z ^ 2 + 1) ^ (j - 1) = (z + z⁻¹) ^ (j - 1) * z ^ (j - 1) := by
        rw [← mul_pow]; congr 1; field_simp [hz]
      have h2 : (z ^ 2 + 1) ^ j = (z + z⁻¹) ^ j * z ^ j := by
        rw [← mul_pow]; congr 1; field_simp [hz]
      have h3 : (z + z⁻¹) ^ j = (z + z⁻¹) ^ (j - 1) * (z + z⁻¹) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      rw [h1, h2]
      have hz_exp1 : z ^ (j - 1) * z * z ^ (d - j) = z ^ (d - 1) * z := by
        rw [← pow_succ, ← pow_add, ← pow_succ]; congr 1; omega
      by_cases hjd_lt : j < d
      · have hz_exp2 : z ^ j * z ^ (d - j - 1) = z ^ (d - 1) := by
          rw [← pow_add]; congr 1; omega
        have hgoal : ((j : K) * ((z + z⁻¹) ^ (j - 1) * z ^ (j - 1)) * (2 * z)) * z ^ (d - j) +
            (z + z⁻¹) ^ j * z ^ j * (((d : K) - (j : K)) * z ^ (d - j - 1)) =
            z ^ (d - 1) * ((j : K) * (z + z⁻¹) ^ (j - 1) * (z - z⁻¹) +
              (d : K) * (z + z⁻¹) ^ j) := by
          calc ((j : K) * ((z + z⁻¹) ^ (j - 1) * z ^ (j - 1)) * (2 * z)) * z ^ (d - j) +
                (z + z⁻¹) ^ j * z ^ j * (((d : K) - (j : K)) * z ^ (d - j - 1))
              = 2 * (j : K) * (z + z⁻¹) ^ (j - 1) * (z ^ (j - 1) * z * z ^ (d - j)) +
                  ((d : K) - (j : K)) * (z + z⁻¹) ^ j * (z ^ j * z ^ (d - j - 1)) := by ring
            _ = 2 * (j : K) * (z + z⁻¹) ^ (j - 1) * (z ^ (d - 1) * z) +
                  ((d : K) - (j : K)) * (z + z⁻¹) ^ j * z ^ (d - 1) := by rw [hz_exp1, hz_exp2]
            _ = z ^ (d - 1) * (2 * (j : K) * (z + z⁻¹) ^ (j - 1) * z +
                  ((d : K) - (j : K)) * ((z + z⁻¹) ^ (j - 1) * (z + z⁻¹))) := by rw [h3]; ring
            _ = z ^ (d - 1) * ((j : K) * (z + z⁻¹) ^ (j - 1) * (z - z⁻¹) +
                  (d : K) * ((z + z⁻¹) ^ (j - 1) * (z + z⁻¹))) := by ring
            _ = z ^ (d - 1) * ((j : K) * (z + z⁻¹) ^ (j - 1) * (z - z⁻¹) +
                  (d : K) * (z + z⁻¹) ^ j) := by rw [← h3]
        rw [hgoal]; ring
      · have hjeq : j = d := by omega
        subst hjeq
        simp only [sub_self, zero_mul, mul_zero, add_zero, Nat.sub_self, pow_zero, mul_one]
        rw [h3]; ring
  rw [joukowskyLift, derivative_sum, eval_finsetSum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_split : ∑ j ∈ Finset.range (d + 1),
      P.coeff j * ((j : K) * (z + z⁻¹) ^ (j - 1) * (z - z⁻¹) + (d : K) * (z + z⁻¹) ^ j) =
      (z - z⁻¹) * P.derivative.eval (z + z⁻¹) + (d : K) * P.eval (z + z⁻¹) := by
    have h1 : ∀ j ∈ Finset.range (d + 1),
        P.coeff j * ((j : K) * (z + z⁻¹) ^ (j - 1) * (z - z⁻¹) + (d : K) * (z + z⁻¹) ^ j) =
        (z - z⁻¹) * (P.coeff j * (j : K) * (z + z⁻¹) ^ (j - 1)) +
          (d : K) * (P.coeff j * (z + z⁻¹) ^ j) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    · congr 1
      have hderiv_lt : P.derivative.natDegree < d := by
        have hdl := natDegree_derivative_le P
        rcases eq_or_ne P.natDegree 0 with h0 | h0
        · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, natDegree_zero]; exact hd_pos
        · omega
      rw [eval_eq_sum_range' hderiv_lt, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
    · congr 1; rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [hsum_split, hroot, mul_zero, add_zero, ← mul_assoc]
  rw [show z ^ (d - 1) * (z - z⁻¹) = z ^ d * (1 - z⁻¹ ^ 2) by
    rw [show z ^ d = z ^ (d - 1) * z by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
    field_simp [hz]]

private lemma prod_primitiveRoots_eq_sq_coprimeHalfFinset {n : ℕ} (hn : 3 ≤ n) (g : ℂ → ℝ)
    (hg : ∀ z, g z⁻¹ = g z) :
    ∏ ζ ∈ primitiveRoots n ℂ, g ζ =
      (∏ k ∈ Real.coprimeHalfFinset n,
        g (Complex.exp (2 * Real.pi * Complex.I * k / n))) ^ 2 := by
  have hne : n ≠ 0 := by omega
  have hpos : 0 < n := by omega
  let ePos : ℕ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * k / n)
  let eNeg : ℕ → ℂ := fun k ↦ (ePos k)⁻¹
  have hePos_mem : ∀ k ∈ Real.coprimeHalfFinset n, ePos k ∈ primitiveRoots n ℂ := fun k hk ↦
    (mem_primitiveRoots hpos).mpr
      (Real.isPrimitiveRoot_exp_two_pi_mul_I_div hne (Real.mem_coprimeHalfFinset.mp hk).2.2)
  have heNeg_mem : ∀ k ∈ Real.coprimeHalfFinset n, eNeg k ∈ primitiveRoots n ℂ := fun k hk ↦
    (mem_primitiveRoots hpos).mpr ((mem_primitiveRoots hpos).mp (hePos_mem k hk)).inv
  have hePos_im_pos : ∀ k ∈ Real.coprimeHalfFinset n, 0 < (ePos k).im := by
    intro k hk
    rcases Real.mem_coprimeHalfFinset.mp hk with ⟨hk1, hk_lt, _⟩
    dsimp [ePos]
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
      ((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (Nat.cast_pos.mpr hpos)).mpr ?_)
    have h2k : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast hk_lt
    nlinarith [Real.pi_pos]
  have hePos_inj : Set.InjOn ePos (Real.coprimeHalfFinset n) := fun a ha b hb hab ↦ by
    have hsum : ((2 * Real.cos (2 * Real.pi * a / n) : ℝ) : ℂ) =
        ((2 * Real.cos (2 * Real.pi * b / n) : ℝ) : ℂ) := by
      rw [Real.two_mul_cos_two_pi_div_eq_sub_add_inv hne,
        Real.two_mul_cos_two_pi_div_eq_sub_add_inv hne]
      dsimp [ePos] at hab; rw [hab]
    exact Real.injOn_two_mul_cos_coprimeHalfFinset n ha hb (Complex.ofReal_injective hsum)
  have heNeg_inj : Set.InjOn eNeg (Real.coprimeHalfFinset n) := fun a ha b hb hab ↦
    hePos_inj ha hb (inv_injective hab)
  have hdisj :
      Disjoint ((Real.coprimeHalfFinset n).image ePos)
        ((Real.coprimeHalfFinset n).image eNeg) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, hb, hba⟩
    have him1 := hePos_im_pos a ha
    have him2 : (eNeg b).im < 0 := by
      dsimp [eNeg]; rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hePos_im_pos b hb))
        (Complex.normSq_pos.mpr (Complex.exp_ne_zero _))
    rw [← hba] at him1; linarith
  have hprim_eq : primitiveRoots n ℂ =
      (Real.coprimeHalfFinset n).image ePos ∪ (Real.coprimeHalfFinset n).image eNeg := by
    refine (Finset.eq_of_subset_of_card_le (Finset.union_subset
      (Finset.image_subset_iff.mpr hePos_mem) (Finset.image_subset_iff.mpr heNeg_mem)) ?_).symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hePos_inj,
      Finset.card_image_of_injOn heNeg_inj, Real.card_coprimeHalfFinset_eq_totient_div_two hn,
      Complex.card_primitiveRoots]
    have := (Nat.totient_even (by omega : 2 < n)).two_dvd; omega
  rw [hprim_eq, Finset.prod_union hdisj, Finset.prod_image (fun a ha b hb h ↦ hePos_inj ha hb h),
    Finset.prod_image (fun a ha b hb h ↦ heNeg_inj ha hb h), sq]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ hg (ePos k)

/-- **Discriminant upper bound for $\Psi_n$**: for every integer $n \ge 3$,
$\lvert \mathrm{discr}(\mathrm{minpoly}\,\mathbb{Z}\,(2\cos(2\pi/n))) \rvert$ is at most
$n^{\varphi(n)/2}$. -/
theorem abs_discr_minpoly_int_two_mul_cos_le {n : ℕ} (hn : 3 ≤ n) :
    (|(minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).discr| : ℝ) ≤ (n : ℝ) ^ (n.totient / 2) := by
  set α : ℝ := 2 * Real.cos (2 * Real.pi / n)
  set Pz : ℤ[X] := minpoly ℤ α
  set Pq : ℚ[X] := minpoly ℚ α
  set Pc : ℂ[X] := Pq.map (algebraMap ℚ ℂ)
  set d : ℕ := n.totient / 2
  have hne : n ≠ 0 := by omega
  have hpos : 0 < n := by omega
  have hint_z : IsIntegral ℤ α := by
    simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 hne
  have hPz_mon : Pz.Monic := minpoly.monic hint_z
  have hPq_mon : Pq.Monic := minpoly.monic hint_z.tower_top
  have hPc_mon : Pc.Monic := hPq_mon.map (algebraMap ℚ ℂ)
  have hPc_eq_Pz : Pc = Pz.map (Int.castRingHom ℂ) := by
    rw [show Pc = (Pz.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) by
      rw [map_minpoly_int_two_mul_cos_two_pi_div hne], Polynomial.map_map]
    congr 1
  have hPc_deg : Pc.natDegree = d := by
    rw [hPq_mon.natDegree_map, natDegree_minpoly_two_mul_cos_two_pi_div hn]
  have h2d : 2 * d = n.totient := Nat.mul_div_cancel' (Nat.totient_even (by omega)).two_dvd
  have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr hne⟩
  have hPhi_norm : (|(cyclotomic n ℤ).discr| : ℝ) =
      ∏ ζ ∈ primitiveRoots n ℂ, ‖(cyclotomic n ℂ).derivative.eval ζ‖ := by
    have hsplits : (cyclotomic n ℂ).Splits := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hne)]
      exact Splits.prod fun _ _ ↦ Splits.X_sub_C _
    have hprod := (cyclotomic.monic n ℂ).prod_roots_eval_derivative hsplits
    rw [cyclotomic.roots_eq_primitiveRoots_val, natDegree_cyclotomic] at hprod
    have hdiscr_c : (cyclotomic n ℂ).discr = ((cyclotomic n ℤ).discr : ℂ) := by
      simpa only [map_cyclotomic, Int.coe_castRingHom] using
        (cyclotomic.monic n ℤ).discr_map (Int.castRingHom ℂ)
    have hnorm := congrArg norm hprod
    rw [hdiscr_c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_intCast, ← Finset.prod_eq_multiset_prod, norm_prod] at hnorm
    exact_mod_cast hnorm.symm
  let rc : ℕ → ℂ := fun k ↦ ((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ)
  have hPc_norm : (|Pz.discr| : ℝ) =
      ∏ k ∈ Real.coprimeHalfFinset n, ‖Pc.derivative.eval (rc k)‖ := by
    have hPc_eq_prod : Pc = ∏ k ∈ Real.coprimeHalfFinset n, (X - C (rc k)) := by
      have h1 : Pc = (Pq.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
        rw [Polynomial.map_map]; rfl
      rw [h1, minpoly_two_mul_cos_two_pi_div_map_real hn, ← Real.coprimeHalfFinset_def,
        Polynomial.map_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [rc]
    have hPc_roots : Pc.roots = (Real.coprimeHalfFinset n).val.map rc := by
      rw [hPc_eq_prod]
      have hms : (∏ k ∈ Real.coprimeHalfFinset n, (X - C (rc k))) =
          (((Real.coprimeHalfFinset n).val.map rc).map (fun a ↦ X - C a)).prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
      rw [hms, roots_multiset_prod_X_sub_C]
    have hprod := hPc_mon.prod_roots_eval_derivative
      (by rw [hPc_eq_prod]; exact Splits.prod fun _ _ ↦ Splits.X_sub_C _)
    have hdiscr_c : Pc.discr = (Pz.discr : ℂ) := by
      rw [hPc_eq_Pz, hPz_mon.discr_map (Int.castRingHom ℂ), Int.coe_castRingHom]
    have hnorm := congrArg norm hprod
    rw [hdiscr_c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_intCast, hPc_roots, Multiset.map_map, ← Finset.prod_eq_multiset_prod,
      norm_prod] at hnorm
    exact_mod_cast hnorm.symm
  have hlift_c : joukowskyLift d Pc = cyclotomic n ℂ := by
    have h1 := congrArg (Polynomial.map (algebraMap ℚ ℂ))
      (joukowskyLift_minpoly_two_mul_cos_eq_cyclotomic hn)
    rwa [map_joukowskyLift, map_cyclotomic] at h1
  have hderiv_zeta : ∀ ζ ∈ primitiveRoots n ℂ,
      ‖(cyclotomic n ℂ).derivative.eval ζ‖ =
        (‖1 - ζ‖ * ‖1 + ζ‖) * ‖Pc.derivative.eval (ζ + ζ⁻¹)‖ := by
    intro ζ hζ_mem
    have hζ : IsPrimitiveRoot ζ n := (mem_primitiveRoots hpos).mp hζ_mem
    have hζ_ne : ζ ≠ 0 := hζ.ne_zero hne
    have hζ_norm : ‖ζ‖ = 1 := hζ.norm'_eq_one hne
    have hroot : Pc.eval (ζ + ζ⁻¹) = 0 := by
      have h1 := eval_minpoly_two_mul_cos_add_inv hn hζ_ne
      rw [hζ.isRoot_cyclotomic hpos, mul_zero] at h1; exact h1
    rw [← hlift_c, eval_derivative_joukowskyLift_of_eval_eq_zero hPc_deg.le hζ_ne hroot,
      norm_mul, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
    congr 1
    rw [show 1 - ζ⁻¹ ^ 2 = -(1 - ζ) * (1 + ζ) * (ζ ^ 2)⁻¹ by field_simp [hζ_ne]; ring,
      norm_mul, norm_mul, norm_neg, norm_inv, norm_pow, hζ_norm, one_pow, inv_one, mul_one]
  have hprod_split : (|(cyclotomic n ℤ).discr| : ℝ) =
      (∏ ζ ∈ primitiveRoots n ℂ, (‖1 - ζ‖ * ‖1 + ζ‖)) * (|Pz.discr| : ℝ) ^ 2 := by
    rw [hPhi_norm, Finset.prod_congr rfl hderiv_zeta, Finset.prod_mul_distrib]
    congr 1
    rw [prod_primitiveRoots_eq_sq_coprimeHalfFinset hn (fun z ↦ ‖Pc.derivative.eval (z + z⁻¹)‖)
      (fun z ↦ by rw [inv_inv, add_comm]), hPc_norm]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← Real.two_mul_cos_two_pi_div_eq_sub_add_inv hne]
  have hprod_pm1 : 1 ≤ ∏ ζ ∈ primitiveRoots n ℂ, (‖1 - ζ‖ * ‖1 + ζ‖) := by
    have h1 : ∏ ζ ∈ primitiveRoots n ℂ, ‖1 - ζ‖ = ‖(cyclotomic n ℂ).eval 1‖ := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hne),
        eval_prod, norm_prod]
      exact Finset.prod_congr rfl fun ζ _ ↦ by simp
    have hm1 : ∏ ζ ∈ primitiveRoots n ℂ, ‖1 + ζ‖ = ‖(cyclotomic n ℂ).eval (-1)‖ := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hne),
        eval_prod, norm_prod]
      exact Finset.prod_congr rfl fun ζ _ ↦ by
        simp only [eval_sub, eval_X, eval_C]
        rw [show (-1 : ℂ) - ζ = -(1 + ζ) by ring, norm_neg]
    rw [Finset.prod_mul_distrib, h1, hm1]
    have heval_pos : ∀ x : ℤ, 1 ≤ ‖(cyclotomic n ℂ).eval (x : ℂ)‖ := fun x ↦ by
      have hint_val : (cyclotomic n ℂ).eval (x : ℂ) = (((cyclotomic n ℤ).eval x : ℤ) : ℂ) := by
        simpa only [Int.coe_castRingHom] using cyclotomic.eval_apply x n (Int.castRingHom ℂ)
      rw [hint_val, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (cyclotomic_pos (by omega : 2 < n) x).ne'
    have hpos1 := heval_pos 1; have hposm1 := heval_pos (-1)
    simp only [Int.cast_one, Int.cast_neg] at hpos1 hposm1; nlinarith
  have hsq_le : ((|Pz.discr| : ℝ)) ^ 2 ≤ ((n : ℝ) ^ d) ^ 2 :=
    calc ((|Pz.discr| : ℝ)) ^ 2 = 1 * ((|Pz.discr| : ℝ)) ^ 2 := (one_mul _).symm
      _ ≤ (∏ ζ ∈ primitiveRoots n ℂ, (‖1 - ζ‖ * ‖1 + ζ‖)) * ((|Pz.discr| : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hprod_pm1 (sq_nonneg _)
      _ = (|(cyclotomic n ℤ).discr| : ℝ) := hprod_split.symm
      _ ≤ (n : ℝ) ^ n.totient := abs_discr_cyclotomic_le (by omega)
      _ = ((n : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm d 2, h2d]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le

end Polynomial

end DiscriminantBounds

/-! ### Section 4: Fouvry--Waldschmidt Cyclotomic $\ell^1$-Norm Bound and Divisor--Totient Limits -/

section L1NormAndLimits

namespace Polynomial

private lemma cyclotomic_eq_expand_radical (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    cyclotomic n R = expand R (n / ∏ p ∈ n.primeFactors, p)
      (cyclotomic (∏ p ∈ n.primeFactors, p) R) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set r := ∏ p ∈ n.primeFactors, p
    have hr_dvd : r ∣ n := Nat.prod_primeFactors_dvd n
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hn
    by_cases hnr : n = r
    · rw [← hnr, Nat.div_self hn, expand_one]
    · have hq_gt1 : 1 < n / r := by
        have hmul := Nat.mul_div_cancel' hr_dvd
        rcases eq_or_ne (n / r) 0 with h0 | h0
        · rw [h0, mul_zero] at hmul; omega
        · rcases eq_or_ne (n / r) 1 with h1 | h1
          · rw [h1, mul_one] at hmul; exact absurd hmul.symm hnr
          · exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩
      obtain ⟨p, hp, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hq_gt1.ne'
      have hp_dvd_n : p ∣ n := hp_dvd_q.trans (Nat.div_dvd_of_dvd hr_dvd)
      have hp_dvd_r : p ∣ r :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hn.ne'⟩)
      set m := n / p
      have hm_mul : m * p = n := Nat.div_mul_cancel hp_dvd_n
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hp_dvd_n) hp.pos
      have hp_dvd_m : p ∣ m := by
        obtain ⟨t, ht⟩ := hp_dvd_q
        refine hp_dvd_r.trans ⟨t, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
        rw [hm_mul, ← Nat.mul_div_cancel' hr_dvd, ht]; ring
      have hpf_m : m.primeFactors = n.primeFactors := by
        ext q; rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
        refine ⟨fun ⟨hq, hqm, _⟩ ↦ ⟨hq, hqm.trans (hm_mul ▸ dvd_mul_right m p), hn.ne'⟩,
          fun ⟨hq, hqn, _⟩ ↦ ⟨hq, ?_, hm_pos.ne'⟩⟩
        rw [← hm_mul] at hqn
        rcases hq.dvd_mul.mp hqn with h | h
        · exact h
        · rcases (Nat.dvd_prime hp).mp h with rfl | rfl
          · exact absurd rfl hq.ne_one
          · exact hp_dvd_m
      have hr_m : ∏ q ∈ m.primeFactors, q = r := by rw [hpf_m]
      have hdiv_eq : n / r = (m / r) * p := by
        have hrm : r ∣ m := by rw [← hr_m]; exact Nat.prod_primeFactors_dvd m
        apply Nat.eq_of_mul_eq_mul_left hr_pos
        rw [Nat.mul_div_cancel' hr_dvd, ← mul_assoc, Nat.mul_div_cancel' hrm, hm_mul]
      rw [hdiv_eq, ← hm_mul, ← cyclotomic_expand_eq_cyclotomic hp hp_dvd_m R,
        ih m (Nat.div_lt_self hn hp.one_lt) hm_pos, hr_m, ← expand_mul, mul_comm]

private lemma l1Norm_le_l1Norm_mul_one_sub_X_pow_pow {f : ℝ[X]} {r : ℕ}
    (hdeg : f.natDegree < r) (m : ℕ) : f.l1Norm ≤ (f * (1 - X ^ r) ^ m).l1Norm := by
  have hcoeff : ∀ k : ℕ, ∀ i < r, (f * (1 - X ^ r) ^ k).coeff i = f.coeff i := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro i hi
      rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, ih i hi, coeff_mul_X_pow']
      simp [not_le.mpr hi]
  have hsub_f : f.support ⊆ Finset.range r := fun i hi ↦
    Finset.mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt hdeg)
  have hsupp_g : (f * (1 - X ^ r) ^ m).support ⊆
      Finset.range (max r ((f * (1 - X ^ r) ^ m).natDegree + 1)) := fun i hi ↦
    Finset.mem_range.mpr ((Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi)).trans_le
      (le_max_right _ _))
  rw [l1Norm_eq_sum_of_support_subset f hsub_f,
    l1Norm_eq_sum_of_support_subset (f * (1 - X ^ r) ^ m) hsupp_g]
  have hsum : ∑ i ∈ Finset.range r, ‖f.coeff i‖ =
      ∑ i ∈ Finset.range r, ‖(f * (1 - X ^ r) ^ m).coeff i‖ :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hcoeff m i (Finset.mem_range.mp hi)]
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    fun _ _ _ ↦ norm_nonneg _

/-- Inductive Möbius divisor counts and product identity for a squarefree positive integer $r$:
splitting `r.divisors` into $D_+ = \{d \mid r : \mu(r/d) = 1\}$ and
$D_- = \{d \mid r : \mu(r/d) = -1\}$, for $k = \omega(r) \ge 2$ one has
$|D_+| = |D_-| = 2^{k-1}$ and $\bigl(\prod_{d \in D_-} (r/d)\bigr)^2 = r^{2^{k-1}}$. -/
private lemma squarefree_moebius_divisors_props {r : ℕ} (hr : Squarefree r)
    (hk : 2 ≤ r.primeFactors.card) :
    let Dpos := r.divisors.filter fun d ↦ μ (r / d) = 1
    let Dneg := r.divisors.filter fun d ↦ μ (r / d) = -1
    Dpos.card = 2 ^ (r.primeFactors.card - 1) ∧
    Dneg.card = 2 ^ (r.primeFactors.card - 1) ∧
    (∏ d ∈ Dneg, (r / d : ℕ)) ^ 2 = r ^ (2 ^ (r.primeFactors.card - 1)) := by
  have hstep : ∀ (p m : ℕ), p.Prime → ¬ p ∣ m → Squarefree m →
      let Dp := fun t : ℕ ↦ t.divisors.filter fun d ↦ μ (t / d) = 1
      let Dn := fun t : ℕ ↦ t.divisors.filter fun d ↦ μ (t / d) = -1
      (Dp (p * m)).card = (Dn m).card + (Dp m).card ∧
      (Dn (p * m)).card = (Dp m).card + (Dn m).card ∧
      (∏ d ∈ Dp (p * m), (p * m / d)) =
        p ^ (Dn m).card * (∏ d ∈ Dn m, (m / d)) * (∏ d ∈ Dp m, (m / d)) ∧
      (∏ d ∈ Dn (p * m), (p * m / d)) =
        p ^ (Dp m).card * (∏ d ∈ Dp m, (m / d)) * (∏ d ∈ Dn m, (m / d)) := by
    intro p m hp hpm hm Dp Dn
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) :=
      Nat.disjoint_divisors_image_mul_prime_of_not_dvd hpm
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) :=
      Nat.divisors_mul_prime_of_not_dvd hp hpm
    have hmu_left : ∀ d ∈ m.divisors, μ (p * m / d) = -μ (m / d) := fun d hd ↦ by
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      rw [Nat.mul_div_assoc p hd_dvd,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (hp.coprime_iff_not_dvd.mpr fun h ↦ hpm (h.trans (Nat.div_dvd_of_dvd hd_dvd))),
        ArithmeticFunction.moebius_apply_prime hp]; ring
    have hmu_right : ∀ d ∈ m.divisors, μ (p * m / (p * d)) = μ (m / d) := fun d _ ↦ by
      rw [Nat.mul_div_mul_left m d hp.pos]
    have hDp_eq : Dp (p * m) = Dn m ∪ (Dp m).image (p * ·) := by
      ext x; simp only [Dp, Dn, hdiv_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx | ⟨d, hd, rfl⟩, hmu⟩
        · exact Or.inl ⟨hx, by rw [hmu_left x hx] at hmu; omega⟩
        · exact Or.inr ⟨d, ⟨hd, by rwa [hmu_right d hd] at hmu⟩, rfl⟩
      · rintro (⟨hx, hmu⟩ | ⟨d, ⟨hd, hmu⟩, rfl⟩)
        · exact ⟨Or.inl hx, by rw [hmu_left x hx, hmu]; rfl⟩
        · exact ⟨Or.inr ⟨d, hd, rfl⟩, by rw [hmu_right d hd, hmu]⟩
    have hDn_eq : Dn (p * m) = Dp m ∪ (Dn m).image (p * ·) := by
      ext x; simp only [Dp, Dn, hdiv_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx | ⟨d, hd, rfl⟩, hmu⟩
        · exact Or.inl ⟨hx, by rw [hmu_left x hx] at hmu; omega⟩
        · exact Or.inr ⟨d, ⟨hd, by rwa [hmu_right d hd] at hmu⟩, rfl⟩
      · rintro (⟨hx, hmu⟩ | ⟨d, ⟨hd, hmu⟩, rfl⟩)
        · exact ⟨Or.inl hx, by rw [hmu_left x hx, hmu]⟩
        · exact ⟨Or.inr ⟨d, hd, rfl⟩, by rw [hmu_right d hd, hmu]⟩
    have hdisj_p : Disjoint (Dn m) ((Dp m).image (p * ·)) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.image_subset_image (Finset.filter_subset _ _))
    have hdisj_n : Disjoint (Dp m) ((Dn m).image (p * ·)) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.image_subset_image (Finset.filter_subset _ _))
    have hinj : Function.Injective (p * ·) := mul_right_injective₀ hp.ne_zero
    refine ⟨by rw [hDp_eq, Finset.card_union_of_disjoint hdisj_p,
        Finset.card_image_of_injective _ hinj],
      by rw [hDn_eq, Finset.card_union_of_disjoint hdisj_n,
        Finset.card_image_of_injective _ hinj], ?_, ?_⟩
    · rw [hDp_eq, Finset.prod_union hdisj_p, Finset.prod_image (fun _ _ _ _ h ↦ hinj h),
        Finset.prod_congr rfl fun d hd ↦ Nat.mul_div_assoc p
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1),
        Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_congr rfl fun d _ ↦ Nat.mul_div_mul_left m d hp.pos]
    · rw [hDn_eq, Finset.prod_union hdisj_n, Finset.prod_image (fun _ _ _ _ h ↦ hinj h),
        Finset.prod_congr rfl fun d hd ↦ Nat.mul_div_assoc p
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1),
        Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_congr rfl fun d _ ↦ Nat.mul_div_mul_left m d hp.pos]
  have hind : ∀ t : ℕ, Squarefree t → 1 ≤ t.primeFactors.card →
      let Dp := t.divisors.filter fun d ↦ μ (t / d) = 1
      let Dn := t.divisors.filter fun d ↦ μ (t / d) = -1
      Dp.card = 2 ^ (t.primeFactors.card - 1) ∧
      Dn.card = 2 ^ (t.primeFactors.card - 1) ∧
      (∏ d ∈ Dp, (t / d)) * (∏ d ∈ Dn, (t / d)) = t ^ (2 ^ (t.primeFactors.card - 1)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hkt Dp Dn
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < t.primeFactors.card)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpt : p ∣ t := Nat.dvd_of_mem_primeFactors hp_mem
      set m := t / p
      have htm : p * m = t := Nat.mul_div_cancel' hpt
      have hpm : ¬ p ∣ m := fun h ↦ hp.not_isUnit (ht p (htm ▸ Nat.mul_dvd_mul_left p h))
      have hm_sqf : Squarefree m := ht.squarefree_of_dvd (htm ▸ dvd_mul_left m p)
      have hpf_t : t.primeFactors = insert p m.primeFactors := by
        rw [← htm, Nat.primeFactors_mul hp.ne_zero hm_sqf.ne_zero, hp.primeFactors]; simp
      have hp_not_m : p ∉ m.primeFactors := fun h ↦ hpm (Nat.dvd_of_mem_primeFactors h)
      have hcard_t : t.primeFactors.card = m.primeFactors.card + 1 := by
        rw [hpf_t, Finset.card_insert_of_notMem hp_not_m]
      obtain ⟨hc1, hc2, hp1, hp2⟩ := hstep p m hp hpm hm_sqf
      dsimp only at hc1 hc2 hp1 hp2
      rw [htm] at hc1 hc2 hp1 hp2
      by_cases hm1 : m.primeFactors.card = 0
      · have hm_eq1 : m = 1 := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · exact absurd h0 hm_sqf.ne_zero
          · by_contra hne1
            obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hne1
            have : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm_sqf.ne_zero⟩
            rw [Finset.card_eq_zero.mp hm1] at this; exact Finset.notMem_empty q this
        have htp : t = p := by rw [← htm, hm_eq1, mul_one]
        have hD1p : ((1 : ℕ).divisors.filter fun d ↦ μ (1 / d) = 1) = {1} := by
          ext d; simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; simp⟩⟩
        have hD1n : ((1 : ℕ).divisors.filter fun d ↦ μ (1 / d) = -1) = ∅ := by
          ext d; simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl; simp
        rw [hm_eq1, hD1p, hD1n] at hc1 hc2 hp1 hp2
        simp only [Finset.card_singleton, Finset.card_empty, Finset.prod_singleton,
          Finset.prod_empty, pow_zero, pow_one, mul_one, zero_add, add_zero,
          Nat.div_self one_pos] at hc1 hc2 hp1 hp2
        rw [hcard_t, hm1]
        dsimp only [Dp, Dn]
        rw [hc1, hc2, hp1, hp2, one_mul, htp]
        simp
      · have hm_lt : m < t := by
          have : 0 < m := Nat.pos_of_ne_zero hm_sqf.ne_zero
          have := hp.two_le; nlinarith
        obtain ⟨ih1, ih2, ihp⟩ := ih m hm_lt hm_sqf (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hcard_t, Nat.add_sub_cancel]; dsimp [Dp]; rw [hc1, ih1, ih2, ← two_mul, ← pow_succ']
          congr 1; omega
        · rw [hcard_t, Nat.add_sub_cancel]; dsimp [Dn]; rw [hc2, ih1, ih2, ← two_mul, ← pow_succ']
          congr 1; omega
        · dsimp [Dp, Dn]; rw [hp1, hp2, ih1, ih2, hcard_t, Nat.add_sub_cancel]
          have hmul_eq : (p ^ 2 ^ (m.primeFactors.card - 1) *
              (∏ d ∈ m.divisors.filter (fun d ↦ μ (m / d) = -1), m / d) *
              (∏ d ∈ m.divisors.filter (fun d ↦ μ (m / d) = 1), m / d)) *
              (p ^ 2 ^ (m.primeFactors.card - 1) *
              (∏ d ∈ m.divisors.filter (fun d ↦ μ (m / d) = 1), m / d) *
              (∏ d ∈ m.divisors.filter (fun d ↦ μ (m / d) = -1), m / d)) =
              (p ^ 2 ^ (m.primeFactors.card - 1) *
                ((∏ d ∈ m.divisors.filter (fun d ↦ μ (m / d) = 1), m / d) *
                 (∏ d ∈ m.divisors.filter (fun d ↦ μ (m / d) = -1), m / d))) ^ 2 := by ring
          rw [hmul_eq, ihp, ← mul_pow, htm, ← pow_mul]
          congr 1; rw [← pow_succ, show m.primeFactors.card - 1 + 1 = m.primeFactors.card by omega]
  -- Apply `hstep` once to `r = p * m` with `ω(m) = ω(r) - 1 ≥ 1`!
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < r.primeFactors.card)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp_mem
  set m := r / p
  have hrm : p * m = r := Nat.mul_div_cancel' hpr
  have hpm : ¬ p ∣ m := fun h ↦ hp.not_isUnit (hr p (hrm ▸ Nat.mul_dvd_mul_left p h))
  have hm_sqf : Squarefree m := hr.squarefree_of_dvd (hrm ▸ dvd_mul_left m p)
  have hcard_r : r.primeFactors.card = m.primeFactors.card + 1 := by
    have hpf : r.primeFactors = insert p m.primeFactors := by
      rw [← hrm, Nat.primeFactors_mul hp.ne_zero hm_sqf.ne_zero, hp.primeFactors]; simp
    rw [hpf, Finset.card_insert_of_notMem fun h ↦ hpm (Nat.dvd_of_mem_primeFactors h)]
  obtain ⟨hr1, hr2, _⟩ := hind r hr (by omega)
  obtain ⟨hm1, _, hmp⟩ := hind m hm_sqf (by omega)
  obtain ⟨_, _, _, hprod_n⟩ := hstep p m hp hpm hm_sqf
  rw [hrm] at hprod_n
  refine ⟨hr1, hr2, ?_⟩
  rw [hprod_n, mul_assoc, hmp, hm1, ← mul_pow, hrm, ← pow_mul]
  congr 1; rw [← pow_succ, show m.primeFactors.card - 1 + 1 = r.primeFactors.card - 1 by omega]

/-- **Fouvry--Waldschmidt $\ell^1$-norm bound for cyclotomic polynomials**: for every integer
$n > 1$, $\|\Phi_n\|_1 \le n^{\tau(n)/2}$. -/
theorem l1Norm_cyclotomic_le {n : ℕ} (hn : 1 < n) :
    (Polynomial.cyclotomic n ℝ).l1Norm ≤ (n : ℝ) ^ ((n.divisors.card : ℝ) / 2) := by
  set r := ∏ p ∈ n.primeFactors, p
  have hn_pos : 0 < n := by omega
  have hr_dvd : r ∣ n := Nat.prod_primeFactors_dvd n
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hn_pos
  have hr_le_n : r ≤ n := Nat.le_of_dvd hn_pos hr_dvd
  have hr_pf : r.primeFactors = n.primeFactors :=
    Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hr_sqf : Squarefree r := by
    rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hpsq
    have hfac : r.factorization p ≤ 1 := by
      rw [Nat.factorization_prod_apply fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).ne_zero]
      by_cases hmem : p ∈ n.primeFactors
      · rw [Finset.sum_eq_single p (fun q hq hqp ↦ by
            rw [(Nat.prime_of_mem_primeFactors hq).factorization,
              Finsupp.single_eq_of_ne (Ne.symm hqp)])
          (fun h ↦ absurd hmem h), hp.factorization, Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero fun q hq ↦ by
          have hqp : p ≠ q := fun h ↦ hmem (h ▸ hq)
          rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_eq_of_ne hqp]]; omega
    have h2 : 2 ≤ r.factorization p :=
      (hp.pow_dvd_iff_le_factorization hr_pos.ne').mp (by simpa [sq] using hpsq)
    omega
  have hr_gt1 : 1 < r := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hr_pos
      (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_pos.ne'⟩)))
  rw [cyclotomic_eq_expand_radical ℝ hn_pos, l1Norm_expand _ (Nat.div_pos hr_le_n hr_pos)]
  suffices hsqf_bound : (cyclotomic r ℝ).l1Norm ≤ (r : ℝ) ^ ((r.divisors.card : ℝ) / 2) by
    have hr_div_le : r.divisors.card ≤ n.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd hn_pos.ne' hr_dvd)
    exact hsqf_bound.trans ((Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast hr_le_n)
      (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hr_div_le) (by norm_num))))
  set k := r.primeFactors.card
  have hk_pos : 1 ≤ k := by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr_gt1.ne'
    exact Finset.one_le_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpr, hr_pos.ne'⟩⟩
  by_cases hk1 : k = 1
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hk1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
    have : Fact p.Prime := ⟨hp⟩
    have hr_eq_p : r = p := by
      have : r = ∏ q ∈ r.primeFactors, q := by rw [hr_pf]
      rw [this, hp_eq, Finset.prod_singleton]
    have hdiv_p : p.divisors.card = 2 := by rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    rw [hr_eq_p, hdiv_p]; norm_num; rw [cyclotomic_prime ℝ p]
    exact (l1Norm_sum_le _ _).trans (by simp [l1Norm_X_pow])
  · have hk2 : 2 ≤ k := by omega
    have hr_ge4 : 4 ≤ r := by
      have hcard_le : 2 ^ k ≤ r := by
        rw [show r = ∏ q ∈ r.primeFactors, q by rw [hr_pf]]
        calc 2 ^ k = ∏ _q ∈ r.primeFactors, 2 := by simp [k]
          _ ≤ ∏ q ∈ r.primeFactors, q :=
            Finset.prod_le_prod (fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le)
      exact (show 4 = 2 ^ 2 by norm_num).le.trans
        ((Nat.pow_le_pow_right (by omega) hk2).trans hcard_le)
    obtain ⟨hDpos_card, hDneg_card, hprod_neg⟩ := squarefree_moebius_divisors_props hr_sqf hk2
    set Dpos := r.divisors.filter fun d ↦ μ (r / d) = 1
    set Dneg := r.divisors.filter fun d ↦ μ (r / d) = -1
    have hdisj : Disjoint Dpos Dneg := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hunion : Dpos ∪ Dneg = r.divisors := by
      refine Finset.Subset.antisymm
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun d hd ↦ ?_
      have hsq_q := hr_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors (r / d)) with h1 | hm1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hd, by rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_q, h1]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hd, by rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_q, hm1]⟩)
    have hmob_poly : cyclotomic r ℝ * ∏ d ∈ Dneg, (1 - X ^ d : ℝ[X]) =
        ∏ d ∈ Dpos, (1 - X ^ d : ℝ[X]) := by
      have hrf' : algebraMap ℝ[X] (RatFunc ℝ) (cyclotomic r ℝ) =
          ∏ d ∈ r.divisors, (algebraMap ℝ[X] (RatFunc ℝ) (X ^ d - 1)) ^ μ (r / d) := by
        rw [cyclotomic_eq_prod_X_pow_sub_one_pow_moebius ℝ (n := r),
          Nat.prod_divisorsAntidiagonal' fun x y ↦ (algebraMap ℝ[X] (RatFunc ℝ) (X ^ y - 1)) ^ μ x]
      rw [← hunion, Finset.prod_union hdisj] at hrf'
      have hpos_prod : ∏ d ∈ Dpos, (algebraMap ℝ[X] (RatFunc ℝ) (X ^ d - 1)) ^ μ (r / d) =
          algebraMap ℝ[X] (RatFunc ℝ) (∏ d ∈ Dpos, (X ^ d - 1)) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2, zpow_one]
      have hneg_prod : ∏ d ∈ Dneg, (algebraMap ℝ[X] (RatFunc ℝ) (X ^ d - 1)) ^ μ (r / d) =
          (algebraMap ℝ[X] (RatFunc ℝ) (∏ d ∈ Dneg, (X ^ d - 1)))⁻¹ := by
        rw [map_prod, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2, zpow_neg_one]
      rw [hpos_prod, hneg_prod] at hrf'
      have hneg_ne : algebraMap ℝ[X] (RatFunc ℝ) (∏ d ∈ Dneg, (X ^ d - 1 : ℝ[X])) ≠ 0 := by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff]
        exact Finset.prod_ne_zero_iff.mpr fun d hd ↦ (monic_X_pow_sub_C (1 : ℝ)
          (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne').ne_zero
      have hmul_poly : cyclotomic r ℝ * ∏ d ∈ Dneg, (X ^ d - 1 : ℝ[X]) =
          ∏ d ∈ Dpos, (X ^ d - 1 : ℝ[X]) :=
        IsFractionRing.injective ℝ[X] (RatFunc ℝ)
          (by rw [map_mul, hrf', mul_assoc, inv_mul_cancel₀ hneg_ne, mul_one])
      have hsign : ∀ S : Finset ℕ,
          ∏ d ∈ S, (1 - X ^ d : ℝ[X]) = (-1 : ℝ[X]) ^ S.card * ∏ d ∈ S, (X ^ d - 1 : ℝ[X]) :=
        fun S ↦ by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [hsign Dneg, hsign Dpos, hDneg_card, hDpos_card, mul_left_comm, hmul_poly]
    let Q : ℕ → ℝ[X] := fun d ↦ ∑ j ∈ Finset.range (r / d), X ^ (j * d)
    have hgeom : ∀ d ∈ Dneg, (1 - X ^ d : ℝ[X]) * Q d = 1 - X ^ r := fun d hd ↦ by
      have hd_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [show Q d = ∑ j ∈ Finset.range (r / d), (X ^ d : ℝ[X]) ^ j from
        Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm],
        mul_comm, geom_sum_mul_neg, ← pow_mul, Nat.mul_div_cancel' hd_dvd]
    have hr_mem_Dpos : r ∈ Dpos := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors_self r hr_pos.ne', by rw [Nat.div_self hr_pos]; simp⟩
    have hDneg_pos : 1 ≤ Dneg.card := hDneg_card ▸ Nat.one_le_pow _ _ two_pos
    have h1sub_ne : (1 - X ^ r : ℝ[X]) ≠ 0 := fun h0 ↦
      (monic_X_pow_sub_C (1 : ℝ) hr_pos.ne').ne_zero
        (by calc (X ^ r - C 1 : ℝ[X]) = -(1 - X ^ r) := by simp
          _ = 0 := by rw [h0, neg_zero])
    have hmain_id : cyclotomic r ℝ * (1 - X ^ r : ℝ[X]) ^ (Dneg.card - 1) =
        (∏ d ∈ Dpos.erase r, (1 - X ^ d : ℝ[X])) * (∏ d ∈ Dneg, Q d) := by
      apply mul_left_cancel₀ h1sub_ne
      calc (1 - X ^ r : ℝ[X]) * (cyclotomic r ℝ * (1 - X ^ r : ℝ[X]) ^ (Dneg.card - 1))
          = cyclotomic r ℝ * (1 - X ^ r : ℝ[X]) ^ Dneg.card := by
            conv_rhs => rw [show Dneg.card = (Dneg.card - 1) + 1 by omega, pow_succ]
            ring
        _ = cyclotomic r ℝ * ∏ d ∈ Dneg, ((1 - X ^ d : ℝ[X]) * Q d) := by
            rw [Finset.prod_congr rfl hgeom, Finset.prod_const]
        _ = (cyclotomic r ℝ * ∏ d ∈ Dneg, (1 - X ^ d : ℝ[X])) * ∏ d ∈ Dneg, Q d := by
            rw [Finset.prod_mul_distrib, mul_assoc]
        _ = (∏ d ∈ Dpos, (1 - X ^ d : ℝ[X])) * (∏ d ∈ Dneg, Q d) := by rw [hmob_poly]
        _ = (1 - X ^ r : ℝ[X]) *
              ((∏ d ∈ Dpos.erase r, (1 - X ^ d : ℝ[X])) * (∏ d ∈ Dneg, Q d)) := by
            rw [← Finset.mul_prod_erase Dpos _ hr_mem_Dpos, mul_assoc]
    have hl1_pos_fac : (∏ d ∈ Dpos.erase r, (1 - X ^ d : ℝ[X])).l1Norm ≤
        (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by
      refine (l1Norm_prod_le _ _).trans ?_
      calc ∏ d ∈ Dpos.erase r, (1 - X ^ d : ℝ[X]).l1Norm
          ≤ ∏ _d ∈ Dpos.erase r, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _) fun d _ ↦
              (l1Norm_sub_le _ _).trans (by simp; norm_num)
        _ = (2 : ℝ) ^ (2 ^ (k - 1) - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hr_mem_Dpos, hDpos_card]
    have hl1_neg_fac : (∏ d ∈ Dneg, Q d).l1Norm ≤ (r : ℝ) ^ (2 ^ (k - 2)) := by
      refine (l1Norm_prod_le _ _).trans ?_
      calc ∏ d ∈ Dneg, (Q d).l1Norm
          ≤ ∏ d ∈ Dneg, ((r / d : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _) fun d _ ↦
              (l1Norm_sum_le _ _).trans (by simp [l1Norm_X_pow])
        _ = (r : ℝ) ^ (2 ^ (k - 2)) := by
            have hsq_eq : (∏ d ∈ Dneg, ((r / d : ℕ) : ℝ)) ^ 2 = ((r : ℝ) ^ (2 ^ (k - 2))) ^ 2 := by
              rw [← Nat.cast_prod, ← Nat.cast_pow, hprod_neg, Nat.cast_pow, ← pow_mul]
              congr 1; rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
            exact (sq_eq_sq₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)).mp
              hsq_eq
    have hexp_r : ((r.divisors.card : ℝ) / 2) = ((2 ^ (k - 1) : ℕ) : ℝ) := by
      have hdiv_card : r.divisors.card = 2 * 2 ^ (k - 1) := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hDpos_card, hDneg_card, two_mul]
      rw [hdiv_card, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hexp_r, Real.rpow_natCast]
    calc (cyclotomic r ℝ).l1Norm
        ≤ (cyclotomic r ℝ * (1 - X ^ r : ℝ[X]) ^ (Dneg.card - 1)).l1Norm :=
          l1Norm_le_l1Norm_mul_one_sub_X_pow_pow
            (by rw [natDegree_cyclotomic]; exact Nat.totient_lt r hr_gt1) _
      _ = ((∏ d ∈ Dpos.erase r, (1 - X ^ d : ℝ[X])) * (∏ d ∈ Dneg, Q d)).l1Norm := by rw [hmain_id]
      _ ≤ (∏ d ∈ Dpos.erase r, (1 - X ^ d : ℝ[X])).l1Norm * (∏ d ∈ Dneg, Q d).l1Norm :=
          l1Norm_mul_le _ _
      _ ≤ (2 : ℝ) ^ (2 ^ (k - 1) - 1) * (r : ℝ) ^ (2 ^ (k - 2)) :=
          mul_le_mul hl1_pos_fac hl1_neg_fac (l1Norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 ^ (k - 1)) * (r : ℝ) ^ (2 ^ (k - 2)) := by
          gcongr
          · norm_num
          · exact Nat.sub_le _ 1
      _ = (4 : ℝ) ^ (2 ^ (k - 2)) * (r : ℝ) ^ (2 ^ (k - 2)) := by
          have he : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
            conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          rw [he, pow_mul]; norm_num
      _ ≤ (r : ℝ) ^ (2 ^ (k - 2)) * (r : ℝ) ^ (2 ^ (k - 2)) := by
          gcongr; exact_mod_cast hr_ge4
      _ = (r : ℝ) ^ (2 ^ (k - 1)) := by
          rw [← pow_add, show 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) by
            rw [← two_mul, ← pow_succ', show k - 2 + 1 = k - 1 by omega]]

/-- Divisor-product $\ell^1$-norm bound: for every integer $n \ge 1$,
$\prod_{m \mid n,\, m > 1} \|\Phi_m\|_1 \le \exp\bigl(\tau(n)^2 \log n / 2\bigr)$. -/
theorem prod_l1Norm_cyclotomic_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ m ∈ n.divisors.erase 1, (Polynomial.cyclotomic m ℝ).l1Norm ≤
      Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n) / 2) := by
  have hne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hterm : ∀ m ∈ n.divisors.erase 1,
      (Polynomial.cyclotomic m ℝ).l1Norm ≤ Real.exp (((n.divisors.card : ℝ) * Real.log n) / 2) := by
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hm1, hmd⟩
    have hm_dvd := Nat.dvd_of_mem_divisors hmd
    have hm_pos := Nat.pos_of_mem_divisors hmd
    have hdiv_le : m.divisors.card ≤ n.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd hne hm_dvd)
    have h2 : (m : ℝ) ^ ((m.divisors.card : ℝ) / 2) ≤ (n : ℝ) ^ ((n.divisors.card : ℝ) / 2) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_of_dvd hn hm_dvd)
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (div_le_div_of_nonneg_right (by exact_mod_cast hdiv_le) (by norm_num)))
    rw [Real.rpow_def_of_pos hn_pos] at h2
    exact (l1Norm_cyclotomic_le (by omega)).trans (h2.trans_eq (by ring_nf))
  calc ∏ m ∈ n.divisors.erase 1, (Polynomial.cyclotomic m ℝ).l1Norm
      ≤ ∏ _m ∈ n.divisors.erase 1, Real.exp (((n.divisors.card : ℝ) * Real.log n) / 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _) hterm
    _ = Real.exp
          (((n.divisors.erase 1).card : ℝ) * (((n.divisors.card : ℝ) * Real.log n) / 2)) := by
        rw [Finset.prod_const, ← Real.exp_natCast_mul]
    _ ≤ Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n) / 2) := by
        apply Real.exp_le_exp.mpr
        have hcard_le : ((n.divisors.erase 1).card : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_erase_le
        calc ((n.divisors.erase 1).card : ℝ) * (((n.divisors.card : ℝ) * Real.log n) / 2)
            ≤ (n.divisors.card : ℝ) * (((n.divisors.card : ℝ) * Real.log n) / 2) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = ((n.divisors.card : ℝ) ^ 2 * Real.log n) / 2 := by ring

end Polynomial

namespace Nat

/-- As $n \to \infty$, $\tau(n)^2 \log n / \varphi(n) \to 0$. -/
theorem tendsto_card_divisors_sq_mul_log_div_totient :
    Filter.Tendsto (fun n : ℕ ↦ ((n.divisors.card : ℝ) ^ 2 * Real.log n) / (n.totient : ℝ))
      Filter.atTop (nhds 0) := by
  let C : ℝ := Nat.divisorRpowBoundConst (1 / 8)
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop (nhds 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hdom : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt 2 * C ^ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)))
      Filter.atTop (nhds 0) := by simpa using hlog.const_mul (Real.sqrt 2 * C ^ 2)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  rw [Real.norm_of_nonneg (by positivity)]
  have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num : (0 : ℝ) < 1 / 8) n
  have htau_sq : (n.divisors.card : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num] at h1
    exact h1
  have hphi : (n : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt 2 ≤ (n.totient : ℝ) := by
    have h1 := Nat.sqrt_half_le_totient n
    rwa [Real.sqrt_div hn_pos.le, Real.sqrt_eq_rpow] at h1
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  calc ((n.divisors.card : ℝ) ^ 2 * Real.log n) / (n.totient : ℝ)
      ≤ (C ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n) /
          ((n : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right htau_sq hlog_nn)
          (by positivity) hphi
    _ = Real.sqrt 2 * C ^ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by
        have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        rw [hhalf]
        have hq : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hq, hsqrt2.ne']

/-- As $n \to \infty$, $\tau(n) \log n / \varphi(n) \to 0$. -/
theorem tendsto_card_divisors_mul_log_div_totient :
    Filter.Tendsto (fun n : ℕ ↦ ((n.divisors.card : ℝ) * Real.log n) / (n.totient : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ tendsto_card_divisors_sq_mul_log_div_totient
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hsq : (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := by nlinarith
  gcongr

/-- As $n \to \infty$, $n^{1 / (\varphi(n)/2 - 1)} \to 1$. -/
theorem tendsto_rpow_inv_half_totient_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / ((n.totient : ℝ) / 2 - 1)))
      Filter.atTop (nhds 1) := by
  have hexp_zero : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / ((n.totient : ℝ) / 2 - 1)) Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun n : ℕ ↦ 4 * (((n.divisors.card : ℝ) * Real.log n) / (n.totient : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_card_divisors_mul_log_div_totient.const_mul 4
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 32] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hphi_ge : (4 : ℝ) ≤ (n.totient : ℝ) :=
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by
        have : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)).trans (Nat.sqrt_half_le_totient n)
    have hden_ge : (n.totient : ℝ) / 4 ≤ (n.totient : ℝ) / 2 - 1 := by linarith
    have hden_pos : 0 < (n.totient : ℝ) / 4 := by linarith
    have hden2_pos : 0 < (n.totient : ℝ) / 2 - 1 := by linarith
    rw [Real.norm_of_nonneg (div_nonneg hlog_nn hden2_pos.le)]
    have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    calc Real.log (n : ℝ) / ((n.totient : ℝ) / 2 - 1)
        ≤ Real.log (n : ℝ) / ((n.totient : ℝ) / 4) :=
          div_le_div_of_nonneg_left hlog_nn hden_pos hden_ge
      _ = 4 * (Real.log (n : ℝ) / (n.totient : ℝ)) := by ring
      _ ≤ 4 * (((n.divisors.card : ℝ) * Real.log n) / (n.totient : ℝ)) := by
          gcongr; nlinarith
  have hexp : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (Real.log (n : ℝ) / ((n.totient : ℝ) / 2 - 1)))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hexp_zero
    rw [Real.exp_zero] at h; exact h
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), mul_one_div]

end Nat

/-! ### Concrete Witnesses -/

namespace Polynomial

/-- Concrete witness at $n = 5$: $\deg(\mathrm{minpoly}\,\mathbb{Q}\,(2\cos(2\pi/5))) = 2$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div_five :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / 5))).natDegree = 2 := by
  simpa using Real.natDegree_minpoly_rat_two_mul_cos_two_pi_div_five

/-- Concrete witness at $n = 7$: $\deg(\mathrm{minpoly}\,\mathbb{Q}\,(2\cos(2\pi/7))) = 3$. -/
theorem natDegree_minpoly_two_mul_cos_two_pi_div_seven :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / 7))).natDegree = 3 := by
  have h := natDegree_minpoly_two_mul_cos_two_pi_div (n := 7) (by decide)
  rw [Nat.totient_prime Nat.prime_seven] at h; simpa using h

/-- Concrete witness at $n = 6$: $\|\Phi_6\|_1 = 3 \le 6^{\tau(6)/2} = 6^2$. -/
theorem l1Norm_cyclotomic_six :
    (Polynomial.cyclotomic 6 ℝ).l1Norm = 3 ∧
      (Polynomial.cyclotomic 6 ℝ).l1Norm ≤ (6 : ℝ) ^ ((Nat.divisors 6).card / 2 : ℝ) := by
  have hl1 : (Polynomial.cyclotomic 6 ℝ).l1Norm = 3 := by
    rw [cyclotomic_six]
    have hsupp : (X ^ 2 - X + 1 : ℝ[X]).support ⊆ Finset.range 3 := fun i hi ↦
      Finset.mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt (by compute_degree!))
    rw [l1Norm_eq_sum_of_support_subset _ hsupp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [coeff_one, coeff_X]; norm_num
  exact ⟨hl1, l1Norm_cyclotomic_le (n := 6) (by decide)⟩

end Polynomial

end L1NormAndLimits
