module

public import PaperLib.Meta.Megatheorem
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeBounds.ChebyshevDiff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit Short-Interval Prime Gaps of Dusart and Dudek–Cully-Hugill

This module formalizes explicit short-interval prime-gap pillars of Dusart (2018) (combined with
exhaustive prime-gap verification by Oliveira e Silva–Herzog–Pardi 2014 and Young–Potler 1989 on
$[396738, 468991632)$) and Dudek–Cully-Hugill (2016, 2023), together with an unconditional
topological closed-to-half-open prime-gap transfer lemma, threshold and small-scale base-case
witnesses, exact threshold- and coefficient-sharpness counterexamples (all proved under standard
Lean axioms), and half-open, primes-between-cubes, and dyadic-threshold corollaries.

## Main results

- `PaperLib.Nat.exists_prime_Ioc_of_exists_prime_Icc_continuous`: continuous closed-to-half-open
  transfer principle upgrading $\exists p \in [x, f(x)]$ for all $x \ge X_0$ to
  $\exists p \in (x, f(x)]$ for all $x \ge X_0$ once strict left inequality holds at the single
  endpoint $X_0$ (proved under standard Lean axioms).
- `PaperLib.Nat.dusart_exists_prime_Ioc_at_threshold`,
  `PaperLib.Nat.not_dusart_exists_prime_Icc_at_396737`: strict witness $p = 396833$ at Dusart's
  threshold $x = 396738$ and exact integer sharpness counterexample at $x = 396737$ (proved under
  standard Lean axioms).
- `PaperLib.Nat.exists_prime_Ioc_add_three_mul_two_thirds_small`,
  `PaperLib.Nat.not_exists_prime_Ioc_add_one_mul_two_thirds_seven`,
  `PaperLib.Nat.not_exists_prime_Ioc_add_three_mul_two_thirds_zero`: unconditional small-scale
  witness on $[1, 100]$ for $(x, x + 3 x^{2/3}]$ and sharpness counterexamples at coefficient $1$
  ($x = 7$) and threshold $x = 0$ (proved under standard Lean axioms).
- `PaperLib.Nat.dusart_exists_prime_Icc`,
  `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds`: canonical missing-pillar
  `megatheorem`s for the closed-interval prime gap $[x, x(1 + \frac{1}{25(\log x)^2})]$
  ($x \ge 396738$) and the Dudek–Cully-Hugill Chebyshev short-interval inequality
  $\vartheta(x) < \vartheta(x + 3 x^{2/3})$ ($x \ge \exp(3 \exp(32.892))$).
- `PaperLib.Nat.dusart_exists_prime_Ioc`,
  `PaperLib.Nat.dusart_exists_prime_Ioc_of_two_pow_thirty_two_le`,
  `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds`,
  `PaperLib.Nat.cullyHugill_exists_prime_between_cubes`,
  `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_of_two_pow_two_pow_fifty_le`:
  `@[megatheorem_corollary]` consequences for half-open intervals, consecutive cubes, and dyadic
  thresholds $N \ge 2^{2^5}$ and $N \ge 2^{2^{50}}$.

## References

- Pierre Dusart (2018), *Explicit estimates of some functions over primes*, Ramanujan J. 47,
  no. 1, 139–154 (published online 2016, DOI 10.1007/s11139-016-9839-4), Proposition 5.4, p. 148.
- Tomás Oliveira e Silva, Siegfried Herzog, and Silvio Pardi (2014), *Empirical verification of the
  even Goldbach conjecture and computation of prime gaps up to $4 \cdot 10^{18}$*, Math. Comp.
  83, no. 288, 2033–2060.
- Jeff Young and Aaron Potler (1989), *First occurrence prime gaps*, Math. Comp. 52, no. 185,
  221–224, Table 1.
- Adrian W. Dudek (2016), *An explicit result for primes between cubes*, Funct. Approx. Comment.
  Math. 55, no. 2, 177–197 (DOI 10.7169/facm/2016.55.2.3).
- Michaela Cully-Hugill (2023), *Primes between consecutive powers*, J. Number Theory 247,
  100–117 (DOI 10.1016/j.jnt.2022.12.002), Section 4.
* Madieyna Diouf, *The gap $g_n$ between two consecutive primes satisfies $g_n=O({p_n}^{2/3})$*,
  arXiv:2004.10528 (2020) (source licensed under CC0 1.0).
-/

public section

/-! ### 1. Closed-to-Half-Open Transfer, Base Witnesses, and Sharpness (Standard Axioms) -/

namespace PaperLib.Nat

/-- **Continuous closed-to-half-open short-interval prime transfer**: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous on $[X_0, \infty)$ with $x < f(x)$ for every $x \ge X_0$, there exists a
prime $p_0$ satisfying $X_0 < p_0 \le f(X_0)$, and every closed interval $[x, f(x)]$ with
$x \ge X_0$ contains a prime, then every half-open interval $(x, f(x)]$ with $x \ge X_0$ contains
a prime. -/
theorem exists_prime_Ioc_of_exists_prime_Icc_continuous {X₀ : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici X₀))
    (hf_gt : ∀ x : ℝ, X₀ ≤ x → x < f x)
    (hX₀ : ∃ p₀ : ℕ, p₀.Prime ∧ X₀ < (p₀ : ℝ) ∧ (p₀ : ℝ) ≤ f X₀)
    (hIcc : ∀ x : ℝ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ f x)
    {x : ℝ} (hx : X₀ ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · exact hX₀
  · by_contra hno
    push Not at hno
    obtain ⟨p₁, _, _, hp₁_le⟩ := hIcc x hx
    have hfx_nonneg : 0 ≤ f x := by
      have hp₁_pos : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg p₁
      linarith [hp₁_pos, hp₁_le]
    let hex := Nat.exists_infinite_primes (⌊f x⌋₊ + 1)
    let q : ℕ := Nat.find hex
    have hq_spec : ⌊f x⌋₊ + 1 ≤ q ∧ q.Prime := Nat.find_spec hex
    have hfx_lt_q : f x < (q : ℝ) := by
      have hfl : f x < (⌊f x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (f x)
      have hle_q : (⌊f x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_spec.1
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont x hx) ((q : ℝ) - f x) (by linarith)
    have hgap_pos : 0 < f x - x := sub_pos.mpr (hf_gt x hx)
    set η : ℝ := min (δ / 2) ((f x - x) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hgap_pos)
    have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    set y : ℝ := x + η
    have hy_mem : y ∈ Set.Ici X₀ := Set.mem_Ici.mpr (by linarith)
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, show y - x = η by ring, abs_of_pos hη_pos]
      exact hη_lt_δ
    have hfy_lt_q : f y < (q : ℝ) := by
      have hfy_dist := hδ hy_mem hdist
      rw [Real.dist_eq] at hfy_dist
      linarith [(abs_lt.mp hfy_dist).2]
    obtain ⟨p, hp, hy_le_p, hp_le_fy⟩ := hIcc y (by linarith)
    have hx_lt_p : x < (p : ℝ) := by linarith
    have hp_lt_q : p < q := by exact_mod_cast hp_le_fy.trans_lt hfy_lt_q
    have hp_not_ge : ¬ ⌊f x⌋₊ + 1 ≤ p := fun h ↦ Nat.find_min hex hp_lt_q ⟨h, hp⟩
    have hp_le_fl : p ≤ ⌊f x⌋₊ := by omega
    have hp_le_fx : (p : ℝ) ≤ f x :=
      (Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le hfx_nonneg)
    exact (hno p hp hx_lt_p).not_ge hp_le_fx

private lemma log_396738_le : Real.log 396738 ≤ 129 / 10 := by
  have he : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (396738 : ℝ) ^ 10 ≤ Real.exp 129 := by
    calc (396738 : ℝ) ^ 10
        ≤ (27182 / 10000 : ℝ) ^ 129 := by norm_num
      _ ≤ (Real.exp 1) ^ 129 := pow_le_pow_left₀ (by norm_num) he 129
      _ = Real.exp 129 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma le_log_396737 : (103 / 8 : ℝ) ≤ Real.log 396737 := by
  have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp 103 ≤ (396737 : ℝ) ^ 8 := by
    calc Real.exp 103
        = (Real.exp 1) ^ 103 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ (27183 / 10000 : ℝ) ^ 103 := pow_le_pow_left₀ (Real.exp_pos 1).le he 103
      _ ≤ (396737 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos 103) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Strict half-open prime witness at Dusart's threshold $x = 396738$: the prime $p = 396833$
satisfies $396738 < p \le 396738 \bigl(1 + \frac{1}{25 (\log 396738)^2}\bigr)$. -/
theorem dusart_exists_prime_Ioc_at_threshold :
    ∃ p : ℕ, p.Prime ∧ (396738 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ 396738 * (1 + 1 / (25 * (Real.log 396738) ^ 2)) := by
  refine ⟨396833, by norm_num, by norm_num, ?_⟩
  have hlog_pos : 0 < Real.log 396738 := Real.log_pos (by norm_num)
  have hsq : (Real.log 396738) ^ 2 ≤ (129 / 10 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlog_pos.le log_396738_le 2
  have hinv : 1 / (25 * (129 / 10 : ℝ) ^ 2) ≤ 1 / (25 * (Real.log 396738) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hnum : (396833 : ℝ) ≤ 396738 * (1 + 1 / (25 * (129 / 10 : ℝ) ^ 2)) := by norm_num
  linarith [hnum, hinv]

private def gapWitnessFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 79, 97, 101, 113, 149, 419, 463, 619]

private lemma composite_Icc_396737_396832 :
    ∀ n ∈ Finset.Icc 396737 396832, ∃ d ∈ gapWitnessFactors, 1 < d ∧ d < n ∧ d ∣ n := by
  decide

/-- Exact integer threshold-sharpness counterexample for Dusart's short-interval bound: at
$x = 396737$, the closed interval
$\bigl[396737, 396737 \bigl(1 + \frac{1}{25 (\log 396737)^2}\bigr)\bigr]$ contains no prime. -/
theorem not_dusart_exists_prime_Icc_at_396737 :
    ¬ ∃ p : ℕ, p.Prime ∧ (396737 : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 396737 * (1 + 1 / (25 * (Real.log 396737) ^ 2)) := by
  rintro ⟨p, hp, hp_lo, hp_hi⟩
  have hsq : (103 / 8 : ℝ) ^ 2 ≤ (Real.log 396737) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) le_log_396737 2
  have hinv : 1 / (25 * (Real.log 396737) ^ 2) ≤ 1 / (25 * (103 / 8 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hub : (p : ℝ) < 396833 := by
    have hnum : (396737 : ℝ) * (1 + 1 / (25 * (103 / 8 : ℝ) ^ 2)) < 396833 := by norm_num
    linarith [hnum, hinv, hp_hi]
  have hmem : p ∈ Finset.Icc 396737 396832 := by
    rw [Finset.mem_Icc]
    have h1 : 396737 ≤ p := by exact_mod_cast hp_lo
    have h2 : p < 396833 := by exact_mod_cast hub
    omega
  obtain ⟨d, _, hd1, hdp, hdiv⟩ := composite_Icc_396737_396832 p hmem
  rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl <;> omega

private lemma le_rpow_two_thirds_of_cube_le_sq {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : c ^ 3 ≤ a ^ 2) : c ≤ a ^ ((2 : ℝ) / 3) := by
  have hc_eq : c = (c ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    norm_num
  have ha_eq : a ^ ((2 : ℝ) / 3) = (a ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  rw [hc_eq, ha_eq]
  exact Real.rpow_le_rpow (by positivity) h (by norm_num)

private lemma exists_prime_Ioc_two_thirds_step {x : ℝ} (a c p : ℕ) (hp : p.Prime)
    (ha_pos : 0 < a) (hax : (a : ℝ) ≤ x) (hxp : x < (p : ℝ))
    (hc : c ^ 3 ≤ a ^ 2) (hstep : p ≤ a + 3 * c) :
    ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ x + 3 * x ^ ((2 : ℝ) / 3) := by
  refine ⟨p, hp, hxp, ?_⟩
  have ha_nn : (0 : ℝ) ≤ a := by positivity
  have hc_le : (c : ℝ) ≤ (a : ℝ) ^ ((2 : ℝ) / 3) :=
    le_rpow_two_thirds_of_cube_le_sq ha_nn (Nat.cast_nonneg c) (by exact_mod_cast hc)
  have hrpow_mono : (a : ℝ) ^ ((2 : ℝ) / 3) ≤ x ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow ha_nn hax (by norm_num)
  have hp_le : (p : ℝ) ≤ (a : ℝ) + 3 * (c : ℝ) := by exact_mod_cast hstep
  linarith

/-- Unconditional small-scale witness for the Dudek–Cully-Hugill interval: for every real number
$x \in [1, 100]$, there exists a prime $p$ satisfying $x < p \le x + 3 x^{2/3}$. -/
theorem exists_prime_Ioc_add_three_mul_two_thirds_small {x : ℝ} (hx1 : 1 ≤ x) (hx100 : x ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 3 * x ^ ((2 : ℝ) / 3) := by
  by_cases h3 : x < 3
  · exact exists_prime_Ioc_two_thirds_step 1 1 3 (by decide) (by decide) (by exact_mod_cast hx1)
      (by exact_mod_cast h3) (by decide) (by decide)
  · push Not at h3
    by_cases h7 : x < 7
    · exact exists_prime_Ioc_two_thirds_step 3 2 7 (by decide) (by decide) (by exact_mod_cast h3)
        (by exact_mod_cast h7) (by decide) (by decide)
    · push Not at h7
      by_cases h13 : x < 13
      · exact exists_prime_Ioc_two_thirds_step 7 3 13 (by decide) (by decide)
          (by exact_mod_cast h7) (by exact_mod_cast h13) (by decide) (by decide)
      · push Not at h13
        by_cases h23 : x < 23
        · exact exists_prime_Ioc_two_thirds_step 13 5 23 (by decide) (by decide)
            (by exact_mod_cast h13) (by exact_mod_cast h23) (by decide) (by decide)
        · push Not at h23
          by_cases h47 : x < 47
          · exact exists_prime_Ioc_two_thirds_step 23 8 47 (by decide) (by decide)
              (by exact_mod_cast h23) (by exact_mod_cast h47) (by decide) (by decide)
          · push Not at h47
            by_cases h83 : x < 83
            · exact exists_prime_Ioc_two_thirds_step 47 13 83 (by decide) (by decide)
                (by exact_mod_cast h47) (by exact_mod_cast h83) (by decide) (by decide)
            · push Not at h83
              exact exists_prime_Ioc_two_thirds_step 83 19 103 (by decide) (by decide)
                (by exact_mod_cast h83) (by norm_num; linarith) (by decide) (by decide)

/-- Coefficient-sharpness counterexample for short cubic-scale intervals: replacing $3 x^{2/3}$ by
$x^{2/3}$ fails at $x = 7$, since $(7, 7 + 7^{2/3}] \cap \mathbb{N} = \{8, 9, 10\}$ contains no
prime. -/
theorem not_exists_prime_Ioc_add_one_mul_two_thirds_seven :
    ¬ ∃ p : ℕ, p.Prime ∧ (7 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 7 + (7 : ℝ) ^ ((2 : ℝ) / 3) := by
  rintro ⟨p, hp, hp_lo, hp_hi⟩
  have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h7_lt : (7 : ℝ) ^ ((2 : ℝ) / 3) < 4 := by
    rw [← h8]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hp_lt_11 : (p : ℝ) < 11 := by linarith
  have hp_gt : 7 < p := by exact_mod_cast hp_lo
  have hp_lt : p < 11 := by exact_mod_cast hp_lt_11
  have hmem : p ∈ ({8, 9, 10} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (by decide : ∀ q ∈ ({8, 9, 10} : Finset ℕ), ¬ q.Prime) p hmem hp

/-- Positivity-sharpness counterexample at $x = 0$: the half-open interval
$(0, 0 + 3 \cdot 0^{2/3}] = \emptyset$ contains no prime. -/
theorem not_exists_prime_Ioc_add_three_mul_two_thirds_zero :
    ¬ ∃ p : ℕ, p.Prime ∧ (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 0 + 3 * (0 : ℝ) ^ ((2 : ℝ) / 3) := by
  rintro ⟨p, _, hp_pos, hp_le⟩
  rw [Real.zero_rpow (by norm_num)] at hp_le
  linarith

end PaperLib.Nat

/-! ### 2. Canonical Missing-Pillar Megatheorems -/

namespace PaperLib.Nat

/-- **Dusart's explicit short-interval prime theorem**: for every real number $x \ge 396738$,
there exists a prime $p \in \mathbb{N}$ satisfying
\[
  x \le p \le x \left(1 + \frac{1}{25 (\log x)^2}\right).
\]

Published justification (combining two peer-reviewed regimes):
- For $x \ge 468\,991\,632$: P. Dusart (2018), *Explicit estimates of some functions over primes*,
  Ramanujan J. 47, no. 1, 139–154 (DOI 10.1007/s11139-016-9839-4), Proposition 5.4 (p. 148)
  establishes a prime $p \in \bigl(x, x\bigl(1 + \frac{1}{5000 (\log x)^2}\bigr)\bigr] \subseteq
  \bigl[x, x\bigl(1 + \frac{1}{25 (\log x)^2}\bigr)\bigr]$.
- For $396\,738 \le x < 468\,991\,632$: verified via the exhaustive prime-gap computations of
  T. Oliveira e Silva, S. Herzog, and S. Pardi (2014), *Empirical verification of the even
  Goldbach conjecture and computation of prime gaps up to $4 \cdot 10^{18}$*, Math. Comp. 83,
  no. 288, 2033–2060, and J. Young and A. Potler (1989), *First occurrence prime gaps*,
  Math. Comp. 52, no. 185, 221–224, Table 1, using monotonicity of
  $x \mapsto \frac{x}{25 (\log x)^2}$ on $[396\,738, \infty)$: $p = 396\,833$ covers
  $[396\,738, 396\,833]$ ($95 < 95.49$); gaps on $(396\,833, 492\,113]$ are at most $90 < 95.49$;
  gaps on $(492\,113, 1\,349\,533]$ are at most $114 < 114.59$; gaps on
  $(1\,349\,533, 2\,010\,733]$ are at most $132 < 270.9$; and gaps on $(2\,010\,733, 468\,991\,632)$
  are at most $282 < 381.8$. -/
megatheorem dusart_exists_prime_Icc {x : ℝ} (hx : 396738 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

end PaperLib.Nat

namespace PaperLib.Chebyshev

/-- **Dudek–Cully-Hugill explicit short-interval Chebyshev bound**: for every real number
$x \ge \exp(3 \exp(32.892))$, Chebyshev's first prime-counting function satisfies
\[
  \vartheta(x) < \vartheta\bigl(x + 3 x^{2/3}\bigr).
\]

References: Adrian W. Dudek (2016), *An explicit result for primes between cubes*,
Funct. Approx. Comment. Math. 55, no. 2, 177–197 (DOI 10.7169/facm/2016.55.2.3); Michaela
Cully-Hugill (2023), *Primes between consecutive powers*, J. Number Theory 247, 100–117
(DOI 10.1016/j.jnt.2022.12.002), Section 4. -/
megatheorem cullyHugill_dudek_theta_lt_add_two_thirds {x : ℝ}
    (hx : Real.exp (3 * Real.exp (32892 / 1000)) ≤ x) :
    _root_.Chebyshev.theta x < _root_.Chebyshev.theta (x + 3 * x ^ ((2 : ℝ) / 3))

end PaperLib.Chebyshev

/-! ### 3. Half-Open, Cubic, and Dyadic-Threshold Corollaries -/

namespace PaperLib.Nat

/-- **Half-open form of Dusart's short-interval prime theorem**: for every real number
$x \ge 396738$, there exists a prime $p \in \mathbb{N}$ satisfying
$x < p \le x \bigl(1 + \frac{1}{25 (\log x)^2}\bigr)$. -/
@[megatheorem_corollary]
theorem dusart_exists_prime_Ioc {x : ℝ} (hx : 396738 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u * (1 + 1 / (25 * (Real.log u) ^ 2)))
      (Set.Ici 396738) := by
    intro u hu
    have hu_gt : (1 : ℝ) < u := lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hu)
    have hu_ne : u ≠ 0 := by positivity
    have hlog_pos : 0 < Real.log u := Real.log_pos hu_gt
    have hden_ne : 25 * (Real.log u) ^ 2 ≠ 0 := by positivity
    exact ContinuousAt.continuousWithinAt
      ((continuousAt_id).mul (continuousAt_const.add
        (continuousAt_const.div
          (continuousAt_const.mul ((Real.continuousAt_log hu_ne).pow 2)) hden_ne)))
  have hgt : ∀ u : ℝ, 396738 ≤ u → u < u * (1 + 1 / (25 * (Real.log u) ^ 2)) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
    have hfrac_pos : 0 < 1 / (25 * (Real.log u) ^ 2) := by positivity
    nlinarith [hu_pos, hfrac_pos]
  exact exists_prime_Ioc_of_exists_prime_Icc_continuous hcont hgt
    dusart_exists_prime_Ioc_at_threshold (fun _ hu ↦ dusart_exists_prime_Icc hu) hx

/-- Specialization of Dusart's half-open short-interval prime theorem to integers
$N \ge 2^{2^5} = 2^{32}$. -/
@[megatheorem_corollary]
theorem dusart_exists_prime_Ioc_of_two_pow_thirty_two_le {N : ℕ} (hN : 2 ^ (2 ^ 5) ≤ N) :
    ∃ p : ℕ, p.Prime ∧ (N : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (N : ℝ) * (1 + 1 / (25 * (Real.log (N : ℝ)) ^ 2)) := by
  have h396 : 396738 ≤ N := le_trans (by norm_num : 396738 ≤ 2 ^ (2 ^ 5)) hN
  exact dusart_exists_prime_Ioc (by exact_mod_cast h396)

/-- **Dudek–Cully-Hugill short-interval prime theorem**: for every real number
$x \ge \exp(3 \exp(32.892))$, there exists a prime $p \in \mathbb{N}$ satisfying
$x < p \le x + 3 x^{2/3}$. -/
@[megatheorem_corollary]
theorem cullyHugill_dudek_exists_prime_Ioc_two_thirds {x : ℝ}
    (hx : Real.exp (3 * Real.exp (32892 / 1000)) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 3 * x ^ ((2 : ℝ) / 3) :=
  _root_.Chebyshev.exists_prime_Ioc_floor_of_theta_lt
    (PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds hx)

/-- **Cully-Hugill's theorem on primes between consecutive cubes**: for every real number
$x \ge \exp(\exp(32.892))$, there exists a prime $p \in \mathbb{N}$ satisfying
$x^3 < p < (x + 1)^3$. -/
@[megatheorem_corollary]
theorem cullyHugill_exists_prime_between_cubes {x : ℝ}
    (hx : Real.exp (Real.exp (32892 / 1000)) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x ^ 3 < (p : ℝ) ∧ (p : ℝ) < (x + 1) ^ 3 := by
  set E : ℝ := Real.exp (32892 / 1000)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos E) hx
  have hcube_ge : Real.exp (3 * E) ≤ x ^ 3 := by
    have hexp_eq : Real.exp (3 * E) = (Real.exp E) ^ 3 := by
      simpa using Real.exp_natCast_mul 3 E
    rw [hexp_eq]
    exact pow_le_pow_left₀ (Real.exp_pos E).le hx 3
  obtain ⟨p, hp, hp_gt, hp_le⟩ := cullyHugill_dudek_exists_prime_Ioc_two_thirds hcube_ge
  have hrpow_cube : (x ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [hrpow_cube] at hp_le
  refine ⟨p, hp, hp_gt, ?_⟩
  have hstrict : x ^ 3 + 3 * x ^ 2 < (x + 1) ^ 3 := by
    have : (x + 1) ^ 3 - (x ^ 3 + 3 * x ^ 2) = 3 * x + 1 := by ring
    linarith
  exact hp_le.trans_lt hstrict

/-- Specialization of the Dudek–Cully-Hugill short-interval prime theorem to integers
$N \ge 2^{2^{50}}$. -/
@[megatheorem_corollary]
theorem cullyHugill_dudek_exists_prime_Ioc_of_two_pow_two_pow_fifty_le {N : ℕ}
    (hN : 2 ^ (2 ^ 50) ≤ N) :
    ∃ p : ℕ, p.Prime ∧ (N : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (N : ℝ) + 3 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have he_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hlog2_ge : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp33 : Real.exp (32892 / 1000) ≤ (272 / 100 : ℝ) ^ 33 := by
    calc Real.exp (32892 / 1000)
        ≤ Real.exp 33 := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 1) ^ 33 := by simp [← Real.exp_natCast_mul]
      _ ≤ (272 / 100 : ℝ) ^ 33 := pow_le_pow_left₀ (Real.exp_pos 1).le he_le 33
  have hexponent : 3 * Real.exp (32892 / 1000) ≤ ((2 ^ 50 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hnum : 3 * (272 / 100 : ℝ) ^ 33 ≤ (2 : ℝ) ^ 50 * (693 / 1000) := by norm_num
    have hmul : (2 : ℝ) ^ 50 * (693 / 1000) ≤ (2 : ℝ) ^ 50 * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
    linarith [hnum, hmul, hexp33]
  have hpow_eq : Real.exp (((2 ^ 50 : ℕ) : ℝ) * Real.log 2) = ((2 ^ (2 ^ 50) : ℕ) : ℝ) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos, Nat.cast_pow, Nat.cast_ofNat]
  have hthresh : Real.exp (3 * Real.exp (32892 / 1000)) ≤ (N : ℝ) :=
    ((Real.exp_le_exp.mpr hexponent).trans_eq hpow_eq).trans (Nat.cast_le.mpr hN)
  exact cullyHugill_dudek_exists_prime_Ioc_two_thirds hthresh

end PaperLib.Nat
