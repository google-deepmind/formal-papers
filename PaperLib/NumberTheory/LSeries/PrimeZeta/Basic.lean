module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# The Prime Zeta Function: Definitions, Convergence, and Comparison with $\zeta$

This module introduces the complex and real prime zeta functions
$$P(s) = \sum_{p} p^{-s} \qquad (s \in \mathbb{C}), \qquad
  P_{\mathbb{R}}(s) = \sum_{p} p^{-s} \qquad (s \in \mathbb{R}),$$
defined as unconditional sums over `Nat.Primes` (evaluating to `0` outside the half-plane of
convergence $\mathrm{Re}(s) > 1$), and establishes their foundational convergence, reindexing,
positivity, monotonicity, and Riemann-zeta comparison properties.

## Main definitions

- `PaperLib.Complex.primeZeta`, `PaperLib.Complex.primeZeta_def`: the complex prime zeta function
  $\sum_{p} p^{-s}$ over `Nat.Primes` and its definitional unfolding.
- `PaperLib.Real.primeZeta`, `PaperLib.Real.primeZeta_def`: the real prime zeta function
  $\sum_{p} p^{-s}$ over `Nat.Primes` and its definitional unfolding.

## Main results

- `PaperLib.Complex.summable_prime_cpow_neg_iff`: exact summability equivalence
  `Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) ↔ 1 < s.re`.
- `PaperLib.Complex.primeZeta_eq_tsum_ite`, `PaperLib.Complex.primeZeta_of_re_le_one`,
  `PaperLib.Complex.primeZeta_one`, `PaperLib.Complex.primeZeta_zero`: reindexing over `ℕ` via
  `if n.Prime then ... else 0` and vanishing for `s.re ≤ 1`.
- `PaperLib.Real.summable_prime_rpow_neg_iff`: exact summability equivalence
  `Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)) ↔ 1 < s`.
- `PaperLib.Real.primeZeta_eq_tsum_ite`, `PaperLib.Real.primeZeta_of_le_one`,
  `PaperLib.Real.primeZeta_one`, `PaperLib.Real.primeZeta_zero`: reindexing over `ℕ` and vanishing
  for `s ≤ 1`.
- `PaperLib.Complex.primeZeta_ofReal`, `PaperLib.Real.primeZeta_eq_re_complex`: agreement between
  the complex and real prime zeta functions along `ℝ ↪ ℂ`.
- `PaperLib.Real.primeZeta_natCast`, `PaperLib.Real.primeZeta_natCast_eq_tsum_ite`:
  natural-exponent formulas in terms of `((p : ℝ) ^ k)⁻¹`.
- `PaperLib.Real.primeZeta_nonneg`, `PaperLib.Real.primeZeta_pos`,
  `PaperLib.Real.primeZeta_strictAntiOn`: nonnegativity, positivity on `(1, ∞)`, and strict
  antitoneness on `Set.Ioi 1`.
- `PaperLib.Real.primeZeta_lt_riemannZeta_sub_one`: strict comparison
  `PaperLib.Real.primeZeta s < (riemannZeta s).re - 1` for `1 < s`.
- `PaperLib.Real.one_div_four_lt_primeZeta_two`,
  `PaperLib.Real.primeZeta_two_lt_riemannZeta_two_sub_one`: explicit bounds at `s = 2`.

## References

- C.-E. Fröberg, *On the prime zeta function*, BIT **8** (1968), 187–202,
  doi:10.1007/bf01933420.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, doi:10.1017/cbo9780511618314.
* Raghavendra N. Bhat, Sundarraman Madhusudanan, *Algebraic Results on SP Numbers along with a
  generalization*, arXiv:2211.09009 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Complex

/-- The complex prime zeta function $P(s) = \sum_{p} p^{-s}$, defined as the unconditional sum over
`Nat.Primes` (evaluating to `0` when $\mathrm{Re}(s) \le 1$). -/
noncomputable def primeZeta (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (p : ℂ) ^ (-s)

/-- Definitional unfolding for `PaperLib.Complex.primeZeta`. -/
theorem primeZeta_def (s : ℂ) :
    primeZeta s = ∑' p : Nat.Primes, (p : ℂ) ^ (-s) := by
  rfl

/-- The complex prime Dirichlet series $\sum_{p} p^{-s}$ is summable if and only if
$1 < \mathrm{Re}(s)$. -/
theorem summable_prime_cpow_neg_iff {s : ℂ} :
    Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) ↔ 1 < s.re := by
  rw [← summable_norm_iff]
  have hnorm :
      (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s)‖) = fun p : Nat.Primes ↦ (p : ℝ) ^ (-s.re) := by
    ext p
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    rw [← _root_.Complex.ofReal_natCast, _root_.Complex.norm_cpow_eq_rpow_re_of_pos hp,
      _root_.Complex.neg_re]
  rw [hnorm, Nat.Primes.summable_rpow, neg_lt_neg_iff]

/-- Reindexing `PaperLib.Complex.primeZeta s` as an infinite sum over `ℕ` supported on primes. -/
theorem primeZeta_eq_tsum_ite {s : ℂ} :
    primeZeta s = ∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0 := by
  rw [primeZeta_def]
  exact Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ (n : ℂ) ^ (-s))

/-- Outside the half-plane of convergence ($\mathrm{Re}(s) \le 1$), `PaperLib.Complex.primeZeta s`
evaluates to `0` by the `tsum` convention for non-summable series. -/
theorem primeZeta_of_re_le_one {s : ℂ} (hs : s.re ≤ 1) :
    primeZeta s = 0 := by
  rw [primeZeta_def]
  exact tsum_eq_zero_of_not_summable (mt summable_prime_cpow_neg_iff.mp (not_lt.mpr hs))

/-- At $s = 1$, `PaperLib.Complex.primeZeta 1 = 0`. -/
@[simp, grind =]
theorem primeZeta_one : primeZeta 1 = 0 :=
  primeZeta_of_re_le_one (by simp)

/-- At $s = 0$, `PaperLib.Complex.primeZeta 0 = 0`. -/
@[simp, grind =]
theorem primeZeta_zero : primeZeta 0 = 0 :=
  primeZeta_of_re_le_one (by simp)

end PaperLib.Complex

namespace PaperLib.Real

/-- The real prime zeta function $P_{\mathbb{R}}(s) = \sum_{p} p^{-s}$, defined as the
unconditional sum over `Nat.Primes` (evaluating to `0` when $s \le 1$). -/
noncomputable def primeZeta (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, (p : ℝ) ^ (-s)

/-- Definitional unfolding for `PaperLib.Real.primeZeta`. -/
theorem primeZeta_def (s : ℝ) :
    primeZeta s = ∑' p : Nat.Primes, (p : ℝ) ^ (-s) := by
  rfl

/-- The real prime Dirichlet series $\sum_{p} p^{-s}$ is summable if and only if $1 < s$. -/
theorem summable_prime_rpow_neg_iff {s : ℝ} :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s)) ↔ 1 < s :=
  Nat.Primes.summable_rpow.trans neg_lt_neg_iff

/-- Reindexing `PaperLib.Real.primeZeta s` as an infinite sum over `ℕ` supported on primes. -/
theorem primeZeta_eq_tsum_ite {s : ℝ} :
    primeZeta s = ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-s) else 0 := by
  rw [primeZeta_def]
  exact Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ (n : ℝ) ^ (-s))

/-- For $s \le 1$, `PaperLib.Real.primeZeta s` evaluates to `0` by the `tsum` convention for
non-summable series. -/
theorem primeZeta_of_le_one {s : ℝ} (hs : s ≤ 1) :
    primeZeta s = 0 := by
  rw [primeZeta_def]
  exact tsum_eq_zero_of_not_summable (mt summable_prime_rpow_neg_iff.mp (not_lt.mpr hs))

/-- At $s = 1$, `PaperLib.Real.primeZeta 1 = 0`. -/
@[simp, grind =]
theorem primeZeta_one : primeZeta 1 = 0 :=
  primeZeta_of_le_one le_rfl

/-- At $s = 0$, `PaperLib.Real.primeZeta 0 = 0`. -/
@[simp, grind =]
theorem primeZeta_zero : primeZeta 0 = 0 :=
  primeZeta_of_le_one zero_le_one

end PaperLib.Real

namespace PaperLib.Complex

/-- For every real $s \in \mathbb{R}$, the complex prime zeta function at $(s : \mathbb{C})$ agrees
with the cast of the real prime zeta function `PaperLib.Real.primeZeta s`. -/
theorem primeZeta_ofReal (s : ℝ) :
    primeZeta s = (PaperLib.Real.primeZeta s : ℂ) := by
  rw [primeZeta_def, PaperLib.Real.primeZeta_def, _root_.Complex.ofReal_tsum]
  refine tsum_congr fun p ↦ ?_
  rw [← _root_.Complex.ofReal_natCast, _root_.Complex.ofReal_cpow (Nat.cast_nonneg _),
    _root_.Complex.ofReal_neg]

end PaperLib.Complex

namespace PaperLib.Real

/-- For every real $s \in \mathbb{R}$, `PaperLib.Real.primeZeta s` equals the real part of
`PaperLib.Complex.primeZeta s`. -/
theorem primeZeta_eq_re_complex (s : ℝ) :
    primeZeta s = (PaperLib.Complex.primeZeta s).re := by
  rw [PaperLib.Complex.primeZeta_ofReal, _root_.Complex.ofReal_re]

/-- At any natural number $k \in \mathbb{N}$, `PaperLib.Real.primeZeta k` equals the sum of
`((p : ℝ) ^ k)⁻¹` over `Nat.Primes`. -/
theorem primeZeta_natCast (k : ℕ) :
    primeZeta k = ∑' p : Nat.Primes, ((p : ℝ) ^ k)⁻¹ := by
  rw [primeZeta_def]
  refine tsum_congr fun p ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]

/-- At any integer $k \ge 1$, `PaperLib.Real.primeZeta k` equals the sum over `ℕ` of
`((n : ℝ) ^ k)⁻¹` supported on primes. -/
theorem primeZeta_natCast_eq_tsum_ite {k : ℕ} (hk : 1 ≤ k) :
    primeZeta k = ∑' n : ℕ, if n.Prime then ((n : ℝ) ^ k)⁻¹ else 0 := by
  rcases eq_or_lt_of_le hk with rfl | _
  · have hdiv : ¬ Summable (fun n : ℕ ↦ if n.Prime then ((n : ℝ) ^ 1)⁻¹ else 0) := by
      have hne : (fun n : ℕ ↦ if n.Prime then ((n : ℝ) ^ 1)⁻¹ else 0) =
          Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) := by
        ext n
        by_cases hp : n.Prime <;> simp [hp, pow_one, one_div]
      rw [hne]
      exact not_summable_one_div_on_primes
    rw [Nat.cast_one, primeZeta_one, tsum_eq_zero_of_not_summable hdiv]
  · rw [primeZeta_natCast k]
    exact Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹)

/-- For every real $s \in \mathbb{R}$, `0 ≤ PaperLib.Real.primeZeta s`. -/
theorem primeZeta_nonneg (s : ℝ) : 0 ≤ primeZeta s := by
  rw [primeZeta_def]
  exact tsum_nonneg fun p ↦ _root_.Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- For every real $s > 1$, `0 < PaperLib.Real.primeZeta s`. -/
theorem primeZeta_pos {s : ℝ} (hs : 1 < s) : 0 < primeZeta s := by
  rw [primeZeta_def]
  exact (summable_prime_rpow_neg_iff.mpr hs).tsum_pos (fun p ↦ by positivity)
    ⟨2, Nat.prime_two⟩ (by positivity)

/-- `PaperLib.Real.primeZeta` is strictly antitone (strictly decreasing) on $(1, \infty)$. -/
theorem primeZeta_strictAntiOn : StrictAntiOn primeZeta (Set.Ioi 1) := by
  intro a ha b hb hab
  rw [primeZeta_def, primeZeta_def]
  have h2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ^ (-b) <
      ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ^ (-a) :=
    _root_.Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  refine (summable_prime_rpow_neg_iff.mpr hb).tsum_lt_tsum (i := ⟨2, Nat.prime_two⟩)
    (fun p ↦ ?_) h2 (summable_prime_rpow_neg_iff.mpr ha)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
  exact _root_.Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

private lemma riemannZeta_re_eq_tsum_nat_rpow_neg {s : ℝ} (hs : 1 < s) :
    (riemannZeta s).re = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hs_re : 1 < (s : ℂ).re := by simpa using hs
  have hζ : riemannZeta s = ((∑' n : ℕ, (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs_re, _root_.Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | _
    · have hs0 : (s : ℂ) ≠ 0 := _root_.Complex.ne_zero_of_one_lt_re hs_re
      have hneg0 : -s ≠ 0 := by linarith
      simp [_root_.Complex.zero_cpow hs0, _root_.Real.zero_rpow hneg0]
    · rw [one_div, ← _root_.Complex.cpow_neg, ← _root_.Complex.ofReal_natCast,
        _root_.Complex.ofReal_cpow (Nat.cast_nonneg _), _root_.Complex.ofReal_neg]
  rw [hζ, _root_.Complex.ofReal_re]

/-- For every real $s > 1$, `PaperLib.Real.primeZeta s < (riemannZeta s).re - 1`. -/
theorem primeZeta_lt_riemannZeta_sub_one {s : ℝ} (hs : 1 < s) :
    primeZeta s < (riemannZeta s).re - 1 := by
  have hg_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) :=
    _root_.Real.summable_nat_rpow.mpr (by linarith)
  let f : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ) ^ (-s) else 0
  let u : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  let f' : ℕ → ℝ := fun n ↦ f n + u n
  have hf_sum : Summable f :=
    hg_sum.of_nonneg_of_le (fun n ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [f]; split_ifs <;> first | exact le_rfl | positivity)
  have hu_sum : Summable u := by
    refine ⟨1, ?_⟩
    simpa [u] using hasSum_ite_eq (1 : ℕ) (1 : ℝ)
  have hf'_sum : Summable f' := hf_sum.add hu_sum
  have hf'_tsum : ∑' n : ℕ, f' n = primeZeta s + 1 := by
    rw [hf_sum.tsum_add hu_sum, ← primeZeta_eq_tsum_ite, tsum_ite_eq]
  have hle : ∀ n : ℕ, f' n ≤ (n : ℝ) ^ (-s) := by
    intro n
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [f', f, u, Nat.not_prime_one]
    · dsimp [f', f, u]
      simp only [hn1, ↓reduceIte, add_zero]
      split_ifs <;> first | exact le_rfl | positivity
  have h4 : f' 4 < (4 : ℝ) ^ (-s) := by
    have h4np : ¬ (4 : ℕ).Prime := by decide
    have h4ne : (4 : ℕ) ≠ 1 := by decide
    have h4eq : f' 4 = 0 := by simp [f', f, u, h4np, h4ne]
    rw [h4eq]
    positivity
  have hlt : ∑' n : ℕ, f' n < ∑' n : ℕ, (n : ℝ) ^ (-s) :=
    hf'_sum.tsum_lt_tsum hle h4 hg_sum
  rw [hf'_tsum, ← riemannZeta_re_eq_tsum_nat_rpow_neg hs] at hlt
  linarith

/-- Positive lower-bound witness: `(1 / 4 : ℝ) < PaperLib.Real.primeZeta 2`. -/
theorem one_div_four_lt_primeZeta_two : (1 / 4 : ℝ) < primeZeta 2 := by
  rw [primeZeta_eq_tsum_ite]
  have hsum : Summable (fun n : ℕ ↦ if n.Prime then (n : ℝ) ^ (-(2 : ℝ)) else 0) :=
    (Nat.Primes.summable_iff_summable_ite _).mp (summable_prime_rpow_neg_iff.mpr one_lt_two)
  have hle :
      (∑ n ∈ ({2, 3} : Finset ℕ), if n.Prime then (n : ℝ) ^ (-(2 : ℝ)) else 0) ≤
        ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-(2 : ℝ)) else 0 :=
    hsum.sum_le_tsum ({2, 3} : Finset ℕ) (fun _ _ ↦ by split_ifs <;> positivity)
  rw [Finset.sum_pair (by decide)] at hle
  have h2 : (if Nat.Prime 2 then ((2 : ℕ) : ℝ) ^ (-(2 : ℝ)) else 0) = 1 / 4 := by
    rw [ite_eq_left Nat.prime_two]
    norm_num
  have h3 : (if Nat.Prime 3 then ((3 : ℕ) : ℝ) ^ (-(2 : ℝ)) else 0) = 1 / 9 := by
    rw [ite_eq_left Nat.prime_three]
    norm_num
  rw [h2, h3] at hle
  linarith

/-- Upper-bound witness against $\zeta(2)$: `PaperLib.Real.primeZeta 2 < (riemannZeta 2).re - 1`. -/
theorem primeZeta_two_lt_riemannZeta_two_sub_one :
    primeZeta 2 < (riemannZeta 2).re - 1 := by
  simpa only [_root_.Complex.ofReal_ofNat] using
    primeZeta_lt_riemannZeta_sub_one (s := 2) one_lt_two

end PaperLib.Real
