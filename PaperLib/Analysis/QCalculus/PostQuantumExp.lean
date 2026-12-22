module

public import PaperLib.Analysis.QCalculus.PostQuantumDeriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Twin Post-Quantum $(p, q)$-Exponential Functions and Cauchy Reciprocity

Post-quantum $(p, q)$-analysis associates to bases $(p, q)$ two dual exponential power series
$e_{p,q}(x) = \sum_{n=0}^{\infty} \frac{p^{\binom{n}{2}}}{[n]_{p,q}!} x^n$ and
$E_{p,q}(x) = \sum_{n=0}^{\infty} \frac{q^{\binom{n}{2}}}{[n]_{p,q}!} x^n$.
All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `QCalculus.pqExpLittleTerm`, `QCalculus.pqExpBigTerm`, `QCalculus.pqExpLittle`,
  `QCalculus.pqExpBig`: twin $(p, q)$-exponential series, base-exchange duality, and real lower
  bound `QCalculus.pqExpLittle_pos_of_nonneg`.
- Exact convergence and divergence domains (`QCalculus.summable_norm_pqExpBig_of_norm_lt`,
  `QCalculus.summable_norm_pqExpLittle_of_norm_lt`,
  `QCalculus.not_summable_pqExpLittle_of_norm_gt`, dual regimes, and unified disk convergence
  `QCalculus.summable_norm_pqExpLittle`, `QCalculus.summable_norm_pqExpBig`).
- Cauchy reciprocity (`QCalculus.pqExpLittle_mul_pqExpBig_neg`,
  `QCalculus.pqExpBig_neg_mul_pqExpLittle`, `QCalculus.pqExpLittle_ne_zero`,
  `QCalculus.pqExpBig_ne_zero`, `QCalculus.pqExpBig_neg_eq_inv_pqExpLittle`), derivatives at $0$,
  scaled/iterated $(p, q)$-differentiation (`QCalculus.pqDeriv_pqExpLittle_comp_mul`,
  `QCalculus.pqDeriv_iter_pqExpLittle`), and $(1 / 2, 1 / 4)$ evaluations.

## References

* Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling
  numbers*, arXiv:2106.12935 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Definitions, base-exchange duality, real positivity, and convergence domains -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $n$-th series term $\frac{p^{\binom{n}{2}}}{[n]_{p,q}!} x^n$ of $e_{p,q}(x)$. -/
noncomputable def pqExpLittleTerm (p q x : 𝕜) (n : ℕ) : 𝕜 :=
  (p ^ Nat.choose n 2 / pqFactorial p q n) * x ^ n

/-- The $n$-th series term $\frac{q^{\binom{n}{2}}}{[n]_{p,q}!} x^n$ of $E_{p,q}(x)$. -/
noncomputable def pqExpBigTerm (p q x : 𝕜) (n : ℕ) : 𝕜 :=
  (q ^ Nat.choose n 2 / pqFactorial p q n) * x ^ n

/-- Little post-quantum $(p, q)$-exponential $e_{p,q}(x) = \sum_{n=0}^{\infty}
\frac{p^{\binom{n}{2}}}{[n]_{p,q}!} x^n$. -/
noncomputable def pqExpLittle (p q x : 𝕜) : 𝕜 := ∑' n : ℕ, pqExpLittleTerm p q x n

/-- Big post-quantum $(p, q)$-exponential $E_{p,q}(x) = \sum_{n=0}^{\infty}
\frac{q^{\binom{n}{2}}}{[n]_{p,q}!} x^n$. -/
noncomputable def pqExpBig (p q x : 𝕜) : 𝕜 := ∑' n : ℕ, pqExpBigTerm p q x n

theorem pqExpLittleTerm_def (p q x : 𝕜) (n : ℕ) :
    pqExpLittleTerm p q x n = (p ^ Nat.choose n 2 / pqFactorial p q n) * x ^ n := by rfl

theorem pqExpBigTerm_def (p q x : 𝕜) (n : ℕ) :
    pqExpBigTerm p q x n = (q ^ Nat.choose n 2 / pqFactorial p q n) * x ^ n := by rfl

theorem pqExpLittle_def (p q x : 𝕜) : pqExpLittle p q x = ∑' n, pqExpLittleTerm p q x n := by rfl

theorem pqExpBig_def (p q x : 𝕜) : pqExpBig p q x = ∑' n, pqExpBigTerm p q x n := by rfl

@[simp, grind =] theorem pqExpLittleTerm_zero_right (p q x : 𝕜) :
    pqExpLittleTerm p q x 0 = 1 := by simp [pqExpLittleTerm]

@[simp, grind =] theorem pqExpBigTerm_zero_right (p q x : 𝕜) :
    pqExpBigTerm p q x 0 = 1 := by simp [pqExpBigTerm]

@[simp, grind =] theorem pqExpLittleTerm_one_right (p q x : 𝕜) :
    pqExpLittleTerm p q x 1 = x := by simp [pqExpLittleTerm]

@[simp, grind =] theorem pqExpBigTerm_one_right (p q x : 𝕜) :
    pqExpBigTerm p q x 1 = x := by simp [pqExpBigTerm]

/-- Base-exchange identity between the $n$-th terms of $E_{p,q}(x)$ and $e_{q,p}(x)$. -/
theorem pqExpBigTerm_eq_pqExpLittleTerm_swap (p q x : 𝕜) (n : ℕ) :
    pqExpBigTerm p q x n = pqExpLittleTerm q p x n := by
  rw [pqExpBigTerm_def, pqExpLittleTerm_def, pqFactorial_comm]

/-- Base-exchange identity between the $n$-th terms of $e_{p,q}(x)$ and $E_{q,p}(x)$. -/
theorem pqExpLittleTerm_eq_pqExpBigTerm_swap (p q x : 𝕜) (n : ℕ) :
    pqExpLittleTerm p q x n = pqExpBigTerm q p x n :=
  (pqExpBigTerm_eq_pqExpLittleTerm_swap q p x n).symm

/-- Value of $e_{p,q}$ at the origin: $e_{p,q}(0) = 1$. -/
@[simp, grind =] theorem pqExpLittle_zero (p q : 𝕜) : pqExpLittle p q 0 = 1 := by
  rw [pqExpLittle_def, tsum_eq_single 0 fun n hn ↦ by simp [pqExpLittleTerm, zero_pow hn],
    pqExpLittleTerm_zero_right]

/-- Value of $E_{p,q}$ at the origin: $E_{p,q}(0) = 1$. -/
@[simp, grind =] theorem pqExpBig_zero (p q : 𝕜) : pqExpBig p q 0 = 1 := by
  rw [pqExpBig_def, tsum_eq_single 0 fun n hn ↦ by simp [pqExpBigTerm, zero_pow hn],
    pqExpBigTerm_zero_right]

/-- Base-exchange duality $E_{p,q}(x) = e_{q,p}(x)$. -/
theorem pqExpBig_eq_pqExpLittle_swap (p q x : 𝕜) : pqExpBig p q x = pqExpLittle q p x := by
  simp only [pqExpBig_def, pqExpLittle_def, pqExpBigTerm_eq_pqExpLittleTerm_swap]

/-- Base-exchange duality $e_{p,q}(x) = E_{q,p}(x)$. -/
theorem pqExpLittle_eq_pqExpBig_swap (p q x : 𝕜) : pqExpLittle p q x = pqExpBig q p x :=
  (pqExpBig_eq_pqExpLittle_swap q p x).symm

private lemma choose_succ_two (n : ℕ) : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  simp [Nat.choose_succ_succ, add_comm]

private lemma norm_coeff_mul_pow_succ {a p q : 𝕜} (hpq : p ≠ q) (R : ℝ) (n : ℕ) :
    ‖a ^ Nat.choose (n + 1) 2 / pqFactorial p q (n + 1)‖ * R ^ (n + 1) =
      (‖a‖ ^ n * (‖p - q‖ * R) / ‖p ^ (n + 1) - q ^ (n + 1)‖) *
        (‖a ^ Nat.choose n 2 / pqFactorial p q n‖ * R ^ n) := by
  rw [choose_succ_two, pow_add, pqFactorial_succ, ← div_mul_div_comm,
    pqInt_eq_sub_div hpq (n + 1), div_div_eq_mul_div, norm_mul]
  rw [norm_div (a ^ n * (p - q)), norm_mul, norm_pow, pow_succ R n]; ring

private lemma norm_sub_pow_ge {p q : 𝕜} (hqp : ‖q‖ < ‖p‖) (n : ℕ) :
    ‖p‖ ^ n * (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n) ≤ ‖p ^ (n + 1) - q ^ (n + 1)‖ := by
  have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
  have halg : ‖p‖ ^ n * (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n) = ‖p‖ ^ (n + 1) - ‖q‖ ^ (n + 1) := by
    rw [div_pow]; field_simp [pow_ne_zero n hp0.ne']; ring
  rw [halg]; simpa [norm_pow] using norm_sub_norm_le (p ^ (n + 1)) (q ^ (n + 1))

private lemma norm_sub_pow_pos {p q : 𝕜} (hqp : ‖q‖ < ‖p‖) (n : ℕ) :
    0 < ‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n := by
  have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
  have hr1 : (‖q‖ / ‖p‖) ^ n ≤ 1 :=
    pow_le_one₀ (div_nonneg (norm_nonneg q) hp0.le) ((div_lt_one hp0).mpr hqp).le
  linarith [mul_le_mul_of_nonneg_left hr1 (norm_nonneg q)]

private lemma summable_coeff_mul_pow {a p q : 𝕜} (hqp : ‖q‖ < ‖p‖) {R L : ℝ} (hR0 : 0 ≤ R)
    (hL : L < 1) (htend : Filter.Tendsto
      (fun n : ℕ ↦ (‖a‖ / ‖p‖) ^ n * ((‖p - q‖ * R) / (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n)))
      Filter.atTop (nhds L)) :
    Summable fun n : ℕ ↦ ‖a ^ Nat.choose n 2 / pqFactorial p q n‖ * R ^ n := by
  have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
  have hpq : p ≠ q := fun h ↦ hqp.ne (by rw [h])
  let r : ℝ := (L + 1) / 2
  have hr_gt : L < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  refine summable_of_ratio_norm_eventually_le hr_lt ?_
  filter_upwards [htend.eventually (gt_mem_nhds hr_gt)] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR0 (n + 1))),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR0 n)),
    norm_coeff_mul_pow_succ hpq R n]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (pow_nonneg hR0 n))
  calc ‖a‖ ^ n * (‖p - q‖ * R) / ‖p ^ (n + 1) - q ^ (n + 1)‖
      ≤ ‖a‖ ^ n * (‖p - q‖ * R) / (‖p‖ ^ n * (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n)) :=
        div_le_div_of_nonneg_left (by positivity)
          (mul_pos (pow_pos hp0 n) (norm_sub_pow_pos hqp n)) (norm_sub_pow_ge hqp n)
    _ = (‖a‖ / ‖p‖) ^ n * ((‖p - q‖ * R) / (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n)) := by
        rw [← div_mul_div_comm, ← div_pow]
    _ ≤ r := hn.le

private lemma summable_pqExpLittle_bound {p q : 𝕜} (hqp : ‖q‖ < ‖p‖) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ‖p - q‖ * R < ‖p‖) :
    Summable fun n : ℕ ↦ ‖p ^ Nat.choose n 2 / pqFactorial p q n‖ * R ^ n := by
  have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg q) hp0.le)
    ((div_lt_one hp0).mpr hqp)
  refine summable_coeff_mul_pow hqp hR0 ((div_lt_one hp0).mpr hR) ?_
  have hden : Filter.Tendsto (fun n : ℕ ↦ (‖p - q‖ * R) / (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n))
      Filter.atTop (nhds ((‖p - q‖ * R) / ‖p‖)) :=
    tendsto_const_nhds.div (by simpa using tendsto_const_nhds.sub (hpow.const_mul ‖q‖)) hp0.ne'
  simpa [div_self hp0.ne'] using hden

/-- When $\lVert q \rVert < \lVert p \rVert$, $E_{p,q}(x)$ converges absolutely for all $x$. -/
theorem summable_norm_pqExpBig_of_norm_lt {p q : 𝕜} (hqp : ‖q‖ < ‖p‖) (x : 𝕜) :
    Summable fun n ↦ ‖pqExpBigTerm p q x n‖ := by
  have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg q) hp0.le)
    ((div_lt_one hp0).mpr hqp)
  have hden : Filter.Tendsto (fun n : ℕ ↦ (‖p - q‖ * ‖x‖) / (‖p‖ - ‖q‖ * (‖q‖ / ‖p‖) ^ n))
      Filter.atTop (nhds ((‖p - q‖ * ‖x‖) / ‖p‖)) :=
    tendsto_const_nhds.div (by simpa using tendsto_const_nhds.sub (hpow.const_mul ‖q‖)) hp0.ne'
  refine (summable_coeff_mul_pow (a := q) hqp (norm_nonneg x) zero_lt_one
    (by simpa using hpow.mul hden)).congr fun n ↦ ?_
  rw [pqExpBigTerm_def, norm_mul, norm_pow]

/-- Absolute convergence of $e_{p,q}(x)$ when $\lVert q \rVert < \lVert p \rVert$ and
$\lVert (p - q) x \rVert < \lVert p \rVert$. -/
theorem summable_norm_pqExpLittle_of_norm_lt {p q x : 𝕜} (hqp : ‖q‖ < ‖p‖)
    (hx : ‖(p - q) * x‖ < ‖p‖) : Summable fun n ↦ ‖pqExpLittleTerm p q x n‖ := by
  rw [norm_mul] at hx
  exact (summable_pqExpLittle_bound hqp (norm_nonneg x) hx).congr fun n ↦ by
    rw [pqExpLittleTerm_def, norm_mul, norm_pow]

/-- Divergence of $e_{p,q}(x)$ when $\lVert q \rVert < \lVert p \rVert$ and
$\lVert p \rVert < \lVert (p - q) x \rVert$. -/
theorem not_summable_pqExpLittle_of_norm_gt {p q x : 𝕜} (hqp : ‖q‖ < ‖p‖)
    (hx : ‖p‖ < ‖(p - q) * x‖) : ¬ Summable (pqExpLittleTerm p q x) := by
  have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
  have hpq : p ≠ q := fun h ↦ hqp.ne (by rw [h])
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
  let r : ℝ := (1 + ‖(p - q) * x‖ / ‖p‖) / 2
  have hgt1 : 1 < ‖(p - q) * x‖ / ‖p‖ := (one_lt_div hp0).mpr hx
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hr_lt : r < ‖(p - q) * x‖ / ‖p‖ := by dsimp [r]; linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg q) hp0.le)
    ((div_lt_one hp0).mpr hqp)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖(p - q) * x‖ / (‖p‖ + ‖q‖ * (‖q‖ / ‖p‖) ^ n))
      Filter.atTop (nhds (‖(p - q) * x‖ / ‖p‖)) :=
    tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add (hpow.const_mul ‖q‖)) hp0.ne'
  have hfreq : ∃ᶠ n in Filter.atTop, ‖pqExpLittleTerm p q x n‖ ≠ 0 :=
    Filter.Frequently.of_forall fun n ↦ norm_ne_zero_iff.mpr <| by
      rw [pqExpLittleTerm_def]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hp0))
        (pqFactorial_ne_zero_of_norm_ne hqp.ne' n)) (pow_ne_zero n hx_ne)
  refine not_summable_of_ratio_norm_eventually_ge hr_gt hfreq ?_
  filter_upwards [htend.eventually (lt_mem_nhds hr_lt)] with n hn
  rw [pqExpLittleTerm_def, pqExpLittleTerm_def, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_coeff_mul_pow_succ hpq ‖x‖ n, ← norm_mul (p - q) x]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsub_pos : 0 < ‖p ^ (n + 1) - q ^ (n + 1)‖ :=
    (mul_pos (pow_pos hp0 n) (norm_sub_pow_pos hqp n)).trans_le (norm_sub_pow_ge hqp n)
  have hupp : ‖p ^ (n + 1) - q ^ (n + 1)‖ ≤ ‖p‖ ^ n * (‖p‖ + ‖q‖ * (‖q‖ / ‖p‖) ^ n) := by
    have halg : ‖p‖ ^ n * (‖p‖ + ‖q‖ * (‖q‖ / ‖p‖) ^ n) = ‖p‖ ^ (n + 1) + ‖q‖ ^ (n + 1) := by
      rw [div_pow]; field_simp [pow_ne_zero n hp0.ne']; ring
    rw [halg]; simpa [norm_pow] using norm_sub_le (p ^ (n + 1)) (q ^ (n + 1))
  calc r ≤ ‖(p - q) * x‖ / (‖p‖ + ‖q‖ * (‖q‖ / ‖p‖) ^ n) := hn.le
    _ = ‖p‖ ^ n * ‖(p - q) * x‖ / (‖p‖ ^ n * (‖p‖ + ‖q‖ * (‖q‖ / ‖p‖) ^ n)) :=
        (mul_div_mul_left _ _ (pow_ne_zero n hp0.ne')).symm
    _ ≤ ‖p‖ ^ n * ‖(p - q) * x‖ / ‖p ^ (n + 1) - q ^ (n + 1)‖ :=
        div_le_div_of_nonneg_left (by positivity) hsub_pos hupp

/-- Dual regime $\lVert p \rVert < \lVert q \rVert$: $e_{p,q}(x)$ converges absolutely on `𝕜`. -/
theorem summable_norm_pqExpLittle_of_norm_lt' {p q : 𝕜} (hpq : ‖p‖ < ‖q‖) (x : 𝕜) :
    Summable fun n ↦ ‖pqExpLittleTerm p q x n‖ := by
  simpa only [pqExpLittleTerm_eq_pqExpBigTerm_swap] using summable_norm_pqExpBig_of_norm_lt hpq x

/-- Dual regime $\lVert p \rVert < \lVert q \rVert$: $E_{p,q}(x)$ converges on
$\lVert (p - q) x \rVert < \lVert q \rVert$. -/
theorem summable_norm_pqExpBig_of_norm_lt' {p q x : 𝕜} (hpq : ‖p‖ < ‖q‖)
    (hx : ‖(p - q) * x‖ < ‖q‖) : Summable fun n ↦ ‖pqExpBigTerm p q x n‖ := by
  simpa only [pqExpBigTerm_eq_pqExpLittleTerm_swap] using
    summable_norm_pqExpLittle_of_norm_lt hpq (by rwa [← neg_sub, neg_mul, norm_neg])

/-- Dual regime $\lVert p \rVert < \lVert q \rVert$: $E_{p,q}(x)$ diverges for
$\lVert q \rVert < \lVert (p - q) x \rVert$. -/
theorem not_summable_pqExpBig_of_norm_gt' {p q x : 𝕜} (hpq : ‖p‖ < ‖q‖)
    (hx : ‖q‖ < ‖(p - q) * x‖) : ¬ Summable (pqExpBigTerm p q x) := by
  rw [funext (pqExpBigTerm_eq_pqExpLittleTerm_swap p q x)]
  exact not_summable_pqExpLittle_of_norm_gt hpq (by rwa [← neg_sub, neg_mul, norm_neg])

/-- Disk absolute convergence of $e_{p,q}(x)$ when $\lVert p \rVert \neq \lVert q \rVert$. -/
theorem summable_norm_pqExpLittle {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : Summable fun n ↦ ‖pqExpLittleTerm p q x n‖ :=
  hne.lt_or_gt.elim (fun hpq ↦ summable_norm_pqExpLittle_of_norm_lt' hpq x) fun hqp ↦
    summable_norm_pqExpLittle_of_norm_lt hqp (by rwa [max_eq_left hqp.le] at hx)

/-- Disk absolute convergence of $E_{p,q}(x)$ when $\lVert p \rVert \neq \lVert q \rVert$. -/
theorem summable_norm_pqExpBig {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : Summable fun n ↦ ‖pqExpBigTerm p q x n‖ :=
  hne.lt_or_gt.elim (fun hpq ↦ summable_norm_pqExpBig_of_norm_lt' hpq
    (by rwa [max_eq_right hpq.le] at hx)) fun hqp ↦ summable_norm_pqExpBig_of_norm_lt hqp x

end NormedField

/-- For $p, q > 0$ and $x \ge 0$, every summable series $e_{p,q}(x)$ satisfies
$1 \le e_{p,q}(x)$. -/
theorem pqExpLittle_pos_of_nonneg {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x)
    (hsum : Summable (pqExpLittleTerm p q x)) : 1 ≤ pqExpLittle p q x := by
  rw [pqExpLittle_def, hsum.tsum_eq_zero_add, pqExpLittleTerm_zero_right, le_add_iff_nonneg_right]
  exact tsum_nonneg fun n ↦ mul_nonneg
    (div_nonneg (pow_nonneg hp.le _) (pqFactorial_pos hp hq _).le) (pow_nonneg hx _)

/-! ### Cauchy reciprocity -/

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Cauchy reciprocity $E_{p,q}(-x) e_{p,q}(x) = 1$ on the common convergence disk. -/
theorem pqExpBig_neg_mul_pqExpLittle {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : pqExpBig p q (-x) * pqExpLittle p q x = 1 := by
  have hx_neg : ‖(p - q) * (-x)‖ < max ‖p‖ ‖q‖ := by rwa [mul_neg, norm_neg]
  rw [pqExpBig_def, pqExpLittle_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm_pqExpBig hne hx_neg)
      (summable_norm_pqExpLittle hne hx)]
  have hterm : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
      pqExpBigTerm p q (-x) k * pqExpLittleTerm p q x (n - k)) = if n = 0 then 1 else 0 := by
    intro n
    have hcongr : ∀ k ∈ Finset.range (n + 1),
        pqExpBigTerm p q (-x) k * pqExpLittleTerm p q x (n - k) =
          ((-1 : 𝕜) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 * pqBinom p q n k) *
            (x ^ n / pqFactorial p q n) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfk := pqFactorial_ne_zero_of_norm_ne hne k
      have hfnk := pqFactorial_ne_zero_of_norm_ne hne (n - k)
      calc pqExpBigTerm p q (-x) k * pqExpLittleTerm p q x (n - k)
          = ((-1 : 𝕜) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 *
              (pqFactorial p q n / (pqFactorial p q k * pqFactorial p q (n - k)))) *
              ((x ^ k * x ^ (n - k)) / pqFactorial p q n) := by
            rw [pqExpBigTerm_def, pqExpLittleTerm_def,
              show (-x) ^ k = (-1 : 𝕜) ^ k * x ^ k by rw [← neg_one_mul, mul_pow]]
            field_simp [hfk, hfnk, pqFactorial_ne_zero_of_norm_ne hne n]
        _ = ((-1 : 𝕜) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 * pqBinom p q n k) *
              (x ^ n / pqFactorial p q n) := by
            rw [← pqBinom_eq_pqFactorial_div hkn hfk hfnk, ← pow_add, Nat.add_sub_of_le hkn]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, sum_alternating_pqBinom]
    split_ifs with hn <;> simp [hn]
  simp_rw [hterm]; exact tsum_ite_eq 0 1

/-- Cauchy reciprocity $e_{p,q}(x) E_{p,q}(-x) = 1$ on the common convergence disk. -/
theorem pqExpLittle_mul_pqExpBig_neg {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : pqExpLittle p q x * pqExpBig p q (-x) = 1 := by
  rw [mul_comm, pqExpBig_neg_mul_pqExpLittle hne hx]

/-- Nonvanishing of $e_{p,q}(x)$ on the common convergence disk. -/
theorem pqExpLittle_ne_zero {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : pqExpLittle p q x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (pqExpLittle_mul_pqExpBig_neg hne hx)

/-- Nonvanishing of $E_{p,q}(x)$ on the common convergence disk. -/
theorem pqExpBig_ne_zero {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : pqExpBig p q x ≠ 0 := by
  have hx_neg : ‖(p - q) * (-x)‖ < max ‖p‖ ‖q‖ := by rwa [mul_neg, norm_neg]
  simpa using left_ne_zero_of_mul_eq_one (pqExpBig_neg_mul_pqExpLittle hne hx_neg)

/-- Reciprocal identity $E_{p,q}(-x) = e_{p,q}(x)^{-1}$ on the common convergence disk. -/
theorem pqExpBig_neg_eq_inv_pqExpLittle {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hx : ‖(p - q) * x‖ < max ‖p‖ ‖q‖) : pqExpBig p q (-x) = (pqExpLittle p q x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (pqExpBig_neg_mul_pqExpLittle hne hx)

end CompleteNormedField

/-! ### Derivatives at $0$ and $(p, q)$-differentiation -/

section CompleteNontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma hasDerivAt_of_sq_bound {f : 𝕜 → 𝕜} {a b : 𝕜} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf0 : f 0 = a) (hbound : ∀ z : 𝕜, ‖z‖ ≤ R → ‖f z - a - z * b‖ ≤ M * ‖z‖ ^ 2) :
    HasDerivAt f b 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (lt_min hR (by positivity : 0 < ε / (M + 1)))]
    with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp only [zero_add, smul_eq_mul, hf0]
  have hzε :=
    (lt_div_iff₀ (show (0 : ℝ) < M + 1 by linarith)).mp (hz.trans_le (min_le_right _ _))
  calc ‖f z - a - z * b‖ ≤ M * ‖z‖ ^ 2 := hbound z (hz.trans_le (min_le_left _ _)).le
    _ = (M * ‖z‖) * ‖z‖ := by ring
    _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) (norm_nonneg z)

variable [CompleteSpace 𝕜]

/-- Classical derivative $e_{p,q}'(0) = 1$ whenever $\lVert p \rVert \neq \lVert q \rVert$. -/
theorem hasDerivAt_pqExpLittle_zero {p q : 𝕜} (hne : ‖p‖ ≠ ‖q‖) :
    HasDerivAt (pqExpLittle p q) 1 0 := by
  let a : ℕ → 𝕜 := fun n ↦ p ^ Nat.choose n 2 / pqFactorial p q n
  have hR_ex : ∃ R : ℝ, 0 < R ∧ Summable fun n : ℕ ↦ ‖a n‖ * R ^ n := by
    rcases hne.lt_or_gt with hpq | hqp
    · refine ⟨1, zero_lt_one,
        (summable_norm_pqExpLittle_of_norm_lt' hpq (1 : 𝕜)).congr fun n ↦ ?_⟩
      simp [pqExpLittleTerm_def, a]
    · have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
      have hsub0 : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hqp.ne (by rw [h]))
      let R := ‖p‖ / (2 * ‖p - q‖)
      refine ⟨R, by positivity, summable_pqExpLittle_bound hqp (by positivity) ?_⟩
      have hmul : ‖p - q‖ * R = ‖p‖ / 2 := by dsimp [R]; field_simp [hsub0.ne']
      linarith
  obtain ⟨R, hR, hs⟩ := hR_ex
  have hs2 : Summable fun n : ℕ ↦ ‖a (n + 2)‖ * R ^ n := by
    refine (((summable_nat_add_iff 2).mpr hs).div_const (R ^ 2)).congr fun n ↦ ?_
    rw [pow_add]; field_simp [pow_ne_zero 2 hR.ne']
  let M : ℝ := ∑' n : ℕ, ‖a (n + 2)‖ * R ^ n
  have hM : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  refine hasDerivAt_of_sq_bound hR hM (pqExpLittle_zero p q) fun z hz ↦ ?_
  have hle : ∀ m : ℕ, ‖pqExpLittleTerm p q z m‖ ≤ ‖a m‖ * R ^ m := fun m ↦ by
    rw [pqExpLittleTerm_def, norm_mul, norm_pow]; dsimp [a]; gcongr
  have hsz := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hs).of_norm
  have htail := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hle (n + 2))
    ((summable_nat_add_iff 2).mpr hs)
  rw [pqExpLittle_def, hsz.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hsz).tsum_eq_zero_add, pqExpLittleTerm_zero_right,
    pqExpLittleTerm_one_right, mul_one, add_sub_cancel_left, add_sub_cancel_left]
  calc ‖∑' n : ℕ, pqExpLittleTerm p q z (n + 2)‖
      ≤ ∑' n : ℕ, ‖pqExpLittleTerm p q z (n + 2)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' n : ℕ, (‖a (n + 2)‖ * R ^ n) * ‖z‖ ^ 2 := by
        refine htail.tsum_le_tsum (fun n ↦ ?_) (hs2.mul_right (‖z‖ ^ 2))
        rw [pqExpLittleTerm_def, norm_mul, norm_pow, pow_add, ← mul_assoc]; dsimp [a]; gcongr
    _ = M * ‖z‖ ^ 2 := tsum_mul_right

/-- Classical derivative $E_{p,q}'(0) = 1$ whenever $\lVert p \rVert \neq \lVert q \rVert$. -/
theorem hasDerivAt_pqExpBig_zero {p q : 𝕜} (hne : ‖p‖ ≠ ‖q‖) : HasDerivAt (pqExpBig p q) 1 0 := by
  rw [funext (pqExpBig_eq_pqExpLittle_swap p q)]; exact hasDerivAt_pqExpLittle_zero hne.symm

private lemma pqDeriv_pqExpLittle_of_ne_zero {p q z : 𝕜} (hne : ‖p‖ ≠ ‖q‖) (hz : z ≠ 0)
    (hconv : ‖p‖ < ‖q‖ ∨ ‖(p - q) * z‖ < 1) :
    pqDeriv p q (pqExpLittle p q) z = pqExpLittle p q (p * z) := by
  have hdenom_ne : (p - q) * z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr fun h ↦ hne (by rw [h])) hz
  have hsum_mul : ∀ b : 𝕜, ‖b‖ ≤ max ‖p‖ ‖q‖ → Summable (pqExpLittleTerm p q (b * z)) :=
    fun b hb ↦ by
      rcases hne.lt_or_gt with hpq | hqp
      · exact (summable_norm_pqExpLittle_of_norm_lt' hpq (b * z)).of_norm
      · rcases hconv with hpq | hz1
        · exact absurd hpq hqp.not_gt
        · rw [max_eq_left hqp.le] at hb
          refine (summable_norm_pqExpLittle_of_norm_lt hqp ?_).of_norm
          rw [mul_left_comm, norm_mul]
          exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_lt
            (by simpa using mul_lt_mul_of_pos_left hz1 ((norm_nonneg q).trans_lt hqp))
  have hsum_pz := hsum_mul p (le_max_left _ _)
  have hsum_qz := hsum_mul q (le_max_right _ _)
  rw [pqDeriv_of_ne_zero hz, pqExpLittle_def, pqExpLittle_def, ← hsum_pz.tsum_sub hsum_qz,
    ← tsum_div_const, ((hsum_pz.sub hsum_qz).div_const ((p - q) * z)).tsum_eq_zero_add]
  simp only [pqExpLittleTerm_zero_right, sub_self, zero_div, zero_add]
  refine tsum_congr fun m ↦ ?_
  have hpow : (p * z) ^ (m + 1) - (q * z) ^ (m + 1) =
      pqInt p q (m + 1) * z ^ m * ((p - q) * z) := by
    rw [mul_pow, mul_pow, ← sub_mul, ← sub_mul_pqInt, pow_succ]; ring
  rw [pqExpLittleTerm_def, pqExpLittleTerm_def, ← mul_sub, hpow, mul_div_assoc,
    mul_div_cancel_right₀ _ hdenom_ne, choose_succ_two, pow_add, pqFactorial_succ,
    pqExpLittleTerm_def, mul_pow]
  field_simp [pqInt_ne_zero_of_norm_ne hne (Nat.succ_ne_zero m),
    pqFactorial_ne_zero_of_norm_ne hne m]

/-- Scaled $(p, q)$-derivative of $e_{p,q}(c t)$ away from $0$. -/
theorem pqDeriv_pqExpLittle_comp_mul_of_ne_zero {p q c x : 𝕜} (hne : ‖p‖ ≠ ‖q‖) (hx : x ≠ 0)
    (hconv : ‖p‖ < ‖q‖ ∨ ‖(p - q) * (c * x)‖ < 1) :
    pqDeriv p q (fun t ↦ pqExpLittle p q (c * t)) x = c * pqExpLittle p q (c * (p * x)) := by
  by_cases hc : c = 0
  · subst hc; simp [pqDeriv_const]
  · rw [pqDeriv_comp_mul_left p q c (pqExpLittle p q) hx,
      pqDeriv_pqExpLittle_of_ne_zero hne (mul_ne_zero hc hx) hconv, mul_left_comm c p x]

/-- Scaled $(p, q)$-derivative $D_{p,q}(t \mapsto e_{p,q}(c t))(x) = c e_{p,q}(c p x)$ on `𝕜`. -/
theorem pqDeriv_pqExpLittle_comp_mul {p q c x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hconv : ‖p‖ < ‖q‖ ∨ ‖(p - q) * (c * x)‖ < 1) :
    pqDeriv p q (fun t ↦ pqExpLittle p q (c * t)) x = c * pqExpLittle p q (c * (p * x)) := by
  by_cases hx : x = 0
  · subst hx
    rw [pqDeriv_comp_mul_left_of_differentiableAt p q c
      (hasDerivAt_pqExpLittle_zero hne).differentiableAt 0, mul_zero, pqDeriv_zero,
      (hasDerivAt_pqExpLittle_zero hne).deriv, mul_one, mul_zero, mul_zero, pqExpLittle_zero,
      mul_one]
  · exact pqDeriv_pqExpLittle_comp_mul_of_ne_zero hne hx hconv

/-- Scaled $(p, q)$-derivative $D_{p,q}(t \mapsto E_{p,q}(c t))(x) = c E_{p,q}(c q x)$ on `𝕜`. -/
theorem pqDeriv_pqExpBig_comp_mul {p q c x : 𝕜} (hne : ‖p‖ ≠ ‖q‖)
    (hconv : ‖q‖ < ‖p‖ ∨ ‖(p - q) * (c * x)‖ < 1) :
    pqDeriv p q (fun t ↦ pqExpBig p q (c * t)) x = c * pqExpBig p q (c * (q * x)) := by
  have hconv' : ‖q‖ < ‖p‖ ∨ ‖(q - p) * (c * x)‖ < 1 := by rwa [← neg_sub, neg_mul, norm_neg]
  rw [pqDeriv_comm]
  simpa only [pqExpBig_eq_pqExpLittle_swap] using pqDeriv_pqExpLittle_comp_mul hne.symm hconv'

/-- Global iterated $(p, q)$-derivative of $e_{p,q}$ when $\lVert p \rVert < \lVert q \rVert$. -/
theorem pqDeriv_iter_pqExpLittle_of_norm_lt' {p q : 𝕜} (hpq : ‖p‖ < ‖q‖) (n : ℕ) :
    ∀ x : 𝕜, ((pqDeriv p q)^[n] (pqExpLittle p q)) x =
      p ^ Nat.choose n 2 * pqExpLittle p q (p ^ n * x) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', funext ih, pqDeriv_const_mul_everywhere,
      pqDeriv_pqExpLittle_comp_mul hpq.ne (Or.inl hpq), choose_succ_two, pow_add, pow_succ]
    ring_nf

/-- Iterated $(p, q)$-derivative $(D_{p,q}^n e_{p,q})(x) = p^{\binom{n}{2}} e_{p,q}(p^n x)$. -/
theorem pqDeriv_iter_pqExpLittle {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖) (n : ℕ)
    (hx : max 1 (‖p‖ ^ n) * ‖(p - q) * x‖ < max ‖p‖ ‖q‖) :
    ((pqDeriv p q)^[n] (pqExpLittle p q)) x =
      p ^ Nat.choose n 2 * pqExpLittle p q (p ^ n * x) := by
  rcases hne.lt_or_gt with hpq | hqp
  · exact pqDeriv_iter_pqExpLittle_of_norm_lt' hpq n x
  · rw [max_eq_left hqp.le] at hx
    have hp0 : 0 < ‖p‖ := (norm_nonneg q).trans_lt hqp
    have hpq_ne : p ≠ q := fun h ↦ hqp.ne (by rw [h])
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have hmax_mul : max 1 (‖p‖ ^ n) * ‖p‖ ≤ max 1 (‖p‖ ^ (n + 1)) := by
        rcases le_total ‖p‖ 1 with hp1 | hp1
        · rw [max_eq_left (pow_le_one₀ hp0.le hp1), one_mul]; exact hp1.trans (le_max_left _ _)
        · rw [max_eq_right (one_le_pow₀ hp1), max_eq_right (one_le_pow₀ hp1), pow_succ]
      have hx_conv : ‖(p - q) * (p ^ n * x)‖ < 1 := by
        have hlt : ‖p‖ * (‖p‖ ^ n * ‖(p - q) * x‖) < ‖p‖ :=
          (le_of_eq (by rw [pow_succ]; ring)).trans_lt
            ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans_lt hx)
        rw [mul_left_comm, norm_mul, norm_pow]; exact (mul_lt_iff_lt_one_right hp0).mp hlt
      let g : 𝕜 → 𝕜 := fun y ↦ p ^ Nat.choose n 2 * pqExpLittle p q (p ^ n * y)
      have hstep : pqDeriv p q ((pqDeriv p q)^[n] (pqExpLittle p q)) x = pqDeriv p q g x := by
        by_cases hx0 : x = 0
        · subst hx0; rw [pqDeriv_zero, pqDeriv_zero]
          have hM0 : 0 < max 1 (‖p‖ ^ n) * ‖p - q‖ :=
            mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
              (norm_pos_iff.mpr (sub_ne_zero.mpr hpq_ne))
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) (div_pos hp0 hM0)] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact ih (by rw [norm_mul, ← mul_assoc]; exact (lt_div_iff₀' hM0).mp hy)
        · have hb : ∀ b : 𝕜, ‖b‖ ≤ ‖p‖ → max 1 (‖p‖ ^ n) * ‖(p - q) * (b * x)‖ < ‖p‖ :=
            fun b hbp ↦ by
              rw [mul_left_comm, norm_mul, ← mul_assoc]
              exact (mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left hbp (by positivity)).trans hmax_mul)
                (norm_nonneg _)).trans_lt hx
          exact pqDeriv_congr_of_ne_zero hx0 (ih (hb p le_rfl)) (ih (hb q hqp.le))
      rw [Function.iterate_succ_apply', hstep]; dsimp [g]
      rw [pqDeriv_const_mul_everywhere, pqDeriv_pqExpLittle_comp_mul hne (Or.inr hx_conv),
        choose_succ_two, pow_add, pow_succ]
      ring_nf

/-- Iterated $(p, q)$-derivative $(D_{p,q}^n E_{p,q})(x) = q^{\binom{n}{2}} E_{p,q}(q^n x)$. -/
theorem pqDeriv_iter_pqExpBig {p q x : 𝕜} (hne : ‖p‖ ≠ ‖q‖) (n : ℕ)
    (hx : max 1 (‖q‖ ^ n) * ‖(p - q) * x‖ < max ‖p‖ ‖q‖) :
    ((pqDeriv p q)^[n] (pqExpBig p q)) x =
      q ^ Nat.choose n 2 * pqExpBig p q (q ^ n * x) := by
  have hx' : max 1 (‖q‖ ^ n) * ‖(q - p) * x‖ < max ‖q‖ ‖p‖ := by
    rwa [← neg_sub, neg_mul, norm_neg, max_comm ‖q‖ ‖p‖]
  have hop : pqDeriv p q = pqDeriv q p := funext fun f ↦ funext fun y ↦ pqDeriv_comm p q f y
  have hfn : pqExpBig p q = pqExpLittle q p := funext (pqExpBig_eq_pqExpLittle_swap p q)
  rw [hop, hfn, pqDeriv_iter_pqExpLittle hne.symm n hx', ← pqExpBig_eq_pqExpLittle_swap]

end CompleteNontriviallyNormedField

/-! ### Concrete evaluations at $(p, q) = (1 / 2, 1 / 4)$ over $\mathbb{C}$ and $\mathbb{R}$ -/

section ConcreteHalfQuarter

private lemma norm_sub_mul_half_quarter (z : ℂ) :
    ‖((1 / 2 : ℂ) - 1 / 4) * z‖ = (1 / 4 : ℝ) * ‖z‖ := by
  rw [show (1 / 2 : ℂ) - 1 / 4 = 1 / 4 by ring, norm_mul]; norm_num

/-- Entire absolute convergence of $E_{1/2, 1/4}(z)$ on $\mathbb{C}$. -/
theorem summable_norm_pqExpBig_half_quarter (z : ℂ) :
    Summable fun n ↦ ‖pqExpBigTerm (1 / 2 : ℂ) (1 / 4) z n‖ :=
  summable_norm_pqExpBig_of_norm_lt (by norm_num) z

/-- Absolute convergence of $e_{1/2, 1/4}(z)$ on $\lVert z \rVert < 2$. -/
theorem summable_norm_pqExpLittle_half_quarter {z : ℂ} (hz : ‖z‖ < 2) :
    Summable fun n ↦ ‖pqExpLittleTerm (1 / 2 : ℂ) (1 / 4) z n‖ :=
  summable_norm_pqExpLittle_of_norm_lt (by norm_num) <| by
    rw [norm_sub_mul_half_quarter, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith

/-- Divergence of $e_{1/2, 1/4}(z)$ whenever $2 < \lVert z \rVert$. -/
theorem not_summable_pqExpLittle_half_quarter {z : ℂ} (hz : 2 < ‖z‖) :
    ¬ Summable (pqExpLittleTerm (1 / 2 : ℂ) (1 / 4) z) :=
  not_summable_pqExpLittle_of_norm_gt (by norm_num) <| by
    rw [norm_sub_mul_half_quarter, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith

/-- Real Cauchy reciprocity $e_{1/2, 1/4}(x) E_{1/2, 1/4}(-x) = 1$ for $|x| < 2$. -/
theorem pqExpLittle_mul_pqExpBig_neg_half_quarter {x : ℝ} (hx : |x| < 2) :
    pqExpLittle (1 / 2 : ℝ) (1 / 4) x * pqExpBig (1 / 2 : ℝ) (1 / 4) (-x) = 1 :=
  pqExpLittle_mul_pqExpBig_neg (by norm_num) <| by
    rw [max_eq_left (by norm_num), show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by ring,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num at *; linarith

/-- Scaled eigenfunction identity $D_{1/2, 1/4} e_{1/2, 1/4}(x) = e_{1/2, 1/4}(x / 2)$ for
$|x| < 4$. -/
theorem pqDeriv_pqExpLittle_half_quarter {x : ℝ} (hx : |x| < 4) :
    pqDeriv (1 / 2 : ℝ) (1 / 4) (pqExpLittle (1 / 2 : ℝ) (1 / 4)) x =
      pqExpLittle (1 / 2 : ℝ) (1 / 4) (x / 2) := by
  simpa [div_eq_inv_mul] using pqDeriv_pqExpLittle_comp_mul (p := (1 / 2 : ℝ)) (q := 1 / 4)
    (c := 1) (x := x) (by norm_num) (Or.inr (by
      rw [one_mul, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by ring, norm_mul, Real.norm_eq_abs]
      norm_num; linarith))

end ConcreteHalfQuarter

end QCalculus
