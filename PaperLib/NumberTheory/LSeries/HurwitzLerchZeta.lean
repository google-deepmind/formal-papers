module

public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import PaperLib.NumberTheory.LSeries.LerchZeta
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Hurwitz–Lerch Zeta Function and Exponential Generating Bridges

This module develops the complex Srivastava–Choi Hurwitz–Lerch zeta function
$$\Phi(z, s, a) = \sum_{n=0}^{\infty} \frac{z^n}{(n + a)^s}$$
for $z, s, a \in \mathbb{C}$ with pole guard $a \notin \{0, -1, -2, \dots\}$, its classical
specializations, its holomorphy on the open unit disk $\|z\| < 1$, the formal integer-weight
series `PowerSeries.hurwitzLerchSeries` and exponential differential operators
$e^X \frac{d}{dX}$ and $e^{-X} \frac{d}{dX}$, and complex-to-formal Taylor series bridges:

1. **Definition, pole guard, and absolute convergence**: `hurwitzLerchZeta` returning `0` when
   $(n : \mathbb{C}) + a = 0$ for some $n \in \mathbb{N}$, and `Summable` / `HasSum` API on
   $\|z\| < 1$ (for all $s \in \mathbb{C}$) and on $\|z\| \le 1$ when $\mathrm{Re}(s) > 1$.
2. **Functional identities and specializations**: $\Phi(0, s, a) = a^{-s}$, parameter shift
   $\Phi(z, s, a) = a^{-s} + z\,\Phi(z, s, a + 1)$, integer-weight `zpow` series, and bridges to
   `lerchZeta`, `HurwitzZeta.hurwitzZeta`, `riemannZeta`, `TauCeti.Polylog.polylog` (weights $1$,
   $0$, and $-r$ for all $r \in \mathbb{N}$), and `dirichletEtaTerm`.
3. **Disk analyticity and formal exponential differential operators**: power series expansion and
   `AnalyticOnNhd` regularity on `Metric.ball 0 1`, `PowerSeries.hurwitzLerchSeries`, linear maps
   `PowerSeries.expMulDerivOp` and `PowerSeries.expNegMulDerivOp`, the iterated power reduction
   $(e^X \frac{d}{dX})^m (1 - e^{-X})^{m + i} = m!\binom{m + i}{i} (1 - e^{-X})^i$, and
   intertwining with formal substitution of $1 - e^{-X}$.
4. **Complex-to-formal Taylor transfer and witnesses**: sharp bound $\|1 - e^{-z}\| < 1$ for
   $\|z\| < \log 2$, equivalence between `HasFPowerSeriesOnBall` on `Metric.ball 0 R` and complex
   differentiability with matching `TauCeti.taylorSeries`, transfer of iterated
   $g \mapsto e^{\pm w} g'(w)$ and composition, the generating bridge for
   $w \mapsto \Phi(1 - e^{-w}, k, a)$ on `Metric.ball 0 (Real.log 2)`, and concrete evaluations
   and boundary non-summability witnesses.

## Main declarations

- `hurwitzLerchZeta`, `hurwitzLerchZeta_def`, `hurwitzLerchZeta_of_forall_add_ne_zero`,
  `hurwitzLerchZeta_of_exists_add_eq_zero`, `summable_hurwitzLerchTerm_of_norm_lt_one`,
  `hasSum_hurwitzLerchZeta_of_norm_lt_one`, `summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re`,
  `hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re`
- `hurwitzLerchZeta_zero_left`, `hurwitzLerchZeta_add_one_right`, `hurwitzLerchZeta_intCast`,
  `hurwitzLerchZeta_exp_two_pi_I_eq_lerchZeta`, `hurwitzLerchZeta_one_eq_hurwitzZeta`,
  `hurwitzLerchZeta_one_one_eq_riemannZeta`, `hasSum_polylog_hurwitzLerchZeta`,
  `mul_hurwitzLerchZeta_one_one_eq_polylog_one`, `mul_hurwitzLerchZeta_zero_one_eq_polylog_zero`,
  `mul_hurwitzLerchZeta_neg_nat_one_eq_polylog`,
  `hurwitzLerchZeta_neg_one_one_eq_tsum_dirichletEtaTerm`,
  `hurwitzLerchZeta_neg_one_one_eq_riemannZeta`
- `hasFPowerSeriesOnBall_hurwitzLerchZeta`, `analyticOnNhd_hurwitzLerchZeta_left`,
  `PowerSeries.hurwitzLerchSeries`, `PowerSeries.expMulDerivOp`, `PowerSeries.expNegMulDerivOp`,
  `PowerSeries.iterate_expMulDerivOp_one_sub_exp_neg_pow`
- `norm_one_sub_exp_neg_lt_one`,
  `hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries`,
  `hasFPowerSeriesOnBall_iterate_exp_mul_deriv`, `hasFPowerSeriesOnBall_iterate_exp_neg_mul_deriv`,
  `hasFPowerSeriesOnBall_hurwitzLerchZeta_one_sub_exp_neg`, `hurwitzLerchZeta_half_zero_one`,
  `one_half_mul_hurwitzLerchZeta_half_one_one`, `hurwitzLerchZeta_half_one_one`,
  `not_summable_hurwitzLerchTerm_one_one_one`

## References

* Mohamed Amine Boutiche, Mohamed Mechacha, Mourad Rahmani, *Recurrences for values of the
  Hurwitz type poly-Bernoulli numbers and polynomials*, arXiv:2310.02762 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Real Set Filter PaperLib.DirichletEta
open scoped Topology ENNReal NNReal PowerSeries

section DefinitionAndConvergence

/-- The complex Hurwitz–Lerch zeta function $\Phi(z, s, a) = \sum_{n=0}^{\infty} z^n / (n + a)^s$,
guarded to return `0` whenever $(n : \mathbb{C}) + a = 0$ for some $n \in \mathbb{N}$. -/
noncomputable def hurwitzLerchZeta (z s a : ℂ) : ℂ :=
  by classical exact if ∀ n : ℕ, (n : ℂ) + a ≠ 0 then ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ s else 0

/-- Definitional unfolding of `hurwitzLerchZeta`. -/
theorem hurwitzLerchZeta_def (z s a : ℂ) :
    hurwitzLerchZeta z s a =
      let _ := Classical.propDecidable
      if ∀ n : ℕ, (n : ℂ) + a ≠ 0 then ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ s else 0 := by
  rw [hurwitzLerchZeta]

/-- Series evaluation of `hurwitzLerchZeta` away from the nonpositive-integer poles in $a$. -/
theorem hurwitzLerchZeta_of_forall_add_ne_zero (z s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchZeta z s a = ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ s := by
  classical rw [hurwitzLerchZeta_def, ite_eq_left ha]

/-- Pole guard: `hurwitzLerchZeta z s a = 0` when $(n : \mathbb{C}) + a = 0$ for some $n$. -/
@[simp, grind =] theorem hurwitzLerchZeta_of_exists_add_eq_zero (z s : ℂ) {a : ℂ}
    (ha : ∃ n : ℕ, (n : ℂ) + a = 0) : hurwitzLerchZeta z s a = 0 := by
  classical rw [hurwitzLerchZeta_def, ite_eq_right (by push Not; exact ha)]

/-- Pole guard at $a = 0$: `hurwitzLerchZeta z s 0 = 0`. -/
@[grind =] theorem hurwitzLerchZeta_zero_right (z s : ℂ) : hurwitzLerchZeta z s 0 = 0 :=
  hurwitzLerchZeta_of_exists_add_eq_zero z s ⟨0, by simp⟩

/-- Pole guard at $a = -m$ ($m \in \mathbb{N}$): `hurwitzLerchZeta z s (-m) = 0`. -/
@[simp, grind =] theorem hurwitzLerchZeta_neg_natCast_right (z s : ℂ) (m : ℕ) :
    hurwitzLerchZeta z s (-(m : ℂ)) = 0 :=
  hurwitzLerchZeta_of_exists_add_eq_zero z s ⟨m, add_neg_cancel (m : ℂ)⟩

private lemma norm_one_div_add_cpow_le {a : ℂ} (s : ℂ) {n : ℕ} (hn : (n : ℂ) + a ≠ 0) :
    ‖1 / ((n : ℂ) + a) ^ s‖ ≤ Real.exp (π * |s.im|) * ‖(n : ℂ) + a‖ ^ (-s.re) := by
  rw [one_div, ← cpow_neg, Complex.norm_cpow_of_ne_zero hn (-s), neg_re, neg_im, mul_neg,
    Real.exp_neg, div_inv_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)))

private lemma half_le_norm_natCast_add_and_le_two_mul {a : ℂ} {N₀ : ℕ}
    (hN₀ : 2 * (‖a‖ + 1) ≤ (N₀ : ℝ)) (m : ℕ) :
    1 ≤ ((m + N₀ : ℕ) : ℝ) / 2 ∧ ((m + N₀ : ℕ) : ℝ) / 2 ≤ ‖((m + N₀ : ℕ) : ℂ) + a‖ ∧
      ‖((m + N₀ : ℕ) : ℂ) + a‖ ≤ 2 * ((m + N₀ : ℕ) : ℝ) := by
  have hnN : (N₀ : ℝ) ≤ ((m + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ m
  have ha_nn : 0 ≤ ‖a‖ := norm_nonneg a
  have htri1 : ((m + N₀ : ℕ) : ℝ) ≤ ‖((m + N₀ : ℕ) : ℂ) + a‖ + ‖a‖ :=
    (by rw [add_neg_cancel_right, Complex.norm_natCast] :
      ((m + N₀ : ℕ) : ℝ) = ‖(((m + N₀ : ℕ) : ℂ) + a) + (-a)‖).trans_le
      ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
  have htri2 : ‖((m + N₀ : ℕ) : ℂ) + a‖ ≤ ((m + N₀ : ℕ) : ℝ) + ‖a‖ :=
    (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast])
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For $\|z\| < 1$, arbitrary $s \in \mathbb{C}$, and $a \notin \{0, -1, -2, \dots\}$, the
Hurwitz–Lerch series $\sum_{n=0}^{\infty} z^n / (n + a)^s$ is summable (converges absolutely). -/
theorem summable_hurwitzLerchTerm_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) : Summable (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ s) := by
  refine Summable.of_norm ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (‖a‖ + 1))
  obtain ⟨k, hk⟩ := exists_nat_ge (-s.re)
  have hnz : ‖‖z‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg z)]
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖z‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hnz
  have hgeom := ((summable_nat_add_iff N₀).mpr hbase).mul_left
    (Real.exp (π * |s.im|) * (2 : ℝ) ^ k)
  refine (summable_nat_add_iff N₀).mp (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  obtain ⟨h1, hhalf, htwo⟩ := half_le_norm_natCast_add_and_le_two_mul hN₀ m
  have hrpow : ‖((m + N₀ : ℕ) : ℂ) + a‖ ^ (-s.re) ≤ (2 : ℝ) ^ k * ((m + N₀ : ℕ) : ℝ) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (h1.trans hhalf) hk).trans
      ((Real.rpow_natCast _ k).trans_le
        ((pow_le_pow_left₀ (norm_nonneg _) htwo k).trans_eq (mul_pow _ _ _)))
  calc ‖z ^ (m + N₀) / (((m + N₀ : ℕ) : ℂ) + a) ^ s‖
      = ‖1 / (((m + N₀ : ℕ) : ℂ) + a) ^ s‖ * ‖z‖ ^ (m + N₀) := by
        rw [div_eq_inv_mul, ← one_div, norm_mul, norm_pow]
    _ ≤ (Real.exp (π * |s.im|) * ((2 : ℝ) ^ k * ((m + N₀ : ℕ) : ℝ) ^ k)) * ‖z‖ ^ (m + N₀) :=
        mul_le_mul_of_nonneg_right ((norm_one_div_add_cpow_le s (ha (m + N₀))).trans
          (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)) (pow_nonneg (norm_nonneg z) _)
    _ = Real.exp (π * |s.im|) * (2 : ℝ) ^ k * (((m + N₀ : ℕ) : ℝ) ^ k * ‖z‖ ^ (m + N₀)) := by ring

/-- On $\|z\| < 1$, $\sum_{n=0}^{\infty} z^n / (n + a)^s$ has unconditional sum
`hurwitzLerchZeta z s a` whenever $a \notin \{0, -1, -2, \dots\}$. -/
theorem hasSum_hurwitzLerchZeta_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ s) (hurwitzLerchZeta z s a) :=
  hurwitzLerchZeta_of_forall_add_ne_zero z s ha ▸
    (summable_hurwitzLerchTerm_of_norm_lt_one hz s ha).hasSum

/-- On $\|z\| \le 1$ with $\mathrm{Re}(s) > 1$ and $a \notin \{0, -1, -2, \dots\}$, the
Hurwitz–Lerch series $\sum_{n=0}^{\infty} z^n / (n + a)^s$ is summable (converges absolutely). -/
theorem summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    Summable (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ s) := by
  refine Summable.of_norm ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (‖a‖ + 1))
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hpseries := ((summable_nat_add_iff N₀).mpr (Real.summable_one_div_nat_rpow.mpr hs)).mul_left
    (Real.exp (π * |s.im|) * (2 : ℝ) ^ s.re)
  refine (summable_nat_add_iff N₀).mp (hpseries.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  obtain ⟨h1, hhalf, -⟩ := half_le_norm_natCast_add_and_le_two_mul hN₀ m
  have hhalf_pos : 0 < ((m + N₀ : ℕ) : ℝ) / 2 := zero_lt_one.trans_le h1
  have hn_pos : 0 < ((m + N₀ : ℕ) : ℝ) := by linarith
  have hrpow : ‖((m + N₀ : ℕ) : ℂ) + a‖ ^ (-s.re) ≤
      (2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re) := by
    rw [Real.rpow_neg (norm_nonneg _)]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hhalf_pos s.re)
      (Real.rpow_le_rpow hhalf_pos.le hhalf hs0.le)
    rwa [Real.div_rpow hn_pos.le zero_le_two s.re, inv_div, div_eq_mul_one_div] at hinv
  have hrhs_nn : 0 ≤ Real.exp (π * |s.im|) * ((2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re)) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (div_nonneg zero_le_one (Real.rpow_nonneg hn_pos.le _)))
  calc ‖z ^ (m + N₀) / (((m + N₀ : ℕ) : ℂ) + a) ^ s‖
      = ‖1 / (((m + N₀ : ℕ) : ℂ) + a) ^ s‖ * ‖z‖ ^ (m + N₀) := by
        rw [div_eq_inv_mul, ← one_div, norm_mul, norm_pow]
    _ ≤ (Real.exp (π * |s.im|) * ((2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re))) * 1 :=
        mul_le_mul ((norm_one_div_add_cpow_le s (ha (m + N₀))).trans
          (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))
          (pow_le_one₀ (norm_nonneg z) hz) (pow_nonneg (norm_nonneg z) _) hrhs_nn
    _ = Real.exp (π * |s.im|) * (2 : ℝ) ^ s.re * (1 / ((m + N₀ : ℕ) : ℝ) ^ s.re) := by ring

/-- On $\|z\| \le 1$ with $\mathrm{Re}(s) > 1$, $\sum_{n=0}^{\infty} z^n / (n + a)^s$ has
unconditional sum `hurwitzLerchZeta z s a` whenever $a \notin \{0, -1, -2, \dots\}$. -/
theorem hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ s) (hurwitzLerchZeta z s a) :=
  hurwitzLerchZeta_of_forall_add_ne_zero z s ha ▸
    (summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re hz hs ha).hasSum

end DefinitionAndConvergence

section IdentitiesAndSpecializations

/-- Evaluation at $z = 0$: $\Phi(0, s, a) = 1 / a^s$ whenever $a \notin \{0, -1, -2, \dots\}$. -/
@[simp, grind =] theorem hurwitzLerchZeta_zero_left (s : ℂ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) : hurwitzLerchZeta 0 s a = 1 / a ^ s := by
  rw [hurwitzLerchZeta_of_forall_add_ne_zero 0 s ha, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Parameter shift identity: $\Phi(z, s, a) = 1 / a^s + z\,\Phi(z, s, a + 1)$ when
$a \notin \{0, -1, -2, \dots\}$ and either $\|z\| < 1$ or ($\|z\| \le 1$ and $\mathrm{Re}(s) > 1$).
-/
theorem hurwitzLerchZeta_add_one_right {z s a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0)
    (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) :
    hurwitzLerchZeta z s a = 1 / a ^ s + z * hurwitzLerchZeta z s (a + 1) := by
  have ha1 : ∀ n : ℕ, (n : ℂ) + (a + 1) ≠ 0 := fun n ↦ by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℂ) a] using ha (n + 1)
  have hsum : Summable (fun n : ℕ ↦ z ^ n / ((n : ℂ) + a) ^ s) :=
    hconv.elim (fun hz ↦ summable_hurwitzLerchTerm_of_norm_lt_one hz s ha)
      (fun ⟨hz, hs⟩ ↦ summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re hz hs ha)
  rw [hurwitzLerchZeta_of_forall_add_ne_zero z s ha,
    hurwitzLerchZeta_of_forall_add_ne_zero z s ha1, hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, zero_add]; congr 1; rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [pow_succ', mul_div_assoc', Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℂ) a]

/-- Integer-weight `zpow` specialization: for $k \in \mathbb{Z}$ and
$a \notin \{0, -1, -2, \dots\}$, $\Phi(z, k, a) = \sum_{n=0}^{\infty} z^n / (n + a)^k$. -/
theorem hurwitzLerchZeta_intCast (z : ℂ) (k : ℤ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    hurwitzLerchZeta z (k : ℂ) a = ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ k :=
  (hurwitzLerchZeta_of_forall_add_ne_zero z (k : ℂ) ha).trans
    (tsum_congr fun _ ↦ by rw [cpow_intCast])

private lemma forall_natCast_add_ofReal_ne_zero {β : ℝ} (hβ : 0 < β) :
    ∀ n : ℕ, (n : ℂ) + (β : ℂ) ≠ 0 := fun n h ↦ by
  have hre := congrArg Complex.re h; simp only [add_re, natCast_re, ofReal_re, zero_re] at hre
  linarith [n.cast_nonneg (α := ℝ)]

private lemma forall_natCast_add_one_ne_zero : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 :=
  fun n ↦ by exact_mod_cast Nat.succ_ne_zero n

/-- Specialization to `lerchZeta`: for $\alpha \in \mathbb{R}$, $\beta > 0$, and
$\mathrm{Re}(s) > 1$, $\Phi(e^{2\pi i \alpha}, s, \beta) = \phi(\alpha, \beta; s)$. -/
theorem hurwitzLerchZeta_exp_two_pi_I_eq_lerchZeta (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzLerchZeta (Complex.exp (2 * (π : ℂ) * I * (α : ℂ))) s (β : ℂ) = lerchZeta α β s := by
  rw [hurwitzLerchZeta_of_forall_add_ne_zero _ s (forall_natCast_add_ofReal_ne_zero hβ),
    lerchZeta_eq_tsum_of_one_lt_re α hβ hs]
  refine tsum_congr fun n ↦ ?_; rw [← Complex.exp_natCast_mul]; congr 1
  · congr 1; ring
  · push_cast; rfl

/-- Specialization at $z = 1$ to `HurwitzZeta.hurwitzZeta` for $\beta \in (0, 1]$ and
$\mathrm{Re}(s) > 1$. -/
theorem hurwitzLerchZeta_one_eq_hurwitzZeta {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzLerchZeta 1 s (β : ℂ) = HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s := by
  simpa [lerchZeta_zero_eq_hurwitzZeta hβ s] using
    hurwitzLerchZeta_exp_two_pi_I_eq_lerchZeta 0 hβ.1 hs

/-- Specialization at $z = 1, a = 1$ to `riemannZeta` for $\mathrm{Re}(s) > 1$. -/
theorem hurwitzLerchZeta_one_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta 1 s 1 = riemannZeta s := by
  have h := hurwitzLerchZeta_one_eq_hurwitzZeta ⟨zero_lt_one, le_rfl⟩ hs
  rwa [ofReal_one, show ((1 : ℝ) : UnitAddCircle) = 0 by simp, HurwitzZeta.hurwitzZeta_zero] at h

/-- Polylogarithm series representation: for $\|z\| < 1$ and all $s \in \mathbb{C}$,
$\sum_{n=0}^{\infty} z^{n+1} / (n + 1)^s$ has unconditional sum $z\,\Phi(z, s, 1)$. -/
theorem hasSum_polylog_hurwitzLerchZeta {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) / (n + 1 : ℂ) ^ s) (z * hurwitzLerchZeta z s 1) :=
  ((hasSum_hurwitzLerchZeta_of_norm_lt_one hz s forall_natCast_add_one_ne_zero).mul_left
    z).congr_fun fun _ ↦ by rw [pow_succ', mul_div_assoc']

/-- Weight-one polylogarithm bridge: for $\|z\| < 1$, $z\,\Phi(z, 1, 1) = \mathrm{Li}_1(z)$. -/
theorem mul_hurwitzLerchZeta_one_one_eq_polylog_one {z : ℂ} (hz : ‖z‖ < 1) :
    z * hurwitzLerchZeta z 1 1 = TauCeti.Polylog.polylog 1 z :=
  (hasSum_polylog_hurwitzLerchZeta hz 1).unique
    (by simpa only [cpow_one] using TauCeti.Polylog.hasSum_polylog_one hz)

/-- Weight-zero polylogarithm bridge: for $\|z\| < 1$, $z\,\Phi(z, 0, 1) = \mathrm{Li}_0(z)$. -/
theorem mul_hurwitzLerchZeta_zero_one_eq_polylog_zero {z : ℂ} (hz : ‖z‖ < 1) :
    z * hurwitzLerchZeta z 0 1 = TauCeti.Polylog.polylog 0 z :=
  TauCeti.Polylog.polylog_zero_weight z ▸ (hasSum_polylog_hurwitzLerchZeta hz 0).unique
    (by simpa only [cpow_zero, div_one, pow_succ', ← div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hz).mul_left z)

/-- Dirichlet eta `HasSum` specialization: for $\mathrm{Re}(s) > 1$, `dirichletEtaTerm s` has
unconditional sum $\Phi(-1, s, 1)$. -/
theorem hasSum_dirichletEtaTerm_hurwitzLerchZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (dirichletEtaTerm s) (hurwitzLerchZeta (-1) s 1) :=
  (hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re (by simp : ‖(-1 : ℂ)‖ ≤ 1) hs
    forall_natCast_add_one_ne_zero).congr_fun fun n ↦ dirichletEtaTerm_def s n

/-- Dirichlet eta `tsum` specialization: for $\mathrm{Re}(s) > 1$,
$\Phi(-1, s, 1) = \sum_{n=0}^{\infty} (-1)^n / (n + 1)^s$. -/
theorem hurwitzLerchZeta_neg_one_one_eq_tsum_dirichletEtaTerm {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta (-1) s 1 = ∑' n : ℕ, dirichletEtaTerm s n :=
  (hasSum_dirichletEtaTerm_hurwitzLerchZeta hs).tsum_eq.symm

/-- Relation between $\Phi(-1, s, 1)$ and `riemannZeta` on $\mathrm{Re}(s) > 1$:
$\Phi(-1, s, 1) = (1 - 2^{1 - s})\,\zeta(s)$. -/
theorem hurwitzLerchZeta_neg_one_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta (-1) s 1 = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
  (hurwitzLerchZeta_neg_one_one_eq_tsum_dirichletEtaTerm hs).trans
    (tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hs)

end IdentitiesAndSpecializations

section DiskAnalyticity

/-- Convergent power series representation of $z \mapsto \Phi(z, s, a)$ centered at $0$ on the open
unit ball `Metric.eball 0 1` whenever $a \notin \{0, -1, -2, \dots\}$. -/
theorem hasFPowerSeriesOnBall_hurwitzLerchZeta (s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasFPowerSeriesOnBall (fun z ↦ hurwitzLerchZeta z s a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ 1 / ((n : ℂ) + a) ^ s)) 0 1 where
  r_le := ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ by
    have hr_lt : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]; exact_mod_cast hr1
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((summable_hurwitzLerchTerm_of_norm_lt_one hr_lt s ha).norm.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, div_eq_inv_mul, ← one_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
  r_pos := zero_lt_one
  hasSum := fun {y} hy ↦ by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
    rw [zero_add]
    exact (hasSum_hurwitzLerchZeta_of_norm_lt_one hy s ha).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_div_mul_eq_div]

/-- For every $s \in \mathbb{C}$ and $a \notin \{0, -1, -2, \dots\}$, $z \mapsto \Phi(z, s, a)$ is
complex analytic on the open unit disk `Metric.ball 0 1`. -/
theorem analyticOnNhd_hurwitzLerchZeta_left (s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ hurwitzLerchZeta z s a) (Metric.ball 0 1) := by
  simpa only [← ENNReal.ofReal_one, ← Metric.eball_ofReal] using
    (hasFPowerSeriesOnBall_hurwitzLerchZeta s ha).analyticOnNhd

/-- For every $s \in \mathbb{C}$ and $a \notin \{0, -1, -2, \dots\}$, $z \mapsto \Phi(z, s, a)$ is
complex differentiable on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_hurwitzLerchZeta_left (s : ℂ) {a : ℂ} (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ hurwitzLerchZeta z s a) (Metric.ball 0 1) :=
  (analyticOnNhd_hurwitzLerchZeta_left s ha).differentiableOn

private lemma hasFPowerSeriesOnBall_mul_hurwitzLerchZeta_one (s : ℂ) :
    HasFPowerSeriesOnBall (fun z ↦ z * hurwitzLerchZeta z s 1)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ ↦ if n = 0 then 0 else 1 / (n : ℂ) ^ s)) 0 1 where
  r_le := ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ by
    have hr_lt : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]; exact_mod_cast hr1
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ((summable_nat_add_iff 1).mp
      (((hasSum_polylog_hurwitzLerchZeta hr_lt s).summable.norm).congr fun n ↦ ?_))
    rw [FormalMultilinearSeries.ofScalars_norm, ite_eq_right (Nat.succ_ne_zero n), Nat.cast_add,
      Nat.cast_one, div_eq_inv_mul, ← one_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg]
  r_pos := zero_lt_one
  hasSum := fun {y} hy ↦ by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
    rw [zero_add, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      zero_smul, sub_zero]
    exact (hasSum_polylog_hurwitzLerchZeta hy s).congr_fun fun n ↦ by
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.cast_add, Nat.cast_one, smul_eq_mul,
        one_div_mul_eq_div]

private lemma mul_deriv_mul_hurwitzLerchZeta_one (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (fun w ↦ w * hurwitzLerchZeta w s 1) z = z * hurwitzLerchZeta z (s - 1) 1 := by
  let q := FormalMultilinearSeries.ofScalars ℂ
    (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else 1 / (m : ℂ) ^ s)
  let r := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries q.derivSeries
  have hderiv : HasFPowerSeriesOnBall (deriv (fun w ↦ w * hurwitzLerchZeta w s 1)) r 0 1 := by
    simpa [r, q, Function.comp_def] using (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))
      |>.comp_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_mul_hurwitzLerchZeta_one s).fderiv
  have hy : z ∈ Metric.eball (0 : ℂ) 1 := by
    rwa [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
  have hsum1 := hderiv.hasSum hy; rw [zero_add] at hsum1
  have hsum2 := hasSum_hurwitzLerchZeta_of_norm_lt_one hz (s - 1) forall_natCast_add_one_ne_zero
  refine congrArg (z * ·) (hsum1.unique (hsum2.congr_fun fun n ↦ ?_))
  have hr_coeff : r.coeff n = (n + 1 : ℂ) / ((n : ℂ) + 1) ^ s := by
    change (q.derivSeries.coeff n) 1 = _
    rw [q.derivSeries_coeff_one, FormalMultilinearSeries.coeff_ofScalars,
      ite_eq_right (Nat.succ_ne_zero n), nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one_div]
  rw [r.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin, hr_coeff, smul_eq_mul,
    cpow_sub _ _ (forall_natCast_add_one_ne_zero n), cpow_one]
  field_simp [forall_natCast_add_one_ne_zero n,
    cpow_ne_zero_iff.mpr (.inl (forall_natCast_add_one_ne_zero n))]

/-- Nonpositive integer-weight polylogarithm bridge: for every $r \in \mathbb{N}$ and $\|z\| < 1$,
$z\,\Phi(z, -r, 1) = \mathrm{Li}_{-r}(z)$. -/
theorem mul_hurwitzLerchZeta_neg_nat_one_eq_polylog (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * hurwitzLerchZeta z (-(r : ℤ)) 1 = TauCeti.Polylog.polylog (-(r : ℤ)) z := by
  induction r generalizing z with
  | zero => simpa using mul_hurwitzLerchZeta_zero_one_eq_polylog_zero hz
  | succ r ih =>
    rw [TauCeti.Polylog.polylog_neg_nat_succ r z]
    have hball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
    have hcongr : TauCeti.Polylog.polylog (-(r : ℤ)) =ᶠ[𝓝 z]
        fun w ↦ w * hurwitzLerchZeta w (-(r : ℤ)) 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with w hw
      exact (ih (by rwa [Metric.mem_ball, dist_zero_right] at hw)).symm
    rw [hcongr.deriv_eq, mul_deriv_mul_hurwitzLerchZeta_one (-(r : ℤ)) hz]; congr 2; push_cast; ring

end DiskAnalyticity

namespace PowerSeries

section HurwitzLerchSeries

/-- Formal Hurwitz–Lerch power series
$\sum_{n=0}^{\infty} (n + a)^{-k} X^n \in K\llbracket X \rrbracket$ of integer weight
$k \in \mathbb{Z}$ over a field $K$. -/
noncomputable def hurwitzLerchSeries (K : Type*) [Field K] (k : ℤ) (a : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ 1 / ((n : K) + a) ^ k

/-- Definitional unfolding of `PowerSeries.hurwitzLerchSeries`. -/
theorem hurwitzLerchSeries_def (K : Type*) [Field K] (k : ℤ) (a : K) :
    hurwitzLerchSeries K k a = PowerSeries.mk fun n ↦ 1 / ((n : K) + a) ^ k := by
  rw [hurwitzLerchSeries]

@[simp, grind =] theorem coeff_hurwitzLerchSeries {K : Type*} [Field K] (k : ℤ) (a : K) (n : ℕ) :
    coeff n (hurwitzLerchSeries K k a) = 1 / ((n : K) + a) ^ k := by
  rw [hurwitzLerchSeries_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_hurwitzLerchSeries {K : Type*} [Field K] (k : ℤ) (a : K) :
    constantCoeff (hurwitzLerchSeries K k a) = 1 / a ^ k := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hurwitzLerchSeries]; simp

end HurwitzLerchSeries

section ExpDerivOperators

/-- The $K$-linear formal differential operator $e^X \frac{d}{dX} : K\llbracket X \rrbracket \to_K
K\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $K$. -/
noncomputable def expMulDerivOp (K : Type*) [CommRing K] [Algebra ℚ K] : K⟦X⟧ →ₗ[K] K⟦X⟧ where
  toFun f := PowerSeries.exp K * d⁄dX f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by simp [Derivation.map_smul]

/-- Definitional formula for `PowerSeries.expMulDerivOp`. -/
theorem expMulDerivOp_def (K : Type*) [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) :
    expMulDerivOp K f = PowerSeries.exp K * d⁄dX f := by
  rw [expMulDerivOp]; rfl

@[simp, grind =] theorem expMulDerivOp_apply {K : Type*} [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) :
    expMulDerivOp K f = PowerSeries.exp K * d⁄dX f := expMulDerivOp_def K f

/-- The $K$-linear formal differential operator
$e^{-X} \frac{d}{dX} : K\llbracket X \rrbracket \to_K K\llbracket X \rrbracket$ over a commutative
$\mathbb{Q}$-algebra $K$. -/
noncomputable def expNegMulDerivOp (K : Type*) [CommRing K] [Algebra ℚ K] : K⟦X⟧ →ₗ[K] K⟦X⟧ where
  toFun f := PowerSeries.rescale (-1 : K) (PowerSeries.exp K) * d⁄dX f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by simp [Derivation.map_smul]

/-- Definitional formula for `PowerSeries.expNegMulDerivOp`. -/
theorem expNegMulDerivOp_def (K : Type*) [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) :
    expNegMulDerivOp K f = PowerSeries.rescale (-1 : K) (PowerSeries.exp K) * d⁄dX f := by
  rw [expNegMulDerivOp]; rfl

@[simp, grind =] theorem expNegMulDerivOp_apply {K : Type*} [CommRing K] [Algebra ℚ K] (f : K⟦X⟧) :
    expNegMulDerivOp K f = PowerSeries.rescale (-1 : K) (PowerSeries.exp K) * d⁄dX f :=
  expNegMulDerivOp_def K f

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private lemma derivative_rescale_exp (a : K) :
    d⁄dX (rescale a (exp K)) = a • rescale a (exp K) := by
  ext n
  have hexp : coeff (n + 1) (exp K) * ((n : K) + 1) = coeff n (exp K) := by
    rw [← coeff_derivative, derivative_exp K]
  rw [coeff_derivative, coeff_smul, coeff_rescale, coeff_rescale, pow_succ', smul_eq_mul]
  calc a * a ^ n * coeff (n + 1) (exp K) * ((n : K) + 1)
      = a * a ^ n * (coeff (n + 1) (exp K) * ((n : K) + 1)) := by ring
    _ = a * (a ^ n * coeff n (exp K)) := by rw [hexp]; ring

private lemma derivative_one_sub_exp_neg :
    d⁄dX (1 - rescale (-1 : K) (exp K)) = rescale (-1 : K) (exp K) := by
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, derivative_rescale_exp (-1 : K),
    neg_one_smul, neg_neg]

private lemma exp_mul_rescale_neg_one_exp : exp K * rescale (-1 : K) (exp K) = 1 := by
  simpa using exp_mul_exp_eq_exp_add (1 : K) (-1 : K)

/-- Single-step action $(e^X \frac{d}{dX})((1 - e^{-X})^{n + 1}) = (n + 1) \cdot (1 - e^{-X})^n$. -/
theorem expMulDerivOp_one_sub_exp_neg_pow (n : ℕ) :
    expMulDerivOp K ((1 - rescale (-1 : K) (exp K)) ^ (n + 1)) =
      ((n + 1 : ℕ) : K) • (1 - rescale (-1 : K) (exp K)) ^ n := by
  rw [expMulDerivOp_apply, derivative_pow, Nat.add_sub_cancel, derivative_one_sub_exp_neg,
    Algebra.smul_def, map_natCast]
  calc exp K * (((n + 1 : ℕ) : K⟦X⟧) * (1 - rescale (-1 : K) (exp K)) ^ n *
          rescale (-1 : K) (exp K))
      = ((n + 1 : ℕ) : K⟦X⟧) * (exp K * rescale (-1 : K) (exp K)) *
          (1 - rescale (-1 : K) (exp K)) ^ n := by ring
    _ = ((n + 1 : ℕ) : K⟦X⟧) * (1 - rescale (-1 : K) (exp K)) ^ n := by
          rw [exp_mul_rescale_neg_one_exp, mul_one]

/-- Iterated action $(e^X \frac{d}{dX})^m ((1 - e^{-X})^{m + i}) =
m!\binom{m + i}{i} (1 - e^{-X})^i$. -/
theorem iterate_expMulDerivOp_one_sub_exp_neg_pow (m i : ℕ) :
    (expMulDerivOp K)^[m] ((1 - rescale (-1 : K) (exp K)) ^ (m + i)) =
      ((m.factorial * (m + i).choose i : ℕ) : K) • (1 - rescale (-1 : K) (exp K)) ^ i := by
  have hlin : ∀ (k : ℕ) (c : K) (g : K⟦X⟧),
      (expMulDerivOp K)^[k] (c • g) = c • (expMulDerivOp K)^[k] g := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk => intro c g; rw [Function.iterate_succ_apply, map_smul, ihk,
        Function.iterate_succ_apply]
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hchoose : (m + i + 1) * (m.factorial * (m + i).choose i) =
        (m + 1).factorial * (m + i + 1).choose i := by
      have hc := Nat.add_one_mul_choose_eq (m + i) m
      have hs1 : (m + i + 1).choose i = (m + i + 1).choose (m + 1) := by
        simpa [Nat.add_right_comm m i 1, Nat.add_comm] using
          (Nat.choose_symm_add (a := m + 1) (b := i)).symm
      have hs2 : (m + i).choose i = (m + i).choose m := by
        simpa [Nat.add_comm] using (Nat.choose_symm_add (a := m) (b := i)).symm
      rw [Nat.factorial_succ, hs1, hs2]
      calc (m + i + 1) * (m.factorial * (m + i).choose m)
          = ((m + i + 1) * (m + i).choose m) * m.factorial := by ring
        _ = ((m + i + 1).choose (m + 1) * (m + 1)) * m.factorial := by rw [hc]
        _ = (m + 1) * m.factorial * (m + i + 1).choose (m + 1) := by ring
    rw [Function.iterate_succ_apply, show m + 1 + i = (m + i) + 1 by omega,
      expMulDerivOp_one_sub_exp_neg_pow, hlin, ih i, smul_smul, ← Nat.cast_mul, hchoose]

private lemma constantCoeff_one_sub_exp_neg :
    constantCoeff (1 - rescale (-1 : K) (exp K)) = 0 := by
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, sub_self]

/-- Intertwining identity: $e^X \frac{d}{dX}(f(1 - e^{-X})) = f'(1 - e^{-X})$. -/
theorem expMulDerivOp_subst_one_sub_exp_neg (f : K⟦X⟧) :
    expMulDerivOp K (f.subst (1 - rescale (-1 : K) (exp K))) =
      (d⁄dX f).subst (1 - rescale (-1 : K) (exp K)) := by
  rw [expMulDerivOp_apply, derivative_subst (.of_constantCoeff_zero' constantCoeff_one_sub_exp_neg),
    derivative_one_sub_exp_neg]
  calc exp K * ((d⁄dX f).subst (1 - rescale (-1 : K) (exp K)) * rescale (-1 : K) (exp K))
      = (exp K * rescale (-1 : K) (exp K)) * (d⁄dX f).subst (1 - rescale (-1 : K) (exp K)) := by
        ring
    _ = (d⁄dX f).subst (1 - rescale (-1 : K) (exp K)) := by
        rw [exp_mul_rescale_neg_one_exp, one_mul]

/-- Iterated intertwining identity: $(e^X \frac{d}{dX})^m(f(1 - e^{-X})) = (f^{(m)})(1 - e^{-X})$.
-/
theorem iterate_expMulDerivOp_subst_one_sub_exp_neg (m : ℕ) (f : K⟦X⟧) :
    (expMulDerivOp K)^[m] (f.subst (1 - rescale (-1 : K) (exp K))) =
      ((d⁄dX)^[m] f).subst (1 - rescale (-1 : K) (exp K)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, expMulDerivOp_subst_one_sub_exp_neg, ih,
      Function.iterate_succ_apply]

end ExpDerivOperators

end PowerSeries

section TaylorBridges

/-- Exponential disk mapping bound: $\|1 - e^{-z}\| \le e^{\|z\|} - 1$ for all
$z \in \mathbb{C}$. -/
theorem norm_one_sub_exp_neg_le (z : ℂ) : ‖1 - Complex.exp (-z)‖ ≤ Real.exp ‖z‖ - 1 := by
  have hc := congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ)) (-z)
  have hr := congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) ‖z‖
  have hsr : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • ‖z‖ ^ n) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using Real.summable_pow_div_factorial ‖z‖
  have hsc : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (-z) ^ n) :=
    Summable.of_norm (hsr.congr fun _ ↦ by simp)
  have hexp_c : Complex.exp (-z) = 1 + ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (-z) ^ (n + 1) := by
    rw [Complex.exp_eq_exp_ℂ, hc, hsc.tsum_eq_zero_add]; simp
  have hexp_r : Real.exp ‖z‖ = 1 + ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • ‖z‖ ^ (n + 1) := by
    rw [Real.exp_eq_exp_ℝ, hr, hsr.tsum_eq_zero_add]; simp
  have hsr_shift : Summable (fun n : ℕ ↦ ‖((n + 1).factorial : ℂ)⁻¹ • (-z) ^ (n + 1)‖) :=
    ((summable_nat_add_iff 1).mpr hsr).congr fun _ ↦ by simp
  rw [show 1 - Complex.exp (-z) = -(∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (-z) ^ (n + 1)) by
    rw [hexp_c]; ring, norm_neg]
  calc ‖∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (-z) ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖((n + 1).factorial : ℂ)⁻¹ • (-z) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsr_shift
    _ = ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • ‖z‖ ^ (n + 1) := tsum_congr fun _ ↦ by simp
    _ = Real.exp ‖z‖ - 1 := by linarith [hexp_r]

/-- Whenever $\|z\| < \log 2$, one has $\|1 - e^{-z}\| < 1$, so $z \mapsto 1 - e^{-z}$ maps
`Metric.ball 0 (Real.log 2)` into `Metric.ball 0 1`. -/
theorem norm_one_sub_exp_neg_lt_one {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    ‖1 - Complex.exp (-z)‖ < 1 := by
  have hexp : Real.exp ‖z‖ < 2 := (Real.exp_lt_exp.mpr hz).trans_eq (Real.exp_log zero_lt_two)
  linarith [norm_one_sub_exp_neg_le z]

/-- Boundary sharpness at $z = -\log 2$ ($\|z\| = \log 2$): $\|1 - e^{-z}\| = 1$. -/
theorem norm_one_sub_exp_neg_neg_log_two :
    ‖1 - Complex.exp (-(-(Real.log 2 : ℂ)))‖ = 1 := by
  rw [neg_neg, ← Complex.ofReal_exp, Real.exp_log zero_lt_two]; norm_num

private lemma eq_ofScalars_coeff (q : FormalMultilinearSeries ℂ ℂ ℂ) :
    q = FormalMultilinearSeries.ofScalars ℂ (fun n ↦ q.coeff n) := by
  ext n; simp [FormalMultilinearSeries.ofScalars]

/-- Equivalence on `Metric.ball (0 : ℂ) R` ($R > 0$) between `HasFPowerSeriesOnBall` for the scalar
series of $P \in \mathbb{C}\llbracket X \rrbracket$ and complex differentiability on
`Metric.ball 0 R` with formal Taylor series `TauCeti.taylorSeries f 0 = P`. -/
theorem hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries
    {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P))
        0 (ENNReal.ofReal R) ↔
      DifferentiableOn ℂ f (Metric.ball 0 R) ∧ TauCeti.taylorSeries f 0 = P := by
  refine ⟨fun hf ↦ ⟨by simpa only [Metric.eball_ofReal] using hf.differentiableOn, ?_⟩,
    fun ⟨hd, ht⟩ ↦ ?_⟩
  · ext n; rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  · let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)
    have hsub : ∀ (r : ℝ≥0), 0 < r → (r : ℝ) < R → HasFPowerSeriesOnBall f p 0 r :=
      fun r hr0 hrR ↦ by
      have hc := (hd.mono (Metric.closedBall_subset_ball hrR)).hasFPowerSeriesOnBall hr0
      have hpeq : cauchyPowerSeries f 0 r = p := by
        rw [eq_ofScalars_coeff (cauchyPowerSeries f 0 r)]
        congr 1; ext n; rw [← hc.hasFPowerSeriesAt.coeff_taylorSeries, ht]
      rwa [hpeq] at hc
    refine ⟨ENNReal.le_of_forall_pos_nnreal_lt fun r hr0 hrR ↦ ?_,
      ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
    · rw [← ENNReal.ofReal_coe_nnreal] at hrR
      exact (hsub r hr0 ((ENNReal.ofReal_lt_ofReal_iff hR).mp hrR)).r_le
    · rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
      obtain ⟨r', hyr', hr'R⟩ := exists_between hy
      have hr'0 : 0 < r' := (norm_nonneg y).trans_lt hyr'
      lift r' to ℝ≥0 using hr'0.le
      exact (hsub r' (by exact_mod_cast hr'0) hr'R).hasSum
        (by rwa [← ENNReal.ofReal_coe_nnreal, Metric.eball_ofReal, Metric.mem_ball,
          dist_zero_right])

private lemma derivative_taylorSeries_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    d⁄dX (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries (deriv f) 0 := by
  obtain ⟨p, r, hp⟩ := hf
  have hderiv : HasFPowerSeriesOnBall (deriv f)
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries p.derivSeries) 0 r := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hp.fderiv
  ext n; rw [PowerSeries.coeff_derivative, hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hderiv.hasFPowerSeriesAt.coeff_taylorSeries]
  change p.coeff (n + 1) * ((n : ℂ) + 1) = (p.derivSeries.coeff n) 1
  rw [p.derivSeries_coeff_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma taylorSeries_exp_zero : TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ :=
  PowerSeries.exp_unique_of_derivative_eq_self
    (by rw [derivative_taylorSeries_zero (Complex.differentiable_exp.analyticAt 0),
      Complex.deriv_exp])
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]; simp)

private lemma taylorSeries_exp_neg_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0 =
      PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
  have han1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) 0 :=
    (Complex.differentiable_exp.comp differentiable_neg).analyticAt 0
  have hmul : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0 * PowerSeries.exp ℂ = 1 := by
    rw [← taylorSeries_exp_zero, ← TauCeti.taylorSeries_mul han1
      (Complex.differentiable_exp.analyticAt 0), show (fun w : ℂ ↦ Complex.exp (-w)) *
        Complex.exp = fun _ : ℂ ↦ (1 : ℂ) by ext w; simp [← Complex.exp_add],
      TauCeti.taylorSeries_const, map_one]
  have hinv : PowerSeries.exp ℂ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) = 1 := by
    simpa using PowerSeries.exp_mul_exp_eq_exp_add (1 : ℂ) (-1 : ℂ)
  calc TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0
      = (TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (-w)) 0 * PowerSeries.exp ℂ) *
          PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by rw [mul_assoc, hinv, mul_one]
    _ = PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by rw [hmul, one_mul]

private lemma hasFPowerSeriesOnBall_mul_deriv_of_entire {mfn : ℂ → ℂ} {M : ℂ⟦X⟧}
    (hm_diff : Differentiable ℂ mfn) (hm_ts : TauCeti.taylorSeries mfn 0 = M)
    {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R)) :
    HasFPowerSeriesOnBall (fun w ↦ mfn w * deriv f w)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n (M * d⁄dX P)))
      0 (ENNReal.ofReal R) := by
  obtain ⟨hd, ht⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR).mp hf
  rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR]
  have hd_deriv : DifferentiableOn ℂ (deriv f) (Metric.ball 0 R) := hd.deriv Metric.isOpen_ball
  refine ⟨hm_diff.differentiableOn.mul hd_deriv, ?_⟩
  change TauCeti.taylorSeries (mfn * deriv f) 0 = M * d⁄dX P
  rw [TauCeti.taylorSeries_mul (hm_diff.analyticAt 0) (hd_deriv.analyticAt
    (Metric.ball_mem_nhds 0 hR)), hm_ts,
    ← derivative_taylorSeries_zero (hd.analyticAt (Metric.ball_mem_nhds 0 hR)), ht]

/-- Single-step complex-to-formal Taylor transfer for $f \mapsto (w \mapsto e^w f'(w))$ on
`Metric.ball (0 : ℂ) R` ($R > 0$). -/
theorem hasFPowerSeriesOnBall_exp_mul_deriv {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R)) :
    HasFPowerSeriesOnBall (fun w ↦ Complex.exp w * deriv f w)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.expMulDerivOp ℂ P))) 0 (ENNReal.ofReal R) :=
  hasFPowerSeriesOnBall_mul_deriv_of_entire Complex.differentiable_exp taylorSeries_exp_zero hR hf

/-- Iterated complex-to-formal Taylor transfer on `Metric.ball (0 : ℂ) R` ($R > 0$) for
$(g \mapsto (w \mapsto e^w g'(w)))^{[m]}(f)$ and `(PowerSeries.expMulDerivOp ℂ)^[m] P`. -/
theorem hasFPowerSeriesOnBall_iterate_exp_mul_deriv {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R))
    (m : ℕ) :
    HasFPowerSeriesOnBall ((fun g w ↦ Complex.exp w * deriv g w)^[m] f)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n ((PowerSeries.expMulDerivOp ℂ)^[m] P)))
      0 (ENNReal.ofReal R) := by
  induction m generalizing f P with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hasFPowerSeriesOnBall_exp_mul_deriv hR hf)

/-- Single-step complex-to-formal Taylor transfer for $f \mapsto (w \mapsto e^{-w} f'(w))$ on
`Metric.ball (0 : ℂ) R` ($R > 0$). -/
theorem hasFPowerSeriesOnBall_exp_neg_mul_deriv {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R)) :
    HasFPowerSeriesOnBall (fun w ↦ Complex.exp (-w) * deriv f w)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.expNegMulDerivOp ℂ P))) 0 (ENNReal.ofReal R) :=
  hasFPowerSeriesOnBall_mul_deriv_of_entire (Complex.differentiable_exp.comp differentiable_neg)
    taylorSeries_exp_neg_zero hR hf

/-- Iterated complex-to-formal Taylor transfer on `Metric.ball (0 : ℂ) R` ($R > 0$) for
$(g \mapsto (w \mapsto e^{-w} g'(w)))^{[m]}(f)$ and `(PowerSeries.expNegMulDerivOp ℂ)^[m] P`. -/
theorem hasFPowerSeriesOnBall_iterate_exp_neg_mul_deriv {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R))
    (m : ℕ) :
    HasFPowerSeriesOnBall ((fun g w ↦ Complex.exp (-w) * deriv g w)^[m] f)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n ((PowerSeries.expNegMulDerivOp ℂ)^[m] P)))
      0 (ENNReal.ofReal R) := by
  induction m generalizing f P with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hasFPowerSeriesOnBall_exp_neg_mul_deriv hR hf)

private lemma eq_sum_taylorSeries_add_pow_mul_iterate_dslope (g : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    g z = (∑ j ∈ Finset.range m, PowerSeries.coeff j (TauCeti.taylorSeries g 0) * z ^ j) +
      z ^ m * (Function.swap dslope 0)^[m] g z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (Function.swap dslope 0)^[m] g z =
        PowerSeries.coeff m (TauCeti.taylorSeries g 0) +
          z * (Function.swap dslope 0)^[m + 1] g z := by
      rw [TauCeti.coeff_taylorSeries, Function.iterate_succ_apply']
      have hd := sub_smul_dslope ((Function.swap dslope 0)^[m] g) 0 z
      simp only [sub_zero, smul_eq_mul, Function.swap] at hd ⊢; linear_combination -hd
    rw [Finset.sum_range_succ, ih, hstep]; ring

private lemma analyticAt_iterate_dslope_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    AnalyticAt ℂ ((Function.swap dslope 0)^[m] g) 0 := by
  induction m with
  | zero => exact hg
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.dslope 0

private lemma taylorSeries_finset_sum_zero {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    TauCeti.taylorSeries (∑ i ∈ s, F i) 0 = ∑ i ∈ s, TauCeti.taylorSeries (F i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_def, TauCeti.taylorSeries_const, map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      TauCeti.taylorSeries_add (hF i (Finset.mem_insert_self i s))
        (Finset.analyticAt_sum s fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private lemma taylorSeries_comp_zero {g φ : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) :
    TauCeti.taylorSeries (g ∘ φ) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries φ 0) := by
  set G := TauCeti.taylorSeries g 0
  set Φ := TauCeti.taylorSeries φ 0
  have hΦ0 : PowerSeries.constantCoeff Φ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]; exact hφ0
  ext n; rw [PowerSeries.coeff_subst_eq_sum_range G hΦ0 n]
  have hφ_fac : ∀ w : ℂ, φ w = w * dslope φ 0 w := fun w ↦ by
    have hd := sub_smul_dslope φ 0 w; simp only [sub_zero, hφ0, smul_eq_mul] at hd; exact hd.symm
  let Rrem : ℂ → ℂ := (Function.swap dslope 0)^[n + 1] g
  have hRrem_an : AnalyticAt ℂ Rrem (φ 0) := hφ0.symm ▸ analyticAt_iterate_dslope_zero hg (n + 1)
  let Q : ℂ → ℂ := ((dslope φ 0) ^ (n + 1)) * (Rrem ∘ φ)
  have hQ_an : AnalyticAt ℂ Q 0 := ((hφ.dslope 0).pow (n + 1)).mul (hRrem_an.comp hφ)
  let F : ℕ → ℂ → ℂ := fun j ↦ (fun _ : ℂ ↦ PowerSeries.coeff j G) * (φ ^ j)
  have hF_an : ∀ j ∈ Finset.range (n + 1), AnalyticAt ℂ (F j) 0 := fun j _ ↦
    analyticAt_const.mul (hφ.pow j)
  have hdecomp : g ∘ φ = (∑ j ∈ Finset.range (n + 1), F j) + ((fun w : ℂ ↦ w) ^ (n + 1)) * Q := by
    ext w
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
      F, Q, Rrem, eq_sum_taylorSeries_add_pow_mul_iterate_dslope g (n + 1) (φ w)]
    congr 1; conv_lhs => rw [hφ_fac w, mul_pow, mul_assoc, ← hφ_fac w]
  have hsum_an : AnalyticAt ℂ (∑ j ∈ Finset.range (n + 1), F j) 0 :=
    Finset.analyticAt_sum (Finset.range (n + 1)) hF_an
  have hid_an : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
  have hid_ts : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = (PowerSeries.X : ℂ⟦X⟧) := by
    simp
  rw [hdecomp, TauCeti.taylorSeries_add hsum_an ((hid_an.pow (n + 1)).mul hQ_an),
    TauCeti.taylorSeries_mul (hid_an.pow (n + 1)) hQ_an, TauCeti.taylorSeries_pow hid_an (n + 1),
    hid_ts, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬n + 1 ≤ n), add_zero,
    taylorSeries_finset_sum_zero (Finset.range (n + 1)) F hF_an, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [F]
  rw [TauCeti.taylorSeries_mul analyticAt_const (hφ.pow j), TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_pow hφ j, PowerSeries.coeff_C_mul, smul_eq_mul]

/-- General complex-to-formal composition transfer on open disks centered at $0$. -/
theorem hasFPowerSeriesOnBall_comp_of_mapsTo {g φ : ℂ → ℂ} {G Φ : ℂ⟦X⟧} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hg : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n G)) 0 (ENNReal.ofReal R₁))
    (hφ : HasFPowerSeriesOnBall φ
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n Φ)) 0 (ENNReal.ofReal R₂))
    (hφ0 : φ 0 = 0) (hmaps : MapsTo φ (Metric.ball 0 R₂) (Metric.ball 0 R₁)) :
    HasFPowerSeriesOnBall (fun w ↦ g (φ w))
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n (G.subst Φ)))
      0 (ENNReal.ofReal R₂) := by
  obtain ⟨hdg, htg⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR₁).mp hg
  obtain ⟨hdφ, htφ⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR₂).mp hφ
  rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR₂]
  refine ⟨hdg.comp hdφ hmaps, ?_⟩
  change TauCeti.taylorSeries (g ∘ φ) 0 = G.subst Φ
  rw [taylorSeries_comp_zero (hdg.analyticAt (Metric.ball_mem_nhds 0 hR₁))
    (hdφ.analyticAt (Metric.ball_mem_nhds 0 hR₂)) hφ0, htg, htφ]

/-- Exponential generating bridge for `hurwitzLerchZeta` at integer weight $k \in \mathbb{Z}$:
whenever $a \notin \{0, -1, -2, \dots\}$, $w \mapsto \Phi(1 - e^{-w}, k, a)$ has convergent Taylor
series `(PowerSeries.hurwitzLerchSeries ℂ k a).subst (1 - e^{-X})` on `Metric.ball 0 (Real.log 2)`.
-/
theorem hasFPowerSeriesOnBall_hurwitzLerchZeta_one_sub_exp_neg (k : ℤ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) :
    HasFPowerSeriesOnBall (fun w ↦ hurwitzLerchZeta (1 - Complex.exp (-w)) (k : ℂ) a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n
        ((PowerSeries.hurwitzLerchSeries ℂ k a).subst
          (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)))))
      0 (ENNReal.ofReal (Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg : HasFPowerSeriesOnBall (fun z ↦ hurwitzLerchZeta z (k : ℂ) a)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.hurwitzLerchSeries ℂ k a)))
      0 (ENNReal.ofReal 1) := by
    simpa only [ENNReal.ofReal_one, PowerSeries.coeff_hurwitzLerchSeries, cpow_intCast] using
      hasFPowerSeriesOnBall_hurwitzLerchZeta (k : ℂ) ha
  let φneg : ℂ → ℂ := fun w ↦ Complex.exp (-w)
  have hd_neg : Differentiable ℂ φneg := Complex.differentiable_exp.comp differentiable_neg
  have ht_φ : TauCeti.taylorSeries (fun w : ℂ ↦ 1 - Complex.exp (-w)) 0 =
      1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
    have hrew : (fun w : ℂ ↦ 1 - Complex.exp (-w)) =
        (fun _ : ℂ ↦ (1 : ℂ)) + (fun _ : ℂ ↦ (-1 : ℂ)) * φneg := by ext w; simp [φneg]; ring
    rw [hrew, TauCeti.taylorSeries_add analyticAt_const
      (analyticAt_const.mul (hd_neg.analyticAt 0)),
      TauCeti.taylorSeries_mul analyticAt_const (hd_neg.analyticAt 0),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, taylorSeries_exp_neg_zero,
      map_one, map_neg, map_one]; ring
  have hφ : HasFPowerSeriesOnBall (fun w : ℂ ↦ 1 - Complex.exp (-w))
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n
        (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))))
      0 (ENNReal.ofReal (Real.log 2)) :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hlog2).mpr
      ⟨((differentiable_const 1).sub hd_neg).differentiableOn, ht_φ⟩
  refine hasFPowerSeriesOnBall_comp_of_mapsTo zero_lt_one hlog2 hg hφ (by simp) fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢; exact norm_one_sub_exp_neg_lt_one hw

/-- Convergent Taylor series evaluation for $w \mapsto \Phi(1 - e^{-w}, k, a)$ on $\|w\| < \log 2$
whenever $a \notin \{0, -1, -2, \dots\}$. -/
theorem hasSum_hurwitzLerchZeta_one_sub_exp_neg (k : ℤ) {a : ℂ}
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) {w : ℂ} (hw : ‖w‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n
        ((PowerSeries.hurwitzLerchSeries ℂ k a).subst
          (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) * w ^ n)
      (hurwitzLerchZeta (1 - Complex.exp (-w)) (k : ℂ) a) := by
  have hw_eball : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.log 2)) := by
    rwa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
  have h := (hasFPowerSeriesOnBall_hurwitzLerchZeta_one_sub_exp_neg k ha).hasSum hw_eball
  rw [zero_add] at h
  exact h.congr_fun fun _ ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

end TaylorBridges

section Witnesses

/-- Concrete evaluation at $z = 1/2, s = 0, a = 1$: $\Phi(1/2, 0, 1) = 2$. -/
theorem hurwitzLerchZeta_half_zero_one : hurwitzLerchZeta (1 / 2) 0 1 = 2 := by
  have h := mul_hurwitzLerchZeta_zero_one_eq_polylog_zero (z := (1 / 2 : ℂ)) (by norm_num)
  rw [TauCeti.Polylog.polylog_zero_weight_half] at h; linear_combination 2 * h

/-- Concrete polylogarithm-normalized evaluation at $z = 1/2, s = 1, a = 1$:
$(1/2)\,\Phi(1/2, 1, 1) = \log 2$. -/
theorem one_half_mul_hurwitzLerchZeta_half_one_one :
    (1 / 2 : ℂ) * hurwitzLerchZeta (1 / 2) 1 1 = Real.log 2 := by
  rw [mul_hurwitzLerchZeta_one_one_eq_polylog_one (by norm_num), TauCeti.Polylog.polylog_one]
  rw [show (1 - (1 / 2 : ℂ)) = ((2⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_log (by positivity), Real.log_inv]
  push_cast; ring

/-- Concrete evaluation at $z = 1/2, s = 1, a = 1$: $\Phi(1/2, 1, 1) = 2 \log 2$. -/
theorem hurwitzLerchZeta_half_one_one : hurwitzLerchZeta (1 / 2) 1 1 = 2 * (Real.log 2 : ℂ) := by
  linear_combination 2 * one_half_mul_hurwitzLerchZeta_half_one_one

/-- Concrete negative-weight evaluation at $z = 1/2, s = -1, a = 1$: $\Phi(1/2, -1, 1) = 4$. -/
theorem hurwitzLerchZeta_half_neg_one_one : hurwitzLerchZeta (1 / 2) (-1) 1 = 4 := by
  have h := mul_hurwitzLerchZeta_neg_nat_one_eq_polylog 1 (z := (1 / 2 : ℂ)) (by norm_num)
  have hli : TauCeti.Polylog.polylog (-1) (1 / 2) = 2 := by
    have h0 := TauCeti.Polylog.polylog_neg_nat_succ 0 (1 / 2 : ℂ)
    have hd :=
      (TauCeti.Polylog.hasDerivAt_polylog_zero_weight (z := (1 / 2 : ℂ)) (by norm_num)).deriv
    norm_num [hd] at h0; exact h0
  norm_num [hli] at h; linear_combination 2 * h

/-- Sharpness witness for `summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re`: at the boundary
point $z = 1, s = 1, a = 1$, the harmonic series $\sum_{n=0}^{\infty} 1 / (n + 1)$ is not summable.
-/
theorem not_summable_hurwitzLerchTerm_one_one_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℂ) ^ n / ((n : ℂ) + 1) ^ (1 : ℂ)) := by
  intro h
  have hnorm : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := h.norm.congr fun n ↦ by
    rw [one_pow, cpow_one, norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := (summable_nat_add_iff 1).mp hnorm
  simpa using Real.summable_one_div_nat_rpow.mp (by simpa using hharm :
    Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 : ℝ)))

/-- Sharpness witness on the unit circle at $z = -1, s = 1, a = 1$: the alternating harmonic terms
$(-1)^n / (n + 1)$ are not absolutely summable in $\mathbb{C}$. -/
theorem not_summable_hurwitzLerchTerm_neg_one_one_one :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ (1 : ℂ)) := fun h ↦ by
  have hlt := summable_dirichletEtaTerm_iff.mp
    (h.congr fun n ↦ by simpa only [cpow_one] using (dirichletEtaTerm_def 1 n).symm)
  simp at hlt

end Witnesses
