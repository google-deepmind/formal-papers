module

public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Functional Equations and Special Values of Real Polylogarithms

This module develops higher-order differentiation, special zeta values, the duplication identity,
Landen's dilogarithm and trilogarithm functional equations, and negative-axis inversion formulas
for the real polylogarithm `MultipleZeta.polylog` and its analytic continuation
`Real.boseEinsteinIntegral`:
* termwise differentiation $\frac{d}{dx}\mathrm{Li}_k(x) = \frac{\mathrm{Li}_{k-1}(x)}{x}$ for
  $k \ge 2$ and $x \in (-1, 1) \setminus \{0\}$, together with the specializations at $k = 3, 4$,
  the evaluation $\mathrm{Li}_4(1) = \pi^4 / 90$, the Riemann zeta identification
  $(\mathrm{Li}_k(1) : \mathbb{C}) = \zeta(k)$, and the identity
  $\mathrm{Li}_2(1)^2 = \frac{5}{2}\mathrm{Li}_4(1)$;
* the duplication identity
  $\mathrm{Li}_k(z) + \mathrm{Li}_k(-z) = 2^{1-k}\mathrm{Li}_k(z^2)$ and evaluations at $-1$,
  including $\mathrm{Li}_2(-1) = -\pi^2 / 12$ and
  $\mathrm{Li}_3(-1) = -\frac{3}{4}\mathrm{Li}_3(1)$;
* Landen's dilogarithm identity
  $\mathrm{Li}_2(z) + \mathrm{Li}_2(-z/(1-z)) = -\frac{1}{2}(\log(1-z))^2$ for $z \in (-1, 1/2]$;
* Landen's trilogarithm identity on $(0, 1/2]$ and the exact evaluation
  $\mathrm{Li}_3(1/2) = \frac{7}{8}\mathrm{Li}_3(1) - \frac{1}{2}\mathrm{Li}_2(1)\log 2 +
  \frac{1}{6}(\log 2)^3$;
* the real Bose--Einstein bridge $\mathrm{Li}_k^{\mathrm{BE}}(x) = \mathrm{Li}_k(x)$ for
  $k \ge 1$ and $|x| < 1$, integration-by-parts differentiation
  $\frac{d}{dx}\mathrm{Li}_k^{\mathrm{BE}}(x) = \frac{\mathrm{Li}_{k-1}^{\mathrm{BE}}(x)}{x}$ on
  $(-\infty, 1) \setminus \{0\}$ for $k \ge 2$, the negative-axis inversion formulas at weights
  $2$ and $3$, and the evaluation of $\mathrm{Li}_3^{\mathrm{BE}}(-3)$ in terms of
  $\mathrm{Li}_3(-1/3)$.

## Main declarations

- `MultipleZeta.hasDerivAt_polylog_of_two_le`, `MultipleZeta.mul_deriv_polylog_of_two_le`,
  `MultipleZeta.hasDerivAt_polylog_three`, `MultipleZeta.hasDerivAt_polylog_four`: termwise
  differentiation of $\mathrm{Li}_k$ on $(-1, 1) \setminus \{0\}$ for $k \ge 2$.
- `MultipleZeta.polylog_four_one`, `MultipleZeta.polylog_one_eq_riemannZeta`,
  `MultipleZeta.polylog_two_one_sq`: evaluations at $z = 1$ and the
  $\zeta(2)^2 = \frac{5}{2}\zeta(4)$ relation.
- `MultipleZeta.polylog_add_polylog_neg`, `MultipleZeta.polylog_neg_one`,
  `MultipleZeta.polylog_two_neg_one`, `MultipleZeta.polylog_three_neg_one`: duplication identity
  and evaluations at $z = -1$.
- `MultipleZeta.polylog_two_landen`: Landen's dilogarithm identity on $(-1, 1/2]$.
- `MultipleZeta.polylog_three_landen`, `MultipleZeta.polylog_three_one_half`: Landen's
  trilogarithm identity on $(0, 1/2]$ and the exact evaluation of $\mathrm{Li}_3(1/2)$.
- `MultipleZeta.boseEinsteinIntegral_nat_eq_polylog`,
  `MultipleZeta.hasDerivAt_boseEinsteinIntegral_nat`: real Bose--Einstein bridge and shift-by-one
  differentiation on $(-\infty, 1) \setminus \{0\}$.
- `MultipleZeta.boseEinsteinIntegral_two_neg_add_inv`,
  `MultipleZeta.boseEinsteinIntegral_three_neg_sub_inv`,
  `MultipleZeta.boseEinsteinIntegral_three_neg_three`: negative-axis inversion formulas at weights
  $2$ and $3$ and the exact evaluation at $-3$.

## References

* David Broadhurst, Stephan Ohlmeyer, *Dickman multiple polylogarithms and the Lindemann-Furry
  letters*, arXiv:2305.00563 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open Filter MeasureTheory Set
open scoped Topology

/-! ### General Real Polylogarithm Differentiation and Special Values -/

section DifferentiationAndValues

/-- For every integer $k \ge 2$ and $x \in (-1, 1) \setminus \{0\}$, the real polylogarithm
$\mathrm{Li}_k$ is differentiable at $x$ with derivative $\mathrm{Li}_{k - 1}(x) / x$. -/
theorem hasDerivAt_polylog_of_two_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (polylog k) (polylog (k - 1) x / x) x := by
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 < r := by linarith [abs_nonneg x]
  have hr1 : r < 1 := by linarith
  have hxr : |x| < r := by linarith
  have hfun : polylog k = fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k) :=
    funext fun z ↦ polylog_def k z
  have hderiv_tsum :
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) ^ k))
        (∑' n : ℕ, x ^ n / ((n + 1 : ℝ) ^ (k - 1))) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k))
      (g' := fun n z ↦ z ^ n / ((n + 1 : ℝ) ^ (k - 1)))
      (u := fun n : ℕ ↦ r ^ n)
      (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hxr)
    · have h1 : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k))
          (((n + 1 : ℕ) : ℝ) * y ^ n / ((n + 1 : ℝ) ^ k)) y :=
        (hasDerivAt_pow (n + 1) y).div_const _
      refine h1.congr_deriv ?_
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hk_pow : (n + 1 : ℝ) ^ k = (n + 1 : ℝ) * (n + 1 : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      push_cast
      rw [hk_pow]
      field_simp [hn]
    · have hyr : |y| < r := abs_lt.mpr hy
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (k - 1) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ) ^ (k - 1) by positivity)]
      calc
        |y| ^ n / ((n + 1 : ℝ) ^ (k - 1)) ≤ |y| ^ n :=
          div_le_self (pow_nonneg (abs_nonneg y) n) hn1
        _ ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hyr.le n
    · simp only [pow_succ, mul_zero, zero_div]
      exact summable_zero
  have hsum_deriv :
      ∑' n : ℕ, x ^ n / ((n + 1 : ℝ) ^ (k - 1)) = polylog (k - 1) x / x := by
    have h1 : HasSum (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1 : ℝ) ^ (k - 1))) / x)
        (polylog (k - 1) x / x) :=
      (hasSum_polylog (k - 1) hx).div_const x
    have hcongr : (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1 : ℝ) ^ (k - 1))) / x) =
        fun n : ℕ ↦ x ^ n / ((n + 1 : ℝ) ^ (k - 1)) := by
      funext n
      rw [pow_succ, div_div, mul_comm ((n + 1 : ℝ) ^ (k - 1)) x, ← div_div,
        mul_div_cancel_right₀ _ hx0]
    rw [hcongr] at h1
    exact h1.tsum_eq
  rw [hfun, ← hsum_deriv]
  exact hderiv_tsum

/-- For every integer $k \ge 2$ and $x \in (-1, 1) \setminus \{0\}$, the real polylogarithm
satisfies the Euler differential recurrence
$x \frac{d}{dx}\mathrm{Li}_k(x) = \mathrm{Li}_{k-1}(x)$. -/
theorem mul_deriv_polylog_of_two_le {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    x * deriv (polylog k) x = polylog (k - 1) x := by
  rw [(hasDerivAt_polylog_of_two_le hk hx0 hx).deriv, mul_div_cancel₀ _ hx0]

/-- For every $x \in (-1, 1) \setminus \{0\}$, the real trilogarithm $\mathrm{Li}_3$ has
derivative $\mathrm{Li}_2(x) / x$. -/
theorem hasDerivAt_polylog_three {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (polylog 3) (polylog 2 x / x) x :=
  hasDerivAt_polylog_of_two_le (by omega) hx0 hx

/-- For every $x \in (-1, 1) \setminus \{0\}$, the real tetralogarithm $\mathrm{Li}_4$ has
derivative $\mathrm{Li}_3(x) / x$. -/
theorem hasDerivAt_polylog_four {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (polylog 4) (polylog 3 x / x) x :=
  hasDerivAt_polylog_of_two_le (by omega) hx0 hx

/-- Exact evaluation of the tetralogarithm at $z = 1$: $\mathrm{Li}_4(1) = \pi^4 / 90$. -/
theorem polylog_four_one : polylog 4 1 = Real.pi ^ 4 / 90 := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) 1).mpr hasSum_zeta_four
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  rw [polylog_def]
  simpa only [one_pow] using h.tsum_eq

/-- For every integer $k \ge 2$, the real polylogarithm value $\mathrm{Li}_k(1)$ agrees with the
Riemann zeta value $\zeta(k)$ in $\mathbb{C}$. -/
theorem polylog_one_eq_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    (polylog k 1 : ℂ) = riemannZeta (k : ℂ) := by
  have hre : 1 < ((k : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < k)
  rw [polylog_def, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  refine tsum_congr fun n ↦ ?_
  simp only [one_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_natCast]

/-- Classical identity relating $\zeta(2)^2$ and $\zeta(4)$:
$\mathrm{Li}_2(1)^2 = \frac{5}{2}\mathrm{Li}_4(1)$. -/
theorem polylog_two_one_sq : polylog 2 1 ^ 2 = (5 / 2 : ℝ) * polylog 4 1 := by
  rw [polylog_two_one, polylog_four_one]
  ring

end DifferentiationAndValues

/-! ### Duplication Identity and Evaluations at $-1$ -/

section Duplication

/-- Duplication identity for the real polylogarithm: whenever either $k \ge 2$ and $|z| \le 1$, or
$k \ge 1$ and $|z| < 1$, one has
$\mathrm{Li}_k(z) + \mathrm{Li}_k(-z) = 2^{1 - k} \mathrm{Li}_k(z^2)$. -/
theorem polylog_add_polylog_neg {k : ℕ} {z : ℝ}
    (hkz : (2 ≤ k ∧ |z| ≤ 1) ∨ (1 ≤ k ∧ |z| < 1)) :
    polylog k z + polylog k (-z) = (1 / (2 : ℝ) ^ (k - 1)) * polylog k (z ^ 2) := by
  have hk1 : 1 ≤ k := by rcases hkz with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
  have hsum_z : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k)) (polylog k z) := by
    rcases hkz with ⟨hk, hz⟩ | ⟨_, hz⟩
    · exact hasSum_polylog_of_abs_le_one hk hz
    · exact hasSum_polylog k hz
  have hsum_nz : HasSum (fun n : ℕ ↦ (-z) ^ (n + 1) / ((n + 1 : ℝ) ^ k)) (polylog k (-z)) := by
    rcases hkz with ⟨hk, hz⟩ | ⟨_, hz⟩
    · exact hasSum_polylog_of_abs_le_one hk (by simpa [abs_neg] using hz)
    · exact hasSum_polylog k (by simpa [abs_neg] using hz)
  have hsum_sq : HasSum (fun n : ℕ ↦ (z ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ k))
      (polylog k (z ^ 2)) := by
    rcases hkz with ⟨hk, hz⟩ | ⟨_, hz⟩
    · refine hasSum_polylog_of_abs_le_one hk ?_
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg z) hz
    · refine hasSum_polylog k ?_
      rw [abs_pow]
      have hsq : |z| ^ 2 ≤ |z| := by nlinarith [abs_nonneg z]
      exact lt_of_le_of_lt hsq hz
  let f : ℕ → ℝ := fun n ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ k) + (-z) ^ (n + 1) / ((n + 1 : ℝ) ^ k)
  have hf_lhs : HasSum f (polylog k z + polylog k (-z)) := hsum_z.add hsum_nz
  have hf_even : HasSum (fun m : ℕ ↦ f (2 * m)) 0 := by
    have hzero : (fun m : ℕ ↦ f (2 * m)) = fun _ ↦ (0 : ℝ) := by
      funext m
      dsimp only [f]
      have hodd : (-z) ^ (2 * m + 1) = -(z ^ (2 * m + 1)) := by
        rw [Odd.neg_pow ⟨m, rfl⟩]
      rw [hodd, neg_div, add_neg_cancel]
    rw [hzero]
    exact hasSum_zero
  have hf_odd : HasSum (fun m : ℕ ↦ f (2 * m + 1))
      ((1 / (2 : ℝ) ^ (k - 1)) * polylog k (z ^ 2)) := by
    refine (hsum_sq.mul_left (1 / (2 : ℝ) ^ (k - 1))).congr_fun fun m ↦ ?_
    dsimp only [f]
    have heven : (-z) ^ (2 * m + 1 + 1) = (z ^ 2) ^ (m + 1) := by
      have hexp : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [hexp, pow_mul, neg_sq]
    have hpos_pow : z ^ (2 * m + 1 + 1) = (z ^ 2) ^ (m + 1) := by
      have hexp : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [hexp, pow_mul]
    have hden : ((2 * m + 1 : ℕ) + 1 : ℝ) ^ k = (2 : ℝ) ^ k * ((m + 1 : ℝ) ^ k) := by
      have hcast : ((2 * m + 1 : ℕ) + 1 : ℝ) = 2 * (m + 1 : ℝ) := by push_cast; ring
      rw [hcast, mul_pow]
    have hk_pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    rw [heven, hpos_pow, hden, hk_pow]
    have h2 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hm : (m + 1 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2, hm]
    ring
  have hf_rhs : HasSum f (0 + (1 / (2 : ℝ) ^ (k - 1)) * polylog k (z ^ 2)) :=
    hf_even.even_add_odd hf_odd
  rw [zero_add] at hf_rhs
  exact hf_lhs.unique hf_rhs

/-- Evaluation of the real polylogarithm at $-1$ for $k \ge 2$:
$\mathrm{Li}_k(-1) = (2^{1 - k} - 1)\,\mathrm{Li}_k(1)$. -/
theorem polylog_neg_one {k : ℕ} (hk : 2 ≤ k) :
    polylog k (-1) = ((1 : ℝ) / (2 : ℝ) ^ (k - 1) - 1) * polylog k 1 := by
  have h := polylog_add_polylog_neg (k := k) (z := 1) (Or.inl ⟨hk, by norm_num⟩)
  rw [one_pow] at h
  linarith

/-- Exact evaluation of the dilogarithm at $-1$: $\mathrm{Li}_2(-1) = -\pi^2 / 12$. -/
theorem polylog_two_neg_one : polylog 2 (-1) = -(Real.pi ^ 2 / 12) := by
  rw [polylog_neg_one le_rfl, polylog_two_one]
  norm_num
  ring

/-- Exact evaluation of the trilogarithm at $-1$:
$\mathrm{Li}_3(-1) = -\frac{3}{4}\,\mathrm{Li}_3(1)$. -/
theorem polylog_three_neg_one : polylog 3 (-1) = -(3 / 4 : ℝ) * polylog 3 1 := by
  rw [polylog_neg_one (by omega)]
  norm_num

end Duplication

/-! ### Landen's Dilogarithm and Trilogarithm Identities -/

section LandenIdentities

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hab hcont
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
  rw [(hderiv c hc).deriv] at hslope
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hzero : f b - f a = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
  linarith

private lemma hasDerivAt_neg_div_one_sub {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -u / (1 - u)) (-1 / (1 - t) ^ 2) t := by
  have hnum : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
  have hden : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
  refine (hnum.div hden ht).congr_deriv ?_
  ring

private lemma neg_div_one_sub_mem_Icc {t : ℝ} (ht1 : t ≤ 1 / 2) :
    -t / (1 - t) ∈ Icc (-1 : ℝ) 1 := by
  have hpos : 0 < 1 - t := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

private lemma abs_neg_div_one_sub_lt_one {t : ℝ} (ht1 : t < 1 / 2) :
    |-t / (1 - t)| < 1 := by
  have hpos : 0 < 1 - t := by linarith
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- Landen's dilogarithm identity: for every $z \in (-1, 1/2]$,
$\mathrm{Li}_2(z) + \mathrm{Li}_2(-z / (1 - z)) = -\frac{1}{2}(\log(1 - z))^2$. -/
theorem polylog_two_landen {z : ℝ} (hz0 : -1 < z) (hz1 : z ≤ 1 / 2) :
    polylog 2 z + polylog 2 (-z / (1 - z)) = -(1 / 2 : ℝ) * Real.log (1 - z) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦
    polylog 2 t + polylog 2 (-t / (1 - t)) + (1 / 2 : ℝ) * Real.log (1 - t) ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hcont : ContinuousOn f (Icc (-1) (1 / 2)) := by
    have hli : ContinuousOn (polylog 2) (Icc (-1) 1) := continuousOn_polylog_of_two_le le_rfl
    have hsub : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc (-1) (1 / 2)) :=
      continuousOn_const.sub continuousOn_id
    have hfrac : ContinuousOn (fun t : ℝ ↦ -t / (1 - t)) (Icc (-1) (1 / 2)) :=
      continuousOn_neg.div hsub fun t ht ↦ by linarith [ht.2]
    have h1 : ContinuousOn (polylog 2) (Icc (-1) (1 / 2)) :=
      hli.mono fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have h2 : ContinuousOn (fun t : ℝ ↦ polylog 2 (-t / (1 - t))) (Icc (-1) (1 / 2)) :=
      hli.comp hfrac fun t ht ↦ neg_div_one_sub_mem_Icc ht.2
    have h3 : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - t) ^ 2) (Icc (-1) (1 / 2)) :=
      continuousOn_const.mul ((hsub.log fun t ht ↦ by linarith [ht.2]).pow 2)
    exact (h1.add h2).add h3
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2), t ≠ 0 → HasDerivAt f 0 t := by
    intro t ht ht0
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨ht.1, by linarith [ht.2]⟩
    have hu_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) h1t.ne'
    have hu_abs : |-t / (1 - t)| < 1 := abs_neg_div_one_sub_lt_one ht.2
    have h1 : HasDerivAt (polylog 2) (-Real.log (1 - t) / t) t :=
      hasDerivAt_polylog_two ht0 ht_abs
    have h2 : HasDerivAt (fun u : ℝ ↦ polylog 2 (-u / (1 - u)))
        ((-Real.log (1 - (-t / (1 - t))) / (-t / (1 - t))) * (-1 / (1 - t) ^ 2)) t :=
      HasDerivAt.comp (h₂ := polylog 2) t (hasDerivAt_polylog_two hu_ne hu_abs)
        (hasDerivAt_neg_div_one_sub h1t.ne')
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t.ne'
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - u) ^ 2)
        ((1 / 2 : ℝ) * (2 * Real.log (1 - t) ^ 1 * (-1 / (1 - t)))) t :=
      (hlog.pow 2).const_mul (1 / 2 : ℝ)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have harg : 1 - (-t / (1 - t)) = (1 - t)⁻¹ := by
      field_simp [h1t.ne']
      ring
    rw [harg, Real.log_inv, pow_one]
    field_simp [ht0, h1t.ne']
    ring
  have hfz : f z = 0 := by
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · have hsub : Icc z 0 ⊆ Icc (-1) (1 / 2) := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have heq := eq_of_continuousOn_Icc_hasDerivAt_zero hz_neg (hcont.mono hsub) fun t ht ↦
        hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.2.ne
      linarith [hf0, heq]
    · exact hf0
    · have hsub : Icc 0 z ⊆ Icc (-1) (1 / 2) := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have heq := eq_of_continuousOn_Icc_hasDerivAt_zero hz_pos (hcont.mono hsub) fun t ht ↦
        hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1.ne'
      linarith [hf0, heq]
  dsimp only [f] at hfz
  linarith

private lemma tendsto_log_mul_log_one_sub_sq_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log t * Real.log (1 - t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).log (by norm_num)
      refine h.congr_deriv ?_
      norm_num
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    refine hs.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) 0 :=
      ((continuous_const.sub continuous_id).continuousAt).log (by norm_num)
    simpa [sub_zero, Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℝ ↦ ((t * Real.log t) * (Real.log (1 - t) / t)) * Real.log (1 - t))
      (𝓝[>] 0) (𝓝 ((0 * (-1)) * 0)) := (hmul.mul hslope).mul hlog
  simp only [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]

/-- Landen's trilogarithm identity: for every $z \in (0, 1/2]$,
$\mathrm{Li}_3(z) + \mathrm{Li}_3(1 - z) + \mathrm{Li}_3(-z / (1 - z)) =
\mathrm{Li}_3(1) + \mathrm{Li}_2(1)\log(1 - z) - \frac{1}{2}\log z\,(\log(1 - z))^2 +
\frac{1}{6}(\log(1 - z))^3$. -/
theorem polylog_three_landen {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    polylog 3 z + polylog 3 (1 - z) + polylog 3 (-z / (1 - z)) =
      polylog 3 1 + polylog 2 1 * Real.log (1 - z) -
        (1 / 2 : ℝ) * Real.log z * Real.log (1 - z) ^ 2 +
        (1 / 6 : ℝ) * Real.log (1 - z) ^ 3 := by
  let g : ℝ → ℝ := fun t ↦
    polylog 3 t + polylog 3 (1 - t) + polylog 3 (-t / (1 - t)) -
      polylog 2 1 * Real.log (1 - t) +
      (1 / 2 : ℝ) * Real.log t * Real.log (1 - t) ^ 2 -
      (1 / 6 : ℝ) * Real.log (1 - t) ^ 3
  have hli3 : ContinuousOn (polylog 3) (Icc (-1) 1) := continuousOn_polylog_of_two_le (by omega)
  have hcont : ContinuousOn g (Ioc 0 (1 / 2)) := by
    have hsub : ContinuousOn (fun t : ℝ ↦ 1 - t) (Ioc 0 (1 / 2)) :=
      continuousOn_const.sub continuousOn_id
    have hfrac : ContinuousOn (fun t : ℝ ↦ -t / (1 - t)) (Ioc 0 (1 / 2)) :=
      continuousOn_neg.div hsub fun t ht ↦ by linarith [ht.2]
    have h1 : ContinuousOn (polylog 3) (Ioc 0 (1 / 2)) :=
      hli3.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : ContinuousOn (fun t : ℝ ↦ polylog 3 (1 - t)) (Ioc 0 (1 / 2)) :=
      hli3.comp hsub fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h3 : ContinuousOn (fun t : ℝ ↦ polylog 3 (-t / (1 - t))) (Ioc 0 (1 / 2)) :=
      hli3.comp hfrac fun t ht ↦ neg_div_one_sub_mem_Icc ht.2
    have hlog1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Ioc 0 (1 / 2)) :=
      hsub.log fun t ht ↦ by linarith [ht.2]
    have hlog0 : ContinuousOn Real.log (Ioc 0 (1 / 2)) :=
      continuousOn_id.log fun t ht ↦ ne_of_gt ht.1
    exact ((((h1.add h2).add h3).sub (continuousOn_const.mul hlog1)).add
      ((continuousOn_const.mul hlog0).mul (hlog1.pow 2))).sub
      (continuousOn_const.mul (hlog1.pow 3))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt g 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1t_abs : |1 - t| < 1 := abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hu_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) h1t.ne'
    have hu_abs : |-t / (1 - t)| < 1 := abs_neg_div_one_sub_lt_one ht.2
    have h1 : HasDerivAt (polylog 3) (polylog 2 t / t) t :=
      hasDerivAt_polylog_three ht0 ht_abs
    have h2 : HasDerivAt (fun u : ℝ ↦ polylog 3 (1 - u))
        ((polylog 2 (1 - t) / (1 - t)) * (-1)) t :=
      HasDerivAt.comp (h₂ := polylog 3) t (hasDerivAt_polylog_three h1t.ne' h1t_abs)
        ((hasDerivAt_id t).const_sub (1 : ℝ))
    have h3 : HasDerivAt (fun u : ℝ ↦ polylog 3 (-u / (1 - u)))
        ((polylog 2 (-t / (1 - t)) / (-t / (1 - t))) * (-1 / (1 - t) ^ 2)) t :=
      HasDerivAt.comp (h₂ := polylog 3) t (hasDerivAt_polylog_three hu_ne hu_abs)
        (hasDerivAt_neg_div_one_sub h1t.ne')
    have hlog1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t.ne'
    have h4 : HasDerivAt (fun u : ℝ ↦ polylog 2 1 * Real.log (1 - u))
        (polylog 2 1 * (-1 / (1 - t))) t :=
      hlog1.const_mul (polylog 2 1)
    have h5 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log u * Real.log (1 - u) ^ 2)
        (((1 / 2 : ℝ) * t⁻¹) * Real.log (1 - t) ^ 2 +
          ((1 / 2 : ℝ) * Real.log t) * (2 * Real.log (1 - t) ^ 1 * (-1 / (1 - t)))) t :=
      ((Real.hasDerivAt_log ht0).const_mul (1 / 2 : ℝ)).mul (hlog1.pow 2)
    have h6 : HasDerivAt (fun u : ℝ ↦ (1 / 6 : ℝ) * Real.log (1 - u) ^ 3)
        ((1 / 6 : ℝ) * (3 * Real.log (1 - t) ^ 2 * (-1 / (1 - t)))) t :=
      (hlog1.pow 3).const_mul (1 / 6 : ℝ)
    refine (((((h1.add h2).add h3).sub h4).add h5).sub h6).congr_deriv ?_
    have hlanden := polylog_two_landen (z := t) (by linarith [ht.1]) ht.2.le
    have heuler := polylog_two_add_polylog_two_one_sub ht.1 (by linarith [ht.2])
    rw [← polylog_two_one] at heuler
    have hli2_u : polylog 2 (-t / (1 - t)) =
        -(1 / 2 : ℝ) * Real.log (1 - t) ^ 2 - polylog 2 t := by linarith
    have hli2_1t : polylog 2 (1 - t) =
        polylog 2 1 - Real.log t * Real.log (1 - t) - polylog 2 t := by linarith
    rw [hli2_u, hli2_1t, pow_one]
    field_simp [ht0, h1t.ne']
    ring
  have hconst : ∀ t ∈ Ioo (0 : ℝ) z, g t = g z := fun t ht ↦ by
    have hsub : Icc t z ⊆ Ioc 0 (1 / 2) := fun u hu ↦ ⟨lt_of_lt_of_le ht.1 hu.1, hu.2.trans hz1⟩
    exact (eq_of_continuousOn_Icc_hasDerivAt_zero ht.2 (hcont.mono hsub) fun u hu ↦
      hderiv u ⟨lt_trans ht.1 hu.1, lt_of_lt_of_le hu.2 hz1⟩).symm
  have hlim_const : Tendsto g (𝓝[>] 0) (𝓝 (g z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hz0] with t ht
    exact (hconst t ht).symm
  have hlim1 : Tendsto (polylog 3) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 3) 0 :=
      hli3.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [ContinuousAt, polylog_zero_right] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ ↦ polylog 3 (1 - t)) (𝓝[>] 0) (𝓝 (polylog 3 1)) := by
    have h1 : ContinuousWithinAt (polylog 3) (Icc (-1) 1) 1 := hli3 1 ⟨by norm_num, le_rfl⟩
    have hmap : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝[Icc (-1) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 :=
          (continuous_const.sub continuous_id).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact h1.tendsto.comp hmap
  have hlim3 : Tendsto (fun t : ℝ ↦ polylog 3 (-t / (1 - t))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 3) 0 :=
      hli3.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [ContinuousAt, polylog_zero_right] at h0
    have hmap : Tendsto (fun t : ℝ ↦ -t / (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ -t / (1 - t)) 0 :=
        continuousAt_neg.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact h0.comp hmap
  have hlim_log : Tendsto (fun t : ℝ ↦ Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) 0 :=
      ((continuous_const.sub continuous_id).continuousAt).log (by norm_num)
    simpa [sub_zero, Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim5 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * Real.log (1 - t) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_log_mul_log_one_sub_sq_nhdsGT_zero.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun t ↦ ?_
    ring
  have hlim_sum : Tendsto g (𝓝[>] 0) (𝓝 (polylog 3 1)) := by
    have h4 := hlim_log.const_mul (polylog 2 1)
    have h6 := (hlim_log.pow 3).const_mul (1 / 6 : ℝ)
    simpa only [zero_add, add_zero, sub_zero, mul_zero, zero_pow (by norm_num : 3 ≠ 0)] using
      ((((hlim1.add hlim2).add hlim3).sub h4).add hlim5).sub h6
  have hgz : g z = polylog 3 1 := tendsto_nhds_unique hlim_const hlim_sum
  dsimp only [g] at hgz
  linarith

/-- Exact evaluation of the real trilogarithm at $1/2$:
$\mathrm{Li}_3(1/2) = \frac{7}{8}\mathrm{Li}_3(1) - \frac{1}{2}\mathrm{Li}_2(1)\log 2 +
\frac{1}{6}(\log 2)^3$. -/
theorem polylog_three_one_half :
    polylog 3 (1 / 2) =
      (7 / 8 : ℝ) * polylog 3 1 - (1 / 2 : ℝ) * polylog 2 1 * Real.log 2 +
        (1 / 6 : ℝ) * Real.log 2 ^ 3 := by
  have h := polylog_three_landen (z := (1 / 2 : ℝ)) (by norm_num) le_rfl
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : -(1 / 2 : ℝ) / ((1 : ℝ) - 1 / 2) = -1 := by norm_num
  rw [h2, h1, polylog_three_neg_one, one_div, Real.log_inv] at h
  linarith

end LandenIdentities

/-! ### Real Bose--Einstein Polylogarithm Bridge and Negative-Axis Inversion Formulas -/

section BoseEinsteinIdentities

private lemma ofReal_notMem_Ici_one {x : ℝ} (hx : x < 1) :
    (x : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rintro ⟨r, hr, h⟩
  have hrx : r = x := Complex.ofReal_injective h
  linarith [Set.mem_Ici.mp hr]

/-- On the open unit interval $(-1, 1)$, the real Bose--Einstein integral at positive integer
weight $k \ge 1$ agrees with the real polylogarithm `MultipleZeta.polylog`. -/
theorem boseEinsteinIntegral_nat_eq_polylog {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    Real.boseEinsteinIntegral (k : ℝ) x = polylog k x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hx1 : x < 1 := (abs_lt.mp hx).2
  have hnorm : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hre : 0 < (((k : ℝ) : ℂ)).re := by simpa using hk_pos
  have h1 : Complex.boseEinsteinIntegral ((k : ℝ) : ℂ) (x : ℂ) =
      (Real.boseEinsteinIntegral (k : ℝ) x : ℂ) :=
    Complex.boseEinsteinIntegral_ofReal hk_pos hx1
  have h2 : Complex.polylog ((k : ℝ) : ℂ) (x : ℂ) =
      Complex.boseEinsteinIntegral ((k : ℝ) : ℂ) (x : ℂ) :=
    Complex.polylog_eq_boseEinsteinIntegral hre hnorm
  have h3 : Complex.polylog ((k : ℝ) : ℂ) (x : ℂ) = (polylog k x : ℂ) := by
    rw [Complex.polylog_def, polylog_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.cpow_natCast]
  exact Complex.ofReal_injective (h1.symm.trans (h2.symm.trans h3))

/-- For every integer $k \ge 2$ and real $x \in (-\infty, 1) \setminus \{0\}$, the real
Bose--Einstein integral $\mathrm{Li}_k^{\mathrm{BE}}$ is differentiable at $x$ with derivative
$\mathrm{Li}_{k - 1}^{\mathrm{BE}}(x) / x$. -/
theorem hasDerivAt_boseEinsteinIntegral_nat {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : x < 1) :
    HasDerivAt (Real.boseEinsteinIntegral (k : ℝ))
      (Real.boseEinsteinIntegral ((k - 1 : ℕ) : ℝ) x / x) x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hre : 0 < (((k : ℝ) : ℂ)).re := by simpa using hk_pos
  have hz_notMem : (x : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := ofReal_notMem_Ici_one hx1
  have hc_deriv := Complex.hasDerivAt_boseEinsteinIntegral hre hz_notMem
  have hc_int := Complex.integrableOn_boseEinsteinDerivKernel hre hz_notMem
  have hker_ofReal : ∀ t ∈ Set.Ioi (0 : ℝ),
      ((t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2 : ℝ) : ℂ) =
        (t : ℂ) ^ (((k : ℝ) : ℂ) - 1) * Complex.exp (t : ℂ) /
          (Complex.exp (t : ℂ) - (x : ℂ)) ^ 2 := by
    intro t _
    have hexp : (((k : ℝ) : ℂ) - 1) = ((k - 1 : ℕ) : ℂ) := by
      have : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, this, Complex.ofReal_natCast]
    rw [hexp, Complex.cpow_natCast]
    push_cast
    rfl
  have hreal_int : IntegrableOn (fun t : ℝ ↦ t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    have hre_int : IntegrableOn
        (fun t : ℝ ↦
          ((t : ℂ) ^ (((k : ℝ) : ℂ) - 1) * Complex.exp (t : ℂ) /
            (Complex.exp (t : ℂ) - (x : ℂ)) ^ 2).re)
        (Set.Ioi (0 : ℝ)) :=
      Complex.reCLM.integrable_comp hc_int
    refine hre_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← hker_ofReal t ht, Complex.ofReal_re]
  have hre_deriv :
      HasDerivAt (fun y : ℝ ↦ (Complex.boseEinsteinIntegral ((k : ℝ) : ℂ) (y : ℂ)).re)
        ((Real.Gamma (k : ℝ))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2) x := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc_deriv.comp_ofReal
    refine h1.congr_deriv ?_
    have hcomm := Complex.ofRealCLM.integral_comp_comm hreal_int
    simp only [Complex.ofRealCLM_apply] at hcomm
    have hint_eq : (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (((k : ℝ) : ℂ) - 1) * Complex.exp (t : ℂ) /
          (Complex.exp (t : ℂ) - (x : ℂ)) ^ 2) =
        ((∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2 : ℝ) : ℂ) := by
      rw [← hcomm]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hker_ofReal t ht).symm
    dsimp only [Complex.reCLM_apply]
    rw [hint_eq, Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hcongr_nhds :
      Real.boseEinsteinIntegral (k : ℝ) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (Complex.boseEinsteinIntegral ((k : ℝ) : ℂ) (y : ℂ)).re := by
    filter_upwards [Iio_mem_nhds hx1] with y hy
    rw [Complex.boseEinsteinIntegral_ofReal hk_pos hy, Complex.ofReal_re]
  have hderiv_be :
      HasDerivAt (Real.boseEinsteinIntegral (k : ℝ))
        ((Real.Gamma (k : ℝ))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2) x :=
    hre_deriv.congr_of_eventuallyEq hcongr_nhds
  refine hderiv_be.congr_deriv ?_
  let F : ℝ → ℝ := fun t ↦ -(t ^ (k - 1)) / (Real.exp t - x)
  let G : ℝ → ℝ := fun t ↦
    t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2 -
      ((k - 1 : ℕ) : ℝ) * t ^ (k - 2) / (Real.exp t - x)
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (G t) t := by
    intro t ht
    have hden_pos : 0 < Real.exp t - x := by linarith [Real.one_le_exp (Set.mem_Ici.mp ht)]
    have hnum : HasDerivAt (fun u : ℝ ↦ -(u ^ (k - 1))) (-(((k - 1 : ℕ) : ℝ) * t ^ (k - 2))) t := by
      have hp := (hasDerivAt_pow (k - 1) t).neg
      have hsub : k - 1 - 1 = k - 2 := by omega
      rwa [hsub] at hp
    have hden : HasDerivAt (fun u : ℝ ↦ Real.exp u - x) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const x
    refine (hnum.div hden hden_pos.ne').congr_deriv ?_
    dsimp only [G]
    field_simp [hden_pos.ne']
    ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ 2 * (t ^ (k - 1) * Real.exp (-t))) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k - 1)).const_mul 2
    refine squeeze_zero_norm' ?_ hpow
    have hM : ∀ᶠ t : ℝ in atTop, 2 * |x| ≤ Real.exp t ∧ 0 ≤ t :=
      (Real.tendsto_exp_atTop.eventually_ge_atTop (2 * |x|)).and (eventually_ge_atTop 0)
    filter_upwards [hM] with t ⟨hexp, ht0⟩
    have hlow : (1 / 2 : ℝ) * Real.exp t ≤ Real.exp t - x := by
      linarith [le_abs_self x, neg_abs_le x]
    have hden_pos : 0 < Real.exp t - x := by linarith [Real.exp_pos t]
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (pow_nonneg ht0 _),
      abs_of_pos hden_pos]
    calc
      t ^ (k - 1) / (Real.exp t - x)
          ≤ t ^ (k - 1) / ((1 / 2 : ℝ) * Real.exp t) :=
            div_le_div_of_nonneg_left (pow_nonneg ht0 _) (by positivity) hlow
      _ = 2 * (t ^ (k - 1) * Real.exp (-t)) := by
            rw [Real.exp_neg]
            field_simp [(Real.exp_pos t).ne']
  have hbe_int := Real.integrableOn_boseEinsteinKernel hk1_pos hx1
  have hker2_eq : EqOn (fun t : ℝ ↦ ((k - 1 : ℕ) : ℝ) * t ^ (k - 2) / (Real.exp t - x))
      (fun t : ℝ ↦ (((k - 1 : ℕ) : ℝ) / x) *
        (t ^ (((k - 1 : ℕ) : ℝ) - 1) * x / (Real.exp t - x))) (Set.Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    have hnat : (k - 2) + 1 = k - 1 := by omega
    have hexp : (((k - 1 : ℕ) : ℝ) - 1) = ((k - 2 : ℕ) : ℝ) := by
      have hcast : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hexp, Real.rpow_natCast]
    field_simp [hx0]
  have hterm2_int : IntegrableOn
      (fun t : ℝ ↦ ((k - 1 : ℕ) : ℝ) * t ^ (k - 2) / (Real.exp t - x)) (Set.Ioi (0 : ℝ)) := by
    have hscaled : IntegrableOn
        (fun t : ℝ ↦ (((k - 1 : ℕ) : ℝ) / x) *
          (t ^ (((k - 1 : ℕ) : ℝ) - 1) * x / (Real.exp t - x))) (Set.Ioi (0 : ℝ)) :=
      hbe_int.const_mul (((k - 1 : ℕ) : ℝ) / x)
    exact hscaled.congr_fun (fun _ ht ↦ (hker2_eq ht).symm) measurableSet_Ioi
  have hG_int : IntegrableOn G (Set.Ioi (0 : ℝ)) := hreal_int.sub hterm2_int
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hG_int hF_tendsto
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_pow (by omega : k - 1 ≠ 0), neg_zero, zero_div]
  rw [hF0, sub_zero] at hFTC
  have hint_ibp :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2 =
        (((k - 1 : ℕ) : ℝ) / x) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (((k - 1 : ℕ) : ℝ) - 1) * x / (Real.exp t - x) := by
    have hsub : (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) * Real.exp t / (Real.exp t - x) ^ 2) -
        (∫ t in Set.Ioi (0 : ℝ), ((k - 1 : ℕ) : ℝ) * t ^ (k - 2) / (Real.exp t - x)) = 0 := by
      rw [← integral_sub hreal_int hterm2_int]
      exact hFTC
    rw [sub_eq_zero.mp hsub, setIntegral_congr_fun measurableSet_Ioi hker2_eq, integral_const_mul]
  have hGamma : Real.Gamma (k : ℝ) = ((k - 1 : ℕ) : ℝ) * Real.Gamma ((k - 1 : ℕ) : ℝ) := by
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    rw [hk_eq, Real.Gamma_add_one hk1_pos.ne']
  rw [hint_ibp, hGamma, Real.boseEinsteinIntegral_def]
  have hΓ_ne : Real.Gamma ((k - 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk1_pos).ne'
  field_simp [hk1_pos.ne', hΓ_ne, hx0]

private lemma boseEinsteinIntegral_nat_neg_one {k : ℕ} (hk : 2 ≤ k) :
    Real.boseEinsteinIntegral (k : ℝ) (-1) = polylog k (-1) := by
  have hcont_be : ContinuousAt (Real.boseEinsteinIntegral (k : ℝ)) (-1) :=
    (hasDerivAt_boseEinsteinIntegral_nat hk (by norm_num) (by norm_num)).continuousAt
  have hlim_be : Tendsto (Real.boseEinsteinIntegral (k : ℝ)) (𝓝[>] (-1))
      (𝓝 (Real.boseEinsteinIntegral (k : ℝ) (-1))) :=
    hcont_be.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_li : Tendsto (polylog k) (𝓝[>] (-1)) (𝓝 (polylog k (-1))) := by
    have h1 : ContinuousWithinAt (polylog k) (Icc (-1) 1) (-1) :=
      continuousOn_polylog_of_two_le hk (-1) ⟨le_rfl, by norm_num⟩
    refine h1.tendsto.mono_left ?_
    exact nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
      ⟨Iio 1, isOpen_Iio, by norm_num, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩)
  have heq : Real.boseEinsteinIntegral (k : ℝ) =ᶠ[𝓝[>] (-1)] polylog k := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
    exact boseEinsteinIntegral_nat_eq_polylog (by omega) (abs_lt.mpr hx)
  exact tendsto_nhds_unique (hlim_be.congr' heq) hlim_li

private lemma hasDerivAt_boseEinsteinIntegral_nat_neg {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.boseEinsteinIntegral (k : ℝ) (-u))
      (Real.boseEinsteinIntegral ((k - 1 : ℕ) : ℝ) (-t) / t) t := by
  have hd := hasDerivAt_boseEinsteinIntegral_nat hk (neg_ne_zero.mpr ht.ne') (by linarith)
  refine (HasDerivAt.comp (h₂ := Real.boseEinsteinIntegral (k : ℝ)) t hd
    (hasDerivAt_id t).neg).congr_deriv ?_
  field_simp [ht.ne']

private lemma hasDerivAt_boseEinsteinIntegral_nat_neg_inv {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.boseEinsteinIntegral (k : ℝ) (-u⁻¹))
      (-Real.boseEinsteinIntegral ((k - 1 : ℕ) : ℝ) (-t⁻¹) / t) t := by
  have hd := hasDerivAt_boseEinsteinIntegral_nat hk (neg_ne_zero.mpr (inv_ne_zero ht.ne'))
    (by linarith [inv_pos.mpr ht])
  refine (HasDerivAt.comp (h₂ := Real.boseEinsteinIntegral (k : ℝ)) t hd
    (hasDerivAt_inv ht.ne').neg).congr_deriv ?_
  field_simp [ht.ne']

/-- Negative-axis inversion formula for the weight-$2$ real Bose--Einstein polylogarithm:
for every $x > 0$,
$\mathrm{Li}_2^{\mathrm{BE}}(-x) + \mathrm{Li}_2^{\mathrm{BE}}(-x^{-1}) =
-\frac{\pi^2}{6} - \frac{1}{2}(\log x)^2$. -/
theorem boseEinsteinIntegral_two_neg_add_inv {x : ℝ} (hx : 0 < x) :
    Real.boseEinsteinIntegral 2 (-x) + Real.boseEinsteinIntegral 2 (-x⁻¹) =
      -(Real.pi ^ 2 / 6) - (1 / 2 : ℝ) * Real.log x ^ 2 := by
  let h : ℝ → ℝ := fun t ↦
    Real.boseEinsteinIntegral 2 (-t) + Real.boseEinsteinIntegral 2 (-t⁻¹) +
      (1 / 2 : ℝ) * Real.log t ^ 2
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h 0 t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.boseEinsteinIntegral 2 (-u))
        (Real.boseEinsteinIntegral 1 (-t) / t) t := by
      simpa using hasDerivAt_boseEinsteinIntegral_nat_neg (k := 2) le_rfl ht0
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.boseEinsteinIntegral 2 (-u⁻¹))
        (-Real.boseEinsteinIntegral 1 (-t⁻¹) / t) t := by
      simpa using hasDerivAt_boseEinsteinIntegral_nat_neg_inv (k := 2) le_rfl ht0
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log u ^ 2)
        ((1 / 2 : ℝ) * (2 * Real.log t ^ 1 * t⁻¹)) t :=
      ((Real.hasDerivAt_log ht0.ne').pow 2).const_mul (1 / 2 : ℝ)
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [Real.boseEinsteinIntegral_one_eq_neg_log (by linarith),
      Real.boseEinsteinIntegral_one_eq_neg_log (by linarith [inv_pos.mpr ht0]), pow_one]
    have hlog_inv : Real.log (1 - -t⁻¹) = Real.log (1 + t) - Real.log t := by
      have harg : 1 - -t⁻¹ = (1 + t) / t := by field_simp [ht0.ne']; ring
      rw [harg, Real.log_div (by linarith) ht0.ne']
    have harg1 : 1 - -t = 1 + t := by ring
    rw [harg1, hlog_inv]
    field_simp [ht0.ne']
    ring
  have hconst : h x = h 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) hx zero_lt_one
  have h1_val : h 1 = -(Real.pi ^ 2 / 6) := by
    dsimp only [h]
    rw [inv_one, Real.log_one]
    have hneg1 : Real.boseEinsteinIntegral 2 (-1) = -(Real.pi ^ 2 / 12) := by
      have hb := boseEinsteinIntegral_nat_neg_one (k := 2) le_rfl
      simpa [polylog_two_neg_one] using hb
    rw [hneg1]
    ring
  rw [h1_val] at hconst
  dsimp only [h] at hconst
  linarith

/-- Negative-axis inversion formula for the weight-$3$ real Bose--Einstein polylogarithm:
for every $x > 0$,
$\mathrm{Li}_3^{\mathrm{BE}}(-x) - \mathrm{Li}_3^{\mathrm{BE}}(-x^{-1}) =
-\frac{\pi^2}{6}\log x - \frac{1}{6}(\log x)^3$. -/
theorem boseEinsteinIntegral_three_neg_sub_inv {x : ℝ} (hx : 0 < x) :
    Real.boseEinsteinIntegral 3 (-x) - Real.boseEinsteinIntegral 3 (-x⁻¹) =
      -(Real.pi ^ 2 / 6) * Real.log x - (1 / 6 : ℝ) * Real.log x ^ 3 := by
  let h : ℝ → ℝ := fun t ↦
    Real.boseEinsteinIntegral 3 (-t) - Real.boseEinsteinIntegral 3 (-t⁻¹) +
      (Real.pi ^ 2 / 6) * Real.log t + (1 / 6 : ℝ) * Real.log t ^ 3
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h 0 t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.boseEinsteinIntegral 3 (-u))
        (Real.boseEinsteinIntegral 2 (-t) / t) t := by
      simpa using hasDerivAt_boseEinsteinIntegral_nat_neg (k := 3) (by omega) ht0
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.boseEinsteinIntegral 3 (-u⁻¹))
        (-Real.boseEinsteinIntegral 2 (-t⁻¹) / t) t := by
      simpa using hasDerivAt_boseEinsteinIntegral_nat_neg_inv (k := 3) (by omega) ht0
    have h3 : HasDerivAt (fun u : ℝ ↦ (Real.pi ^ 2 / 6) * Real.log u)
        ((Real.pi ^ 2 / 6) * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul (Real.pi ^ 2 / 6)
    have h4 : HasDerivAt (fun u : ℝ ↦ (1 / 6 : ℝ) * Real.log u ^ 3)
        ((1 / 6 : ℝ) * (3 * Real.log t ^ 2 * t⁻¹)) t :=
      ((Real.hasDerivAt_log ht0.ne').pow 3).const_mul (1 / 6 : ℝ)
    refine (((h1.sub h2).add h3).add h4).congr_deriv ?_
    have hinv2 := boseEinsteinIntegral_two_neg_add_inv ht0
    have hsub : Real.boseEinsteinIntegral 2 (-t⁻¹) =
        -(Real.pi ^ 2 / 6) - (1 / 2 : ℝ) * Real.log t ^ 2 - Real.boseEinsteinIntegral 2 (-t) := by
      linarith
    rw [hsub]
    field_simp [ht0.ne']
    ring
  have hconst : h x = h 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) hx zero_lt_one
  have h1_val : h 1 = 0 := by simp [h]
  rw [h1_val] at hconst
  dsimp only [h] at hconst
  linarith

/-- Exact negative-axis evaluation of the weight-$3$ real Bose--Einstein polylogarithm at $-3$:
$\mathrm{Li}_3^{\mathrm{BE}}(-3) = \mathrm{Li}_3(-1/3) - \frac{1}{6}\pi^2 \log 3 -
\frac{1}{6}(\log 3)^3$. -/
theorem boseEinsteinIntegral_three_neg_three :
    Real.boseEinsteinIntegral 3 (-3) =
      polylog 3 (-(1 / 3)) - (1 / 6 : ℝ) * Real.pi ^ 2 * Real.log 3 -
        (1 / 6 : ℝ) * Real.log 3 ^ 3 := by
  have h := boseEinsteinIntegral_three_neg_sub_inv (x := (3 : ℝ)) (by norm_num)
  have hbridge : Real.boseEinsteinIntegral 3 (-(3 : ℝ)⁻¹) = polylog 3 (-(1 / 3)) := by
    have hb := boseEinsteinIntegral_nat_eq_polylog (k := 3) (by omega) (x := -(1 / 3 : ℝ))
      (by norm_num)
    simpa [one_div] using hb
  rw [hbridge] at h
  linarith

end BoseEinsteinIdentities

end MultipleZeta
