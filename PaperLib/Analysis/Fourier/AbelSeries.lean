module

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Eulerian Generating Functions on the Unit Disk and Abel-Regularized Tail-Moment Inversion

Analytic theory of the Eulerian power series $\sum_{k=0}^\infty k^p z^k$ on the open unit disk
$\|z\| < 1$, its closed-form rational representation via `Polynomial.hirzebruchEulerianPoly`,
and its application to Fourier / Abel-regularized tail-moment inversion for $\mathbb{N}$-valued
random variables.

1. **Open-disk convergence and rational Eulerian kernels**: for $p \in \mathbb{N}$ and $\|z\| < 1$,
   the series $\sum_{k=0}^\infty k^p z^k$ converges absolutely. For $p = 0$ the positive-index sum
   ($k \ge 1$) equals `eulerianPosKernel 0 z = z / (1 - z)` (and the full sum including $k = 0$ is
   $(1 - z)^{-1}$); for $p \ge 1$ it equals
   `eulerianPosKernel p z = z * p_p(z) / (1 - z)^(p + 1)` where $p_p$ is
   `Polynomial.hirzebruchEulerianPoly ℂ p`. Subtracting the finite prefix $\sum_{k=1}^{q} k^p z^k$
   yields `eulerianTailKernel p q z` for $\sum_{k > q} k^p z^k$.
2. **Abel-regularized tail-moment inversion**: for any finite measure $\mu$ on $\Omega$, an
   a.e.-measurable random variable $X \colon \Omega \to \mathbb{N}$ with characteristic function
   $\varphi(u) = \int_\Omega e^{i u X(\omega)}\,\mathrm{d}\mu(\omega)$, and any radius
   $r \in [0, 1)$,
   $$
     \frac{1}{2\pi} \int_{-\pi}^{\pi}
       \mathrm{Re}\!\left(\varphi(u)\,\mathrm{eulerianTailKernel}_{p, q}(r e^{-iu})\right)
       \mathrm{d}u
     = \int_\Omega \mathbf{1}_{\{X > q\}}\, X(\omega)^p\, r^{X(\omega)}\,\mathrm{d}\mu(\omega).
   $$
   When moreover $X^p \in L^1(\mu)$, taking $r \uparrow 1^-$ recovers the exact $p$-th tail
   moment $\int_\Omega \mathbf{1}_{\{X > q\}} X(\omega)^p\,\mathrm{d}\mu(\omega)$.
3. **Failure of unregularized $r = 1$ boundary evaluation**: on the punctured unit circle
   $\|w\| = 1$, $w \neq 1$, one has $\mathrm{Re}(w / (1 - w)) = -1/2$. Thus for $p = 0$, $q = 0$,
   and $X \equiv 0$ under any probability measure, the tail moment is $0$ whereas evaluating the
   unregularized kernel at $r = 1$ inside the Fourier integral yields $-1/2 \neq 0$.

## Main declarations

* `Fourier.eulerianPosKernel`, `Fourier.eulerianTailKernel`: closed-form rational Eulerian
  generating kernels for positive-index and tail-truncated moments.
* `Fourier.summable_natCast_pow_mul_pow`, `Fourier.summable_norm_natCast_pow_mul_pow`:
  absolute convergence of $\sum k^p z^k$ on $\|z\| < 1$.
* `Fourier.tsum_natCast_pow_mul_pow_zero`, `Fourier.tsum_natCast_pow_mul_pow_of_pos`,
  `Fourier.tsum_natCast_pow_mul_pow`, `Fourier.tsum_ite_pos_natCast_pow_mul_pow`,
  `Fourier.tsum_ite_gt_natCast_pow_mul_pow`, `Fourier.hasSum_ite_gt_natCast_pow_mul_pow`:
  exact rational sums on $\|z\| < 1$.
* `Fourier.integral_charFun_mul_eulerianTailKernel`,
  `Fourier.integral_measureCharFun_mul_eulerianTailKernel`: exact Abel-damped finite-radius
  tail-moment identity for $r \in [0, 1)$.
* `Fourier.tendsto_integral_ite_gt_pow_mul_pow`,
  `Fourier.tendsto_integral_charFun_mul_eulerianTailKernel`: Abel-limit theorem as $r \uparrow 1^-$
  under $X^p \in L^1(\mu)$.
* `Fourier.re_div_one_sub_of_norm_eq_one`, `Fourier.re_exp_neg_I_mul_div_one_sub`,
  `Fourier.integral_re_exp_neg_I_mul_div_one_sub`,
  `Fourier.unregularized_eulerianTailKernel_ne_tailMoment`,
  `Fourier.witness_dirac_zero_unregularized_ne`: boundary real-part identity and counterexamples
  showing that setting $r = 1$ inside the integral fails.

## References

* José Da Fonseca, Yajun Shi, Wenjun Zhang, *Risk measures for infinite-server queues driven by
  a Cox-BESQ process*, arXiv:2610.36473 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Interval

namespace Fourier

/-! ### 1. Closed-Form Rational Eulerian Kernels and Open-Disk Convergence -/

section EulerianKernels

/-- Closed-form rational Eulerian generating kernel for the positive-index series
$\sum_{k = 1}^\infty k^p z^k$: equal to $z / (1 - z)$ when $p = 0$ and
$z \cdot p_p(z) / (1 - z)^{p + 1}$ when $p \ge 1$, where $p_p$ is
`Polynomial.hirzebruchEulerianPoly ℂ p`. -/
def eulerianPosKernel (p : ℕ) (z : ℂ) : ℂ :=
  if p = 0 then z / (1 - z)
  else z * (Polynomial.hirzebruchEulerianPoly ℂ p).eval z / (1 - z) ^ (p + 1)

/-- Definitional formula for `Fourier.eulerianPosKernel`. -/
theorem eulerianPosKernel_def (p : ℕ) (z : ℂ) :
    eulerianPosKernel p z =
      if p = 0 then z / (1 - z)
      else z * (Polynomial.hirzebruchEulerianPoly ℂ p).eval z / (1 - z) ^ (p + 1) :=
  rfl

/-- At `p = 0`, `eulerianPosKernel 0 z = z / (1 - z)`. -/
@[simp, grind =]
theorem eulerianPosKernel_zero (z : ℂ) : eulerianPosKernel 0 z = z / (1 - z) := by
  simp [eulerianPosKernel]

/-- For `1 ≤ p`, `eulerianPosKernel p z = z * p_p(z) / (1 - z)^(p + 1)`. -/
theorem eulerianPosKernel_of_pos {p : ℕ} (hp : 1 ≤ p) (z : ℂ) :
    eulerianPosKernel p z =
      z * (Polynomial.hirzebruchEulerianPoly ℂ p).eval z / (1 - z) ^ (p + 1) := by
  rw [eulerianPosKernel_def, ite_eq_right (Nat.ne_of_gt hp)]

/-- At `p = 1`, `eulerianPosKernel 1 z = z / (1 - z)^2`. -/
@[simp, grind =]
theorem eulerianPosKernel_one (z : ℂ) : eulerianPosKernel 1 z = z / (1 - z) ^ 2 := by
  rw [eulerianPosKernel_of_pos le_rfl, Polynomial.hirzebruchEulerianPoly_one, Polynomial.eval_one,
    mul_one]

/-- Evaluating `eulerianPosKernel p` at `z = 0` gives `0`. -/
@[simp, grind =]
theorem eulerianPosKernel_at_zero (p : ℕ) : eulerianPosKernel p 0 = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [eulerianPosKernel_of_pos hp]; simp

/-- Continuity of `eulerianPosKernel p` away from `z = 1`. -/
theorem continuousOn_eulerianPosKernel (p : ℕ) :
    ContinuousOn (eulerianPosKernel p) {z : ℂ | z ≠ 1} := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [show eulerianPosKernel 0 = fun z ↦ z / (1 - z) by
      ext z; exact eulerianPosKernel_zero z]
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ hz ↦
      sub_ne_zero.mpr hz.symm
  · rw [show eulerianPosKernel p = fun z ↦
        z * (Polynomial.hirzebruchEulerianPoly ℂ p).eval z / (1 - z) ^ (p + 1) by
      ext z; exact eulerianPosKernel_of_pos hp z]
    refine (continuousOn_id.mul (Polynomial.hirzebruchEulerianPoly ℂ p).continuous.continuousOn).div
      ((continuousOn_const.sub continuousOn_id).pow _) fun _ hz ↦ ?_
    exact pow_ne_zero _ (sub_ne_zero.mpr hz.symm)

/-- Tail-truncated rational Eulerian kernel for $\sum_{k > q} k^p z^k$, obtained by subtracting
the finite prefix $\sum_{k = 1}^{q} k^p z^k$ from `eulerianPosKernel p z`. -/
def eulerianTailKernel (p q : ℕ) (z : ℂ) : ℂ :=
  eulerianPosKernel p z - ∑ k ∈ Finset.Icc 1 q, (k : ℂ) ^ p * z ^ k

/-- Definitional formula for `Fourier.eulerianTailKernel`. -/
theorem eulerianTailKernel_def (p q : ℕ) (z : ℂ) :
    eulerianTailKernel p q z =
      eulerianPosKernel p z - ∑ k ∈ Finset.Icc 1 q, (k : ℂ) ^ p * z ^ k :=
  rfl

/-- At `q = 0`, `eulerianTailKernel p 0 z = eulerianPosKernel p z`. -/
@[simp, grind =]
theorem eulerianTailKernel_zero_right (p : ℕ) (z : ℂ) :
    eulerianTailKernel p 0 z = eulerianPosKernel p z := by
  simp [eulerianTailKernel]

/-- At `p = 0` and `q = 0`, `eulerianTailKernel 0 0 z = z / (1 - z)`. -/
@[grind =]
theorem eulerianTailKernel_zero_zero (z : ℂ) : eulerianTailKernel 0 0 z = z / (1 - z) := by
  simp

/-- Step relation incrementing the tail cutoff `q` in `eulerianTailKernel`. -/
theorem eulerianTailKernel_succ_right (p q : ℕ) (z : ℂ) :
    eulerianTailKernel p (q + 1) z =
      eulerianTailKernel p q z - ((q + 1 : ℕ) : ℂ) ^ p * z ^ (q + 1) := by
  rw [eulerianTailKernel_def, eulerianTailKernel_def]
  have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm, sub_add_eq_sub_sub]

/-- Evaluating `eulerianTailKernel p q` at `z = 0` gives `0`. -/
@[simp, grind =]
theorem eulerianTailKernel_at_zero (p q : ℕ) : eulerianTailKernel p q 0 = 0 := by
  rw [eulerianTailKernel_def, eulerianPosKernel_at_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [zero_pow (Nat.ne_of_gt hk1), mul_zero]

/-- Continuity of `eulerianTailKernel p q` away from `z = 1`. -/
theorem continuousOn_eulerianTailKernel (p q : ℕ) :
    ContinuousOn (eulerianTailKernel p q) {z : ℂ | z ≠ 1} := by
  rw [show eulerianTailKernel p q = fun z ↦
      eulerianPosKernel p z - ∑ k ∈ Finset.Icc 1 q, (k : ℂ) ^ p * z ^ k by
    ext z; exact eulerianTailKernel_def p q z]
  refine (continuousOn_eulerianPosKernel p).sub ?_
  exact Continuous.continuousOn (by fun_prop)

end EulerianKernels

section OpenDiskSeries

/-- Summability of the Eulerian power series $\sum_{k=0}^\infty k^p z^k$ for any $p \in \mathbb{N}$
and $z \in \mathbb{C}$ with $\|z\| < 1$. -/
theorem summable_natCast_pow_mul_pow (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ (k : ℂ) ^ p * z ^ k :=
  summable_pow_mul_geometric_of_norm_lt_one p hz

/-- Absolute summability of $\sum_{k=0}^\infty k^p z^k$ for any $p \in \mathbb{N}$ and $\|z\| < 1$.
-/
theorem summable_norm_natCast_pow_mul_pow (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ ‖(k : ℂ) ^ p * z ^ k‖ := by
  have hnorm : (fun k : ℕ ↦ ‖(k : ℂ) ^ p * z ^ k‖) = fun k : ℕ ↦ (k : ℝ) ^ p * ‖z‖ ^ k := by
    ext k
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  rw [hnorm]
  exact summable_pow_mul_geometric_of_norm_lt_one p (by simpa using hz)

private lemma summable_norm_poly_coeff_mul_pow (q : Polynomial ℂ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖q.coeff n * z ^ n‖ := by
  refine summable_of_ne_finset_zero (s := Finset.range (q.natDegree + 1)) fun n hn ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hn), zero_mul,
    norm_zero]

private lemma tsum_poly_coeff_mul_pow_eq_eval (q : Polynomial ℂ) (z : ℂ) :
    (∑' n : ℕ, q.coeff n * z ^ n) = q.eval z := by
  rw [tsum_eq_sum (s := Finset.range (q.natDegree + 1))]
  · exact (Polynomial.eval_eq_sum_range (p := q) z).symm
  · intro n hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hn), zero_mul]

/-- Closed-form sum at $p = 0$ on $\|z\| < 1$: $\sum_{k=0}^\infty k^0 z^k = (1 - z)^{-1}$. -/
theorem tsum_natCast_pow_mul_pow_zero {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (k : ℂ) ^ 0 * z ^ k) = (1 - z)⁻¹ := by
  simp only [pow_zero, one_mul]
  exact tsum_geometric_of_norm_lt_one hz

/-- Closed-form Eulerian rational sum for $p \ge 1$ on $\|z\| < 1$:
$\sum_{k=0}^\infty k^p z^k = z \cdot p_p(z) / (1 - z)^{p + 1}$. -/
theorem tsum_natCast_pow_mul_pow_of_pos {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (k : ℂ) ^ p * z ^ k) = eulerianPosKernel p z := by
  let P : Polynomial ℂ := (1 - Polynomial.X) ^ (p + 1)
  let Q : PowerSeries ℂ := PowerSeries.mk fun k : ℕ ↦ (k : ℂ) ^ p
  let R : Polynomial ℂ := Polynomial.X * Polynomial.hirzebruchEulerianPoly ℂ p
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_poly_coeff_mul_pow P z)
    (show Summable fun k ↦ ‖PowerSeries.coeff k Q * z ^ k‖ by
      simpa [Q] using summable_norm_natCast_pow_mul_pow p hz)
  rw [tsum_poly_coeff_mul_pow_eq_eval P z, (show P.eval z = (1 - z) ^ (p + 1) by simp [P]),
    (show (∑' j : ℕ, PowerSeries.coeff j Q * z ^ j) = ∑' k : ℕ, (k : ℂ) ^ p * z ^ k by
      simp [Q])] at hprod
  have hanti :
      (∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, (P.coeff ij.1 * z ^ ij.1) *
          (PowerSeries.coeff ij.2 Q * z ^ ij.2)) = R.eval z := by
    rw [← tsum_poly_coeff_mul_pow_eq_eval R z]
    refine tsum_congr fun n ↦ ?_
    have hcoeff : R.coeff n =
        ∑ ij ∈ Finset.antidiagonal n, P.coeff ij.1 * PowerSeries.coeff ij.2 Q := by
      have hps := congr_arg (PowerSeries.coeff n) (PowerSeries.one_sub_X_pow_mul_sum_pow ℂ hp)
      rw [show (1 - PowerSeries.X : PowerSeries ℂ) ^ (p + 1) = (P : PowerSeries ℂ) by simp [P],
        show PowerSeries.X * (Polynomial.hirzebruchEulerianPoly ℂ p : PowerSeries ℂ) =
          (R : PowerSeries ℂ) by simp [R], Polynomial.coeff_coe] at hps
      rw [← hps, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun ij _ ↦ by rw [Polynomial.coeff_coe]
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    calc
      (P.coeff ij.1 * z ^ ij.1) * (PowerSeries.coeff ij.2 Q * z ^ ij.2)
        = P.coeff ij.1 * PowerSeries.coeff ij.2 Q * (z ^ ij.1 * z ^ ij.2) := by ring
      _ = P.coeff ij.1 * PowerSeries.coeff ij.2 Q * z ^ n := by
          rw [← pow_add, Finset.mem_antidiagonal.mp hij]
  have hne : (1 - z) ^ (p + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr fun h1 ↦ by rw [← h1] at hz; norm_num at hz)
  rw [eulerianPosKernel_of_pos hp]
  exact eq_div_of_mul_eq hne (by rw [mul_comm, hprod, hanti]; simp [R])

/-- Full closed-form evaluation of $\sum_{k=0}^\infty k^p z^k$ on $\|z\| < 1$ for all
$p \in \mathbb{N}$. -/
theorem tsum_natCast_pow_mul_pow (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (k : ℂ) ^ p * z ^ k) =
      if p = 0 then (1 - z)⁻¹ else eulerianPosKernel p z := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [ite_eq_left rfl, tsum_natCast_pow_mul_pow_zero hz]
  · rw [ite_eq_right (Nat.ne_of_gt hp), tsum_natCast_pow_mul_pow_of_pos hp hz]

private lemma summable_ite_natCast_pow_mul_pow {P : ℕ → Prop} [DecidablePred P] (p : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ if P k then (k : ℂ) ^ p * z ^ k else 0 := by
  refine .of_norm_bounded (summable_norm_natCast_pow_mul_pow p hz) fun k ↦ ?_
  split_ifs
  · exact le_rfl
  · simp only [norm_zero]; positivity

/-- Closed-form sum over positive indices $k \ge 1$ on $\|z\| < 1$:
$\sum_{k=1}^\infty k^p z^k = \mathrm{eulerianPosKernel}_p(z)$ uniformly for all $p \in \mathbb{N}$.
-/
theorem tsum_ite_pos_natCast_pow_mul_pow (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, if 0 < k then (k : ℂ) ^ p * z ^ k else 0) = eulerianPosKernel p z := by
  have hsplit := (summable_natCast_pow_mul_pow p hz).tsum_eq_zero_add
  have htail : (∑' k : ℕ, if 0 < k then (k : ℂ) ^ p * z ^ k else 0) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ p * z ^ (k + 1) := by
    rw [(summable_ite_natCast_pow_mul_pow (P := fun k ↦ 0 < k) p hz).tsum_eq_zero_add]; simp
  rw [htail]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; norm_num at hz
    have h0 := tsum_natCast_pow_mul_pow_zero hz
    rw [hsplit] at h0
    simp only [Nat.cast_zero, pow_zero, mul_one, one_mul] at h0
    have h1 : (∑' k : ℕ, z ^ (k + 1)) = (1 - z)⁻¹ - 1 := eq_sub_of_add_eq' (by simpa using h0)
    rw [eulerianPosKernel_zero]
    calc
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 0 * z ^ (k + 1)) = ∑' k : ℕ, z ^ (k + 1) := by simp
      _ = (1 - z)⁻¹ - 1 := h1
      _ = z / (1 - z) := by field_simp [hz_ne]; ring
  · have hp_full := tsum_natCast_pow_mul_pow_of_pos hp hz
    rw [hsplit, Nat.cast_zero, zero_pow (Nat.ne_of_gt hp), zero_mul, zero_add] at hp_full
    exact hp_full

/-- Tail-truncated Eulerian generating series on $\|z\| < 1$: for any cutoff $q \in \mathbb{N}$,
$\sum_{k > q} k^p z^k = \mathrm{eulerianTailKernel}_{p, q}(z)$. -/
theorem tsum_ite_gt_natCast_pow_mul_pow (p q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, if q < k then (k : ℂ) ^ p * z ^ k else 0) = eulerianTailKernel p q z := by
  have hgt_sum := summable_ite_natCast_pow_mul_pow (P := fun k ↦ q < k) p hz
  have hfin_sum : Summable fun k : ℕ ↦ if k ∈ Finset.Icc 1 q then (k : ℂ) ^ p * z ^ k else 0 :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 q) fun k hk ↦ by simp [hk]
  have hdecomp :
      (fun k : ℕ ↦ if 0 < k then (k : ℂ) ^ p * z ^ k else 0) =
        fun k : ℕ ↦ (if q < k then (k : ℂ) ^ p * z ^ k else 0) +
          (if k ∈ Finset.Icc 1 q then (k : ℂ) ^ p * z ^ k else 0) := by
    ext k; simp only [Finset.mem_Icc]
    by_cases hk0 : 0 < k <;> by_cases hkq : q < k
    · simp [hk0, hkq, show ¬(1 ≤ k ∧ k ≤ q) by omega]
    · simp [hk0, hkq, show 1 ≤ k ∧ k ≤ q by omega]
    · exfalso; omega
    · simp [hk0, hkq, show ¬(1 ≤ k ∧ k ≤ q) by omega]
  have hadd : (∑' k : ℕ, if 0 < k then (k : ℂ) ^ p * z ^ k else 0) =
      (∑' k : ℕ, if q < k then (k : ℂ) ^ p * z ^ k else 0) +
        ∑' k : ℕ, if k ∈ Finset.Icc 1 q then (k : ℂ) ^ p * z ^ k else 0 := by
    rw [hdecomp]; exact hgt_sum.tsum_add hfin_sum
  have hfin_eq : (∑' k : ℕ, if k ∈ Finset.Icc 1 q then (k : ℂ) ^ p * z ^ k else 0) =
      ∑ k ∈ Finset.Icc 1 q, (k : ℂ) ^ p * z ^ k := by
    rw [tsum_eq_sum (s := Finset.Icc 1 q)]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k hk; simp [hk]
  rw [tsum_ite_pos_natCast_pow_mul_pow p hz, hfin_eq] at hadd
  rw [eulerianTailKernel_def]
  exact eq_sub_of_add_eq hadd.symm

/-- `HasSum` version of `Fourier.tsum_ite_gt_natCast_pow_mul_pow` on $\|z\| < 1$. -/
theorem hasSum_ite_gt_natCast_pow_mul_pow (p q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ if q < k then (k : ℂ) ^ p * z ^ k else 0)
      (eulerianTailKernel p q z) := by
  have hgt_sum := summable_ite_natCast_pow_mul_pow (P := fun k ↦ q < k) p hz
  rw [← tsum_ite_gt_natCast_pow_mul_pow p q hz]
  exact hgt_sum.hasSum

end OpenDiskSeries

/-! ### 2. Discrete Fourier / Abel-Regularized Tail-Moment Inversion -/

section AbelInversion

private lemma norm_exp_neg_I_mul (u : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ))‖ = 1 := by
  rw [show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_radius_mul_exp_neg_I_mul {r : ℝ} (hr₀ : 0 ≤ r) (u : ℝ) :
    ‖(r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀, norm_exp_neg_I_mul, mul_one]

/-- Character orthogonality integral $\int_{-\pi}^{\pi} e^{i (n - k) u}\,\mathrm{d}u =
2\pi \mathbf{1}_{\{n = k\}}$ for $n, k \in \mathbb{N}$. -/
theorem integral_exp_I_sub_mul_u (n k : ℕ) :
    (∫ u in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * (u : ℂ))) =
      if n = k then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hnk
  · subst hnk
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast
    ring
  · have hnk_c : (n : ℂ) - (k : ℂ) ≠ 0 := by
      intro h
      exact hnk (Nat.cast_injective (sub_eq_zero.mp h))
    have hc : Complex.I * ((n : ℂ) - (k : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hnk_c
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    have hexp :
        Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * (-Real.pi : ℂ)) := by
      have hdiff :
          Complex.I * ((n : ℂ) - (k : ℂ)) * (Real.pi : ℂ) =
            Complex.I * ((n : ℂ) - (k : ℂ)) * (-Real.pi : ℂ) +
              (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hint' :
        (∫ u in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * (u : ℂ))) =
          (Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * (Real.pi : ℂ)) -
            Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * (-Real.pi : ℂ))) /
            (Complex.I * ((n : ℂ) - (k : ℂ))) := by
      simpa [mul_assoc] using hint
    rw [hint', hexp, sub_self, zero_div]

private lemma continuous_charFun_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X) :
    Continuous fun u : ℝ ↦ ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro u
    have hm : Measurable fun ω ↦ Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) :=
      ((measurable_const.mul measurable_const).mul (measurable_from_nat.comp hX)).cexp
    exact hm.aestronglyMeasurable
  · intro u
    filter_upwards with ω
    rw [show Complex.I * (u : ℂ) * (X ω : ℂ) = ((u * (X ω : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with ω
    fun_prop

private lemma norm_charFun_nat_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ) (u : ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ‖ ≤ μ.real Set.univ := by
  calc
    ‖∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ))‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ω, (1 : ℝ) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [show Complex.I * (u : ℂ) * (X ω : ℂ) = ((u * (X ω : ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    _ = μ.real Set.univ := by simp

private lemma summable_real_pow_mul_pow (p : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ p * r ^ k := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
  exact summable_pow_mul_geometric_of_norm_lt_one p hr_norm

private lemma integrable_ite_gt_pow_mul_pow_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X) (p q : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun ω ↦ if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) μ := by
  have hsum := summable_real_pow_mul_pow p hr₀ hr₁
  have hbound : ∀ ω : Ω,
      ‖if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0‖ ≤ ∑' k : ℕ, (k : ℝ) ^ p * r ^ k := by
    intro ω
    split_ifs with hq
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hsum.le_tsum (X ω) fun k _ ↦ by positivity
    · simpa using tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p)
        (pow_nonneg hr₀ k)
  refine Integrable.of_bound ?_ (∑' k : ℕ, (k : ℝ) ^ p * r ^ k) (ae_of_all _ hbound)
  have hmeas : Measurable fun ω ↦ if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0 :=
    Measurable.ite (hX measurableSet_Ioi)
      (((measurable_from_nat.comp hX).pow_const p).mul (measurable_const.pow hX))
      measurable_const
  exact hmeas.aestronglyMeasurable

/-- Integrability of the Abel-damped tail moment `(X ω)^p * r^(X ω)` on `[0, 1)` for any
a.e.-measurable `ℕ`-valued random variable on a finite measure space. -/
theorem integrable_ite_gt_pow_mul_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) (p q : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun ω ↦ if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) μ := by
  refine (integrable_ite_gt_pow_mul_pow_of_measurable hX.measurable_mk p q hr₀ hr₁).congr ?_
  filter_upwards [hX.ae_eq_mk] with ω hω
  simp [hω]

/-- Pointwise monotonicity of $r \mapsto \mathbf{1}_{\{k > q\}} k^p r^k$ on $[0, \infty)$. -/
theorem monotoneOn_ite_gt_pow_mul_pow (p q k : ℕ) :
    MonotoneOn (fun r : ℝ ↦ if q < k then (k : ℝ) ^ p * r ^ k else 0) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle k) (by positivity)
  · exact le_rfl

/-- Monotonicity of the Abel-damped tail moment
$\int_\Omega \mathbf{1}_{\{X > q\}} X^p r^X\,\mathrm{d}\mu$ with respect to $r \in [0, 1)$. -/
theorem monotoneOn_integral_ite_gt_pow_mul_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) (p q : ℕ) :
    MonotoneOn (fun r : ℝ ↦ ∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ)
      (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  refine integral_mono
    (integrable_ite_gt_pow_mul_pow hX p q hr₁.1 hr₁.2)
    (integrable_ite_gt_pow_mul_pow hX p q hr₂.1 hr₂.2) fun ω ↦ ?_
  exact monotoneOn_ite_gt_pow_mul_pow p q (X ω) hr₁.1 hr₂.1 hle

private lemma integral_charFun_exp_neg_nat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X) (k : ℕ) :
    (∫ u in (-Real.pi)..Real.pi,
        (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ))) =
      (2 * Real.pi : ℂ) * ((μ.real {ω | X ω = k} : ℝ) : ℂ) := by
  let G : ℝ × Ω → ℂ := fun pt ↦
    Complex.exp (Complex.I * ((X pt.2 : ℂ) - (k : ℂ)) * (pt.1 : ℂ))
  have hmpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have : IsFiniteMeasure (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    ⟨by
      rw [uIoc_of_le hmpi, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
  have hG_int : Integrable G ((volume.restrict (Ι (-Real.pi) Real.pi)).prod μ) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ⟨u, ω⟩ ↦ ?_)
    · have hm_u : Measurable (fun pt : ℝ × Ω ↦ (pt.1 : ℂ)) :=
        Complex.measurable_ofReal.comp measurable_fst
      have hm_w : Measurable (fun pt : ℝ × Ω ↦ (X pt.2 : ℂ)) :=
        measurable_from_nat.comp (hX.comp measurable_snd)
      exact ((measurable_const.mul (hm_w.sub measurable_const)).mul
        hm_u).cexp.aestronglyMeasurable
    · dsimp only [G]
      rw [show Complex.I * ((X ω : ℂ) - (k : ℂ)) * (u : ℂ) =
          ((((X ω : ℝ) - (k : ℝ)) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have h_eq1 :
      (∫ u in (-Real.pi)..Real.pi,
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ))) =
        ∫ u in Ι (-Real.pi) Real.pi, ∫ ω, G (u, ω) ∂μ := by
    rw [intervalIntegral.integral_of_le hmpi, uIoc_of_le hmpi]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    dsimp only [G]
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h_eq1, MeasureTheory.integral_integral_swap hG_int]
  have h_inner : (fun ω : Ω ↦ ∫ u in Ι (-Real.pi) Real.pi, G (u, ω) ∂volume) =
      fun ω : Ω ↦ if X ω = k then (2 * Real.pi : ℂ) else 0 := by
    ext ω
    rw [uIoc_of_le hmpi, ← intervalIntegral.integral_of_le hmpi]
    exact integral_exp_I_sub_mul_u (X ω) k
  rw [h_inner]
  have hmeas_set : MeasurableSet {ω : Ω | X ω = k} := hX (measurableSet_singleton k)
  have hind : (fun ω : Ω ↦ if X ω = k then (2 * Real.pi : ℂ) else 0) =
      Set.indicator {ω : Ω | X ω = k} (fun _ ↦ (2 * Real.pi : ℂ)) := by
    ext ω; simp [Set.indicator]
  rw [hind, integral_indicator_const _ hmeas_set, Complex.real_smul, mul_comm]

private lemma integral_charFun_eulerianTerm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X)
    (p q k : ℕ) (r : ℝ) :
    (∫ u in (-Real.pi)..Real.pi,
        (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          (if q < k then (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
            else 0)) =
      if q < k then
        (2 * Real.pi : ℂ) * (((k : ℝ) ^ p * r ^ k : ℝ) : ℂ) * ((μ.real {ω | X ω = k} : ℝ) : ℂ)
      else 0 := by
  by_cases hqk : q < k
  · have hfactor :
        (fun u : ℝ ↦
            (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
              (if q < k then (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
                else 0)) =
          fun u : ℝ ↦ ((k : ℂ) ^ p * (r : ℂ) ^ k) *
            ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
              Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ))) := by
      ext u
      rw [ite_eq_left hqk, mul_pow, ← exp_natCast_mul]
      have hexp_eq : Complex.exp ((k : ℂ) * (-Complex.I * (u : ℂ))) =
          Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ)) := by
        congr 1; ring
      rw [hexp_eq]
      ring
    rw [hfactor, intervalIntegral.integral_const_mul, integral_charFun_exp_neg_nat hX k,
      ite_eq_left hqk]
    push_cast
    ring
  · simp [hqk]

private lemma continuous_eulerianTerm_charFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X)
    (p q k : ℕ) (r : ℝ) :
    Continuous fun u : ℝ ↦
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
        (if q < k then
          (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
        else 0) := by
  have hφ : Continuous fun u : ℝ ↦ ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ :=
    continuous_charFun_nat hX
  have hz : Continuous fun u : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)) :=
    continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
  by_cases hqk : q < k
  · simp_rw [ite_eq_left hqk]
    exact hφ.mul (continuous_const.mul (hz.pow k))
  · simp_rw [ite_eq_right hqk, mul_zero]
    exact continuous_const

private lemma integral_re_charFun_mul_eulerianTailKernel_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X)
    (p q : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) =
      ∑' k : ℕ, if q < k then ((k : ℝ) ^ p * r ^ k) * μ.real {ω | X ω = k} else 0 := by
  have hmaj : Summable fun k : ℕ ↦ μ.real Set.univ * ((k : ℝ) ^ p * r ^ k) :=
    (summable_real_pow_mul_pow p hr₀ hr₁).mul_left (μ.real Set.univ)
  have hhasSum (u : ℝ) :
      HasSum (fun k : ℕ ↦
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            (if q < k then (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
              else 0))
        ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) := by
    have hzu : ‖(r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))‖ < 1 := by
      rw [norm_radius_mul_exp_neg_I_mul hr₀ u]; exact hr₁
    simpa [mul_ite, mul_zero] using (hasSum_ite_gt_natCast_pow_mul_pow p q hzu).mul_left _
  have hhasSum_int :
      HasSum (fun k : ℕ ↦ ∫ u in (-Real.pi)..Real.pi,
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            (if q < k then (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
              else 0))
        (∫ u in (-Real.pi)..Real.pi,
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k (_ : ℝ) ↦ μ.real Set.univ * ((k : ℝ) ^ p * r ^ k))
      (fun k ↦ (continuous_eulerianTerm_charFun hX p q k r).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun u _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hmaj) intervalIntegrable_const
      (ae_of_all _ fun u _ ↦ hhasSum u)
    rw [norm_mul]
    refine mul_le_mul (norm_charFun_nat_le μ X u) ?_ (norm_nonneg _) (by positivity)
    split_ifs
    · rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast, norm_radius_mul_exp_neg_I_mul hr₀ u]
    · simp only [norm_zero]; positivity
  have hre_int :
      (∫ u in (-Real.pi)..Real.pi,
          Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))))) =
        Complex.re (∫ u in (-Real.pi)..Real.pi,
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) := by
    have hzu_ne : ∀ u : ℝ, (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)) ≠ 1 := fun u h ↦ by
      have hnorm := congr_arg norm h
      rw [norm_radius_mul_exp_neg_I_mul hr₀ u, norm_one] at hnorm
      linarith
    have hz_cont : Continuous fun u : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)) :=
      continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
    have hcont :
        Continuous (fun u : ℝ ↦
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) :=
      (continuous_charFun_nat (μ := μ) hX).mul
        ((continuousOn_eulerianTailKernel p q).comp_continuous hz_cont hzu_ne)
    simpa only [Complex.reCLM_apply] using
      Complex.reCLM.intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
  have hre_tsum :
      Complex.re (∑' k : ℕ, ∫ u in (-Real.pi)..Real.pi,
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            (if q < k then (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
              else 0)) =
        ∑' k : ℕ, Complex.re (∫ u in (-Real.pi)..Real.pi,
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            (if q < k then (k : ℂ) ^ p * ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ k
              else 0)) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.map_tsum hhasSum_int.summable
  rw [hre_int, ← hhasSum_int.tsum_eq, hre_tsum]
  simp_rw [integral_charFun_eulerianTerm hX p q _ r]
  have hre_term (k : ℕ) :
      Complex.re (if q < k then
          (2 * Real.pi : ℂ) * (((k : ℝ) ^ p * r ^ k : ℝ) : ℂ) *
            ((μ.real {ω | X ω = k} : ℝ) : ℂ)
        else 0) =
        if q < k then (2 * Real.pi) * (((k : ℝ) ^ p * r ^ k) * μ.real {ω | X ω = k})
        else 0 := by
    split_ifs
    · norm_cast; ring
    · simp
  simp_rw [hre_term, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  split_ifs
  · have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
  · simp

private lemma integral_ite_gt_pow_mul_pow_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X)
    (p q : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ) =
      ∑' k : ℕ, if q < k then ((k : ℝ) ^ p * r ^ k) * μ.real {ω | X ω = k} else 0 := by
  have hH_sum_pt (ω : Ω) :
      (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) =
        ∑' k : ℕ, Set.indicator {ω' : Ω | X ω' = k}
          (fun _ ↦ if q < k then (k : ℝ) ^ p * r ^ k else 0) ω := by
    rw [tsum_eq_single (X ω)]
    · simp [Set.indicator]
    · intro k hk; simp [Set.indicator, hk.symm]
  have hH_int (k : ℕ) :
      Integrable (Set.indicator {ω : Ω | X ω = k}
        (fun _ ↦ if q < k then (k : ℝ) ^ p * r ^ k else 0)) μ :=
    (integrable_const _).indicator (hX (measurableSet_singleton k))
  have hH_norm :
      Summable fun k : ℕ ↦
        ∫ ω, ‖Set.indicator {ω' : Ω | X ω' = k}
          (fun _ ↦ if q < k then (k : ℝ) ^ p * r ^ k else 0) ω‖ ∂μ := by
    have hmaj : Summable fun k : ℕ ↦ μ.real Set.univ * ((k : ℝ) ^ p * r ^ k) :=
      (summable_real_pow_mul_pow p hr₀ hr₁).mul_left (μ.real Set.univ)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hmaj
    refine (integral_mono (hH_int k).norm (integrable_const ((k : ℝ) ^ p * r ^ k))
      fun ω ↦ ?_).trans_eq (by simp [mul_comm])
    by_cases hmem : X ω = k
    · simp only [Set.indicator_of_mem (show ω ∈ {ω' : Ω | X ω' = k} from hmem)]
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
      · simp only [norm_zero]; positivity
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω' : Ω | X ω' = k} from hmem), norm_zero]
      positivity
  simp_rw [hH_sum_pt]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_norm]
  refine tsum_congr fun k ↦ ?_
  rw [show ({ω : Ω | X ω = k} : Set Ω) = X ⁻¹' {k} from rfl,
    integral_indicator_const _ (hX (measurableSet_singleton k)), smul_eq_mul]
  split_ifs <;> simp [mul_comm]

/-- **Abel-damped finite-radius tail-moment inversion identity**: for any finite measure $\mu$,
a.e.-measurable $X \colon \Omega \to \mathbb{N}$, $p, q \in \mathbb{N}$, and $r \in [0, 1)$,
$$
  \frac{1}{2\pi} \int_{-\pi}^{\pi}
    \mathrm{Re}\!\left(\left(\int_\Omega e^{i u X(\omega)}\,\mathrm{d}\mu(\omega)\right)
      \mathrm{eulerianTailKernel}_{p, q}(r e^{-iu})\right)\mathrm{d}u
  = \int_\Omega \mathbf{1}_{\{X > q\}}\, X(\omega)^p\, r^{X(\omega)}\,\mathrm{d}\mu(\omega).
$$ -/
theorem integral_charFun_mul_eulerianTailKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ)
    (p q : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) =
      ∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ := by
  let X' : Ω → ℕ := AEMeasurable.mk X hX
  have hchar (u : ℝ) : (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) =
      ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X' ω : ℂ)) ∂μ :=
    integral_congr_ae <| hX.ae_eq_mk.mono fun ω hω ↦ by simp [X', hω]
  have hrhs : (∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ) =
      ∫ ω, (if q < X' ω then (X' ω : ℝ) ^ p * r ^ (X' ω) else 0) ∂μ :=
    integral_congr_ae <| hX.ae_eq_mk.mono fun ω hω ↦ by simp [X', hω]
  simp_rw [hchar]
  rw [hrhs, integral_re_charFun_mul_eulerianTailKernel_eq_tsum hX.measurable_mk p q hr₀ hr₁,
    integral_ite_gt_pow_mul_pow_eq_tsum hX.measurable_mk p q hr₀ hr₁]

/-- Pushforward characteristic-function form of `Fourier.integral_charFun_mul_eulerianTailKernel`
expressed directly in terms of `MeasureTheory.charFun (μ.map (fun ω ↦ (X ω : ℝ)))`. -/
theorem integral_measureCharFun_mul_eulerianTailKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ)
    (p q : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re (MeasureTheory.charFun (μ.map (fun ω ↦ (X ω : ℝ))) u *
          eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))) =
      ∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ := by
  have hcf (u : ℝ) :
      MeasureTheory.charFun (μ.map (fun ω ↦ (X ω : ℝ))) u =
        ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ := by
    have hm : AEMeasurable (fun ω ↦ (X ω : ℝ)) μ := measurable_from_nat.comp_aemeasurable hX
    have hc : Continuous fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) :=
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
    rw [MeasureTheory.charFun_apply_real, MeasureTheory.integral_map hm hc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    congr 1
    push_cast
    ring
  simp_rw [hcf]
  exact integral_charFun_mul_eulerianTailKernel hX p q hr₀ hr₁

/-- Convergence of the Abel-damped tail moment
$\int_\Omega \mathbf{1}_{\{X > q\}} X^p r^X\,\mathrm{d}\mu$ to
$\int_\Omega \mathbf{1}_{\{X > q\}} X^p\,\mathrm{d}\mu$ as $r \uparrow 1^-$ when
$X^p \in L^1(\mu)$. -/
theorem tendsto_integral_ite_gt_pow_mul_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ)
    (p q : ℕ) (hXp : Integrable (fun ω ↦ (X ω : ℝ) ^ p) μ) :
    Tendsto (fun r : ℝ ↦ ∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ ω, (if q < X ω then (X ω : ℝ) ^ p else 0) ∂μ)) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun ω ↦ (X ω : ℝ) ^ p) ?_ ?_ hXp ?_
  · filter_upwards [hIoo] with r hr
    exact (integrable_ite_gt_pow_mul_pow hX p q hr.1.le hr.2).aestronglyMeasurable
  · filter_upwards [hIoo] with r hr
    filter_upwards with ω
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) p)
        (pow_nonneg hr.1.le _))]
      exact mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) p)
        (pow_le_one₀ hr.1.le hr.2.le)
    · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) p
  · filter_upwards with ω
    split_ifs
    · have hpow : Tendsto (fun r : ℝ ↦ r ^ (X ω)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ (X ω))) :=
        (continuousAt_id.pow (X ω)).continuousWithinAt
      simpa using tendsto_const_nhds.mul hpow
    · exact tendsto_const_nhds

/-- **Abel-limit tail-moment inversion theorem**: for any finite measure $\mu$, a.e.-measurable
$X \colon \Omega \to \mathbb{N}$ with $X^p \in L^1(\mu)$, and cutoff $q \in \mathbb{N}$,
$$
  \lim_{r \uparrow 1^-} \frac{1}{2\pi} \int_{-\pi}^{\pi}
    \mathrm{Re}\!\left(\left(\int_\Omega e^{i u X(\omega)}\,\mathrm{d}\mu(\omega)\right)
      \mathrm{eulerianTailKernel}_{p, q}(r e^{-iu})\right)\mathrm{d}u
  = \int_\Omega \mathbf{1}_{\{X > q\}}\, X(\omega)^p\,\mathrm{d}\mu(\omega).
$$ -/
theorem tendsto_integral_charFun_mul_eulerianTailKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ)
    (p q : ℕ) (hXp : Integrable (fun ω ↦ (X ω : ℝ) ^ p) μ) :
    Tendsto (fun r : ℝ ↦
        (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
            eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ ω, (if q < X ω then (X ω : ℝ) ^ p else 0) ∂μ)) := by
  have hev : (fun r : ℝ ↦
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          eulerianTailKernel p q ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))))
      =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ ∫ ω, (if q < X ω then (X ω : ℝ) ^ p * r ^ (X ω) else 0) ∂μ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact integral_charFun_mul_eulerianTailKernel hX p q hr.1.le hr.2
  exact (tendsto_integral_ite_gt_pow_mul_pow hX p q hXp).congr' hev.symm

end AbelInversion

/-! ### 3. Unregularized Boundary Counterexamples (`r = 1` Fails) -/

section Counterexamples

/-- For every unit-modulus complex number $w \neq 1$, $\mathrm{Re}(w / (1 - w)) = -1 / 2$. -/
theorem re_div_one_sub_of_norm_eq_one {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1) :
    (w / (1 - w)).re = -1 / 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have hwc : w * conj w = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
  have hconj_ne : 1 - conj w ≠ 0 := fun h ↦ h1w <| by simpa using congr_arg conj h
  have hsum : w / (1 - w) + conj (w / (1 - w)) = -1 := by
    rw [map_div₀, map_sub, map_one]
    have hconj_eq : conj w / (1 - conj w) = -(1 / (1 - w)) := by
      rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hconj_ne h1w, mul_one,
        show conj w * (1 - w) + (1 - conj w) = 1 - w * conj w by ring, hwc, sub_self, zero_div]
    rw [hconj_eq, ← sub_eq_add_neg, div_sub_div_same, show w - 1 = -(1 - w) by ring, neg_div,
      div_self h1w]
  have hre : (w / (1 - w)).re + (w / (1 - w)).re = -1 := by
    have := congr_arg Complex.re hsum
    simpa only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.one_re] using this
  linarith

/-- For every real $u$ with $e^{-iu} \neq 1$,
$\mathrm{Re}\bigl(e^{-iu} / (1 - e^{-iu})\bigr) = -1 / 2$. -/
theorem re_exp_neg_I_mul_div_one_sub {u : ℝ}
    (hu : Complex.exp (-Complex.I * (u : ℂ)) ≠ 1) :
    (Complex.exp (-Complex.I * (u : ℂ)) / (1 - Complex.exp (-Complex.I * (u : ℂ)))).re = -1 / 2 :=
  re_div_one_sub_of_norm_eq_one (norm_exp_neg_I_mul u) hu

private lemma exp_neg_I_mul_ne_one_of_mem_Ioc_ne_zero {u : ℝ}
    (hu : u ∈ Set.Ioc (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    Complex.exp (-Complex.I * (u : ℂ)) ≠ 1 := by
  intro h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hmul := congr_arg (fun z : ℂ ↦ z * Complex.I) hk
  have hlhs : (-Complex.I * (u : ℂ)) * Complex.I = (u : ℂ) := by
    rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hrhs : (↑k * (2 * ↑Real.pi * Complex.I)) * Complex.I =
      ((-2 * (k : ℝ) * Real.pi : ℝ) : ℂ) := by
    rw [mul_assoc, mul_assoc, Complex.I_mul_I]; push_cast; ring
  have hu_eq : u = -2 * (k : ℝ) * Real.pi :=
    Complex.ofReal_injective (by rw [← hlhs, ← hrhs]; exact hmul)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_gt : (-1 : ℝ) < -2 * (k : ℝ) := by have := hu.1; rw [hu_eq] at this; nlinarith
  have hk_le : -2 * (k : ℝ) ≤ 1 := by have := hu.2; rw [hu_eq] at this; nlinarith
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < -2 * k := by exact_mod_cast hk_gt
    have h2 : -2 * k ≤ (1 : ℤ) := by exact_mod_cast hk_le
    omega
  subst hk0
  simp only [Int.cast_zero, mul_zero, zero_mul] at hu_eq
  exact hu0 hu_eq

/-- Exact evaluation of the unregularized $p = 0, q = 0$ Fourier integral at $r = 1$ against
characteristic function $\varphi \equiv 1$:
$\frac{1}{2\pi} \int_{-\pi}^{\pi}
\mathrm{Re}\bigl(1 \cdot e^{-iu} / (1 - e^{-iu})\bigr)\,\mathrm{d}u = -1/2$. -/
theorem integral_re_exp_neg_I_mul_div_one_sub :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re (1 * (Complex.exp (-Complex.I * (u : ℂ)) /
          (1 - Complex.exp (-Complex.I * (u : ℂ))))) = -1 / 2 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hae : ∀ᵐ u ∂volume, u ∈ Ι (-Real.pi) Real.pi →
      Complex.re (1 * (Complex.exp (-Complex.I * (u : ℂ)) /
        (1 - Complex.exp (-Complex.I * (u : ℂ))))) = (-1 / 2 : ℝ) := by
    have hne0 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by
      simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
    filter_upwards [hne0] with u hu0 hu
    rw [uIoc_of_le hpi] at hu
    rw [one_mul]
    exact re_exp_neg_I_mul_div_one_sub (exp_neg_I_mul_ne_one_of_mem_Ioc_ne_zero hu hu0)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]
  ring

/-- **Unregularized counterexample ($r = 1$ inside the integral fails)**: for $p = 0$, $q = 0$,
and the constant random variable $X \equiv 0$ on any probability space $(\Omega, \mu)$, the true
tail moment is $0$, whereas setting $r = 1$ inside the Fourier integral yields $-1/2 \neq 0$. -/
theorem unregularized_eulerianTailKernel_ne_tailMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let X : Ω → ℕ := fun _ ↦ 0
    (∫ ω, (if 0 < X ω then (X ω : ℝ) ^ 0 else 0) ∂μ) = 0 ∧
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
        eulerianTailKernel 0 0 (Complex.exp (-Complex.I * (u : ℂ)))) = -1 / 2 ∧
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
        (Complex.exp (-Complex.I * (u : ℂ)) / (1 - Complex.exp (-Complex.I * (u : ℂ))))) ≠
      ∫ ω, (if 0 < X ω then (X ω : ℝ) ^ 0 else 0) ∂μ := by
  intro X
  have htail : (∫ ω, (if 0 < X ω then (X ω : ℝ) ^ 0 else 0) ∂μ) = 0 := by
    simp [X]
  have hcf (u : ℝ) :
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) = 1 := by
    simp [X]
  have hint :
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂μ) *
          eulerianTailKernel 0 0 (Complex.exp (-Complex.I * (u : ℂ)))) = -1 / 2 := by
    simp_rw [hcf, eulerianTailKernel_zero_zero]
    exact integral_re_exp_neg_I_mul_div_one_sub
  refine ⟨htail, hint, ?_⟩
  simp_rw [← eulerianTailKernel_zero_zero]
  rw [hint, htail]
  norm_num

/-- Concrete non-vacuity and sharpness witnesses on `(ℝ, Measure.dirac 0)`:
1. Constant `X ≡ 0` witnesses failure of unregularized `r = 1` evaluation (`-1/2 ≠ 0`).
2. Constant `X ≡ 1` witnesses active Abel-limit convergence to a nonzero moment (`1`). -/
theorem witness_dirac_zero_unregularized_ne :
    let μ : Measure ℝ := Measure.dirac 0
    let X₀ : ℝ → ℕ := fun _ ↦ 0
    let X₁ : ℝ → ℕ := fun _ ↦ 1
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X₀ ω : ℂ)) ∂μ) *
          (Complex.exp (-Complex.I * (u : ℂ)) / (1 - Complex.exp (-Complex.I * (u : ℂ))))) ≠
      ∫ ω, (if 0 < X₀ ω then (X₀ ω : ℝ) ^ 0 else 0) ∂μ ∧
    Tendsto (fun r : ℝ ↦
        (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          Complex.re ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X₁ ω : ℂ)) ∂μ) *
            eulerianTailKernel 1 0 ((r : ℂ) * Complex.exp (-Complex.I * (u : ℂ)))))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  intro μ X₀ X₁
  refine ⟨(unregularized_eulerianTailKernel_ne_tailMoment μ).2.2, ?_⟩
  have hlim := tendsto_integral_charFun_mul_eulerianTailKernel (μ := μ)
    (X := X₁) aemeasurable_const 1 0 (by simp [X₁])
  simpa [X₁, μ] using hlim

end Counterexamples

end Fourier

end
