module

public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Boltzmann Tilting, Cumulant Convexity, and the Multivariate Daffodil Lemma

Real and complex analytic properties of multivariate generating series with non-negative
coefficients: positivity of the partition function on the positive orthant, normalization and
support of the exponentially tilted Boltzmann probability distribution, the cumulant generating
function shift identity, polynomial specializations of the cumulant moments, the covariance
quadratic form and positive-definiteness of the cumulant Hessian under full support rank, strict
global optimality and uniqueness of the logarithmic saddle point, polydisc dominance, and the
multivariate Daffodil lemma on the closed polydisc and distinguished boundary torus.

## Main declarations

- `MvPowerSeries.summable_boltzmannWeight`, `MvPowerSeries.evalReal_pos_of_ne_zero`,
  `MvPowerSeries.evalReal_expVec_pos_of_ne_zero`, `MvPowerSeries.tsum_boltzmannProb_eq_one`,
  `MvPowerSeries.boltzmannProb_pos_iff`: summability of Boltzmann weights, strict positivity of
  the partition function, normalization of the Boltzmann distribution, and support characterization.
- `MvPowerSeries.tsum_boltzmannProb_mul_exp`, `MvPowerSeries.cumulantGF_add_sub`: moment generating
  identity of the tilted Boltzmann distribution and additive shift formula for the cumulant
  generating function.
- `MvPowerSeries.boltzmannWeight_coe_mvPolynomial_eq_zero_of_notMem_support`,
  `MvPowerSeries.boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support`,
  `MvPowerSeries.sum_boltzmannProb_coe_mvPolynomial`,
  `MvPowerSeries.cumulantGrad_coe_mvPolynomial`,
  `MvPowerSeries.cumulantHessian_coe_mvPolynomial`,
  `MvPowerSeries.cumulantThirdMoment_coe_mvPolynomial`: finite-sum evaluations over the support of
  a multivariate polynomial.
- `MvPowerSeries.dotProduct_cumulantHessian_mulVec_coe_mvPolynomial`,
  `MvPowerSeries.dotProduct_cumulantHessian_mulVec_nonneg_coe_mvPolynomial`,
  `MvPowerSeries.posSemidef_cumulantHessian_coe_mvPolynomial`,
  `MvPowerSeries.dotProduct_cumulantHessian_mulVec_eq_zero_iff_coe_mvPolynomial`: variance
  quadratic-form identity, positive semidefiniteness, and kernel characterization of the cumulant
  Hessian via the difference support.
- `MvPowerSeries.posDef_cumulantHessian_of_hasFullRank`,
  `MvPowerSeries.det_cumulantHessian_pos_of_hasFullRank`,
  `MvPowerSeries.cumulantGF_sub_lt_of_cumulantGrad_eq`,
  `MvPowerSeries.cumulantGrad_injective_of_hasFullRank`: positive definiteness of the cumulant
  Hessian, positivity of its determinant, strict global optimality of the tilted cumulant objective
  at a stationary point, and injectivity of the cumulant gradient under full support rank.
- `MvPowerSeries.norm_evalComplex_le_evalReal_norm`, `MvPowerSeries.evalReal_mono_of_nonneg`,
  `MvPowerSeries.norm_evalComplex_le_of_mem_closedPolydisc`,
  `MvPowerSeries.exists_ne_on_polydiscTorus_norm_evalComplex_eq_of_isQPeriodic`,
  `MvPowerSeries.eq_of_norm_evalComplex_eq_of_zero_and_single_mem_coeffSupport`: polydisc
  dominance, non-uniqueness of the maximum modulus on the boundary torus for $q$-periodic series,
  and unique attainment of the maximum modulus on the closed polydisc at the positive real point
  under the coordinate-frame support condition.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

/-!
### Section 1: Partition Function Positivity, Boltzmann Normalization, and Cumulant Shift
-/

/-- If a real multivariate power series $B$ converges absolutely on the closed polydisc of radius
$x \in [0, \infty)^d$ and has non-negative coefficients, the real evaluation series
$\sum_n b_n \prod_j x_j^{n_j}$ is summable. -/
theorem summable_evalReal_of_nonneg {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) (hconv : B.OnClosedPolydisc x) :
    Summable (fun n : Fin d →₀ ℕ ↦ MvPowerSeries.coeff n B * ∏ j : Fin d, x j ^ (n j)) := by
  rw [onClosedPolydisc_def] at hconv
  refine hconv.congr fun n ↦ ?_
  rw [abs_of_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n)]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (hx j)]

/-- If $B$ has non-negative coefficients and converges absolutely on the closed polydisc of radius
$e^t$, then the Boltzmann weight family `B.boltzmannWeight t` is summable. -/
theorem summable_boltzmannWeight {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {t : Fin d → ℝ} (ht : B.OnClosedPolydisc (Real.expVec t)) :
    Summable (B.boltzmannWeight t) := by
  have hsum := summable_evalReal_of_nonneg (fun j ↦ (Real.expVec_pos t j).le) ht
  refine hsum.congr fun n ↦ ?_
  rw [boltzmannWeight_eq_coeff_mul_prod_exp]
  simp only [Real.expVec_apply]

/-- If $B$ has non-negative coefficients, is nonzero, and converges absolutely on the closed
polydisc of radius $x \in (0, \infty)^d$, then the real evaluation `B.evalReal x` is strictly
positive. -/
theorem evalReal_pos_of_ne_zero {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {x : Fin d → ℝ} (hconv : B.OnClosedPolydisc x) (hx : ∀ j, 0 < x j) :
    0 < B.evalReal x := by
  obtain ⟨n₀, hn₀⟩ := coeffSupport_nonempty_iff.mpr hB
  rw [mem_coeffSupport_iff] at hn₀
  have hcoeff_pos : 0 < MvPowerSeries.coeff n₀ B :=
    lt_of_le_of_ne (coeff_nonneg_of_hasNonnegCoeffs B n₀) (Ne.symm hn₀)
  have hprod_pos : 0 < ∏ j : Fin d, x j ^ (n₀ j) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hx j) (n₀ j)
  have hterm_pos : 0 < MvPowerSeries.coeff n₀ B * ∏ j : Fin d, x j ^ (n₀ j) :=
    mul_pos hcoeff_pos hprod_pos
  have hsum : Summable (fun n : Fin d →₀ ℕ ↦ MvPowerSeries.coeff n B * ∏ j : Fin d, x j ^ (n j)) :=
    summable_evalReal_of_nonneg (fun j ↦ (hx j).le) hconv
  rw [evalReal_def]
  exact lt_of_lt_of_le hterm_pos (hsum.le_tsum n₀ fun n _ ↦
    mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j).le (n j)))

/-- If $B$ has non-negative coefficients, is nonzero, and converges absolutely on the closed
polydisc of radius $e^t$, then the partition function `B.evalReal (Real.expVec t)` is strictly
positive. -/
theorem evalReal_expVec_pos_of_ne_zero {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {t : Fin d → ℝ} (ht : B.OnClosedPolydisc (Real.expVec t)) :
    0 < B.evalReal (Real.expVec t) :=
  evalReal_pos_of_ne_zero hB ht (Real.expVec_pos t)

/-- If $B$ has non-negative coefficients and converges absolutely on the closed polydisc of radius
$e^t$, then the Boltzmann probability mass function `B.boltzmannProb t` is summable. -/
theorem summable_boltzmannProb {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {t : Fin d → ℝ} (ht : B.OnClosedPolydisc (Real.expVec t)) :
    Summable (B.boltzmannProb t) := by
  have h : B.boltzmannProb t = fun n ↦ B.boltzmannWeight t n / B.evalReal (Real.expVec t) := by
    ext n
    exact boltzmannProb_def B t n
  rw [h]
  exact (summable_boltzmannWeight ht).div_const (B.evalReal (Real.expVec t))

/-- Normalization of the Boltzmann probability distribution: for any nonzero series $B$ with
non-negative coefficients converging absolutely at $e^t$, the total mass
$\sum_n p_t(n)$ equals $1$. -/
theorem tsum_boltzmannProb_eq_one {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {t : Fin d → ℝ} (ht : B.OnClosedPolydisc (Real.expVec t)) :
    (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n) = 1 := by
  have hpos : 0 < B.evalReal (Real.expVec t) := evalReal_expVec_pos_of_ne_zero hB ht
  calc
    (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n)
      = ∑' n : Fin d →₀ ℕ, B.boltzmannWeight t n / B.evalReal (Real.expVec t) := by
        refine tsum_congr fun n ↦ ?_
        rw [boltzmannProb_def]
    _ = (∑' n : Fin d →₀ ℕ, B.boltzmannWeight t n) / B.evalReal (Real.expVec t) :=
        tsum_div_const
    _ = B.evalReal (Real.expVec t) / B.evalReal (Real.expVec t) := by
        rw [tsum_boltzmannWeight_eq_evalReal_expVec]
    _ = 1 := div_self hpos.ne'

/-- Support characterization of the Boltzmann distribution: for a nonzero series $B$ with
non-negative coefficients converging absolutely at $e^t$, the Boltzmann probability $p_t(n)$ is
strictly positive if and only if $n \in \mathrm{supp}(B)$. -/
theorem boltzmannProb_pos_iff {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {t : Fin d → ℝ} (ht : B.OnClosedPolydisc (Real.expVec t))
    (n : Fin d →₀ ℕ) :
    0 < B.boltzmannProb t n ↔ n ∈ B.coeffSupport := by
  have hZ : 0 < B.evalReal (Real.expVec t) := evalReal_expVec_pos_of_ne_zero hB ht
  have hexp : 0 < Real.exp (∑ j : Fin d, (n j : ℝ) * t j) := Real.exp_pos _
  rw [boltzmannProb_def, boltzmannWeight_def, div_pos_iff_of_pos_right hZ,
    mul_pos_iff_of_pos_right hexp, mem_coeffSupport_iff]
  constructor
  · exact ne_of_gt
  · intro hne
    exact lt_of_le_of_ne (coeff_nonneg_of_hasNonnegCoeffs B n) (Ne.symm hne)

/-- Multiplicative shift identity for Boltzmann weights under vector addition of tilt parameters. -/
theorem boltzmannWeight_add {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    (s t : Fin d → ℝ) (n : Fin d →₀ ℕ) :
    B.boltzmannWeight (s + t) n =
      B.boltzmannWeight s n * Real.exp (∑ j : Fin d, (n j : ℝ) * t j) := by
  rw [boltzmannWeight_def, boltzmannWeight_def, mul_assoc, ← Real.exp_add]
  congr 2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_add]

/-- Moment generating function identity of the Boltzmann distribution: the expectation of
$e^{\langle n, t \rangle}$ under `B.boltzmannProb s` equals $B(e^{s+t}) / B(e^s)$. -/
theorem tsum_boltzmannProb_mul_exp {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {s t : Fin d → ℝ} (hs : B.OnClosedPolydisc (Real.expVec s))
    (hst : B.OnClosedPolydisc (Real.expVec (s + t))) :
    (∑' n : Fin d →₀ ℕ, B.boltzmannProb s n * Real.exp (∑ j : Fin d, (n j : ℝ) * t j)) =
      B.evalReal (Real.expVec (s + t)) / B.evalReal (Real.expVec s) := by
  have hZ : 0 < B.evalReal (Real.expVec s) := evalReal_expVec_pos_of_ne_zero hB hs
  have hsum : HasSum (B.boltzmannWeight (s + t)) (B.evalReal (Real.expVec (s + t))) := by
    rw [← tsum_boltzmannWeight_eq_evalReal_expVec]
    exact (summable_boltzmannWeight hst).hasSum
  have hsum_mul :
      (∑' n : Fin d →₀ ℕ, B.boltzmannProb s n * Real.exp (∑ j : Fin d, (n j : ℝ) * t j)) *
        B.evalReal (Real.expVec s) = B.evalReal (Real.expVec (s + t)) := by
    rw [← tsum_mul_right, ← hsum.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [boltzmannProb_def, boltzmannWeight_add, div_mul_eq_mul_div, div_mul_cancel₀ _ hZ.ne']
  exact eq_div_of_mul_eq hZ.ne' hsum_mul

/-- Cumulant shift identity: $\Lambda(s + t) - \Lambda(s)$ equals the logarithm of the tilted
moment generating function under the Boltzmann distribution at $s$. -/
theorem cumulantGF_add_sub {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {s t : Fin d → ℝ} (hs : B.OnClosedPolydisc (Real.expVec s))
    (hst : B.OnClosedPolydisc (Real.expVec (s + t))) :
    B.cumulantGF (s + t) - B.cumulantGF s =
      Real.log (∑' n : Fin d →₀ ℕ,
        B.boltzmannProb s n * Real.exp (∑ j : Fin d, (n j : ℝ) * t j)) := by
  have hZs : 0 < B.evalReal (Real.expVec s) := evalReal_expVec_pos_of_ne_zero hB hs
  have hZst : 0 < B.evalReal (Real.expVec (s + t)) := evalReal_expVec_pos_of_ne_zero hB hst
  rw [tsum_boltzmannProb_mul_exp hB hs hst, cumulantGF_def, cumulantGF_def,
    Real.log_div hZst.ne' hZs.ne']

/-!
### Section 2: Polynomial Specializations, Cumulant Hessian, and Saddle-Point Optimality
-/

/-- Coercion of a multivariate polynomial $P$ to a formal power series is nonzero if and only if
$P \neq 0$. -/
theorem coe_mvPolynomial_ne_zero_iff {d : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin d) R} :
    (P : MvPowerSeries (Fin d) R) ≠ 0 ↔ P ≠ 0 := by
  refine not_iff_not.mpr ⟨fun h ↦ MvPolynomial.ext _ _ fun n ↦ ?_, fun h ↦ by simp [h]⟩
  simpa [MvPolynomial.coeff_coe] using congr_arg (MvPowerSeries.coeff n) h

/-- The coefficient support of a multivariate polynomial coerced to a formal power series coincides
with `P.support`. -/
theorem coeffSupport_coe_mvPolynomial {d : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin d) R) :
    (P : MvPowerSeries (Fin d) R).coeffSupport = (P.support : Set (Fin d →₀ ℕ)) := by
  ext n
  rw [mem_coeffSupport_iff, MvPolynomial.coeff_coe, Finset.mem_coe, MvPolynomial.mem_support_iff]

/-- For a multivariate polynomial $P$, the Boltzmann weight at any multi-index outside `P.support`
is zero. -/
theorem boltzmannWeight_coe_mvPolynomial_eq_zero_of_notMem_support {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (t : Fin d → ℝ) {n : Fin d →₀ ℕ} (hn : n ∉ P.support) :
    (P : MvPowerSeries (Fin d) ℝ).boltzmannWeight t n = 0 := by
  rw [boltzmannWeight_def, MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hn, zero_mul]

/-- For a multivariate polynomial $P$, the Boltzmann probability at any multi-index outside
`P.support` is zero. -/
theorem boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (t : Fin d → ℝ) {n : Fin d →₀ ℕ} (hn : n ∉ P.support) :
    (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n = 0 := by
  rw [boltzmannProb_def, boltzmannWeight_coe_mvPolynomial_eq_zero_of_notMem_support t hn, zero_div]

/-- For a nonzero multivariate polynomial $P$ with non-negative coefficients, the finite sum of
Boltzmann probabilities over `P.support` equals $1$. -/
theorem sum_boltzmannProb_coe_mvPolynomial {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0) (t : Fin d → ℝ) :
    (∑ n ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n) = 1 := by
  rw [← tsum_boltzmannProb_eq_one (coe_mvPolynomial_ne_zero_iff.mpr hP)
    (onClosedPolydisc_coe_mvPolynomial P (Real.expVec t))]
  exact (tsum_eq_sum fun n hn ↦
    boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support t hn).symm

/-- Finite-sum evaluation of the first cumulant gradient for a multivariate polynomial $P$. -/
theorem cumulantGrad_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (t : Fin d → ℝ) (j : Fin d) :
    (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j =
      ∑ n ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n * (n j : ℝ) := by
  rw [cumulantGrad_apply]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support t hn, zero_mul]

/-- Finite-sum evaluation of the second cumulant Hessian matrix for a multivariate polynomial
$P$. -/
theorem cumulantHessian_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (t : Fin d → ℝ) (j k : Fin d) :
    (P : MvPowerSeries (Fin d) ℝ).cumulantHessian t j k =
      ∑ n ∈ P.support,
        (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n *
          ((n j : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j) *
          ((n k : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t k) := by
  rw [cumulantHessian_apply]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support t hn, zero_mul, zero_mul]

/-- Finite-sum evaluation of the third central cumulant tensor for a multivariate polynomial $P$. -/
theorem cumulantThirdMoment_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (t : Fin d → ℝ) (j k l : Fin d) :
    (P : MvPowerSeries (Fin d) ℝ).cumulantThirdMoment t j k l =
      (1 / 6 : ℝ) * ∑ n ∈ P.support,
        (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n *
          ((n j : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j) *
          ((n k : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t k) *
          ((n l : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t l) := by
  rw [cumulantThirdMoment_def]
  congr 1
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support t hn, zero_mul, zero_mul, zero_mul]

/-- Quadratic-form identity for the cumulant Hessian of a multivariate polynomial $P$:
$u^T H(t) u = \sum_{n \in \mathrm{supp}(P)} p_t(n) \langle n - \nabla \Lambda(t), u \rangle^2$. -/
theorem dotProduct_cumulantHessian_mulVec_coe_mvPolynomial {d : ℕ}
    (P : MvPolynomial (Fin d) ℝ) (t u : Fin d → ℝ) :
    dotProduct u (((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).mulVec u) =
      ∑ n ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n *
        (∑ j : Fin d, ((n j : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j) * u j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, cumulantHessian_coe_mvPolynomial]
  have h1 :
      (∑ j : Fin d, u j * ∑ k : Fin d,
        (∑ n ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n *
          ((n j : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j) *
          ((n k : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t k)) * u k) =
      ∑ j : Fin d, ∑ n ∈ P.support,
        (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t n *
          (((n j : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t j) * u j) *
          ∑ k : Fin d, ((n k : ℝ) - (P : MvPowerSeries (Fin d) ℝ).cumulantGrad t k) * u k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- For a multivariate polynomial $P$ with non-negative coefficients, the quadratic form of the
cumulant Hessian is non-negative everywhere. -/
theorem dotProduct_cumulantHessian_mulVec_nonneg_coe_mvPolynomial {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs]
    (t u : Fin d → ℝ) :
    0 ≤ dotProduct u (((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).mulVec u) := by
  rw [dotProduct_cumulantHessian_mulVec_coe_mvPolynomial]
  exact Finset.sum_nonneg fun n _ ↦
    mul_nonneg (boltzmannProb_nonneg t n) (sq_nonneg _)

/-- For a multivariate polynomial $P$ with non-negative coefficients, the cumulant Hessian matrix
is positive semidefinite at every tilt parameter $t$. -/
theorem posSemidef_cumulantHessian_coe_mvPolynomial {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs]
    (t : Fin d → ℝ) :
    ((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_cumulantHessian _ t)) fun u ↦ ?_
  simpa using dotProduct_cumulantHessian_mulVec_nonneg_coe_mvPolynomial (P := P) t u

/-- Kernel characterization of the cumulant Hessian quadratic form: for a nonzero multivariate
polynomial $P$ with non-negative coefficients, $u^T H(t) u = 0$ if and only if $u$ is orthogonal
to every vector in the difference support $\mathrm{supp}(P) - \mathrm{supp}(P)$. -/
theorem dotProduct_cumulantHessian_mulVec_eq_zero_iff_coe_mvPolynomial {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs]
    (hP : P ≠ 0) (t u : Fin d → ℝ) :
    dotProduct u (((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).mulVec u) = 0 ↔
      ∀ v ∈ (P : MvPowerSeries (Fin d) ℝ).diffSupport, ∑ j : Fin d, (v j : ℝ) * u j = 0 := by
  set B : MvPowerSeries (Fin d) ℝ := (P : MvPowerSeries (Fin d) ℝ)
  have hB : B ≠ 0 := coe_mvPolynomial_ne_zero_iff.mpr hP
  have hconv : B.OnClosedPolydisc (Real.expVec t) :=
    onClosedPolydisc_coe_mvPolynomial P (Real.expVec t)
  rw [dotProduct_cumulantHessian_mulVec_coe_mvPolynomial,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun n _ ↦ mul_nonneg (boltzmannProb_nonneg t n) (sq_nonneg _))]
  have hterm : ∀ n ∈ P.support,
      (B.boltzmannProb t n * (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) ^ 2 = 0 ↔
        ∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j = 0) := by
    intro n hn
    have hn_supp : n ∈ B.coeffSupport := by
      rw [coeffSupport_coe_mvPolynomial]
      exact hn
    have hpos : 0 < B.boltzmannProb t n := (boltzmannProb_pos_iff hB hconv n).mpr hn_supp
    rw [mul_eq_zero, sq_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_left hpos.ne', Or.inr⟩
  constructor
  · intro hzero v hv
    rw [mem_diffSupport_iff] at hv
    rcases hv with ⟨n, hn, m, hm, rfl⟩
    rw [coeffSupport_coe_mvPolynomial] at hn hm
    have hn0 : ∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j = 0 :=
      (hterm n hn).mp (hzero n hn)
    have hm0 : ∑ j : Fin d, ((m j : ℝ) - B.cumulantGrad t j) * u j = 0 :=
      (hterm m hm).mp (hzero m hm)
    calc
      (∑ j : Fin d, (((n j : ℤ) - (m j : ℤ) : ℤ) : ℝ) * u j)
        = (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) -
            (∑ j : Fin d, ((m j : ℝ) - B.cumulantGrad t j) * u j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast
          ring
      _ = 0 := by rw [hn0, hm0, sub_self]
  · intro horth n hn
    rw [hterm n hn]
    have hsum_prob : ∑ m ∈ P.support, B.boltzmannProb t m = 1 :=
      sum_boltzmannProb_coe_mvPolynomial hP t
    have hident :
        (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) =
          ∑ m ∈ P.support, B.boltzmannProb t m *
            (∑ j : Fin d, (((n j : ℤ) - (m j : ℤ) : ℤ) : ℝ) * u j) := by
      simp_rw [B, cumulantGrad_coe_mvPolynomial, sub_mul, Finset.sum_sub_distrib]
      have hleft :
          (∑ j : Fin d, (n j : ℝ) * u j) =
            ∑ m ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t m *
              (∑ j : Fin d, (n j : ℝ) * u j) := by
        rw [← Finset.sum_mul, hsum_prob, one_mul]
      have hright :
          (∑ j : Fin d,
              (∑ m ∈ P.support,
                (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t m * (m j : ℝ)) * u j) =
            ∑ m ∈ P.support, (P : MvPowerSeries (Fin d) ℝ).boltzmannProb t m *
              (∑ j : Fin d, (m j : ℝ) * u j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hleft, hright, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hident]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hv : (fun j : Fin d ↦ (n j : ℤ) - (m j : ℤ)) ∈ B.diffSupport := by
      rw [mem_diffSupport_iff, coeffSupport_coe_mvPolynomial]
      exact ⟨n, hn, m, hm, rfl⟩
    rw [horth _ hv, mul_zero]

/-- If a $d$-variate formal power series $B$ has full support rank, then any vector $u \in
\mathbb{R}^d$ orthogonal to `B.diffSupport` is zero. -/
theorem eq_zero_of_hasFullRank_of_forall_diffSupport_sum_mul_eq_zero {d : ℕ}
    {R : Type*} [Semiring R] {B : MvPowerSeries (Fin d) R} (hrank : B.HasFullRank)
    {u : Fin d → ℝ} (hu : ∀ v ∈ B.diffSupport, ∑ j : Fin d, (v j : ℝ) * u j = 0) :
    u = 0 := by
  have hspan : ∀ w ∈ B.diffSupportSpan, ∑ j : Fin d, w j * u j = 0 := by
    intro w hw
    rw [diffSupportSpan_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, hv, rfl⟩
      exact hu v hv
    · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    · intro x y _ _ hx hy
      simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  have htop : B.diffSupportSpan = ⊤ := hasFullRank_iff_diffSupportSpan_eq_top.mp hrank
  have hu_mem : u ∈ B.diffSupportSpan := by
    rw [htop]
    exact Submodule.mem_top
  have hu_sq : ∑ j : Fin d, u j * u j = 0 := hspan u hu_mem
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ u j * u j :=
    fun j _ ↦ mul_self_nonneg (u j)
  ext j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu_sq j
    (Finset.mem_univ j))

/-- For a nonzero multivariate polynomial $P$ with non-negative coefficients and full support rank,
the cumulant Hessian matrix is positive definite at every tilt parameter $t$. -/
theorem posDef_cumulantHessian_of_hasFullRank {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0)
    (hrank : (P : MvPowerSeries (Fin d) ℝ).HasFullRank) (t : Fin d → ℝ) :
    ((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_cumulantHessian _ t)) fun u hu ↦ ?_
  have hle : 0 ≤ dotProduct u (((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).mulVec u) :=
    dotProduct_cumulantHessian_mulVec_nonneg_coe_mvPolynomial t u
  refine lt_of_le_of_ne hle fun heq ↦ hu ?_
  have horth :=
    (dotProduct_cumulantHessian_mulVec_eq_zero_iff_coe_mvPolynomial hP t u).mp heq.symm
  exact eq_zero_of_hasFullRank_of_forall_diffSupport_sum_mul_eq_zero hrank horth

/-- For a nonzero multivariate polynomial $P$ with non-negative coefficients and full support rank,
the determinant of the cumulant Hessian matrix is strictly positive at every tilt parameter $t$. -/
theorem det_cumulantHessian_pos_of_hasFullRank {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0)
    (hrank : (P : MvPowerSeries (Fin d) ℝ).HasFullRank) (t : Fin d → ℝ) :
    0 < ((P : MvPowerSeries (Fin d) ℝ).cumulantHessian t).det :=
  (posDef_cumulantHessian_of_hasFullRank hP hrank t).det_pos

/-- Strict global optimality of the logarithmic saddle point: for a nonzero multivariate polynomial
$P$ with non-negative coefficients and full support rank, if $\nabla \Lambda(\tau) = \mu$, then
$\Lambda(\tau) - \langle \mu, \tau \rangle < \Lambda(t) - \langle \mu, t \rangle$ for every
$t \neq \tau$. -/
theorem cumulantGF_sub_lt_of_cumulantGrad_eq {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0)
    (hrank : (P : MvPowerSeries (Fin d) ℝ).HasFullRank)
    {τ μ t : Fin d → ℝ} (hτ : (P : MvPowerSeries (Fin d) ℝ).cumulantGrad τ = μ)
    (ht : t ≠ τ) :
    (P : MvPowerSeries (Fin d) ℝ).cumulantGF τ - ∑ j : Fin d, μ j * τ j <
      (P : MvPowerSeries (Fin d) ℝ).cumulantGF t - ∑ j : Fin d, μ j * t j := by
  set B : MvPowerSeries (Fin d) ℝ := (P : MvPowerSeries (Fin d) ℝ)
  have hB : B ≠ 0 := coe_mvPolynomial_ne_zero_iff.mpr hP
  set u : Fin d → ℝ := t - τ
  have hu : u ≠ 0 := sub_ne_zero.mpr ht
  set w : (Fin d →₀ ℕ) → ℝ := fun n ↦ ∑ j : Fin d, ((n j : ℝ) - μ j) * u j
  have hpos_quad : 0 < ∑ n ∈ P.support, B.boltzmannProb τ n * (w n) ^ 2 := by
    have hpd := (posDef_cumulantHessian_of_hasFullRank hP hrank τ).dotProduct_mulVec_pos hu
    simpa [B, dotProduct_cumulantHessian_mulVec_coe_mvPolynomial, hτ, w] using hpd
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ : ∃ n₀ ∈ P.support, B.boltzmannProb τ n₀ * (w n₀) ^ 2 ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero hpos_quad.ne'
  have hw₀ : w n₀ ≠ 0 := by
    intro hzero
    apply hn₀_ne
    simp [hzero]
  have hprob₀ : 0 < B.boltzmannProb τ n₀ := by
    refine (boltzmannProb_pos_iff hB
      (onClosedPolydisc_coe_mvPolynomial P (Real.expVec τ)) n₀).mpr ?_
    rw [coeffSupport_coe_mvPolynomial]
    exact hn₀_mem
  have hsum_prob : ∑ n ∈ P.support, B.boltzmannProb τ n = 1 :=
    sum_boltzmannProb_coe_mvPolynomial hP τ
  have hsum_w : ∑ n ∈ P.support, B.boltzmannProb τ n * w n = 0 := by
    simp only [w]
    have hswap :
        (∑ n ∈ P.support, B.boltzmannProb τ n * ∑ j : Fin d, ((n j : ℝ) - μ j) * u j) =
          ∑ j : Fin d, ((∑ n ∈ P.support, B.boltzmannProb τ n * (n j : ℝ)) -
            (∑ n ∈ P.support, B.boltzmannProb τ n) * μ j) * u j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul (s := P.support) (a := μ j), ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hgrad_j : ∑ n ∈ P.support, B.boltzmannProb τ n * (n j : ℝ) = μ j := by
      rw [← cumulantGrad_coe_mvPolynomial]
      exact congr_fun hτ j
    rw [hgrad_j, hsum_prob, one_mul, sub_self, zero_mul]
  have hsum_one_add : ∑ n ∈ P.support, B.boltzmannProb τ n * (w n + 1) = 1 := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum_w, hsum_prob, zero_add]
  have hlt_exp : 1 < ∑ n ∈ P.support, B.boltzmannProb τ n * Real.exp (w n) := by
    rw [← hsum_one_add]
    refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨n₀, hn₀_mem, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w n)) (boltzmannProb_nonneg τ n)
    · exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp hw₀) hprob₀
  have hexp_ident :
      (∑ n ∈ P.support, B.boltzmannProb τ n * Real.exp (w n)) *
          Real.exp (∑ j : Fin d, μ j * u j) =
        ∑' n : Fin d →₀ ℕ, B.boltzmannProb τ n * Real.exp (∑ j : Fin d, (n j : ℝ) * u j) := by
    rw [tsum_eq_sum fun n hn ↦ by
      rw [boltzmannProb_coe_mvPolynomial_eq_zero_of_notMem_support τ hn, zero_mul]]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [w, sub_mul, Finset.sum_sub_distrib, sub_add_cancel]
  have hexp_lt :
      Real.exp (∑ j : Fin d, μ j * u j) <
        ∑' n : Fin d →₀ ℕ, B.boltzmannProb τ n * Real.exp (∑ j : Fin d, (n j : ℝ) * u j) := by
    rw [← hexp_ident]
    exact lt_mul_of_one_lt_left (Real.exp_pos _) hlt_exp
  have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [Real.log_exp] at hlog_lt
  have hshift := cumulantGF_add_sub hB
    (onClosedPolydisc_coe_mvPolynomial P (Real.expVec τ))
    (onClosedPolydisc_coe_mvPolynomial P (Real.expVec (τ + u)))
  have hτu : τ + u = t := add_sub_cancel τ t
  rw [← hshift, hτu] at hlog_lt
  have hlin : (∑ j : Fin d, μ j * u j) = (∑ j : Fin d, μ j * t j) - (∑ j : Fin d, μ j * τ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, mul_sub]
  linarith

/-- Saddle-point uniqueness: for a nonzero multivariate polynomial $P$ with non-negative
coefficients and full support rank, the cumulant gradient map $\tau \mapsto \nabla \Lambda(\tau)$
is injective on $\mathbb{R}^d$. -/
theorem cumulantGrad_injective_of_hasFullRank {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (hP : P ≠ 0)
    (hrank : (P : MvPowerSeries (Fin d) ℝ).HasFullRank) :
    Function.Injective (P : MvPowerSeries (Fin d) ℝ).cumulantGrad := by
  intro τ₁ τ₂ hgrad
  by_contra hne
  have h1 := cumulantGF_sub_lt_of_cumulantGrad_eq hP hrank rfl (Ne.symm hne)
  have h2 := cumulantGF_sub_lt_of_cumulantGrad_eq hP hrank hgrad.symm hne
  exact lt_asymm h1 h2

/-!
### Section 3: Polydisc Dominance and the Multivariate Daffodil Lemma
-/

/-- The norm of the $n$-th complex monomial term $b_n \prod_j z_j^{n_j}$ of a series $B$ with
non-negative coefficients equals $b_n \prod_j \|z_j\|^{n_j}$. -/
theorem norm_coeff_mul_prod_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (z : Fin d → ℂ) (n : Fin d →₀ ℕ) :
    ‖((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (n j)‖ =
      MvPowerSeries.coeff n B * ∏ j : Fin d, ‖z j‖ ^ (n j) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n), norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact norm_pow (z j) (n j)

/-- Triangle inequality on the polydisc: if $B$ has non-negative coefficients and converges
absolutely at $(\|z_1\|, \dots, \|z_d\|)$, then $\|B(z)\| \le B(\|z_1\|, \dots, \|z_d\|)$. -/
theorem norm_evalComplex_le_evalReal_norm {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {z : Fin d → ℂ} (hz : B.OnClosedPolydisc (fun j ↦ ‖z j‖)) :
    ‖B.evalComplex z‖ ≤ B.evalReal (fun j ↦ ‖z j‖) := by
  have hsum :
      Summable (fun n : Fin d →₀ ℕ ↦
        ‖((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (n j)‖) := by
    refine (summable_evalReal_of_nonneg (fun j ↦ norm_nonneg (z j)) hz).congr fun n ↦ ?_
    exact (norm_coeff_mul_prod_pow z n).symm
  rw [evalComplex_def, evalReal_def]
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  refine tsum_congr fun n ↦ ?_
  exact norm_coeff_mul_prod_pow z n

/-- Monotonicity of real evaluation on the non-negative orthant: if $B$ has non-negative
coefficients, converges absolutely at $y$, and $0 \le x_j \le y_j$ for all $j$, then
$B(x) \le B(y)$. -/
theorem evalReal_mono_of_nonneg {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {x y : Fin d → ℝ} (hy : B.OnClosedPolydisc y) (hxy : ∀ j, 0 ≤ x j ∧ x j ≤ y j) :
    B.evalReal x ≤ B.evalReal y := by
  have hx : B.OnClosedPolydisc x := by
    refine hy.mono fun j ↦ ?_
    rw [abs_of_nonneg (hxy j).1, abs_of_nonneg ((hxy j).1.trans (hxy j).2)]
    exact (hxy j).2
  have hsum_x := summable_evalReal_of_nonneg (fun j ↦ (hxy j).1) hx
  have hsum_y := summable_evalReal_of_nonneg (fun j ↦ (hxy j).1.trans (hxy j).2) hy
  rw [evalReal_def, evalReal_def]
  refine hsum_x.tsum_le_tsum (fun n ↦ ?_) hsum_y
  refine mul_le_mul_of_nonneg_left ?_ (coeff_nonneg_of_hasNonnegCoeffs B n)
  exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hxy j).1 (n j))
    (fun j _ ↦ pow_le_pow_left₀ (hxy j).1 (hxy j).2 (n j))

/-- Polydisc dominance: for any series $B$ with non-negative coefficients converging absolutely on
the closed polydisc of radius $\zeta \in [0, \infty)^d$ and any $z \in \overline{D}(\zeta)$,
$\|B(z)\| \le B(\zeta)$. -/
theorem norm_evalComplex_le_of_mem_closedPolydisc {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hconv : B.OnClosedPolydisc ζ)
    {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc ζ) :
    ‖B.evalComplex z‖ ≤ B.evalReal ζ := by
  rw [Complex.mem_closedPolydisc_iff] at hz
  have hconv_z : B.OnClosedPolydisc (fun j ↦ ‖z j‖) := by
    refine hconv.mono fun j ↦ ?_
    rw [abs_of_nonneg (norm_nonneg (z j)), abs_of_nonneg (hζ j)]
    exact hz j
  exact (norm_evalComplex_le_evalReal_norm hconv_z).trans
    (evalReal_mono_of_nonneg hconv fun j ↦ ⟨norm_nonneg (z j), hz j⟩)

/-- If $B$ is $q$-periodic for some $q \ge 2$ and converges absolutely on the closed polydisc of
polyradius $\zeta \in (0, \infty)^d$, then there exists a point $z \in T(\zeta)$ distinct from
$\zeta$ at which $\|B(z)\| = B(\zeta)$. -/
theorem exists_ne_on_polydiscTorus_norm_evalComplex_eq_of_isQPeriodic {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] {ζ : Fin d → ℝ}
    (hζ : ∀ j, 0 < ζ j) (hconv : B.OnClosedPolydisc ζ) {q : ℕ} (hq : 2 ≤ q)
    (hper : B.IsQPeriodic q) :
    ∃ z ∈ Complex.polydiscTorus ζ, z ≠ (fun j ↦ (ζ j : ℂ)) ∧
      ‖B.evalComplex z‖ = B.evalReal ζ := by
  rw [isQPeriodic_def] at hper
  rcases hper with ⟨p, r, ⟨j₀, hj₀⟩, hsupp⟩
  have hq_pos : 0 < (q : ℝ) := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  set θ : Fin d → ℝ := fun j ↦ 2 * Real.pi * (p j : ℝ) / (q : ℝ)
  set z : Fin d → ℂ := Complex.torusPoint ζ θ
  have hz_torus : z ∈ Complex.polydiscTorus ζ :=
    Complex.torusPoint_mem_polydiscTorus (fun j ↦ (hζ j).le) θ
  refine ⟨z, hz_torus, ?_, ?_⟩
  · intro hz_eq
    have hz_j₀ : z j₀ = (ζ j₀ : ℂ) := congr_fun hz_eq j₀
    simp only [z, Complex.torusPoint_apply] at hz_j₀
    have hζ_ne : (ζ j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hζ j₀).ne'
    have hexp_one : Complex.exp (Complex.I * (θ j₀ : ℂ)) = 1 := by
      apply mul_left_cancel₀ hζ_ne
      rw [hz_j₀, mul_one]
    rw [Complex.exp_eq_one_iff] at hexp_one
    rcases hexp_one with ⟨m, hm⟩
    have hpi_ne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hm_real : ((p j₀ : ℝ) / (q : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_right_cancel₀ hpi_ne
      calc
        ((p j₀ : ℝ) / (q : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)
          = Complex.I * (θ j₀ : ℂ) := by
            simp only [θ]
            push_cast
            ring
        _ = (m : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
            simpa [mul_assoc] using hm
    have hm_eq : (p j₀ : ℝ) / (q : ℝ) = (m : ℝ) := Complex.ofReal_injective (by simpa using hm_real)
    have hpm : (p j₀ : ℝ) = (q : ℝ) * (m : ℝ) := by
      rw [div_eq_iff hq_ne] at hm_eq
      linarith
    have hm_nonneg : 0 ≤ m := by
      have hmr : (0 : ℝ) ≤ (m : ℝ) := by
        rw [← hm_eq]
        positivity
      exact_mod_cast hmr
    lift m to ℕ using hm_nonneg
    have hdvd : q ∣ p j₀ := ⟨m, by exact_mod_cast hpm⟩
    exact hj₀ hdvd
  · have hle : ‖B.evalComplex z‖ ≤ B.evalReal ζ :=
      norm_evalComplex_le_of_mem_closedPolydisc (fun j ↦ (hζ j).le) hconv
        (Complex.polydiscTorus_subset_closedPolydisc ζ hz_torus)
    set φ : ℝ := 2 * Real.pi * (r : ℝ) / (q : ℝ)
    have hterm : ∀ n : Fin d →₀ ℕ,
        ((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (n j) =
          Complex.exp (Complex.I * (φ : ℂ)) *
            (((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ j : Fin d, (ζ j : ℂ) ^ (n j)) := by
      intro n
      by_cases hn : n ∈ B.coeffSupport
      · obtain ⟨k, hk⟩ := hsupp n hn
        have hprod :
            (∏ j : Fin d, z j ^ (n j)) =
              (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) *
                Complex.exp (∑ j : Fin d, Complex.I * (θ j : ℂ) * (n j : ℂ)) := by
          rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [z, Complex.torusPoint_apply, mul_pow, ← Complex.exp_natCast_mul]
          ring_nf
        have hexp_eq :
            Complex.exp (∑ j : Fin d, Complex.I * (θ j : ℂ) * (n j : ℂ)) =
              Complex.exp (Complex.I * (φ : ℂ)) := by
          have hsum_ang :
              (∑ j : Fin d, Complex.I * (θ j : ℂ) * (n j : ℂ)) =
                Complex.I * (φ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
            have hk_real :
                (∑ j : Fin d, (p j : ℝ) * (n j : ℝ)) = (r : ℝ) + (q : ℝ) * (k : ℝ) := by
              exact_mod_cast hk
            have hreal_ang :
                (∑ j : Fin d, θ j * (n j : ℝ)) = φ + (k : ℝ) * (2 * Real.pi) := by
              calc
                (∑ j : Fin d, θ j * (n j : ℝ))
                  = 2 * Real.pi * (∑ j : Fin d, (p j : ℝ) * (n j : ℝ)) / (q : ℝ) := by
                    simp only [θ, div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.mul_sum,
                      mul_assoc]
                _ = 2 * Real.pi * ((r : ℝ) + (q : ℝ) * (k : ℝ)) / (q : ℝ) := by rw [hk_real]
                _ = φ + (k : ℝ) * (2 * Real.pi) := by
                    simp only [φ]
                    field_simp [hq_ne]
            calc
              (∑ j : Fin d, Complex.I * (θ j : ℂ) * (n j : ℂ))
                = Complex.I * ((∑ j : Fin d, θ j * (n j : ℝ) : ℝ) : ℂ) := by
                  push_cast
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  ring
              _ = Complex.I * ((φ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hreal_ang]
              _ = Complex.I * (φ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
                  push_cast
                  ring
          rw [hsum_ang, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
        rw [hprod, hexp_eq]
        ring
      · rw [mem_coeffSupport_iff, not_not] at hn
        simp [hn]
    have heval : B.evalComplex z = Complex.exp (Complex.I * (φ : ℂ)) * (B.evalReal ζ : ℂ) := by
      rw [← evalComplex_ofReal, evalComplex_def, evalComplex_def, ← tsum_mul_left]
      exact tsum_congr hterm
    have hge : B.evalReal ζ ≤ ‖B.evalComplex z‖ := by
      rw [heval, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (evalReal_nonneg fun j ↦ (hζ j).le)]
    exact le_antisymm hle hge

private lemma complex_eq_ofReal_of_norm_le_of_norm_add_mul_eq
    {b₀ b₁ r : ℝ} {w : ℂ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hw : ‖w‖ ≤ r)
    (heq : ‖(b₀ : ℂ) + (b₁ : ℂ) * w‖ = b₀ + b₁ * r) :
    w = (r : ℂ) := by
  have h1 : ‖(b₀ : ℂ) + (b₁ : ℂ) * w‖ ≤ b₀ + b₁ * ‖w‖ := by
    calc
      ‖(b₀ : ℂ) + (b₁ : ℂ) * w‖ ≤ ‖(b₀ : ℂ)‖ + ‖(b₁ : ℂ) * w‖ := norm_add_le _ _
      _ = b₀ + b₁ * ‖w‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb₀, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb₁]
  have hnorm : ‖w‖ = r := by nlinarith
  have hsq_w : w.re * w.re + w.im * w.im = r ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm]
  have hsq_sum :
      (b₀ + b₁ * w.re) * (b₀ + b₁ * w.re) + (b₁ * w.im) * (b₁ * w.im) = (b₀ + b₁ * r) ^ 2 := by
    have hns : Complex.normSq ((b₀ : ℂ) + (b₁ : ℂ) * w) = (b₀ + b₁ * r) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, heq]
    simpa [Complex.normSq_apply] using hns
  have hre : w.re = r := by
    have hprod : 0 < b₀ * b₁ := mul_pos hb₀ hb₁
    have hident :
        2 * (b₀ * b₁) * (w.re - r) =
          ((b₀ + b₁ * w.re) * (b₀ + b₁ * w.re) + (b₁ * w.im) * (b₁ * w.im) - (b₀ + b₁ * r) ^ 2) -
            b₁ ^ 2 * (w.re * w.re + w.im * w.im - r ^ 2) := by
      ring
    rw [hsq_sum, hsq_w, sub_self, sub_self, mul_zero, sub_zero] at hident
    nlinarith
  have him : w.im = 0 := by
    have him_sq : w.im * w.im = 0 := by
      have hrew : w.re * w.re = r ^ 2 := by rw [hre, sq]
      linarith
    exact mul_self_eq_zero.mp him_sq
  apply Complex.ext
  · simp [hre]
  · simp [him]

/-- Coordinate-frame Daffodil uniqueness: if $B$ has non-negative coefficients, converges
absolutely on the closed polydisc of polyradius $\zeta \in (0, \infty)^d$, and its support contains
$0$ and every standard basis vector $e_j$, then for any $z \in \overline{D}(\zeta)$,
$\|B(z)\| = B(\zeta)$ if and only if $z = \zeta$. -/
theorem eq_of_norm_evalComplex_eq_of_zero_and_single_mem_coeffSupport {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] {ζ : Fin d → ℝ}
    (hζ : ∀ j, 0 < ζ j) (hconv : B.OnClosedPolydisc ζ)
    (h0 : (0 : Fin d →₀ ℕ) ∈ B.coeffSupport)
    (hsingle : ∀ j : Fin d, Finsupp.single j 1 ∈ B.coeffSupport)
    {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc ζ) :
    ‖B.evalComplex z‖ = B.evalReal ζ ↔ z = fun j ↦ (ζ j : ℂ) := by
  constructor
  · intro heq
    rw [Complex.mem_closedPolydisc_iff] at hz
    ext j
    set e : Fin d →₀ ℕ := Finsupp.single j 1
    have h0_ne_e : (0 : Fin d →₀ ℕ) ≠ e := by
      intro h
      have hj : (0 : Fin d →₀ ℕ) j = e j := congr_arg (fun m : Fin d →₀ ℕ ↦ m j) h
      simp [e] at hj
    set s : Finset (Fin d →₀ ℕ) := {0, e}
    set f : (Fin d →₀ ℕ) → ℂ :=
      fun n ↦ ((MvPowerSeries.coeff n B : ℝ) : ℂ) * ∏ k : Fin d, z k ^ (n k)
    set g : (Fin d →₀ ℕ) → ℝ :=
      fun n ↦ MvPowerSeries.coeff n B * ∏ k : Fin d, ζ k ^ (n k)
    have hfg_le : ∀ n : Fin d →₀ ℕ, ‖f n‖ ≤ g n := by
      intro n
      rw [norm_coeff_mul_prod_pow]
      refine mul_le_mul_of_nonneg_left ?_ (coeff_nonneg_of_hasNonnegCoeffs B n)
      exact Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (norm_nonneg (z k)) (n k))
        (fun k _ ↦ pow_le_pow_left₀ (norm_nonneg (z k)) (hz k) (n k))
    have hg_sum : Summable g := summable_evalReal_of_nonneg (fun k ↦ (hζ k).le) hconv
    have hf_norm_sum : Summable (fun n ↦ ‖f n‖) :=
      Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (f n)) hfg_le hg_sum
    have hf_sum : Summable f := hf_norm_sum.of_norm
    have hf_split : (∑ n ∈ s, f n) + (∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, f x) = B.evalComplex z := by
      rw [evalComplex_def]
      exact hf_sum.sum_add_tsum_compl
    have hg_split : (∑ n ∈ s, g n) + (∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, g x) = B.evalReal ζ := by
      rw [evalReal_def]
      exact hg_sum.sum_add_tsum_compl
    have hf_s :
        ∑ n ∈ s, f n =
          ((MvPowerSeries.coeff 0 B : ℝ) : ℂ) + ((MvPowerSeries.coeff e B : ℝ) : ℂ) * z j := by
      rw [Finset.sum_pair h0_ne_e]
      have hf0 : f 0 = ((MvPowerSeries.coeff 0 B : ℝ) : ℂ) := by simp [f]
      have hfe : f e = ((MvPowerSeries.coeff e B : ℝ) : ℂ) * z j := by
        simp only [f]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp [e]
        · intro k _ hkj
          simp [e, Ne.symm hkj]
        · intro hj_mem
          exact (hj_mem (Finset.mem_univ j)).elim
      rw [hf0, hfe]
    have hg_s : ∑ n ∈ s, g n = MvPowerSeries.coeff 0 B + MvPowerSeries.coeff e B * ζ j := by
      rw [Finset.sum_pair h0_ne_e]
      have hg0 : g 0 = MvPowerSeries.coeff 0 B := by simp [g]
      have hge : g e = MvPowerSeries.coeff e B * ζ j := by
        simp only [g]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp [e]
        · intro k _ hkj
          simp [e, Ne.symm hkj]
        · intro hj_mem
          exact (hj_mem (Finset.mem_univ j)).elim
      rw [hg0, hge]
    have hb0 : 0 < MvPowerSeries.coeff 0 B :=
      lt_of_le_of_ne (coeff_nonneg_of_hasNonnegCoeffs B 0)
        (Ne.symm (mem_coeffSupport_iff.mp h0))
    have hbe : 0 < MvPowerSeries.coeff e B :=
      lt_of_le_of_ne (coeff_nonneg_of_hasNonnegCoeffs B e)
        (Ne.symm (mem_coeffSupport_iff.mp (hsingle j)))
    have h_s_le : ‖∑ n ∈ s, f n‖ ≤ ∑ n ∈ s, g n := by
      rw [hf_s, hg_s]
      calc
        ‖((MvPowerSeries.coeff 0 B : ℝ) : ℂ) + ((MvPowerSeries.coeff e B : ℝ) : ℂ) * z j‖
          ≤ ‖((MvPowerSeries.coeff 0 B : ℝ) : ℂ)‖ +
              ‖((MvPowerSeries.coeff e B : ℝ) : ℂ) * z j‖ :=
            norm_add_le _ _
        _ = MvPowerSeries.coeff 0 B + MvPowerSeries.coeff e B * ‖z j‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbe]
        _ ≤ MvPowerSeries.coeff 0 B + MvPowerSeries.coeff e B * ζ j := by
            gcongr
            exact hz j
    have h_compl_le :
        ‖∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, f x‖ ≤ ∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, g x := by
      have h1 : Summable (fun x : ↑(s : Set (Fin d →₀ ℕ))ᶜ ↦ ‖f x‖) :=
        s.summable_compl_iff.mpr hf_norm_sum
      have h2 : Summable (fun x : ↑(s : Set (Fin d →₀ ℕ))ᶜ ↦ g x) :=
        s.summable_compl_iff.mpr hg_sum
      exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun x ↦ hfg_le x.val) h2)
    have h_tri :
        ‖B.evalComplex z‖ ≤ ‖∑ n ∈ s, f n‖ + ‖∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, f x‖ := by
      rw [← hf_split]
      exact norm_add_le _ _
    have h_s_eq : ‖∑ n ∈ s, f n‖ = ∑ n ∈ s, g n := by
      linarith
    rw [hf_s, hg_s] at h_s_eq
    exact complex_eq_ofReal_of_norm_le_of_norm_add_mul_eq hb0 hbe (hz j) h_s_eq
  · rintro rfl
    rw [evalComplex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (evalReal_nonneg fun j ↦ (hζ j).le)]

end MvPowerSeries

end
