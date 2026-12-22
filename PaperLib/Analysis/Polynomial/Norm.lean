module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Polynomial Euclidean and Unit-Circle Norms, Visser's Bound, and Mahler Separation

This module develops the analytic norm hierarchy and discriminant–separation inequalities for
univariate polynomials: (1) the Euclidean coefficient seminorm `Polynomial.l2Norm`, its seminorm
and shift/reversal laws, comparisons with `Polynomial.supNorm` and `Polynomial.l1Norm`, and
Parseval's circle-average identity; (2) the unit-circle uniform norm `Polynomial.circleSupNorm`,
its compact attainment, equivalence with `‖p.toAddCircle‖`, closed-disk maximum modulus,
Mahler–$\ell^2$–circle–$\ell^1$ hierarchy, and Visser's peripheral coefficient bound; and
(3) Mahler's discriminant upper bound, Mahler's root-separation inequality, and sharpness on
$X^n - 1$ and $X^n + 1$.

## Main declarations

- `Polynomial.l2Norm`, `Polynomial.l2Norm_def`, `Polynomial.sq_l2Norm`, `Polynomial.l2Norm_add_le`,
  `Polynomial.l2Norm_reverse`, `Polynomial.l2Norm_eq_zero_iff`, `Polynomial.supNorm_le_l2Norm`,
  `Polynomial.l2Norm_le_l1Norm`, `Polynomial.l2Norm_le_sqrt_add_one_mul_supNorm`,
  `Polynomial.l1Norm_le_sqrt_add_one_mul_l2Norm`, `Polynomial.sq_l2Norm_eq_circleAverage`.
- `Polynomial.circleSupNorm`, `Polynomial.circleSupNorm_def`,
  `Polynomial.circleSupNorm_eq_norm_toAddCircle`,
  `Polynomial.exists_mem_sphere_norm_eval_eq_circleSupNorm`,
  `Polynomial.norm_eval_le_circleSupNorm_of_norm_le_one`,
  `Polynomial.sSup_norm_eval_closedBall_eq_circleSupNorm`, `Polynomial.l2Norm_le_circleSupNorm`,
  `Polynomial.circleSupNorm_le_l1Norm`, `Polynomial.mahlerMeasure_le_circleSupNorm`,
  `Polynomial.norm_coeff_zero_add_norm_coeff_le_circleSupNorm`,
  `Polynomial.norm_coeff_zero_add_norm_leadingCoeff_le_circleSupNorm`.
- `Polynomial.norm_sub_le_two_mul_max_one_mul_max_one`,
  `Polynomial.norm_discr_le_pow_mul_mahlerMeasure_pow`,
  `Polynomial.sqrt_three_mul_sqrt_norm_discr_le`, `Polynomial.mahler_root_separation_le`,
  `Polynomial.mahler_root_separation_of_separable`, `Polynomial.norm_discr_X_pow_sub_one_eq`.

## References

* Kuan Cheng, Elena Grigorescu, Xin Li, Madhu Sudan, Minshen Zhu, *On k-Mer-Based and Maximum
  Likelihood Estimation Algorithms for Trace Reconstruction*, arXiv:2308.14993 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial Real InnerProductSpace Matrix

namespace Polynomial

private lemma support_subset_range_succ_of_coeff_eq_zero {R : Type*} [Semiring R] {p : R[X]}
    {d : ℕ} (h : ∀ k > d, p.coeff k = 0) : p.support ⊆ Finset.range (d + 1) := by
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff]
  by_contra! hgt
  exact mem_support_iff.mp hk (h k hgt)

/-! ### Coefficient Euclidean Seminorm and Norm Hierarchy -/

section L2Seminorm

variable {A : Type*} [SeminormedRing A]

/-- The coefficient $\ell^2$ seminorm (Euclidean coefficient seminorm) of a polynomial over a
seminormed ring, defined as $\sqrt{\sum_{k \in \mathrm{supp}(p)} \|p_k\|^2}$. -/
@[expose]
def l2Norm (p : A[X]) : ℝ := √(∑ k ∈ p.support, ‖p.coeff k‖ ^ 2)

/-- Unfolding equation for `Polynomial.l2Norm`. -/
theorem l2Norm_def (p : A[X]) : p.l2Norm = √(∑ k ∈ p.support, ‖p.coeff k‖ ^ 2) := rfl

/-- The coefficient $\ell^2$ seminorm is nonnegative. -/
theorem l2Norm_nonneg (p : A[X]) : 0 ≤ p.l2Norm := Real.sqrt_nonneg _

/-- The squared coefficient $\ell^2$ seminorm is the sum of squared coefficient norms. -/
theorem sq_l2Norm (p : A[X]) : p.l2Norm ^ 2 = ∑ k ∈ p.support, ‖p.coeff k‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared $\ell^2$ seminorm equals the sum over any finite superset of the support. -/
theorem sq_l2Norm_eq_sum_of_support_subset (p : A[X]) {s : Finset ℕ} (h : p.support ⊆ s) :
    p.l2Norm ^ 2 = ∑ k ∈ s, ‖p.coeff k‖ ^ 2 :=
  p.sq_l2Norm.trans (Finset.sum_subset h fun k _ hk ↦ by
    rw [notMem_support_iff.mp hk, norm_zero, sq, mul_zero])

/-- The squared coefficient $\ell^2$ seminorm equals the sum through the natural degree. -/
theorem sq_l2Norm_eq_sum_range (p : A[X]) :
    p.l2Norm ^ 2 = ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ ^ 2 :=
  p.sq_l2Norm_eq_sum_of_support_subset fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_natDegree_of_mem_supp k hk))

/-- The zero polynomial has coefficient $\ell^2$ seminorm zero. -/
@[simp, grind =] theorem l2Norm_zero : (0 : A[X]).l2Norm = 0 := by simp [l2Norm_def]

/-- The coefficient $\ell^2$ seminorm of a monomial equals the seminorm of its coefficient. -/
@[simp, grind =]
theorem l2Norm_monomial (n : ℕ) (a : A) : (monomial n a).l2Norm = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [l2Norm_def, support_monomial n ha, Real.sqrt_sq (norm_nonneg a)]

/-- The coefficient $\ell^2$ seminorm of a constant polynomial equals the seminorm of its scalar. -/
@[simp, grind =]
theorem l2Norm_C (a : A) : (C a).l2Norm = ‖a‖ := by rw [← monomial_zero_left, l2Norm_monomial]

/-- The constant polynomial $1$ has coefficient $\ell^2$ seminorm $1$. -/
@[simp, grind =]
theorem l2Norm_one [NormOneClass A] : (1 : A[X]).l2Norm = 1 := by rw [← C_1, l2Norm_C, norm_one]

/-- The indeterminate $X$ has coefficient $\ell^2$ seminorm $1$. -/
@[simp, grind =] theorem l2Norm_X [NormOneClass A] : (X : A[X]).l2Norm = 1 := by
  rw [← monomial_one_one_eq_X, l2Norm_monomial, norm_one]

/-- Every monomial power $X^n$ has coefficient $\ell^2$ seminorm $1$. -/
@[simp, grind =] theorem l2Norm_X_pow [NormOneClass A] (n : ℕ) : (X ^ n : A[X]).l2Norm = 1 := by
  rw [← monomial_one_right_eq_X_pow, l2Norm_monomial, norm_one]

/-- Negating a polynomial preserves its coefficient $\ell^2$ seminorm. -/
@[simp, grind =] theorem l2Norm_neg (p : A[X]) : (-p).l2Norm = p.l2Norm := by simp [l2Norm_def]

/-- Multiplying by $X^n$ shifts coefficient indices injectively and preserves `l2Norm`. -/
@[simp, grind =]
theorem l2Norm_mul_X_pow (p : A[X]) (n : ℕ) : (p * X ^ n).l2Norm = p.l2Norm := by
  have hsub : (p * X ^ n).support ⊆ p.support.map (addRightEmbedding n) := fun d hd ↦ by
    rw [mem_support_iff, coeff_mul_X_pow'] at hd
    split_ifs at hd with h
    · exact Finset.mem_map.mpr ⟨d - n, mem_support_iff.mpr hd, Nat.sub_add_cancel h⟩
    · exact absurd rfl hd
  refine (sq_eq_sq₀ (p * X ^ n).l2Norm_nonneg p.l2Norm_nonneg).mp ?_
  rw [sq_l2Norm_eq_sum_of_support_subset _ hsub, Finset.sum_map, sq_l2Norm]
  simp [addRightEmbedding_apply]

/-- Left multiplication by $X^n$ preserves the coefficient $\ell^2$ seminorm. -/
@[simp, grind =] theorem l2Norm_X_pow_mul (n : ℕ) (p : A[X]) : (X ^ n * p).l2Norm = p.l2Norm := by
  rw [X_pow_mul, l2Norm_mul_X_pow]

/-- Reflecting coefficients at index `N` preserves the coefficient $\ell^2$ seminorm. -/
@[simp, grind =] theorem l2Norm_reflect (p : A[X]) (N : ℕ) : (p.reflect N).l2Norm = p.l2Norm := by
  refine (sq_eq_sq₀ (p.reflect N).l2Norm_nonneg p.l2Norm_nonneg).mp ?_
  rw [sq_l2Norm, sq_l2Norm, reflect_support, ← Finset.map_eq_image, Finset.sum_map]
  simp

/-- Polynomial reversal $P^{\mathrm{rev}}(X) = X^{\deg P} P(1/X)$ preserves `l2Norm`. -/
@[simp, grind =]
theorem l2Norm_reverse (p : A[X]) : p.reverse.l2Norm = p.l2Norm := p.l2Norm_reflect p.natDegree

/-- A norm-preserving ring homomorphism preserves the coefficient $\ell^2$ seminorm. -/
theorem l2Norm_map {B : Type*} [SeminormedRing B] (p : A[X]) (f : A →+* B)
    (hf : ∀ x, ‖f x‖ = ‖x‖) : (p.map f).l2Norm = p.l2Norm := by
  refine (sq_eq_sq₀ (p.map f).l2Norm_nonneg p.l2Norm_nonneg).mp ?_
  rw [sq_l2Norm_eq_sum_of_support_subset _ (support_map_subset f p), sq_l2Norm]
  simp [hf]

/-- Minkowski's triangle inequality for the coefficient $\ell^2$ seminorm. -/
theorem l2Norm_add_le (p q : A[X]) : (p + q).l2Norm ≤ p.l2Norm + q.l2Norm := by
  classical
  let s := p.support ∪ q.support
  have hp := p.sq_l2Norm_eq_sum_of_support_subset (s := s) Finset.subset_union_left
  have hq := q.sq_l2Norm_eq_sum_of_support_subset (s := s) Finset.subset_union_right
  have hcs : ∑ k ∈ s, ‖p.coeff k‖ * ‖q.coeff k‖ ≤ p.l2Norm * q.l2Norm := by
    have h0 : 0 ≤ ∑ k ∈ s, ‖p.coeff k‖ * ‖q.coeff k‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← sq_le_sq₀ h0 (mul_nonneg p.l2Norm_nonneg q.l2Norm_nonneg), mul_pow, hp, hq]
    exact Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ ‖p.coeff k‖) (fun k ↦ ‖q.coeff k‖)
  rw [← sq_le_sq₀ (p + q).l2Norm_nonneg (add_nonneg p.l2Norm_nonneg q.l2Norm_nonneg)]
  calc
    (p + q).l2Norm ^ 2 = ∑ k ∈ s, ‖(p + q).coeff k‖ ^ 2 :=
        sq_l2Norm_eq_sum_of_support_subset _ support_add
    _ ≤ ∑ k ∈ s, (‖p.coeff k‖ + ‖q.coeff k‖) ^ 2 := by
        gcongr with k; exact coeff_add p q k ▸ norm_add_le _ _
    _ = (∑ k ∈ s, ‖p.coeff k‖ ^ 2) + 2 * (∑ k ∈ s, ‖p.coeff k‖ * ‖q.coeff k‖) +
          ∑ k ∈ s, ‖q.coeff k‖ ^ 2 := by
        simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (p.l2Norm + q.l2Norm) ^ 2 := by nlinarith

/-- Subadditivity of the coefficient $\ell^2$ seminorm on differences. -/
theorem l2Norm_sub_le (p q : A[X]) : (p - q).l2Norm ≤ p.l2Norm + q.l2Norm := by
  simpa only [sub_eq_add_neg, l2Norm_neg] using l2Norm_add_le p (-q)

/-- Finite-sum triangle inequality for the coefficient $\ell^2$ seminorm. -/
theorem l2Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → A[X]) :
    (∑ i ∈ s, f i).l2Norm ≤ ∑ i ∈ s, (f i).l2Norm :=
  s.le_sum_of_subadditive l2Norm l2Norm_zero.le l2Norm_add_le f

/-- Scalar homogeneity of `Polynomial.l2Norm` under a norm-multiplicative scalar action. -/
theorem l2Norm_smul {R : Type*} [SeminormedRing R] [Module R A] [NormSMulClass R A]
    (c : R) (p : A[X]) : (c • p).l2Norm = ‖c‖ * p.l2Norm := by
  refine (sq_eq_sq₀ (c • p).l2Norm_nonneg (mul_nonneg (norm_nonneg c) p.l2Norm_nonneg)).mp ?_
  rw [sq_l2Norm_eq_sum_of_support_subset _ (support_smul c p), mul_pow, sq_l2Norm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, norm_smul, mul_pow]

/-- Left multiplication by a constant polynomial scales `l2Norm` by the norm of the constant. -/
@[simp, grind =]
theorem l2Norm_C_mul [NormMulClass A] (c : A) (p : A[X]) : (C c * p).l2Norm = ‖c‖ * p.l2Norm := by
  rw [← smul_eq_C_mul, l2Norm_smul]

/-- Each coefficient seminorm is bounded above by the coefficient $\ell^2$ seminorm. -/
theorem norm_coeff_le_l2Norm (p : A[X]) (k : ℕ) : ‖p.coeff k‖ ≤ p.l2Norm := by
  rw [← sq_le_sq₀ (norm_nonneg _) p.l2Norm_nonneg, sq_l2Norm]
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun j ↦ ‖p.coeff j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk
  · rw [notMem_support_iff.mp hk, norm_zero, sq, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The coefficient supremum seminorm is at most the coefficient $\ell^2$ seminorm. -/
theorem supNorm_le_l2Norm (p : A[X]) : p.supNorm ≤ p.l2Norm := by
  obtain ⟨k, hk⟩ := p.exists_eq_supNorm
  exact hk ▸ p.norm_coeff_le_l2Norm k

/-- The coefficient $\ell^2$ seminorm is at most the coefficient $\ell^1$ seminorm. -/
theorem l2Norm_le_l1Norm (p : A[X]) : p.l2Norm ≤ p.l1Norm := by
  rw [← sq_le_sq₀ p.l2Norm_nonneg p.l1Norm_nonneg, sq_l2Norm, l1Norm_eq_sum_support]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- If all coefficients of `p` above degree `d` vanish, then
$\|p\|_2 \le \sqrt{d + 1}\,\|p\|_\infty$. -/
theorem l2Norm_le_sqrt_add_one_mul_supNorm {p : A[X]} {d : ℕ} (h : ∀ k > d, p.coeff k = 0) :
    p.l2Norm ≤ √((d : ℝ) + 1) * p.supNorm := by
  rw [← sq_le_sq₀ p.l2Norm_nonneg (mul_nonneg (Real.sqrt_nonneg _) p.supNorm_nonneg),
    p.sq_l2Norm_eq_sum_of_support_subset (support_subset_range_succ_of_coeff_eq_zero h),
    mul_pow, Real.sq_sqrt (by positivity)]
  exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (p.le_supNorm k) 2).trans_eq
    (by simp)

/-- Degree-bounded form of `Polynomial.l2Norm_le_sqrt_add_one_mul_supNorm`. -/
theorem l2Norm_le_sqrt_add_one_mul_supNorm_of_degree_le {p : A[X]} {d : ℕ} (h : p.degree ≤ d) :
    p.l2Norm ≤ √((d : ℝ) + 1) * p.supNorm :=
  l2Norm_le_sqrt_add_one_mul_supNorm fun _ hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt h (Nat.cast_lt.mpr hk))

/-- Cauchy–Schwarz bound $\|p\|_1 \le \sqrt{d + 1}\,\|p\|_2$ when coefficients above `d` vanish. -/
theorem l1Norm_le_sqrt_add_one_mul_l2Norm {p : A[X]} {d : ℕ} (h : ∀ k > d, p.coeff k = 0) :
    p.l1Norm ≤ √((d : ℝ) + 1) * p.l2Norm := by
  have hsub := support_subset_range_succ_of_coeff_eq_zero h
  rw [← sq_le_sq₀ p.l1Norm_nonneg (mul_nonneg (Real.sqrt_nonneg _) p.l2Norm_nonneg),
    p.l1Norm_eq_sum_of_support_subset hsub, mul_pow, Real.sq_sqrt (by positivity),
    p.sq_l2Norm_eq_sum_of_support_subset hsub]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (d + 1))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖p.coeff k‖)

/-- Degree-bounded form of `Polynomial.l1Norm_le_sqrt_add_one_mul_l2Norm`. -/
theorem l1Norm_le_sqrt_add_one_mul_l2Norm_of_degree_le {p : A[X]} {d : ℕ} (h : p.degree ≤ d) :
    p.l1Norm ≤ √((d : ℝ) + 1) * p.l2Norm :=
  l1Norm_le_sqrt_add_one_mul_l2Norm fun _ hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt h (Nat.cast_lt.mpr hk))

end L2Seminorm

section L2Normed

variable {A : Type*} [NormedRing A]

/-- Over a normed ring, `p.l2Norm = 0` if and only if `p = 0`. -/
@[simp, grind =] theorem l2Norm_eq_zero_iff {p : A[X]} : p.l2Norm = 0 ↔ p = 0 :=
  ⟨fun hp ↦ by
    ext k
    exact norm_eq_zero.mp
      (le_antisymm ((p.norm_coeff_le_l2Norm k).trans_eq hp) (norm_nonneg _)),
    fun h ↦ h ▸ l2Norm_zero⟩

/-- Over a normed ring, `p.l2Norm` is strictly positive if and only if `p ≠ 0`. -/
theorem l2Norm_pos_iff {p : A[X]} : 0 < p.l2Norm ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, l2Norm_eq_zero_iff]
  exact ⟨And.right, fun h ↦ ⟨p.l2Norm_nonneg, h⟩⟩

end L2Normed

section L2Complex

/-- Coefficientwise complex conjugation preserves `Polynomial.l2Norm` on $\mathbb{C}[X]$. -/
@[simp, grind =]
theorem l2Norm_map_starRingEnd (p : ℂ[X]) : (p.map (starRingEnd ℂ)).l2Norm = p.l2Norm :=
  p.l2Norm_map (starRingEnd ℂ) Complex.norm_conj

/-- **Parseval's identity** for complex polynomials:
$\|p\|_2^2 = \frac{1}{2\pi} \int_0^{2\pi} |p(e^{i\theta})|^2\,d\theta$. -/
theorem sq_l2Norm_eq_circleAverage (p : ℂ[X]) :
    p.l2Norm ^ 2 = Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 :=
  p.sq_l2Norm.trans p.sum_sq_norm_coeff_eq_circleAverage

end L2Complex

/-! ### Unit-Circle Supremum Norm, Maximum Modulus, and Visser's Inequality -/

section CircleSupNorm

/-- The unit-circle supremum norm $\|p\|_{\mathbb{T}} = \sup_{|z|=1} |p(z)|$ on $\mathbb{C}[X]$. -/
@[expose]
def circleSupNorm (p : ℂ[X]) : ℝ := sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1)

/-- Unfolding equation for `Polynomial.circleSupNorm`. -/
theorem circleSupNorm_def (p : ℂ[X]) :
    p.circleSupNorm = sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) := rfl

private lemma sphere_zero_one_nonempty : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩

/-- On the compact unit circle, `|p(z)|` attains `p.circleSupNorm` as a greatest element. -/
theorem isGreatest_circleSupNorm (p : ℂ[X]) :
    IsGreatest ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) p.circleSupNorm := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.sphere 0 1) :=
    (isCompact_sphere (0 : ℂ) 1).image p.continuous.norm
  exact ⟨hcomp.sSup_mem (sphere_zero_one_nonempty.image _), fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Every complex polynomial attains its unit-circle supremum norm on `Metric.sphere (0 : ℂ) 1`. -/
theorem exists_mem_sphere_norm_eval_eq_circleSupNorm (p : ℂ[X]) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1, ‖p.eval z‖ = p.circleSupNorm :=
  p.isGreatest_circleSupNorm.1

/-- Every complex polynomial attains its unit-circle supremum norm at some `z : ℂ` with
`‖z‖ = 1`. -/
theorem exists_norm_eq_one_norm_eval_eq_circleSupNorm (p : ℂ[X]) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖p.eval z‖ = p.circleSupNorm := by
  obtain ⟨z, hz, heq⟩ := p.exists_mem_sphere_norm_eval_eq_circleSupNorm
  exact ⟨z, mem_sphere_zero_iff_norm.mp hz, heq⟩

/-- Pointwise bound on `Metric.sphere (0 : ℂ) 1` by `p.circleSupNorm`. -/
theorem norm_eval_le_circleSupNorm {p : ℂ[X]} {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖p.eval z‖ ≤ p.circleSupNorm :=
  p.isGreatest_circleSupNorm.2 ⟨z, hz, rfl⟩

/-- Pointwise bound on the unit circle `‖z‖ = 1` by `p.circleSupNorm`. -/
theorem norm_eval_le_circleSupNorm_of_norm_eq_one {p : ℂ[X]} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖ ≤ p.circleSupNorm :=
  norm_eval_le_circleSupNorm (mem_sphere_zero_iff_norm.mpr hz)

/-- Upper-bound characterization of `Polynomial.circleSupNorm`: `p.circleSupNorm ≤ M` if and only if
`‖p.eval z‖ ≤ M` for all `z : ℂ` with `‖z‖ = 1`. -/
theorem circleSupNorm_le_iff {p : ℂ[X]} {M : ℝ} :
    p.circleSupNorm ≤ M ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ M := by
  refine ⟨fun h z hz ↦ (norm_eval_le_circleSupNorm_of_norm_eq_one hz).trans h, fun h ↦ ?_⟩
  refine csSup_le (sphere_zero_one_nonempty.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_sphere_zero_iff_norm.mp hz)

/-- Real-angle formula $\|p\|_{\mathbb{T}} = \sup_{\theta \in \mathbb{R}} |p(e^{i\theta})|$. -/
theorem circleSupNorm_eq_sSup_exp (p : ℂ[X]) :
    p.circleSupNorm = sSup (Set.range fun θ : ℝ ↦ ‖p.eval (Complex.exp (θ * Complex.I))‖) := by
  apply congrArg sSup
  ext y
  simp only [Set.mem_image, mem_sphere_zero_iff_norm, Set.mem_range]
  refine ⟨?_, fun ⟨θ, hθ⟩ ↦ ⟨_, Complex.norm_exp_ofReal_mul_I θ, hθ⟩⟩
  rintro ⟨z, hz, rfl⟩
  have hexp := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at hexp
  exact ⟨z.arg, congrArg (fun w ↦ ‖p.eval w‖) hexp⟩

local instance instFactTwoPiPosNorm : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Equivalence of `Polynomial.circleSupNorm` with `‖p.toAddCircle‖` on `AddCircle (2 * π)`. -/
theorem circleSupNorm_eq_norm_toAddCircle (p : ℂ[X]) : p.circleSupNorm = ‖p.toAddCircle‖ := by
  apply le_antisymm
  · rw [circleSupNorm_eq_sSup_exp]
    refine csSup_le ⟨‖p.eval (Complex.exp ((0 : ℝ) * Complex.I))‖, 0, rfl⟩ ?_
    rintro _ ⟨θ, rfl⟩
    have hθ : p.eval (Complex.exp (θ * Complex.I)) = p.toAddCircle (θ : AddCircle (2 * π)) := by
      simp [toAddCircle, AddCircle.toCircle, Circle.exp, mul_comm]; rfl
    dsimp only; rw [hθ]
    exact ContinuousMap.norm_coe_le_norm p.toAddCircle (θ : AddCircle (2 * π))
  · refine (ContinuousMap.norm_le _ ?_).mpr fun c ↦ ?_
    · exact (norm_nonneg (p.eval 1)).trans (norm_eval_le_circleSupNorm_of_norm_eq_one norm_one)
    · simpa [toAddCircle] using
        norm_eval_le_circleSupNorm_of_norm_eq_one (p := p) (Circle.norm_coe c.toCircle)

/-- The unit-circle supremum norm of the zero polynomial is zero. -/
@[simp, grind =] theorem circleSupNorm_zero : (0 : ℂ[X]).circleSupNorm = 0 := by
  simp [circleSupNorm_eq_norm_toAddCircle]

/-- The unit-circle supremum norm is nonnegative. -/
theorem circleSupNorm_nonneg (p : ℂ[X]) : 0 ≤ p.circleSupNorm := by
  rw [circleSupNorm_eq_norm_toAddCircle]; exact norm_nonneg _

/-- The unit-circle supremum norm of a constant polynomial equals the modulus of that constant. -/
@[simp, grind =] theorem circleSupNorm_C (c : ℂ) : (C c).circleSupNorm = ‖c‖ :=
  le_antisymm (circleSupNorm_le_iff.mpr fun _ _ ↦ by simp)
    (by simpa using norm_eval_le_circleSupNorm_of_norm_eq_one (p := C c) norm_one)

/-- The unit-circle supremum norm of a monomial equals the modulus of its coefficient. -/
@[simp, grind =]
theorem circleSupNorm_monomial (n : ℕ) (c : ℂ) : (monomial n c).circleSupNorm = ‖c‖ :=
  le_antisymm (circleSupNorm_le_iff.mpr fun _ hz ↦ by simp [hz])
    (by simpa using norm_eval_le_circleSupNorm_of_norm_eq_one (p := monomial n c) norm_one)

/-- The constant polynomial $1 \in \mathbb{C}[X]$ has unit-circle supremum norm $1$. -/
@[simp, grind =] theorem circleSupNorm_one : (1 : ℂ[X]).circleSupNorm = 1 := by
  rw [← C_1, circleSupNorm_C, norm_one]

/-- The indeterminate $X \in \mathbb{C}[X]$ has unit-circle supremum norm $1$. -/
@[simp, grind =] theorem circleSupNorm_X : (X : ℂ[X]).circleSupNorm = 1 := by
  rw [← monomial_one_one_eq_X, circleSupNorm_monomial, norm_one]

/-- Every monomial power $X^n \in \mathbb{C}[X]$ has unit-circle supremum norm $1$. -/
@[simp, grind =] theorem circleSupNorm_X_pow (n : ℕ) : (X ^ n : ℂ[X]).circleSupNorm = 1 := by
  rw [← monomial_one_right_eq_X_pow, circleSupNorm_monomial, norm_one]

/-- Negating a complex polynomial preserves its unit-circle supremum norm. -/
@[simp, grind =] theorem circleSupNorm_neg (p : ℂ[X]) : (-p).circleSupNorm = p.circleSupNorm := by
  simp [circleSupNorm_eq_norm_toAddCircle]

/-- Scalar homogeneity of `Polynomial.circleSupNorm` over any normed scalar field acting on `ℂ`. -/
theorem circleSupNorm_smul {K : Type*} [NormedField K] [NormedAlgebra K ℂ] (c : K) (p : ℂ[X]) :
    (c • p).circleSupNorm = ‖c‖ * p.circleSupNorm := by
  refine le_antisymm (circleSupNorm_le_iff.mpr fun z hz ↦ ?_) ?_
  · rw [eval_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_eval_le_circleSupNorm_of_norm_eq_one hz) (norm_nonneg c)
  · obtain ⟨z, hz, heq⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
    rw [← heq, ← norm_smul, ← eval_smul]
    exact norm_eval_le_circleSupNorm_of_norm_eq_one hz

/-- Left multiplication by a constant polynomial scales `circleSupNorm` by the modulus of the
constant. -/
@[simp, grind =] theorem circleSupNorm_C_mul (c : ℂ) (p : ℂ[X]) :
    (C c * p).circleSupNorm = ‖c‖ * p.circleSupNorm := by rw [← smul_eq_C_mul, circleSupNorm_smul]

/-- Multiplying by $X^n$ preserves the unit-circle supremum norm. -/
@[simp, grind =] theorem circleSupNorm_mul_X_pow (p : ℂ[X]) (n : ℕ) :
    (p * X ^ n).circleSupNorm = p.circleSupNorm := by
  refine le_antisymm (circleSupNorm_le_iff.mpr fun z hz ↦ ?_) ?_
  · simpa [hz] using norm_eval_le_circleSupNorm_of_norm_eq_one (p := p) hz
  · obtain ⟨z, hz, heq⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
    have h := norm_eval_le_circleSupNorm_of_norm_eq_one (p := p * X ^ n) hz
    rwa [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, mul_one, heq] at h

/-- Triangle inequality for the unit-circle supremum norm. -/
theorem circleSupNorm_add_le (p q : ℂ[X]) :
    (p + q).circleSupNorm ≤ p.circleSupNorm + q.circleSupNorm := by
  simp only [circleSupNorm_eq_norm_toAddCircle, map_add]; exact norm_add_le _ _

/-- Difference triangle inequality for the unit-circle supremum norm. -/
theorem circleSupNorm_sub_le (p q : ℂ[X]) :
    (p - q).circleSupNorm ≤ p.circleSupNorm + q.circleSupNorm := by
  simpa only [sub_eq_add_neg, circleSupNorm_neg] using circleSupNorm_add_le p (-q)

/-- Submultiplicativity of the unit-circle supremum norm. -/
theorem circleSupNorm_mul_le (p q : ℂ[X]) :
    (p * q).circleSupNorm ≤ p.circleSupNorm * q.circleSupNorm := by
  simp only [circleSupNorm_eq_norm_toAddCircle, map_mul]; exact norm_mul_le _ _

/-- Power submultiplicativity of the unit-circle supremum norm. -/
theorem circleSupNorm_pow_le (p : ℂ[X]) (n : ℕ) :
    (p ^ n).circleSupNorm ≤ p.circleSupNorm ^ n := by
  simp only [circleSupNorm_eq_norm_toAddCircle, map_pow]; exact norm_pow_le _ n

/-- Parseval comparison $\|p\|_2 \le \|p\|_{\mathbb{T}}$. -/
theorem l2Norm_le_circleSupNorm (p : ℂ[X]) : p.l2Norm ≤ p.circleSupNorm := by
  rw [← sq_le_sq₀ p.l2Norm_nonneg p.circleSupNorm_nonneg, sq_l2Norm_eq_circleAverage]
  have hcont : Continuous fun θ : ℝ ↦ ‖p.eval (circleMap 0 1 θ)‖ ^ 2 := by fun_prop
  have hint : CircleIntegrable (fun z : ℂ ↦ ‖p.eval z‖ ^ 2) 0 1 :=
    (circleIntegrable_def _ 0 1).mpr (hcont.intervalIntegrable 0 (2 * π))
  have hle : ∀ z ∈ Metric.sphere (0 : ℂ) |1|, ‖p.eval z‖ ^ 2 ≤ p.circleSupNorm ^ 2 := fun z hz ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le_circleSupNorm (by simpa using hz)) 2
  exact (Real.circleAverage_mono hint (circleIntegrable_const _ 0 1) hle).trans_eq
    (Real.circleAverage_const _ 0 1)

/-- The unit-circle supremum norm vanishes if and only if the polynomial is zero. -/
@[simp, grind =] theorem circleSupNorm_eq_zero_iff {p : ℂ[X]} : p.circleSupNorm = 0 ↔ p = 0 :=
  ⟨fun hp ↦ l2Norm_eq_zero_iff.mp (le_antisymm (p.l2Norm_le_circleSupNorm.trans_eq hp)
    p.l2Norm_nonneg), fun h ↦ h ▸ circleSupNorm_zero⟩

/-- The unit-circle supremum norm is strictly positive if and only if the polynomial is nonzero. -/
theorem circleSupNorm_pos_iff {p : ℂ[X]} : 0 < p.circleSupNorm ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, circleSupNorm_eq_zero_iff]
  exact ⟨And.right, fun h ↦ ⟨p.circleSupNorm_nonneg, h⟩⟩

/-- Coefficientwise complex conjugation preserves the unit-circle supremum norm. -/
@[simp, grind =] theorem circleSupNorm_map_starRingEnd (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).circleSupNorm = p.circleSupNorm := by
  have hle : ∀ q : ℂ[X], (q.map (starRingEnd ℂ)).circleSupNorm ≤ q.circleSupNorm := fun q ↦ by
    refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    have hev : (q.map (starRingEnd ℂ)).eval z = starRingEnd ℂ (q.eval (starRingEnd ℂ z)) := by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp [hf, hg]
      | monomial k c => simp
    rw [hev, Complex.norm_conj]
    exact norm_eval_le_circleSupNorm_of_norm_eq_one (by simpa using hz)
  have hinv : (p.map (starRingEnd ℂ)).map (starRingEnd ℂ) = p := by ext k; simp
  exact le_antisymm (hle p) (by simpa [hinv] using hle (p.map (starRingEnd ℂ)))

/-- Reflection at `N` preserves `circleSupNorm` when all coefficients above `N` vanish. -/
theorem circleSupNorm_reflect {p : ℂ[X]} {N : ℕ} (hN : ∀ k > N, p.coeff k = 0) :
    (p.reflect N).circleSupNorm = p.circleSupNorm := by
  have hdeg : p.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.mpr hN
  have hp_eval : ∀ {z : ℂ}, ‖z‖ = 1 → ‖(p.reflect N).eval z⁻¹‖ = ‖p.eval z‖ := fun {z} hz ↦ by
    let : Invertible z := invertibleOfNonzero (norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero))
    have hid := eval₂_reflect_mul_pow (RingHom.id ℂ) z N p hdeg
    simp only [eval₂_id, invOf_eq_inv] at hid
    simpa [norm_mul, norm_pow, hz] using congrArg norm hid
  refine le_antisymm (circleSupNorm_le_iff.mpr fun z hz ↦ ?_)
    (circleSupNorm_le_iff.mpr fun z hz ↦ ?_)
  · have hzinv : ‖z⁻¹‖ = 1 := by simp [hz]
    rw [← inv_inv z, hp_eval hzinv]
    exact norm_eval_le_circleSupNorm_of_norm_eq_one hzinv
  · rw [← hp_eval hz]
    exact norm_eval_le_circleSupNorm_of_norm_eq_one (by simp [hz])

/-- Polynomial reversal $P^{\mathrm{rev}}(X) = X^{\deg P} P(1/X)$ preserves `circleSupNorm`. -/
@[simp, grind =]
theorem circleSupNorm_reverse (p : ℂ[X]) : p.reverse.circleSupNorm = p.circleSupNorm :=
  circleSupNorm_reflect fun _ hk ↦ coeff_eq_zero_of_natDegree_lt hk

/-- **Maximum modulus principle on the closed unit disk**: $|p(z)| \le \|p\|_{\mathbb{T}}$ for
$|z| \le 1$. -/
theorem norm_eval_le_circleSupNorm_of_norm_le_one {p : ℂ[X]} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ p.circleSupNorm := by
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (Polynomial.differentiable p).diffContOnCl (fun w hw ↦ ?_) hcl
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
  exact norm_eval_le_circleSupNorm hw

/-- The supremum of `|p(z)|` over `{z : ℂ | ‖z‖ ≤ 1}` coincides with `p.circleSupNorm`. -/
theorem sSup_norm_eval_closedBall_eq_circleSupNorm (p : ℂ[X]) :
    sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Metric.closedBall 0 1) = p.circleSupNorm := by
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, by simp⟩) ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact norm_eval_le_circleSupNorm_of_norm_le_one (mem_closedBall_zero_iff.mp hz)
  · exact csSup_le_csSup ((isCompact_closedBall (0 : ℂ) 1).image p.continuous.norm).bddAbove
      (sphere_zero_one_nonempty.image _) (Set.image_mono Metric.sphere_subset_closedBall)

/-- Unit-circle evaluation bound $\|p\|_{\mathbb{T}} \le \|p\|_1$. -/
theorem circleSupNorm_le_l1Norm (p : ℂ[X]) : p.circleSupNorm ≤ p.l1Norm :=
  circleSupNorm_le_iff.mpr fun z hz ↦ by simpa [hz] using p.norm_eval_le_l1Norm_mul z

/-- Coefficient supremum bound $\|p\|_\infty \le \|p\|_{\mathbb{T}}$. -/
theorem supNorm_le_circleSupNorm (p : ℂ[X]) : p.supNorm ≤ p.circleSupNorm :=
  p.supNorm_le_l2Norm.trans p.l2Norm_le_circleSupNorm

/-- Cauchy's coefficient inequality $|a_k| \le \|p\|_{\mathbb{T}}$. -/
theorem norm_coeff_le_circleSupNorm (p : ℂ[X]) (k : ℕ) : ‖p.coeff k‖ ≤ p.circleSupNorm :=
  (p.le_supNorm k).trans p.supNorm_le_circleSupNorm

/-- **Landau's inequality** in terms of `Polynomial.l2Norm`: $M(p) \le \|p\|_2$. -/
theorem mahlerMeasure_le_l2Norm (p : ℂ[X]) : p.mahlerMeasure ≤ p.l2Norm :=
  p.mahlerMeasure_le_sqrt_sum_sq_norm_coeff

/-- Mahler measure bound $M(p) \le \|p\|_{\mathbb{T}}$. -/
theorem mahlerMeasure_le_circleSupNorm (p : ℂ[X]) : p.mahlerMeasure ≤ p.circleSupNorm :=
  p.mahlerMeasure_le_l2Norm.trans p.l2Norm_le_circleSupNorm

/-- **Visser's peripheral coefficient inequality**: if $n \ge 1$ and $p \in \mathbb{C}[X]$ has
$a_k = 0$ for all $k > n$, then $|a_0| + |a_n| \le \|p\|_{\mathbb{T}}$. -/
theorem norm_coeff_zero_add_norm_coeff_le_circleSupNorm {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) :
    ‖p.coeff 0‖ + ‖p.coeff n‖ ≤ p.circleSupNorm := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ω : ℂ := Complex.exp (((2 * π / n : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω_pow_n : ω ^ n = 1 := by
    rw [← Complex.exp_natCast_mul, show (n : ℂ) * (((2 * π / n : ℝ) : ℂ) * Complex.I) =
      2 * π * Complex.I by push_cast; field_simp [Nat.cast_ne_zero.mpr hn0],
      Complex.exp_two_pi_mul_I]
  have hgeom : ∀ k : ℕ, 1 ≤ k → k < n → ∑ j ∈ Finset.range n, (ω ^ k) ^ j = 0 := fun k hk1 hkn ↦ by
    have hne1 : ω ^ k ≠ 1 := by
      rw [← Complex.exp_natCast_mul, Ne, Complex.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      have hreal : (k : ℝ) * (2 * π / n) = (m : ℝ) * (2 * π) := by
        simpa [mul_assoc] using congrArg Complex.im hm
      have hk_eq : (k : ℝ) = (m : ℝ) * n := by
        field_simp [Nat.cast_ne_zero.mpr hn0, Real.pi_ne_zero] at hreal; linarith
      rcases le_or_gt m 0 with hm0 | hm1
      · nlinarith [(Int.cast_nonpos.mpr hm0 : (m : ℝ) ≤ 0), (Nat.cast_pos.mpr hk1 : (0 : ℝ) < k),
          Nat.cast_nonneg (α := ℝ) n]
      · nlinarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m), (Nat.cast_lt.mpr hkn : (k : ℝ) < n)]
    rw [geom_sum_eq hne1, ← pow_mul, mul_comm k n, pow_mul, hω_pow_n, one_pow, sub_self, zero_div]
  have hsub := support_subset_range_succ_of_coeff_eq_zero hdeg
  have havg : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖p.coeff 0 + p.coeff n * ζ ^ n‖ ≤ p.circleSupNorm := fun ζ hζ ↦ by
    have hid : ∑ j ∈ Finset.range n, p.eval (ζ * ω ^ j) =
        (n : ℂ) * (p.coeff 0 + p.coeff n * ζ ^ n) := by
      have heval : ∀ w : ℂ, p.eval w = ∑ k ∈ Finset.range (n + 1), p.coeff k * w ^ k := fun w ↦ by
        rw [eval_eq_sum, sum_eq_of_subset _ (fun _ ↦ by simp) hsub]
      simp_rw [heval]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range n, p.coeff k * (ζ * ω ^ j) ^ k =
            p.coeff k * ζ ^ k * ∑ j ∈ Finset.range n, (ω ^ k) ^ j := fun k _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul, mul_comm j k, pow_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
      obtain _ | m := n; · omega
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi ↦ by
        rw [hgeom (i + 1) (by omega) (by rw [Finset.mem_range] at hi; omega), mul_zero]]
      rw [zero_add, pow_zero, mul_one, pow_zero, hω_pow_n]; simp [mul_add]; ring
    refine le_of_mul_le_mul_left ?_ hn_pos
    rw [← Complex.norm_natCast, ← norm_mul, ← hid]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      norm_eval_le_circleSupNorm_of_norm_eq_one (by simp [hζ, hω_norm])).trans_eq (by simp))
  by_cases ha0 : p.coeff 0 = 0
  · simpa [ha0] using havg 1 norm_one
  · by_cases han : p.coeff n = 0
    · simpa [han] using havg 1 norm_one
    · let u : ℂ := (p.coeff 0 / ‖p.coeff 0‖) * (‖p.coeff n‖ / p.coeff n)
      have hu_norm : ‖u‖ = 1 := by
        simp [u, div_self (norm_ne_zero_iff.mpr ha0), div_self (norm_ne_zero_iff.mpr han)]
      let ζ : ℂ := Complex.exp (((u.arg / n : ℝ) : ℂ) * Complex.I)
      have hζ_pow : ζ ^ n = u := by
        have hexp := Complex.norm_mul_exp_arg_mul_I u
        rw [hu_norm, Complex.ofReal_one, one_mul] at hexp
        rwa [← Complex.exp_natCast_mul, show (n : ℂ) * (((u.arg / n : ℝ) : ℂ) * Complex.I) =
          (u.arg : ℂ) * Complex.I by push_cast; field_simp [Nat.cast_ne_zero.mpr hn0]]
      have h0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr ha0
      have halign : ‖p.coeff 0 + p.coeff n * u‖ = ‖p.coeff 0‖ + ‖p.coeff n‖ := by
        have hsum_eq : p.coeff 0 + p.coeff n * u =
            (p.coeff 0 / ‖p.coeff 0‖) * ((‖p.coeff 0‖ + ‖p.coeff n‖ : ℝ) : ℂ) := by
          dsimp only [u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr h0_pos.ne', han]
        rw [hsum_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h0_pos.le,
          div_self h0_pos.ne', one_mul, Complex.norm_of_nonneg (by positivity)]
      rw [← halign, ← hζ_pow]
      exact havg ζ (Complex.norm_exp_ofReal_mul_I _)

/-- **Visser's inequality** for the constant and leading coefficients of a nonzero complex
polynomial of degree at least `1`: `‖p.coeff 0‖ + ‖p.leadingCoeff‖ ≤ p.circleSupNorm`. -/
theorem norm_coeff_zero_add_norm_leadingCoeff_le_circleSupNorm {p : ℂ[X]} (hp : p ≠ 0)
    (hn : 1 ≤ p.natDegree) :
    ‖p.coeff 0‖ + ‖p.leadingCoeff‖ ≤ p.circleSupNorm := by
  rw [leadingCoeff]
  refine norm_coeff_zero_add_norm_coeff_le_circleSupNorm hn fun k hk ↦ ?_
  by_contra hne
  exact not_le_of_gt hk
    (p.natDegree_eq_support_max' hp ▸ Finset.le_max' p.support k (mem_support_iff.mpr hne))

end CircleSupNorm

/-! ### Hadamard Determinant Inequality and Mahler's Discriminant–Separation Bounds -/

section MahlerDiscriminantSeparation

/-- **Pairwise chord bound**: $|z - w| \le 2 \max(1, |z|) \max(1, |w|)$ for all
$z, w \in \mathbb{C}$. -/
theorem norm_sub_le_two_mul_max_one_mul_max_one (z w : ℂ) :
    ‖z - w‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by
  have h1 : 1 ≤ max 1 ‖z‖ * max 1 ‖w‖ :=
    one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖z‖) (le_max_left 1 ‖w‖)
  have hzw : 0 ≤ (max 1 ‖z‖ - 1) * (max 1 ‖w‖ - 1) :=
    mul_nonneg (sub_nonneg.mpr (le_max_left 1 ‖z‖)) (sub_nonneg.mpr (le_max_left 1 ‖w‖))
  have htri : ‖z - w‖ ≤ max 1 ‖z‖ + max 1 ‖w‖ :=
    (norm_sub_le z w).trans (add_le_add (le_max_right 1 ‖z‖) (le_max_right 1 ‖w‖))
  linarith

private lemma norm_det_le_prod_row_l2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ≤ ∏ i : Fin n, √(∑ j : Fin n, ‖M i j‖ ^ 2) := by
  let b₀ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℂ
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦ WithLp.toLp 2 (M i)
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
  have hM : Mᵀ = b₀.toBasis.toMatrix f := by ext j i; simp [b₀, f, Module.Basis.toMatrix_apply]
  have hcomp : b₀.toBasis.toMatrix f = b₀.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix f :=
    (Module.Basis.toMatrix_mul_toMatrix b₀.toBasis b.toBasis f).symm
  have hdet_u : ‖(b₀.toBasis.toMatrix b.toBasis).det‖ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp (b₀.toMatrix_orthonormalBasis_mem_unitary b)
    have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ ‖A.det‖) hu
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, norm_mul,
      norm_star, Matrix.det_one, norm_one] at h1
    rw [OrthonormalBasis.coe_toBasis]; nlinarith [norm_nonneg (b₀.toBasis.toMatrix b).det]
  have hdet_b : (b.toBasis.toMatrix f).det = ∏ i : Fin n, ⟪b i, f i⟫_ℂ := by
    rw [← Module.Basis.det_apply, InnerProductSpace.gramSchmidtOrthonormalBasis_det]
  calc
    ‖M.det‖ = ‖(b₀.toBasis.toMatrix b.toBasis).det‖ * ‖(b.toBasis.toMatrix f).det‖ := by
      rw [← Matrix.det_transpose, hM, hcomp, Matrix.det_mul, norm_mul]
    _ = ∏ i : Fin n, ‖⟪b i, f i⟫_ℂ‖ := by rw [hdet_u, one_mul, hdet_b, norm_prod]
    _ ≤ ∏ i : Fin n, (‖b i‖ * ‖f i‖) := by gcongr with i; exact norm_inner_le_norm (b i) (f i)
    _ = ∏ i : Fin n, √(∑ j : Fin n, ‖M i j‖ ^ 2) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [b.orthonormal.1 i, one_mul, EuclideanSpace.norm_eq]

private lemma three_mul_sum_range_sq_le_cube (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_vandermonde_div_sq_le_one {n : ℕ} (r : Fin n → ℂ) (m k : Fin n) :
    ‖r m ^ (k : ℕ) / ((max 1 ‖r m‖ ^ (n - 1) : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
  have hμ : 0 < max 1 ‖r m‖ ^ (n - 1) := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hr_le : ‖r m ^ (k : ℕ)‖ ≤ max 1 ‖r m‖ ^ (n - 1) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r m‖) _).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖r m‖) (Nat.le_sub_one_of_lt k.isLt))
  have hle1 : ‖r m ^ (k : ℕ) / ((max 1 ‖r m‖ ^ (n - 1) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_of_nonneg hμ.le]; exact (div_le_one hμ).mpr hr_le
  nlinarith [norm_nonneg (r m ^ (k : ℕ) / ((max 1 ‖r m‖ ^ (n - 1) : ℝ) : ℂ))]

private lemma norm_det_vandermonde_le {n : ℕ} (r : Fin n → ℂ) :
    ‖(Matrix.vandermonde r).det‖ ≤ (√(n : ℝ)) ^ n * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1) := by
  let μ : Fin n → ℝ := fun m ↦ max 1 ‖r m‖ ^ (n - 1)
  have hμ_pos : ∀ m, 0 < μ m := fun m ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun m k ↦ r m ^ (k : ℕ) / (μ m : ℂ)
  have hVW : Matrix.vandermonde r = Matrix.diagonal (fun m ↦ (μ m : ℂ)) * W := by
    ext m k
    simp [W, Matrix.diagonal_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hμ_pos m).ne')]
  have hW_det : ‖W.det‖ ≤ (√(n : ℝ)) ^ n :=
    (norm_det_le_prod_row_l2 W).trans ((by gcongr with m; exact (Finset.sum_le_sum fun k _ ↦
      norm_vandermonde_div_sq_le_one r m k).trans_eq (by simp) :
      ∏ m : Fin n, √(∑ k : Fin n, ‖W m k‖ ^ 2) ≤ ∏ _m : Fin n, √(n : ℝ)).trans_eq (by simp))
  rw [hVW, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod, mul_comm,
    Finset.prod_congr rfl fun m _ ↦ Complex.norm_of_nonneg (hμ_pos m).le]
  exact mul_le_mul_of_nonneg_right hW_det (Finset.prod_nonneg fun m _ ↦ (hμ_pos m).le)

private lemma norm_det_vandermonde_le_of_ne {n : ℕ} (hn : 2 ≤ n) (r : Fin n → ℂ)
    {i j : Fin n} (hij : i ≠ j) :
    √3 * ‖(Matrix.vandermonde r).det‖ ≤
      ‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1) := by
  wlog hnorm : ‖r j‖ ≤ ‖r i‖ generalizing i j
  · rw [norm_sub_rev]; exact this hij.symm (le_of_not_ge hnorm)
  let V := Matrix.vandermonde r
  let V' := V.updateRow i (V i + (-1 : ℂ) • V j)
  have hdet_eq : V'.det = V.det := Matrix.det_updateRow_add_smul_self V hij (-1)
  let μ : Fin n → ℝ := fun m ↦ max 1 ‖r m‖ ^ (n - 1)
  have hμ_pos : ∀ m, 0 < μ m := fun m ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun m k ↦
    if m = i then (∑ s ∈ Finset.range (k : ℕ), r i ^ s * r j ^ ((k : ℕ) - 1 - s)) / (μ i : ℂ)
    else r m ^ (k : ℕ) / (μ m : ℂ)
  let d : Fin n → ℂ := fun m ↦ (if m = i then r i - r j else 1) * (μ m : ℂ)
  have hVW : V' = Matrix.diagonal d * W := by
    ext m k
    have hμm : (μ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_pos m).ne'
    by_cases hmi : m = i
    · subst hmi
      simp only [V', V, d, W, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        neg_one_mul, ← sub_eq_add_neg, Matrix.vandermonde_apply, Matrix.diagonal_mul, ↓reduceIte,
        Matrix.of_apply]
      rw [mul_assoc, mul_div_cancel₀ _ hμm, mul_comm (r m - r j), geom_sum₂_mul]
    · simp [V', V, d, W, hmi, Matrix.diagonal_mul, mul_div_cancel₀ _ hμm]
  have hprod_d : ∏ m : Fin n, d m = (r i - r j) * ∏ m : Fin n, (μ m : ℂ) := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrow_other : ∀ m : Fin n, m ≠ i → ∑ k : Fin n, ‖W m k‖ ^ 2 ≤ n := fun m hmi ↦
    (Finset.sum_le_sum fun k _ ↦ by
      simpa only [W, Matrix.of_apply, hmi, ↓reduceIte] using
        norm_vandermonde_div_sq_le_one r m k).trans_eq (by simp)
  have hrow_i : √3 * √(∑ k : Fin n, ‖W i k‖ ^ 2) ≤ √((n : ℝ) ^ 3) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hentry : ∀ k : Fin n, ‖W i k‖ ≤ (k : ℕ) := fun k ↦ by
      simp only [W, Matrix.of_apply, ↓reduceIte, norm_div, Complex.norm_of_nonneg (hμ_pos i).le]
      rw [div_le_iff₀ (hμ_pos i)]
      calc
        ‖∑ s ∈ Finset.range (k : ℕ), r i ^ s * r j ^ ((k : ℕ) - 1 - s)‖
          ≤ ∑ s ∈ Finset.range (k : ℕ), ‖r i ^ s * r j ^ ((k : ℕ) - 1 - s)‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range (k : ℕ), μ i := Finset.sum_le_sum fun s hs ↦ by
            rw [Finset.mem_range] at hs
            calc
              ‖r i ^ s * r j ^ ((k : ℕ) - 1 - s)‖
                = ‖r i‖ ^ s * ‖r j‖ ^ ((k : ℕ) - 1 - s) := by rw [norm_mul, norm_pow, norm_pow]
              _ ≤ ‖r i‖ ^ s * ‖r i‖ ^ ((k : ℕ) - 1 - s) := by gcongr
              _ = ‖r i‖ ^ ((k : ℕ) - 1) := by rw [← pow_add, show s + (k - 1 - s) = k - 1 by omega]
              _ ≤ max 1 ‖r i‖ ^ ((k : ℕ) - 1) :=
                pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r i‖) _
              _ ≤ μ i := pow_le_pow_right₀ (le_max_left 1 ‖r i‖) (by have := k.isLt; omega)
        _ = (k : ℕ) * μ i := by simp
    calc
      3 * ∑ k : Fin n, ‖W i k‖ ^ 2 ≤ 3 * ∑ k : Fin n, ((k : ℕ) : ℝ) ^ 2 := by
        gcongr with k; exact hentry k
      _ = 3 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) n]
      _ ≤ (n : ℝ) ^ 3 := three_mul_sum_range_sq_le_cube n
  have hexp_eq : √((n : ℝ) ^ 3) * (√(n : ℝ)) ^ (n - 1) = (n : ℝ) ^ (((n : ℝ) + 2) / 2) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine (sq_eq_sq₀ (by positivity) (Real.rpow_nonneg hn_pos.le _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (n - 1) 2, pow_mul,
      Real.sq_sqrt hn_pos.le, ← pow_add, show 3 + (n - 1) = n + 2 by omega]
    symm
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
      show ((n : ℝ) + 2) / 2 * (2 : ℕ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hW_det : √3 * ‖W.det‖ ≤ (n : ℝ) ^ (((n : ℝ) + 2) / 2) := by
    calc
      √3 * ‖W.det‖ ≤ √3 * ∏ m : Fin n, √(∑ k : Fin n, ‖W m k‖ ^ 2) := by
        gcongr; exact norm_det_le_prod_row_l2 W
      _ = (√3 * √(∑ k : Fin n, ‖W i k‖ ^ 2)) *
            ∏ m ∈ Finset.univ.erase i, √(∑ k : Fin n, ‖W m k‖ ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
      _ ≤ √((n : ℝ) ^ 3) * ∏ _m ∈ Finset.univ.erase i, √(n : ℝ) := by
        refine mul_le_mul hrow_i ?_ (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
        gcongr with m hm; exact hrow_other m (Finset.ne_of_mem_erase hm)
      _ = (n : ℝ) ^ (((n : ℝ) + 2) / 2) := by simp [hexp_eq]
  have hV_det : ‖V.det‖ = ‖r i - r j‖ * (∏ m : Fin n, μ m) * ‖W.det‖ := by
    rw [← hdet_eq, hVW, Matrix.det_mul, Matrix.det_diagonal, hprod_d, norm_mul, norm_mul, norm_prod]
    congr 2; exact Finset.prod_congr rfl fun m _ ↦ Complex.norm_of_nonneg (hμ_pos m).le
  calc
    √3 * ‖V.det‖ = ‖r i - r j‖ * (√3 * ‖W.det‖) * ∏ m : Fin n, μ m := by rw [hV_det]; ring
    _ ≤ ‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ∏ m : Fin n, μ m := by gcongr

private lemma norm_discr_eq_leadingCoeff_pow_mul_vandermonde {n : ℕ} {p : ℂ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree = n) {r : Fin n → ℂ} (hr : p.IsRootEnumeration r) :
    ‖p.discr‖ = ‖p.leadingCoeff‖ ^ (2 * n - 2) * ‖(Matrix.vandermonde r).det‖ ^ 2 := by
  subst hdeg
  have hp_fac : p = C p.leadingCoeff * ∏ i : Fin p.natDegree, (X - C (r i)) := by
    simpa using hr.map_eq_C_mul_prod_X_sub_C
  have hprod_deg : (∏ i : Fin p.natDegree, (X - C (r i))).natDegree = p.natDegree := by simp
  conv_lhs => rw [hp_fac]
  rw [TauCeti.discr_C_mul p.leadingCoeff (leadingCoeff_ne_zero.mpr hp), hprod_deg, norm_mul,
    norm_pow, discr_prod_X_sub_C, Matrix.det_vandermonde, norm_prod, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_prod, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_pow, norm_sub_rev]

private lemma mahlerMeasure_eq_of_isRootEnumeration {n : ℕ} {p : ℂ[X]}
    {r : Fin n → ℂ} (hr : p.IsRootEnumeration r) :
    p.mahlerMeasure = ‖p.leadingCoeff‖ * ∏ m : Fin n, max 1 ‖r m‖ := by
  have hroots : p.roots = Finset.univ.val.map r := by simpa using isRootEnumeration_iff.mp hr
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots, Multiset.map_map]; rfl

/-- **Mahler's discriminant upper bound**: for every nonzero polynomial $p \in \mathbb{C}[X]$ of
degree $n \ge 1$, $|\mathrm{Disc}(p)| \le n^n M(p)^{2n - 2}$. -/
theorem norm_discr_le_pow_mul_mahlerMeasure_pow {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : p.natDegree = n) :
    ‖p.discr‖ ≤ (n : ℝ) ^ n * p.mahlerMeasure ^ (2 * n - 2) := by
  have hcard : (p.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin n) := by simp [hdeg]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hcard).mpr
    (by simpa using IsAlgClosed.splits p)
  have hM : p.mahlerMeasure ^ (2 * n - 2) =
      ‖p.leadingCoeff‖ ^ (2 * n - 2) * (∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1)) ^ 2 := by
    rw [mahlerMeasure_eq_of_isRootEnumeration hr, show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul,
      mul_pow, mul_pow, Finset.prod_pow, ← pow_mul]
  have hvand : ‖(Matrix.vandermonde r).det‖ ^ 2 ≤
      (n : ℝ) ^ n * (∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_det_vandermonde_le r) 2
    rwa [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  calc
    ‖p.discr‖ = ‖p.leadingCoeff‖ ^ (2 * n - 2) * ‖(Matrix.vandermonde r).det‖ ^ 2 :=
      norm_discr_eq_leadingCoeff_pow_mul_vandermonde hp hdeg hr
    _ ≤ ‖p.leadingCoeff‖ ^ (2 * n - 2) *
          ((n : ℝ) ^ n * (∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left hvand (by positivity)
    _ = (n : ℝ) ^ n * p.mahlerMeasure ^ (2 * n - 2) := by rw [hM]; ring

/-- **Mahler's root-separation inequality** (division-free form): for nonzero $p \in \mathbb{C}[X]$
of degree $n \ge 2$ with root enumeration $r : \mathrm{Fin}\,n \to \mathbb{C}$ and $i \neq j$,
$\sqrt{3}\,|\mathrm{Disc}(p)|^{1/2} \le |r_i - r_j|\,n^{(n + 2)/2}\,M(p)^{n - 1}$. -/
theorem sqrt_three_mul_sqrt_norm_discr_le {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hdeg : p.natDegree = n) {r : Fin n → ℂ} (hr : p.IsRootEnumeration r)
    {i j : Fin n} (hij : i ≠ j) :
    √3 * √‖p.discr‖ ≤
      ‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * p.mahlerMeasure ^ (n - 1) := by
  have hsqrt_discr : √‖p.discr‖ = ‖p.leadingCoeff‖ ^ (n - 1) * ‖(Matrix.vandermonde r).det‖ := by
    rw [norm_discr_eq_leadingCoeff_pow_mul_vandermonde hp hdeg hr,
      show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hM : p.mahlerMeasure ^ (n - 1) =
      ‖p.leadingCoeff‖ ^ (n - 1) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1) := by
    rw [mahlerMeasure_eq_of_isRootEnumeration hr, mul_pow, Finset.prod_pow]
  calc
    √3 * √‖p.discr‖ = ‖p.leadingCoeff‖ ^ (n - 1) * (√3 * ‖(Matrix.vandermonde r).det‖) := by
      rw [hsqrt_discr]; ring
    _ ≤ ‖p.leadingCoeff‖ ^ (n - 1) *
          (‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * ∏ m : Fin n, max 1 ‖r m‖ ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left (norm_det_vandermonde_le_of_ne hn r hij) (by positivity)
    _ = ‖r i - r j‖ * (n : ℝ) ^ (((n : ℝ) + 2) / 2) * p.mahlerMeasure ^ (n - 1) := by
      rw [hM]; ring

/-- **Mahler's root-separation inequality** (explicit lower-bound form): for nonzero
$p \in \mathbb{C}[X]$ of degree $n \ge 2$ with root enumeration $r$ and $i \neq j$,
$|r_i - r_j| \ge \sqrt{3}\,|\mathrm{Disc}(p)|^{1/2}\,n^{-(n + 2)/2}\,M(p)^{-(n - 1)}$. -/
theorem mahler_root_separation_le {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hdeg : p.natDegree = n) {r : Fin n → ℂ} (hr : p.IsRootEnumeration r)
    {i j : Fin n} (hij : i ≠ j) :
    √3 * √‖p.discr‖ * ((n : ℝ) ^ (((n : ℝ) + 2) / 2))⁻¹ * (p.mahlerMeasure ^ (n - 1))⁻¹ ≤
      ‖r i - r j‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (((n : ℝ) + 2) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hM_pos : 0 < p.mahlerMeasure ^ (n - 1) := pow_pos (mahlerMeasure_pos_of_ne_zero hp) _
  rw [mul_assoc (√3 * √‖p.discr‖), ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (mul_pos hn_pos hM_pos), ← mul_assoc]
  exact sqrt_three_mul_sqrt_norm_discr_le hp hn hdeg hr hij

/-- **Mahler's root-separation lower bound** for distinct roots $z \neq w$ in `p.rootSet ℂ`. -/
theorem mahler_root_separation_le_of_mem_rootSet {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hdeg : p.natDegree = n) {z w : ℂ} (hz : z ∈ p.rootSet ℂ) (hw : w ∈ p.rootSet ℂ)
    (hzw : z ≠ w) :
    √3 * √‖p.discr‖ * ((n : ℝ) ^ (((n : ℝ) + 2) / 2))⁻¹ * (p.mahlerMeasure ^ (n - 1))⁻¹ ≤
      ‖z - w‖ := by
  have hcard : (p.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin n) := by simp [hdeg]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hcard).mpr
    (by simpa using IsAlgClosed.splits p)
  obtain ⟨i, rfl⟩ : z ∈ Set.range r := by rwa [hr.range_eq_rootSet]
  obtain ⟨j, rfl⟩ : w ∈ Set.range r := by rwa [hr.range_eq_rootSet]
  exact mahler_root_separation_le hp hn hdeg hr fun h ↦ hzw (congrArg r h)

/-- For separable nonzero $p \in \mathbb{C}[X]$ of degree $n \ge 2$, Mahler's root-separation lower
bound is strictly positive and separates every pair of distinct roots in `p.rootSet ℂ`. -/
theorem mahler_root_separation_of_separable {p : ℂ[X]} (hp : p ≠ 0) (hsep : p.Separable)
    {n : ℕ} (hn : 2 ≤ n) (hdeg : p.natDegree = n) {z w : ℂ} (hz : z ∈ p.rootSet ℂ)
    (hw : w ∈ p.rootSet ℂ) (hzw : z ≠ w) :
    0 < √3 * √‖p.discr‖ * ((n : ℝ) ^ (((n : ℝ) + 2) / 2))⁻¹ * (p.mahlerMeasure ^ (n - 1))⁻¹ ∧
      √3 * √‖p.discr‖ * ((n : ℝ) ^ (((n : ℝ) + 2) / 2))⁻¹ * (p.mahlerMeasure ^ (n - 1))⁻¹ ≤
        ‖z - w‖ := by
  refine ⟨?_, mahler_root_separation_le_of_mem_rootSet hp hn hdeg hz hw hzw⟩
  have := norm_pos_iff.mpr ((discr_ne_zero_iff hp).mpr hsep)
  have := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n) (((n : ℝ) + 2) / 2)
  have := pow_pos (mahlerMeasure_pos_of_ne_zero hp) (n - 1)
  positivity

/-! ### Exact Sharpness and Non-Vacuity Witnesses -/

/-- For every $n \ge 1$, the binomial $X^n - 1 \in \mathbb{C}[X]$ has Mahler measure $1$. -/
@[simp, grind =] theorem mahlerMeasure_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (X ^ n - 1 : ℂ[X]).mahlerMeasure = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hp : (X ^ n - 1 : ℂ[X]) ≠ 0 := by rw [← C_1]; exact X_pow_sub_C_ne_zero hn 1
  have hlc : (X ^ n - 1 : ℂ[X]).leadingCoeff = 1 := by
    rw [← C_1]; exact (monic_X_pow_sub_C (1 : ℂ) hn0).leadingCoeff
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlc, norm_one, one_mul]
  refine Multiset.prod_eq_one fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  have hroot : z ^ n - 1 = 0 := by simpa using (mem_roots hp).mp hz
  have hzn : ‖z‖ ^ n = 1 := by rw [← norm_pow, sub_eq_zero.mp hroot, norm_one]
  have hz1 : ‖z‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (norm_nonneg z) hlt hn0) hzn
    · exact ne_of_gt (one_lt_pow₀ hgt hn0) hzn
  simp [hz1]

/-- **Sharpness of Mahler's discriminant upper bound**: for every $n \ge 1$, $X^n - 1 \in
\mathbb{C}[X]$ satisfies $|\mathrm{Disc}(X^n - 1)| = n^n = n^n M(X^n - 1)^{2n - 2}$. -/
theorem norm_discr_X_pow_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ‖(X ^ n - 1 : ℂ[X]).discr‖ =
      (n : ℝ) ^ n * (X ^ n - 1 : ℂ[X]).mahlerMeasure ^ (2 * n - 2) := by
  rw [mahlerMeasure_X_pow_sub_one hn, one_pow, mul_one, ← C_1, discr_X_pow_sub_C]; simp

/-- **Sharpness of Visser's inequality and norm separation**: for every $n \ge 1$, $X^n + 1 \in
\mathbb{C}[X]$ has $|a_0| + |a_n| = \|X^n + 1\|_{\mathbb{T}} = \|X^n + 1\|_1 = 2$. -/
theorem circleSupNorm_X_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    (X ^ n + 1 : ℂ[X]).circleSupNorm = 2 := by
  have hn0 : n ≠ 0 := by omega
  refine le_antisymm ((circleSupNorm_le_l1Norm _).trans
    ((l1Norm_add_le _ _).trans_eq (by norm_num))) ?_
  have hdeg : ∀ k > n, (X ^ n + 1 : ℂ[X]).coeff k = 0 := fun k hk ↦ by
    simp [coeff_X_pow, coeff_one, show k ≠ n by omega, show k ≠ 0 by omega]
  have hvisser := norm_coeff_zero_add_norm_coeff_le_circleSupNorm hn hdeg
  have hc0 : (X ^ n + 1 : ℂ[X]).coeff 0 = 1 := by simp [coeff_X_pow, hn0.symm]
  have hcn : (X ^ n + 1 : ℂ[X]).coeff n = 1 := by simp [coeff_X_pow, coeff_one, hn0]
  rw [hc0, hcn] at hvisser; norm_num at hvisser; exact hvisser

end MahlerDiscriminantSeparation

end Polynomial

end
