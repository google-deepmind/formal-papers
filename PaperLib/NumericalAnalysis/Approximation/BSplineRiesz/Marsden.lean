module

public import PaperLib.NumericalAnalysis.Approximation.KnotVector
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial

/-!
# Marsden Identity, de Boor–Fix Dual Functionals, and Hermite–Genocchi B-Spline Moments

Develops Marsden's identity (`BSpline.marsdenPoly`), de Boor–Fix dual functionals and
biorthogonality (`BSpline.deBoorFixDual`), linear independence of active span polynomials,
measurability and interval integrability of B-splines, exact Hermite–Genocchi polynomial moments
(`BSpline.symHom`, `BSpline.integral_pow_mul_basis_eq`), and sharp $L^2$ upper bounds for clamped
B-spline expansions.

## Main declarations

* `BSpline.marsdenPoly`, `BSpline.sum_marsdenPoly_mul_basis`,
  `BSpline.sum_marsdenPoly_mul_clampedBasis`, `BSpline.sum_marsdenPoly_mul_basisPoly`,
  `BSpline.sum_basisPoly_eval_mul_marsdenPoly`.
* `BSpline.deBoorFixDual`, `BSpline.sum_deBoorFixDual_mul_basisPoly`,
  `BSpline.deBoorFixDual_basisPoly`, `BSpline.linearIndependent_basisPoly`.
* `BSpline.measurable_basis`, `BSpline.measurable_clampedBasis`,
  `BSpline.intervalIntegrable_basis`, `BSpline.intervalIntegrable_clampedBasis`,
  `BSpline.symHom`, `BSpline.integral_pow_mul_basis_eq`, `BSpline.integral_basis_eq`,
  `BSpline.integral_clampedBasis_eq`, `BSpline.integral_sq_sum_clampedBasis_le`,
  `BSpline.integral_sq_sum_clampedBasis_le_of_step_le`,
  `BSpline.integral_sq_sum_clampedBasis_clampedUniformKnot_le`.

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial Finset
open scoped Matrix Polynomial
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero integral_nonneg

namespace BSpline

section IntervalCore
open intervalIntegral

private lemma knot_free_of_monotone {k : ℕ → ℝ} (hk : Monotone k) (q : ℕ) :
    ∀ j, k j ≤ k q ∨ k (q + 1) ≤ k j := fun j ↦ (le_or_gt j q).imp (hk ·) (hk ·)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_mono_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.Ioo a b, f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  simp only [integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_mono_on (hf.1.mono_set Set.Ioo_subset_Ioc_self)
    (hg.1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo h

private lemma sq_integral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hd := discrim_le_zero (a := ∫ x in a..b, f x ^ 2) (b := 2 * ∫ x in a..b, f x * g x)
    (c := ∫ x in a..b, g x ^ 2) fun t ↦ by
    have h0 : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 := integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun x ↦ (t * f x + g x) ^ 2) = fun x ↦ t ^ 2 * f x ^ 2 +
        (2 * t * (f x * g x) + g x ^ 2) by ext; ring,
      integral_add (hf2.const_mul _) ((hfg.const_mul _).add hg2),
      integral_add (hfg.const_mul _) hg2,
      integral_const_mul, integral_const_mul] at h0; linarith
  rw [discrim] at hd; linarith

private lemma integral_rescale_unit {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x in a..b, f ((x - a) / (b - a)) = (b - a) * ∫ u in (0 : ℝ)..1, f u := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h := integral_comp_mul_add (f := fun y ↦ f ((y - a) / (b - a))) (a := (0 : ℝ)) (b := 1) hne a
  simp only [mul_zero, zero_add, mul_one, show b - a + a = b by ring, smul_eq_mul] at h
  rw [show (fun u : ℝ ↦ f (((b - a) * u + a - a) / (b - a))) = f by
    ext; congr 1; field_simp [hne]; ring] at h; field_simp [hne] at h ⊢; linarith

private lemma factorial_mul_descFactorial_cast {p ν : ℕ} (hν : ν ≤ p) :
    (ν.factorial : ℝ) * (p.descFactorial (p - ν) : ℝ) = (p.factorial : ℝ) := by
  have h := Nat.factorial_mul_descFactorial (show p - ν ≤ p by omega)
  rw [Nat.sub_sub_self hν] at h; exact_mod_cast h

/-! ### 1. Marsden's Identity -/

/-- Marsden node polynomial `ψ_{i, p}(y) = ∏_{r=1}^p (k (i + r) - y)`. -/
noncomputable def marsdenPoly (k : ℕ → ℝ) (p i : ℕ) : ℝ[X] :=
  ∏ r ∈ Icc 1 p, (C (k (i + r)) - X)

theorem marsdenPoly_def (k : ℕ → ℝ) (p i : ℕ) :
    marsdenPoly k p i = ∏ r ∈ Icc 1 p, (C (k (i + r)) - X) := rfl

@[simp, grind =]
theorem marsdenPoly_zero (k : ℕ → ℝ) (i : ℕ) : marsdenPoly k 0 i = 1 := by simp [marsdenPoly_def]

theorem marsdenPoly_eval (k : ℕ → ℝ) (p i : ℕ) (y : ℝ) :
    (marsdenPoly k p i).eval y = ∏ r ∈ Icc 1 p, (k (i + r) - y) := by
  rw [marsdenPoly_def, eval_prod]; exact prod_congr rfl fun _ _ ↦ by simp

/-- Right-factor recurrence `ψ_{i, p + 1} = (k (i + p + 1) - X) * ψ_{i, p}`. -/
theorem marsdenPoly_succ_right (k : ℕ → ℝ) (p i : ℕ) :
    marsdenPoly k (p + 1) i = (C (k (i + p + 1)) - X) * marsdenPoly k p i := by
  rw [marsdenPoly_def, marsdenPoly_def,
    show Icc 1 (p + 1) = insert (p + 1) (Icc 1 p) by ext; simp only [mem_Icc, mem_insert]; omega,
    prod_insert (by simp), Nat.add_assoc]

/-- Left-factor recurrence `ψ_{i, p + 1} = (k (i + 1) - X) * ψ_{i + 1, p}`. -/
theorem marsdenPoly_succ_left (k : ℕ → ℝ) (p i : ℕ) :
    marsdenPoly k (p + 1) i = (C (k (i + 1)) - X) * marsdenPoly k p (i + 1) := by
  rw [marsdenPoly_def, marsdenPoly_def,
    show Icc 1 (p + 1) = insert 1 (Icc 2 (p + 1)) by ext; simp only [mem_Icc, mem_insert]; omega,
    prod_insert (by simp)]
  congr 1; refine prod_bij (fun r _ ↦ r - 1) (fun _ hr ↦ by rw [mem_Icc] at hr ⊢; omega)
    (fun _ hr₁ _ hr₂ _ ↦ by rw [mem_Icc] at hr₁ hr₂; omega)
    (fun r hr ↦ ⟨r + 1, mem_Icc.mpr (by rw [mem_Icc] at hr; omega), by omega⟩)
    (fun _ hr ↦ by rw [mem_Icc] at hr; congr 3; omega)

/-- **Marsden's identity** for Cox–de Boor B-splines on `Set.Ico (k p) (k (n + 1))`. -/
theorem sum_marsdenPoly_mul_basis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (k p) (k (n + 1))) (y : ℝ) :
    ∑ i ∈ range (n + 1), (marsdenPoly k p i).eval y * basis k p i x = (x - y) ^ p := by
  induction p with
  | zero =>
    simp_rw [marsdenPoly_zero, eval_one, one_mul, pow_zero]; exact sum_basis_eq_one hk hpn hx
  | succ p ih =>
    have h0 : basis k p 0 x = 0 := basis_eq_zero_of_le hk (by simpa using hx.1)
    have hn1 : basis k p (n + 1) x = 0 := basis_eq_zero_of_lt hk hx.2
    rw [sum_congr rfl fun _ _ ↦ by rw [basis_succ_apply, mul_add], sum_add_distrib,
      sum_range_succ' (fun _ ↦ _), sum_range_succ (fun _ ↦ _)]
    simp only [h0, hn1, mul_zero, ite_self, add_zero]; rw [← sum_add_distrib]
    have hcomb : ∑ j ∈ range n,
        ((marsdenPoly k (p + 1) (j + 1)).eval y * (if k (j + 1 + p + 1) = k (j + 1) then 0
            else ((x - k (j + 1)) / (k (j + 1 + p + 1) - k (j + 1))) * basis k p (j + 1) x) +
          (marsdenPoly k (p + 1) j).eval y * (if k (j + p + 2) = k (j + 1) then 0
            else ((k (j + p + 2) - x) / (k (j + p + 2) - k (j + 1))) * basis k p (j + 1) x)) =
        (x - y) * ∑ j ∈ range n, (marsdenPoly k p (j + 1)).eval y * basis k p (j + 1) x := by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [show j + p + 2 = j + 1 + p + 1 by omega]
      by_cases heq : k (j + 1 + p + 1) = k (j + 1)
      · rw [ite_eq_left heq, ite_eq_left heq, basis_eq_zero_of_eq hk heq.symm x]; ring
      · rw [ite_eq_right heq, ite_eq_right heq, marsdenPoly_succ_right, marsdenPoly_succ_left]
        simp only [eval_mul, eval_sub, eval_C, eval_X]
        field_simp [sub_ne_zero.mpr heq]; ring
    have hih := ih (Nat.le_of_succ_le hpn) ⟨(hk (Nat.le_succ p)).trans hx.1, hx.2⟩
    rw [sum_range_succ', h0, mul_zero, add_zero] at hih; rw [hcomb, hih, pow_succ']

/-- Closed-interval **Marsden's identity** for `BSpline.clampedBasis` on `[k p, k (n + 1)]`. -/
theorem sum_marsdenPoly_mul_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (hk_lt : k p < k (n + 1)) (hclamp : ∀ r ∈ Icc 1 p, k (n + r) = k (n + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (n + 1))) (y : ℝ) :
    ∑ i ∈ range (n + 1), (marsdenPoly k p i).eval y * clampedBasis k p n i x = (x - y) ^ p := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [sum_eq_single n (fun _ _ hi ↦ by rw [clampedBasis_right hk_lt, ite_eq_right hi, mul_zero])
      (fun hn ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hn), clampedBasis_right hk_lt,
      ite_eq_left rfl, mul_one, marsdenPoly_eval, prod_congr rfl fun r hr ↦ by rw [hclamp r hr],
      prod_const, Nat.card_Icc]; simp
  · rw [sum_congr rfl fun _ _ ↦ by rw [clampedBasis_eq_basis_of_lt k p n _ hlt]]
    exact sum_marsdenPoly_mul_basis hk hpn ⟨hx.1, hlt⟩ y

/-- Local polynomial **Marsden's identity** on a nondegenerate knot span `(k q, k (q + 1))`. -/
theorem sum_marsdenPoly_mul_basisPoly {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) (y : ℝ) :
    ∑ i ∈ activeSpanIndices p q,
      C ((marsdenPoly k p i).eval y) * basisPoly k (k q) (k (q + 1)) p i = (X - C y) ^ p := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hq).mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [sum_congr rfl fun i _ ↦ by rw [← basis_eq_eval_basisPoly (knot_free_of_monotone hk q) p i hx],
    sum_subset (s₂ := range (q + 1)) (fun _ hi ↦ by
      rw [mem_activeSpanIndices] at hi; exact mem_range.mpr (by omega))]
  · exact sum_marsdenPoly_mul_basis hk hpq ⟨(hk hpq).trans hx.1.le, hx.2⟩ y
  · intro _ _ hi; by_contra hne
    exact hi (mem_activeSpanIndices_of_basis_ne_zero hk ⟨hx.1.le, hx.2⟩ (right_ne_zero_of_mul hne))

/-- Swapped-variable local Marsden's identity in `y`. -/
theorem sum_basisPoly_eval_mul_marsdenPoly {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) (x : ℝ) :
    ∑ i ∈ activeSpanIndices p q,
      C ((basisPoly k (k q) (k (q + 1)) p i).eval x) * marsdenPoly k p i = (C x - X) ^ p := by
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun y _ ↦ ?_)
  have hm := congrArg (eval x) (sum_marsdenPoly_mul_basisPoly hk hpq hq y)
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
    eval_X] at hm ⊢; simpa [mul_comm] using hm

/-! ### 2. de Boor–Fix Dual Functionals and Biorthogonality -/

/-- The **de Boor–Fix dual functional** of degree `p` and index `i` centered at `τ : ℝ`. -/
noncomputable def deBoorFixDual (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ) (f : ℝ[X]) : ℝ :=
  ∑ ν ∈ range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
    ((derivative^[p - ν] (marsdenPoly k p i)).eval τ) * ((derivative^[ν] f).eval τ)

theorem deBoorFixDual_def (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ) (f : ℝ[X]) :
    deBoorFixDual k p i τ f = ∑ ν ∈ range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
      ((derivative^[p - ν] (marsdenPoly k p i)).eval τ) * ((derivative^[ν] f).eval τ) := rfl

private lemma iterate_derivative_add (m : ℕ) (f g : ℝ[X]) :
    derivative^[m] (f + g) = derivative^[m] f + derivative^[m] g := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma iterate_derivative_smul (m : ℕ) (c : ℝ) (f : ℝ[X]) :
    derivative^[m] (c • f) = c • (derivative^[m] f) := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (m : ℕ) (g : ι → ℝ[X]) :
    derivative^[m] (∑ a ∈ s, g a) = ∑ a ∈ s, derivative^[m] (g a) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, iterate_derivative_add, ih, sum_insert ha]

@[simp, grind =]
theorem deBoorFixDual_zero (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ) : deBoorFixDual k p i τ 0 = 0 := by
  simp [deBoorFixDual_def]

theorem deBoorFixDual_add (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ) (f g : ℝ[X]) :
    deBoorFixDual k p i τ (f + g) = deBoorFixDual k p i τ f + deBoorFixDual k p i τ g := by
  simp only [deBoorFixDual_def, iterate_derivative_add, eval_add, mul_add, sum_add_distrib]

theorem deBoorFixDual_smul (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ) (c : ℝ) (f : ℝ[X]) :
    deBoorFixDual k p i τ (c • f) = c * deBoorFixDual k p i τ f := by
  simp only [deBoorFixDual_def, iterate_derivative_smul, eval_smul, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem deBoorFixDual_sum {ι : Type*} (s : Finset ι) (k : ℕ → ℝ) (p i : ℕ) (τ : ℝ)
    (g : ι → ℝ[X]) :
    deBoorFixDual k p i τ (∑ a ∈ s, g a) = ∑ a ∈ s, deBoorFixDual k p i τ (g a) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [sum_insert ha, deBoorFixDual_add, ih, sum_insert ha]

private lemma iterate_derivative_C_sub_X_pow (x : ℝ) (m p : ℕ) :
    derivative^[m] ((C x - X) ^ p) =
      C ((-1 : ℝ) ^ m * (p.descFactorial m : ℝ)) * (C x - X) ^ (p - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
    simp only [derivative_sub, derivative_C, derivative_X, zero_sub]
    rcases le_or_gt (p - m) 0 with _ | _
    · simp [Nat.sub_eq_zero_of_le (by omega : p ≤ m)]
    · rw [show p - m - 1 = p - (m + 1) by omega, Nat.descFactorial_succ]
      push_cast; rw [pow_succ]; simp only [C_mul, C_neg, C_1]; ring

private lemma eval_taylor_eq_sum_iterate_derivative {f : ℝ[X]} {p : ℕ} (hf : f.natDegree ≤ p)
    (τ x : ℝ) : f.eval x = ∑ ν ∈ range (p + 1),
      ((derivative^[ν] f).eval τ / (ν.factorial : ℝ)) * (x - τ) ^ ν := by
  have ht : f = ∑ ν ∈ range (p + 1), C ((taylor τ f).coeff ν) * (X - C τ) ^ ν := by
    have h0 := (sum_taylor_eq f τ).symm
    rwa [sum_over_range' (taylor τ f) (fun _ ↦ by simp) (p + 1)
      (by rw [natDegree_taylor]; omega)] at h0
  rw [show f.eval x = (∑ ν ∈ range (p + 1), C ((taylor τ f).coeff ν) * (X - C τ) ^ ν).eval x
    from congrArg (eval x) ht, eval_finsetSum]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, taylor_coeff]
  have hhasse : (ν.factorial : ℝ) * (hasseDeriv ν f).eval τ = (derivative^[ν] f).eval τ := by
    simpa [LinearMap.smul_apply, nsmul_eq_mul] using
      congrArg (eval τ) (congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := ν)) f)
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)]
  linear_combination (x - τ) ^ ν * hhasse

/-- **Polynomial reproduction via de Boor–Fix dual functionals** on `(k q, k (q + 1))`. -/
theorem sum_deBoorFixDual_mul_basisPoly {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) (τ : ℝ) {f : ℝ[X]} (hf : f.natDegree ≤ p) :
    ∑ i ∈ activeSpanIndices p q,
      C (deBoorFixDual k p i τ f) * basisPoly k (k q) (k (q + 1)) p i = f := by
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C]
  have hm := sum_basisPoly_eval_mul_marsdenPoly hk hpq hq x
  have hpow : ∀ ν ∈ range (p + 1), (x - τ) ^ ν / (ν.factorial : ℝ) =
      ∑ i ∈ activeSpanIndices p q, ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
        (derivative^[p - ν] (marsdenPoly k p i)).eval τ) *
        (basisPoly k (k q) (k (q + 1)) p i).eval x := fun ν hν ↦ by
    have hνle : ν ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hν)
    have hd := congrArg (fun g ↦ (derivative^[p - ν] g).eval τ) hm
    rw [iterate_derivative_sum, iterate_derivative_C_sub_X_pow] at hd
    simp only [eval_finsetSum, ← smul_eq_C_mul, iterate_derivative_smul, eval_smul, smul_eq_mul,
      eval_C, eval_pow, eval_sub, eval_X, Nat.sub_sub_self hνle] at hd
    have hsign : (-1 : ℝ) ^ (p - ν) * (-1 : ℝ) ^ (p - ν) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [show ∑ i ∈ activeSpanIndices p q, ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ) *
          (derivative^[p - ν] (marsdenPoly k p i)).eval τ) *
          (basisPoly k (k q) (k (q + 1)) p i).eval x =
        ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) * ∑ i ∈ activeSpanIndices p q,
          (basisPoly k (k q) (k (q + 1)) p i).eval x *
            (derivative^[p - ν] (marsdenPoly k p i)).eval τ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hd]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)]
    linear_combination (x - τ) ^ ν * (-factorial_mul_descFactorial_cast hνle) +
      (p.descFactorial (p - ν) : ℝ) * (x - τ) ^ ν * (ν.factorial : ℝ) * (-hsign)
  simp_rw [deBoorFixDual_def, sum_mul]; rw [sum_comm]
  rw [sum_congr rfl fun ν hν ↦ show _ = (derivative^[ν] f).eval τ *
        ((x - τ) ^ ν / (ν.factorial : ℝ))
      by rw [hpow ν hν, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
    eval_taylor_eq_sum_iterate_derivative hf τ x]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma poly_eq_sum_fin {p : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ p) :
    f = ∑ c : Fin (p + 1), C (f.coeff c.val) * X ^ c.val := by
  have h := as_sum_range' f (p + 1) (by omega)
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ monomial r (f.coeff r)) (p + 1)] at h
  conv_lhs => rw [h]; exact sum_congr rfl fun _ _ ↦ C_mul_X_pow_eq_monomial.symm

/-- **Biorthogonality of de Boor–Fix dual functionals and `basisPoly`** on `(k q, k (q + 1))`. -/
theorem deBoorFixDual_basisPoly {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) (τ : ℝ) {i : ℕ} (hi : i ∈ activeSpanIndices p q) (m : ℕ) :
    deBoorFixDual k p i τ (basisPoly k (k q) (k (q + 1)) p m) = if i = m then 1 else 0 := by
  by_cases hm : m ∈ activeSpanIndices p q
  · let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun r j ↦ (basisPoly k (k q) (k (q + 1)) p (q - p + j.val)).coeff r.val
    let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      Matrix.of fun j c ↦ deBoorFixDual k p (q - p + j.val) τ (X ^ c.val)
    have hAB : A * B = 1 := by
      ext r c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, A, B]
      have hrepro := congrArg (fun g : ℝ[X] ↦ g.coeff r.val) (sum_deBoorFixDual_mul_basisPoly hk
        hpq hq τ (f := X ^ c.val) (by simpa using Nat.lt_succ_iff.mp c.isLt))
      rw [finsetSum_coeff, coeff_X_pow] at hrepro
      rw [show ∑ j : Fin (p + 1), (basisPoly k (k q) (k (q + 1)) p (q - p + j.val)).coeff r.val *
            deBoorFixDual k p (q - p + j.val) τ (X ^ c.val) = ∑ idx ∈ activeSpanIndices p q,
            (C (deBoorFixDual k p idx τ (X ^ c.val)) *
              basisPoly k (k q) (k (q + 1)) p idx).coeff r.val from
        sum_bij (fun (j : Fin (p + 1)) _ ↦ q - p + j.val)
          (fun _ _ ↦ by rw [mem_activeSpanIndices]; omega) (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun idx hidx ↦ by rw [mem_activeSpanIndices] at hidx; exact
            ⟨⟨idx - (q - p), by omega⟩, mem_univ _, by dsimp; omega⟩)
          (fun _ _ ↦ by rw [coeff_C_mul, mul_comm]), hrepro]
      by_cases hrc : r = c
      · rw [ite_eq_left hrc, ite_eq_left (congrArg Fin.val hrc)]
      · rw [ite_eq_right hrc, ite_eq_right (fun h ↦ hrc (Fin.ext h))]
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB; rw [mem_activeSpanIndices] at hi hm
    let ri : Fin (p + 1) := ⟨i - (q - p), by omega⟩; let rm : Fin (p + 1) := ⟨m - (q - p), by omega⟩
    have hent := congrFun (congrFun hBA ri) rm
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, A, B,
      show q - p + ri.val = i by dsimp [ri]; omega,
      show q - p + rm.val = m by dsimp [rm]; omega] at hent
    rw [show basisPoly k (k q) (k (q + 1)) p m = ∑ c : Fin (p + 1),
        (basisPoly k (k q) (k (q + 1)) p m).coeff c.val • X ^ c.val by
      simpa [smul_eq_C_mul] using poly_eq_sum_fin (natDegree_basisPoly_le k (k q) (k (q + 1)) p m),
      deBoorFixDual_sum]
    simp_rw [deBoorFixDual_smul, mul_comm _ (deBoorFixDual _ _ _ _ _)]; rw [hent]
    by_cases him : i = m
    · rw [ite_eq_left him, ite_eq_left (by ext; simp [ri, rm, him])]
    · rw [ite_eq_right him, ite_eq_right (fun h ↦ him (by
        have := congrArg Fin.val h; dsimp [ri, rm] at this; omega))]
  · have hne : i ≠ m := fun heq ↦ hm (heq ▸ hi)
    have h0 : basisPoly k (k q) (k (q + 1)) p m = 0 := by
      rw [mem_activeSpanIndices] at hm; rcases lt_or_ge q m with _ | _
      · exact basisPoly_eq_zero_of_right_le hk hq (hk (by omega))
      · exact basisPoly_eq_zero_of_le_left hk hq (hk (by omega))
    rw [h0, deBoorFixDual_zero, ite_eq_right hne]

/-- Linear independence of the `p + 1` active `basisPoly` polynomials on `(k q, k (q + 1))`. -/
theorem linearIndependent_basisPoly {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hq : k q < k (q + 1)) :
    LinearIndependent ℝ
      (fun r : Fin (p + 1) ↦ basisPoly k (k q) (k (q + 1)) p (q - p + r.val)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc r
  have h0 := congrArg (deBoorFixDual k p (q - p + r.val) (k q)) hc
  have hr_mem : q - p + r.val ∈ activeSpanIndices p q := by rw [mem_activeSpanIndices]; omega
  rw [deBoorFixDual_zero, deBoorFixDual_sum] at h0
  simp_rw [deBoorFixDual_smul, deBoorFixDual_basisPoly hk hpq hq (k q) hr_mem] at h0
  rw [sum_eq_single r (fun _ _ hj ↦ by rw [ite_eq_right (fun heq ↦ hj (Fin.ext (by omega))),
      mul_zero]) (fun h ↦ absurd (mem_univ _) h), ite_eq_left rfl, mul_one] at h0; exact h0

/-! ### 3. Measurability, Hermite–Genocchi Moments, Exact Integral, and Sharp $L^2$ Upper Bound -/

/-- Every Cox–de Boor B-spline `BSpline.basis k p i` is Borel measurable for all `p, i : ℕ`. -/
theorem measurable_basis (k : ℕ → ℝ) (p i : ℕ) : Measurable (basis k p i) := by
  induction p generalizing i with
  | zero => exact measurable_const.ite measurableSet_Ico measurable_const
  | succ p ih =>
    rw [show basis k (p + 1) i = (fun x ↦ if k (i + p + 1) = k i then 0 else ((x - k i) /
        (k (i + p + 1) - k i)) * basis k p i x) + (fun x ↦ if k (i + p + 2) = k (i + 1) then 0
        else ((k (i + p + 2) - x) / (k (i + p + 2) - k (i + 1))) * basis k p (i + 1) x) from
      funext (basis_succ_apply k p i)]
    refine Measurable.add ?_ ?_
    · split_ifs; · exact measurable_const
      exact ((measurable_id.sub_const _).div_const _).mul (ih i)
    · split_ifs; · exact measurable_const
      exact ((measurable_const.sub measurable_id).div_const _).mul (ih (i + 1))

/-- Every clamped Cox–de Boor B-spline `BSpline.clampedBasis k p n i` is Borel measurable. -/
theorem measurable_clampedBasis (k : ℕ → ℝ) (p n i : ℕ) : Measurable (clampedBasis k p n i) := by
  by_cases hlt : k p < k (n + 1)
  · rw [show clampedBasis k p n i = fun x ↦ if x ∈ ({k (n + 1)} : Set ℝ)
        then (if i = n then 1 else 0) else basis k p i x by ext; simp [clampedBasis_def, hlt]]
    exact measurable_const.ite (measurableSet_singleton _) (measurable_basis k p i)
  · rw [show clampedBasis k p n i = basis k p i by ext; simp [clampedBasis_def, hlt]]
    exact measurable_basis k p i

private lemma intervalIntegrable_of_unit_bound {f : ℝ → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (IntegrableOn.of_bound measure_Icc_lt_top (hm.aestronglyMeasurable (μ := volume)).restrict 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)).intervalIntegrable

private lemma intervalIntegrable_mul_of_unit_bound {f g : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg : Measurable g) {a b C : ℝ}
    (hgC : ∀ x ∈ Set.uIcc a b, |g x| ≤ C) : IntervalIntegrable (fun x ↦ g x * f x) volume a b :=
  (IntegrableOn.of_bound measure_Icc_lt_top ((hg.mul hf).aestronglyMeasurable
    (μ := volume)).restrict (max C 0) ((ae_restrict_mem measurableSet_uIcc).mono fun x hx ↦ by
      dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 x)).trans
        ((hgC x hx).trans (le_max_left _ _)))).intervalIntegrable

/-- On a monotone knot sequence, `BSpline.basis k p i` is `IntervalIntegrable`. -/
theorem intervalIntegrable_basis {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) (a b : ℝ) :
    IntervalIntegrable (basis k p i) volume a b :=
  intervalIntegrable_of_unit_bound (measurable_basis k p i) (basis_nonneg hk p i)
    (basis_le_one hk p i) a b

/-- On a monotone knot sequence, `BSpline.clampedBasis k p n i` is `IntervalIntegrable`. -/
theorem intervalIntegrable_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) (p n i : ℕ) (a b : ℝ) :
    IntervalIntegrable (clampedBasis k p n i) volume a b :=
  intervalIntegrable_of_unit_bound (measurable_clampedBasis k p n i)
    (clampedBasis_nonneg hk p n i) (clampedBasis_le_one hk p n i) a b

/-- Complete homogeneous symmetric polynomial `h_r(k m, ..., k (m + n))` of degree `r`. -/
noncomputable def symHom (k : ℕ → ℝ) (m : ℕ) : ℕ → ℕ → ℝ
  | 0, r => (k m) ^ r
  | _ + 1, 0 => 1
  | n + 1, r + 1 => symHom k m n (r + 1) + k (m + n + 1) * symHom k m (n + 1) r

@[simp, grind =]
theorem symHom_zero_deg (k : ℕ → ℝ) (m n : ℕ) : symHom k m n 0 = 1 := by cases n <;> simp [symHom]

private lemma symHom_succ (k : ℕ → ℝ) (m n r : ℕ) :
    symHom k m (n + 1) (r + 1) =
      symHom k m n (r + 1) + k (m + n + 1) * symHom k m (n + 1) r := by simp [symHom]

private lemma symHom_split_left (k : ℕ → ℝ) (m n r : ℕ) :
    symHom k m (n + 1) (r + 1) = symHom k (m + 1) n (r + 1) + k m * symHom k m (n + 1) r := by
  induction n generalizing m r with
  | zero => induction r with
    | zero => simp [symHom]; ring
    | succ r ihr =>
      conv_lhs => rw [symHom_succ k m 0 (r + 1), ihr]
      conv_rhs => rw [symHom_succ k m 0 r]
      simp [symHom]; ring
  | succ n ihn => induction r with
    | zero =>
      have h1 := ihn m 0; simp only [symHom_zero_deg, mul_one] at h1
      rw [symHom_succ k m (n + 1) 0, symHom_succ k (m + 1) n 0, symHom_zero_deg, symHom_zero_deg,
        h1, show m + 1 + n + 1 = m + (n + 1) + 1 by omega]; ring
    | succ r ihr =>
      conv_lhs => rw [symHom_succ k m (n + 1) (r + 1), ihn m (r + 1), ihr]
      conv_rhs => rw [symHom_succ k (m + 1) n (r + 1), symHom_succ k m (n + 1) r]
      rw [show m + 1 + n + 1 = m + (n + 1) + 1 by omega]; ring

private lemma symHom_sub (k : ℕ → ℝ) (m n r : ℕ) :
    symHom k (m + 1) n (r + 1) - symHom k m n (r + 1) =
      (k (m + n + 1) - k m) * symHom k m (n + 1) r := by
  linarith [symHom_succ k m n r, symHom_split_left k m n r]

private lemma symHom_weighted_sub (k : ℕ → ℝ) (m n r : ℕ) :
    k (m + n + 2) * symHom k (m + 1) (n + 1) r - k m * symHom k m (n + 1) r =
      (k (m + n + 2) - k m) * symHom k m (n + 2) r := by
  have h1 := symHom_succ k (m + 1) n r; have h2 := symHom_sub k m (n + 1) r
  have h3 := symHom_split_left k m n r
  rw [show m + 1 + n + 1 = m + n + 2 by omega] at h1
  rw [show m + (n + 1) + 1 = m + n + 2 by omega] at h2; linarith

private lemma symHom_const {k : ℕ → ℝ} {m n : ℕ} {c : ℝ}
    (hc : ∀ j ∈ Icc m (m + n), k j = c) (r : ℕ) :
    symHom k m n r = ((n + r).choose r : ℝ) * c ^ r := by
  induction n generalizing r with
  | zero => simp [symHom, hc m (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)]
  | succ n ih => induction r with
    | zero => simp
    | succ r ihr =>
      rw [symHom_succ, ih (fun j hj ↦ hc j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
          (mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩)), ihr,
        hc (m + n + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)]
      have h := Nat.choose_succ_succ (n + r + 1) r
      rw [show (n + r + 1).succ = n + 1 + (r + 1) by omega, show n + r + 1 = n + (r + 1) by omega,
        show (r.succ : ℕ) = r + 1 from rfl] at h
      rw [h, show n + 1 + r = n + (r + 1) by omega]; push_cast; ring

private lemma symHom_step_const {k : ℕ → ℝ} (hk : Monotone k) {p j r : ℕ}
    (heq : k (j + p + 1) = k j) :
    (1 / (((p + 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ)) * symHom k j (p + 1) (r + 1) -
      k j * (1 / (((p + 1 + r).choose r : ℕ) : ℝ)) * symHom k j (p + 1) r = 0 := by
  have hc : ∀ u ∈ Icc j (j + (p + 1)), k u = k j := fun _ hu ↦ by
    rw [mem_Icc] at hu; exact le_antisymm ((hk (by omega)).trans heq.le) (hk hu.1)
  rw [symHom_const hc (r + 1), symHom_const hc r]
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (show r + 1 ≤ p + 1 + (r + 1) by omega)).ne',
    Nat.cast_ne_zero.mpr (Nat.choose_pos (show r ≤ p + 1 + r by omega)).ne']; ring

private lemma intervalIntegrable_pow_mul_basis {k : ℕ → ℝ} (hk : Monotone k) (p m r : ℕ)
    (a b : ℝ) : IntervalIntegrable (fun x ↦ x ^ r * basis k p m x) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (continuous_pow r).continuousOn (s := Set.uIcc a b)
  exact intervalIntegrable_mul_of_unit_bound (measurable_basis k p m) (basis_nonneg hk p m)
    (basis_le_one hk p m) (measurable_id.pow_const r) fun _ hx ↦ by
      simpa [Real.norm_eq_abs] using hM _ hx

private lemma integral_pow_mul_basis_extend {k : ℕ → ℝ} (hk : Monotone k) {p m r : ℕ} {a b : ℝ}
    (ha : a ≤ k m) (hb : k (m + p + 1) ≤ b) :
    ∫ x in a..b, x ^ r * basis k p m x = ∫ x in k m..k (m + p + 1), x ^ r * basis k p m x := by
  have hi := intervalIntegrable_pow_mul_basis hk p m r
  rw [← integral_add_adjacent_intervals ((hi a (k m)).trans (hi _ _)) (hi (k (m + p + 1)) b),
    ← integral_add_adjacent_intervals (hi a (k m)) (hi _ _),
    intervalIntegral_congr_Ioo ha fun _ hx ↦ by rw [basis_eq_zero_of_lt hk hx.2, mul_zero],
    intervalIntegral_congr_Ioo hb fun _ hx ↦ by rw [basis_eq_zero_of_le hk hx.1.le, mul_zero],
    integral_zero, integral_zero, zero_add, add_zero]

private lemma inv_choose_diff_identity (p r : ℕ) :
    (1 / ((p + 1 : ℕ) : ℝ)) * (1 / (((p + 1 + r).choose r : ℕ) : ℝ) -
        1 / (((p + 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ)) =
      (1 / ((p + 2 : ℕ) : ℝ)) * (1 / (((p + 1 + 1 + r).choose r : ℕ) : ℝ)) := by
  have hc1 : ((p + 2 + r : ℕ) : ℝ) * (((p + 1 + r).choose r : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (((p + 1 + (r + 1)).choose (r + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [show p + 1 + (r + 1) = p + 1 + r + 1 by omega,
      show p + 2 + r = p + 1 + r + 1 by omega, mul_comm] using
        Nat.add_one_mul_choose_eq (p + 1 + r) r)
  have hc2 : ((p + 2 + r : ℕ) : ℝ) * (((p + 1 + r).choose r : ℕ) : ℝ) =
      ((p + 2 : ℕ) : ℝ) * (((p + 1 + 1 + r).choose r : ℕ) : ℝ) := by
    exact_mod_cast (by
      have h1 := Nat.choose_symm (show r ≤ p + 1 + r by omega)
      have h2 := Nat.choose_symm (show r ≤ p + 2 + r by omega)
      rw [show p + 1 + r - r = p + 1 by omega] at h1; rw [show p + 2 + r - r = p + 2 by omega] at h2
      have h3 := Nat.add_one_mul_choose_eq (p + 1 + r) (p + 1)
      rw [show p + 1 + 1 + r = p + 2 + r by omega, ← h1, ← h2]
      rw [show p + 1 + r + 1 = p + 2 + r by omega] at h3; linarith)
  have hne (m j : ℕ) (h : j ≤ m) : ((m.choose j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  field_simp [hne (p + 1 + r) r (by omega), hne (p + 1 + (r + 1)) (r + 1) (by omega),
    hne (p + 1 + 1 + r) r (by omega),
    show ((p + 1 : ℕ) : ℝ) ≠ 0 by positivity, show ((p + 2 : ℕ) : ℝ) ≠ 0 by positivity]
  push_cast at hc1 hc2 ⊢; nlinarith [hc1, hc2]

/-- **Hermite–Genocchi moment formula for Cox–de Boor B-splines**:
`∫ x in k m..k (m + p + 1), x ^ r * basis k p m x
  = ((k (m + p + 1) - k m) / (p + 1)) * (1 / C(p + 1 + r, r)) * symHom k m (p + 1) r`. -/
theorem integral_pow_mul_basis_eq {k : ℕ → ℝ} (hk : Monotone k) (p m r : ℕ) :
    ∫ x in k m..k (m + p + 1), x ^ r * basis k p m x =
      ((k (m + p + 1) - k m) / ((p + 1 : ℕ) : ℝ)) *
        (1 / (((p + 1 + r).choose r : ℕ) : ℝ)) * symHom k m (p + 1) r := by
  induction p generalizing m r with
  | zero =>
    rw [intervalIntegral_congr_Ioo (hk (Nat.le_succ m)) fun _ hx ↦ by
      rw [basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩, mul_one], integral_pow]
    have hsub := symHom_sub k m 0 r; simp only [symHom] at hsub
    rw [show (0 + 1 + r).choose r = r + 1 by
      rw [show 0 + 1 + r = r + 1 by omega, Nat.choose_succ_self_right]]
    push_cast; rw [div_one]; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]; linarith
  | succ p ih =>
    let c (d s : ℕ) : ℝ := 1 / (((d + 1 + s).choose s : ℕ) : ℝ)
    let term (s : ℝ) (j : ℕ) (e x : ℝ) : ℝ := if k (j + p + 1) = k j then 0
      else (s / (k (j + p + 1) - k j)) * (x ^ (r + 1) * basis k p j x - e * (x ^ r * basis k p j x))
    have hiterm (s : ℝ) (j : ℕ) (e a b : ℝ) : IntervalIntegrable (term s j e) volume a b := by
      by_cases h : k (j + p + 1) = k j
      · simp [term, h]
      · simp only [term, h, ↓reduceIte]
        exact ((intervalIntegrable_pow_mul_basis hk p j (r + 1) _ _).sub
          ((intervalIntegrable_pow_mul_basis hk p j r _ _).const_mul _)).const_mul _
    have hterm (s : ℝ) (j : ℕ) (e a b : ℝ) (ha : a ≤ k j) (hb : k (j + p + 1) ≤ b)
        (he : k (j + p + 1) = k j → e = k j) :
        ∫ x in a..b, term s j e x = (s / ((p + 1 : ℕ) : ℝ)) *
          (c p (r + 1) * symHom k j (p + 1) (r + 1) - e * c p r * symHom k j (p + 1) r) := by
      by_cases h : k (j + p + 1) = k j
      · simp only [term, h, ↓reduceIte, integral_zero]
        rw [he h, show c p (r + 1) * symHom k j (p + 1) (r + 1) -
            k j * c p r * symHom k j (p + 1) r = 0 by
          have := symHom_step_const hk h (r := r); dsimp [c]; linarith, mul_zero]
      · simp only [term, h, ↓reduceIte]
        rw [integral_const_mul, integral_sub (intervalIntegrable_pow_mul_basis hk p j (r + 1) _ _)
            ((intervalIntegrable_pow_mul_basis hk p j r _ _).const_mul _),
          integral_const_mul, integral_pow_mul_basis_extend hk (r := r + 1) ha hb,
          integral_pow_mul_basis_extend hk (r := r) ha hb, ih j (r + 1), ih j r]
        dsimp [c]; field_simp [sub_ne_zero.mpr h]
    have hsplit : (fun x ↦ x ^ r * basis k (p + 1) m x) = fun x ↦
        term 1 m (k m) x + term (-1) (m + 1) (k (m + p + 2)) x := by
      ext x; rw [basis_succ_apply, mul_add]; dsimp only [term]
      rw [show m + 1 + p + 1 = m + p + 2 by omega]; congr 1
      · by_cases h : k (m + p + 1) = k m <;> [simp [h]; (simp only [h, ↓reduceIte]; ring)]
      · by_cases h : k (m + p + 2) = k (m + 1) <;> [simp [h]; (simp only [h, ↓reduceIte]; ring)]
    rw [show m + (p + 1) + 1 = m + p + 2 by omega, hsplit,
      integral_add (hiterm _ _ _ _ _) (hiterm _ _ _ _ _),
      hterm 1 m (k m) _ _ le_rfl (hk (by omega)) (fun _ ↦ rfl),
      hterm (-1) (m + 1) (k (m + p + 2)) _ _ (hk (by omega)) (hk (by omega))
        (fun h ↦ by rwa [show m + 1 + p + 1 = m + p + 2 by omega] at h),
      show (1 / ((p + 1 : ℕ) : ℝ)) * (c p (r + 1) * symHom k m (p + 1) (r + 1) -
            k m * c p r * symHom k m (p + 1) r) + (-1 / ((p + 1 : ℕ) : ℝ)) *
            (c p (r + 1) * symHom k (m + 1) (p + 1) (r + 1) -
              k (m + p + 2) * c p r * symHom k (m + 1) (p + 1) r) =
          (1 / ((p + 1 : ℕ) : ℝ)) * (c p r - c p (r + 1)) * (k (m + p + 2) - k m) *
            symHom k m (p + 2) r by linear_combination (1 / ((p + 1 : ℕ) : ℝ)) *
              (c p r * symHom_weighted_sub k m p r - c p (r + 1) * symHom_sub k m (p + 1) r),
      show (1 / ((p + 1 : ℕ) : ℝ)) * (c p r - c p (r + 1)) =
        (1 / ((p + 2 : ℕ) : ℝ)) * c (p + 1) r from inv_choose_diff_identity p r]
    dsimp [c]; push_cast; ring

/-- **Exact B-spline integral identity**. -/
theorem integral_basis_eq {k : ℕ → ℝ} (hk : Monotone k) (p m : ℕ) :
    ∫ x in k m..k (m + p + 1), basis k p m x = (k (m + p + 1) - k m) / ((p + 1 : ℕ) : ℝ) := by
  simpa using integral_pow_mul_basis_eq hk p m 0

/-- Exact integral of `BSpline.basis k p m` over `[a, b]` containing `[k m, k (m + p + 1)]`. -/
theorem integral_basis_of_subset {k : ℕ → ℝ} (hk : Monotone k) {p m : ℕ} {a b : ℝ}
    (ha : a ≤ k m) (hb : k (m + p + 1) ≤ b) :
    ∫ x in a..b, basis k p m x = (k (m + p + 1) - k m) / ((p + 1 : ℕ) : ℝ) := by
  have h1 : ∫ x in a..b, basis k p m x = ∫ x in k m..k (m + p + 1), basis k p m x := by
    simpa only [pow_zero, one_mul] using integral_pow_mul_basis_extend hk (r := 0) ha hb
  exact h1.trans (integral_basis_eq hk p m)

/-- Upper bound `∫ x in a..b, basis k p m x ≤ (k (m + p + 1) - k m) / (p + 1)` on `[a, b]`. -/
theorem integral_basis_le {k : ℕ → ℝ} (hk : Monotone k) (p m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, basis k p m x ≤ (k (m + p + 1) - k m) / ((p + 1 : ℕ) : ℝ) := by
  let a' := min a (k m); let b' := max b (k (m + p + 1))
  rw [← integral_basis_of_subset hk (a := a') (b := b') (min_le_right _ _) (le_max_right _ _),
    integral_of_le hab, integral_of_le ((min_le_left _ _).trans (hab.trans (le_max_left _ _)))]
  exact setIntegral_mono_set (intervalIntegrable_basis hk p m a' b').1
    (Filter.Eventually.of_forall (basis_nonneg hk p m)) (Filter.Eventually.of_forall fun _ hx ↦
      ⟨(min_le_left _ _).trans_lt hx.1, hx.2.trans (le_max_left _ _)⟩)

/-- Exact integral of `clampedBasis k p n m` over `[k p, k (n + 1)]` when `k` is clamped. -/
theorem integral_clampedBasis_eq {k : ℕ → ℝ} (hk : Monotone k) {p n m : ℕ} (hpn : p ≤ n)
    (hmn : m ≤ n) (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1)) :
    ∫ x in k p..k (n + 1), clampedBasis k p n m x = (k (m + p + 1) - k m) / ((p + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral_congr_Ioo (hk (by omega)) fun _ hx ↦
    clampedBasis_eq_basis_of_lt k p n m hx.2]
  exact integral_basis_of_subset hk
    (by rcases le_or_gt m p with h | h <;> [rw [hleft m h]; exact hk h.le])
    (by rcases le_or_gt (m + p + 1) (n + 1) with h | h <;>
      [exact hk h; rw [hright _ h.le (by omega)]])

private lemma sq_sum_mul_le_sum_sq_mul {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = 1) (η : ι → ℝ) :
    (∑ i, η i * b i) ^ 2 ≤ ∑ i, (η i) ^ 2 * b i := by
  let s := ∑ i, η i * b i
  have h0 : 0 ≤ ∑ i, b i * (η i - s) ^ 2 := sum_nonneg fun i _ ↦ mul_nonneg (hb i) (sq_nonneg _)
  have hexp : ∑ i, b i * (η i - s) ^ 2 = (∑ i, (η i) ^ 2 * b i) - s ^ 2 := by
    simp_rw [show ∀ i, b i * (η i - s) ^ 2 = (η i) ^ 2 * b i - 2 * s * (η i * b i) + s ^ 2 * b i
      from fun _ ↦ by ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum]
    change (∑ i, (η i) ^ 2 * b i) - 2 * s * s + s ^ 2 * 1 = _; ring
  linarith

private lemma sq_sum_abs_bound {n : ℕ} {φ : Fin (n + 1) → ℝ → ℝ}
    (h0 : ∀ i x, 0 ≤ φ i x) (h1 : ∀ i x, φ i x ≤ 1) (η : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ i : Fin (n + 1), η i * φ i x) ^ 2 ≤ (∑ i : Fin (n + 1), |η i|) ^ 2 := by
  have habs : |∑ i : Fin (n + 1), η i * φ i x| ≤ ∑ i : Fin (n + 1), |η i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (h0 i x)]; exact mul_le_of_le_one_right (abs_nonneg _) (h1 i x))
  rw [← sq_abs (∑ i : Fin (n + 1), η i * φ i x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2

theorem intervalIntegrable_sq_sum_basis {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (η : Fin (n + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ (∑ i : Fin (n + 1), η i * basis k p i.val x) ^ 2) volume a b :=
  (IntegrableOn.of_bound measure_Icc_lt_top
    (((measurable_sum univ fun (i : Fin (n + 1)) _ ↦ measurable_const.mul
      (measurable_basis k p i.val)).pow_const 2).aestronglyMeasurable (μ := volume)).restrict
    ((∑ i : Fin (n + 1), |η i|) ^ 2) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_sum_abs_bound (fun i ↦ basis_nonneg hk p i.val)
        (fun i ↦ basis_le_one hk p i.val) η x)).intervalIntegrable

/-- **Sharp weighted $L^2$ upper bound** for any monotone knot sequence `k` (`p ≤ n`). -/
theorem integral_sq_sum_clampedBasis_le {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (η : Fin (n + 1) → ℝ) :
    ∫ x in k p..k (n + 1), (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2 ≤
      ∑ i : Fin (n + 1), ((k (i.val + p + 1) - k i.val) / ((p + 1 : ℕ) : ℝ)) * (η i) ^ 2 := by
  have hle : k p ≤ k (n + 1) := hk (by omega)
  have hsum_int : IntervalIntegrable (fun x ↦ ∑ i : Fin (n + 1), (η i) ^ 2 * basis k p i.val x)
      volume (k p) (k (n + 1)) := by
    rw [show (fun x ↦ ∑ i : Fin (n + 1), (η i) ^ 2 * basis k p i.val x) =
        ∑ i : Fin (n + 1), fun x ↦ (η i) ^ 2 * basis k p i.val x by ext; simp]
    exact IntervalIntegrable.sum univ fun i _ ↦
      (intervalIntegrable_basis hk p i.val (k p) (k (n + 1))).const_mul _
  rw [intervalIntegral_congr_Ioo hle
    (g := fun x ↦ (∑ i : Fin (n + 1), η i * basis k p i.val x) ^ 2) (fun _ hx ↦ by
      congr 1; exact sum_congr rfl fun i _ ↦ by rw [clampedBasis_eq_basis_of_lt k p n i.val hx.2])]
  refine (intervalIntegral_mono_Ioo hle (intervalIntegrable_sq_sum_basis hk η _ _) hsum_int
    fun x hx ↦ sq_sum_mul_le_sum_sq_mul (fun i ↦ basis_nonneg hk p i.val x)
      (sum_basis_fin_eq_one hk hpn ⟨hx.1.le, hx.2⟩) η).trans ?_
  rw [integral_finsetSum fun i _ ↦
    (intervalIntegrable_basis hk p i.val (k p) (k (n + 1))).const_mul _]
  refine sum_le_sum fun i _ ↦ ?_; rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (integral_basis_le hk p i.val hle) (sq_nonneg _)

/-- **Bounded-step $L^2$ upper bound** (`≤ h_max * ∑ i, (η i) ^ 2`). -/
theorem integral_sq_sum_clampedBasis_le_of_step_le {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (hpn : p ≤ n) {h_max : ℝ} (hstep : ∀ q < n + p + 1, k (q + 1) - k q ≤ h_max)
    (η : Fin (n + 1) → ℝ) :
    ∫ x in k p..k (n + 1), (∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2 ≤
      h_max * ∑ i : Fin (n + 1), (η i) ^ 2 := by
  refine (integral_sq_sum_clampedBasis_le hk hpn η).trans ?_
  rw [mul_sum]; refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hle : k (i.val + p + 1) - k i.val ≤ ((p + 1 : ℕ) : ℝ) * h_max := by
    rw [show k (i.val + p + 1) - k i.val = ∑ r ∈ range (p + 1), (k (i.val + r + 1) - k (i.val + r))
      by simpa [Nat.add_assoc] using (sum_range_sub (fun r ↦ k (i.val + r)) (p + 1)).symm]
    exact (sum_le_sum fun r hr ↦ hstep (i.val + r) (by have := mem_range.mp hr; omega)).trans
      (by simp)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma clampedUniformKnot_eq_formula {n p : ℕ} (hpn : p ≤ n) (a b : ℝ) (j : ℕ) :
    clampedUniformKnot n p a b j =
      a + ((min j (n + 1) - min j p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) := by
  have hden_pos : (0 : ℝ) < ((n - p + 1 : ℕ) : ℝ) := by positivity
  rw [clampedUniformKnot_def]; split_ifs with h1 h2
  · rw [show min j (n + 1) - min j p = 0 by omega]; simp
  · rw [show min j (n + 1) - min j p = n - p + 1 by omega, div_self hden_pos.ne', one_mul]; ring
  · rw [show min j (n + 1) - min j p = j - p by omega]

theorem clampedUniformKnot_sub {n p : ℕ} (hpn : p ≤ n) (a b : ℝ) (i j : ℕ) :
    clampedUniformKnot n p a b j - clampedUniformKnot n p a b i =
      (((min j (n + 1) - min j p : ℕ) : ℝ) - ((min i (n + 1) - min i p : ℕ) : ℝ)) *
        ((b - a) / ((n - p + 1 : ℕ) : ℝ)) := by
  rw [clampedUniformKnot_eq_formula hpn a b j, clampedUniformKnot_eq_formula hpn a b i]; ring

/-- Step size bound for `BSpline.clampedUniformKnot n p a b`. -/
theorem clampedUniformKnot_step_le {n p : ℕ} (hpn : p ≤ n) {a b : ℝ} (hab : a ≤ b) (q : ℕ) :
    clampedUniformKnot n p a b (q + 1) - clampedUniformKnot n p a b q ≤
      (b - a) / ((n - p + 1 : ℕ) : ℝ) := by
  rw [clampedUniformKnot_sub hpn a b q (q + 1)]
  refine mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hab) (by positivity)) ?_
  have : ((min (q + 1) (n + 1) - min (q + 1) p : ℕ) : ℝ) ≤
      (((min q (n + 1) - min q p) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at this; linarith

/-- **Sharp $L^2$ upper bound for clamped uniform B-splines on `[a, b]`**. -/
theorem integral_sq_sum_clampedBasis_clampedUniformKnot_le {n p : ℕ} (hpn : p ≤ n)
    {a b : ℝ} (hab : a ≤ b) (η : Fin (n + 1) → ℝ) :
    ∫ x in a..b,
        (∑ i : Fin (n + 1), η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 ≤
      ((b - a) / ((n - p + 1 : ℕ) : ℝ)) * ∑ i : Fin (n + 1), (η i) ^ 2 := by
  simpa [clampedUniformKnot_of_le n p a b le_rfl, clampedUniformKnot_of_ge hpn a b le_rfl] using
    integral_sq_sum_clampedBasis_le_of_step_le (monotone_clampedUniformKnot n p hab) hpn
      (fun q _ ↦ clampedUniformKnot_step_le hpn hab q) η


end IntervalCore

end BSpline
