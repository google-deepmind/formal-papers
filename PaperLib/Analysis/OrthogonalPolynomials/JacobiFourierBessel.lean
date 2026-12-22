module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fourier--Bessel Identity for Symmetric Jacobi Polynomials

Establishes the exact Fourier transform of the symmetric orthonormal Jacobi polynomials
`Polynomial.orthonormalJacobiPoly α α m` weighted by `Polynomial.jacobiWeight α α` on `[-1, 1]`
in terms of Bessel functions of the first kind `Real.besselJ` and `Complex.besselJ`, together with
the Chebyshev degree-zero boundary case `(α = -1/2, m = 0)` and the zero-frequency evaluation.

## Main declarations

* `Polynomial.integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight`: Fourier transform of
  `orthonormalJacobiPoly α α m * jacobiWeight α α` for `0 < x` in terms of `Real.besselJ`.
* `Polynomial.integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_neg`: negative-frequency
  symmetry evaluation for `x < 0` in terms of `Real.besselJ ... |x|`.
* `Polynomial.integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_complex`: complex Bessel
  form in terms of `Complex.besselJ ν x / x ^ (α + 1 / 2)` for `x ≠ 0`.
* `Polynomial.integral_exp_mul_orthonormalJacobiPoly_neg_half_zero`: Chebyshev boundary case
  `α = -1 / 2`, `m = 0` valid for all `x : ℝ` including `x = 0`.
* `Polynomial.integral_orthonormalJacobiPoly_mul_jacobiWeight`: zero-frequency integral for all
  `-1 < α` and `m : ℕ`.

## References

* Mohamed Jebalia, Abderrazek Karoui, *A Stable Jacobi polynomials based least squares
  regression estimator associated with an ANOVA decomposition model*, arXiv:2208.02891 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

section Helpers

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun y : ℝ ↦ (f y : ℂ)) volume a b :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

private lemma jacobiWeight_symm_neg (α y : ℝ) : jacobiWeight α α (-y) = jacobiWeight α α y := by
  simp only [jacobiWeight_def, sub_neg_eq_add]
  rw [mul_comm, show 1 + -y = 1 - y by ring]

private lemma orthonormalJacobiPoly_symm_eval_neg (α : ℝ) (m : ℕ) (y : ℝ) :
    (orthonormalJacobiPoly α α m).eval (-y) =
      (-1 : ℝ) ^ m * (orthonormalJacobiPoly α α m).eval y := by
  simp only [orthonormalJacobiPoly_def, eval_mul, eval_C, jacobiPoly_eval_neg]
  ring

private lemma integral_exp_neg_mul_orthonormalJacobiPoly_mul_jacobiWeight
    (α : ℝ) (m : ℕ) (x : ℝ) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) =
      (-1 : ℂ) ^ m * ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun y ↦
    Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
      (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) * ((jacobiWeight α α y : ℝ) : ℂ)
  have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  rw [neg_neg] at hc
  have h1 : ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) =
      ∫ y in (-1 : ℝ)..1, (-1 : ℂ) ^ m * f (-y) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [f]
    rw [orthonormalJacobiPoly_symm_eval_neg, jacobiWeight_symm_neg]
    have hneg1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hexp1 : Complex.I * ((-x : ℝ) : ℂ) * (y : ℂ) = -(Complex.I * (x : ℂ) * (y : ℂ)) := by
      push_cast; ring
    have hexp2 : Complex.I * (x : ℂ) * ((-y : ℝ) : ℂ) = -(Complex.I * (x : ℂ) * (y : ℂ)) := by
      push_cast; ring
    rw [hexp1, hexp2]
    push_cast
    linear_combination -((((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
      ((jacobiWeight α α y : ℝ) : ℂ) * Complex.exp (-(Complex.I * (x : ℂ) * (y : ℂ)))) * hneg1
  change _ = (-1 : ℂ) ^ m * ∫ y in (-1 : ℝ)..1, f y
  rw [h1, intervalIntegral.integral_const_mul, hc]

private noncomputable def rpowCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => rpowCoeff p k * (p - k)

private lemma iteratedDeriv_rpow_eq (p : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ p) t = rpowCoeff p k * t ^ (p - k) := by
  induction k generalizing t with
  | zero => simp [rpowCoeff]
  | succ k ih =>
    have hev : iteratedDeriv k (fun s : ℝ ↦ s ^ p) =ᶠ[𝓝 t]
        fun s : ℝ ↦ rpowCoeff p k * s ^ (p - k) :=
      Filter.eventually_of_mem (eventually_gt_nhds ht) fun _ hs ↦ ih hs
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (rpowCoeff p k)).deriv,
      rpowCoeff]
    push_cast
    rw [show p - ((k : ℝ) + 1) = p - k - 1 by ring]
    ring

private noncomputable def symmWeight (p : ℝ) (s : ℝ) : ℝ :=
  (1 - s) ^ p * (1 + s) ^ p

private lemma iteratedDeriv_symmWeight_eq (p : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv k (symmWeight p) t =
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
        ((-1 : ℝ) ^ i * rpowCoeff p i * (1 - t) ^ (p - i)) *
        (rpowCoeff p (k - i) * (1 + t) ^ (p - ((k - i : ℕ) : ℝ))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have ht1 : 0 < 1 + t := by linarith [ht.1]
  have hf : ContDiffAt ℝ k (fun s : ℝ ↦ (1 - s) ^ p) t :=
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne h1t.ne').of_le le_top
  have hg : ContDiffAt ℝ k (fun s : ℝ ↦ (1 + s) ^ p) t :=
    ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne ht1.ne').of_le le_top
  change iteratedDeriv k ((fun s : ℝ ↦ (1 - s) ^ p) * (fun s : ℝ ↦ (1 + s) ^ p)) t = _
  rw [iteratedDeriv_mul hf hg]
  refine sum_congr rfl fun i _ ↦ ?_
  have hdf : iteratedDeriv i (fun s : ℝ ↦ (1 - s) ^ p) t =
      (-1 : ℝ) ^ i * rpowCoeff p i * (1 - t) ^ (p - i) := by
    rw [congrFun (iteratedDeriv_comp_const_sub (n := i) (f := fun u : ℝ ↦ u ^ p) 1) t,
      iteratedDeriv_rpow_eq p i h1t]
    simp only [smul_eq_mul, mul_assoc]
  have hdg : iteratedDeriv (k - i) (fun s : ℝ ↦ (1 + s) ^ p) t =
      rpowCoeff p (k - i) * (1 + t) ^ (p - ((k - i : ℕ) : ℝ)) := by
    have hadd : (fun s : ℝ ↦ (1 + s) ^ p) = fun s : ℝ ↦ (s + 1) ^ p := by
      ext s; rw [add_comm]
    rw [hadd, congrFun (iteratedDeriv_comp_add_const (n := k - i) (f := fun u : ℝ ↦ u ^ p) 1) t,
      add_comm t 1, iteratedDeriv_rpow_eq p (k - i) ht1]
  rw [hdf, hdg]

private lemma differentiableAt_iteratedDeriv_symmWeight (p : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (iteratedDeriv k (symmWeight p)) t := by
  have hev : iteratedDeriv k (symmWeight p) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
        ((-1 : ℝ) ^ i * rpowCoeff p i * (1 - s) ^ (p - i)) *
        (rpowCoeff p (k - i) * (1 + s) ^ (p - ((k - i : ℕ) : ℝ))) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      iteratedDeriv_symmWeight_eq p k hs
  refine hev.differentiableAt_iff.mpr ?_
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have h1t : (1 - t) ≠ 0 := (sub_pos.mpr ht.2).ne'
  have ht1 : (1 + t) ≠ 0 := by linarith [ht.1]
  have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ (1 - s) ^ (p - i)) t :=
    ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).rpow_const (Or.inl h1t)
  have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ (1 + s) ^ (p - ((k - i : ℕ) : ℝ))) t :=
    ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).rpow_const (Or.inl ht1)
  exact ((hd1.const_mul _).const_mul _).mul (hd2.const_mul _)

private lemma hasDerivAt_iteratedDeriv_symmWeight (p : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (iteratedDeriv k (symmWeight p)) (iteratedDeriv (k + 1) (symmWeight p) t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_symmWeight p k ht).hasDerivAt

private lemma continuousOn_iteratedDeriv_symmWeight (p : ℝ) (k : ℕ) :
    ContinuousOn (iteratedDeriv k (symmWeight p)) (Set.Ioo (-1 : ℝ) 1) := fun _ ht ↦
  (differentiableAt_iteratedDeriv_symmWeight p k ht).continuousAt.continuousWithinAt

private lemma tendsto_iteratedDeriv_symmWeight_right {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    {m k : ℕ} (hk : k < m) :
    Tendsto (iteratedDeriv k (symmWeight (α + m))) (𝓝[<] 1) (𝓝 0) := by
  have hev : iteratedDeriv k (symmWeight (α + m)) =ᶠ[𝓝[<] 1]
      fun t : ℝ ↦ ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
        ((-1 : ℝ) ^ i * rpowCoeff (α + m) i * (1 - t) ^ (α + m - i)) *
        (rpowCoeff (α + m) (k - i) * (1 + t) ^ (α + m - ((k - i : ℕ) : ℝ))) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) fun _ ht ↦
      iteratedDeriv_symmWeight_eq (α + m) k ht
  refine Tendsto.congr' hev.symm ?_
  have hsum0 : (∑ _ ∈ range (k + 1), (0 : ℝ)) = 0 := sum_const_zero
  rw [← hsum0]
  refine tendsto_finsetSum _ fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hexp1 : 0 < α + (m : ℝ) - (i : ℝ) := by
    have him : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt hik hk
    push_cast at him
    linarith
  have hexp2 : 0 ≤ α + (m : ℝ) - ((k - i : ℕ) : ℝ) := by
    have hkim : ((k - i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.sub_le k i) hk
    push_cast at hkim
    linarith
  have h1 : Tendsto (fun t : ℝ ↦ (1 - t) ^ (α + (m : ℝ) - (i : ℝ))) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ (1 - t) ^ (α + (m : ℝ) - (i : ℝ)) :=
      (Real.continuous_rpow_const hexp1.le).comp (continuous_const.sub continuous_id)
    simpa [sub_self, Real.zero_rpow hexp1.ne'] using
      (hcont.continuousAt.tendsto (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (α + (m : ℝ) - ((k - i : ℕ) : ℝ)))
      (𝓝[<] 1) (𝓝 ((2 : ℝ) ^ (α + (m : ℝ) - ((k - i : ℕ) : ℝ)))) := by
    have hcont : Continuous fun t : ℝ ↦ (1 + t) ^ (α + (m : ℝ) - ((k - i : ℕ) : ℝ)) :=
      (Real.continuous_rpow_const hexp2).comp (continuous_const.add continuous_id)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      (hcont.continuousAt.tendsto (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  simpa using ((tendsto_const_nhds.mul h1).const_mul _).mul (tendsto_const_nhds.mul h2)

private lemma tendsto_iteratedDeriv_symmWeight_left {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    {m k : ℕ} (hk : k < m) :
    Tendsto (iteratedDeriv k (symmWeight (α + m))) (𝓝[>] (-1)) (𝓝 0) := by
  have hev : iteratedDeriv k (symmWeight (α + m)) =ᶠ[𝓝[>] (-1)]
      fun t : ℝ ↦ ∑ i ∈ range (k + 1), (k.choose i : ℝ) *
        ((-1 : ℝ) ^ i * rpowCoeff (α + m) i * (1 - t) ^ (α + m - i)) *
        (rpowCoeff (α + m) (k - i) * (1 + t) ^ (α + m - ((k - i : ℕ) : ℝ))) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) fun _ ht ↦
      iteratedDeriv_symmWeight_eq (α + m) k ht
  refine Tendsto.congr' hev.symm ?_
  have hsum0 : (∑ _ ∈ range (k + 1), (0 : ℝ)) = 0 := sum_const_zero
  rw [← hsum0]
  refine tendsto_finsetSum _ fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hexp1 : 0 ≤ α + (m : ℝ) - (i : ℝ) := by
    have him : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt hik hk
    push_cast at him
    linarith
  have hexp2 : 0 < α + (m : ℝ) - ((k - i : ℕ) : ℝ) := by
    have hkim : ((k - i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.sub_le k i) hk
    push_cast at hkim
    linarith
  have h1 : Tendsto (fun t : ℝ ↦ (1 - t) ^ (α + (m : ℝ) - (i : ℝ)))
      (𝓝[>] (-1)) (𝓝 ((2 : ℝ) ^ (α + (m : ℝ) - (i : ℝ)))) := by
    have hcont : Continuous fun t : ℝ ↦ (1 - t) ^ (α + (m : ℝ) - (i : ℝ)) :=
      (Real.continuous_rpow_const hexp1).comp (continuous_const.sub continuous_id)
    simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using
      (hcont.continuousAt.tendsto (x := (-1 : ℝ))).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ (1 + t) ^ (α + (m : ℝ) - ((k - i : ℕ) : ℝ)))
      (𝓝[>] (-1)) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ (1 + t) ^ (α + (m : ℝ) - ((k - i : ℕ) : ℝ)) :=
      (Real.continuous_rpow_const hexp2.le).comp (continuous_const.add continuous_id)
    simpa [show (1 : ℝ) + (-1) = 0 by norm_num, Real.zero_rpow hexp2.ne'] using
      (hcont.continuousAt.tendsto (x := (-1 : ℝ))).mono_left nhdsWithin_le_nhds
  simpa using ((tendsto_const_nhds.mul h1).const_mul _).mul (tendsto_const_nhds.mul h2)

private lemma ibp_iteratedDeriv_symmWeight (p x a b : ℝ) (ha : -1 < a) (hab : a ≤ b)
    (hb : b < 1) (k : ℕ) :
    ∫ y in a..b,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          ((iteratedDeriv k (symmWeight p) y : ℝ) : ℂ) =
      (-(Complex.I * (x : ℂ))) ^ k *
          (∫ y in a..b,
            Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight p y : ℝ) : ℂ)) +
        ∑ j ∈ range k, (-(Complex.I * (x : ℂ))) ^ (k - 1 - j) *
          (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
              ((iteratedDeriv j (symmWeight p) b : ℝ) : ℂ) -
            Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
              ((iteratedDeriv j (symmWeight p) a : ℝ) : ℂ)) := by
  induction k with
  | zero => simp [symmWeight]
  | succ k ih =>
    have hu : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
          ((Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) y := by
      intro y _
      have hd : HasDerivAt (fun t : ℝ ↦ Complex.I * (x : ℂ) * (t : ℂ))
          (Complex.I * (x : ℂ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (x : ℂ))
      simpa [mul_comm] using hd.cexp
    have hv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv k (symmWeight p) t : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) (symmWeight p) y : ℝ) : ℂ) y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact (hasDerivAt_iteratedDeriv_symmWeight p k
        ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩).ofReal_comp
    have hu' : IntervalIntegrable
        (fun t : ℝ ↦ (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)))
        volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
    have hv' : IntervalIntegrable
        (fun t : ℝ ↦ ((iteratedDeriv (k + 1) (symmWeight p) t : ℝ) : ℂ)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_iteratedDeriv_symmWeight p (k + 1)).mono fun y hy ↦
          ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hmul : (∫ y in a..b,
        (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          ((iteratedDeriv k (symmWeight p) y : ℝ) : ℂ)) =
        (Complex.I * (x : ℂ)) * ∫ y in a..b,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((iteratedDeriv k (symmWeight p) y : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hibp, hmul, ih, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : (-(Complex.I * (x : ℂ))) *
          ∑ j ∈ range k, (-(Complex.I * (x : ℂ))) ^ (k - 1 - j) *
            (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
                ((iteratedDeriv j (symmWeight p) b : ℝ) : ℂ) -
              Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
                ((iteratedDeriv j (symmWeight p) a : ℝ) : ℂ)) =
        ∑ j ∈ range k, (-(Complex.I * (x : ℂ))) ^ (k - j) *
          (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
              ((iteratedDeriv j (symmWeight p) b : ℝ) : ℂ) -
            Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
              ((iteratedDeriv j (symmWeight p) a : ℝ) : ℂ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := mem_range.mp hj
      have hexp : k - j = 1 + (k - 1 - j) := by omega
      rw [← mul_assoc, hexp, pow_add, pow_one]
    have hpow : (-(Complex.I * (x : ℂ))) ^ (k + 1) =
        (-(Complex.I * (x : ℂ))) * (-(Complex.I * (x : ℂ))) ^ k := pow_succ' _ k
    calc (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
            ((iteratedDeriv k (symmWeight p) b : ℝ) : ℂ) -
          Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
            ((iteratedDeriv k (symmWeight p) a : ℝ) : ℂ)) -
          (Complex.I * (x : ℂ)) *
            ((-(Complex.I * (x : ℂ))) ^ k *
                (∫ y in a..b,
                  Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
                    ((symmWeight p y : ℝ) : ℂ)) +
              ∑ j ∈ range k, (-(Complex.I * (x : ℂ))) ^ (k - 1 - j) *
                (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
                    ((iteratedDeriv j (symmWeight p) b : ℝ) : ℂ) -
                  Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
                    ((iteratedDeriv j (symmWeight p) a : ℝ) : ℂ)))
        = (-(Complex.I * (x : ℂ))) * (-(Complex.I * (x : ℂ))) ^ k *
            (∫ y in a..b,
              Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight p y : ℝ) : ℂ)) +
          (-(Complex.I * (x : ℂ))) *
            ∑ j ∈ range k, (-(Complex.I * (x : ℂ))) ^ (k - 1 - j) *
              (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
                  ((iteratedDeriv j (symmWeight p) b : ℝ) : ℂ) -
                Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
                  ((iteratedDeriv j (symmWeight p) a : ℝ) : ℂ)) +
          (Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) *
              ((iteratedDeriv k (symmWeight p) b : ℝ) : ℂ) -
            Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) *
              ((iteratedDeriv k (symmWeight p) a : ℝ) : ℂ)) := by ring
      _ = _ := by rw [← hpow, hsum]; ring

private lemma tendsto_intervalIntegral_subinterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : IntervalIntegrable f volume (-1) 1) :
    Tendsto (fun n : ℕ ↦
        ∫ y in (-1 + ((n : ℝ) + 2)⁻¹)..(1 - ((n : ℝ) + 2)⁻¹), f y)
      atTop (𝓝 (∫ y in (-1 : ℝ)..1, f y)) := by
  let a : ℕ → ℝ := fun n ↦ -1 + ((n : ℝ) + 2)⁻¹
  let b : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hinv_pos (n : ℕ) : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
  have hinv_le (n : ℕ) : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hab (n : ℕ) : a n ≤ b n := by
    dsimp [a, b]; linarith [hinv_le n]
  have hsub (n : ℕ) : Set.Ioc (a n) (b n) ⊆ Set.Ioc (-1) 1 := by
    intro y hy
    refine ⟨by dsimp [a] at hy; linarith [hy.1, hinv_pos n], ?_⟩
    dsimp [b] at hy; linarith [hy.2, hinv_pos n]
  have heq (n : ℕ) :
      ∫ y in a n..b n, f y =
        ∫ y in (-1 : ℝ)..1, (Set.Ioc (a n) (b n)).indicator f y := by
    rw [intervalIntegral.integral_of_le (hab n), intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (hsub n)]
  change Tendsto (fun n : ℕ ↦ ∫ y in a n..b n, f y) atTop _
  simp_rw [heq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ ‖f y‖) ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun n ↦ ?_
    rw [uIoc_of_le (by norm_num)]
    exact (hf.1.aestronglyMeasurable).indicator measurableSet_Ioc
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun y _ ↦ ?_
    exact norm_indicator_le_norm_self _ _
  · have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne1] with y hy1 hy_mem
    rw [uIoc_of_le (by norm_num)] at hy_mem
    have hy_lt : y < 1 := lt_of_le_of_ne hy_mem.2 hy1
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have ha_lim : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 2)⁻¹ < y + 1 :=
      h0.eventually (gt_mem_nhds (by linarith [hy_mem.1]))
    have hb_lim : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 2)⁻¹ < 1 - y :=
      h0.eventually (gt_mem_nhds (by linarith [hy_lt]))
    have hmem_ev : ∀ᶠ n : ℕ in atTop, y ∈ Set.Ioc (a n) (b n) := by
      filter_upwards [ha_lim, hb_lim] with n hna hnb
      refine ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hmem_ev] with n hn
    exact (indicator_of_mem hn f).symm

private lemma tendsto_add_inv_nhdsGT :
    Tendsto (fun n : ℕ ↦ (-1 : ℝ) + ((n : ℝ) + 2)⁻¹) atTop (𝓝[>] (-1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  · have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    rw [Set.mem_Ioi]; linarith

private lemma tendsto_sub_inv_nhdsLT :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  · have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    rw [Set.mem_Iio]; linarith

private lemma integral_exp_mul_iteratedDeriv_symmWeight {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          ((iteratedDeriv m (symmWeight (α + m)) y : ℝ) : ℂ) =
      (-(Complex.I * (x : ℂ))) ^ m *
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight (α + m) y : ℝ) : ℂ) := by
  have hm0 : (0 : ℝ) < α + (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hint_w : IntervalIntegrable
      (fun y : ℝ ↦ jacobiWeight α α y * (jacobiPoly ℝ α α m).eval y) volume (-1) 1 := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (jacobiPoly ℝ α α m).eval y) (Set.Icc (-1) 1) :=
      (jacobiPoly ℝ α α m).continuous.continuousOn
    simpa only [jacobiWeight_def, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul (by linarith : -1 < α) (by linarith : -1 < α) hcont
  have hint_m_real : IntervalIntegrable
      (fun y : ℝ ↦ iteratedDeriv m (symmWeight (α + m)) y) volume (-1) 1 := by
    refine (hint_w.const_mul ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ))).congr_uIoo fun y hy ↦ ?_
    rw [uIoo_of_le (by norm_num)] at hy
    have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv α α m hy
    have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have hfne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsw : symmWeight (α + m) = fun t : ℝ ↦ (1 - t) ^ (α + m) * (1 + t) ^ (α + m) := rfl
    dsimp only
    rw [hrod, hsw]
    calc (-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ) *
          ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) *
            iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ (α + m) * (1 + t) ^ (α + m)) y)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (((2 : ℝ) ^ m * (m ! : ℝ)) / ((2 : ℝ) ^ m * (m ! : ℝ))) *
            iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ (α + m) * (1 + t) ^ (α + m)) y := by ring
      _ = iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ (α + m) * (1 + t) ^ (α + m)) y := by
            rw [hsign, div_self (mul_ne_zero h2ne hfne), one_mul, one_mul]
  have hint_m : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
        ((iteratedDeriv m (symmWeight (α + m)) y : ℝ) : ℂ)) volume (-1) 1 :=
    (intervalIntegrable_ofReal hint_m_real).continuousOn_mul
      (by fun_prop :
        Continuous fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))).continuousOn
  have hint_0 : IntervalIntegrable
      (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
        ((symmWeight (α + m) y : ℝ) : ℂ)) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont_sw : Continuous (symmWeight (α + m)) :=
      ((Real.continuous_rpow_const hm0.le).comp (continuous_const.sub continuous_id)).mul
        ((Real.continuous_rpow_const hm0.le).comp (continuous_const.add continuous_id))
    exact ((by fun_prop :
        Continuous fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))).mul
      (Complex.continuous_ofReal.comp hcont_sw)).continuousOn
  have hlim_lhs := tendsto_intervalIntegral_subinterval hint_m
  have hlim_int0 := tendsto_intervalIntegral_subinterval hint_0
  have hlim_bdy :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ range m, (-(Complex.I * (x : ℂ))) ^ (m - 1 - j) *
          (Complex.exp (Complex.I * (x : ℂ) * ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
              ((iteratedDeriv j (symmWeight (α + m)) (1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) -
            Complex.exp (Complex.I * (x : ℂ) * ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
              ((iteratedDeriv j (symmWeight (α + m)) (-1 + ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ)))
        atTop (𝓝 0) := by
    have hsum0 : (∑ _ ∈ range m, (0 : ℂ)) = 0 := sum_const_zero
    rw [← hsum0]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hjm : j < m := mem_range.mp hj
    have hright : Tendsto (fun n : ℕ ↦
        Complex.exp (Complex.I * (x : ℂ) * ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
          ((iteratedDeriv j (symmWeight (α + m)) (1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hn : (fun n : ℕ ↦
          ‖Complex.exp (Complex.I * (x : ℂ) * ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
            ((iteratedDeriv j (symmWeight (α + m)) (1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ)‖) =
          fun n : ℕ ↦ |iteratedDeriv j (symmWeight (α + m)) (1 - ((n : ℝ) + 2)⁻¹)| := by
        ext n
        rw [norm_mul, show Complex.I * (x : ℂ) * ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) =
            ((x * (1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      simpa using ((tendsto_iteratedDeriv_symmWeight_right hα hjm).comp
        tendsto_sub_inv_nhdsLT).abs
    have hleft : Tendsto (fun n : ℕ ↦
        Complex.exp (Complex.I * (x : ℂ) * ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
          ((iteratedDeriv j (symmWeight (α + m)) (-1 + ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hn : (fun n : ℕ ↦
          ‖Complex.exp (Complex.I * (x : ℂ) * ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
            ((iteratedDeriv j (symmWeight (α + m)) (-1 + ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ)‖) =
          fun n : ℕ ↦ |iteratedDeriv j (symmWeight (α + m)) (-1 + ((n : ℝ) + 2)⁻¹)| := by
        ext n
        rw [norm_mul, show Complex.I * (x : ℂ) * ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) =
            ((x * (-1 + ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      simpa using ((tendsto_iteratedDeriv_symmWeight_left hα hjm).comp
        tendsto_add_inv_nhdsGT).abs
    simpa using tendsto_const_nhds.mul (hright.sub hleft)
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (-(Complex.I * (x : ℂ))) ^ m *
          (∫ y in (-1 + ((n : ℝ) + 2)⁻¹)..(1 - ((n : ℝ) + 2)⁻¹),
            Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight (α + m) y : ℝ) : ℂ)) +
        ∑ j ∈ range m, (-(Complex.I * (x : ℂ))) ^ (m - 1 - j) *
          (Complex.exp (Complex.I * (x : ℂ) * ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
              ((iteratedDeriv j (symmWeight (α + m)) (1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) -
            Complex.exp (Complex.I * (x : ℂ) * ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
              ((iteratedDeriv j (symmWeight (α + m)) (-1 + ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ)))
      atTop (𝓝 ((-(Complex.I * (x : ℂ))) ^ m *
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight (α + m) y : ℝ) : ℂ))) := by
    simpa only [add_zero] using (tendsto_const_nhds.mul hlim_int0).add hlim_bdy
  have heq_n (n : ℕ) :
      ∫ y in (-1 + ((n : ℝ) + 2)⁻¹)..(1 - ((n : ℝ) + 2)⁻¹),
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((iteratedDeriv m (symmWeight (α + m)) y : ℝ) : ℂ) =
        (-(Complex.I * (x : ℂ))) ^ m *
            (∫ y in (-1 + ((n : ℝ) + 2)⁻¹)..(1 - ((n : ℝ) + 2)⁻¹),
              Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight (α + m) y : ℝ) : ℂ)) +
          ∑ j ∈ range m, (-(Complex.I * (x : ℂ))) ^ (m - 1 - j) *
            (Complex.exp (Complex.I * (x : ℂ) * ((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
                ((iteratedDeriv j (symmWeight (α + m)) (1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) -
              Complex.exp (Complex.I * (x : ℂ) * ((-1 + ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) *
                ((iteratedDeriv j (symmWeight (α + m)) (-1 + ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ)) := by
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ibp_iteratedDeriv_symmWeight (α + m) x (-1 + ((n : ℝ) + 2)⁻¹)
      (1 - ((n : ℝ) + 2)⁻¹) (by linarith) (by linarith) (by linarith) m
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (heq_n n).symm)

private lemma integral_cexp_mul_one_sub_sq_rpow {ν x : ℝ} (hν : -(1 / 2 : ℝ) < ν)
    (hx : 0 < x) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((1 - y ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      ((Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (x / 2) ^ ν *
        Real.besselJ ν x : ℝ) : ℂ) := by
  have hν' : -1 / 2 < ν := by linarith
  have hint_cos : IntervalIntegrable
      (fun y : ℝ ↦ (1 - y ^ 2) ^ (ν - 1 / 2) * Real.cos (x * y)) volume (-1) 1 :=
    Real.intervalIntegrable_poissonBesselJ hν' x
  have hint_base : IntervalIntegrable (fun y : ℝ ↦ (1 - y ^ 2) ^ (ν - 1 / 2)) volume (-1) 1 := by
    simpa using Real.intervalIntegrable_poissonBesselJ hν' 0
  have hint_sin : IntervalIntegrable
      (fun y : ℝ ↦ (1 - y ^ 2) ^ (ν - 1 / 2) * Real.sin (x * y)) volume (-1) 1 :=
    hint_base.mul_continuousOn
      (by fun_prop : Continuous fun y : ℝ ↦ Real.sin (x * y)).continuousOn
  have hsplit : (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
        (((1 - y ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ)) =
      fun y : ℝ ↦ (((1 - y ^ 2) ^ (ν - 1 / 2) * Real.cos (x * y) : ℝ) : ℂ) +
        Complex.I * (((1 - y ^ 2) ^ (ν - 1 / 2) * Real.sin (x * y) : ℝ) : ℂ) := by
    ext y
    have harg : Complex.I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hsplit, intervalIntegral.integral_add (intervalIntegrable_ofReal hint_cos)
      ((intervalIntegrable_ofReal hint_sin).const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hsin_zero : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (ν - 1 / 2) * Real.sin (x * y) = 0 := by
    have hcomp := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun y : ℝ ↦ (1 - y ^ 2) ^ (ν - 1 / 2) * Real.sin (x * y))).symm
    rw [neg_neg] at hcomp
    have hodd : ∫ y in (-1 : ℝ)..1, (1 - (-y) ^ 2) ^ (ν - 1 / 2) * Real.sin (x * -y) =
        - ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (ν - 1 / 2) * Real.sin (x * y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [neg_sq, mul_neg, Real.sin_neg]; ring
    linarith
  have hpois := Real.besselJ_eq_poisson_integral hν' hx
  have hGpos : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpipos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hx2pos : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hx) ν
  have hcos_eq : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (ν - 1 / 2) * Real.cos (x * y) =
      Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (x / 2) ^ ν * Real.besselJ ν x := by
    calc ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (ν - 1 / 2) * Real.cos (x * y)
        = (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (x / 2) ^ ν) *
            ((x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
              ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)) := by
            rw [← mul_assoc]
            have hinv : Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (x / 2) ^ ν *
                ((x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) = 1 := by
              field_simp [hGpos.ne', hpipos.ne', hx2pos.ne']
              exact div_self (by convert hGpos.ne' using 2; ring)
            rw [hinv, one_mul]
      _ = Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2) / (x / 2) ^ ν * Real.besselJ ν x := by
            rw [← hpois]
  rw [hsin_zero, hcos_eq]
  simp

private lemma integral_exp_mul_jacobiPoly_mul_jacobiWeight_pos {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (m : ℕ) (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α) {x : ℝ} (hx : 0 < x) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          ((jacobiWeight α α y * (jacobiPoly ℝ α α m).eval y : ℝ) : ℂ) =
      Complex.I ^ m * ((x ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) *
        (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) /
          (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
          Real.besselJ ((m : ℝ) + α + 1 / 2) x) : ℝ) : ℂ) := by
  have hν : -(1 / 2 : ℝ) < (m : ℝ) + α + 1 / 2 := by
    rcases hm with hm1 | hα1
    · have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsw_eq (p : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
      symmWeight p y = (1 - y ^ 2) ^ p := by
    have h1y : 0 ≤ 1 - y := (sub_pos.mpr hy.2).le
    have hy1 : 0 ≤ 1 + y := by linarith [hy.1]
    rw [symmWeight, ← Real.mul_rpow h1y hy1, show (1 - y) * (1 + y) = 1 - y ^ 2 by ring]
  have heq_poisson : ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight (α + m) y : ℝ) : ℂ) =
      ((Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) /
        (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
        Real.besselJ ((m : ℝ) + α + 1 / 2) x : ℝ) : ℂ) := by
    have hcongr : ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * ((symmWeight (α + m) y : ℝ) : ℂ) =
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            (((1 - y ^ 2) ^ (((m : ℝ) + α + 1 / 2) - 1 / 2) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [hsw_eq (α + m) hy]
      congr 2; ring_nf
    rw [hcongr]
    simpa only [show (m : ℝ) + α + 1 / 2 + 1 / 2 = (m : ℝ) + α + 1 by ring] using
      integral_cexp_mul_one_sub_sq_rpow hν hx
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hcongr : ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((jacobiWeight α α y * (jacobiPoly ℝ α α 0).eval y : ℝ) : ℂ) =
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((symmWeight (α + (0 : ℕ)) y : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      simp [jacobiPoly_zero, jacobiWeight_def, symmWeight]
    rw [hcongr, heq_poisson]
    simp
  · have hrod_int : ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((jacobiWeight α α y * (jacobiPoly ℝ α α m).eval y : ℝ) : ℂ) =
        ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) : ℂ) *
          ∫ y in (-1 : ℝ)..1,
            Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
              ((iteratedDeriv m (symmWeight (α + m)) y : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv α α m hy]
      have hsw : symmWeight (α + m) = fun t : ℝ ↦ (1 - t) ^ (α + m) * (1 + t) ^ (α + m) := rfl
      rw [hsw]
      push_cast; ring
    rw [hrod_int, integral_exp_mul_iteratedDeriv_symmWeight hα m hm_pos x, heq_poisson]
    have hsign : ((-1 : ℂ) ^ m) * (-(Complex.I * (x : ℂ))) ^ m =
        Complex.I ^ m * ((x ^ m : ℝ) : ℂ) := by
      rw [← mul_pow]
      have harg : (-1 : ℂ) * -(Complex.I * (x : ℂ)) = Complex.I * (x : ℂ) := by ring
      rw [harg, mul_pow, Complex.ofReal_pow]
    set B : ℝ := Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) /
      (x / 2) ^ ((m : ℝ) + α + 1 / 2) * Real.besselJ ((m : ℝ) + α + 1 / 2) x
    calc ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) : ℂ) *
          ((-(Complex.I * (x : ℂ))) ^ m * (B : ℂ))
        = (((-1 : ℂ) ^ m) * (-(Complex.I * (x : ℂ))) ^ m) *
            ((B : ℂ) / (((2 : ℝ) ^ m * (m ! : ℝ) : ℝ) : ℂ)) := by push_cast; ring
      _ = (Complex.I ^ m * ((x ^ m : ℝ) : ℂ)) *
            ((B : ℂ) / (((2 : ℝ) ^ m * (m ! : ℝ) : ℝ) : ℂ)) := by rw [hsign]
      _ = Complex.I ^ m * ((x ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) * B : ℝ) : ℂ) := by
            push_cast; ring

end Helpers

/-- **Fourier--Bessel identity for symmetric orthonormal Jacobi polynomials** (`0 < x`):
for `-1 / 2 ≤ α`, `1 ≤ m ∨ -1 / 2 < α`, and `0 < x`,
`∫_{-1}^1 e^{i x y} p_m^{(α, α)}(y) (1 - y^2)^α dy =`
`i^m √π √(2m + 2α + 1) √(Γ(m + 2α + 1) / Γ(m + 1)) J_{m + α + 1/2}(x) / x^{α + 1/2}`. -/
theorem integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight {α : ℝ}
    (hα : -(1 / 2 : ℝ) ≤ α) (m : ℕ) (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α)
    {x : ℝ} (hx : 0 < x) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) =
      Complex.I ^ m * (Real.sqrt Real.pi : ℂ) *
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) : ℂ) *
        ((Real.besselJ ((m : ℝ) + α + 1 / 2) x / x ^ (α + 1 / 2) : ℝ) : ℂ) := by
  have hα1 : -1 < α := by linarith
  have hreg : m ≠ 0 ∨ α + α + 1 ≠ 0 := by
    rcases hm with hm1 | hα'
    · exact Or.inl (by omega)
    · exact Or.inr (by linarith)
  have hfactor : ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) =
      ((Real.sqrt (jacobiNormSq α α m))⁻¹ : ℂ) *
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((jacobiWeight α α y * (jacobiPoly ℝ α α m).eval y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [orthonormalJacobiPoly_def, eval_mul, eval_C]
    push_cast; ring
  rw [hfactor, integral_exp_mul_jacobiPoly_mul_jacobiWeight_pos hα m hm hx]
  have hnorm : jacobiNormSq α α m =
      2 ^ (2 * α + 1) / (2 * (m : ℝ) + 2 * α + 1) *
        (Real.Gamma ((m : ℝ) + α + 1) ^ 2 /
          (Real.Gamma ((m : ℝ) + 2 * α + 1) * (m ! : ℝ))) := by
    rw [jacobiNormSq_eq hα1 hα1 m hreg, show α + α + 1 = 2 * α + 1 by ring,
      show 2 * (m : ℝ) + α + α + 1 = 2 * (m : ℝ) + 2 * α + 1 by ring,
      show (m : ℝ) + α + α + 1 = (m : ℝ) + 2 * α + 1 by ring, sq]
  have h2m_pos : 0 < 2 * (m : ℝ) + 2 * α + 1 := by
    rcases hm with hm1 | hα'
    · have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG1_pos : 0 < Real.Gamma ((m : ℝ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hG2_pos : 0 < Real.Gamma ((m : ℝ) + 2 * α + 1) := by
    refine Real.Gamma_pos_of_pos ?_
    rcases hm with hm1 | hα'
    · have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hsqrt_norm : Real.sqrt (jacobiNormSq α α m) =
      2 ^ (α + 1 / 2) * Real.Gamma ((m : ℝ) + α + 1) /
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) *
          Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) * (m ! : ℝ))) := by
    rw [hnorm, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_sq hG1_pos.le,
      Real.sqrt_eq_rpow (2 ^ (2 * α + 1)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 * α + 1) * (1 / 2) = α + 1 / 2 by ring]
    ring
  have h2pow : (2 : ℝ) ^ ((m : ℝ) + α + 1 / 2) = 2 ^ m * 2 ^ (α + 1 / 2) := by
    rw [show (m : ℝ) + α + 1 / 2 = (m : ℝ) + (α + 1 / 2) by ring,
      Real.rpow_add two_pos, Real.rpow_natCast]
  have hxpow : x ^ ((m : ℝ) + α + 1 / 2) = x ^ m * x ^ (α + 1 / 2) := by
    rw [show (m : ℝ) + α + 1 / 2 = (m : ℝ) + (α + 1 / 2) by ring,
      Real.rpow_add hx, Real.rpow_natCast]
  have hx2div : (x / 2) ^ ((m : ℝ) + α + 1 / 2) =
      (x ^ m * x ^ (α + 1 / 2)) / (2 ^ m * 2 ^ (α + 1 / 2)) := by
    rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2), hxpow, h2pow]
  have hGfac : Real.Gamma ((m : ℝ) + 1) = (m ! : ℝ) := Real.Gamma_nat_eq_factorial m
  have hsqrt_G : Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) * (m ! : ℝ)) =
      Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1)) * Real.sqrt (m ! : ℝ) :=
    Real.sqrt_mul hG2_pos.le _
  have hsqrt_divG : Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) =
      Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1)) / Real.sqrt (m ! : ℝ) := by
    rw [hGfac, Real.sqrt_div hG2_pos.le]
  have hreal_eq :
      (Real.sqrt (jacobiNormSq α α m))⁻¹ *
          (x ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) *
            (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) /
              (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
              Real.besselJ ((m : ℝ) + α + 1 / 2) x)) =
        Real.sqrt Real.pi * Real.sqrt (2 * (m : ℝ) + 2 * α + 1) *
          Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) *
          (Real.besselJ ((m : ℝ) + α + 1 / 2) x / x ^ (α + 1 / 2)) := by
    rw [hsqrt_norm, hx2div, hsqrt_G, hsqrt_divG]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have h2a_ne : (2 : ℝ) ^ (α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hxm_ne : x ^ m ≠ 0 := pow_ne_zero m hx.ne'
    have hxa_ne : x ^ (α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hsfac : Real.sqrt (m ! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
    have hsqfac : Real.sqrt (m ! : ℝ) ^ 2 = (m ! : ℝ) := Real.sq_sqrt hfac_pos.le
    field_simp [h2m_ne, h2a_ne, hxm_ne, hxa_ne, hsfac, hG1_pos.ne', hG2_pos.ne', h2m_pos.ne']
    rw [hsqfac]
  calc ((Real.sqrt (jacobiNormSq α α m))⁻¹ : ℂ) *
        (Complex.I ^ m * ((x ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) *
          (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) /
            (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
            Real.besselJ ((m : ℝ) + α + 1 / 2) x) : ℝ) : ℂ))
      = Complex.I ^ m * ((((Real.sqrt (jacobiNormSq α α m))⁻¹ *
          (x ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) *
            (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + α + 1) /
              (x / 2) ^ ((m : ℝ) + α + 1 / 2) *
              Real.besselJ ((m : ℝ) + α + 1 / 2) x)) : ℝ) : ℂ)) := by
          push_cast; ring
    _ = Complex.I ^ m * ((Real.sqrt Real.pi * Real.sqrt (2 * (m : ℝ) + 2 * α + 1) *
          Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) *
          (Real.besselJ ((m : ℝ) + α + 1 / 2) x / x ^ (α + 1 / 2)) : ℝ) : ℂ) := by
          rw [hreal_eq]
    _ = _ := by push_cast; ring

/-- Negative-frequency Fourier--Bessel evaluation for symmetric orthonormal Jacobi polynomials
at `x < 0`, obtained by reflection symmetry `P_m^{(α, α)}(-y) = (-1)^m P_m^{(α, α)}(y)`. -/
theorem integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_neg {α : ℝ}
    (hα : -(1 / 2 : ℝ) ≤ α) (m : ℕ) (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α)
    {x : ℝ} (hx : x < 0) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) =
      (-1 : ℂ) ^ m * Complex.I ^ m * (Real.sqrt Real.pi : ℂ) *
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) : ℂ) *
        ((Real.besselJ ((m : ℝ) + α + 1 / 2) |x| / |x| ^ (α + 1 / 2) : ℝ) : ℂ) := by
  have hxabs : -x = |x| := (abs_of_neg hx).symm
  have hpos : 0 < |x| := abs_pos.mpr hx.ne
  have hsym := integral_exp_neg_mul_orthonormalJacobiPoly_mul_jacobiWeight α m (-x)
  rw [neg_neg] at hsym
  rw [hsym, hxabs, integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight hα m hm hpos]
  ring

/-- **Complex Fourier--Bessel identity** for symmetric orthonormal Jacobi polynomials, valid for
all nonzero `x : ℝ` using the principal-branch complex Bessel function `Complex.besselJ`. -/
theorem integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_complex {α : ℝ}
    (hα : -(1 / 2 : ℝ) ≤ α) (m : ℕ) (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α)
    {x : ℝ} (hx : x ≠ 0) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((jacobiWeight α α y : ℝ) : ℂ) =
      Complex.I ^ m * (Real.sqrt Real.pi : ℂ) *
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) : ℂ) *
        (Complex.besselJ ((m : ℝ) + α + 1 / 2 : ℂ) (x : ℂ) /
          (x : ℂ) ^ ((α + 1 / 2 : ℝ) : ℂ)) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_neg hα m hm hneg]
    set ν : ℝ := (m : ℝ) + α + 1 / 2
    set μ : ℝ := α + 1 / 2
    have hν_eq : ((ν : ℝ) : ℂ) = (m : ℂ) + (μ : ℂ) := by dsimp [ν, μ]; push_cast; ring
    have hpos_r : 0 < |x| := abs_pos.mpr hx
    have hneg_r : x = -|x| := by rw [abs_of_neg hneg, neg_neg]
    have hcpow_num : ((x : ℂ) / 2) ^ (ν : ℂ) =
        (((|x| : ℝ) : ℂ) / 2) ^ (ν : ℂ) * (-1 : ℂ) ^ m *
          Complex.exp (Real.pi * Complex.I * (μ : ℂ)) := by
      have hx2 : (x : ℂ) / 2 = (((x / 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [hx2, Complex.ofReal_cpow_of_nonpos (by linarith)]
      have habs2 : (-(x / 2 : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) / 2 := by
        rw [abs_of_neg hneg]; push_cast; ring
      have hexp : Complex.exp (Real.pi * Complex.I * (ν : ℂ)) =
          (-1 : ℂ) ^ m * Complex.exp (Real.pi * Complex.I * (μ : ℂ)) := by
        rw [hν_eq, mul_add, Complex.exp_add, show Real.pi * Complex.I * (m : ℂ) =
            (m : ℂ) * (Real.pi * Complex.I) by ring, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
      rw [habs2, hexp]; ring
    have hcpow_den : (x : ℂ) ^ (μ : ℂ) =
        ((|x| : ℝ) : ℂ) ^ (μ : ℂ) * Complex.exp (Real.pi * Complex.I * (μ : ℂ)) := by
      rw [Complex.ofReal_cpow_of_nonpos hneg.le, show -(x : ℂ) = ((|x| : ℝ) : ℂ) by
        rw [abs_of_neg hneg]; push_cast; rfl]
    have hsq : -((x : ℂ) / 2) ^ 2 = -(((|x| : ℝ) : ℂ) / 2) ^ 2 := by
      nth_rw 1 [hneg_r]
      rw [Complex.ofReal_neg]; ring
    have hbessel : Complex.besselJ (ν : ℂ) (x : ℂ) / (x : ℂ) ^ (μ : ℂ) =
        (-1 : ℂ) ^ m * ((Real.besselJ ν |x| / |x| ^ μ : ℝ) : ℂ) := by
      have hreal : ((Real.besselJ ν |x| / |x| ^ μ : ℝ) : ℂ) =
          Complex.besselJ (ν : ℂ) ((|x| : ℝ) : ℂ) / ((|x| : ℝ) : ℂ) ^ (μ : ℂ) := by
        rw [Complex.ofReal_div, Real.ofReal_besselJ_of_pos ν hpos_r,
          Complex.ofReal_cpow hpos_r.le]
      rw [hreal, Complex.besselJ_def]
      dsimp only
      rw [hcpow_num, hcpow_den, hsq]
      have hexp_ne : Complex.exp (Real.pi * Complex.I * (μ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hden_ne : ((|x| : ℝ) : ℂ) ^ (μ : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos_r.ne'))
      field_simp [hexp_ne, hden_ne]
    rw [show ((m : ℝ) + α + 1 / 2 : ℂ) = (ν : ℂ) by dsimp [ν]; push_cast; rfl,
      show ((α + 1 / 2 : ℝ) : ℂ) = (μ : ℂ) by rfl, hbessel]
    ring
  · rw [integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight hα m hm hpos,
      Complex.ofReal_div, Real.ofReal_besselJ_of_pos _ hpos, Complex.ofReal_cpow hpos.le]
    push_cast; rfl

/-- Chebyshev degree-zero Fourier--Bessel identity (`α = -1 / 2`, `m = 0`), valid for all
`x : ℝ` (including `x = 0`):
`∫_{-1}^1 e^{i x y} p_0^{(-1/2, -1/2)}(y) (1 - y^2)^{-1/2} dy = √π J_0(x)`. -/
theorem integral_exp_mul_orthonormalJacobiPoly_neg_half_zero (x : ℝ) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 0).eval y : ℝ) : ℂ) *
          ((jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) =
      (Real.sqrt Real.pi * Real.besselJ 0 x : ℂ) := by
  have hnorm : jacobiNormSq (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 0 = Real.pi := by
    rw [jacobiNormSq_def]
    simpa [jacobiWeight_def] using jacobiPoly_chebyshev_zero_norm
  have hfactor : ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((orthonormalJacobiPoly (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 0).eval y : ℝ) : ℂ) *
          ((jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) =
      ((Real.sqrt Real.pi)⁻¹ : ℂ) *
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
            ((jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [orthonormalJacobiPoly_zero, hnorm, eval_C]
    push_cast; ring
  have hint_w :
      IntervalIntegrable (jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ))) volume (-1) 1 := by
    have hw_fun : jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) =
        fun y : ℝ ↦ (1 - y) ^ (-(1 / 2 : ℝ)) * (1 + y) ^ (-(1 / 2 : ℝ)) * 1 := by
      ext y; rw [jacobiWeight_def, mul_one]
    rw [hw_fun]
    exact intervalIntegrable_jacobiWeight_mul (by norm_num : (-1 : ℝ) < -(1 / 2))
      (by norm_num : (-1 : ℝ) < -(1 / 2))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1) 1))
  have hint_cos : IntervalIntegrable
      (fun y : ℝ ↦ Real.cos (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y)
      volume (-1) 1 :=
    hint_w.continuousOn_mul (by fun_prop : Continuous fun y : ℝ ↦ Real.cos (x * y)).continuousOn
  have hint_sin : IntervalIntegrable
      (fun y : ℝ ↦ Real.sin (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y)
      volume (-1) 1 :=
    hint_w.continuousOn_mul (by fun_prop : Continuous fun y : ℝ ↦ Real.sin (x * y)).continuousOn
  have hsplit : ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          ((jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) =
      ((∫ y in (-1 : ℝ)..1,
        Real.cos (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) := by
    have hfun : (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          ((jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ)) =
        fun y : ℝ ↦
          ((Real.cos (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) +
          Complex.I *
            ((Real.sin (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y : ℝ) : ℂ) := by
      ext y
      have harg : Complex.I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hsin_zero : ∫ y in (-1 : ℝ)..1,
        Real.sin (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y = 0 := by
      have hcomp := (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun y : ℝ ↦ Real.sin (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y)).symm
      rw [neg_neg] at hcomp
      have hodd : ∫ y in (-1 : ℝ)..1,
            Real.sin (x * -y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) (-y) =
          -∫ y in (-1 : ℝ)..1,
            Real.sin (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [jacobiWeight_symm_neg, mul_neg, Real.sin_neg]; ring
      linarith
    rw [hfun, intervalIntegral.integral_add (intervalIntegrable_ofReal hint_cos)
        ((intervalIntegrable_ofReal hint_sin).const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hsin_zero]
    simp
  have hsin_img : Real.sin '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) = Set.Ioo (-1) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨θ, ⟨hθ1, hθ2⟩, hθy⟩ ↦ hθy ▸ ⟨?_, ?_⟩, fun ⟨hy1, hy2⟩ ↦
      ⟨Real.arcsin y, ⟨?_, ?_⟩, Real.sin_arcsin hy1.le hy2.le⟩⟩
    · have hs : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
      rw [← hs]
      exact Real.strictMonoOn_sin
        ⟨le_rfl, (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)⟩
        ⟨hθ1.le, hθ2.le⟩ hθ1
    · rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨hθ1.le, hθ2.le⟩
        ⟨(by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2), le_rfl⟩ hθ2
    · rw [← Real.arcsin_neg_one]
      exact Real.strictMonoOn_arcsin ⟨le_rfl, by norm_num⟩ ⟨hy1.le, hy2.le⟩ hy1
    · rw [← Real.arcsin_one]
      exact Real.strictMonoOn_arcsin ⟨hy1.le, hy2.le⟩ ⟨by norm_num, le_rfl⟩ hy2
  have hsin_inj : InjOn Real.sin (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (Real.strictMonoOn_sin.mono Ioo_subset_Icc_self).injOn
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hsin_inj
    (fun y : ℝ ↦ Real.cos (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y)
  rw [hsin_img] at hsub
  have hcos_sub : ∫ y in (-1 : ℝ)..1,
        Real.cos (x * y) * jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) y =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos (x * Real.sin θ) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, hsub,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have h1sin : (1 - Real.sin θ) * (1 + Real.sin θ) = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have h1m : 0 ≤ 1 - Real.sin θ := by linarith [Real.sin_le_one θ]
    have h1p : 0 ≤ 1 + Real.sin θ := by linarith [Real.neg_one_le_sin θ]
    have hw_eq : jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) (Real.sin θ) = (Real.cos θ)⁻¹ := by
      rw [jacobiWeight_def, ← Real.mul_rpow h1m h1p, h1sin,
        ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [smul_eq_mul, abs_of_pos hcos_pos, hw_eq]
    field_simp [hcos_pos.ne']
  have htrig_sym : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos (x * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by
    have hint_g (a b : ℝ) :
        IntervalIntegrable (fun θ : ℝ ↦ Real.cos (x * Real.sin θ)) volume a b :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (x * Real.sin θ)).intervalIntegrable a b
    have hleft : ∫ θ in (-(Real.pi / 2))..0, Real.cos (x * Real.sin θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.sin θ) := by
      have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun θ : ℝ ↦ Real.cos (x * Real.sin θ))).symm
      rw [neg_zero] at hc
      rw [hc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_neg, mul_neg, Real.cos_neg]
    have hright : ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (x * Real.sin θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.sin θ) := by
      have hc := (intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ Real.cos (x * Real.sin θ)) Real.pi
        (a := (0 : ℝ)) (b := Real.pi / 2)).symm
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
      rw [hc]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_pi_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_g (-(Real.pi / 2)) 0) (hint_g 0 (Real.pi / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_g 0 (Real.pi / 2)) (hint_g (Real.pi / 2) Real.pi),
      hleft, hright]
  have hbess : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) =
      Real.pi * Real.besselJ 0 x := by
    have hb := Real.besselJ_int_eq_integral 0 x
    simp only [Int.cast_zero, zero_mul, sub_zero] at hb
    rw [hb]; field_simp [Real.pi_ne_zero]
  rw [hfactor, hsplit, hcos_sub, htrig_sym, hbess]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hreal : (Real.sqrt Real.pi)⁻¹ * (Real.pi * Real.besselJ 0 x) =
      Real.sqrt Real.pi * Real.besselJ 0 x := by
    field_simp [hpi_ne]
    rw [Real.sq_sqrt Real.pi_pos.le]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hreal]
  push_cast; rfl

/-- Zero-frequency integral of `orthonormalJacobiPoly α α m * jacobiWeight α α` on `[-1, 1]`
for all `-1 < α` and `m : ℕ`. -/
theorem integral_orthonormalJacobiPoly_mul_jacobiWeight {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫ y in (-1 : ℝ)..1, (orthonormalJacobiPoly α α m).eval y * jacobiWeight α α y =
      if m = 0 then Real.sqrt (jacobiNormSq α α 0) else 0 := by
  have h := integral_orthonormalJacobiPoly_mul_intervalIntegral hα hα m 0
  have hrewrite : ∫ y in (-1 : ℝ)..1, jacobiWeight α α y *
        (orthonormalJacobiPoly α α m).eval y * (orthonormalJacobiPoly α α 0).eval y =
      (Real.sqrt (jacobiNormSq α α 0))⁻¹ *
        ∫ y in (-1 : ℝ)..1, (orthonormalJacobiPoly α α m).eval y * jacobiWeight α α y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [orthonormalJacobiPoly_zero, eval_C]
    ring
  rw [hrewrite] at h
  have hsqrt_ne : Real.sqrt (jacobiNormSq α α 0) ≠ 0 :=
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hα 0)).ne'
  have hmul := congrArg (Real.sqrt (jacobiNormSq α α 0) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul] at hmul
  rw [hmul]
  split_ifs <;> simp

end Polynomial

end
