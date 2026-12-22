module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import PaperLib.Analysis.Nevanlinna.WeightedDeficiency
public import Mathlib.Algebra.MvPolynomial.Derivation

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Differential Polynomials, Transcendence Characterization, Deficiency, and Clunie's Lemma

Meromorphic and rational-coefficient differential polynomials, Nevanlinna characterization of
transcendence versus rationality, deficiency bounds, and Clunie's lemma for meromorphic functions
(general small-error form and unconditional `O(log r)` finite-order form), with witnesses.

## Main declarations

* `ValueDistribution.evalMeromDiffPoly`, `ValueDistribution.evalRatDiffPoly`,
  `ValueDistribution.ratFuncDeriv`, `ValueDistribution.diffPolyDeriv`,
  `ValueDistribution.diffPolyIterDeriv`
* `ValueDistribution.evalRatDiffPoly_evalRatFunc_mul_cexp_poly`,
  `ValueDistribution.isRationalFunction_of_finite_poles_isBigO_log`,
  `ValueDistribution.isTranscendental_iff_not_isRationalFunction`,
  `ValueDistribution.isTranscendental_of_finite_poles_not_isRationalFunction`
* `ValueDistribution.deficiency`, `ValueDistribution.deficiency_eq_classicalDeficiency`,
  `ValueDistribution.deficiency_nonneg`, `ValueDistribution.deficiency_le_one`
* `ValueDistribution.proximity_isSmallError_of_pow_mul_eq_diffPoly`,
  `ValueDistribution.isBigO_proximity_log_of_pow_mul_eq_diffPoly_finiteOrder`,
  `ValueDistribution.isBigO_proximity_log_of_pow_mul_eq_ratDiffPoly_finiteOrder`

## References

* Tania Biswas, Sayantan Maity, Abhijit Banerjee, *On transcendental meromorphic solutions of
  certain types of differential equations*, arXiv:2103.14893 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open scoped ENNReal
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Section 1: Differential Polynomials and Formal Differentiation -/

section DiffPoly

/-- Evaluate a differential polynomial `P : MvPolynomial ℕ (ℂ → ℂ)` on `f : ℂ → ℂ` at `z : ℂ`. -/
@[expose] noncomputable def evalMeromDiffPoly (P : MvPolynomial ℕ (ℂ → ℂ)) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  ∑ d ∈ P.support, P.coeff d z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i

/-- Evaluate a rational differential polynomial `P : MvPolynomial ℕ (RatFunc ℂ)` on `f` at `z`. -/
@[expose] noncomputable def evalRatDiffPoly (P : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    ℂ :=
  ∑ d ∈ P.support, evalRatFunc (P.coeff d) z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i

/-- Definitional unfolding of `ValueDistribution.evalMeromDiffPoly`. -/
theorem evalMeromDiffPoly_def (P : MvPolynomial ℕ (ℂ → ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalMeromDiffPoly P f z =
      ∑ d ∈ P.support, P.coeff d z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i := rfl

/-- Definitional unfolding of `ValueDistribution.evalRatDiffPoly`. -/
theorem evalRatDiffPoly_def (P : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly P f z =
      ∑ d ∈ P.support, evalRatFunc (P.coeff d) z *
        ∏ i ∈ d.support, iteratedDeriv i f z ^ d i := rfl

@[simp] theorem evalMeromDiffPoly_zero (f : ℂ → ℂ) (z : ℂ) :
    evalMeromDiffPoly (0 : MvPolynomial ℕ (ℂ → ℂ)) f z = 0 := by simp [evalMeromDiffPoly]

@[simp] theorem evalMeromDiffPoly_C (a : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalMeromDiffPoly (MvPolynomial.C a) f z = a z := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · rw [evalMeromDiffPoly_def, MvPolynomial.support_C, ite_eq_right ha, Finset.sum_singleton]; simp

@[simp] theorem evalMeromDiffPoly_X (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    evalMeromDiffPoly (MvPolynomial.X k : MvPolynomial ℕ (ℂ → ℂ)) f z = iteratedDeriv k f z := by
  rw [evalMeromDiffPoly_def, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

@[simp] theorem evalRatDiffPoly_zero (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (0 : MvPolynomial ℕ (RatFunc ℂ)) f z = 0 := by simp [evalRatDiffPoly]

@[simp] theorem evalRatDiffPoly_one (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (1 : MvPolynomial ℕ (RatFunc ℂ)) f z = 1 := by
  classical
  rw [evalRatDiffPoly_def, ← MvPolynomial.C_1, MvPolynomial.support_C,
    ite_eq_right (one_ne_zero : (1 : RatFunc ℂ) ≠ 0), Finset.sum_singleton]; simp

@[simp] theorem evalRatDiffPoly_C (r : RatFunc ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (MvPolynomial.C r) f z = evalRatFunc r z := by
  classical
  by_cases hr : r = 0
  · subst hr; simp
  · rw [evalRatDiffPoly_def, MvPolynomial.support_C, ite_eq_right hr, Finset.sum_singleton]; simp

@[simp] theorem evalRatDiffPoly_X (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (MvPolynomial.X k : MvPolynomial ℕ (RatFunc ℂ)) f z = iteratedDeriv k f z := by
  rw [evalRatDiffPoly_def, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]; simp

private lemma evalRatDiffPoly_eq_sum_of_subset {P : MvPolynomial ℕ (RatFunc ℂ)}
    {s : Finset (ℕ →₀ ℕ)} (hs : P.support ⊆ s) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly P f z =
      ∑ d ∈ s, evalRatFunc (P.coeff d) z * ∏ i ∈ d.support, iteratedDeriv i f z ^ d i := by
  rw [evalRatDiffPoly_def]
  exact Finset.sum_subset hs fun d _ hd ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hd, evalRatFunc_zero, zero_mul]

private lemma prod_monomial_add (d₁ d₂ : ℕ →₀ ℕ) (g : ℕ → ℂ) :
    (∏ i ∈ (d₁ + d₂).support, g i ^ (d₁ + d₂) i) =
      (∏ i ∈ d₁.support, g i ^ d₁ i) * ∏ i ∈ d₂.support, g i ^ d₂ i := by
  classical
  have hexp : ∀ (d : ℕ →₀ ℕ) (s : Finset ℕ), d.support ⊆ s →
      ∏ i ∈ d.support, g i ^ d i = ∏ i ∈ s, g i ^ d i := fun d s hs ↦
    Finset.prod_subset hs fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hexp (d₁ + d₂) (d₁.support ∪ d₂.support) Finsupp.support_add,
    hexp d₁ (d₁.support ∪ d₂.support) Finset.subset_union_left,
    hexp d₂ (d₁.support ∪ d₂.support) Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [add_apply, pow_add]

/-- Pointwise negation compatibility for `ValueDistribution.evalRatDiffPoly`. -/
theorem evalRatDiffPoly_neg (P : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (-P) f z = -evalRatDiffPoly P f z := by
  simp only [evalRatDiffPoly_def, MvPolynomial.support_neg, AddMonoidAlgebra.coeff_neg,
    FunLike.coe_neg, Pi.neg_apply, evalRatFunc_neg, neg_mul, Finset.sum_neg_distrib]

/-- Scalar multiplication compatibility for `ValueDistribution.evalRatDiffPoly` with `c : ℂ`. -/
theorem evalRatDiffPoly_smul (c : ℂ) (P : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (MvPolynomial.C (RatFunc.C c) * P) f z = c * evalRatDiffPoly P f z := by
  classical
  have hsupp : (MvPolynomial.C (RatFunc.C c) * P).support ⊆ P.support := fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (by simp [h0])
  rw [evalRatDiffPoly_eq_sum_of_subset hsupp, evalRatDiffPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.coeff_C_mul]
  have hCmul : evalRatFunc (RatFunc.C c * P.coeff d) z = c * evalRatFunc (P.coeff d) z := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hrel := RatFunc.num_denom_mul (RatFunc.C c) (P.coeff d)
      simp only [RatFunc.num_C, RatFunc.denom_C, one_mul] at hrel
      have hden : (RatFunc.C c * P.coeff d).denom = (P.coeff d).denom :=
        eq_of_monic_of_associated (RatFunc.monic_denom _) (RatFunc.monic_denom _) <|
          associated_of_dvd_dvd
            ((RatFunc.isCoprime_num_denom _).symm.dvd_of_dvd_mul_left
              ⟨Polynomial.C c * (P.coeff d).num, by rw [hrel]; ring⟩)
            ((RatFunc.isCoprime_num_denom _).symm.dvd_of_dvd_mul_left
              ⟨Polynomial.C c⁻¹ * (RatFunc.C c * P.coeff d).num, by
                have hmul := congr_arg (Polynomial.C c⁻¹ * ·) hrel
                have hcancel : Polynomial.C c⁻¹ * (Polynomial.C c * (P.coeff d).num *
                    (RatFunc.C c * P.coeff d).denom) =
                    (P.coeff d).num * (RatFunc.C c * P.coeff d).denom := by
                  rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
                rw [hcancel] at hmul; linear_combination hmul.symm⟩)
      have hnum : (RatFunc.C c * P.coeff d).num = Polynomial.C c * (P.coeff d).num := by
        rw [hden] at hrel; exact mul_right_cancel₀ (RatFunc.denom_ne_zero _) hrel
      rw [evalRatFunc_def, evalRatFunc_def, hnum, hden, eval_mul, eval_C, mul_div_assoc]
  rw [hCmul]; ring

/-- Addition compatibility for `ValueDistribution.evalRatDiffPoly` on a codiscrete subset of `ℂ`. -/
theorem evalRatDiffPoly_add_eventuallyEq (P Q : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatDiffPoly (P + Q) f =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatDiffPoly P f z + evalRatDiffPoly Q f z := by
  classical
  filter_upwards [(eventually_all_finset (P.support ∪ Q.support)).mpr fun d _ ↦
    evalRatFunc_add_eventuallyEq (P.coeff d) (Q.coeff d)] with z hz
  rw [evalRatDiffPoly_eq_sum_of_subset MvPolynomial.support_add,
    evalRatDiffPoly_eq_sum_of_subset Finset.subset_union_left,
    evalRatDiffPoly_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply, hz d hd, add_mul]

/-- Subtraction compatibility for `ValueDistribution.evalRatDiffPoly` on a codiscrete subset of
`ℂ`. -/
theorem evalRatDiffPoly_sub_eventuallyEq (P Q : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatDiffPoly (P - Q) f =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatDiffPoly P f z - evalRatDiffPoly Q f z := by
  rw [sub_eq_add_neg]
  filter_upwards [evalRatDiffPoly_add_eventuallyEq P (-Q) f] with z hz
  rw [hz, evalRatDiffPoly_neg, sub_eq_add_neg]

private lemma prod_single_one (k : ℕ) (g : ℕ → ℂ) :
    (∏ i ∈ (Finsupp.single k (1 : ℕ)).support, g i ^ (Finsupp.single k (1 : ℕ)) i) = g k := by
  simp [Finsupp.support_single]

private lemma evalRatDiffPoly_mul_X (P : MvPolynomial ℕ (RatFunc ℂ)) (k : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly (P * MvPolynomial.X k) f z =
      evalRatDiffPoly P f z * iteratedDeriv k f z := by
  classical
  have hsupp : (P * MvPolynomial.X k).support ⊆ P.support.image (· + Finsupp.single k 1) := by
    intro d hd; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X'] at hd
    split_ifs at hd with hk
    · exact Finset.mem_image.mpr ⟨d - Finsupp.single k 1, MvPolynomial.mem_support_iff.mpr hd,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)))⟩
    · exact absurd rfl hd
  rw [evalRatDiffPoly_eq_sum_of_subset hsupp,
    Finset.sum_image fun _ _ _ _ heq ↦ add_right_cancel heq, evalRatDiffPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.coeff_mul_X, prod_monomial_add, prod_single_one]; ring

/-- Multiplication compatibility for `ValueDistribution.evalRatDiffPoly` on a codiscrete subset of
`ℂ`. -/
theorem evalRatDiffPoly_mul_eventuallyEq (P Q : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatDiffPoly (P * Q) f =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatDiffPoly P f z * evalRatDiffPoly Q f z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hsupp : (MvPolynomial.C a * Q).support ⊆ Q.support := fun d hd ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
      exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (by simp [h0])
    filter_upwards [(eventually_all_finset Q.support).mpr fun d _ ↦
      evalRatFunc_mul_eventuallyEq a (Q.coeff d)] with z hz
    rw [evalRatDiffPoly_C, evalRatDiffPoly_eq_sum_of_subset hsupp, evalRatDiffPoly_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.coeff_C_mul, hz d hd]; ring
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul]
    filter_upwards [evalRatDiffPoly_add_eventuallyEq (P₁ * Q) (P₂ * Q) f, ih₁, ih₂,
      evalRatDiffPoly_add_eventuallyEq P₁ P₂ f] with z hadd h1 h2 hP
    rw [hadd, h1, h2, hP, add_mul]
  | mul_X P k ih =>
    rw [show P * MvPolynomial.X k * Q = P * Q * MvPolynomial.X k by ring]
    filter_upwards [ih] with z hz
    rw [evalRatDiffPoly_mul_X, evalRatDiffPoly_mul_X, hz]; ring

/-- If every active coefficient `P.coeff d` (`d ∈ P.support`) and `f` are meromorphic on `ℂ`, then
`evalMeromDiffPoly P f` is meromorphic on `ℂ`. -/
theorem meromorphic_evalMeromDiffPoly {P : MvPolynomial ℕ (ℂ → ℂ)} {f : ℂ → ℂ}
    (hcoeff : ∀ d ∈ P.support, Meromorphic (P.coeff d)) (hf : Meromorphic f) :
    Meromorphic (evalMeromDiffPoly P f) := fun z ↦
  MeromorphicAt.fun_sum fun d hd ↦ (hcoeff d hd z).fun_mul <|
    MeromorphicAt.fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i z).fun_pow (d i)

/-- For any rational-coefficient differential polynomial `P` and meromorphic `f`,
`evalRatDiffPoly P f` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_evalRatDiffPoly (P : MvPolynomial ℕ (RatFunc ℂ)) {f : ℂ → ℂ}
    (hf : Meromorphic f) : Meromorphic (evalRatDiffPoly P f) := fun z ↦
  MeromorphicAt.fun_sum fun d _ ↦ (meromorphic_evalRatFunc (P.coeff d) z).fun_mul <|
    MeromorphicAt.fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i z).fun_pow (d i)

private lemma coeff_map_monomial_sum (P : MvPolynomial ℕ (RatFunc ℂ)) (d : ℕ →₀ ℕ) :
    (∑ e ∈ P.support, MvPolynomial.monomial e (evalRatFunc (P.coeff e))).coeff d =
      if d ∈ P.support then evalRatFunc (P.coeff d) else 0 := by
  classical
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right h.symm) (fun h ↦ absurd hd h),
      ite_eq_left hd]
    simp
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by rintro rfl; exact hd hb), ite_eq_right hd]

/-- Rational differential polynomial evaluation coincides with meromorphic differential polynomial
evaluation after mapping coefficients through `evalRatFunc`. -/
theorem evalRatDiffPoly_eq_evalMeromDiffPoly (P : MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalRatDiffPoly P f z =
      evalMeromDiffPoly
        (∑ d ∈ P.support, MvPolynomial.monomial d (evalRatFunc (P.coeff d))) f z := by
  classical
  have hsupp : (∑ d ∈ P.support, MvPolynomial.monomial d (evalRatFunc (P.coeff d))).support ⊆
      P.support := fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_map_monomial_sum] at hd
    by_contra hnot; exact hd (ite_eq_right hnot)
  rw [evalRatDiffPoly_def, evalMeromDiffPoly_def]
  symm
  rw [Finset.sum_subset hsupp fun d _ hd ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hd, Pi.zero_apply, zero_mul]]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [coeff_map_monomial_sum, ite_eq_left hd]

/-- Formal derivative on `RatFunc ℂ`, defined via the quotient rule on canonical numerator and
denominator polynomials. -/
@[expose] noncomputable def ratFuncDeriv (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ)
      (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) /
    algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2)

/-- Definitional formula for `ValueDistribution.ratFuncDeriv`. -/
theorem ratFuncDeriv_def (r : RatFunc ℂ) :
    ratFuncDeriv r =
      algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) /
        algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2) := rfl

private lemma poly_eval_ne_zero_codiscrete_local {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]; intro z
  have hfin : {w : ℂ | p.eval w = 0}.Finite :=
    p.roots.toFinset.finite_toSet.subset fun w hw ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hw
  exact mem_of_superset (inter_mem_nhdsWithin _
    ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

/-- The complex derivative of `evalRatFunc r` agrees codiscretely with
`evalRatFunc (ratFuncDeriv r)`. -/
theorem evalRatFunc_ratFuncDeriv_eventuallyEq (r : RatFunc ℂ) :
    deriv (evalRatFunc r) =ᶠ[codiscrete ℂ] evalRatFunc (ratFuncDeriv r) := by
  have hq2 : r.denom ^ 2 ≠ 0 := pow_ne_zero 2 (RatFunc.denom_ne_zero r)
  filter_upwards [evalRatFunc_eq_div_eventuallyEq hq2 (ratFuncDeriv_def r),
    poly_eval_ne_zero_codiscrete_local (RatFunc.denom_ne_zero r)] with z hdz hqz
  have hdiv : evalRatFunc r = (fun x ↦ r.num.eval x) / (fun x ↦ r.denom.eval x) :=
    funext (evalRatFunc_def r)
  rw [hdz, hdiv, ((Polynomial.hasDerivAt r.num z).div (Polynomial.hasDerivAt r.denom z) hqz).deriv]
  simp

@[simp] theorem ratFuncDeriv_C (c : ℂ) : ratFuncDeriv (RatFunc.C c) = 0 := by simp [ratFuncDeriv]

@[simp] theorem ratFuncDeriv_zero : ratFuncDeriv 0 = 0 := by simpa using ratFuncDeriv_C 0

@[simp] theorem ratFuncDeriv_one : ratFuncDeriv 1 = 0 := by simpa using ratFuncDeriv_C 1

@[simp] theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℂ) = 1 := by simp [ratFuncDeriv]

/-- `ratFuncDeriv` on embedded polynomials equals `Polynomial.derivative`. -/
theorem ratFuncDeriv_algebraMap (p : ℂ[X]) :
    ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative p) := by
  simp [ratFuncDeriv, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

private lemma codiscrete_deriv_eq {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
    Filter.EventuallyEq.nhdsNE_deriv (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)

/-- Additivity of `ValueDistribution.ratFuncDeriv`. -/
theorem ratFuncDeriv_add (r₁ r₂ : RatFunc ℂ) :
    ratFuncDeriv (r₁ + r₂) = ratFuncDeriv r₁ + ratFuncDeriv r₂ := by
  refine evalRatFunc_injective_codiscrete ?_
  filter_upwards [evalRatFunc_ratFuncDeriv_eventuallyEq (r₁ + r₂),
    evalRatFunc_ratFuncDeriv_eventuallyEq r₁, evalRatFunc_ratFuncDeriv_eventuallyEq r₂,
    evalRatFunc_add_eventuallyEq (ratFuncDeriv r₁) (ratFuncDeriv r₂),
    codiscrete_deriv_eq (evalRatFunc_add_eventuallyEq r₁ r₂),
    (meromorphic_evalRatFunc r₁).meromorphicOn.analyticAt_mem_codiscreteWithin,
    (meromorphic_evalRatFunc r₂).meromorphicOn.analyticAt_mem_codiscreteWithin]
    with z h12 h1 h2 hadd hda han1 han2
  rw [← h12, hadd, ← h1, ← h2, hda, deriv_fun_add han1.differentiableAt han2.differentiableAt]

/-- Leibniz rule for `ValueDistribution.ratFuncDeriv`. -/
theorem ratFuncDeriv_mul (r₁ r₂ : RatFunc ℂ) :
    ratFuncDeriv (r₁ * r₂) = ratFuncDeriv r₁ * r₂ + r₁ * ratFuncDeriv r₂ := by
  refine evalRatFunc_injective_codiscrete ?_
  filter_upwards [evalRatFunc_ratFuncDeriv_eventuallyEq (r₁ * r₂),
    evalRatFunc_ratFuncDeriv_eventuallyEq r₁, evalRatFunc_ratFuncDeriv_eventuallyEq r₂,
    evalRatFunc_add_eventuallyEq (ratFuncDeriv r₁ * r₂) (r₁ * ratFuncDeriv r₂),
    evalRatFunc_mul_eventuallyEq (ratFuncDeriv r₁) r₂,
    evalRatFunc_mul_eventuallyEq r₁ (ratFuncDeriv r₂),
    codiscrete_deriv_eq (evalRatFunc_mul_eventuallyEq r₁ r₂),
    (meromorphic_evalRatFunc r₁).meromorphicOn.analyticAt_mem_codiscreteWithin,
    (meromorphic_evalRatFunc r₂).meromorphicOn.analyticAt_mem_codiscreteWithin]
    with z h12 h1 h2 hadd hm1 hm2 hdm han1 han2
  rw [← h12, hadd, hm1, hm2, ← h1, ← h2, hdm,
    deriv_fun_mul han1.differentiableAt han2.differentiableAt]

/-- Total formal derivative `diffPolyDeriv` on `MvPolynomial ℕ (RatFunc ℂ)`, acting as the unique
derivation sending `C r ↦ C (ratFuncDeriv r)` and `X i ↦ X (i + 1)`. -/
@[expose] noncomputable def diffPolyDeriv (P : MvPolynomial ℕ (RatFunc ℂ)) :
    MvPolynomial ℕ (RatFunc ℂ) :=
  (∑ d ∈ P.support, MvPolynomial.monomial d (ratFuncDeriv (P.coeff d))) +
    MvPolynomial.mkDerivation (RatFunc ℂ) (fun i ↦ MvPolynomial.X (i + 1)) P

/-- Definitional formula for `ValueDistribution.diffPolyDeriv`. -/
theorem diffPolyDeriv_def (P : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyDeriv P =
      (∑ d ∈ P.support, MvPolynomial.monomial d (ratFuncDeriv (P.coeff d))) +
        MvPolynomial.mkDerivation (RatFunc ℂ) (fun i ↦ MvPolynomial.X (i + 1)) P := rfl

private noncomputable def coeffPart (P : MvPolynomial ℕ (RatFunc ℂ)) :
    MvPolynomial ℕ (RatFunc ℂ) :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (ratFuncDeriv (P.coeff d))

private lemma coeff_coeffPart (P : MvPolynomial ℕ (RatFunc ℂ)) (d : ℕ →₀ ℕ) :
    (coeffPart P).coeff d = ratFuncDeriv (P.coeff d) := by
  classical
  simp only [coeffPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right h.symm) (fun h ↦ absurd hd h)]; simp
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by rintro rfl; exact hd hb),
      MvPolynomial.notMem_support_iff.mp hd, ratFuncDeriv_zero]

private lemma coeffPart_add (P Q : MvPolynomial ℕ (RatFunc ℂ)) :
    coeffPart (P + Q) = coeffPart P + coeffPart Q := by
  ext d; simp [coeff_coeffPart, ratFuncDeriv_add]

private lemma coeffPart_monomial (d : ℕ →₀ ℕ) (r : RatFunc ℂ) :
    coeffPart (MvPolynomial.monomial d r) = MvPolynomial.monomial d (ratFuncDeriv r) := by
  ext e; simp only [coeff_coeffPart, MvPolynomial.coeff_monomial]; split_ifs <;> simp

private lemma coeffPart_mul (P Q : MvPolynomial ℕ (RatFunc ℂ)) :
    coeffPart (P * Q) = coeffPart P * Q + P * coeffPart Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial d₁ r₁ =>
    induction Q using MvPolynomial.induction_on' with
    | monomial d₂ r₂ =>
      rw [MvPolynomial.monomial_mul_monomial, coeffPart_monomial, coeffPart_monomial,
        coeffPart_monomial, ratFuncDeriv_mul, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, map_add]
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, coeffPart_add, ih₁, ih₂, coeffPart_add, mul_add, mul_add]; ring
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, coeffPart_add, ih₁, ih₂, coeffPart_add, add_mul, add_mul]; ring

private lemma totalDegree_coeffPart_le (P : MvPolynomial ℕ (RatFunc ℂ)) :
    (coeffPart P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_le_of_support_subset fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_coeffPart] at hd
    exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (by rw [h0, ratFuncDeriv_zero])

@[simp] theorem diffPolyDeriv_C (r : RatFunc ℂ) :
    diffPolyDeriv (MvPolynomial.C r) = MvPolynomial.C (ratFuncDeriv r) := by
  change coeffPart (MvPolynomial.C r) +
      MvPolynomial.mkDerivation (RatFunc ℂ) (fun i ↦ MvPolynomial.X (i + 1)) (MvPolynomial.C r) = _
  rw [show MvPolynomial.C r = MvPolynomial.monomial 0 r from rfl, coeffPart_monomial]
  change MvPolynomial.C (ratFuncDeriv r) +
      MvPolynomial.mkDerivation (RatFunc ℂ) (fun i ↦ MvPolynomial.X (i + 1))
        (algebraMap (RatFunc ℂ) (MvPolynomial ℕ (RatFunc ℂ)) r) = _
  rw [Derivation.map_algebraMap, add_zero]

@[simp] theorem diffPolyDeriv_X (i : ℕ) :
    diffPolyDeriv (MvPolynomial.X i : MvPolynomial ℕ (RatFunc ℂ)) = MvPolynomial.X (i + 1) := by
  change coeffPart (MvPolynomial.X i) +
      MvPolynomial.mkDerivation (RatFunc ℂ) (fun j ↦ MvPolynomial.X (j + 1)) (MvPolynomial.X i) = _
  rw [MvPolynomial.X, coeffPart_monomial, ratFuncDeriv_one, map_zero, zero_add, ← MvPolynomial.X,
    MvPolynomial.mkDerivation_X]

/-- Additivity of `ValueDistribution.diffPolyDeriv`. -/
theorem diffPolyDeriv_add (P Q : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyDeriv (P + Q) = diffPolyDeriv P + diffPolyDeriv Q := by
  change coeffPart (P + Q) + _ = (coeffPart P + _) + (coeffPart Q + _)
  rw [coeffPart_add, map_add]; ring

/-- Leibniz rule for `ValueDistribution.diffPolyDeriv`. -/
theorem diffPolyDeriv_mul (P Q : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyDeriv (P * Q) = diffPolyDeriv P * Q + P * diffPolyDeriv Q := by
  change coeffPart (P * Q) + _ = (coeffPart P + _) * Q + P * (coeffPart Q + _)
  rw [coeffPart_mul, Derivation.leibniz]; simp only [smul_eq_mul]; ring

/-- Formal differentiation does not increase total degree:
`(diffPolyDeriv P).totalDegree ≤ P.totalDegree`. -/
theorem totalDegree_diffPolyDeriv_le (P : MvPolynomial ℕ (RatFunc ℂ)) :
    (diffPolyDeriv P).totalDegree ≤ P.totalDegree := by
  let D := MvPolynomial.mkDerivation (RatFunc ℂ)
    (fun i : ℕ ↦ (MvPolynomial.X (i + 1) : MvPolynomial ℕ (RatFunc ℂ)))
  change (coeffPart P + D P).totalDegree ≤ _
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_coeffPart_le P) ?_)
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [show D (MvPolynomial.monomial d (P.coeff d)) =
      (P.coeff d) • d.sum fun i k ↦
        MvPolynomial.monomial (d - Finsupp.single i 1) (k : RatFunc ℂ) * MvPolynomial.X (i + 1) by
      simpa only [D, smul_eq_mul] using MvPolynomial.mkDerivation_monomial (R := RatFunc ℂ)
        (fun i : ℕ ↦ (MvPolynomial.X (i + 1) : MvPolynomial ℕ (RatFunc ℂ))) d (P.coeff d)]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  have h1 : (MvPolynomial.monomial (d - Finsupp.single i 1) (d i : RatFunc ℂ) *
      (MvPolynomial.X (i + 1) : MvPolynomial ℕ (RatFunc ℂ))).totalDegree ≤
      (d - Finsupp.single i 1).sum (fun _ n ↦ n) + 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
      (MvPolynomial.totalDegree_monomial_le _ _) (by simp))
  have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hsum_sub : (d - Finsupp.single i 1).sum (fun _ n ↦ n) + 1 = d.sum (fun _ n ↦ n) := by
    have hsplit : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hdi)
    conv_rhs => rw [← hsplit]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  rw [hsum_sub] at h1
  exact h1.trans (MvPolynomial.le_totalDegree hd)

/-- For any rational differential polynomial `P` and meromorphic `f`, the complex derivative of
`evalRatDiffPoly P f` agrees codiscretely with `evalRatDiffPoly (diffPolyDeriv P) f`. -/
theorem deriv_evalRatDiffPoly_eventuallyEq (P : MvPolynomial ℕ (RatFunc ℂ)) {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    deriv (evalRatDiffPoly P f) =ᶠ[codiscrete ℂ] evalRatDiffPoly (diffPolyDeriv P) f := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have h1 : evalRatDiffPoly (MvPolynomial.C r) f = evalRatFunc r := funext (evalRatDiffPoly_C r f)
    have h2 : evalRatDiffPoly (diffPolyDeriv (MvPolynomial.C r)) f =
        evalRatFunc (ratFuncDeriv r) := by
      rw [diffPolyDeriv_C]; exact funext (evalRatDiffPoly_C (ratFuncDeriv r) f)
    rw [h1, h2]; exact evalRatFunc_ratFuncDeriv_eventuallyEq r
  | add P₁ P₂ ih₁ ih₂ =>
    rw [diffPolyDeriv_add]
    filter_upwards [codiscrete_deriv_eq (evalRatDiffPoly_add_eventuallyEq P₁ P₂ f), ih₁, ih₂,
      evalRatDiffPoly_add_eventuallyEq (diffPolyDeriv P₁) (diffPolyDeriv P₂) f,
      (meromorphic_evalRatDiffPoly P₁ hf).meromorphicOn.analyticAt_mem_codiscreteWithin,
      (meromorphic_evalRatDiffPoly P₂ hf).meromorphicOn.analyticAt_mem_codiscreteWithin]
      with z hda h1 h2 hadd han1 han2
    rw [hda, deriv_fun_add han1.differentiableAt han2.differentiableAt, h1, h2, hadd]
  | mul_X P k ih =>
    rw [diffPolyDeriv_mul, diffPolyDeriv_X]
    have hmul : evalRatDiffPoly (P * MvPolynomial.X k) f =
        fun z ↦ evalRatDiffPoly P f z * iteratedDeriv k f z :=
      funext (evalRatDiffPoly_mul_X P k f)
    filter_upwards [ih,
      evalRatDiffPoly_add_eventuallyEq (diffPolyDeriv P * MvPolynomial.X k)
        (P * MvPolynomial.X (k + 1)) f,
      (meromorphic_evalRatDiffPoly P hf).meromorphicOn.analyticAt_mem_codiscreteWithin,
      (meromorphic_iteratedDeriv hf k).meromorphicOn.analyticAt_mem_codiscreteWithin]
      with z h1 hadd hanP hank
    rw [hmul, deriv_fun_mul hanP.differentiableAt hank.differentiableAt, h1, hadd,
      evalRatDiffPoly_mul_X, evalRatDiffPoly_mul_X, ← iteratedDeriv_succ]

/-- `k`-fold formal differentiation on `MvPolynomial ℕ (RatFunc ℂ)`. -/
@[expose] noncomputable def diffPolyIterDeriv (k : ℕ) (P : MvPolynomial ℕ (RatFunc ℂ)) :
    MvPolynomial ℕ (RatFunc ℂ) :=
  diffPolyDeriv^[k] P

/-- Definitional formula for `ValueDistribution.diffPolyIterDeriv`. -/
theorem diffPolyIterDeriv_def (k : ℕ) (P : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyIterDeriv k P = diffPolyDeriv^[k] P := rfl

@[simp] theorem diffPolyIterDeriv_zero (P : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyIterDeriv 0 P = P := rfl

@[simp] theorem diffPolyIterDeriv_succ (k : ℕ) (P : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyIterDeriv (k + 1) P = diffPolyDeriv (diffPolyIterDeriv k P) := by
  rw [diffPolyIterDeriv, Function.iterate_succ_apply', diffPolyIterDeriv]

/-- Iterated formal differentiation does not increase total degree. -/
theorem totalDegree_diffPolyIterDeriv_le (k : ℕ) (P : MvPolynomial ℕ (RatFunc ℂ)) :
    (diffPolyIterDeriv k P).totalDegree ≤ P.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih => rw [diffPolyIterDeriv_succ]; exact (totalDegree_diffPolyDeriv_le _).trans ih

/-- For any rational differential polynomial `P`, meromorphic `f`, and `k : ℕ`, the `k`-th
derivative of `evalRatDiffPoly P f` agrees codiscretely with
`evalRatDiffPoly (diffPolyIterDeriv k P) f`. -/
theorem iteratedDeriv_evalRatDiffPoly_eventuallyEq (k : ℕ) (P : MvPolynomial ℕ (RatFunc ℂ))
    {f : ℂ → ℂ} (hf : Meromorphic f) :
    iteratedDeriv k (evalRatDiffPoly P f) =ᶠ[codiscrete ℂ]
      evalRatDiffPoly (diffPolyIterDeriv k P) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, diffPolyIterDeriv_succ]
    exact (codiscrete_deriv_eq ih).trans
      (deriv_evalRatDiffPoly_eventuallyEq (diffPolyIterDeriv k P) hf)

private lemma exists_iteratedDeriv_evalRatFunc_mul_cexp_poly (q : RatFunc ℂ) (Q : ℂ[X]) (k : ℕ) :
    ∃ r : RatFunc ℂ,
      iteratedDeriv k (fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatFunc r z * Complex.exp (Q.eval z) := by
  induction k with
  | zero => exact ⟨q, Eventually.of_forall fun z ↦ by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨ratFuncDeriv r + r * algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative Q), ?_⟩
    rw [iteratedDeriv_succ]
    filter_upwards [codiscrete_deriv_eq hr, evalRatFunc_ratFuncDeriv_eventuallyEq r,
      evalRatFunc_add_eventuallyEq (ratFuncDeriv r)
        (r * algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative Q)),
      evalRatFunc_mul_eventuallyEq r (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.derivative Q)),
      (meromorphic_evalRatFunc r).meromorphicOn.analyticAt_mem_codiscreteWithin]
      with z hdz hdr hadd hmul hanr
    have hexp : HasDerivAt (fun w ↦ Complex.exp (Q.eval w))
        (Complex.exp (Q.eval z) * (Polynomial.derivative Q).eval z) z :=
      (Complex.hasDerivAt_exp (Q.eval z)).comp z (Polynomial.hasDerivAt Q z)
    have hprod : HasDerivAt (fun w ↦ evalRatFunc r w * Complex.exp (Q.eval w))
        (deriv (evalRatFunc r) z * Complex.exp (Q.eval z) +
          evalRatFunc r z * (Complex.exp (Q.eval z) * (Polynomial.derivative Q).eval z)) z :=
      hanr.differentiableAt.hasDerivAt.mul hexp
    rw [hdz, hprod.deriv, hdr, hadd, hmul, evalRatFunc_algebraMap]; ring

/-- **Exponential substitution into a rational differential polynomial**: if `q : RatFunc ℂ`,
`Q : ℂ[X]`, and `P : MvPolynomial ℕ (RatFunc ℂ)` has `P.totalDegree ≤ d`, then there exist
rational functions `β : Fin (d + 1) → RatFunc ℂ` such that codiscretely
`P[q * exp ∘ Q](z) = ∑ j : Fin (d + 1), β_j(z) * exp (j * Q(z))`. -/
theorem evalRatDiffPoly_evalRatFunc_mul_cexp_poly (q : RatFunc ℂ) (Q : ℂ[X])
    (P : MvPolynomial ℕ (RatFunc ℂ)) {d : ℕ} (hd : P.totalDegree ≤ d) :
    ∃ β : Fin (d + 1) → RatFunc ℂ,
      evalRatDiffPoly P (fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) =ᶠ[codiscrete ℂ]
        fun z ↦ ∑ j : Fin (d + 1), evalRatFunc (β j) z * Complex.exp ((j.val : ℂ) * Q.eval z) := by
  classical
  choose r hr using exists_iteratedDeriv_evalRatFunc_mul_cexp_poly q Q
  let mCoeff (e : ℕ →₀ ℕ) : RatFunc ℂ := P.coeff e * ∏ i ∈ e.support, r i ^ e i
  let deg (e : ℕ →₀ ℕ) : ℕ := e.sum fun _ n ↦ n
  let β : Fin (d + 1) → RatFunc ℂ :=
    fun j ↦ ∑ e ∈ P.support.filter (fun e ↦ deg e = j.val), mCoeff e
  refine ⟨β, ?_⟩
  have hpow_eval : ∀ (a : RatFunc ℂ) (n : ℕ),
      evalRatFunc (a ^ n) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc a z ^ n := fun a n ↦ by
    induction n with
    | zero => filter_upwards with z; simp
    | succ n ih =>
      rw [pow_succ]; filter_upwards [evalRatFunc_mul_eventuallyEq (a ^ n) a, ih] with z h1 h2
      rw [h1, h2, pow_succ]
  have hprod_eval : ∀ (s : Finset ℕ) (g : ℕ → RatFunc ℂ),
      evalRatFunc (∏ i ∈ s, g i) =ᶠ[codiscrete ℂ] fun z ↦ ∏ i ∈ s, evalRatFunc (g i) z := by
    intro s g; induction s using Finset.induction with
    | empty => filter_upwards with z; simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      filter_upwards [evalRatFunc_mul_eventuallyEq (g a) (∏ i ∈ t, g i), ih] with z h1 h2
      rw [h1, h2, Finset.prod_insert ha]
  have hsum_eval : ∀ (s : Finset (ℕ →₀ ℕ)) (g : (ℕ →₀ ℕ) → RatFunc ℂ),
      evalRatFunc (∑ e ∈ s, g e) =ᶠ[codiscrete ℂ] fun z ↦ ∑ e ∈ s, evalRatFunc (g e) z := by
    intro s g; induction s using Finset.induction with
    | empty => filter_upwards with z; simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [evalRatFunc_add_eventuallyEq (g a) (∑ e ∈ t, g e), ih] with z h1 h2
      rw [h1, h2, Finset.sum_insert ha]
  have hmCoeff_eval : ∀ᶠ z in codiscrete ℂ, ∀ e ∈ P.support,
      evalRatFunc (mCoeff e) z =
        evalRatFunc (P.coeff e) z * ∏ i ∈ e.support, evalRatFunc (r i) z ^ e i :=
    (eventually_all_finset P.support).mpr fun e _ ↦ by
      filter_upwards [evalRatFunc_mul_eventuallyEq (P.coeff e) (∏ i ∈ e.support, r i ^ e i),
        hprod_eval e.support (fun i ↦ r i ^ e i),
        (eventually_all_finset e.support).mpr fun i _ ↦ hpow_eval (r i) (e i)] with z h1 h2 h3
      rw [h1, h2]; congr 1; exact Finset.prod_congr rfl fun i hi ↦ h3 i hi
  filter_upwards [((eventually_all_finset (Finset.univ : Finset (Fin (d + 1)))).mpr fun j _ ↦
      hsum_eval (P.support.filter (fun e ↦ deg e = j.val)) mCoeff).mono fun z hz j ↦
        hz j (Finset.mem_univ j), hmCoeff_eval,
    (eventually_all_finset (P.support.biUnion Finsupp.support)).mpr fun i _ ↦ hr i]
    with z hβz hmz hrz
  have hterm : ∀ e ∈ P.support,
      evalRatFunc (P.coeff e) z *
          ∏ i ∈ e.support,
            iteratedDeriv i (fun w ↦ evalRatFunc q w * Complex.exp (Q.eval w)) z ^ e i =
        evalRatFunc (mCoeff e) z * Complex.exp ((deg e : ℂ) * Q.eval z) := fun e he ↦ by
    have h1 : ∏ i ∈ e.support,
          iteratedDeriv i (fun w ↦ evalRatFunc q w * Complex.exp (Q.eval w)) z ^ e i =
        ∏ i ∈ e.support, (evalRatFunc (r i) z ^ e i * Complex.exp ((e i : ℂ) * Q.eval z)) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [hrz i (Finset.mem_biUnion.mpr ⟨e, he, hi⟩), mul_pow, ← Complex.exp_natCast_mul]
    rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, hmz e he]
    have hdeg_cast : (∑ i ∈ e.support, (e i : ℂ)) = (deg e : ℂ) := by
      simp only [deg, Finsupp.sum, Nat.cast_sum]
    rw [hdeg_cast]; ring
  rw [evalRatDiffPoly_def, Finset.sum_congr rfl hterm]
  have hpart : P.support = Finset.biUnion Finset.univ
      (fun j : Fin (d + 1) ↦ P.support.filter (fun e ↦ deg e = j.val)) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun he ↦ ⟨⟨deg e, Nat.lt_succ_of_le ((MvPolynomial.le_totalDegree he).trans hd)⟩, he,
      rfl⟩, fun ⟨_, he, _⟩ ↦ he⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_filter.mpr fun e _ h1 h2 ↦ hne (Fin.ext (h1.symm.trans h2))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hβz j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]

end DiffPoly

/-! ### Section 2: Transcendence vs. Rationality and Nevanlinna Deficiency -/

section TranscendenceAndDeficiency

private lemma exists_entire_eq_poly_mul_of_finite_poles {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite) :
    ∃ (D : ℂ[X]) (g : ℂ → ℂ), D ≠ 0 ∧ Differentiable ℂ g ∧
      g =ᶠ[codiscrete ℂ] fun z ↦ D.eval z * f z := by
  classical
  let D : ℂ[X] := ∏ a ∈ hfin.toFinset, (Polynomial.X - Polynomial.C a) ^ poleMultiplicity f a
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)
  have hDm : Meromorphic (fun z ↦ D.eval z) :=
    fun z ↦ ((Polynomial.differentiable D).analyticAt z).meromorphicAt
  let h : ℂ → ℂ := fun z ↦ D.eval z * f z
  have hh_m : Meromorphic h := hDm.fun_mul hf
  have hD_ord : ∀ z : ℂ, (poleMultiplicity f z : WithTop ℤ) ≤
      meromorphicOrderAt (fun w ↦ D.eval w) z := fun z ↦ by
    by_cases hz : z ∈ hfin.toFinset
    · obtain ⟨Q, hQ⟩ : (Polynomial.X - Polynomial.C z) ^ poleMultiplicity f z ∣ D :=
        Finset.dvd_prod_of_mem (fun a ↦ (Polynomial.X - Polynomial.C a) ^ poleMultiplicity f a) hz
      have heq : (fun w ↦ D.eval w) =
          (fun w : ℂ ↦ w - z) ^ poleMultiplicity f z * (fun w ↦ Q.eval w) := by
        ext w; simp [hQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z := analyticAt_id.sub analyticAt_const
      rw [heq, meromorphicOrderAt_mul (hlin_an.pow _).meromorphicAt
        ((Polynomial.differentiable Q).analyticAt z).meromorphicAt,
        meromorphicOrderAt_pow hlin_an.meromorphicAt]
      have hlin : meromorphicOrderAt (fun w : ℂ ↦ w - z) z = 1 := by
        rw [hlin_an.meromorphicOrderAt_eq, analyticOrderAt_id_sub_const_self]; rfl
      rw [hlin, mul_one]
      exact le_add_of_nonneg_right
        ((Polynomial.differentiable Q).analyticAt z).meromorphicOrderAt_nonneg
    · have hpm0 : poleMultiplicity f z = 0 := by
        by_contra hne; exact hz (hfin.mem_toFinset.mpr (Nat.pos_of_ne_zero hne))
      rw [hpm0]
      exact_mod_cast ((Polynomial.differentiable D).analyticAt z).meromorphicOrderAt_nonneg
  have hh_ord_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z := fun z ↦ by
    have hmul_eq : h = (fun w ↦ D.eval w) * f := rfl
    rw [hmul_eq, meromorphicOrderAt_mul (hDm z) (hf z)]
    cases hord : meromorphicOrderAt f z with
    | top =>
      cases meromorphicOrderAt (fun w ↦ D.eval w) z <;> simp
    | coe n =>
      have hpm : (poleMultiplicity f z : ℤ) = max (-n) 0 := by
        rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z), hord,
          WithTop.untop₀_coe]; omega
      have h1 := hD_ord z
      cases hd : meromorphicOrderAt (fun w ↦ D.eval w) z with
      | top => simp
      | coe d =>
        rw [hd] at h1
        have hd_ge : (poleMultiplicity f z : ℤ) ≤ d := by exact_mod_cast h1
        exact_mod_cast (by omega : (0 : ℤ) ≤ d + n)
  let g : ℂ → ℂ := toMeromorphicNFOn h univ
  have hg_nf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn h univ
  have hg_diff : Differentiable ℂ g := fun z ↦
    ((hg_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp <| by
      rw [meromorphicOrderAt_toMeromorphicNFOn hh_m.meromorphicOn (mem_univ z)]
      exact hh_ord_nn z).differentiableAt
  exact ⟨D, g, hD0, hg_diff,
    (toMeromorphicNFOn_eqOn_codiscrete (U := univ) hh_m.meromorphicOn).symm⟩

private lemma exists_poly_of_frequently_characteristic_le_mul_log {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {C : ℝ}
    (hfreq : ∃ᶠ R : ℝ in atTop, characteristic g ⊤ R ≤ C * Real.log R) :
    ∃ p : ℂ[X], g = p.eval := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * C)
  have hderiv_zero : ∀ k : ℕ, N ≤ k → iteratedDeriv k g 0 = 0 := fun k hk ↦ by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    have hexp : 3 * C - (k : ℝ) < 0 := by
      have hk_cast : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlim : Tendsto (fun R : ℝ ↦ (k.factorial : ℝ) * (2 : ℝ) ^ k * R ^ (3 * C - (k : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).const_mul
        ((k.factorial : ℝ) * (2 : ℝ) ^ k)
    obtain ⟨R, hRle, hRgt2, hRε⟩ :=
      (hfreq.and_eventually ((eventually_gt_atTop (2 : ℝ)).and
        (hlim.eventually (Iio_mem_nhds hε)))).exists
    have hR0 : 0 < R := by linarith
    have hbound_sph : ∀ w ∈ sphere (0 : ℂ) (R / 2), ‖g w‖ ≤ R ^ (3 * C) := fun w hw ↦ by
      have hwn : ‖w‖ = R / 2 := by simpa [mem_sphere_zero_iff_norm] using hw
      have hpl := posLog_norm_le_characteristic_of_differentiable hg w
        (by rw [hwn]; linarith : ‖w‖ < R)
      rw [show (R + ‖w‖) / (R - ‖w‖) = 3 by rw [hwn]; field_simp [hR0.ne']; ring] at hpl
      have hnorm_le_exp : ‖g w‖ ≤ Real.exp (posLog ‖g w‖) := by
        rcases le_or_gt ‖g w‖ 1 with h1 | h1
        · exact h1.trans (Real.one_le_exp posLog_nonneg)
        · rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le),
            Real.exp_log (zero_lt_one.trans h1)]
      exact (hnorm_le_exp.trans (Real.exp_le_exp.mpr
        (by linarith : posLog ‖g w‖ ≤ (3 * C) * Real.log R))).trans_eq
        (by rw [Real.rpow_def_of_pos hR0, mul_comm])
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (half_pos hR0)
      hg.diffContOnCl hbound_sph
    rw [show (k.factorial : ℝ) * R ^ (3 * C) / (R / 2) ^ k =
        (k.factorial : ℝ) * (2 : ℝ) ^ k * R ^ (3 * C - (k : ℝ)) by
      rw [div_pow, Real.rpow_sub hR0, Real.rpow_natCast]
      field_simp [hR0.ne', (pow_pos hR0 k).ne']] at hcauchy
    exact hcauchy.trans (le_of_lt hRε)
  refine ⟨∑ k ∈ Finset.range N, Polynomial.monomial k ((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0),
    funext fun z ↦ ?_⟩
  rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hg]
  simp only [sub_zero, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact tsum_eq_sum fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; simp [hderiv_zero k hk]

private lemma isRationalFunction_of_finite_poles_frequently_le_log {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite) {C : ℝ}
    (hfreq : ∃ᶠ R : ℝ in atTop, characteristic f ⊤ R ≤ C * Real.log R) : IsRationalFunction f := by
  obtain ⟨D, g, hD0, hg_diff, hg_eq⟩ := exists_entire_eq_poly_mul_of_finite_poles hf hfin
  have hD_O : characteristic (fun z ↦ D.eval z) ⊤ =O[atTop] Real.log := by
    have h1 := isBigO_characteristic_evalRatFunc_log (algebraMap ℂ[X] (RatFunc ℂ) D)
    rwa [show evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) D) = fun z ↦ D.eval z from
      funext (evalRatFunc_algebraMap D)] at h1
  obtain ⟨C₁, _, hC₁⟩ := hD_O.exists_pos
  have hg_freq : ∃ᶠ R : ℝ in atTop, characteristic g ⊤ R ≤ (C₁ + C) * Real.log R := by
    refine (hfreq.and_eventually ((eventually_ge_atTop (1 : ℝ)).and hC₁.bound)).mono ?_
    rintro R ⟨hTR, hR1, h1⟩
    rw [Real.norm_of_nonneg (characteristic_nonneg hR1),
      Real.norm_of_nonneg (Real.log_nonneg hR1)] at h1
    rw [characteristic_congr_codiscrete hg_eq (by linarith)]
    have hmul : characteristic (fun z ↦ D.eval z * f z) ⊤ R ≤
        characteristic (fun z ↦ D.eval z) ⊤ R + characteristic f ⊤ R :=
      characteristic_mul_top_le_add
        (fun z ↦ ((Polynomial.differentiable D).analyticAt z).meromorphicAt) hf hR1
    linarith
  obtain ⟨p, hp⟩ := exists_poly_of_frequently_characteristic_le_mul_log hg_diff hg_freq
  refine (isRationalFunction_def f).mpr ⟨algebraMap ℂ[X] (RatFunc ℂ) p /
    algebraMap ℂ[X] (RatFunc ℂ) D, ?_⟩
  filter_upwards [hg_eq, evalRatFunc_eq_div_eventuallyEq hD0 rfl,
    poly_eval_ne_zero_codiscrete_local hD0] with z hgz hdiv hDz
  have hpz : g z = p.eval z := congr_fun hp z
  rw [hdiv, eq_div_iff hDz, ← hpz, mul_comm, hgz]

/-- If a meromorphic function `f : ℂ → ℂ` has finitely many poles and `T(r, f) = O(log r)`, then
`f` is a rational function. -/
theorem isRationalFunction_of_finite_poles_isBigO_log {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite)
    (hO : characteristic f ⊤ =O[atTop] Real.log) : IsRationalFunction f := by
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  refine isRationalFunction_of_finite_poles_frequently_le_log hf hfin (C := C)
    (Filter.Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hC.bound] with R hR hbd
  rwa [Real.norm_of_nonneg (characteristic_nonneg hR),
    Real.norm_of_nonneg (Real.log_nonneg hR)] at hbd

private lemma exists_frequently_characteristic_le_log_of_not_transcendental {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnottr : ¬ IsTranscendental f) (hnotrat : ¬ IsRationalFunction f) :
    ∃ ε > (0 : ℝ), ∃ᶠ R : ℝ in atTop, characteristic f ⊤ R ≤ ε⁻¹ * Real.log R := by
  have hconst : ¬ (characteristic f ⊤ =O[atTop] (1 : ℝ → ℝ)) := fun hc ↦ by
    obtain ⟨w, hw⟩ := (isBigO_characteristic_top_one_iff hf).mp hc
    exact hnotrat ((isRationalFunction_def f).mpr ⟨RatFunc.C w, hw.mono fun _ hz ↦ by simp [hz]⟩)
  have hpos : ∀ᶠ r in atTop, 0 < characteristic f ⊤ r := by
    by_contra hnotpos; rw [Filter.not_eventually] at hnotpos; apply hconst
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    obtain ⟨R, hTR, hRr⟩ := (hnotpos.and_eventually (eventually_ge_atTop r)).exists
    have hT0 := (characteristic_monotoneOn hf (zero_lt_one.trans_le hr)
      (zero_lt_one.trans_le (hr.trans hRr)) hRr).trans (not_lt.mp hTR)
    simp [le_antisymm hT0 (characteristic_nonneg hr)]
  have hnotlim : ¬ Tendsto (fun r : ℝ ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0) :=
    fun hlim ↦ hnottr ⟨hf, hpos, hlim⟩
  rw [Metric.tendsto_atTop] at hnotlim; push Not at hnotlim
  obtain ⟨ε, hε, hfreq_ε⟩ := hnotlim
  refine ⟨ε, hε, Filter.frequently_atTop.mpr fun a ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  obtain ⟨R, hRge, hdist⟩ := hfreq_ε (max (max a R₁) (Real.exp 1))
  refine ⟨R, (le_max_left a R₁).trans ((le_max_left _ _).trans hRge), ?_⟩
  have hT_pos := hR₁ R ((le_max_right a R₁).trans ((le_max_left _ _).trans hRge))
  have hlog1 : 1 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hRge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (zero_le_one.trans hlog1) hT_pos.le),
    le_div_iff₀ hT_pos] at hdist
  exact (le_inv_mul_iff₀ hε).mpr (by linarith)

/-- Direct finite-poles transcendence criterion: if `f` is meromorphic on `ℂ` with finitely many
poles and is not rational, then `f` is transcendental. -/
theorem isTranscendental_of_finite_poles_not_isRationalFunction {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite) (hnot : ¬ IsRationalFunction f) :
    IsTranscendental f := by
  by_contra hnottr
  obtain ⟨_, _, hfreq⟩ :=
    exists_frequently_characteristic_le_log_of_not_transcendental hf hnottr hnot
  exact hnot (isRationalFunction_of_finite_poles_frequently_le_log hf hfin hfreq)

/-- **Characterization of transcendental meromorphic functions**: a meromorphic function `f : ℂ → ℂ`
is transcendental (`IsTranscendental f`) if and only if it is not a rational function
(`¬ IsRationalFunction f`). -/
theorem isTranscendental_iff_not_isRationalFunction {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsTranscendental f ↔ ¬ IsRationalFunction f := by
  constructor
  · intro htr hrat
    obtain ⟨C, hC_pos, hC⟩ := hrat.isBigO_characteristic_log.exists_pos
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp ((isTranscendental_def f).mp htr).2.2)
      (1 / (2 * C)) (by positivity)
    obtain ⟨r, hr, hT_pos, hbd⟩ := ((eventually_ge_atTop (max R₀ (Real.exp 1))).and
      (((isTranscendental_def f).mp htr).2.1.and hC.bound)).exists
    have hlog1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hr)
    have hlog_pos : 0 < Real.log r := zero_lt_one.trans_le hlog1
    rw [Real.norm_of_nonneg hT_pos.le, Real.norm_of_nonneg hlog_pos.le] at hbd
    have hdist := hR₀ r ((le_max_left _ _).trans hr)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hT_pos.le),
      div_lt_iff₀ hT_pos] at hdist
    have h1 := hdist.trans_le (mul_le_mul_of_nonneg_left hbd (by positivity))
    rw [show (1 / (2 * C)) * (C * Real.log r) = Real.log r / 2 by field_simp [hC_pos.ne']] at h1
    linarith
  · intro hnotrat
    by_contra hnottr
    obtain ⟨ε, _, hfreq⟩ :=
      exists_frequently_characteristic_le_log_of_not_transcendental hf hnottr hnotrat
    have hbdd : ∀ r : ℝ, 1 ≤ r → unintegratedCounting f r ≤ 2 * ε⁻¹ := fun r hr ↦ by
      obtain ⟨R, hRle, hRge⟩ :=
        (hfreq.and_eventually (eventually_ge_atTop (max (r ^ 2) (Real.exp 1)))).exists
      have hR_e : Real.exp 1 ≤ R := (le_max_right _ _).trans hRge
      have hR_pos : 0 < R := (Real.exp_pos 1).trans_le hR_e
      have hsqR_ge_r : r ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq (zero_le_one.trans hr)]
        exact Real.sqrt_le_sqrt ((le_max_left _ _).trans hRge)
      have hsqR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
      have hsqR_le_R : Real.sqrt R ≤ R := by
        have hR1 : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hR_e
        calc Real.sqrt R ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = R := Real.sqrt_sq hR_pos.le
      have hstep := unintegratedCounting_mul_log_div_le_logCounting_sub f hsqR_pos hsqR_le_R
      rw [show Real.log (R / Real.sqrt R) = Real.log R / 2 by
        rw [Real.log_div hR_pos.ne' hsqR_pos.ne', Real.log_sqrt hR_pos.le]; ring] at hstep
      have hN_nn : 0 ≤ logCounting f ⊤ (Real.sqrt R) := logCounting_nonneg (hr.trans hsqR_ge_r)
      have hm_nn : 0 ≤ proximity f ⊤ R := proximity_nonneg R
      have hTdef : characteristic f ⊤ R = proximity f ⊤ R + logCounting f ⊤ R := rfl
      have hlogR_pos : 0 < Real.log R := by
        have : 1 ≤ Real.log R := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_e
        linarith
      have h1 : (unintegratedCounting f (Real.sqrt R) / 2) * Real.log R ≤
          ε⁻¹ * Real.log R := by linarith
      exact (unintegratedCounting_mono f hsqR_ge_r).trans
        (by linarith [(mul_le_mul_iff_left₀ hlogR_pos).mp h1])
    have hfin : {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
      by_contra hinf
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * ε⁻¹)
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
      let r : ℝ := 1 + ∑ z ∈ s, ‖z‖
      have hr1 : 1 ≤ r := by linarith [Finset.sum_nonneg fun z (_ : z ∈ s) ↦ norm_nonneg z]
      have hsum_le : (s.card : ℝ) ≤ unintegratedCounting f r := by
        have hle_sum : (s.card : ℝ) ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) := by
          calc (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
            _ ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) :=
              Finset.sum_le_sum fun z hz ↦ by exact_mod_cast Nat.succ_le_of_lt (hs_sub hz)
        refine hle_sum.trans ?_
        rw [unintegratedCounting_def]
        have hfin_r : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
          refine (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
            (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
          have hzr : z ∈ closedBall (0 : ℂ) |r| :=
            closedBall_subset_closedBall (le_abs_self r) hz.1
          rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
          intro h0
          have hpm0 : poleMultiplicity f z = 0 := by simp [poleMultiplicity_def, h0]
          linarith [hz.2]
        rw [finsum_mem_eq_sum_of_subset _ (t := hfin_r.toFinset)
          (fun z hz ↦ hfin_r.mem_toFinset.mpr
            ⟨hz.1, Nat.pos_of_ne_zero (by exact_mod_cast Function.mem_support.mp hz.2)⟩)
          (fun z hz ↦ (hfin_r.mem_toFinset.mp hz).1)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ hfin_r.mem_toFinset.mpr
          ⟨mem_closedBall_zero_iff.mpr ?_, hs_sub hz⟩) (fun _ _ _ ↦ Nat.cast_nonneg _)
        have hsingle := Finset.single_le_sum (f := fun w : ℂ ↦ ‖w‖) (fun _ _ ↦ norm_nonneg _) hz
        dsimp only [r]; linarith
      rw [hs_card] at hsum_le; linarith [hbdd r hr1]
    exact hnotrat (isRationalFunction_of_finite_poles_frequently_le_log hf hfin hfreq)

/-- The Nevanlinna deficiency `δ(α, f) = 1 - limsup_{r → ∞} N(r, 1 / (f - α)) / T(r, f)`
of a meromorphic function `f : ℂ → ℂ` at a finite complex value `α : ℂ`, factored onto
`ValueDistribution.classicalDeficiency`. -/
@[expose] noncomputable def deficiency (f : ℂ → ℂ) (α : ℂ) : ℝ :=
  classicalDeficiency f α

/-- Unification of `ValueDistribution.deficiency` and `ValueDistribution.classicalDeficiency`. -/
theorem deficiency_eq_classicalDeficiency (f : ℂ → ℂ) (α : ℂ) :
    deficiency f α = classicalDeficiency f α := rfl

/-- Definitional formula for `ValueDistribution.deficiency`. -/
theorem deficiency_def (f : ℂ → ℂ) (α : ℂ) :
    deficiency f α =
      1 - (limsup (fun r : ℝ ↦
        ENNReal.ofReal
          (logCounting (fun z ↦ f z - α) 0 r / characteristic f ⊤ r)) atTop).toReal := by
  have hlc : logCounting f (α : WithTop ℂ) = logCounting (fun z ↦ f z - α) 0 :=
    logCounting_coe_eq_logCounting_sub_const_zero
  rw [deficiency_eq_classicalDeficiency, classicalDeficiency_eq_one_sub_toReal_limsup]
  simp_rw [hlc]

/-- The Nevanlinna deficiency satisfies `deficiency f α ≤ 1`. -/
theorem deficiency_le_one (f : ℂ → ℂ) (α : ℂ) : deficiency f α ≤ 1 :=
  classicalDeficiency_le_one f α

/-- For any transcendental meromorphic function `f` and any `α : ℂ`, the Nevanlinna deficiency
satisfies `0 ≤ deficiency f α`. -/
theorem deficiency_nonneg {f : ℂ → ℂ} (hf : IsTranscendental f) (α : ℂ) :
    0 ≤ deficiency f α := by
  rw [deficiency_eq_classicalDeficiency,
    classicalDeficiency_eq_toReal_nevanlinnaDeficiency hf.meromorphic
      hf.not_eventuallyEq_codiscrete_const α]
  exact ENNReal.toReal_nonneg

end TranscendenceAndDeficiency

/-! ### Section 3: Meromorphic Clunie's Lemma -/

section ClunieLemma

private lemma circleAverage_mono_codiscreteWithin_clunie {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have heq : f₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ min (f₁ z) (f₂ z) :=
    h.mono fun _ hz ↦ (min_eq_left hz).symm
  rw [circleAverage_congr_codiscreteWithin heq hr]
  exact circleAverage_mono (hf₁.congr_codiscreteWithin heq) hf₂ fun _ _ ↦ min_le_right _ _

private lemma norm_evalMeromDiffPoly_le_when_le_one (P : MvPolynomial ℕ (ℂ → ℂ))
    (f : ℂ → ℂ) (z : ℂ) (hfz : f z ≠ 0) (hfle : ‖f z‖ ≤ 1) :
    ‖evalMeromDiffPoly P f z‖ ≤
      ∑ d ∈ P.support,
        ‖P.coeff d z‖ * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i := by
  rw [evalMeromDiffPoly_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  gcongr with i
  rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ (d i)
  have h1 : ‖iteratedDeriv i f z‖ = ‖(iteratedDeriv i f z / f z) * f z‖ :=
    congr_arg norm (div_mul_cancel₀ _ hfz).symm
  rw [h1, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hfle).trans (le_max_right 1 _)

private lemma norm_evalMeromDiffPoly_div_pow_le_when_ge_one (Q : MvPolynomial ℕ (ℂ → ℂ))
    {n : ℕ} (hdeg : Q.totalDegree ≤ n) (f : ℂ → ℂ) (z : ℂ) (hfge : 1 ≤ ‖f z‖) :
    ‖evalMeromDiffPoly Q f z / f z ^ n‖ ≤
      ∑ d ∈ Q.support,
        ‖Q.coeff d z‖ * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i := by
  have hfz : f z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hfge)
  rw [evalMeromDiffPoly_def, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hdn : d.sum (fun _ k ↦ k) ≤ n := (MvPolynomial.le_totalDegree hd).trans hdeg
  have hprod_factor : ∏ i ∈ d.support, iteratedDeriv i f z ^ d i =
      f z ^ (d.sum fun _ k ↦ k) * ∏ i ∈ d.support, (iteratedDeriv i f z / f z) ^ d i := by
    have h1 : ∏ i ∈ d.support, iteratedDeriv i f z ^ d i =
        ∏ i ∈ d.support, (f z ^ d i * (iteratedDeriv i f z / f z) ^ d i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow, mul_div_cancel₀ _ hfz]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  rw [hprod_factor, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
  have hpow_le : ‖f z‖ ^ (d.sum fun _ k ↦ k) / ‖f z‖ ^ n ≤ 1 :=
    (div_le_one (pow_pos (zero_lt_one.trans_le hfge) n)).mpr (pow_le_pow_right₀ hfge hdn)
  have hprod_le : ∏ i ∈ d.support, ‖(iteratedDeriv i f z / f z) ^ d i‖ ≤
      ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i := by
    gcongr with i
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) (d i)
  calc ‖Q.coeff d z‖ * (‖f z‖ ^ (d.sum fun _ k ↦ k) *
          ∏ i ∈ d.support, ‖(iteratedDeriv i f z / f z) ^ d i‖) / ‖f z‖ ^ n
      = ‖Q.coeff d z‖ * (‖f z‖ ^ (d.sum fun _ k ↦ k) / ‖f z‖ ^ n) *
          ∏ i ∈ d.support, ‖(iteratedDeriv i f z / f z) ^ d i‖ := by ring
    _ ≤ ‖Q.coeff d z‖ * 1 * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)) hprod_le
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = ‖Q.coeff d z‖ * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i := by ring

private lemma posLog_norm_clunie_pointwise {P Q : MvPolynomial ℕ (ℂ → ℂ)} {n : ℕ}
    (hdeg : Q.totalDegree ≤ n) {f : ℂ → ℂ} {z : ℂ} (hfz : f z ≠ 0)
    (heq : f z ^ n * evalMeromDiffPoly P f z = evalMeromDiffPoly Q f z) :
    posLog ‖evalMeromDiffPoly P f z‖ ≤
      Real.log (max 1 (P.support.card : ℝ)) + Real.log (max 1 (Q.support.card : ℝ)) +
      (∑ d ∈ P.support, (posLog ‖P.coeff d z‖ +
        ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖)) +
      (∑ d ∈ Q.support, (posLog ‖Q.coeff d z‖ +
        ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖)) := by
  have hlog_card : ∀ s : Finset (ℕ →₀ ℕ), Real.log (s.card : ℝ) ≤ Real.log (max 1 (s.card : ℝ)) :=
    fun s ↦ by
      rcases eq_or_ne s.card 0 with h0 | hne
      · simp [h0]
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (le_max_right 1 _)
  have hposLog_sum_term : ∀ (R : MvPolynomial ℕ (ℂ → ℂ)),
      posLog (∑ d ∈ R.support, ‖R.coeff d z‖ *
          ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) ≤
        Real.log (max 1 (R.support.card : ℝ)) +
          ∑ d ∈ R.support, (posLog ‖R.coeff d z‖ +
            ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖) := fun R ↦ by
    have h1 := Real.posLog_sum R.support fun d ↦
      ‖R.coeff d z‖ * ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i
    have h2 : ∑ d ∈ R.support, posLog (‖R.coeff d z‖ *
          ∏ i ∈ d.support, max 1 ‖iteratedDeriv i f z / f z‖ ^ d i) ≤
        ∑ d ∈ R.support, (posLog ‖R.coeff d z‖ +
          ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖) := by
      refine Finset.sum_le_sum fun d _ ↦ posLog_mul.trans (add_le_add_right ?_ _)
      refine (Real.posLog_prod d.support fun i ↦
        max 1 ‖iteratedDeriv i f z / f z‖ ^ d i).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hge1 : 1 ≤ max (1 : ℝ) ‖iteratedDeriv i f z / f z‖ := le_max_left 1 _
      rw [posLog_pow, posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hge1)]; exact hge1),
        posLog_eq_log_max_one (norm_nonneg _)]
    linarith [hlog_card R.support]
  have hnn_R : ∀ (R : MvPolynomial ℕ (ℂ → ℂ)),
      0 ≤ Real.log (max 1 (R.support.card : ℝ)) +
        ∑ d ∈ R.support, (posLog ‖R.coeff d z‖ +
          ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖) := fun R ↦
    add_nonneg (Real.log_nonneg (le_max_left 1 _))
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg posLog_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg))
  rcases le_total ‖f z‖ 1 with hfle | hfge
  · have hP := (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
      (norm_evalMeromDiffPoly_le_when_le_one P f z hfz hfle)).trans (hposLog_sum_term P)
    linarith [hnn_R Q]
  · have hPeq : evalMeromDiffPoly P f z = evalMeromDiffPoly Q f z / f z ^ n :=
      eq_div_of_mul_eq (pow_ne_zero n hfz) (by rw [mul_comm]; exact heq)
    have hQ := (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
      (hPeq ▸ norm_evalMeromDiffPoly_div_pow_le_when_ge_one Q hdeg f z hfge)).trans
      (hposLog_sum_term Q)
    linarith [hnn_R P]

private lemma proximity_evalMeromDiffPoly_le_clunie {P Q : MvPolynomial ℕ (ℂ → ℂ)} {n : ℕ}
    {f : ℂ → ℂ} (hf : Meromorphic f) (hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤)
    (hPm : ∀ c ∈ P.support, Meromorphic (P.coeff c))
    (hQm : ∀ d ∈ Q.support, Meromorphic (Q.coeff d))
    (hdeg : Q.totalDegree ≤ n)
    (heq : (fun z ↦ f z ^ n * evalMeromDiffPoly P f z) =ᶠ[codiscrete ℂ] evalMeromDiffPoly Q f)
    {r : ℝ} (hr : r ≠ 0) :
    proximity (evalMeromDiffPoly P f) ⊤ r ≤
      Real.log (max 1 (P.support.card : ℝ)) + Real.log (max 1 (Q.support.card : ℝ)) +
      (∑ d ∈ P.support, (proximity (P.coeff d) ⊤ r +
        ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r)) +
      (∑ d ∈ Q.support, (proximity (Q.coeff d) ⊤ r +
        ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r)) := by
  let C : ℝ := Real.log (max 1 (P.support.card : ℝ)) + Real.log (max 1 (Q.support.card : ℝ))
  let termR (R : MvPolynomial ℕ (ℂ → ℂ)) (d : ℕ →₀ ℕ) (z : ℂ) : ℝ :=
    posLog ‖R.coeff d z‖ + ∑ i ∈ d.support, (d i : ℝ) * posLog ‖iteratedDeriv i f z / f z‖
  let G : ℂ → ℝ :=
    ((fun _ : ℂ ↦ C) + fun z ↦ ∑ d ∈ P.support, termR P d z) + fun z ↦ ∑ d ∈ Q.support, termR Q d z
  have hint_logd : ∀ i : ℕ, CircleIntegrable (fun z ↦ posLog ‖iteratedDeriv i f z / f z‖) 0 r :=
    fun i ↦ ((meromorphic_iteratedDeriv hf i).fun_div hf).meromorphicOn.circleIntegrable_posLog_norm
  have hint_smul : ∀ (c : ℝ) (i : ℕ),
      CircleIntegrable (fun z ↦ c * posLog ‖iteratedDeriv i f z / f z‖) 0 r := fun c i ↦
    (hint_logd i).const_smul (a := c)
  have hint_term : ∀ (R : MvPolynomial ℕ (ℂ → ℂ)),
      (∀ d ∈ R.support, Meromorphic (R.coeff d)) →
      ∀ d ∈ R.support, CircleIntegrable (termR R d) 0 r := fun R hRm d hd ↦
    (hRm d hd).meromorphicOn.circleIntegrable_posLog_norm.add <|
      CircleIntegrable.fun_sum d.support fun i _ ↦ hint_smul (d i : ℝ) i
  have hint_P := CircleIntegrable.fun_sum P.support (hint_term P hPm)
  have hint_Q := CircleIntegrable.fun_sum Q.support (hint_term Q hQm)
  have hcod_univ : ∀ᶠ z in codiscrete ℂ, posLog ‖evalMeromDiffPoly P f z‖ ≤ G z := by
    filter_upwards [heq,
      hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ hntop z] with z hzeq hfz
    exact posLog_norm_clunie_pointwise hdeg hfz hzeq
  have havg_le := circleAverage_mono_codiscreteWithin_clunie hr
    (meromorphic_evalMeromDiffPoly hPm hf).meromorphicOn.circleIntegrable_posLog_norm
    (((circleIntegrable_const C 0 r).add hint_P).add hint_Q)
    (hcod_univ.filter_mono (codiscreteWithin_mono (subset_univ _)))
  have havg_term : ∀ (R : MvPolynomial ℕ (ℂ → ℂ)),
      (∀ d ∈ R.support, Meromorphic (R.coeff d)) →
      ∀ d ∈ R.support, circleAverage (termR R d) 0 r =
        proximity (R.coeff d) ⊤ r +
          ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r := by
    intro R hRm d hd
    dsimp only [termR]
    rw [circleAverage_fun_add (hRm d hd).meromorphicOn.circleIntegrable_posLog_norm
        (CircleIntegrable.fun_sum d.support fun i _ ↦ hint_smul (d i : ℝ) i),
      ← proximity_top, circleAverage_fun_sum fun i _ ↦ hint_smul (d i : ℝ) i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [smul_eq_mul, proximity_top] using
      circleAverage_fun_smul (a := (d i : ℝ))
        (f := fun z ↦ posLog ‖iteratedDeriv i f z / f z‖) (c := 0) (R := r)
  have hG_avg : circleAverage G 0 r =
      C + (∑ d ∈ P.support, (proximity (P.coeff d) ⊤ r +
        ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r)) +
      (∑ d ∈ Q.support, (proximity (Q.coeff d) ⊤ r +
        ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r)) := by
    dsimp only [G]
    rw [circleAverage_add ((circleIntegrable_const C 0 r).add hint_P) hint_Q,
      circleAverage_add (circleIntegrable_const C 0 r) hint_P, circleAverage_const,
      circleAverage_fun_sum (hint_term P hPm), circleAverage_fun_sum (hint_term Q hQm),
      Finset.sum_congr rfl (havg_term P hPm), Finset.sum_congr rfl (havg_term Q hQm)]
  rw [proximity_top]; exact havg_le.trans_eq hG_avg

/-- **Meromorphic Clunie's lemma (general small-error form)**: if `f : ℂ → ℂ` is transcendental
meromorphic, `P, Q : MvPolynomial ℕ (ℂ → ℂ)` have meromorphic coefficients small with respect to
`f` (`T(r, c) = S(r, f)`), `Q.totalDegree ≤ n`, and `f ^ n * P[f] = Q[f]` codiscretely, then
`m(r, P[f]) = S(r, f)`. -/
theorem proximity_isSmallError_of_pow_mul_eq_diffPoly {f : ℂ → ℂ} (hf : IsTranscendental f)
    {P Q : MvPolynomial ℕ (ℂ → ℂ)} {n : ℕ}
    (hP : ∀ c ∈ P.support, Meromorphic (P.coeff c) ∧
      IsSmallError f (fun r ↦ characteristic (P.coeff c) ⊤ r))
    (hQ : ∀ d ∈ Q.support, Meromorphic (Q.coeff d) ∧
      IsSmallError f (fun r ↦ characteristic (Q.coeff d) ⊤ r))
    (hdeg : Q.totalDegree ≤ n)
    (heq : (fun z ↦ f z ^ n * evalMeromDiffPoly P f z) =ᶠ[codiscrete ℂ] evalMeromDiffPoly Q f) :
    IsSmallError f (proximity (evalMeromDiffPoly P f) ⊤) := by
  have hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hf.not_eventuallyEq_codiscrete_const
      ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
        hf.meromorphic).mp ⟨z, htop⟩⟩
  have hprox_small : ∀ {g : ℂ → ℂ}, IsSmallError f (fun r ↦ characteristic g ⊤ r) →
      IsSmallError f (fun r ↦ proximity g ⊤ r) := fun hT ↦
    IsSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      rw [abs_of_nonneg (proximity_nonneg r), abs_of_nonneg (characteristic_nonneg hr)]
      exact le_add_of_nonneg_right (logCounting_nonneg hr)) hT
  have hS_P : IsSmallError f (fun r ↦ ∑ d ∈ P.support, (proximity (P.coeff d) ⊤ r +
      ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r)) :=
    IsSmallError.sum P.support fun d hd ↦
      (hprox_small (hP d hd).2).add <| IsSmallError.sum d.support fun i _ ↦
        (proximity_iteratedDeriv_div_isSmallError hf i).const_mul (d i : ℝ)
  have hS_Q : IsSmallError f (fun r ↦ ∑ d ∈ Q.support, (proximity (Q.coeff d) ⊤ r +
      ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r)) :=
    IsSmallError.sum Q.support fun d hd ↦
      (hprox_small (hQ d hd).2).add <| IsSmallError.sum d.support fun i _ ↦
        (proximity_iteratedDeriv_div_isSmallError hf i).const_mul (d i : ℝ)
  refine IsSmallError.of_abs_le ?_
    (((IsSmallError.of_const hf (Real.log (max 1 (P.support.card : ℝ)) +
      Real.log (max 1 (Q.support.card : ℝ)))).add hS_P).add hS_Q)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [abs_of_nonneg (proximity_nonneg r)]
  exact (proximity_evalMeromDiffPoly_le_clunie hf.meromorphic hntop (fun c hc ↦ (hP c hc).1)
    (fun d hd ↦ (hQ d hd).1) hdeg heq (by linarith)).trans (le_abs_self _)

/-- **Finite-order unconditional Clunie's lemma (`O(log r)` without exceptional set)**: if
`f : ℂ → ℂ` is transcendental meromorphic of finite Nevanlinna order, `P, Q` have meromorphic
coefficients with `m(r, c) = O(log r)`, `Q.totalDegree ≤ n`, and `f ^ n * P[f] = Q[f]`
codiscretely, then `proximity (evalMeromDiffPoly P f) ⊤ =O[atTop] Real.log`. -/
theorem isBigO_proximity_log_of_pow_mul_eq_diffPoly_finiteOrder {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hord : IsFiniteNevanlinnaOrder f)
    {P Q : MvPolynomial ℕ (ℂ → ℂ)} {n : ℕ}
    (hP : ∀ c ∈ P.support, Meromorphic (P.coeff c) ∧ proximity (P.coeff c) ⊤ =O[atTop] Real.log)
    (hQ : ∀ d ∈ Q.support, Meromorphic (Q.coeff d) ∧ proximity (Q.coeff d) ⊤ =O[atTop] Real.log)
    (hdeg : Q.totalDegree ≤ n)
    (heq : (fun z ↦ f z ^ n * evalMeromDiffPoly P f z) =ᶠ[codiscrete ℂ] evalMeromDiffPoly Q f) :
    proximity (evalMeromDiffPoly P f) ⊤ =O[atTop] Real.log := by
  have hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hf.not_eventuallyEq_codiscrete_const
      ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
        hf.meromorphic).mp ⟨z, htop⟩⟩
  have hconst_O : ∀ c : ℝ, (fun _ : ℝ ↦ c) =O[atTop] Real.log := fun c ↦
    IsBigO.of_bound |c| <| (eventually_ge_atTop (Real.exp 1)).mono fun r hr ↦ by
      have h1 : 1 ≤ Real.log r := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans h1)]
      exact le_mul_of_one_le_right (abs_nonneg c) h1
  have hsum_O : ∀ (R : MvPolynomial ℕ (ℂ → ℂ)),
      (∀ d ∈ R.support, proximity (R.coeff d) ⊤ =O[atTop] Real.log) →
      (fun r ↦ ∑ d ∈ R.support, (proximity (R.coeff d) ⊤ r +
        ∑ i ∈ d.support, (d i : ℝ) * proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r))
        =O[atTop] Real.log := fun R hR ↦ by
    classical
    have h1 : (∑ d ∈ R.support, fun r ↦ proximity (R.coeff d) ⊤ r +
        (∑ i ∈ d.support, fun r ↦ (d i : ℝ) *
          proximity (fun z ↦ iteratedDeriv i f z / f z) ⊤ r) r) =O[atTop] Real.log :=
      IsBigO.sum fun d hd ↦ (hR d hd).add <| IsBigO.sum fun i _ ↦
        (isBigO_proximity_iteratedDeriv_div_log hf.meromorphic hord i).const_mul_left (d i : ℝ)
    exact h1.congr_left fun r ↦ by simp
  have hrhs_O := ((hconst_O (Real.log (max 1 (P.support.card : ℝ)) +
      Real.log (max 1 (Q.support.card : ℝ)))).add
      (hsum_O P fun c hc ↦ (hP c hc).2)).add (hsum_O Q fun d hd ↦ (hQ d hd).2)
  refine (IsBigO.of_norm_eventuallyLE ?_).trans hrhs_O
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [Real.norm_of_nonneg (proximity_nonneg r)]
  exact proximity_evalMeromDiffPoly_le_clunie hf.meromorphic hntop (fun c hc ↦ (hP c hc).1)
    (fun d hd ↦ (hQ d hd).1) hdeg heq (by linarith)

/-- **Finite-order Clunie's lemma for rational-coefficient differential polynomials**: if
`f : ℂ → ℂ` is transcendental meromorphic of finite Nevanlinna order,
`P, Q : MvPolynomial ℕ (RatFunc ℂ)` with `Q.totalDegree ≤ n`, and `f ^ n * P[f] = Q[f]`
codiscretely, then `proximity (evalRatDiffPoly P f) ⊤ =O[atTop] Real.log`. -/
theorem isBigO_proximity_log_of_pow_mul_eq_ratDiffPoly_finiteOrder {f : ℂ → ℂ}
    (hf : IsTranscendental f) (hord : IsFiniteNevanlinnaOrder f)
    {P Q : MvPolynomial ℕ (RatFunc ℂ)} {n : ℕ} (hdeg : Q.totalDegree ≤ n)
    (heq : (fun z ↦ f z ^ n * evalRatDiffPoly P f z) =ᶠ[codiscrete ℂ] evalRatDiffPoly Q f) :
    proximity (evalRatDiffPoly P f) ⊤ =O[atTop] Real.log := by
  classical
  let toMerom (R : MvPolynomial ℕ (RatFunc ℂ)) : MvPolynomial ℕ (ℂ → ℂ) :=
    ∑ d ∈ R.support, MvPolynomial.monomial d (evalRatFunc (R.coeff d))
  have hsupp : ∀ (R : MvPolynomial ℕ (RatFunc ℂ)), (toMerom R).support ⊆ R.support := by
    intro R d hd; rw [MvPolynomial.mem_support_iff, coeff_map_monomial_sum] at hd
    by_contra hnot; exact hd (ite_eq_right hnot)
  have hP_eval : evalRatDiffPoly P f = evalMeromDiffPoly (toMerom P) f :=
    funext (evalRatDiffPoly_eq_evalMeromDiffPoly P f)
  have hQ_eval : evalRatDiffPoly Q f = evalMeromDiffPoly (toMerom Q) f :=
    funext (evalRatDiffPoly_eq_evalMeromDiffPoly Q f)
  rw [hP_eval]
  refine isBigO_proximity_log_of_pow_mul_eq_diffPoly_finiteOrder hf hord
    (P := toMerom P) (Q := toMerom Q) (n := n)
    (fun c hc ↦ by
      rw [coeff_map_monomial_sum, ite_eq_left (hsupp P hc)]
      exact ⟨meromorphic_evalRatFunc _, isBigO_proximity_evalRatFunc_log _⟩)
    (fun d hd ↦ by
      rw [coeff_map_monomial_sum, ite_eq_left (hsupp Q hd)]
      exact ⟨meromorphic_evalRatFunc _, isBigO_proximity_evalRatFunc_log _⟩)
    ((Finset.sup_mono (hsupp Q)).trans hdeg) (by simpa only [hP_eval, hQ_eval] using heq)

end ClunieLemma

/-! ### Section 4: Positive and Sharpness Witnesses -/

section Witnesses

-- Positive witness for Clunie's lemma: `f = Complex.exp` is transcendental of finite order and
-- satisfies `f ^ 1 * (f' - f) = 0`, yielding
-- `proximity (evalRatDiffPoly (X 1 - X 0) exp) ⊤ = O(log)`.
example :
    IsTranscendental Complex.exp ∧ IsFiniteNevanlinnaOrder Complex.exp ∧
      proximity (evalRatDiffPoly (MvPolynomial.X 1 - MvPolynomial.X 0) Complex.exp) ⊤
        =O[atTop] Real.log := by
  refine ⟨isTranscendental_exp, isFiniteNevanlinnaOrder_cexp, ?_⟩
  refine isBigO_proximity_log_of_pow_mul_eq_ratDiffPoly_finiteOrder isTranscendental_exp
    isFiniteNevanlinnaOrder_cexp (Q := 0) (n := 1) (by simp) ?_
  filter_upwards [evalRatDiffPoly_sub_eventuallyEq (MvPolynomial.X 1) (MvPolynomial.X 0)
    Complex.exp] with z hz
  rw [hz, evalRatDiffPoly_X, evalRatDiffPoly_X, evalRatDiffPoly_zero, iteratedDeriv_one,
    iteratedDeriv_zero, Complex.deriv_exp, sub_self, mul_zero]

private lemma characteristic_cexp_sq_ge {r : ℝ} (hr : 1 ≤ r) :
    r ^ 2 / 12 ≤ characteristic (fun z : ℂ ↦ Complex.exp (z ^ 2)) ⊤ r := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by fun_prop
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_norm : ‖w‖ = r / 2 := by
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
  have hbound := posLog_norm_le_characteristic_of_differentiable hdiff w (R := r)
    (by rw [hw_norm]; linarith)
  rw [show (r + ‖w‖) / (r - ‖w‖) = 3 by rw [hw_norm]; field_simp [hr_pos.ne']; ring] at hbound
  have hpos : posLog ‖Complex.exp (w ^ 2)‖ = (r / 2) ^ 2 := by
    rw [show ‖Complex.exp (w ^ 2)‖ = Real.exp ((r / 2) ^ 2) by
        simp only [w, ← Complex.ofReal_pow, Complex.norm_exp, Complex.ofReal_re],
      posLog_eq_log (by
        rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (sq_nonneg _)),
      Real.log_exp]
  rw [hpos] at hbound; linarith

private lemma isTranscendental_cexp_sq : IsTranscendental (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ 12 * (Real.log r / r ^ 2)) atTop (𝓝 0) := by
    simpa [Real.rpow_two] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero).const_mul
        (12 : ℝ)
  refine ⟨fun z ↦ (hdiff.analyticAt z).meromorphicAt,
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by nlinarith [characteristic_cexp_sq_ge hr],
    squeeze_zero_norm' (a := fun r ↦ 12 * (Real.log r / r ^ 2)) ?_ hlim⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hT_pos : 0 < characteristic (fun z : ℂ ↦ Complex.exp (z ^ 2)) ⊤ r := by
    nlinarith [characteristic_cexp_sq_ge hr]
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr) hT_pos.le)]
  exact (div_le_div_of_nonneg_left (Real.log_nonneg hr) (by positivity)
    (characteristic_cexp_sq_ge hr)).trans_eq (by field_simp [hr_pos.ne'])

private lemma characteristic_cexp_le {r : ℝ} (hr : 1 ≤ r) : characteristic Complex.exp ⊤ r ≤ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hexp_m : Meromorphic Complex.exp :=
    fun z ↦ (Complex.differentiable_exp.analyticAt z).meromorphicAt
  rw [characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r, proximity_top]
  exact circleAverage_mono_on_of_le_circle hexp_m.meromorphicOn.circleIntegrable_posLog_norm
    fun z hz ↦ by
      have hzr : ‖z‖ = r := by simpa [abs_of_pos hr_pos] using hz
      rw [Complex.norm_exp]
      rcases le_or_gt z.re 0 with hle | hgt
      · rw [(posLog_eq_zero_iff _).mpr (by
          rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr hle)]
        exact hr_pos.le
      · rw [posLog_eq_log (by
          rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp hgt.le), Real.log_exp]
        exact (Complex.re_le_norm z).trans_eq hzr

/-- Sharpness witness for finite-order Clunie's lemma: for `f(z) = exp (z ^ 2)`,
`P = C exp + (X 1 - C (2 * ·) * X 0)`, `Q = C exp * X 0`, and `n = 1`:
`f` is transcendental of finite order, all coefficients of `P` and `Q` are small functions of `f`
(`T(r, c) = S(r, f)`), `Q.totalDegree ≤ 1`, and `f ^ 1 * P[f] = Q[f]`, yet
`proximity (evalMeromDiffPoly P f) ⊤` is not `O(Real.log)`. -/
theorem clunie_sharpness_cexp_sq :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
    let P : MvPolynomial ℕ (ℂ → ℂ) :=
      MvPolynomial.C Complex.exp +
        (MvPolynomial.X 1 - MvPolynomial.C (fun z : ℂ ↦ 2 * z) * MvPolynomial.X 0)
    let Q : MvPolynomial ℕ (ℂ → ℂ) := MvPolynomial.C Complex.exp * MvPolynomial.X 0
    IsTranscendental f ∧ IsFiniteNevanlinnaOrder f ∧
      (∀ c ∈ P.support, Meromorphic (P.coeff c) ∧
        IsSmallError f (fun r ↦ characteristic (P.coeff c) ⊤ r)) ∧
      (∀ d ∈ Q.support, Meromorphic (Q.coeff d) ∧
        IsSmallError f (fun r ↦ characteristic (Q.coeff d) ⊤ r)) ∧
      Q.totalDegree ≤ 1 ∧
      ((fun z ↦ f z ^ 1 * evalMeromDiffPoly P f z) =ᶠ[codiscrete ℂ] evalMeromDiffPoly Q f) ∧
      ¬ (proximity (evalMeromDiffPoly P f) ⊤ =O[atTop] Real.log) := by
  classical
  let f : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
  let P : MvPolynomial ℕ (ℂ → ℂ) :=
    MvPolynomial.C Complex.exp +
      (MvPolynomial.X 1 - MvPolynomial.C (fun z : ℂ ↦ 2 * z) * MvPolynomial.X 0)
  let Q : MvPolynomial ℕ (ℂ → ℂ) := MvPolynomial.C Complex.exp * MvPolynomial.X 0
  have hf_tr : IsTranscendental f := isTranscendental_cexp_sq
  have hf_ord : IsFiniteNevanlinnaOrder f := by
    rw [← nevanlinnaOrder_lt_top_iff, nevanlinnaOrder_cexp_pow (by norm_num : 1 ≤ 2)]
    exact ENNReal.natCast_lt_top 2
  have hexp_m : Meromorphic Complex.exp :=
    fun z ↦ (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hexp_small : IsSmallError f (fun r ↦ characteristic Complex.exp ⊤ r) := by
    refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (12 / ε)
    filter_upwards [eventually_ge_atTop (max (R₀ : ℝ) 1)] with r hr _
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
    have h1 : 12 < ε * r := by
      have := (div_lt_iff₀ hε).mp hR₀; have := (le_max_left (R₀ : ℝ) 1).trans hr; nlinarith
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    exact (characteristic_cexp_le hr1).trans ((by nlinarith : r ≤ ε * (r ^ 2 / 12)).trans
      (mul_le_mul_of_nonneg_left (characteristic_cexp_sq_ge hr1) hε.le))
  have h2z_small : IsSmallError f (fun r ↦ characteristic (fun z : ℂ ↦ -(2 * z)) ⊤ r) := by
    refine IsSmallError.of_isBigO_log hf_tr <| (isBigO_characteristic_evalRatFunc_log
      (RatFunc.C (-2) * RatFunc.X)).congr' ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
      characteristic_congr_codiscrete ?_ (by linarith)) EventuallyEq.rfl
    filter_upwards [evalRatFunc_mul_eventuallyEq (RatFunc.C (-2)) RatFunc.X] with z hz
    rw [hz, evalRatFunc_C, evalRatFunc_X]; ring
  have hQ_supp : Q.support ⊆ {Finsupp.single 0 1} := fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff] at hd
    simp only [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hd
    by_cases h : d = Finsupp.single 0 1
    · exact Finset.mem_singleton.mpr h
    · simp [h] at hd
  have hne01 : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hne00 : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hne10 : Finsupp.single 1 (1 : ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp at this
  have hP_supp : P.support ⊆ {0, Finsupp.single 1 1, Finsupp.single 0 1} := fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff] at hd
    simp only [P, MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, add_apply,
      sub_apply] at hd
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hd (by simp [hnot.1, hnot.2.1, hnot.2.2])
  have hP0 : P.coeff 0 = Complex.exp := by
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_X, hne01, hne00]
  have hP1 : P.coeff (Finsupp.single 1 1) = (1 : ℂ → ℂ) := by
    simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_X, hne10]
  have hP01 : P.coeff (Finsupp.single 0 1) = fun z : ℂ ↦ -(2 * z) := by
    ext z; simp [P, MvPolynomial.coeff_C, MvPolynomial.coeff_X, hne10.symm]
  have hQ01 : Q.coeff (Finsupp.single 0 1) = Complex.exp := by
    simp [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  have hP_eval : ∀ z : ℂ, evalMeromDiffPoly P f z = Complex.exp z := fun z ↦ by
    rw [evalMeromDiffPoly_def, Finset.sum_subset hP_supp fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, Pi.zero_apply, zero_mul],
      Finset.sum_insert (by simp [hne01, hne00]), Finset.sum_insert (by simp [hne10]),
      Finset.sum_singleton, hP0, hP1, hP01, prod_single_one, prod_single_one]
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one, Pi.one_apply, one_mul,
      iteratedDeriv_one, iteratedDeriv_zero]
    rw [(by simpa [f, Function.comp_def] using
      (Complex.hasDerivAt_exp (z ^ 2)).comp z (hasDerivAt_pow 2 z) :
        HasDerivAt f (Complex.exp (z ^ 2) * (2 * z)) z).deriv]
    dsimp only [f]; ring
  have hQ_eval : ∀ z : ℂ, evalMeromDiffPoly Q f z = Complex.exp z * f z := fun z ↦ by
    rw [evalMeromDiffPoly_def, Finset.sum_subset hQ_supp fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, Pi.zero_apply, zero_mul],
      Finset.sum_singleton, hQ01, prod_single_one, iteratedDeriv_zero]
  refine ⟨hf_tr, hf_ord, ?_, ?_, (MvPolynomial.totalDegree_mul _ _).trans (by simp),
    Eventually.of_forall fun z ↦ ?_, fun hO ↦ ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp (hP_supp hc) with rfl | hc'
    · rw [hP0]; exact ⟨hexp_m, hexp_small⟩
    · rcases Finset.mem_insert.mp hc' with rfl | hc''
      · rw [hP1]
        exact ⟨Meromorphic.const 1, (IsSmallError.of_const hf_tr 0).congr_eventually
          (Eventually.of_forall fun r ↦ by
            rw [show (1 : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from rfl, characteristic_const]; simp)⟩
      · rw [Finset.mem_singleton.mp hc'', hP01]
        exact ⟨fun z ↦ (((differentiable_id.const_mul 2).neg).analyticAt z).meromorphicAt,
          h2z_small⟩
  · intro d hd
    rw [Finset.mem_singleton.mp (hQ_supp hd), hQ01]; exact ⟨hexp_m, hexp_small⟩
  · change f z ^ 1 * evalMeromDiffPoly P f z = evalMeromDiffPoly Q f z
    rw [pow_one, hP_eval z, hQ_eval z, mul_comm]
  · rw [show evalMeromDiffPoly P f = Complex.exp from funext hP_eval] at hO
    have hord0 := nevanlinnaOrder_eq_zero_of_isBigO_log <| hO.congr' (Eventually.of_forall fun r ↦
      (characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r).symm)
      EventuallyEq.rfl
    rw [nevanlinnaOrder_cexp] at hord0; exact one_ne_zero hord0

end Witnesses

end ValueDistribution
