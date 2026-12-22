module

public import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Reciprocal Root Bounds, Newton Power-Sum Identities, and Slice Cauchy Formulas

This module establishes the univariate and line-slice analytic and algebraic prerequisites for
multivariate polynomial-exponential divisor factorization:

* `Complex.cauchy_bound_reciprocal_root`: Cauchy's modulus bound
  `‖α⁻¹‖ ≤ 1 + ∑ j, ‖q.coeff (j + 1)‖` for roots `α` of a normalized polynomial `q`
  (`q.eval 0 = 1`).
* `Complex.coeff_eq_neg_one_pow_newtonCoeff`: expresses coefficients of a normalized complex
  polynomial `a` (`a.eval 0 = 1`) via Newton's identities in terms of reciprocal root power sums.
* `Complex.circleIntegral_zpow_multiset_sub_inv`, `Complex.circleIntegral_zpow_poly_eq_zero`,
  `Complex.analyticAt_circleIntegral_zpow_logDeriv`, `Complex.logDeriv_poly_mul_cexp`:
  Cauchy integral representations for logarithmic derivatives of polynomial-exponential products on
  complex lines.
* `Complex.poly_coeff_eq_vandermonde_inv_sum`, `Complex.norm_mvPolynomial_eval_le`,
  `Complex.natDegree_mvToLine_zero_le`: Vandermonde coefficient recovery and multivariate
  polynomial growth and line-degree bounds.

## References

* Molla Basir Ahamed, Sanju Mandal, *Characterization of solutions of refined Fermat-type
  functional equations in $ \mathbb{C}^n $*, arXiv:2307.05549 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Topology Metric Set

namespace Complex

section SliceRootBounds

/-- Cauchy's reciprocal root modulus bound: if `q : Polynomial ℂ` satisfies `q.eval 0 = 1` and
`q.eval α = 0`, then `‖α⁻¹‖ ≤ 1 + ∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1)‖`. -/
theorem cauchy_bound_reciprocal_root {q : Polynomial ℂ} (hq0 : q.eval 0 = 1)
    {α : ℂ} (hα : q.eval α = 0) :
    ‖α⁻¹‖ ≤ 1 + ∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1)‖ := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h, hq0] at hα
  set lam : ℂ := α⁻¹
  by_cases hlam : ‖lam‖ ≤ 1
  · exact hlam.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  push Not at hlam
  have hd_pos : 0 < q.natDegree := by
    by_contra hd0
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hd0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hq0 hα
    simp only [Polynomial.eval_C] at hq0 hα; rw [hq0] at hα; exact one_ne_zero hα
  have hsum : 1 + ∑ j ∈ Finset.range q.natDegree, q.coeff (j + 1) * α ^ (j + 1) = 0 := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ',
      Polynomial.coeff_zero_eq_eval_zero, hq0] at hα
    simpa [add_comm] using hα
  have hmul : lam ^ q.natDegree +
      ∑ j ∈ Finset.range q.natDegree, q.coeff (j + 1) * lam ^ (q.natDegree - (j + 1)) = 0 := by
    have h0 := congrArg (fun x : ℂ ↦ lam ^ q.natDegree * x) hsum
    simp only [mul_zero, mul_add, mul_one, Finset.mul_sum] at h0; convert h0 using 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j + 1 ≤ q.natDegree := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hpow : lam ^ q.natDegree * α ^ (j + 1) = lam ^ (q.natDegree - (j + 1)) := by
      rw [← Nat.sub_add_cancel hjlt, pow_add, mul_assoc, ← mul_pow]; simp [lam, inv_mul_cancel₀ hα0]
    calc q.coeff (j + 1) * lam ^ (q.natDegree - (j + 1))
        = q.coeff (j + 1) * (lam ^ q.natDegree * α ^ (j + 1)) := by rw [hpow]
      _ = lam ^ q.natDegree * (q.coeff (j + 1) * α ^ (j + 1)) := by ring
  have hle : ‖lam‖ ^ q.natDegree ≤
      (∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1)‖) * ‖lam‖ ^ (q.natDegree - 1) := by
    have heq : lam ^ q.natDegree =
        -(∑ j ∈ Finset.range q.natDegree, q.coeff (j + 1) * lam ^ (q.natDegree - (j + 1))) :=
      eq_neg_of_add_eq_zero_left hmul
    rw [← norm_pow, heq, norm_neg]
    calc ‖∑ j ∈ Finset.range q.natDegree, q.coeff (j + 1) * lam ^ (q.natDegree - (j + 1))‖
        ≤ ∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1) * lam ^ (q.natDegree - (j + 1))‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1)‖ * ‖lam‖ ^ (q.natDegree - (j + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1)‖ * ‖lam‖ ^ (q.natDegree - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_right₀ hlam.le (by have := Finset.mem_range.mp hj; omega)
      _ = (∑ j ∈ Finset.range q.natDegree, ‖q.coeff (j + 1)‖) * ‖lam‖ ^ (q.natDegree - 1) := by
          rw [Finset.sum_mul]
  have hpow1 : ‖lam‖ ^ q.natDegree = ‖lam‖ * ‖lam‖ ^ (q.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
  rw [hpow1] at hle
  have hpos : 0 < ‖lam‖ ^ (q.natDegree - 1) := pow_pos (zero_lt_one.trans hlam) _
  exact (le_of_mul_le_mul_right hle hpos).trans (le_add_of_nonneg_left zero_le_one)

private lemma poly_eq_prod_one_sub_inv_roots {a : Polynomial ℂ} (ha0 : a.eval 0 = 1) :
    a = (a.roots.map fun α : ℂ ↦ Polynomial.C 1 - Polynomial.C α⁻¹ * Polynomial.X).prod := by
  have hane : a ≠ 0 := fun h ↦ by simp [h] at ha0
  have hsplits : a.Splits := by
    simpa using (IsAlgClosed.splits_domain a : (Polynomial.map (algebraMap ℂ ℂ) a).Splits)
  have hsplit : a = Polynomial.C a.leadingCoeff *
      (a.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
    hsplits.eq_prod_roots
  have hroots0 : ∀ α ∈ a.roots, α ≠ 0 := fun α hα ↦ by
    rintro rfl
    rw [Polynomial.mem_roots hane] at hα
    simp [ha0] at hα
  have hlead : a.leadingCoeff * (a.roots.map fun α ↦ -α).prod = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hsplit
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      zero_sub] at h0
    exact h0.symm.trans ha0
  have hprod_eq : (a.roots.map fun α : ℂ ↦ Polynomial.C 1 - Polynomial.C α⁻¹ * Polynomial.X).prod =
      Polynomial.C ((a.roots.map fun α ↦ -α⁻¹).prod) *
        (a.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    rw [map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hα0 : α ≠ 0 := hroots0 α hα
    ext k
    rcases k with _ | _ | k <;>
      simp [map_one, map_neg, sub_eq_add_neg, mul_add, inv_mul_cancel₀ hα0, Polynomial.coeff_one]
  have hinv_prod : (a.roots.map fun α ↦ -α⁻¹).prod = a.leadingCoeff := by
    have hmul1 : (a.roots.map fun α ↦ -α⁻¹).prod * (a.roots.map fun α ↦ -α).prod = 1 := by
      rw [← Multiset.prod_map_mul]
      have h1 : (a.roots.map fun α ↦ -α⁻¹ * -α) = a.roots.map fun _ ↦ (1 : ℂ) :=
        Multiset.map_congr rfl fun α hα ↦ by simp [inv_mul_cancel₀ (hroots0 α hα)]
      rw [h1, Multiset.map_const', Multiset.prod_replicate, one_pow]
    calc (a.roots.map fun α ↦ -α⁻¹).prod
        = (a.roots.map fun α ↦ -α⁻¹).prod * (a.leadingCoeff * (a.roots.map fun α ↦ -α).prod) := by
            rw [hlead, mul_one]
      _ = ((a.roots.map fun α ↦ -α⁻¹).prod * (a.roots.map fun α ↦ -α).prod) * a.leadingCoeff := by
            ring
      _ = a.leadingCoeff := by rw [hmul1, one_mul]
  rw [hprod_eq, hinv_prod, ← hsplit]

/-- Newton's identity expression for the `k`-th coefficient of a complex polynomial `a` normalized
by `a.eval 0 = 1` in terms of its reciprocal root power sums. -/
theorem coeff_eq_neg_one_pow_newtonCoeff {a : Polynomial ℂ} (ha0 : a.eval 0 = 1) (k : ℕ) :
    a.coeff k = (-1 : ℂ) ^ k *
      TauCeti.newtonCoeff (fun j ↦ ((a.roots.map (fun α ↦ α⁻¹)).map (· ^ j)).sum) k := by
  let s : Multiset ℂ := a.roots.map fun α ↦ α⁻¹
  rw [TauCeti.newtonCoeff_sum_map_pow s k]
  have hprod : a = (s.map fun lam ↦ Polynomial.C 1 - Polynomial.C lam * Polynomial.X).prod := by
    simpa [s, Multiset.map_map] using poly_eq_prod_one_sub_inv_roots ha0
  rw [hprod]
  clear hprod ha0
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      simp [Polynomial.coeff_one,
        Multiset.esymm_of_card_lt (by simp : Multiset.card (0 : Multiset ℂ) < k + 1)]
  | cons lam t ih =>
    cases k with
    | zero => simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]
    | succ k =>
      have hesymm_cons : (lam ::ₘ t).esymm (k + 1) = lam * t.esymm k + t.esymm (k + 1) := by
        simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
          Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
        rw [add_comm]
      rw [Multiset.map_cons, Multiset.prod_cons, hesymm_cons]
      simp only [sub_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
      rw [ih (k + 1), ih k]
      simp only [one_mul, mul_add, pow_succ']
      ring

private lemma circleIntegrable_zpow_mul {R : ℝ} (hR : 0 < R) (m : ℤ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere 0 R)) :
    CircleIntegrable (fun ζ : ℂ ↦ ζ ^ m * f ζ) 0 R :=
  ((ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl (by
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    exact norm_ne_zero_iff.mp (hζ ▸ hR.ne'))).mul hf).circleIntegrable hR.le

/-- The circle integral `∮ ζ in C(0, R), ζ ^ (-k) * p.eval ζ` vanishes for any polynomial `p` and
integer `k > p.natDegree + 1`. -/
theorem circleIntegral_zpow_poly_eq_zero {R : ℝ} (hR : 0 < R) (p : Polynomial ℂ)
    (k : ℕ) (hdeg : p.natDegree + 1 < k) :
    (∮ ζ in C(0, R), ζ ^ (-(k : ℤ)) * p.eval ζ) = 0 := by
  have heval_sum : EqOn (fun ζ : ℂ ↦ ζ ^ (-(k : ℤ)) * p.eval ζ)
      (fun ζ : ℂ ↦ ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * (ζ - 0) ^ ((m : ℤ) - (k : ℤ)))
      (sphere 0 R) := by
    intro ζ hζ
    dsimp only
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ hR.ne')
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [sub_zero]
    rw [← zpow_natCast ζ m, mul_left_comm, ← zpow_add₀ hζ0]
    congr 1; ring_nf
  have hci : ∀ m : ℕ,
      CircleIntegrable (fun ζ : ℂ ↦ p.coeff m * (ζ - 0) ^ ((m : ℤ) - (k : ℤ))) 0 R := by
    intro m
    refine (continuousOn_const.mul (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _
      fun ζ hζ ↦ Or.inl ?_)).circleIntegrable hR.le
    dsimp only [Pi.sub_apply, id_eq]
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [sub_zero]
    exact norm_ne_zero_iff.mp (hζ ▸ hR.ne')
  have hci_sum : ∀ d : ℕ, CircleIntegrable
      (fun ζ : ℂ ↦ ∑ m ∈ Finset.range d, p.coeff m * (ζ - 0) ^ ((m : ℤ) - (k : ℤ))) 0 R := by
    intro d
    induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact circleIntegrable_const 0 0 R
    | succ d ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hci d)
  have hsum_zero : ∀ d : ℕ, d < k →
      (∮ ζ in C(0, R), ∑ m ∈ Finset.range d, p.coeff m * (ζ - 0) ^ ((m : ℤ) - (k : ℤ))) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp [circleIntegral, intervalIntegral.integral_zero]
    | succ d ih =>
      intro hd
      have hmk : (d : ℤ) + 1 ≠ (k : ℤ) := by exact_mod_cast (by omega : d + 1 ≠ k)
      have hne : ((d : ℤ) - (k : ℤ)) ≠ -1 := fun h ↦ hmk (by linear_combination h)
      have hterm : (∮ ζ in C(0, R), p.coeff d * (ζ - 0) ^ ((d : ℤ) - (k : ℤ))) = 0 := by
        rw [circleIntegral.integral_const_mul,
          circleIntegral.integral_sub_zpow_of_ne hne 0 0 R, mul_zero]
      simp_rw [Finset.sum_range_succ]
      rw [circleIntegral.integral_add (hci_sum d) (hci d), ih (by omega), hterm, add_zero]
  rw [circleIntegral.integral_congr hR.le heval_sum, hsum_zero _ hdeg]

private lemma circleIntegral_zpow_sub_inv_of_notMem_closedBall {r : ℝ} (hr : 0 < r)
    {α : ℂ} (hα : α ∉ closedBall (0 : ℂ) r) (k : ℕ) (hk : 1 ≤ k) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, r), ζ ^ (-(k : ℤ)) * (ζ - α)⁻¹) =
      -(α⁻¹ ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd : DifferentiableOn ℂ (fun ζ : ℂ ↦ (ζ - α)⁻¹) (closedBall (0 : ℂ) r) :=
    (differentiableOn_id.sub (differentiableOn_const α)).inv fun ζ hζ ↦
      sub_ne_zero.mpr fun h ↦ by dsimp at h; exact hα (h ▸ hζ)
  have hiter : ∀ (j : ℕ) (ζ : ℂ), ζ ≠ α →
      iteratedDeriv j (fun w : ℂ ↦ (w - α)⁻¹) ζ =
        (-1 : ℂ) ^ j * (j.factorial : ℂ) * (ζ - α)⁻¹ ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro ζ _; simp
    | succ j ih =>
      intro ζ hζ
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun w : ℂ ↦ (w - α)⁻¹) =ᶠ[𝓝 ζ]
          fun w : ℂ ↦ (-1 : ℂ) ^ j * (j.factorial : ℂ) * (w - α)⁻¹ ^ (j + 1) := by
        filter_upwards [eventually_ne_nhds hζ] with w hw using ih w hw
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun w : ℂ ↦ (w - α)⁻¹) (-((ζ - α) ^ 2)⁻¹) ζ := by
        have hcomp := (hasDerivAt_inv (sub_ne_zero.mpr hζ)).comp ζ ((hasDerivAt_id ζ).sub_const α)
        simpa [Function.comp_def, neg_div, one_div] using hcomp
      have hd2 := (hd1.pow (j + 1)).const_mul ((-1 : ℂ) ^ j * (j.factorial : ℂ))
      have hd2' := hd2.deriv
      dsimp only [Pi.pow_apply] at hd2'
      rw [hd2', Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hsq : (-((ζ - α) ^ 2)⁻¹) = -((ζ - α)⁻¹ ^ 2) := by rw [inv_pow]
      rw [hsq, pow_succ, pow_add]
      ring
  have h0α : (0 : ℂ) ≠ α := fun h ↦ hα (h ▸ mem_closedBall_self hr.le)
  have hci := hd.circleIntegral_one_div_sub_center_pow_smul hr m
  simp only [sub_zero, one_div, smul_eq_mul, ← zpow_natCast, ← zpow_neg] at hci
  rw [hiter m 0 h0α] at hci
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, r), ζ ^ (-((m + 1 : ℕ) : ℤ)) * (ζ - α)⁻¹) =
      (-1 : ℂ) ^ m * (0 - α)⁻¹ ^ (m + 1) := by
    rw [hci]
    field_simp [hfac, h2piI]
  rw [hdiv, zero_sub, inv_neg, neg_pow (α⁻¹), ← mul_assoc, ← pow_add]
  have hpow_m : (-1 : ℂ) ^ (m + (m + 1)) = -1 := by
    rw [← add_assoc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [hpow_m, neg_one_mul, Nat.succ_eq_add_one]

/-- Integrability and evaluation of `(2πi)⁻¹ ∮_{|ζ|=r} ζ^(-k) ∑_{α ∈ s} (ζ - α)⁻¹ dζ` when all
poles `α ∈ s` lie outside `closedBall (0 : ℂ) r`. -/
theorem circleIntegral_zpow_multiset_sub_inv {r : ℝ} (hr : 0 < r) (s : Multiset ℂ)
    (hs : ∀ α ∈ s, α ∉ closedBall (0 : ℂ) r) (k : ℕ) (hk : 1 ≤ k) :
    CircleIntegrable
        (fun ζ : ℂ ↦ (s.map fun α : ℂ ↦ ζ ^ (-(k : ℤ)) * (ζ - α)⁻¹).sum) 0 r ∧
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (∮ ζ in C(0, r), (s.map fun α : ℂ ↦ ζ ^ (-(k : ℤ)) * (ζ - α)⁻¹).sum) =
        -(s.map fun α : ℂ ↦ α⁻¹ ^ k).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨circleIntegrable_const 0 0 r, ?_⟩
    simp [circleIntegral, intervalIntegral.integral_zero]
  | cons α s ih =>
    have hα_out : α ∉ closedBall (0 : ℂ) r := hs α (Multiset.mem_cons_self _ _)
    obtain ⟨hci_s, hint_s⟩ := ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)
    have hci_α : CircleIntegrable (fun ζ : ℂ ↦ ζ ^ (-(k : ℤ)) * (ζ - α)⁻¹) 0 r :=
      ((ContinuousOn.zpow₀ continuousOn_id _ fun ζ hζ ↦ Or.inl (by
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        exact norm_ne_zero_iff.mp (hζ ▸ hr.ne'))).mul
        ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦
          sub_ne_zero.mpr fun h ↦ by
            dsimp at h
            exact hα_out (by rw [← h]; exact sphere_subset_closedBall hζ))).circleIntegrable hr.le
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      exact hci_α.add hci_s
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [circleIntegral.integral_add hci_α hci_s, mul_add, hint_s,
        circleIntegral_zpow_sub_inv_of_notMem_closedBall hr hα_out k hk, neg_add_rev, add_comm]

/-- Polynomial growth bound `‖MvPolynomial.eval z P‖ ≤ C * (1 + ‖z‖) ^ P.totalDegree` on `ι → ℂ`
for `[Fintype ι]`. -/
theorem norm_mvPolynomial_eval_le {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) :
    ∃ C > 0, ∀ z : ι → ℂ, ‖MvPolynomial.eval z P‖ ≤ C * (1 + ‖z‖) ^ P.totalDegree := by
  classical
  let C : ℝ := 1 + ∑ s ∈ P.support, ‖P.coeff s‖
  refine ⟨C, by positivity, fun z ↦ ?_⟩
  rw [MvPolynomial.eval_eq']
  calc ‖∑ d ∈ P.support, P.coeff d * ∏ i, z i ^ d i‖
      ≤ ∑ d ∈ P.support, ‖P.coeff d * ∏ i, z i ^ d i‖ := norm_sum_le P.support _
    _ = ∑ s ∈ P.support, ‖P.coeff s‖ * ‖∏ i : ι, z i ^ s i‖ :=
        Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    _ ≤ ∑ s ∈ P.support, ‖P.coeff s‖ * (1 + ‖z‖) ^ P.totalDegree := by
        refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_prod]
        have hmon : ∏ i : ι, ‖z i ^ s i‖ ≤ (1 + ‖z‖) ^ (∑ i : ι, s i) := by
          calc ∏ i : ι, ‖z i ^ s i‖
              ≤ ∏ i : ι, (1 + ‖z‖) ^ s i := by
                induction (Finset.univ : Finset ι) using Finset.induction_on with
                | empty => simp
                | insert i t hi ih =>
                  rw [Finset.prod_insert hi, Finset.prod_insert hi]
                  refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                    (pow_nonneg (by linarith [norm_nonneg z]) _)
                  rw [norm_pow]
                  exact pow_le_pow_left₀ (norm_nonneg _)
                    ((norm_le_pi_norm z i).trans (le_add_of_nonneg_left zero_le_one)) _
            _ = (1 + ‖z‖) ^ (∑ i : ι, s i) :=
                Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ s i) (1 + ‖z‖)
        refine hmon.trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) ?_)
        simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs
    _ = (∑ s ∈ P.support, ‖P.coeff s‖) * (1 + ‖z‖) ^ P.totalDegree := by rw [Finset.sum_mul]
    _ ≤ C * (1 + ‖z‖) ^ P.totalDegree := by
        refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- The univariate slice `MvPolynomial.mvToLine 0 z Q` has degree at most `Q.totalDegree`. -/
theorem natDegree_mvToLine_zero_le {n : ℕ} (z : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.mvToLine 0 z Q).natDegree ≤ Q.totalDegree := by
  rw [Q.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  dsimp only [Function.comp_def]
  refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.mvToLine_C, Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod : (∏ i ∈ d.support, MvPolynomial.mvToLine 0 z (MvPolynomial.X i ^ d i)).natDegree ≤
      ∑ i ∈ d.support, d i := by
    calc (∏ i ∈ d.support, MvPolynomial.mvToLine 0 z (MvPolynomial.X i ^ d i)).natDegree
        ≤ ∑ i ∈ d.support, (MvPolynomial.mvToLine 0 z (MvPolynomial.X i ^ d i)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i ∈ d.support, d i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_pow, MvPolynomial.mvToLine_X, Pi.zero_apply, map_zero, zero_add]
          exact (Polynomial.natDegree_pow_le).trans (by
            have h1 : (Polynomial.C (z i) * Polynomial.X).natDegree ≤ 1 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            simpa using Nat.mul_le_mul_left (d i) h1)
  exact hprod.trans (by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd)

private lemma logDeriv_roots_eq_sum_inv {a : Polynomial ℂ} (ha : a ≠ 0) {t : ℂ}
    (ht : ∀ α ∈ a.roots, t - α ≠ 0) :
    a.derivative.eval t / a.eval t = (a.roots.map fun α : ℂ ↦ (t - α)⁻¹).sum := by
  have hsplits : a.Splits := by
    simpa using (IsAlgClosed.splits_domain a : (Polynomial.map (algebraMap ℂ ℂ) a).Splits)
  have hsplit : a = Polynomial.C a.leadingCoeff *
      (a.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod := hsplits.eq_prod_roots
  have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
  have hgen : ∀ (s : Multiset ℂ), (∀ α ∈ s, t - α ≠ 0) →
      ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).derivative.eval t /
        ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval t =
        (s.map fun α ↦ (t - α)⁻¹).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      intro hs
      have hα0 : t - α ≠ 0 := hs α (Multiset.mem_cons_self _ _)
      have hs0 : ∀ β ∈ s, t - β ≠ 0 := fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)
      have hpe : ((s.map fun β ↦ Polynomial.X - Polynomial.C β).prod).eval t ≠ 0 := by
        rw [Polynomial.eval_multiset_prod]
        intro h0
        rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
        obtain ⟨q, hq, hy0⟩ := h0
        rw [Multiset.mem_map] at hq
        obtain ⟨β, hβ, rfl⟩ := hq
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy0
        exact hs0 β hβ (sub_eq_zero.mpr hy0)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Multiset.sum_cons]
      rw [add_div]
      have h1 : ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval t /
          ((t - α) * ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval t) =
          (t - α)⁻¹ := by
        field_simp [hα0, hpe]
      have h2 : ((t - α) * ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).derivative.eval t) /
          ((t - α) * ((s.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval t) =
          (s.map fun α ↦ (t - α)⁻¹).sum := by
        rw [mul_div_mul_left _ _ hα0, ih hs0]
      rw [h1, h2]
  calc a.derivative.eval t / a.eval t
      = (((a.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod).derivative.eval t) /
          (((a.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval t) := by
        conv_lhs => rw [hsplit]
        rw [Polynomial.derivative_C_mul, Polynomial.eval_C_mul, Polynomial.eval_C_mul,
          mul_div_mul_left _ _ hlc]
    _ = (a.roots.map fun α : ℂ ↦ (t - α)⁻¹).sum := hgen a.roots ht

/-- Logarithmic derivative of `t ↦ a.eval t * exp (p.eval t)` away from the roots of `a`. -/
theorem logDeriv_poly_mul_cexp {u : ℂ → ℂ} {a p : Polynomial ℂ} (ha0 : a.eval 0 = 1)
    (hu : ∀ t, u t = a.eval t * Complex.exp (p.eval t)) {t : ℂ} (ht : a.eval t ≠ 0)
    (hroots : ∀ α ∈ a.roots, t ≠ α) :
    deriv u t / u t = (a.roots.map (fun α : ℂ ↦ (t - α)⁻¹)).sum + p.derivative.eval t := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha0
  have hderiv_prod : deriv u t = a.derivative.eval t * Complex.exp (p.eval t) +
      a.eval t * (p.derivative.eval t * Complex.exp (p.eval t)) := by
    rw [show u = fun s ↦ a.eval s * Complex.exp (p.eval s) from funext hu]
    have hd := ((a.hasDerivAt t).mul ((p.hasDerivAt t).cexp)).deriv
    change deriv (fun s ↦ a.eval s * Complex.exp (p.eval s)) t = _ at hd
    rw [hd]; ring
  have hlog_a : a.derivative.eval t / a.eval t = (a.roots.map (fun α : ℂ ↦ (t - α)⁻¹)).sum :=
    logDeriv_roots_eq_sum_inv ha_ne fun α hα ↦ sub_ne_zero.mpr (hroots α hα)
  rw [hderiv_prod, hu t, add_div, mul_div_mul_right _ _ (Complex.exp_ne_zero _), hlog_a,
    mul_div_mul_left _ _ ht, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- Recovers coefficients of a polynomial `p` of degree at most `d` from its values at `d + 1`
distinct nodes via the inverse Vandermonde matrix. -/
theorem poly_coeff_eq_vandermonde_inv_sum {d : ℕ} {nodes : Fin (d + 1) → ℂ}
    (hinj : Function.Injective nodes) {p : Polynomial ℂ} (hp : p.natDegree ≤ d) (k : Fin (d + 1)) :
    p.coeff (k : ℕ) = ∑ i : Fin (d + 1), (Matrix.vandermonde nodes)⁻¹ k i * p.eval (nodes i) := by
  have hdet : (Matrix.vandermonde nodes).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hval : ∀ i : Fin (d + 1),
      p.eval (nodes i) = ∑ l : Fin (d + 1), Matrix.vandermonde nodes i l * p.coeff (l : ℕ) := by
    intro i
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [Matrix.vandermonde_apply, mul_comm]
  calc p.coeff (k : ℕ)
      = ∑ l : Fin (d + 1), (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) k l * p.coeff (l : ℕ) := by
          simp [Matrix.one_apply]
    _ = ∑ l : Fin (d + 1), (∑ i : Fin (d + 1),
          (Matrix.vandermonde nodes)⁻¹ k i * Matrix.vandermonde nodes i l) * p.coeff (l : ℕ) := by
          congr 1; ext l; rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet.isUnit]
    _ = ∑ i : Fin (d + 1), (Matrix.vandermonde nodes)⁻¹ k i *
          ∑ l : Fin (d + 1), Matrix.vandermonde nodes i l * p.coeff (l : ℕ) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ i : Fin (d + 1), (Matrix.vandermonde nodes)⁻¹ k i * p.eval (nodes i) := by
          simp_rw [hval]

/-- Complex analyticity at `z₀ : Fin n → ℂ` of the circle integral
`∮ ζ in C(0, r), ζ ^ (-k) * (fderiv ℂ u (ζ • z) z / u (ζ • z))` when `u` is entire and
nonvanishing along `ζ • z₀` for `‖ζ‖ = r`. -/
theorem analyticAt_circleIntegral_zpow_logDeriv {n : ℕ} {u : (Fin n → ℂ) → ℂ}
    (hu : Differentiable ℂ u) {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (hu_sp : ∀ ζ ∈ sphere (0 : ℂ) r, u (ζ • z₀) ≠ 0) (k : ℕ) :
    AnalyticAt ℂ
      (fun z : Fin n → ℂ ↦ ∮ ζ in C(0, r), ζ ^ (-(k : ℤ)) *
        (fderiv ℂ u (ζ • z) z / u (ζ • z))) z₀ := by
  have hu_an : AnalyticOnNhd ℂ u univ := fun w _ ↦
    hu.differentiableOn.analyticAt_of_finiteDimensional univ_mem
  have hfderiv_an : AnalyticOnNhd ℂ (fderiv ℂ u) univ := fun w _ ↦
    (hu.fderiv_of_finiteDimensional.differentiableOn).analyticAt_of_finiteDimensional univ_mem
  refine TauCeti.analyticAt_circleIntegral (R := r) (c := 0)
    (f := fun p : (Fin n → ℂ) × ℂ ↦ p.2 ^ (-(k : ℤ)) *
      (fderiv ℂ u (p.2 • p.1) p.1 / u (p.2 • p.1))) fun ζ hζ ↦ ?_
  rw [abs_of_pos hr] at hζ
  have hζ0 : ζ ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    exact norm_ne_zero_iff.mp (hζ ▸ hr.ne')
  have h1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.2 ^ (-(k : ℤ))) (z₀, ζ) :=
    analyticAt_snd.zpow hζ0
  have hsmul_an : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.2 • p.1) (z₀, ζ) :=
    analyticAt_snd.smul analyticAt_fst
  have h2 : AnalyticAt ℂ
      (fun p : (Fin n → ℂ) × ℂ ↦ fderiv ℂ u (p.2 • p.1) p.1) (z₀, ζ) := by
    have hsing : ∀ i : Fin n,
        (fun j : Fin n ↦ if i = j then (1 : ℂ) else 0) = Pi.single i 1 := fun i ↦ by
      ext j; simp [Pi.single_apply, eq_comm]
    have heq_sum : (fun p : (Fin n → ℂ) × ℂ ↦ fderiv ℂ u (p.2 • p.1) p.1) =
        fun p ↦ ∑ i : Fin n, p.1 i * fderiv ℂ u (p.2 • p.1) (Pi.single i 1) := by
      ext p
      conv_lhs => arg 2; rw [pi_eq_sum_univ p.1]
      simp [hsing, map_sum, map_smul, smul_eq_mul]
    rw [heq_sum]
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    refine (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt
      _).comp analyticAt_fst).mul ?_
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp
      (AnalyticAt.comp (g := fderiv ℂ u) (f := fun p : (Fin n → ℂ) × ℂ ↦ p.2 • p.1)
        (hfderiv_an _ trivial) hsmul_an)
  have h3 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ u (p.2 • p.1)) (z₀, ζ) :=
    AnalyticAt.comp (g := u) (f := fun p : (Fin n → ℂ) × ℂ ↦ p.2 • p.1)
      (hu_an _ trivial) hsmul_an
  exact h1.mul (h2.div h3 (hu_sp ζ hζ))

end SliceRootBounds

end Complex
