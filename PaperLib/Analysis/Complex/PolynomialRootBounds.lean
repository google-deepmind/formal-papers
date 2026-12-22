module

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Polynomial Root Bounds and Meromorphic-at-Infinity Rationality Criterion

This module develops quantitative root bounds for univariate and bivariate complex polynomials
together with the meromorphic-at-infinity characterization of complex rational functions:

1. **Univariate polynomial root bounds** (`Polynomial.cauchyPowerBound`):
   - The Cauchy--Fujiwara / Rahman--Schmeisser root bound
     `max_{0 ≤ i < n} (n * ‖a_i / a_n‖) ^ (1 / (n - i))` for `p : ℂ[X]` of positive degree `n`
     (`Polynomial.norm_le_cauchyPowerBound_of_isRoot`).
2. **Bivariate polynomial root bounds** (via Mathlib's `Polynomial.cauchyBound` and
   `Polynomial.IsRoot.norm_lt_cauchyBound`):
   - Uniform root bound when the base parameter `u` is bounded and the leading coefficient
     `P.leadingCoeff.eval u` is bounded away from `0`
     (`Polynomial.exists_norm_le_of_eval_map_evalRingHom_eq_zero`).
   - Pole-order growth bound `‖g z‖ ≤ C / ‖z‖ ^ m` when `‖P.leadingCoeff.eval (f z)‖ ≥ c * ‖z‖ ^ m`
     on a subset of the closed unit disk
     (`Polynomial.exists_norm_le_div_pow_of_le_norm_leadingCoeff_eval`,
     `Polynomial.exists_norm_le_div_pow_of_eval_map_evalRingHom_eq_zero`).
3. **Meromorphic-at-infinity rationality criterion**:
   - Forward rationality criterion: if `Meromorphic f` and `MeromorphicAt (fun w ↦ f w⁻¹) 0`, then
     `ValueDistribution.IsRationalFunction f`
     (`Complex.isRationalFunction_of_meromorphic_of_meromorphicAt_inv_zero`).
   - Converse and equivalence: every `evalRatFunc r` and every normal-form rational function
     satisfies `MeromorphicAt (fun w ↦ f w⁻¹) 0`
     (`ValueDistribution.meromorphicAt_evalRatFunc_inv_zero`,
     `ValueDistribution.IsRationalFunction.meromorphic`,
     `ValueDistribution.IsRationalFunction.meromorphicAt_toMeromorphicNFOn_inv_zero`,
     `ValueDistribution.IsRationalFunction.meromorphicAt_inv_zero`,
     `Complex.isRationalFunction_iff_meromorphicAt_toMeromorphicNFOn_inv_zero`,
     `Complex.isRationalFunction_iff_meromorphicAt_inv_zero`), together with a sharpness
     counterexample showing that modifying a rational function on a discrete unbounded set
     preserves `Meromorphic` and `ValueDistribution.IsRationalFunction` while destroying
     `MeromorphicAt (fun w ↦ f w⁻¹) 0`
     (`Complex.exists_meromorphic_isRationalFunction_not_meromorphicAt_inv_zero`).
   - Polynomial-growth rationality criterion on `{z | R < ‖z‖}`
     (`Complex.meromorphicAt_toMeromorphicNFOn_inv_zero_of_meromorphic_of_norm_le_zpow`,
     `Complex.meromorphicAt_inv_zero_of_meromorphicNFOn_of_norm_le_zpow`,
     `Complex.isRationalFunction_of_meromorphic_of_norm_le_zpow`,
     `Complex.isRationalFunction_of_meromorphic_of_norm_le_pow`).
   - Conjugate-inversion bounded-near-zero rationality criterion for
     `g z = starRingEnd ℂ (f (1 / starRingEnd ℂ z))`
     (`Complex.isRationalFunction_of_meromorphic_of_conj_inv_norm_le_div_pow`).
4. **Concrete witnesses and counterexamples**:
   - Exact computation `Polynomial.cauchyPowerBound_X_sq_sub_C_four` for `X ^ 2 - C 4`.
   - Non-rationality witness `Complex.not_isRationalFunction_exp`.

## Main declarations

* `Polynomial.cauchyPowerBound`, `Polynomial.cauchyPowerBound_def`,
  `Polynomial.cauchyPowerBound_nonneg`, `Polynomial.le_cauchyPowerBound`,
  `Polynomial.norm_le_cauchyPowerBound_of_isRoot`
* `Polynomial.exists_norm_le_of_eval_map_evalRingHom_eq_zero`,
  `Polynomial.exists_norm_le_div_pow_of_le_norm_leadingCoeff_eval`,
  `Polynomial.exists_norm_le_div_pow_of_eval_map_evalRingHom_eq_zero`
* `Complex.isRationalFunction_of_meromorphic_of_meromorphicAt_inv_zero`,
  `ValueDistribution.meromorphicAt_evalRatFunc_inv_zero`,
  `ValueDistribution.IsRationalFunction.meromorphic`,
  `ValueDistribution.IsRationalFunction.meromorphicAt_toMeromorphicNFOn_inv_zero`,
  `ValueDistribution.IsRationalFunction.meromorphicAt_inv_zero`,
  `Complex.isRationalFunction_iff_meromorphicAt_toMeromorphicNFOn_inv_zero`,
  `Complex.isRationalFunction_iff_meromorphicAt_inv_zero`,
  `Complex.exists_meromorphic_isRationalFunction_not_meromorphicAt_inv_zero`
* `Complex.meromorphicAt_toMeromorphicNFOn_inv_zero_of_meromorphic_of_norm_le_zpow`,
  `Complex.meromorphicAt_inv_zero_of_meromorphicNFOn_of_norm_le_zpow`,
  `Complex.isRationalFunction_of_meromorphic_of_norm_le_zpow`,
  `Complex.isRationalFunction_of_meromorphic_of_norm_le_pow`,
  `Complex.isRationalFunction_of_meromorphic_of_conj_inv_norm_le_div_pow`
* `Polynomial.cauchyPowerBound_X_sq_sub_C_four`, `Complex.not_isRationalFunction_exp`

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set Topology

/-! ### Section 1: Univariate Complex Polynomial Root Bounds -/

namespace Polynomial

section UnivariateRootBounds

/-- The Cauchy--Fujiwara / Rahman--Schmeisser root bound for a complex polynomial `p : ℂ[X]` of
positive degree `n = p.natDegree`, given by
`max_{0 ≤ i < n} (n * ‖p.coeff i / p.leadingCoeff‖) ^ (1 / (n - i))`, and `0` when
`p.natDegree = 0`. -/
noncomputable def cauchyPowerBound (p : ℂ[X]) : ℝ :=
  if hn : 0 < p.natDegree then
    Finset.sup' (Finset.range p.natDegree) (Finset.nonempty_range_iff.mpr hn.ne')
      (fun i ↦ ((p.natDegree : ℝ) * ‖p.coeff i / p.leadingCoeff‖) ^
        ((1 : ℝ) / ((p.natDegree : ℝ) - (i : ℝ))))
  else 0

/-- Definitional unfolding of `Polynomial.cauchyPowerBound`. -/
theorem cauchyPowerBound_def (p : ℂ[X]) :
    cauchyPowerBound p =
      if hn : 0 < p.natDegree then
        Finset.sup' (Finset.range p.natDegree) (Finset.nonempty_range_iff.mpr hn.ne')
          (fun i ↦ ((p.natDegree : ℝ) * ‖p.coeff i / p.leadingCoeff‖) ^
            ((1 : ℝ) / ((p.natDegree : ℝ) - (i : ℝ))))
      else 0 := by
  rfl

/-- When `p.natDegree = 0`, `cauchyPowerBound p = 0`. -/
@[simp, grind =]
theorem cauchyPowerBound_of_natDegree_eq_zero {p : ℂ[X]} (hp : p.natDegree = 0) :
    cauchyPowerBound p = 0 := by
  simp [cauchyPowerBound_def, hp]

/-- Evaluation of `cauchyPowerBound` for polynomials of positive degree. -/
theorem cauchyPowerBound_of_natDegree_pos {p : ℂ[X]} (hn : 0 < p.natDegree) :
    cauchyPowerBound p =
      Finset.sup' (Finset.range p.natDegree) (Finset.nonempty_range_iff.mpr hn.ne')
        (fun i ↦ ((p.natDegree : ℝ) * ‖p.coeff i / p.leadingCoeff‖) ^
          ((1 : ℝ) / ((p.natDegree : ℝ) - (i : ℝ)))) := by
  simp [cauchyPowerBound_def, hn]

/-- `cauchyPowerBound p` is always nonnegative. -/
theorem cauchyPowerBound_nonneg (p : ℂ[X]) : 0 ≤ cauchyPowerBound p := by
  rw [cauchyPowerBound_def]
  split_ifs with hn
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun i ↦ ((p.natDegree : ℝ) * ‖p.coeff i / p.leadingCoeff‖) ^
        ((1 : ℝ) / ((p.natDegree : ℝ) - (i : ℝ))))
      (Finset.mem_range.mpr hn))
    exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) _
  · exact le_rfl

/-- Each lower-coefficient term is bounded above by `cauchyPowerBound p`. -/
theorem le_cauchyPowerBound {p : ℂ[X]} {i : ℕ} (hi : i < p.natDegree) :
    ((p.natDegree : ℝ) * ‖p.coeff i / p.leadingCoeff‖) ^
      ((1 : ℝ) / ((p.natDegree : ℝ) - (i : ℝ))) ≤ cauchyPowerBound p := by
  have hn : 0 < p.natDegree := lt_of_le_of_lt (Nat.zero_le i) hi
  rw [cauchyPowerBound_of_natDegree_pos hn]
  exact Finset.le_sup'
    (f := fun j ↦ ((p.natDegree : ℝ) * ‖p.coeff j / p.leadingCoeff‖) ^
      ((1 : ℝ) / ((p.natDegree : ℝ) - (j : ℝ))))
    (Finset.mem_range.mpr hi)

private lemma eval_eq_leadingCoeff_mul_pow_add_sum (p : ℂ[X]) (z : ℂ) :
    p.eval z = p.leadingCoeff * z ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm, leadingCoeff]

private lemma monic_root_eq_neg_sum {p : ℂ[X]} (hn : 0 < p.natDegree) {z : ℂ}
    (hz : p.eval z = 0) :
    z ^ p.natDegree = -(∑ i ∈ Finset.range p.natDegree, (p.coeff i / p.leadingCoeff) * z ^ i) := by
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h0
    have hp0 : p = 0 := leadingCoeff_eq_zero.mp h0
    simp [hp0] at hn
  have h1 := eval_eq_leadingCoeff_mul_pow_add_sum p z
  rw [hz] at h1
  have h2 : p.leadingCoeff * (z ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, (p.coeff i / p.leadingCoeff) * z ^ i) = 0 := by
    rw [mul_add, Finset.mul_sum]
    convert h1.symm using 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hlc]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left hlc)

/-- **Cauchy--Fujiwara / Rahman--Schmeisser root bound**: every root `z : ℂ` of a complex
polynomial `p : ℂ[X]` with `0 < p.natDegree` satisfies `‖z‖ ≤ p.cauchyPowerBound`. -/
theorem norm_le_cauchyPowerBound_of_isRoot {p : ℂ[X]} (hn : 0 < p.natDegree) {z : ℂ}
    (hz : p.eval z = 0) : ‖z‖ ≤ cauchyPowerBound p := by
  by_contra hlt
  push Not at hlt
  set n : ℕ := p.natDegree
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz_pos : 0 < ‖z‖ := (cauchyPowerBound_nonneg p).trans_lt hlt
  have hterm : ∀ i ∈ Finset.range n,
      ‖(p.coeff i / p.leadingCoeff) * z ^ i‖ < (1 / (n : ℝ)) * ‖z‖ ^ n := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hsub_cast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi_lt.le
    have hdiff_real : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
      rw [← hsub_cast]; exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi_lt)
    have hle : ((n : ℝ) * ‖p.coeff i / p.leadingCoeff‖) ^ ((1 : ℝ) / ((n : ℝ) - (i : ℝ))) < ‖z‖ :=
      (le_cauchyPowerBound hi_lt).trans_lt hlt
    have hbase_nn : 0 ≤ (n : ℝ) * ‖p.coeff i / p.leadingCoeff‖ :=
      mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
    have hpow : (n : ℝ) * ‖p.coeff i / p.leadingCoeff‖ < ‖z‖ ^ (n - i) := by
      have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hle hdiff_real
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hdiff_real.ne', Real.rpow_one,
        ← hsub_cast, Real.rpow_natCast] at hrpow
      exact hrpow
    have hmul : ‖p.coeff i / p.leadingCoeff‖ * ‖z‖ ^ i < (1 / (n : ℝ)) * ‖z‖ ^ n := by
      have h1 : (n : ℝ) * (‖p.coeff i / p.leadingCoeff‖ * ‖z‖ ^ i) < ‖z‖ ^ n := by
        calc (n : ℝ) * (‖p.coeff i / p.leadingCoeff‖ * ‖z‖ ^ i)
            = ((n : ℝ) * ‖p.coeff i / p.leadingCoeff‖) * ‖z‖ ^ i := by ring
          _ < ‖z‖ ^ (n - i) * ‖z‖ ^ i :=
              mul_lt_mul_of_pos_right hpow (pow_pos hz_pos i)
          _ = ‖z‖ ^ n := by rw [← pow_add, Nat.sub_add_cancel hi_lt.le]
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn_pos, mul_comm]
      exact h1
    simpa only [norm_mul, norm_pow] using hmul
  have hsum_lt : ‖∑ i ∈ Finset.range n, (p.coeff i / p.leadingCoeff) * z ^ i‖ < ‖z‖ ^ n := by
    calc ‖∑ i ∈ Finset.range n, (p.coeff i / p.leadingCoeff) * z ^ i‖
        ≤ ∑ i ∈ Finset.range n, ‖(p.coeff i / p.leadingCoeff) * z ^ i‖ := norm_sum_le _ _
      _ < ∑ _i ∈ Finset.range n, ((1 / (n : ℝ)) * ‖z‖ ^ n) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne') hterm
      _ = ‖z‖ ^ n := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have heq : ‖z‖ ^ n = ‖∑ i ∈ Finset.range n, (p.coeff i / p.leadingCoeff) * z ^ i‖ := by
    rw [← norm_pow, monic_root_eq_neg_sum hn hz, norm_neg]
  linarith

end UnivariateRootBounds

/-! ### Section 2: Bivariate Polynomial Uniform and Pole-Order Root Bounds -/

section BivariateRootBounds

private lemma norm_eval_le_sum_coeff_mul_pow (q : ℂ[X]) {u : ℂ} {M : ℝ} (hu : ‖u‖ ≤ M) :
    ‖q.eval u‖ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * M ^ j := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu j) (norm_nonneg _)

/-- **Bivariate uniform root bound**: for any bivariate polynomial `P : ℂ[X][X]` of positive
degree, `M : ℝ`, and `c > 0`, there exists `C ≥ 0` such that whenever `‖u‖ ≤ M`,
`c ≤ ‖P.leadingCoeff.eval u‖`, and `(P.map (Polynomial.evalRingHom u)).eval v = 0`, one has
`‖v‖ ≤ C`. -/
theorem exists_norm_le_of_eval_map_evalRingHom_eq_zero (P : ℂ[X][X]) (hP : 0 < P.natDegree)
    {M c : ℝ} (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ u v : ℂ, ‖u‖ ≤ M → c ≤ ‖P.leadingCoeff.eval u‖ →
      (P.map (Polynomial.evalRingHom u)).eval v = 0 → ‖v‖ ≤ C := by
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  set n : ℕ := P.natDegree
  set B : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), ‖(P.coeff i).coeff j‖ * M' ^ j
  set K : ℝ := Finset.sup' (Finset.range n) (Finset.nonempty_range_iff.mpr hP.ne') B
  have hB_nn : ∀ i, 0 ≤ B i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hM' j)
  have hK_nn : 0 ≤ K :=
    (hB_nn 0).trans (Finset.le_sup' (f := B) (Finset.mem_range.mpr hP))
  refine ⟨1 + K / c, by positivity, fun u v hu hlc hroot ↦ ?_⟩
  have hu' : ‖u‖ ≤ M' := hu.trans (le_max_left M 0)
  set p : ℂ[X] := P.map (Polynomial.evalRingHom u)
  have hlc_ne : (Polynomial.evalRingHom u) P.leadingCoeff ≠ 0 := by
    intro h0
    have hnorm0 : ‖P.leadingCoeff.eval u‖ = 0 := by
      simpa [coe_evalRingHom] using congrArg norm h0
    linarith
  have hdeg : p.natDegree = n := natDegree_map_of_leadingCoeff_ne_zero _ hlc_ne
  have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, natDegree_zero] at hdeg; omega
  have hplc : p.leadingCoeff = P.leadingCoeff.eval u := by
    simpa [p, coe_evalRingHom] using leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_ne
  have hbound : ‖v‖ ≤ (p.cauchyBound : ℝ) := by
    simpa only [coe_nnNorm] using
      NNReal.coe_le_coe.mpr (Polynomial.IsRoot.norm_lt_cauchyBound hp_ne hroot).le
  have hcb_eq : (p.cauchyBound : ℝ) =
      (((Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) : NNReal) : ℝ) /
        ‖p.leadingCoeff‖ + 1 := by
    simp [Polynomial.cauchyBound]
  have hsup : (((Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) : NNReal) : ℝ) /
      ‖p.leadingCoeff‖ ≤ K / c := by
    rw [div_le_iff₀ (by rw [hplc]; exact lt_of_lt_of_le hc hlc)]
    have hsup_nn : (Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) ≤
        (⟨K, hK_nn⟩ : NNReal) := by
      refine Finset.sup_le fun i hi ↦ ?_
      have hi_n : i < n := hdeg ▸ Finset.mem_range.mp hi
      have hcoeff : p.coeff i = (P.coeff i).eval u := by
        simp [p, coeff_map, coe_evalRingHom]
      change ‖p.coeff i‖ ≤ K
      rw [hcoeff]
      exact (norm_eval_le_sum_coeff_mul_pow (P.coeff i) hu').trans
        (Finset.le_sup' (f := B) (Finset.mem_range.mpr hi_n))
    calc (((Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) : NNReal) : ℝ)
        ≤ K := hsup_nn
      _ = (K / c) * c := by field_simp [hc.ne']
      _ ≤ (K / c) * ‖p.leadingCoeff‖ :=
          mul_le_mul_of_nonneg_left (by rw [hplc]; exact hlc) (div_nonneg hK_nn hc.le)
  rw [hcb_eq] at hbound
  linarith

/-- **Universal bivariate pole-order root bound**: for any bivariate polynomial `P : ℂ[X][X]` of
positive degree, `M : ℝ`, `c > 0`, and `m : ℕ`, there exists `C ≥ 0` such that whenever `z ≠ 0`,
`‖z‖ ≤ 1`, `‖u‖ ≤ M`, `c * ‖z‖ ^ m ≤ ‖P.leadingCoeff.eval u‖`, and
`(P.map (Polynomial.evalRingHom u)).eval v = 0`, one has `‖v‖ ≤ C / ‖z‖ ^ m`. -/
theorem exists_norm_le_div_pow_of_le_norm_leadingCoeff_eval (P : ℂ[X][X]) (hP : 0 < P.natDegree)
    {M c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ z u v : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖u‖ ≤ M →
      c * ‖z‖ ^ m ≤ ‖P.leadingCoeff.eval u‖ →
      (P.map (Polynomial.evalRingHom u)).eval v = 0 → ‖v‖ ≤ C / ‖z‖ ^ m := by
  set M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  set n : ℕ := P.natDegree
  set B : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), ‖(P.coeff i).coeff j‖ * M' ^ j
  set K : ℝ := Finset.sup' (Finset.range n) (Finset.nonempty_range_iff.mpr hP.ne') B
  have hB_nn : ∀ i, 0 ≤ B i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hM' j)
  have hK_nn : 0 ≤ K :=
    (hB_nn 0).trans (Finset.le_sup' (f := B) (Finset.mem_range.mpr hP))
  refine ⟨1 + K / c, by positivity, fun z u v hz0 hz1 hu hlc hroot ↦ ?_⟩
  have hu' : ‖u‖ ≤ M' := hu.trans (le_max_left M 0)
  have hzm_pos : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.mpr hz0) m
  have hczm_pos : 0 < c * ‖z‖ ^ m := mul_pos hc hzm_pos
  have hlc_ne : (Polynomial.evalRingHom u) P.leadingCoeff ≠ 0 := by
    intro h0
    have hnorm0 : ‖P.leadingCoeff.eval u‖ = 0 := by
      simpa [coe_evalRingHom] using congrArg norm h0
    linarith
  set p : ℂ[X] := P.map (Polynomial.evalRingHom u)
  have hdeg : p.natDegree = n := natDegree_map_of_leadingCoeff_ne_zero _ hlc_ne
  have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, natDegree_zero] at hdeg; omega
  have hplc : p.leadingCoeff = P.leadingCoeff.eval u := by
    simpa [p, coe_evalRingHom] using leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_ne
  have hbound : ‖v‖ ≤ (p.cauchyBound : ℝ) := by
    simpa only [coe_nnNorm] using
      NNReal.coe_le_coe.mpr (Polynomial.IsRoot.norm_lt_cauchyBound hp_ne hroot).le
  have hcb_eq : (p.cauchyBound : ℝ) =
      (((Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) : NNReal) : ℝ) /
        ‖p.leadingCoeff‖ + 1 := by
    simp [Polynomial.cauchyBound]
  have hsup_le : (((Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) : NNReal) : ℝ) /
      ‖p.leadingCoeff‖ ≤ (K / c) / ‖z‖ ^ m := by
    rw [div_le_iff₀ (by rw [hplc]; exact lt_of_lt_of_le hczm_pos hlc)]
    have hsup_nn : (Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) ≤
        (⟨K, hK_nn⟩ : NNReal) := by
      refine Finset.sup_le fun i hi ↦ ?_
      have hi_n : i < n := hdeg ▸ Finset.mem_range.mp hi
      have hcoeff : p.coeff i = (P.coeff i).eval u := by
        simp [p, coeff_map, coe_evalRingHom]
      change ‖p.coeff i‖ ≤ K
      rw [hcoeff]
      exact (norm_eval_le_sum_coeff_mul_pow (P.coeff i) hu').trans
        (Finset.le_sup' (f := B) (Finset.mem_range.mpr hi_n))
    calc (((Finset.range p.natDegree).sup (fun i ↦ ‖p.coeff i‖₊) : NNReal) : ℝ)
        ≤ K := hsup_nn
      _ = ((K / c) / ‖z‖ ^ m) * (c * ‖z‖ ^ m) := by field_simp [hc.ne', hzm_pos.ne']
      _ ≤ ((K / c) / ‖z‖ ^ m) * ‖p.leadingCoeff‖ :=
          mul_le_mul_of_nonneg_left (by rw [hplc]; exact hlc)
            (div_nonneg (div_nonneg hK_nn hc.le) hzm_pos.le)
  rw [hcb_eq] at hbound
  have hone_le : (1 : ℝ) ≤ 1 / ‖z‖ ^ m :=
    (one_le_div hzm_pos).mpr (pow_le_one₀ (norm_nonneg z) hz1)
  have hadd_eq : 1 / ‖z‖ ^ m + (K / c) / ‖z‖ ^ m = (1 + K / c) / ‖z‖ ^ m :=
    (add_div 1 (K / c) (‖z‖ ^ m)).symm
  linarith

/-- **Bivariate pole-order root growth bound along functions**: for any bivariate polynomial
`P : ℂ[X][X]` of positive degree, `f, g : ℂ → ℂ`, `S : Set ℂ`, `M : ℝ`, `c > 0`, and `m : ℕ`, if
every `z ∈ S` satisfies `‖z‖ ≤ 1`, `‖f z‖ ≤ M`, `c * ‖z‖ ^ m ≤ ‖P.leadingCoeff.eval (f z)‖`, and
`(P.map (Polynomial.evalRingHom (f z))).eval (g z) = 0`, then there exists `C ≥ 0` such that
`‖g z‖ ≤ C / ‖z‖ ^ m` for every `z ∈ S` with `z ≠ 0`. -/
theorem exists_norm_le_div_pow_of_eval_map_evalRingHom_eq_zero (P : ℂ[X][X]) (hP : 0 < P.natDegree)
    {f g : ℂ → ℂ} {S : Set ℂ} {M c : ℝ} {m : ℕ} (hc : 0 < c)
    (hS_norm : ∀ z ∈ S, ‖z‖ ≤ 1)
    (hS_f : ∀ z ∈ S, ‖f z‖ ≤ M)
    (hS_lc : ∀ z ∈ S, c * ‖z‖ ^ m ≤ ‖P.leadingCoeff.eval (f z)‖)
    (hS_root : ∀ z ∈ S, (P.map (Polynomial.evalRingHom (f z))).eval (g z) = 0) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ S, z ≠ 0 → ‖g z‖ ≤ C / ‖z‖ ^ m := by
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_norm_le_div_pow_of_le_norm_leadingCoeff_eval P hP (M := M) hc m
  exact ⟨C, hC_nn, fun z hzS hz0 ↦
    hC z (f z) (g z) hz0 (hS_norm z hzS) (hS_f z hzS) (hS_lc z hzS) (hS_root z hzS)⟩

end BivariateRootBounds

end Polynomial

/-! ### Section 3: Meromorphic-at-Infinity Rationality Criterion -/

section MeromorphicRationality

private lemma eventually_cobounded_gt_norm (R : ℝ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, R < ‖z‖ := by
  have hmem : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ Bornology.cobounded ℂ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem trivial
  filter_upwards [hmem] with z hz
  simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz

private lemma finite_poles_of_meromorphic_of_meromorphicAt_inv_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0) :
    {z : ℂ | meromorphicOrderAt f z < 0}.Finite := by
  obtain ⟨r, hr_pos, hr_an⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
    hinf.eventually_analyticAt
  have hsub : {z : ℂ | meromorphicOrderAt f z < 0} ⊆ Metric.closedBall (0 : ℂ) r⁻¹ := by
    intro z hz
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr_pos) hnot
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hinv_mem : z⁻¹ ∈ Metric.ball (0 : ℂ) r ∧ z⁻¹ ≠ 0 := by
      refine ⟨?_, inv_ne_zero hz_ne⟩
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hr_pos hz_pos).mp hnot
    have han_inv : AnalyticAt ℂ (fun w ↦ f w⁻¹) z⁻¹ := hr_an hinv_mem
    have han_comp : AnalyticAt ℂ (fun u ↦ f (u⁻¹)⁻¹) z :=
      han_inv.comp (analyticAt_id.inv hz_ne)
    have han_f : AnalyticAt ℂ f z := han_comp.congr (Eventually.of_forall fun u ↦ by simp)
    exact (not_lt_of_ge han_f.meromorphicOrderAt_nonneg) hz
  have hdiscrete : {z : ℂ | meromorphicOrderAt f z < 0} ⊆
      (MeromorphicOn.divisor f univ).support := by
    intro z hz
    change MeromorphicOn.divisor f univ z ≠ 0
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ z)]
    have hne_top : meromorphicOrderAt f z ≠ (⊤ : WithTop ℤ) := hz.ne_top
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hk_neg : k < 0 := WithTop.coe_lt_coe.mp (hk ▸ hz)
    rw [← hk, WithTop.untop₀_coe]
    exact hk_neg.ne
  have hfin_ball : ((MeromorphicOn.divisor f univ).support ∩
      Metric.closedBall (0 : ℂ) r⁻¹).Finite := by
    have hfin_cl := hf.meromorphicOn.divisor_support_finite_of_subset
      (isCompact_closedBall (0 : ℂ) r⁻¹) (subset_refl _)
    exact hfin_cl.subset fun z hz ↦ by
      change MeromorphicOn.divisor f (Metric.closedBall 0 r⁻¹) z ≠ 0
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz.2]
      simpa [MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ z)] using hz.1
  exact hfin_ball.subset fun z hz ↦ ⟨hdiscrete hz, hsub hz⟩

private lemma clear_poles_analyticOnNhd {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : {z : ℂ | meromorphicOrderAt f z < 0}.Finite) :
    ∃ q : ℂ[X], q ≠ 0 ∧ AnalyticOnNhd ℂ (toMeromorphicNFOn (fun z ↦ q.eval z * f z) univ) univ := by
  classical
  set S : Finset ℂ := hfin.toFinset
  set mult : ℂ → ℕ := fun a ↦ (-(MeromorphicOn.divisor f univ a)).toNat
  set q : ℂ[X] := ∏ a ∈ S, (X - C a) ^ mult a
  have hq_ne : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a)
  set h : ℂ → ℂ := fun z ↦ q.eval z * f z
  have hh_mer : Meromorphic h :=
    fun z ↦ (q.differentiable.analyticAt z).meromorphicAt.fun_mul (hf z)
  have hq_eval : ∀ z, q.eval z = ∏ a ∈ S, (z - a) ^ mult a := fun z ↦ by
    simp [q, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  have hh_order_nonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z := by
    intro z
    have hmul_h : meromorphicOrderAt h z =
        meromorphicOrderAt (fun w ↦ q.eval w) z + meromorphicOrderAt f z :=
      meromorphicOrderAt_mul (q.differentiable.analyticAt z).meromorphicAt (hf z)
    rw [hmul_h]
    by_cases hz : z ∈ S
    · have hqz : (mult z : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ q.eval w) z := by
        have hfact : (fun w ↦ q.eval w) = fun w ↦ (w - z) ^ mult z *
            ∏ a ∈ S.erase z, (w - a) ^ mult a := funext fun w ↦ by
          rw [hq_eval, ← Finset.mul_prod_erase S (fun a ↦ (w - a) ^ mult a) hz]
        rw [hfact]
        have han1 : AnalyticAt ℂ (fun w ↦ (w - z) ^ mult z) z :=
          (analyticAt_id.sub analyticAt_const).pow _
        have han2 : AnalyticAt ℂ (fun w ↦ ∏ a ∈ S.erase z, (w - a) ^ mult a) z :=
          Finset.analyticAt_fun_prod (S.erase z) fun a _ ↦
            (analyticAt_id.sub analyticAt_const).pow _
        have hmul_ord : meromorphicOrderAt
            (fun w ↦ (w - z) ^ mult z * ∏ a ∈ S.erase z, (w - a) ^ mult a) z =
            meromorphicOrderAt (fun w ↦ (w - z) ^ mult z) z +
            meromorphicOrderAt (fun w ↦ ∏ a ∈ S.erase z, (w - a) ^ mult a) z :=
          meromorphicOrderAt_mul han1.meromorphicAt han2.meromorphicAt
        have hpow_ord : meromorphicOrderAt (fun w ↦ (w - z) ^ mult z) z = (mult z : WithTop ℤ) := by
          rw [show (mult z : WithTop ℤ) = (((mult z : ℕ) : ℤ) : WithTop ℤ) from rfl,
            meromorphicOrderAt_eq_int_iff han1.meromorphicAt]
          exact ⟨fun _ ↦ (1 : ℂ), analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by
            simp⟩
        rw [hmul_ord, hpow_ord]
        exact le_add_of_nonneg_right han2.meromorphicOrderAt_nonneg
      have hfz_neg : meromorphicOrderAt f z < 0 := (hfin.mem_toFinset).mp hz
      have hne_top : meromorphicOrderAt f z ≠ (⊤ : WithTop ℤ) := hfz_neg.ne_top
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hk_neg : k < 0 := WithTop.coe_lt_coe.mp (hk ▸ hfz_neg)
      have hmult_eq : (mult z : ℤ) = -k := by
        simp only [mult, MeromorphicOn.divisor_apply hf.meromorphicOn (mem_univ z), ← hk,
          WithTop.untop₀_coe]
        omega
      rw [← hk]
      have hsum_nn : (0 : WithTop ℤ) ≤ (mult z : WithTop ℤ) + (k : WithTop ℤ) := by
        rw [show (mult z : WithTop ℤ) = ((mult z : ℤ) : WithTop ℤ) from rfl, hmult_eq,
          ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
      exact hsum_nn.trans (add_le_add_left hqz _)
    · have hfz_nn : 0 ≤ meromorphicOrderAt f z := by
        by_contra hlt
        push Not at hlt
        exact hz ((hfin.mem_toFinset).mpr hlt)
      exact add_nonneg (q.differentiable.analyticAt z).meromorphicOrderAt_nonneg hfz_nn
  refine ⟨q, hq_ne, ?_⟩
  have hH_nf : MeromorphicNFOn (toMeromorphicNFOn h univ) univ :=
    meromorphicNFOn_toMeromorphicNFOn h univ
  rw [← hH_nf.divisor_nonneg_iff_analyticOnNhd]
  intro z
  rw [MeromorphicOn.divisor_apply hH_nf.meromorphicOn (mem_univ z),
    meromorphicOrderAt_congr
      (hh_mer.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z))]
  exact WithTop.untop₀_nonneg.mpr (hh_order_nonneg z)

private lemma isBigO_toMeromorphicNFOn_mul_of_meromorphicAt_inv_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0) (q : ℂ[X]) :
    ∃ m : ℕ, toMeromorphicNFOn (fun z ↦ q.eval z * f z) univ =O[Bornology.cobounded ℂ]
      (fun z : ℂ ↦ z ^ (q.natDegree + m)) := by
  set h : ℂ → ℂ := fun z ↦ q.eval z * f z
  have hh_mer : Meromorphic h :=
    fun z ↦ (q.differentiable.analyticAt z).meromorphicAt.fun_mul (hf z)
  have hinf_ev_an := hinf.eventually_analyticAt
  obtain ⟨m, hm_an⟩ := hinf
  refine ⟨m, ?_⟩
  have hcont : ContinuousAt (fun w : ℂ ↦ w ^ m * f w⁻¹) 0 := by
    simpa [sub_zero, smul_eq_mul] using hm_an.continuousAt
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  obtain ⟨Cq, hCq⟩ := q.isBigO_cobounded_pow_natDegree.bound
  set Cq' : ℝ := max Cq 0
  have hH_eq_h_cob : ∀ᶠ z in Bornology.cobounded ℂ, toMeromorphicNFOn h univ z = h z := by
    obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
      hinf_ev_an
    filter_upwards [eventually_cobounded_gt_norm r₁⁻¹] with z hz
    have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr₁_pos) hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hinv_mem : z⁻¹ ∈ Metric.ball (0 : ℂ) r₁ ∧ z⁻¹ ≠ 0 := by
      refine ⟨?_, inv_ne_zero hz_ne⟩
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hr₁_pos hz_pos).mp hz
    have han_f : AnalyticAt ℂ f z :=
      ((hr₁_an hinv_mem).comp (analyticAt_id.inv hz_ne)).congr
        (Eventually.of_forall fun u ↦ by simp)
    have han_h : AnalyticAt ℂ h z := (q.differentiable.analyticAt z).mul han_f
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hh_mer.meromorphicOn (mem_univ z),
      toMeromorphicNFAt_eq_self.mpr han_h.meromorphicNFAt]
  refine Asymptotics.IsBigO.of_bound (Cq' * (‖(0 : ℂ) ^ m * f 0⁻¹‖ + 1)) ?_
  have hcob_q : ∀ᶠ z in Bornology.cobounded ℂ, ‖q.eval z‖ ≤ Cq' * ‖z ^ q.natDegree‖ :=
    hCq.mono fun z hz ↦ hz.trans (mul_le_mul_of_nonneg_right (le_max_left Cq 0) (norm_nonneg _))
  have hcob_inv : ∀ᶠ z in Bornology.cobounded ℂ, ‖z⁻¹‖ < δ ∧ z ≠ 0 := by
    filter_upwards [eventually_cobounded_gt_norm δ⁻¹] with z hz
    have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hδ_pos) hz
    refine ⟨?_, norm_pos_iff.mp hz_pos⟩
    rw [norm_inv]
    exact (inv_lt_comm₀ hδ_pos hz_pos).mp hz
  filter_upwards [hH_eq_h_cob, hcob_q, hcob_inv] with z hHz hqz ⟨hinv_lt, hz0⟩
  have hf_bd : ‖(z⁻¹) ^ m * f z‖ ≤ ‖(0 : ℂ) ^ m * f 0⁻¹‖ + 1 := by
    have hdist : dist ((z⁻¹) ^ m * f (z⁻¹)⁻¹) ((0 : ℂ) ^ m * f 0⁻¹) < 1 :=
      hδ_bd (by simpa [dist_zero_right] using hinv_lt)
    rw [inv_inv, dist_eq_norm] at hdist
    have := norm_sub_norm_le ((z⁻¹) ^ m * f z) ((0 : ℂ) ^ m * f 0⁻¹)
    linarith
  have hfz_bd : ‖f z‖ ≤ (‖(0 : ℂ) ^ m * f 0⁻¹‖ + 1) * ‖z ^ m‖ := by
    have hmul : ‖f z‖ = ‖(z⁻¹) ^ m * f z‖ * ‖z ^ m‖ := by
      rw [← norm_mul, show (z⁻¹) ^ m * f z * z ^ m = f z * (z⁻¹ * z) ^ m by
        rw [mul_pow]; ring, inv_mul_cancel₀ hz0, one_pow, mul_one]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hf_bd (norm_nonneg _)
  rw [hHz]
  calc ‖h z‖ = ‖q.eval z‖ * ‖f z‖ := norm_mul _ _
    _ ≤ (Cq' * ‖z ^ q.natDegree‖) * ((‖(0 : ℂ) ^ m * f 0⁻¹‖ + 1) * ‖z ^ m‖) :=
        mul_le_mul hqz hfz_bd (norm_nonneg _) (mul_nonneg (le_max_right Cq 0) (norm_nonneg _))
    _ = Cq' * (‖(0 : ℂ) ^ m * f 0⁻¹‖ + 1) * (‖z ^ q.natDegree‖ * ‖z ^ m‖) := by ring
    _ = Cq' * (‖(0 : ℂ) ^ m * f 0⁻¹‖ + 1) * ‖z ^ (q.natDegree + m)‖ := by
        rw [← norm_mul, ← pow_add]

/-- **Meromorphic-at-infinity rationality criterion**: if `f : ℂ → ℂ` is meromorphic on `ℂ` and
`w ↦ f w⁻¹` is meromorphic at `0`, then `f` is a complex rational function in the sense of
`ValueDistribution.IsRationalFunction`. -/
theorem Complex.isRationalFunction_of_meromorphic_of_meromorphicAt_inv_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) (hinf : MeromorphicAt (fun w ↦ f w⁻¹) 0) :
    ValueDistribution.IsRationalFunction f := by
  obtain ⟨q, hq_ne, hH_an⟩ := clear_poles_analyticOnNhd hf
    (finite_poles_of_meromorphic_of_meromorphicAt_inv_zero hf hinf)
  set h : ℂ → ℂ := fun z ↦ q.eval z * f z
  have hh_mer : Meromorphic h :=
    fun z ↦ (q.differentiable.analyticAt z).meromorphicAt.fun_mul (hf z)
  have hH_diff : Differentiable ℂ (toMeromorphicNFOn h univ) :=
    fun z ↦ (hH_an z (mem_univ z)).differentiableAt
  obtain ⟨m, hH_bigO⟩ := isBigO_toMeromorphicNFOn_mul_of_meromorphicAt_inv_zero hf hinf q
  obtain ⟨p, _, hp_eq⟩ := hH_diff.exists_eq_polynomial_eval_of_isBigO_pow hH_bigO
  set r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  rw [ValueDistribution.isRationalFunction_def]
  refine ⟨r, ?_⟩
  have hH_eq_cod : toMeromorphicNFOn h univ =ᶠ[codiscrete ℂ] h :=
    (toMeromorphicNFOn_eqOn_codiscrete hh_mer.meromorphicOn).symm
  have hq_cod : ∀ᶠ z : ℂ in codiscrete ℂ, q.eval z ≠ 0 := by
    refine mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦ ?_
    have hfin_q : {w : ℂ | q.eval w = 0}.Finite :=
      q.roots.toFinset.finite_toSet.subset fun w hw ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq_ne]; exact hw
    have hopen : IsOpen ({w : ℂ | q.eval w = 0} \ {z})ᶜ :=
      (hfin_q.subset sdiff_subset).isClosed.isOpen_compl
    exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun hx ↦ hx.2 rfl))
      fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩
  filter_upwards [hH_eq_cod, ValueDistribution.evalRatFunc_eq_div_eventuallyEq hq_ne rfl, hq_cod]
    with z hHz hrz hqz
  have hpe : p.eval z = q.eval z * f z := by
    have := congr_fun hp_eq z
    simpa [h] using this.symm.trans hHz
  rw [hrz, hpe, mul_div_cancel_left₀ _ hqz]

private lemma meromorphicAt_poly_eval_inv_zero (p : ℂ[X]) :
    MeromorphicAt (fun w : ℂ ↦ p.eval w⁻¹) 0 := by
  set n : ℕ := p.natDegree
  set q : ℂ[X] := ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * X ^ (n - i)
  have hmer_q : MeromorphicAt (fun w : ℂ ↦ w ^ (-(n : ℤ)) * q.eval w) 0 :=
    ((MeromorphicAt.id 0).fun_zpow (-(n : ℤ))).fun_mul
      (q.differentiable.analyticAt 0).meromorphicAt
  refine hmer_q.congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  have hq_eval : q.eval w = ∑ i ∈ Finset.range (n + 1), p.coeff i * w ^ (n - i) := by
    change (evalRingHom w) q = _
    simp [q, map_sum]
  rw [zpow_neg, zpow_natCast, hq_eval, Finset.mul_sum, eval_eq_sum_range,
    show p.natDegree = n from rfl]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (w ^ n)⁻¹ * w ^ (n - i) = (w⁻¹) ^ i := by
    rw [inv_pow]
    have h1 : w ^ n = w ^ (n - i) * w ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [h1, mul_inv, mul_comm ((w ^ (n - i))⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw0),
      mul_one]
  calc (w ^ n)⁻¹ * (p.coeff i * w ^ (n - i))
      = p.coeff i * ((w ^ n)⁻¹ * w ^ (n - i)) := by ring
    _ = p.coeff i * (w⁻¹) ^ i := by rw [hpow]

/-- Every canonical rational function evaluation `ValueDistribution.evalRatFunc r` is meromorphic
at infinity, i.e., `w ↦ ValueDistribution.evalRatFunc r w⁻¹` is meromorphic at `0`. -/
theorem ValueDistribution.meromorphicAt_evalRatFunc_inv_zero (r : RatFunc ℂ) :
    MeromorphicAt (fun w ↦ ValueDistribution.evalRatFunc r w⁻¹) 0 := by
  rw [show (fun w ↦ ValueDistribution.evalRatFunc r w⁻¹) =
      fun w ↦ r.num.eval w⁻¹ / r.denom.eval w⁻¹ from
    funext fun w ↦ ValueDistribution.evalRatFunc_def r w⁻¹]
  exact (meromorphicAt_poly_eval_inv_zero r.num).fun_div (meromorphicAt_poly_eval_inv_zero r.denom)

/-- Every function satisfying `ValueDistribution.IsRationalFunction` is meromorphic on `ℂ`. -/
theorem ValueDistribution.IsRationalFunction.meromorphic {f : ℂ → ℂ}
    (hf : ValueDistribution.IsRationalFunction f) : Meromorphic f := by
  obtain ⟨r, hr⟩ := ValueDistribution.isRationalFunction_def f |>.mp hf
  intro z
  have hnhds : f =ᶠ[𝓝[≠] z] ValueDistribution.evalRatFunc r :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hr z
  exact (ValueDistribution.meromorphic_evalRatFunc r z).congr hnhds.symm

/-- Every function satisfying `ValueDistribution.IsRationalFunction` has normal form meromorphic at
infinity, i.e., `w ↦ toMeromorphicNFOn f univ w⁻¹` is meromorphic at `0`. -/
theorem ValueDistribution.IsRationalFunction.meromorphicAt_toMeromorphicNFOn_inv_zero {f : ℂ → ℂ}
    (hf : ValueDistribution.IsRationalFunction f) :
    MeromorphicAt (fun w ↦ toMeromorphicNFOn f univ w⁻¹) 0 := by
  have hf_mer : Meromorphic f := hf.meromorphic
  obtain ⟨r, hr⟩ := (ValueDistribution.isRationalFunction_def f).mp hf
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hfin_roots : {z : ℂ | r.denom.eval z = 0}.Finite :=
    r.denom.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hden_ne]; exact hz
  obtain ⟨R, hR⟩ := hfin_roots.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine (ValueDistribution.meromorphicAt_evalRatFunc_inv_zero r).congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR'_pos)),
    self_mem_nhdsWithin] with w hw hw0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwinv_gt : R' < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hR'_pos hw_pos).mpr (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hden_winv : r.denom.eval w⁻¹ ≠ 0 := fun h0 ↦ by
    have hmem : w⁻¹ ∈ closedBall (0 : ℂ) R := hR h0
    rw [mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R 1]
  have han_r : AnalyticAt ℂ (ValueDistribution.evalRatFunc r) w⁻¹ := by
    rw [show ValueDistribution.evalRatFunc r = fun z ↦ r.num.eval z / r.denom.eval z from
      funext (ValueDistribution.evalRatFunc_def r)]
    exact (r.num.differentiable.analyticAt w⁻¹).div
      (r.denom.differentiable.analyticAt w⁻¹) hden_winv
  have hnhds_eq : f =ᶠ[𝓝[≠] w⁻¹] ValueDistribution.evalRatFunc r :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hr w⁻¹
  have hnf_eq : toMeromorphicNFAt f w⁻¹ w⁻¹ =
      toMeromorphicNFAt (ValueDistribution.evalRatFunc r) w⁻¹ w⁻¹ :=
    (toMeromorphicNFAt_eventuallyEq_nhds_congr hnhds_eq).self_of_nhds
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf_mer.meromorphicOn (mem_univ w⁻¹), hnf_eq,
    toMeromorphicNFAt_eq_self.mpr han_r.meromorphicNFAt]

/-- If `f` is in meromorphic normal form on `ℂ` and satisfies
`ValueDistribution.IsRationalFunction`, then `w ↦ f w⁻¹` is meromorphic at `0`. -/
theorem ValueDistribution.IsRationalFunction.meromorphicAt_inv_zero {f : ℂ → ℂ}
    (hf : ValueDistribution.IsRationalFunction f) (hnf : MeromorphicNFOn f univ) :
    MeromorphicAt (fun w ↦ f w⁻¹) 0 := by
  refine hf.meromorphicAt_toMeromorphicNFOn_inv_zero.congr ?_
  filter_upwards with w
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hnf.meromorphicOn (mem_univ w⁻¹),
    toMeromorphicNFAt_eq_self.mpr (hnf (mem_univ w⁻¹))]

/-- A meromorphic function `f : ℂ → ℂ` is rational if and only if its normal form is meromorphic at
infinity (`w ↦ toMeromorphicNFOn f univ w⁻¹` is meromorphic at `0`). -/
theorem Complex.isRationalFunction_iff_meromorphicAt_toMeromorphicNFOn_inv_zero {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    ValueDistribution.IsRationalFunction f ↔
      MeromorphicAt (fun w ↦ toMeromorphicNFOn f univ w⁻¹) 0 := by
  constructor
  · exact ValueDistribution.IsRationalFunction.meromorphicAt_toMeromorphicNFOn_inv_zero
  · intro hinf
    have hnf_mer : Meromorphic (toMeromorphicNFOn f univ) :=
      fun z ↦ (meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)).meromorphicAt
    obtain ⟨r, hr⟩ := (ValueDistribution.isRationalFunction_def _).mp
      (Complex.isRationalFunction_of_meromorphic_of_meromorphicAt_inv_zero hnf_mer hinf)
    rw [ValueDistribution.isRationalFunction_def]
    refine ⟨r, ?_⟩
    have hcod : f =ᶠ[codiscrete ℂ] toMeromorphicNFOn f univ :=
      toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
    exact hcod.trans hr

/-- A function `f : ℂ → ℂ` in meromorphic normal form on `ℂ` is rational if and only if
`w ↦ f w⁻¹` is meromorphic at `0`. -/
theorem Complex.isRationalFunction_iff_meromorphicAt_inv_zero {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f univ) :
    ValueDistribution.IsRationalFunction f ↔ MeromorphicAt (fun w ↦ f w⁻¹) 0 :=
  ⟨fun hr ↦ hr.meromorphicAt_inv_zero hf,
    Complex.isRationalFunction_of_meromorphic_of_meromorphicAt_inv_zero
      (fun z ↦ (hf (mem_univ z)).meromorphicAt)⟩

/-- Sharpness counterexample: the normal-form hypothesis in
`ValueDistribution.IsRationalFunction.meromorphicAt_inv_zero` cannot be dropped, because modifying
the zero function to `1` on `ℕ ⊆ ℂ` yields a meromorphic function satisfying
`ValueDistribution.IsRationalFunction` whose inversion at `0` fails to be meromorphic. -/
theorem Complex.exists_meromorphic_isRationalFunction_not_meromorphicAt_inv_zero :
    ∃ f : ℂ → ℂ, Meromorphic f ∧ ValueDistribution.IsRationalFunction f ∧
      ¬ MeromorphicAt (fun w ↦ f w⁻¹) 0 := by
  classical
  let S : Set ℂ := range ((↑) : ℕ → ℂ)
  let f : ℂ → ℂ := S.indicator 1
  have hS_iso : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
    intro z
    have hfin : (S ∩ Metric.closedBall z 1).Finite := by
      have hsub : S ∩ Metric.closedBall z 1 ⊆ ((↑) : ℕ → ℂ) '' Set.Iic (Nat.ceil (‖z‖ + 1)) := by
        rintro _ ⟨⟨n, rfl⟩, hmem⟩
        refine ⟨n, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have hn_le : (n : ℝ) ≤ ‖z‖ + 1 := by
          have htri := norm_sub_norm_le ((n : ℂ)) z
          rw [Complex.norm_natCast] at htri
          linarith
        exact Nat.le_ceil _ |>.trans'
          (Nat.cast_le.mp (by exact_mod_cast hn_le.trans (Nat.le_ceil _)))
      exact ((Set.finite_Iic (Nat.ceil (‖z‖ + 1))).image _).subset hsub
    have hopen : IsOpen ((S ∩ Metric.closedBall z 1) \ {z})ᶜ :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl
    have hmem_nhds : Metric.ball z 1 ∩ ((S ∩ Metric.closedBall z 1) \ {z})ᶜ ∈ 𝓝 z :=
      inter_mem (ball_mem_nhds z zero_lt_one) (hopen.mem_nhds fun hx ↦ hx.2 rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem_nhds, self_mem_nhdsWithin]
      with w ⟨hw_ball, hw_compl⟩ hne hwS
    exact hw_compl ⟨⟨hwS, Metric.ball_subset_closedBall hw_ball⟩, hne⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z
    refine (MeromorphicAt.const (0 : ℂ) z).congr ?_
    filter_upwards [hS_iso z] with w hw
    simp [f, Set.indicator_of_notMem hw]
  · rw [ValueDistribution.isRationalFunction_def]
    refine ⟨0, ?_⟩
    exact mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦ by
      filter_upwards [hS_iso z] with w hw
      simp [f, Set.indicator_of_notMem hw]
  · intro hmer
    obtain ⟨r, hr_pos, hr_an⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
      hmer.eventually_analyticAt
    obtain ⟨n, hn⟩ := exists_nat_gt (max r⁻¹ 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hn_pos).ne'
    let w₀ : ℂ := ((n : ℂ))⁻¹
    have hw₀_ne : w₀ ≠ 0 := inv_ne_zero hn_ne
    have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_natCast]
      exact (inv_lt_comm₀ hr_pos hn_pos).mp ((le_max_left _ _).trans_lt hn)
    have hcont : ContinuousAt (fun w : ℂ ↦ f w⁻¹) w₀ := (hr_an ⟨hw₀_ball, hw₀_ne⟩).continuousAt
    have hval : f w₀⁻¹ = 1 := by
      have hmem : w₀⁻¹ ∈ S := ⟨n, by simp [w₀]⟩
      exact Set.indicator_of_mem hmem 1
    have hnear : ∀ᶠ w in 𝓝[≠] w₀, f w⁻¹ = 0 := by
      have hmap : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[≠] w₀) (𝓝[≠] (n : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuousAt_inv₀ hw₀_ne).tendsto.mono_left nhdsWithin_le_nhds).trans
          (by rw [inv_inv]), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        intro hEq
        exact hw (by simpa [w₀] using congrArg Inv.inv hEq)
      filter_upwards [hmap.eventually (hS_iso (n : ℂ))] with w hw
      exact Set.indicator_of_notMem hw 1
    have htend0 : Tendsto (fun w : ℂ ↦ f w⁻¹) (𝓝[≠] w₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (hnear.mono fun _ h ↦ h.symm)
    have htend1 : Tendsto (fun w : ℂ ↦ f w⁻¹) (𝓝[≠] w₀) (𝓝 1) := by
      simpa [hval] using hcont.continuousWithinAt.tendsto
    exact zero_ne_one (tendsto_nhds_unique htend0 htend1)

/-- **Polynomial-growth meromorphy at infinity (normal-form version)**: if `f : ℂ → ℂ` is
meromorphic on `ℂ` and satisfies `‖f z‖ ≤ C * ‖z‖ ^ k` (`k : ℤ`) at all analytic points with
`R < ‖z‖`, then `w ↦ toMeromorphicNFOn f univ w⁻¹` is meromorphic at `0`. -/
theorem Complex.meromorphicAt_toMeromorphicNFOn_inv_zero_of_meromorphic_of_norm_le_zpow
    {f : ℂ → ℂ} (hf : Meromorphic f) {R C : ℝ} {k : ℤ}
    (hbd : ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ f z → ‖f z‖ ≤ C * ‖z‖ ^ k) :
    MeromorphicAt (fun w ↦ toMeromorphicNFOn f univ w⁻¹) 0 := by
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  set C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hbd' : ∀ z : ℂ, R' < ‖z‖ → AnalyticAt ℂ f z → ‖f z‖ ≤ C' * ‖z‖ ^ k := fun z hz han ↦
    (hbd z ((le_max_left R 1).trans_lt hz) han).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (zpow_nonneg (norm_nonneg z) k))
  set F : ℂ → ℂ := toMeromorphicNFOn f univ
  have hF_nf : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hno_pole : ∀ z₀ : ℂ, R' < ‖z₀‖ → 0 ≤ meromorphicOrderAt f z₀ := by
    intro z₀ hz₀
    by_contra hneg
    push Not at hneg
    have htend : Tendsto (fun z ↦ ‖f z‖) (𝓝[≠] z₀) atTop :=
      tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)
    have hopen : IsOpen {z : ℂ | R' < ‖z‖ ∧ ‖z‖ < ‖z₀‖ + 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hz₀_mem : z₀ ∈ {z : ℂ | R' < ‖z‖ ∧ ‖z‖ < ‖z₀‖ + 1} := ⟨hz₀, lt_add_one _⟩
    set B : ℝ := C' * max (R' ^ k) ((‖z₀‖ + 1) ^ k)
    have hev_le : ∀ᶠ z in 𝓝[≠] z₀, ‖f z‖ ≤ B := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz₀_mem),
        (hf z₀).eventually_analyticAt] with z ⟨hzR', hz_hi⟩ han
      have hzk_le : ‖z‖ ^ k ≤ max (R' ^ k) ((‖z₀‖ + 1) ^ k) := by
        cases k with
        | ofNat m =>
          exact (pow_le_pow_left₀ (norm_nonneg z) hz_hi.le m).trans (le_max_right _ _)
        | negSucc m =>
          simp only [zpow_negSucc]
          exact (inv_anti₀ (pow_pos hR'_pos (m + 1))
            (pow_le_pow_left₀ hR'_pos.le hzR'.le (m + 1))).trans (le_max_left _ _)
      exact (hbd' z hzR' han).trans (mul_le_mul_of_nonneg_left hzk_le hC'_nn)
    obtain ⟨z, hle, hgt⟩ := (hev_le.and (htend.eventually (eventually_gt_atTop B))).exists
    linarith
  have hF_an : ∀ z₀ : ℂ, R' < ‖z₀‖ → AnalyticAt ℂ F z₀ := fun z₀ hz₀ ↦ by
    have hord : 0 ≤ meromorphicOrderAt F z₀ := by
      rw [meromorphicOrderAt_congr (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
        (mem_univ z₀))]
      exact hno_pole z₀ hz₀
    exact (hF_nf (mem_univ z₀)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  have hF_bd : ∀ z₀ : ℂ, R' < ‖z₀‖ → ‖F z₀‖ ≤ C' * ‖z₀‖ ^ k := fun z₀ hz₀ ↦ by
    have hz₀_ne : ‖z₀‖ ≠ 0 := (hR'_pos.trans hz₀).ne'
    have hcont1 : ContinuousAt (fun z ↦ ‖F z‖) z₀ := (hF_an z₀ hz₀).continuousAt.norm
    have hcont2 : ContinuousAt (fun z : ℂ ↦ C' * ‖z‖ ^ k) z₀ :=
      continuousAt_const.mul (continuous_norm.continuousAt.zpow₀ k (Or.inl hz₀_ne))
    have hev : ∀ᶠ z in 𝓝[≠] z₀, ‖F z‖ ≤ C' * ‖z‖ ^ k := by
      filter_upwards [hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z₀),
        mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hz₀),
        (hf z₀).eventually_analyticAt] with z hFz hzR' han
      change ‖toMeromorphicNFOn f univ z‖ ≤ C' * ‖z‖ ^ k
      rw [hFz]
      exact hbd' z hzR' han
    exact le_of_tendsto_of_tendsto hcont1.continuousWithinAt.tendsto
      hcont2.continuousWithinAt.tendsto hev
  set N : ℕ := k.toNat
  have hk_le_N : k ≤ (N : ℤ) := Int.self_le_toNat k
  set r : ℝ := min R'⁻¹ 1
  have hr_pos : 0 < r := lt_min (inv_pos.mpr hR'_pos) zero_lt_one
  set G : ℂ → ℂ := fun w ↦ w ^ N * F w⁻¹
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r \ {0}) := by
    intro w ⟨hw_ball, hw0⟩
    have hw_ne : w ≠ 0 := hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_lt_r : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hw_lt_inv : ‖w‖ < R'⁻¹ := lt_of_lt_of_le hw_lt_r (min_le_left _ _)
    have hwinv_gt : R' < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ hR'_pos hw_pos).mpr hw_lt_inv
    have han_G : AnalyticAt ℂ G w :=
      (analyticAt_id.pow N).mul ((hF_an w⁻¹ hwinv_gt).comp (analyticAt_id.inv hw_ne))
    exact han_G.differentiableAt.differentiableWithinAt
  have hG_bdd : BddAbove (norm ∘ G '' (Metric.ball (0 : ℂ) r \ {0})) := by
    refine ⟨C', ?_⟩
    rintro _ ⟨w, ⟨hw_ball, hw0⟩, rfl⟩
    have hw_ne : w ≠ 0 := hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_lt_r : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hw_lt_inv : ‖w‖ < R'⁻¹ := lt_of_lt_of_le hw_lt_r (min_le_left _ _)
    have hw_le_one : ‖w‖ ≤ 1 := (lt_of_lt_of_le hw_lt_r (min_le_right _ _)).le
    have hwinv_gt : R' < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ hR'_pos hw_pos).mpr hw_lt_inv
    have hpow_le : ‖w‖ ^ N * ‖w⁻¹‖ ^ k ≤ 1 := by
      have h1 : ‖w‖ ^ N * ‖w⁻¹‖ ^ k = ‖w‖ ^ ((N : ℤ) - k) := by
        rw [norm_inv, inv_zpow', ← zpow_natCast, ← zpow_add₀ hw_pos.ne', sub_eq_add_neg]
      rw [h1]
      have hsub_nn : 0 ≤ (N : ℤ) - k := sub_nonneg.mpr hk_le_N
      lift (N : ℤ) - k to ℕ using hsub_nn with d hd
      rw [zpow_natCast]
      exact pow_le_one₀ hw_pos.le hw_le_one
    change ‖w ^ N * F w⁻¹‖ ≤ C'
    calc ‖w ^ N * F w⁻¹‖ = ‖w‖ ^ N * ‖F w⁻¹‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖w‖ ^ N * (C' * ‖w⁻¹‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hF_bd w⁻¹ hwinv_gt) (pow_nonneg hw_pos.le N)
      _ = C' * (‖w‖ ^ N * ‖w⁻¹‖ ^ k) := by ring
      _ ≤ C' * 1 := mul_le_mul_of_nonneg_left hpow_le hC'_nn
      _ = C' := mul_one C'
  have hG_upd : DifferentiableOn ℂ (Function.update G 0 (limUnder (𝓝[≠] 0) G))
      (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hr_pos) hG_diff hG_bdd
  have hG_an : AnalyticAt ℂ (Function.update G 0 (limUnder (𝓝[≠] 0) G)) 0 :=
    hG_upd.analyticAt (ball_mem_nhds 0 hr_pos)
  have hmer_inv : MeromorphicAt
      (fun w : ℂ ↦ w ^ (-(N : ℤ)) * Function.update G 0 (limUnder (𝓝[≠] 0) G) w) 0 :=
    ((MeromorphicAt.id 0).fun_zpow (-(N : ℤ))).fun_mul hG_an.meromorphicAt
  refine hmer_inv.congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  rw [Function.update_of_ne hw0, show G w = w ^ N * F w⁻¹ from rfl, zpow_neg, zpow_natCast,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hw0), one_mul]

/-- **Polynomial-growth meromorphy at infinity (normal-form functions)**: if `f : ℂ → ℂ` is in
meromorphic normal form on `ℂ` and satisfies `‖f z‖ ≤ C * ‖z‖ ^ k` (`k : ℤ`) at all analytic points
with `R < ‖z‖`, then `w ↦ f w⁻¹` is meromorphic at `0`. -/
theorem Complex.meromorphicAt_inv_zero_of_meromorphicNFOn_of_norm_le_zpow
    {f : ℂ → ℂ} (hf : MeromorphicNFOn f univ) {R C : ℝ} {k : ℤ}
    (hbd : ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ f z → ‖f z‖ ≤ C * ‖z‖ ^ k) :
    MeromorphicAt (fun w ↦ f w⁻¹) 0 := by
  have hmer : Meromorphic f := fun z ↦ (hf (mem_univ z)).meromorphicAt
  refine (Complex.meromorphicAt_toMeromorphicNFOn_inv_zero_of_meromorphic_of_norm_le_zpow
    hmer hbd).congr ?_
  filter_upwards with w
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (mem_univ w⁻¹),
    toMeromorphicNFAt_eq_self.mpr (hf (mem_univ w⁻¹))]

/-- **Polynomial-growth rationality criterion (integer exponent)**: if `f : ℂ → ℂ` is meromorphic
on `ℂ` and satisfies `‖f z‖ ≤ C * ‖z‖ ^ k` (`k : ℤ`) at all analytic points with `R < ‖z‖`, then
`f` is a complex rational function. -/
theorem Complex.isRationalFunction_of_meromorphic_of_norm_le_zpow {f : ℂ → ℂ} (hf : Meromorphic f)
    {R C : ℝ} {k : ℤ}
    (hbd : ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ f z → ‖f z‖ ≤ C * ‖z‖ ^ k) :
    ValueDistribution.IsRationalFunction f :=
  (Complex.isRationalFunction_iff_meromorphicAt_toMeromorphicNFOn_inv_zero hf).mpr
    (Complex.meromorphicAt_toMeromorphicNFOn_inv_zero_of_meromorphic_of_norm_le_zpow hf hbd)

/-- **Polynomial-growth rationality criterion (natural-number exponent)**: if `f : ℂ → ℂ` is
meromorphic on `ℂ` and satisfies `‖f z‖ ≤ C * ‖z‖ ^ m` (`m : ℕ`) at all analytic points with
`R < ‖z‖`, then `f` is a complex rational function. -/
theorem Complex.isRationalFunction_of_meromorphic_of_norm_le_pow {f : ℂ → ℂ} (hf : Meromorphic f)
    {R C : ℝ} {m : ℕ}
    (hbd : ∀ z : ℂ, R < ‖z‖ → AnalyticAt ℂ f z → ‖f z‖ ≤ C * ‖z‖ ^ m) :
    ValueDistribution.IsRationalFunction f :=
  Complex.isRationalFunction_of_meromorphic_of_norm_le_zpow hf (k := (m : ℤ)) fun z hz han ↦ by
    simpa [zpow_natCast] using hbd z hz han

private lemma analyticAt_conj_comp_conj {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ z) := by
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.mp hf.eventually_analyticAt
  set V : Set ℂ := starRingEnd ℂ ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage Complex.continuous_conj
  have hdiff : DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) V := by
    intro w hw
    have hd : HasDerivAt f (deriv f (starRingEnd ℂ w)) (starRingEnd ℂ w) :=
      (hU_sub hw).differentiableAt.hasDerivAt
    have hconj : HasDerivAt (fun u ↦ starRingEnd ℂ (f (starRingEnd ℂ u)))
        (starRingEnd ℂ (deriv f (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
      have hcomp : Tendsto
          (fun u : ℂ ↦ starRingEnd ℂ (slope f (starRingEnd ℂ w) (starRingEnd ℂ u)))
          (𝓝[≠] w) (𝓝 (starRingEnd ℂ (deriv f (starRingEnd ℂ w)))) := by
        refine (Complex.continuous_conj.tendsto _).comp (hd.comp ?_)
        refine tendsto_nhdsWithin_iff.mpr
          ⟨(Complex.continuous_conj.tendsto w).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
        simpa [ne_eq, (starRingEnd ℂ).injective.eq_iff] using hu
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
      simp [slope_def_field, map_div₀, map_sub]
    exact hconj.differentiableAt.differentiableWithinAt
  have hmemV : starRingEnd ℂ z ∈ V := by simpa [V] using hzU
  exact hdiff.analyticAt (hV_open.mem_nhds hmemV)

/-- **Conjugate-inversion rationality criterion**: if `f : ℂ → ℂ` is meromorphic on `ℂ` and its
conjugate inversion `g z = starRingEnd ℂ (f (1 / starRingEnd ℂ z))` satisfies
`‖g z‖ ≤ C / ‖z‖ ^ m` at all analytic points `z ∈ Metric.ball 0 r \ {0}` (for some `r > 0`,
`C : ℝ`, `m : ℕ`), then `f` is a complex rational function. -/
theorem Complex.isRationalFunction_of_meromorphic_of_conj_inv_norm_le_div_pow {f : ℂ → ℂ}
    (hf : Meromorphic f) {r C : ℝ} {m : ℕ} (hr : 0 < r)
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0},
      AnalyticAt ℂ (fun w ↦ starRingEnd ℂ (f (1 / starRingEnd ℂ w))) z →
      ‖starRingEnd ℂ (f (1 / starRingEnd ℂ z))‖ ≤ C / ‖z‖ ^ m) :
    ValueDistribution.IsRationalFunction f := by
  refine Complex.isRationalFunction_of_meromorphic_of_norm_le_pow hf (R := r⁻¹) (C := C) (m := m)
    fun z hz han ↦ ?_
  have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr) hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  set w : ℂ := (starRingEnd ℂ z)⁻¹
  have hw_ne : w ≠ 0 := inv_ne_zero ((map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr
    hz_ne)
  have hw_norm : ‖w‖ = ‖z‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
  have hw_ball : w ∈ Metric.ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, hw_ne⟩
    rw [Metric.mem_ball, dist_zero_right, hw_norm]
    exact (inv_lt_comm₀ hr hz_pos).mp hz
  have han_g : AnalyticAt ℂ (fun u ↦ starRingEnd ℂ (f (1 / starRingEnd ℂ u))) w := by
    have hH : AnalyticAt ℂ (fun v ↦ starRingEnd ℂ (f (starRingEnd ℂ v))) w⁻¹ := by
      simpa [w, inv_inv] using analyticAt_conj_comp_conj han
    have hcomp : AnalyticAt ℂ (fun u ↦ starRingEnd ℂ (f (starRingEnd ℂ u⁻¹))) w :=
      hH.comp (analyticAt_id.inv hw_ne)
    exact hcomp.congr (Eventually.of_forall fun u ↦ by simp [one_div])
  have hgw := hbd w hw_ball han_g
  have hval : ‖starRingEnd ℂ (f (1 / starRingEnd ℂ w))‖ = ‖f z‖ := by
    rw [Complex.norm_conj]
    congr 1
    simp [w]
  have hrhs : C / ‖w‖ ^ m = C * ‖z‖ ^ m := by
    rw [hw_norm, inv_pow, div_inv_eq_mul]
  rwa [hval, hrhs] at hgw

end MeromorphicRationality

/-! ### Section 4: Concrete Witnesses and Counterexamples -/

section Witnesses

private lemma X_sq_sub_C_four_coeffs :
    let p : ℂ[X] := (X : ℂ[X]) ^ 2 - C 4
    p.natDegree = 2 ∧ p.leadingCoeff = 1 ∧ p.coeff 0 = -4 ∧ p.coeff 1 = 0 := by
  set p : ℂ[X] := (X : ℂ[X]) ^ 2 - C 4
  have hdeg : p.natDegree = 2 := by
    have h1 : ((X : ℂ[X]) ^ 2).natDegree = 2 := natDegree_X_pow 2
    have h2 : (C (4 : ℂ)).natDegree < ((X : ℂ[X]) ^ 2).natDegree := by
      rw [natDegree_C, h1]; norm_num
    rw [show p = (X : ℂ[X]) ^ 2 - C 4 from rfl, natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [leadingCoeff, hdeg]; simp [p, coeff_X_pow]
  · simp [p, coeff_X_pow]
  · simp [p, coeff_X_pow]

/-- Concrete evaluation of `Polynomial.cauchyPowerBound` on `X ^ 2 - C 4`: the power bound equals
`Real.sqrt 8` (strictly tighter than Mathlib's `Polynomial.cauchyBound` value `5`). -/
theorem Polynomial.cauchyPowerBound_X_sq_sub_C_four :
    Polynomial.cauchyPowerBound ((X : ℂ[X]) ^ 2 - C 4) = Real.sqrt 8 := by
  set p : ℂ[X] := (X : ℂ[X]) ^ 2 - C 4
  obtain ⟨hdeg, hlc, hc0, hc1⟩ := X_sq_sub_C_four_coeffs
  have hdeg_p : p.natDegree = 2 := hdeg
  rw [Polynomial.cauchyPowerBound_of_natDegree_pos (by omega : 0 < p.natDegree)]
  have hrange : Finset.range p.natDegree = ({0, 1} : Finset ℕ) := by rw [hdeg_p]; decide
  simp_rw [hrange]
  rw [Finset.sup'_insert (Finset.singleton_nonempty 1), Finset.sup'_singleton]
  rw [hdeg_p, hlc, hc0, hc1]
  have hsqrt_nn : (0 : ℝ) ≤ (8 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  rw [Real.sqrt_eq_rpow]
  norm_num [hsqrt_nn]

private lemma not_meromorphicAt_exp_inv_zero :
    ¬ MeromorphicAt (fun w : ℂ ↦ Complex.exp w⁻¹) 0 := by
  rintro ⟨m, hm⟩
  have hcont : ContinuousAt (fun w : ℂ ↦ w ^ m * Complex.exp w⁻¹) 0 := by
    simpa [sub_zero, smul_eq_mul] using hm.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set B : ℝ := ‖(0 : ℂ) ^ m * Complex.exp 0⁻¹‖ + 1
  have htend : Tendsto (fun x : ℝ ↦ Real.exp x / x ^ m) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop m
  obtain ⟨x, hx_gt, hx_large⟩ :=
    ((htend.eventually (eventually_gt_atTop B)).and
      (eventually_gt_atTop (max δ⁻¹ 1))).exists
  have hx_pos : 0 < x := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right δ⁻¹ 1)) hx_large
  have hdist : dist ((x : ℂ)⁻¹) 0 < δ := by
    rw [dist_zero_right, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (inv_lt_comm₀ hδ_pos hx_pos).mp ((le_max_left δ⁻¹ 1).trans_lt hx_large)
  have hbd : ‖((x : ℂ)⁻¹) ^ m * Complex.exp (((x : ℂ)⁻¹)⁻¹)‖ ≤ B := by
    have h1 := hδ hdist
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (((x : ℂ)⁻¹) ^ m * Complex.exp (((x : ℂ)⁻¹)⁻¹))
      ((0 : ℂ) ^ m * Complex.exp 0⁻¹)
    change ‖((x : ℂ)⁻¹) ^ m * Complex.exp (((x : ℂ)⁻¹)⁻¹)‖ ≤ ‖(0 : ℂ) ^ m * Complex.exp 0⁻¹‖ + 1
    linarith
  have heq : ‖((x : ℂ)⁻¹) ^ m * Complex.exp (((x : ℂ)⁻¹)⁻¹)‖ = Real.exp x / x ^ m := by
    rw [inv_inv, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      Complex.norm_exp, Complex.ofReal_re, inv_pow, inv_mul_eq_div]
  linarith

/-- Non-rationality witness: `Complex.exp` is not a complex rational function. -/
theorem Complex.not_isRationalFunction_exp :
    ¬ ValueDistribution.IsRationalFunction Complex.exp := fun hrat ↦
  not_meromorphicAt_exp_inv_zero <|
    hrat.meromorphicAt_inv_zero
      (AnalyticOnNhd.meromorphicNFOn fun z _ ↦ Complex.differentiable_exp.analyticAt z)

end Witnesses
