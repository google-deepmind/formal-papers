/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Calculus.LogDerivUniformlyOn

/-!
# Logarithmic Derivatives of Canonical Products and Order-One Hadamard Factorizations

This module develops termwise second logarithmic differentiation for infinite products of
holomorphic functions, and applies `TauCeti`'s locally uniform logarithmic-derivative convergence
to arbitrary-genus canonical products `PaperLib.Complex.divisorCanonicalProduct p D` and entire
functions of growth order at most `1` (including arbitrary zero multiplicity at the origin).

## Main declarations

* `Complex.hasSum_deriv_logDeriv_tprod`: termwise second logarithmic differentiation of locally
  uniformly convergent holomorphic infinite products.
* `Complex.hasSum_logDeriv_divisorCanonicalProduct`,
  `Complex.logDeriv_divisorCanonicalProduct_eq_tsum`,
  `Complex.hasSum_logDeriv_divisorCanonicalProduct_one`,
  `Complex.logDeriv_divisorCanonicalProduct_one_eq_tsum`,
  `Complex.hasSum_deriv_logDeriv_divisorCanonicalProduct_one`,
  `Complex.deriv_logDeriv_divisorCanonicalProduct_one_eq_neg_tsum`:
  first and second logarithmic-derivative partial-fraction expansions for canonical products.
* `Complex.exists_logDeriv_hasSum_of_orderLE_one`,
  `Complex.hasSum_deriv_logDeriv_of_orderLE_one`:
  partial-fraction expansions for `logDeriv f` and `deriv (logDeriv f)` of any nonzero entire
  function `f : ℂ → ℂ` satisfying `TauCeti.OrderLE f 1` (with arbitrary origin multiplicity).

## References

* Vincent Nguyen, *Some series equivalent to the extended Riemann hypothesis for Dedekind zeta
  functions*, arXiv:2509.21518 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open PaperLib.Complex
open scoped BigOperators

namespace Complex

/-! ### 1. Termwise second logarithmic differentiation of holomorphic infinite products -/

/-- For a locally uniformly convergent product `∏' i, f i z` of holomorphic functions on an open
set `U` whose factors and limit `g` are nowhere-vanishing on `U`, the logarithmic derivative
`logDeriv g` may be differentiated termwise on `U`:
`HasSum (fun i ↦ deriv (logDeriv (f i)) s) (deriv (logDeriv g) s)` for every `s ∈ U`. -/
theorem hasSum_deriv_logDeriv_tprod {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hprod : HasProdLocallyUniformlyOn f g U)
    (hf_diff : ∀ i : ι, DifferentiableOn ℂ (f i) U)
    (hf_ne : ∀ i : ι, ∀ z ∈ U, f i z ≠ 0) (hg_ne : ∀ z ∈ U, g z ≠ 0)
    {s : ℂ} (hs : s ∈ U) :
    HasSum (fun i : ι ↦ deriv (logDeriv (f i)) s) (deriv (logDeriv g) s) := by
  have hloc := hprod.hasSumLocallyUniformlyOn_logDeriv hU hf_diff subset_rfl hf_ne hg_ne
  have hlog_diff_term (i : ι) : DifferentiableOn ℂ (logDeriv (f i)) U := fun z hz ↦ by
    have hfi_an : AnalyticAt ℂ (f i) z := (hf_diff i).analyticOnNhd hU z hz
    have hdi_diff : DifferentiableAt ℂ (deriv (f i)) z := hfi_an.deriv.differentiableAt
    exact (hdi_diff.div hfi_an.differentiableAt (hf_ne i z hz)).differentiableWithinAt
  have hsum_diff (F : Finset ι) :
      DifferentiableOn ℂ (fun z ↦ ∑ i ∈ F, logDeriv (f i) z) U :=
    DifferentiableOn.fun_sum fun i _ ↦ hlog_diff_term i
  have hderiv_tend := (hloc.deriv (Eventually.of_forall hsum_diff) hU).tendsto_at hs
  refine hderiv_tend.congr fun F ↦ ?_
  dsimp only [Function.comp_apply]
  exact deriv_fun_sum fun i _ ↦ (hlog_diff_term i s hs).differentiableAt (hU.mem_nhds hs)

/-! ### 2. Logarithmic derivatives of canonical products -/

private theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct_nonZeroLocus {p : ℕ}
    {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ)))) :
    HasProdLocallyUniformlyOn
      (fun (ρ : Function.support D) (z : ℂ) ↦
        weierstrassFactor p (z / (ρ : ℂ)) ^ D ρ)
      (divisorCanonicalProduct p D) {z : ℂ | divisorCanonicalProduct p D z ≠ 0} := by
  have hP_cont : Continuous (divisorCanonicalProduct p D) :=
    (differentiable_divisorCanonicalProduct hD hsum).continuous
  have hU_open : IsOpen {z : ℂ | divisorCanonicalProduct p D z ≠ 0} :=
    isOpen_ne.preimage hP_cont
  rw [HasProdLocallyUniformlyOn, tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  set R : ℝ := ‖z_max‖ + 1
  have hKR : K ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (hz_max hz) (lt_add_one _)
  exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    (hasProdLocallyUniformlyOn_divisorCanonicalProduct hD hsum R) K hKR hK)

private theorem logDeriv_divisorTerm {p : ℕ} {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (ρ : Function.support D) {z : ℂ} (hz : z ≠ (ρ : ℂ)) :
    logDeriv (fun w : ℂ ↦ weierstrassFactor p (w / (ρ : ℂ)) ^ D ρ) z =
      (D ρ : ℂ) * (z ^ p / ((ρ : ℂ) ^ p * (z - (ρ : ℂ)))) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := hD.ne_zero_of_mem_support ρ.property
  have hdiv1 : z / (ρ : ℂ) ≠ 1 := fun h1 ↦ hz ((div_eq_one_iff_eq hρ0).mp h1)
  have hdiff :
      DifferentiableAt ℂ (fun w : ℂ ↦ weierstrassFactor p (w / (ρ : ℂ))) z :=
    ((Complex.differentiable_weierstrassFactor p).comp
      (differentiable_id.div_const (ρ : ℂ))) z
  rw [logDeriv_fun_pow hdiff,
    logDeriv_fun_comp (f := weierstrassFactor p) (g := fun w : ℂ ↦ w / (ρ : ℂ))
      (Complex.differentiable_weierstrassFactor p _)
      (differentiableAt_id.div_const (ρ : ℂ)),
    Complex.logDeriv_weierstrassFactor p (z / (ρ : ℂ)),
    show deriv (fun w : ℂ ↦ w / (ρ : ℂ)) z = (ρ : ℂ)⁻¹ by simp [div_eq_mul_inv]]
  have hzρ : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have h1zρ : 1 - z / (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hdiv1.symm
  rw [div_pow]
  field_simp [hρ0, hzρ, h1zρ]
  ring

private theorem logDeriv_divisorTerm_one {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (ρ : Function.support D) {z : ℂ} (hz : z ≠ (ρ : ℂ)) :
    logDeriv (fun w : ℂ ↦ weierstrassFactor 1 (w / (ρ : ℂ)) ^ D ρ) z =
      (D ρ : ℂ) * ((z - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹) := by
  rw [logDeriv_divisorTerm hD ρ hz, pow_one, pow_one]
  have hρ0 : (ρ : ℂ) ≠ 0 := hD.ne_zero_of_mem_support ρ.property
  have hzρ : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  congr 1
  field_simp [hρ0, hzρ]
  ring

private theorem summable_divisor_two_of_neg_two {D : ℂ → ℕ}
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) :
    Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((1 : ℕ) + 1 : ℝ))) := by
  convert hsum using 2
  norm_num

/-- **Logarithmic derivative of a genus-`p` canonical product** away from its zeros:
`HasSum (fun ρ ↦ D ρ * (s ^ p / (ρ ^ p * (s - ρ)))) (logDeriv (divisorCanonicalProduct p D) s)`. -/
theorem hasSum_logDeriv_divisorCanonicalProduct {p : ℕ} {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))))
    {s : ℂ} (hs : D s = 0) :
    HasSum (fun ρ : Function.support D ↦ (D ρ : ℂ) * (s ^ p / ((ρ : ℂ) ^ p * (s - (ρ : ℂ)))))
      (logDeriv (divisorCanonicalProduct p D) s) := by
  have hP_cont : Continuous (divisorCanonicalProduct p D) :=
    (differentiable_divisorCanonicalProduct hD hsum).continuous
  have hU_open : IsOpen {z : ℂ | divisorCanonicalProduct p D z ≠ 0} :=
    isOpen_ne.preimage hP_cont
  have hs_ne : divisorCanonicalProduct p D s ≠ 0 :=
    (divisorCanonicalProduct_eq_zero_iff hD hsum).not.mpr (not_not.mpr hs)
  have hf_diff : ∀ ρ : Function.support D,
      DifferentiableOn ℂ (fun z ↦ weierstrassFactor p (z / (ρ : ℂ)) ^ D ρ)
        {z : ℂ | divisorCanonicalProduct p D z ≠ 0} := fun ρ ↦
    (((Complex.differentiable_weierstrassFactor p).comp
      (differentiable_id.div_const (ρ : ℂ))).pow (D ρ)).differentiableOn
  have hf_ne : ∀ ρ : Function.support D,
      weierstrassFactor p (s / (ρ : ℂ)) ^ D ρ ≠ 0 := fun ρ ↦ by
    have hne_s : s ≠ (ρ : ℂ) := fun heq ↦ ρ.property (heq ▸ hs)
    have hρ0 : (ρ : ℂ) ≠ 0 := hD.ne_zero_of_mem_support ρ.property
    exact pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff p).not.mpr fun h1 ↦
      hne_s ((div_eq_one_iff_eq hρ0).mp h1))
  have hpt := (hasProdLocallyUniformlyOn_divisorCanonicalProduct_nonZeroLocus hD hsum)
    |>.hasSum_logDeriv hU_open hf_diff hs_ne hf_ne hs_ne
  refine hpt.congr_fun fun ρ ↦ ?_
  have hne_s : s ≠ (ρ : ℂ) := fun heq ↦ ρ.property (heq ▸ hs)
  exact (logDeriv_divisorTerm hD ρ hne_s).symm

/-- `tsum` form of `Complex.hasSum_logDeriv_divisorCanonicalProduct`. -/
theorem logDeriv_divisorCanonicalProduct_eq_tsum {p : ℕ} {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(p + 1 : ℝ))))
    {s : ℂ} (hs : D s = 0) :
    logDeriv (divisorCanonicalProduct p D) s =
      ∑' ρ : Function.support D, (D ρ : ℂ) * (s ^ p / ((ρ : ℂ) ^ p * (s - (ρ : ℂ)))) :=
  (hasSum_logDeriv_divisorCanonicalProduct hD hsum hs).tsum_eq.symm

/-- **Logarithmic derivative of a genus-`1` canonical product** away from its zeros:
`HasSum (fun ρ ↦ D ρ * ((s - ρ)⁻¹ + ρ⁻¹)) (logDeriv (divisorCanonicalProduct 1 D) s)`. -/
theorem hasSum_logDeriv_divisorCanonicalProduct_one {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    {s : ℂ} (hs : D s = 0) :
    HasSum (fun ρ : Function.support D ↦ (D ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
      (logDeriv (divisorCanonicalProduct 1 D) s) := by
  have hsum' := summable_divisor_two_of_neg_two hsum
  refine (hasSum_logDeriv_divisorCanonicalProduct (p := 1) hD hsum' hs).congr_fun fun ρ ↦ ?_
  have hne_s : s ≠ (ρ : ℂ) := fun heq ↦ ρ.property (heq ▸ hs)
  have hρ0 : (ρ : ℂ) ≠ 0 := hD.ne_zero_of_mem_support ρ.property
  have hsρ : s - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hne_s
  rw [pow_one, pow_one]
  congr 1
  field_simp [hρ0, hsρ]
  ring

/-- `tsum` form of `Complex.hasSum_logDeriv_divisorCanonicalProduct_one`. -/
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    {s : ℂ} (hs : D s = 0) :
    logDeriv (divisorCanonicalProduct 1 D) s =
      ∑' ρ : Function.support D, (D ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹) :=
  (hasSum_logDeriv_divisorCanonicalProduct_one hD hsum hs).tsum_eq.symm

/-- **Second logarithmic derivative of a genus-`1` canonical product** away from its zeros:
`HasSum (fun ρ ↦ -(D ρ : ℂ) / (s - ρ) ^ 2) (deriv (logDeriv (divisorCanonicalProduct 1 D)) s)`. -/
theorem hasSum_deriv_logDeriv_divisorCanonicalProduct_one {D : ℂ → ℕ} (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    {s : ℂ} (hs : D s = 0) :
    HasSum (fun ρ : Function.support D ↦ -(D ρ : ℂ) / (s - (ρ : ℂ)) ^ 2)
      (deriv (logDeriv (divisorCanonicalProduct 1 D)) s) := by
  have hsum' := summable_divisor_two_of_neg_two hsum
  have hP_cont : Continuous (divisorCanonicalProduct 1 D) :=
    (differentiable_divisorCanonicalProduct hD hsum').continuous
  have hU_open : IsOpen {z : ℂ | divisorCanonicalProduct 1 D z ≠ 0} :=
    isOpen_ne.preimage hP_cont
  have hs_ne : divisorCanonicalProduct 1 D s ≠ 0 :=
    (divisorCanonicalProduct_eq_zero_iff hD hsum').not.mpr (not_not.mpr hs)
  have hf_diff : ∀ ρ : Function.support D,
      DifferentiableOn ℂ (fun z ↦ weierstrassFactor 1 (z / (ρ : ℂ)) ^ D ρ)
        {z : ℂ | divisorCanonicalProduct 1 D z ≠ 0} := fun ρ ↦
    (((Complex.differentiable_weierstrassFactor 1).comp
      (differentiable_id.div_const (ρ : ℂ))).pow (D ρ)).differentiableOn
  have hf_ne : ∀ ρ : Function.support D, ∀ z ∈ {z : ℂ | divisorCanonicalProduct 1 D z ≠ 0},
      weierstrassFactor 1 (z / (ρ : ℂ)) ^ D ρ ≠ 0 := fun ρ z hz ↦ by
    have hDz : D z = 0 := not_not.mp ((divisorCanonicalProduct_eq_zero_iff hD hsum').not.mp hz)
    have hne_z : z ≠ (ρ : ℂ) := fun heq ↦ ρ.property (heq ▸ hDz)
    have hρ0 : (ρ : ℂ) ≠ 0 := hD.ne_zero_of_mem_support ρ.property
    exact pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun h1 ↦
      hne_z ((div_eq_one_iff_eq hρ0).mp h1))
  have hder := hasSum_deriv_logDeriv_tprod hU_open
    (hasProdLocallyUniformlyOn_divisorCanonicalProduct_nonZeroLocus hD hsum')
    hf_diff hf_ne (fun _ hz ↦ hz) hs_ne
  refine hder.congr_fun fun ρ ↦ ?_
  have hne_s : s ≠ (ρ : ℂ) := fun heq ↦ ρ.property (heq ▸ hs)
  have hev : logDeriv (fun w : ℂ ↦ weierstrassFactor 1 (w / (ρ : ℂ)) ^ D ρ) =ᶠ[𝓝 s]
      fun w : ℂ ↦ (D ρ : ℂ) * ((w - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hne_s] with w hw
    exact logDeriv_divisorTerm_one hD ρ hw
  rw [hev.deriv_eq]
  have hsub : HasDerivAt (fun w : ℂ ↦ w - (ρ : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (ρ : ℂ)
  have hinv : HasDerivAt (fun w : ℂ ↦ (w - (ρ : ℂ))⁻¹) (-(1 : ℂ) / (s - (ρ : ℂ)) ^ 2) s :=
    hsub.inv (sub_ne_zero.mpr hne_s)
  have hfull : HasDerivAt (fun w : ℂ ↦ (D ρ : ℂ) * ((w - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
      ((D ρ : ℂ) * (-(1 : ℂ) / (s - (ρ : ℂ)) ^ 2)) s :=
    (hinv.add_const (ρ : ℂ)⁻¹).const_mul (D ρ : ℂ)
  rw [hfull.deriv]
  ring

/-- `tsum` form of `Complex.hasSum_deriv_logDeriv_divisorCanonicalProduct_one`. -/
theorem deriv_logDeriv_divisorCanonicalProduct_one_eq_neg_tsum {D : ℂ → ℕ}
    (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    {s : ℂ} (hs : D s = 0) :
    deriv (logDeriv (divisorCanonicalProduct 1 D)) s =
      - ∑' ρ : Function.support D, (D ρ : ℂ) / (s - (ρ : ℂ)) ^ 2 := by
  rw [(hasSum_deriv_logDeriv_divisorCanonicalProduct_one hD hsum hs).tsum_eq.symm, ← tsum_neg]
  exact tsum_congr fun ρ ↦ by ring

/-! ### 3. Logarithmic derivatives of order-one entire functions -/

private theorem polynomial_eval_eq_affine {P : Polynomial ℂ} (hP : P.natDegree ≤ 1) (z : ℂ) :
    P.eval z = P.coeff 0 + P.coeff 1 * z := by
  have hPeq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]
  conv_lhs => rw [hPeq]
  simp

private theorem logDeriv_pow_mul_cexp_affine {m : ℕ} {A B : ℂ} {D : ℂ → ℕ}
    (hD : IsCanonicalDivisor D)
    (hsum : Summable (fun ρ : Function.support D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    {s : ℂ} (hm0 : m ≠ 0 → s ≠ 0) (hsD : D s = 0) :
    logDeriv (fun z : ℂ ↦ z ^ m * Complex.exp (A + B * z) * divisorCanonicalProduct 1 D z) s =
      (m : ℂ) * s⁻¹ + B + logDeriv (divisorCanonicalProduct 1 D) s := by
  have hsum' := summable_divisor_two_of_neg_two hsum
  have hP_diff : Differentiable ℂ (divisorCanonicalProduct 1 D) :=
    differentiable_divisorCanonicalProduct hD hsum'
  have hP_ne : divisorCanonicalProduct 1 D s ≠ 0 :=
    (divisorCanonicalProduct_eq_zero_iff hD hsum').not.mpr (not_not.mpr hsD)
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (A + B * z)) := by fun_prop
  have hexp_deriv : logDeriv (fun z : ℂ ↦ Complex.exp (A + B * z)) s = B := by
    have hlin : HasDerivAt (fun z : ℂ ↦ A + B * z) B s := by
      simpa using ((hasDerivAt_id s).const_mul B).const_add A
    rw [logDeriv_apply, hlin.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  by_cases hm : m = 0
  · subst hm
    have hfun : (fun z : ℂ ↦ z ^ 0 * Complex.exp (A + B * z) * divisorCanonicalProduct 1 D z) =
        fun z ↦ Complex.exp (A + B * z) * divisorCanonicalProduct 1 D z := by
      ext z; simp
    rw [hfun, logDeriv_fun_mul (f := fun z ↦ Complex.exp (A + B * z))
      (g := divisorCanonicalProduct 1 D) s (Complex.exp_ne_zero _) hP_ne
      (hexp_diff s) (hP_diff s), hexp_deriv]
    simp
  · have hs0 : s ≠ 0 := hm0 hm
    have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ z ^ m) := differentiable_id.pow m
    rw [logDeriv_fun_mul (f := fun z ↦ z ^ m * Complex.exp (A + B * z))
        (g := divisorCanonicalProduct 1 D) s
        (mul_ne_zero (pow_ne_zero m hs0) (Complex.exp_ne_zero _))
        hP_ne ((hpow_diff s).mul (hexp_diff s)) (hP_diff s),
      logDeriv_fun_mul (f := fun z ↦ z ^ m) (g := fun z ↦ Complex.exp (A + B * z)) s
        (pow_ne_zero m hs0) (Complex.exp_ne_zero _) (hpow_diff s) (hexp_diff s),
      logDeriv_pow, div_eq_mul_inv, hexp_deriv]

private theorem ne_zero_of_analyticOrderNatAt_ne_zero {f : ℂ → ℂ} {P : Polynomial ℂ} {s : ℂ}
    (hfac : ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * Complex.exp (P.eval z) *
      canonicalProduct 1 f z)
    (hs : f s ≠ 0) (hm : analyticOrderNatAt f 0 ≠ 0) : s ≠ 0 := by
  intro h0
  subst h0
  exact hs (by rw [hfac 0, zero_pow hm, zero_mul, zero_mul])

/-- **First logarithmic-derivative partial-fraction formula** for any nonzero entire function `f`
of growth order at most `1`: there exists `B : ℂ` such that for all `s` with `f s ≠ 0`,
`HasSum (fun ρ ↦ m(ρ) * ((s - ρ)⁻¹ + ρ⁻¹)) (logDeriv f s - m(0) * s⁻¹ - B)`. -/
theorem exists_logDeriv_hasSum_of_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) :
    ∃ B : ℂ, ∀ s : ℂ, f s ≠ 0 →
      HasSum (fun ρ : Function.support (nonzeroZeroDivisor f) ↦
          (nonzeroZeroDivisor f ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (ρ : ℂ)⁻¹))
        (logDeriv f s - (analyticOrderNatAt f 0 : ℂ) * s⁻¹ - B) := by
  obtain ⟨P, hP_deg, hfac⟩ := exists_hadamard_factorization_of_orderLE zero_le_one hf hne ho
  rw [Nat.floor_one] at hP_deg hfac
  have hD : IsCanonicalDivisor (nonzeroZeroDivisor f) := isCanonicalDivisor_nonzeroZeroDivisor f
  have hsum : Summable (fun ρ : Function.support (nonzeroZeroDivisor f) ↦
      (nonzeroZeroDivisor f ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) :=
    summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho one_lt_two
  refine ⟨P.coeff 1, fun s hs ↦ ?_⟩
  have hf_eq : f = fun z : ℂ ↦ z ^ analyticOrderNatAt f 0 *
      Complex.exp (P.coeff 0 + P.coeff 1 * z) *
      divisorCanonicalProduct 1 (nonzeroZeroDivisor f) z := by
    ext z
    rw [hfac z, canonicalProduct_def, polynomial_eval_eq_affine hP_deg z]
  have hsD : nonzeroZeroDivisor f s = 0 := by
    by_contra hneD
    exact hs ((mem_support_nonzeroZeroDivisor_iff hf hne).mp (Function.mem_support.mpr hneD)).2
  have hld : logDeriv f s = (analyticOrderNatAt f 0 : ℂ) * s⁻¹ + P.coeff 1 +
      logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f)) s := by
    conv_lhs => rw [hf_eq]
    exact logDeriv_pow_mul_cexp_affine hD hsum
      (ne_zero_of_analyticOrderNatAt_ne_zero hfac hs) hsD
  rw [show logDeriv f s - (analyticOrderNatAt f 0 : ℂ) * s⁻¹ - P.coeff 1 =
      logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f)) s by linear_combination hld]
  exact hasSum_logDeriv_divisorCanonicalProduct_one hD hsum hsD

/-- **Second logarithmic-derivative partial-fraction formula** for any nonzero entire function `f`
of growth order at most `1`: for every `s` with `f s ≠ 0`,
`HasSum (fun ρ ↦ -m(ρ) / (s - ρ) ^ 2) (deriv (logDeriv f) s + m(0) / s ^ 2)`. -/
theorem hasSum_deriv_logDeriv_of_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1) {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun ρ : Function.support (nonzeroZeroDivisor f) ↦
        -(nonzeroZeroDivisor f ρ : ℂ) / (s - (ρ : ℂ)) ^ 2)
      (deriv (logDeriv f) s + (analyticOrderNatAt f 0 : ℂ) / s ^ 2) := by
  obtain ⟨P, hP_deg, hfac⟩ := exists_hadamard_factorization_of_orderLE zero_le_one hf hne ho
  rw [Nat.floor_one] at hP_deg hfac
  have hD : IsCanonicalDivisor (nonzeroZeroDivisor f) := isCanonicalDivisor_nonzeroZeroDivisor f
  have hsum : Summable (fun ρ : Function.support (nonzeroZeroDivisor f) ↦
      (nonzeroZeroDivisor f ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) :=
    summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho one_lt_two
  have hsD : nonzeroZeroDivisor f s = 0 := by
    by_contra hneD
    exact hs ((mem_support_nonzeroZeroDivisor_iff hf hne).mp (Function.mem_support.mpr hneD)).2
  have hf_eq : f = fun z : ℂ ↦ z ^ analyticOrderNatAt f 0 *
      Complex.exp (P.coeff 0 + P.coeff 1 * z) *
      divisorCanonicalProduct 1 (nonzeroZeroDivisor f) z := by
    ext z
    rw [hfac z, canonicalProduct_def, polynomial_eval_eq_affine hP_deg z]
  have hsum' := summable_divisor_two_of_neg_two hsum
  have hP_diff : Differentiable ℂ (divisorCanonicalProduct 1 (nonzeroZeroDivisor f)) :=
    differentiable_divisorCanonicalProduct hD hsum'
  have hP_ne : divisorCanonicalProduct 1 (nonzeroZeroDivisor f) s ≠ 0 :=
    (divisorCanonicalProduct_eq_zero_iff hD hsum').not.mpr (not_not.mpr hsD)
  have hlogP_diff :
      DifferentiableAt ℂ (logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f))) s := by
    have hP_an : AnalyticAt ℂ (divisorCanonicalProduct 1 (nonzeroZeroDivisor f)) s :=
      hP_diff.analyticAt s
    exact hP_an.deriv.differentiableAt.div hP_an.differentiableAt hP_ne
  by_cases hm : analyticOrderNatAt f 0 = 0
  · have hev_nhds : logDeriv f =ᶠ[𝓝 s] fun z : ℂ ↦
        P.coeff 1 + logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f)) z := by
      filter_upwards [hf.continuous.continuousAt.eventually_ne hs] with z hz
      have hzD : nonzeroZeroDivisor f z = 0 := by
        by_contra hneD
        exact hz ((mem_support_nonzeroZeroDivisor_iff hf hne).mp (Function.mem_support.mpr hneD)).2
      conv_lhs => rw [hf_eq]
      rw [logDeriv_pow_mul_cexp_affine hD hsum (fun h ↦ absurd hm h) hzD, hm, Nat.cast_zero,
        zero_mul, zero_add]
    have hderiv_sum : deriv (logDeriv f) s =
        deriv (logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f))) s := by
      rw [hev_nhds.deriv_eq, deriv_const_add']
    rw [hm, Nat.cast_zero, zero_div, add_zero, hderiv_sum]
    exact hasSum_deriv_logDeriv_divisorCanonicalProduct_one hD hsum hsD
  · have hs0 : s ≠ 0 := ne_zero_of_analyticOrderNatAt_ne_zero hfac hs hm
    have hev_nhds : logDeriv f =ᶠ[𝓝 s] fun z : ℂ ↦
        (analyticOrderNatAt f 0 : ℂ) * z⁻¹ + P.coeff 1 +
          logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f)) z := by
      filter_upwards [hf.continuous.continuousAt.eventually_ne hs, isOpen_ne.mem_nhds hs0]
        with z hz hzne0
      have hzD : nonzeroZeroDivisor f z = 0 := by
        by_contra hneD
        exact hz ((mem_support_nonzeroZeroDivisor_iff hf hne).mp (Function.mem_support.mpr hneD)).2
      conv_lhs => rw [hf_eq]
      exact logDeriv_pow_mul_cexp_affine hD hsum (fun _ ↦ hzne0) hzD
    have hinv_diff : HasDerivAt (fun z : ℂ ↦ (analyticOrderNatAt f 0 : ℂ) * z⁻¹ + P.coeff 1)
        (-(analyticOrderNatAt f 0 : ℂ) / s ^ 2) s := by
      have h1 := ((hasDerivAt_inv hs0).const_mul (analyticOrderNatAt f 0 : ℂ)).add_const
        (P.coeff 1)
      convert h1 using 1
      ring
    have hderiv_sum : deriv (logDeriv f) s = -(analyticOrderNatAt f 0 : ℂ) / s ^ 2 +
        deriv (logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f))) s := by
      rw [hev_nhds.deriv_eq, deriv_fun_add hinv_diff.differentiableAt hlogP_diff, hinv_diff.deriv]
    rw [show deriv (logDeriv f) s + (analyticOrderNatAt f 0 : ℂ) / s ^ 2 =
        deriv (logDeriv (divisorCanonicalProduct 1 (nonzeroZeroDivisor f))) s by
        linear_combination hderiv_sum]
    exact hasSum_deriv_logDeriv_divisorCanonicalProduct_one hD hsum hsD

end Complex
