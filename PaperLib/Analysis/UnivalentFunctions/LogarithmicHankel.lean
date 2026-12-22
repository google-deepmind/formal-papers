module

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Higher-Order Logarithmic Coefficients and Logarithmic Hankel Determinants

This module develops explicit higher-order formulas, Hankel determinant identities, and rotational
covariance for Taylor, logarithmic, and inverse logarithmic coefficients of normalized analytic
and schlicht functions on the open unit disc `Metric.ball (0 : ℂ) 1`:
(1) explicit formulas up to order three for logarithmic coefficients `Complex.logCoeff` and inverse
logarithmic coefficients `Complex.invLogCoeff` in terms of `Complex.taylorCoeffZero`;
(2) general sequence Hankel matrices `Complex.coeffHankelMatrix` and Hankel determinants
`Complex.coeffHankelDet`, their specializations `Complex.taylorHankelDet`,
`Complex.logHankelDet`, and `Complex.invLogHankelDet`, and normalized disc rotations
`Complex.rotateNormalized`;
(3) closed-form expressions for the second Hankel determinants $H_{2,1}(f)$, $H_{2,1}(F_f / 2)$,
and $H_{2,1}(F_{f^{-1}} / 2)$ together with unit-scalar conjugation covariance and rotational
norm invariance.

## Main declarations

- `Complex.IsNormalizedAnalytic.logCoeff_one_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.logCoeff_two_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.logCoeff_three`,
  `Complex.IsNormalizedAnalytic.invLogCoeff_one_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.invLogCoeff_two_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.invLogCoeff_three`: explicit logarithmic and inverse logarithmic
  coefficient formulas up to order three.
- `Complex.coeffHankelMatrix`, `Complex.transpose_coeffHankelMatrix`,
  `Complex.isSymm_coeffHankelMatrix`, `Complex.coeffHankelDet`, `Complex.coeffHankelDet_three`,
  `Complex.coeffHankelDet_pow_mul`, `Complex.taylorHankelDet`, `Complex.logHankelDet`,
  `Complex.invLogHankelDet`, `Complex.rotateNormalized`: sequence and analytic Hankel
  matrices/determinants, symmetry, geometric scaling, and normalized disc rotations.
- `Complex.IsNormalizedAnalytic.taylorHankelDet_two_one`,
  `Complex.IsNormalizedAnalytic.logHankelDet_two_one_eq_taylorCoeffZero`,
  `Complex.IsNormalizedAnalytic.invLogHankelDet_two_one_eq_localInv`,
  `Complex.IsNormalizedAnalytic.invLogHankelDet_two_one_eq_taylorCoeffZero`: explicit second
  Hankel determinant formulas in terms of origin Taylor coefficients.
- `Complex.IsNormalizedAnalytic.conj_unit`, `Complex.IsSchlicht.conj_unit`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_conj_unit`,
  `Complex.IsNormalizedAnalytic.logHankelDet_rotateNormalized_two_one`,
  `Complex.IsNormalizedAnalytic.invLogHankelDet_rotateNormalized_two_one`,
  `Complex.IsNormalizedAnalytic.norm_logHankelDet_rotateNormalized_two_one`,
  `Complex.IsNormalizedAnalytic.norm_invLogHankelDet_rotateNormalized_two_one`: unit-scalar
  conjugation covariance and rotational invariance of second logarithmic Hankel determinants.

## References

* Vasudevarao Allu, Amal Shaji, *Second Hankel determinant for logarithmic inverse coefficients
  of strongly convex and strongly starlike functions*, arXiv:2309.11760 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Matrix

namespace Complex

/-! ### Part 1: Logarithmic and inverse logarithmic coefficients up to order three -/

section HigherOrderCoeffs

private lemma iteratedDeriv_zero_eq_factorial_mul_taylorCoeffZero (h : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n h 0 = (n.factorial : ℂ) * taylorCoeffZero h n := by
  rw [taylorCoeffZero_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma deriv_two_zero_eq_taylorCoeffZero (h : ℂ → ℂ) :
    deriv (deriv h) 0 = 2 * taylorCoeffZero h 2 := by
  have h1 := iteratedDeriv_zero_eq_factorial_mul_taylorCoeffZero h 2
  have hfac : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num [Nat.factorial]
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hfac] using h1

private lemma deriv_three_zero_eq_taylorCoeffZero (h : ℂ → ℂ) :
    deriv (deriv (deriv h)) 0 = 6 * taylorCoeffZero h 3 := by
  have h1 := iteratedDeriv_zero_eq_factorial_mul_taylorCoeffZero h 3
  have hfac : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hfac] using h1

private lemma deriv_four_zero_eq_taylorCoeffZero (h : ℂ → ℂ) :
    deriv (deriv (deriv (deriv h))) 0 = 24 * taylorCoeffZero h 4 := by
  have h1 := iteratedDeriv_zero_eq_factorial_mul_taylorCoeffZero h 4
  have hfac : ((4 : ℕ).factorial : ℂ) = 24 := by norm_num [Nat.factorial]
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hfac] using h1

private lemma analyticAt_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    AnalyticAt ℂ f 0 :=
  (hasFPowerSeriesOnBall_taylorCoeffZero hf.differentiableOn).analyticAt

private lemma analyticAt_of_isLocalInverseAtZero {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 := by
  have han := analyticAt_zero_of_isNormalizedAnalytic hf
  have hd : deriv f 0 ≠ 0 := hf.deriv_zero.symm ▸ one_ne_zero
  let g₀ := HasStrictDerivAt.localInverse f (deriv f 0) 0 han.hasStrictDerivAt hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have h := han.analyticAt_localInverse hd
    rwa [hf.map_zero] at h
  have hg₀_inv : IsLocalInverseAtZero f g₀ := by
    rw [isLocalInverseAtZero_iff]
    refine ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have h := han.hasStrictDerivAt.eventually_right_inverse hd
      rwa [hf.map_zero] at h
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

private lemma logCoeff_one_two_three_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (hg' : deriv g 0 = 1) :
    logCoeff g 1 = taylorCoeffZero g 2 / 2 ∧
      logCoeff g 2 = (taylorCoeffZero g 3 - (taylorCoeffZero g 2) ^ 2 / 2) / 2 ∧
      logCoeff g 3 =
        (taylorCoeffZero g 4 - taylorCoeffZero g 2 * taylorCoeffZero g 3 +
          (taylorCoeffZero g 2) ^ 3 / 3) / 2 := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  set q : ℂ → ℂ := dslope g 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 r) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr
      fun _ hz ↦ (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hg']
  have hg_eq : g = fun z ↦ z * q z := funext fun z ↦ by
    have h1 := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul, hg0, sub_zero] at h1
    exact h1.symm
  have hd1 : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z + z * deriv q z := by
    filter_upwards [hq_an.eventually_analyticAt] with z hqa
    have h := (hasDerivAt_id' z).fun_mul hqa.differentiableAt.hasDerivAt
    rw [← hg_eq] at h
    simpa using h.deriv
  have hd2 : deriv (deriv g) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 2 * deriv q z + z * deriv (deriv q) z := by
    filter_upwards [hq_an.eventually_analyticAt, hd1.eventuallyEq_nhds] with z hqa hev
    have h := (hqa.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' z).mul hqa.deriv.differentiableAt.hasDerivAt)).deriv
    linear_combination hev.deriv_eq.trans h
  have hd3 : deriv (deriv (deriv g)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 3 * deriv (deriv q) z + z * deriv (deriv (deriv q)) z := by
    filter_upwards [hq_an.eventually_analyticAt, hd2.eventuallyEq_nhds] with z hqa hev
    have h := ((hqa.deriv.differentiableAt.hasDerivAt.const_mul 2).add
      ((hasDerivAt_id' z).mul hqa.deriv.deriv.differentiableAt.hasDerivAt)).deriv
    linear_combination hev.deriv_eq.trans h
  have hq1 : deriv q 0 = taylorCoeffZero g 2 := by
    have h := hd2.self_of_nhds
    dsimp only at h
    rw [deriv_two_zero_eq_taylorCoeffZero g, zero_mul, add_zero] at h
    linear_combination -h / 2
  have hq2 : deriv (deriv q) 0 = 2 * taylorCoeffZero g 3 := by
    have h := hd3.self_of_nhds
    dsimp only at h
    rw [deriv_three_zero_eq_taylorCoeffZero g, zero_mul, add_zero] at h
    linear_combination -h / 3
  have hq3 : deriv (deriv (deriv q)) 0 = 6 * taylorCoeffZero g 4 := by
    have h := hd3.deriv_eq.trans (((hq_an.deriv.deriv.differentiableAt.hasDerivAt.const_mul 3).add
      ((hasDerivAt_id' (0 : ℂ)).mul
        hq_an.deriv.deriv.deriv.differentiableAt.hasDerivAt)).deriv)
    rw [deriv_four_zero_eq_taylorCoeffZero g, one_mul, zero_mul, add_zero] at h
    linear_combination -h / 4
  set L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hL_an : AnalyticAt ℂ L 0 :=
    analyticAt_const.mul (hq_an.clog (hq0.symm ▸ Complex.one_mem_slitPlane))
  have hexp_ev : (fun z ↦ Complex.exp (2 * L z)) =ᶠ[𝓝 (0 : ℂ)] q := by
    have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
      hq_an.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (hq0.symm ▸ Complex.one_mem_slitPlane))
    filter_upwards [hslit] with z hz
    dsimp only [L]
    rw [show 2 * ((1 / 2 : ℂ) * Complex.log (q z)) = Complex.log (q z) by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  have hrel1 : (fun z ↦ 2 * q z * deriv L z) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [hL_an.eventually_analyticAt, hexp_ev, hexp_ev.eventuallyEq_nhds]
      with z hLa hexp hev
    have h := ((hLa.differentiableAt.hasDerivAt.const_mul 2).cexp).deriv.symm.trans hev.deriv_eq
    rw [hexp] at h
    linear_combination h
  have hrel2 : (fun z ↦ 2 * deriv q z * deriv L z + 2 * q z * deriv (deriv L) z) =ᶠ[𝓝 (0 : ℂ)]
      deriv (deriv q) := by
    filter_upwards [hq_an.eventually_analyticAt, hL_an.eventually_analyticAt,
      hrel1.eventuallyEq_nhds] with z hqa hLa hev
    exact (((hqa.differentiableAt.hasDerivAt.const_mul 2).mul
      hLa.deriv.differentiableAt.hasDerivAt)).deriv.symm.trans hev.deriv_eq
  have hL1 : deriv L 0 = taylorCoeffZero g 2 / 2 := by
    have h := hrel1.self_of_nhds
    dsimp only at h
    rw [hq0, hq1] at h
    linear_combination h / 2
  have hL2 : deriv (deriv L) 0 = taylorCoeffZero g 3 - (taylorCoeffZero g 2) ^ 2 / 2 := by
    have h := hrel2.self_of_nhds
    dsimp only at h
    rw [hq0, hq1, hq2, hL1] at h
    linear_combination h / 2
  have hL3 : deriv (deriv (deriv L)) 0 =
      3 * taylorCoeffZero g 4 - 3 * taylorCoeffZero g 2 * taylorCoeffZero g 3 +
        (taylorCoeffZero g 2) ^ 3 := by
    have ht1 := ((hq_an.deriv.differentiableAt.hasDerivAt.const_mul 2).mul
      hL_an.deriv.differentiableAt.hasDerivAt)
    have ht2 := ((hq_an.differentiableAt.hasDerivAt.const_mul 2).mul
      hL_an.deriv.deriv.differentiableAt.hasDerivAt)
    have h := (ht1.add ht2).deriv.symm.trans hrel2.deriv_eq
    rw [hq0, hq1, hq2, hq3, hL1, hL2] at h
    linear_combination h / 2
  have hfac1 : ((1 : ℕ).factorial : ℂ) = 1 := by norm_num [Nat.factorial]
  have hfac2 : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num [Nat.factorial]
  have hfac3 : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · rw [logCoeff_def, iteratedDeriv_one, hfac1, div_one]
    exact hL1
  · rw [logCoeff_def, hfac2]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    change deriv (deriv L) 0 / 2 = _
    rw [hL2]
  · rw [logCoeff_def, hfac3]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    change deriv (deriv (deriv L)) 0 / 6 = _
    rw [hL3]
    ring

/-- First logarithmic coefficient $\gamma_1(f) = a_2 / 2$ of `f ∈ Complex.IsNormalizedAnalytic` in
terms of `Complex.taylorCoeffZero`. -/
theorem IsNormalizedAnalytic.logCoeff_one_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    logCoeff f 1 = taylorCoeffZero f 2 / 2 :=
  (logCoeff_one_two_three_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).1

/-- Second logarithmic coefficient $\gamma_2(f) = (a_3 - a_2^2 / 2) / 2$ of
`f ∈ Complex.IsNormalizedAnalytic` in terms of `Complex.taylorCoeffZero`. -/
theorem IsNormalizedAnalytic.logCoeff_two_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    logCoeff f 2 = (taylorCoeffZero f 3 - (taylorCoeffZero f 2) ^ 2 / 2) / 2 :=
  (logCoeff_one_two_three_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.1

/-- Third logarithmic coefficient $\gamma_3(f) = (a_4 - a_2 a_3 + a_2^3 / 3) / 2$ of
`f ∈ Complex.IsNormalizedAnalytic` in terms of `Complex.taylorCoeffZero`. -/
theorem IsNormalizedAnalytic.logCoeff_three {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 3 =
      (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 3 / 3) / 2 :=
  (logCoeff_one_two_three_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.2

private lemma logCoeff_one_two_three_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    logCoeff g 1 = taylorCoeffZero g 2 / 2 ∧
      logCoeff g 2 = (taylorCoeffZero g 3 - (taylorCoeffZero g 2) ^ 2 / 2) / 2 ∧
      logCoeff g 3 =
        (taylorCoeffZero g 4 - taylorCoeffZero g 2 * taylorCoeffZero g 3 +
          (taylorCoeffZero g 2) ^ 3 / 3) / 2 :=
  logCoeff_one_two_three_of_analyticAt (analyticAt_of_isLocalInverseAtZero hf hg)
    (isLocalInverseAtZero_iff.mp hg).2.1 (hf.deriv_localInv_zero hg)

/-- First inverse logarithmic coefficient $\Gamma_1(f) = -a_2 / 2$ of
`f ∈ Complex.IsNormalizedAnalytic` in terms of `Complex.taylorCoeffZero`. -/
theorem IsNormalizedAnalytic.invLogCoeff_one_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 1 = -taylorCoeffZero f 2 / 2 := by
  have hs := hf.localInvZero_spec
  rw [invLogCoeff_def, (logCoeff_one_two_three_of_isLocalInverseAtZero hf hs).1,
    hf.taylorCoeffZero_localInv_two hs]

/-- Second inverse logarithmic coefficient $\Gamma_2(f) = -a_3 / 2 + \frac{3}{4} a_2^2$ of
`f ∈ Complex.IsNormalizedAnalytic` in terms of `Complex.taylorCoeffZero`. -/
theorem IsNormalizedAnalytic.invLogCoeff_two_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 2 = -taylorCoeffZero f 3 / 2 + (3 / 4 : ℂ) * (taylorCoeffZero f 2) ^ 2 := by
  have hs := hf.localInvZero_spec
  rw [invLogCoeff_def, (logCoeff_one_two_three_of_isLocalInverseAtZero hf hs).2.1,
    hf.taylorCoeffZero_localInv_two hs, hf.taylorCoeffZero_localInv_three hs]
  ring

/-- Third inverse logarithmic coefficient $\Gamma_3(f) = -a_4 / 2 + 2 a_2 a_3 - \frac{5}{3} a_2^3$
of `f ∈ Complex.IsNormalizedAnalytic` in terms of `Complex.taylorCoeffZero`. -/
theorem IsNormalizedAnalytic.invLogCoeff_three {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 3 =
      -taylorCoeffZero f 4 / 2 + 2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        (5 / 3 : ℂ) * (taylorCoeffZero f 2) ^ 3 := by
  have hs := hf.localInvZero_spec
  rw [invLogCoeff_def, (logCoeff_one_two_three_of_isLocalInverseAtZero hf hs).2.2,
    hf.taylorCoeffZero_localInv_two hs, hf.taylorCoeffZero_localInv_three hs,
    hf.taylorCoeffZero_localInv_four hs]
  ring

end HigherOrderCoeffs

/-! ### Part 2: Sequence and analytic Hankel matrices/determinants and normalized rotations -/

section HankelDefs

/-- The `q × q` Hankel matrix $H_{q,n}(c) = (c_{n + i + j})_{0 \le i, j < q}$ associated with a
sequence `c : ℕ → R` starting at index `n`. -/
def coeffHankelMatrix {R : Type*} (c : ℕ → R) (q n : ℕ) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun i j ↦ c (n + i.val + j.val)

/-- Definitional formula for `Complex.coeffHankelMatrix`. -/
theorem coeffHankelMatrix_def {R : Type*} (c : ℕ → R) (q n : ℕ) :
    coeffHankelMatrix c q n = Matrix.of fun i j ↦ c (n + i.val + j.val) := by
  rw [coeffHankelMatrix]

/-- Entrywise evaluation formula for `Complex.coeffHankelMatrix`. -/
@[simp, grind =]
theorem coeffHankelMatrix_apply {R : Type*} (c : ℕ → R) (q n : ℕ) (i j : Fin q) :
    coeffHankelMatrix c q n i j = c (n + i.val + j.val) := by
  rw [coeffHankelMatrix, Matrix.of_apply]

/-- Every sequence Hankel matrix equals its transpose. -/
@[simp]
theorem transpose_coeffHankelMatrix {R : Type*} (c : ℕ → R) (q n : ℕ) :
    (coeffHankelMatrix c q n)ᵀ = coeffHankelMatrix c q n := by
  ext i j
  simp only [Matrix.transpose_apply, coeffHankelMatrix_apply]
  congr 1
  omega

/-- Every sequence Hankel matrix is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_coeffHankelMatrix {R : Type*} (c : ℕ → R) (q n : ℕ) :
    (coeffHankelMatrix c q n).IsSymm :=
  transpose_coeffHankelMatrix c q n

/-- `Complex.coeffHankelMatrix` depends on `c` only at indices `≥ n`. -/
theorem coeffHankelMatrix_congr_ge {R : Type*} {c₁ c₂ : ℕ → R} {q n : ℕ}
    (h : ∀ m, n ≤ m → c₁ m = c₂ m) :
    coeffHankelMatrix c₁ q n = coeffHankelMatrix c₂ q n := by
  ext i j
  simp only [coeffHankelMatrix_apply]
  exact h _ (by omega)

/-- Diagonal factorization of `Complex.coeffHankelMatrix` under geometric scaling
`m ↦ u ^ (m - 1) * c m` starting at index `1 ≤ n`. -/
theorem coeffHankelMatrix_pow_mul {R : Type*} [CommRing R] (c : ℕ → R) (u : R) (q : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffHankelMatrix (fun m ↦ u ^ (m - 1) * c m) q n =
      Matrix.diagonal (fun i : Fin q ↦ u ^ (n - 1 + i.val)) *
        coeffHankelMatrix c q n *
        Matrix.diagonal (fun j : Fin q ↦ u ^ j.val) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, coeffHankelMatrix_apply, coeffHankelMatrix_apply,
    show n + i.val + j.val - 1 = (n - 1 + i.val) + j.val by omega, pow_add]
  ring

/-- The `(q, n)`-th Hankel determinant $H_{q,n}(c) = \det (c_{n + i + j})_{0 \le i, j < q}$ of a
sequence `c : ℕ → R` over a commutative ring `R`. -/
def coeffHankelDet {R : Type*} [CommRing R] (c : ℕ → R) (q n : ℕ) : R :=
  (coeffHankelMatrix c q n).det

/-- Definitional formula for `Complex.coeffHankelDet`. -/
theorem coeffHankelDet_def {R : Type*} [CommRing R] (c : ℕ → R) (q n : ℕ) :
    coeffHankelDet c q n = (coeffHankelMatrix c q n).det := by
  rw [coeffHankelDet]

/-- `Complex.coeffHankelDet` depends on `c` only at indices `≥ n`. -/
theorem coeffHankelDet_congr_ge {R : Type*} [CommRing R] {c₁ c₂ : ℕ → R} {q n : ℕ}
    (h : ∀ m, n ≤ m → c₁ m = c₂ m) :
    coeffHankelDet c₁ q n = coeffHankelDet c₂ q n := by
  rw [coeffHankelDet_def, coeffHankelDet_def, coeffHankelMatrix_congr_ge h]

/-- Zeroth-order Hankel determinant `coeffHankelDet c 0 n = 1`. -/
@[simp]
theorem coeffHankelDet_zero {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    coeffHankelDet c 0 n = 1 := by
  rw [coeffHankelDet_def, Matrix.det_isEmpty]

/-- First-order Hankel determinant `coeffHankelDet c 1 n = c n`. -/
@[simp]
theorem coeffHankelDet_one {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    coeffHankelDet c 1 n = c n := by
  rw [coeffHankelDet_def, Matrix.det_fin_one]
  simp only [coeffHankelMatrix_apply, Fin.val_zero, add_zero]

/-- Second-order Hankel determinant `coeffHankelDet c 2 n = c n * c (n + 2) - c (n + 1) ^ 2`. -/
theorem coeffHankelDet_two {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    coeffHankelDet c 2 n = c n * c (n + 2) - c (n + 1) ^ 2 := by
  rw [coeffHankelDet_def, Matrix.det_fin_two]
  simp only [coeffHankelMatrix_apply, Fin.val_zero, Fin.val_one, add_zero]
  ring

/-- Third-order Hankel determinant cofactor expansion for `Complex.coeffHankelDet c 3 n`. -/
theorem coeffHankelDet_three {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    coeffHankelDet c 3 n =
      c n * (c (n + 2) * c (n + 4) - c (n + 3) ^ 2) -
        c (n + 1) * (c (n + 1) * c (n + 4) - c (n + 2) * c (n + 3)) +
        c (n + 2) * (c (n + 1) * c (n + 3) - c (n + 2) ^ 2) := by
  rw [coeffHankelDet_def, Matrix.det_fin_three]
  simp only [coeffHankelMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 2 + 1 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega]
  ring

private lemma two_mul_sum_fin_eq (q : ℕ) : 2 * ∑ i : Fin q, i.val = q * (q - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i)]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases q with
    | zero => simp
    | succ d => simp; ring

/-- Exact scaling law for `Complex.coeffHankelDet` under geometric scaling
`m ↦ u ^ (m - 1) * c m` starting at index `1 ≤ n`. -/
theorem coeffHankelDet_pow_mul {R : Type*} [CommRing R] (c : ℕ → R) (u : R) (q : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    coeffHankelDet (fun m ↦ u ^ (m - 1) * c m) q n =
      u ^ (q * (n - 1) + q * (q - 1)) * coeffHankelDet c q n := by
  rw [coeffHankelDet_def, coeffHankelDet_def, coeffHankelMatrix_pow_mul c u q hn,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hp : (∏ i : Fin q, u ^ (n - 1 + i.val)) * (∏ j : Fin q, u ^ j.val) =
      u ^ (q * (n - 1) + q * (q - 1)) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : (∏ i : Fin q, u ^ (n - 1 + i.val) * u ^ i.val) =
        ∏ i : Fin q, u ^ (n - 1 + 2 * i.val) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add]; congr 1; omega
    rw [hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, two_mul_sum_fin_eq]
  linear_combination (coeffHankelMatrix c q n).det * hp

/-- The `(q, n)`-th Taylor Hankel determinant $H_{q,n}(f)$ of the origin Taylor coefficients
`Complex.taylorCoeffZero f` of `f : ℂ → ℂ`. -/
noncomputable def taylorHankelDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  coeffHankelDet (taylorCoeffZero f) q n

/-- Definitional formula for `Complex.taylorHankelDet`. -/
theorem taylorHankelDet_def (f : ℂ → ℂ) (q n : ℕ) :
    taylorHankelDet f q n = coeffHankelDet (taylorCoeffZero f) q n := by
  rw [taylorHankelDet]

/-- Zeroth-order Taylor Hankel determinant `taylorHankelDet f 0 n = 1`. -/
@[simp]
theorem taylorHankelDet_zero (f : ℂ → ℂ) (n : ℕ) : taylorHankelDet f 0 n = 1 :=
  coeffHankelDet_zero (taylorCoeffZero f) n

/-- First-order Taylor Hankel determinant `taylorHankelDet f 1 n = taylorCoeffZero f n`. -/
@[simp]
theorem taylorHankelDet_one (f : ℂ → ℂ) (n : ℕ) :
    taylorHankelDet f 1 n = taylorCoeffZero f n :=
  coeffHankelDet_one (taylorCoeffZero f) n

/-- Second-order Taylor Hankel determinant `taylorHankelDet f 2 n`. -/
theorem taylorHankelDet_two (f : ℂ → ℂ) (n : ℕ) :
    taylorHankelDet f 2 n =
      taylorCoeffZero f n * taylorCoeffZero f (n + 2) - taylorCoeffZero f (n + 1) ^ 2 :=
  coeffHankelDet_two (taylorCoeffZero f) n

/-- Third-order Taylor Hankel determinant `taylorHankelDet f 3 n`. -/
theorem taylorHankelDet_three (f : ℂ → ℂ) (n : ℕ) :
    taylorHankelDet f 3 n =
      taylorCoeffZero f n *
          (taylorCoeffZero f (n + 2) * taylorCoeffZero f (n + 4) -
            taylorCoeffZero f (n + 3) ^ 2) -
        taylorCoeffZero f (n + 1) *
          (taylorCoeffZero f (n + 1) * taylorCoeffZero f (n + 4) -
            taylorCoeffZero f (n + 2) * taylorCoeffZero f (n + 3)) +
        taylorCoeffZero f (n + 2) *
          (taylorCoeffZero f (n + 1) * taylorCoeffZero f (n + 3) -
            taylorCoeffZero f (n + 2) ^ 2) :=
  coeffHankelDet_three (taylorCoeffZero f) n

/-- The `(q, n)`-th logarithmic Hankel determinant $H_{q,n}(F_f / 2)$ of the logarithmic
coefficients `Complex.logCoeff f` of `f : ℂ → ℂ`. -/
noncomputable def logHankelDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  coeffHankelDet (logCoeff f) q n

/-- Definitional formula for `Complex.logHankelDet`. -/
theorem logHankelDet_def (f : ℂ → ℂ) (q n : ℕ) :
    logHankelDet f q n = coeffHankelDet (logCoeff f) q n := by
  rw [logHankelDet]

/-- The `(q, n)`-th inverse logarithmic Hankel determinant $H_{q,n}(F_{f^{-1}} / 2)$ of the inverse
logarithmic coefficients `Complex.invLogCoeff f` of `f : ℂ → ℂ`. -/
noncomputable def invLogHankelDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  coeffHankelDet (invLogCoeff f) q n

/-- Definitional formula for `Complex.invLogHankelDet`. -/
theorem invLogHankelDet_def (f : ℂ → ℂ) (q n : ℕ) :
    invLogHankelDet f q n = coeffHankelDet (invLogCoeff f) q n := by
  rw [invLogHankelDet]

/-- Normalized rotation $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z)$ of `f : ℂ → ℂ` by angle
`θ : ℝ`. -/
noncomputable def rotateNormalized (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-I * (θ : ℂ)) * f (Complex.exp (I * (θ : ℂ)) * z)

/-- Definitional formula for `Complex.rotateNormalized θ f` as a function `ℂ → ℂ`. -/
theorem rotateNormalized_def (θ : ℝ) (f : ℂ → ℂ) :
    rotateNormalized θ f =
      fun z ↦ Complex.exp (-I * (θ : ℂ)) * f (Complex.exp (I * (θ : ℂ)) * z) := by
  ext z
  rw [rotateNormalized]

/-- Pointwise evaluation formula for `Complex.rotateNormalized`. -/
@[simp, grind =]
theorem rotateNormalized_apply (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    rotateNormalized θ f z =
      Complex.exp (-I * (θ : ℂ)) * f (Complex.exp (I * (θ : ℂ)) * z) := by
  rw [rotateNormalized]

/-- At rotation angle `0`, `Complex.rotateNormalized 0 f` equals `f`. -/
@[simp]
theorem rotateNormalized_zero (f : ℂ → ℂ) : rotateNormalized 0 f = f := by
  ext z
  simp only [rotateNormalized_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

end HankelDefs

/-! ### Part 3: Second Hankel determinant identities and rotational covariance -/

section SecondHankelAndRotation

/-- Second Taylor Hankel determinant $H_{2,1}(f) = a_3 - a_2^2$ for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.taylorHankelDet_two_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorHankelDet f 2 1 = taylorCoeffZero f 3 - (taylorCoeffZero f 2) ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two, taylorCoeffZero_one, hf.deriv_zero, one_mul]

/-- Second logarithmic Hankel determinant $H_{2,1}(F_f / 2) = \gamma_1 \gamma_3 - \gamma_2^2$. -/
theorem logHankelDet_two_one (f : ℂ → ℂ) :
    logHankelDet f 2 1 = logCoeff f 1 * logCoeff f 3 - (logCoeff f 2) ^ 2 := by
  rw [logHankelDet_def, coeffHankelDet_two]

/-- Explicit Taylor-coefficient formula for the second logarithmic Hankel determinant of
`f ∈ Complex.IsNormalizedAnalytic`:
$H_{2,1}(F_f / 2) = \frac{1}{48}(a_2^4 - 12 a_3^2 + 12 a_2 a_4)$. -/
theorem IsNormalizedAnalytic.logHankelDet_two_one_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    logHankelDet f 2 1 =
      (1 / 48 : ℂ) * ((taylorCoeffZero f 2) ^ 4 - 12 * (taylorCoeffZero f 3) ^ 2 +
        12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) := by
  rw [logHankelDet_two_one, hf.logCoeff_one_eq_taylorCoeffZero, hf.logCoeff_two_eq_taylorCoeffZero,
    hf.logCoeff_three]
  ring

/-- Second inverse logarithmic Hankel determinant
$H_{2,1}(F_{f^{-1}} / 2) = \Gamma_1 \Gamma_3 - \Gamma_2^2$. -/
theorem invLogHankelDet_two_one (f : ℂ → ℂ) :
    invLogHankelDet f 2 1 = invLogCoeff f 1 * invLogCoeff f 3 - (invLogCoeff f 2) ^ 2 := by
  rw [invLogHankelDet_def, coeffHankelDet_two]

/-- Expression for $H_{2,1}(F_{f^{-1}} / 2)$ in terms of the Taylor coefficients $A_2, A_3, A_4$
of any local holomorphic inverse `g` of `f ∈ Complex.IsNormalizedAnalytic` at `0`:
$H_{2,1}(F_{f^{-1}} / 2) = \frac{1}{4}(A_2 A_4 - A_3^2 + \frac{1}{12} A_2^4)$. -/
theorem IsNormalizedAnalytic.invLogHankelDet_two_one_eq_localInv {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    invLogHankelDet f 2 1 =
      (1 / 4 : ℂ) * (taylorCoeffZero g 2 * taylorCoeffZero g 4 - (taylorCoeffZero g 3) ^ 2 +
        (1 / 12 : ℂ) * (taylorCoeffZero g 2) ^ 4) := by
  have hlog := logCoeff_one_two_three_of_isLocalInverseAtZero hf hg
  rw [invLogHankelDet_two_one, hf.invLogCoeff_eq_logCoeff hg 1, hf.invLogCoeff_eq_logCoeff hg 2,
    hf.invLogCoeff_eq_logCoeff hg 3, hlog.1, hlog.2.1, hlog.2.2]
  ring

/-- Explicit Taylor-coefficient formula for the second inverse logarithmic Hankel determinant of
`f ∈ Complex.IsNormalizedAnalytic`:
$H_{2,1}(F_{f^{-1}} / 2) = \frac{1}{48}(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4)$. -/
theorem IsNormalizedAnalytic.invLogHankelDet_two_one_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    invLogHankelDet f 2 1 =
      (1 / 48 : ℂ) * (13 * (taylorCoeffZero f 2) ^ 4 -
        12 * (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 3 -
        12 * (taylorCoeffZero f 3) ^ 2 +
        12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) := by
  rw [invLogHankelDet_two_one, hf.invLogCoeff_one_eq_taylorCoeffZero,
    hf.invLogCoeff_two_eq_taylorCoeffZero, hf.invLogCoeff_three]
  ring

private lemma mapsTo_ball_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
  exact mem_ball_zero_iff.mp hz

/-- The normalized analytic class $\mathcal{A}$ is invariant under unit-scalar conjugation
`z ↦ u⁻¹ * f (u * z)` for any `u : ℂ` with `‖u‖ = 1`. -/
theorem IsNormalizedAnalytic.conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsNormalizedAnalytic (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hdiff : DifferentiableOn ℂ (fun z ↦ u⁻¹ * f (u * z)) (Metric.ball 0 1) :=
    (differentiableOn_const u⁻¹).mul
      (hf.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id)
        (mapsTo_ball_mul_of_norm_eq_one hu))
  have hfd : HasDerivAt f (deriv f 0) (u * 0) := by
    simpa only [mul_zero] using (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have hcd : HasDerivAt (fun z ↦ u⁻¹ * f (u * z)) (u⁻¹ * (deriv f 0 * u)) 0 :=
    (hfd.comp 0 hlin).const_mul u⁻¹
  rw [isNormalizedAnalytic_iff]
  refine ⟨hdiff, by rw [mul_zero, hf.map_zero, mul_zero], ?_⟩
  rw [hcd.deriv, hf.deriv_zero, one_mul, inv_mul_cancel₀ hu0]

/-- The normalized schlicht class $\mathcal{S}$ is invariant under unit-scalar conjugation
`z ↦ u⁻¹ * f (u * z)` for any `u : ℂ` with `‖u‖ = 1`. -/
theorem IsSchlicht.conj_unit {f : ℂ → ℂ} (hf : IsSchlicht f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsSchlicht (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hmaps := mapsTo_ball_mul_of_norm_eq_one hu
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf.isNormalizedAnalytic.conj_unit hu, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  have hfz : f (u * z₁) = f (u * z₂) := mul_left_cancel₀ (inv_ne_zero hu0) heq
  exact mul_left_cancel₀ hu0 (hf.injOn (hmaps hz₁) (hmaps hz₂) hfz)

/-- Action of unit-scalar conjugation `z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`) on the `(n + 1)`-st Taylor
coefficient of `f ∈ Complex.IsNormalizedAnalytic` at `0`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    taylorCoeffZero (fun z ↦ u⁻¹ * f (u * z)) (n + 1) = u ^ n * taylorCoeffZero f (n + 1) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hmaps := mapsTo_ball_mul_of_norm_eq_one hu
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (u⁻¹ * (taylorCoeffZero f k * u ^ k)) * z ^ k) (u⁻¹ * f (u * z)) :=
    fun z hz ↦ ((hasSum_taylorCoeffZero_mul_pow hf.differentiableOn (hmaps hz)).mul_left
      u⁻¹).congr_fun fun k ↦ by rw [mul_pow]; ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1), pow_succ]
  calc u⁻¹ * (taylorCoeffZero f (n + 1) * (u ^ n * u))
      = (u⁻¹ * u) * (u ^ n * taylorCoeffZero f (n + 1)) := by ring
    _ = u ^ n * taylorCoeffZero f (n + 1) := by rw [inv_mul_cancel₀ hu0, one_mul]

/-- Weight-four covariance of `Complex.logHankelDet · 2 1` under unit-scalar conjugation
`z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`) for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.logHankelDet_conj_unit_two_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {u : ℂ} (hu : ‖u‖ = 1) :
    logHankelDet (fun z ↦ u⁻¹ * f (u * z)) 2 1 = u ^ 4 * logHankelDet f 2 1 := by
  rw [(hf.conj_unit hu).logHankelDet_two_one_eq_taylorCoeffZero,
    hf.logHankelDet_two_one_eq_taylorCoeffZero,
    hf.taylorCoeffZero_conj_unit hu 1, hf.taylorCoeffZero_conj_unit hu 2,
    hf.taylorCoeffZero_conj_unit hu 3]
  ring

/-- Weight-four covariance of `Complex.invLogHankelDet · 2 1` under unit-scalar conjugation
`z ↦ u⁻¹ * f (u * z)` (`‖u‖ = 1`) for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invLogHankelDet_conj_unit_two_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {u : ℂ} (hu : ‖u‖ = 1) :
    invLogHankelDet (fun z ↦ u⁻¹ * f (u * z)) 2 1 = u ^ 4 * invLogHankelDet f 2 1 := by
  rw [(hf.conj_unit hu).invLogHankelDet_two_one_eq_taylorCoeffZero,
    hf.invLogHankelDet_two_one_eq_taylorCoeffZero,
    hf.taylorCoeffZero_conj_unit hu 1, hf.taylorCoeffZero_conj_unit hu 2,
    hf.taylorCoeffZero_conj_unit hu 3]
  ring

private lemma rotateNormalized_eq_conj_unit (θ : ℝ) (f : ℂ → ℂ) :
    rotateNormalized θ f =
      fun z ↦ (Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ)) * z) := by
  ext z
  rw [rotateNormalized_apply, ← Complex.exp_neg, neg_mul]

private lemma exp_I_mul_ofReal_pow_four (θ : ℝ) :
    (Complex.exp (I * (θ : ℂ))) ^ 4 = Complex.exp (4 * I * (θ : ℂ)) := by
  rw [← exp_natCast_mul]
  congr 1; push_cast; ring

/-- Normalized rotations preserve `Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.rotateNormalized {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    IsNormalizedAnalytic (Complex.rotateNormalized θ f) := by
  rw [rotateNormalized_eq_conj_unit]
  exact hf.conj_unit (Complex.norm_exp_I_mul_ofReal θ)

/-- Normalized rotations preserve the schlicht class `Complex.IsSchlicht`. -/
theorem IsSchlicht.rotateNormalized {f : ℂ → ℂ} (hf : IsSchlicht f) (θ : ℝ) :
    IsSchlicht (Complex.rotateNormalized θ f) := by
  rw [rotateNormalized_eq_conj_unit]
  exact hf.conj_unit (Complex.norm_exp_I_mul_ofReal θ)

/-- Rotational covariance $H_{2,1}(F_{f_\theta} / 2) = e^{4 i \theta} H_{2,1}(F_f / 2)$ for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.logHankelDet_rotateNormalized_two_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    logHankelDet (Complex.rotateNormalized θ f) 2 1 =
      Complex.exp (4 * I * (θ : ℂ)) * logHankelDet f 2 1 := by
  rw [rotateNormalized_eq_conj_unit,
    hf.logHankelDet_conj_unit_two_one (Complex.norm_exp_I_mul_ofReal θ),
    exp_I_mul_ofReal_pow_four]

/-- Rotational norm invariance $|H_{2,1}(F_{f_\theta} / 2)| = |H_{2,1}(F_f / 2)|$ for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.norm_logHankelDet_rotateNormalized_two_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    ‖logHankelDet (Complex.rotateNormalized θ f) 2 1‖ = ‖logHankelDet f 2 1‖ := by
  rw [hf.logHankelDet_rotateNormalized_two_one θ, norm_mul,
    show 4 * I * (θ : ℂ) = ((4 * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rotational covariance $H_{2,1}(F_{f_\theta^{-1}} / 2) = e^{4 i \theta} H_{2,1}(F_{f^{-1}} / 2)$
for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.invLogHankelDet_rotateNormalized_two_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    invLogHankelDet (Complex.rotateNormalized θ f) 2 1 =
      Complex.exp (4 * I * (θ : ℂ)) * invLogHankelDet f 2 1 := by
  rw [rotateNormalized_eq_conj_unit,
    hf.invLogHankelDet_conj_unit_two_one (Complex.norm_exp_I_mul_ofReal θ),
    exp_I_mul_ofReal_pow_four]

/-- Rotational norm invariance $|H_{2,1}(F_{f_\theta^{-1}} / 2)| = |H_{2,1}(F_{f^{-1}} / 2)|$ for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.norm_invLogHankelDet_rotateNormalized_two_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    ‖invLogHankelDet (Complex.rotateNormalized θ f) 2 1‖ = ‖invLogHankelDet f 2 1‖ := by
  rw [hf.invLogHankelDet_rotateNormalized_two_one θ, norm_mul,
    show 4 * I * (θ : ℂ) = ((4 * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end SecondHankelAndRotation

end Complex
