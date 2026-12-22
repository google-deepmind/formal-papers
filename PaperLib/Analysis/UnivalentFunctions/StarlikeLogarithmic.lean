module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Starlike ODE Realization and Third-Order Logarithmic Coefficients

This module extends `PaperLib.Analysis.UnivalentFunctions.Starlike` and
`PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel` with starlike differential-equation
realization and third-order logarithmic, inverse Taylor, inverse logarithmic, and Cayley–Schwarz
coefficient formulas on `Metric.ball (0 : ℂ) 1`:

1. **Starlike ODE realization (`Complex.exists_isNormalizedAnalytic_logDerivNormalized_eq`,
   `Complex.exists_isStarlikeOfOrder_logDerivNormalized_eq`,
   `Complex.exists_isStarlikeOfOrder_zero_logDerivNormalized_eq`)**: realizing any holomorphic
   function `u` with `u 0 = 1` as `logDerivNormalized f`, including starlike functions of order
   `α` and order `0` from normalized Carathéodory data.
2. **Third-order logarithmic and inverse coefficients**: the `iteratedDeriv` form of the fourth
   inverse Taylor coefficient $b_4$, coefficients $a_2, a_3, a_4$ and $\gamma_1, \gamma_2,
   \gamma_3$, $\Gamma_1, \Gamma_2, \Gamma_3$ in terms of `u = logDerivNormalized f`, and the first
   three Taylor coefficients of `cayleySchwarzMap h`.

## Main declarations

- `Complex.exists_isNormalizedAnalytic_logDerivNormalized_eq`,
  `Complex.exists_isStarlikeOfOrder_logDerivNormalized_eq`,
  `Complex.exists_isStarlikeOfOrder_zero_logDerivNormalized_eq`
- `Complex.IsNormalizedAnalytic.iteratedDeriv_four_localInv_zero_div_twentyFour`
- `Complex.coeff_two_three_four_of_logDerivNormalized_eq`,
  `Complex.logCoeff_one_two_three_of_logDerivNormalized_eq`,
  `Complex.invLogCoeff_one_two_three_of_logDerivNormalized_eq`,
  `Complex.coeff_one_two_three_cayleySchwarzMap`
- `Complex.isSchlicht_starlike_id`, `Complex.isSchlicht_ruscheweyhKernel_starlike`,
  `Complex.logCoeff_koebeFun_one_two_three`, `Complex.invLogCoeff_koebeFun_one_two_three`,
  `Complex.not_isStarlikeOfOrder_add_two_mul_sq_isSchlicht`

## References

* Nabadwip Sarkar, Pradip Das, *Sharp Hankel and Hermitian--Toeplitz Determinants Involving
  Logarithmic and Inverse Logarithmic Coefficients for the class \(\mathcal{S}_{car}^*\)*,
  arXiv:2608.05915 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private Taylor-coefficient and local-inverse helpers -/

section Helpers

private lemma analyticAt_zero_of_diffOn_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) : AnalyticAt ℂ f 0 :=
  hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))

private lemma deriv_eq_dslope_add_mul_deriv_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z = dslope f 0 z + z * deriv (dslope f 0) z := by
  have hd : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hmul := (hasDerivAt_id' z).fun_mul hd
  rw [show (fun w : ℂ ↦ w * dslope f 0 w) = f from (funext hf.eq_mul_dslope).symm] at hmul
  simpa [one_mul] using hmul.deriv

private lemma iteratedDeriv_mul_div_factorial_eq_sum {F G H : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (heq : (fun z ↦ F z * G z) =ᶠ[𝓝 (0 : ℂ)] H) (n : ℕ) :
    iteratedDeriv n H 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i F 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (n - i) G 0 / ((n - i).factorial : ℂ)) := by
  rw [← heq.iteratedDeriv_eq n]
  change iteratedDeriv n (F * G) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hF.contDiffAt hG.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac :
      ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hcho : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hine : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hnjne : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [← hfac]
  field_simp [hcho, hine, hnjne]

private lemma iteratedDeriv_id_mul_div_factorial {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z ↦ z * G z) 0 / ((k + 1).factorial : ℂ) =
      iteratedDeriv k G 0 / (k.factorial : ℂ) := by
  have h1 := iteratedDeriv_mul_div_factorial_eq_sum (F := fun z : ℂ ↦ z)
    analyticAt_id hG EventuallyEq.rfl (k + 1)
  rw [h1, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma iteratedDeriv_succ_div_factorial (F : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (deriv F) 0 / (k.factorial : ℂ) =
      ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) F 0 / ((k + 1).factorial : ℂ)) := by
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hne]

end Helpers

/-! ### Starlike ODE realization -/

section StarlikeODE

/-- **Logarithmic-derivative ODE realization.** For every holomorphic function `u` on
`Metric.ball (0 : ℂ) 1` with `u 0 = 1`, there exists `f ∈ Complex.IsNormalizedAnalytic` such that
`dslope f 0 z ≠ 0` and `logDerivNormalized f z = u z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_isNormalizedAnalytic_logDerivNormalized_eq {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1)) (hu0 : u 0 = 1) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = u z := by
  have hdu : DifferentiableOn ℂ (dslope u 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hu
  obtain ⟨G₀, hG₀⟩ := hdu.isExactOn_ball
  let G : ℂ → ℂ := fun z ↦ G₀ z - G₀ 0
  let f : ℂ → ℂ := fun z ↦ z * Complex.exp (G z)
  have hG_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (dslope u 0 z) z :=
    fun z hz ↦ (hG₀ z hz).sub_const (G₀ 0)
  have hexp_deriv :
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun w ↦ Complex.exp (G w))
        (Complex.exp (G z) * dslope u 0 z) z :=
    fun z hz ↦ (hG_deriv z hz).cexp
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (Complex.exp (G z) + z * (Complex.exp (G z) * dslope u 0 z)) z :=
    fun z hz ↦ by
      simpa [f, one_mul] using (hasDerivAt_id' z).fun_mul (hexp_deriv z hz)
  have hfA : IsNormalizedAnalytic f := by
    refine isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt, by simp [f], ?_⟩
    have h0 := (hf_deriv 0 (mem_ball_self one_pos)).deriv
    simpa [G] using h0
  have hdslope_eq : dslope f 0 = fun z ↦ Complex.exp (G z) := funext fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hfA.deriv_zero]
      simp [G]
    · rw [dslope_of_ne _ hz0, slope_def_field, hfA.map_zero, sub_zero, sub_zero]
      simp [f, mul_div_cancel_left₀ _ hz0]
  refine ⟨f, hfA, fun z _ ↦ by rw [hdslope_eq]; exact Complex.exp_ne_zero _, fun z hz ↦ ?_⟩
  have hderiv_q : deriv (dslope f 0) z = Complex.exp (G z) * dslope u 0 z := by
    rw [hdslope_eq]
    exact (hexp_deriv z hz).deriv
  rw [logDerivNormalized_def, hderiv_q, hdslope_eq]
  dsimp only
  rw [← mul_assoc, mul_comm z (Complex.exp (G z)), mul_assoc,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hsub := sub_smul_dslope u 0 z
  rw [sub_zero, smul_eq_mul, hu0] at hsub
  rw [hsub]
  ring

/-- **Starlike ODE realization of order `α`.** For every holomorphic function `u` on
`Metric.ball (0 : ℂ) 1` with `u 0 = 1` and `α < (u z).re` on `Metric.ball (0 : ℂ) 1`, there
exists `f ∈ Complex.IsStarlikeOfOrder α` realizing `logDerivNormalized f z = u z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_isStarlikeOfOrder_logDerivNormalized_eq {α : ℝ} {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1)) (hu0 : u 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (u z).re) :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder α f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = u z := by
  obtain ⟨f, hfA, hne, heq⟩ := exists_isNormalizedAnalytic_logDerivNormalized_eq hu hu0
  refine ⟨f, isStarlikeOfOrder_iff.mpr ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfA, hne, ?_⟩, heq⟩
  intro z hz
  rw [heq z hz]
  exact hre z hz

/-- **Carathéodory realization of starlike functions of order `0`.** Every normalized Carathéodory
function `p ∈ Complex.IsNormalizedCaratheodory` is realized on `Metric.ball (0 : ℂ) 1` as
`logDerivNormalized f` for some `f ∈ Complex.IsStarlikeOfOrder 0`. -/
theorem exists_isStarlikeOfOrder_zero_logDerivNormalized_eq {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder 0 f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = p z := by
  have hp' := isNormalizedCaratheodory_iff.mp hp
  have hp_diff := (isCaratheodoryOnDisc_iff.mp hp'.1).1
  exact exists_isStarlikeOfOrder_logDerivNormalized_eq hp_diff hp'.2 fun _ hz ↦ hp.re_pos hz

end StarlikeODE

/-! ### Third-order inverse, logarithmic, and starlike coefficient formulas -/

section ThirdOrderCoefficients

/-- **Fourth inverse Taylor coefficient.** For `f ∈ Complex.IsNormalizedAnalytic` and any local
holomorphic inverse `g` of `f` at `0`, expresses `b₄ = g^{(4)}(0)/24` explicitly in terms of
`a₂ = f''(0)/2`, `a₃ = f'''(0)/6`, and `a₄ = f^{(4)}(0)/24`. -/
theorem IsNormalizedAnalytic.iteratedDeriv_four_localInv_zero_div_twentyFour {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    iteratedDeriv 4 g 0 / 24 =
      -(iteratedDeriv 4 f 0 / 24) + 5 * (iteratedDeriv 2 f 0 / 2) * (iteratedDeriv 3 f 0 / 6) -
        5 * (iteratedDeriv 2 f 0 / 2) ^ 3 := by
  have h := hf.taylorCoeffZero_localInv_four hg
  rw [taylorCoeffZero_four, taylorCoeffZero_four, taylorCoeffZero_three, taylorCoeffZero_two] at h
  linear_combination h

/-- **Taylor coefficients from `logDerivNormalized f = u`.** Given
`f ∈ Complex.IsNormalizedAnalytic` with `dslope f 0 ≠ 0` on `Metric.ball (0 : ℂ) 1` and
holomorphic `u` agreeing with `logDerivNormalized f` on `Metric.ball (0 : ℂ) 1`, expresses
`a₂, a₃, a₄` in terms of `u'(0)`, `u''(0)/2`, and `u'''(0)/6`. -/
theorem coeff_two_three_four_of_logDerivNormalized_eq {f u : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = u z) :
    iteratedDeriv 2 f 0 / 2 = deriv u 0 ∧
      iteratedDeriv 3 f 0 / 6 = ((deriv u 0) ^ 2 + iteratedDeriv 2 u 0 / 2) / 2 ∧
      iteratedDeriv 4 f 0 / 24 =
        (iteratedDeriv 3 u 0 / 6 + 3 / 2 * deriv u 0 * (iteratedDeriv 2 u 0 / 2) +
          (deriv u 0) ^ 3 / 2) / 3 := by
  have han := analyticAt_zero_of_diffOn_ball one_pos hf.differentiableOn
  have hu_an := analyticAt_zero_of_diffOn_ball one_pos hu
  have hu0 : u 0 = 1 := by rw [← heq 0 (mem_ball_self one_pos), logDerivNormalized_zero]
  have hmul_ev : (fun z ↦ f z * u z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * deriv f z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rw [deriv_eq_dslope_add_mul_deriv_dslope hf hz, ← heq z hz, logDerivNormalized_def]
    have hds := hne z hz
    rw [hf.eq_mul_dslope z]
    field_simp [hds]
  have hs2 := iteratedDeriv_mul_div_factorial_eq_sum han hu_an hmul_ev 2
  have hs3 := iteratedDeriv_mul_div_factorial_eq_sum han hu_an hmul_ev 3
  have hs4 := iteratedDeriv_mul_div_factorial_eq_sum han hu_an hmul_ev 4
  have hlhs : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun z ↦ z * deriv f z) 0 / ((k + 1).factorial : ℂ) =
        ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)) := fun k ↦ by
    rw [iteratedDeriv_id_mul_div_factorial han.deriv k, iteratedDeriv_succ_div_factorial f k]
  rw [hlhs 1] at hs2
  rw [hlhs 2] at hs3
  rw [hlhs 3] at hs4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, iteratedDeriv_zero, iteratedDeriv_one, hf.map_zero,
    hf.deriv_zero, hu0] at hs2 hs3 hs4
  norm_num [Nat.factorial] at hs2 hs3 hs4
  have ha2 : iteratedDeriv 2 f 0 / 2 = deriv u 0 := by linear_combination hs2
  have ha3 : iteratedDeriv 3 f 0 / 6 = ((deriv u 0) ^ 2 + iteratedDeriv 2 u 0 / 2) / 2 := by
    linear_combination hs3 / 2 + (deriv u 0 / 2) * ha2
  refine ⟨ha2, ha3, ?_⟩
  linear_combination hs4 / 3 + ((iteratedDeriv 2 u 0 / 2) / 3) * ha2 + (deriv u 0 / 3) * ha3

/-- **Starlike logarithmic coefficients `γ₁, γ₂, γ₃`.** Given `f ∈ Complex.IsNormalizedAnalytic`
with `dslope f 0 ≠ 0` on `Metric.ball (0 : ℂ) 1` and holomorphic `u` agreeing with
`logDerivNormalized f` on `Metric.ball (0 : ℂ) 1`, proves `logCoeff f n = (u^{(n)}(0)/n!) / (2n)`
for `n = 1, 2, 3`. -/
theorem logCoeff_one_two_three_of_logDerivNormalized_eq {f u : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = u z) :
    logCoeff f 1 = deriv u 0 / 2 ∧
      logCoeff f 2 = (iteratedDeriv 2 u 0 / 2) / 4 ∧
      logCoeff f 3 = (iteratedDeriv 3 u 0 / 6) / 6 := by
  obtain ⟨ha2, ha3, ha4⟩ := coeff_two_three_four_of_logDerivNormalized_eq hf hne hu heq
  rw [hf.logCoeff_one_eq_taylorCoeffZero, hf.logCoeff_two_eq_taylorCoeffZero, hf.logCoeff_three,
    taylorCoeffZero_two, taylorCoeffZero_three, taylorCoeffZero_four, ha2, ha3, ha4]
  exact ⟨rfl, by ring, by ring⟩

/-- **Starlike inverse logarithmic coefficients `Γ₁, Γ₂, Γ₃`.** Given
`f ∈ Complex.IsNormalizedAnalytic` with `dslope f 0 ≠ 0` on `Metric.ball (0 : ℂ) 1` and
holomorphic `u` agreeing with `logDerivNormalized f` on `Metric.ball (0 : ℂ) 1`, expresses
`invLogCoeff f 1, 2, 3` explicitly in terms of `u'(0)`, `u''(0)/2`, and `u'''(0)/6`. -/
theorem invLogCoeff_one_two_three_of_logDerivNormalized_eq {f u : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z = u z) :
    invLogCoeff f 1 = -deriv u 0 / 2 ∧
      invLogCoeff f 2 = (2 * (deriv u 0) ^ 2 - iteratedDeriv 2 u 0 / 2) / 4 ∧
      invLogCoeff f 3 =
        -(iteratedDeriv 3 u 0 / 6) / 6 + 3 / 4 * deriv u 0 * (iteratedDeriv 2 u 0 / 2) -
          3 / 4 * (deriv u 0) ^ 3 := by
  obtain ⟨ha2, ha3, ha4⟩ := coeff_two_three_four_of_logDerivNormalized_eq hf hne hu heq
  rw [hf.invLogCoeff_one_eq_taylorCoeffZero, hf.invLogCoeff_two_eq_taylorCoeffZero,
    hf.invLogCoeff_three, taylorCoeffZero_two, taylorCoeffZero_three, taylorCoeffZero_four,
    ha2, ha3, ha4]
  exact ⟨by ring, by ring, by ring⟩

/-- **Third-order Cayley–Schwarz Taylor coefficients.** For any normalized Carathéodory function
`h ∈ Complex.IsNormalizedCaratheodory`, expresses the first three Taylor coefficients of
`ω = cayleySchwarzMap h` explicitly in terms of `c₁ = h'(0)`, `c₂ = h''(0)/2`, and
`c₃ = h'''(0)/6`. -/
theorem coeff_one_two_three_cayleySchwarzMap {h : ℂ → ℂ} (hh : IsNormalizedCaratheodory h) :
    deriv (cayleySchwarzMap h) 0 = deriv h 0 / 2 ∧
      iteratedDeriv 2 (cayleySchwarzMap h) 0 / 2 =
        (iteratedDeriv 2 h 0 / 2) / 2 - (deriv h 0) ^ 2 / 4 ∧
      iteratedDeriv 3 (cayleySchwarzMap h) 0 / 6 =
        (iteratedDeriv 3 h 0 / 6) / 2 - deriv h 0 * (iteratedDeriv 2 h 0 / 2) / 2 +
          (deriv h 0) ^ 3 / 8 := by
  obtain ⟨hω_diff, hω0, hω_norm, hh_eq⟩ := hh.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap h
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh).1).1
  have hh0 : h 0 = 1 := (isNormalizedCaratheodory_iff.mp hh).2
  have hh_an := analyticAt_zero_of_diffOn_ball one_pos hh_diff
  have hω_an := analyticAt_zero_of_diffOn_ball one_pos hω_diff
  have h1sub_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have hmul_ev : (fun z ↦ h z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
    rw [hh_eq z hz, div_mul_cancel₀ _ h1ω]
  have hs1 := iteratedDeriv_mul_div_factorial_eq_sum hh_an h1sub_an hmul_ev 1
  have hs2 := iteratedDeriv_mul_div_factorial_eq_sum hh_an h1sub_an hmul_ev 2
  have hs3 := iteratedDeriv_mul_div_factorial_eq_sum hh_an h1sub_an hmul_ev 3
  have hsub_d : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k (fun z ↦ 1 - ω z) 0 = -iteratedDeriv k ω 0 := fun k hk ↦ by
    rw [iteratedDeriv_const_sub hk 1]
    exact iteratedDeriv_fun_neg k ω 0
  have hadd_d : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k (fun z ↦ 1 + ω z) 0 = iteratedDeriv k ω 0 := fun k hk ↦
    iteratedDeriv_const_add hk 1
  have hω0' : ω 0 = 0 := hω0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, hsub_d 1 le_rfl, hsub_d 2 (by decide), hsub_d 3 (by decide),
    hadd_d 1 le_rfl, hadd_d 2 (by decide), hadd_d 3 (by decide)] at hs1 hs2 hs3
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hh0, hω0'] at hs1 hs2 hs3
  norm_num [Nat.factorial] at hs1 hs2 hs3
  have hc1 : deriv ω 0 = deriv h 0 / 2 := by linear_combination hs1 / 2
  have hc2 : iteratedDeriv 2 ω 0 / 2 =
      (iteratedDeriv 2 h 0 / 2) / 2 - (deriv h 0) ^ 2 / 4 := by
    linear_combination hs2 / 2 - (deriv h 0 / 2) * hc1
  refine ⟨hc1, hc2, ?_⟩
  linear_combination hs3 / 2 - ((iteratedDeriv 2 h 0 / 2) / 2) * hc1 - (deriv h 0 / 2) * hc2

end ThirdOrderCoefficients

/-! ### Non-vacuity and negative witnesses -/

section Witnesses

/-- Positive witness: `id` is schlicht via starlike univalence
(`Complex.IsStarlikeOfOrder.isSchlicht`). -/
theorem isSchlicht_starlike_id : IsSchlicht id :=
  (isStarlikeOfOrder_id (α := 0) one_pos).isSchlicht le_rfl

/-- Positive witness: `ruscheweyhKernel (2 * (1 - α))` is schlicht for every `0 ≤ α < 1`. -/
theorem isSchlicht_ruscheweyhKernel_starlike {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsSchlicht (ruscheweyhKernel (2 * (1 - α))) :=
  (isStarlikeOfOrder_ruscheweyhKernel hα1).isSchlicht hα0

private lemma logDerivNormalized_koebeFun_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized koebeFun z = cayleyCaratheodoryKernel z := by
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hd_eq : Set.EqOn (dslope koebeFun 0) (fun w : ℂ ↦ 1 / (1 - w) ^ 2) (Metric.ball 0 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same]
      have h0 : HasDerivAt koebeFun 1 0 := by
        rw [koebeFun_def]
        have hden : HasDerivAt (fun t : ℂ ↦ (1 - t) ^ 2) (-2) 0 := by
          simpa using (((hasDerivAt_id' (0 : ℂ)).const_sub 1).fun_pow 2)
        simpa using ((hasDerivAt_id' (0 : ℂ)).fun_div hden (by norm_num)).congr_deriv (by ring)
      simpa using h0.deriv
    · rw [dslope_of_ne _ hw0, slope_def_field, koebeFun_zero, sub_zero, sub_zero, koebeFun_apply]
      field_simp [hw0]
  have hder : deriv (dslope koebeFun 0) z = 2 / (1 - z) ^ 3 := by
    rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
      simpa [mul_comm, mul_assoc] using (((hasDerivAt_id' z).const_sub 1).fun_pow 2)
    have hq := (hasDerivAt_const z (1 : ℂ)).div hden (pow_ne_zero 2 h1z)
    exact hq.deriv.trans (by field_simp [h1z]; ring)
  rw [logDerivNormalized_def, hder, hd_eq hz, cayleyCaratheodoryKernel_apply]
  field_simp [h1z]
  ring

/-- Exact logarithmic coefficients $\gamma_1, \gamma_2, \gamma_3$ of the Koebe function. -/
theorem logCoeff_koebeFun_one_two_three :
    logCoeff koebeFun 1 = 1 ∧ logCoeff koebeFun 2 = 1 / 2 ∧ logCoeff koebeFun 3 = 1 / 3 := by
  have hk := isStarlikeOfOrder_zero_koebeFun
  have hkA := isNormalizedHolomorphicOn_ball_iff.mp hk.1
  have hcar := (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1
  obtain ⟨h1, h2, h3⟩ := logCoeff_one_two_three_of_logDerivNormalized_eq hkA hk.2.1 hcar
    fun _ hz ↦ logDerivNormalized_koebeFun_eq hz
  have hc1 := iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hc2 := iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  have hc3 := iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 3) (by decide)
  rw [iteratedDeriv_one] at hc1
  norm_num [Nat.factorial] at hc1 hc2 hc3
  rw [hc1] at h1
  rw [hc2] at h2
  rw [hc3] at h3
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Exact inverse logarithmic coefficients $\Gamma_1, \Gamma_2, \Gamma_3$ of the Koebe function. -/
theorem invLogCoeff_koebeFun_one_two_three :
    invLogCoeff koebeFun 1 = -1 ∧ invLogCoeff koebeFun 2 = 3 / 2 ∧
      invLogCoeff koebeFun 3 = -10 / 3 := by
  have hk := isStarlikeOfOrder_zero_koebeFun
  have hkA := isNormalizedHolomorphicOn_ball_iff.mp hk.1
  have hcar := (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1
  obtain ⟨h1, h2, h3⟩ := invLogCoeff_one_two_three_of_logDerivNormalized_eq hkA hk.2.1 hcar
    fun _ hz ↦ logDerivNormalized_koebeFun_eq hz
  have hc1 := iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hc2 := iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  have hc3 := iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 3) (by decide)
  rw [iteratedDeriv_one] at hc1
  norm_num [Nat.factorial] at hc1 hc2 hc3
  rw [hc1] at h1 h2 h3
  rw [hc2] at h2 h3
  rw [hc3] at h3
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Negative witness: `z ↦ z + 2 * z ^ 2` is neither starlike of order `0` nor schlicht on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_isStarlikeOfOrder_add_two_mul_sq_isSchlicht :
    ¬ IsStarlikeOfOrder 0 (fun z : ℂ ↦ z + 2 * z ^ 2) ∧
      ¬ IsSchlicht (fun z : ℂ ↦ z + 2 * z ^ 2) := by
  refine ⟨not_isStarlikeOfOrder_add_two_mul_sq 0, fun hs ↦ ?_⟩
  have heq := hs.injOn (by rw [mem_ball_zero_iff]; norm_num : (-1 / 2 : ℂ) ∈ Metric.ball 0 1)
    (mem_ball_self one_pos) (by norm_num)
  norm_num at heq

end Witnesses

end Complex

