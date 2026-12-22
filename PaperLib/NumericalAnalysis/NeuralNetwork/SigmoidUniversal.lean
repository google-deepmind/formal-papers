module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Sigmoid Calculus, Cybenko Universal Approximation, and Separable Neural Networks

This module develops higher-order differential calculus for the logistic sigmoid `Real.sigmoid` and
its localized difference-of-sigmoids bump window, canonical single-hidden-layer feedforward
networks with univariate and multivariate Cybenko universal approximation theorems on compact sets,
a sharp depth-one affine non-universality lower bound, and tensor-product separable neural networks
(SPINNs) with smoothness, coordinate partial-derivative factorization, matrix-product Cartesian grid
evaluation, and compact-set universal approximation.

## Main declarations

- **Logistic sigmoid higher-order calculus (`namespace Real`)**:
  `Real.deriv_sigmoid_apply`, `Real.deriv_sigmoid_even`, `Real.deriv_sigmoid_zero`,
  `Real.deriv_sigmoid_pos`, `Real.deriv_sigmoid_le_quarter`, `Real.deriv_sigmoid_eq_quarter_iff`,
  `Real.deriv_sigmoid_lt_quarter_of_ne_zero`, `Real.deriv_sigmoid_strictAntiOn_Ici`,
  `Real.deriv_sigmoid_le_exp_neg_abs`, `Real.iteratedDeriv_two_sigmoid_eq`,
  `Real.iteratedDeriv_two_sigmoid_odd`, `Real.iteratedDeriv_two_sigmoid_zero`,
  `Real.iteratedDeriv_two_sigmoid_eq_zero_iff`, `Real.iteratedDeriv_three_sigmoid_eq`,
  `Real.iteratedDeriv_three_sigmoid_even`, `Real.iteratedDeriv_three_sigmoid_zero`,
  `Real.iteratedDeriv_three_sigmoid_eq_zero_iff`,
  `Real.iteratedDeriv_three_sigmoid_eq_zero_iff_abs`,
  `Real.iteratedDeriv_three_sigmoid_pos_root_iff`.
- **Difference-of-sigmoids bump window (`namespace Real`)**:
  `Real.sigmoidWindow`, `Real.sigmoidWindow_def`, `Real.sigmoidWindow_zero_left`,
  `Real.sigmoidWindow_pos`, `Real.sigmoidWindow_lt_one`, `Real.sigmoidWindow_symm`,
  `Real.hasDerivAt_sigmoidWindow`, `Real.deriv_sigmoidWindow`,
  `Real.sigmoidWindow_strictMonoOn_Iic`, `Real.sigmoidWindow_strictAntiOn_Ici`,
  `Real.sigmoidWindow_apply_self`, `Real.sigmoidWindow_apply_self_eq_tanh`,
  `Real.sigmoidWindow_lt_of_ne`, `Real.isMaxOn_sigmoidWindow_univ_iff`,
  `Real.sigmoidWindow_two_mul_lt`.
- **Single-hidden-layer networks and Cybenko universal approximation (`namespace NeuralNetwork`)**:
  `NeuralNetwork.contDiff_sigmoid'`, `NeuralNetwork.ANN.contDiff_realize_sigmoid`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidVec_sigmoid`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidScalar_sigmoid`,
  `NeuralNetwork.ANN.singleHiddenLayer`, `NeuralNetwork.ANN.realize_singleHiddenLayer`,
  `NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer`,
  `NeuralNetwork.ANN.singleHiddenLayer1D`, `NeuralNetwork.ANN.realize_singleHiddenLayer1D`,
  `NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc`,
  `NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact`,
  `NeuralNetwork.not_exists_affineLayer_approx_sq_Icc`.
- **Separable neural networks (`namespace NeuralNetwork`)**:
  `NeuralNetwork.SeparableANN`, `NeuralNetwork.SeparableANN.coordEval`,
  `NeuralNetwork.SeparableANN.eval`, `NeuralNetwork.SeparableANN.evalEuclid`,
  `NeuralNetwork.SeparableANN.contDiff_coordEval`, `NeuralNetwork.SeparableANN.contDiff_eval`,
  `NeuralNetwork.SeparableANN.contDiff_evalEuclid`, `NeuralNetwork.SeparableANN.eval2D`,
  `NeuralNetwork.SeparableANN.eval2D_eq_sum_mul`,
  `NeuralNetwork.SeparableANN.hasDerivAt_eval2D_fst`,
  `NeuralNetwork.SeparableANN.hasDerivAt_eval2D_snd`,
  `NeuralNetwork.SeparableANN.iteratedDeriv_two_eval2D_snd`,
  `NeuralNetwork.SeparableANN.coordFeatureMatrix`, `NeuralNetwork.SeparableANN.gridMatrix2D`,
  `NeuralNetwork.SeparableANN.gridMatrix2D_eq_mulTranspose`,
  `NeuralNetwork.exists_separableANN_sigmoid_approx_compact`,
  `NeuralNetwork.not_exists_separableANN_zero_approx_neg_one`.

## References

* Vasiliy A. Es'kin, Alexey O. Malkhanov, Mikhail E. Smorkalov, *Are Two Hidden Layers Still
  Enough for the Physics-Informed Neural Networks?*, arXiv:2412.19235 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### Higher-Order Calculus and Bump Windows of the Logistic Sigmoid -/

namespace Real

section FirstDeriv

/-- Pointwise Riccati derivative identity `deriv sigmoid x = sigmoid x * (1 - sigmoid x)`. -/
@[simp, grind =]
theorem deriv_sigmoid_apply (x : ℝ) : deriv sigmoid x = sigmoid x * (1 - sigmoid x) :=
  congrFun deriv_sigmoid x

/-- The derivative of `Real.sigmoid` is an even function. -/
theorem deriv_sigmoid_even (x : ℝ) : deriv sigmoid (-x) = deriv sigmoid x := by
  rw [deriv_sigmoid_apply, deriv_sigmoid_apply, sigmoid_neg]; ring

/-- At the origin, `deriv sigmoid 0 = 1 / 4`. -/
theorem deriv_sigmoid_zero : deriv sigmoid 0 = 1 / 4 := by
  rw [deriv_sigmoid_apply, sigmoid_zero]; norm_num

/-- The derivative of `Real.sigmoid` is strictly positive everywhere on `ℝ`. -/
theorem deriv_sigmoid_pos (x : ℝ) : 0 < deriv sigmoid x := by
  rw [deriv_sigmoid_apply]
  exact mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))

/-- Global upper bound `deriv sigmoid x ≤ 1 / 4` on `ℝ`. -/
theorem deriv_sigmoid_le_quarter (x : ℝ) : deriv sigmoid x ≤ 1 / 4 := by
  rw [deriv_sigmoid_apply]; nlinarith [sq_nonneg (sigmoid x - 1 / 2)]

/-- `deriv sigmoid x` attains its upper bound `1 / 4` if and only if `x = 0`. -/
theorem deriv_sigmoid_eq_quarter_iff {x : ℝ} : deriv sigmoid x = 1 / 4 ↔ x = 0 := by
  rw [deriv_sigmoid_apply]
  refine ⟨fun h ↦ sigmoid_injective ?_, ?_⟩
  · have hsq : (sigmoid x - 2⁻¹) ^ 2 = 0 := by linarith
    rw [sigmoid_zero]; linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl; rw [sigmoid_zero]; norm_num

/-- Strict global maximum of `deriv sigmoid` away from the origin: `deriv sigmoid x < 1 / 4`
whenever `x ≠ 0`. -/
theorem deriv_sigmoid_lt_quarter_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv sigmoid x < 1 / 4 :=
  lt_of_le_of_ne (deriv_sigmoid_le_quarter x) (mt deriv_sigmoid_eq_quarter_iff.mp hx)

/-- `deriv sigmoid` is strictly decreasing on `[0, ∞)`. -/
theorem deriv_sigmoid_strictAntiOn_Ici : StrictAntiOn (deriv sigmoid) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [deriv_sigmoid_apply, deriv_sigmoid_apply]
  have hx0 : (2⁻¹ : ℝ) ≤ sigmoid x := by rw [← sigmoid_zero]; exact sigmoid_le hx
  nlinarith [sigmoid_lt hxy]

/-- Exponential tail bound `deriv sigmoid x ≤ exp (-|x|)` for all `x : ℝ`. -/
theorem deriv_sigmoid_le_exp_neg_abs (x : ℝ) : deriv sigmoid x ≤ exp (-|x|) := by
  have hnonneg : ∀ y : ℝ, deriv sigmoid y ≤ exp (-y) := fun y ↦ by
    rw [deriv_sigmoid_apply, sigmoid_mul_one_sub_sigmoid]
    exact div_le_self (exp_pos (-y)).le (by nlinarith [exp_pos (-y)])
  rcases le_or_gt 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using hnonneg x
  · rw [← deriv_sigmoid_even x, abs_of_neg hx]; exact hnonneg (-x)

end FirstDeriv

section HigherDeriv

private lemma hasDerivAt_deriv_sigmoid (x : ℝ) :
    HasDerivAt (deriv sigmoid) (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) x := by
  rw [deriv_sigmoid]
  convert (hasDerivAt_sigmoid x).mul ((hasDerivAt_sigmoid x).const_sub 1) using 1
  ring

/-- Explicit polynomial representation of the second derivative of `Real.sigmoid`:
`iteratedDeriv 2 sigmoid x = sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)`. -/
theorem iteratedDeriv_two_sigmoid_eq (x : ℝ) :
    iteratedDeriv 2 sigmoid x = sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_sigmoid x).deriv

/-- The second derivative of `Real.sigmoid` is an odd function. -/
theorem iteratedDeriv_two_sigmoid_odd (x : ℝ) :
    iteratedDeriv 2 sigmoid (-x) = -iteratedDeriv 2 sigmoid x := by
  rw [iteratedDeriv_two_sigmoid_eq, iteratedDeriv_two_sigmoid_eq, sigmoid_neg]; ring

/-- Inflection value `iteratedDeriv 2 sigmoid 0 = 0`. -/
theorem iteratedDeriv_two_sigmoid_zero : iteratedDeriv 2 sigmoid 0 = 0 := by
  rw [iteratedDeriv_two_sigmoid_eq, sigmoid_zero]; norm_num

/-- `x = 0` is the unique inflection point where `iteratedDeriv 2 sigmoid x = 0`. -/
theorem iteratedDeriv_two_sigmoid_eq_zero_iff {x : ℝ} :
    iteratedDeriv 2 sigmoid x = 0 ↔ x = 0 := by
  rw [iteratedDeriv_two_sigmoid_eq]
  have hpos : sigmoid x * (1 - sigmoid x) ≠ 0 :=
    (mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))).ne'
  rw [mul_eq_zero, or_iff_right hpos]
  refine ⟨fun h ↦ sigmoid_injective (by rw [sigmoid_zero]; linarith), ?_⟩
  rintro rfl; rw [sigmoid_zero]; norm_num

private lemma hasDerivAt_iteratedDeriv_two_sigmoid (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 sigmoid)
      (sigmoid x * (1 - sigmoid x) * (1 - 6 * sigmoid x + 6 * sigmoid x ^ 2)) x := by
  rw [funext iteratedDeriv_two_sigmoid_eq]
  have hs := hasDerivAt_sigmoid x
  have h1 : HasDerivAt (fun y ↦ sigmoid y * (1 - sigmoid y))
      (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) x := by
    convert hs.mul (hs.const_sub 1) using 1; ring
  have h2 : HasDerivAt (fun y ↦ 1 - 2 * sigmoid y)
      (-(2 * (sigmoid x * (1 - sigmoid x)))) x := by
    simpa using (hs.const_mul 2).const_sub 1
  convert h1.mul h2 using 1; ring

/-- Explicit polynomial representation of the third derivative of `Real.sigmoid`:
`iteratedDeriv 3 sigmoid x =
sigmoid x * (1 - sigmoid x) * (1 - 6 * sigmoid x + 6 * sigmoid x ^ 2)`. -/
theorem iteratedDeriv_three_sigmoid_eq (x : ℝ) :
    iteratedDeriv 3 sigmoid x =
      sigmoid x * (1 - sigmoid x) * (1 - 6 * sigmoid x + 6 * sigmoid x ^ 2) := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_sigmoid x).deriv

/-- The third derivative of `Real.sigmoid` is an even function. -/
theorem iteratedDeriv_three_sigmoid_even (x : ℝ) :
    iteratedDeriv 3 sigmoid (-x) = iteratedDeriv 3 sigmoid x := by
  rw [iteratedDeriv_three_sigmoid_eq, iteratedDeriv_three_sigmoid_eq, sigmoid_neg]; ring

/-- Value of the third derivative of `Real.sigmoid` at the origin: `-1 / 8`. -/
theorem iteratedDeriv_three_sigmoid_zero : iteratedDeriv 3 sigmoid 0 = -1 / 8 := by
  rw [iteratedDeriv_three_sigmoid_eq, sigmoid_zero]; norm_num

private lemma sqrt_three_bounds : 1 < √3 ∧ √3 < 2 :=
  ⟨by rw [← sqrt_one]; exact sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)]]; exact
     sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma upper_root_ratio_eq :
    ((3 + √3) / 6) / (1 - (3 + √3) / 6) = 2 + √3 := by
  obtain ⟨_, h2⟩ := sqrt_three_bounds
  have hsq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hden : 1 - (3 + √3) / 6 ≠ 0 := by linarith
  rw [div_eq_iff hden]
  nlinarith

/-- Exact root characterization of the third derivative of `Real.sigmoid`:
`iteratedDeriv 3 sigmoid x = 0 ↔ x = log (2 + √3) ∨ x = -log (2 + √3)`. -/
theorem iteratedDeriv_three_sigmoid_eq_zero_iff {x : ℝ} :
    iteratedDeriv 3 sigmoid x = 0 ↔ x = log (2 + √3) ∨ x = -log (2 + √3) := by
  have hsq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [iteratedDeriv_three_sigmoid_eq] at h
    have hpos : sigmoid x * (1 - sigmoid x) ≠ 0 :=
      (mul_pos (sigmoid_pos x) (sub_pos.mpr (sigmoid_lt_one x))).ne'
    have hquad : 1 - 6 * sigmoid x + 6 * sigmoid x ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hpos
    have hsq_eq : (6 * sigmoid x - 3) ^ 2 = √3 ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hplus | hminus
    · left
      have hs : sigmoid x = (3 + √3) / 6 := by linarith
      rw [← log_sigmoid_div_one_sub x, hs, upper_root_ratio_eq]
    · right
      have hs : sigmoid (-x) = (3 + √3) / 6 := by rw [sigmoid_neg]; linarith
      have hnx : -x = log (2 + √3) := by
        rw [← log_sigmoid_div_one_sub (-x), hs, upper_root_ratio_eq]
      linarith
  · have hroot : iteratedDeriv 3 sigmoid (log (2 + √3)) = 0 := by
      obtain ⟨h1, h2⟩ := sqrt_three_bounds
      have hsig : sigmoid (log (2 + √3)) = (3 + √3) / 6 := by
        rw [← upper_root_ratio_eq]
        exact sigmoid_log_div_one_sub (by linarith) (by linarith)
      rw [iteratedDeriv_three_sigmoid_eq, hsig]
      nlinarith
    rintro (rfl | rfl)
    · exact hroot
    · rw [iteratedDeriv_three_sigmoid_even]; exact hroot

/-- Symmetric absolute-value form of the third-derivative zero set:
`iteratedDeriv 3 sigmoid x = 0 ↔ |x| = log (2 + √3)`. -/
theorem iteratedDeriv_three_sigmoid_eq_zero_iff_abs {x : ℝ} :
    iteratedDeriv 3 sigmoid x = 0 ↔ |x| = log (2 + √3) := by
  obtain ⟨h1, _⟩ := sqrt_three_bounds
  rw [iteratedDeriv_three_sigmoid_eq_zero_iff, abs_eq (log_pos (by linarith)).le]

/-- On `(0, ∞)`, `log (2 + √3)` is the unique root of `iteratedDeriv 3 sigmoid`. -/
theorem iteratedDeriv_three_sigmoid_pos_root_iff {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 sigmoid x = 0 ↔ x = log (2 + √3) := by
  rw [iteratedDeriv_three_sigmoid_eq_zero_iff_abs, abs_of_pos hx]

end HigherDeriv

/-! ### Difference-of-Sigmoids Bump Window -/

section SigmoidWindow

/-- Localized bump window `ψ_δ(x) = sigmoid x - sigmoid (x - 2 * δ)` formed by subtracting a
`2 * δ`-shifted logistic sigmoid from `sigmoid`. -/
noncomputable def sigmoidWindow (δ x : ℝ) : ℝ :=
  sigmoid x - sigmoid (x - 2 * δ)

/-- Definitional expansion of `Real.sigmoidWindow`. -/
lemma sigmoidWindow_def (δ x : ℝ) :
    sigmoidWindow δ x = sigmoid x - sigmoid (x - 2 * δ) := rfl

@[simp, grind =]
lemma sigmoidWindow_zero_left (x : ℝ) : sigmoidWindow 0 x = 0 := by
  simp [sigmoidWindow_def]

/-- For `0 < δ`, `sigmoidWindow δ x` is strictly positive everywhere on `ℝ`. -/
theorem sigmoidWindow_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < sigmoidWindow δ x := by
  rw [sigmoidWindow_def, sub_pos]; exact sigmoid_lt (by linarith)

/-- For all `δ, x : ℝ`, `sigmoidWindow δ x < 1`. -/
theorem sigmoidWindow_lt_one (δ x : ℝ) : sigmoidWindow δ x < 1 := by
  rw [sigmoidWindow_def]; linarith [sigmoid_lt_one x, sigmoid_pos (x - 2 * δ)]

/-- Reflection symmetry of `sigmoidWindow δ` around its center `x = δ`:
`sigmoidWindow δ (δ + t) = sigmoidWindow δ (δ - t)`. -/
@[grind =]
theorem sigmoidWindow_symm (δ t : ℝ) :
    sigmoidWindow δ (δ + t) = sigmoidWindow δ (δ - t) := by
  rw [sigmoidWindow_def, sigmoidWindow_def, show δ + t - 2 * δ = t - δ by ring]
  have h1 : sigmoid (δ - t) = 1 - sigmoid (t - δ) := by
    simpa [sub_eq_add_neg, add_comm] using sigmoid_neg (t - δ)
  have h2 : sigmoid (δ - t - 2 * δ) = 1 - sigmoid (δ + t) := by
    rw [show δ - t - 2 * δ = -(δ + t) by ring, sigmoid_neg]
  linarith

/-- Pointwise derivative `HasDerivAt` of `sigmoidWindow δ`. -/
theorem hasDerivAt_sigmoidWindow (δ x : ℝ) :
    HasDerivAt (sigmoidWindow δ) (deriv sigmoid x - deriv sigmoid (x - 2 * δ)) x := by
  have h1 := hasDerivAt_sigmoid x
  have h2 := (hasDerivAt_sigmoid (x - 2 * δ)).comp x ((hasDerivAt_id' x).sub_const (2 * δ))
  convert h1.sub h2 using 1
  · rfl
  · rw [deriv_sigmoid_apply, deriv_sigmoid_apply]; ring

/-- Derivative of `sigmoidWindow δ` at `x`. -/
@[simp, grind =]
theorem deriv_sigmoidWindow (δ x : ℝ) :
    deriv (sigmoidWindow δ) x = deriv sigmoid x - deriv sigmoid (x - 2 * δ) :=
  (hasDerivAt_sigmoidWindow δ x).deriv

private lemma continuous_sigmoidWindow (δ : ℝ) : Continuous (sigmoidWindow δ) := by
  rw [funext (sigmoidWindow_def δ)]; fun_prop

private lemma deriv_sigmoid_abs (u : ℝ) : deriv sigmoid |u| = deriv sigmoid u := by
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  exact deriv_sigmoid_even u

/-- For `0 < δ`, `sigmoidWindow δ` is strictly increasing on `(-∞, δ]`. -/
theorem sigmoidWindow_strictMonoOn_Iic {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (sigmoidWindow δ) (Set.Iic δ) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic δ) (continuous_sigmoidWindow δ).continuousOn
    fun x hx ↦ ?_
  rw [interior_Iic] at hx
  have hlt : x < δ := hx
  have habs : |x| < |x - 2 * δ| := by rw [← sq_lt_sq]; nlinarith
  have hd := deriv_sigmoid_strictAntiOn_Ici (abs_nonneg x) (abs_nonneg (x - 2 * δ)) habs
  rw [deriv_sigmoid_abs, deriv_sigmoid_abs] at hd
  rw [deriv_sigmoidWindow]; linarith

/-- For `0 < δ`, `sigmoidWindow δ` is strictly decreasing on `[δ, ∞)`. -/
theorem sigmoidWindow_strictAntiOn_Ici {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (sigmoidWindow δ) (Set.Ici δ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici δ) (continuous_sigmoidWindow δ).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hgt : δ < x := hx
  have habs : |x - 2 * δ| < |x| := by rw [← sq_lt_sq]; nlinarith
  have hd := deriv_sigmoid_strictAntiOn_Ici (abs_nonneg (x - 2 * δ)) (abs_nonneg x) habs
  rw [deriv_sigmoid_abs, deriv_sigmoid_abs] at hd
  rw [deriv_sigmoidWindow]; linarith

/-- Peak value of `sigmoidWindow δ` at its center `x = δ`:
`sigmoidWindow δ δ = 2 * sigmoid δ - 1`. -/
@[grind =]
theorem sigmoidWindow_apply_self (δ : ℝ) : sigmoidWindow δ δ = 2 * sigmoid δ - 1 := by
  rw [sigmoidWindow_def, show δ - 2 * δ = -δ by ring, sigmoid_neg]; ring

/-- Hyperbolic tangent representation of the peak value:
`sigmoidWindow δ δ = tanh (δ / 2)`. -/
theorem sigmoidWindow_apply_self_eq_tanh (δ : ℝ) :
    sigmoidWindow δ δ = tanh (δ / 2) := by
  rw [sigmoidWindow_apply_self, sigmoid_def, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have h1 : 1 + exp (-δ) ≠ 0 := by positivity
  have h2 : exp (δ / 2) + exp (-(δ / 2)) ≠ 0 := by positivity
  have hexp : exp (-(δ / 2)) * exp (-(δ / 2)) = exp (-δ) := by rw [← exp_add]; ring_nf
  have hprod : exp (δ / 2) * exp (-(δ / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  field_simp [h1, h2]
  linear_combination 2 * exp (δ / 2) * hexp - 2 * exp (-(δ / 2)) * hprod

/-- For `0 < δ`, `sigmoidWindow δ` is strictly smaller than its peak `sigmoidWindow δ δ` at every
point `x ≠ δ`. -/
theorem sigmoidWindow_lt_of_ne {δ x : ℝ} (hδ : 0 < δ) (hx : x ≠ δ) :
    sigmoidWindow δ x < sigmoidWindow δ δ := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact sigmoidWindow_strictMonoOn_Iic hδ hlt.le le_rfl hlt
  · exact sigmoidWindow_strictAntiOn_Ici hδ le_rfl hgt.le hgt

/-- For `0 < δ`, `x = δ` is the unique global maximizer of `sigmoidWindow δ` on `ℝ`. -/
theorem isMaxOn_sigmoidWindow_univ_iff {δ x : ℝ} (hδ : 0 < δ) :
    IsMaxOn (sigmoidWindow δ) Set.univ x ↔ x = δ := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hx
    have hle : sigmoidWindow δ δ ≤ sigmoidWindow δ x := hmax (Set.mem_univ δ)
    linarith [sigmoidWindow_lt_of_ne hδ hx]
  · rintro rfl y _
    rcases eq_or_ne y x with rfl | hy
    · exact le_rfl
    · exact (sigmoidWindow_lt_of_ne hδ hy).le

/-- Shoulder decay witness: for `0 < δ`, `sigmoidWindow δ (2 * δ) < sigmoidWindow δ δ`. -/
theorem sigmoidWindow_two_mul_lt {δ : ℝ} (hδ : 0 < δ) :
    sigmoidWindow δ (2 * δ) < sigmoidWindow δ δ :=
  sigmoidWindow_lt_of_ne hδ (by linarith)

end SigmoidWindow

end Real

/-! ### Single-Hidden-Layer Networks and Cybenko Universal Approximation -/

namespace NeuralNetwork

section SigmoidSmoothness

/-- `Real.sigmoid` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`
(including `k = ∞` and `k = ω`). -/
theorem contDiff_sigmoid' {k : WithTop ℕ∞} : ContDiff ℝ k Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- Every `Real.sigmoid`-activated network realization `Φ.realize Real.sigmoid` is `C^k` for every
`k : WithTop ℕ∞`. -/
theorem ANN.contDiff_realize_sigmoid (Φ : ANN) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Φ.realize Real.sigmoid) :=
  Φ.contDiff_realize contDiff_sigmoid'

/-- Every `Real.sigmoid`-activated Euclidean vector realization is `C^k` for every
`k : WithTop ℕ∞`. -/
theorem ANN.contDiff_realizeEuclidVec_sigmoid (Φ : ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    ContDiff ℝ k (Φ.realizeEuclidVec Real.sigmoid hin hout) :=
  Φ.contDiff_realizeEuclidVec contDiff_sigmoid' hin hout

/-- Every `Real.sigmoid`-activated Euclidean scalar realization is `C^k` for every
`k : WithTop ℕ∞`. -/
theorem ANN.contDiff_realizeEuclidScalar_sigmoid (Φ : ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (Φ.realizeEuclidScalar Real.sigmoid hin hout) :=
  Φ.contDiff_realizeEuclidScalar contDiff_sigmoid' hin hout

end SigmoidSmoothness

section SingleHiddenLayer

namespace ANN

/-- Canonical single-hidden-layer scalar-output feedforward network (`ℝ^d → ℝ^N → ℝ^1`) with
hidden weight matrix `W₁`, hidden bias `b₁`, readout weight vector `w₂`, and scalar readout bias
`b₂`. -/
def singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
    (w₂ : Fin N → ℝ) (b₂ : ℝ) : ANN :=
  ⟨d, 1, ANNChain.cons ⟨W₁, b₁⟩
    (ANNChain.single ⟨Matrix.of fun _ k ↦ w₂ k, fun _ ↦ b₂⟩)⟩

lemma singleHiddenLayer_def {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ)
    (b₂ : ℝ) :
    singleHiddenLayer W₁ b₁ w₂ b₂ =
      ⟨d, 1, ANNChain.cons ⟨W₁, b₁⟩
        (ANNChain.single ⟨Matrix.of fun _ k ↦ w₂ k, fun _ ↦ b₂⟩)⟩ := rfl

@[simp, grind =] lemma inDim_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : (singleHiddenLayer W₁ b₁ w₂ b₂).inDim = d := rfl

@[simp, grind =] lemma outDim_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : (singleHiddenLayer W₁ b₁ w₂ b₂).outDim = 1 := rfl

/-- Output dimension of `ANN.singleHiddenLayer` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroOutDimSingleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : NeZero (singleHiddenLayer W₁ b₁ w₂ b₂).outDim :=
  ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma length_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : (singleHiddenLayer W₁ b₁ w₂ b₂).length = 2 := rfl

@[simp, grind =] lemma hiddenLength_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : (singleHiddenLayer W₁ b₁ w₂ b₂).hiddenLength = 1 := rfl

@[simp, grind =] lemma dims_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : (singleHiddenLayer W₁ b₁ w₂ b₂).dims = [d, N, 1] := rfl

@[simp, grind =] lemma paramCount_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleHiddenLayer W₁ b₁ w₂ b₂).paramCount = N * (d + 1) + (N + 1) := by
  simp [singleHiddenLayer_def]

/-- Coordinate scalar realization of `ANN.singleHiddenLayer`. -/
@[simp, grind =]
theorem realize_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (singleHiddenLayer W₁ b₁ w₂ b₂).realize a x 0 =
      ∑ k : Fin N, w₂ k * a ((W₁.mulVec x) k + b₁ k) + b₂ := rfl

/-- Euclidean scalar realization of `ANN.singleHiddenLayer`. -/
@[grind =]
theorem realizeEuclidScalar_singleHiddenLayer {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar a rfl rfl x =
      ∑ k : Fin N, w₂ k * a ((W₁.mulVec x.ofLp) k + b₁ k) + b₂ :=
  realize_singleHiddenLayer W₁ b₁ w₂ b₂ a x.ofLp

/-- Univariate (`1D → 1D`) canonical single-hidden-layer network with hidden weights `w₁`, hidden
biases `b₁`, readout weights `w₂`, and scalar readout bias `b₂`. -/
def singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : ANN :=
  singleHiddenLayer (Matrix.of fun k (_ : Fin 1) ↦ w₁ k) b₁ w₂ b₂

lemma singleHiddenLayer1D_def {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    singleHiddenLayer1D w₁ b₁ w₂ b₂ =
      singleHiddenLayer (Matrix.of fun k (_ : Fin 1) ↦ w₁ k) b₁ w₂ b₂ := rfl

@[simp, grind =] lemma inDim_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleHiddenLayer1D w₁ b₁ w₂ b₂).inDim = 1 := rfl

/-- Input dimension of `ANN.singleHiddenLayer1D` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroInDimSingleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    NeZero (singleHiddenLayer1D w₁ b₁ w₂ b₂).inDim := ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma outDim_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleHiddenLayer1D w₁ b₁ w₂ b₂).outDim = 1 := rfl

/-- Output dimension of `ANN.singleHiddenLayer1D` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroOutDimSingleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    NeZero (singleHiddenLayer1D w₁ b₁ w₂ b₂).outDim := ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma length_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleHiddenLayer1D w₁ b₁ w₂ b₂).length = 2 := rfl

@[simp, grind =] lemma dims_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleHiddenLayer1D w₁ b₁ w₂ b₂).dims = [1, N, 1] := rfl

/-- Evaluation formula for `ANN.singleHiddenLayer1D`:
`∑ k : Fin N, w₂ k * a (w₁ k * x 0 + b₁ k) + b₂`. -/
@[simp, grind =]
theorem realize_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
    (a : ℝ → ℝ) (x : Fin (singleHiddenLayer1D w₁ b₁ w₂ b₂).inDim → ℝ) :
    (singleHiddenLayer1D w₁ b₁ w₂ b₂).realize a x 0 =
      ∑ k : Fin N, w₂ k * a (w₁ k * x 0 + b₁ k) + b₂ := by
  change ∑ k : Fin N, w₂ k * a ((∑ j : Fin 1, w₁ k * x j) + b₁ k) + b₂ = _
  refine congrArg (· + b₂) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Fin.sum_univ_one]
  rfl

end ANN

end SingleHiddenLayer

section UniversalApproximation

private lemma sigmoid_neg_lt_inv {u : ℝ} (hu : 0 < u) : Real.sigmoid (-u) < u⁻¹ := by
  rw [Real.sigmoid_def, neg_neg, inv_lt_inv₀ (by positivity) hu]
  linarith [Real.add_one_le_exp u]

private lemma near_far_sum_lt {N m : ℕ} (hm_lt : m < N) {δ : ℝ} (hδ : 0 < δ)
    (term : Fin N → ℝ) (hnear : ∀ k : Fin N, |term k| ≤ δ)
    (hfar : ∀ k : Fin N, (k : ℕ) ≠ m → (k : ℕ) ≠ m + 1 → |term k| ≤ δ * ((N : ℝ) + 1)⁻¹) :
    |∑ k : Fin N, term k| < 3 * δ := by
  let nearSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦
    (k : ℕ) = m ∨ (k : ℕ) = m + 1
  let farSet : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦
    ¬ ((k : ℕ) = m ∨ (k : ℕ) = m + 1)
  have hnear_card : nearSet.card ≤ 2 := by
    let mFin : Fin N := ⟨m, hm_lt⟩
    by_cases hm1 : m + 1 < N
    · refine (Finset.card_le_card (s := nearSet) (t := {mFin, ⟨m + 1, hm1⟩}) fun k hk ↦ ?_).trans
        Finset.card_le_two
      simpa [nearSet, Fin.ext_iff] using hk
    · refine (Finset.card_le_card (s := nearSet) (t := {mFin}) fun k hk ↦ ?_).trans (by simp)
      simp only [nearSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_singleton, Fin.ext_iff]
      have hk_lt : (k : ℕ) < N := k.isLt
      rcases hk with hk | hk <;> [exact hk; omega]
  have hnear_bound : |∑ k ∈ nearSet, term k| ≤ 2 * δ := by
    have hc : (nearSet.card : ℝ) ≤ 2 := by exact_mod_cast hnear_card
    calc
      |∑ k ∈ nearSet, term k| ≤ ∑ k ∈ nearSet, |term k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ nearSet, δ := Finset.sum_le_sum fun k _ ↦ hnear k
      _ = (nearSet.card : ℝ) * δ := by simp
      _ ≤ 2 * δ := by nlinarith
  have hfar_bound : |∑ k ∈ farSet, term k| < δ := by
    have hcard_far : (farSet.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    calc
      |∑ k ∈ farSet, term k| ≤ ∑ k ∈ farSet, |term k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ farSet, δ * ((N : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun k hk ↦ by
        simp only [farSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
        exact hfar k hk.1 hk.2
      _ = (farSet.card : ℝ) * (δ * ((N : ℝ) + 1)⁻¹) := by simp
      _ ≤ (N : ℝ) * (δ * ((N : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_right hcard_far (by positivity)
      _ < ((N : ℝ) + 1) * (δ * ((N : ℝ) + 1)⁻¹) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δ := by field_simp [hne]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin N ↦ (k : ℕ) = m ∨ (k : ℕ) = m + 1) term]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hnear_bound hfar_bound).trans_eq
    (by ring))

/-- **1D Sigmoid Universal Approximation Theorem**: every continuous function `f : ℝ → ℝ` on a
compact interval `Set.Icc a b` can be uniformly approximated within any `ε > 0` by a
`Real.sigmoid`-activated single-hidden-layer network `ANN.singleHiddenLayer1D`. -/
theorem exists_singleHiddenLayer1D_sigmoid_approx_Icc {a b ε : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hε : 0 < ε) :
    ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ Set.Icc a b,
        |(ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize Real.sigmoid (fun _ ↦ x) 0 - f x| < ε := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · exact ⟨0, 0, 0, 0, 0, fun _ hx ↦ False.elim (not_le_of_gt hba (hx.1.trans hx.2))⟩
  · refine ⟨0, 0, 0, 0, f b, fun x hx ↦ ?_⟩
    obtain rfl : x = b := le_antisymm hx.2 hx.1
    rw [ANN.realize_singleHiddenLayer1D]
    simpa using hε
  · obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
    have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos (sub_pos.mpr hab) hη).trans hN)
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let h : ℝ := (b - a) / (N : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_real
    have hh_lt : h < η :=
      (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hη).mp hN |>.trans_eq (mul_comm (N : ℝ) η))
    let node : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN_real.ne'
    have hnode_mem : ∀ k ≤ N, node k ∈ Set.Icc a b := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      exact ⟨by dsimp [node]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [node]; nlinarith⟩
    have hstep_lt : ∀ k < N, |f (node (k + 1)) - f (node k)| < ε / 4 := fun k hk ↦ by
      have hdist : dist (node (k + 1)) (node k) < η := by
        rw [Real.dist_eq, show node (k + 1) - node k = h by dsimp [node]; push_cast; ring,
          abs_of_pos hh_pos]
        exact hh_lt
      simpa [Real.dist_eq] using hmod (node (k + 1)) (hnode_mem (k + 1) hk)
        (node k) (hnode_mem k hk.le) hdist
    let α : ℝ := ((N : ℝ) + 1) / h
    have hα_pos : 0 < α := div_pos (by positivity) hh_pos
    have hαh : α * h = (N : ℝ) + 1 := div_mul_cancel₀ ((N : ℝ) + 1) hh_pos.ne'
    have hsig_tail : Real.sigmoid (-(α * h)) < ((N : ℝ) + 1)⁻¹ :=
      (sigmoid_neg_lt_inv (by positivity)).trans_eq (congrArg Inv.inv hαh)
    refine ⟨N, fun _ ↦ α, fun k ↦ -α * node k,
      fun k ↦ f (node ((k : ℕ) + 1)) - f (node k), f (node 0), fun x hx ↦ ?_⟩
    simp only [ANN.realize_singleHiddenLayer1D]
    let m : ℕ := min (N - 1) ⌊(x - a) / h⌋₊
    have hm_lt : m < N := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN_pos Nat.one_pos)
    have hxm_lo : node m ≤ x := by
      dsimp [m, node]
      have hfl : ((min (N - 1) ⌊(x - a) / h⌋₊ : ℕ) : ℝ) ≤ (x - a) / h :=
        (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le))
      linarith [(le_div_iff₀ hh_pos).mp hfl]
    have hxm_hi : x ≤ node (m + 1) := by
      dsimp [m, node]
      rcases le_or_gt (N - 1) ⌊(x - a) / h⌋₊ with hmin | hmin
      · rw [min_eq_left hmin, Nat.sub_add_cancel hN_pos]; linarith [hx.2]
      · rw [min_eq_right hmin.le]
        have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((x - a) / h))
        push_cast; linarith
    have hfx_near : |f (node (m + 1)) - f x| < ε / 4 := by
      have hdist : dist (node (m + 1)) x < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxm_hi)]
        have : node (m + 1) - node m = h := by dsimp [node]; push_cast; ring
        exact lt_of_le_of_lt (by linarith) hh_lt
      simpa [Real.dist_eq] using hmod (node (m + 1)) (hnode_mem (m + 1) hm_lt) x hx hdist
    have htele : f (node 0) +
        ∑ k : Fin N, (if (k : ℕ) ≤ m then f (node ((k : ℕ) + 1)) - f (node k) else 0) =
          f (node (m + 1)) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ if k ≤ m then f (node (k + 1)) - f (node k) else 0) N, ← Finset.sum_filter]
      have hflt : (Finset.range N).filter (· ≤ m) = Finset.range (m + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun ⟨_, hkm⟩ ↦ hkm, fun hkm ↦ ⟨Nat.lt_of_le_of_lt hkm hm_lt, hkm⟩⟩
      rw [hflt, Finset.sum_range_sub (fun k ↦ f (node k)) (m + 1)]; ring
    let term : Fin N → ℝ := fun k ↦
      (f (node ((k : ℕ) + 1)) - f (node k)) *
        (Real.sigmoid (α * (x - node k)) - if (k : ℕ) ≤ m then 1 else 0)
    have hdiff_eq :
        (∑ k : Fin N, (f (node ((k : ℕ) + 1)) - f (node k)) *
          Real.sigmoid (α * x + -α * node k) + f (node 0)) - f (node (m + 1)) =
          ∑ k : Fin N, term k := by
      rw [← htele]
      calc
        _ = ∑ k : Fin N,
              ((f (node ((k : ℕ) + 1)) - f (node k)) * Real.sigmoid (α * x + -α * node k) -
                if (k : ℕ) ≤ m then f (node ((k : ℕ) + 1)) - f (node k) else 0) := by
            rw [Finset.sum_sub_distrib]; ring
        _ = ∑ k : Fin N, term k := Finset.sum_congr rfl fun k _ ↦ by
            dsimp [term]
            rw [show α * x + -α * node k = α * (x - node k) by ring]
            split_ifs <;> ring
    have hterm_near : ∀ k : Fin N, |term k| ≤ ε / 4 := fun k ↦ by
      dsimp [term]; rw [abs_mul]
      have h2 : |Real.sigmoid (α * (x - node k)) - if (k : ℕ) ≤ m then 1 else 0| ≤ 1 := by
        split_ifs
        · rw [abs_of_neg (sub_neg.mpr (Real.sigmoid_lt_one _))]
          linarith [Real.sigmoid_pos (α * (x - node k))]
        · rw [sub_zero, abs_of_pos (Real.sigmoid_pos _)]; exact Real.sigmoid_le_one _
      exact (mul_le_mul (hstep_lt k k.isLt).le h2 (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have hterm_far : ∀ k : Fin N, (k : ℕ) ≠ m → (k : ℕ) ≠ m + 1 →
        |term k| ≤ (ε / 4) * ((N : ℝ) + 1)⁻¹ := fun k hkm hkm1 ↦ by
      dsimp [term]; rw [abs_mul]
      refine mul_le_mul (hstep_lt k k.isLt).le ?_ (abs_nonneg _) (by positivity)
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · simp only [hlt.le, ↓reduceIte]
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.sigmoid_lt_one _)), ← Real.sigmoid_neg]
        have hle_node : node ((k : ℕ) + 1) ≤ node m := by
          dsimp [node]; nlinarith [Nat.cast_le (α := ℝ).mpr (hlt : (k : ℕ) + 1 ≤ m)]
        have hstep_node : node ((k : ℕ) + 1) - node k = h := by dsimp [node]; push_cast; ring
        exact (Real.sigmoid_le (by nlinarith)).trans hsig_tail.le
      · simp only [not_le.mpr hgt, ↓reduceIte, sub_zero, abs_of_pos (Real.sigmoid_pos _)]
        have hk2 : m + 2 ≤ (k : ℕ) := by omega
        have hle_node : node (m + 2) ≤ node k := by
          dsimp [node]; nlinarith [Nat.cast_le (α := ℝ).mpr hk2]
        have hstep_node : node (m + 2) - node (m + 1) = h := by dsimp [node]; push_cast; ring
        exact (Real.sigmoid_le (by nlinarith)).trans hsig_tail.le
    have htot : |∑ k : Fin N, term k| < 3 * (ε / 4) :=
      near_far_sum_lt hm_lt (by positivity) term hterm_near hterm_far
    let gVal := ∑ k : Fin N, (f (node ((k : ℕ) + 1)) - f (node k)) *
      Real.sigmoid (α * x + -α * node k) + f (node 0)
    calc
      |gVal - f x| = |(gVal - f (node (m + 1))) + (f (node (m + 1)) - f x)| := by ring_nf
      _ ≤ |gVal - f (node (m + 1))| + |f (node (m + 1)) - f x| := abs_add_le _ _
      _ = |∑ k : Fin N, term k| + |f (node (m + 1)) - f x| := by rw [hdiff_eq]
      _ < 3 * (ε / 4) + ε / 4 := add_lt_add htot hfx_near
      _ = ε := by ring

/-! #### Shared Stone–Weierstrass Linear-Span Approximation Bridge -/

private lemma mul_mem_span_of_gens {X : Type*} [TopologicalSpace X] {G : Set C(X, ℝ)}
    (hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G)
    {p q : C(X, ℝ)} (hp : p ∈ Submodule.span ℝ G) (hq : q ∈ Submodule.span ℝ G) :
    p * q ∈ Submodule.span ℝ G := by
  induction hp using Submodule.span_induction with
  | mem g₁ hg₁ =>
    induction hq using Submodule.span_induction with
    | mem g₂ hg₂ => exact hmul g₁ hg₁ g₂ hg₂
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

private lemma exists_approx_compact_of_span_gens {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K)
    {F : Set (E → ℝ)} (hF_zero : (0 : E → ℝ) ∈ F)
    (hF_add : ∀ {u v : E → ℝ}, u ∈ F → v ∈ F → u + v ∈ F)
    (hF_smul : ∀ (c : ℝ) {u : E → ℝ}, u ∈ F → c • u ∈ F)
    (G : Set C(K, ℝ)) (hone : (1 : C(K, ℝ)) ∈ Submodule.span ℝ G)
    (hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G)
    (hsep : ∀ x y : K, x ≠ y → ∃ g ∈ Submodule.span ℝ G, g x ≠ g y)
    (hgen : ∀ g ∈ G, ∀ δ > 0, ∃ u ∈ F, ∀ x : K, |u x.val - g x| < δ)
    {f : E → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ F, ∀ x ∈ K, |u x - f x| < ε := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, hF_zero, fun _ hx ↦ False.elim hx⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let A : Subalgebra ℝ C(K, ℝ) :=
      (Submodule.span ℝ G).toSubalgebra hone fun _ _ ha hb ↦ mul_mem_span_of_gens hmul ha hb
    have hA_sep : A.SeparatesPoints := fun x y hxy ↦ by
      obtain ⟨g, hg, hne⟩ := hsep x y hxy
      exact ⟨g, ⟨g, hg, rfl⟩, hne⟩
    let approx : C(K, ℝ) → Prop := fun g ↦ ∀ δ > 0, ∃ u ∈ F, ∀ x : K, |u x.val - g x| < δ
    have hspan : ∀ p ∈ Submodule.span ℝ G, approx p := fun p hp ↦ by
      induction hp using Submodule.span_induction with
      | mem g hg => exact hgen g hg
      | zero => exact fun δ hδ ↦ ⟨0, hF_zero, fun _ ↦ by simpa using hδ⟩
      | add _ _ _ _ ih₁ ih₂ =>
        intro δ hδ
        obtain ⟨u₁, hu₁, h₁⟩ := ih₁ (δ / 2) (half_pos hδ)
        obtain ⟨u₂, hu₂, h₂⟩ := ih₂ (δ / 2) (half_pos hδ)
        refine ⟨u₁ + u₂, hF_add hu₁ hu₂, fun x ↦ ?_⟩
        simp only [Pi.add_apply, add_apply]
        calc
          |(u₁ x.val + u₂ x.val) - (_ + _)| ≤ |u₁ x.val - _| + |u₂ x.val - _| := by
            simpa [add_sub_add_comm] using abs_add_le (u₁ x.val - _) (u₂ x.val - _)
          _ < δ / 2 + δ / 2 := add_lt_add (h₁ x) (h₂ x)
          _ = δ := add_halves δ
      | smul c g _ ih =>
        intro δ hδ
        rcases eq_or_ne c 0 with rfl | hc
        · exact ⟨0, hF_zero, fun _ ↦ by simpa using hδ⟩
        · have hc_abs : 0 < |c| := abs_pos.mpr hc
          obtain ⟨u, hu, h⟩ := ih (δ / |c|) (div_pos hδ hc_abs)
          refine ⟨c • u, hF_smul c hu, fun x ↦ ?_⟩
          simp only [Pi.smul_apply, smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
          exact (mul_lt_mul_of_pos_left (h x) hc_abs).trans_eq (mul_div_cancel₀ δ hc_abs.ne')
    let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨⟨p, hp⟩, hpf⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep fK
        (ε / 2) (half_pos hε)
    obtain ⟨u, hu, hnet⟩ := hspan p hp (ε / 2) (half_pos hε)
    refine ⟨u, hu, fun x hx ↦ ?_⟩
    have hp_pt : |p ⟨x, hx⟩ - f x| < ε / 2 := by
      have hle := ContinuousMap.norm_coe_le_norm (p - fK) ⟨x, hx⟩
      rw [sub_apply, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hpf
    calc
      |u x - f x| ≤ |u x - p ⟨x, hx⟩| + |p ⟨x, hx⟩ - f x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u x - p ⟨x, hx⟩) (p ⟨x, hx⟩ - f x)
      _ < ε / 2 + ε / 2 := add_lt_add (hnet ⟨x, hx⟩) hp_pt
      _ = ε := add_halves ε

/-! #### Multivariate Cybenko Universal Approximation via Cosine Ridge Algebra -/

private noncomputable def cosRidgeGen {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) : C(K, ℝ) :=
  ⟨fun x ↦ Real.cos (@inner ℝ _ _ u x.val + c), by fun_prop⟩

private lemma cos_mul_cos_eq (α β : ℝ) :
    Real.cos α * Real.cos β = 2⁻¹ * Real.cos (α + β) + 2⁻¹ * Real.cos (α - β) := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- **Multivariate Cybenko Universal Approximation Theorem**: on every compact subset
`K ⊆ EuclideanSpace ℝ (Fin d)`, every continuous function `f : EuclideanSpace ℝ (Fin d) → ℝ` on
`K` can be uniformly approximated within any `ε > 0` by a `Real.sigmoid`-activated canonical
single-hidden-layer network `ANN.singleHiddenLayer`. -/
theorem exists_singleHiddenLayer_sigmoid_approx_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ K,
        |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x -
          f x| < ε := by
  let F : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    {u | ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      u = (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl}
  have hF_zero : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F :=
    ⟨0, 0, 0, 0, 0, funext fun x ↦ by
      rw [Pi.zero_apply, ANN.realizeEuclidScalar_singleHiddenLayer]; simp⟩
  have hF_add : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F := by
    rintro _ _ ⟨N₁, W₁, b₁, w₂, b₂, rfl⟩ ⟨N₂, W₁', b₁', w₂', b₂', rfl⟩
    let W : Matrix (Fin (N₁ + N₂)) (Fin d) ℝ :=
      Matrix.of fun k j ↦ Fin.addCases (fun i ↦ W₁ i j) (fun i ↦ W₁' i j) k
    refine ⟨N₁ + N₂, W, Fin.addCases b₁ b₁', Fin.addCases w₂ w₂', b₂ + b₂', funext fun x ↦ ?_⟩
    change (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x +
        (ANN.singleHiddenLayer W₁' b₁' w₂' b₂').realizeEuclidScalar Real.sigmoid rfl rfl x = _
    rw [ANN.realizeEuclidScalar_singleHiddenLayer, ANN.realizeEuclidScalar_singleHiddenLayer,
      ANN.realizeEuclidScalar_singleHiddenLayer, Fin.sum_univ_add]
    have hl : ∀ i : Fin N₁, (W.mulVec x.ofLp) (Fin.castAdd N₂ i) = (W₁.mulVec x.ofLp) i :=
      fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
    have hr : ∀ i : Fin N₂, (W.mulVec x.ofLp) (Fin.natAdd N₁ i) = (W₁'.mulVec x.ofLp) i :=
      fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
    simp only [Fin.addCases_left, Fin.addCases_right, hl, hr]; ring
  have hF_smul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F := by
    rintro c _ ⟨N, W₁, b₁, w₂, b₂, rfl⟩
    refine ⟨N, W₁, b₁, fun k ↦ c * w₂ k, c * b₂, funext fun x ↦ ?_⟩
    change c * (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x = _
    rw [ANN.realizeEuclidScalar_singleHiddenLayer, ANN.realizeEuclidScalar_singleHiddenLayer,
      mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let G : Set C(K, ℝ) := {g | ∃ u c, g = cosRidgeGen K u c}
  have hone : (1 : C(K, ℝ)) ∈ Submodule.span ℝ G :=
    Submodule.subset_span ⟨0, 0, by ext x; simp [cosRidgeGen]⟩
  have hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G := by
    rintro _ ⟨u₁, c₁, rfl⟩ _ ⟨u₂, c₂, rfl⟩
    have hprod : cosRidgeGen K u₁ c₁ * cosRidgeGen K u₂ c₂ =
        (2⁻¹ : ℝ) • cosRidgeGen K (u₁ + u₂) (c₁ + c₂) +
          (2⁻¹ : ℝ) • cosRidgeGen K (u₁ - u₂) (c₁ - c₂) := by
      ext x
      simp only [mul_apply, add_apply, smul_apply,
        smul_eq_mul, cosRidgeGen, ContinuousMap.coe_mk]
      rw [cos_mul_cos_eq, inner_add_left, inner_sub_left]
      congr 2 <;> congr 1 <;> ring
    rw [hprod]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁ + u₂, c₁ + c₂, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁ - u₂, c₁ - c₂, rfl⟩))
  have hsep : ∀ x y : K, x ≠ y → ∃ g ∈ Submodule.span ℝ G, g x ≠ g y := fun x y hxy ↦ by
    have hnorm : 0 < ‖x.val - y.val‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)))
    let u : EuclideanSpace ℝ (Fin d) := (Real.pi / ‖x.val - y.val‖ ^ 2) • (x.val - y.val)
    let c : ℝ := -@inner ℝ _ _ u y.val
    refine ⟨cosRidgeGen K u c, Submodule.subset_span ⟨u, c, rfl⟩, ?_⟩
    have hin : @inner ℝ _ _ u x.val + c = Real.pi := by
      dsimp [c]; rw [← sub_eq_add_neg, ← inner_sub_right]
      simp only [u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ Real.pi hnorm.ne'
    simp only [cosRidgeGen, ContinuousMap.coe_mk, hin, Real.cos_pi, c, add_neg_cancel,
      Real.cos_zero]
    norm_num
  have hgen : ∀ g ∈ G, ∀ δ > 0, ∃ v ∈ F, ∀ x : K, |v x.val - g x| < δ := by
    rintro _ ⟨u, c, rfl⟩ δ hδ
    have hu_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ @inner ℝ _ _ u z) :=
      continuous_const.inner (𝕜 := ℝ) continuous_id
    obtain ⟨M, hM⟩ := (hK.image hu_cont).isBounded.subset_closedBall 0
    have hmem_Icc : ∀ x : K, @inner ℝ _ _ u x.val ∈ Set.Icc (-M) M := fun x ↦ by
      have hx_ball := hM ⟨x.val, x.property, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx_ball
      exact abs_le.mp hx_ball
    obtain ⟨N, w₁, b₁, w₂, b₂, h1D⟩ :=
      exists_singleHiddenLayer1D_sigmoid_approx_Icc (a := -M) (b := M)
        (f := fun t : ℝ ↦ Real.cos (t + c)) (by fun_prop) hδ
    let W₁ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun k j ↦ w₁ k * u.ofLp j
    refine ⟨_, ⟨N, W₁, b₁, w₂, b₂, rfl⟩, fun x ↦ ?_⟩
    have hmul_vec : ∀ k : Fin N, (W₁.mulVec x.val.ofLp) k = w₁ k * @inner ℝ _ _ u x.val :=
      fun k ↦ by
      simp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have heval :
      (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x.val =
        (ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize Real.sigmoid
          (fun _ ↦ @inner ℝ _ _ u x.val) 0 := by
      rw [ANN.realizeEuclidScalar_singleHiddenLayer, ANN.realize_singleHiddenLayer1D]
      simp only [hmul_vec]
    rw [heval]
    exact h1D (@inner ℝ _ _ u x.val) (hmem_Icc x)
  obtain ⟨_, ⟨N, W₁, b₁, w₂, b₂, rfl⟩, happrox⟩ :=
    exists_approx_compact_of_span_gens hK hF_zero hF_add hF_smul G hone hmul hsep hgen hf hε
  exact ⟨N, W₁, b₁, w₂, b₂, happrox⟩

/-- **Affine Depth-1 Sharpness Witness**: no single scalar affine layer `L : AffineLayer 1 1`
(depth `1`, zero hidden layers) can approximate `x ↦ x ^ 2` uniformly within `< 1 / 16` on
`Set.Icc 0 1`. -/
theorem not_exists_affineLayer_approx_sq_Icc (L : AffineLayer 1 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 / 16 ≤ |L.eval (fun _ ↦ x) 0 - x ^ 2| := by
  by_contra! h
  have h0 := abs_lt.mp (h 0 ⟨by norm_num, by norm_num⟩)
  have hhalf := abs_lt.mp (h (1 / 2) ⟨by norm_num, by norm_num⟩)
  have h1 := abs_lt.mp (h 1 ⟨by norm_num, by norm_num⟩)
  simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0 hhalf h1
  linarith

end UniversalApproximation

/-! ### Separable Neural Networks (SPINNs) -/

section SeparableANN

/-- A rank-`r` separable artificial neural network (SPINN) in dimension `d`, consisting of `d`
univariate coordinate body networks `body i : ANN` each mapping `ℝ^1 → ℝ^r`. -/
@[ext]
structure SeparableANN (d r : ℕ) where
  /-- Univariate body network for each coordinate `i : Fin d`. -/
  body : Fin d → ANN
  /-- Every body network has scalar (`1`-dimensional) input. -/
  body_inDim : ∀ i, (body i).inDim = 1
  /-- Every body network outputs an `r`-dimensional latent feature vector. -/
  body_outDim : ∀ i, (body i).outDim = r

namespace SeparableANN

/-- Evaluation of the `j`-th latent feature of the `i`-th univariate body network at `t : ℝ`. -/
def coordEval {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (i : Fin d) (j : Fin r)
    (t : ℝ) : ℝ :=
  (S.body i).realizeAt a (S.body_inDim i) (S.body_outDim i) (fun _ ↦ t) j

/-- Definitional expansion of `SeparableANN.coordEval`. -/
lemma coordEval_def {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (i : Fin d) (j : Fin r)
    (t : ℝ) :
    S.coordEval a i j t =
      (S.body i).realizeAt a (S.body_inDim i) (S.body_outDim i) (fun _ ↦ t) j := rfl

/-- Rank-`r` separable realization `∑ j : Fin r, ∏ i : Fin d, S.coordEval a i j (x i)` on
coordinate space `Fin d → ℝ`. -/
def eval {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin r, ∏ i : Fin d, S.coordEval a i j (x i)

/-- Definitional expansion of `SeparableANN.eval`. -/
lemma eval_def {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (x : Fin d → ℝ) :
    S.eval a x = ∑ j : Fin r, ∏ i : Fin d, S.coordEval a i j (x i) := rfl

@[simp, grind =]
lemma eval_zero_rank {d : ℕ} (a : ℝ → ℝ) (S : SeparableANN d 0) (x : Fin d → ℝ) :
    S.eval a x = 0 := by
  simp [eval_def]

@[simp, grind =]
lemma eval_zero_dim {r : ℕ} (a : ℝ → ℝ) (S : SeparableANN 0 r) (x : Fin 0 → ℝ) :
    S.eval a x = (r : ℝ) := by
  simp [eval_def]

/-- Rank-`r` separable realization on `EuclideanSpace ℝ (Fin d)`. -/
def evalEuclid {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  S.eval a x.ofLp

/-- Definitional expansion of `SeparableANN.evalEuclid`. -/
lemma evalEuclid_def {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r)
    (x : EuclideanSpace ℝ (Fin d)) :
    S.evalEuclid a x = S.eval a x.ofLp := rfl

@[simp, grind =]
lemma evalEuclid_apply {d r : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r)
    (x : EuclideanSpace ℝ (Fin d)) :
    S.evalEuclid a x = S.eval a x.ofLp := rfl

/-! #### Smoothness (`ContDiff`) of Separable Realizations -/

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then every coordinate feature map `S.coordEval a i j` is
`ContDiff ℝ k`. -/
theorem contDiff_coordEval {d r : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (S : SeparableANN d r) (i : Fin d) (j : Fin r) :
    ContDiff ℝ k (S.coordEval a i j) := by
  have h1 : ContDiff ℝ k (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  have h2 := (S.body i).contDiff_realizeAt ha (S.body_inDim i) (S.body_outDim i)
  exact (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) j).comp (h2.comp h1)

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {k : WithTop ℕ∞} (s : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, ContDiff ℝ k (g i)) :
    ContDiff ℝ k (fun x : E ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ k (fun _ : E ↦ (1 : ℝ)))
  | insert i₀ s hi₀ ih =>
    simp only [Finset.prod_insert hi₀]
    exact (hg i₀ (Finset.mem_insert_self i₀ s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then `S.eval a` is `ContDiff ℝ k` on `Fin d → ℝ`. -/
theorem contDiff_eval {d r : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (S : SeparableANN d r) : ContDiff ℝ k (S.eval a) := by
  rw [funext (eval_def a S)]
  refine ContDiff.sum fun j _ ↦ contDiff_finset_prod Finset.univ fun i _ ↦ ?_
  exact (S.contDiff_coordEval ha i j).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- If `a : ℝ → ℝ` is `ContDiff ℝ k`, then `S.evalEuclid a` is `ContDiff ℝ k` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalEuclid {d r : ℕ} {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (S : SeparableANN d r) : ContDiff ℝ k (S.evalEuclid a) :=
  (S.contDiff_eval ha).comp (PiLp.contDiff_ofLp (p := 2))

/-! #### 2D Specialization, Partial-Derivative Factorization, and Matrix Grid Evaluation -/

/-- Two-dimensional specialization `S.eval a ![t, x]` of a `SeparableANN 2 r`. -/
def eval2D {r : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r) (t x : ℝ) : ℝ :=
  S.eval a ![t, x]

/-- Definitional expansion of `SeparableANN.eval2D`. -/
lemma eval2D_def {r : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r) (t x : ℝ) :
    S.eval2D a t x = S.eval a ![t, x] := rfl

/-- Explicit rank-`r` bilinear feature expansion of `eval2D`:
`S.eval2D a t x = ∑ j : Fin r, S.coordEval a 0 j t * S.coordEval a 1 j x`. -/
@[simp, grind =]
theorem eval2D_eq_sum_mul {r : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r) (t x : ℝ) :
    S.eval2D a t x = ∑ j : Fin r, S.coordEval a 0 j t * S.coordEval a 1 j x := by
  simp [eval2D_def, eval_def, Fin.prod_univ_two]

/-- First-coordinate partial derivative factorization of `eval2D` for `C^1` activations:
`∂_t (S.eval2D a t x) = ∑ j, (S.coordEval a 0 j)'(t) * S.coordEval a 1 j x`. -/
theorem hasDerivAt_eval2D_fst {r : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (S : SeparableANN 2 r) (t x : ℝ) :
    HasDerivAt (fun τ ↦ S.eval2D a τ x)
      (∑ j : Fin r, deriv (S.coordEval a 0 j) t * S.coordEval a 1 j x) t := by
  simp only [eval2D_eq_sum_mul]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hd := (((S.contDiff_coordEval ha 0 j).differentiable one_ne_zero).differentiableAt
    (x := t)).hasDerivAt
  exact hd.mul_const (S.coordEval a 1 j x)

/-- Second-coordinate partial derivative factorization of `eval2D` for `C^1` activations:
`∂_x (S.eval2D a t x) = ∑ j, S.coordEval a 0 j t * (S.coordEval a 1 j)'(x)`. -/
theorem hasDerivAt_eval2D_snd {r : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (S : SeparableANN 2 r) (t x : ℝ) :
    HasDerivAt (fun ξ ↦ S.eval2D a t ξ)
      (∑ j : Fin r, S.coordEval a 0 j t * deriv (S.coordEval a 1 j) x) x := by
  simp only [eval2D_eq_sum_mul]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hd := (((S.contDiff_coordEval ha 1 j).differentiable one_ne_zero).differentiableAt
    (x := x)).hasDerivAt
  exact hd.const_mul (S.coordEval a 0 j t)

/-- Second-order spatial partial derivative factorization of `eval2D` for `C^2` activations:
`∂²_x (S.eval2D a t x) = ∑ j, S.coordEval a 0 j t * iteratedDeriv 2 (S.coordEval a 1 j) x`. -/
theorem iteratedDeriv_two_eval2D_snd {r : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (S : SeparableANN 2 r) (t x : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ S.eval2D a t ξ) x =
      ∑ j : Fin r, S.coordEval a 0 j t * iteratedDeriv 2 (S.coordEval a 1 j) x := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hfirst : deriv (fun ξ ↦ S.eval2D a t ξ) =
      fun ξ ↦ ∑ j : Fin r, S.coordEval a 0 j t * deriv (S.coordEval a 1 j) ξ :=
    funext fun ξ ↦ (S.hasDerivAt_eval2D_snd ha1 t ξ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst]
  have hsecond : HasDerivAt
      (fun ξ ↦ ∑ j : Fin r, S.coordEval a 0 j t * deriv (S.coordEval a 1 j) ξ)
      (∑ j : Fin r, S.coordEval a 0 j t * iteratedDeriv 2 (S.coordEval a 1 j) x) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlt : ((1 : ℕ) : WithTop ℕ∞) < (2 : WithTop ℕ∞) := by norm_num
    have hdiff2 : Differentiable ℝ (deriv (S.coordEval a 1 j)) := by
      simpa [iteratedDeriv_one] using
        (S.contDiff_coordEval ha 1 j).differentiable_iteratedDeriv 1 hlt
    have hd := (hdiff2.differentiableAt.hasDerivAt (x := x)).const_mul (S.coordEval a 0 j t)
    rwa [show deriv (deriv (S.coordEval a 1 j)) x =
      iteratedDeriv 2 (S.coordEval a 1 j) x by rw [iteratedDeriv_succ, iteratedDeriv_one]] at hd
  exact hsecond.deriv

/-- Univariate feature matrix `V ∈ ℝ^{M × r}` evaluating `S.coordEval a i j` across
`grid : Fin M → ℝ`. -/
def coordFeatureMatrix {d r M : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (i : Fin d)
    (grid : Fin M → ℝ) : Matrix (Fin M) (Fin r) ℝ :=
  Matrix.of fun m j ↦ S.coordEval a i j (grid m)

lemma coordFeatureMatrix_def {d r M : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (i : Fin d)
    (grid : Fin M → ℝ) :
    S.coordFeatureMatrix a i grid = Matrix.of fun m j ↦ S.coordEval a i j (grid m) := rfl

@[simp, grind =]
lemma coordFeatureMatrix_apply {d r M : ℕ} (a : ℝ → ℝ) (S : SeparableANN d r) (i : Fin d)
    (grid : Fin M → ℝ) (m : Fin M) (j : Fin r) :
    S.coordFeatureMatrix a i grid m j = S.coordEval a i j (grid m) := rfl

/-- Two-dimensional Cartesian grid evaluation matrix `U ∈ ℝ^{M × K}` with entries
`U m k = S.eval2D a (tGrid m) (xGrid k)`. -/
def gridMatrix2D {r M K : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r)
    (tGrid : Fin M → ℝ) (xGrid : Fin K → ℝ) : Matrix (Fin M) (Fin K) ℝ :=
  Matrix.of fun m k ↦ S.eval2D a (tGrid m) (xGrid k)

lemma gridMatrix2D_def {r M K : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r)
    (tGrid : Fin M → ℝ) (xGrid : Fin K → ℝ) :
    S.gridMatrix2D a tGrid xGrid = Matrix.of fun m k ↦ S.eval2D a (tGrid m) (xGrid k) := rfl

@[simp, grind =]
lemma gridMatrix2D_apply {r M K : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r)
    (tGrid : Fin M → ℝ) (xGrid : Fin K → ℝ) (m : Fin M) (k : Fin K) :
    S.gridMatrix2D a tGrid xGrid m k = S.eval2D a (tGrid m) (xGrid k) := rfl

/-- **SPINN Matrix-Product Grid Evaluation Identity**: evaluating a 2D separable network on an
`M × K` Cartesian grid `tGrid × xGrid` factors as `U = V * Wᵀ`, where `V` (`M × r`) and `W`
(`K × r`) evaluate the two univariate body networks independently along `tGrid` and `xGrid`. -/
theorem gridMatrix2D_eq_mulTranspose {r M K : ℕ} (a : ℝ → ℝ) (S : SeparableANN 2 r)
    (tGrid : Fin M → ℝ) (xGrid : Fin K → ℝ) :
    S.gridMatrix2D a tGrid xGrid =
      S.coordFeatureMatrix a 0 tGrid * (S.coordFeatureMatrix a 1 xGrid).transpose := by
  ext m k; simp [Matrix.mul_apply]

end SeparableANN

/-! #### SPINN Universal Approximation on Compact Sets -/

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀]
    exact one_le_mul_of_one_le_of_one_le (hf i₀ (Finset.mem_insert_self i₀ s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_prod_le_pow {ι : Type*} (s : Finset ι) {a : ι → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (ha : ∀ i ∈ s, |a i| ≤ C) : |∏ i ∈ s, a i| ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, abs_mul, pow_succ']
    exact mul_le_mul (ha i₀ (Finset.mem_insert_self i₀ s))
      (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) hC0

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {C η : ℝ}
    (hC : 1 ≤ C) (hη : 0 ≤ η) (ha : ∀ i ∈ s, |a i| ≤ C) (hb : ∀ i ∈ s, |b i| ≤ C)
    (hab : ∀ i ∈ s, |a i - b i| ≤ η) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * C ^ s.card * η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    simp only [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, Nat.cast_add,
      Nat.cast_one, pow_succ]
    have hC0 : 0 ≤ C := by linarith
    have hprod_a := abs_prod_le_pow s hC0 fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi))
    have hsplit : a i₀ * (∏ i ∈ s, a i) - b i₀ * (∏ i ∈ s, b i) =
        (a i₀ - b i₀) * (∏ i ∈ s, a i) + b i₀ * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have h1 : |(a i₀ - b i₀) * ∏ i ∈ s, a i| ≤ C ^ s.card * C * η := by
      rw [abs_mul]
      calc
        |a i₀ - b i₀| * |∏ i ∈ s, a i| ≤ η * C ^ s.card :=
          mul_le_mul (hab i₀ (Finset.mem_insert_self i₀ s)) hprod_a (abs_nonneg _) hη
        _ = C ^ s.card * 1 * η := by ring
        _ ≤ C ^ s.card * C * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (pow_nonneg hC0 _)) hη
    have h2 : |b i₀ * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)| ≤
        (s.card : ℝ) * (C ^ s.card * C) * η := by
      rw [abs_mul]
      exact (mul_le_mul (hb i₀ (Finset.mem_insert_self i₀ s)) hih (abs_nonneg _) hC0).trans_eq
        (by ring)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma depth_two_decomp {r : ℕ} {Φ : ANN} (hin : Φ.inDim = 1) (hout : Φ.outDim = r)
    (hlen : Φ.length = 2) :
    ∃ (k : ℕ) (L₁ : AffineLayer 1 k) (L₂ : AffineLayer k r),
      ∀ (a : ℝ → ℝ) (t : ℝ) (j : Fin r),
        Φ.realizeAt a hin hout (fun _ ↦ t) j =
          L₂.eval (multidimAct a (L₁.eval (fun _ ↦ t))) j := by
  rcases Φ with ⟨m, n, c⟩
  dsimp at hin hout; subst hin; subst hout
  cases c with
  | single _ => simp only [ANN.length_mk, ANNChain.length_single] at hlen; omega
  | cons L₁ tail =>
    cases tail with
    | single L₂ => exact ⟨_, L₁, L₂, fun _ _ _ ↦ rfl⟩
    | cons _ tail' =>
      have := tail'.one_le_length
      simp only [ANN.length_mk, ANNChain.length_cons] at hlen; omega

private def zeroSeparableDepthTwo (d : ℕ) : SeparableANN d 0 where
  body _ := ⟨1, 0, ANNChain.cons (⟨0, 0⟩ : AffineLayer 1 1)
    (ANNChain.single (⟨0, 0⟩ : AffineLayer 1 0))⟩
  body_inDim _ := rfl
  body_outDim _ := rfl

private def scaleBodyDepthTwo {r k : ℕ} (c : ℝ) (L₁ : AffineLayer 1 k)
    (L₂ : AffineLayer k r) : ANN :=
  ⟨1, r, ANNChain.cons L₁ (ANNChain.single ⟨c • L₂.weight, c • L₂.bias⟩)⟩

private def stackBodyDepthTwo {r₁ r₂ k₁ k₂ : ℕ}
    (L₁₁ : AffineLayer 1 k₁) (L₁₂ : AffineLayer k₁ r₁)
    (L₂₁ : AffineLayer 1 k₂) (L₂₂ : AffineLayer k₂ r₂) : ANN :=
  let W₁ : Matrix (Fin (k₁ + k₂)) (Fin 1) ℝ :=
    Matrix.of fun p q ↦ Fin.addCases (fun i ↦ L₁₁.weight i q) (fun i ↦ L₂₁.weight i q) p
  let W₂ : Matrix (Fin (r₁ + r₂)) (Fin (k₁ + k₂)) ℝ :=
    Matrix.of fun p q ↦ Fin.addCases
      (fun j₁ ↦ Fin.addCases (fun i₁ ↦ L₁₂.weight j₁ i₁) (fun _ ↦ 0) q)
      (fun j₂ ↦ Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ L₂₂.weight j₂ i₂) q) p
  ⟨1, r₁ + r₂, ANNChain.cons ⟨W₁, Fin.addCases L₁₁.bias L₂₁.bias⟩
    (ANNChain.single ⟨W₂, Fin.addCases L₁₂.bias L₂₂.bias⟩)⟩

private lemma realize_stackBodyDepthTwo_left {r₁ r₂ k₁ k₂ : ℕ}
    (L₁₁ : AffineLayer 1 k₁) (L₁₂ : AffineLayer k₁ r₁)
    (L₂₁ : AffineLayer 1 k₂) (L₂₂ : AffineLayer k₂ r₂)
    (a : ℝ → ℝ) (t : ℝ) (j₁ : Fin r₁) :
    (stackBodyDepthTwo L₁₁ L₁₂ L₂₁ L₂₂).realizeAt a rfl rfl (fun _ ↦ t)
        (Fin.castAdd r₂ j₁) =
      L₁₂.eval (multidimAct a (L₁₁.eval (fun _ ↦ t))) j₁ := by
  simp only [stackBodyDepthTwo, ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.addCases_left, Fin.sum_univ_add, multidimAct_apply]
  simp only [Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]

private lemma realize_stackBodyDepthTwo_right {r₁ r₂ k₁ k₂ : ℕ}
    (L₁₁ : AffineLayer 1 k₁) (L₁₂ : AffineLayer k₁ r₁)
    (L₂₁ : AffineLayer 1 k₂) (L₂₂ : AffineLayer k₂ r₂)
    (a : ℝ → ℝ) (t : ℝ) (j₂ : Fin r₂) :
    (stackBodyDepthTwo L₁₁ L₁₂ L₂₁ L₂₂).realizeAt a rfl rfl (fun _ ↦ t)
        (Fin.natAdd r₁ j₂) =
      L₂₂.eval (multidimAct a (L₂₁.eval (fun _ ↦ t))) j₂ := by
  simp only [stackBodyDepthTwo, ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons,
    ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.addCases_right, Fin.sum_univ_add, multidimAct_apply]
  simp only [Fin.addCases_left, zero_mul, Finset.sum_const_zero, zero_add]

private noncomputable def monomialGen {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℕ) : C(K, ℝ) :=
  ⟨fun x ↦ ∏ i : Fin d, (x.val i) ^ (α i), by fun_prop⟩

private lemma exists_add_separableDepthTwo {d r₁ r₂ : ℕ}
    (S₁ : SeparableANN d r₁) (hlen₁ : ∀ i, (S₁.body i).length = 2)
    (S₂ : SeparableANN d r₂) (hlen₂ : ∀ i, (S₂.body i).length = 2) :
    ∃ S : SeparableANN d (r₁ + r₂), (∀ i, (S.body i).length = 2) ∧
      S₁.evalEuclid Real.sigmoid + S₂.evalEuclid Real.sigmoid = S.evalEuclid Real.sigmoid := by
  choose k₁ L₁₁ L₁₂ hreal₁ using fun i ↦
    depth_two_decomp (S₁.body_inDim i) (S₁.body_outDim i) (hlen₁ i)
  choose k₂ L₂₁ L₂₂ hreal₂ using fun i ↦
    depth_two_decomp (S₂.body_inDim i) (S₂.body_outDim i) (hlen₂ i)
  let S : SeparableANN d (r₁ + r₂) :=
    { body := fun i ↦ stackBodyDepthTwo (L₁₁ i) (L₁₂ i) (L₂₁ i) (L₂₂ i)
      body_inDim := fun _ ↦ rfl
      body_outDim := fun _ ↦ rfl }
  refine ⟨S, fun _ ↦ rfl, funext fun x ↦ ?_⟩
  change S₁.evalEuclid Real.sigmoid x + S₂.evalEuclid Real.sigmoid x = S.evalEuclid Real.sigmoid x
  simp only [SeparableANN.evalEuclid_apply, SeparableANN.eval_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    change S₁.coordEval Real.sigmoid i j₁ (x.ofLp i) =
      (stackBodyDepthTwo (L₁₁ i) (L₁₂ i) (L₂₁ i) (L₂₂ i)).realizeAt
        Real.sigmoid rfl rfl (fun _ ↦ x.ofLp i) (Fin.castAdd r₂ j₁)
    rw [realize_stackBodyDepthTwo_left, SeparableANN.coordEval_def, hreal₁ i]
  · refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    change S₂.coordEval Real.sigmoid i j₂ (x.ofLp i) =
      (stackBodyDepthTwo (L₁₁ i) (L₁₂ i) (L₂₁ i) (L₂₂ i)).realizeAt
        Real.sigmoid rfl rfl (fun _ ↦ x.ofLp i) (Fin.natAdd r₁ j₂)
    rw [realize_stackBodyDepthTwo_right, SeparableANN.coordEval_def, hreal₂ i]

private lemma exists_smul_separableDepthTwo {d r : ℕ} (hd : 0 < d) (c : ℝ)
    (S₀ : SeparableANN d r) (hlen₀ : ∀ i, (S₀.body i).length = 2) :
    ∃ S : SeparableANN d r, (∀ i, (S.body i).length = 2) ∧
      c • S₀.evalEuclid Real.sigmoid = S.evalEuclid Real.sigmoid := by
  choose k L₁ L₂ hreal using fun i ↦
    depth_two_decomp (S₀.body_inDim i) (S₀.body_outDim i) (hlen₀ i)
  let i₀ : Fin d := ⟨0, hd⟩
  let S : SeparableANN d r :=
    { body := fun i ↦ scaleBodyDepthTwo (if i = i₀ then c else 1) (L₁ i) (L₂ i)
      body_inDim := fun _ ↦ rfl
      body_outDim := fun _ ↦ rfl }
  refine ⟨S, fun _ ↦ rfl, funext fun x ↦ ?_⟩
  change c * S₀.evalEuclid Real.sigmoid x = S.evalEuclid Real.sigmoid x
  simp only [SeparableANN.evalEuclid_apply, SeparableANN.eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hscale : ∀ (i : Fin d), S.coordEval Real.sigmoid i j (x.ofLp i) =
      (if i = i₀ then c else 1) * S₀.coordEval Real.sigmoid i j (x.ofLp i) := fun i ↦ by
    change (scaleBodyDepthTwo (if i = i₀ then c else 1) (L₁ i) (L₂ i)).realizeAt
      Real.sigmoid rfl rfl (fun _ ↦ x.ofLp i) j = _
    rw [SeparableANN.coordEval_def, hreal i]
    simp only [scaleBodyDepthTwo, ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons,
      ANNChain.realize_single, AffineLayer.eval_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, mul_add]
  rw [← Finset.prod_erase_mul Finset.univ (fun i ↦ S₀.coordEval Real.sigmoid i j (x.ofLp i))
      (Finset.mem_univ i₀),
    ← Finset.prod_erase_mul Finset.univ (fun i ↦ S.coordEval Real.sigmoid i j (x.ofLp i))
      (Finset.mem_univ i₀)]
  have herase : ∏ i ∈ Finset.univ.erase i₀, S.coordEval Real.sigmoid i j (x.ofLp i) =
      ∏ i ∈ Finset.univ.erase i₀, S₀.coordEval Real.sigmoid i j (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hscale i]; simp [Finset.ne_of_mem_erase hi]
  rw [herase, hscale i₀]; simp; ring

/-- **SPINN Universal Approximation Theorem**: for `0 < d`, every continuous function
`f : EuclideanSpace ℝ (Fin d) → ℝ` on a compact set `K ⊆ EuclideanSpace ℝ (Fin d)` can be
uniformly approximated within any `ε > 0` by a rank-`r` separable network `S : SeparableANN d r`
whose univariate body networks all have depth `2` (`(S.body i).length = 2`) under `Real.sigmoid`
activation. -/
theorem exists_separableANN_sigmoid_approx_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hd : 0 < d) (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (r : ℕ) (S : SeparableANN d r),
      (∀ i, (S.body i).length = 2) ∧
      ∀ x ∈ K, |S.evalEuclid Real.sigmoid x - f x| < ε := by
  let F : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    {u | ∃ (r : ℕ) (S : SeparableANN d r), (∀ i, (S.body i).length = 2) ∧
      u = S.evalEuclid Real.sigmoid}
  have hF_zero : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F :=
    ⟨0, zeroSeparableDepthTwo d, fun _ ↦ rfl, funext fun x ↦ by simp⟩
  have hF_add : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F := by
    rintro _ _ ⟨r₁, S₁, hlen₁, rfl⟩ ⟨r₂, S₂, hlen₂, rfl⟩
    obtain ⟨S, hlen, heq⟩ := exists_add_separableDepthTwo S₁ hlen₁ S₂ hlen₂
    exact ⟨r₁ + r₂, S, hlen, heq⟩
  have hF_smul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F := by
    rintro c _ ⟨r, S₀, hlen₀, rfl⟩
    obtain ⟨S, hlen, heq⟩ := exists_smul_separableDepthTwo hd c S₀ hlen₀
    exact ⟨r, S, hlen, heq⟩
  let G : Set C(K, ℝ) := {g | ∃ α : Fin d → ℕ, g = monomialGen K α}
  have hone : (1 : C(K, ℝ)) ∈ Submodule.span ℝ G :=
    Submodule.subset_span ⟨0, by ext x; simp [monomialGen]⟩
  have hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G := by
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
    have hprod : monomialGen K α * monomialGen K β = monomialGen K (α + β) := by
      ext x; simp [monomialGen, ← Finset.prod_mul_distrib, pow_add]
    rw [hprod]; exact Submodule.subset_span ⟨α + β, rfl⟩
  have hsep : ∀ x y : K, x ≠ y → ∃ g ∈ Submodule.span ℝ G, g x ≠ g y := fun x y hxy ↦ by
    have hex : ∃ i : Fin d, x.val i ≠ y.val i := by
      by_contra! hall; exact Subtype.coe_ne_coe.mpr hxy (PiLp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let α : Fin d → ℕ := fun i ↦ if i = i₀ then 1 else 0
    refine ⟨monomialGen K α, Submodule.subset_span ⟨α, rfl⟩, ?_⟩
    have heval : ∀ z : K, monomialGen K α z = z.val i₀ := fun z ↦ by
      simp only [monomialGen, ContinuousMap.coe_mk, α]
      rw [Finset.prod_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
    rwa [heval x, heval y]
  have hgen : ∀ g ∈ G, ∀ δ > 0, ∃ v ∈ F, ∀ x : K, |v x.val - g x| < δ := by
    rintro _ ⟨α, rfl⟩ δ hδ
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max B 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hx_coord : ∀ (x : K) (i : Fin d), x.val i ∈ Set.Icc (-R) R := fun x i ↦ by
      have hxB := hB x.property
      rw [Metric.mem_closedBall, dist_zero_right] at hxB
      exact abs_le.mp ((PiLp.norm_apply_le x.val i).trans (hxB.trans (le_max_left B 1)))
    let C : ℝ := 1 + ∏ i : Fin d, (R ^ (α i) + 1)
    have hprod_ge_one : 1 ≤ ∏ i : Fin d, (R ^ (α i) + 1) :=
      one_le_prod_real Finset.univ fun i _ ↦ by linarith [pow_nonneg hR_pos.le (α i)]
    have hC_ge_one : 1 ≤ C := by dsimp [C]; linarith
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hdenom_pos : 0 < 2 * (d : ℝ) * C ^ d := by positivity
    let η : ℝ := min 1 (δ / (2 * (d : ℝ) * C ^ d))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ hdenom_pos)
    have h1D_all : ∀ i : Fin d, ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ t ∈ Set.Icc (-R) R,
          |(ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize Real.sigmoid (fun _ ↦ t) 0 -
            t ^ (α i)| < η := fun i ↦
      exists_singleHiddenLayer1D_sigmoid_approx_Icc (continuous_pow (α i)).continuousOn hη_pos
    choose N w₁ b₁ w₂ b₂ h1D using h1D_all
    let S : SeparableANN d 1 :=
      { body := fun i ↦ ANN.singleHiddenLayer1D (w₁ i) (b₁ i) (w₂ i) (b₂ i)
        body_inDim := fun _ ↦ rfl
        body_outDim := fun _ ↦ rfl }
    refine ⟨_, ⟨1, S, fun _ ↦ rfl, rfl⟩, fun x ↦ ?_⟩
    have hpow_le : ∀ i : Fin d, |(x.val i) ^ (α i)| ≤ C - 1 := fun i ↦ by
      rw [abs_pow]
      have h1 : |x.val i| ^ (α i) ≤ R ^ (α i) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx_coord x i)) (α i)
      have h2 : R ^ (α i) + 1 ≤ ∏ j : Fin d, (R ^ (α j) + 1) := by
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
        have herase : 1 ≤ ∏ j ∈ Finset.univ.erase i, (R ^ (α j) + 1) :=
          one_le_prod_real _ fun j _ ↦ by linarith [pow_nonneg hR_pos.le (α j)]
        nlinarith [pow_nonneg hR_pos.le (α i)]
      dsimp [C]; linarith
    have hcoord_err : ∀ i : Fin d,
        |S.coordEval Real.sigmoid i 0 (x.val i) - (x.val i) ^ (α i)| ≤ η := fun i ↦
      (h1D i (x.val i) (hx_coord x i)).le
    have hcoord_abs : ∀ i : Fin d, |S.coordEval Real.sigmoid i 0 (x.val i)| ≤ C := fun i ↦ by
      have hη1 : η ≤ 1 := min_le_left _ _
      calc
        |S.coordEval Real.sigmoid i 0 (x.val i)|
        _ ≤ |S.coordEval Real.sigmoid i 0 (x.val i) - (x.val i) ^ (α i)| + |(x.val i) ^ (α i)| := by
          simpa [sub_add_cancel] using abs_add_le
            (S.coordEval Real.sigmoid i 0 (x.val i) - (x.val i) ^ (α i)) ((x.val i) ^ (α i))
        _ ≤ η + (C - 1) := add_le_add (hcoord_err i) (hpow_le i)
        _ ≤ C := by linarith
    have hprod_bound := abs_prod_sub_prod_le Finset.univ hC_ge_one hη_pos.le
      (fun i _ ↦ hcoord_abs i) (fun i _ ↦ (hpow_le i).trans (by linarith))
      (fun i _ ↦ hcoord_err i)
    simp only [Finset.card_univ, Fintype.card_fin] at hprod_bound
    simp only [SeparableANN.evalEuclid_apply, SeparableANN.eval_def, Fin.sum_univ_one,
      monomialGen, ContinuousMap.coe_mk]
    have hne : (d : ℝ) * C ^ d ≠ 0 := by positivity
    calc
      |(∏ i : Fin d, S.coordEval Real.sigmoid i 0 (x.val.ofLp i)) - ∏ i : Fin d, (x.val i) ^ (α i)|
      _ ≤ (d : ℝ) * C ^ d * η := hprod_bound
      _ ≤ (d : ℝ) * C ^ d * (δ / (2 * (d : ℝ) * C ^ d)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ / 2 := by field_simp [hne]
      _ < δ := half_lt_self hδ
  obtain ⟨_, ⟨r, S, hlen, rfl⟩, happrox⟩ :=
    exists_approx_compact_of_span_gens hK hF_zero hF_add hF_smul G hone hmul hsep hgen hf hε
  exact ⟨r, S, hlen, happrox⟩

/-- Sharpness of `0 < d` in `exists_separableANN_sigmoid_approx_compact`: in dimension `d = 0`,
every separable network evaluates to the natural number `(r : ℝ)` and therefore has error at least
`1` from the constant function `-1`. -/
theorem not_exists_separableANN_zero_approx_neg_one (a : ℝ → ℝ) {r : ℕ}
    (S : SeparableANN 0 r) :
    1 ≤ |S.evalEuclid a 0 - (-1)| := by
  simp only [SeparableANN.evalEuclid_apply, SeparableANN.eval_zero_dim, sub_neg_eq_add]
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [abs_of_nonneg (by linarith)]
  linarith

end SeparableANN

end NeuralNetwork
