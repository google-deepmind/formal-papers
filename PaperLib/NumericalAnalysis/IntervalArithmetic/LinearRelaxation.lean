module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalBox
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# McCormick Bilinear Envelopes and Linear Relaxations of One-Dimensional Functions

Reusable mathematical foundations under standard Lean axioms for McCormick bilinear envelopes,
signed affine-bound substitution, and one-dimensional convex, concave, and two-regime S-shaped
linear relaxations:

1. **General box McCormick bilinear envelopes**: `mcUpperA`, `mcUpperB`, `mcUpperC`, `mcLowerA`,
   `mcLowerB`, `mcLowerC` (`η, ζ ∈ [0, 1]`), `mul_le_mcUpper`, `mcLower_le_mul`, and signed
   affine substitution (`affine_mccormick_bounds`).
2. **One-dimensional affine functions and linear relaxations**: `AffineFun`, `LinearRelaxation`,
   `secantLine`, `tangentLine`, `LinearRelaxation.ofConvexOn`, `LinearRelaxation.ofConcaveOn`,
   `LinearRelaxation.reflectEven`, `LinearRelaxation.reflectOdd`, `LinearRelaxation.convexComb`,
   `linearRelaxation_of_convex_concave`, and `linearRelaxation_of_concave_convex`.
3. **Non-vacuity and sharpness witnesses**: `exists_mccormick_gap_witness` and
   `exists_linearRelaxation_cubic`.

## References

* Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, et al.,
  *Efficient Error Certification for Physics-Informed Neural Networks*, arXiv:2305.10157 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open scoped Matrix

noncomputable section

/-! ### General Box McCormick Bilinear Envelopes -/

section McCormickEnvelopes

/-- McCormick upper-envelope `x`-coefficient `(1 - η) * yU + η * yL` on `[xL, xU] × [yL, yU]`. -/
def mcUpperA (_xL _xU yL yU η : ℝ) : ℝ := (1 - η) * yU + η * yL

/-- McCormick upper-envelope `y`-coefficient `(1 - η) * xL + η * xU` on `[xL, xU] × [yL, yU]`. -/
def mcUpperB (xL xU _yL _yU η : ℝ) : ℝ := (1 - η) * xL + η * xU

/-- McCormick upper-envelope constant `-((1 - η) * (xL * yU) + η * (xU * yL))`. -/
def mcUpperC (xL xU yL yU η : ℝ) : ℝ := -((1 - η) * (xL * yU) + η * (xU * yL))

/-- McCormick lower-envelope `x`-coefficient `(1 - ζ) * yL + ζ * yU` on `[xL, xU] × [yL, yU]`. -/
def mcLowerA (_xL _xU yL yU ζ : ℝ) : ℝ := (1 - ζ) * yL + ζ * yU

/-- McCormick lower-envelope `y`-coefficient `(1 - ζ) * xL + ζ * xU` on `[xL, xU] × [yL, yU]`. -/
def mcLowerB (xL xU _yL _yU ζ : ℝ) : ℝ := (1 - ζ) * xL + ζ * xU

/-- McCormick lower-envelope constant `-((1 - ζ) * (xL * yL) + ζ * (xU * yU))`. -/
def mcLowerC (xL xU yL yU ζ : ℝ) : ℝ := -((1 - ζ) * (xL * yL) + ζ * (xU * yU))

theorem mcUpperA_def (xL xU yL yU η : ℝ) : mcUpperA xL xU yL yU η = (1 - η) * yU + η * yL := by rfl

theorem mcUpperB_def (xL xU yL yU η : ℝ) : mcUpperB xL xU yL yU η = (1 - η) * xL + η * xU := by rfl

theorem mcUpperC_def (xL xU yL yU η : ℝ) :
    mcUpperC xL xU yL yU η = -((1 - η) * (xL * yU) + η * (xU * yL)) := by rfl

theorem mcLowerA_def (xL xU yL yU ζ : ℝ) : mcLowerA xL xU yL yU ζ = (1 - ζ) * yL + ζ * yU := by rfl

theorem mcLowerB_def (xL xU yL yU ζ : ℝ) : mcLowerB xL xU yL yU ζ = (1 - ζ) * xL + ζ * xU := by rfl

theorem mcLowerC_def (xL xU yL yU ζ : ℝ) :
    mcLowerC xL xU yL yU ζ = -((1 - ζ) * (xL * yL) + ζ * (xU * yU)) := by rfl

/-- Soundness of the parametrized McCormick upper envelope for `x * y` on `[xL, xU] × [yL, yU]`
with interpolation parameter `0 ≤ η ≤ 1`. -/
theorem mul_le_mcUpper {xL xU yL yU η x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    x * y ≤ mcUpperA xL xU yL yU η * x + mcUpperB xL xU yL yU η * y + mcUpperC xL xU yL yU η := by
  have hid :
      mcUpperA xL xU yL yU η * x + mcUpperB xL xU yL yU η * y + mcUpperC xL xU yL yU η - x * y =
        (1 - η) * ((x - xL) * (yU - y)) + η * ((xU - x) * (y - yL)) := by
    rw [mcUpperA_def, mcUpperB_def, mcUpperC_def]; ring
  have h1 := mul_nonneg (sub_nonneg.mpr hη1) (mul_nonneg (sub_nonneg.mpr hxL) (sub_nonneg.mpr hyU))
  have h2 := mul_nonneg hη0 (mul_nonneg (sub_nonneg.mpr hxU) (sub_nonneg.mpr hyL))
  linarith

/-- Soundness of the parametrized McCormick lower envelope for `x * y` on `[xL, xU] × [yL, yU]`
with interpolation parameter `0 ≤ ζ ≤ 1`. -/
theorem mcLower_le_mul {xL xU yL yU ζ x y : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hyL : yL ≤ y) (hyU : y ≤ yU)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    mcLowerA xL xU yL yU ζ * x + mcLowerB xL xU yL yU ζ * y + mcLowerC xL xU yL yU ζ ≤ x * y := by
  have hid :
      x * y - (mcLowerA xL xU yL yU ζ * x + mcLowerB xL xU yL yU ζ * y +
        mcLowerC xL xU yL yU ζ) =
        (1 - ζ) * ((x - xL) * (y - yL)) + ζ * ((xU - x) * (yU - y)) := by
    rw [mcLowerA_def, mcLowerB_def, mcLowerC_def]; ring
  have h1 := mul_nonneg (sub_nonneg.mpr hζ1) (mul_nonneg (sub_nonneg.mpr hxL) (sub_nonneg.mpr hyL))
  have h2 := mul_nonneg hζ0 (mul_nonneg (sub_nonneg.mpr hxU) (sub_nonneg.mpr hyU))
  linarith

/-- Coefficient vector for affine upper substitution into `A * X + B * Y + C`. -/
def mcSubstUpperVec {d : ℕ} (A B : ℝ) (axL axU ayL ayU : Fin d → ℝ) : Fin d → ℝ :=
  posPart A • axU + negPart A • axL + posPart B • ayU + negPart B • ayL

/-- Bias constant for affine upper substitution into `A * X + B * Y + C`. -/
def mcSubstUpperConst (A B C cxL cxU cyL cyU : ℝ) : ℝ :=
  posPart A * cxU + negPart A * cxL + posPart B * cyU + negPart B * cyL + C

/-- Coefficient vector for affine lower substitution into `A * X + B * Y + C`. -/
def mcSubstLowerVec {d : ℕ} (A B : ℝ) (axL axU ayL ayU : Fin d → ℝ) : Fin d → ℝ :=
  posPart A • axL + negPart A • axU + posPart B • ayL + negPart B • ayU

/-- Bias constant for affine lower substitution into `A * X + B * Y + C`. -/
def mcSubstLowerConst (A B C cxL cxU cyL cyU : ℝ) : ℝ :=
  posPart A * cxL + negPart A * cxU + posPart B * cyL + negPart B * cyU + C

theorem mcSubstUpperVec_def {d : ℕ} (A B : ℝ) (axL axU ayL ayU : Fin d → ℝ) :
    mcSubstUpperVec A B axL axU ayL ayU =
      posPart A • axU + negPart A • axL + posPart B • ayU + negPart B • ayL := by rfl

theorem mcSubstUpperConst_def (A B C cxL cxU cyL cyU : ℝ) :
    mcSubstUpperConst A B C cxL cxU cyL cyU =
      posPart A * cxU + negPart A * cxL + posPart B * cyU + negPart B * cyL + C := by rfl

theorem mcSubstLowerVec_def {d : ℕ} (A B : ℝ) (axL axU ayL ayU : Fin d → ℝ) :
    mcSubstLowerVec A B axL axU ayL ayU =
      posPart A • axL + negPart A • axU + posPart B • ayL + negPart B • ayU := by rfl

theorem mcSubstLowerConst_def (A B C cxL cxU cyL cyU : ℝ) :
    mcSubstLowerConst A B C cxL cxU cyL cyU =
      posPart A * cxL + negPart A * cxU + posPart B * cyL + negPart B * cyU + C := by rfl

/-- Upper substitution bound for `A * X + B * Y + C` under affine bounds on `X, Y`. -/
theorem le_mcSubstUpper {d : ℕ} (A B C : ℝ) {axL axU ayL ayU z : Fin d → ℝ}
    {cxL cxU cyL cyU X Y : ℝ}
    (hxL : axL ⬝ᵥ z + cxL ≤ X) (hxU : X ≤ axU ⬝ᵥ z + cxU)
    (hyL : ayL ⬝ᵥ z + cyL ≤ Y) (hyU : Y ≤ ayU ⬝ᵥ z + cyU) :
    A * X + B * Y + C ≤
      mcSubstUpperVec A B axL axU ayL ayU ⬝ᵥ z + mcSubstUpperConst A B C cxL cxU cyL cyU := by
  have hAX := mul_le_of_bounds (a := A) hxL hxU
  have hBY := mul_le_of_bounds (a := B) hyL hyU
  rw [mcSubstUpperVec_def, mcSubstUpperConst_def]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

/-- Lower substitution bound for `A * X + B * Y + C` under affine bounds on `X, Y`. -/
theorem mcSubstLower_le {d : ℕ} (A B C : ℝ) {axL axU ayL ayU z : Fin d → ℝ}
    {cxL cxU cyL cyU X Y : ℝ}
    (hxL : axL ⬝ᵥ z + cxL ≤ X) (hxU : X ≤ axU ⬝ᵥ z + cxU)
    (hyL : ayL ⬝ᵥ z + cyL ≤ Y) (hyU : Y ≤ ayU ⬝ᵥ z + cyU) :
    mcSubstLowerVec A B axL axU ayL ayU ⬝ᵥ z + mcSubstLowerConst A B C cxL cxU cyL cyU ≤
      A * X + B * Y + C := by
  have hAX := le_mul_of_bounds (a := A) hxL hxU
  have hBY := le_mul_of_bounds (a := B) hyL hyU
  rw [mcSubstLowerVec_def, mcSubstLowerConst_def]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

/-- Affine-substituted McCormick upper bound for `X * Y` in terms of `z`. -/
theorem mul_le_mcUpper_affine {d : ℕ} {xL xU yL yU η X Y : ℝ}
    {axL axU ayL ayU z : Fin d → ℝ} {cxL cxU cyL cyU : ℝ}
    (hxL : xL ≤ X) (hxU : X ≤ xU) (hyL : yL ≤ Y) (hyU : Y ≤ yU) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (haxL : axL ⬝ᵥ z + cxL ≤ X) (haxU : X ≤ axU ⬝ᵥ z + cxU)
    (hayL : ayL ⬝ᵥ z + cyL ≤ Y) (hayU : Y ≤ ayU ⬝ᵥ z + cyU) :
    X * Y ≤
      mcSubstUpperVec (mcUpperA xL xU yL yU η) (mcUpperB xL xU yL yU η) axL axU ayL ayU ⬝ᵥ z +
        mcSubstUpperConst (mcUpperA xL xU yL yU η) (mcUpperB xL xU yL yU η)
          (mcUpperC xL xU yL yU η) cxL cxU cyL cyU :=
  le_trans (mul_le_mcUpper hxL hxU hyL hyU hη0 hη1)
    (le_mcSubstUpper (mcUpperA xL xU yL yU η) (mcUpperB xL xU yL yU η) (mcUpperC xL xU yL yU η)
      haxL haxU hayL hayU)

/-- Affine-substituted McCormick lower bound for `X * Y` in terms of `z`. -/
theorem mcLower_affine_le_mul {d : ℕ} {xL xU yL yU ζ X Y : ℝ}
    {axL axU ayL ayU z : Fin d → ℝ} {cxL cxU cyL cyU : ℝ}
    (hxL : xL ≤ X) (hxU : X ≤ xU) (hyL : yL ≤ Y) (hyU : Y ≤ yU) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (haxL : axL ⬝ᵥ z + cxL ≤ X) (haxU : X ≤ axU ⬝ᵥ z + cxU)
    (hayL : ayL ⬝ᵥ z + cyL ≤ Y) (hayU : Y ≤ ayU ⬝ᵥ z + cyU) :
    mcSubstLowerVec (mcLowerA xL xU yL yU ζ) (mcLowerB xL xU yL yU ζ) axL axU ayL ayU ⬝ᵥ z +
        mcSubstLowerConst (mcLowerA xL xU yL yU ζ) (mcLowerB xL xU yL yU ζ)
          (mcLowerC xL xU yL yU ζ) cxL cxU cyL cyU ≤ X * Y :=
  le_trans
    (mcSubstLower_le (mcLowerA xL xU yL yU ζ) (mcLowerB xL xU yL yU ζ) (mcLowerC xL xU yL yU ζ)
      haxL haxU hayL hayU)
    (mcLower_le_mul hxL hxU hyL hyU hζ0 hζ1)

/-- Combined affine-substituted McCormick lower and upper bounds on `X * Y` in terms of `z`. -/
theorem affine_mccormick_bounds {d : ℕ} {xL xU yL yU η ζ X Y : ℝ}
    {axL axU ayL ayU z : Fin d → ℝ} {cxL cxU cyL cyU : ℝ}
    (hxL : xL ≤ X) (hxU : X ≤ xU) (hyL : yL ≤ Y) (hyU : Y ≤ yU)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (haxL : axL ⬝ᵥ z + cxL ≤ X) (haxU : X ≤ axU ⬝ᵥ z + cxU)
    (hayL : ayL ⬝ᵥ z + cyL ≤ Y) (hayU : Y ≤ ayU ⬝ᵥ z + cyU) :
    (mcSubstLowerVec (mcLowerA xL xU yL yU ζ) (mcLowerB xL xU yL yU ζ) axL axU ayL ayU ⬝ᵥ z +
        mcSubstLowerConst (mcLowerA xL xU yL yU ζ) (mcLowerB xL xU yL yU ζ)
          (mcLowerC xL xU yL yU ζ) cxL cxU cyL cyU ≤ X * Y) ∧
      (X * Y ≤
        mcSubstUpperVec (mcUpperA xL xU yL yU η) (mcUpperB xL xU yL yU η) axL axU ayL ayU ⬝ᵥ z +
          mcSubstUpperConst (mcUpperA xL xU yL yU η) (mcUpperB xL xU yL yU η)
            (mcUpperC xL xU yL yU η) cxL cxU cyL cyU) :=
  ⟨mcLower_affine_le_mul hxL hxU hyL hyU hζ0 hζ1 haxL haxU hayL hayU,
    mul_le_mcUpper_affine hxL hxU hyL hyU hη0 hη1 haxL haxU hayL hayU⟩

end McCormickEnvelopes

/-! ### 1D Affine Functions and Linear Relaxations -/

section LinearRelaxations

/-- One-dimensional affine function `y ↦ slope * y + intercept`. -/
@[ext]
structure AffineFun where
  /-- Linear slope coefficient. -/
  slope : ℝ
  /-- Constant intercept term. -/
  intercept : ℝ

namespace AffineFun

/-- Evaluation of an `AffineFun` at `y : ℝ`. -/
def eval (L : AffineFun) (y : ℝ) : ℝ := L.slope * y + L.intercept

/-- Definitional formula for `AffineFun.eval`. -/
theorem eval_def (L : AffineFun) (y : ℝ) : L.eval y = L.slope * y + L.intercept := by rfl

@[simp, grind =] lemma eval_mk (a b y : ℝ) : (AffineFun.mk a b).eval y = a * y + b := by rfl

/-- `AffineFun` is nontrivial, witnessed by `0` and `1`. -/
instance instNontrivial : Nontrivial AffineFun :=
  ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ by
    have hb : (0 : ℝ) = 1 := congrArg intercept h
    norm_num at hb⟩⟩

/-- Pointwise sum of two affine functions. -/
@[expose, simps] def add (L₁ L₂ : AffineFun) : AffineFun :=
  ⟨L₁.slope + L₂.slope, L₁.intercept + L₂.intercept⟩

/-- Scalar multiple of an affine function. -/
@[expose, simps] def smul (c : ℝ) (L : AffineFun) : AffineFun := ⟨c * L.slope, c * L.intercept⟩

/-- Convex combination `(1 - α) • L₁ + α • L₂` of two affine functions. -/
@[expose, simps] def convexComb (α : ℝ) (L₁ L₂ : AffineFun) : AffineFun :=
  ⟨(1 - α) * L₁.slope + α * L₂.slope, (1 - α) * L₁.intercept + α * L₂.intercept⟩

/-- Input-negated affine function `y ↦ L.eval (-y)`. -/
@[expose, simps] def negInput (L : AffineFun) : AffineFun := ⟨-L.slope, L.intercept⟩

/-- Output-negated affine function `y ↦ -L.eval y`. -/
@[expose, simps] def negOut (L : AffineFun) : AffineFun := ⟨-L.slope, -L.intercept⟩

/-- Input-and-output-negated affine function `y ↦ -L.eval (-y)`. -/
@[expose, simps] def negBoth (L : AffineFun) : AffineFun := ⟨L.slope, -L.intercept⟩

@[simp, grind =] theorem eval_add (L₁ L₂ : AffineFun) (y : ℝ) :
    (L₁.add L₂).eval y = L₁.eval y + L₂.eval y := by
  rw [eval_def, eval_def, eval_def, add_slope, add_intercept]; ring

@[simp, grind =] theorem eval_smul (c : ℝ) (L : AffineFun) (y : ℝ) :
    (L.smul c).eval y = c * L.eval y := by
  rw [eval_def, eval_def, smul_slope, smul_intercept]; ring

@[simp, grind =] theorem eval_convexComb (α : ℝ) (L₁ L₂ : AffineFun) (y : ℝ) :
    (convexComb α L₁ L₂).eval y = (1 - α) * L₁.eval y + α * L₂.eval y := by
  rw [eval_def, eval_def, eval_def, convexComb_slope, convexComb_intercept]; ring

@[simp, grind =] theorem eval_negInput (L : AffineFun) (y : ℝ) :
    L.negInput.eval y = L.eval (-y) := by
  rw [eval_def, eval_def, negInput_slope, negInput_intercept]; ring

@[simp, grind =] theorem eval_negOut (L : AffineFun) (y : ℝ) : L.negOut.eval y = -L.eval y := by
  rw [eval_def, eval_def, negOut_slope, negOut_intercept]; ring

@[simp, grind =] theorem eval_negBoth (L : AffineFun) (y : ℝ) :
    L.negBoth.eval y = -L.eval (-y) := by
  rw [eval_def, eval_def, negBoth_slope, negBoth_intercept]; ring

/-- Evaluation of an `AffineFun` is continuous. -/
theorem continuous_eval (L : AffineFun) : Continuous L.eval := by
  unfold eval; fun_prop

end AffineFun

/-- Linear upper and lower relaxation of `f : ℝ → ℝ` on `[l, u]`. -/
@[ext]
structure LinearRelaxation (f : ℝ → ℝ) (l u : ℝ) where
  /-- Affine lower bounding function on `[l, u]`. -/
  lower : AffineFun
  /-- Affine upper bounding function on `[l, u]`. -/
  upper : AffineFun
  /-- Soundness of the lower affine bound on `[l, u]`. -/
  lower_le : ∀ y ∈ Set.Icc l u, lower.eval y ≤ f y
  /-- Soundness of the upper affine bound on `[l, u]`. -/
  le_upper : ∀ y ∈ Set.Icc l u, f y ≤ upper.eval y

/-- Secant line joining `(l, f l)` and `(u, f u)`, returning the constant line `y ↦ f l` when
`u = l` to avoid division by zero. -/
def secantLine (f : ℝ → ℝ) (l u : ℝ) : AffineFun :=
  if u = l then ⟨0, f l⟩
  else ⟨(f u - f l) / (u - l), f l - (f u - f l) / (u - l) * l⟩

/-- Tangent line to `f` at `d` with derivative slope `f' d`. -/
def tangentLine (f f' : ℝ → ℝ) (d : ℝ) : AffineFun := ⟨f' d, f d - f' d * d⟩

/-- Degenerate secant line when `u = l`. -/
theorem secantLine_eq_of_eq (f : ℝ → ℝ) {l u : ℝ} (h : u = l) : secantLine f l u = ⟨0, f l⟩ := by
  rw [secantLine]; split_ifs; rfl

/-- Slope of `secantLine f l u` when `u ≠ l`. -/
theorem secantLine_slope_of_ne (f : ℝ → ℝ) {l u : ℝ} (h : u ≠ l) :
    (secantLine f l u).slope = (f u - f l) / (u - l) := by
  rw [secantLine]; split_ifs with heq <;> first | exact absurd heq h | rfl

/-- `secantLine f l u` matches `f l` at the left endpoint `l`. -/
@[simp] theorem secantLine_eval_left (f : ℝ → ℝ) (l u : ℝ) : (secantLine f l u).eval l = f l := by
  rw [secantLine]; split_ifs <;> simp only [AffineFun.eval_mk] <;> ring

/-- `secantLine f l u` matches `f u` at the right endpoint `u`. -/
@[simp] theorem secantLine_eval_right (f : ℝ → ℝ) (l u : ℝ) : (secantLine f l u).eval u = f u := by
  rw [secantLine]; split_ifs with h
  · subst h; simp
  · simp only [AffineFun.eval_mk]; field_simp [sub_ne_zero.mpr h]; ring

/-- Left-anchored point-slope form of `secantLine f l u` when `u ≠ l`. -/
theorem secantLine_eval_eq_left_add (f : ℝ → ℝ) {l u : ℝ} (h : u ≠ l) (y : ℝ) :
    (secantLine f l u).eval y = f l + (f u - f l) / (u - l) * (y - l) := by
  rw [secantLine]
  split_ifs with heq <;> first | exact absurd heq h | (simp only [AffineFun.eval_mk]; ring)

/-- Right-anchored point-slope form of `secantLine f l u` when `u ≠ l`. -/
theorem secantLine_eval_eq_right_add (f : ℝ → ℝ) {l u : ℝ} (h : u ≠ l) (y : ℝ) :
    (secantLine f l u).eval y = f u + (f u - f l) / (u - l) * (y - u) := by
  rw [secantLine]
  split_ifs with heq
  · exact absurd heq h
  · simp only [AffineFun.eval_mk]; field_simp [sub_ne_zero.mpr h]; ring

/-- Convex-combination form of `secantLine f l u` when `u ≠ l`. -/
theorem secantLine_eval_eq_combo (f : ℝ → ℝ) {l u : ℝ} (h : u ≠ l) (y : ℝ) :
    (secantLine f l u).eval y = (1 - (y - l) / (u - l)) * f l + ((y - l) / (u - l)) * f u := by
  rw [secantLine_eval_eq_left_add f h]; field_simp [sub_ne_zero.mpr h]; ring

/-- Secant line of `-f` equals `(secantLine f l u).negOut`. -/
theorem secantLine_neg (f : ℝ → ℝ) (l u : ℝ) :
    secantLine (-f) l u = (secantLine f l u).negOut := by
  ext <;> rw [secantLine, secantLine] <;> split_ifs <;> simp <;> ring

@[simp, grind =] lemma tangentLine_slope (f f' : ℝ → ℝ) (d : ℝ) :
    (tangentLine f f' d).slope = f' d := by rfl

@[simp, grind =] lemma tangentLine_intercept (f f' : ℝ → ℝ) (d : ℝ) :
    (tangentLine f f' d).intercept = f d - f' d * d := by rfl

/-- Point-slope evaluation formula for `tangentLine f f' d`. -/
theorem tangentLine_eval (f f' : ℝ → ℝ) (d y : ℝ) :
    (tangentLine f f' d).eval y = f d + f' d * (y - d) := by
  rw [AffineFun.eval_def, tangentLine_slope, tangentLine_intercept]; ring

/-- `tangentLine f f' d` agrees with `f d` at the tangency point `d`. -/
@[simp] theorem tangentLine_eval_self (f f' : ℝ → ℝ) (d : ℝ) :
    (tangentLine f f' d).eval d = f d := by rw [tangentLine_eval]; ring

/-- Tangent line of `(-f, -f')` equals `(tangentLine f f' d).negOut`. -/
theorem tangentLine_neg (f f' : ℝ → ℝ) (d : ℝ) :
    tangentLine (-f) (-f') d = (tangentLine f f' d).negOut := by
  ext <;> simp [tangentLine]; ring

/-- First-order convexity tangent lower bound on any convex set `S ⊆ ℝ`. -/
theorem tangentLine_le_of_convexOn {S : Set ℝ} {f f' : ℝ → ℝ} {d : ℝ}
    (hf : ConvexOn ℝ S f) (hdS : d ∈ S) (hd : HasDerivWithinAt f (f' d) S d) :
    ∀ y ∈ S, (tangentLine f f' d).eval y ≤ f y := by
  intro y hyS
  rw [tangentLine_eval]
  rcases lt_trichotomy d y with hdy | rfl | hyd
  · have hslope := hf.le_slope_of_hasDerivWithinAt hdS hyS hdy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hdy)] at hslope; linarith
  · simp
  · have hslope := hf.slope_le_of_hasDerivWithinAt hyS hdS hyd hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyd)] at hslope; linarith

/-- First-order concavity tangent upper bound on any convex set `S ⊆ ℝ`. -/
theorem le_tangentLine_of_concaveOn {S : Set ℝ} {f f' : ℝ → ℝ} {d : ℝ}
    (hf : ConcaveOn ℝ S f) (hdS : d ∈ S) (hd : HasDerivWithinAt f (f' d) S d) :
    ∀ y ∈ S, f y ≤ (tangentLine f f' d).eval y := by
  intro y hyS
  have hd' : HasDerivWithinAt (-f) ((-f') d) S d := hd.neg
  have hconv := tangentLine_le_of_convexOn hf.neg hdS hd' y hyS
  rw [tangentLine_neg, AffineFun.eval_negOut] at hconv
  simp only [Pi.neg_apply] at hconv
  linarith

private lemma lineMap_Icc_params {a b y : ℝ} (hlt : a < b) (hy : y ∈ Set.Icc a b) :
    0 ≤ (y - a) / (b - a) ∧ 0 ≤ 1 - (y - a) / (b - a) ∧
      (1 - (y - a) / (b - a)) • a + ((y - a) / (b - a)) • b = y := by
  have hsub : 0 < b - a := sub_pos.mpr hlt
  refine ⟨div_nonneg (sub_nonneg.mpr hy.1) hsub.le,
    sub_nonneg.mpr ((div_le_one hsub).mpr (by linarith [hy.2])), ?_⟩
  simp only [smul_eq_mul]; field_simp [hsub.ne']; ring

/-- Convexity secant upper bound on `[l, u]`. -/
theorem le_secantLine_of_convexOn {f : ℝ → ℝ} {l u : ℝ} (hf : ConvexOn ℝ (Set.Icc l u) f) :
    ∀ y ∈ Set.Icc l u, f y ≤ (secantLine f l u).eval y := by
  intro y hy
  by_cases heq : u = l
  · have hyl : y = l := le_antisymm (heq ▸ hy.2) hy.1
    subst hyl; rw [secantLine_eval_left]
  · have hlt : l < u := lt_of_le_of_ne (le_trans hy.1 hy.2) (Ne.symm heq)
    obtain ⟨ht0, ht1, hcombo⟩ := lineMap_Icc_params hlt hy
    have hcvx := hf.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ ht1 ht0 (by ring)
    rw [hcombo, smul_eq_mul, smul_eq_mul] at hcvx
    rwa [secantLine_eval_eq_combo f heq y]

/-- Concavity secant lower bound on `[l, u]`. -/
theorem secantLine_le_of_concaveOn {f : ℝ → ℝ} {l u : ℝ} (hf : ConcaveOn ℝ (Set.Icc l u) f) :
    ∀ y ∈ Set.Icc l u, (secantLine f l u).eval y ≤ f y := by
  intro y hy
  have hcvx := le_secantLine_of_convexOn hf.neg y hy
  rw [secantLine_neg, AffineFun.eval_negOut] at hcvx
  simp only [Pi.neg_apply] at hcvx
  linarith

/-- Linear relaxation of a convex function on `[l, u]` using the tangent at `d ∈ [l, u]` as the
lower bound and the endpoint secant as the upper bound. -/
def LinearRelaxation.ofConvexOn {f f' : ℝ → ℝ} {l u d : ℝ}
    (hf : ConvexOn ℝ (Set.Icc l u) f) (hd : d ∈ Set.Icc l u)
    (hderiv : HasDerivWithinAt f (f' d) (Set.Icc l u) d) : LinearRelaxation f l u where
  lower := tangentLine f f' d
  upper := secantLine f l u
  lower_le := tangentLine_le_of_convexOn hf hd hderiv
  le_upper := le_secantLine_of_convexOn hf

@[simp, grind =] lemma LinearRelaxation.ofConvexOn_lower {f f' : ℝ → ℝ} {l u d : ℝ}
    (hf : ConvexOn ℝ (Set.Icc l u) f) (hd : d ∈ Set.Icc l u)
    (hderiv : HasDerivWithinAt f (f' d) (Set.Icc l u) d) :
    (LinearRelaxation.ofConvexOn hf hd hderiv).lower = tangentLine f f' d := by rfl

@[simp, grind =] lemma LinearRelaxation.ofConvexOn_upper {f f' : ℝ → ℝ} {l u d : ℝ}
    (hf : ConvexOn ℝ (Set.Icc l u) f) (hd : d ∈ Set.Icc l u)
    (hderiv : HasDerivWithinAt f (f' d) (Set.Icc l u) d) :
    (LinearRelaxation.ofConvexOn hf hd hderiv).upper = secantLine f l u := by rfl

/-- Linear relaxation of a concave function on `[l, u]` using the endpoint secant as the lower
bound and the tangent at `d ∈ [l, u]` as the upper bound. -/
def LinearRelaxation.ofConcaveOn {f f' : ℝ → ℝ} {l u d : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc l u) f) (hd : d ∈ Set.Icc l u)
    (hderiv : HasDerivWithinAt f (f' d) (Set.Icc l u) d) : LinearRelaxation f l u where
  lower := secantLine f l u
  upper := tangentLine f f' d
  lower_le := secantLine_le_of_concaveOn hf
  le_upper := le_tangentLine_of_concaveOn hf hd hderiv

@[simp, grind =] lemma LinearRelaxation.ofConcaveOn_lower {f f' : ℝ → ℝ} {l u d : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc l u) f) (hd : d ∈ Set.Icc l u)
    (hderiv : HasDerivWithinAt f (f' d) (Set.Icc l u) d) :
    (LinearRelaxation.ofConcaveOn hf hd hderiv).lower = secantLine f l u := by rfl

@[simp, grind =] lemma LinearRelaxation.ofConcaveOn_upper {f f' : ℝ → ℝ} {l u d : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc l u) f) (hd : d ∈ Set.Icc l u)
    (hderiv : HasDerivWithinAt f (f' d) (Set.Icc l u) d) :
    (LinearRelaxation.ofConcaveOn hf hd hderiv).upper = tangentLine f f' d := by rfl

/-- Convex combination of two valid affine lower bounds remains a valid lower bound. -/
theorem convexComb_le_of_le {s : Set ℝ} {f : ℝ → ℝ} {L₁ L₂ : AffineFun} {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hL₁ : ∀ y ∈ s, L₁.eval y ≤ f y) (hL₂ : ∀ y ∈ s, L₂.eval y ≤ f y) :
    ∀ y ∈ s, (AffineFun.convexComb α L₁ L₂).eval y ≤ f y := by
  intro y hy; rw [AffineFun.eval_convexComb]
  have h1y := mul_le_mul_of_nonneg_left (hL₁ y hy) (sub_nonneg.mpr h1)
  have h2y := mul_le_mul_of_nonneg_left (hL₂ y hy) h0
  linarith

/-- Convex combination of two valid affine upper bounds remains a valid upper bound. -/
theorem le_convexComb_of_le {s : Set ℝ} {f : ℝ → ℝ} {U₁ U₂ : AffineFun} {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hU₁ : ∀ y ∈ s, f y ≤ U₁.eval y) (hU₂ : ∀ y ∈ s, f y ≤ U₂.eval y) :
    ∀ y ∈ s, f y ≤ (AffineFun.convexComb α U₁ U₂).eval y := by
  intro y hy; rw [AffineFun.eval_convexComb]
  have h1y := mul_le_mul_of_nonneg_left (hU₁ y hy) (sub_nonneg.mpr h1)
  have h2y := mul_le_mul_of_nonneg_left (hU₂ y hy) h0
  linarith

namespace LinearRelaxation

/-- Negation of a linear relaxation `R : LinearRelaxation f l u` gives a relaxation of `-f`. -/
def neg {f : ℝ → ℝ} {l u : ℝ} (R : LinearRelaxation f l u) : LinearRelaxation (-f) l u where
  lower := R.upper.negOut
  upper := R.lower.negOut
  lower_le y hy := by rw [AffineFun.eval_negOut]; exact neg_le_neg (R.le_upper y hy)
  le_upper y hy := by rw [AffineFun.eval_negOut]; exact neg_le_neg (R.lower_le y hy)

/-- Reflection of a linear relaxation on `[l, u]` across `0` for an even function
(`∀ y ∈ Set.Icc l u, f (-y) = f y`), producing a relaxation on `[-u, -l]`. -/
def reflectEven {f : ℝ → ℝ} {l u : ℝ} (R : LinearRelaxation f l u)
    (heven : ∀ y ∈ Set.Icc l u, f (-y) = f y) : LinearRelaxation f (-u) (-l) where
  lower := R.lower.negInput
  upper := R.upper.negInput
  lower_le y hy := by
    have hmy : -y ∈ Set.Icc l u := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hfy : f (-y) = f y := by simpa only [neg_neg] using (heven (-y) hmy).symm
    rw [AffineFun.eval_negInput, ← hfy]; exact R.lower_le (-y) hmy
  le_upper y hy := by
    have hmy : -y ∈ Set.Icc l u := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hfy : f (-y) = f y := by simpa only [neg_neg] using (heven (-y) hmy).symm
    rw [AffineFun.eval_negInput, ← hfy]; exact R.le_upper (-y) hmy

/-- Reflection of a linear relaxation on `[l, u]` across `0` for an odd function
(`∀ y ∈ Set.Icc l u, f (-y) = -f y`), producing a relaxation on `[-u, -l]`. -/
def reflectOdd {f : ℝ → ℝ} {l u : ℝ} (R : LinearRelaxation f l u)
    (hodd : ∀ y ∈ Set.Icc l u, f (-y) = -f y) : LinearRelaxation f (-u) (-l) where
  lower := R.upper.negBoth
  upper := R.lower.negBoth
  lower_le y hy := by
    have hmy : -y ∈ Set.Icc l u := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hfy : f y = -f (-y) := by have h := hodd (-y) hmy; rw [neg_neg] at h; linarith
    rw [AffineFun.eval_negBoth, hfy]; exact neg_le_neg (R.le_upper (-y) hmy)
  le_upper y hy := by
    have hmy : -y ∈ Set.Icc l u := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hfy : f y = -f (-y) := by have h := hodd (-y) hmy; rw [neg_neg] at h; linarith
    rw [AffineFun.eval_negBoth, hfy]; exact neg_le_neg (R.lower_le (-y) hmy)

/-- Convex combination of two linear relaxations on `[l, u]` for `0 ≤ α ≤ 1`. -/
def convexComb {f : ℝ → ℝ} {l u : ℝ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (R₁ R₂ : LinearRelaxation f l u) : LinearRelaxation f l u where
  lower := AffineFun.convexComb α R₁.lower R₂.lower
  upper := AffineFun.convexComb α R₁.upper R₂.upper
  lower_le := convexComb_le_of_le h0 h1 R₁.lower_le R₂.lower_le
  le_upper := le_convexComb_of_le h0 h1 R₁.le_upper R₂.le_upper

end LinearRelaxation

private lemma affine_le_of_concaveOn_endpoints {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) {L : AffineFun}
    (ha : L.eval a ≤ f a) (hb : L.eval b ≤ f b) :
    ∀ y ∈ Set.Icc a b, L.eval y ≤ f y := by
  intro y hy
  by_cases heq : b = a
  · have hya : y = a := le_antisymm (heq ▸ hy.2) hy.1; subst hya; exact ha
  · have hlt : a < b := lt_of_le_of_ne (le_trans hy.1 hy.2) (Ne.symm heq)
    obtain ⟨ht0, ht1, hcombo⟩ := lineMap_Icc_params hlt hy
    have hconc := hf.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ ht1 ht0 (by ring)
    rw [hcombo, smul_eq_mul, smul_eq_mul] at hconc
    let t : ℝ := (y - a) / (b - a)
    have hL : L.eval y = (1 - t) * L.eval a + t * L.eval b := by
      rw [AffineFun.eval_def, AffineFun.eval_def, AffineFun.eval_def]
      have hy_eq : y = (1 - t) * a + t * b := by simpa only [smul_eq_mul] using hcombo.symm
      rw [hy_eq]; ring
    nlinarith

private lemma le_affine_of_convexOn_endpoints {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) {U : AffineFun}
    (ha : f a ≤ U.eval a) (hb : f b ≤ U.eval b) :
    ∀ y ∈ Set.Icc a b, f y ≤ U.eval y := by
  intro y hy
  have hneg := affine_le_of_concaveOn_endpoints hf.neg (L := U.negOut)
    (by rw [AffineFun.eval_negOut]; exact neg_le_neg ha)
    (by rw [AffineFun.eval_negOut]; exact neg_le_neg hb) y hy
  rw [AffineFun.eval_negOut] at hneg
  simp only [Pi.neg_apply] at hneg
  linarith

private lemma continuousOn_tangent_diff {f f' : ℝ → ℝ} {s t : Set ℝ} (c : ℝ)
    (hsub : s ⊆ t) (hf : ContinuousOn f t) (hf' : ContinuousOn f' t) :
    ContinuousOn (fun d ↦ (tangentLine f f' d).eval c - f c) s := by
  have heq : (fun d ↦ (tangentLine f f' d).eval c - f c) = fun d ↦ f d + f' d * (c - d) - f c := by
    ext d; rw [tangentLine_eval]
  rw [heq]
  exact ((hf.mono hsub).add ((hf'.mono hsub).mul (continuousOn_const.sub continuousOn_id))).sub
    continuousOn_const

/-- Lower linear relaxation existence for a `C¹` function that is convex on `[l, m]` and concave
on `[m, u]` (`l ≤ m ≤ u`): either there is a tangent line at some `d ∈ [l, m]` passing through
`(u, f u)`, or the endpoint secant `secantLine f l u` itself lies below `f` on all of `[l, u]`. -/
theorem linearRelaxation_of_convex_concave_lower {f f' : ℝ → ℝ} {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hconv : ConvexOn ℝ (Set.Icc l m) f) (hconc : ConcaveOn ℝ (Set.Icc m u) f)
    (hf' : ContinuousOn f' (Set.Icc l u))
    (hderiv : ∀ x ∈ Set.Icc l u, HasDerivWithinAt f (f' x) (Set.Icc l u) x) :
    ∃ L : AffineFun, (∀ y ∈ Set.Icc l u, L.eval y ≤ f y) ∧
      ((∃ d ∈ Set.Icc l m, L = tangentLine f f' d ∧ L.eval u = f u) ∨
        L = secantLine f l u) := by
  have hlu : l ≤ u := le_trans hlm hmu
  have hf_cont : ContinuousOn f (Set.Icc l u) := fun x hx ↦ (hderiv x hx).continuousWithinAt
  let g : ℝ → ℝ := fun d ↦ (tangentLine f f' d).eval u - f u
  have hg_cont := continuousOn_tangent_diff u (Set.Icc_subset_Icc_right hmu) hf_cont hf'
  have hgm : 0 ≤ g m := by
    have htan := le_tangentLine_of_concaveOn hconc ⟨le_rfl, hmu⟩
      ((hderiv m ⟨hlm, hmu⟩).mono (Set.Icc_subset_Icc_left hlm)) u ⟨hmu, le_rfl⟩
    dsimp only [g]; linarith
  by_cases hgl : g l ≤ 0
  · obtain ⟨d, hd_mem, hgd⟩ := intermediate_value_Icc hlm hg_cont ⟨hgl, hgm⟩
    refine ⟨tangentLine f f' d, ?_, Or.inl ⟨d, hd_mem, rfl, sub_eq_zero.mp hgd⟩⟩
    have hleft := tangentLine_le_of_convexOn hconv hd_mem
      ((hderiv d (Set.Icc_subset_Icc_right hmu hd_mem)).mono (Set.Icc_subset_Icc_right hmu))
    have hright := affine_le_of_concaveOn_endpoints hconc (hleft m ⟨hlm, le_rfl⟩)
      (le_of_eq (sub_eq_zero.mp hgd))
    intro y hy; rcases le_total y m with hym | hmy
    · exact hleft y ⟨hy.1, hym⟩
    · exact hright y ⟨hmy, hy.2⟩
  · have hgl_pos : 0 < g l := lt_of_not_ge hgl
    have hlt_lu : l < u := lt_of_le_of_ne hlu fun heq ↦ by subst heq; simp [g] at hgl_pos
    have hslope_lt : (f u - f l) / (u - l) < f' l := by
      rw [div_lt_iff₀ (sub_pos.mpr hlt_lu)]
      dsimp only [g] at hgl_pos; rw [tangentLine_eval] at hgl_pos; linarith
    refine ⟨secantLine f l u, ?_, Or.inr rfl⟩
    have hleft : ∀ y ∈ Set.Icc l m, (secantLine f l u).eval y ≤ f y := fun y hy ↦ by
      have htan := tangentLine_le_of_convexOn hconv ⟨le_rfl, hlm⟩
        ((hderiv l ⟨le_rfl, hlu⟩).mono (Set.Icc_subset_Icc_right hmu)) y hy
      rw [tangentLine_eval] at htan
      rw [secantLine_eval_eq_left_add f hlt_lu.ne' y]
      have hmul := mul_le_mul_of_nonneg_right hslope_lt.le (sub_nonneg.mpr hy.1)
      linarith
    have hright := affine_le_of_concaveOn_endpoints hconc (hleft m ⟨hlm, le_rfl⟩)
      (le_of_eq (secantLine_eval_right f l u))
    intro y hy; rcases le_total y m with hym | hmy
    · exact hleft y ⟨hy.1, hym⟩
    · exact hright y ⟨hmy, hy.2⟩

/-- Upper linear relaxation existence for a `C¹` function that is convex on `[l, m]` and concave
on `[m, u]` (`l ≤ m ≤ u`): either there is a tangent line at some `d ∈ [m, u]` passing through
`(l, f l)`, or the endpoint secant `secantLine f l u` itself lies above `f` on all of `[l, u]`. -/
theorem linearRelaxation_of_convex_concave_upper {f f' : ℝ → ℝ} {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hconv : ConvexOn ℝ (Set.Icc l m) f) (hconc : ConcaveOn ℝ (Set.Icc m u) f)
    (hf' : ContinuousOn f' (Set.Icc l u))
    (hderiv : ∀ x ∈ Set.Icc l u, HasDerivWithinAt f (f' x) (Set.Icc l u) x) :
    ∃ U : AffineFun, (∀ y ∈ Set.Icc l u, f y ≤ U.eval y) ∧
      ((∃ d ∈ Set.Icc m u, U = tangentLine f f' d ∧ U.eval l = f l) ∨
        U = secantLine f l u) := by
  have hlu : l ≤ u := le_trans hlm hmu
  have hf_cont : ContinuousOn f (Set.Icc l u) := fun x hx ↦ (hderiv x hx).continuousWithinAt
  let h : ℝ → ℝ := fun d ↦ (tangentLine f f' d).eval l - f l
  have hh_cont := continuousOn_tangent_diff l (Set.Icc_subset_Icc_left hlm) hf_cont hf'
  have hhm : h m ≤ 0 := by
    have htan := tangentLine_le_of_convexOn hconv ⟨hlm, le_rfl⟩
      ((hderiv m ⟨hlm, hmu⟩).mono (Set.Icc_subset_Icc_right hmu)) l ⟨le_rfl, hlm⟩
    dsimp only [h]; linarith
  by_cases hhu : 0 ≤ h u
  · obtain ⟨d, hd_mem, hhd⟩ := intermediate_value_Icc hmu hh_cont ⟨hhm, hhu⟩
    refine ⟨tangentLine f f' d, ?_, Or.inl ⟨d, hd_mem, rfl, sub_eq_zero.mp hhd⟩⟩
    have hright := le_tangentLine_of_concaveOn hconc hd_mem
      ((hderiv d (Set.Icc_subset_Icc_left hlm hd_mem)).mono (Set.Icc_subset_Icc_left hlm))
    have hleft := le_affine_of_convexOn_endpoints hconv (le_of_eq (sub_eq_zero.mp hhd).symm)
      (hright m ⟨le_rfl, hmu⟩)
    intro y hy; rcases le_total y m with hym | hmy
    · exact hleft y ⟨hy.1, hym⟩
    · exact hright y ⟨hmy, hy.2⟩
  · have hhu_neg : h u < 0 := lt_of_not_ge hhu
    have hlt_lu : l < u := lt_of_le_of_ne hlu fun heq ↦ by subst heq; simp [h] at hhu_neg
    have hslope_lt : (f u - f l) / (u - l) < f' u := by
      rw [div_lt_iff₀ (sub_pos.mpr hlt_lu)]
      dsimp only [h] at hhu_neg; rw [tangentLine_eval] at hhu_neg; linarith
    refine ⟨secantLine f l u, ?_, Or.inr rfl⟩
    have hright : ∀ y ∈ Set.Icc m u, f y ≤ (secantLine f l u).eval y := fun y hy ↦ by
      have htan := le_tangentLine_of_concaveOn hconc ⟨hmu, le_rfl⟩
        ((hderiv u ⟨hlu, le_rfl⟩).mono (Set.Icc_subset_Icc_left hlm)) y hy
      rw [tangentLine_eval] at htan
      rw [secantLine_eval_eq_right_add f hlt_lu.ne' y]
      have hmul := mul_le_mul_of_nonpos_right hslope_lt.le (sub_nonpos.mpr hy.2)
      linarith
    have hleft := le_affine_of_convexOn_endpoints hconv (le_of_eq (secantLine_eval_left f l u).symm)
      (hright m ⟨le_rfl, hmu⟩)
    intro y hy; rcases le_total y m with hym | hmy
    · exact hleft y ⟨hy.1, hym⟩
    · exact hright y ⟨hmy, hy.2⟩

/-- Combined `LinearRelaxation` existence for a `C¹` function convex on `[l, m]` and concave on
`[m, u]` (`l ≤ m ≤ u`). -/
theorem linearRelaxation_of_convex_concave {f f' : ℝ → ℝ} {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hconv : ConvexOn ℝ (Set.Icc l m) f) (hconc : ConcaveOn ℝ (Set.Icc m u) f)
    (hf' : ContinuousOn f' (Set.Icc l u))
    (hderiv : ∀ x ∈ Set.Icc l u, HasDerivWithinAt f (f' x) (Set.Icc l u) x) :
    ∃ R : LinearRelaxation f l u,
      ((∃ d ∈ Set.Icc l m, R.lower = tangentLine f f' d ∧ R.lower.eval u = f u) ∨
        R.lower = secantLine f l u) ∧
      ((∃ d ∈ Set.Icc m u, R.upper = tangentLine f f' d ∧ R.upper.eval l = f l) ∨
        R.upper = secantLine f l u) := by
  obtain ⟨L, hL_bound, hL_char⟩ :=
    linearRelaxation_of_convex_concave_lower hlm hmu hconv hconc hf' hderiv
  obtain ⟨U, hU_bound, hU_char⟩ :=
    linearRelaxation_of_convex_concave_upper hlm hmu hconv hconc hf' hderiv
  exact ⟨⟨L, U, hL_bound, hU_bound⟩, hL_char, hU_char⟩

/-- Dual lower linear relaxation existence for a `C¹` function concave on `[l, m]` and convex on
`[m, u]` (`l ≤ m ≤ u`): either a tangent at some `d ∈ [m, u]` passing through `(l, f l)` or the
secant `secantLine f l u`. -/
theorem linearRelaxation_of_concave_convex_lower {f f' : ℝ → ℝ} {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hconc : ConcaveOn ℝ (Set.Icc l m) f) (hconv : ConvexOn ℝ (Set.Icc m u) f)
    (hf' : ContinuousOn f' (Set.Icc l u))
    (hderiv : ∀ x ∈ Set.Icc l u, HasDerivWithinAt f (f' x) (Set.Icc l u) x) :
    ∃ L : AffineFun, (∀ y ∈ Set.Icc l u, L.eval y ≤ f y) ∧
      ((∃ d ∈ Set.Icc m u, L = tangentLine f f' d ∧ L.eval l = f l) ∨
        L = secantLine f l u) := by
  obtain ⟨U, hU_bound, hU_char⟩ := linearRelaxation_of_convex_concave_upper
    (f := -f) (f' := -f') hlm hmu hconc.neg hconv.neg hf'.neg (fun x hx ↦ (hderiv x hx).neg)
  refine ⟨U.negOut, fun y hy ↦ ?_, ?_⟩
  · rw [AffineFun.eval_negOut]; have hU := hU_bound y hy; simp only [Pi.neg_apply] at hU; linarith
  · rcases hU_char with ⟨d, hd, rfl, hdl⟩ | rfl
    · refine Or.inl ⟨d, hd, ?_, ?_⟩
      · rw [tangentLine_neg]; ext <;> simp
      · rw [AffineFun.eval_negOut]; simp only [Pi.neg_apply] at hdl; linarith
    · refine Or.inr ?_; rw [secantLine_neg]; ext <;> simp

/-- Dual upper linear relaxation existence for a `C¹` function concave on `[l, m]` and convex on
`[m, u]` (`l ≤ m ≤ u`): either a tangent at some `d ∈ [l, m]` passing through `(u, f u)` or the
secant `secantLine f l u`. -/
theorem linearRelaxation_of_concave_convex_upper {f f' : ℝ → ℝ} {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hconc : ConcaveOn ℝ (Set.Icc l m) f) (hconv : ConvexOn ℝ (Set.Icc m u) f)
    (hf' : ContinuousOn f' (Set.Icc l u))
    (hderiv : ∀ x ∈ Set.Icc l u, HasDerivWithinAt f (f' x) (Set.Icc l u) x) :
    ∃ U : AffineFun, (∀ y ∈ Set.Icc l u, f y ≤ U.eval y) ∧
      ((∃ d ∈ Set.Icc l m, U = tangentLine f f' d ∧ U.eval u = f u) ∨
        U = secantLine f l u) := by
  obtain ⟨L, hL_bound, hL_char⟩ := linearRelaxation_of_convex_concave_lower
    (f := -f) (f' := -f') hlm hmu hconc.neg hconv.neg hf'.neg (fun x hx ↦ (hderiv x hx).neg)
  refine ⟨L.negOut, fun y hy ↦ ?_, ?_⟩
  · rw [AffineFun.eval_negOut]; have hL := hL_bound y hy; simp only [Pi.neg_apply] at hL; linarith
  · rcases hL_char with ⟨d, hd, rfl, hdu⟩ | rfl
    · refine Or.inl ⟨d, hd, ?_, ?_⟩
      · rw [tangentLine_neg]; ext <;> simp
      · rw [AffineFun.eval_negOut]; simp only [Pi.neg_apply] at hdu; linarith
    · refine Or.inr ?_; rw [secantLine_neg]; ext <;> simp

/-- Combined `LinearRelaxation` existence for a `C¹` function concave on `[l, m]` and convex on
`[m, u]` (`l ≤ m ≤ u`). -/
theorem linearRelaxation_of_concave_convex {f f' : ℝ → ℝ} {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (hconc : ConcaveOn ℝ (Set.Icc l m) f) (hconv : ConvexOn ℝ (Set.Icc m u) f)
    (hf' : ContinuousOn f' (Set.Icc l u))
    (hderiv : ∀ x ∈ Set.Icc l u, HasDerivWithinAt f (f' x) (Set.Icc l u) x) :
    ∃ R : LinearRelaxation f l u,
      ((∃ d ∈ Set.Icc m u, R.lower = tangentLine f f' d ∧ R.lower.eval l = f l) ∨
        R.lower = secantLine f l u) ∧
      ((∃ d ∈ Set.Icc l m, R.upper = tangentLine f f' d ∧ R.upper.eval u = f u) ∨
        R.upper = secantLine f l u) := by
  obtain ⟨L, hL_bound, hL_char⟩ :=
    linearRelaxation_of_concave_convex_lower hlm hmu hconc hconv hf' hderiv
  obtain ⟨U, hU_bound, hU_char⟩ :=
    linearRelaxation_of_concave_convex_upper hlm hmu hconc hconv hf' hderiv
  exact ⟨⟨L, U, hL_bound, hU_bound⟩, hL_char, hU_char⟩

end LinearRelaxations

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and strict interior relaxation gap witness for McCormick envelopes: on `[0, 2]^2`,
at `(1, 1)`, `x * y = 1` lies strictly between the lower and upper McCormick bounds for all
parameters `η, ζ ∈ [0, 1]`. -/
theorem exists_mccormick_gap_witness :
    ∃ xL xU yL yU x y : ℝ, xL < x ∧ x < xU ∧ yL < y ∧ y < yU ∧
      ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ Set.Icc (0 : ℝ) 1,
        mcLowerA xL xU yL yU ζ * x + mcLowerB xL xU yL yU ζ * y + mcLowerC xL xU yL yU ζ <
          x * y ∧
        x * y <
          mcUpperA xL xU yL yU η * x + mcUpperB xL xU yL yU η * y + mcUpperC xL xU yL yU η := by
  refine ⟨0, 2, 0, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro η _ ζ _
  rw [mcLowerA_def, mcLowerB_def, mcLowerC_def, mcUpperA_def, mcUpperB_def, mcUpperC_def]
  constructor <;> norm_num <;> linarith

/-- Joint-hypothesis non-vacuity witness for `linearRelaxation_of_concave_convex` on `x ↦ x ^ 3`
over `[-1, 2]` split at `m = 0` (concave on `[-1, 0]`, convex on `[0, 2]`). -/
theorem exists_linearRelaxation_cubic :
    Nonempty (LinearRelaxation (fun x : ℝ ↦ x ^ 3) (-1) 2) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := fun x ↦ by
    simpa [Nat.cast_ofNat] using hasDerivAt_pow 3 x
  have heq : deriv (fun t : ℝ ↦ t ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 := by
    ext x; exact (hderiv x).deriv
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ t ^ 3) := fun x ↦ (hderiv x).differentiableAt
  have hconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 0) (fun t : ℝ ↦ t ^ 3) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [heq]
    intro x hx y hy hxy
    have hxi : x ≤ 0 := (interior_subset hx).2
    have hyi : y ≤ 0 := (interior_subset hy).2
    nlinarith
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 2) (fun t : ℝ ↦ t ^ 3) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [heq]
    intro x hx y hy hxy
    have hxi : 0 ≤ x := (interior_subset hx).1
    have hyi : 0 ≤ y := (interior_subset hy).1
    nlinarith
  have hf' : ContinuousOn (fun x : ℝ ↦ 3 * x ^ 2) (Set.Icc (-1 : ℝ) 2) := by fun_prop
  obtain ⟨R, _⟩ := linearRelaxation_of_concave_convex (f := fun t : ℝ ↦ t ^ 3)
    (f' := fun x : ℝ ↦ 3 * x ^ 2) (l := -1) (m := 0) (u := 2)
    (by norm_num) (by norm_num) hconc hconv hf' (fun x _ ↦ (hderiv x).hasDerivWithinAt)
  exact ⟨R⟩

end Witnesses

end

end NumericalAnalysis
