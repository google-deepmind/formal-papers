module

public import PaperLib.Analysis.Sobolev.EvenRealBessel.Operators
public import TauCeti.Analysis.Fredholm.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

/-!
# KdV Solitary-Wave Linearized Fredholm Invertibility on `H_e^s(ℝ)`

This module establishes compactness, Fredholmness of index `0`, injectivity, and topological linear
invertibility of the linearized Korteweg--de Vries resolvent operator
`𝓛_{KdV, s} = id - 3 J_{\mathrm{phys}}^{-2} (q ·)` on the even real Bessel-potential space
`H_e^s(ℝ)` (`BesselPotentialSpace.EvenRealBesselSpace s`) for every `s : ℝ`, where
`q(x) = sech^2(x / 2) = (cosh (x / 2))⁻¹ ^ 2` is the unit-speed KdV soliton core. It also
constructs the odd translational zero mode `U₁ = -q'` on the full complex space `H^s(ℝ)`, showing
that restriction to even profiles is sharp.

## Main declarations

* `BesselPotentialSpace.kdvSechSq`, `BesselPotentialSpace.kdvSechSq_ode`,
  `BesselPotentialSpace.kdvSolitonFun`, `BesselPotentialSpace.kdvSolitonFun_ode`: the unit-speed
  KdV soliton core `q(x) = (cosh (x / 2))⁻¹ ^ 2`, its rescaled family `σ_γ(x) = (3 / (2γ)) q(x)`,
  and their second-order ODEs `q - q'' = (3 / 2) q^2` and `σ_γ - σ_γ'' = γ σ_γ^2`.
* `BesselPotentialSpace.kdvSechSqSchwartzReal`, `BesselPotentialSpace.kdvSechSqSchwartz`,
  `BesselPotentialSpace.kdvSolitonSchwartz`: rapid-decay Schwartz regularity of `q` and `σ_γ`,
  proved via the logistic sigmoid identity `q(x) = 4 u(x) (1 - u(x))` with `u' = u (1 - u)`.
* `BesselPotentialSpace.kdvSechSqEvenReal`, `BesselPotentialSpace.kdvSoliton`,
  `BesselPotentialSpace.physBesselEquiv_two_kdvSechSqEvenReal`,
  `BesselPotentialSpace.physBesselEquiv_two_kdvSoliton`: soliton profiles in `H_e^s(ℝ)` satisfying
  `J_{\mathrm{phys}}^2 q = (3 / 2) q^2` and `J_{\mathrm{phys}}^2 σ_γ = γ σ_γ^2`.
* `BesselPotentialSpace.kdvCompactOp`, `BesselPotentialSpace.isCompactOperator_kdvPotentialMul`,
  `BesselPotentialSpace.isCompactOperator_kdvCompactOp`: compactness of multiplication by `3 q`
  from `H_e^s(ℝ)` to `H_e^{s - 2}(ℝ)` and of `K_{KdV, s} = 3 J_{\mathrm{phys}}^{-2} (q ·)` on
  `H_e^s(ℝ)`.
* `BesselPotentialSpace.kdvLinearizedOp`, `BesselPotentialSpace.isFredholm_kdvLinearizedOp`,
  `BesselPotentialSpace.index_kdvLinearizedOp`, `BesselPotentialSpace.kdvLinearizedOp_injective`,
  `BesselPotentialSpace.isInvertible_kdvLinearizedOp`, `BesselPotentialSpace.kdvLinearizedEquiv`:
  Riesz--Fredholm theory, regularity bootstrap, classical ODE Wronskian uniqueness, and topological
  linear isomorphism `𝓛_{KdV, s} : H_e^s(ℝ) ≃L[ℝ] H_e^s(ℝ)` for all `s : ℝ`.
* `BesselPotentialSpace.physBesselFullEquiv`, `BesselPotentialSpace.kdvLinearizedFullOp`,
  `BesselPotentialSpace.kdvOddZeroModeSchwartz`, `BesselPotentialSpace.kdvOddZeroMode`,
  `BesselPotentialSpace.kdvLinearizedFullOp_kdvOddZeroMode`,
  `BesselPotentialSpace.not_injective_kdvLinearizedFullOp`: sharpness witness exhibiting the nonzero
  odd translational zero mode `U₁ = -q' ∈ H^s(ℝ) \ H_e^s(ℝ)` in the kernel of the full-space
  linearized KdV operator.

## References

* Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*, arXiv:2011.09543 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace Real ZeroAtInfty LineDeriv ContDiff

namespace BesselPotentialSpace

/-! ### Unit-speed KdV soliton core `q(x) = sech²(x / 2)` and ODE -/

/-- The unit-speed Korteweg--de Vries soliton core `q(x) = sech²(x / 2) = (cosh (x / 2))⁻¹ ^ 2`. -/
def kdvSechSq (x : ℝ) : ℝ := (Real.cosh (x / 2))⁻¹ ^ 2

theorem kdvSechSq_def (x : ℝ) : kdvSechSq x = (Real.cosh (x / 2))⁻¹ ^ 2 := by rfl

theorem kdvSechSq_pos (x : ℝ) : 0 < kdvSechSq x := by
  rw [kdvSechSq_def]; exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _))

theorem kdvSechSq_nonneg (x : ℝ) : 0 ≤ kdvSechSq x := (kdvSechSq_pos x).le

theorem kdvSechSq_le_one (x : ℝ) : kdvSechSq x ≤ 1 := by
  rw [kdvSechSq_def]
  have h1 : (Real.cosh (x / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have h0 : 0 ≤ (Real.cosh (x / 2))⁻¹ := (inv_pos.mpr (Real.cosh_pos _)).le
  nlinarith

@[simp]
theorem kdvSechSq_even (x : ℝ) : kdvSechSq (-x) = kdvSechSq x := by
  simp [kdvSechSq_def, neg_div]

@[simp]
theorem kdvSechSq_zero : kdvSechSq 0 = 1 := by
  simp [kdvSechSq_def]

/-- `kdvSechSq` is smooth (`C^n` for every `n : WithTop ℕ∞`). -/
theorem contDiff_kdvSechSq {n : WithTop ℕ∞} : ContDiff ℝ n kdvSechSq :=
  ((Real.contDiff_cosh.comp (contDiff_id.div_const 2)).inv fun _ ↦ (Real.cosh_pos _).ne').pow 2

/-- First derivative of `kdvSechSq`: `q'(x) = -q(x) tanh(x / 2)`. -/
theorem hasDerivAt_kdvSechSq (x : ℝ) :
    HasDerivAt kdvSechSq (-kdvSechSq x * Real.tanh (x / 2)) x := by
  have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (y / 2)) (Real.sinh (x / 2) * (1 / 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (x / 2)).comp x hhalf
  have hinv := hcosh.fun_inv (Real.cosh_pos _).ne'
  have hsq : HasDerivAt (fun y : ℝ ↦ (Real.cosh (y / 2))⁻¹ ^ 2)
      (2 * (Real.cosh (x / 2))⁻¹ ^ (2 - 1) *
        (-(Real.sinh (x / 2) * (1 / 2)) / Real.cosh (x / 2) ^ 2)) x := by
    simpa using hinv.fun_pow 2
  have hsq' : HasDerivAt kdvSechSq
      (2 * (Real.cosh (x / 2))⁻¹ ^ (2 - 1) *
        (-(Real.sinh (x / 2) * (1 / 2)) / Real.cosh (x / 2) ^ 2)) x := by
    rwa [show kdvSechSq = fun y ↦ (Real.cosh (y / 2))⁻¹ ^ 2 from funext kdvSechSq_def]
  convert hsq' using 1
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [kdvSechSq_def, Real.tanh_eq_sinh_div_cosh]
  simp only [Nat.reduceSub, pow_one]
  field_simp [hc]

theorem deriv_kdvSechSq (x : ℝ) : deriv kdvSechSq x = -kdvSechSq x * Real.tanh (x / 2) :=
  (hasDerivAt_kdvSechSq x).deriv

private theorem hasDerivAt_tanh_half (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.tanh (y / 2)) ((1 / 2 : ℝ) * kdvSechSq x) x := by
  have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (y / 2)) (Real.cosh (x / 2) * (1 / 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (x / 2)).comp x hhalf
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (y / 2)) (Real.sinh (x / 2) * (1 / 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (x / 2)).comp x hhalf
  have hdiv := hsinh.fun_div hcosh (Real.cosh_pos _).ne'
  have hfun : (fun y : ℝ ↦ Real.tanh (y / 2)) = fun y ↦ Real.sinh (y / 2) / Real.cosh (y / 2) :=
    funext fun y ↦ Real.tanh_eq_sinh_div_cosh (y / 2)
  rw [hfun]
  convert hdiv using 1
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [kdvSechSq_def]
  field_simp [hc]
  linear_combination -hid

private theorem tanh_half_sq_eq (x : ℝ) : Real.tanh (x / 2) ^ 2 = 1 - kdvSechSq x := by
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [Real.tanh_eq_sinh_div_cosh, kdvSechSq_def]
  field_simp [hc]
  linear_combination -hid

/-- Second derivative of `kdvSechSq`: `q''(x) = q(x) - (3 / 2) q(x)²`. -/
theorem hasDerivAt_deriv_kdvSechSq (x : ℝ) :
    HasDerivAt (deriv kdvSechSq) (kdvSechSq x - (3 / 2 : ℝ) * kdvSechSq x ^ 2) x := by
  have hfun : deriv kdvSechSq = fun y ↦ -kdvSechSq y * Real.tanh (y / 2) :=
    funext deriv_kdvSechSq
  rw [hfun]
  have hd := (hasDerivAt_kdvSechSq x).fun_neg.fun_mul (hasDerivAt_tanh_half x)
  convert hd using 1
  have ht := tanh_half_sq_eq x
  linear_combination -kdvSechSq x * ht

theorem iteratedDeriv_two_kdvSechSq (x : ℝ) :
    iteratedDeriv 2 kdvSechSq x = kdvSechSq x - (3 / 2 : ℝ) * kdvSechSq x ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_kdvSechSq x).deriv

/-- The unit-speed KdV soliton ODE: `q(x) - q''(x) = (3 / 2) q(x)²` for all `x ∈ ℝ`. -/
theorem kdvSechSq_ode (x : ℝ) :
    kdvSechSq x - iteratedDeriv 2 kdvSechSq x = (3 / 2 : ℝ) * kdvSechSq x ^ 2 := by
  rw [iteratedDeriv_two_kdvSechSq]; ring

/-- Pointwise rescaled KdV soliton `σ_γ(x) = (3 / (2γ)) sech²(x / 2)`. -/
def kdvSolitonFun (γ x : ℝ) : ℝ := (3 / (2 * γ)) * kdvSechSq x

theorem kdvSolitonFun_def (γ x : ℝ) : kdvSolitonFun γ x = (3 / (2 * γ)) * kdvSechSq x := by rfl

@[simp]
theorem kdvSolitonFun_even (γ x : ℝ) : kdvSolitonFun γ (-x) = kdvSolitonFun γ x := by
  simp [kdvSolitonFun_def]

@[simp]
theorem kdvSolitonFun_zero (γ : ℝ) : kdvSolitonFun γ 0 = 3 / (2 * γ) := by
  simp [kdvSolitonFun_def]

theorem two_mul_mul_kdvSolitonFun {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    2 * γ * kdvSolitonFun γ x = 3 * kdvSechSq x := by
  rw [kdvSolitonFun_def]; field_simp [hγ]

/-- Rescaled KdV soliton ODE: `σ_γ(x) - σ_γ''(x) = γ σ_γ(x)²` for every `γ ≠ 0` and `x ∈ ℝ`. -/
theorem kdvSolitonFun_ode {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    kdvSolitonFun γ x - iteratedDeriv 2 (kdvSolitonFun γ) x = γ * kdvSolitonFun γ x ^ 2 := by
  have hfun : kdvSolitonFun γ = (3 / (2 * γ)) • kdvSechSq := by
    ext y; simp [kdvSolitonFun_def]
  have hd2 : iteratedDeriv 2 (kdvSolitonFun γ) x =
      (3 / (2 * γ)) * iteratedDeriv 2 kdvSechSq x := by
    rw [hfun, iteratedDeriv_const_smul_field]; rfl
  rw [hd2, kdvSolitonFun_def, iteratedDeriv_two_kdvSechSq]
  field_simp [hγ]
  ring

/-! ### Rapid decay via the logistic sigmoid and Schwartz membership -/

private def sigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

private theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := inv_pos.mpr (by positivity)

private theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  dsimp only [sigmoid]; rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos (-x)]

private theorem kdvSechSq_eq_sigmoid (x : ℝ) :
    kdvSechSq x = 4 * sigmoid x * (1 - sigmoid x) := by
  rw [kdvSechSq_def, Real.cosh_eq]
  dsimp only [sigmoid]
  have h1 : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  have h2 : (0 : ℝ) < Real.exp (x / 2) + Real.exp (-(x / 2)) := by positivity
  have hexp : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : (Real.exp (x / 2) + Real.exp (-(x / 2))) ^ 2 * Real.exp (-x) =
      (1 + Real.exp (-x)) ^ 2 := by
    calc (Real.exp (x / 2) + Real.exp (-(x / 2))) ^ 2 * Real.exp (-x)
        = (Real.exp (x / 2) * Real.exp (-(x / 2)) + Real.exp (-(x / 2)) ^ 2) ^ 2 := by
            rw [← hexp2]; ring
      _ = (1 + Real.exp (-x)) ^ 2 := by rw [hexp, hexp2]
  field_simp [h1.ne', h2.ne']
  linear_combination -4 * hsq

private theorem sigmoid_mul_one_sub_le (x : ℝ) :
    sigmoid x * (1 - sigmoid x) ≤ Real.exp (-|x|) := by
  have hden : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  have hid : sigmoid x * (1 - sigmoid x) = Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
    dsimp only [sigmoid]; field_simp [hden.ne']; ring
  rw [hid]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hge : (1 : ℝ) ≤ (1 + Real.exp (-x)) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
      nlinarith
    exact div_le_self (Real.exp_pos _).le hge
  · rw [abs_of_nonpos hx, neg_neg]
    have hden' : (0 : ℝ) < 1 + Real.exp x := by positivity
    have hid2 : Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 =
        Real.exp x / (1 + Real.exp x) ^ 2 := by
      have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      field_simp [hden.ne', hden'.ne']
      calc Real.exp (-x) * (1 + Real.exp x) ^ 2
          = Real.exp (-x) + 2 * (Real.exp (-x) * Real.exp x) +
              (Real.exp (-x) * Real.exp x) * Real.exp x := by ring
        _ = Real.exp (-x) + 2 + Real.exp x := by rw [hmul]; ring
        _ = Real.exp x + 2 * (Real.exp (-x) * Real.exp x) +
              (Real.exp (-x) * Real.exp x) * Real.exp (-x) := by rw [hmul]; ring
        _ = (1 + Real.exp (-x)) ^ 2 * Real.exp x := by ring
    rw [hid2]
    have hge : (1 : ℝ) ≤ (1 + Real.exp x) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + Real.exp x := by linarith [Real.exp_pos x]
      nlinarith
    exact div_le_self (Real.exp_pos _).le hge

private theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_neg x).exp).const_add (1 : ℝ)
  have hinv := hexp.fun_inv (by positivity : 1 + Real.exp (-x) ≠ 0)
  have hden : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  have hval : -(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2 = sigmoid x * (1 - sigmoid x) := by
    change -(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2 =
      (1 + Real.exp (-x))⁻¹ * (1 - (1 + Real.exp (-x))⁻¹)
    field_simp [hden.ne']
    ring
  rw [← hval]
  exact hinv

private def evalSigmoid (l : List (ℝ × ℕ × ℕ)) (x : ℝ) : ℝ :=
  (l.map fun t ↦ t.1 * sigmoid x ^ t.2.1 * (1 - sigmoid x) ^ t.2.2).sum

private def derivSigmoidList (l : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) :=
  l.flatMap fun t ↦
    [(t.1 * (t.2.1 : ℝ), t.2.1, t.2.2 + 1), (-(t.1 * (t.2.2 : ℝ)), t.2.1 + 1, t.2.2)]

private theorem hasDerivAt_sigmoid_monomial (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ sigmoid y ^ a * (1 - sigmoid y) ^ b)
      ((a : ℝ) * sigmoid x ^ a * (1 - sigmoid x) ^ (b + 1) +
        (-(b : ℝ)) * sigmoid x ^ (a + 1) * (1 - sigmoid x) ^ b) x := by
  have hu := hasDerivAt_sigmoid x
  have hv : HasDerivAt (fun y : ℝ ↦ 1 - sigmoid y) (-(sigmoid x * (1 - sigmoid x))) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hu
  have hpow := (hu.fun_pow a).fun_mul (hv.fun_pow b)
  convert hpow using 1
  have h1 : sigmoid x ^ (a - 1) * sigmoid x = sigmoid x ^ a := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  have h2 : (1 - sigmoid x) ^ (b - 1) * (1 - sigmoid x) = (1 - sigmoid x) ^ b := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  calc (a : ℝ) * sigmoid x ^ a * (1 - sigmoid x) ^ (b + 1) +
        (-(b : ℝ)) * sigmoid x ^ (a + 1) * (1 - sigmoid x) ^ b
      = (a : ℝ) * (sigmoid x ^ (a - 1) * sigmoid x) *
            ((1 - sigmoid x) ^ b * (1 - sigmoid x)) +
          (-(b : ℝ)) * (sigmoid x ^ a * sigmoid x) *
            ((1 - sigmoid x) ^ (b - 1) * (1 - sigmoid x)) := by
          rw [h1, h2, pow_succ, pow_succ]
    _ = (a : ℝ) * sigmoid x ^ (a - 1) * (sigmoid x * (1 - sigmoid x)) * (1 - sigmoid x) ^ b +
          sigmoid x ^ a *
            ((b : ℝ) * (1 - sigmoid x) ^ (b - 1) * -(sigmoid x * (1 - sigmoid x))) := by ring

private theorem hasDerivAt_evalSigmoid (l : List (ℝ × ℕ × ℕ))
    (hl : ∀ t ∈ l, 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) (x : ℝ) :
    HasDerivAt (evalSigmoid l) (evalSigmoid (derivSigmoidList l) x) x := by
  induction l with
  | nil =>
    have h0 : evalSigmoid [] = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [evalSigmoid]
    rw [h0]
    simpa [evalSigmoid, derivSigmoidList] using hasDerivAt_const x (0 : ℝ)
  | cons t tl ih =>
    rcases t with ⟨c, a, b⟩
    have hhead : 1 ≤ a ∧ 1 ≤ b := hl (c, a, b) (List.mem_cons_self ..)
    have htl := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    have hterm : HasDerivAt (fun y : ℝ ↦ c * sigmoid y ^ a * (1 - sigmoid y) ^ b)
        ((c * (a : ℝ)) * sigmoid x ^ a * (1 - sigmoid x) ^ (b + 1) +
          (-(c * (b : ℝ))) * sigmoid x ^ (a + 1) * (1 - sigmoid x) ^ b) x := by
      have hd := (hasDerivAt_sigmoid_monomial a b hhead.1 hhead.2 x).const_mul c
      have hfn : (fun y : ℝ ↦ c * (sigmoid y ^ a * (1 - sigmoid y) ^ b)) =
          fun y ↦ c * sigmoid y ^ a * (1 - sigmoid y) ^ b := funext fun y ↦ by ring
      rw [hfn] at hd
      convert hd using 1; ring
    have hcons : evalSigmoid ((c, a, b) :: tl) =
        fun y ↦ c * sigmoid y ^ a * (1 - sigmoid y) ^ b + evalSigmoid tl y :=
      funext fun y ↦ by simp [evalSigmoid]
    rw [hcons]
    convert hterm.fun_add htl using 1
    simp [evalSigmoid, derivSigmoidList, add_assoc]

private theorem derivSigmoidList_pos (l : List (ℝ × ℕ × ℕ))
    (hl : ∀ t ∈ l, 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) :
    ∀ t ∈ derivSigmoidList l, 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 := by
  intro t ht
  simp only [derivSigmoidList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨⟨c, a, b⟩, hmem, rfl | rfl⟩ := ht
  · exact ⟨(hl _ hmem).1, Nat.le_add_left 1 b⟩
  · exact ⟨Nat.le_add_left 1 a, (hl _ hmem).2⟩

private theorem abs_evalSigmoid_le (l : List (ℝ × ℕ × ℕ))
    (hl : ∀ t ∈ l, 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) (x : ℝ) :
    |evalSigmoid l x| ≤ (l.map fun t ↦ |t.1|).sum * Real.exp (-|x|) := by
  induction l with
  | nil => simp [evalSigmoid]
  | cons t tl ih =>
    rcases t with ⟨c, a, b⟩
    have hhead : 1 ≤ a ∧ 1 ≤ b := hl (c, a, b) (List.mem_cons_self ..)
    have htl := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    have hu0 := (sigmoid_pos x).le
    have hu1 := (sigmoid_lt_one x).le
    have hv0 : 0 ≤ 1 - sigmoid x := sub_nonneg.mpr hu1
    have hv1 : 1 - sigmoid x ≤ 1 := by linarith [sigmoid_pos x]
    have hau : sigmoid x ^ a ≤ sigmoid x := by simpa using pow_le_pow_of_le_one hu0 hu1 hhead.1
    have hbv : (1 - sigmoid x) ^ b ≤ 1 - sigmoid x := by
      simpa using pow_le_pow_of_le_one hv0 hv1 hhead.2
    have hterm : |c * sigmoid x ^ a * (1 - sigmoid x) ^ b| ≤ |c| * Real.exp (-|x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 _), abs_of_nonneg (pow_nonneg hv0 _),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hau hbv (pow_nonneg hv0 _) hu0).trans (sigmoid_mul_one_sub_le x))
        (abs_nonneg _)
    simp only [evalSigmoid, List.map_cons, List.sum_cons, add_mul] at htl ⊢
    exact (abs_add_le _ _).trans (add_le_add hterm htl)

private theorem exists_evalSigmoid_iteratedDeriv_kdvSechSq (n : ℕ) :
    ∃ l : List (ℝ × ℕ × ℕ),
      (∀ t ∈ l, 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) ∧ iteratedDeriv n kdvSechSq = evalSigmoid l := by
  induction n with
  | zero =>
    refine ⟨[(4, 1, 1)], fun t ht ↦ ?_, funext fun x ↦ ?_⟩
    · simp only [List.mem_singleton] at ht; subst ht; exact ⟨le_rfl, le_rfl⟩
    · rw [iteratedDeriv_zero, kdvSechSq_eq_sigmoid]; simp [evalSigmoid]
  | succ n ih =>
    obtain ⟨l, hl, heq⟩ := ih
    refine ⟨derivSigmoidList l, derivSigmoidList_pos l hl, funext fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, heq]
    exact (hasDerivAt_evalSigmoid l hl x).deriv

private theorem exists_bound_iteratedDeriv_kdvSechSq (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * |iteratedDeriv n kdvSechSq x| ≤ C := by
  obtain ⟨l, hl, heq⟩ := exists_evalSigmoid_iteratedDeriv_kdvSechSq n
  let M : ℝ := (l.map fun t ↦ |t.1|).sum
  have hM : 0 ≤ M := List.sum_nonneg fun y hy ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg _
  refine ⟨(k.factorial : ℝ) * M, fun x ↦ ?_⟩
  have hpow_exp : |x| ^ k * Real.exp (-|x|) ≤ (k.factorial : ℝ) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hle := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
    have hexp_pos : 0 < Real.exp |x| := Real.exp_pos |x|
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    rw [div_le_iff₀ hfac] at hle
    linarith
  calc |x| ^ k * |iteratedDeriv n kdvSechSq x|
      ≤ |x| ^ k * (M * Real.exp (-|x|)) := by
        rw [heq]; exact mul_le_mul_of_nonneg_left (abs_evalSigmoid_le l hl x) (by positivity)
    _ = (|x| ^ k * Real.exp (-|x|)) * M := by ring
    _ ≤ (k.factorial : ℝ) * M := mul_le_mul_of_nonneg_right hpow_exp hM

/-- The real-valued Schwartz function `x ↦ sech²(x / 2)`. -/
def kdvSechSqSchwartzReal : 𝓢(ℝ, ℝ) where
  toFun := kdvSechSq
  smooth' := contDiff_kdvSechSq
  decay' k n := by
    obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_kdvSechSq k n
    refine ⟨C, fun x ↦ ?_⟩
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC x

@[simp]
theorem kdvSechSqSchwartzReal_apply (x : ℝ) : kdvSechSqSchwartzReal x = kdvSechSq x := by rfl

/-- The complex-valued even real Schwartz function `x ↦ (sech²(x / 2) : ℂ)`. -/
def kdvSechSqSchwartz : 𝓢(ℝ, ℂ) :=
  kdvSechSqSchwartzReal.postcompCLM Complex.ofRealCLM

theorem kdvSechSqSchwartz_def :
    kdvSechSqSchwartz = kdvSechSqSchwartzReal.postcompCLM Complex.ofRealCLM := by rfl

@[simp]
theorem kdvSechSqSchwartz_apply (x : ℝ) : kdvSechSqSchwartz x = (kdvSechSq x : ℂ) := by
  simp [kdvSechSqSchwartz_def]

theorem kdvSechSqSchwartz_im (x : ℝ) : (kdvSechSqSchwartz x).im = 0 := by simp

theorem kdvSechSqSchwartz_even (x : ℝ) : kdvSechSqSchwartz (-x) = kdvSechSqSchwartz x := by simp

theorem kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule :
    kdvSechSqSchwartz ∈ evenRealSchwartzSubmodule :=
  mem_evenRealSchwartzSubmodule_iff.mpr ⟨kdvSechSqSchwartz_im, kdvSechSqSchwartz_even⟩

/-- The rescaled KdV soliton `σ_γ(x) = (3 / (2γ)) sech²(x / 2)` as a complex Schwartz function. -/
def kdvSolitonSchwartz (γ : ℝ) : 𝓢(ℝ, ℂ) := (3 / (2 * γ) : ℝ) • kdvSechSqSchwartz

theorem kdvSolitonSchwartz_def (γ : ℝ) :
    kdvSolitonSchwartz γ = (3 / (2 * γ) : ℝ) • kdvSechSqSchwartz := by rfl

@[simp]
theorem kdvSolitonSchwartz_apply (γ x : ℝ) :
    kdvSolitonSchwartz γ x = (kdvSolitonFun γ x : ℂ) := by
  simp [kdvSolitonSchwartz_def, kdvSolitonFun_def, Complex.real_smul]

theorem kdvSolitonSchwartz_im (γ x : ℝ) : (kdvSolitonSchwartz γ x).im = 0 := by simp

theorem kdvSolitonSchwartz_even (γ x : ℝ) :
    kdvSolitonSchwartz γ (-x) = kdvSolitonSchwartz γ x := by simp

/-! ### KdV soliton profiles in `H_e^s(ℝ)` and Sobolev-space PDE identities -/

/-- The unit-speed KdV soliton core `q` as an element of `H_e^s(ℝ)`. -/
def kdvSechSqEvenReal (s : ℝ) : EvenRealBesselSpace s :=
  evenRealSchwartzToSpace s ⟨kdvSechSqSchwartz, kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule⟩

theorem kdvSechSqEvenReal_def (s : ℝ) :
    kdvSechSqEvenReal s =
      evenRealSchwartzToSpace s
        ⟨kdvSechSqSchwartz, kdvSechSqSchwartz_mem_evenRealSchwartzSubmodule⟩ := by rfl

theorem coe_kdvSechSqEvenReal (s : ℝ) :
    (kdvSechSqEvenReal s : H^{s}(ℝ)) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 kdvSechSqSchwartz := by
  rw [kdvSechSqEvenReal_def, coe_evenRealSchwartzToSpace]

theorem evenRealInclusion_kdvSechSqEvenReal {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    evenRealInclusion h (kdvSechSqEvenReal s₂) = kdvSechSqEvenReal s₁ := by
  apply Subtype.ext
  rw [coe_evenRealInclusion, coe_kdvSechSqEvenReal, coe_kdvSechSqEvenReal]
  exact inclusion_toBesselPotentialSpaceCLM h kdvSechSqSchwartz

theorem evenRealToC0_kdvSechSqEvenReal {s : ℝ} (hs : 1 / 2 < s) (x : ℝ) :
    evenRealToC0 hs (kdvSechSqEvenReal s) x = kdvSechSq x := by
  rw [kdvSechSqEvenReal_def, evenRealToC0_schwartz]; simp

/-- Non-vacuity witness: `kdvSechSqEvenReal s` is nonzero in `H_e^s(ℝ)` for every `s : ℝ`. -/
theorem kdvSechSqEvenReal_ne_zero (s : ℝ) : kdvSechSqEvenReal s ≠ 0 := by
  intro h
  have hmax : kdvSechSqEvenReal (max s 1) = 0 :=
    evenRealInclusion_injective (le_max_left s 1)
      (by rw [evenRealInclusion_kdvSechSqEvenReal, h, map_zero])
  have h0 := congrArg (fun w : EvenRealBesselSpace (max s 1) ↦
    evenRealToC0 (by linarith [le_max_right s 1] : 1 / 2 < max s 1) w 0) hmax
  simp [evenRealToC0_kdvSechSqEvenReal] at h0

private theorem lineDerivOp_one_postcomp_ofReal (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ∂_{(1 : ℝ)} (f.postcompCLM Complex.ofRealCLM) x = Complex.ofReal (deriv (f : ℝ → ℝ) x) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hfun : ((f.postcompCLM Complex.ofRealCLM : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      Complex.ofRealCLM ∘ (f : ℝ → ℝ) := funext fun y ↦ by simp
  rw [hfun]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x f.differentiableAt.hasDerivAt).deriv

private theorem lineDerivOp_two_postcomp_ofReal (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f.postcompCLM Complex.ofRealCLM)) x =
      Complex.ofReal (iteratedDeriv 2 (f : ℝ → ℝ) x) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : ((∂_{(1 : ℝ)} (f.postcompCLM Complex.ofRealCLM) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      Complex.ofRealCLM ∘ deriv (f : ℝ → ℝ) := funext (lineDerivOp_one_postcomp_ofReal f)
  rw [hfun]
  have hd : DifferentiableAt ℝ (deriv (f : ℝ → ℝ)) x :=
    ((contDiff_succ_iff_deriv.mp (f.smooth 2)).2.2.differentiable one_ne_zero) x
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

/-- Sobolev-space KdV soliton identity `J_{\mathrm{phys}}^2 q = (3 / 2) q²` in `H_e^{s - 2}(ℝ)`. -/
theorem physBesselEquiv_two_kdvSechSqEvenReal (s : ℝ) :
    physBesselEquiv s 2 (kdvSechSqEvenReal s) =
      (3 / 2 : ℝ) • evenRealSchwartzMul (s - 2) kdvSechSqSchwartz_im kdvSechSqSchwartz_even
        (kdvSechSqEvenReal (s - 2)) := by
  rw [kdvSechSqEvenReal_def, physBesselEquiv_two_schwartz]
  have hsch :
      (kdvSechSqSchwartz - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} kdvSechSqSchwartz)) =
        ((3 / 2 : ℝ) : ℂ) •
          SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvSechSqSchwartz := by
    ext x
    change kdvSechSqSchwartz x - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} kdvSechSqSchwartz) x =
      ((3 / 2 : ℝ) : ℂ) •
        SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvSechSqSchwartz x
    rw [kdvSechSqSchwartz_def, lineDerivOp_two_postcomp_ofReal, ← kdvSechSqSchwartz_def,
      kdvSechSqSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply kdvSechSqSchwartz.hasTemperateGrowth,
      kdvSechSqSchwartz_apply, smul_eq_mul, smul_eq_mul]
    have hreal : (kdvSechSqSchwartzReal : ℝ → ℝ) = kdvSechSq := rfl
    rw [hreal]
    have hode : ((kdvSechSq x - iteratedDeriv 2 kdvSechSq x : ℝ) : ℂ) =
        (((3 / 2 : ℝ) * kdvSechSq x ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal (kdvSechSq_ode x)
    push_cast at hode ⊢
    linear_combination hode
  apply Subtype.ext
  apply BesselPotentialSpace.ext
  rw [coe_evenRealSchwartzToSpace, Submodule.coe_smul, BesselPotentialSpace.toDistr_real_smul,
    toDistr_evenRealSchwartzMul, coe_kdvSechSqEvenReal,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq, ← Complex.coe_smul]
  change ((kdvSechSqSchwartz - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} kdvSechSqSchwartz) : 𝓢(ℝ, ℂ)) :
      𝓢'(ℝ, ℂ)) = _
  rw [hsch]
  exact map_smul (SchwartzMap.toTemperedDistributionCLM ℝ ℂ (volume : Measure ℝ))
    ((3 / 2 : ℝ) : ℂ) _

/-- The rescaled KdV soliton `σ_γ = (3 / (2γ)) q` in `H_e^s(ℝ)`. -/
def kdvSoliton (γ s : ℝ) : EvenRealBesselSpace s :=
  (3 / (2 * γ) : ℝ) • kdvSechSqEvenReal s

theorem kdvSoliton_def (γ s : ℝ) : kdvSoliton γ s = (3 / (2 * γ) : ℝ) • kdvSechSqEvenReal s := by
  rfl

theorem kdvSoliton_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ) : kdvSoliton γ s ≠ 0 := by
  rw [kdvSoliton_def]
  exact smul_ne_zero (div_ne_zero three_ne_zero (mul_ne_zero two_ne_zero hγ))
    (kdvSechSqEvenReal_ne_zero s)

theorem evenRealToC0_kdvSoliton {s : ℝ} (hs : 1 / 2 < s) (γ x : ℝ) :
    evenRealToC0 hs (kdvSoliton γ s) x = kdvSolitonFun γ x := by
  rw [kdvSoliton_def, map_smul, smul_apply, smul_eq_mul,
    evenRealToC0_kdvSechSqEvenReal, kdvSolitonFun_def]

theorem two_mul_smul_kdvSoliton {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ) :
    (2 * γ : ℝ) • kdvSoliton γ s = (3 : ℝ) • kdvSechSqEvenReal s := by
  rw [kdvSoliton_def, smul_smul]
  congr 1
  field_simp [hγ]

/-- Sobolev-space rescaled KdV soliton identity `J_{\mathrm{phys}}^2 σ_γ = γ σ_γ²` in
`H_e^{s - 2}(ℝ)` for every `γ ≠ 0`. -/
theorem physBesselEquiv_two_kdvSoliton {γ : ℝ} (hγ : γ ≠ 0) (s : ℝ) :
    physBesselEquiv s 2 (kdvSoliton γ s) =
      γ • evenRealSchwartzMul (s - 2) (kdvSolitonSchwartz_im γ) (kdvSolitonSchwartz_even γ)
        (kdvSoliton γ (s - 2)) := by
  rw [kdvSoliton_def, map_smul, physBesselEquiv_two_kdvSechSqEvenReal]
  apply Subtype.ext
  apply BesselPotentialSpace.ext
  rw [Submodule.coe_smul, BesselPotentialSpace.toDistr_real_smul, Submodule.coe_smul,
    BesselPotentialSpace.toDistr_real_smul, toDistr_evenRealSchwartzMul,
    Submodule.coe_smul, BesselPotentialSpace.toDistr_real_smul, toDistr_evenRealSchwartzMul,
    kdvSoliton_def, Submodule.coe_smul, BesselPotentialSpace.toDistr_real_smul,
    coe_kdvSechSqEvenReal, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  simp only [← Complex.coe_smul, map_smul,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  have hsch :
      ((3 / (2 * γ) : ℝ) : ℂ) • ((3 / 2 : ℝ) : ℂ) •
          SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvSechSqSchwartz =
        (γ : ℂ) • ((3 / (2 * γ) : ℝ) : ℂ) •
          SchwartzMap.smulLeftCLM ℂ (kdvSolitonSchwartz γ : ℝ → ℂ) kdvSechSqSchwartz := by
    ext x
    simp only [smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply kdvSechSqSchwartz.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (kdvSolitonSchwartz γ).hasTemperateGrowth,
      kdvSechSqSchwartz_apply, kdvSolitonSchwartz_apply, kdvSolitonFun_def, smul_eq_mul]
    push_cast
    field_simp [hγ]
  have hmap := congrArg (SchwartzMap.toTemperedDistributionCLM ℝ ℂ (volume : Measure ℝ)) hsch
  simpa only [map_smul] using hmap

/-! ### Compact operator `K_{KdV, s}` and linearized KdV resolvent `𝓛_{KdV, s}` -/

/-- The compact operator `K_{KdV, s} = 3 J_{\mathrm{phys}}^{-2} (q ·)` on `H_e^s(ℝ)`. -/
def kdvCompactOp (s : ℝ) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  (3 : ℝ) • ((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    ((evenRealInclusion (by linarith : s - 2 ≤ s)).comp
      (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even)))

theorem kdvCompactOp_def (s : ℝ) :
    kdvCompactOp s =
      (3 : ℝ) • ((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
        ((evenRealInclusion (by linarith : s - 2 ≤ s)).comp
          (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even))) := by rfl

theorem kdvCompactOp_apply (s : ℝ) (u : EvenRealBesselSpace s) :
    kdvCompactOp s u =
      (3 : ℝ) • (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u)) := by rfl

theorem physBesselEquiv_two_kdvCompactOp (s : ℝ) (u : EvenRealBesselSpace s) :
    physBesselEquiv s 2 (kdvCompactOp s u) =
      (3 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s)
        (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u) := by
  rw [kdvCompactOp_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply]

theorem evenRealInclusion_kdvCompactOp {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : EvenRealBesselSpace s₂) :
    evenRealInclusion h (kdvCompactOp s₂ u) = kdvCompactOp s₁ (evenRealInclusion h u) := by
  apply (physBesselEquiv s₁ 2).injective
  rw [← evenRealInclusion_physBesselEquiv h 2, physBesselEquiv_two_kdvCompactOp,
    physBesselEquiv_two_kdvCompactOp, map_smul, evenRealInclusion_comp,
    ← evenRealInclusion_evenRealSchwartzMul h, evenRealInclusion_comp]

/-- Multiplication by `3 q` is a compact operator from `H_e^s(ℝ)` into `H_e^{s - 2}(ℝ)`. -/
theorem isCompactOperator_kdvPotentialMul (s : ℝ) :
    IsCompactOperator
      ((3 : ℝ) • ((evenRealInclusion (by linarith : s - 2 ≤ s)).comp
        (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even)) :
        EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2)) :=
  (isCompactOperator_evenRealInclusion_comp_evenRealSchwartzMul (by linarith : s - 2 < s)
    kdvSechSqSchwartz_im kdvSechSqSchwartz_even).smul (3 : ℝ)

/-- Compactness of `K_{KdV, s} = 3 J_{\mathrm{phys}}^{-2} (q ·)` on `H_e^s(ℝ)` for every `s : ℝ`. -/
theorem isCompactOperator_kdvCompactOp (s : ℝ) : IsCompactOperator (kdvCompactOp s) := by
  have hcomp : IsCompactOperator
      ((evenRealInclusion (by linarith : s - 2 ≤ s)).comp
        (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even) :
        EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2)) :=
    isCompactOperator_evenRealInclusion_comp_evenRealSchwartzMul (by linarith : s - 2 < s)
      kdvSechSqSchwartz_im kdvSechSqSchwartz_even
  exact (hcomp.clm_comp (physBesselEquiv s 2).symm.toContinuousLinearMap).smul (3 : ℝ)

/-- The linearized KdV resolvent operator `𝓛_{KdV, s} = id - K_{KdV, s}` on `H_e^s(ℝ)`. -/
def kdvLinearizedOp (s : ℝ) : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) - kdvCompactOp s

theorem kdvLinearizedOp_def (s : ℝ) :
    kdvLinearizedOp s = ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) - kdvCompactOp s := by
  rfl

@[simp]
theorem kdvLinearizedOp_apply (s : ℝ) (u : EvenRealBesselSpace s) :
    kdvLinearizedOp s u = u - kdvCompactOp s u := by rfl

theorem evenRealInclusion_kdvLinearizedOp {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : EvenRealBesselSpace s₂) :
    evenRealInclusion h (kdvLinearizedOp s₂ u) = kdvLinearizedOp s₁ (evenRealInclusion h u) := by
  rw [kdvLinearizedOp_apply, kdvLinearizedOp_apply, map_sub, evenRealInclusion_kdvCompactOp]

/-- `𝓛_{KdV, s}` is a Fredholm operator on `H_e^s(ℝ)` for every `s : ℝ`. -/
theorem isFredholm_kdvLinearizedOp (s : ℝ) : (kdvLinearizedOp s).IsFredholm :=
  TauCeti.isFredholm_one_sub (isCompactOperator_kdvCompactOp s)

/-- `𝓛_{KdV, s}` has Fredholm index `0` on `H_e^s(ℝ)` for every `s : ℝ`. -/
theorem index_kdvLinearizedOp (s : ℝ) : (kdvLinearizedOp s).index = 0 :=
  ContinuousLinearMap.index_one_sub_eq_zero (isCompactOperator_kdvCompactOp s)

/-! ### Kernel regularity bootstrap and Wronskian ODE uniqueness -/

private theorem ker_kdvLinearizedOp_boost_two {s : ℝ} {u : EvenRealBesselSpace s}
    (hu : kdvLinearizedOp s u = 0) :
    ∃ v : EvenRealBesselSpace (s + 2),
      evenRealInclusion (by linarith : s ≤ s + 2) v = u ∧ kdvLinearizedOp (s + 2) v = 0 := by
  have hueq : u = kdvCompactOp s u := sub_eq_zero.mp (by simpa [kdvLinearizedOp_apply] using hu)
  let v : EvenRealBesselSpace (s + 2) :=
    (3 : ℝ) • (physBesselEquiv (s + 2) 2).symm
      (evenRealCopy (by ring : s = (s + 2) - 2)
        (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u))
  have hv_inc : evenRealInclusion (by linarith : s ≤ s + 2) v = u := by
    rw [hueq]
    apply (physBesselEquiv s 2).injective
    rw [← evenRealInclusion_physBesselEquiv (by linarith : s ≤ s + 2) 2,
      physBesselEquiv_two_kdvCompactOp]
    have hphys : physBesselEquiv (s + 2) 2 v =
        (3 : ℝ) • evenRealCopy (by ring : s = (s + 2) - 2)
          (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u) := by
      dsimp only [v]; rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [hphys, map_smul]
    congr 1
    exact Subtype.ext (BesselPotentialSpace.ext (by simp [toDistr_copy]))
  refine ⟨v, hv_inc, evenRealInclusion_injective (by linarith : s ≤ s + 2) ?_⟩
  rw [evenRealInclusion_kdvLinearizedOp, hv_inc, hu, map_zero]

private theorem ker_kdvLinearizedOp_boost_mul {s : ℝ} {u : EvenRealBesselSpace s}
    (hu : kdvLinearizedOp s u = 0) (k : ℕ) :
    ∃ v : EvenRealBesselSpace (s + 2 * (k : ℝ)),
      evenRealInclusion (by linarith [Nat.cast_nonneg (α := ℝ) k] : s ≤ s + 2 * (k : ℝ)) v = u ∧
        kdvLinearizedOp (s + 2 * (k : ℝ)) v = 0 := by
  induction k with
  | zero =>
    have hinc : evenRealInclusion (by norm_num : s ≤ s + 2 * ((0 : ℕ) : ℝ))
        (evenRealCopy (by ring : s = s + 2 * (0 : ℕ)) u) = u :=
      Subtype.ext (BesselPotentialSpace.ext (by simp [toDistr_copy]))
    refine ⟨evenRealCopy (by ring : s = s + 2 * (0 : ℕ)) u, hinc,
      evenRealInclusion_injective (by norm_num : s ≤ s + 2 * ((0 : ℕ) : ℝ)) ?_⟩
    rw [evenRealInclusion_kdvLinearizedOp, hinc, hu, map_zero]
  | succ k ih =>
    obtain ⟨w, hw_inc, hw_ker⟩ := ih
    obtain ⟨v', hv'_inc, hv'_ker⟩ := ker_kdvLinearizedOp_boost_two hw_ker
    have heq : (s + 2 * (k : ℝ)) + 2 = s + 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    let v : EvenRealBesselSpace (s + 2 * ((k + 1 : ℕ) : ℝ)) := evenRealCopy heq v'
    have hv_inc : evenRealInclusion (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] :
        s ≤ s + 2 * ((k + 1 : ℕ) : ℝ)) v = u := by
      rw [← hw_inc, ← hv'_inc]
      apply Subtype.ext
      apply BesselPotentialSpace.ext
      rw [toDistr_evenRealInclusion, toDistr_evenRealInclusion, toDistr_evenRealInclusion,
        coe_evenRealCopy, toDistr_copy _ heq]
    refine ⟨v, hv_inc, evenRealInclusion_injective
      (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : s ≤ s + 2 * ((k + 1 : ℕ) : ℝ)) ?_⟩
    rw [evenRealInclusion_kdvLinearizedOp, hv_inc, hu, map_zero]

private def kdvU1 (x : ℝ) : ℝ := kdvSechSq x * Real.tanh (x / 2)

private def kdvU2 (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.cosh x + (3 / 2 : ℝ) - (15 / 4 : ℝ) * kdvSechSq x +
    (15 / 8 : ℝ) * x * kdvU1 x

private theorem kdvU1_eq_neg_deriv (x : ℝ) : kdvU1 x = -deriv kdvSechSq x := by
  rw [kdvU1, deriv_kdvSechSq]; ring

private theorem kdvU1_neg (x : ℝ) : kdvU1 (-x) = -kdvU1 x := by simp [kdvU1, neg_div]

private theorem kdvU1_zero : kdvU1 0 = 0 := by simp [kdvU1]

private theorem kdvU1_one_pos : 0 < kdvU1 1 := by
  rw [kdvU1, Real.tanh_eq_sinh_div_cosh]
  exact mul_pos (kdvSechSq_pos 1)
    (div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _))

private theorem hasDerivAt_kdvU1 (x : ℝ) :
    HasDerivAt kdvU1 ((3 / 2 : ℝ) * kdvSechSq x ^ 2 - kdvSechSq x) x := by
  have hfun : kdvU1 = fun y ↦ -deriv kdvSechSq y := funext kdvU1_eq_neg_deriv
  rw [hfun]
  convert (hasDerivAt_deriv_kdvSechSq x).fun_neg using 1; ring

private theorem deriv_kdvU1 (x : ℝ) :
    deriv kdvU1 x = (3 / 2 : ℝ) * kdvSechSq x ^ 2 - kdvSechSq x :=
  (hasDerivAt_kdvU1 x).deriv

private theorem hasDerivAt_deriv_kdvU1 (x : ℝ) :
    HasDerivAt (deriv kdvU1) ((1 - 3 * kdvSechSq x) * kdvU1 x) x := by
  have hfun : deriv kdvU1 = fun y ↦ (3 / 2 : ℝ) * kdvSechSq y ^ 2 - kdvSechSq y :=
    funext deriv_kdvU1
  rw [hfun]
  have hd := (((hasDerivAt_kdvSechSq x).fun_pow 2).const_mul (3 / 2 : ℝ)).fun_sub
    (hasDerivAt_kdvSechSq x)
  convert hd using 1
  dsimp only [kdvU1]; ring

private theorem kdvSechSq_mul_cosh (x : ℝ) : kdvSechSq x * Real.cosh x = 2 - kdvSechSq x := by
  have hdouble : Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 - 1 := by
    have h := Real.cosh_add (x / 2) (x / 2)
    have hid := Real.cosh_sq_sub_sinh_sq (x / 2)
    rw [show x / 2 + x / 2 = x by ring] at h
    linear_combination h - hid
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [hdouble, kdvSechSq_def]
  field_simp [hc]

private theorem hasDerivAt_kdvU2 (x : ℝ) :
    HasDerivAt kdvU2
      ((1 / 4 : ℝ) * Real.sinh x + (45 / 8 : ℝ) * kdvU1 x +
        (15 / 8 : ℝ) * x * deriv kdvU1 x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * Real.cosh y + (3 / 2 : ℝ))
      ((1 / 4 : ℝ) * Real.sinh x) x := by
    simpa using ((Real.hasDerivAt_cosh x).const_mul (1 / 4 : ℝ)).add_const (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ (15 / 4 : ℝ) * kdvSechSq y)
      ((15 / 4 : ℝ) * (-kdvU1 x)) x := by
    simpa [kdvU1] using (hasDerivAt_kdvSechSq x).const_mul (15 / 4 : ℝ)
  have h3 : HasDerivAt (fun y : ℝ ↦ (15 / 8 : ℝ) * y * kdvU1 y)
      ((15 / 8 : ℝ) * 1 * kdvU1 x + (15 / 8 : ℝ) * x * deriv kdvU1 x) x := by
    rw [deriv_kdvU1]
    exact ((hasDerivAt_id x).const_mul (15 / 8 : ℝ)).fun_mul (hasDerivAt_kdvU1 x)
  have hfn : kdvU2 = fun y ↦
      ((1 / 4 : ℝ) * Real.cosh y + (3 / 2 : ℝ) - (15 / 4 : ℝ) * kdvSechSq y) +
        (15 / 8 : ℝ) * y * kdvU1 y := funext fun _ ↦ rfl
  rw [hfn]
  convert (h1.fun_sub h2).fun_add h3 using 1; ring

private theorem deriv_kdvU2 (x : ℝ) :
    deriv kdvU2 x =
      (1 / 4 : ℝ) * Real.sinh x + (45 / 8 : ℝ) * kdvU1 x + (15 / 8 : ℝ) * x * deriv kdvU1 x :=
  (hasDerivAt_kdvU2 x).deriv

private theorem hasDerivAt_deriv_kdvU2 (x : ℝ) :
    HasDerivAt (deriv kdvU2) ((1 - 3 * kdvSechSq x) * kdvU2 x) x := by
  have hfun : deriv kdvU2 = fun y ↦
      (1 / 4 : ℝ) * Real.sinh y + (45 / 8 : ℝ) * kdvU1 y + (15 / 8 : ℝ) * y * deriv kdvU1 y :=
    funext deriv_kdvU2
  rw [hfun]
  have h1 := (Real.hasDerivAt_sinh x).const_mul (1 / 4 : ℝ)
  have h2 := (hasDerivAt_kdvU1 x).const_mul (45 / 8 : ℝ)
  have h3 := ((hasDerivAt_id' x).const_mul (15 / 8 : ℝ)).fun_mul (hasDerivAt_deriv_kdvU1 x)
  convert (h1.fun_add h2).fun_add h3 using 1
  have hmc := kdvSechSq_mul_cosh x
  dsimp only [kdvU2]
  rw [deriv_kdvU1]
  linear_combination (-3 / 4 : ℝ) * hmc

private theorem kdv_wronskian_eq_one (x : ℝ) :
    kdvU1 x * deriv kdvU2 x - deriv kdvU1 x * kdvU2 x = 1 := by
  let W : ℝ → ℝ := fun y ↦ kdvU1 y * deriv kdvU2 y - deriv kdvU1 y * kdvU2 y
  have hW (y : ℝ) : HasDerivAt W 0 y := by
    have hd := ((hasDerivAt_kdvU1 y).fun_mul (hasDerivAt_deriv_kdvU2 y)).fun_sub
      ((hasDerivAt_deriv_kdvU1 y).fun_mul (hasDerivAt_kdvU2 y))
    convert hd using 1
    rw [deriv_kdvU2, deriv_kdvU1]
    ring
  have hconst : W x = W 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hW y).differentiableAt) (fun y ↦ (hW y).deriv) x 0
  have hW0 : W 0 = 1 := by
    simp [W, kdvU1_zero, deriv_kdvU1, kdvU2]
    norm_num
  exact hconst.trans hW0

private theorem tendsto_kdvSechSq_atTop : Tendsto kdvSechSq atTop (𝓝 0) := by
  have hle : ∀ x : ℝ, kdvSechSq x ≤ 4 * Real.exp (-x) := fun x ↦ by
    rw [kdvSechSq_eq_sigmoid, mul_assoc]
    have h1 := (sigmoid_mul_one_sub_le x).trans (Real.exp_le_exp.mpr (neg_le_neg (le_abs_self x)))
    linarith
  have hlim : Tendsto (fun x : ℝ ↦ 4 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (4 : ℝ)
  exact squeeze_zero kdvSechSq_nonneg hle hlim

private theorem tendsto_kdvU1_atTop : Tendsto kdvU1 atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun x ↦ ?_) tendsto_kdvSechSq_atTop
  rw [kdvU1, Real.norm_eq_abs, abs_mul, abs_of_pos (kdvSechSq_pos x)]
  have ht : |Real.tanh (x / 2)| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
      div_le_one (Real.cosh_pos _)]
    have hsq := Real.cosh_sq_sub_sinh_sq (x / 2)
    have habs : |Real.sinh (x / 2)| ≤ |Real.cosh (x / 2)| := sq_le_sq.mp (by linarith)
    rwa [abs_of_pos (Real.cosh_pos _)] at habs
  exact mul_le_of_le_one_right (kdvSechSq_nonneg x) ht

private theorem tendsto_deriv_kdvU1_atTop : Tendsto (deriv kdvU1) atTop (𝓝 0) := by
  have hfun : deriv kdvU1 = fun x ↦ (3 / 2 : ℝ) * kdvSechSq x ^ 2 - kdvSechSq x :=
    funext deriv_kdvU1
  rw [hfun]
  simpa using (((tendsto_kdvSechSq_atTop.pow 2).const_mul (3 / 2 : ℝ)).sub tendsto_kdvSechSq_atTop)

private theorem kdv_ode_even_decay_eq_zero {w : ℝ → ℝ} (hw2 : ContDiff ℝ 2 w)
    (hode : ∀ x, deriv (deriv w) x = (1 - 3 * kdvSechSq x) * w x)
    (heven : ∀ x, w (-x) = w x)
    (hlim0 : Tendsto w atTop (𝓝 0)) (hlim1 : Tendsto (deriv w) atTop (𝓝 0)) :
    ∀ x, w x = 0 := by
  have hw_diff : Differentiable ℝ w := hw2.differentiable (by norm_num)
  have hdw_diff : Differentiable ℝ (deriv w) :=
    ((contDiff_succ_iff_deriv.mp hw2).2.2).differentiable one_ne_zero
  let c₁ : ℝ → ℝ := fun x ↦ deriv w x * kdvU2 x - w x * deriv kdvU2 x
  let c₂ : ℝ → ℝ := fun x ↦ w x * deriv kdvU1 x - deriv w x * kdvU1 x
  have hc₁_deriv (x : ℝ) : HasDerivAt c₁ 0 x := by
    have hd := ((hdw_diff x).hasDerivAt.fun_mul (hasDerivAt_kdvU2 x)).fun_sub
      ((hw_diff x).hasDerivAt.fun_mul (hasDerivAt_deriv_kdvU2 x))
    convert hd using 1
    rw [hode x, deriv_kdvU2]; ring
  have hc₂_deriv (x : ℝ) : HasDerivAt c₂ 0 x := by
    have hd := ((hw_diff x).hasDerivAt.fun_mul (hasDerivAt_deriv_kdvU1 x)).fun_sub
      ((hdw_diff x).hasDerivAt.fun_mul (hasDerivAt_kdvU1 x))
    convert hd using 1
    rw [hode x, deriv_kdvU1]; ring
  have hc₁_const (x : ℝ) : c₁ x = c₁ 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hc₁_deriv y).differentiableAt)
      (fun y ↦ (hc₁_deriv y).deriv) x 0
  have hc₂_const (x : ℝ) : c₂ x = c₂ 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hc₂_deriv y).differentiableAt)
      (fun y ↦ (hc₂_deriv y).deriv) x 0
  have hc₂_lim : Tendsto c₂ atTop (𝓝 0) := by
    simpa [c₂] using (hlim0.mul tendsto_deriv_kdvU1_atTop).sub (hlim1.mul tendsto_kdvU1_atTop)
  have hc₂_zero : c₂ 0 = 0 := by
    have hconst_lim : Tendsto (fun _ : ℝ ↦ c₂ 0) atTop (𝓝 0) := by
      rwa [show (fun _ : ℝ ↦ c₂ 0) = c₂ from funext fun x ↦ (hc₂_const x).symm]
    exact tendsto_nhds_unique tendsto_const_nhds hconst_lim
  have hrep (x : ℝ) : w x = -c₁ 0 * kdvU1 x := by
    have hW := kdv_wronskian_eq_one x
    have h1 := hc₁_const x
    have h2 : c₂ x = 0 := (hc₂_const x).trans hc₂_zero
    dsimp only [c₁, c₂] at h1 h2
    linear_combination -w x * hW - kdvU1 x * h1 - kdvU2 x * h2
  have hc₁_zero : c₁ 0 = 0 := by
    have h1 := hrep 1
    have hm1 := hrep (-1)
    rw [heven 1, kdvU1_neg 1] at hm1
    have hmul : (2 * c₁ 0) * kdvU1 1 = 0 := by linarith
    have h2c : 2 * c₁ 0 = 0 := (mul_eq_zero.mp hmul).resolve_right kdvU1_one_pos.ne'
    linarith
  intro x
  rw [hrep x, hc₁_zero, neg_zero, zero_mul]

/-- **Injectivity of `𝓛_{KdV, s}` on `H_e^s(ℝ)`** for every `s : ℝ`. -/
theorem kdvLinearizedOp_injective (s : ℝ) : Function.Injective (kdvLinearizedOp s) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨k, hk⟩ := exists_nat_gt ((5 / 2 - s) / 2)
  set t : ℝ := s + 2 * (k : ℝ)
  obtain ⟨v, hv_inc, hv_ker⟩ := ker_kdvLinearizedOp_boost_mul hu k
  have ht : 5 / 2 < t := by linarith
  have ht12 : 1 / 2 < t := by linarith
  have ht2 : 1 / 2 < t - 2 := by linarith
  set uc : ℝ → ℝ := ⇑(evenRealToC0 ht12 v)
  have hode (x : ℝ) : deriv (deriv uc) x = (1 - 3 * kdvSechSq x) * uc x := by
    have hveq : v = kdvCompactOp t v :=
      sub_eq_zero.mp (by simpa [kdvLinearizedOp_apply] using hv_ker)
    have hphys : physBesselEquiv t 2 v =
        (3 : ℝ) • evenRealInclusion (by linarith : t - 2 ≤ t)
          (evenRealSchwartzMul t kdvSechSqSchwartz_im kdvSechSqSchwartz_even v) := by
      conv_lhs => rw [hveq]
      exact physBesselEquiv_two_kdvCompactOp t v
    have hpt := congrArg (fun w : EvenRealBesselSpace (t - 2) ↦ evenRealToC0 ht2 w x) hphys
    rw [evenRealToC0_physBesselEquiv_two ht v x, map_smul, smul_apply, smul_eq_mul,
      evenRealToC0_evenRealInclusion ht2 (by linarith : t - 2 ≤ t),
      evenRealToC0_evenRealSchwartzMul ht12, kdvSechSqSchwartz_apply, Complex.ofReal_re] at hpt
    change uc x - deriv (deriv uc) x = 3 * (kdvSechSq x * uc x) at hpt
    linarith
  have huc_zero : ∀ x, uc x = 0 :=
    kdv_ode_even_decay_eq_zero (contDiff_evenRealToC0 (k := 2) (by norm_num; linarith) v) hode
      (evenRealToC0_neg ht12 v)
      ((evenRealToC0 ht12 v).zero_at_infty'.mono_left atTop_le_cocompact)
      ((tendsto_deriv_evenRealToC0 ht v).mono_left atTop_le_cocompact)
  have hv0 : v = 0 := evenRealToC0_injective ht12 <| by
    rw [map_zero]; exact ZeroAtInftyContinuousMap.ext huc_zero
  rw [← hv_inc, hv0, map_zero]

/-- **Invertibility of `𝓛_{KdV, s}` on `H_e^s(ℝ)`** for every `s : ℝ`. -/
theorem isInvertible_kdvLinearizedOp (s : ℝ) : (kdvLinearizedOp s).IsInvertible :=
  (isFredholm_kdvLinearizedOp s).isInvertible_of_injective_of_index_eq_zero
    (kdvLinearizedOp_injective s) (index_kdvLinearizedOp s)

/-- **Topological linear automorphism `𝓛_{KdV, s} : H_e^s(ℝ) ≃L[ℝ] H_e^s(ℝ)`** for every `s : ℝ`. -/
def kdvLinearizedEquiv (s : ℝ) : EvenRealBesselSpace s ≃L[ℝ] EvenRealBesselSpace s :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (kdvLinearizedOp s) (kdvLinearizedOp s).inverse
    (ContinuousLinearMap.ext (isInvertible_kdvLinearizedOp s).self_apply_inverse)
    (ContinuousLinearMap.ext (isInvertible_kdvLinearizedOp s).inverse_apply_self)

@[simp]
theorem coe_kdvLinearizedEquiv (s : ℝ) :
    (kdvLinearizedEquiv s : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) =
      kdvLinearizedOp s := by rfl

theorem kdvLinearizedEquiv_apply (s : ℝ) (u : EvenRealBesselSpace s) :
    kdvLinearizedEquiv s u = kdvLinearizedOp s u := by rfl

theorem kdvLinearizedEquiv_symm_toContinuousLinearMap (s : ℝ) :
    ((kdvLinearizedEquiv s).symm : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) =
      (kdvLinearizedOp s).inverse := by rfl

/-! ### Sharpness witness: odd translational zero mode on full `H^s(ℝ)` -/

private theorem physBesselWeight_memLp (r : ℝ) :
    MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r) ∞ volume :=
  memLp_top_besselWeight_mul r
    ((continuous_physBesselSymbol.rpow_const fun ξ ↦
      Or.inl (physBesselSymbol_pos ξ).ne').aestronglyMeasurable)
    (.of_forall fun ξ ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos (physBesselSymbol_pos ξ) r)]
      exact physBesselSymbol_rpow_le r ξ)

private def l2PhysBesselMul (r : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator ((Complex.ofRealCLM.comp_memLp' (physBesselWeight_memLp r)).toLp _)

private theorem coeFn_l2PhysBesselMul (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2PhysBesselMul r f =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) * f ξ := by
  have hm := Complex.ofRealCLM.comp_memLp' (physBesselWeight_memLp r)
  filter_upwards [Lp.multiplicationOperator_ae (hm.toLp _) f, hm.coeFn_toLp] with ξ h1 h2
  rw [l2PhysBesselMul, h1, h2, smul_eq_mul]; rfl

private theorem l2PhysBesselMul_neg_comp (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2PhysBesselMul (-r) (l2PhysBesselMul r f) = f := Lp.ext <| by
  filter_upwards [coeFn_l2PhysBesselMul (-r) (l2PhysBesselMul r f),
    coeFn_l2PhysBesselMul r f] with ξ h1 h2
  rw [h1, h2, ← mul_assoc]
  have h1' : (1 + ξ ^ 2) ^ (- -r / 2) * (1 + ξ ^ 2) ^ (-r / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
      show - -r / 2 + -r / 2 = 0 by ring, Real.rpow_zero]
  have h2' : (physBesselSymbol ξ) ^ (-r) * (physBesselSymbol ξ) ^ r = 1 := by
    rw [← Real.rpow_add (physBesselSymbol_pos ξ), neg_add_cancel, Real.rpow_zero]
  have hprod : (((1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) : ℝ) : ℂ) *
      (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    exact_mod_cast (show (1 + ξ ^ 2) ^ (- -r / 2) * (physBesselSymbol ξ) ^ (-r) *
      ((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r) = 1 by
      linear_combination ((physBesselSymbol ξ) ^ (-r) * (physBesselSymbol ξ) ^ r) * h1' + h2')
  rw [hprod, one_mul]

/-- The physical Bessel potential isomorphism `J_{\mathrm{phys}}^r : H^s(ℝ) ≃L[ℂ] H^{s - r}(ℝ)` on
the full complex Bessel-potential space. -/
def physBesselFullEquiv (s r : ℝ) : H^{s}(ℝ) ≃L[ℂ] H^{s - r}(ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((weightedFourierEquiv (s - r)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (l2PhysBesselMul r)).comp
      (weightedFourierEquiv s).toContinuousLinearEquiv.toContinuousLinearMap)
    (((weightedFourierEquiv s).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (l2PhysBesselMul (-r))).comp
      (weightedFourierEquiv (s - r)).toContinuousLinearEquiv.toContinuousLinearMap)
    (ContinuousLinearMap.ext fun u ↦ by
      apply (weightedFourierEquiv (s - r)).injective
      change weightedFourierEquiv (s - r) ((weightedFourierEquiv (s - r)).symm (l2PhysBesselMul r
        (weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2PhysBesselMul (-r)
          (weightedFourierEquiv (s - r) u)))))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      have hcomp := l2PhysBesselMul_neg_comp (-r) (weightedFourierEquiv (s - r) u)
      rw [neg_neg] at hcomp
      exact hcomp)
    (ContinuousLinearMap.ext fun u ↦ by
      apply (weightedFourierEquiv s).injective
      change weightedFourierEquiv s ((weightedFourierEquiv s).symm (l2PhysBesselMul (-r)
        (weightedFourierEquiv (s - r) ((weightedFourierEquiv (s - r)).symm (l2PhysBesselMul r
          (weightedFourierEquiv s u)))))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        l2PhysBesselMul_neg_comp]
      rfl)

theorem weightedFourierEquiv_physBesselFullEquiv (s r : ℝ) (u : H^{s}(ℝ)) :
    𝓕 (physBesselFullEquiv s r u).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (-r / 2) * (physBesselSymbol ξ) ^ r : ℝ) : ℂ) *
        𝓕 u.toLp ξ := by
  have h : 𝓕 (physBesselFullEquiv s r u).toLp = l2PhysBesselMul r (𝓕 u.toLp) := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply]
    exact (weightedFourierEquiv (s - r)).apply_symm_apply _
  rw [h]; exact coeFn_l2PhysBesselMul r (𝓕 u.toLp)

theorem coe_physBesselEquiv_eq_physBesselFullEquiv (s r : ℝ) (u : EvenRealBesselSpace s) :
    (physBesselEquiv s r u : H^{s - r}(ℝ)) = physBesselFullEquiv s r (u : H^{s}(ℝ)) := by
  apply (weightedFourierEquiv (s - r)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_physBesselEquiv s r u,
    weightedFourierEquiv_physBesselFullEquiv s r (u : H^{s}(ℝ))] with ξ h1 h2
  rw [weightedFourierEquiv_apply, weightedFourierEquiv_apply, h1, h2]

theorem physBesselFullEquiv_two_schwartz (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    physBesselFullEquiv s 2 (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 (φ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} φ)) := by
  apply (weightedFourierEquiv (s - 2)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_physBesselFullEquiv s 2
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ),
    weightedFourierEquiv_toBesselPotentialSpaceCLM s φ,
    weightedFourierEquiv_toBesselPotentialSpaceCLM (s - 2) (φ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} φ))]
    with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  have hsub : 𝓕 (φ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} φ)) ξ =
      𝓕 φ ξ - 𝓕 (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} φ)) ξ := by
    simp
  rw [hsub, SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, Real.rpow_two, physBesselSymbol_sq]
  have hpowC : (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) : ℝ) : ℂ) * (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) =
      (((1 + ξ ^ 2) ^ ((s - 2) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]
    congr 2; ring
  simp only [RCLike.inner_apply, conj_trivial, Complex.real_smul]
  push_cast
  linear_combination ((1 + 4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * 𝓕 φ ξ) * hpowC

/-- The full-space linearized KdV resolvent operator `id - 3 J_{\mathrm{phys}}^{-2} (q ·)` on
`H^s(ℝ)`. -/
def kdvLinearizedFullOp (s : ℝ) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  ContinuousLinearMap.id ℂ H^{s}(ℝ) -
    (3 : ℂ) • ((physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
      ((inclusion (by linarith : s - 2 ≤ s)).comp
        (BesselPotentialSpace.smulLeftCLM s kdvSechSqSchwartz)))

theorem kdvLinearizedFullOp_def (s : ℝ) :
    kdvLinearizedFullOp s =
      ContinuousLinearMap.id ℂ H^{s}(ℝ) -
        (3 : ℂ) • ((physBesselFullEquiv s 2).symm.toContinuousLinearMap.comp
          ((inclusion (by linarith : s - 2 ≤ s)).comp
            (BesselPotentialSpace.smulLeftCLM s kdvSechSqSchwartz))) := by rfl

theorem kdvLinearizedFullOp_apply (s : ℝ) (u : H^{s}(ℝ)) :
    kdvLinearizedFullOp s u =
      u - (3 : ℂ) • (physBesselFullEquiv s 2).symm
        (inclusion (by linarith : s - 2 ≤ s)
          (BesselPotentialSpace.smulLeftCLM s kdvSechSqSchwartz u)) := by rfl

/-- `kdvLinearizedOp s` is the restriction of `kdvLinearizedFullOp s` to `H_e^s(ℝ)`. -/
theorem coe_kdvLinearizedOp_eq_kdvLinearizedFullOp (s : ℝ) (u : EvenRealBesselSpace s) :
    (kdvLinearizedOp s u : H^{s}(ℝ)) = kdvLinearizedFullOp s (u : H^{s}(ℝ)) := by
  rw [kdvLinearizedOp_apply, Submodule.coe_sub, kdvLinearizedFullOp_apply]
  congr 1
  apply (physBesselFullEquiv s 2).injective
  rw [← coe_physBesselEquiv_eq_physBesselFullEquiv, physBesselEquiv_two_kdvCompactOp,
    map_smul, ContinuousLinearEquiv.apply_symm_apply]
  change ((3 : ℝ) : ℂ) • ((evenRealInclusion (by linarith : s - 2 ≤ s)
      (evenRealSchwartzMul s kdvSechSqSchwartz_im kdvSechSqSchwartz_even u) :
        EvenRealBesselSpace (s - 2)) : H^{s - 2}(ℝ)) = _
  rw [coe_evenRealInclusion, coe_evenRealSchwartzMul]
  norm_cast

/-- The odd Schwartz translational zero mode `U₁ = -q' = sech²(· / 2) tanh(· / 2)`. -/
def kdvOddZeroModeSchwartz : 𝓢(ℝ, ℂ) := -∂_{(1 : ℝ)} kdvSechSqSchwartz

theorem kdvOddZeroModeSchwartz_def :
    kdvOddZeroModeSchwartz = -∂_{(1 : ℝ)} kdvSechSqSchwartz := by rfl

@[simp]
theorem kdvOddZeroModeSchwartz_apply (x : ℝ) :
    kdvOddZeroModeSchwartz x = ((kdvSechSq x * Real.tanh (x / 2) : ℝ) : ℂ) := by
  change -(∂_{(1 : ℝ)} kdvSechSqSchwartz x) = _
  rw [kdvSechSqSchwartz_def, lineDerivOp_one_postcomp_ofReal]
  have hreal : (kdvSechSqSchwartzReal : ℝ → ℝ) = kdvSechSq := rfl
  rw [hreal, deriv_kdvSechSq]
  push_cast
  ring

theorem kdvOddZeroModeSchwartz_odd (x : ℝ) :
    kdvOddZeroModeSchwartz (-x) = -kdvOddZeroModeSchwartz x := by
  simp [neg_div]

/-- The odd translational zero mode `U₁ = -q'` embedded in `H^s(ℝ)`. -/
def kdvOddZeroMode (s : ℝ) : H^{s}(ℝ) :=
  SchwartzMap.toBesselPotentialSpaceCLM s 2 kdvOddZeroModeSchwartz

theorem kdvOddZeroMode_def (s : ℝ) :
    kdvOddZeroMode s = SchwartzMap.toBesselPotentialSpaceCLM s 2 kdvOddZeroModeSchwartz := by rfl

theorem kdvOddZeroMode_ne_zero (s : ℝ) : kdvOddZeroMode s ≠ 0 := by
  intro h
  have hd : (kdvOddZeroModeSchwartz : 𝓢'(ℝ, ℂ)) = 0 := by
    simpa [kdvOddZeroMode_def] using congrArg (fun w : H^{s}(ℝ) ↦ w.toDistr) h
  have hlp : kdvOddZeroModeSchwartz.toLp 2 = (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simpa [Lp.toTemperedDistribution_toLp_eq] using hd
  have hae : (kdvOddZeroModeSchwartz : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [kdvOddZeroModeSchwartz.coeFn_toLp (p := 2) two_ne_zero,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2
    rw [hlp] at h1; rw [← h1, h2]
  have h1 := congrFun
    ((kdvOddZeroModeSchwartz.continuous.ae_eq_iff_eq volume continuous_zero).mp hae) 1
  simp only [Pi.zero_apply, kdvOddZeroModeSchwartz_apply, Complex.ofReal_eq_zero] at h1
  exact kdvU1_one_pos.ne' h1

/-- `kdvOddZeroMode s` does not belong to the even real subspace `H_e^s(ℝ)`. -/
theorem kdvOddZeroMode_notMem_evenRealSubmodule (s : ℝ) :
    kdvOddZeroMode s ∉ evenRealSubmodule s := by
  intro hmem
  have hinc : inclusion (le_max_left s 1) (kdvOddZeroMode (max s 1)) = kdvOddZeroMode s :=
    inclusion_toBesselPotentialSpaceCLM (le_max_left s 1) kdvOddZeroModeSchwartz
  have hmem_t : kdvOddZeroMode (max s 1) ∈ evenRealSubmodule (max s 1) :=
    (inclusion_mem_evenRealSubmodule_iff (le_max_left s 1)).mp (hinc.symm ▸ hmem)
  have ht0 : (0 : ℝ) ≤ max s 1 := le_trans zero_le_one (le_max_right s 1)
  have heven_ae := ((mem_evenRealSubmodule_iff_ae_real_even ht0).mp hmem_t).2
  have h0 : (inclusion ht0 (kdvOddZeroMode (max s 1))).toLp = kdvOddZeroModeSchwartz.toLp 2 := by
    rw [kdvOddZeroMode_def, inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  rw [h0] at heven_ae
  have hae : (fun x : ℝ ↦ kdvOddZeroModeSchwartz (-x)) =ᵐ[volume]
      (kdvOddZeroModeSchwartz : ℝ → ℂ) := by
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [kdvOddZeroModeSchwartz.coeFn_toLp (p := 2) two_ne_zero,
      hqmp.ae_eq_comp (kdvOddZeroModeSchwartz.coeFn_toLp (p := 2) two_ne_zero), heven_ae]
      with x h1 h2 h3
    simp only [Function.comp_apply] at h2
    rw [← h2, h3, h1]
  have h1 := congrFun (((kdvOddZeroModeSchwartz.continuous.comp continuous_neg).ae_eq_iff_eq
    volume kdvOddZeroModeSchwartz.continuous).mp hae) 1
  simp only [Function.comp_apply, kdvOddZeroModeSchwartz_odd] at h1
  have hzero : kdvOddZeroModeSchwartz 1 = 0 := by
    have h2 : (2 : ℂ) * kdvOddZeroModeSchwartz 1 = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simp only [kdvOddZeroModeSchwartz_apply, Complex.ofReal_eq_zero] at hzero
  exact kdvU1_one_pos.ne' hzero

/-- On the full space `H^s(ℝ)`, `U₁ = -q'` satisfies `J_{\mathrm{phys}}^2 U₁ = 3 q U₁`. -/
theorem physBesselFullEquiv_two_kdvOddZeroMode (s : ℝ) :
    physBesselFullEquiv s 2 (kdvOddZeroMode s) =
      (3 : ℂ) • inclusion (by linarith : s - 2 ≤ s)
        (BesselPotentialSpace.smulLeftCLM s kdvSechSqSchwartz (kdvOddZeroMode s)) := by
  rw [kdvOddZeroMode_def, physBesselFullEquiv_two_schwartz]
  apply BesselPotentialSpace.ext
  simp only [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, toDistr_smul, toDistr_inclusion,
    toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  have hsch :
      (kdvOddZeroModeSchwartz - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} kdvOddZeroModeSchwartz)) =
        (3 : ℂ) • SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvOddZeroModeSchwartz := by
    ext x
    have hU1_real : (kdvOddZeroModeSchwartz : ℝ → ℂ) = Complex.ofRealCLM ∘ kdvU1 :=
      funext fun y ↦ by simp [kdvU1]
    have hD1 (y : ℝ) : ∂_{(1 : ℝ)} kdvOddZeroModeSchwartz y = Complex.ofReal (deriv kdvU1 y) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, hU1_real, deriv_kdvU1]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_kdvU1 y)).deriv
    have hD2 : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} kdvOddZeroModeSchwartz) x =
        Complex.ofReal ((1 - 3 * kdvSechSq x) * kdvU1 x) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
      have hfun : ((∂_{(1 : ℝ)} kdvOddZeroModeSchwartz : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
          Complex.ofRealCLM ∘ deriv kdvU1 := funext hD1
      rw [hfun]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_deriv_kdvU1 x)).deriv
    change kdvOddZeroModeSchwartz x - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} kdvOddZeroModeSchwartz) x =
      (3 : ℂ) • SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) kdvOddZeroModeSchwartz x
    rw [hD2, kdvOddZeroModeSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply kdvSechSqSchwartz.hasTemperateGrowth,
      kdvSechSqSchwartz_apply, kdvOddZeroModeSchwartz_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [kdvU1]
    push_cast
    ring
  rw [hsch]
  exact map_smul (SchwartzMap.toTemperedDistributionCLM ℝ ℂ (volume : Measure ℝ)) (3 : ℂ) _

/-- Sharpness witness: `kdvOddZeroMode s` lies in the kernel of
the full-space linearized KdV operator `kdvLinearizedFullOp s` on `H^s(ℝ)`. -/
theorem kdvLinearizedFullOp_kdvOddZeroMode (s : ℝ) :
    kdvLinearizedFullOp s (kdvOddZeroMode s) = 0 := by
  rw [kdvLinearizedFullOp_apply, sub_eq_zero]
  apply (physBesselFullEquiv s 2).injective
  rw [physBesselFullEquiv_two_kdvOddZeroMode, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- Sharpness of restriction to even profiles: on the full space `H^s(ℝ)`, `kdvLinearizedFullOp s`
is not injective for any `s : ℝ`. -/
theorem not_injective_kdvLinearizedFullOp (s : ℝ) :
    ¬ Function.Injective (kdvLinearizedFullOp s) := by
  intro hinj
  exact kdvOddZeroMode_ne_zero s (hinj (by rw [kdvLinearizedFullOp_kdvOddZeroMode, map_zero]))

end BesselPotentialSpace
