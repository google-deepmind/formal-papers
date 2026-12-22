module

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Fourier.UnitCircleSingularity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Circle $C^{\kappa,\alpha}(\mathbb{T})$ Hölder Spaces and Laurent Fourier Truncations

This module develops the angular $C^{\kappa,\alpha}(\mathbb{T})$ Hölder framework for complex
functions evaluated on the unit circle `Metric.sphere (0 : ℂ) 1`, bridges it to `AddCircle (2 * π)`,
proves Banach-algebra closure and Leibniz norm bounds under pointwise multiplication, and sets up
unit-circle Fourier coefficients, symmetric Laurent Fourier truncations, Laurent polynomials, and
their commutation and reproduction identities.

## Main declarations

* `Fourier.circleAngularDeriv`, `Fourier.circleAngularDeriv_def`,
  `Fourier.circleAngularDeriv_apply`, `Fourier.circleAngularDeriv_exp_I`,
  `Fourier.circleAngularDeriv_iterate_exp_I`, `Fourier.circleAngularDeriv_of_hasDerivAt`,
  `Fourier.circleAngularDeriv_zpow`: angular differentiation on $\mathbb{T}$ and its
  identifications with real angular differentiation and complex differentiation of holomorphic maps.
* `Fourier.circleSupNorm`, `Fourier.circleHolderSeminorm`, `Fourier.IsCircleCkHolder`,
  `Fourier.circleCkHolderNorm`, `Fourier.circleToAddCircle`, `Fourier.norm_circleToAddCircle`:
  unit-circle supremum norm, $\alpha$-Hölder seminorm, $C^{\kappa,\alpha}(\mathbb{T})$
  regularity predicate, total norm, and `AddCircle (2 * π)` bridge.
* `Fourier.IsCircleCkHolder.add`, `Fourier.IsCircleCkHolder.smul`, `Fourier.IsCircleCkHolder.mul`,
  `Fourier.circleCkHolderNorm_mul_le`, `Fourier.IsCircleCkHolder.conj`,
  `Fourier.IsCircleCkHolder.deriv_angular`, `Fourier.IsCircleCkHolder.mono_exp`: algebraic closure,
  Leibniz norm bound, conjugation, differentiation, and Hölder exponent monotonicity.
* `Fourier.circleFourierCoeff`, `Fourier.laurentFourierTrunc`, `Fourier.IsLaurentPolyOfDegLe`,
  `Fourier.circleFourierCoeff_eq_fourierCoeff`, `Fourier.circleFourierCoeff_angularDeriv`,
  `Fourier.circleAngularDeriv_laurentFourierTrunc`,
  `Fourier.circleAngularDeriv_iterate_laurentFourierTrunc`,
  `Fourier.laurentFourierTrunc_eq_circlePartialSum`, `Fourier.circleFourierCoeff_zpow`,
  `Fourier.laurentFourierTrunc_eq_id_of_laurentPoly`: unit-circle Fourier coefficients, Laurent
  Fourier truncations, integration by parts, commutation with angular differentiation, bridge to
  `AddCircle.circlePartialSum`, and reproduction of Laurent polynomials.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Finset Pointwise Real

namespace Fourier

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Unit-Circle Parametrization, Angular Derivative, and Hölder Norms -/

private lemma exp_I_mem_sphere (θ : ℝ) : Complex.exp (Complex.I * θ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exists_exp_I_eq_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ θ : ℝ, Complex.exp (Complex.I * θ) = ζ := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  refine ⟨Complex.arg ζ, ?_⟩
  rw [mul_comm]
  have h := Complex.norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at h

private lemma exp_I_add_int_two_pi (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + m * (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hper : Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hper, mul_one]

private lemma norm_exp_I_sub_exp_I_eq (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ =
      ‖(1 : ℂ) - Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))‖ := by
  have hfac : Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ) =
      Complex.exp (Complex.I * θ) * (1 - Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_exp_I_sub_le (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤ |θ - φ| := by
  have hdiff (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
      (Complex.I * Complex.exp (Complex.I * t)) t := by
    simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp
  have hlip : LipschitzWith 1 (fun s : ℝ ↦ Complex.exp (Complex.I * s)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdiff t).differentiableAt) fun t ↦ by
      rw [(hdiff t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, norm_mul,
        Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul θ φ

private lemma exists_lift_diff_addCircle (θ φ : ℝ) :
    ∃ (t : ℝ) (m : ℤ), |t| = dist (θ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)) ∧
      |t| ≤ Real.pi ∧ θ - φ = t + m * (2 * Real.pi) := by
  obtain ⟨t, ht_coe, ht_abs⟩ :=
    AddCircle.exists_coe_eq_and_abs_eq_norm
      ((θ : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi)))
  have ht_le : |t| ≤ Real.pi := by
    rw [ht_abs]
    have h := AddCircle.norm_le_half_period (2 * Real.pi)
      (x := (θ : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi))) Real.two_pi_pos.ne'
    rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at h
  have h0 : ((θ - φ - t : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ht_coe, sub_self]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨k, hk⟩ := h0; rw [zsmul_eq_mul] at hk
  exact ⟨t, k, by rw [ht_abs, ← dist_eq_norm], ht_le, by linarith⟩

private lemma norm_exp_I_sub_le_dist_addCircle (θ φ : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ≤
      dist (θ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)) := by
  obtain ⟨t, m, ht_abs, _, hm⟩ := exists_lift_diff_addCircle θ φ
  have hexp : Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) := by
    rw [show φ - θ = (-t) + (-m : ℤ) * (2 * Real.pi) by push_cast; linarith]
    exact exp_I_add_int_two_pi (-t) (-m)
  rw [norm_exp_I_sub_exp_I_eq, hexp]
  have h1 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((-t : ℝ) : ℂ))‖ =
      ‖Complex.exp (Complex.I * (0 : ℝ)) - Complex.exp (Complex.I * ((-t : ℝ) : ℂ))‖ := by simp
  rw [h1, ← ht_abs]; simpa using norm_exp_I_sub_le 0 (-t)

private lemma two_div_pi_mul_dist_addCircle_le_norm_exp_I_sub (θ φ : ℝ) :
    2 / Real.pi * dist (θ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)) ≤
      ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ := by
  obtain ⟨t, m, ht_abs, hle_pi, hm⟩ := exists_lift_diff_addCircle φ θ
  have hexp : Complex.exp (Complex.I * ((φ - θ : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
    rw [hm]; exact exp_I_add_int_two_pi t m
  rw [norm_exp_I_sub_exp_I_eq, hexp, dist_comm, ← ht_abs]
  have hnorm_abs : ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ =
      ‖(1 : ℂ) - Complex.exp (((|t| : ℝ) : ℂ) * Complex.I)‖ := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, mul_comm]
    · rw [abs_of_nonpos ht0, Complex.ofReal_neg]
      have hconj : conj ((1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))) =
          (1 : ℂ) - Complex.exp (-(t : ℂ) * Complex.I) := by
        rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 2; ring
      rw [← hconj, Complex.norm_conj]
  rw [hnorm_abs]
  have hbd := FourierSeries.two_div_pi_mul_min_le_norm_one_sub_exp_I
    ⟨abs_nonneg t, by linarith [Real.pi_pos]⟩
  rwa [min_eq_left (by linarith)] at hbd

/-- Angular derivative `D_τ f (ζ) = d/dθ |_{θ = 0} f (ζ * exp (I * θ))` for `f : ℂ → ℂ`. -/
def circleAngularDeriv (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  deriv (fun θ : ℝ ↦ f (ζ * Complex.exp (Complex.I * θ))) 0

/-- Function-level definitional equation for `Fourier.circleAngularDeriv`. -/
theorem circleAngularDeriv_def (f : ℂ → ℂ) :
    circleAngularDeriv f = fun ζ ↦ deriv (fun θ : ℝ ↦ f (ζ * Complex.exp (Complex.I * θ))) 0 := by
  rfl

/-- Pointwise evaluation formula for `Fourier.circleAngularDeriv`. -/
@[simp, grind =] theorem circleAngularDeriv_apply (f : ℂ → ℂ) (ζ : ℂ) :
    circleAngularDeriv f ζ = deriv (fun θ : ℝ ↦ f (ζ * Complex.exp (Complex.I * θ))) 0 := by rfl

/-- Evaluating `circleAngularDeriv f` at `exp (I * θ)` agrees with the real derivative
`deriv (fun t ↦ f (exp (I * t))) θ`. -/
theorem circleAngularDeriv_exp_I (f : ℂ → ℂ) (θ : ℝ) :
    circleAngularDeriv f (Complex.exp (Complex.I * θ)) =
      deriv (fun t : ℝ ↦ f (Complex.exp (Complex.I * t))) θ := by
  rw [circleAngularDeriv_apply]
  let g : ℝ → ℂ := fun t ↦ f (Complex.exp (Complex.I * t))
  have hfun : (fun s : ℝ ↦ f (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * s))) =
      fun s : ℝ ↦ g (s + θ) := by
    ext s; simp only [g]; rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfun, deriv_comp_add_const g θ 0, zero_add]

/-- Iterated angular derivative at `exp (I * θ)` agrees with `iteratedDeriv s` of
`t ↦ f (exp (I * t))`. -/
theorem circleAngularDeriv_iterate_exp_I (s : ℕ) (f : ℂ → ℂ) (θ : ℝ) :
    (circleAngularDeriv^[s] f) (Complex.exp (Complex.I * θ)) =
      iteratedDeriv s (fun t : ℝ ↦ f (Complex.exp (Complex.I * t))) θ := by
  induction s generalizing θ with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', circleAngularDeriv_exp_I, iteratedDeriv_succ]
    congr 1; ext t; exact ih t

/-- For a function `f : ℂ → ℂ` with complex derivative `f'` at `ζ`, the angular derivative is
`I * ζ * f'`. -/
theorem circleAngularDeriv_of_hasDerivAt {f : ℂ → ℂ} {ζ f' : ℂ} (hf : HasDerivAt f f' ζ) :
    circleAngularDeriv f ζ = Complex.I * ζ * f' := by
  rw [circleAngularDeriv_apply]
  have h1 : HasDerivAt (fun θ : ℝ ↦ ζ * Complex.exp (Complex.I * θ)) (Complex.I * ζ) 0 := by
    have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) Complex.I 0 := by
      have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) Complex.I 0 := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
      simpa using hlin.cexp
    simpa [mul_comm] using hexp.const_mul ζ
  have hf0 : HasDerivAt f f' (ζ * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) := by simpa using hf
  have hcomp : HasDerivAt (fun θ : ℝ ↦ f (ζ * Complex.exp (Complex.I * θ)))
      (f' * (Complex.I * ζ)) 0 := by simpa [Function.comp_def] using hf0.comp (0 : ℝ) h1
  rw [hcomp.deriv]; ring

/-- Angular derivative of `z ↦ z ^ k` (`k : ℤ`) at `ζ ≠ 0` is `I * k * ζ ^ k`. -/
theorem circleAngularDeriv_zpow (k : ℤ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    circleAngularDeriv (fun z : ℂ ↦ z ^ k) ζ = Complex.I * (k : ℂ) * ζ ^ k := by
  rw [circleAngularDeriv_of_hasDerivAt (hasDerivAt_zpow k ζ (Or.inl hζ))]
  have hz : ζ * ζ ^ (k - 1) = ζ ^ k := by rw [← zpow_one_add₀ hζ]; congr 1; ring
  calc Complex.I * ζ * ((k : ℂ) * ζ ^ (k - 1)) = Complex.I * (k : ℂ) * (ζ * ζ ^ (k - 1)) := by ring
    _ = Complex.I * (k : ℂ) * ζ ^ k := by rw [hz]

/-- Supremum norm of `f : ℂ → ℂ` on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
def circleSupNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun ζ : ℂ ↦ ‖f ζ‖) '' Metric.sphere (0 : ℂ) 1)

/-- Definitional equation for `Fourier.circleSupNorm`. -/
theorem circleSupNorm_def (f : ℂ → ℂ) :
    circleSupNorm f = sSup ((fun ζ : ℂ ↦ ‖f ζ‖) '' Metric.sphere (0 : ℂ) 1) := by rfl

/-- The `α`-Hölder seminorm of `f : ℂ → ℂ` on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
def circleHolderSeminorm (α : ℝ) (f : ℂ → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, ∃ η ∈ Metric.sphere (0 : ℂ) 1,
    ζ ≠ η ∧ r = ‖f ζ - f η‖ / ‖ζ - η‖ ^ α }

/-- Definitional equation for `Fourier.circleHolderSeminorm`. -/
theorem circleHolderSeminorm_def (α : ℝ) (f : ℂ → ℂ) :
    circleHolderSeminorm α f =
      sSup { r : ℝ | ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, ∃ η ∈ Metric.sphere (0 : ℂ) 1,
        ζ ≠ η ∧ r = ‖f ζ - f η‖ / ‖ζ - η‖ ^ α } := by rfl

/-- Predicate that `f : ℂ → ℂ` belongs to the unit-circle Hölder space `C^{κ,α}(𝕋)`:
`θ ↦ f (exp (I * θ))` is `κ`-times continuously differentiable on `ℝ` and the `κ`-th angular
derivative satisfies a uniform `α`-Hölder bound on `Metric.sphere (0 : ℂ) 1`. -/
def IsCircleCkHolder (κ : ℕ) (α : ℝ) (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ η ∈ Metric.sphere (0 : ℂ) 1,
      ‖(circleAngularDeriv^[κ] f) ζ - (circleAngularDeriv^[κ] f) η‖ ≤ C * ‖ζ - η‖ ^ α

/-- Definitional characterization of `Fourier.IsCircleCkHolder`. -/
@[simp, grind =] theorem isCircleCkHolder_iff (κ : ℕ) (α : ℝ) (f : ℂ → ℂ) :
    IsCircleCkHolder κ α f ↔
      ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ η ∈ Metric.sphere (0 : ℂ) 1,
          ‖(circleAngularDeriv^[κ] f) ζ - (circleAngularDeriv^[κ] f) η‖ ≤ C * ‖ζ - η‖ ^ α := by
  rfl

/-- Total `C^{κ,α}(𝕋)` norm on the unit circle:
`∑ s ∈ range (κ + 1), circleSupNorm (D_τ^[s] f) + circleHolderSeminorm α (D_τ^[κ] f)`. -/
def circleCkHolderNorm (κ : ℕ) (α : ℝ) (f : ℂ → ℂ) : ℝ :=
  (∑ s ∈ Finset.range (κ + 1), circleSupNorm (circleAngularDeriv^[s] f)) +
    circleHolderSeminorm α (circleAngularDeriv^[κ] f)

/-- Definitional equation for `Fourier.circleCkHolderNorm`. -/
theorem circleCkHolderNorm_def (κ : ℕ) (α : ℝ) (f : ℂ → ℂ) :
    circleCkHolderNorm κ α f =
      (∑ s ∈ Finset.range (κ + 1), circleSupNorm (circleAngularDeriv^[s] f)) +
        circleHolderSeminorm α (circleAngularDeriv^[κ] f) := by rfl

/-! ### 2. Basic Norm Properties and `AddCircle (2 * π)` Bridge -/

private lemma sphere_image_nonempty (f : ℂ → ℂ) :
    ((fun ζ : ℂ ↦ ‖f ζ‖) '' Metric.sphere (0 : ℂ) 1).Nonempty := ⟨‖f 1‖, 1, by simp, rfl⟩

private lemma holderQuotients_nonempty (α : ℝ) (f : ℂ → ℂ) :
    { r : ℝ | ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, ∃ η ∈ Metric.sphere (0 : ℂ) 1,
      ζ ≠ η ∧ r = ‖f ζ - f η‖ / ‖ζ - η‖ ^ α }.Nonempty :=
  ⟨‖f 1 - f (-1)‖ / ‖(1 : ℂ) - (-1)‖ ^ α, 1, by simp, -1, by simp, by norm_num, rfl⟩

theorem circleSupNorm_nonneg (f : ℂ → ℂ) : 0 ≤ circleSupNorm f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem circleSupNorm_le {f : ℂ → ℂ} {M : ℝ}
    (hf : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖f ζ‖ ≤ M) : circleSupNorm f ≤ M :=
  csSup_le (sphere_image_nonempty f) fun _ ⟨ζ, hζ, hr⟩ ↦ hr ▸ hf ζ hζ

theorem norm_le_circleSupNorm {f : ℂ → ℂ}
    (hbdd : BddAbove ((fun ζ : ℂ ↦ ‖f ζ‖) '' Metric.sphere (0 : ℂ) 1))
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) : ‖f ζ‖ ≤ circleSupNorm f :=
  le_csSup hbdd ⟨ζ, hζ, rfl⟩

theorem bddAbove_norm_on_sphere_of_continuous {f : ℂ → ℂ}
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    BddAbove ((fun ζ : ℂ ↦ ‖f ζ‖) '' Metric.sphere (0 : ℂ) 1) := by
  have hcomp : IsCompact ((fun θ : ℝ ↦ ‖f (Complex.exp (Complex.I * θ))‖) ''
      Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf.norm
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  refine ⟨M, fun r ⟨ζ, hζ, hr⟩ ↦ ?_⟩
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  have hζ_eq : Complex.exp (Complex.I * Complex.arg ζ) = ζ := by
    rw [mul_comm]; have h := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζ, Complex.ofReal_one, one_mul] at h
  rw [← hr, ← hζ_eq]
  exact hM ⟨Complex.arg ζ, ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩, rfl⟩

theorem norm_le_circleSupNorm_of_continuous {f : ℂ → ℂ}
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) : ‖f ζ‖ ≤ circleSupNorm f :=
  norm_le_circleSupNorm (bddAbove_norm_on_sphere_of_continuous hf) hζ

@[simp, grind =] theorem circleSupNorm_zero : circleSupNorm (0 : ℂ → ℂ) = 0 :=
  le_antisymm (circleSupNorm_le fun _ _ ↦ by simp) (circleSupNorm_nonneg 0)

theorem circleSupNorm_congr {f g : ℂ → ℂ}
    (h : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, f ζ = g ζ) : circleSupNorm f = circleSupNorm g := by
  rw [circleSupNorm_def, circleSupNorm_def]; congr 1; ext r; simp only [Set.mem_image]
  exact ⟨fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, by rw [← h ζ hζ, hr]⟩,
    fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, by rw [h ζ hζ, hr]⟩⟩

theorem circleSupNorm_smul (c : ℂ) (f : ℂ → ℂ) :
    circleSupNorm (fun ζ ↦ c * f ζ) = ‖c‖ * circleSupNorm f := by
  rw [circleSupNorm_def, circleSupNorm_def]
  have himg : (fun ζ : ℂ ↦ ‖c * f ζ‖) '' Metric.sphere (0 : ℂ) 1 =
      ‖c‖ • ((fun ζ : ℂ ↦ ‖f ζ‖) '' Metric.sphere (0 : ℂ) 1) := by
    ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, norm_mul]
    exact ⟨fun ⟨ζ, hζ, hr⟩ ↦ ⟨‖f ζ‖, ⟨ζ, hζ, rfl⟩, hr⟩,
      fun ⟨_, ⟨ζ, hζ, hs⟩, hr⟩ ↦ ⟨ζ, hζ, by rw [hs, hr]⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

theorem circleHolderSeminorm_nonneg (α : ℝ) (f : ℂ → ℂ) : 0 ≤ circleHolderSeminorm α f :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem circleHolderSeminorm_le {α : ℝ} {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ η ∈ Metric.sphere (0 : ℂ) 1,
      ‖f ζ - f η‖ ≤ C * ‖ζ - η‖ ^ α) : circleHolderSeminorm α f ≤ C :=
  csSup_le (holderQuotients_nonempty α f) fun _ ⟨ζ, hζ, η, hη, hne, hr⟩ ↦
    hr ▸ (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α)).mpr (hf ζ hζ η hη)

theorem norm_sub_le_circleHolderSeminorm {α : ℝ} {f : ℂ → ℂ}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ η ∈ Metric.sphere (0 : ℂ) 1,
      ‖f ζ - f η‖ ≤ C * ‖ζ - η‖ ^ α)
    {ζ η : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hη : η ∈ Metric.sphere (0 : ℂ) 1) :
    ‖f ζ - f η‖ ≤ circleHolderSeminorm α f * ‖ζ - η‖ ^ α := by
  rcases eq_or_ne ζ η with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg (circleHolderSeminorm_nonneg α f) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨C, _, hC⟩ := hbdd
  have hBdd : BddAbove { r : ℝ | ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, ∃ η ∈ Metric.sphere (0 : ℂ) 1,
      ζ ≠ η ∧ r = ‖f ζ - f η‖ / ‖ζ - η‖ ^ α } :=
    ⟨C, fun _ ⟨ζ', hζ', η', hη', hne', hr⟩ ↦ hr ▸
      (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne') α)).mpr (hC ζ' hζ' η' hη')⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) α)).mp
    (le_csSup hBdd ⟨ζ, hζ, η, hη, hne, rfl⟩)

@[simp, grind =] theorem circleHolderSeminorm_zero (α : ℝ) :
    circleHolderSeminorm α (0 : ℂ → ℂ) = 0 :=
  le_antisymm (circleHolderSeminorm_le fun _ _ _ _ ↦ by simp) (circleHolderSeminorm_nonneg α 0)

theorem circleHolderSeminorm_congr {α : ℝ} {f g : ℂ → ℂ}
    (h : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, f ζ = g ζ) :
    circleHolderSeminorm α f = circleHolderSeminorm α g := by
  rw [circleHolderSeminorm_def, circleHolderSeminorm_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨ζ, hζ, η, hη, hne, hr⟩ ↦ ⟨ζ, hζ, η, hη, hne, by rw [← h ζ hζ, ← h η hη, hr]⟩,
    fun ⟨ζ, hζ, η, hη, hne, hr⟩ ↦ ⟨ζ, hζ, η, hη, hne, by rw [h ζ hζ, h η hη, hr]⟩⟩

theorem circleCkHolderNorm_nonneg (κ : ℕ) (α : ℝ) (f : ℂ → ℂ) :
    0 ≤ circleCkHolderNorm κ α f :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ circleSupNorm_nonneg _) (circleHolderSeminorm_nonneg α _)

theorem circleSupNorm_iterate_le_circleCkHolderNorm {κ s : ℕ} (hs : s ≤ κ) (α : ℝ) (f : ℂ → ℂ) :
    circleSupNorm (circleAngularDeriv^[s] f) ≤ circleCkHolderNorm κ α f :=
  (Finset.single_le_sum (fun j _ ↦ circleSupNorm_nonneg (circleAngularDeriv^[j] f))
    (Finset.mem_range.mpr (by omega))).trans
    (le_add_of_nonneg_right (circleHolderSeminorm_nonneg α _))

theorem circleHolderSeminorm_iterate_le_circleCkHolderNorm (κ : ℕ) (α : ℝ) (f : ℂ → ℂ) :
    circleHolderSeminorm α (circleAngularDeriv^[κ] f) ≤ circleCkHolderNorm κ α f :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ circleSupNorm_nonneg _)

/-- `2π`-periodicity of `θ ↦ f (exp (I * θ))` for any `f : ℂ → ℂ`. -/
theorem periodic_exp_I (f : ℂ → ℂ) :
    Function.Periodic (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) (2 * Real.pi) := fun θ ↦ by
  dsimp only; have h1 := exp_I_add_int_two_pi θ 1; simp only [Int.cast_one, one_mul] at h1; rw [h1]

/-- Bridge from `f : ℂ → ℂ` (with continuous `θ ↦ f (exp (I * θ))`) to `C(AddCircle (2 * π), ℂ)`. -/
def circleToAddCircle (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  AddCircle.liftPeriodic (T := 2 * Real.pi) (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
    (periodic_exp_I f) hf

/-- Definitional equation for `Fourier.circleToAddCircle`. -/
theorem circleToAddCircle_def (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    circleToAddCircle f hf =
      AddCircle.liftPeriodic (T := 2 * Real.pi) (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))
        (periodic_exp_I f) hf := by rfl

@[simp, grind =] theorem circleToAddCircle_coe (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (θ : ℝ) :
    circleToAddCircle f hf (θ : AddCircle (2 * Real.pi)) = f (Complex.exp (Complex.I * θ)) :=
  AddCircle.liftPeriodic_coe _ _ _ θ

/-- The sup norm of `circleToAddCircle f hf` equals `circleSupNorm f`. -/
theorem norm_circleToAddCircle (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    ‖circleToAddCircle f hf‖ = circleSupNorm f := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (circleSupNorm_nonneg f)]; intro x
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change ‖circleToAddCircle f hf (θ : AddCircle (2 * Real.pi))‖ ≤ circleSupNorm f
    rw [circleToAddCircle_coe]
    exact norm_le_circleSupNorm_of_continuous hf (exp_I_mem_sphere θ)
  · refine circleSupNorm_le fun ζ hζ ↦ ?_
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
    simpa only [circleToAddCircle_coe] using
      (circleToAddCircle f hf).norm_coe_le_norm (θ : AddCircle (2 * Real.pi))

/-! ### 3. Algebra, Differentiation, Conjugation, and Exponent Monotonicity -/

/-- Every angular derivative of order `s ≤ κ` of a `C^{κ,α}(𝕋)` function is continuous on `𝕋`. -/
theorem IsCircleCkHolder.continuous_iterate {κ s : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) (hs : s ≤ κ) :
    Continuous (fun θ : ℝ ↦ (circleAngularDeriv^[s] f) (Complex.exp (Complex.I * θ))) :=
  (hf.1.continuous_iteratedDeriv s (by exact_mod_cast hs)).congr fun θ ↦
    (circleAngularDeriv_iterate_exp_I s f θ).symm

/-- If `θ ↦ f (exp (I * θ))` is `C^κ`, then for every `j < κ` the `j`-th angular derivative
is `C¹`. -/
theorem contDiff_one_circleAngularDeriv_iterate {κ j : ℕ} {f : ℂ → ℂ}
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (hj : j < κ) :
    ContDiff ℝ 1 (fun θ : ℝ ↦ (circleAngularDeriv^[j] f) (Complex.exp (Complex.I * θ))) := by
  have heq : (fun θ : ℝ ↦ (circleAngularDeriv^[j] f) (Complex.exp (Complex.I * θ))) =
      iteratedDeriv j (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
    funext (circleAngularDeriv_iterate_exp_I j f)
  rw [heq]
  have hjp1 : ContDiff ℝ (j + 1 : ℕ) (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
    hf.of_le (by exact_mod_cast hj)
  have hiter : ∀ (n : ℕ) (g : ℝ → ℂ), ContDiff ℝ (n + 1 : ℕ) g →
      ContDiff ℝ 1 (iteratedDeriv n g) := by
    intro n; induction n with
    | zero => intro g hg; simpa [iteratedDeriv_zero] using hg
    | succ m ih =>
      intro g hg; rw [iteratedDeriv_succ']; exact ih (deriv g) (contDiff_succ_iff_deriv.mp hg).2.2
  exact hiter j _ hjp1

/-- `IsCircleCkHolder` is closed under addition. -/
theorem IsCircleCkHolder.add {κ : ℕ} {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) (hg : IsCircleCkHolder κ α g) :
    IsCircleCkHolder κ α (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  obtain ⟨Cf, hCf0, hCf⟩ := hf.2; obtain ⟨Cg, hCg0, hCg⟩ := hg.2
  refine ⟨Cf + Cg, add_nonneg hCf0 hCg0, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hη
  have hiter (t : ℝ) : (circleAngularDeriv^[κ] (f + g)) (Complex.exp (Complex.I * t)) =
      (circleAngularDeriv^[κ] f) (Complex.exp (Complex.I * t)) +
        (circleAngularDeriv^[κ] g) (Complex.exp (Complex.I * t)) := by
    rw [circleAngularDeriv_iterate_exp_I, circleAngularDeriv_iterate_exp_I,
      circleAngularDeriv_iterate_exp_I]
    exact iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt
  rw [hiter θ, hiter φ, show ((circleAngularDeriv^[κ] f) (Complex.exp (Complex.I * θ)) +
      (circleAngularDeriv^[κ] g) (Complex.exp (Complex.I * θ))) -
      ((circleAngularDeriv^[κ] f) (Complex.exp (Complex.I * φ)) +
      (circleAngularDeriv^[κ] g) (Complex.exp (Complex.I * φ))) =
      ((circleAngularDeriv^[κ] f) (Complex.exp (Complex.I * θ)) -
        (circleAngularDeriv^[κ] f) (Complex.exp (Complex.I * φ))) +
      ((circleAngularDeriv^[κ] g) (Complex.exp (Complex.I * θ)) -
        (circleAngularDeriv^[κ] g) (Complex.exp (Complex.I * φ))) by ring]
  exact (norm_add_le _ _).trans ((add_le_add (hCf _ hζ _ hη) (hCg _ hζ _ hη)).trans_eq (by ring))

/-- `IsCircleCkHolder` is closed under complex scalar multiplication. -/
theorem IsCircleCkHolder.smul {κ : ℕ} {α : ℝ} (c : ℂ) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) : IsCircleCkHolder κ α (fun ζ ↦ c * f ζ) := by
  refine ⟨contDiff_const.mul hf.1, ?_⟩
  obtain ⟨Cf, hCf0, hCf⟩ := hf.2
  refine ⟨‖c‖ * Cf, mul_nonneg (norm_nonneg c) hCf0, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hη
  have hiter (t : ℝ) : (circleAngularDeriv^[κ] (fun z ↦ c * f z)) (Complex.exp (Complex.I * t)) =
      c * (circleAngularDeriv^[κ] f) (Complex.exp (Complex.I * t)) := by
    rw [circleAngularDeriv_iterate_exp_I, circleAngularDeriv_iterate_exp_I]
    exact iteratedDeriv_const_mul c hf.1.contDiffAt
  rw [hiter θ, hiter φ, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCf _ hζ _ hη) (norm_nonneg c)

/-- `IsCircleCkHolder` is closed under complex conjugation. -/
theorem IsCircleCkHolder.conj {κ : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) : IsCircleCkHolder κ α (fun ζ ↦ conj (f ζ)) := by
  have hiter (s : ℕ) (hs : s ≤ κ) (t : ℝ) :
      (circleAngularDeriv^[s] (fun z ↦ conj (f z))) (Complex.exp (Complex.I * t)) =
        conj ((circleAngularDeriv^[s] f) (Complex.exp (Complex.I * t))) := by
    induction s generalizing t with
    | zero => simp
    | succ k ih =>
      rw [circleAngularDeriv_iterate_exp_I, iteratedDeriv_succ,
        circleAngularDeriv_iterate_exp_I, iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun u : ℝ ↦ conj (f (Complex.exp (Complex.I * u)))) =
          Complex.conjCLE ∘ iteratedDeriv k (fun v : ℝ ↦ f (Complex.exp (Complex.I * v))) := by
        ext u
        rw [← circleAngularDeriv_iterate_exp_I k (fun z ↦ conj (f z)) u, ih (by omega),
          circleAngularDeriv_iterate_exp_I k f u]; rfl
      rw [heq]
      exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
        (hf.1.differentiable_iteratedDeriv k (by exact_mod_cast hs) t).hasDerivAt).deriv
  refine ⟨Complex.conjCLE.contDiff.comp hf.1, ?_⟩
  obtain ⟨Cf, hCf0, hCf⟩ := hf.2
  refine ⟨Cf, hCf0, fun ζ hζ η hη ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hη
  rw [hiter κ le_rfl θ, hiter κ le_rfl φ, ← map_sub, Complex.norm_conj]
  exact hCf _ hζ _ hη

/-- Angular differentiation lowers regularity from `C^{κ + 1, α}(𝕋)` to `C^{κ, α}(𝕋)`. -/
theorem IsCircleCkHolder.deriv_angular {κ : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsCircleCkHolder (κ + 1) α f) : IsCircleCkHolder κ α (circleAngularDeriv f) := by
  have hfun : (fun θ : ℝ ↦ circleAngularDeriv f (Complex.exp (Complex.I * θ))) =
      deriv (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := funext (circleAngularDeriv_exp_I f)
  refine ⟨by rw [hfun]; exact (contDiff_succ_iff_deriv.mp hf.1).2.2, ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2
  exact ⟨C, hC0, fun ζ hζ η hη ↦ by simpa only [← Function.iterate_succ_apply] using hC ζ hζ η hη⟩

/-- Monotonicity of `IsCircleCkHolder` in the Hölder exponent (`β ≤ α`). -/
theorem IsCircleCkHolder.mono_exp {κ : ℕ} {α β : ℝ} (hβα : β ≤ α) {f : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) : IsCircleCkHolder κ β f := by
  refine ⟨hf.1, ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2
  refine ⟨C * (2 : ℝ) ^ (α - β), mul_nonneg hC0 (Real.rpow_nonneg zero_le_two _),
    fun ζ hζ η hη ↦ ?_⟩
  rcases eq_or_ne ζ η with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hle2 : ‖ζ - η‖ ≤ 2 := by
    rw [Metric.mem_sphere, dist_zero_right] at hζ hη; exact (norm_sub_le ζ η).trans (by linarith)
  have hpos : 0 < ‖ζ - η‖ := norm_sub_pos_iff.mpr hne
  have hpow : ‖ζ - η‖ ^ α ≤ (2 : ℝ) ^ (α - β) * ‖ζ - η‖ ^ β := by
    rw [show ‖ζ - η‖ ^ α = ‖ζ - η‖ ^ (α - β) * ‖ζ - η‖ ^ β by
      rw [← Real.rpow_add hpos, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle2 (sub_nonneg.mpr hβα))
      (Real.rpow_nonneg hpos.le β)
  calc ‖(circleAngularDeriv^[κ] f) ζ - (circleAngularDeriv^[κ] f) η‖
      ≤ C * ‖ζ - η‖ ^ α := hC ζ hζ η hη
    _ ≤ C * ((2 : ℝ) ^ (α - β) * ‖ζ - η‖ ^ β) := mul_le_mul_of_nonneg_left hpow hC0
    _ = C * (2 : ℝ) ^ (α - β) * ‖ζ - η‖ ^ β := by ring

private lemma norm_sub_le_pi_div_two_mul_deriv {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    {ζ η : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hη : η ∈ Metric.sphere (0 : ℂ) 1) :
    ‖f ζ - f η‖ ≤ (Real.pi / 2) * circleSupNorm (circleAngularDeriv f) * ‖ζ - η‖ := by
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hη
  obtain ⟨t, m, ht_abs, _, hm⟩ := exists_lift_diff_addCircle θ φ
  have hper_eq : f (Complex.exp (Complex.I * θ)) =
      f (Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ))) := by
    rw [show θ = (φ + t) + m * (2 * Real.pi) by linarith, exp_I_add_int_two_pi]
  have hcontD : Continuous (fun s : ℝ ↦ circleAngularDeriv f (Complex.exp (Complex.I * s))) :=
    (hf.continuous_deriv le_rfl).congr fun s ↦ (circleAngularDeriv_exp_I f s).symm
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun u : ℝ ↦ f (Complex.exp (Complex.I * u))) (s := Set.univ)
    (fun s _ ↦ hf.differentiable one_ne_zero s)
    (fun s _ ↦ by
      rw [← circleAngularDeriv_exp_I]
      exact norm_le_circleSupNorm_of_continuous hcontD (exp_I_mem_sphere s))
    convex_univ (Set.mem_univ φ) (Set.mem_univ (φ + t))
  rw [add_sub_cancel_left, ← hper_eq, Real.norm_eq_abs, ht_abs] at hmv
  have hdist_le : dist (θ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)) ≤
      (Real.pi / 2) * ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ := by
    have hmul := mul_le_mul_of_nonneg_left (two_div_pi_mul_dist_addCircle_le_norm_exp_I_sub θ φ)
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
      one_mul] at hmul
  exact (hmv.trans (mul_le_mul_of_nonneg_left hdist_le (circleSupNorm_nonneg _))).trans_eq (by ring)

/-- A `C¹` function on `𝕋` satisfies an `α`-Hölder bound (`α ≤ 1`) controlled by the sup norm of
its angular derivative. -/
theorem norm_sub_le_rpow_of_contDiff_one {α : ℝ} (hα1 : α ≤ 1) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    {ζ η : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hη : η ∈ Metric.sphere (0 : ℂ) 1) :
    ‖f ζ - f η‖ ≤ (Real.pi / 2) * (2 : ℝ) ^ (1 - α) *
      circleSupNorm (circleAngularDeriv f) * ‖ζ - η‖ ^ α := by
  have hC0 : 0 ≤ (Real.pi / 2) * (2 : ℝ) ^ (1 - α) * circleSupNorm (circleAngularDeriv f) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
      (circleSupNorm_nonneg _)
  rcases eq_or_ne ζ η with rfl | hne
  · rw [sub_self, norm_zero]; exact mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg _) _)
  have hpos : 0 < ‖ζ - η‖ := norm_sub_pos_iff.mpr hne
  have hle2 : ‖ζ - η‖ ≤ 2 := by
    rw [Metric.mem_sphere, dist_zero_right] at hζ hη; exact (norm_sub_le ζ η).trans (by linarith)
  have hpow : ‖ζ - η‖ ≤ (2 : ℝ) ^ (1 - α) * ‖ζ - η‖ ^ α :=
    (by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one] :
      ‖ζ - η‖ = ‖ζ - η‖ ^ (1 - α) * ‖ζ - η‖ ^ α).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle2 (sub_nonneg.mpr hα1))
        (Real.rpow_nonneg hpos.le α))
  exact ((norm_sub_le_pi_div_two_mul_deriv hf hζ hη).trans
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (circleSupNorm_nonneg _)))).trans_eq
    (by ring)

private lemma circleAngularDeriv_iterate_mul {κ s : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    (hg : ContDiff ℝ κ (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))))
    (hs : s ≤ κ) (t : ℝ) :
    (circleAngularDeriv^[s] (fun z ↦ f z * g z)) (Complex.exp (Complex.I * t)) =
      ∑ j ∈ Finset.range (s + 1), (s.choose j : ℂ) *
        ((circleAngularDeriv^[j] f) (Complex.exp (Complex.I * t)) *
          (circleAngularDeriv^[s - j] g) (Complex.exp (Complex.I * t))) := by
  rw [circleAngularDeriv_iterate_exp_I]
  change iteratedDeriv s ((fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) *
    (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ)))) t = _
  rw [iteratedDeriv_mul (n := s) (x := t)
    (hf.of_le (by exact_mod_cast hs)).contDiffAt (hg.of_le (by exact_mod_cast hs)).contDiffAt]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← circleAngularDeriv_iterate_exp_I, ← circleAngularDeriv_iterate_exp_I, mul_assoc]

/-- Every angular derivative of order `j ≤ κ` of a `C^{κ,α}(𝕋)` function (`α ≤ 1`) satisfies an
`α`-Hölder bound controlled by `circleCkHolderNorm κ α u`. -/
theorem IsCircleCkHolder.norm_sub_iterate_le {κ j : ℕ} {α : ℝ} (hα1 : α ≤ 1)
    {u : ℂ → ℂ} (hu : IsCircleCkHolder κ α u) (hj : j ≤ κ)
    {ζ η : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hη : η ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(circleAngularDeriv^[j] u) ζ - (circleAngularDeriv^[j] u) η‖ ≤
      max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α)) * circleCkHolderNorm κ α u * ‖ζ - η‖ ^ α := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact (norm_sub_le_circleHolderSeminorm hu.2 hζ hη).trans (mul_le_mul_of_nonneg_right
      ((circleHolderSeminorm_iterate_le_circleCkHolderNorm j α u).trans
        (le_mul_of_one_le_left (circleCkHolderNorm_nonneg j α u) (le_max_left _ _)))
      (Real.rpow_nonneg (norm_nonneg _) _))
  · have hd : circleSupNorm (circleAngularDeriv (circleAngularDeriv^[j] u)) ≤
        circleCkHolderNorm κ α u := by
      rw [← Function.iterate_succ_apply' circleAngularDeriv j u]
      exact circleSupNorm_iterate_le_circleCkHolderNorm (by omega) α u
    exact (norm_sub_le_rpow_of_contDiff_one hα1
      (contDiff_one_circleAngularDeriv_iterate hu.1 hlt) hζ hη).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hd (circleSupNorm_nonneg _)
        (le_trans zero_le_one (le_max_left _ _))) (Real.rpow_nonneg (norm_nonneg _) _))

private lemma norm_leibniz_diff_le {κ : ℕ} {α : ℝ} (hα1 : α ≤ 1) {f g : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) (hg : IsCircleCkHolder κ α g)
    {ζ η : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hη : η ∈ Metric.sphere (0 : ℂ) 1) :
    ‖(circleAngularDeriv^[κ] (fun z ↦ f z * g z)) ζ -
        (circleAngularDeriv^[κ] (fun z ↦ f z * g z)) η‖ ≤
      2 * max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α)) * (2 : ℝ) ^ κ *
        circleCkHolderNorm κ α f * circleCkHolderNorm κ α g * ‖ζ - η‖ ^ α := by
  set K : ℝ := max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))
  obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
  obtain ⟨φ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hη
  rw [circleAngularDeriv_iterate_mul hf.1 hg.1 le_rfl θ,
    circleAngularDeriv_iterate_mul hf.1 hg.1 le_rfl φ, ← Finset.sum_sub_distrib]
  have hsum : ‖∑ j ∈ Finset.range (κ + 1), ((κ.choose j : ℂ) *
        ((circleAngularDeriv^[j] f) (Complex.exp (Complex.I * θ)) *
          (circleAngularDeriv^[κ - j] g) (Complex.exp (Complex.I * θ))) -
        (κ.choose j : ℂ) * ((circleAngularDeriv^[j] f) (Complex.exp (Complex.I * φ)) *
          (circleAngularDeriv^[κ - j] g) (Complex.exp (Complex.I * φ))))‖ ≤
      ∑ j ∈ Finset.range (κ + 1), (κ.choose j : ℝ) *
        (2 * K * circleCkHolderNorm κ α f * circleCkHolderNorm κ α g *
          ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ α) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_le : j ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkj_le : κ - j ≤ κ := Nat.sub_le κ j
    rw [← mul_sub, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    set a₁ := (circleAngularDeriv^[j] f) (Complex.exp (Complex.I * θ))
    set a₂ := (circleAngularDeriv^[j] f) (Complex.exp (Complex.I * φ))
    set b₁ := (circleAngularDeriv^[κ - j] g) (Complex.exp (Complex.I * θ))
    set b₂ := (circleAngularDeriv^[κ - j] g) (Complex.exp (Complex.I * φ))
    rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
    have ha₂ : ‖a₂‖ ≤ circleCkHolderNorm κ α f :=
      (norm_le_circleSupNorm_of_continuous (IsCircleCkHolder.continuous_iterate hf hj_le)
        (exp_I_mem_sphere φ)).trans (circleSupNorm_iterate_le_circleCkHolderNorm hj_le α f)
    have hb₁ : ‖b₁‖ ≤ circleCkHolderNorm κ α g :=
      (norm_le_circleSupNorm_of_continuous (IsCircleCkHolder.continuous_iterate hg hkj_le)
        (exp_I_mem_sphere θ)).trans (circleSupNorm_iterate_le_circleCkHolderNorm hkj_le α g)
    have h1 := IsCircleCkHolder.norm_sub_iterate_le hα1 hf hj_le hζ hη
    have h2 := IsCircleCkHolder.norm_sub_iterate_le hα1 hg hkj_le hζ hη
    have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
    have hnn1 : 0 ≤ K * circleCkHolderNorm κ α f *
        ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * φ)‖ ^ α :=
      mul_nonneg (mul_nonneg hK0 (circleCkHolderNorm_nonneg κ α f))
        (Real.rpow_nonneg (norm_nonneg _) _)
    exact (((norm_add_le _ _).trans (by rw [norm_mul, norm_mul])).trans
      (add_le_add (mul_le_mul h1 hb₁ (norm_nonneg _) hnn1)
        (mul_le_mul ha₂ h2 (norm_nonneg _) (circleCkHolderNorm_nonneg κ α f)))).trans_eq (by ring)
  exact hsum.trans_eq (by
    rw [← Finset.sum_mul, show (∑ j ∈ Finset.range (κ + 1), (κ.choose j : ℝ)) = (2 : ℝ) ^ κ by
      exact_mod_cast Nat.sum_range_choose κ]; ring)

/-- Pointwise product of two `C^{κ,α}(𝕋)` functions (`α ≤ 1`) lies in `C^{κ,α}(𝕋)`. -/
theorem IsCircleCkHolder.mul {κ : ℕ} {α : ℝ} (hα1 : α ≤ 1) {f g : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) (hg : IsCircleCkHolder κ α g) :
    IsCircleCkHolder κ α (fun ζ ↦ f ζ * g ζ) :=
  ⟨hf.1.mul hg.1, _,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one
      (le_max_left _ _))) (by positivity)) (circleCkHolderNorm_nonneg κ α f))
      (circleCkHolderNorm_nonneg κ α g),
    fun _ hζ _ hη ↦ norm_leibniz_diff_le hα1 hf hg hζ hη⟩

/-- Banach-algebra product inequality for `circleCkHolderNorm` (`α ≤ 1`). -/
theorem circleCkHolderNorm_mul_le (κ : ℕ) {α : ℝ} (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : ℂ → ℂ, IsCircleCkHolder κ α f → IsCircleCkHolder κ α g →
      circleCkHolderNorm κ α (fun ζ ↦ f ζ * g ζ) ≤
        C * circleCkHolderNorm κ α f * circleCkHolderNorm κ α g := by
  set K : ℝ := max 1 ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨((κ + 1 : ℝ) + 2 * K) * (2 : ℝ) ^ κ, by positivity, fun f g hf hg ↦ ?_⟩
  have hsup_s (s : ℕ) (hs : s ≤ κ) :
      circleSupNorm (circleAngularDeriv^[s] (fun z ↦ f z * g z)) ≤
        (2 : ℝ) ^ κ * circleCkHolderNorm κ α f * circleCkHolderNorm κ α g := by
    refine circleSupNorm_le fun ζ hζ ↦ ?_
    obtain ⟨θ, rfl⟩ := exists_exp_I_eq_of_mem_sphere hζ
    rw [circleAngularDeriv_iterate_mul hf.1 hg.1 hs θ]
    have hsum : ‖∑ j ∈ Finset.range (s + 1), (s.choose j : ℂ) *
        ((circleAngularDeriv^[j] f) (Complex.exp (Complex.I * θ)) *
          (circleAngularDeriv^[s - j] g) (Complex.exp (Complex.I * θ)))‖ ≤
        ∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ) *
          (circleCkHolderNorm κ α f * circleCkHolderNorm κ α g) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
        have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, Complex.norm_natCast, norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          ((norm_le_circleSupNorm_of_continuous
            (IsCircleCkHolder.continuous_iterate hf (hj_le.trans hs)) (exp_I_mem_sphere θ)).trans
              (circleSupNorm_iterate_le_circleCkHolderNorm (hj_le.trans hs) α f))
          ((norm_le_circleSupNorm_of_continuous
            (IsCircleCkHolder.continuous_iterate hg ((Nat.sub_le s j).trans hs))
            (exp_I_mem_sphere θ)).trans
              (circleSupNorm_iterate_le_circleCkHolderNorm ((Nat.sub_le s j).trans hs) α g))
          (norm_nonneg _) (circleCkHolderNorm_nonneg κ α f)) (Nat.cast_nonneg _))
    refine hsum.trans ?_
    rw [← Finset.sum_mul, show (∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ)) = (2 : ℝ) ^ s by
      exact_mod_cast Nat.sum_range_choose s, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hs)
      (circleCkHolderNorm_nonneg κ α f)) (circleCkHolderNorm_nonneg κ α g)
  rw [circleCkHolderNorm_def]
  have hsum_sup : ∑ s ∈ Finset.range (κ + 1),
      circleSupNorm (circleAngularDeriv^[s] (fun z ↦ f z * g z)) ≤
      (κ + 1 : ℝ) * ((2 : ℝ) ^ κ * circleCkHolderNorm κ α f * circleCkHolderNorm κ α g) :=
    (Finset.sum_le_sum fun s hs ↦ hsup_s s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl)
  exact (add_le_add hsum_sup (circleHolderSeminorm_le fun _ hζ _ hη ↦
    norm_leibniz_diff_le hα1 hf hg hζ hη)).trans_eq (by ring)

/-! ### 4. Circle Fourier Coefficients, Laurent Truncations, and Laurent Polynomials -/

/-- The `k`-th unit-circle Fourier coefficient
`c_k(f) = (2π)⁻¹ ∫₀^{2π} f(e^{iθ}) e^{-ikθ} dθ`. -/
def circleFourierCoeff (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (k : ℂ) * θ)

/-- Definitional equation for `Fourier.circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : ℂ → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (k : ℂ) * θ) := by rfl

/-- The `N`-th symmetric Laurent Fourier truncation
`ℱ_N[f](z) = ∑_{k = -N}^{N} c_k(f) * z ^ k`. -/
def laurentFourierTrunc (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, circleFourierCoeff f k * z ^ k

/-- Function-level definitional equation for `Fourier.laurentFourierTrunc`. -/
theorem laurentFourierTrunc_def (N : ℕ) (f : ℂ → ℂ) :
    laurentFourierTrunc N f =
      fun z ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, circleFourierCoeff f k * z ^ k := by rfl

@[simp, grind =] theorem laurentFourierTrunc_apply (N : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    laurentFourierTrunc N f z =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, circleFourierCoeff f k * z ^ k := by rfl

/-- Predicate that `f : ℂ → ℂ` agrees on `ℂ \ {0}` with a Laurent polynomial of degree `≤ M`. -/
def IsLaurentPolyOfDegLe (M : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ a : ℤ → ℂ, ∀ z : ℂ, z ≠ 0 → f z = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * z ^ k

@[simp, grind =] theorem isLaurentPolyOfDegLe_iff (M : ℕ) (f : ℂ → ℂ) :
    IsLaurentPolyOfDegLe M f ↔
      ∃ a : ℤ → ℂ, ∀ z : ℂ, z ≠ 0 → f z = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * z ^ k := by rfl

private lemma fourier_two_pi_coe_eq_exp_I (k : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * θ) := by
  rw [AddCircle.fourier_coe_apply]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]

private lemma fourier_two_pi_neg_coe_eq_exp_neg_I (k : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := 2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * (k : ℂ) * θ) := by
  rw [fourier_two_pi_coe_eq_exp_I]; congr 1; push_cast; ring

/-- Bridge between `circleFourierCoeff` and `fourierCoeff` on `AddCircle (2 * π)`. -/
theorem circleFourierCoeff_eq_fourierCoeff (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (k : ℤ) :
    circleFourierCoeff f k = AddCircle.fourierCoeff (circleToAddCircle f hf) k := by
  rw [circleFourierCoeff_def, AddCircle.fourierCoeff_eq_intervalIntegral _ k 0, zero_add, one_div,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [circleToAddCircle_coe, fourier_two_pi_neg_coe_eq_exp_neg_I, smul_eq_mul, mul_comm]

/-- `circleFourierCoeff` of a `C¹` angular derivative satisfies `c_k(D_τ f) = I * k * c_k(f)`. -/
theorem circleFourierCoeff_angularDeriv {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (k : ℤ) :
    circleFourierCoeff (circleAngularDeriv f) k = Complex.I * (k : ℂ) * circleFourierCoeff f k := by
  have hcontD : Continuous (fun θ : ℝ ↦ circleAngularDeriv f (Complex.exp (Complex.I * θ))) :=
    (hf.continuous_deriv le_rfl).congr fun θ ↦ (circleAngularDeriv_exp_I f θ).symm
  rw [circleFourierCoeff_eq_fourierCoeff (circleAngularDeriv f) hcontD k,
    circleFourierCoeff_eq_fourierCoeff f hf.continuous k]
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ circleToAddCircle f hf.continuous (y : AddCircle (2 * Real.pi)))
      (circleToAddCircle (circleAngularDeriv f) hcontD (x : AddCircle (2 * Real.pi))) x :=
    fun x ↦ by
      simp only [circleToAddCircle_coe, circleAngularDeriv_exp_I]
      exact (hf.differentiable one_ne_zero x).hasDerivAt
  have hfc := TauCeti.fourierCoeff_of_hasDerivAt hderiv
    (circleToAddCircle (circleAngularDeriv f) hcontD).continuous k
  rw [hfc, smul_eq_mul]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]

/-- Commutation `D_τ (ℱ_N[f]) z = ℱ_N[D_τ f] z` for `z ≠ 0` when `f` is `C¹` on `𝕋`. -/
theorem circleAngularDeriv_laurentFourierTrunc (N : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) {z : ℂ} (hz : z ≠ 0) :
    circleAngularDeriv (laurentFourierTrunc N f) z =
      laurentFourierTrunc N (circleAngularDeriv f) z := by
  have hderiv : HasDerivAt (laurentFourierTrunc N f)
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, circleFourierCoeff f k * ((k : ℂ) * z ^ (k - 1))) z :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_zpow k z (Or.inl hz)).const_mul _
  rw [circleAngularDeriv_of_hasDerivAt hderiv, laurentFourierTrunc_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [circleFourierCoeff_angularDeriv hf k,
    show Complex.I * z * (circleFourierCoeff f k * ((k : ℂ) * z ^ (k - 1))) =
      Complex.I * (k : ℂ) * circleFourierCoeff f k * (z * z ^ (k - 1)) by ring,
    ← zpow_one_add₀ hz, show (1 : ℤ) + (k - 1) = k by ring]

/-- Iterated commutation `D_τ^[s] (ℱ_N[f]) z = ℱ_N[D_τ^[s] f] z` for `z ≠ 0` and `s ≤ κ`. -/
theorem circleAngularDeriv_iterate_laurentFourierTrunc (N : ℕ) {κ s : ℕ} {f : ℂ → ℂ}
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (hs : s ≤ κ)
    {z : ℂ} (hz : z ≠ 0) :
    (circleAngularDeriv^[s] (laurentFourierTrunc N f)) z =
      laurentFourierTrunc N (circleAngularDeriv^[s] f) z := by
  induction s generalizing f κ with
  | zero => simp
  | succ m ih =>
    have h1 : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
      hf.of_le (by exact_mod_cast (show 1 ≤ κ by omega))
    have hiter_eq : ∀ (r : ℕ) (u v : ℂ → ℂ), (∀ w ≠ 0, u w = v w) →
        ∀ w ≠ 0, (circleAngularDeriv^[r] u) w = (circleAngularDeriv^[r] v) w := by
      intro r; induction r with
      | zero => intro _ _ huv w hw; exact huv w hw
      | succ t iht =>
        intro u v huv w hw
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          circleAngularDeriv_apply, circleAngularDeriv_apply]
        congr 1; ext θ; exact iht u v huv _ (mul_ne_zero hw (Complex.exp_ne_zero _))
    rw [Function.iterate_succ_apply,
      hiter_eq m _ _ (fun w hw ↦ circleAngularDeriv_laurentFourierTrunc N h1 hw) z hz]
    cases κ with
    | zero => omega
    | succ κ' =>
      have hcd' : ContDiff ℝ κ'
          (fun θ : ℝ ↦ circleAngularDeriv f (Complex.exp (Complex.I * θ))) := by
        rw [show (fun θ : ℝ ↦ circleAngularDeriv f (Complex.exp (Complex.I * θ))) =
            deriv (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) from
          funext (circleAngularDeriv_exp_I f)]
        exact (contDiff_succ_iff_deriv.mp hf).2.2
      rw [Function.iterate_succ_apply]; exact ih hcd' (by omega)

/-- Identification of `laurentFourierTrunc N f (exp (I * θ))` with `AddCircle.circlePartialSum`
on `AddCircle (2 * π)`. -/
theorem laurentFourierTrunc_eq_circlePartialSum (N : ℕ) (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) (θ : ℝ) :
    laurentFourierTrunc N f (Complex.exp (Complex.I * θ)) =
      AddCircle.circlePartialSum (T := 2 * Real.pi) N (circleToAddCircle f hf)
        (θ : AddCircle (2 * Real.pi)) := by
  rw [laurentFourierTrunc_apply, AddCircle.circlePartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [circleFourierCoeff_eq_fourierCoeff f hf k, fourier_two_pi_coe_eq_exp_I, smul_eq_mul,
    ← Complex.exp_intCast_mul, mul_comm]; congr 2; ring

/-- Orthogonality of `z ↦ z ^ m` for `circleFourierCoeff`. -/
theorem circleFourierCoeff_zpow (m k : ℤ) :
    circleFourierCoeff (fun z : ℂ ↦ z ^ m) k = if k = m then 1 else 0 := by
  rw [circleFourierCoeff_def, intervalIntegral.integral_congr (fun θ _ ↦ show
      (Complex.exp (Complex.I * θ)) ^ m * Complex.exp (-Complex.I * (k : ℂ) * θ) =
        Complex.exp (((m - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) by
      rw [← Complex.exp_intCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring),
    FourierSeries.integral_exp_I_mul_int (m - k)]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hkm : k = m
  · subst hkm; rw [sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inv_mul_cancel₀ hpi]
  · simp [hkm, sub_ne_zero.mpr (Ne.symm hkm)]

/-- Every Laurent polynomial of degree `≤ M` is continuous along the unit circle. -/
theorem IsLaurentPolyOfDegLe.continuous_exp_I {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) :
    Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) := by
  obtain ⟨a, ha⟩ := hf
  have heq : (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * Complex.exp ((k : ℂ) * (Complex.I * θ)) := by
    ext θ; rw [ha _ (Complex.exp_ne_zero _)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.exp_intCast_mul]
  rw [heq]; fun_prop

private lemma circleToAddCircle_eq_sum_fourier {M : ℕ} {f : ℂ → ℂ} {a : ℤ → ℂ}
    (ha : ∀ z : ℂ, z ≠ 0 → f z = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * z ^ k)
    (hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    circleToAddCircle f hcont =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k • AddCircle.fourier (T := 2 * Real.pi) k := by
  ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change circleToAddCircle f hcont (θ : AddCircle (2 * Real.pi)) =
    (∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k • AddCircle.fourier (T := 2 * Real.pi) k)
      (θ : AddCircle (2 * Real.pi))
  rw [circleToAddCircle_coe, ha _ (Complex.exp_ne_zero _), FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, smul_eq_mul, fourier_two_pi_coe_eq_exp_I, ← Complex.exp_intCast_mul]
    congr 2; ring

/-- The `AddCircle (2 * π)` lift of a Laurent polynomial of degree `≤ M` belongs to
`AddCircle.trigPolySubspace (2 * π) M`. -/
theorem IsLaurentPolyOfDegLe.circleToAddCircle_mem_trigPolySubspace {M : ℕ} {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f)
    (hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    circleToAddCircle f hcont ∈ AddCircle.trigPolySubspace (2 * Real.pi) M := by
  obtain ⟨a, ha⟩ := hf; rw [circleToAddCircle_eq_sum_fourier ha hcont]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (AddCircle.fourier_mem_trigPolySubspace (abs_le.mpr (Finset.mem_Icc.mp hk)))

/-- The `N`-th symmetric Fourier partial sum reproduces every trigonometric polynomial of degree
`≤ N` on `AddCircle (2 * π)`. -/
theorem circlePartialSum_eq_self_of_mem_trigPolySubspace {N : ℕ}
    {P : C(AddCircle (2 * Real.pi), ℂ)} (hP : P ∈ AddCircle.trigPolySubspace (2 * Real.pi) N)
    (x : AddCircle (2 * Real.pi)) :
    AddCircle.circlePartialSum (T := 2 * Real.pi) N P x = P x := by
  have hrepr := congrArg (fun Q : AddCircle.trigPolySubspace (2 * Real.pi) N ↦
    (Q : C(AddCircle (2 * Real.pi), ℂ)) x) ((AddCircle.trigPolyBasis (T := 2 * Real.pi) N).sum_repr
      ⟨P, hP⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    AddCircle.coe_trigPolyBasis, AddCircle.trigPolyBasis_repr_apply] at hrepr
  rw [AddCircle.circlePartialSum_apply, ← hrepr,
    Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
      (fun k ↦ AddCircle.fourierCoeff (⇑P) k * AddCircle.fourier (T := 2 * Real.pi) k x)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]

/-- `laurentFourierTrunc N` reproduces any Laurent polynomial of degree `≤ N` on `ℂ \ {0}`. -/
theorem laurentFourierTrunc_eq_id_of_laurentPoly {M N : ℕ} (hMN : M ≤ N) {f : ℂ → ℂ}
    (hf : IsLaurentPolyOfDegLe M f) {z : ℂ} (hz : z ≠ 0) :
    laurentFourierTrunc N f z = f z := by
  have hcont := hf.continuous_exp_I
  obtain ⟨a, ha⟩ := hf
  have hfc (k : ℤ) : circleFourierCoeff f k =
      if k ∈ Finset.Icc (-(M : ℤ)) M then a k else 0 := by
    have hfc_sum : ∀ (S : Finset ℤ) (g : ℤ → C(AddCircle (2 * Real.pi), ℂ)),
        AddCircle.fourierCoeff (∑ m ∈ S, g m : C(AddCircle (2 * Real.pi), ℂ)) k =
          ∑ m ∈ S, AddCircle.fourierCoeff (g m) k := by
      intro S g; induction S using Finset.cons_induction with
      | empty => simp [AddCircle.fourierCoeff]
      | cons b s hbs ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        simpa only [Pi.add_apply, FunLike.coe_add, ih] using congr_fun (AddCircle.fourierCoeff_add
          ((g b).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((∑ m ∈ s, g m : C(AddCircle (2 * Real.pi), ℂ)).continuous.integrable_of_hasCompactSupport
            (.of_compactSpace _))) k
    rw [circleFourierCoeff_eq_fourierCoeff f hcont k, circleToAddCircle_eq_sum_fourier ha hcont,
      hfc_sum]
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (Finset.sum_ite_eq' _ _ _)
    change AddCircle.fourierCoeff (a m • (⇑(AddCircle.fourier (T := 2 * Real.pi) m))) k = _
    rw [AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier, Pi.single_apply,
      smul_eq_mul]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(N : ℤ)) N := fun k hk ↦
    Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega)
  rw [laurentFourierTrunc_apply, ha z hz, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [hfc k, hk]
  · intro k _ hkM; simp [hfc k, hkM]


end Fourier
