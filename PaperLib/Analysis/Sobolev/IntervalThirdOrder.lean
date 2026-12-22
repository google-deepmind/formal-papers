module

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Third-Order One-Dimensional Interval Sobolev Calculus

This module develops the third-order Hilbert Sobolev calculus on bounded open intervals `(a, b)`
(`a < b`) in `IntervalH3 a b = TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 3`, using the upstream
directional weak derivative operators `TauCeti.Wkp.lineDerivL`, `TauCeti.Wkp.iteratedLineDerivL`,
and `TauCeti.Wkp.iteratedLineDerivZeroL`:

1. **Exact 1D top-seminorm identification**: in one dimension,
   `‖Wkp.iteratedGradient 2 u‖ = ‖Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u‖`.
2. **Continuous representatives up to second order**: continuous linear maps
   `valRepH3L`, `derivRepH3L`, `secondDerivRepH3L : H³(a, b) →L[ℝ] C([a, b], ℝ)` agreeing almost
   everywhere on `(a, b)` with `u`, `u'`, and `u''`, together with boundary vanishing of
   `valRepH3L` on `H³(a, b) ∩ H¹₀(a, b)`.
3. **Threefold integration by parts, Morawetz identity, and graph-norm control**: general and
   self-pairing threefold integration by parts, the affine-weight Morawetz multiplier identity on
   `H³(a, b) ∩ H¹₀(a, b)`, and Ehrling control of the `H³(a, b)` norm by
   `‖u‖_{L²} + ‖u'''‖_{L²}`.
4. **Rosier four-boundary-condition spectral vanishing theorem**: if `(u, v) ∈ H³(a, b)²` is a
   complex eigenpair of `c ∂ₓ³` (`c ≠ 0`) with `u, v ∈ H¹₀(a, b)` and
   `u'(a) = u'(b) = v'(a) = v'(b) = 0`, then `u = 0` and `v = 0`.

## Main declarations

* `IntervalSobolev.IntervalH3`: third-order Sobolev space `W^{3,2}(a, b)`.
* `IntervalSobolev.norm_iteratedGradient_two_eq_norm_iteratedLineDerivZeroL`: exact 1D norm
  identification for the third weak derivative.
* `IntervalSobolev.valRepH3L`, `IntervalSobolev.derivRepH3L`,
  `IntervalSobolev.secondDerivRepH3L`: continuous boundary-trace representatives on `[a, b]`.
* `IntervalSobolev.setIntegral_iteratedLineDerivZeroL_mul_value`,
  `IntervalSobolev.setIntegral_iteratedLineDerivZeroL_mul_value_self_of_mem_w1p0`: threefold
  integration by parts on `H³(a, b)`.
* `IntervalSobolev.setIntegral_affine_mul_value_mul_iteratedLineDerivZeroL_of_mem_w1p0`:
  affine-weighted Morawetz identity on `H³(a, b) ∩ H¹₀(a, b)`.
* `IntervalSobolev.exists_norm_intervalH3_le_add_norm_iteratedLineDerivZeroL`: graph-norm bound by
  `‖u‖_{L²} + ‖u'''‖_{L²}`.
* `IntervalSobolev.eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc`: Rosier four-boundary
  condition complex-eigenpair vanishing theorem.

## References

* Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz, *Feedback boundary stabilization for the
  Hirota-Satsuma system with time-delay*, arXiv:2408.15705 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Gradient InnerProductSpace Interval Real Topology
open TauCeti

namespace IntervalSobolev

/-! ### Third-Order 1D Sobolev Space `IntervalH3` and Boundary-Trace Representatives -/

section ThirdOrderOperators

/-- The third-order Hilbert Sobolev space `H³(a, b) = W^{3,2}(a, b)` on the open interval
`(a, b) ⊂ ℝ`. -/
abbrev IntervalH3 (a b : ℝ) : Type :=
  Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 3

section ThirdOrderAPI

variable {a b : ℝ}

local instance instIsFiniteMeasureIooIntervalThirdOrder :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma innerSL_one_eq_id : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [RCLike.inner_apply]

private lemma lineDerivL_one_zero_eq_gradient (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 1) :
    Wkp.lineDerivL (1 : ℝ) 0 w = W1p.gradient w := by
  rw [Wkp.lineDerivL_zero_apply, innerSL_one_eq_id, ContinuousLinearMap.id_compLp,
    Wkp.iteratedGradient_zero]

private lemma value_lineDerivL_one (k : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)) :
    Wkp.value k (Wkp.lineDerivL (1 : ℝ) k u) = W1p.gradient (Wkp.firstOrder k u) := by
  rw [Wkp.value_lineDerivL, innerSL_one_eq_id, ContinuousLinearMap.id_compLp]

private lemma iteratedLineDerivL_one_two_apply (u : IntervalH3 a b) :
    Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u =
      Wkp.lineDerivL (1 : ℝ) 1 (Wkp.lineDerivL (1 : ℝ) 2 u) := by
  rw [Wkp.iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply, Wkp.iteratedLineDerivL_one]
  rfl

private lemma value_iteratedLineDerivL_one_two (u : IntervalH3 a b) :
    W1p.value (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u) =
      W1p.gradient (Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) := by
  rw [iteratedLineDerivL_one_two_apply, ← Wkp.value_one, value_lineDerivL_one 1]

private lemma gradient_iteratedLineDerivL_one_two (u : IntervalH3 a b) :
    W1p.gradient (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u) =
      Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u := by
  symm
  rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
    Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
    Wkp.iteratedLineDerivZeroL_one]
  change Wkp.lineDerivL (1 : ℝ) 0 (Wkp.lineDerivL (1 : ℝ) 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) = _
  rw [← iteratedLineDerivL_one_two_apply, lineDerivL_one_zero_eq_gradient]

private lemma norm_iteratedGradient_eq_norm_iteratedLineDerivZeroL (j : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (j + 1)) :
    ‖Wkp.iteratedGradient j u‖ =
      ‖Wkp.iteratedLineDerivZeroL (j + 1) (fun _ ↦ (1 : ℝ)) u‖ := by
  let e : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  have hle := Wkp.norm_iteratedGradient_le_sum_norm_iteratedLineDerivZeroL j e u
  have hge := Wkp.sum_norm_iteratedLineDerivZeroL_le j e u
  have hsum :
      ∑ r : Fin (j + 1) → Unit, ‖Wkp.iteratedLineDerivZeroL (j + 1) (e ∘ r) u‖ =
        ‖Wkp.iteratedLineDerivZeroL (j + 1) (fun _ ↦ (1 : ℝ)) u‖ := by
    rw [Fintype.sum_unique]
    have heq : (⇑e ∘ (default : Fin (j + 1) → Unit)) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ OrthonormalBasis.singleton_apply (ι := Unit) (𝕜 := ℝ) ()
    rw [heq]
  rw [hsum] at hle hge
  simp only [Fintype.card_unique, Nat.cast_one, one_pow, one_mul] at hge
  exact le_antisymm hle hge

/-- In 1D, the operator norm `‖Wkp.iteratedGradient 2 u‖` equals
`‖Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u‖`. -/
theorem norm_iteratedGradient_two_eq_norm_iteratedLineDerivZeroL (u : IntervalH3 a b) :
    ‖Wkp.iteratedGradient 2 u‖ = ‖Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u‖ :=
  norm_iteratedGradient_eq_norm_iteratedLineDerivZeroL 2 u

/-- On `IntervalH3 a b`, `Wkp.firstOrder 2 u` coincides with
`Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u)`. -/
theorem firstOrder_two_eq_lowerOrder (u : IntervalH3 a b) :
    Wkp.firstOrder 2 u = Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u) := by
  rw [Wkp.firstOrder_succ, Wkp.firstOrder_one]

/-- **Continuous value representative `H³(a, b) →L[ℝ] C([a, b], ℝ)`.** -/
def valRepH3L (hab : a < b) : IntervalH3 a b →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).comp (Wkp.firstOrderL 2)

/-- **Continuous first-derivative representative `H³(a, b) →L[ℝ] C([a, b], ℝ)`.** -/
def derivRepH3L (hab : a < b) : IntervalH3 a b →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).comp
    ((Wkp.firstOrderL 1).comp (Wkp.lineDerivL (1 : ℝ) 2))

/-- **Continuous second-derivative representative `H³(a, b) →L[ℝ] C([a, b], ℝ)`.** -/
def secondDerivRepH3L (hab : a < b) : IntervalH3 a b →L[ℝ] C(Icc a b, ℝ) :=
  (W1p.intervalRepresentativeL (p := 2) hab).comp
    (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)))

/-- Definitional formula for `valRepH3L`. -/
theorem valRepH3L_def (hab : a < b) (u : IntervalH3 a b) :
    valRepH3L hab u = W1p.intervalRepresentativeL hab (Wkp.firstOrder 2 u) := by
  dsimp only [valRepH3L]
  rw [ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply]

/-- Definitional formula for `derivRepH3L`. -/
theorem derivRepH3L_def (hab : a < b) (u : IntervalH3 a b) :
    derivRepH3L hab u =
      W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) := by
  dsimp only [derivRepH3L]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply]

/-- Definitional formula for `secondDerivRepH3L`. -/
theorem secondDerivRepH3L_def (hab : a < b) (u : IntervalH3 a b) :
    secondDerivRepH3L hab u =
      W1p.intervalRepresentativeL hab (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u) := (rfl)

/-- `valRepH3L hab u` agrees almost everywhere on `(a, b)` with `Wkp.value 3 u`. -/
theorem value_ae_eq_valRepH3L (hab : a < b) (u : IntervalH3 a b) :
    (Wkp.value 3 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ valRepH3L hab u (projIcc a b hab.le t) := by
  rw [← Wkp.value_firstOrder 2 u]
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.firstOrder 2 u)] with t ht
  rw [ht, valRepH3L_def]

/-- `derivRepH3L hab u` agrees almost everywhere on `(a, b)` with
`W1p.gradient (Wkp.firstOrder 2 u)`. -/
theorem gradient_firstOrder_ae_eq_derivRepH3L (hab : a < b) (u : IntervalH3 a b) :
    (W1p.gradient (Wkp.firstOrder 2 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ derivRepH3L hab u (projIcc a b hab.le t) := by
  have hval : W1p.value (Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) =
      W1p.gradient (Wkp.firstOrder 2 u) := by
    rw [Wkp.value_firstOrder 1, value_lineDerivL_one 2]
  rw [← hval]
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
    (Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u))] with t ht
  rw [ht, derivRepH3L_def]

/-- `secondDerivRepH3L hab u` agrees almost everywhere on `(a, b)` with
`W1p.value (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u)`. -/
theorem value_iteratedLineDerivL_ae_eq_secondDerivRepH3L (hab : a < b) (u : IntervalH3 a b) :
    (W1p.value (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioo a b)] fun t ↦ secondDerivRepH3L hab u (projIcc a b hab.le t) :=
  W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u)

/-- Left-endpoint trace vanishing of `valRepH3L` for `u ∈ H³(a, b)` with
`Wkp.firstOrder 2 u ∈ w1p0Submodule`. -/
theorem valRepH3L_left_of_mem_w1p0 (hab : a < b) {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    valRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  rw [valRepH3L_def]
  exact intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu

/-- Right-endpoint trace vanishing of `valRepH3L` for `u ∈ H³(a, b)` with
`Wkp.firstOrder 2 u ∈ w1p0Submodule`. -/
theorem valRepH3L_right_of_mem_w1p0 (hab : a < b) {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    valRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  rw [valRepH3L_def]
  exact intervalRepresentativeL_right_of_mem_w1p0Submodule hab hu

/-! ### Threefold Integration by Parts, Morawetz Identity, and Graph-Norm Bound -/

/-- **General threefold integration by parts on `IntervalH3 a b`.**
For `a < b` and `u, v ∈ IntervalH3 a b`,
`∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x * Wkp.value 3 v x =
  [u''(x) v(x) - u'(x) v'(x) + u(x) v''(x)]_a^b -
  ∫ x in Ioo a b, Wkp.value 3 u x * Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) v x`. -/
theorem setIntegral_iteratedLineDerivZeroL_mul_value (hab : a < b) (u v : IntervalH3 a b) :
    ∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x * Wkp.value 3 v x =
      (secondDerivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          valRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          derivRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩ +
        valRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          secondDerivRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩) -
      (secondDerivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          valRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩ -
        derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          derivRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩ +
        valRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          secondDerivRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩) -
      ∫ x in Ioo a b, Wkp.value 3 u x *
        Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) v x := by
  let u₀ := Wkp.firstOrder 2 u
  let u₁ := Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)
  let u₂ := Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u
  let v₀ := Wkp.firstOrder 2 v
  let v₁ := Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 v)
  let v₂ := Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) v
  have hibp1 := setIntegral_value_mul_gradient_add_gradient_mul_value hab u₂ v₀
  have hibp2 := setIntegral_value_mul_gradient_add_gradient_mul_value hab u₁ v₁
  have hibp3 := setIntegral_value_mul_gradient_add_gradient_mul_value hab u₀ v₂
  have h1R : ∫ x in Ioo a b, W1p.gradient u₂ x * W1p.value v₀ x =
      ∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x * Wkp.value 3 v x := by
    dsimp only [v₀, u₂]
    rw [Wkp.value_firstOrder, gradient_iteratedLineDerivL_one_two]
  have h1L : ∫ x in Ioo a b, W1p.value u₂ x * W1p.gradient v₀ x =
      ∫ x in Ioo a b, W1p.gradient u₁ x * W1p.value v₁ x := by
    dsimp only [v₀, u₂, u₁, v₁]
    rw [value_iteratedLineDerivL_one_two, Wkp.value_firstOrder 1, value_lineDerivL_one 2]
  have h2L : ∫ x in Ioo a b, W1p.value u₁ x * W1p.gradient v₁ x =
      ∫ x in Ioo a b, W1p.gradient u₀ x * W1p.value v₂ x := by
    dsimp only [u₁, v₁, u₀, v₂]
    rw [Wkp.value_firstOrder 1, value_lineDerivL_one 2, value_iteratedLineDerivL_one_two]
  have h3L : ∫ x in Ioo a b, W1p.value u₀ x * W1p.gradient v₂ x =
      ∫ x in Ioo a b, Wkp.value 3 u x *
        Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) v x := by
    dsimp only [u₀, v₂]
    rw [Wkp.value_firstOrder, gradient_iteratedLineDerivL_one_two]
  rw [h1L, h1R] at hibp1
  rw [h2L] at hibp2
  rw [h3L] at hibp3
  dsimp only [u₀, u₁, u₂, v₀, v₁, v₂] at hibp1 hibp2 hibp3
  rw [valRepH3L_def, valRepH3L_def, derivRepH3L_def, derivRepH3L_def,
    secondDerivRepH3L_def, secondDerivRepH3L_def]
  linarith [hibp1, hibp2, hibp3]

/-- **Self-pairing threefold integration by parts on `H³(a, b) ∩ H¹₀(a, b)`.**
For `a < b` and `u ∈ IntervalH3 a b` with `Wkp.firstOrder 2 u ∈ w1p0Submodule`,
`∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x * Wkp.value 3 u x =
  -(1 / 2) * (u'(b) ^ 2 - u'(a) ^ 2)`. -/
theorem setIntegral_iteratedLineDerivZeroL_mul_value_self_of_mem_w1p0 (hab : a < b)
    {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x * Wkp.value 3 u x =
      -(1 / 2 : ℝ) *
        ((derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
          (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) := by
  have h := setIntegral_iteratedLineDerivZeroL_mul_value hab u u
  have hcomm :
      ∫ x in Ioo a b, Wkp.value 3 u x * Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x =
        ∫ x in Ioo a b, Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x * Wkp.value 3 u x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [valRepH3L_left_of_mem_w1p0 hab hu, valRepH3L_right_of_mem_w1p0 hab hu, hcomm] at h
  linarith [h, sq (derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩),
    sq (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩)]

/-- **Affine-weight Morawetz identity on `H³(a, b) ∩ H¹₀(a, b)`.**
For `a < b`, `c₀ c₁ : ℝ`, and `u ∈ IntervalH3 a b` with `Wkp.firstOrder 2 u ∈ w1p0Submodule`,
`∫ x in Ioo a b, (c₀ + c₁ * x) * Wkp.value 3 u x *
    Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x =
  -(1 / 2) * ((c₀ + c₁ * b) * u'(b) ^ 2 - (c₀ + c₁ * a) * u'(a) ^ 2) +
  (3 / 2) * c₁ * ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2`. -/
theorem setIntegral_affine_mul_value_mul_iteratedLineDerivZeroL_of_mem_w1p0 (hab : a < b)
    (c₀ c₁ : ℝ) {u : IntervalH3 a b}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b,
        (c₀ + c₁ * x) * Wkp.value 3 u x * Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u x =
      -(1 / 2 : ℝ) *
          ((c₀ + c₁ * b) * (derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
            (c₀ + c₁ * a) * (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) +
        (3 / 2 : ℝ) * c₁ * ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2 := by
  let u₁ := Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)
  let u₂ := Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u
  let u₃ := Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u
  set w₀ : ℝ → ℝ := fun t ↦ valRepH3L hab u (projIcc a b hab.le t)
  set w₁ : ℝ → ℝ := fun t ↦ derivRepH3L hab u (projIcc a b hab.le t)
  set w₂ : ℝ → ℝ := fun t ↦ secondDerivRepH3L hab u (projIcc a b hab.le t)
  have hw₀_eq : w₀ = fun t ↦
      W1p.intervalRepresentativeL hab (Wkp.firstOrder 2 u) (projIcc a b hab.le t) := by
    funext t
    rw [show w₀ t = valRepH3L hab u (projIcc a b hab.le t) from rfl, valRepH3L_def]
  have hw₁_eq : w₁ = fun t ↦ W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le t) := by
    funext t
    rw [show w₁ t = derivRepH3L hab u (projIcc a b hab.le t) from rfl, derivRepH3L_def]
  have hw₀_ac : AbsolutelyContinuousOnInterval w₀ a b := by
    rw [hw₀_eq]
    exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab (Wkp.firstOrder 2 u)
  have hw₁_ac : AbsolutelyContinuousOnInterval w₁ a b := by
    rw [hw₁_eq]
    exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u₁
  have hw₂_ac : AbsolutelyContinuousOnInterval w₂ a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u₂
  have hw₀_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w₀ (w₁ t) t := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.firstOrder 2 u),
      (ae_restrict_iff' measurableSet_Ioo).1 (gradient_firstOrder_ae_eq_derivRepH3L hab u),
      volume.ae_ne b] with t ht h1 hne hmem
    have htIoo : t ∈ Ioo a b := by
      rw [uIoc_of_le hab.le] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hw₀_eq, show w₁ t = derivRepH3L hab u (projIcc a b hab.le t) from rfl, ← h1 htIoo]
    exact ht hmem
  have hw₁_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w₁ (w₂ t) t := by
    have h2ae : (W1p.gradient u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w₂ := by
      dsimp only [u₁]
      rw [← value_iteratedLineDerivL_one_two]
      exact value_iteratedLineDerivL_ae_eq_secondDerivRepH3L hab u
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab u₁,
      (ae_restrict_iff' measurableSet_Ioo).1 h2ae, volume.ae_ne b] with t ht h2 hne hmem
    have htIoo : t ∈ Ioo a b := by
      rw [uIoc_of_le hab.le] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hw₁_eq, ← h2 htIoo]
    exact ht hmem
  have hw₂_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w₂ (u₃ t) t := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab u₂] with t ht hmem
    dsimp only [u₃, u₂] at ht ⊢
    rw [← gradient_iteratedLineDerivL_one_two]
    exact ht hmem
  let Φ : ℝ → ℝ := fun t ↦
    (c₀ + c₁ * t) * w₀ t * w₂ t - (1 / 2 : ℝ) * (c₀ + c₁ * t) * w₁ t ^ 2 - c₁ * w₀ t * w₁ t
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a b := by
    let P : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
      (c₀ + c₁ * p.1.1) * p.1.2 * p.2.2 - (1 / 2 : ℝ) * (c₀ + c₁ * p.1.1) * p.2.1 ^ 2 -
        c₁ * p.1.2 * p.2.1
    have hP : ContDiff ℝ 1 P := by
      dsimp only [P]
      fun_prop
    have hid_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) a b :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((hid_ac.prodMk hw₀_ac).prodMk (hw₁_ac.prodMk hw₂_ac)).comp_of_contDiffAt
      (φ := P) fun _ _ ↦ hP.contDiffAt
  have hΦ_der : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt Φ ((c₀ + c₁ * t) * w₀ t * u₃ t - (3 / 2 : ℝ) * c₁ * w₁ t ^ 2) t := by
    filter_upwards [hw₀_der, hw₁_der, hw₂_der] with t h0 h1 h2 hmem
    have haff : HasDerivAt (fun s ↦ c₀ + c₁ * s) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have hd1 : HasDerivAt (fun s ↦ (c₀ + c₁ * s) * w₀ s * w₂ s)
        ((c₁ * w₀ t + (c₀ + c₁ * t) * w₁ t) * w₂ t + (c₀ + c₁ * t) * w₀ t * u₃ t) t :=
      (haff.mul (h0 hmem)).mul (h2 hmem)
    have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (c₀ + c₁ * s) * w₁ s ^ 2)
        ((1 / 2 : ℝ) * c₁ * w₁ t ^ 2 + (1 / 2 : ℝ) * (c₀ + c₁ * t) * (2 * w₁ t * w₂ t)) t := by
      have hsq : HasDerivAt (fun s ↦ w₁ s ^ 2) (2 * w₁ t * w₂ t) t := by
        convert (h1 hmem).pow 2 using 1
        push_cast
        ring
      exact (haff.const_mul (1 / 2 : ℝ)).mul hsq
    have hd3 : HasDerivAt (fun s ↦ c₁ * w₀ s * w₁ s)
        (c₁ * w₁ t * w₁ t + c₁ * w₀ t * w₂ t) t :=
      ((h0 hmem).const_mul c₁).mul (h1 hmem)
    convert (hd1.sub hd2).sub hd3 using 1
    ring
  have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_der
  have hw₀a : w₀ a = 0 := by
    simp only [w₀, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    exact valRepH3L_left_of_mem_w1p0 hab hu
  have hw₀b : w₀ b = 0 := by
    simp only [w₀, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
    exact valRepH3L_right_of_mem_w1p0 hab hu
  have hw₁a : w₁ a = derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
    simp only [w₁, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
  have hw₁b : w₁ b = derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
    simp only [w₁, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
  have hΦ_eval : Φ b - Φ a =
      -(1 / 2 : ℝ) *
        ((c₀ + c₁ * b) * (derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
          (c₀ + c₁ * a) * (derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) := by
    dsimp only [Φ]
    rw [hw₀a, hw₀b, hw₁a, hw₁b]
    ring
  rw [hΦ_eval] at hftc
  have hw₀_cont : Continuous w₀ := (valRepH3L hab u).continuous.comp continuous_projIcc
  have hw₁_cont : Continuous w₁ := (derivRepH3L hab u).continuous.comp continuous_projIcc
  have hint1 : IntervalIntegrable (fun t ↦ (c₀ + c₁ * t) * w₀ t * u₃ t) volume a b := by
    have h3 : IntervalIntegrable u₃ volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp u₃).integrable (by simp only [one_le_two]))
    have hc : Continuous (fun t ↦ (c₀ + c₁ * t) * w₀ t) := by fun_prop
    exact h3.continuousOn_mul hc.continuousOn
  have hint2 : IntervalIntegrable (fun t ↦ (3 / 2 : ℝ) * c₁ * w₁ t ^ 2) volume a b :=
    (continuous_const.mul (hw₁_cont.pow 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hI1 : ∫ t in a..b, (c₀ + c₁ * t) * w₀ t * u₃ t =
      ∫ x in Ioo a b, (c₀ + c₁ * x) * Wkp.value 3 u x * u₃ x := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_valRepH3L hab u] with t ht
    rw [ht]
  have hI2 : ∫ t in a..b, (3 / 2 : ℝ) * c₁ * w₁ t ^ 2 =
      (3 / 2 : ℝ) * c₁ * ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2 := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gradient_firstOrder_ae_eq_derivRepH3L hab u] with t ht
    rw [ht]
  rw [hI1, hI2] at hftc
  linarith [hftc]

/-- **Graph-norm control of `IntervalH3 a b` by `‖u‖_{L²} + ‖u'''‖_{L²}`.**
For `a < b`, there exists `C > 0` such that every `u ∈ IntervalH3 a b` (without any boundary
condition) satisfies
`‖u‖ ≤ C * (‖Wkp.value 3 u‖ + ‖Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u‖)`. -/
theorem exists_norm_intervalH3_le_add_norm_iteratedLineDerivZeroL (hab : a < b) :
    ∃ C > 0, ∀ u : IntervalH3 a b,
      ‖u‖ ≤ C * (‖Wkp.value 3 u‖ + ‖Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u‖) := by
  obtain ⟨C₁, hC₁, hb₁⟩ :=
    Wkp.exists_norm_lowerOrder_le_interval (a := a) (b := b) (p := 2) (by simp) hab
      (η := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨C₂, hC₂, hb₂⟩ :=
    Wkp.exists_norm_lowerOrder_le_interval (a := a) (b := b) (p := 2) (by simp) hab
      (η := 1 / (8 * (C₁ + 1))) (by positivity)
  refine ⟨4 * ((C₁ + 1) * C₂ + 2), by positivity, fun u ↦ ?_⟩
  let u₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := Wkp.lowerOrder 2 u
  let u' : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := Wkp.lineDerivL (1 : ℝ) 2 u
  let u₃ := Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u
  have h_u_le : ‖u‖ ≤ ‖u₂‖ + ‖u₃‖ := by
    rw [show ‖u₃‖ = ‖Wkp.iteratedGradient 2 u‖ from
      (norm_iteratedGradient_two_eq_norm_iteratedLineDerivZeroL u).symm]
    exact Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 2 u
  have h_u₂_le : ‖u₂‖ ≤ ‖Wkp.lowerOrder 1 u₂‖ + ‖Wkp.iteratedGradient 1 u₂‖ :=
    Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u₂
  have h_ig1 : ‖Wkp.iteratedGradient 1 u₂‖ ≤ ‖Wkp.lowerOrder 1 u'‖ := by
    rw [norm_iteratedGradient_eq_norm_iteratedLineDerivZeroL 1 u₂]
    have h2 : Wkp.iteratedLineDerivZeroL 2 (fun _ ↦ (1 : ℝ)) u₂ =
        W1p.gradient (Wkp.lowerOrder 1 u') := by
      rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Wkp.iteratedLineDerivZeroL_one]
      change Wkp.lineDerivL (1 : ℝ) 0 (Wkp.lineDerivL (1 : ℝ) 1 u₂) = _
      rw [lineDerivL_one_zero_eq_gradient]
      dsimp only [u', u₂]
      rw [Wkp.lowerOrder_lineDerivL]
    rw [h2]
    exact W1p.norm_gradient_le _
  have h_u'_le : ‖u'‖ ≤ ‖Wkp.lowerOrder 1 u'‖ + ‖u₃‖ := by
    have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u'
    have h2 : ‖Wkp.iteratedGradient 1 u'‖ = ‖u₃‖ := by
      rw [norm_iteratedGradient_eq_norm_iteratedLineDerivZeroL 1 u']
      dsimp only [u', u₃]
      symm
      rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply]
      rfl
    linarith
  have hehr1 : ‖Wkp.lowerOrder 1 u'‖ ≤ (1 / 4 : ℝ) * ‖u'‖ + C₁ * ‖Wkp.value 2 u'‖ := hb₁ u'
  have hval_u' : ‖Wkp.value 2 u'‖ ≤ ‖Wkp.lowerOrder 1 u₂‖ := by
    dsimp only [u', u₂]
    rw [value_lineDerivL_one 2, firstOrder_two_eq_lowerOrder]
    exact W1p.norm_gradient_le _
  have h_lo_u' : ‖Wkp.lowerOrder 1 u'‖ ≤
      (1 / 3 : ℝ) * ‖u₃‖ + (4 / 3 : ℝ) * C₁ * ‖Wkp.lowerOrder 1 u₂‖ := by
    have hc : C₁ * ‖Wkp.value 2 u'‖ ≤ C₁ * ‖Wkp.lowerOrder 1 u₂‖ :=
      mul_le_mul_of_nonneg_left hval_u' hC₁
    linarith [hehr1, h_u'_le]
  have hehr2 : ‖Wkp.lowerOrder 1 u₂‖ ≤
      (1 / (8 * (C₁ + 1))) * ‖u₂‖ + C₂ * ‖Wkp.value 3 u‖ := by
    have h := hb₂ u₂
    rwa [show Wkp.value 2 u₂ = Wkp.value 3 u from (Wkp.value_succ 2 u).symm] at h
  have hmul2 : 2 * (C₁ + 1) * ‖Wkp.lowerOrder 1 u₂‖ ≤
      (1 / 4 : ℝ) * ‖u₂‖ + 2 * (C₁ + 1) * C₂ * ‖Wkp.value 3 u‖ := by
    have hc : 0 < C₁ + 1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hehr2 (by positivity : 0 ≤ 2 * (C₁ + 1))
    have hid : 2 * (C₁ + 1) * ((1 / (8 * (C₁ + 1))) * ‖u₂‖ + C₂ * ‖Wkp.value 3 u‖) =
        (1 / 4 : ℝ) * ‖u₂‖ + 2 * (C₁ + 1) * C₂ * ‖Wkp.value 3 u‖ := by
      field_simp [hc.ne']
      ring
    linarith
  have h_coef_le : ‖Wkp.lowerOrder 1 u₂‖ + (4 / 3 : ℝ) * C₁ * ‖Wkp.lowerOrder 1 u₂‖ ≤
      2 * (C₁ + 1) * ‖Wkp.lowerOrder 1 u₂‖ := by
    have hnn := norm_nonneg (Wkp.lowerOrder 1 u₂)
    nlinarith [mul_nonneg hC₁ hnn]
  have h_u₂_closed : (3 / 4 : ℝ) * ‖u₂‖ ≤
      2 * (C₁ + 1) * C₂ * ‖Wkp.value 3 u‖ + (1 / 3 : ℝ) * ‖u₃‖ := by
    linarith [h_u₂_le, h_ig1, h_lo_u', hmul2, h_coef_le]
  nlinarith [h_u_le, h_u₂_closed, norm_nonneg (Wkp.value 3 u), norm_nonneg u₃,
    mul_nonneg (by positivity : (0 : ℝ) ≤ (C₁ + 1) * C₂) (norm_nonneg u₃)]

end ThirdOrderAPI

end ThirdOrderOperators

/-! ### Rosier Four-Boundary-Condition Complex-Eigenpair Vanishing Theorem -/

section RosierSpectralUniqueness

private lemma intervalH3_eq_zero_of_value_eq_zero {a b : ℝ} {u : IntervalH3 a b}
    (h : Wkp.value 3 u = 0) : u = 0 :=
  Wkp.ext 3 (by rw [h, ← Wkp.valueL_apply, map_zero])

private lemma setIntegral_iteratedLineDerivZeroL_mul_value_eq_sub {a b : ℝ}
    (hab : a < b) (c σ τ : ℝ) {u v : IntervalH3 a b}
    (hu0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hudb : derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (heq : c • Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u =
      σ • Wkp.value 3 u - τ • Wkp.value 3 v) :
    σ * ‖Wkp.value 3 u‖ ^ 2 -
      τ * ∫ x in Ioo a b, Wkp.value 3 v x * Wkp.value 3 u x = 0 := by
  let μΩ : Measure ℝ := volume.restrict (Ioo a b)
  let u₀ := Wkp.value 3 u
  let v₀ := Wkp.value 3 v
  let u₃ := Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u
  have hae : (fun x ↦ c * (u₃ x * u₀ x)) =ᵐ[μΩ]
      fun x ↦ σ * (u₀ x * u₀ x) - τ * (v₀ x * u₀ x) := by
    filter_upwards [Lp.coeFn_smul c u₃, Lp.coeFn_sub (σ • u₀) (τ • v₀),
      Lp.coeFn_smul σ u₀, Lp.coeFn_smul τ v₀] with x hc hsub hσ hτ
    have hpt : (c • u₃ : Lp ℝ 2 μΩ) x = (σ • u₀ - τ • v₀ : Lp ℝ 2 μΩ) x := by
      dsimp only [u₃, u₀, v₀]
      rw [heq]
    have hlin : c * u₃ x = σ * u₀ x - τ * v₀ x := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hc hsub hσ hτ
      linarith [hc, hpt, hsub, hσ, hτ]
    calc c * (u₃ x * u₀ x) = (c * u₃ x) * u₀ x := by ring
      _ = (σ * u₀ x - τ * v₀ x) * u₀ x := by rw [hlin]
      _ = σ * (u₀ x * u₀ x) - τ * (v₀ x * u₀ x) := by ring
  have hLHS : ∫ x in Ioo a b, c * (u₃ x * u₀ x) = 0 := by
    rw [MeasureTheory.integral_const_mul,
      setIntegral_iteratedLineDerivZeroL_mul_value_self_of_mem_w1p0 hab hu0, huda, hudb]
    ring
  have hu_int : Integrable (fun x ↦ u₀ x * u₀ x) μΩ :=
    (Lp.memLp u₀).integrable_mul (Lp.memLp u₀)
  have hvu_int : Integrable (fun x ↦ v₀ x * u₀ x) μΩ :=
    (Lp.memLp v₀).integrable_mul (Lp.memLp u₀)
  have hsq : ∫ x in Ioo a b, u₀ x * u₀ x = ‖u₀‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq u₀]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hRHS : ∫ x in Ioo a b, (σ * (u₀ x * u₀ x) - τ * (v₀ x * u₀ x)) =
      σ * ‖u₀‖ ^ 2 - τ * ∫ x in Ioo a b, v₀ x * u₀ x := by
    rw [integral_sub (hu_int.const_mul σ) (hvu_int.const_mul τ),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsq]
  have hInt := integral_congr_ae hae
  rw [hLHS, hRHS] at hInt
  exact hInt.symm

private lemma setIntegral_id_mul_iteratedLineDerivZeroL_mul_value_eq {a b : ℝ}
    (hab : a < b) (c τ : ℝ) {u v : IntervalH3 a b}
    (hu0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hudb : derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (heq : c • Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u = -(τ • Wkp.value 3 v)) :
    (3 / 2 : ℝ) * c * ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 =
      -(τ * ∫ x in Ioo a b, x * (Wkp.value 3 v x * Wkp.value 3 u x)) := by
  let μΩ : Measure ℝ := volume.restrict (Ioo a b)
  let u₀ := Wkp.value 3 u
  let v₀ := Wkp.value 3 v
  let u₃ := Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u
  have hae : (fun x ↦ c * ((0 + 1 * x) * u₀ x * u₃ x)) =ᵐ[μΩ]
      fun x ↦ -(τ * (x * (v₀ x * u₀ x))) := by
    filter_upwards [Lp.coeFn_smul c u₃, Lp.coeFn_neg (τ • v₀),
      Lp.coeFn_smul τ v₀] with x hc hneg hτ
    have hpt : (c • u₃ : Lp ℝ 2 μΩ) x = (-(τ • v₀) : Lp ℝ 2 μΩ) x := by
      dsimp only [u₃, v₀]
      rw [heq]
    have hlin : c * u₃ x = -(τ * v₀ x) := by
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hc hneg hτ
      linarith [hc, hpt, hneg, hτ]
    calc c * ((0 + 1 * x) * u₀ x * u₃ x)
        = (x * u₀ x) * (c * u₃ x) := by ring
      _ = (x * u₀ x) * (-(τ * v₀ x)) := by rw [hlin]
      _ = -(τ * (x * (v₀ x * u₀ x))) := by ring
  have hgrad_sq : ∫ x in Ioo a b, (W1p.gradient (Wkp.firstOrder 2 u) x) ^ 2 =
      ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (Wkp.firstOrder 2 u))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hLHS : ∫ x in Ioo a b, c * ((0 + 1 * x) * u₀ x * u₃ x) =
      (3 / 2 : ℝ) * c * ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul,
      setIntegral_affine_mul_value_mul_iteratedLineDerivZeroL_of_mem_w1p0 hab 0 1 hu0,
      huda, hudb, hgrad_sq]
    ring
  have hRHS : ∫ x in Ioo a b, -(τ * (x * (v₀ x * u₀ x))) =
      -(τ * ∫ x in Ioo a b, x * (v₀ x * u₀ x)) := by
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
  have hInt := integral_congr_ae hae
  rwa [hLHS, hRHS] at hInt

/-- **Rosier four-boundary-condition Morawetz complex-eigenpair vanishing theorem.**
Let `a < b`, `c ≠ 0`, and `σ, τ ∈ ℝ`. If `u, v ∈ H³(a, b)` satisfy the four homogeneous
endpoint conditions `u(a) = u(b) = u'(a) = u'(b) = 0` and `v(a) = v(b) = v'(a) = v'(b) = 0`,
and form a complex eigenpair of `c ∂ₓ³`:
`c • u''' = σ • u - τ • v` and `c • v''' = τ • u + σ • v`,
then `u = 0` and `v = 0`. -/
theorem eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc
    {a b c : ℝ} (hab : a < b) (hc : c ≠ 0) (σ τ : ℝ) {u v : IntervalH3 a b}
    (hu0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hv0 : Wkp.firstOrder 2 v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huda : derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hudb : derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (hvda : derivRepH3L hab v ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hvdb : derivRepH3L hab v ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (heq1 : c • Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u =
      σ • Wkp.value 3 u - τ • Wkp.value 3 v)
    (heq2 : c • Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) v =
      τ • Wkp.value 3 u + σ • Wkp.value 3 v) :
    u = 0 ∧ v = 0 := by
  have heq2' : c • Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) v =
      σ • Wkp.value 3 v - (-τ) • Wkp.value 3 u := by
    rw [heq2, neg_smul, sub_neg_eq_add, add_comm]
  have h1 := setIntegral_iteratedLineDerivZeroL_mul_value_eq_sub hab c σ τ hu0 huda hudb heq1
  have h2 := setIntegral_iteratedLineDerivZeroL_mul_value_eq_sub hab c σ (-τ) hv0 hvda hvdb heq2'
  have hcomm1 : ∫ x in Ioo a b, Wkp.value 3 u x * Wkp.value 3 v x =
      ∫ x in Ioo a b, Wkp.value 3 v x * Wkp.value 3 u x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hcomm1] at h2
  have hσ_mul : σ * (‖Wkp.value 3 u‖ ^ 2 + ‖Wkp.value 3 v‖ ^ 2) = 0 := by
    linarith [h1, h2]
  rcases mul_eq_zero.mp hσ_mul with rfl | hnorm_sum
  · rw [zero_smul, zero_sub] at heq1
    rw [zero_smul, add_zero] at heq2
    have heq2'' : c • Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) v =
        -((-τ) • Wkp.value 3 u) := by
      rw [heq2, neg_smul, neg_neg]
    have hm1 :=
      setIntegral_id_mul_iteratedLineDerivZeroL_mul_value_eq hab c τ hu0 huda hudb heq1
    have hm2 :=
      setIntegral_id_mul_iteratedLineDerivZeroL_mul_value_eq hab c (-τ) hv0 hvda hvdb heq2''
    have hcomm2 : ∫ x in Ioo a b, x * (Wkp.value 3 u x * Wkp.value 3 v x) =
        ∫ x in Ioo a b, x * (Wkp.value 3 v x * Wkp.value 3 u x) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hcomm2] at hm2
    have hgrad_mul :
        (3 / 2 : ℝ) * c *
          (‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 +
            ‖W1p.gradient (Wkp.firstOrder 2 v)‖ ^ 2) = 0 := by
      linarith [hm1, hm2]
    have hc3 : (3 / 2 : ℝ) * c ≠ 0 := mul_ne_zero (by norm_num) hc
    have hgrad_sum :
        ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 +
          ‖W1p.gradient (Wkp.firstOrder 2 v)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hgrad_mul).resolve_left hc3
    have hgu0 : W1p.gradient (Wkp.firstOrder 2 u) = 0 := by
      have hsq0 : ‖W1p.gradient (Wkp.firstOrder 2 u)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 u)‖,
          sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 v)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hgv0 : W1p.gradient (Wkp.firstOrder 2 v) = 0 := by
      have hsq0 : ‖W1p.gradient (Wkp.firstOrder 2 v)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 u)‖,
          sq_nonneg ‖W1p.gradient (Wkp.firstOrder 2 v)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hpu := norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq hab hu0
    have hpv := norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq hab hv0
    rw [hgu0, norm_zero, zero_pow two_ne_zero, mul_zero] at hpu
    rw [hgv0, norm_zero, zero_pow two_ne_zero, mul_zero] at hpv
    have hvu : Wkp.value 3 u = 0 := by
      rw [← Wkp.value_firstOrder 2 u]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpu (sq_nonneg _)))
    have hvv : Wkp.value 3 v = 0 := by
      rw [← Wkp.value_firstOrder 2 v]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpv (sq_nonneg _)))
    exact ⟨intervalH3_eq_zero_of_value_eq_zero hvu, intervalH3_eq_zero_of_value_eq_zero hvv⟩
  · have hu_val : Wkp.value 3 u = 0 := by
      have hsq0 : ‖Wkp.value 3 u‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖Wkp.value 3 u‖, sq_nonneg ‖Wkp.value 3 v‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hv_val : Wkp.value 3 v = 0 := by
      have hsq0 : ‖Wkp.value 3 v‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖Wkp.value 3 u‖, sq_nonneg ‖Wkp.value 3 v‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact ⟨intervalH3_eq_zero_of_value_eq_zero hu_val, intervalH3_eq_zero_of_value_eq_zero hv_val⟩

end RosierSpectralUniqueness

end IntervalSobolev

end
