/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.PolyDoubling
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Self-Adjoint Semigroup Multipliers on Spaces of Homogeneous Type: Foundations

Core spectral semigroup and Gaussian heat kernel infrastructure modeled directly on
`TauCeti.ProjValMeasure ℝ (Lp ℂ 2 μ)` without proxy bundling structures, building on
`PaperLib.Analysis.SemigroupMultiplier.PolyDoubling`. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `PaperLib.Spectral.IsNonnegProjValMeasure`: spectral positivity `E.proj (Iio 0) = 0`.
* `PaperLib.Spectral.semigroupSymbol`, `PaperLib.Spectral.semigroupDerivSymbol`,
  `PaperLib.Spectral.semigroupOp`: holomorphic contraction semigroup
  `z ↦ ∫_{[0, ∞)} exp(-z λ) dE(λ)` on `{z : ℂ | 0 ≤ z.re}`, with semigroup law, contraction,
  adjoint identity, operator-norm holomorphicity on `{z : ℂ | 0 < z.re}`, and strong continuity
  on `{z : ℂ | 0 ≤ z.re}`.
* `PaperLib.Spectral.diracProjValMeasure`: Dirac projection-valued measure on a complex Hilbert
  space `H`.
* `PaperLib.MeasureTheory.IsSemigroupKernel`, `PaperLib.MeasureTheory.HasChapmanKolmogorov`:
  symmetric jointly measurable real integral kernels representing `semigroupOp E t` for `t > 0`
  with `μ`-a.e. Bochner integrability, and the Chapman–Kolmogorov semigroup identity with
  `μ`-a.e. Bochner integrability.
* `PaperLib.MeasureTheory.HasUpperGaussianBound`,
  `PaperLib.MeasureTheory.HasLowerGaussianBound`: upper `(UG)` and lower `(LG)` Gaussian heat
  kernel bounds, including ball-center symmetry under `(D)` and uniform `L¹` / `L²` kernel
  integrability.
* `PaperLib.MeasureTheory.realGaussianKernel`: concrete 1D Gaussian heat kernel on `(ℝ, volume)`
  with nontrivial positive and negative witnesses.

## References

* E. B. Davies, *Explicit Constants for Gaussian Upper Bounds on Heat Kernels*, Amer. J. Math.
  **109** (1987), no. 2, 319, DOI: 10.2307/2374577.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press, 1989,
  ISBN 978-0521361361, DOI: 10.1017/CBO9780511566158.
* X. T. Duong, E. M. Ouhabaz, and A. Sikora, *Plancherel-type estimates and sharp spectral
  multipliers*, J. Funct. Anal. **196** (2002), no. 2, 443–485,
  DOI: 10.1016/S0022-1236(02)00009-5.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer, 1980, ISBN 978-1461260295,
  DOI: 10.1007/978-1-4612-6027-1.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open Filter MeasureTheory Metric Set TauCeti

namespace PaperLib.Spectral

/-! ### 1. Nonnegative Projection-Valued Measures -/

section NonnegPVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A projection-valued measure `E` on `ℝ` is nonnegative if `E((-∞, 0)) = 0`. -/
@[expose] def IsNonnegProjValMeasure (E : ProjValMeasure ℝ H) : Prop :=
  E.proj (Iio (0 : ℝ)) measurableSet_Iio = 0

/-- Logical characterization of `PaperLib.Spectral.IsNonnegProjValMeasure`. -/
@[grind =]
theorem isNonnegProjValMeasure_iff {E : ProjValMeasure ℝ H} :
    IsNonnegProjValMeasure E ↔ E.proj (Iio (0 : ℝ)) measurableSet_Iio = 0 :=
  Iff.rfl

theorem IsNonnegProjValMeasure.proj_Ici {E : ProjValMeasure ℝ H} (hE : IsNonnegProjValMeasure E) :
    E.proj (Ici (0 : ℝ)) measurableSet_Ici = 1 := by
  have h1 := E.proj_compl (Iio (0 : ℝ)) measurableSet_Iio
  rw [hE, sub_zero] at h1
  exact (E.proj_congr Set.compl_Iio measurableSet_Iio.compl measurableSet_Ici).symm.trans h1

theorem IsNonnegProjValMeasure.eventually_nonneg {E : ProjValMeasure ℝ H}
    (hE : IsNonnegProjValMeasure E) : ∀ᶠ x in E.ae, (0 : ℝ) ≤ x := by
  have hmem : (Iio (0 : ℝ))ᶜ ∈ E.ae :=
    (E.proj_eq_zero_iff_compl_mem_ae (Iio (0 : ℝ)) measurableSet_Iio).mp hE
  filter_upwards [hmem] with _ hx
  exact not_lt.mp hx

theorem IsNonnegProjValMeasure.ae_diag_nonneg {E : ProjValMeasure ℝ H}
    (hE : IsNonnegProjValMeasure E) (ξ : H) : ∀ᵐ x ∂(E.diag ξ), (0 : ℝ) ≤ x :=
  E.ae_diag_of_ae ξ hE.eventually_nonneg

theorem IsNonnegProjValMeasure.integral_congr_nonneg {E : ProjValMeasure ℝ H}
    (hE : IsNonnegProjValMeasure E) {f g : BoundedBorelFunction ℝ}
    (hfg : ∀ x : ℝ, 0 ≤ x → f x = g x) : E.integral f = E.integral g :=
  E.integral_congr_ae <| hE.eventually_nonneg.mono hfg

end NonnegPVM

/-! ### 2. Complex Heat Semigroup via Spectral Integration -/

section ComplexSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded Borel symbol `λ ↦ 1_{[0, ∞)}(λ) exp(-z λ)` for `0 ≤ z.re`, and `0` otherwise. -/
@[expose] def semigroupSymbol (z : ℂ) : BoundedBorelFunction ℝ :=
  if hz : 0 ≤ z.re then
    BoundedBorelFunction.ofFunction
      (fun t : ℝ ↦ if 0 ≤ t then Complex.exp (-z * (t : ℂ)) else 0)
      (Measurable.ite measurableSet_Ici
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))
        measurable_const)
      ⟨1, zero_le_one, fun t ↦ by
        split_ifs with ht
        · rw [Complex.norm_exp, show (-z * (t : ℂ)).re = -(z.re * t) by simp [Complex.mul_re]]
          exact Real.exp_le_one_iff.mpr (by nlinarith)
        · simp⟩
  else 0

theorem semigroupSymbol_of_re_lt_zero {z : ℂ} (hz : z.re < 0) : semigroupSymbol z = 0 := by
  simp [semigroupSymbol, not_le.mpr hz]

@[simp]
theorem semigroupSymbol_apply_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ) :
    semigroupSymbol z t = if 0 ≤ t then Complex.exp (-z * (t : ℂ)) else 0 := by
  simp [semigroupSymbol, hz]

theorem norm_semigroupSymbol_le_one (z : ℂ) (t : ℝ) : ‖semigroupSymbol z t‖ ≤ 1 := by
  by_cases hz : 0 ≤ z.re
  · rw [semigroupSymbol_apply_of_re_nonneg hz]
    split_ifs with ht
    · rw [Complex.norm_exp, show (-z * (t : ℂ)).re = -(z.re * t) by simp [Complex.mul_re]]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    · simp
  · rw [semigroupSymbol_of_re_lt_zero (not_le.mp hz)]; simp

theorem semigroupSymbol_add {z₁ z₂ : ℂ} (h₁ : 0 ≤ z₁.re) (h₂ : 0 ≤ z₂.re) :
    semigroupSymbol (z₁ + z₂) = semigroupSymbol z₁ * semigroupSymbol z₂ := by
  have h12 : 0 ≤ (z₁ + z₂).re := by simp [add_nonneg h₁ h₂]
  ext t
  simp only [mul_apply, semigroupSymbol_apply_of_re_nonneg h12,
    semigroupSymbol_apply_of_re_nonneg h₁, semigroupSymbol_apply_of_re_nonneg h₂]
  split_ifs with ht
  · rw [← Complex.exp_add]; congr 1; ring
  · simp

theorem semigroupSymbol_star (z : ℂ) :
    star (semigroupSymbol z) = semigroupSymbol (starRingEnd ℂ z) := by
  by_cases hz : 0 ≤ z.re
  · have hz' : 0 ≤ (starRingEnd ℂ z).re := by simpa using hz
    ext t
    simp only [BoundedBorelFunction.star_apply, semigroupSymbol_apply_of_re_nonneg hz,
      semigroupSymbol_apply_of_re_nonneg hz']
    split_ifs with ht
    · change starRingEnd ℂ (Complex.exp (-z * (t : ℂ))) = _
      rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
    · simp
  · rw [semigroupSymbol_of_re_lt_zero (not_le.mp hz),
      semigroupSymbol_of_re_lt_zero (by simpa using not_le.mp hz), star_zero]

/-- The complex heat semigroup `exp(-z A)` associated to `E : ProjValMeasure ℝ H`, defined as the
spectral integral of `semigroupSymbol z`. -/
@[expose] def semigroupOp (E : ProjValMeasure ℝ H) (z : ℂ) : H →L[ℂ] H :=
  E.integral (semigroupSymbol z)

/-- Definitional unfolding of `PaperLib.Spectral.semigroupOp`. -/
theorem semigroupOp_def (E : ProjValMeasure ℝ H) (z : ℂ) :
    semigroupOp E z = E.integral (semigroupSymbol z) :=
  rfl

theorem semigroupOp_of_re_lt_zero (E : ProjValMeasure ℝ H) {z : ℂ} (hz : z.re < 0) :
    semigroupOp E z = 0 := by
  rw [semigroupOp_def, semigroupSymbol_of_re_lt_zero hz, map_zero]

/-- At `z = 0`, `semigroupOp E 0` is the identity operator when `E` is nonnegative. -/
@[simp]
theorem semigroupOp_zero {E : ProjValMeasure ℝ H} (hE : IsNonnegProjValMeasure E) :
    semigroupOp E 0 = ContinuousLinearMap.id ℂ H := by
  rw [semigroupOp_def, hE.integral_congr_nonneg (g := 1) fun t ht ↦ by simp [ht], map_one]; rfl

/-- Semigroup law for `semigroupOp` on the closed right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
theorem semigroupOp_add (E : ProjValMeasure ℝ H) {z₁ z₂ : ℂ} (h₁ : 0 ≤ z₁.re) (h₂ : 0 ≤ z₂.re) :
    semigroupOp E (z₁ + z₂) = semigroupOp E z₁ ∘L semigroupOp E z₂ := by
  rw [semigroupOp_def, semigroupSymbol_add h₁ h₂, map_mul]; rfl

theorem semigroupOp_add_apply (E : ProjValMeasure ℝ H) {z₁ z₂ : ℂ}
    (h₁ : 0 ≤ z₁.re) (h₂ : 0 ≤ z₂.re) (f : H) :
    semigroupOp E (z₁ + z₂) f = semigroupOp E z₁ (semigroupOp E z₂ f) := by
  rw [semigroupOp_add E h₁ h₂, ContinuousLinearMap.comp_apply]

/-- Contraction bound `‖semigroupOp E z‖ ≤ 1`. -/
theorem norm_semigroupOp_le_one (E : ProjValMeasure ℝ H) (z : ℂ) : ‖semigroupOp E z‖ ≤ 1 :=
  E.norm_integral_le zero_le_one (norm_semigroupSymbol_le_one z)

theorem norm_semigroupOp_apply_le (E : ProjValMeasure ℝ H) (z : ℂ) (f : H) :
    ‖semigroupOp E z f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_semigroupOp_le_one E z) (norm_nonneg f))

/-- Adjoint identity `(semigroupOp E z).adjoint = semigroupOp E (conj z)`. -/
theorem semigroupOp_adjoint (E : ProjValMeasure ℝ H) (z : ℂ) :
    (semigroupOp E z).adjoint = semigroupOp E (starRingEnd ℂ z) := by
  rw [semigroupOp_def, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, semigroupSymbol_star]; rfl

/-- For every real `t : ℝ`, `semigroupOp E (t : ℂ)` is self-adjoint. -/
theorem isSelfAdjoint_semigroupOp_ofReal (E : ProjValMeasure ℝ H) (t : ℝ) :
    IsSelfAdjoint (semigroupOp E (t : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', semigroupOp_adjoint, Complex.conj_ofReal]

/-- Inner product symmetry `⟪semigroupOp E z f, g⟫ = ⟪f, semigroupOp E (conj z) g⟫`. -/
theorem inner_semigroupOp_left (E : ProjValMeasure ℝ H) (z : ℂ) (f g : H) :
    ⟪semigroupOp E z f, g⟫_ℂ = ⟪f, semigroupOp E (starRingEnd ℂ z) g⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, semigroupOp_adjoint]

/-! #### Holomorphicity and Strong Continuity of `semigroupOp` -/

private lemma t_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    t * Real.exp (-(a * t)) ≤ 1 / a := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  calc t * a ≤ 1 + a * t := by linarith
    _ ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
    _ = 1 * Real.exp (a * t) := (one_mul _).symm

private lemma t_sq_mul_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-(a * t)) ≤ 4 / a ^ 2 := by
  have h1 := t_mul_exp_neg_le (half_pos ha) t
  have hexp : Real.exp (-(a * t)) = (Real.exp (-(a / 2 * t))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc t ^ 2 * Real.exp (-(a * t))
    _ = (t * Real.exp (-(a / 2 * t))) ^ 2 := by rw [mul_pow, hexp]
    _ ≤ (1 / (a / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = 4 / a ^ 2 := by field_simp [ha.ne']; ring

private lemma norm_cexp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · have hb := Complex.exp_bound (x := w) hw (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two] at hb
    rw [show Complex.exp w - (1 + w) = Complex.exp w - 1 - w by ring] at hb
    have h1 : ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 :=
      hb.trans (by norm_num at hb ⊢; nlinarith [sq_nonneg ‖w‖])
    exact h1.trans (by
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp (norm_nonneg w))
        (by positivity : 0 ≤ 3 * ‖w‖ ^ 2))
  · have hgt : 1 < ‖w‖ := lt_of_not_ge hw
    have hcexp : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
    have hw_exp : ‖w‖ ≤ Real.exp ‖w‖ := (Real.add_one_le_exp ‖w‖).trans' (by linarith)
    have htri : ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w‖ + ‖(1 : ℂ)‖ + ‖w‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have hle3 : ‖Complex.exp w - 1 - w‖ ≤ 3 * Real.exp ‖w‖ := by
      rw [norm_one] at htri; linarith [Real.one_le_exp (norm_nonneg w)]
    exact hle3.trans (by nlinarith [Real.exp_pos ‖w‖, show (1 : ℝ) ≤ ‖w‖ ^ 2 by nlinarith])

/-- The bounded Borel derivative symbol `λ ↦ 1_{[0, ∞)}(λ) (-λ exp(-z₀ λ))` for `0 < z₀.re`. -/
@[expose] def semigroupDerivSymbol (z₀ : ℂ) (hz₀ : 0 < z₀.re) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ if 0 ≤ t then -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ)) else 0)
    (Measurable.ite measurableSet_Ici
      ((Complex.continuous_ofReal.measurable.neg).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)))
      measurable_const)
    ⟨1 / z₀.re, by positivity, fun t ↦ by
      split_ifs with ht
      · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp,
          show (-z₀ * (t : ℂ)).re = -(z₀.re * t) by simp [Complex.mul_re]]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hz₀]
        calc t * z₀.re ≤ 1 + z₀.re * t := by linarith
          _ ≤ Real.exp (z₀.re * t) := by linarith [Real.add_one_le_exp (z₀.re * t)]
          _ = 1 * Real.exp (z₀.re * t) := (one_mul _).symm
      · simp [hz₀.le]⟩

/-- Operator-norm differentiability of `semigroupOp E` at any point `z₀` with `0 < z₀.re`. -/
theorem hasDerivAt_semigroupOp (E : ProjValMeasure ℝ H) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (semigroupOp E) (E.integral (semigroupDerivSymbol z₀ hz₀)) z₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  set C₀ : ℝ := 3 * (4 / δ ^ 2)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hrad : 0 < min δ (c / (C₀ + 1)) := lt_min hδ (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrad] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_δ : ‖h‖ < δ := hh.trans_le (min_le_left _ _)
  have hh_c : ‖h‖ < c / (C₀ + 1) := hh.trans_le (min_le_right _ _)
  have hh_re : 0 ≤ (z₀ + h).re := by
    have := neg_abs_le h.re
    have := Complex.abs_re_le_norm h
    simp only [Complex.add_re]; dsimp [δ] at hh_δ; linarith
  have hdiff :
      semigroupOp E (z₀ + h) - semigroupOp E z₀ - h • E.integral (semigroupDerivSymbol z₀ hz₀) =
        E.integral (semigroupSymbol (z₀ + h) - semigroupSymbol z₀ -
          h • semigroupDerivSymbol z₀ hz₀) := by
    simp only [semigroupOp_def, map_sub, map_smul]
  rw [hdiff]
  have hbound : ∀ t : ℝ, ‖(semigroupSymbol (z₀ + h) - semigroupSymbol z₀ -
      h • semigroupDerivSymbol z₀ hz₀) t‖ ≤ C₀ * ‖h‖ ^ 2 := fun t ↦ by
    simp only [sub_apply, smul_apply, smul_eq_mul, semigroupSymbol_apply_of_re_nonneg hh_re,
      semigroupSymbol_apply_of_re_nonneg hz₀.le, semigroupDerivSymbol,
      BoundedBorelFunction.ofFunction_apply]
    split_ifs with ht
    · have hexp_eq :
          Complex.exp (-(z₀ + h) * (t : ℂ)) - Complex.exp (-z₀ * (t : ℂ)) -
            h * (-(t : ℂ) * Complex.exp (-z₀ * (t : ℂ))) =
          Complex.exp (-z₀ * (t : ℂ)) *
            (Complex.exp (-h * (t : ℂ)) - 1 - (-h * (t : ℂ))) := by
        rw [show -(z₀ + h) * (t : ℂ) = -z₀ * (t : ℂ) + (-h * (t : ℂ)) by ring, Complex.exp_add]
        ring
      rw [hexp_eq, norm_mul]
      have h1 : ‖Complex.exp (-z₀ * (t : ℂ))‖ = Real.exp (-(z₀.re * t)) := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have h2 := norm_cexp_sub_one_sub_le (-h * (t : ℂ))
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h2
      have hexp_comb : Real.exp (-(z₀.re * t)) * Real.exp (‖h‖ * t) ≤ Real.exp (-(δ * t)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hδ_lt : ‖h‖ < z₀.re / 2 := hh_δ
        dsimp [δ]
        nlinarith
      calc ‖Complex.exp (-z₀ * (t : ℂ))‖ * ‖Complex.exp (-h * (t : ℂ)) - 1 - (-h * (t : ℂ))‖
        _ ≤ Real.exp (-(z₀.re * t)) * (3 * (‖h‖ * t) ^ 2 * Real.exp (‖h‖ * t)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 3 * ‖h‖ ^ 2 * (t ^ 2 * (Real.exp (-(z₀.re * t)) * Real.exp (‖h‖ * t))) := by ring
        _ ≤ 3 * ‖h‖ ^ 2 * (t ^ 2 * Real.exp (-(δ * t))) := by gcongr
        _ ≤ 3 * ‖h‖ ^ 2 * (4 / δ ^ 2) := by gcongr; exact t_sq_mul_exp_neg_le hδ ht
        _ = C₀ * ‖h‖ ^ 2 := by dsimp [C₀]; ring
    · simp only [sub_zero, mul_zero, norm_zero]
      positivity
  calc ‖E.integral (semigroupSymbol (z₀ + h) - semigroupSymbol z₀ -
        h • semigroupDerivSymbol z₀ hz₀)‖
    _ ≤ C₀ * ‖h‖ ^ 2 := E.norm_integral_le (by positivity) hbound
    _ = (C₀ * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by
      have := (lt_div_iff₀' (by positivity : 0 < C₀ + 1)).mp hh_c
      nlinarith [norm_nonneg h]) (norm_nonneg h)

/-- `semigroupOp E` is holomorphic (operator-norm differentiable) on `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_semigroupOp (E : ProjValMeasure ℝ H) :
    DifferentiableOn ℂ (semigroupOp E) {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ (hasDerivAt_semigroupOp E hz).differentiableAt.differentiableWithinAt

/-- Vector-valued holomorphicity of `z ↦ semigroupOp E z f` on `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_semigroupOp_apply (E : ProjValMeasure ℝ H) (f : H) :
    DifferentiableOn ℂ (fun z ↦ semigroupOp E z f) {z : ℂ | 0 < z.re} :=
  fun z hz ↦ ((ContinuousLinearMap.apply ℂ H f).differentiableAt.comp z
    (hasDerivAt_semigroupOp E hz).differentiableAt).differentiableWithinAt

/-- Scalar matrix-element holomorphicity: `z ↦ ⟪g, semigroupOp E z f⟫_ℂ` is holomorphic on
`{z : ℂ | 0 < z.re}` (in Mathlib, `inner ℂ` is `ℂ`-linear in its second argument). -/
theorem differentiableOn_inner_semigroupOp (E : ProjValMeasure ℝ H) (f g : H) :
    DifferentiableOn ℂ (fun z ↦ ⟪g, semigroupOp E z f⟫_ℂ) {z : ℂ | 0 < z.re} :=
  fun z hz ↦ ((InnerProductSpace.toDual ℂ H g).differentiableAt.comp z
    ((ContinuousLinearMap.apply ℂ H f).differentiableAt.comp z
      (hasDerivAt_semigroupOp E hz).differentiableAt)).differentiableWithinAt

/-- Conjugate-linear companion: `z ↦ ⟪semigroupOp E (conj z) f, g⟫_ℂ` equals
`z ↦ ⟪f, semigroupOp E z g⟫_ℂ` and is therefore holomorphic on `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_inner_semigroupOp_conj_left (E : ProjValMeasure ℝ H) (f g : H) :
    DifferentiableOn ℂ (fun z ↦ ⟪semigroupOp E (starRingEnd ℂ z) f, g⟫_ℂ) {z : ℂ | 0 < z.re} := by
  have heq : (fun z ↦ ⟪semigroupOp E (starRingEnd ℂ z) f, g⟫_ℂ) =
      fun z ↦ ⟪f, semigroupOp E z g⟫_ℂ := by
    ext z; rw [inner_semigroupOp_left]; simp
  rw [heq]
  exact differentiableOn_inner_semigroupOp E g f

/-- Strong continuity of `z ↦ semigroupOp E z f` on `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_semigroupOp_apply (E : ProjValMeasure ℝ H) (f : H) :
    ContinuousOn (fun z ↦ semigroupOp E z f) {z : ℂ | 0 ≤ z.re} := by
  intro z₀ hz₀
  refine E.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
    (F := semigroupSymbol) (f := semigroupSymbol z₀) f
    (Eventually.of_forall fun z ↦ Eventually.of_forall fun t ↦ norm_semigroupSymbol_le_one z t)
    (Eventually.of_forall fun t ↦ ?_)
  have hcont : Continuous (fun z : ℂ ↦ if 0 ≤ t then Complex.exp (-z * (t : ℂ)) else 0) := by
    split_ifs
    · exact Complex.continuous_exp.comp (continuous_neg.mul continuous_const)
    · exact continuous_const
  rw [semigroupSymbol_apply_of_re_nonneg hz₀]
  exact (hcont.continuousWithinAt.tendsto (x := z₀) (s := {z : ℂ | 0 ≤ z.re})).congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        exact (semigroupSymbol_apply_of_re_nonneg hz t).symm)

end ComplexSemigroup

section DiracPVM

/-- Dirac projection-valued measure concentrated at `a : ℝ` on a complex Hilbert space `H`. -/
@[expose] def diracProjValMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : ℝ) : ProjValMeasure ℝ H where
  proj B _ := by classical exact if a ∈ B then ContinuousLinearMap.id ℂ H else 0
  diag ξ := ENNReal.ofReal (‖ξ‖ ^ 2) • Measure.dirac a
  diag_finite ξ := ⟨by simp⟩
  inner_proj B hB ξ := by
    classical
    by_cases ha : a ∈ B
    · simp only [ha, ↓reduceIte, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,
        smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB, indicator_of_mem ha,
        Pi.one_apply, mul_one, ENNReal.toReal_ofReal (sq_nonneg ‖ξ‖)]; simp
    · simp only [ha, ↓reduceIte, zero_apply, inner_zero_right, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hB, indicator_of_notMem ha, mul_zero, ENNReal.toReal_zero,
        Complex.ofReal_zero]
  proj_univ := by classical simp
  proj_inter B₁ B₂ _ _ := by
    classical
    by_cases h1 : a ∈ B₁ <;> by_cases h2 : a ∈ B₂ <;> simp [h1, h2, ContinuousLinearMap.mul_def]

end DiracPVM

end PaperLib.Spectral

namespace PaperLib.MeasureTheory

open PaperLib.Spectral

/-! ### 3. Semigroup Integral Kernels and Gaussian Bounds -/

section KernelDefs

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- A family `P : ℝ → Y → Y → ℝ` is a real symmetric integral kernel of `semigroupOp E` if for
each `t > 0`, `P t` is symmetric, jointly measurable, and represents `semigroupOp E t` on
`L¹(μ) ∩ L²(μ)` with `μ`-a.e. Bochner integrability of `y ↦ (P t x y : ℂ) * f y`. -/
@[expose] def IsSemigroupKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) (P : ℝ → Y → Y → ℝ) :
    Prop :=
  (∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x) ∧
  (∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t))) ∧
  ∀ t : ℝ, 0 < t → ∀ f : Lp ℂ 2 μ, Integrable (f : Y → ℂ) μ →
    (∀ᵐ x ∂μ, Integrable (fun y ↦ (P t x y : ℂ) * f y) μ) ∧
      (semigroupOp E (t : ℂ) f : Y → ℂ) =ᵐ[μ] fun x ↦ ∫ y, (P t x y : ℂ) * f y ∂μ

/-- Logical characterization of `PaperLib.MeasureTheory.IsSemigroupKernel`. -/
@[grind =]
theorem isSemigroupKernel_iff {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} :
    IsSemigroupKernel E P ↔
      (∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x) ∧
      (∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t))) ∧
      ∀ t : ℝ, 0 < t → ∀ f : Lp ℂ 2 μ, Integrable (f : Y → ℂ) μ →
        (∀ᵐ x ∂μ, Integrable (fun y ↦ (P t x y : ℂ) * f y) μ) ∧
          (semigroupOp E (t : ℂ) f : Y → ℂ) =ᵐ[μ] fun x ↦ ∫ y, (P t x y : ℂ) * f y ∂μ :=
  Iff.rfl

theorem IsSemigroupKernel.symm {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    (h : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) (x y : Y) : P t x y = P t y x :=
  h.1 t ht x y

theorem IsSemigroupKernel.measurable_uncurry {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    (h : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) : Measurable (Function.uncurry (P t)) :=
  h.2.1 t ht

theorem IsSemigroupKernel.measurable_left {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    (h : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) (y : Y) : Measurable (fun x ↦ P t x y) :=
  (h.measurable_uncurry ht).comp (measurable_id.prodMk measurable_const)

theorem IsSemigroupKernel.measurable_right {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    (h : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) (x : Y) : Measurable (fun y ↦ P t x y) :=
  (h.measurable_uncurry ht).comp (measurable_const.prodMk measurable_id)

/-- Under `IsSemigroupKernel E P`, the kernel-product slice `y ↦ (P t x y : ℂ) * f y` is
`μ`-integrable for `μ`-a.e. `x`. -/
theorem IsSemigroupKernel.ae_integrable {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    (h : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) {f : Lp ℂ 2 μ}
    (hf : Integrable (f : Y → ℂ) μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ (P t x y : ℂ) * f y) μ :=
  (h.2.2 t ht f hf).1

/-- Under `IsSemigroupKernel E P`, `semigroupOp E (t : ℂ) f` equals the Bochner kernel integral
`μ`-almost everywhere. -/
theorem IsSemigroupKernel.ae_eq_integral {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ}
    (h : IsSemigroupKernel E P) {t : ℝ} (ht : 0 < t) {f : Lp ℂ 2 μ}
    (hf : Integrable (f : Y → ℂ) μ) :
    (semigroupOp E (t : ℂ) f : Y → ℂ) =ᵐ[μ] fun x ↦ ∫ y, (P t x y : ℂ) * f y ∂μ :=
  (h.2.2 t ht f hf).2

/-- Chapman–Kolmogorov semigroup identity for a real kernel family `P`: for all `s, t > 0`
and every `y : Y`, `w ↦ P s x w * P t w y` is `μ`-integrable and
`P(s + t, x, y) = ∫ w, P(s, x, w) P(t, w, y) dμ(w)` for `μ`-a.e. `x`. -/
@[expose] def HasChapmanKolmogorov (μ : Measure Y) (P : ℝ → Y → Y → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ y : Y,
    (∀ᵐ x ∂μ, Integrable (fun w ↦ P s x w * P t w y) μ) ∧
      (fun x ↦ P (s + t) x y) =ᵐ[μ] fun x ↦ ∫ w, P s x w * P t w y ∂μ

/-- Logical characterization of `PaperLib.MeasureTheory.HasChapmanKolmogorov`. -/
@[grind =]
theorem hasChapmanKolmogorov_iff {P : ℝ → Y → Y → ℝ} :
    HasChapmanKolmogorov μ P ↔
      ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t → ∀ y : Y,
        (∀ᵐ x ∂μ, Integrable (fun w ↦ P s x w * P t w y) μ) ∧
          (fun x ↦ P (s + t) x y) =ᵐ[μ] fun x ↦ ∫ w, P s x w * P t w y ∂μ :=
  Iff.rfl

/-- Under `HasChapmanKolmogorov μ P`, `w ↦ P s x w * P t w y` is `μ`-integrable for
`μ`-a.e. `x`. -/
theorem HasChapmanKolmogorov.ae_integrable {P : ℝ → Y → Y → ℝ}
    (h : HasChapmanKolmogorov μ P) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t) (y : Y) :
    ∀ᵐ x ∂μ, Integrable (fun w ↦ P s x w * P t w y) μ :=
  (h s hs t ht y).1

/-- Under `HasChapmanKolmogorov μ P`, `P (s + t) x y = ∫ w, P s x w * P t w y ∂μ` for
`μ`-a.e. `x`. -/
theorem HasChapmanKolmogorov.ae_eq {P : ℝ → Y → Y → ℝ}
    (h : HasChapmanKolmogorov μ P) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t) (y : Y) :
    (fun x ↦ P (s + t) x y) =ᵐ[μ] fun x ↦ ∫ w, P s x w * P t w y ∂μ :=
  (h s hs t ht y).2

end KernelDefs

section GaussianBounds

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}

/-- Upper Gaussian heat kernel bound `(UG)`:
`|P_t(x, y)| ≤ C μ(B(y, √t))⁻¹ exp(-d(x, y)² / (c t))`. -/
@[expose] def HasUpperGaussianBound (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (C c : ℝ) : Prop :=
  0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ x y : Y,
    |P t x y| ≤
      C * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (c * t))

/-- Logical characterization of `PaperLib.MeasureTheory.HasUpperGaussianBound`. -/
@[grind =]
theorem hasUpperGaussianBound_iff {P : ℝ → Y → Y → ℝ} {C c : ℝ} :
    HasUpperGaussianBound μ P C c ↔
      0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ x y : Y,
        |P t x y| ≤
          C * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (c * t)) :=
  Iff.rfl

/-- Lower Gaussian heat kernel bound `(LG)`:
`C μ(B(y, √t))⁻¹ exp(-d(x, y)² / (c t)) ≤ P_t(x, y)`. -/
@[expose] def HasLowerGaussianBound (μ : Measure Y) (P : ℝ → Y → Y → ℝ) (C c : ℝ) : Prop :=
  0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ x y : Y,
    C * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (c * t)) ≤ P t x y

/-- Logical characterization of `PaperLib.MeasureTheory.HasLowerGaussianBound`. -/
@[grind =]
theorem hasLowerGaussianBound_iff {P : ℝ → Y → Y → ℝ} {C c : ℝ} :
    HasLowerGaussianBound μ P C c ↔
      0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ x y : Y,
        C * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (c * t)) ≤
          P t x y :=
  Iff.rfl

/-- Symmetry of `(UG)` under polynomial doubling: swapping `μ(B(y, √t))` and `μ(B(x, √t))`
at the cost of doubling the Gaussian exponent constant `c ↦ 2 c` and adjusting `C`. -/
theorem HasUpperGaussianBound.swap_ball {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C' > 0, ∀ t : ℝ, 0 < t → ∀ x y : Y,
      |P t x y| ≤
        C' * (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (2 * c * t)) := by
  have hc := hUG.2.1
  obtain ⟨M, hM, hMb⟩ := poly_mul_exp_neg_sq_le d (show 0 < (2 * c)⁻¹ by positivity)
  refine ⟨C * C_d * M, by have := hUG.1; have := hD.const_pos; positivity, fun t ht x y ↦ ?_⟩
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hexp_split : Real.exp (-(dist x y) ^ 2 / (c * t)) =
      Real.exp (-((2 * c)⁻¹ * (dist x y / Real.sqrt t) ^ 2)) *
        Real.exp (-(dist x y) ^ 2 / (2 * c * t)) := by
    rw [← Real.exp_add]; congr 1
    rw [div_pow, Real.sq_sqrt ht.le]; field_simp [hc.ne', ht.ne']; ring
  have hMu := hMb (dist x y / Real.sqrt t) (div_nonneg dist_nonneg hrt.le)
  calc |P t x y|
    _ ≤ C * (μ (ball y (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (c * t)) :=
      hUG.2.2 t ht x y
    _ ≤ C * (C_d * (1 + dist x y / Real.sqrt t) ^ d * (μ (ball x (Real.sqrt t))).toReal⁻¹) *
        Real.exp (-(dist x y) ^ 2 / (c * t)) := by
      have := hD.inv_toReal_ball_le_mul x y hrt; have := hUG.1.le; gcongr
    _ = C * C_d * ((1 + dist x y / Real.sqrt t) ^ d *
          Real.exp (-((2 * c)⁻¹ * (dist x y / Real.sqrt t) ^ 2))) *
          (μ (ball x (Real.sqrt t))).toReal⁻¹ * Real.exp (-(dist x y) ^ 2 / (2 * c * t)) := by
      rw [hexp_split]; ring
    _ ≤ C * C_d * M * (μ (ball x (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (2 * c * t)) := by
      have := hUG.1.le; have := hD.const_pos.le
      have : 0 ≤ (μ (ball x (Real.sqrt t))).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      gcongr

end GaussianBounds

section KernelIntegrability

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Uniform `L¹` bound for a kernel satisfying `(D)` and `(UG)`. -/
theorem HasUpperGaussianBound.lintegral_abs_le {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c) :
    ∃ C₁ > 0, ∀ t : ℝ, 0 < t → ∀ y : Y,
      ∫⁻ x, ENNReal.ofReal |P t x y| ∂μ ≤ ENNReal.ofReal C₁ := by
  obtain ⟨C', hC', htail⟩ := lintegral_poly_mul_exp_le hD (α := 0) (c := c) le_rfl hUG.2.1
  refine ⟨C * C', by have := hUG.1; positivity, fun t ht y ↦ ?_⟩
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.mp (hD.measure_univ_eq_zero_of_ball_eq_zero y hrt h0)]
  rcases eq_or_ne (μ (ball y (Real.sqrt t))) ⊤ with htop | htop
  · have hP0 : ∀ x, P t x y = 0 := fun x ↦ by
      have h1 := hUG.2.2 t ht x y
      rw [htop, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at h1
      exact abs_nonpos_iff.mp h1
    simp [hP0]
  have hpt : ∀ x, ENNReal.ofReal |P t x y| ≤
      ENNReal.ofReal (C * (μ (ball y (Real.sqrt t))).toReal⁻¹) *
        ENNReal.ofReal (Real.exp (-(dist y x) ^ 2 / (c * (Real.sqrt t) ^ 2))) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by have := hUG.1.le; positivity), Real.sq_sqrt ht.le, dist_comm y x]
    exact ENNReal.ofReal_le_ofReal (hUG.2.2 t ht x y)
  calc ∫⁻ x, ENNReal.ofReal |P t x y| ∂μ
    _ ≤ ENNReal.ofReal (C * (μ (ball y (Real.sqrt t))).toReal⁻¹) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist y x) ^ 2 / (c * (Real.sqrt t) ^ 2))) ∂μ :=
      (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (C * (μ (ball y (Real.sqrt t))).toReal⁻¹) *
        (ENNReal.ofReal C' * μ (ball y (Real.sqrt t))) := by
      gcongr; simpa only [Real.rpow_zero, one_mul] using htail y hrt
    _ = ENNReal.ofReal (C * C') := by
      set v : ℝ := (μ (ball y (Real.sqrt t))).toReal
      have hpos : 0 < v := ENNReal.toReal_pos h0 htop
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := hUG.1.le; positivity),
        ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by have := hUG.1.le; positivity)]
      congr 1; field_simp [hpos.ne']; rfl

/-- Every measurable slice `x ↦ (P t x y : ℂ)` is `L¹(μ)`-integrable under `(D)` and `(UG)`. -/
theorem HasUpperGaussianBound.integrable_kernel {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) :
    Integrable (fun x ↦ (P t x y : ℂ)) μ := by
  obtain ⟨C₁, _, hL1⟩ := hUG.lintegral_abs_le hD
  refine ⟨(Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖(P t x y : ℂ)‖ₑ ∂μ
    _ = ∫⁻ x, ENNReal.ofReal |P t x y| ∂μ := lintegral_congr fun x ↦ by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal C₁ := hL1 t ht y
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Every measurable slice `x ↦ (P t x y : ℂ)` belongs to `L²(μ)` under `(D)` and `(UG)`. -/
theorem HasUpperGaussianBound.memLp_two_kernel {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    {t : ℝ} (ht : 0 < t) (y : Y) (hm : Measurable (fun x ↦ P t x y)) :
    MemLp (fun x ↦ (P t x y : ℂ)) 2 μ := by
  have hint := hUG.integrable_kernel hD ht y hm
  refine (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ?_
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hint.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  set M : ℝ := C * (μ (ball y (Real.sqrt t))).toReal⁻¹
  have hM : 0 ≤ M := by have := hUG.1.le; positivity
  have hle : ∀ x, ‖(P t x y : ℂ)‖ₑ ≤ ENNReal.ofReal M := fun x ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(dist x y) ^ 2 / (c * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        rw [neg_div]; exact neg_nonpos.mpr (by have := hUG.2.1; positivity))
    exact (hUG.2.2 t ht x y).trans (by nlinarith)
  calc ∫⁻ x, ‖(P t x y : ℂ)‖ₑ ^ (2 : ℝ) ∂μ
    _ ≤ ∫⁻ x, ENNReal.ofReal M * ‖(P t x y : ℂ)‖ₑ ∂μ := lintegral_mono fun x ↦ by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
      exact mul_le_mul_left (hle x) _
    _ = ENNReal.ofReal M * ∫⁻ x, ‖(P t x y : ℂ)‖ₑ ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.2

end KernelIntegrability

/-! ### 4. Concrete Nontrivial Witnesses and Non-Examples on `ℝ` -/

section RealWitnesses

/-- The standard 1D Euclidean Gaussian heat kernel `(4 π t)^{-1/2} exp(-(x - y)² / (4 t))`. -/
@[expose] def realGaussianKernel (t x y : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * t))

/-- Definitional unfolding of `PaperLib.MeasureTheory.realGaussianKernel`. -/
theorem realGaussianKernel_def (t x y : ℝ) :
    realGaussianKernel t x y =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * t)) :=
  rfl

theorem realGaussianKernel_symm (t x y : ℝ) :
    realGaussianKernel t x y = realGaussianKernel t y x := by
  simp only [realGaussianKernel_def]; congr 2; ring

theorem realGaussianKernel_nonneg (t x y : ℝ) : 0 ≤ realGaussianKernel t x y := by
  rw [realGaussianKernel_def]; positivity

private theorem realGaussianKernel_eq_ball_form {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    realGaussianKernel t x y =
      (Real.sqrt Real.pi)⁻¹ * ((volume : Measure ℝ) (ball y (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (4 * t)) := by
  rw [realGaussianKernel_def, Real.dist_eq, sq_abs, Real.volume_ball,
    ENNReal.toReal_ofReal (by positivity)]
  have hsqrt : Real.sqrt (4 * Real.pi * t) = Real.sqrt Real.pi * (2 * Real.sqrt t) := by
    rw [show (4 * Real.pi * t : ℝ) = Real.pi * (4 * t) by ring, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  rw [hsqrt, mul_inv]

/-- The 1D Gaussian heat kernel satisfies `(UG)` on `(ℝ, volume)` with exact equality (`c = 4`). -/
theorem hasUpperGaussianBound_realGaussianKernel :
    HasUpperGaussianBound (volume : Measure ℝ) realGaussianKernel (Real.sqrt Real.pi)⁻¹ 4 := by
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos), by norm_num, fun t ht x y ↦ ?_⟩
  rw [abs_of_nonneg (realGaussianKernel_nonneg t x y), realGaussianKernel_eq_ball_form ht x y]

/-- The 1D Gaussian heat kernel satisfies `(LG)` on `(ℝ, volume)` with exact equality (`c = 4`). -/
theorem hasLowerGaussianBound_realGaussianKernel :
    HasLowerGaussianBound (volume : Measure ℝ) realGaussianKernel (Real.sqrt Real.pi)⁻¹ 4 := by
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos), by norm_num, fun t ht x y ↦ ?_⟩
  rw [realGaussianKernel_eq_ball_form ht x y]

/-- Positive witness for `PaperLib.Spectral.IsNonnegProjValMeasure` on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isNonnegProjValMeasure_dirac_zero_real :
    IsNonnegProjValMeasure (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) 0) := by
  classical change (if (0 : ℝ) ∈ Iio (0 : ℝ) then _ else 0) = 0; simp

/-- Negative witness: `PaperLib.Spectral.diracProjValMeasure (-1)` on `Lp ℂ 2 volume` is not
nonnegative. -/
theorem not_isNonnegProjValMeasure_dirac_neg_one_real :
    ¬ IsNonnegProjValMeasure (diracProjValMeasure (H := Lp ℂ 2 (volume : Measure ℝ)) (-1)) := by
  classical
  intro h
  have h1 : ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
    simpa [IsNonnegProjValMeasure, diracProjValMeasure] using h
  have hvol_ne : (volume : Measure ℝ) (Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hvol_ne (1 : ℂ)
  have hf0 : f = 0 := by simpa using congrArg (fun T : _ →L[ℂ] _ ↦ T f) h1
  have hnorm : ‖f‖ = 0 := by simp [hf0]
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)] at hnorm
  simp at hnorm

/-- Negative witness: the zero kernel on `(ℝ, volume)` does not satisfy `(LG)`. -/
theorem not_hasLowerGaussianBound_zero_real (C c : ℝ) :
    ¬ HasLowerGaussianBound (volume : Measure ℝ) (fun _ _ _ ↦ 0) C c := by
  intro h
  have h1 := h.2.2 1 zero_lt_one 0 0
  have hpos : 0 < C * ((volume : Measure ℝ) (ball (0 : ℝ) (Real.sqrt 1))).toReal⁻¹ *
      Real.exp (-(dist (0 : ℝ) 0) ^ 2 / (c * 1)) := by
    rw [Real.volume_ball, Real.sqrt_one, mul_one, ENNReal.toReal_ofReal (by norm_num)]
    have := h.1; positivity
  linarith

/-- Negative witness: the constant kernel `1` on `(ℝ, volume)` does not satisfy `(UG)`. -/
theorem not_hasUpperGaussianBound_one_real (C c : ℝ) :
    ¬ HasUpperGaussianBound (volume : Measure ℝ) (fun _ _ _ ↦ 1) C c := by
  intro h
  have hvol : ((volume : Measure ℝ) (ball (0 : ℝ) (Real.sqrt 1))).toReal⁻¹ = 1 / 2 := by
    rw [Real.volume_ball, Real.sqrt_one, mul_one, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hten : Tendsto (fun x : ℝ ↦ C * (1 / 2) * Real.exp (-x ^ 2 / c)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const
          h.2.1)
    simpa [mul_zero] using h0.const_mul (C * (1 / 2))
  obtain ⟨x, hx⟩ := (hten.eventually (gt_mem_nhds zero_lt_one)).exists
  have hbx := h.2.2 1 zero_lt_one x 0
  rw [hvol, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one, mul_one, sq_abs] at hbx
  linarith

end RealWitnesses

end PaperLib.MeasureTheory
