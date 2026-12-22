module

public import PaperLib.Analysis.ODE.PeriodicPoincare

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Commensurable-Period Fast-Oscillation Averaging Corrector and Bounds

This module develops the Bogolyubov near-identity averaging corrector and its derivative estimates
for commensurable-period planar systems driven by zero-mean trigonometric harmonics at integer
multiples `(j + 1) * k * omega₀` (`omega₀ * T = 2 * π`), proved under standard Lean axioms:

* `ODE.fastOscHarmonicTerm` and `ODE.bogolyubovCorrector`: explicit trigonometric harmonic forcing
  and `T`-periodic Bogolyubov near-identity corrector vanishing identically at `t = 0` and `t = T`.
* `ODE.bogolyubovTimeRem`, `ODE.bogolyubovSpaceFDeriv`, and `ODE.fastOscSpaceFDeriv`: explicit
  time-derivative remainder and spatial Fréchet differentials of the Bogolyubov corrector and
  fast-oscillating forcing.
* `ODE.analyticOnNhd_time_space_deriv_bounds`, `ODE.bogolyubovCorrector_contDiff_and_derivs`, and
  `ODE.bogolyubovCorrector_bounds`: `C¹` regularity, partial-derivative identities, and uniform
  `O(1 / k)` bounds on compact subsets of the analytic domain.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace ODE

section BogolyubovCorrector

/-- Zero-mean commensurable fast-oscillating trigonometric forcing
`∑_{j=0}^{m-1} (cos((j + 1) k omega₀ t) • A j t z + sin((j + 1) k omega₀ t) • B j t z)`. -/
@[expose] noncomputable def fastOscHarmonicTerm (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ∑ j ∈ Finset.range m,
    (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t z +
      Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • B j t z)

/-- Defining equality for `ODE.fastOscHarmonicTerm`. -/
theorem fastOscHarmonicTerm_def (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    fastOscHarmonicTerm omega₀ m k A B = fun t z ↦
      ∑ j ∈ Finset.range m,
        (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t z +
          Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • B j t z) := rfl

/-- Pointwise evaluation of `ODE.fastOscHarmonicTerm`. -/
@[simp, grind =]
theorem fastOscHarmonicTerm_apply (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (z : ℝ × ℝ) :
    fastOscHarmonicTerm omega₀ m k A B t z =
      ∑ j ∈ Finset.range m,
        (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t z +
          Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • B j t z) := rfl

/-- Explicit `T`-periodic Bogolyubov near-identity corrector
`(1 / (k * omega₀)) • ∑_{j=0}^{m-1} (1 / (j + 1)) • (sin((j + 1) k omega₀ t) • A j t y +
(1 - cos((j + 1) k omega₀ t)) • B j t y)`, vanishing identically at `t = 0` and `t = T`. -/
@[expose] noncomputable def bogolyubovCorrector (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
    ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
      (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t y +
        (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • B j t y)

/-- Defining equality for `ODE.bogolyubovCorrector`. -/
theorem bogolyubovCorrector_def (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    bogolyubovCorrector omega₀ m k A B = fun t y ↦
      ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t y +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • B j t y) := rfl

/-- Pointwise evaluation of `ODE.bogolyubovCorrector`. -/
@[simp, grind =]
theorem bogolyubovCorrector_apply (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (y : ℝ × ℝ) :
    bogolyubovCorrector omega₀ m k A B t y =
      ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t y +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • B j t y) := rfl

/-- The Bogolyubov corrector vanishes identically at `t = 0`. -/
theorem bogolyubovCorrector_zero_left (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (y : ℝ × ℝ) :
    bogolyubovCorrector omega₀ m k A B 0 y = 0 := by
  simp [bogolyubovCorrector]

/-- When `omega₀ * T = 2 * π`, the commensurable Bogolyubov corrector vanishes identically at
`t = T`. -/
theorem bogolyubovCorrector_period_left {omega₀ T : ℝ} (hωT : omega₀ * T = 2 * Real.pi) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (y : ℝ × ℝ) :
    bogolyubovCorrector omega₀ m k A B T y = 0 := by
  simp only [bogolyubovCorrector_apply]
  suffices hsum : ∑ j ∈ Finset.range m,
      ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * T) • A j T y +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * T)) • B j T y) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hsin_arg : ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * T =
      ((2 * ((j + 1) * k) : ℕ) : ℝ) * Real.pi := by
    push_cast
    calc ((j + 1 : ℝ) * (k : ℝ) * omega₀) * T
        = (j + 1 : ℝ) * (k : ℝ) * (omega₀ * T) := by ring
      _ = (j + 1 : ℝ) * (k : ℝ) * (2 * Real.pi) := by rw [hωT]
      _ = 2 * ((j + 1 : ℝ) * (k : ℝ)) * Real.pi := by ring
  have hcos_arg : ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * T =
      (0 : ℝ) + (((j + 1) * k : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    calc ((j + 1 : ℝ) * (k : ℝ) * omega₀) * T
        = (j + 1 : ℝ) * (k : ℝ) * (omega₀ * T) := by ring
      _ = 0 + (j + 1 : ℝ) * (k : ℝ) * (2 * Real.pi) := by rw [hωT]; ring
  have hcos1 : Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * T) = 1 := by
    rw [hcos_arg, Real.cos_periodic.nat_mul ((j + 1) * k) 0, Real.cos_zero]
  rw [hcos1, hsin_arg, Real.sin_nat_mul_pi]
  simp

/-- When `omega₀ * T = 2 * π` and `A j · y, B j · y` are `T`-periodic, `ODE.bogolyubovCorrector`
is `T`-periodic in time. -/
theorem bogolyubovCorrector_periodic {omega₀ T : ℝ} (hωT : omega₀ * T = 2 * Real.pi) (m k : ℕ)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_per : ∀ j < m, ∀ t y, A j (t + T) y = A j t y)
    (hB_per : ∀ j < m, ∀ t y, B j (t + T) y = B j t y) (t : ℝ) (y : ℝ × ℝ) :
    bogolyubovCorrector omega₀ m k A B (t + T) y = bogolyubovCorrector omega₀ m k A B t y := by
  simp only [bogolyubovCorrector_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have harg : ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * (t + T) =
      ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t + (((j + 1) * k : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [Nat.cast_mul]
    calc ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * (t + T)
        = ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t +
          ((j + 1 : ℕ) : ℝ) * (k : ℝ) * (omega₀ * T) := by ring
      _ = ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t +
          ((j + 1 : ℕ) : ℝ) * (k : ℝ) * (2 * Real.pi) := by rw [hωT]
      _ = ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t +
          (((j + 1 : ℕ) : ℝ) * (k : ℝ)) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_periodic.nat_mul ((j + 1) * k), Real.cos_periodic.nat_mul ((j + 1) * k),
    hA_per j hjm t y, hB_per j hjm t y]

/-- Residual time-derivative term `∂_t u_k(t, y) - F_k(t, y)` produced by differentiating the
slowly varying amplitudes `A j, B j` inside `ODE.bogolyubovCorrector`. -/
@[expose] noncomputable def bogolyubovTimeRem (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
    ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
      (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
          fderiv ℝ (fun s ↦ A j s y) t 1 +
        (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
          fderiv ℝ (fun s ↦ B j s y) t 1)

/-- Defining equality for `ODE.bogolyubovTimeRem`. -/
theorem bogolyubovTimeRem_def (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    bogolyubovTimeRem omega₀ m k A B = fun t y ↦
      ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
              fderiv ℝ (fun s ↦ A j s y) t 1 +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
              fderiv ℝ (fun s ↦ B j s y) t 1) := rfl

/-- Pointwise evaluation of `ODE.bogolyubovTimeRem`. -/
@[simp, grind =]
theorem bogolyubovTimeRem_apply (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (y : ℝ × ℝ) :
    bogolyubovTimeRem omega₀ m k A B t y =
      ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
              fderiv ℝ (fun s ↦ A j s y) t 1 +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
              fderiv ℝ (fun s ↦ B j s y) t 1) := rfl

/-- Spatial Fréchet derivative `D_y u_k(t, y)` of `ODE.bogolyubovCorrector`. -/
@[expose] noncomputable def bogolyubovSpaceFDeriv (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (y : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
    ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
      (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) y +
        (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • fderiv ℝ (B j t) y)

/-- Defining equality for `ODE.bogolyubovSpaceFDeriv`. -/
theorem bogolyubovSpaceFDeriv_def (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    bogolyubovSpaceFDeriv omega₀ m k A B = fun t y ↦
      ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) y +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • fderiv ℝ (B j t) y) := rfl

/-- Pointwise evaluation of `ODE.bogolyubovSpaceFDeriv`. -/
@[simp, grind =]
theorem bogolyubovSpaceFDeriv_apply (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (y : ℝ × ℝ) :
    bogolyubovSpaceFDeriv omega₀ m k A B t y =
      ((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) y +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
              fderiv ℝ (B j t) y) := rfl

/-- Spatial Fréchet derivative `D_z F_k(t, z)` of `ODE.fastOscHarmonicTerm`. -/
@[expose] noncomputable def fastOscSpaceFDeriv (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ∑ j ∈ Finset.range m,
    (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) z +
      Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (B j t) z)

/-- Defining equality for `ODE.fastOscSpaceFDeriv`. -/
theorem fastOscSpaceFDeriv_def (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) :
    fastOscSpaceFDeriv omega₀ m k A B = fun t z ↦
      ∑ j ∈ Finset.range m,
        (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) z +
          Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (B j t) z) := rfl

/-- Pointwise evaluation of `ODE.fastOscSpaceFDeriv`. -/
@[simp, grind =]
theorem fastOscSpaceFDeriv_apply (omega₀ : ℝ) (m k : ℕ)
    (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t : ℝ) (z : ℝ × ℝ) :
    fastOscSpaceFDeriv omega₀ m k A B t z =
      ∑ j ∈ Finset.range m,
        (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) z +
          Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (B j t) z) := rfl

end BogolyubovCorrector

section CorrectorDerivsAndBounds

private lemma hasDerivAt_finset_sum {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E)
    (f' : ι → E) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_sum {ι : Type*} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E → F) (f' : ι → E →L[ℝ] F) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_partial_derivs_and_bounds {T : ℝ}
    {U K₂ : Set (ℝ × ℝ)} (hU : IsOpen U) (hK₂ : IsCompact K₂) (hK₂U : K₂ ⊆ U)
    {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hF_an : AnalyticOnNhd ℝ (Function.uncurry F) (univ ×ˢ U)) :
    (∀ t y, y ∈ U →
      HasDerivAt (fun s ↦ F s y) (fderiv ℝ (fun s ↦ F s y) t 1) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (F s) y) (fderiv ℝ (fun s ↦ fderiv ℝ (F s) y) t 1) t ∧
      HasFDerivAt (fun w ↦ F t w) (fderiv ℝ (F t) y) y ∧
      HasFDerivAt (fun w ↦ fderiv ℝ (F t) w) (fderiv ℝ (fun w ↦ fderiv ℝ (F t) w) y) y) ∧
    ∃ M ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K₂,
      ‖F t y‖ ≤ M ∧
      ‖fderiv ℝ (fun s ↦ F s y) t 1‖ ≤ M ∧
      ‖fderiv ℝ (F t) y‖ ≤ M ∧
      ‖fderiv ℝ (fun s ↦ fderiv ℝ (F s) y) t 1‖ ≤ M ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (F t) w) y‖ ≤ M := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hF_cd : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ U) :=
    hF_an.contDiffOn hopen.uniqueDiffOn
  have hDF_cd : ContDiffOn ℝ ⊤ (fderiv ℝ (Function.uncurry F)) (univ ×ˢ U) :=
    hF_cd.fderiv_of_isOpen hopen le_top
  have hD2F_cont := hDF_cd.continuousOn_fderiv_of_isOpen hopen le_top
  have hDF_cont := hF_cd.continuousOn_fderiv_of_isOpen hopen le_top
  let inrCLM : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let postInr : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ContinuousLinearMap.precomp (ℝ × ℝ) inrCLM
  have hF_diff : ∀ t y, y ∈ U → DifferentiableAt ℝ (Function.uncurry F) (t, y) := fun t y hy ↦
    ((hF_cd.differentiableOn (by simp)) (t, y) ⟨mem_univ t, hy⟩).differentiableAt
      (hopen.mem_nhds ⟨mem_univ t, hy⟩)
  have hDF_diff : ∀ t y, y ∈ U → DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t, y) :=
    fun t y hy ↦ ((hDF_cd.differentiableOn (by simp)) (t, y) ⟨mem_univ t, hy⟩).differentiableAt
      (hopen.mem_nhds ⟨mem_univ t, hy⟩)
  have h_dy : ∀ t y, y ∈ U →
      HasFDerivAt (fun w ↦ F t w) (postInr (fderiv ℝ (Function.uncurry F) (t, y))) y :=
    fun t y hy ↦ (hF_diff t y hy).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have h_eq_dy : ∀ t y, y ∈ U →
      fderiv ℝ (F t) y = postInr (fderiv ℝ (Function.uncurry F) (t, y)) :=
    fun t y hy ↦ (h_dy t y hy).fderiv
  have h_dt : ∀ t y, y ∈ U →
      HasDerivAt (fun s ↦ F s y) (fderiv ℝ (Function.uncurry F) (t, y) (1, 0)) t := by
    intro t y hy
    have hcomp : HasFDerivAt (Function.uncurry F ∘ fun e : ℝ ↦ (e, y))
        ((fderiv ℝ (Function.uncurry F) (t, y)).comp
          (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) t :=
      (hF_diff t y hy).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) t y)
    exact hcomp.hasDerivAt
  have h_eq_dt : ∀ t y, y ∈ U →
      fderiv ℝ (fun s ↦ F s y) t 1 = fderiv ℝ (Function.uncurry F) (t, y) (1, 0) :=
    fun t y hy ↦ (h_dt t y hy).deriv
  have h_dtdy : ∀ t y, y ∈ U →
      HasDerivAt (fun s ↦ fderiv ℝ (F s) y)
        (postInr (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y) (1, 0))) t := by
    intro t y hy
    have hev : (fun s ↦ fderiv ℝ (F s) y) =ᶠ[𝓝 t]
        (fun s ↦ postInr (fderiv ℝ (Function.uncurry F) (s, y))) :=
      Filter.Eventually.of_forall fun s ↦ h_eq_dy s y hy
    have hinner : HasFDerivAt (fun s ↦ fderiv ℝ (Function.uncurry F) (s, y))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp
          (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) t :=
      (hDF_diff t y hy).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) t y)
    have hcomp : HasDerivAt (fun s ↦ postInr (fderiv ℝ (Function.uncurry F) (s, y)))
        (postInr (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y) (1, 0))) t :=
      (postInr.hasFDerivAt.comp t hinner).hasDerivAt
    exact hcomp.congr_of_eventuallyEq hev
  have h_eq_dtdy : ∀ t y, y ∈ U →
      fderiv ℝ (fun s ↦ fderiv ℝ (F s) y) t 1 =
        postInr (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y) (1, 0)) :=
    fun t y hy ↦ (h_dtdy t y hy).deriv
  have h_dydy : ∀ t y, y ∈ U →
      HasFDerivAt (fun w ↦ fderiv ℝ (F t) w)
        (postInr.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM)) y := by
    intro t y hy
    have hev : (fun w ↦ fderiv ℝ (F t) w) =ᶠ[𝓝 y]
        (fun w ↦ postInr (fderiv ℝ (Function.uncurry F) (t, w))) := by
      filter_upwards [hU.mem_nhds hy] with w hw
      exact h_eq_dy t w hw
    have hcomp : HasFDerivAt (fun w ↦ postInr (fderiv ℝ (Function.uncurry F) (t, w)))
        (postInr.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM)) y :=
      postInr.hasFDerivAt.comp y
        ((hDF_diff t y hy).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y))
    exact hcomp.congr_of_eventuallyEq hev
  have h_eq_dydy : ∀ t y, y ∈ U →
      fderiv ℝ (fun w ↦ fderiv ℝ (F t) w) y =
        postInr.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM) :=
    fun t y hy ↦ (h_dydy t y hy).fderiv
  refine ⟨?_, ?_⟩
  · intro t y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h_eq_dt t y hy]; exact h_dt t y hy
    · rw [h_eq_dtdy t y hy]; exact h_dtdy t y hy
    · rw [h_eq_dy t y hy]; exact h_dy t y hy
    · rw [h_eq_dydy t y hy]; exact h_dydy t y hy
  · let K_prod : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) T ×ˢ K₂
    have hKp_comp : IsCompact K_prod := isCompact_Icc.prod hK₂
    have hKp_sub : K_prod ⊆ univ ×ˢ U := prod_mono (subset_univ _) hK₂U
    let φ_norm : ℝ × (ℝ × ℝ) → ℝ :=
      ((fun q ↦ ‖Function.uncurry F q‖) + fun q ↦ ‖fderiv ℝ (Function.uncurry F) q‖) +
        fun q ↦ ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) q‖
    have hφ_cont : ContinuousOn φ_norm K_prod := by
      dsimp [φ_norm]
      exact ((hF_cd.continuousOn.norm.add hDF_cont.norm).add hD2F_cont.norm).mono hKp_sub
    obtain ⟨M₀, hM₀⟩ := hKp_comp.exists_bound_of_continuousOn hφ_cont
    let e₁ : ℝ × (ℝ × ℝ) := ((1 : ℝ), (0 : ℝ × ℝ))
    let C_op : ℝ := 1 + ‖e₁‖ + ‖postInr‖ + ‖postInr‖ * ‖e₁‖ + ‖postInr‖ * ‖inrCLM‖
    refine ⟨max M₀ 0 * C_op, by positivity, fun t ht y hy ↦ ?_⟩
    have hq_mem : (t, y) ∈ K_prod := ⟨ht, hy⟩
    have hq_U : y ∈ U := hK₂U hy
    have hq_bound : φ_norm (t, y) ≤ max M₀ 0 := by
      have h1 := hM₀ (t, y) hq_mem
      rw [Real.norm_of_nonneg (by dsimp [φ_norm]; positivity)] at h1
      exact h1.trans (le_max_left _ _)
    have hb0 : ‖F t y‖ ≤ max M₀ 0 := by
      have : ‖F t y‖ ≤ φ_norm (t, y) := by
        dsimp [φ_norm]
        linarith [norm_nonneg (fderiv ℝ (Function.uncurry F) (t, y)),
          norm_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y))]
      exact this.trans hq_bound
    have hb1 : ‖fderiv ℝ (Function.uncurry F) (t, y)‖ ≤ max M₀ 0 := by
      have : ‖fderiv ℝ (Function.uncurry F) (t, y)‖ ≤ φ_norm (t, y) := by
        dsimp [φ_norm]; linarith [norm_nonneg (F t y),
          norm_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y))]
      exact this.trans hq_bound
    have hb2 : ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)‖ ≤ max M₀ 0 := by
      have : ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)‖ ≤ φ_norm (t, y) := by
        dsimp [φ_norm]; linarith [norm_nonneg (F t y),
          norm_nonneg (fderiv ℝ (Function.uncurry F) (t, y))]
      exact this.trans hq_bound
    have hC1 : 1 ≤ C_op := by
      dsimp [C_op]; linarith [norm_nonneg e₁, norm_nonneg postInr,
        mul_nonneg (norm_nonneg postInr) (norm_nonneg e₁),
        mul_nonneg (norm_nonneg postInr) (norm_nonneg inrCLM)]
    have hC2 : ‖e₁‖ ≤ C_op := by
      dsimp [C_op]; linarith [norm_nonneg postInr,
        mul_nonneg (norm_nonneg postInr) (norm_nonneg e₁),
        mul_nonneg (norm_nonneg postInr) (norm_nonneg inrCLM)]
    have hC3 : ‖postInr‖ ≤ C_op := by
      dsimp [C_op]; linarith [norm_nonneg e₁,
        mul_nonneg (norm_nonneg postInr) (norm_nonneg e₁),
        mul_nonneg (norm_nonneg postInr) (norm_nonneg inrCLM)]
    have hC4 : ‖postInr‖ * ‖e₁‖ ≤ C_op := by
      dsimp [C_op]; linarith [norm_nonneg e₁, norm_nonneg postInr,
        mul_nonneg (norm_nonneg postInr) (norm_nonneg inrCLM)]
    have hC5 : ‖postInr‖ * ‖inrCLM‖ ≤ C_op := by
      dsimp [C_op]; linarith [norm_nonneg e₁, norm_nonneg postInr,
        mul_nonneg (norm_nonneg postInr) (norm_nonneg e₁)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hb0.trans (le_mul_of_one_le_right (le_max_right _ _) hC1)
    · rw [h_eq_dt t y hq_U]
      calc ‖fderiv ℝ (Function.uncurry F) (t, y) e₁‖
          ≤ ‖fderiv ℝ (Function.uncurry F) (t, y)‖ * ‖e₁‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M₀ 0 * C_op := mul_le_mul hb1 hC2 (norm_nonneg _) (le_max_right _ _)
    · rw [h_eq_dy t y hq_U]
      calc ‖postInr (fderiv ℝ (Function.uncurry F) (t, y))‖
          ≤ ‖postInr‖ * ‖fderiv ℝ (Function.uncurry F) (t, y)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C_op * max M₀ 0 := mul_le_mul hC3 hb1 (norm_nonneg _) (by positivity)
        _ = max M₀ 0 * C_op := mul_comm _ _
    · rw [h_eq_dtdy t y hq_U]
      calc ‖postInr (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y) e₁)‖
          ≤ ‖postInr‖ * ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y) e₁‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖postInr‖ * (‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)‖ * ‖e₁‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg postInr)
        _ = ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)‖ *
              (‖postInr‖ * ‖e₁‖) := by ring
        _ ≤ max M₀ 0 * C_op := mul_le_mul hb2 hC4 (by positivity) (le_max_right _ _)
    · rw [h_eq_dydy t y hq_U]
      calc ‖postInr.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM)‖
          ≤ ‖postInr‖ * ‖(fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖postInr‖ * (‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)‖ * ‖inrCLM‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg postInr)
        _ = ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)‖ * (‖postInr‖ * ‖inrCLM‖) := by ring
        _ ≤ max M₀ 0 * C_op := mul_le_mul hb2 hC5 (by positivity) (le_max_right _ _)

/-- Partial-derivative formulas, `ContDiffOn` regularity, Schwarz symmetry bound, and uniform
derivative bounds on compact subsets `Icc 0 T ×ˢ K₃` for a vector field real-analytic on
`univ ×ˢ U`. -/
theorem analyticOnNhd_time_space_deriv_bounds {T : ℝ} {U K₃ : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK₃ : IsCompact K₃) (hK₃U : K₃ ⊆ U)
    {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hF_an : AnalyticOnNhd ℝ (Function.uncurry F) (univ ×ˢ U)) :
    (∀ t y, y ∈ U →
      HasDerivAt (fun s ↦ F s y) (fderiv ℝ (fun s ↦ F s y) t 1) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (F s) y) (fderiv ℝ (fun s ↦ fderiv ℝ (F s) y) t 1) t ∧
      HasFDerivAt (fun w ↦ F t w) (fderiv ℝ (F t) y) y ∧
      HasFDerivAt (fun w ↦ fderiv ℝ (F t) w) (fderiv ℝ (fun w ↦ fderiv ℝ (F t) w) y) y ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ F s w) t 1) y‖ ≤
        ‖fderiv ℝ (fun s ↦ fderiv ℝ (F s) y) t 1‖) ∧
    ContDiffOn ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2) (univ ×ˢ U) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (fun s ↦ F s q.2) q.1 1) (univ ×ˢ U) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (F q.1) q.2) (univ ×ˢ U) ∧
    ∃ M ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K₃,
      ‖F t y‖ ≤ M ∧
      ‖fderiv ℝ (fun s ↦ F s y) t 1‖ ≤ M ∧
      ‖fderiv ℝ (F t) y‖ ≤ M ∧
      ‖fderiv ℝ (fun s ↦ fderiv ℝ (F s) y) t 1‖ ≤ M ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (F t) w) y‖ ≤ M := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  let inrCLM : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let postInr : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ContinuousLinearMap.precomp (ℝ × ℝ) inrCLM
  let ev1 : ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ × ℝ))
  obtain ⟨hd, hbd⟩ := analyticOnNhd_partial_derivs_and_bounds (T := T) hU hK₃ hK₃U hF_an
  have hcd : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ U) :=
    hF_an.contDiffOn hopen.uniqueDiffOn
  have hDcd : ContDiffOn ℝ ⊤ (fderiv ℝ (Function.uncurry F)) (univ ×ˢ U) :=
    hcd.fderiv_of_isOpen hopen le_top
  have hdt_eq : EqOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (fun s ↦ F s q.2) q.1 1)
      (ev1 ∘ fderiv ℝ (Function.uncurry F)) (univ ×ˢ U) := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry F) (t, y) :=
      ((hcd.differentiableOn (by simp)) (t, y) ⟨mem_univ t, hy⟩).differentiableAt
        (hopen.mem_nhds ⟨mem_univ t, hy⟩)
    have hcomp : HasDerivAt (fun s ↦ F s y)
        (fderiv ℝ (Function.uncurry F) (t, y) (1, 0)) t := by
      simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) t y)).hasDerivAt
    exact hcomp.deriv
  have hdy_eq : EqOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (F q.1) q.2)
      (postInr ∘ fderiv ℝ (Function.uncurry F)) (univ ×ˢ U) := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry F) (t, y) :=
      ((hcd.differentiableOn (by simp)) (t, y) ⟨mem_univ t, hy⟩).differentiableAt
        (hopen.mem_nhds ⟨mem_univ t, hy⟩)
    exact (hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)).fderiv
  refine ⟨fun t y hyU ↦ ?_, hcd.of_le le_top,
    (ev1.contDiff.comp_contDiffOn hDcd).of_le le_top |>.congr hdt_eq,
    (postInr.contDiff.comp_contDiffOn hDcd).of_le le_top |>.congr hdy_eq, hbd⟩
  obtain ⟨d1, d2, d3, d4⟩ := hd t y hyU
  refine ⟨d1, d2, d3, d4, ?_⟩
  have hDdiff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t, y) :=
    ((hDcd.differentiableOn (by simp)) (t, y) ⟨mem_univ t, hyU⟩).differentiableAt
      (hopen.mem_nhds ⟨mem_univ t, hyU⟩)
  have heq1 : (fun w ↦ fderiv ℝ (fun s ↦ F s w) t 1) =ᶠ[𝓝 y]
      (fun w ↦ ev1 (fderiv ℝ (Function.uncurry F) (t, w))) := by
    filter_upwards [hU.mem_nhds hyU] with w hw
    exact hdt_eq (x := (t, w)) ⟨mem_univ t, hw⟩
  have hd_lhs : HasFDerivAt (fun w ↦ fderiv ℝ (fun s ↦ F s w) t 1)
      (ev1.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM)) y :=
    (ev1.hasFDerivAt.comp y
      (hDdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y))).congr_of_eventuallyEq heq1
  have heq2 : (fun s ↦ fderiv ℝ (F s) y) =ᶠ[𝓝 t]
      (fun s ↦ postInr (fderiv ℝ (Function.uncurry F) (s, y))) :=
    Filter.Eventually.of_forall fun s ↦ hdy_eq (x := (s, y)) ⟨mem_univ s, hyU⟩
  have hd_rhs : HasFDerivAt (fun s ↦ fderiv ℝ (F s) y)
      ((postInr.comp (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y))).comp
        (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) t :=
    (postInr.hasFDerivAt.comp t
      (hDdiff.hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) t y))).congr_of_eventuallyEq
      heq2
  rw [hd_lhs.fderiv, hd_rhs.fderiv]
  have heq_clm : ev1.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y)).comp inrCLM) =
      ((postInr.comp (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, y))).comp
        (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) 1 := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    exact ((hF_an (t, y) ⟨mem_univ t, hyU⟩).contDiffAt.isSymmSndFDerivAt_of_omega).eq
      (inrCLM w) ((1 : ℝ), (0 : ℝ × ℝ))
  rw [heq_clm]

/-- `C¹` joint regularity and exact time/spatial Fréchet derivative formulas for
`ODE.bogolyubovCorrector`, `ODE.bogolyubovTimeRem`, `ODE.bogolyubovSpaceFDeriv`, and
`ODE.fastOscHarmonicTerm` on `univ ×ˢ U`. -/
theorem bogolyubovCorrector_contDiff_and_derivs
    {omega₀ : ℝ} (hω_pos : 0 < omega₀) (m : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U)) :
    ∀ k ≥ 1,
      ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
        bogolyubovCorrector omega₀ m k A B q.1 q.2) (univ ×ˢ U) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
        bogolyubovTimeRem omega₀ m k A B q.1 q.2) (univ ×ˢ U) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
        bogolyubovSpaceFDeriv omega₀ m k A B q.1 q.2) (univ ×ˢ U) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
        fastOscHarmonicTerm omega₀ m k A B q.1 q.2) (univ ×ˢ U) ∧
      ∀ t y, y ∈ U →
        HasDerivAt (fun s ↦ bogolyubovCorrector omega₀ m k A B s y)
          (fastOscHarmonicTerm omega₀ m k A B t y +
            bogolyubovTimeRem omega₀ m k A B t y) t ∧
        HasFDerivAt (fun w ↦ bogolyubovCorrector omega₀ m k A B t w)
          (bogolyubovSpaceFDeriv omega₀ m k A B t y) y ∧
        HasFDerivAt (fun w ↦ fastOscHarmonicTerm omega₀ m k A B t w)
          (fastOscSpaceFDeriv omega₀ m k A B t y) y ∧
        HasFDerivAt (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w)
          (fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y) y ∧
        HasFDerivAt (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w)
          (fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y) y ∧
        HasFDerivAt (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w)
          (fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y) y ∧
        HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ bogolyubovCorrector omega₀ m k A B q.1 q.2)
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight
              (fastOscHarmonicTerm omega₀ m k A B t y +
                bogolyubovTimeRem omega₀ m k A B t y) +
            (bogolyubovSpaceFDeriv omega₀ m k A B t y).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, y) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hK_empty : IsCompact (∅ : Set (ℝ × ℝ)) := isCompact_empty
  have hA_props := fun j (hjm : j < m) ↦
    analyticOnNhd_time_space_deriv_bounds (T := 1) hU hK_empty (empty_subset _) (hA_an j hjm)
  have hB_props := fun j (hjm : j < m) ↦
    analyticOnNhd_time_space_deriv_bounds (T := 1) hU hK_empty (empty_subset _) (hB_an j hjm)
  intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have htrig_sin : ∀ j : ℕ, ContDiff ℝ 1
      (fun q : ℝ × (ℝ × ℝ) ↦ Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * q.1)) :=
    fun j ↦ Real.contDiff_sin.of_le le_top |>.comp (by fun_prop)
  have htrig_cos : ∀ j : ℕ, ContDiff ℝ 1
      (fun q : ℝ × (ℝ × ℝ) ↦ 1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * q.1)) :=
    fun j ↦ contDiff_const.sub (Real.contDiff_cos.of_le le_top |>.comp (by fun_prop))
  have htrig_cos0 : ∀ j : ℕ, ContDiff ℝ 1
      (fun q : ℝ × (ℝ × ℝ) ↦ Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * q.1)) :=
    fun j ↦ Real.contDiff_cos.of_le le_top |>.comp (by fun_prop)
  have hu_cd : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      bogolyubovCorrector omega₀ m k A B q.1 q.2) (univ ×ˢ U) := by
    refine (ContDiffOn.sum fun j hj ↦ ?_).const_smul _
    have hjm : j < m := Finset.mem_range.mp hj
    exact (((htrig_sin j).contDiffOn.smul ((hA_props j hjm).2.1.of_le (by norm_num))).add
      ((htrig_cos j).contDiffOn.smul ((hB_props j hjm).2.1.of_le (by norm_num)))).const_smul _
  have hEt_cd : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      bogolyubovTimeRem omega₀ m k A B q.1 q.2) (univ ×ˢ U) := by
    refine (ContDiffOn.sum fun j hj ↦ ?_).const_smul _
    have hjm : j < m := Finset.mem_range.mp hj
    exact (((htrig_sin j).contDiffOn.smul (hA_props j hjm).2.2.1).add
      ((htrig_cos j).contDiffOn.smul (hB_props j hjm).2.2.1)).const_smul _
  have hDu_cd : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      bogolyubovSpaceFDeriv omega₀ m k A B q.1 q.2) (univ ×ˢ U) := by
    refine (ContDiffOn.sum fun j hj ↦ ?_).const_smul _
    have hjm : j < m := Finset.mem_range.mp hj
    exact (((htrig_sin j).contDiffOn.smul (hA_props j hjm).2.2.2.1).add
      ((htrig_cos j).contDiffOn.smul (hB_props j hjm).2.2.2.1)).const_smul _
  have hF_cd : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      fastOscHarmonicTerm omega₀ m k A B q.1 q.2) (univ ×ˢ U) := by
    refine ContDiffOn.sum fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    exact ((htrig_cos0 j).contDiffOn.smul ((hA_props j hjm).2.1.of_le (by norm_num))).add
      ((htrig_sin j).contDiffOn.smul ((hB_props j hjm).2.1.of_le (by norm_num)))
  have hDF_cd : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      fastOscSpaceFDeriv omega₀ m k A B q.1 q.2) (univ ×ˢ U) := by
    refine ContDiffOn.sum fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    exact ((htrig_cos0 j).contDiffOn.smul (hA_props j hjm).2.2.2.1).add
      ((htrig_sin j).contDiffOn.smul (hB_props j hjm).2.2.2.1)
  refine ⟨hu_cd, hEt_cd, hDu_cd, hF_cd, fun t y hy ↦ ?_⟩
  have hq_nhds : (univ ×ˢ U) ∈ 𝓝 (t, y) := hopen.mem_nhds ⟨mem_univ t, hy⟩
  have hslice_diff : ∀ {F : ℝ × (ℝ × ℝ) → ℝ × ℝ},
      ContDiffOn ℝ 1 F (univ ×ˢ U) →
      HasFDerivAt (fun w ↦ F (t, w)) (fderiv ℝ (fun w ↦ F (t, w)) y) y := by
    intro F hF
    have h1 : ContDiffAt ℝ 1 (fun w ↦ F (t, w)) y :=
      (hF.contDiffAt hq_nhds).comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hslice_diff_clm : ∀ {F : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)},
      ContDiffOn ℝ 1 F (univ ×ˢ U) →
      HasFDerivAt (fun w ↦ F (t, w)) (fderiv ℝ (fun w ↦ F (t, w)) y) y := by
    intro F hF
    have h1 : ContDiffAt ℝ 1 (fun w ↦ F (t, w)) y :=
      (hF.contDiffAt hq_nhds).comp y (contDiffAt_const.prodMk contDiffAt_id)
    exact (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hdt_u : HasDerivAt (fun s ↦ bogolyubovCorrector omega₀ m k A B s y)
      (fastOscHarmonicTerm omega₀ m k A B t y + bogolyubovTimeRem omega₀ m k A B t y) t := by
    have hsum_d := hasDerivAt_finset_sum (Finset.range m)
      (fun j s ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * s) • A j s y +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * s)) • B j s y))
      (fun j ↦ ((k : ℝ) * omega₀) •
          (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t y +
            Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • B j t y) +
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
              fderiv ℝ (fun s ↦ A j s y) t 1 +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
              fderiv ℝ (fun s ↦ B j s y) t 1)) t (by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        let c : ℝ := ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀
        have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have harg : HasDerivAt (fun s ↦ c * s) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hsin : HasDerivAt (fun s ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t :=
          (Real.hasDerivAt_sin (c * t)).comp t harg
        have hcos : HasDerivAt (fun s ↦ 1 - Real.cos (c * s)) (Real.sin (c * t) * c) t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_sub
            ((Real.hasDerivAt_cos (c * t)).comp t harg)).congr_deriv (by ring)
        have hterm := (((hsin.smul ((hA_props j hjm).1 t y hy).1).add
          (hcos.smul ((hB_props j hjm).1 t y hy).1)).const_smul ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)))
        refine hterm.congr_deriv ?_
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul, c] <;> field_simp [hj_pos.ne'] <;> ring)
    refine (hsum_d.const_smul ((1 : ℝ) / ((k : ℝ) * omega₀))).congr_deriv ?_
    simp only [fastOscHarmonicTerm_apply, bogolyubovTimeRem]
    rw [Finset.sum_add_distrib, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
  have hdy_u : HasFDerivAt (fun w ↦ bogolyubovCorrector omega₀ m k A B t w)
      (bogolyubovSpaceFDeriv omega₀ m k A B t y) y := by
    refine (hasFDerivAt_finset_sum (Finset.range m)
      (fun j w ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t w +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • B j t w))
      (fun j ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) y +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • fderiv ℝ (B j t) y)) y
      fun j hj ↦ ?_).const_smul ((1 : ℝ) / ((k : ℝ) * omega₀))
    have hjm : j < m := Finset.mem_range.mp hj
    exact ((((hA_props j hjm).1 t y hy).2.2.1.const_smul
      (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t))).add
      (((hB_props j hjm).1 t y hy).2.2.1.const_smul
        (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)))).const_smul
      ((1 : ℝ) / ((j + 1 : ℕ) : ℝ))
  have hdy_F : HasFDerivAt (fun w ↦ fastOscHarmonicTerm omega₀ m k A B t w)
      (fastOscSpaceFDeriv omega₀ m k A B t y) y := by
    refine hasFDerivAt_finset_sum (Finset.range m)
      (fun j w ↦ Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • A j t w +
        Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • B j t w)
      (fun j ↦ Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) y +
        Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (B j t) y) y
      fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    exact (((hA_props j hjm).1 t y hy).2.2.1.const_smul
      (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t))).add
      (((hB_props j hjm).1 t y hy).2.2.1.const_smul
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)))
  have h_joint : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ bogolyubovCorrector omega₀ m k A B q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight
          (fastOscHarmonicTerm omega₀ m k A B t y + bogolyubovTimeRem omega₀ m k A B t y) +
        (bogolyubovSpaceFDeriv omega₀ m k A B t y).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, y) := by
    have h_raw := ((hu_cd.contDiffAt hq_nhds).differentiableAt one_ne_zero).hasFDerivAt
    refine h_raw.congr_fderiv (ContinuousLinearMap.ext fun ⟨ds, dy⟩ ↦ ?_)
    have hdecomp : (ds, dy) = ds • (1, (0 : ℝ × ℝ)) + ((0 : ℝ), dy) := by ext <;> simp
    have hleft : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ bogolyubovCorrector omega₀ m k A B q.1 q.2)
        (t, y) (1, 0) =
        fastOscHarmonicTerm omega₀ m k A B t y + bogolyubovTimeRem omega₀ m k A B t y := by
      have hc := (h_raw.comp t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) t y)).hasDerivAt
      exact hc.unique hdt_u
    have hright : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ bogolyubovCorrector omega₀ m k A B q.1 q.2)
        (t, y) (0, dy) = bogolyubovSpaceFDeriv omega₀ m k A B t y dy := by
      have hc := h_raw.comp y (hasFDerivAt_prodMk_right t y)
      exact congrArg (fun L ↦ L dy) (hc.unique hdy_u)
    conv_lhs => rw [hdecomp, map_add, map_smul, hleft, hright]
    simp
  exact ⟨hdt_u, hdy_u, hdy_F, hslice_diff hEt_cd, hslice_diff_clm hDu_cd,
    hslice_diff_clm hDF_cd, h_joint⟩

/-- Uniform `O(1 / k)` bounds for `ODE.bogolyubovCorrector`, `ODE.bogolyubovSpaceFDeriv`, and
`ODE.bogolyubovTimeRem`, together with `O(1)` spatial `C¹` bounds for `ODE.fastOscHarmonicTerm`
on any compact product `Icc 0 T ×ˢ K₃`. -/
theorem bogolyubovCorrector_bounds
    {T omega₀ : ℝ} (hω_pos : 0 < omega₀) (m : ℕ)
    {U K₃ : Set (ℝ × ℝ)} (hU : IsOpen U) (hK₃ : IsCompact K₃) (hK₃U : K₃ ⊆ U)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U)) :
    ∃ C_u ≥ 0, ∀ k ≥ 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K₃,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / (k : ℝ) ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / (k : ℝ) ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hA_props := fun j (hjm : j < m) ↦
    analyticOnNhd_time_space_deriv_bounds (T := T) hU hK₃ hK₃U (hA_an j hjm)
  have hB_props := fun j (hjm : j < m) ↦
    analyticOnNhd_time_space_deriv_bounds (T := T) hU hK₃ hK₃U (hB_an j hjm)
  have hex_M : ∀ j ∈ Finset.range m, ∃ M ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K₃,
      ‖A j t y‖ ≤ M ∧ ‖fderiv ℝ (fun s ↦ A j s y) t 1‖ ≤ M ∧ ‖fderiv ℝ (A j t) y‖ ≤ M ∧
      ‖fderiv ℝ (fun s ↦ fderiv ℝ (A j s) y) t 1‖ ≤ M ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y‖ ≤ M ∧
      ‖B j t y‖ ≤ M ∧ ‖fderiv ℝ (fun s ↦ B j s y) t 1‖ ≤ M ∧ ‖fderiv ℝ (B j t) y‖ ≤ M ∧
      ‖fderiv ℝ (fun s ↦ fderiv ℝ (B j s) y) t 1‖ ≤ M ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y‖ ≤ M := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    obtain ⟨MA, hMA0, hMA⟩ := (hA_props j hjm).2.2.2.2
    obtain ⟨MB, hMB0, hMB⟩ := (hB_props j hjm).2.2.2.2
    refine ⟨max MA MB, le_max_of_le_left hMA0, fun t ht y hy ↦ ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hMA t ht y hy
    obtain ⟨b1, b2, b3, b4, b5⟩ := hMB t ht y hy
    exact ⟨a1.trans (le_max_left _ _), a2.trans (le_max_left _ _), a3.trans (le_max_left _ _),
      a4.trans (le_max_left _ _), a5.trans (le_max_left _ _), b1.trans (le_max_right _ _),
      b2.trans (le_max_right _ _), b3.trans (le_max_right _ _), b4.trans (le_max_right _ _),
      b5.trans (le_max_right _ _)⟩
  choose! Mj hMj0 hMj using hex_M
  let M_max : ℝ := ∑ j ∈ Finset.range m, Mj j
  have hM_max0 : 0 ≤ M_max := Finset.sum_nonneg fun j hj ↦ hMj0 j hj
  let C_u : ℝ := (3 * M_max) * (1 + 1 / omega₀)
  refine ⟨C_u, by positivity, fun k hk t ht y hy ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hyU : y ∈ U := hK₃U hy
  have hsin_le : ∀ x : ℝ, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have h1cos_le : ∀ x : ℝ, |1 - Real.cos x| ≤ 2 := fun x ↦ by
    calc |1 - Real.cos x| ≤ |(1 : ℝ)| + |Real.cos x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (by norm_num) (Real.abs_cos_le_one x)
      _ = 2 := by norm_num
  have hinv_j : ∀ j : ℕ, |(1 : ℝ) / ((j + 1 : ℕ) : ℝ)| ≤ 1 := fun j ↦ by
    have hpos : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]; exact hpos
  have hscale : |(1 : ℝ) / ((k : ℝ) * omega₀)| * (3 * M_max) ≤ C_u / (k : ℝ) := by
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) / ((k : ℝ) * omega₀) * (3 * M_max) =
        ((3 * M_max) * (1 / omega₀)) / (k : ℝ) := by ring
    rw [h1]; gcongr; linarith
  have h3M : 3 * M_max ≤ C_u := by dsimp [C_u]; nlinarith [div_nonneg zero_le_one hω_pos.le]
  have hsum_3M_clm : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (fA fB : ℕ → G),
      (∀ j ∈ Finset.range m, ‖fA j‖ ≤ Mj j ∧ ‖fB j‖ ≤ Mj j) →
      ‖((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fA j +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • fB j)‖ ≤
        C_u / (k : ℝ) := by
    intro G _ _ fA fB hfb
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans hscale)
    calc ‖∑ j ∈ Finset.range m, _‖
        ≤ ∑ j ∈ Finset.range m,
            ‖((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
              (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fA j +
                (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • fB j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, (3 * Mj j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          let θ := ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t
          have h1 : ‖Real.sin θ • fA j + (1 - Real.cos θ) • fB j‖ ≤ 3 * Mj j := by
            calc ‖Real.sin θ • fA j + (1 - Real.cos θ) • fB j‖
                ≤ ‖Real.sin θ • fA j‖ + ‖(1 - Real.cos θ) • fB j‖ := norm_add_le _ _
              _ ≤ ‖Real.sin θ‖ * ‖fA j‖ + ‖1 - Real.cos θ‖ * ‖fB j‖ :=
                  add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
              _ ≤ 1 * Mj j + 2 * Mj j := add_le_add
                  (mul_le_mul (hsin_le θ) (hfb j hj).1 (norm_nonneg _) zero_le_one)
                  (mul_le_mul (h1cos_le θ) (hfb j hj).2 (norm_nonneg _) (by norm_num))
              _ = 3 * Mj j := by ring
          exact (norm_smul_le _ _).trans
            ((mul_le_mul (hinv_j j) h1 (norm_nonneg _) zero_le_one).trans (by ring_nf; rfl))
      _ = 3 * M_max := by dsimp [M_max]; rw [Finset.mul_sum]
  have hsum_2M_clm : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (fA fB : ℕ → G),
      (∀ j ∈ Finset.range m, ‖fA j‖ ≤ Mj j ∧ ‖fB j‖ ≤ Mj j) →
      ‖∑ j ∈ Finset.range m,
        (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fA j +
          Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fB j)‖ ≤ C_u := by
    intro G _ _ fA fB hfb
    calc ‖∑ j ∈ Finset.range m,
          (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fA j +
            Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fB j)‖
        ≤ ∑ j ∈ Finset.range m,
            ‖Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fA j +
              Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fB j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, (3 * Mj j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          let θ := ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t
          calc ‖Real.cos θ • fA j + Real.sin θ • fB j‖
              ≤ ‖Real.cos θ • fA j‖ + ‖Real.sin θ • fB j‖ := norm_add_le _ _
            _ ≤ ‖Real.cos θ‖ * ‖fA j‖ + ‖Real.sin θ‖ * ‖fB j‖ :=
                add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
            _ ≤ 1 * Mj j + 2 * Mj j := add_le_add
                (mul_le_mul (Real.abs_cos_le_one θ) (hfb j hj).1 (norm_nonneg _) zero_le_one)
                (mul_le_mul ((hsin_le θ).trans (by norm_num)) (hfb j hj).2
                  (norm_nonneg _) (by norm_num))
            _ = 3 * Mj j := by ring
      _ = 3 * M_max := by dsimp [M_max]; rw [Finset.mul_sum]
      _ ≤ C_u := h3M
  have hfd_Et : HasFDerivAt (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w)
      (((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
              fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ A j s w) t 1) y +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
              fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ B j s w) t 1) y)) y := by
    refine (hasFDerivAt_finset_sum (Finset.range m)
      (fun j w ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (fun s ↦ A j s w) t 1 +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
            fderiv ℝ (fun s ↦ B j s w) t 1))
      (fun j ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
            fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ A j s w) t 1) y +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
            fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ B j s w) t 1) y)) y
      fun j hj ↦ ?_).const_smul ((1 : ℝ) / ((k : ℝ) * omega₀))
    have hjm : j < m := Finset.mem_range.mp hj
    have h1A : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ (fun s ↦ A j s w) t 1) y :=
      ((hA_props j hjm).2.2.1.contDiffAt (hopen.mem_nhds ⟨mem_univ t, hyU⟩)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    have h1B : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ (fun s ↦ B j s w) t 1) y :=
      ((hB_props j hjm).2.2.1.contDiffAt (hopen.mem_nhds ⟨mem_univ t, hyU⟩)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (((h1A.differentiableAt one_ne_zero).hasFDerivAt.const_smul
      (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t))).add
      ((h1B.differentiableAt one_ne_zero).hasFDerivAt.const_smul
        (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)))).const_smul
      ((1 : ℝ) / ((j + 1 : ℕ) : ℝ))
  have hfd_Du : HasFDerivAt (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w)
      (((1 : ℝ) / ((k : ℝ) * omega₀)) • ∑ j ∈ Finset.range m,
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
          (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
              fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y +
            (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
              fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y)) y := by
    refine (hasFDerivAt_finset_sum (Finset.range m)
      (fun j w ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) w +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) • fderiv ℝ (B j t) w))
      (fun j ↦ ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) •
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
            fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y +
          (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)) •
            fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y)) y
      fun j hj ↦ ?_).const_smul ((1 : ℝ) / ((k : ℝ) * omega₀))
    have hjm : j < m := Finset.mem_range.mp hj
    exact ((((hA_props j hjm).1 t y hyU).2.2.2.1.const_smul
      (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t))).add
      (((hB_props j hjm).1 t y hyU).2.2.2.1.const_smul
        (1 - Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)))).const_smul
      ((1 : ℝ) / ((j + 1 : ℕ) : ℝ))
  have hfd_DF : HasFDerivAt (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w)
      (∑ j ∈ Finset.range m,
        (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
            fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y +
          Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
            fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y)) y := by
    refine hasFDerivAt_finset_sum (Finset.range m)
      (fun j w ↦ Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (A j t) w +
        Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) • fderiv ℝ (B j t) w)
      (fun j ↦ Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
          fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y +
        Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t) •
          fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y) y
      fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    exact (((hA_props j hjm).1 t y hyU).2.2.2.1.const_smul
      (Real.cos (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t))).add
      (((hB_props j hjm).1 t y hyU).2.2.2.1.const_smul
        (Real.sin (((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bogolyubovCorrector_apply]
    exact hsum_3M_clm (fun j ↦ A j t y) (fun j ↦ B j t y)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).1, (hMj j hj t ht y hy).2.2.2.2.2.1⟩
  · rw [bogolyubovSpaceFDeriv]
    exact hsum_3M_clm (fun j ↦ fderiv ℝ (A j t) y) (fun j ↦ fderiv ℝ (B j t) y)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).2.2.1, (hMj j hj t ht y hy).2.2.2.2.2.2.2.1⟩
  · rw [bogolyubovTimeRem]
    exact hsum_3M_clm (fun j ↦ fderiv ℝ (fun s ↦ A j s y) t 1)
      (fun j ↦ fderiv ℝ (fun s ↦ B j s y) t 1)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).2.1, (hMj j hj t ht y hy).2.2.2.2.2.2.1⟩
  · rw [hfd_Et.fderiv]
    refine hsum_3M_clm (fun j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ A j s w) t 1) y)
      (fun j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun s ↦ B j s w) t 1) y) fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    exact ⟨(((hA_props j hjm).1 t y hyU).2.2.2.2).trans (hMj j hj t ht y hy).2.2.2.1,
      (((hB_props j hjm).1 t y hyU).2.2.2.2).trans (hMj j hj t ht y hy).2.2.2.2.2.2.2.2.1⟩
  · rw [hfd_Du.fderiv]
    exact hsum_3M_clm (fun j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y)
      (fun j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).2.2.2.2.1, (hMj j hj t ht y hy).2.2.2.2.2.2.2.2.2⟩
  · rw [fastOscHarmonicTerm_apply]
    exact hsum_2M_clm (fun j ↦ A j t y) (fun j ↦ B j t y)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).1, (hMj j hj t ht y hy).2.2.2.2.2.1⟩
  · rw [fastOscSpaceFDeriv]
    exact hsum_2M_clm (fun j ↦ fderiv ℝ (A j t) y) (fun j ↦ fderiv ℝ (B j t) y)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).2.2.1, (hMj j hj t ht y hy).2.2.2.2.2.2.2.1⟩
  · rw [hfd_DF.fderiv]
    exact hsum_2M_clm (fun j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (A j t) w) y)
      (fun j ↦ fderiv ℝ (fun w ↦ fderiv ℝ (B j t) w) y)
      fun j hj ↦ ⟨(hMj j hj t ht y hy).2.2.2.2.1, (hMj j hj t ht y hy).2.2.2.2.2.2.2.2.2⟩

end CorrectorDerivsAndBounds

end ODE
