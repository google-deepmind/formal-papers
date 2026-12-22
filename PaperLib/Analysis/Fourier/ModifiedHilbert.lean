/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.SineCosineSeries

/-!
# Half-integer Fourier bases on `(0, T)` and the Steinbach–Zank modified Hilbert transformation

For `T > 0`, the half-integer frequencies `ω_k(T) = (2 k + 1) π / (2 T)` (`k ∈ ℕ`) are the square
roots of the eigenvalues of `-d²/dt²` on `(0, T)` with mixed Dirichlet–Neumann boundary conditions
`u(0) = u'(T) = 0` (sine modes) or Neumann–Dirichlet boundary conditions `u'(0) = u(T) = 0`
(cosine modes). Their `L²(0, T)`-normalized eigenfunctions
`s_k(t) = √(2 / T) sin (ω_k(T) t)` and `c_k(t) = √(2 / T) cos (ω_k(T) t)` form orthonormal Hilbert
bases of `L²(0, T)`.

The Steinbach–Zank modified Hilbert transformation `ℋ_T : L²(0, T) ≃ₗᵢ[ℝ] L²(0, T)` is the
unitary linear isometry sending each sine basis element `s_k` to the corresponding cosine basis
element `c_k`. Together with the forward and backward Volterra integration operators
`(I₀ f)(t) = ∫_0^t f(s) ds` and `(Ī_T f)(t) = -∫_t^T f(s) ds` on `L²(0, T)`, it satisfies
`I₀ c_k = ω_k(T)⁻¹ s_k` and `Ī_T s_k = -ω_k(T)⁻¹ c_k`, yielding exact diagonalization of the
symmetric positive-definite composite operator `ℋ_T ∘ I₀` in the half-integer cosine basis and
computing the exact operator norm `‖I₀‖ = ‖Ī_T‖ = 2 T / π`.

## Main declarations

* `MeasureTheory.halfIntFreq`: half-integer frequencies `ω_k(T) = (2 k + 1) π / (2 T)`.
* `MeasureTheory.halfIntSinFun`, `MeasureTheory.halfIntCosFun`: normalized half-integer sine and
  cosine functions on `ℝ`, with time-reversal symmetries `halfIntSinFun_sub` and
  `halfIntCosFun_sub`.
* `MeasureTheory.halfIntSinLp`, `MeasureTheory.halfIntCosLp`: canonical `Lp ℝ 2` elements on
  `volume.restrict (Set.Ioo 0 T)`.
* `MeasureTheory.orthonormal_halfIntSinLp`, `MeasureTheory.orthonormal_halfIntCosLp`:
  orthonormality of the half-integer sine and cosine systems in `L²(0, T)`.
* `MeasureTheory.ae_eq_zero_of_forall_integral_mul_sin_halfIntFreq_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_forall_integral_mul_cos_halfIntFreq_eq_zero`: `L²(0, T)`
  completeness of the half-integer sine and cosine systems.
* `MeasureTheory.halfIntSinBasis`, `MeasureTheory.halfIntCosBasis`: `HilbertBasis ℕ ℝ` instances
  on `Lp ℝ 2 (volume.restrict (Set.Ioo 0 T))`, with coefficient formulas
  `halfIntSinBasis_repr_apply`, `halfIntCosBasis_repr_apply`, unnormalized Fourier coefficients
  `halfIntSinCoeff`, `halfIntCosCoeff`, and Parseval identities.
* `MeasureTheory.modifiedHilbert`: the Steinbach–Zank modified Hilbert transformation
  `ℋ_T : Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo 0 T))`,
  with series expansion `hasSum_modifiedHilbert`.
* `MeasureTheory.volterraIntCLM`, `MeasureTheory.backwardVolterraIntCLM`: forward and backward
  Volterra integration operators on `L²(0, T)`, with basis actions, injectivity, adjointness
  `inner_volterraIntCLM_right`, exact operator norms `opNorm_volterraIntCLM` and
  `opNorm_backwardVolterraIntCLM`, and spectral diagonalization of
  `modifiedHilbert ∘ volterraIntCLM` (`inner_modifiedHilbert_volterraIntCLM`,
  `inner_self_modifiedHilbert_volterraIntCLM`,
  `inner_self_modifiedHilbert_volterraIntCLM_pos`).
* `MeasureTheory.modifiedHilbert_ne_id`,
  `MeasureTheory.inner_self_modifiedHilbert_volterraIntCLM_halfIntCosLp`,
  `MeasureTheory.opNorm_volterraIntCLM_one`: concrete witnesses.

## References

* Olaf Steinbach, Carolina Urzúa-Torres, Marco Zank, *Towards coercive boundary element methods
  for the wave equation*, arXiv:2106.01646 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Filter intervalIntegral
open scoped Real InnerProductSpace

namespace MeasureTheory

/-! ### Half-integer frequencies -/

section Frequencies

/-- The `k`-th half-integer angular frequency `((2 k + 1) π) / (2 T)` on `(0, T)`. -/
noncomputable def halfIntFreq (T : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + 1) * Real.pi) / (2 * T)

/-- Explicit formula for `MeasureTheory.halfIntFreq`. -/
theorem halfIntFreq_def (T : ℝ) (k : ℕ) :
    halfIntFreq T k = ((2 * (k : ℝ) + 1) * Real.pi) / (2 * T) := by
  rfl

@[simp]
theorem halfIntFreq_zero (T : ℝ) : halfIntFreq T 0 = Real.pi / (2 * T) := by
  simp [halfIntFreq]

/-- Positivity of `halfIntFreq T k` for `T > 0`. -/
theorem halfIntFreq_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < halfIntFreq T k := by
  unfold halfIntFreq
  positivity

/-- Nonvanishing of `halfIntFreq T k` for `T > 0`. -/
theorem halfIntFreq_ne_zero {T : ℝ} (hT : 0 < T) (k : ℕ) : halfIntFreq T k ≠ 0 :=
  (halfIntFreq_pos hT k).ne'

/-- Strict monotonicity of `k ↦ halfIntFreq T k` for `T > 0`. -/
theorem strictMono_halfIntFreq {T : ℝ} (hT : 0 < T) : StrictMono (halfIntFreq T) := by
  intro j k hjk
  unfold halfIntFreq
  have hjk' : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  gcongr

/-- Divergence of `halfIntFreq T k` to `+∞` as `k → ∞` for `T > 0`. -/
theorem tendsto_halfIntFreq_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (halfIntFreq T) atTop atTop := by
  have hrew : halfIntFreq T = fun k : ℕ ↦ (Real.pi / T) * (k : ℝ) + Real.pi / (2 * T) := by
    ext k
    unfold halfIntFreq
    field_simp [hT.ne']
  rw [hrew]
  exact (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop).atTop_add
    tendsto_const_nhds

/-- Cancellation identity `halfIntFreq T k * T = (k + 1 / 2) * π` for `T ≠ 0`. -/
theorem halfIntFreq_mul_self_cancel {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    halfIntFreq T k * T = ((k : ℝ) + 1 / 2) * Real.pi := by
  unfold halfIntFreq
  field_simp [hT]

/-- Lower bound `π / (2 T) ≤ halfIntFreq T k` for `T > 0`. -/
theorem pi_div_two_div_le_halfIntFreq {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Real.pi / (2 * T) ≤ halfIntFreq T k := by
  rw [← halfIntFreq_zero]
  exact (strictMono_halfIntFreq hT).monotone (Nat.zero_le k)

/-- Upper bound `(halfIntFreq T k)⁻¹ ≤ 2 T / π` for `T > 0`. -/
theorem inv_halfIntFreq_le {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (halfIntFreq T k)⁻¹ ≤ 2 * T / Real.pi := by
  have hinv := inv_anti₀ (by positivity) (pi_div_two_div_le_halfIntFreq hT k)
  rwa [inv_div] at hinv

end Frequencies

/-! ### Normalized half-integer sine and cosine functions -/

section TrigFunctions

/-- The `L²(0, T)`-normalized `k`-th half-integer sine function
`t ↦ √(2 / T) sin (((2 k + 1) π / (2 T)) t)`. -/
noncomputable def halfIntSinFun (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / T) * Real.sin (halfIntFreq T k * t)

/-- The `L²(0, T)`-normalized `k`-th half-integer cosine function
`t ↦ √(2 / T) cos (((2 k + 1) π / (2 T)) t)`. -/
noncomputable def halfIntCosFun (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / T) * Real.cos (halfIntFreq T k * t)

/-- Continuity of `halfIntSinFun T k`. -/
@[fun_prop]
theorem continuous_halfIntSinFun (T : ℝ) (k : ℕ) : Continuous (halfIntSinFun T k) := by
  unfold halfIntSinFun; fun_prop

/-- Continuity of `halfIntCosFun T k`. -/
@[fun_prop]
theorem continuous_halfIntCosFun (T : ℝ) (k : ℕ) : Continuous (halfIntCosFun T k) := by
  unfold halfIntCosFun; fun_prop

@[simp]
theorem halfIntSinFun_zero (T : ℝ) (k : ℕ) : halfIntSinFun T k 0 = 0 := by
  simp [halfIntSinFun]

@[simp]
theorem halfIntCosFun_zero (T : ℝ) (k : ℕ) : halfIntCosFun T k 0 = Real.sqrt (2 / T) := by
  simp [halfIntCosFun]

/-- Time-reversal identity mapping half-integer sine modes to signed half-integer cosine modes. -/
theorem halfIntSinFun_sub {T : ℝ} (hT : T ≠ 0) (k : ℕ) (t : ℝ) :
    halfIntSinFun T k (T - t) = (-1 : ℝ) ^ k * halfIntCosFun T k t := by
  unfold halfIntSinFun halfIntCosFun
  have harg : halfIntFreq T k * (T - t) = (Real.pi / 2 - halfIntFreq T k * t) + k * Real.pi := by
    rw [mul_sub, halfIntFreq_mul_self_cancel hT k]; ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]; ring

/-- Time-reversal identity mapping half-integer cosine modes to signed half-integer sine modes. -/
theorem halfIntCosFun_sub {T : ℝ} (hT : T ≠ 0) (k : ℕ) (t : ℝ) :
    halfIntCosFun T k (T - t) = (-1 : ℝ) ^ k * halfIntSinFun T k t := by
  unfold halfIntSinFun halfIntCosFun
  have harg : halfIntFreq T k * (T - t) = (Real.pi / 2 - halfIntFreq T k * t) + k * Real.pi := by
    rw [mul_sub, halfIntFreq_mul_self_cancel hT k]; ring
  rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub]; ring

/-- Right-endpoint Dirichlet condition `halfIntCosFun T k T = 0` for `T ≠ 0`. -/
theorem halfIntCosFun_self {T : ℝ} (hT : T ≠ 0) (k : ℕ) : halfIntCosFun T k T = 0 := by
  simpa using halfIntCosFun_sub hT k 0

/-- Right-endpoint value `halfIntSinFun T k T = (-1) ^ k * √(2 / T)` for `T ≠ 0`. -/
theorem halfIntSinFun_self {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    halfIntSinFun T k T = (-1 : ℝ) ^ k * Real.sqrt (2 / T) := by
  simpa using halfIntSinFun_sub hT k 0

/-- Pointwise derivative `d/dt (halfIntSinFun T k t) = halfIntFreq T k * halfIntCosFun T k t`. -/
theorem hasDerivAt_halfIntSinFun (T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (halfIntSinFun T k) (halfIntFreq T k * halfIntCosFun T k t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ halfIntFreq T k * s) (halfIntFreq T k) t := by
    simpa using (hasDerivAt_id t).const_mul (halfIntFreq T k)
  have h3 := ((Real.hasDerivAt_sin (halfIntFreq T k * t)).comp t h1).const_mul (Real.sqrt (2 / T))
  rwa [show Real.sqrt (2 / T) * (Real.cos (halfIntFreq T k * t) * halfIntFreq T k) =
    halfIntFreq T k * halfIntCosFun T k t by unfold halfIntCosFun; ring] at h3

/-- Pointwise derivative `d/dt (halfIntCosFun T k t) = -(halfIntFreq T k * halfIntSinFun T k t)`. -/
theorem hasDerivAt_halfIntCosFun (T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (halfIntCosFun T k) (-(halfIntFreq T k * halfIntSinFun T k t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ halfIntFreq T k * s) (halfIntFreq T k) t := by
    simpa using (hasDerivAt_id t).const_mul (halfIntFreq T k)
  have h3 := ((Real.hasDerivAt_cos (halfIntFreq T k * t)).comp t h1).const_mul (Real.sqrt (2 / T))
  rwa [show Real.sqrt (2 / T) * (-Real.sin (halfIntFreq T k * t) * halfIntFreq T k) =
    -(halfIntFreq T k * halfIntSinFun T k t) by unfold halfIntSinFun; ring] at h3

/-- Square-integrability of `halfIntSinFun T k` on `(0, T)`. -/
theorem memLp_halfIntSinFun {T : ℝ} (hT : 0 < T) (k : ℕ) :
    MemLp (halfIntSinFun T k) 2 (volume.restrict (Ioo 0 T)) := by
  have hpos : 0 < Real.sqrt (2 / T) := Real.sqrt_pos.mpr (div_pos zero_lt_two hT)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound (continuous_halfIntSinFun T k).aestronglyMeasurable (Real.sqrt (2 / T)) ?_
  filter_upwards with t
  rw [halfIntSinFun, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  exact mul_le_of_le_one_right hpos.le (Real.abs_sin_le_one _)

/-- Square-integrability of `halfIntCosFun T k` on `(0, T)`. -/
theorem memLp_halfIntCosFun {T : ℝ} (hT : 0 < T) (k : ℕ) :
    MemLp (halfIntCosFun T k) 2 (volume.restrict (Ioo 0 T)) := by
  have hpos : 0 < Real.sqrt (2 / T) := Real.sqrt_pos.mpr (div_pos zero_lt_two hT)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound (continuous_halfIntCosFun T k).aestronglyMeasurable (Real.sqrt (2 / T)) ?_
  filter_upwards with t
  rw [halfIntCosFun, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  exact mul_le_of_le_one_right hpos.le (Real.abs_cos_le_one _)

/-- The `k`-th normalized half-integer sine mode as an element of `L²(0, T)`. -/
noncomputable def halfIntSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_halfIntSinFun hT k).toLp (halfIntSinFun T k)

/-- The `k`-th normalized half-integer cosine mode as an element of `L²(0, T)`. -/
noncomputable def halfIntCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_halfIntCosFun hT k).toLp (halfIntCosFun T k)

/-- Almost-everywhere representative of `halfIntSinLp hT k` on `(0, T)`. -/
theorem coeFn_halfIntSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (halfIntSinLp hT k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] halfIntSinFun T k :=
  (memLp_halfIntSinFun hT k).coeFn_toLp

/-- Almost-everywhere representative of `halfIntCosLp hT k` on `(0, T)`. -/
theorem coeFn_halfIntCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (halfIntCosLp hT k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] halfIntCosFun T k :=
  (memLp_halfIntCosFun hT k).coeFn_toLp

end TrigFunctions

/-! ### Exact orthonormality on `(0, T)` -/

section Orthonormality

private theorem integral_cos_int_mul_pi_div {T : ℝ} (hT : 0 < T) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos ((m : ℝ) * Real.pi / T * t) = 0 := by
  have hc : (m : ℝ) * Real.pi / T ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hT.ne'
  have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) hc (a := 0) (b := T)
  rw [mul_zero, div_mul_cancel₀ _ hT.ne', integral_cos, Real.sin_zero, sub_zero,
    Real.sin_int_mul_pi, smul_zero] at h
  exact h

/-- Exact `L²(0, T)` orthonormality of the normalized half-integer sine functions. -/
theorem integral_halfIntSinFun_mul {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ∫ t in (0 : ℝ)..T, halfIntSinFun T k t * halfIntSinFun T l t = if k = l then 1 else 0 := by
  have hfactor : ∀ t : ℝ, halfIntSinFun T k t * halfIntSinFun T l t =
      (2 / T) * (Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * t)) := fun t ↦ by
    unfold halfIntSinFun
    calc
      Real.sqrt (2 / T) * Real.sin (halfIntFreq T k * t) *
          (Real.sqrt (2 / T) * Real.sin (halfIntFreq T l * t))
        = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
          (Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * t)) := by ring
      _ = (2 / T) * (Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * t)) := by
          rw [Real.mul_self_sqrt (by positivity)]
  simp_rw [hfactor, intervalIntegral.integral_const_mul]
  have hdiff : halfIntFreq T k - halfIntFreq T l = (((k : ℤ) - l : ℤ) : ℝ) * Real.pi / T := by
    unfold halfIntFreq; push_cast; field_simp [hT.ne']; ring
  have hsum : halfIntFreq T k + halfIntFreq T l = (((k : ℤ) + l + 1 : ℤ) : ℝ) * Real.pi / T := by
    unfold halfIntFreq; push_cast; field_simp [hT.ne']; ring
  have htrig : ∀ t : ℝ,
      Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * t) =
        (Real.cos ((((k : ℤ) - l : ℤ) : ℝ) * Real.pi / T * t) -
          Real.cos ((((k : ℤ) + l + 1 : ℤ) : ℝ) * Real.pi / T * t)) / 2 := fun t ↦ by
    rw [← hdiff, ← hsum, sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [htrig, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((((k : ℤ) - l : ℤ) : ℝ) * Real.pi / T * t)) volume 0 T :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((((k : ℤ) + l + 1 : ℤ) : ℝ) * Real.pi / T * t)) volume 0 T :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,
    integral_cos_int_mul_pi_div hT (m := (k : ℤ) + l + 1) (by omega), sub_zero]
  by_cases hkl : k = l
  · subst hkl; simp [hT.ne']
  · simp only [hkl, ↓reduceIte]
    rw [integral_cos_int_mul_pi_div hT (m := (k : ℤ) - l) (by omega)]; simp

/-- Exact `L²(0, T)` orthonormality of the normalized half-integer cosine functions. -/
theorem integral_halfIntCosFun_mul {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ∫ t in (0 : ℝ)..T, halfIntCosFun T k t * halfIntCosFun T l t = if k = l then 1 else 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ halfIntCosFun T k t * halfIntCosFun T l t) T (a := 0) (b := T)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  have hpt : ∀ t : ℝ, halfIntCosFun T k (T - t) * halfIntCosFun T l (T - t) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ l) * (halfIntSinFun T k t * halfIntSinFun T l t) := fun t ↦ by
    rw [halfIntCosFun_sub hT.ne' k t, halfIntCosFun_sub hT.ne' l t]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul, integral_halfIntSinFun_mul hT k l]
  by_cases hkl : k = l
  · subst hkl; simp [← mul_pow]
  · simp [hkl]

/-- The `L²(0, T)` inner product expressed as an interval integral over `0..T`. -/
theorem inner_eq_intervalIntegral_L2 {T : ℝ} (hT : 0 < T)
    (u v : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..T, u t * v t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [mul_comm]

/-- Inner product of two normalized half-integer sine modes in `L²(0, T)`. -/
theorem inner_halfIntSinLp {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ⟪halfIntSinLp hT k, halfIntSinLp hT l⟫_ℝ = if k = l then 1 else 0 := by
  rw [inner_eq_intervalIntegral_L2 hT, ← integral_halfIntSinFun_mul hT k l,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfIntSinLp hT k, coeFn_halfIntSinLp hT l] with t htk htl
  rw [htk, htl]

/-- Inner product of two normalized half-integer cosine modes in `L²(0, T)`. -/
theorem inner_halfIntCosLp {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ⟪halfIntCosLp hT k, halfIntCosLp hT l⟫_ℝ = if k = l then 1 else 0 := by
  rw [inner_eq_intervalIntegral_L2 hT, ← integral_halfIntCosFun_mul hT k l,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfIntCosLp hT k, coeFn_halfIntCosLp hT l] with t htk htl
  rw [htk, htl]

/-- The normalized half-integer sine modes form an orthonormal family in `L²(0, T)`. -/
theorem orthonormal_halfIntSinLp {T : ℝ} (hT : 0 < T) : Orthonormal ℝ (halfIntSinLp hT) :=
  orthonormal_iff_ite.mpr (inner_halfIntSinLp hT)

/-- The normalized half-integer cosine modes form an orthonormal family in `L²(0, T)`. -/
theorem orthonormal_halfIntCosLp {T : ℝ} (hT : 0 < T) : Orthonormal ℝ (halfIntCosLp hT) :=
  orthonormal_iff_ite.mpr (inner_halfIntCosLp hT)

end Orthonormality

/-! ### Completeness and Hilbert bases in `L²(0, T)` -/

section Completeness

private noncomputable def evenReflectRight (T : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact (Iic T).piecewise g fun t ↦ g (2 * T - t)

private theorem evenReflectRight_of_le {T : ℝ} {g : ℝ → ℝ} {t : ℝ} (ht : t ≤ T) :
    evenReflectRight T g t = g t := by
  classical
  rw [evenReflectRight, Set.piecewise_eq_of_mem _ _ _ (by simpa using ht)]

private theorem evenReflectRight_of_gt {T : ℝ} {g : ℝ → ℝ} {t : ℝ} (ht : T < t) :
    evenReflectRight T g t = g (2 * T - t) := by
  classical
  rw [evenReflectRight, Set.piecewise_eq_of_notMem _ _ _ (by simpa using ht)]

private theorem memLp_evenReflectRight {T : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    MemLp (evenReflectRight T g) 2 (volume.restrict (Ioc 0 (2 * T))) := by
  classical
  have hset1 : Iic T ∩ Ioc 0 (2 * T) = Ioc 0 T := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ht ↦ ⟨ht.2.1, ht.1⟩, fun ht ↦ ⟨ht.2, ht.1, by linarith [ht.2]⟩⟩
  have hset2 : (Iic T)ᶜ ∩ Ioc 0 (2 * T) = Ioc T (2 * T) := by
    ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Ioc]
    exact ⟨fun ht ↦ ⟨ht.1, ht.2.2⟩, fun ht ↦ ⟨ht.1, by linarith [ht.1], ht.2⟩⟩
  unfold evenReflectRight
  refine MemLp.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Iic, hset1,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hg
  · rw [Measure.restrict_restrict measurableSet_Iic.compl, hset2]
    have hmp : MeasurePreserving (fun t : ℝ ↦ 2 * T - t) (volume.restrict (Ioc T (2 * T)))
        (volume.restrict (Ico 0 T)) := by
      have h := ((volume : Measure ℝ).measurePreserving_sub_left (2 * T)).restrict_preimage
        (measurableSet_Ico (a := 0) (b := T))
      rwa [preimage_const_sub_Ico, sub_zero, show 2 * T - T = T by ring] at h
    have hg' : MemLp g 2 (volume.restrict (Ico 0 T)) := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact hg'.comp_measurePreserving hmp

private theorem integral_evenReflectRight_mul {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {F : ℝ → ℝ} (hFc : Continuous F) :
    ∫ t in (0 : ℝ)..(2 * T), evenReflectRight T g t * F t =
      ∫ t in (0 : ℝ)..T, g t * (F t + F (2 * T - t)) := by
  have hgIoc : MemLp g 2 (volume.restrict (Ioc 0 T)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hgi : IntervalIntegrable g volume 0 T := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hgIoc.integrable one_le_two)
  have hgi' : IntervalIntegrable (fun t : ℝ ↦ g (2 * T - t)) volume T (2 * T) := by
    simpa [sub_zero, show 2 * T - T = T by ring] using (hgi.comp_sub_left (2 * T)).symm
  have hleft : ∫ t in (0 : ℝ)..T, evenReflectRight T g t * F t = ∫ t in (0 : ℝ)..T, g t * F t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht; rw [evenReflectRight_of_le ht.2]
  have hright : ∫ t in T..(2 * T), evenReflectRight T g t * F t =
      ∫ t in (0 : ℝ)..T, g t * F (2 * T - t) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ g (2 * T - t) * F t) (2 * T) (a := 0) (b := T)
    simp only [sub_zero, sub_sub_cancel, show 2 * T - T = T by ring] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le (by linarith)] at ht; rw [evenReflectRight_of_gt ht.1]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ g t * F t) volume 0 T :=
    hgi.mul_continuousOn hFc.continuousOn
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ g t * F (2 * T - t)) volume 0 T :=
    hgi.mul_continuousOn (hFc.comp (continuous_const.sub continuous_id)).continuousOn
  have hintL : IntervalIntegrable (fun t : ℝ ↦ evenReflectRight T g t * F t) volume 0 T := by
    refine hint1.congr_ae ?_
    rw [uIoc_of_le hT.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [evenReflectRight_of_le ht.2]
  have hintR : IntervalIntegrable (fun t : ℝ ↦ evenReflectRight T g t * F t) volume T (2 * T) := by
    refine (hgi'.mul_continuousOn hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [evenReflectRight_of_gt ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
    ← intervalIntegral.integral_add hint1 hint2]
  congr 1 with t; ring

/-- **Completeness of the half-integer sine system in `L²(0, T)`.** Any function square integrable
on `(0, T)` orthogonal to `sin (ω_k(T) t)` for all `k ∈ ℕ` vanishes a.e. on `(0, T)`. -/
theorem ae_eq_zero_of_forall_integral_mul_sin_halfIntFreq_eq_zero {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, g t * Real.sin (halfIntFreq T k * t) = 0) :
    g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hExtOrth : ∀ m : ℕ, 0 < m →
      ∫ t in (0 : ℝ)..(2 * T),
        evenReflectRight T g t * Real.sin (m * Real.pi * (t - 0) / (2 * T - 0)) = 0 := fun m ↦
    fun _ ↦ by
    rw [integral_evenReflectRight_mul hT hg (by fun_prop)]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · have hpt : ∀ t : ℝ,
          Real.sin ((j + j : ℕ) * Real.pi * (t - 0) / (2 * T - 0)) +
            Real.sin ((j + j : ℕ) * Real.pi * (2 * T - t - 0) / (2 * T - 0)) = 0 := fun t ↦ by
        have harg : ((j + j : ℕ) : ℝ) * Real.pi * (2 * T - t - 0) / (2 * T - 0) =
            ((2 * j : ℕ) : ℝ) * Real.pi -
              ((j + j : ℕ) : ℝ) * Real.pi * (t - 0) / (2 * T - 0) := by
          push_cast; simp only [sub_zero]; field_simp [hT.ne']; ring
        rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        simp [pow_mul]
      simp_rw [hpt, mul_zero, intervalIntegral.integral_zero]
    · have hpt : ∀ t : ℝ,
          g t * (Real.sin ((2 * k + 1 : ℕ) * Real.pi * (t - 0) / (2 * T - 0)) +
            Real.sin ((2 * k + 1 : ℕ) * Real.pi * (2 * T - t - 0) / (2 * T - 0))) =
            2 * (g t * Real.sin (halfIntFreq T k * t)) := fun t ↦ by
        have h1 : ((2 * k + 1 : ℕ) : ℝ) * Real.pi * (t - 0) / (2 * T - 0) =
            halfIntFreq T k * t := by
          unfold halfIntFreq; push_cast; simp only [sub_zero]; field_simp [hT.ne']
        have h2 : ((2 * k + 1 : ℕ) : ℝ) * Real.pi * (2 * T - t - 0) / (2 * T - 0) =
            ((2 * k + 1 : ℕ) : ℝ) * Real.pi - halfIntFreq T k * t := by
          unfold halfIntFreq; push_cast; simp only [sub_zero]; field_simp [hT.ne']
        rw [h1, h2, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        simp [pow_succ, pow_mul]; ring
      simp_rw [hpt, intervalIntegral.integral_const_mul, h k, mul_zero]
  have : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * T))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hExtZero : evenReflectRight T g =ᵐ[volume.restrict (Ioc 0 (2 * T))] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      ((memLp_evenReflectRight hg).integrable one_le_two) hExtOrth
  have hsub : Ioo 0 T ⊆ Ioc 0 (2 * T) := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hExtZero,
    ae_restrict_mem measurableSet_Ioo] with t ht htm
  rwa [Pi.zero_apply, evenReflectRight_of_le htm.2.le] at ht

/-- **Completeness of the half-integer cosine system in `L²(0, T)`.** Any function square
integrable on `(0, T)` orthogonal to `cos (ω_k(T) t)` for all `k ∈ ℕ` vanishes a.e. on `(0, T)`. -/
theorem ae_eq_zero_of_forall_integral_mul_cos_halfIntFreq_eq_zero {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, g t * Real.cos (halfIntFreq T k * t) = 0) :
    g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ T - t) (volume.restrict (Ioo 0 T))
      (volume.restrict (Ioo 0 T)) := by
    have h1 := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := T))
    rwa [preimage_const_sub_Ioo, sub_self, sub_zero] at h1
  have hRevOrth : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..T, g (T - t) * Real.sin (halfIntFreq T k * t) = 0 := by
    intro k
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ g (T - t) * Real.sin (halfIntFreq T k * t)) T (a := 0) (b := T)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [← hsub]
    have hsin : ∀ t : ℝ, Real.sin (halfIntFreq T k * (T - t)) =
        (-1 : ℝ) ^ k * Real.cos (halfIntFreq T k * t) := fun t ↦ by
      rw [show halfIntFreq T k * (T - t) = (Real.pi / 2 - halfIntFreq T k * t) + k * Real.pi by
        rw [mul_sub, halfIntFreq_mul_self_cancel hT.ne' k]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]
    simp_rw [hsin, ← mul_assoc, mul_comm (g _) ((-1 : ℝ) ^ k), mul_assoc,
      intervalIntegral.integral_const_mul, h k, mul_zero]
  have hRevZero := ae_eq_zero_of_forall_integral_mul_sin_halfIntFreq_eq_zero hT
    (hg.comp_measurePreserving hmp) hRevOrth
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hRevZero] with t ht
  simpa [sub_sub_cancel] using ht

/-- The orthonormal Hilbert basis of `L²(0, T)` formed by the normalized half-integer sine
modes `s_k(t) = √(2 / T) sin (((2 k + 1) π / (2 T)) t)`. -/
noncomputable def halfIntSinBasis {T : ℝ} (hT : 0 < T) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 T))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_halfIntSinLp hT) <| by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    have horth : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, u t * Real.sin (halfIntFreq T k * t) = 0 := by
      intro k
      have hk := hu (halfIntSinLp hT k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [real_inner_comm, inner_eq_intervalIntegral_L2 hT] at hk
      have heq : ∫ t in (0 : ℝ)..T, u t * halfIntSinLp hT k t =
          Real.sqrt (2 / T) * ∫ t in (0 : ℝ)..T, u t * Real.sin (halfIntFreq T k * t) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_halfIntSinLp hT k] with t ht
        rw [ht, halfIntSinFun]; ring
      rw [heq, mul_eq_zero] at hk
      exact hk.resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Lp.ext ((ae_eq_zero_of_forall_integral_mul_sin_halfIntFreq_eq_zero hT
      (Lp.memLp u) horth).trans (Lp.coeFn_zero _ _ _).symm)

/-- The orthonormal Hilbert basis of `L²(0, T)` formed by the normalized half-integer cosine
modes `c_k(t) = √(2 / T) cos (((2 k + 1) π / (2 T)) t)`. -/
noncomputable def halfIntCosBasis {T : ℝ} (hT : 0 < T) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 T))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_halfIntCosLp hT) <| by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    have horth : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, u t * Real.cos (halfIntFreq T k * t) = 0 := by
      intro k
      have hk := hu (halfIntCosLp hT k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [real_inner_comm, inner_eq_intervalIntegral_L2 hT] at hk
      have heq : ∫ t in (0 : ℝ)..T, u t * halfIntCosLp hT k t =
          Real.sqrt (2 / T) * ∫ t in (0 : ℝ)..T, u t * Real.cos (halfIntFreq T k * t) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_halfIntCosLp hT k] with t ht
        rw [ht, halfIntCosFun]; ring
      rw [heq, mul_eq_zero] at hk
      exact hk.resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Lp.ext ((ae_eq_zero_of_forall_integral_mul_cos_halfIntFreq_eq_zero hT
      (Lp.memLp u) horth).trans (Lp.coeFn_zero _ _ _).symm)

@[simp]
theorem halfIntSinBasis_apply {T : ℝ} (hT : 0 < T) (k : ℕ) :
    halfIntSinBasis hT k = halfIntSinLp hT k := by
  simp [halfIntSinBasis]

@[simp]
theorem halfIntCosBasis_apply {T : ℝ} (hT : 0 < T) (k : ℕ) :
    halfIntCosBasis hT k = halfIntCosLp hT k := by
  simp [halfIntCosBasis]

/-- Integral representation of the `k`-th normalized half-integer sine coefficient. -/
theorem halfIntSinBasis_repr_apply {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntSinBasis hT).repr u k = ∫ t in (0 : ℝ)..T, u t * halfIntSinFun T k t := by
  rw [HilbertBasis.repr_apply_apply, halfIntSinBasis_apply, real_inner_comm,
    inner_eq_intervalIntegral_L2 hT, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfIntSinLp hT k] with t ht
  rw [ht]

/-- Integral representation of the `k`-th normalized half-integer cosine coefficient. -/
theorem halfIntCosBasis_repr_apply {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntCosBasis hT).repr u k = ∫ t in (0 : ℝ)..T, u t * halfIntCosFun T k t := by
  rw [HilbertBasis.repr_apply_apply, halfIntCosBasis_apply, real_inner_comm,
    inner_eq_intervalIntegral_L2 hT, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfIntCosLp hT k] with t ht
  rw [ht]

/-- Unnormalized half-integer Fourier sine coefficient
`u_k = (2 / T) ∫_0^T u(t) sin (ω_k(T) t) dt`. -/
noncomputable def halfIntSinCoeff (T : ℝ) (u : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, u t * Real.sin (halfIntFreq T k * t)

/-- Unnormalized half-integer Fourier cosine coefficient
`\bar{u}_k = (2 / T) ∫_0^T u(t) cos (ω_k(T) t) dt`. -/
noncomputable def halfIntCosCoeff (T : ℝ) (u : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, u t * Real.cos (halfIntFreq T k * t)

/-- Relation between unnormalized and normalized half-integer sine coefficients. -/
theorem halfIntSinCoeff_eq_sqrt_mul_repr {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    halfIntSinCoeff T u k = Real.sqrt (2 / T) * (halfIntSinBasis hT).repr u k := by
  rw [halfIntSinCoeff, halfIntSinBasis_repr_apply]
  simp_rw [show ∀ t : ℝ, u t * halfIntSinFun T k t =
    Real.sqrt (2 / T) * (u t * Real.sin (halfIntFreq T k * t)) from
    fun _ ↦ by unfold halfIntSinFun; ring]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

/-- Relation between unnormalized and normalized half-integer cosine coefficients. -/
theorem halfIntCosCoeff_eq_sqrt_mul_repr {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    halfIntCosCoeff T u k = Real.sqrt (2 / T) * (halfIntCosBasis hT).repr u k := by
  rw [halfIntCosCoeff, halfIntCosBasis_repr_apply]
  simp_rw [show ∀ t : ℝ, u t * halfIntCosFun T k t =
    Real.sqrt (2 / T) * (u t * Real.cos (halfIntFreq T k * t)) from
    fun _ ↦ by unfold halfIntCosFun; ring]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

/-- Parseval's identity in the normalized half-integer sine basis of `L²(0, T)`. -/
theorem hasSum_sq_halfIntSinBasis_repr {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun k ↦ ((halfIntSinBasis hT).repr u k) ^ 2) (‖u‖ ^ 2) := by
  have h := (halfIntSinBasis hT).hasSum_inner_mul_inner u u
  rw [real_inner_self_eq_norm_sq] at h
  have hfn : (fun i ↦ ⟪u, halfIntSinBasis hT i⟫_ℝ * ⟪halfIntSinBasis hT i, u⟫_ℝ) =
      fun k ↦ ((halfIntSinBasis hT).repr u k) ^ 2 := by
    ext k; rw [real_inner_comm (halfIntSinBasis hT k) u, HilbertBasis.repr_apply_apply, sq]
  rwa [hfn] at h

/-- Parseval's identity in the normalized half-integer cosine basis of `L²(0, T)`. -/
theorem hasSum_sq_halfIntCosBasis_repr {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun k ↦ ((halfIntCosBasis hT).repr u k) ^ 2) (‖u‖ ^ 2) := by
  have h := (halfIntCosBasis hT).hasSum_inner_mul_inner u u
  rw [real_inner_self_eq_norm_sq] at h
  have hfn : (fun i ↦ ⟪u, halfIntCosBasis hT i⟫_ℝ * ⟪halfIntCosBasis hT i, u⟫_ℝ) =
      fun k ↦ ((halfIntCosBasis hT).repr u k) ^ 2 := by
    ext k; rw [real_inner_comm (halfIntCosBasis hT k) u, HilbertBasis.repr_apply_apply, sq]
  rwa [hfn] at h

/-- Parseval's identity for the unnormalized half-integer sine coefficients on `(0, T)`. -/
theorem hasSum_sq_halfIntSinCoeff {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun k ↦ (halfIntSinCoeff T u k) ^ 2) ((2 / T) * ‖u‖ ^ 2) := by
  refine ((hasSum_sq_halfIntSinBasis_repr hT u).mul_left (2 / T)).congr_fun fun k ↦ ?_
  rw [halfIntSinCoeff_eq_sqrt_mul_repr hT u k, mul_pow, Real.sq_sqrt (by positivity)]

/-- Parseval's identity for the unnormalized half-integer cosine coefficients on `(0, T)`. -/
theorem hasSum_sq_halfIntCosCoeff {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun k ↦ (halfIntCosCoeff T u k) ^ 2) ((2 / T) * ‖u‖ ^ 2) := by
  refine ((hasSum_sq_halfIntCosBasis_repr hT u).mul_left (2 / T)).congr_fun fun k ↦ ?_
  rw [halfIntCosCoeff_eq_sqrt_mul_repr hT u k, mul_pow, Real.sq_sqrt (by positivity)]

end Completeness

/-! ### The Steinbach–Zank modified Hilbert transformation -/

section ModifiedHilbert

/-- The Steinbach–Zank modified Hilbert transformation `ℋ_T : L²(0, T) ≃ₗᵢ[ℝ] L²(0, T)`,
defined as the linear isometry equivalence sending each normalized half-integer sine mode `s_k`
to the corresponding normalized half-integer cosine mode `c_k`. -/
noncomputable def modifiedHilbert {T : ℝ} (hT : 0 < T) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (halfIntSinBasis hT).repr.trans (halfIntCosBasis hT).repr.symm

@[simp]
theorem halfIntCosBasis_repr_modifiedHilbert {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntCosBasis hT).repr (modifiedHilbert hT u) k = (halfIntSinBasis hT).repr u k := by
  simp [modifiedHilbert]

@[simp]
theorem halfIntSinBasis_repr_modifiedHilbert_symm {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntSinBasis hT).repr ((modifiedHilbert hT).symm u) k = (halfIntCosBasis hT).repr u k := by
  simp [modifiedHilbert]

@[simp]
theorem modifiedHilbert_halfIntSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    modifiedHilbert hT (halfIntSinLp hT k) = halfIntCosLp hT k := by
  apply (halfIntCosBasis hT).repr.injective
  ext j
  rw [halfIntCosBasis_repr_modifiedHilbert, ← halfIntSinBasis_apply hT k,
    ← halfIntCosBasis_apply hT k, HilbertBasis.repr_self, HilbertBasis.repr_self]

@[simp]
theorem modifiedHilbert_symm_halfIntCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (modifiedHilbert hT).symm (halfIntCosLp hT k) = halfIntSinLp hT k := by
  rw [LinearIsometryEquiv.symm_apply_eq, modifiedHilbert_halfIntSinLp]

/-- `L²(0, T)` Fourier-cosine series expansion of the Steinbach–Zank modified Hilbert transform. -/
theorem hasSum_modifiedHilbert {T : ℝ} (hT : 0 < T)
    (u : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun k ↦ (halfIntSinBasis hT).repr u k • halfIntCosLp hT k) (modifiedHilbert hT u) := by
  simpa only [halfIntCosBasis_repr_modifiedHilbert, halfIntCosBasis_apply] using
    (halfIntCosBasis hT).hasSum_repr (modifiedHilbert hT u)

end ModifiedHilbert

/-! ### Forward and backward Volterra integration and spectral diagonalization -/

section Volterra

private noncomputable def volterraFun (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s

private noncomputable def backwardVolterraFun (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∫ s in t..T, f s)

private theorem integrableOn_Icc_of_lp {T : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (f : ℝ → ℝ) (Icc 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  have hf : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Icc 0 T)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact Lp.memLp f
  exact hf.integrable one_le_two

private theorem integrableOn_Ioc_of_lp {T : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (f : ℝ → ℝ) (Ioc 0 T) volume :=
  (integrableOn_Icc_of_lp f).mono_set Ioc_subset_Icc_self

private theorem intervalIntegrable_of_lp {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (f : ℝ → ℝ) volume a b := by
  have hfull : IntervalIntegrable (f : ℝ → ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (integrableOn_Ioc_of_lp f)
  exact hfull.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) (by rwa [uIcc_of_le hT.le]))

private theorem integral_abs_le_sqrt_mul_norm {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ∫ s in Ioo 0 T, |f s| ≤ Real.sqrt T * ‖f‖ := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
    exact memLp_const 1
  have habs : MemLp (fun s : ℝ ↦ |f s|) 2 (volume.restrict (Ioo 0 T)) := (Lp.memLp f).norm
  have hcs := abs_real_inner_le_norm (h1.toLp (fun _ ↦ (1 : ℝ))) (habs.toLp (fun s ↦ |f s|))
  have hlhs : ⟪h1.toLp (fun _ ↦ (1 : ℝ)), habs.toLp (fun s ↦ |f s|)⟫_ℝ =
      ∫ s in Ioo 0 T, |f s| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, habs.coeFn_toLp] with s hs1 hs2
    rw [hs1, hs2]; simp
  have hn1 : ‖h1.toLp (fun _ ↦ (1 : ℝ))‖ = Real.sqrt T := by
    have hsq : ‖h1.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 = T := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ s in Ioo 0 T,
          inner ℝ (h1.toLp (fun _ ↦ (1 : ℝ)) s) (h1.toLp (fun _ ↦ (1 : ℝ)) s) =
          ∫ _ in Ioo 0 T, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp] with s hs; rw [hs]; simp
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hT.le,
        sub_zero]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hn2 : ‖habs.toLp (fun s ↦ |f s|)‖ = ‖f‖ := by
    have hsq : ‖habs.toLp (fun s ↦ |f s|)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [habs.coeFn_toLp] with s hs; rw [hs]; simp [sq_abs]
    nlinarith [norm_nonneg (habs.toLp (fun s ↦ |f s|)), norm_nonneg f]
  rw [hlhs, hn1, hn2] at hcs
  exact (le_abs_self _).trans hcs

private theorem abs_volterraFun_le {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    |volterraFun (f : ℝ → ℝ) t| ≤ Real.sqrt T * ‖f‖ := by
  let g : ℝ → ℝ := (f : ℝ → ℝ)
  have hrest : ∫ s in Ioc 0 T, |g s| = ∫ s in Ioo 0 T, |g s| := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  unfold volterraFun
  rw [intervalIntegral.integral_of_le ht.1.le]
  calc
    |∫ s in Ioc 0 t, g s| ≤ ∫ s in Ioc 0 t, |g s| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := g)
    _ ≤ ∫ s in Ioc 0 T, |g s| := by
      refine setIntegral_mono_set (integrableOn_Ioc_of_lp f).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      exact Eventually.of_forall (Ioc_subset_Ioc_right ht.2.le)
    _ = ∫ s in Ioo 0 T, |g s| := hrest
    _ ≤ Real.sqrt T * ‖f‖ := integral_abs_le_sqrt_mul_norm hT f

private theorem abs_backwardVolterraFun_le {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    |backwardVolterraFun T (f : ℝ → ℝ) t| ≤ Real.sqrt T * ‖f‖ := by
  let g : ℝ → ℝ := (f : ℝ → ℝ)
  have hrest : ∫ s in Ioc 0 T, |g s| = ∫ s in Ioo 0 T, |g s| := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  unfold backwardVolterraFun
  rw [abs_neg, intervalIntegral.integral_of_le ht.2.le]
  calc
    |∫ s in Ioc t T, g s| ≤ ∫ s in Ioc t T, |g s| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := g)
    _ ≤ ∫ s in Ioc 0 T, |g s| := by
      refine setIntegral_mono_set (integrableOn_Ioc_of_lp f).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      exact Eventually.of_forall (Ioc_subset_Ioc_left ht.1.le)
    _ = ∫ s in Ioo 0 T, |g s| := hrest
    _ ≤ Real.sqrt T * ‖f‖ := integral_abs_le_sqrt_mul_norm hT f

private theorem memLp_volterraFun {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    MemLp (volterraFun (f : ℝ → ℝ)) 2 (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  have hint : IntegrableOn (f : ℝ → ℝ) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT.le]; exact integrableOn_Icc_of_lp f
  have hcont := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hT.le] at hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (Real.sqrt T * ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa [Real.norm_eq_abs] using abs_volterraFun_le hT f ht

private theorem memLp_backwardVolterraFun {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    MemLp (backwardVolterraFun T (f : ℝ → ℝ)) 2 (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  have hint : IntegrableOn (f : ℝ → ℝ) (uIcc 0 T) volume := by
    rw [uIcc_of_le hT.le]; exact integrableOn_Icc_of_lp f
  have hcont := (intervalIntegral.continuousOn_primitive_interval_left hint).neg
  rw [uIcc_of_le hT.le] at hcont
  refine MemLp.of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (Real.sqrt T * ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa [Real.norm_eq_abs] using abs_backwardVolterraFun_le hT f ht

private theorem norm_toLp_le_of_bound {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Ioo 0 T, |g t| ≤ C) :
    ‖hg.toLp g‖ ≤ Real.sqrt T * C := by
  have hsq : ‖hg.toLp g‖ ^ 2 ≤ (Real.sqrt T * C) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ t in Ioo 0 T, inner ℝ (hg.toLp g t) (hg.toLp g t) =
        ∫ t in Ioo 0 T, (g t) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with t ht; rw [ht]; simp [sq]
    rw [hcongr]
    have hi : IntegrableOn (fun t : ℝ ↦ (g t) ^ 2) (Ioo 0 T) volume := by
      rw [IntegrableOn]; simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow' (p := 2)
    have hci : IntegrableOn (fun _ : ℝ ↦ C ^ 2) (Ioo 0 T) volume := by
      have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
      exact integrable_const _
    calc
      ∫ t in Ioo 0 T, (g t) ^ 2 ≤ ∫ _ in Ioo 0 T, C ^ 2 := by
        refine setIntegral_mono_on hi hci measurableSet_Ioo fun t ht ↦ ?_
        have h1 := hbound t ht; nlinarith [abs_nonneg (g t), sq_abs (g t)]
      _ = T * C ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero]
      _ = (Real.sqrt T * C) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT.le]
  nlinarith [norm_nonneg (hg.toLp g), mul_nonneg (Real.sqrt_nonneg T) hC]

/-- The forward Volterra integration operator `(I₀ f)(t) = ∫_0^t f(s) ds` as a bounded linear
operator on `L²(0, T)`. -/
noncomputable def volterraIntCLM {T : ℝ} (hT : 0 < T) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_volterraFun hT f).toLp (volterraFun (f : ℝ → ℝ))
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_volterraFun hT (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterraFun hT f).toLp _) ((memLp_volterraFun hT g).toLp _),
          (memLp_volterraFun hT f).coeFn_toLp, (memLp_volterraFun hT g).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hfg hadd hf hg ht
        rw [hfg, hadd, Pi.add_apply, hf, hg]; unfold volterraFun
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_of_lp hT f (left_mem_Icc.mpr hT.le) (Ioo_subset_Icc_self ht))
          (intervalIntegrable_of_lp hT g (left_mem_Icc.mpr hT.le) (Ioo_subset_Icc_self ht)),
          intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        have hae : ((f + g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioc 0 T)] (f : ℝ → ℝ) + (g : ℝ → ℝ) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.coeFn_add f g
        exact integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2.le) hae)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]; apply Lp.ext
        filter_upwards [(memLp_volterraFun hT (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterraFun hT f).toLp _),
          (memLp_volterraFun hT f).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hcf hsmul hf ht
        rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf]; unfold volterraFun
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1.le,
          intervalIntegral.integral_of_le ht.1.le]
        have hae : ((c • f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioc 0 T)] c • (f : ℝ → ℝ) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.coeFn_smul c f
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2.le) hae]
          with s hs
        simpa [Pi.smul_apply, smul_eq_mul] using hs }
    T
    (fun f ↦ by
      have h := norm_toLp_le_of_bound hT (memLp_volterraFun hT f)
        (by positivity : 0 ≤ Real.sqrt T * ‖f‖) (fun t ht ↦ abs_volterraFun_le hT f ht)
      calc
        ‖(memLp_volterraFun hT f).toLp (volterraFun (f : ℝ → ℝ))‖
          ≤ Real.sqrt T * (Real.sqrt T * ‖f‖) := h
        _ = (Real.sqrt T * Real.sqrt T) * ‖f‖ := by ring
        _ = T * ‖f‖ := by rw [Real.mul_self_sqrt hT.le])

/-- The backward Volterra integration operator `(Ī_T f)(t) = -∫_t^T f(s) ds` as a bounded linear
operator on `L²(0, T)`. -/
noncomputable def backwardVolterraIntCLM {T : ℝ} (hT : 0 < T) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_backwardVolterraFun hT f).toLp (backwardVolterraFun T (f : ℝ → ℝ))
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_backwardVolterraFun hT (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_backwardVolterraFun hT f).toLp _)
            ((memLp_backwardVolterraFun hT g).toLp _),
          (memLp_backwardVolterraFun hT f).coeFn_toLp,
          (memLp_backwardVolterraFun hT g).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hfg hadd hf hg ht
        rw [hfg, hadd, Pi.add_apply, hf, hg]; unfold backwardVolterraFun
        rw [← neg_add, ← intervalIntegral.integral_add
          (intervalIntegrable_of_lp hT f (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT.le))
          (intervalIntegrable_of_lp hT g (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT.le)),
          intervalIntegral.integral_of_le ht.2.le, intervalIntegral.integral_of_le ht.2.le]
        congr 1
        have hae : ((f + g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioc 0 T)] (f : ℝ → ℝ) + (g : ℝ → ℝ) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.coeFn_add f g
        exact integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht.1.le) hae)
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]; apply Lp.ext
        filter_upwards [(memLp_backwardVolterraFun hT (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_backwardVolterraFun hT f).toLp _),
          (memLp_backwardVolterraFun hT f).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with t hcf hsmul hf ht
        rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf]; unfold backwardVolterraFun
        rw [mul_neg, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le ht.2.le, intervalIntegral.integral_of_le ht.2.le]
        congr 1
        have hae : ((c • f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioc 0 T)] c • (f : ℝ → ℝ) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.coeFn_smul c f
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht.1.le) hae]
          with s hs
        simpa [Pi.smul_apply, smul_eq_mul] using hs }
    T
    (fun f ↦ by
      have h := norm_toLp_le_of_bound hT (memLp_backwardVolterraFun hT f)
        (by positivity : 0 ≤ Real.sqrt T * ‖f‖) (fun t ht ↦ abs_backwardVolterraFun_le hT f ht)
      calc
        ‖(memLp_backwardVolterraFun hT f).toLp (backwardVolterraFun T (f : ℝ → ℝ))‖
          ≤ Real.sqrt T * (Real.sqrt T * ‖f‖) := h
        _ = (Real.sqrt T * Real.sqrt T) * ‖f‖ := by ring
        _ = T * ‖f‖ := by rw [Real.mul_self_sqrt hT.le])

/-- Almost-everywhere integral characterization of `volterraIntCLM hT f` on `(0, T)`. -/
theorem coeFn_volterraIntCLM {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    (volterraIntCLM hT f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ∫ s in (0 : ℝ)..t, f s :=
  (memLp_volterraFun hT f).coeFn_toLp

/-- Almost-everywhere integral characterization of `backwardVolterraIntCLM hT f` on `(0, T)`. -/
theorem coeFn_backwardVolterraIntCLM {T : ℝ} (hT : 0 < T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    (backwardVolterraIntCLM hT f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ -(∫ s in t..T, f s) :=
  (memLp_backwardVolterraFun hT f).coeFn_toLp

/-- Forward Volterra integration sends the `k`-th half-integer cosine mode to `ω_k(T)⁻¹ s_k`. -/
theorem volterraIntCLM_halfIntCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    volterraIntCLM hT (halfIntCosLp hT k) = (halfIntFreq T k)⁻¹ • halfIntSinLp hT k := by
  apply Lp.ext
  filter_upwards [coeFn_volterraIntCLM hT (halfIntCosLp hT k),
    Lp.coeFn_smul (halfIntFreq T k)⁻¹ (halfIntSinLp hT k),
    coeFn_halfIntSinLp hT k, ae_restrict_mem measurableSet_Ioo] with t ht hsmul hsin htm
  rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hsin]
  have hae : (halfIntCosLp hT k : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] halfIntCosFun T k := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact coeFn_halfIntCosLp hT k
  have heq : ∫ s in (0 : ℝ)..t, halfIntCosLp hT k s = ∫ s in (0 : ℝ)..t, halfIntCosFun T k s := by
    rw [intervalIntegral.integral_of_le htm.1.le, intervalIntegral.integral_of_le htm.1.le]
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htm.2.le) hae)
  rw [heq]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ (halfIntFreq T k)⁻¹ * halfIntSinFun T k x)
        (halfIntCosFun T k s) s := fun s _ ↦ by
    have h := (hasDerivAt_halfIntSinFun T k s).const_mul (halfIntFreq T k)⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ (halfIntFreq_ne_zero hT k), one_mul] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_halfIntCosFun T k).intervalIntegrable _ _)]
  simp

/-- Backward Volterra integration sends the `k`-th half-integer sine mode to `-ω_k(T)⁻¹ c_k`. -/
theorem backwardVolterraIntCLM_halfIntSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    backwardVolterraIntCLM hT (halfIntSinLp hT k) = -(halfIntFreq T k)⁻¹ • halfIntCosLp hT k := by
  apply Lp.ext
  filter_upwards [coeFn_backwardVolterraIntCLM hT (halfIntSinLp hT k),
    Lp.coeFn_smul (-(halfIntFreq T k)⁻¹) (halfIntCosLp hT k),
    coeFn_halfIntCosLp hT k, ae_restrict_mem measurableSet_Ioo] with t ht hsmul hcos htm
  rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hcos]
  have hae : (halfIntSinLp hT k : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] halfIntSinFun T k := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact coeFn_halfIntSinLp hT k
  have heq : ∫ s in t..T, halfIntSinLp hT k s = ∫ s in t..T, halfIntSinFun T k s := by
    rw [intervalIntegral.integral_of_le htm.2.le, intervalIntegral.integral_of_le htm.2.le]
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left htm.1.le) hae)
  rw [heq]
  have hderiv : ∀ s ∈ uIcc t T,
      HasDerivAt (fun x : ℝ ↦ -(halfIntFreq T k)⁻¹ * halfIntCosFun T k x)
        (halfIntSinFun T k s) s := fun s _ ↦ by
    convert (hasDerivAt_halfIntCosFun T k s).const_mul (-(halfIntFreq T k)⁻¹) using 1
    field_simp [halfIntFreq_ne_zero hT k]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_halfIntSinFun T k).intervalIntegrable _ _), halfIntCosFun_self hT.ne' k]
  ring

/-- Exact sine-basis representation of `volterraIntCLM hT w` in terms of the cosine-basis
coefficients of `w`. -/
theorem halfIntSinBasis_repr_volterraIntCLM {T : ℝ} (hT : 0 < T)
    (w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntSinBasis hT).repr (volterraIntCLM hT w) k =
      (halfIntFreq T k)⁻¹ * (halfIntCosBasis hT).repr w k := by
  have hsum := (((halfIntCosBasis hT).hasSum_repr w).mapL (volterraIntCLM hT)).mapL
    (innerSL ℝ (halfIntSinLp hT k))
  have hlhs : (innerSL ℝ (halfIntSinLp hT k)) (volterraIntCLM hT w) =
      (halfIntSinBasis hT).repr (volterraIntCLM hT w) k := by
    rw [innerSL_apply_apply, ← halfIntSinBasis_apply hT k, HilbertBasis.repr_apply_apply]
  have hsum' : HasSum
      (fun j ↦ if j = k then (halfIntFreq T k)⁻¹ * (halfIntCosBasis hT).repr w k else 0)
      ((halfIntSinBasis hT).repr (volterraIntCLM hT w) k) := by
    rw [← hlhs]
    refine hsum.congr_fun fun j ↦ ?_
    simp only [halfIntCosBasis_apply, map_smul, volterraIntCLM_halfIntCosLp, innerSL_apply_apply,
      inner_halfIntSinLp, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hjk, Ne.symm hjk]
  exact hsum'.unique (hasSum_ite_eq k _)

/-- Exact cosine-basis representation of `backwardVolterraIntCLM hT w` in terms of the sine-basis
coefficients of `w`. -/
theorem halfIntCosBasis_repr_backwardVolterraIntCLM {T : ℝ} (hT : 0 < T)
    (w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntCosBasis hT).repr (backwardVolterraIntCLM hT w) k =
      -(halfIntFreq T k)⁻¹ * (halfIntSinBasis hT).repr w k := by
  have hsum := (((halfIntSinBasis hT).hasSum_repr w).mapL (backwardVolterraIntCLM hT)).mapL
    (innerSL ℝ (halfIntCosLp hT k))
  have hlhs : (innerSL ℝ (halfIntCosLp hT k)) (backwardVolterraIntCLM hT w) =
      (halfIntCosBasis hT).repr (backwardVolterraIntCLM hT w) k := by
    rw [innerSL_apply_apply, ← halfIntCosBasis_apply hT k, HilbertBasis.repr_apply_apply]
  have hsum' : HasSum
      (fun j ↦ if j = k then -(halfIntFreq T k)⁻¹ * (halfIntSinBasis hT).repr w k else 0)
      ((halfIntCosBasis hT).repr (backwardVolterraIntCLM hT w) k) := by
    rw [← hlhs]
    refine hsum.congr_fun fun j ↦ ?_
    simp only [halfIntSinBasis_apply, map_smul, backwardVolterraIntCLM_halfIntSinLp,
      innerSL_apply_apply, inner_halfIntCosLp, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hjk, Ne.symm hjk]
  exact hsum'.unique (hasSum_ite_eq k _)

/-- The forward Volterra integration operator on `L²(0, T)` is injective. -/
theorem volterraIntCLM_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (volterraIntCLM hT) := by
  intro u v huv
  apply (halfIntCosBasis hT).repr.injective
  ext k
  have hk := congr_arg (fun x ↦ (halfIntSinBasis hT).repr x k) huv
  rw [halfIntSinBasis_repr_volterraIntCLM, halfIntSinBasis_repr_volterraIntCLM] at hk
  exact mul_left_cancel₀ (inv_ne_zero (halfIntFreq_ne_zero hT k)) hk

/-- The backward Volterra integration operator on `L²(0, T)` is injective. -/
theorem backwardVolterraIntCLM_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (backwardVolterraIntCLM hT) := by
  intro u v huv
  apply (halfIntSinBasis hT).repr.injective
  ext k
  have hk := congr_arg (fun x ↦ (halfIntCosBasis hT).repr x k) huv
  rw [halfIntCosBasis_repr_backwardVolterraIntCLM,
    halfIntCosBasis_repr_backwardVolterraIntCLM] at hk
  exact mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (halfIntFreq_ne_zero hT k))) hk

/-- Skew-adjoint duality between forward and backward Volterra integration on `L²(0, T)`:
`⟪I₀ f, g⟫ = -⟪f, Ī_T g⟫`. -/
theorem inner_volterraIntCLM_right {T : ℝ} (hT : 0 < T)
    (f g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ⟪volterraIntCLM hT f, g⟫_ℝ = -⟪f, backwardVolterraIntCLM hT g⟫_ℝ := by
  have h1 : ⟪volterraIntCLM hT f, g⟫_ℝ =
      ∑' k, (halfIntSinBasis hT).repr (volterraIntCLM hT f) k * (halfIntSinBasis hT).repr g k := by
    rw [← (halfIntSinBasis hT).repr.inner_map_map, lp.inner_eq_tsum]
    congr 1 with k; simp [mul_comm]
  have h2 : ⟪f, backwardVolterraIntCLM hT g⟫_ℝ =
      ∑' k, (halfIntCosBasis hT).repr f k *
        (halfIntCosBasis hT).repr (backwardVolterraIntCLM hT g) k := by
    rw [← (halfIntCosBasis hT).repr.inner_map_map, lp.inner_eq_tsum]
    congr 1 with k; simp [mul_comm]
  rw [h1, h2, ← tsum_neg]
  congr 1 with k
  rw [halfIntSinBasis_repr_volterraIntCLM, halfIntCosBasis_repr_backwardVolterraIntCLM]; ring

/-- Exact operator norm of the forward Volterra integration operator on `L²(0, T)`:
`‖I₀‖ = 2 T / π`. -/
theorem opNorm_volterraIntCLM {T : ℝ} (hT : 0 < T) :
    ‖volterraIntCLM hT‖ = 2 * T / Real.pi := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hsum1 := hasSum_sq_halfIntSinBasis_repr hT (volterraIntCLM hT w)
    have hsum2 := (hasSum_sq_halfIntCosBasis_repr hT w).mul_left ((2 * T / Real.pi) ^ 2)
    have hle : ‖volterraIntCLM hT w‖ ^ 2 ≤ (2 * T / Real.pi) ^ 2 * ‖w‖ ^ 2 := by
      refine hasSum_le (fun k ↦ ?_) hsum1 hsum2
      rw [halfIntSinBasis_repr_volterraIntCLM, mul_pow]
      have hinv := inv_halfIntFreq_le hT k
      have hpos : 0 ≤ (halfIntFreq T k)⁻¹ := inv_nonneg.mpr (halfIntFreq_pos hT k).le
      gcongr
    nlinarith [norm_nonneg (volterraIntCLM hT w),
      mul_nonneg (by positivity : 0 ≤ 2 * T / Real.pi) (norm_nonneg w)]
  · have h := (volterraIntCLM hT).le_opNorm (halfIntCosLp hT 0)
    rwa [volterraIntCLM_halfIntCosLp, norm_smul, (orthonormal_halfIntSinLp hT).1 0,
      (orthonormal_halfIntCosLp hT).1 0, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (halfIntFreq_pos hT 0)), halfIntFreq_zero, inv_div] at h

/-- Exact operator norm of the backward Volterra integration operator on `L²(0, T)`:
`‖Ī_T‖ = 2 T / π`. -/
theorem opNorm_backwardVolterraIntCLM {T : ℝ} (hT : 0 < T) :
    ‖backwardVolterraIntCLM hT‖ = 2 * T / Real.pi := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hsum1 := hasSum_sq_halfIntCosBasis_repr hT (backwardVolterraIntCLM hT w)
    have hsum2 := (hasSum_sq_halfIntSinBasis_repr hT w).mul_left ((2 * T / Real.pi) ^ 2)
    have hle : ‖backwardVolterraIntCLM hT w‖ ^ 2 ≤ (2 * T / Real.pi) ^ 2 * ‖w‖ ^ 2 := by
      refine hasSum_le (fun k ↦ ?_) hsum1 hsum2
      rw [halfIntCosBasis_repr_backwardVolterraIntCLM, mul_pow, neg_sq]
      have hinv := inv_halfIntFreq_le hT k
      have hpos : 0 ≤ (halfIntFreq T k)⁻¹ := inv_nonneg.mpr (halfIntFreq_pos hT k).le
      gcongr
    nlinarith [norm_nonneg (backwardVolterraIntCLM hT w),
      mul_nonneg (by positivity : 0 ≤ 2 * T / Real.pi) (norm_nonneg w)]
  · have h := (backwardVolterraIntCLM hT).le_opNorm (halfIntSinLp hT 0)
    rwa [backwardVolterraIntCLM_halfIntSinLp, norm_smul, (orthonormal_halfIntCosLp hT).1 0,
      (orthonormal_halfIntSinLp hT).1 0, mul_one, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (halfIntFreq_pos hT 0)), halfIntFreq_zero, inv_div] at h

/-- Exact diagonalization of `ℋ_T ∘ I₀` in the half-integer cosine basis: its `k`-th cosine
coefficient is `ω_k(T)⁻¹` times the `k`-th cosine coefficient of `w`. -/
theorem halfIntCosBasis_repr_modifiedHilbert_volterraIntCLM {T : ℝ} (hT : 0 < T)
    (w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (k : ℕ) :
    (halfIntCosBasis hT).repr (modifiedHilbert hT (volterraIntCLM hT w)) k =
      (halfIntFreq T k)⁻¹ * (halfIntCosBasis hT).repr w k := by
  rw [halfIntCosBasis_repr_modifiedHilbert, halfIntSinBasis_repr_volterraIntCLM]

/-- Bilinear spectral expansion of `⟪v, ℋ_T (I₀ w)⟫` in the half-integer cosine basis. -/
theorem inner_modifiedHilbert_volterraIntCLM {T : ℝ} (hT : 0 < T)
    (v w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ⟪v, modifiedHilbert hT (volterraIntCLM hT w)⟫_ℝ =
      ∑' k, (halfIntFreq T k)⁻¹ *
        ((halfIntCosBasis hT).repr v k * (halfIntCosBasis hT).repr w k) := by
  rw [← (halfIntCosBasis hT).repr.inner_map_map, lp.inner_eq_tsum]
  congr 1 with k
  rw [halfIntCosBasis_repr_modifiedHilbert_volterraIntCLM]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Symmetry of the composite operator `ℋ_T ∘ I₀` on `L²(0, T)`. -/
theorem inner_modifiedHilbert_volterraIntCLM_symm {T : ℝ} (hT : 0 < T)
    (v w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ⟪v, modifiedHilbert hT (volterraIntCLM hT w)⟫_ℝ =
      ⟪modifiedHilbert hT (volterraIntCLM hT v), w⟫_ℝ := by
  rw [real_inner_comm w (modifiedHilbert hT (volterraIntCLM hT v)),
    inner_modifiedHilbert_volterraIntCLM, inner_modifiedHilbert_volterraIntCLM]
  congr 1 with k; ring

/-- Quadratic-form spectral expansion of `⟪w, ℋ_T (I₀ w)⟫` in the half-integer cosine basis. -/
theorem inner_self_modifiedHilbert_volterraIntCLM {T : ℝ} (hT : 0 < T)
    (w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ⟪w, modifiedHilbert hT (volterraIntCLM hT w)⟫_ℝ =
      ∑' k, (halfIntFreq T k)⁻¹ * ((halfIntCosBasis hT).repr w k) ^ 2 := by
  rw [inner_modifiedHilbert_volterraIntCLM]
  congr 1 with k; ring

/-- Nonnegativity of the quadratic form `w ↦ ⟪w, ℋ_T (I₀ w)⟫` on `L²(0, T)`. -/
theorem inner_self_modifiedHilbert_volterraIntCLM_nonneg {T : ℝ} (hT : 0 < T)
    (w : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    0 ≤ ⟪w, modifiedHilbert hT (volterraIntCLM hT w)⟫_ℝ := by
  rw [inner_self_modifiedHilbert_volterraIntCLM]
  exact tsum_nonneg fun k ↦ by positivity [halfIntFreq_pos hT k]

/-- Strict positive-definiteness of `ℋ_T ∘ I₀` on `L²(0, T)`: `⟪w, ℋ_T (I₀ w)⟫ > 0` for every
nonzero `w ∈ L²(0, T)`. -/
theorem inner_self_modifiedHilbert_volterraIntCLM_pos {T : ℝ} (hT : 0 < T)
    {w : Lp ℝ 2 (volume.restrict (Ioo 0 T))} (hw : w ≠ 0) :
    0 < ⟪w, modifiedHilbert hT (volterraIntCLM hT w)⟫_ℝ := by
  have hsum : Summable (fun k ↦ (halfIntFreq T k)⁻¹ * ((halfIntCosBasis hT).repr w k) ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity [halfIntFreq_pos hT k])
      (fun k ↦ mul_le_mul_of_nonneg_right (inv_halfIntFreq_le hT k) (sq_nonneg _))
      ((hasSum_sq_halfIntCosBasis_repr hT w).summable.mul_left (2 * T / Real.pi))
  have hex : ∃ k : ℕ, (halfIntCosBasis hT).repr w k ≠ 0 := by
    by_contra hall; push Not at hall; apply hw
    apply (halfIntCosBasis hT).repr.injective; ext k; simp [hall k]
  rcases hex with ⟨k₀, hk₀⟩
  rw [inner_self_modifiedHilbert_volterraIntCLM]
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (halfIntFreq_pos hT k₀)) (sq_pos_of_ne_zero hk₀))
    (hsum.le_tsum k₀ fun k _ ↦ by positivity [halfIntFreq_pos hT k])

end Volterra

/-! ### Concrete witnesses -/

section Witnesses

/-- The modified Hilbert transformation is not the identity on `L²(0, T)`: the fundamental
half-integer sine mode is not fixed by `ℋ_T`. -/
theorem modifiedHilbert_ne_id {T : ℝ} (hT : 0 < T) :
    modifiedHilbert hT (halfIntSinLp hT 0) ≠ halfIntSinLp hT 0 := by
  intro heq
  rw [modifiedHilbert_halfIntSinLp] at heq
  have hinner : ⟪halfIntCosLp hT 0, halfIntSinLp hT 0⟫_ℝ = 1 := by
    rw [heq, inner_halfIntSinLp]; simp
  have hcalc : ⟪halfIntCosLp hT 0, halfIntSinLp hT 0⟫_ℝ = 2 / Real.pi := by
    rw [inner_eq_intervalIntegral_L2 hT, intervalIntegral.integral_of_le hT.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ t in Ioo 0 T, halfIntCosLp hT 0 t * halfIntSinLp hT 0 t =
        ∫ t in (0 : ℝ)..T, halfIntCosFun T 0 t * halfIntSinFun T 0 t := by
      rw [intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_halfIntCosLp hT 0, coeFn_halfIntSinLp hT 0] with t hc hs; rw [hc, hs]
    rw [hcongr]
    have hpt : ∀ t : ℝ, halfIntCosFun T 0 t * halfIntSinFun T 0 t =
        (1 / T) * Real.sin ((Real.pi / T) * t) := fun t ↦ by
      unfold halfIntCosFun halfIntSinFun
      rw [halfIntFreq_zero, show Real.pi / T * t = 2 * (Real.pi / (2 * T) * t) by ring,
        Real.sin_two_mul]
      calc
        Real.sqrt (2 / T) * Real.cos (Real.pi / (2 * T) * t) *
            (Real.sqrt (2 / T) * Real.sin (Real.pi / (2 * T) * t))
          = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
            (Real.sin (Real.pi / (2 * T) * t) * Real.cos (Real.pi / (2 * T) * t)) := by ring
        _ = (2 / T) * (Real.sin (Real.pi / (2 * T) * t) * Real.cos (Real.pi / (2 * T) * t)) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = 1 / T * (2 * Real.sin (Real.pi / (2 * T) * t) * Real.cos (Real.pi / (2 * T) * t)) := by
            ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    have hc : Real.pi / T ≠ 0 := div_ne_zero Real.pi_ne_zero hT.ne'
    have hsub :=
      intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.sin u) hc (a := 0) (b := T)
    rw [mul_zero, div_mul_cancel₀ _ hT.ne', integral_sin, Real.cos_zero, Real.cos_pi,
      sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul, inv_div] at hsub
    rw [hsub]; field_simp [hT.ne', Real.pi_ne_zero]
  rw [hcalc] at hinner
  have hpi : Real.pi = 2 := by
    have := congr_arg (fun x ↦ x * Real.pi) hinner
    simp only [div_mul_cancel₀ _ Real.pi_ne_zero, one_mul] at this
    exact this.symm
  linarith [Real.pi_gt_three]

/-- Exact evaluation of the quadratic form `⟪c_k, ℋ_T (I₀ c_k)⟫ = ω_k(T)⁻¹ > 0` on the `k`-th
half-integer cosine basis mode. -/
theorem inner_self_modifiedHilbert_volterraIntCLM_halfIntCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ⟪halfIntCosLp hT k, modifiedHilbert hT (volterraIntCLM hT (halfIntCosLp hT k))⟫_ℝ =
      (halfIntFreq T k)⁻¹ := by
  rw [volterraIntCLM_halfIntCosLp, map_smul, modifiedHilbert_halfIntSinLp, inner_smul_right,
    inner_halfIntCosLp]
  simp

/-- Positivity of the quadratic form `⟪c_k, ℋ_T (I₀ c_k)⟫` on each half-integer cosine mode. -/
theorem inner_self_modifiedHilbert_volterraIntCLM_halfIntCosLp_pos {T : ℝ} (hT : 0 < T) (k : ℕ) :
    0 < ⟪halfIntCosLp hT k, modifiedHilbert hT (volterraIntCLM hT (halfIntCosLp hT k))⟫_ℝ := by
  rw [inner_self_modifiedHilbert_volterraIntCLM_halfIntCosLp]
  exact inv_pos.mpr (halfIntFreq_pos hT k)

/-- Concrete witness at `T = 1`: the Volterra integration operator on `L²(0, 1)` has exact
operator norm `2 / π`. -/
theorem opNorm_volterraIntCLM_one :
    ‖volterraIntCLM (show (0 : ℝ) < 1 by norm_num)‖ = 2 / Real.pi := by
  rw [opNorm_volterraIntCLM]; ring

end Witnesses

end MeasureTheory
