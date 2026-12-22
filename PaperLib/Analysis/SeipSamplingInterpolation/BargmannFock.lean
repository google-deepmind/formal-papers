module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Convergence
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The Bargmann–Fock Space, Reproducing Kernel, and Monomial Basis

For `α : ℝ`, this module constructs the planar Gaussian measure `Complex.gaussianPlanarMeasure α`
with Radon–Nikodym density `(α / π) * exp (-α * ‖z‖ ^ 2)` on `ℂ` and formalizes the Bargmann–Fock
Hilbert space `Complex.BargmannFockSpace α` of entire square-integrable functions when `0 < α`:
1. **Planar Gaussian probability measure and moments**: for `0 < α`, `gaussianPlanarMeasure α` is a
   Borel probability measure positive on nonempty open sets, obeying `∫ g dμ_α = g 0` for
   integrable entire functions and exact monomial moment identities.
2. **Completeness, reproducing kernel, growth order, and trace resolution**: `BargmannFockSpace α`
   is a closed Hilbert subspace of `Lp ℂ 2 (gaussianPlanarMeasure α)` and a scalar `RKHS` on `ℂ`
   coercing each class to its unique entire representative, with kernel `fockKernel α z`, normalized
   coherent states `fockNormKernel α z`, sharp growth `‖f z‖ ≤ exp (α / 2 * ‖z‖ ^ 2) * ‖f‖`
   (order `≤ 2`), Bargmann's resolution of the identity, and finite-dimensional projection trace
   `(α / π) * ∫ ‖V.starProjection (fockNormKernel α w)‖ ^ 2 = finrank ℂ V`.
3. **Orthonormal monomial Hilbert basis**: `fockMonomial α` forms a `HilbertBasis` of
   `BargmannFockSpace α` (`fockMonomialBasis α`) with Taylor inner products and Parseval series.

## Main declarations

- `Complex.gaussianPlanarDensity`, `Complex.gaussianPlanarMeasure`,
  `Complex.gaussianPlanarMeasure_univ`, `Complex.integral_entire_gaussianPlanarMeasure_eq_zero`,
  `Complex.memLp_pow_gaussianPlanarMeasure`,
  `Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure`
- `Complex.bargmannFockSubmodule`, `Complex.toLp_conj_notMem_bargmannFockSubmodule`,
  `Complex.BargmannFockSpace`, `Complex.BargmannFockSpace.ofEntire`, `Complex.fockKernel`,
  `Complex.fockNormKernel`, `Complex.BargmannFockSpace.norm_apply_le`,
  `Complex.BargmannFockSpace.orderLE_two`,
  `Complex.BargmannFockSpace.mul_integral_norm_inner_fockNormKernel_sq`,
  `Complex.BargmannFockSpace.mul_integral_norm_starProjection_fockNormKernel_sq`
- `Complex.fockMonomial`, `Complex.orthonormal_fockMonomial`, `Complex.fockMonomialBasis`,
  `Complex.BargmannFockSpace.inner_fockMonomial_left`,
  `Complex.BargmannFockSpace.hasSum_taylor_norm_sq`

## References

* Arindam Chakraborty, *Understanding Partial PT symmetry as weighted composition conjugation in
  Reproducing Kernel Hilbert Space :An application to non-hermitian Bose-Hubbard type
  Hamiltonian in Fock space*, arXiv:2012.14101 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Complex

/-! ### 1. Planar Gaussian Probability Measure and Moments -/

/-- Planar Gaussian Radon–Nikodym density `(α / π) * exp (-α * ‖z‖ ^ 2)` on `ℂ`. -/
def gaussianPlanarDensity (α : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((α / π) * Real.exp (-α * ‖z‖ ^ 2))

/-- Pointwise evaluation of `Complex.gaussianPlanarDensity`. -/
@[simp, grind =] theorem gaussianPlanarDensity_apply (α : ℝ) (z : ℂ) :
    gaussianPlanarDensity α z = ENNReal.ofReal ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) := rfl

/-- Measurability of the planar Gaussian density `Complex.gaussianPlanarDensity α`. -/
@[fun_prop] theorem measurable_gaussianPlanarDensity (α : ℝ) :
    Measurable (gaussianPlanarDensity α) := by
  change Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α / π) * Real.exp (-α * ‖z‖ ^ 2)))
  fun_prop

/-- Finiteness of `Complex.gaussianPlanarDensity α z` in `ℝ≥0∞`. -/
theorem gaussianPlanarDensity_lt_top (α : ℝ) (z : ℂ) : gaussianPlanarDensity α z < ∞ := by
  rw [gaussianPlanarDensity_apply]; exact ENNReal.ofReal_lt_top

/-- Non-infinity of `Complex.gaussianPlanarDensity α z` in `ℝ≥0∞`. -/
theorem gaussianPlanarDensity_ne_top (α : ℝ) (z : ℂ) : gaussianPlanarDensity α z ≠ ∞ :=
  (gaussianPlanarDensity_lt_top α z).ne

/-- Real value of `Complex.gaussianPlanarDensity α z` for `0 ≤ α`. -/
theorem toReal_gaussianPlanarDensity {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    (gaussianPlanarDensity α z).toReal = (α / π) * Real.exp (-α * ‖z‖ ^ 2) := by
  rw [gaussianPlanarDensity_apply]; exact ENNReal.toReal_ofReal (by positivity)

/-- The planar Gaussian Borel measure `dμ_α(z) = (α / π) exp(-α |z|²) dA(z)` on `ℂ`. -/
def gaussianPlanarMeasure (α : ℝ) : Measure ℂ := volume.withDensity (gaussianPlanarDensity α)

/-- Definitional equation for `Complex.gaussianPlanarMeasure`. -/
theorem gaussianPlanarMeasure_def (α : ℝ) :
    gaussianPlanarMeasure α = volume.withDensity (gaussianPlanarDensity α) := rfl

/-- Set `lintegral` against `gaussianPlanarMeasure α` with respect to `volume`. -/
theorem setLIntegral_gaussianPlanarMeasure (α : ℝ) (f : ℂ → ℝ≥0∞) {s : Set ℂ}
    (hs : MeasurableSet s) :
    (∫⁻ z in s, f z ∂gaussianPlanarMeasure α) =
      ∫⁻ z in s, gaussianPlanarDensity α z * f z ∂(volume : Measure ℂ) := by
  rw [gaussianPlanarMeasure_def]
  exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
    (measurable_gaussianPlanarDensity α) f hs (ae_of_all _ (gaussianPlanarDensity_lt_top α))

/-- Integrability against `gaussianPlanarMeasure α` in terms of planar Lebesgue `volume`. -/
theorem integrable_gaussianPlanarMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 ≤ α) {f : ℂ → E} :
    Integrable f (gaussianPlanarMeasure α) ↔
      Integrable (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • f z) volume := by
  rw [gaussianPlanarMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPlanarDensity α) (ae_of_all _ (gaussianPlanarDensity_lt_top α))]
  simp_rw [toReal_gaussianPlanarDensity hα]

/-- Bochner integral against `gaussianPlanarMeasure α` with respect to `volume`. -/
theorem integral_gaussianPlanarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 ≤ α) (f : ℂ → E) :
    (∫ z, f z ∂gaussianPlanarMeasure α) =
      ∫ z : ℂ, ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • f z := by
  rw [gaussianPlanarMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPlanarDensity α) (ae_of_all _ (gaussianPlanarDensity_lt_top α))]
  simp_rw [toReal_gaussianPlanarDensity hα]

/-- Radial polynomial moments `‖z‖ ^ k` are integrable under `gaussianPlanarMeasure α` (`α > 0`). -/
theorem integrable_norm_pow_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k) (gaussianPlanarMeasure α) := by
  rw [gaussianPlanarMeasure_def, integrable_withDensity_iff (measurable_gaussianPlanarDensity α)
    (ae_of_all _ (gaussianPlanarDensity_lt_top α))]
  refine Integrable.of_integral_ne_zero ?_
  have heq : (fun z : ℂ ↦ ‖z‖ ^ k * (gaussianPlanarDensity α z).toReal) =
      fun z : ℂ ↦ (α / π) * (‖z‖ ^ (k : ℝ) * Real.exp (-α * ‖z‖ ^ (2 : ℝ))) := by
    ext z; rw [toReal_gaussianPlanarDensity hα.le, Real.rpow_natCast, Real.rpow_two]; ring
  rw [heq, integral_const_mul, Complex.integral_rpow_mul_exp_neg_mul_rpow one_le_two
    (by linarith : (-2 : ℝ) < k) hα]
  have hgamma : 0 < Real.Gamma (((k : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma integrable_gaussianPlanarDensity_real {α : ℝ} (hα : 0 < α) :
    Integrable (fun z : ℂ ↦ (α / π) * Real.exp (-α * ‖z‖ ^ 2)) volume := by
  simpa using (integrable_gaussianPlanarMeasure_iff hα.le).mp
    (integrable_norm_pow_gaussianPlanarMeasure hα 0)

private lemma integral_gaussianPlanarDensity_real {α : ℝ} (hα : 0 < α) :
    (∫ z : ℂ, (α / π) * Real.exp (-α * ‖z‖ ^ 2)) = 1 := by
  have heq : (fun z : ℂ ↦ (α / π) * Real.exp (-α * ‖z‖ ^ 2)) =
      fun z : ℂ ↦ (α / π) * (‖z‖ ^ (0 : ℝ) * Real.exp (-α * ‖z‖ ^ (2 : ℝ))) := by
    ext z; rw [Real.rpow_zero, one_mul, Real.rpow_two]
  rw [heq, integral_const_mul,
    Complex.integral_rpow_mul_exp_neg_mul_rpow one_le_two (by norm_num) hα,
    show ((0 : ℝ) + 2) / 2 = 1 by ring, show -((0 : ℝ) + 2) / 2 = -1 by ring,
    Real.Gamma_one, Real.rpow_neg_one]
  field_simp [hα.ne', Real.pi_pos.ne']

/-- Total mass of `gaussianPlanarMeasure α` is `1` for every `α > 0`. -/
theorem gaussianPlanarMeasure_univ {α : ℝ} (hα : 0 < α) :
    gaussianPlanarMeasure α univ = 1 := by
  rw [gaussianPlanarMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [gaussianPlanarDensity_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPlanarDensity_real hα)
    (ae_of_all _ fun _ ↦ by positivity), integral_gaussianPlanarDensity_real hα, ENNReal.ofReal_one]

/-- For `α > 0`, `gaussianPlanarMeasure α` is a Borel probability measure on `ℂ`. -/
instance instIsProbabilityMeasureGaussianPlanarMeasure (α : ℝ) [hα : Fact (0 < α)] :
    IsProbabilityMeasure (gaussianPlanarMeasure α) := ⟨gaussianPlanarMeasure_univ hα.out⟩

/-- `gaussianPlanarMeasure α` is strictly positive on nonempty open sets when `α > 0`. -/
theorem isOpenPosMeasure_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) :
    (gaussianPlanarMeasure α).IsOpenPosMeasure :=
  (withDensity_absolutelyContinuous' (measurable_gaussianPlanarDensity α).aemeasurable
    (ae_of_all _ fun _ ↦ by
      simp only [gaussianPlanarDensity_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity)).isOpenPosMeasure

/-- Instance form of `isOpenPosMeasure_gaussianPlanarMeasure` under `[Fact (0 < α)]`. -/
instance instIsOpenPosMeasureGaussianPlanarMeasure (α : ℝ) [hα : Fact (0 < α)] :
    (gaussianPlanarMeasure α).IsOpenPosMeasure := isOpenPosMeasure_gaussianPlanarMeasure hα.out

private lemma circleIntegral_conj_pow_mul_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (∫ θ in -π..π, conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) =
      (2 * π / n.factorial * iteratedDeriv n f 0) * (r : ℂ) ^ (2 * n) := by
  have hper : Function.Periodic
      (fun θ ↦ conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) (2 * π) :=
    fun θ ↦ by simp [periodic_circleMap 0 r θ]
  rw [show (∫ θ in -π..π, conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) =
      ∫ θ in 0..2 * π, conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ) by
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0]
  have hc := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n
    hf.differentiableOn.diffContOnCl (c := 0)
  rw [circleIntegral] at hc
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
      ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • f (circleMap 0 r θ)) =
      (I / (r : ℂ) ^ (2 * n)) * (conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ)) := fun θ ↦ by
    set z := circleMap 0 r θ
    have hzn : ‖z‖ = r := by simp [z, abs_of_pos hr]
    have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact hr.ne'
    have hpow : conj z ^ n * z ^ n = (r : ℂ) ^ (2 * n) := by
      rw [← mul_pow, Complex.conj_mul', hzn, ← pow_mul]
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, ← hpow, pow_succ]
    field_simp [hz0]; rfl
  simp_rw [hp, intervalIntegral.integral_const_mul, smul_eq_mul] at hc
  rw [← mul_right_inj' (div_ne_zero Complex.I_ne_zero (pow_ne_zero _ hr0)), hc]
  field_simp [hr0, Complex.I_ne_zero]

/-- Holomorphic mean-value identity: `∫ z, g z ∂gaussianPlanarMeasure α = g 0` for integrable
entire `g : ℂ → ℂ`. -/
theorem integral_entire_gaussianPlanarMeasure_eq_zero {α : ℝ} (hα : 0 < α) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hint : Integrable g (gaussianPlanarMeasure α)) :
    (∫ z, g z ∂gaussianPlanarMeasure α) = g 0 := by
  have : IsProbabilityMeasure (gaussianPlanarMeasure α) := ⟨gaussianPlanarMeasure_univ hα⟩
  have h1 := integral_const (μ := gaussianPlanarMeasure α) (g 0)
  rw [probReal_univ, one_smul] at h1
  rw [← h1, integral_gaussianPlanarMeasure hα.le, integral_gaussianPlanarMeasure hα.le,
    ((integrable_gaussianPlanarMeasure_iff hα.le).mp hint).integral_eq_integral_circleMap 0,
    ((integrable_gaussianPlanarMeasure_iff hα.le).mp
      (integrable_const (g 0))).integral_eq_integral_circleMap 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have h0 := circleIntegral_conj_pow_mul_entire hg 0 hr
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
    mul_zero, mul_one] at h0
  have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
  simp_rw [hnorm, intervalIntegral.integral_smul, h0, intervalIntegral.integral_const,
    show π - -π = 2 * π by ring, Complex.real_smul]
  push_cast; rfl

/-- Monomials `z ↦ z ^ n` belong to `L²(ℂ, gaussianPlanarMeasure α)` for `α > 0`. -/
theorem memLp_pow_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) (n : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ n) 2 (gaussianPlanarMeasure α) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simpa [norm_pow, ← pow_mul] using integrable_norm_pow_gaussianPlanarMeasure hα (n * 2)

/-- Exact planar Gaussian monomial moments:
`∫ conj z ^ m * z ^ n dμ_α(z) = n! / α ^ n` when `m = n`, and `0` otherwise. -/
theorem integral_conj_pow_mul_pow_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    (∫ z : ℂ, conj z ^ m * z ^ n ∂gaussianPlanarMeasure α) =
      if m = n then (Nat.factorial n : ℂ) / (α : ℂ) ^ n else 0 := by
  rw [integral_gaussianPlanarMeasure hα.le]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have heq : (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • (conj z ^ m * z ^ m)) =
        fun z : ℂ ↦ RCLike.ofReal
          ((α / π) * (‖z‖ ^ (2 * m : ℝ) * Real.exp (-α * ‖z‖ ^ (2 : ℝ)))) := by
      ext z
      rw [RCLike.ofReal_eq_complex_ofReal, Complex.real_smul, ← mul_pow, Complex.conj_mul',
        ← pow_mul, mul_comm 2 m, ← Complex.ofReal_pow, ← Real.rpow_natCast ‖z‖ (m * 2),
        Nat.cast_mul, Nat.cast_ofNat, mul_comm (m : ℝ) 2, Real.rpow_two]
      push_cast; ring
    rw [heq, integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_const_mul,
      Complex.integral_rpow_mul_exp_neg_mul_rpow
      one_le_two (by linarith : (-2 : ℝ) < 2 * (m : ℝ)) hα]
    have hpow : α ^ (-((2 * (m : ℝ) + 2) / 2)) = (α ^ (m + 1))⁻¹ := by
      rw [show -((2 * (m : ℝ) + 2) / 2) = -((m : ℝ) + 1) by ring, Real.rpow_neg hα.le,
        ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    rw [show (2 * (m : ℝ) + 2) / 2 = (m : ℝ) + 1 by ring, neg_div, hpow,
      Real.Gamma_nat_eq_factorial, pow_succ]
    push_cast; field_simp [hα.ne', Real.pi_pos.ne']
  · simp only [hmn, ↓reduceIte]
    have hint : Integrable (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) •
        (conj z ^ m * z ^ n)) volume := by
      rw [← integrable_gaussianPlanarMeasure_iff hα.le]
      exact (integrable_norm_pow_gaussianPlanarMeasure hα (m + n)).mono' (by fun_prop)
        (ae_of_all _ fun z ↦ by simp [norm_pow, pow_add])
    rw [hint.integral_eq_integral_circleMap 0]
    have hcircle : ∀ r > (0 : ℝ),
        (∫ θ in -π..π, ((α / π) * Real.exp (-α * ‖circleMap 0 r θ‖ ^ 2)) •
          (conj (circleMap 0 r θ) ^ m * circleMap 0 r θ ^ n)) = 0 := fun r hr ↦ by
      have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
      have hterm : ∀ θ : ℝ, conj (circleMap 0 r θ) ^ m * circleMap 0 r θ ^ n =
          (r ^ (m + n) : ℂ) * Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * I * θ) := fun θ ↦ by
        simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          Complex.conj_I, mul_neg]
        rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul, mul_mul_mul_comm,
          ← pow_add, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hnorm, hterm, Complex.real_smul, ← mul_assoc, intervalIntegral.integral_const_mul]
      rw [integral_exp_mul_complex
        (mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))) Complex.I_ne_zero)]
      have hexp : Complex.exp (((↑n - ↑m : ℤ) : ℂ) * I * (π : ℂ)) =
          Complex.exp (((↑n - ↑m : ℤ) : ℂ) * I * ((-π : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨(n : ℤ) - (m : ℤ), by push_cast; ring⟩
      rw [hexp, sub_self, zero_div, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hcircle r hr, smul_zero],
      integral_zero]

/-! ### 2. Bargmann–Fock Space, Completeness, and Point Evaluation -/

/-- The complex linear submodule of `Lp ℂ 2 (gaussianPlanarMeasure α)` consisting of equivalence
classes admitting an entire representative `f : ℂ → ℂ`. -/
def bargmannFockSubmodule (α : ℝ) : Submodule ℂ (Lp ℂ 2 (gaussianPlanarMeasure α)) where
  carrier := {u | ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ u =ᵐ[gaussianPlanarMeasure α] f}
  zero_mem' := ⟨0, differentiable_const 0, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Membership characterization for `Complex.bargmannFockSubmodule`. -/
@[simp, grind =] theorem mem_bargmannFockSubmodule_iff {α : ℝ}
    {u : Lp ℂ 2 (gaussianPlanarMeasure α)} :
    u ∈ bargmannFockSubmodule α ↔
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ u =ᵐ[gaussianPlanarMeasure α] f := Iff.rfl

/-- Complex conjugation `conj : ℂ → ℂ` belongs to `L²(ℂ, gaussianPlanarMeasure α)` for `α > 0`. -/
theorem memLp_conj_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) :
    MemLp (conj : ℂ → ℂ) 2 (gaussianPlanarMeasure α) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simpa using integrable_norm_pow_gaussianPlanarMeasure hα 2

/-- Non-membership witness in `Lp ℂ 2 (gaussianPlanarMeasure α)`: the `L²` class of `conj` does not
belong to `bargmannFockSubmodule α` when `α > 0`. -/
theorem toLp_conj_notMem_bargmannFockSubmodule {α : ℝ} (hα : 0 < α) :
    (memLp_conj_gaussianPlanarMeasure hα).toLp (conj : ℂ → ℂ) ∉ bargmannFockSubmodule α := by
  rintro ⟨f, hf, hae⟩
  have : (gaussianPlanarMeasure α).IsOpenPosMeasure := isOpenPosMeasure_gaussianPlanarMeasure hα
  have heq : (conj : ℂ → ℂ) = f := Measure.eq_of_ae_eq
    ((memLp_conj_gaussianPlanarMeasure hα).coeFn_toLp.symm.trans hae) continuous_conj hf.continuous
  rw [← heq] at hf
  have huniq := Complex.conjCLE.hasFDerivAt.unique ((hf 0).hasFDerivAt.restrictScalars ℝ)
  have h1 : fderiv ℂ (conj : ℂ → ℂ) 0 1 = 1 := by
    simpa using ContinuousLinearMap.ext_iff.mp huniq.symm 1
  have hI : fderiv ℂ (conj : ℂ → ℂ) 0 I = -I := by
    simpa using ContinuousLinearMap.ext_iff.mp huniq.symm I
  have hlin : fderiv ℂ (conj : ℂ → ℂ) 0 I = I := by
    simpa [h1] using (fderiv ℂ (conj : ℂ → ℂ) 0).map_smul I (1 : ℂ)
  exact Complex.I_ne_zero (by linear_combination (hlin.symm.trans hI) / 2)

private lemma volume_restrict_ball_le_smul_gaussianPlanarMeasure {α R : ℝ} (hα : 0 < α)
    (hR : 0 < R) :
    volume.restrict (ball (0 : ℂ) R) ≤
      ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) •
        (gaussianPlanarMeasure α).restrict (ball (0 : ℂ) R) := by
  let C : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2))
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    ← setLIntegral_one (μ := volume) (s ∩ ball 0 R), Measure.restrict_apply hs,
    ← setLIntegral_one (μ := gaussianPlanarMeasure α) (s ∩ ball 0 R),
    setLIntegral_gaussianPlanarMeasure α (fun _ ↦ 1) (hs.inter isOpen_ball.measurableSet),
    ← lintegral_const_mul C (f := fun z ↦ gaussianPlanarDensity α z * 1)
      ((measurable_gaussianPlanarDensity α).mul measurable_const)]
  refine setLIntegral_mono (f := fun _ ↦ (1 : ℝ≥0∞))
    (g := fun z ↦ C * (gaussianPlanarDensity α z * 1))
    (((measurable_gaussianPlanarDensity α).mul measurable_const).const_mul C) fun z hz ↦ ?_
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz.2
  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hR]; exact hzR.le)
  have hexp : Real.exp (-α * R ^ 2) ≤ Real.exp (-α * ‖z‖ ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  simp only [mul_one, C, gaussianPlanarDensity_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = ((π / α) * Real.exp (α * R ^ 2)) * ((α / π) * Real.exp (-α * R ^ 2)) := by
        rw [mul_mul_mul_comm, div_mul_div_cancel₀ hα.ne', div_self Real.pi_pos.ne', one_mul,
          ← Real.exp_add]; simp
    _ ≤ ((π / α) * Real.exp (α * R ^ 2)) * ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) := by gcongr

private lemma memLp_restrict_ball_of_memLp_gaussianPlanarMeasure {α R : ℝ} (hα : 0 < α)
    (hR : 0 < R) {f : ℂ → ℂ} (hf : MemLp f 2 (gaussianPlanarMeasure α)) :
    MemLp f 2 (volume.restrict (ball (0 : ℂ) R)) :=
  ((hf.restrict (ball 0 R)).smul_measure ENNReal.ofReal_ne_top).mono_measure
    (volume_restrict_ball_le_smul_gaussianPlanarMeasure hα hR)

private lemma eLpNorm_restrict_ball_le_eLpNorm_gaussianPlanarMeasure {α R : ℝ} (hα : 0 < α)
    (hR : 0 < R) (f : ℂ → ℂ) :
    eLpNorm f 2 (volume.restrict (ball (0 : ℂ) R)) ≤
      ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) ^ (1 / (2 : ℝ)) *
        eLpNorm f 2 (gaussianPlanarMeasure α) :=
  calc eLpNorm f 2 (volume.restrict (ball (0 : ℂ) R))
      ≤ eLpNorm f 2 (ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) •
          (gaussianPlanarMeasure α).restrict (ball (0 : ℂ) R)) :=
        eLpNorm_mono_measure f (volume_restrict_ball_le_smul_gaussianPlanarMeasure hα hR)
    _ ≤ ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm f 2 ((gaussianPlanarMeasure α).restrict (ball (0 : ℂ) R)) :=
        eLpNorm_smul_measure_le _ f 2 _
    _ ≤ ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2)) ^ (1 / (2 : ℝ)) *
          eLpNorm f 2 (gaussianPlanarMeasure α) := by
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        gcongr; exact Measure.restrict_le_self

/-- For `α > 0`, `bargmannFockSubmodule α` is closed in `Lp ℂ 2 (gaussianPlanarMeasure α)`. -/
theorem isClosed_bargmannFockSubmodule {α : ℝ} (hα : 0 < α) :
    IsClosed (bargmannFockSubmodule α : Set (Lp ℂ 2 (gaussianPlanarMeasure α))) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hu using hv
  have hunif : ∀ R > (0 : ℝ), ∃ gR : ℂ → ℂ, DifferentiableOn ℂ gR (ball 0 R) ∧
      TendstoLocallyUniformlyOn f gR atTop (ball 0 R) := fun R hR ↦ by
    let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
    let C : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2))
    have hmem : ∀ n, MemLp (f n) 2 (volume.restrict (U : Set ℂ)) := fun n ↦
      memLp_restrict_ball_of_memLp_gaussianPlanarMeasure hα hR ((Lp.memLp (v n)).ae_eq (hu n))
    let w : ℕ → Lp ℂ 2 (volume.restrict (U : Set ℂ)) := fun n ↦ (hmem n).toLp (f n)
    have hcauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let K : ℝ := √C.toReal
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (K + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hw_sub : w m - w n = ((hmem m).sub (hmem n)).toLp (f m - f n) := by
        ext1; filter_upwards [Lp.coeFn_sub (w m) (w n), (hmem m).coeFn_toLp, (hmem n).coeFn_toLp,
          ((hmem m).sub (hmem n)).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      have heLp : eLpNorm (f m - f n) 2 (volume.restrict (U : Set ℂ)) ≤
          C ^ (1 / (2 : ℝ)) * eLpNorm (v m - v n) 2 (gaussianPlanarMeasure α) := by
        rw [eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hu m).sub (hu n)))]
        exact eLpNorm_restrict_ball_le_eLpNorm_gaussianPlanarMeasure hα hR (f m - f n)
      have hfin : C ^ (1 / (2 : ℝ)) * eLpNorm (v m - v n) 2 (gaussianPlanarMeasure α) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (Lp.eLpNorm_ne_top _)
      have htr := ENNReal.toReal_mono hfin heLp
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at htr
      rw [dist_eq_norm, hw_sub, Lp.norm_toLp]
      calc (eLpNorm (f m - f n) 2 (volume.restrict (U : Set ℂ))).toReal
          ≤ K * ‖v m - v n‖ := by rwa [Lp.norm_def]
        _ ≤ (K + 1) * dist (v m) (v n) := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact TauCeti.HolomorphicFunctions.exists_tendstoLocallyUniformlyOn_of_cauchySeq
      (fun K _ hKU ↦ ⟨1, ENNReal.one_ne_top, by
        rw [one_smul]; exact Measure.restrict_mono hKU le_rfl⟩)
      (fun n ↦ (hf n).differentiableOn) (fun n ↦ (hmem n).coeFn_toLp) hcauchy
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hloc : TendstoLocallyUniformlyOn f g atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨gR, _, hgR⟩ := hunif (max R 1) (by positivity)
    have hgR_K : TendstoUniformlyOn f gR atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hgR K
        (hR.trans (ball_subset_ball (le_max_left R 1))) hK
    exact hgR_K.congr_right fun z hz ↦ (hgR_K.tendsto_at hz).limUnder_eq.symm
  refine ⟨g, differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun n ↦ (hf n).differentiableOn) isOpen_univ), ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hu] with z hz hzu
  exact tendsto_nhds_unique hz (((hloc.tendsto_at (mem_univ z)).comp hns.tendsto_atTop).congr
    fun n ↦ (hzu (ns n)).symm)

/-- The Bargmann–Fock space `𝓕_α²(ℂ)` of entire functions square-integrable against
`gaussianPlanarMeasure α`, modeled as the subtype of `bargmannFockSubmodule α`. -/
def BargmannFockSpace (α : ℝ) : Type := ↥(bargmannFockSubmodule α)

namespace BargmannFockSpace

/-- Normed additive group structure on `BargmannFockSpace α` inherited from `L²(μ_α)`. -/
instance instNormedAddCommGroup (α : ℝ) : NormedAddCommGroup (BargmannFockSpace α) :=
  inferInstanceAs (NormedAddCommGroup ↥(bargmannFockSubmodule α))

/-- Complex inner product space structure on `BargmannFockSpace α` inherited from `L²(μ_α)`. -/
instance instInnerProductSpace (α : ℝ) : InnerProductSpace ℂ (BargmannFockSpace α) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(bargmannFockSubmodule α))

/-- Embedding of `BargmannFockSpace α` into the ambient `L²(μ_α)` space. -/
def toLp (α : ℝ) (f : BargmannFockSpace α) : Lp ℂ 2 (gaussianPlanarMeasure α) :=
  (f : ↥(bargmannFockSubmodule α)).val

/-- Injectivity of the embedding `BargmannFockSpace.toLp α`. -/
theorem toLp_injective (α : ℝ) : Function.Injective (toLp α) := fun _ _ h ↦ Subtype.ext h

/-- The embedding `toLp α` preserves `0`. -/
@[simp] theorem toLp_zero (α : ℝ) : toLp α 0 = 0 := rfl

/-- The embedding `toLp α` preserves negation. -/
@[simp] theorem toLp_neg (α : ℝ) (f : BargmannFockSpace α) : toLp α (-f) = -toLp α f := rfl

/-- The embedding `toLp α` preserves the `L²` norm. -/
@[simp] theorem norm_toLp (α : ℝ) (f : BargmannFockSpace α) : ‖toLp α f‖ = ‖f‖ := rfl

/-- The embedding `toLp α` preserves addition. -/
@[simp] theorem toLp_add (α : ℝ) (f g : BargmannFockSpace α) :
    toLp α (f + g) = toLp α f + toLp α g := rfl

/-- The embedding `toLp α` preserves subtraction. -/
@[simp] theorem toLp_sub (α : ℝ) (f g : BargmannFockSpace α) :
    toLp α (f - g) = toLp α f - toLp α g := rfl

/-- The embedding `toLp α` preserves complex scalar multiplication. -/
@[simp] theorem toLp_smul (α : ℝ) (c : ℂ) (f : BargmannFockSpace α) :
    toLp α (c • f) = c • toLp α f := rfl

/-- The embedding `toLp α` preserves the `L²` inner product. -/
@[simp] theorem inner_toLp (α : ℝ) (f g : BargmannFockSpace α) :
    ⟪toLp α f, toLp α g⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Completeness of `BargmannFockSpace α` as a Hilbert space for `α > 0`. -/
instance instCompleteSpace (α : ℝ) [hα : Fact (0 < α)] : CompleteSpace (BargmannFockSpace α) :=
  (isClosed_bargmannFockSubmodule hα.out).completeSpace_coe

/-- Locally uniform `L²`-to-pointwise bound for the chosen entire representative. -/
theorem exists_norm_choose_le {α : ℝ} [hα : Fact (0 < α)] (z : ℂ) :
    ∃ C : ℝ, ∀ g : BargmannFockSpace α,
      ‖(g : ↥(bargmannFockSubmodule α)).property.choose z‖ ≤ C * ‖g‖ := by
  let R : ℝ := ‖z‖ + 2
  have hR : 0 < R := by positivity
  let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
  have hball : closedBall z 1 ⊆ (U : Set ℂ) := fun w hw ↦ by
    rw [show (U : Set ℂ) = ball 0 R from rfl, mem_ball_zero_iff]
    have hzw : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
    calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_insert' w z
      _ < ‖z‖ + 2 := by linarith
  let Cvol : ℝ := (volume.real (ball (0 : ℂ) 1))⁻¹ *
    ((volume (ball (0 : ℂ) 1)) ^ (1 / 2 : ℝ)).toReal
  let Cgauss : ℝ≥0∞ := ENNReal.ofReal ((π / α) * Real.exp (α * R ^ 2))
  refine ⟨Cvol * √Cgauss.toReal, fun g ↦ ?_⟩
  let fg := (g : ↥(bargmannFockSubmodule α)).property.choose
  have hfg_ae : toLp α g =ᵐ[gaussianPlanarMeasure α] fg :=
    (g : ↥(bargmannFockSubmodule α)).property.choose_spec.2
  have hmem : MemLp fg 2 (volume.restrict (U : Set ℂ)) :=
    memLp_restrict_ball_of_memLp_gaussianPlanarMeasure hα.out hR
      ((Lp.memLp (toLp α g)).ae_eq hfg_ae)
  have hlp : ‖fg z‖ ≤ Cvol * ‖hmem.toLp fg‖ := by
    simpa [Cvol] using TauCeti.HolomorphicFunctions.norm_le_Lp_norm
      (g : ↥(bargmannFockSubmodule α)).property.choose_spec.1.differentiableOn hmem.coeFn_toLp
      zero_lt_one hball (c := 1) ENNReal.one_ne_top
      (by rw [one_smul]; exact Measure.restrict_mono (ball_subset_closedBall.trans hball) le_rfl)
  have heLp : eLpNorm fg 2 (volume.restrict (U : Set ℂ)) ≤
      Cgauss ^ (1 / (2 : ℝ)) * eLpNorm (toLp α g) 2 (gaussianPlanarMeasure α) := by
    rw [eLpNorm_congr_ae hfg_ae]
    exact eLpNorm_restrict_ball_le_eLpNorm_gaussianPlanarMeasure hα.out hR fg
  have hfin : Cgauss ^ (1 / (2 : ℝ)) * eLpNorm (toLp α g) 2 (gaussianPlanarMeasure α) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top _)
  have htr := ENNReal.toReal_mono hfin heLp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Lp.norm_def] at htr
  calc ‖fg z‖ ≤ Cvol * ‖hmem.toLp fg‖ := hlp
    _ = Cvol * (eLpNorm fg 2 (volume.restrict (U : Set ℂ))).toReal := by rw [Lp.norm_toLp]
    _ ≤ Cvol * (√Cgauss.toReal * ‖toLp α g‖) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = (Cvol * √Cgauss.toReal) * ‖g‖ := by dsimp only [Cvol]; rw [norm_toLp]; ring

/-- Scalar reproducing kernel Hilbert space structure on `BargmannFockSpace α` (`α > 0`), whose
function coercion maps each class to its unique entire representative on `ℂ`. -/
instance instRKHS (α : ℝ) [Fact (0 < α)] : RKHS ℂ (BargmannFockSpace α) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦ LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ (f : ↥(bargmannFockSubmodule α)).property.choose z
      map_add' := fun f g ↦ congrFun (Measure.eq_of_ae_eq
        (((f + g : ↥(bargmannFockSubmodule α)).property.choose_spec.2).symm.trans
          ((Lp.coeFn_add (toLp α f) (toLp α g)).trans
            ((f : ↥(bargmannFockSubmodule α)).property.choose_spec.2.add
              (g : ↥(bargmannFockSubmodule α)).property.choose_spec.2)))
        (f + g : ↥(bargmannFockSubmodule α)).property.choose_spec.1.continuous
        ((f : ↥(bargmannFockSubmodule α)).property.choose_spec.1.add
          (g : ↥(bargmannFockSubmodule α)).property.choose_spec.1).continuous) z
      map_smul' := fun c f ↦ by
        simpa using congrFun (Measure.eq_of_ae_eq
          (((c • f : ↥(bargmannFockSubmodule α)).property.choose_spec.2).symm.trans
            ((Lp.coeFn_smul c (toLp α f)).trans
              ((f : ↥(bargmannFockSubmodule α)).property.choose_spec.2.const_smul c)))
          (c • f : ↥(bargmannFockSubmodule α)).property.choose_spec.1.continuous
          ((f : ↥(bargmannFockSubmodule α)).property.choose_spec.1.const_smul c).continuous) z }
    (exists_norm_choose_le z)
  coeCLM_injective := fun f g hfg ↦ toLp_injective α <| Lp.ext <| by
    filter_upwards [(f : ↥(bargmannFockSubmodule α)).property.choose_spec.2,
      (g : ↥(bargmannFockSubmodule α)).property.choose_spec.2] with z hf hg
    have hz : (f : ↥(bargmannFockSubmodule α)).property.choose z =
      (g : ↥(bargmannFockSubmodule α)).property.choose z := congrFun hfg z
    dsimp only [toLp]; rw [hf, hg, hz]

/-- Construct an element of `BargmannFockSpace α` from an entire `L²(μ_α)` function. -/
def ofEntire {α : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPlanarMeasure α)) : BargmannFockSpace α :=
  ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- Definitional equation for `BargmannFockSpace.ofEntire`. -/
theorem ofEntire_def {α : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPlanarMeasure α)) :
    ofEntire hf hm = ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩ := rfl

section RKHSAPI

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Every element of `BargmannFockSpace α` coerces to an entire function on `ℂ`. -/
@[fun_prop] theorem differentiable (f : BargmannFockSpace α) : Differentiable ℂ (f : ℂ → ℂ) :=
  (f : ↥(bargmannFockSubmodule α)).property.choose_spec.1

/-- Every element of `BargmannFockSpace α` coerces to a continuous function on `ℂ`. -/
@[fun_prop] theorem continuous (f : BargmannFockSpace α) : Continuous (f : ℂ → ℂ) :=
  (differentiable f).continuous

/-- `(f : ℂ → ℂ)` agrees `gaussianPlanarMeasure α`-almost everywhere with `toLp α f`. -/
theorem coeFn_ae_eq (f : BargmannFockSpace α) :
    toLp α f =ᵐ[gaussianPlanarMeasure α] (f : ℂ → ℂ) :=
  (f : ↥(bargmannFockSubmodule α)).property.choose_spec.2

/-- Any entire function almost everywhere equal to `toLp α f` agrees with `f` everywhere on `ℂ`. -/
theorem eq_of_ae_eq (f : BargmannFockSpace α) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hu : toLp α f =ᵐ[gaussianPlanarMeasure α] g) : (f : ℂ → ℂ) = g :=
  Measure.eq_of_ae_eq ((coeFn_ae_eq f).symm.trans hu) (continuous f) hg.continuous

/-- Every `f : BargmannFockSpace α` satisfies `MemLp f 2 (gaussianPlanarMeasure α)`. -/
theorem memLp (f : BargmannFockSpace α) : MemLp (f : ℂ → ℂ) 2 (gaussianPlanarMeasure α) :=
  (Lp.memLp (toLp α f)).ae_eq (coeFn_ae_eq f)

/-- Pointwise evaluation of `BargmannFockSpace.ofEntire hf hm` agrees with `f`. -/
@[simp, grind =] theorem ofEntire_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPlanarMeasure α)) (z : ℂ) : ofEntire hf hm z = f z :=
  congrFun (eq_of_ae_eq (ofEntire hf hm) hf hm.coeFn_toLp) z

/-- Function coercion of `BargmannFockSpace.ofEntire hf hm` equals `f`. -/
@[simp] theorem coe_ofEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : MemLp f 2 (gaussianPlanarMeasure α)) :
    ((ofEntire hf hm : BargmannFockSpace α) : ℂ → ℂ) = f := funext (ofEntire_apply hf hm)

/-- `BargmannFockSpace α` is nontrivial when `α > 0`. -/
instance instNontrivial : Nontrivial (BargmannFockSpace α) :=
  ⟨ofEntire (differentiable_const 1) (memLp_const 1), 0, fun h ↦ by
    simpa using congrArg (fun g : BargmannFockSpace α ↦ g 0) h⟩

/-- Squared norm of `f : BargmannFockSpace α` as an integral against `gaussianPlanarMeasure α`. -/
theorem norm_sq_eq_integral (f : BargmannFockSpace α) :
    ‖f‖ ^ 2 = ∫ z : ℂ, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (toLp α f) (toLp α f))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f] with z hz
  change RCLike.re ⟪(toLp α f : ℂ → ℂ) z, (toLp α f : ℂ → ℂ) z⟫_ℂ = ‖f z‖ ^ 2
  rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Integrability of `z ↦ ‖f z‖ ^ 2` against `gaussianPlanarMeasure α`. -/
theorem integrable_norm_sq (f : BargmannFockSpace α) :
    Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2) (gaussianPlanarMeasure α) :=
  (memLp_two_iff_integrable_sq_norm (continuous f).aestronglyMeasurable).mp (memLp f)

/-- Integrability of `z ↦ conj (f z) * g z` against `gaussianPlanarMeasure α`. -/
theorem integrable_conj_mul (f g : BargmannFockSpace α) :
    Integrable (fun z : ℂ ↦ conj (f z) * g z) (gaussianPlanarMeasure α) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (toLp α f) (toLp α g)).congr ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(toLp α f : ℂ → ℂ) z, (toLp α g : ℂ → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- Inner product on `BargmannFockSpace α` as an integral against `gaussianPlanarMeasure α`. -/
theorem inner_eq_integral (f g : BargmannFockSpace α) :
    ⟪f, g⟫_ℂ = ∫ z : ℂ, conj (f z) * g z ∂gaussianPlanarMeasure α := by
  rw [← inner_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with z hf hg
  change ⟪(toLp α f : ℂ → ℂ) z, (toLp α g : ℂ → ℂ) z⟫_ℂ = conj (f z) * g z
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- Non-membership witness: the entire function `z ↦ exp (α * z ^ 2)` does not belong to
`L²(ℂ, gaussianPlanarMeasure α)` for `α > 0`. -/
theorem not_memLp_exp_mul_sq :
    ¬ MemLp (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z ^ 2)) 2 (gaussianPlanarMeasure α) := by
  have hpos : 0 < α := hα.out
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), integrable_gaussianPlanarMeasure_iff hpos.le]
  intro hint
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ici (0 : ℝ) ×ˢ Icc (-1 : ℝ) 1)
  have hT_meas : MeasurableSet T :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ici.prod measurableSet_Icc)
  have hlow : ∀ z ∈ T, (α / π) * Real.exp (-3 * α) ≤
      ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖Complex.exp ((α : ℂ) * z ^ 2)‖ ^ 2 := by
    rintro z ⟨hx, hy1, hy2⟩
    simp only [Complex.measurableEquivRealProd_apply] at hx hy1 hy2
    have hy_sq : z.im ^ 2 ≤ 1 := by nlinarith
    have hre : ((α : ℂ) * z ^ 2).re = α * (z.re ^ 2 - z.im ^ 2) := by
      rw [sq, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, hre,
      mul_assoc (α / π), ← Real.exp_add, Complex.sq_norm, normSq_apply, ← sq, ← sq]
    gcongr; nlinarith
  have hvol_T : volume T = ∞ := by
    dsimp only [T]
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ici.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Ici, Real.volume_Icc]
  have hconst_int : IntegrableOn (fun _ : ℂ ↦ (α / π) * Real.exp (-3 * α)) T volume := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hT_meas] with z hz
    rw [Real.norm_of_nonneg (by positivity), smul_eq_mul]; exact hlow z hz
  rcases (integrableOn_const_iff).mp hconst_int with hzero | hlt
  · exact (by positivity : (0 : ℝ) < (α / π) * Real.exp (-3 * α)).ne' (eNorm_eq_zero.mp hzero)
  · exact hlt.ne hvol_T

end RKHSAPI

end BargmannFockSpace

/-! ### 3. Reproducing Kernel, Growth Order, and Resolution of the Identity -/

/-- Exponential kernel functions `ζ ↦ exp (α * conj z * ζ)` belong to
`L²(ℂ, gaussianPlanarMeasure α)` for `α > 0`. -/
theorem memLp_exp_mul_conj_mul {α : ℝ} (hα : 0 < α) (z : ℂ) :
    MemLp (fun ζ : ℂ ↦ Complex.exp ((α : ℂ) * conj z * ζ)) 2 (gaussianPlanarMeasure α) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), integrable_gaussianPlanarMeasure_iff hα.le]
  have heq : (fun ζ : ℂ ↦ ((α / π) * Real.exp (-α * ‖ζ‖ ^ 2)) •
      ‖Complex.exp ((α : ℂ) * conj z * ζ)‖ ^ 2) =
      fun ζ : ℂ ↦ Real.exp (α * ‖z‖ ^ 2) * ((α / π) * Real.exp (-α * ‖ζ - z‖ ^ 2)) := by
    ext ζ
    rw [smul_eq_mul, Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc (α / π),
      ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    simp only [Complex.sq_norm, normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [heq]; exact ((integrable_gaussianPlanarDensity_real hα).comp_sub_right z).const_mul _

/-- The Bargmann–Fock reproducing kernel `K_z(ζ) = exp (α * conj z * ζ)` at `z : ℂ`. -/
def fockKernel (α : ℝ) [hα : Fact (0 < α)] (z : ℂ) : BargmannFockSpace α :=
  BargmannFockSpace.ofEntire (by fun_prop) (memLp_exp_mul_conj_mul hα.out z)

section KernelAPI

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `Complex.fockKernel`. -/
theorem fockKernel_def (z : ℂ) :
    fockKernel α z = BargmannFockSpace.ofEntire (by fun_prop) (memLp_exp_mul_conj_mul hα.out z) :=
  rfl

/-- Pointwise evaluation `fockKernel α z ζ = exp (α * conj z * ζ)`. -/
@[simp, grind =] theorem fockKernel_apply (z ζ : ℂ) :
    fockKernel α z ζ = Complex.exp ((α : ℂ) * conj z * ζ) := by simp [fockKernel_def]

/-- Reproducing property of `fockKernel`: `⟪fockKernel α z, f⟫_ℂ = f z`. -/
@[simp, grind =] theorem inner_fockKernel_left (z : ℂ) (f : BargmannFockSpace α) :
    ⟪fockKernel α z, f⟫_ℂ = f z := by
  have hpos : 0 < α := hα.out
  let c : ℂ := Complex.exp (-((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))
  let g : ℂ → ℂ := fun ζ ↦
    f (ζ + z) * Complex.exp (-(α : ℂ) * conj z * ζ - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))
  let H : ℂ → ℂ := fun w ↦ ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) • (conj (fockKernel α z w) * f w)
  have hg : Differentiable ℂ g := by have hf := f.differentiable; fun_prop
  have hH_int : Integrable H volume :=
    (integrable_gaussianPlanarMeasure_iff hpos.le).mp ((fockKernel α z).integrable_conj_mul f)
  have hns : ∀ w : ℂ, ((-α * ‖w‖ ^ 2 : ℝ) : ℂ) = -(α : ℂ) * (conj w * w) := fun w ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, ← Complex.conj_mul']
  have hpoint : ∀ ζ : ℂ, ((α / π) * Real.exp (-α * ‖ζ‖ ^ 2)) • g ζ = c * H (ζ + z) := fun ζ ↦ by
    dsimp only [g, H, c]
    rw [fockKernel_apply, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul (α / π),
      Complex.ofReal_mul (α / π), Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_conj,
      hns ζ, hns (ζ + z)]
    simp only [map_mul, map_add, Complex.conj_ofReal, RCLike.conj_conj]
    calc ((α / π : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * (conj ζ * ζ)) *
            (f (ζ + z) * Complex.exp (-(α : ℂ) * conj z * ζ - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)))
        = ((α / π : ℝ) : ℂ) * f (ζ + z) * (Complex.exp (-(α : ℂ) * (conj ζ * ζ)) *
            Complex.exp (-(α : ℂ) * conj z * ζ - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))) := by ring
      _ = ((α / π : ℝ) : ℂ) * f (ζ + z) * Complex.exp (-((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) +
            (-(α : ℂ) * ((conj ζ + conj z) * (ζ + z)) + (α : ℂ) * z * (conj ζ + conj z))) := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = Complex.exp (-((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) * (((α / π : ℝ) : ℂ) *
            Complex.exp (-(α : ℂ) * ((conj ζ + conj z) * (ζ + z))) *
            (Complex.exp ((α : ℂ) * z * (conj ζ + conj z)) * f (ζ + z))) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
  have hg_int : Integrable g (gaussianPlanarMeasure α) := by
    rw [integrable_gaussianPlanarMeasure_iff hpos.le]
    simp_rw [hpoint]; exact (hH_int.comp_add_right z).const_mul c
  have hmean := integral_entire_gaussianPlanarMeasure_eq_zero hpos hg hg_int
  rw [integral_gaussianPlanarMeasure hpos.le] at hmean; simp_rw [hpoint] at hmean
  rw [integral_const_mul, integral_add_right_eq_self H z,
    show g 0 = c * f z by simp [g, c, mul_comm],
    ← (show ⟪fockKernel α z, f⟫_ℂ = ∫ w : ℂ, H w by
      rw [BargmannFockSpace.inner_eq_integral, integral_gaussianPlanarMeasure hpos.le])] at hmean
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmean

/-- Identification of `fockKernel α z` with `RKHS.kerFun (BargmannFockSpace α) z 1`. -/
theorem fockKernel_eq_kerFun (z : ℂ) :
    fockKernel α z = RKHS.kerFun (BargmannFockSpace α) z 1 :=
  ext_inner_right ℂ fun _ ↦ by simp [RKHS.kerFun_inner]

/-- Inner product between two Bargmann–Fock reproducing kernels. -/
theorem inner_fockKernel (z w : ℂ) :
    ⟪fockKernel α z, fockKernel α w⟫_ℂ = Complex.exp ((α : ℂ) * z * conj w) := by
  rw [inner_fockKernel_left, fockKernel_apply]; ring_nf

/-- Norm of `fockKernel α z`. -/
@[simp] theorem norm_fockKernel (z : ℂ) : ‖fockKernel α z‖ = Real.exp (α / 2 * ‖z‖ ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_fockKernel, mul_assoc, mul_comm z, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    show RCLike.re ((Real.exp (α * ‖z‖ ^ 2) : ℝ) : ℂ) = Real.exp (α * ‖z‖ ^ 2) from
      Complex.ofReal_re _,
    sq (Real.exp _), ← Real.exp_add]
  congr 1; ring

/-- Every reproducing kernel vector `fockKernel α z` is nonzero. -/
theorem fockKernel_ne_zero (z : ℂ) : fockKernel α z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_fockKernel]; positivity

end KernelAPI

/-- Normalized reproducing kernel `k̃_z = NormedSpace.normalize (fockKernel α z)`. -/
def fockNormKernel (α : ℝ) [Fact (0 < α)] (z : ℂ) : BargmannFockSpace α :=
  NormedSpace.normalize (fockKernel α z)

section NormKernelAPI

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `Complex.fockNormKernel`. -/
theorem fockNormKernel_def (z : ℂ) :
    fockNormKernel α z = NormedSpace.normalize (fockKernel α z) := rfl

/-- Scalar-multiple representation of `fockNormKernel α z` in terms of `fockKernel α z`. -/
theorem fockNormKernel_eq_smul (z : ℂ) :
    fockNormKernel α z = ((Real.exp (-(α / 2) * ‖z‖ ^ 2) : ℝ) : ℂ) • fockKernel α z := by
  rw [fockNormKernel_def, NormedSpace.normalize, norm_fockKernel, ← Real.exp_neg, neg_mul,
    Complex.coe_smul]

/-- Pointwise evaluation of the normalized Bargmann–Fock reproducing kernel. -/
@[simp, grind =] theorem fockNormKernel_apply (z ζ : ℂ) :
    fockNormKernel α z ζ =
      Complex.exp ((α : ℂ) * conj z * ζ - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
  rw [fockNormKernel_eq_smul, RKHS.coe_smul, Pi.smul_apply, fockKernel_apply, smul_eq_mul,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Unit norm `‖fockNormKernel α z‖ = 1`. -/
@[simp] theorem norm_fockNormKernel (z : ℂ) : ‖fockNormKernel α z‖ = 1 :=
  NormedSpace.norm_normalize (fockKernel_ne_zero z)

/-- Reproducing evaluation `⟪fockNormKernel α z, f⟫_ℂ = f z * exp (-(α / 2) * ‖z‖ ^ 2)`. -/
@[simp, grind =] theorem inner_fockNormKernel_left (z : ℂ) (f : BargmannFockSpace α) :
    ⟪fockNormKernel α z, f⟫_ℂ = f z * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  rw [fockNormKernel_eq_smul, inner_smul_left, inner_fockKernel_left, Complex.conj_ofReal, mul_comm]

/-- Inner product between two normalized Bargmann–Fock reproducing kernels. -/
theorem inner_fockNormKernel (z w : ℂ) :
    ⟪fockNormKernel α z, fockNormKernel α w⟫_ℂ =
      Complex.exp ((α : ℂ) * z * conj w - ((α / 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  rw [inner_fockNormKernel_left, fockNormKernel_apply, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Gaussian off-diagonal modulus of the normalized reproducing kernel inner product. -/
@[grind =] theorem norm_inner_fockNormKernel (z w : ℂ) :
    ‖⟪fockNormKernel α z, fockNormKernel α w⟫_ℂ‖ = Real.exp (-(α / 2) * ‖z - w‖ ^ 2) := by
  rw [inner_fockNormKernel, Complex.norm_exp]; congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, normSq_apply]
  ring

end NormKernelAPI

namespace BargmannFockSpace

private lemma norm_starProjection_sq_eq_sum {α : ℝ} (V : Submodule ℂ (BargmannFockSpace α))
    [FiniteDimensional ℂ V] (x : BargmannFockSpace α) :
    ‖V.starProjection x‖ ^ 2 = ∑ i : Fin (Module.finrank ℂ V),
      ‖⟪x, ((stdOrthonormalBasis ℂ V i) : BargmannFockSpace α)⟫_ℂ‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ V
  have h1 : ‖V.starProjection x‖ = ‖V.orthogonalProjectionOnto x‖ := V.norm_coe _
  rw [h1, ← b.sum_sq_norm_inner_right (V.orthogonalProjectionOnto x)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]

section GrowthAndResolution

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Sharp pointwise growth bound `‖f z‖ ≤ exp (α / 2 * ‖z‖ ^ 2) * ‖f‖` on `BargmannFockSpace α`. -/
theorem norm_apply_le (f : BargmannFockSpace α) (z : ℂ) :
    ‖f z‖ ≤ Real.exp (α / 2 * ‖z‖ ^ 2) * ‖f‖ :=
  calc ‖f z‖ = ‖⟪fockKernel α z, f⟫_ℂ‖ := by rw [inner_fockKernel_left]
    _ ≤ ‖fockKernel α z‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = Real.exp (α / 2 * ‖z‖ ^ 2) * ‖f‖ := by rw [norm_fockKernel]

/-- Every element of `BargmannFockSpace α` has entire growth order at most `2`. -/
theorem orderLE_two (f : BargmannFockSpace α) : TauCeti.OrderLE (f : ℂ → ℂ) 2 :=
  TauCeti.orderLE_def.mpr fun _ hA' ↦
    (Asymptotics.IsBigO.of_bound ‖f‖ <| by
      filter_upwards with z
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_two, mul_comm ‖f‖]
      exact f.norm_apply_le z).trans (TauCeti.isBigO_exp_mul_norm_rpow (α / 2) hA')

private lemma mul_norm_inner_fockNormKernel_sq_eq (f : BargmannFockSpace α) (w : ℂ) :
    (α / π) * ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2 =
      ((α / π) * Real.exp (-α * ‖w‖ ^ 2)) • ‖f w‖ ^ 2 := by
  rw [inner_fockNormKernel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      smul_eq_mul]
  calc (α / π) * (‖f w‖ ^ 2 * Real.exp (2 * (-(α / 2) * ‖w‖ ^ 2)))
      = (α / π) * Real.exp (2 * (-(α / 2) * ‖w‖ ^ 2)) * ‖f w‖ ^ 2 := by ring
    _ = (α / π) * Real.exp (-α * ‖w‖ ^ 2) * ‖f w‖ ^ 2 := by congr 3; ring

/-- Planar Lebesgue integrability of `w ↦ ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2`. -/
theorem integrable_norm_inner_fockNormKernel_sq (f : BargmannFockSpace α) :
    Integrable (fun w : ℂ ↦ ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2) volume := by
  have hpos : 0 < α := hα.out
  refine (((integrable_gaussianPlanarMeasure_iff hpos.le).mp f.integrable_norm_sq).const_mul
    (α / π)⁻¹).congr (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [← mul_norm_inner_fockNormKernel_sq_eq, inv_mul_cancel_left₀ (by positivity)]

/-- Bargmann's resolution identity `(α / π) * ∫ w, ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem mul_integral_norm_inner_fockNormKernel_sq (f : BargmannFockSpace α) :
    (α / π) * (∫ w : ℂ, ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [f.norm_sq_eq_integral, integral_gaussianPlanarMeasure hα.out.le, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (mul_norm_inner_fockNormKernel_sq_eq f))

/-- Planar Lebesgue integrability of `w ↦ ‖V.starProjection (fockNormKernel α w)‖ ^ 2` for any
finite-dimensional subspace `V` of `BargmannFockSpace α`. -/
theorem integrable_norm_starProjection_fockNormKernel_sq
    (V : Submodule ℂ (BargmannFockSpace α)) [FiniteDimensional ℂ V] :
    Integrable (fun w : ℂ ↦ ‖V.starProjection (fockNormKernel α w)‖ ^ 2) volume := by
  simp_rw [norm_starProjection_sq_eq_sum V]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_norm_inner_fockNormKernel_sq ((stdOrthonormalBasis ℂ V i) : BargmannFockSpace α)

/-- Projection trace `(α / π) * ∫ w, ‖V.starProjection (fockNormKernel α w)‖ ^ 2 = finrank ℂ V`. -/
theorem mul_integral_norm_starProjection_fockNormKernel_sq
    (V : Submodule ℂ (BargmannFockSpace α)) [FiniteDimensional ℂ V] :
    (α / π) * (∫ w : ℂ, ‖V.starProjection (fockNormKernel α w)‖ ^ 2) =
      (Module.finrank ℂ V : ℝ) := by
  let b := stdOrthonormalBasis ℂ V
  simp_rw [norm_starProjection_sq_eq_sum V]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_norm_inner_fockNormKernel_sq ((b i) : BargmannFockSpace α), Finset.mul_sum]
  have hterm : ∀ i : Fin (Module.finrank ℂ V),
      (α / π) * (∫ w : ℂ, ‖⟪fockNormKernel α w, ((b i) : BargmannFockSpace α)⟫_ℂ‖ ^ 2) = 1 :=
    fun i ↦ by
      rw [mul_integral_norm_inner_fockNormKernel_sq, V.norm_coe, b.orthonormal.1 i, one_pow]
  simp_rw [hterm]; simp

end GrowthAndResolution

end BargmannFockSpace

/-! ### 4. Orthonormal Monomial Hilbert Basis -/

/-- Normalized Bargmann–Fock monomial `e_n(z) = √(α ^ n / n!) * z ^ n` in `BargmannFockSpace α`. -/
def fockMonomial (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) : BargmannFockSpace α :=
  BargmannFockSpace.ofEntire (f := fun z : ℂ ↦ ((Real.sqrt (α ^ n / n.factorial) : ℝ) : ℂ) * z ^ n)
    (by fun_prop) ((memLp_pow_gaussianPlanarMeasure hα.out n).const_mul _)

section MonomialAPI

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Definitional equation for `Complex.fockMonomial`. -/
theorem fockMonomial_def (n : ℕ) :
    fockMonomial α n = BargmannFockSpace.ofEntire
      (f := fun z : ℂ ↦ ((Real.sqrt (α ^ n / n.factorial) : ℝ) : ℂ) * z ^ n)
      (by fun_prop) ((memLp_pow_gaussianPlanarMeasure hα.out n).const_mul _) := rfl

/-- Pointwise evaluation `fockMonomial α n z = √(α ^ n / n!) * z ^ n`. -/
@[simp, grind =] theorem fockMonomial_apply (n : ℕ) (z : ℂ) :
    fockMonomial α n z = ((Real.sqrt (α ^ n / Nat.factorial n) : ℝ) : ℂ) * z ^ n := by
  rw [fockMonomial_def, BargmannFockSpace.ofEntire_apply]

/-- Normalized monomials `fockMonomial α` form an orthonormal family in `BargmannFockSpace α`. -/
theorem orthonormal_fockMonomial : Orthonormal ℂ (fockMonomial α) := by
  have hpos : 0 < α := hα.out
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [BargmannFockSpace.inner_eq_integral]
  have heq : (fun z : ℂ ↦ conj (fockMonomial α m z) * fockMonomial α n z) =
      fun z : ℂ ↦ (((Real.sqrt (α ^ m / m.factorial) * Real.sqrt (α ^ n / n.factorial)) : ℝ) : ℂ) *
        (conj z ^ m * z ^ n) := by
    ext z; simp only [fockMonomial_apply, map_mul, Complex.conj_ofReal, map_pow, Complex.ofReal_mul]
    ring
  rw [heq, integral_const_mul, integral_conj_pow_mul_pow_gaussianPlanarMeasure hpos m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; rw [Real.mul_self_sqrt (by positivity)]
    have hfn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    push_cast; field_simp [hpos.ne', hfn]
  · simp [hmn]

/-- Taylor coefficient formula for inner products with `fockMonomial α n`. -/
theorem BargmannFockSpace.inner_fockMonomial_left (n : ℕ) (f : BargmannFockSpace α) :
    ⟪fockMonomial α n, f⟫_ℂ =
      iteratedDeriv n (f : ℂ → ℂ) 0 / ((Real.sqrt (α ^ n * Nat.factorial n) : ℝ) : ℂ) := by
  have hpos : 0 < α := hα.out
  let zn : BargmannFockSpace α :=
    BargmannFockSpace.ofEntire (by fun_prop) (memLp_pow_gaussianPlanarMeasure hpos n)
  have hint_f : Integrable (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) •
      (conj z ^ n * f z)) volume := by
    rw [← integrable_gaussianPlanarMeasure_iff hpos.le]; simpa [zn] using zn.integrable_conj_mul f
  have hint_zn : Integrable (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) •
      (conj z ^ n * z ^ n)) volume := by
    rw [← integrable_gaussianPlanarMeasure_iff hpos.le]; simpa [zn] using zn.integrable_conj_mul zn
  have hm1 := integral_conj_pow_mul_pow_gaussianPlanarMeasure hpos n n
  simp only [↓reduceIte] at hm1
  rw [integral_gaussianPlanarMeasure hpos.le, hint_zn.integral_eq_integral_circleMap 0] at hm1
  have hmom : (∫ z : ℂ, conj z ^ n * f z ∂gaussianPlanarMeasure α) =
      iteratedDeriv n (f : ℂ → ℂ) 0 / (α : ℂ) ^ n := by
    rw [integral_gaussianPlanarMeasure hpos.le, hint_f.integral_eq_integral_circleMap 0,
      setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_,
      integral_const_mul (iteratedDeriv n (f : ℂ → ℂ) 0 / n.factorial), hm1]
    · have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      field_simp [hpos.ne', hfn]
    · have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
      have hc2 : ∀ θ, conj (circleMap 0 r θ) ^ n * circleMap 0 r θ ^ n = (r : ℂ) ^ (2 * n) :=
        fun θ ↦ by rw [← mul_pow, Complex.conj_mul', hnorm θ, ← pow_mul]
      change r • (∫ θ in -π..π, ((α / π) * Real.exp (-α * ‖circleMap 0 r θ‖ ^ 2)) •
          (conj (circleMap 0 r θ) ^ n * f (circleMap 0 r θ))) =
        (iteratedDeriv n (f : ℂ → ℂ) 0 / n.factorial) *
          (r • ∫ θ in -π..π, ((α / π) * Real.exp (-α * ‖circleMap 0 r θ‖ ^ 2)) •
            (conj (circleMap 0 r θ) ^ n * circleMap 0 r θ ^ n))
      simp_rw [hnorm, hc2, intervalIntegral.integral_smul,
        circleIntegral_conj_pow_mul_entire f.differentiable n hr, intervalIntegral.integral_const,
        show π - -π = 2 * π by ring, Complex.real_smul]
      push_cast; ring
  have hinner : ⟪fockMonomial α n, f⟫_ℂ =
      ((Real.sqrt (α ^ n / n.factorial) : ℝ) : ℂ) *
        ∫ z : ℂ, conj z ^ n * f z ∂gaussianPlanarMeasure α := by
    rw [BargmannFockSpace.inner_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [fockMonomial_apply, map_mul, Complex.conj_ofReal, map_pow]; ring)
  rw [hinner, hmom]
  have hfnR : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsqrtC : ((Real.sqrt (α ^ n / n.factorial) : ℝ) : ℂ) *
      ((Real.sqrt (α ^ n * n.factorial) : ℝ) : ℂ) = (α : ℂ) ^ n := by
    exact_mod_cast (by
      rw [← Real.sqrt_mul (by positivity),
        show α ^ n / (n.factorial : ℝ) * (α ^ n * n.factorial) = (α ^ n) ^ 2 by field_simp [hfnR],
        Real.sqrt_sq (by positivity)] :
      Real.sqrt (α ^ n / n.factorial) * Real.sqrt (α ^ n * n.factorial) = α ^ n)
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),
    mul_right_comm, hsqrtC,
    mul_div_cancel₀ _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hpos.ne'))]

/-- Triviality of the orthogonal complement of the span of `fockMonomial α`. -/
theorem orthogonal_span_fockMonomial_eq_bot :
    (Submodule.span ℂ (Set.range (fockMonomial α)))ᗮ = ⊥ := by
  have hpos : 0 < α := hα.out
  rw [Submodule.eq_bot_iff]; intro f hf
  have hderiv : ∀ n : ℕ, iteratedDeriv n (f : ℂ → ℂ) 0 = 0 := fun n ↦ by
    have horth : ⟪fockMonomial α n, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [f.inner_fockMonomial_left n, div_eq_zero_iff] at horth
    exact horth.resolve_right (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  ext z; rw [RKHS.coe_zero, Pi.zero_apply]
  have htaylor := Complex.hasSum_taylorSeries_of_entire f.differentiable 0 z
  simp only [hderiv, smul_zero] at htaylor
  exact htaylor.unique hasSum_zero

end MonomialAPI

/-- Orthonormal monomial `HilbertBasis` of `BargmannFockSpace α` (`α > 0`). -/
def fockMonomialBasis (α : ℝ) [Fact (0 < α)] : HilbertBasis ℕ ℂ (BargmannFockSpace α) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockMonomial orthogonal_span_fockMonomial_eq_bot

/-- Coercion of `Complex.fockMonomialBasis α` agrees with `Complex.fockMonomial α`. -/
@[simp] theorem coe_fockMonomialBasis {α : ℝ} [Fact (0 < α)] :
    ⇑(fockMonomialBasis α) = fockMonomial α := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Parseval Taylor series identity `HasSum (fun n ↦ ‖f^{(n)}(0)‖ ^ 2 / (α ^ n * n!)) (‖f‖ ^ 2)`. -/
theorem BargmannFockSpace.hasSum_taylor_norm_sq {α : ℝ} [hα : Fact (0 < α)]
    (f : BargmannFockSpace α) :
    HasSum (fun n : ℕ ↦ ‖iteratedDeriv n (f : ℂ → ℂ) 0‖ ^ 2 / (α ^ n * Nat.factorial n))
      (‖f‖ ^ 2) := by
  have hpos : 0 < α := hα.out
  refine ((fockMonomialBasis α).hasSum_norm_inner_sq f).congr_fun fun n ↦ ?_
  rw [congrFun coe_fockMonomialBasis n, f.inner_fockMonomial_left n, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by positivity)]

end Complex
