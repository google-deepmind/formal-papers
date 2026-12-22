module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Equidistribution and Diffeomorphic Mesh Generation

This module develops the one-dimensional equidistribution formalism for constructing nonuniform
grids from positive weight functions `g: ℝ → ℝ`:

1. **Cumulative equidistribution map and normalized coordinate** (
 ): `equidistCumul`, `equidistTotal`, `equidistCoord`,
   scaling invariance under positive scalar rescalings, constant-weight uniform specialization,
   strict monotonicity and continuity for positive weights with integrable reciprocals, and the
   inverse physical coordinate map `equidistPhysMap` inducing bijections `[0, 1] ↔ [a, b]` and
   `(0, 1) ↔ (a, b)`.
2. **$C^1$ diffeomorphism and 1D harmonic ODE**:
   FTC differentiation formulas for `equidistCumul` and `equidistCoord`, inverse derivative
   `deriv (equidistPhysMap g a b) ξ = equidistTotal g a b * g (equidistPhysMap g a b ξ)`,
   satisfaction and uniqueness of the 1D harmonic grid ODE `(d/dξ)((g ∘ x)⁻¹ dx/dξ) = 0`, and
   higher $C^{m+1}$ regularity.
3. **Discrete equidistributed grids** (
 ): `uniformCompNode`, `equidistNode`, `equidistStep`,
   endpoint and strict ordering properties, exact integral equidistribution over each subinterval,
   uniform grid recovery, local step-size bounds from bounds on `g`, and reflection symmetry.
4. **Non-vacuity and sharpness witnesses**: concrete smooth non-constant weight `1 + x²` on
   `[0, 1]` and an explicit bounded positive integrable weight `g₀` (`g₀(0) = 1`, `g₀(x) = x`) whose
   reciprocal fails to be interval-integrable on `[0, 1]`.

## Main declarations

* `PaperLib.NumericalAnalysis.equidistCumul`, `PaperLib.NumericalAnalysis.equidistTotal`,
  `PaperLib.NumericalAnalysis.equidistCoord`, `PaperLib.NumericalAnalysis.equidistPhysMap`.
* `PaperLib.NumericalAnalysis.equidistCoord_smul`, `PaperLib.NumericalAnalysis.equidistCoord_const`,
  `PaperLib.NumericalAnalysis.equidistTotal_pos`,
  `PaperLib.NumericalAnalysis.strictMonoOn_equidistCumul`,
  `PaperLib.NumericalAnalysis.strictMonoOn_equidistCoord`,
  `PaperLib.NumericalAnalysis.bijOn_equidistCoord_Icc`,
  `PaperLib.NumericalAnalysis.bijOn_equidistCoord_Ioo`,
  `PaperLib.NumericalAnalysis.continuousOn_equidistPhysMap`,
  `PaperLib.NumericalAnalysis.equidistPhysMap_const`.
* `PaperLib.NumericalAnalysis.hasDerivAt_equidistCumul`,
  `PaperLib.NumericalAnalysis.hasDerivAt_equidistCoord`,
  `PaperLib.NumericalAnalysis.hasDerivAt_equidistPhysMap`,
  `PaperLib.NumericalAnalysis.hasDerivAt_inv_weight_mul_deriv_equidistPhysMap`,
  `PaperLib.NumericalAnalysis.eq_equidistPhysMap_of_hasDerivAt_ode`,
  `PaperLib.NumericalAnalysis.contDiff_equidistCumul`.
* `PaperLib.NumericalAnalysis.uniformCompNode`, `PaperLib.NumericalAnalysis.equidistNode`,
  `PaperLib.NumericalAnalysis.equidistStep`,
  `PaperLib.NumericalAnalysis.strictMono_equidistNode`,
  `PaperLib.NumericalAnalysis.integral_inv_equidistNode`,
  `PaperLib.NumericalAnalysis.equidistNode_const`,
  `PaperLib.NumericalAnalysis.equidistStep_bounds`,
  `PaperLib.NumericalAnalysis.equidistNode_rev_symm`.
* `PaperLib.NumericalAnalysis.equidistTotal_one_add_sq`.

## References

* Carl de Boor, *Good approximation by splines with variable knots. II*, in: *Conference on the
  Numerical Solution of Differential Equations*, Lecture Notes in Mathematics 363, Springer, 1974,
  pp. 12–20. DOI: `10.1007/bfb0069121`.
* Weizhang Huang and Robert D. Russell, *Adaptive Moving Mesh Methods*, Applied Mathematical
  Sciences 174, Springer, 2010. DOI: `10.1007/978-1-4419-7916-2`.
* Mário B. Amaro, *A practical recipe for variable-step finite differences via
  equidistribution*, arXiv:2412.05598 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Cumulative Equidistribution Map and Normalized Coordinate -/

section CumulativeMap

/-- Cumulative equidistribution integral `S(x) = ∫ s in a..x, (g s)⁻¹`. -/
@[expose] noncomputable def equidistCumul (g : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ s in a..x, (g s)⁻¹

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.equidistCumul`. -/
theorem equidistCumul_def (g : ℝ → ℝ) (a x : ℝ) :
    equidistCumul g a x = ∫ s in a..x, (g s)⁻¹ :=
  rfl

/-- Total scaled length `S_total = ∫ s in a..b, (g s)⁻¹`. -/
@[expose] noncomputable def equidistTotal (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  equidistCumul g a b

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.equidistTotal`. -/
theorem equidistTotal_def (g : ℝ → ℝ) (a b : ℝ) :
    equidistTotal g a b = equidistCumul g a b :=
  rfl

/-- Normalized computational coordinate `ξ(x) = S(x) / S_total`. -/
@[expose] noncomputable def equidistCoord (g : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  equidistCumul g a x / equidistTotal g a b

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.equidistCoord`. -/
theorem equidistCoord_def (g : ℝ → ℝ) (a b x : ℝ) :
    equidistCoord g a b x = equidistCumul g a x / equidistTotal g a b :=
  rfl

@[simp, grind =]
theorem equidistCumul_self (g : ℝ → ℝ) (a : ℝ) : equidistCumul g a a = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem equidistCoord_left (g : ℝ → ℝ) (a b : ℝ) : equidistCoord g a b a = 0 := by
  simp [equidistCoord_def]

@[simp, grind =]
theorem equidistCoord_right (g : ℝ → ℝ) {a b : ℝ} (htot : equidistTotal g a b ≠ 0) :
    equidistCoord g a b b = 1 := by
  rw [equidistCoord_def, ← equidistTotal_def, div_self htot]

/-- Scaling a weight function `g` by a nonzero constant `c` rescales `equidistCumul` by `c⁻¹`. -/
theorem equidistCumul_smul (g : ℝ → ℝ) (c a x : ℝ) :
    equidistCumul (fun s ↦ c * g s) a x = c⁻¹ * equidistCumul g a x := by
  simp only [equidistCumul_def, mul_inv, intervalIntegral.integral_const_mul]

/-- **Scaling invariance**: multiplying the weight function `g` by any nonzero constant `c ≠ 0`
leaves the normalized computational coordinate `equidistCoord` unchanged. -/
@[simp]
theorem equidistCoord_smul (g : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (a b x : ℝ) :
    equidistCoord (fun s ↦ c * g s) a b x = equidistCoord g a b x := by
  simp only [equidistCoord_def, equidistTotal_def, equidistCumul_smul]
  rw [mul_div_mul_left _ _ (inv_ne_zero hc)]

/-- Constant-weight evaluation of `equidistCumul`. -/
theorem equidistCumul_const (k a x : ℝ) :
    equidistCumul (fun _ ↦ k) a x = (x - a) / k := by
  simp [equidistCumul_def, div_eq_mul_inv]

/-- Constant-weight evaluation of `equidistTotal`. -/
theorem equidistTotal_const (k a b : ℝ) :
    equidistTotal (fun _ ↦ k) a b = (b - a) / k :=
  equidistCumul_const k a b

/-- **Uniform specialization**: for any nonzero constant weight `g ≡ k ≠ 0`, `equidistCoord`
collapses to the affine normalization `(x - a) / (b - a)` independently of `k`. -/
@[simp]
theorem equidistCoord_const {k : ℝ} (hk : k ≠ 0) (a b x : ℝ) :
    equidistCoord (fun _ ↦ k) a b x = (x - a) / (b - a) := by
  rw [equidistCoord_def, equidistTotal_def, equidistCumul_const, equidistCumul_const,
    div_div_div_cancel_right₀ hk]

end CumulativeMap

/-! ### 2. Strict Monotonicity, Bijectivity, and Homeomorphic Inverse -/

section MonotonicityAndBijection

private theorem equidistCumul_sub_eq {g : ℝ → ℝ} {a b u v : ℝ}
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    equidistCumul g a v - equidistCumul g a u = ∫ s in u..v, (g s)⁻¹ := by
  have hiu : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a u :=
    hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  have hiv : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume u v :=
    hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hiu hiv
  dsimp only [equidistCumul]
  linarith

/-- Total scaled length `equidistTotal g a b` is strictly positive whenever `a < b`, `g > 0` on
`(a, b)`, and `1 / g` is interval-integrable on `[a, b]`. -/
theorem equidistTotal_pos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    0 < equidistTotal g a b :=
  intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun s hs ↦ inv_pos.mpr (hpos s hs)) hab

/-- `equidistCumul g a` is continuous on `[a, b]` whenever `1 / g` is interval-integrable on
`[a, b]`. -/
theorem continuousOn_equidistCumul {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    ContinuousOn (equidistCumul g a) (Icc a b) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint
    (left_mem_uIcc : a ∈ uIcc a b)
  rwa [uIcc_of_le hab] at hcont

/-- `equidistCoord g a b` is continuous on `[a, b]` whenever `1 / g` is interval-integrable on
`[a, b]`. -/
theorem continuousOn_equidistCoord {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    ContinuousOn (equidistCoord g a b) (Icc a b) :=
  (continuousOn_equidistCumul hab hint).div_const _

/-- `equidistCumul g a` is strictly increasing on `[a, b]` whenever `g > 0` on `(a, b)` and
`1 / g` is interval-integrable on `[a, b]`. -/
theorem strictMonoOn_equidistCumul {g : ℝ → ℝ} {a b : ℝ}
    (hpos : ∀ s ∈ Ioo a b, 0 < g s)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    StrictMonoOn (equidistCumul g a) (Icc a b) := by
  intro u hu v hv huv
  have hsub : equidistCumul g a v - equidistCumul g a u = ∫ s in u..v, (g s)⁻¹ :=
    equidistCumul_sub_eq hint hu hv
  have hiv : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume u v :=
    hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))
  have hpos_int : 0 < ∫ s in u..v, (g s)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hiv
      (fun s hs ↦ inv_pos.mpr (hpos s ⟨hu.1.trans_lt hs.1, hs.2.trans_le hv.2⟩)) huv
  linarith

/-- `equidistCoord g a b` is strictly increasing on `[a, b]` whenever `a < b`, `g > 0` on
`(a, b)`, and `1 / g` is interval-integrable on `[a, b]`. -/
theorem strictMonoOn_equidistCoord {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    StrictMonoOn (equidistCoord g a b) (Icc a b) := by
  have htot : 0 < equidistTotal g a b := equidistTotal_pos hab hpos hint
  intro u hu v hv huv
  exact div_lt_div_of_pos_right (strictMonoOn_equidistCumul hpos hint hu hv huv) htot

/-- `equidistCumul g a` maps `[a, b]` bijectively onto `[0, equidistTotal g a b]`. -/
theorem bijOn_equidistCumul_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    BijOn (equidistCumul g a) (Icc a b) (Icc 0 (equidistTotal g a b)) := by
  have hmono := strictMonoOn_equidistCumul hpos hint
  have hcont := continuousOn_equidistCumul hab hint
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, hmono.injOn, fun y hy ↦ ?_⟩
  · simpa using hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1
  · simpa [equidistTotal_def] using hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2
  · exact intermediate_value_Icc hab hcont (by simpa [equidistTotal_def] using hy)

/-- `equidistCoord g a b` maps `[a, b]` bijectively onto `[0, 1]`. -/
theorem bijOn_equidistCoord_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    BijOn (equidistCoord g a b) (Icc a b) (Icc 0 1) := by
  have htot := equidistTotal_pos hab hpos hint
  have hmono := strictMonoOn_equidistCoord hab hpos hint
  have hcont := continuousOn_equidistCoord hab.le hint
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, hmono.injOn, fun y hy ↦ ?_⟩
  · simpa using hmono.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1
  · simpa [equidistCoord_right g htot.ne'] using
      hmono.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2
  · exact intermediate_value_Icc hab.le hcont
      (by simpa [equidistCoord_left, equidistCoord_right g htot.ne'] using hy)

/-- `equidistCoord g a b` maps `(a, b)` bijectively onto `(0, 1)`. -/
theorem bijOn_equidistCoord_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b) :
    BijOn (equidistCoord g a b) (Ioo a b) (Ioo 0 1) := by
  have htot := equidistTotal_pos hab hpos hint
  have hmono := strictMonoOn_equidistCoord hab hpos hint
  have hbij := bijOn_equidistCoord_Icc hab hpos hint
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, hmono.injOn.mono Ioo_subset_Icc_self, fun y hy ↦ ?_⟩
  · simpa using hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1
  · simpa [equidistCoord_right g htot.ne'] using
      hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2
  · obtain ⟨x, hx, rfl⟩ := hbij.surjOn (Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
    · intro h0
      rw [← h0, equidistCoord_left] at hy
      exact lt_irrefl 0 hy.1
    · intro h1
      rw [h1, equidistCoord_right g htot.ne'] at hy
      exact lt_irrefl 1 hy.2

/-- Physical coordinate map `ξ ↦ x_phys(ξ)` inverting `equidistCoord g a b` on `[a, b]`, taking
`[0, 1]` to `[a, b]`. -/
@[expose] noncomputable def equidistPhysMap (g : ℝ → ℝ) (a b ξ : ℝ) : ℝ :=
  Function.invFunOn (equidistCoord g a b) (Icc a b) ξ

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.equidistPhysMap`. -/
theorem equidistPhysMap_def (g : ℝ → ℝ) (a b ξ : ℝ) :
    equidistPhysMap g a b ξ = Function.invFunOn (equidistCoord g a b) (Icc a b) ξ :=
  rfl

section PhysMapProps

variable {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hpos : ∀ s ∈ Ioo a b, 0 < g s)
  (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
include hab hpos hint

/-- For every `ξ ∈ [0, 1]`, `equidistPhysMap g a b ξ` lies in `[a, b]`. -/
theorem equidistPhysMap_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    equidistPhysMap g a b ξ ∈ Icc a b :=
  Function.invFunOn_mem ((bijOn_equidistCoord_Icc hab hpos hint).surjOn hξ)

/-- Right inverse identity `ξ(x_phys(ξ)) = ξ` for every `ξ ∈ [0, 1]`. -/
@[simp]
theorem equidistCoord_equidistPhysMap {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    equidistCoord g a b (equidistPhysMap g a b ξ) = ξ :=
  (bijOn_equidistCoord_Icc hab hpos hint).invOn_invFunOn.2 hξ

/-- Left inverse identity `x_phys(ξ(x)) = x` for every `x ∈ [a, b]`. -/
@[simp]
theorem equidistPhysMap_equidistCoord {x : ℝ} (hx : x ∈ Icc a b) :
    equidistPhysMap g a b (equidistCoord g a b x) = x :=
  (bijOn_equidistCoord_Icc hab hpos hint).invOn_invFunOn.1.eq hx

/-- For every `ξ ∈ (0, 1)`, `equidistPhysMap g a b ξ` lies in the open interval `(a, b)`. -/
theorem equidistPhysMap_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    equidistPhysMap g a b ξ ∈ Ioo a b := by
  have hmem := equidistPhysMap_mem_Icc hab hpos hint (Ioo_subset_Icc_self hξ)
  have htot := equidistTotal_pos hab hpos hint
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0
    have heq := equidistCoord_equidistPhysMap hab hpos hint (Ioo_subset_Icc_self hξ)
    rw [← h0, equidistCoord_left] at heq
    linarith [hξ.1]
  · intro h1
    have heq := equidistCoord_equidistPhysMap hab hpos hint (Ioo_subset_Icc_self hξ)
    rw [h1, equidistCoord_right g htot.ne'] at heq
    linarith [hξ.2]

/-- Left boundary value `equidistPhysMap g a b 0 = a`. -/
@[simp]
theorem equidistPhysMap_zero : equidistPhysMap g a b 0 = a := by
  simpa [equidistCoord_left] using
    equidistPhysMap_equidistCoord hab hpos hint (left_mem_Icc.mpr hab.le)

/-- Right boundary value `equidistPhysMap g a b 1 = b`. -/
@[simp]
theorem equidistPhysMap_one : equidistPhysMap g a b 1 = b := by
  have htot := equidistTotal_pos hab hpos hint
  simpa [equidistCoord_right g htot.ne'] using
    equidistPhysMap_equidistCoord hab hpos hint (right_mem_Icc.mpr hab.le)

/-- `equidistPhysMap g a b` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_equidistPhysMap :
    StrictMonoOn (equidistPhysMap g a b) (Icc 0 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  by_contra! hge
  have hmono := (strictMonoOn_equidistCoord hab hpos hint).monotoneOn
    (equidistPhysMap_mem_Icc hab hpos hint hξ₂)
    (equidistPhysMap_mem_Icc hab hpos hint hξ₁) hge
  rw [equidistCoord_equidistPhysMap hab hpos hint hξ₂,
    equidistCoord_equidistPhysMap hab hpos hint hξ₁] at hmono
  linarith

/-- `equidistPhysMap g a b` maps `[0, 1]` bijectively onto `[a, b]`. -/
theorem bijOn_equidistPhysMap_Icc :
    BijOn (equidistPhysMap g a b) (Icc 0 1) (Icc a b) :=
  ⟨fun _ hξ ↦ equidistPhysMap_mem_Icc hab hpos hint hξ,
    (strictMonoOn_equidistPhysMap hab hpos hint).injOn,
    fun x hx ↦ ⟨equidistCoord g a b x, (bijOn_equidistCoord_Icc hab hpos hint).mapsTo hx,
      equidistPhysMap_equidistCoord hab hpos hint hx⟩⟩

/-- `equidistPhysMap g a b` is continuous on `[0, 1]`. -/
theorem continuousOn_equidistPhysMap :
    ContinuousOn (equidistPhysMap g a b) (Icc 0 1) := by
  have hcont := continuousOn_equidistCoord hab.le hint
  have hbij := bijOn_equidistCoord_Icc hab hpos hint
  have he : Continuous hbij.equiv :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk fun x ↦ hbij.mapsTo x.property
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let h : Icc a b ≃ₜ Icc (0 : ℝ) 1 := he.homeoOfEquivCompactToT2
  rw [continuousOn_iff_continuous_domRestrict,
    show (Icc (0 : ℝ) 1).domRestrict (equidistPhysMap g a b) = Subtype.val ∘ h.symm from
      funext fun t ↦
        (hbij.injOn (h.symm t).property (equidistPhysMap_mem_Icc hab hpos hint t.property)
        ((congrArg Subtype.val (h.apply_symm_apply t)).trans
          (equidistCoord_equidistPhysMap hab hpos hint t.property).symm)).symm]
  exact continuous_subtypeVal.comp h.symm.continuous

end PhysMapProps

/-- Scaling invariance of `equidistPhysMap`: for `c ≠ 0` and `ξ ∈ [0, 1]`, rescaling `g` by `c`
yields the identical physical coordinate map. -/
theorem equidistPhysMap_smul (g : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (a b ξ : ℝ) :
    equidistPhysMap (fun s ↦ c * g s) a b ξ = equidistPhysMap g a b ξ := by
  have heq : equidistCoord (fun s ↦ c * g s) a b = equidistCoord g a b :=
    funext (equidistCoord_smul g hc a b)
  rw [equidistPhysMap_def, equidistPhysMap_def, heq]

/-- Constant-weight evaluation of `equidistPhysMap`: for `k > 0`, `a < b`, and `ξ ∈ [0, 1]`,
`equidistPhysMap (fun _ ↦ k) a b ξ = a + ξ * (b - a)`. -/
theorem equidistPhysMap_const {k a b ξ : ℝ} (hk : 0 < k) (hab : a < b) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    equidistPhysMap (fun _ ↦ k) a b ξ = a + ξ * (b - a) := by
  have hint : IntervalIntegrable (fun _ : ℝ ↦ k⁻¹) volume a b := intervalIntegrable_const
  have hmem : a + ξ * (b - a) ∈ Icc a b :=
    ⟨by nlinarith [hξ.1, hab], by nlinarith [hξ.2, hab]⟩
  have heq : equidistCoord (fun _ ↦ k) a b (a + ξ * (b - a)) = ξ := by
    rw [equidistCoord_const hk.ne']
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    ring
  calc
    equidistPhysMap (fun _ ↦ k) a b ξ
        = equidistPhysMap (fun _ ↦ k) a b (equidistCoord (fun _ ↦ k) a b (a + ξ * (b - a))) := by
          rw [heq]
    _ = a + ξ * (b - a) := equidistPhysMap_equidistCoord hab (fun _ _ ↦ hk) hint hmem

end MonotonicityAndBijection

/-! ### 3. $C^1$ Diffeomorphism, Higher Regularity, and 1D Harmonic ODE -/

section DiffeomorphismAndODE

/-- Continuity and positivity of `g` on `[a, b]` implies interval integrability of `1 / g`. -/
theorem intervalIntegrable_inv_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact hg.inv₀ fun s hs ↦ (hpos s hs).ne'

/-- Fundamental theorem of calculus for `equidistCumul g a` at an interior point `x ∈ (a, b)`. -/
theorem hasDerivAt_equidistCumul {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) (hx : x ∈ Ioo a b) :
    HasDerivAt (equidistCumul g a) (g x)⁻¹ x := by
  have hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a x :=
    (intervalIntegrable_inv_of_continuousOn hg hpos hab).mono_set
      (uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self hx)))
  have hmeas : AEStronglyMeasurable (fun s ↦ (g s)⁻¹) (volume.restrict (Icc a b)) :=
    (hg.inv₀ fun s hs ↦ (hpos s hs).ne').aestronglyMeasurable measurableSet_Icc
  have hcont : ContinuousAt (fun s ↦ (g s)⁻¹) x :=
    (hg.inv₀ fun s hs ↦ (hpos s hs).ne').continuousAt (Icc_mem_nhds hx.1 hx.2)
  exact intervalIntegral.integral_hasDerivAt_right hint ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hmeas⟩
    hcont

/-- Fundamental theorem of calculus for `equidistCoord g a b` at an interior point `x ∈ (a, b)`. -/
theorem hasDerivAt_equidistCoord {g : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) (hx : x ∈ Ioo a b) :
    HasDerivAt (equidistCoord g a b) ((equidistTotal g a b * g x)⁻¹) x := by
  have h := (hasDerivAt_equidistCumul hab.le hg hpos hx).div_const (equidistTotal g a b)
  rwa [div_eq_mul_inv, mul_comm (g x)⁻¹, ← mul_inv] at h

/-- Inverse function derivative for `equidistPhysMap g a b` at any interior point `ξ ∈ (0, 1)`:
`(d/dξ) x_phys(ξ) = S_total * g(x_phys(ξ))`. -/
theorem hasDerivAt_equidistPhysMap {g : ℝ → ℝ} {a b ξ : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (equidistPhysMap g a b)
      (equidistTotal g a b * g (equidistPhysMap g a b ξ)) ξ := by
  have hint := intervalIntegrable_inv_of_continuousOn hg hpos hab.le
  have hpos_oo : ∀ s ∈ Ioo a b, 0 < g s := fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  have hmem_oo : equidistPhysMap g a b ξ ∈ Ioo a b := equidistPhysMap_mem_Ioo hab hpos_oo hint hξ
  have hf : HasDerivAt (equidistCoord g a b)
      ((equidistTotal g a b * g (equidistPhysMap g a b ξ))⁻¹) (equidistPhysMap g a b ξ) :=
    hasDerivAt_equidistCoord hab hg hpos hmem_oo
  have htot := equidistTotal_pos hab hpos_oo hint
  have hgne : g (equidistPhysMap g a b ξ) ≠ 0 := (hpos_oo _ hmem_oo).ne'
  have hf_ne : (equidistTotal g a b * g (equidistPhysMap g a b ξ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero htot.ne' hgne)
  have hcont_at : ContinuousAt (equidistPhysMap g a b) ξ :=
    (continuousOn_equidistPhysMap hab hpos_oo hint).continuousAt (Icc_mem_nhds hξ.1 hξ.2)
  have hinv_ev : ∀ᶠ t in 𝓝 ξ, equidistCoord g a b (equidistPhysMap g a b t) = t := by
    filter_upwards [Icc_mem_nhds hξ.1 hξ.2] with t ht
    exact equidistCoord_equidistPhysMap hab hpos_oo hint ht
  have hder := hf.of_local_left_inverse hcont_at hf_ne hinv_ev
  rwa [inv_inv] at hder

/-- **1D harmonic grid ODE**: on `(0, 1)`, the inverse-weight flux `(g (x_phys(t)))⁻¹ * x_phys'(t)`
is identically equal to the constant `S_total`, and therefore has zero derivative everywhere on
`(0, 1)`. -/
theorem hasDerivAt_inv_weight_mul_deriv_equidistPhysMap {g : ℝ → ℝ} {a b ξ : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s) (hξ : ξ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ (g (equidistPhysMap g a b t))⁻¹ * deriv (equidistPhysMap g a b) t) 0 ξ := by
  have hint := intervalIntegrable_inv_of_continuousOn hg hpos hab.le
  have hpos_oo : ∀ s ∈ Ioo a b, 0 < g s := fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  have heq :
      (fun t ↦ (g (equidistPhysMap g a b t))⁻¹ * deriv (equidistPhysMap g a b) t) =ᶠ[𝓝 ξ]
        fun _ ↦ equidistTotal g a b := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht
    have hder := (hasDerivAt_equidistPhysMap hab hg hpos ht).deriv
    have hmem := equidistPhysMap_mem_Ioo hab hpos_oo hint ht
    have hgne : g (equidistPhysMap g a b t) ≠ 0 := (hpos_oo _ hmem).ne'
    rw [hder, ← mul_assoc, mul_right_comm _ (equidistTotal g a b), inv_mul_cancel₀ hgne, one_mul]
  exact (hasDerivAt_const ξ (equidistTotal g a b)).congr_of_eventuallyEq heq

/-- **ODE uniqueness**: any continuous boundary-preserving curve `x : [0, 1] → [a, b]` solving
`x'(ξ) = C * g(x(ξ))` on `(0, 1)` forces `C = equidistTotal g a b` and `x = equidistPhysMap g a b`
on `[0, 1]`. -/
theorem eq_equidistPhysMap_of_hasDerivAt_ode {g x : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < g s)
    (hx_cont : ContinuousOn x (Icc 0 1)) (hx0 : x 0 = a) (hx1 : x 1 = b)
    (hx_oo : ∀ t ∈ Ioo 0 1, x t ∈ Ioo a b)
    (hx_ode : ∀ t ∈ Ioo 0 1, HasDerivAt x (C * g (x t)) t) :
    C = equidistTotal g a b ∧ ∀ t ∈ Icc (0 : ℝ) 1, x t = equidistPhysMap g a b t := by
  have hint := intervalIntegrable_inv_of_continuousOn hg hpos hab.le
  have hpos_oo : ∀ s ∈ Ioo a b, 0 < g s := fun s hs ↦ hpos s (Ioo_subset_Icc_self hs)
  have hx_icc : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc a b := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [hx0]; exact left_mem_Icc.mpr hab.le
    · rcases eq_or_lt_of_le ht.2 with rfl | h1
      · rw [hx1]; exact right_mem_Icc.mpr hab.le
      · exact Ioo_subset_Icc_self (hx_oo t ⟨h0, h1⟩)
  let Φ : ℝ → ℝ := fun t ↦ equidistCumul g a (x t) - C * t
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    ((continuousOn_equidistCumul hab.le hint).comp hx_cont hx_icc).sub
      (continuousOn_const.mul continuousOn_id)
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, deriv Φ t = 0 := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ equidistCumul g a (x s))
        ((g (x t))⁻¹ * (C * g (x t))) t :=
      (hasDerivAt_equidistCumul hab.le hg hpos (hx_oo t ht)).comp t (hx_ode t ht)
    have hgne : g (x t) ≠ 0 := (hpos_oo _ (hx_oo t ht)).ne'
    have hd2 : HasDerivAt (fun s ↦ C * s) C t := by
      simpa using (hasDerivAt_id t).const_mul C
    have hd : HasDerivAt Φ ((g (x t))⁻¹ * (C * g (x t)) - C) t := hd1.sub hd2
    rw [hd.deriv]
    field_simp [hgne]
    ring
  have hΦ_diff : DifferentiableOn ℝ Φ (Ioo 0 1) := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ equidistCumul g a (x s))
        ((g (x t))⁻¹ * (C * g (x t))) t :=
      (hasDerivAt_equidistCumul hab.le hg hpos (hx_oo t ht)).comp t (hx_ode t ht)
    have hd2 : HasDerivAt (fun s ↦ C * s) C t := by
      simpa using (hasDerivAt_id t).const_mul C
    exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
  have hΦ_const : ∀ t ∈ Icc (0 : ℝ) 1, Φ t = Φ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rfl
    · have hle := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hΦ_cont
        (hΦ_diff.mono (by simp only [interior_Icc]; exact Subset.rfl))
        (fun s hs ↦ by rw [interior_Icc] at hs; rw [hΦ_deriv s hs])
        0 (left_mem_Icc.mpr zero_le_one) t ht h0.le
      have hge := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hΦ_cont
        (hΦ_diff.mono (by simp only [interior_Icc]; exact Subset.rfl))
        (fun s hs ↦ by rw [interior_Icc] at hs; rw [hΦ_deriv s hs])
        0 (left_mem_Icc.mpr zero_le_one) t ht h0.le
      linarith
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hx0]
  have hC : C = equidistTotal g a b := by
    have h1 := hΦ_const 1 (right_mem_Icc.mpr zero_le_one)
    rw [hΦ0] at h1
    dsimp only [Φ] at h1
    rw [hx1, mul_one, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨hC, fun t ht ↦ ?_⟩
  have ht_eq := hΦ_const t ht
  rw [hΦ0] at ht_eq
  dsimp only [Φ] at ht_eq
  rw [hC] at ht_eq
  have hS : equidistCumul g a (x t) = equidistTotal g a b * t := by linarith
  have htot := equidistTotal_pos hab hpos_oo hint
  have hcoord : equidistCoord g a b (x t) = t := by
    rw [equidistCoord_def, hS, mul_div_cancel_left₀ _ htot.ne']
  calc
    x t = equidistPhysMap g a b (equidistCoord g a b (x t)) :=
      (equidistPhysMap_equidistCoord hab hpos_oo hint (hx_icc t ht)).symm
    _ = equidistPhysMap g a b t := by rw [hcoord]

/-- Higher regularity: if `g` is globally `C^m` (`m : ℕ∞`) and strictly positive everywhere, then
`equidistCumul g a` is globally `C^{m+1}`. -/
theorem contDiff_equidistCumul {g : ℝ → ℝ} {m : ℕ∞} (hg : ContDiff ℝ (m : WithTop ℕ∞) g)
    (hpos : ∀ s : ℝ, 0 < g s) (a : ℝ) :
    ContDiff ℝ ((m : WithTop ℕ∞) + 1) (equidistCumul g a) := by
  rw [contDiff_succ_iff_deriv]
  have hinv_cont : Continuous (fun s ↦ (g s)⁻¹) := hg.continuous.inv₀ fun s ↦ (hpos s).ne'
  have hderiv : ∀ x : ℝ, HasDerivAt (equidistCumul g a) (g x)⁻¹ x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable a x)
      hinv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hinv_cont.continuousAt
  refine ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  have hfun : deriv (equidistCumul g a) = fun x ↦ (g x)⁻¹ := funext fun x ↦ (hderiv x).deriv
  rw [hfun]
  exact hg.inv fun x ↦ (hpos x).ne'

end DiffeomorphismAndODE

/-! ### 4. Discrete Equidistributed Grids -/

section DiscreteGrid

/-- Uniform computational node `ξ_i = i / N` for `i : Fin (N + 1)`. -/
@[expose] noncomputable def uniformCompNode (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (i : ℝ) / (N : ℝ)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.uniformCompNode`. -/
theorem uniformCompNode_def (N : ℕ) (i : Fin (N + 1)) :
    uniformCompNode N i = (i : ℝ) / (N : ℝ) :=
  rfl

@[simp, grind =]
theorem uniformCompNode_zero (N : ℕ) : uniformCompNode N 0 = 0 := by
  simp [uniformCompNode]

@[simp, grind =]
theorem uniformCompNode_last {N : ℕ} (hN : 1 ≤ N) : uniformCompNode N (Fin.last N) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uniformCompNode, div_self hN0]

/-- `uniformCompNode N i` lies in `[0, 1]` for all `N ≥ 1`. -/
theorem uniformCompNode_mem_Icc {N : ℕ} (hN : 1 ≤ N) (i : Fin (N + 1)) :
    uniformCompNode N i ∈ Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ i.isLt

/-- `uniformCompNode N` is strictly increasing for `N ≥ 1`. -/
theorem strictMono_uniformCompNode {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (uniformCompNode N) := fun _ _ hij ↦ by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hNpos

/-- Equidistributed physical grid node `x_i = x_phys(i / N)` for `i : Fin (N + 1)`. -/
@[expose] noncomputable def equidistNode (g : ℝ → ℝ) (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  equidistPhysMap g a b (uniformCompNode N i)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.equidistNode`. -/
theorem equidistNode_def (g : ℝ → ℝ) (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    equidistNode g a b N i = equidistPhysMap g a b (uniformCompNode N i) :=
  rfl

/-- Local variable grid spacing `h_i = x_{i+1} - x_i` for `i : Fin N`. -/
@[expose] noncomputable def equidistStep (g : ℝ → ℝ) (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  equidistNode g a b N i.succ - equidistNode g a b N i.castSucc

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.equidistStep`. -/
theorem equidistStep_def (g : ℝ → ℝ) (a b : ℝ) (N : ℕ) (i : Fin N) :
    equidistStep g a b N i = equidistNode g a b N i.succ - equidistNode g a b N i.castSucc :=
  rfl

private theorem sum_sub_fin : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_fin N (fun j ↦ f j.castSucc)
      change ∑ i : Fin N, (f i.castSucc.succ - f i.castSucc.castSucc) =
          f (Fin.last N).castSucc - f 0 at ih
      rw [ih, Fin.succ_last]
      ring

section GridProps

variable {g : ℝ → ℝ} {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hab : a < b)
  (hpos : ∀ s ∈ Ioo a b, 0 < g s) (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
include hN hab hpos hint

omit hN in
/-- Left endpoint of the equidistributed grid is `a`. -/
@[simp]
theorem equidistNode_zero : equidistNode g a b N 0 = a := by
  rw [equidistNode_def, uniformCompNode_zero, equidistPhysMap_zero hab hpos hint]

/-- Right endpoint of the equidistributed grid is `b`. -/
@[simp]
theorem equidistNode_last : equidistNode g a b N (Fin.last N) = b := by
  rw [equidistNode_def, uniformCompNode_last hN, equidistPhysMap_one hab hpos hint]

/-- Every equidistributed grid node lies in `[a, b]`. -/
theorem equidistNode_mem_Icc (i : Fin (N + 1)) :
    equidistNode g a b N i ∈ Icc a b :=
  equidistPhysMap_mem_Icc hab hpos hint (uniformCompNode_mem_Icc hN i)

/-- The equidistributed grid nodes are strictly increasing: `x_0 < x_1 < ... < x_N`. -/
theorem strictMono_equidistNode : StrictMono (equidistNode g a b N) := fun _ _ hij ↦
  strictMonoOn_equidistPhysMap hab hpos hint
    (uniformCompNode_mem_Icc hN _) (uniformCompNode_mem_Icc hN _)
    (strictMono_uniformCompNode hN hij)

/-- Every local mesh step size `h_i` is strictly positive. -/
theorem equidistStep_pos (i : Fin N) : 0 < equidistStep g a b N i :=
  sub_pos.mpr (strictMono_equidistNode hN hab hpos hint (Fin.castSucc_lt_succ (i := i)))

/-- The local mesh steps sum to the total interval length `b - a`. -/
theorem sum_equidistStep_eq : ∑ i : Fin N, equidistStep g a b N i = b - a := by
  have htel := sum_sub_fin N (equidistNode g a b N)
  have h0 : equidistNode g a b N 0 = a := equidistNode_zero hab hpos hint
  have hl : equidistNode g a b N (Fin.last N) = b := equidistNode_last hN hab hpos hint
  simpa only [equidistStep_def, h0, hl] using htel

/-- **Exact integral equidistribution**: on every mesh subinterval `[x_i, x_{i+1}]`, the integral
of `1 / g` equals `S_total / N`. -/
theorem integral_inv_equidistNode (i : Fin N) :
    ∫ s in equidistNode g a b N i.castSucc..equidistNode g a b N i.succ, (g s)⁻¹ =
      equidistTotal g a b / N := by
  have hsub := equidistCumul_sub_eq hint
    (equidistNode_mem_Icc hN hab hpos hint i.castSucc)
    (equidistNode_mem_Icc hN hab hpos hint i.succ)
  have htot := equidistTotal_pos hab hpos hint
  have hcoord : ∀ j : Fin (N + 1),
      equidistCumul g a (equidistNode g a b N j) = uniformCompNode N j * equidistTotal g a b := by
    intro j
    have heq := equidistCoord_equidistPhysMap hab hpos hint (uniformCompNode_mem_Icc hN j)
    rw [← equidistNode_def, equidistCoord_def] at heq
    exact (div_eq_iff htot.ne').mp heq
  rw [← hsub, hcoord i.succ, hcoord i.castSucc]
  simp only [uniformCompNode_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- **Step-size bounds**: if `0 < m ≤ g(s) ≤ M` on `[x_i, x_{i+1}]`, then
`(S_total / N) * m ≤ h_i ≤ (S_total / N) * M`. -/
theorem equidistStep_bounds (i : Fin N) {m M : ℝ} (hm : 0 < m)
    (hg_bounds : ∀ s ∈ Icc (equidistNode g a b N i.castSucc) (equidistNode g a b N i.succ),
      m ≤ g s ∧ g s ≤ M) :
    (equidistTotal g a b / N) * m ≤ equidistStep g a b N i ∧
      equidistStep g a b N i ≤ (equidistTotal g a b / N) * M := by
  set xL := equidistNode g a b N i.castSucc
  set xR := equidistNode g a b N i.succ
  have hle : xL ≤ xR :=
    (strictMono_equidistNode hN hab hpos hint (Fin.castSucc_lt_succ (i := i))).le
  have hint_sub : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume xL xR :=
    hint.mono_set (uIcc_subset_uIcc
      (Icc_subset_uIcc (equidistNode_mem_Icc hN hab hpos hint i.castSucc))
      (Icc_subset_uIcc (equidistNode_mem_Icc hN hab hpos hint i.succ)))
  have hMpos : 0 < M := lt_of_lt_of_le hm ((hg_bounds xL (left_mem_Icc.mpr hle)).1.trans
    (hg_bounds xL (left_mem_Icc.mpr hle)).2)
  have hlo : (∫ _ in xL..xR, M⁻¹) ≤ ∫ s in xL..xR, (g s)⁻¹ := by
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_sub fun s hs ↦ ?_
    exact inv_anti₀ (lt_of_lt_of_le hm (hg_bounds s hs).1) (hg_bounds s hs).2
  have hhi : (∫ s in xL..xR, (g s)⁻¹) ≤ ∫ _ in xL..xR, m⁻¹ := by
    refine intervalIntegral.integral_mono_on hle hint_sub intervalIntegrable_const fun s hs ↦ ?_
    exact inv_anti₀ hm (hg_bounds s hs).1
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_inv_equidistNode hN hab hpos hint i]
    at hlo hhi
  rw [equidistStep_def]
  change (equidistTotal g a b / N) * m ≤ xR - xL ∧ xR - xL ≤ (equidistTotal g a b / N) * M
  refine ⟨?_, ?_⟩
  · calc
      (equidistTotal g a b / N) * m ≤ ((xR - xL) * m⁻¹) * m := by gcongr
      _ = xR - xL := by field_simp [hm.ne']
  · calc
      xR - xL = ((xR - xL) * M⁻¹) * M := by field_simp [hMpos.ne']
      _ ≤ (equidistTotal g a b / N) * M := by gcongr

end GridProps

/-- Uniform specialization of `equidistNode`: for constant weight `g ≡ k > 0` and `N ≥ 1`,
`equidistNode (fun _ ↦ k) a b N i = a + (i / N) * (b - a)`. -/
theorem equidistNode_const {k a b : ℝ} (hk : 0 < k) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) :
    equidistNode (fun _ ↦ k) a b N i = a + ((i : ℝ) / N) * (b - a) :=
  equidistPhysMap_const hk hab (uniformCompNode_mem_Icc hN i)

/-- **Reflection symmetry**: if `g (a + b - s) = g s` on `[a, b]`, then
`equidistCumul g a (a + b - x) = equidistTotal g a b - equidistCumul g a x` for `x ∈ [a, b]`. -/
theorem equidistCumul_symm {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
    (hsym : ∀ s ∈ Icc a b, g (a + b - s) = g s) (hx : x ∈ Icc a b) :
    equidistCumul g a (a + b - x) = equidistTotal g a b - equidistCumul g a x := by
  have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsub := equidistCumul_sub_eq hint hx (right_mem_Icc.mpr hab)
  have hcov : ∫ s in x..b, (g s)⁻¹ = ∫ s in a..(a + b - x), (g (a + b - s))⁻¹ := by
    have h := intervalIntegral.integral_comp_sub_mul (f := fun s ↦ (g s)⁻¹) (a := a)
      (b := a + b - x) (d := a + b) one_ne_zero
    simpa [one_mul, sub_sub_cancel] using h.symm
  have hcongr : ∫ s in a..(a + b - x), (g (a + b - s))⁻¹ = ∫ s in a..(a + b - x), (g s)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx'.1] at hs
    rw [hsym s ⟨hs.1, hs.2.trans hx'.2⟩]
  dsimp only [equidistCumul, equidistTotal] at hsub ⊢
  linarith [hsub, hcov, hcongr]

/-- Reflection symmetry of `equidistCoord` under `g (a + b - s) = g s`. -/
theorem equidistCoord_symm {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
    (htot : equidistTotal g a b ≠ 0) (hsym : ∀ s ∈ Icc a b, g (a + b - s) = g s)
    (hx : x ∈ Icc a b) :
    equidistCoord g a b (a + b - x) = 1 - equidistCoord g a b x := by
  rw [equidistCoord_def, equidistCumul_symm hab hint hsym hx, sub_div, div_self htot,
    ← equidistCoord_def]

/-- Reflection symmetry of `equidistPhysMap` under `g (a + b - s) = g s`. -/
theorem equidistPhysMap_symm {g : ℝ → ℝ} {a b ξ : ℝ} (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s) (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
    (hsym : ∀ s ∈ Icc a b, g (a + b - s) = g s) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    equidistPhysMap g a b (1 - ξ) = a + b - equidistPhysMap g a b ξ := by
  have htot := equidistTotal_pos hab hpos hint
  have hx := equidistPhysMap_mem_Icc hab hpos hint hξ
  have hx' : a + b - equidistPhysMap g a b ξ ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have heq : equidistCoord g a b (a + b - equidistPhysMap g a b ξ) = 1 - ξ := by
    rw [equidistCoord_symm hab.le hint htot.ne' hsym hx,
      equidistCoord_equidistPhysMap hab hpos hint hξ]
  rw [← heq]
  exact equidistPhysMap_equidistCoord hab hpos hint hx'

/-- Reflection symmetry of discrete equidistributed grid nodes `x_{N - i} = a + b - x_i`. -/
theorem equidistNode_rev_symm {g : ℝ → ℝ} {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < g s) (hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume a b)
    (hsym : ∀ s ∈ Icc a b, g (a + b - s) = g s) (i : Fin (N + 1)) :
    equidistNode g a b N i.rev = a + b - equidistNode g a b N i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp : uniformCompNode N i.rev = 1 - uniformCompNode N i := by
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hrev : (i.rev : ℕ) = N - i.val := by
      rw [Fin.val_rev]
      omega
    rw [uniformCompNode_def, uniformCompNode_def, hrev, Nat.cast_sub hi]
    field_simp
  rw [equidistNode_def, hcomp, equidistPhysMap_symm hab hpos hint hsym
    (uniformCompNode_mem_Icc hN i), equidistNode_def]

end DiscreteGrid

/-! ### 5. Non-Vacuity and Integrability-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: for the non-constant smooth weight `g(x) = 1 + x²` on `[0, 1]`,
`equidistTotal (fun x ↦ 1 + x ^ 2) 0 1 = π / 4`. -/
theorem equidistTotal_one_add_sq :
    equidistTotal (fun x : ℝ ↦ 1 + x ^ 2) 0 1 = Real.pi / 4 := by
  rw [equidistTotal_def, equidistCumul_def, integral_inv_one_add_sq,
    Real.arctan_zero, Real.arctan_one, sub_zero]

/-- Negative sharpness witness: `g₀(x) = if x ≤ 0 then 1 else x` satisfies `0 < g₀(x) ≤ 1`
everywhere on `[0, 1]` and is interval-integrable on `[0, 1]`, yet `(g₀ ·)⁻¹` is not
interval-integrable on `[0, 1]`. -/
private theorem not_intervalIntegrable_inv_pos_bounded_witness :
    let g₀ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else x
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < g₀ x ∧ g₀ x ≤ 1) ∧
      IntervalIntegrable g₀ volume 0 1 ∧
      ¬ IntervalIntegrable (fun x ↦ (g₀ x)⁻¹) volume 0 1 := by
  let g₀ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else x
  have hbounds : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g₀ x ∧ g₀ x ≤ 1 := fun x hx ↦ by
    by_cases hx0 : x ≤ 0
    · simp [g₀, hx0]
    · have hpos : 0 < x := lt_of_not_ge hx0
      simp [g₀, hx0, hpos, hx.2]
  have hint_g : IntervalIntegrable g₀ volume 0 1 := by
    refine (continuous_id.intervalIntegrable 0 1).congr_ae ?_
    change ∀ᵐ x ∂(volume.restrict (uIoc 0 1)), id x = g₀ x
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    simp [g₀, hx.1.not_ge]
  have hnot_inv : ¬ IntervalIntegrable (fun x ↦ (g₀ x)⁻¹) volume 0 1 := by
    intro hint
    have hint_id_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
      refine hint.congr_ae ?_
      change ∀ᵐ x ∂(volume.restrict (uIoc 0 1)), (g₀ x)⁻¹ = x⁻¹
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      simp [g₀, hx.1.not_ge]
    rw [intervalIntegrable_inv_iff] at hint_id_inv
    rcases hint_id_inv with h | h
    · norm_num [uIoo_of_le] at h
    · norm_num at h
  exact ⟨hbounds, hint_g, hnot_inv⟩

end Witnesses

end PaperLib.NumericalAnalysis
