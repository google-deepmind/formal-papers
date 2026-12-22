module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Kernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Principal-Value Representation of the Riesz Transforms

Let `E` be a finite-dimensional real inner product space of dimension `n` and `F` a complex Banach
or Hilbert space. In `TauCeti.Analysis.Fourier.RieszTransform`, the Riesz transform in direction
`v ∈ E` is defined on `L²(E, F)` as the Fourier multiplier `TauCeti.rieszTransform F v` with symbol
`ξ ↦ -i ⟪ξ, v⟫ / ‖ξ‖` (`TauCeti.rieszSymbol`), and its Calderón–Zygmund kernel off the support is
identified with
`K_v(y) = c_n ⟪y, v⟫ / ‖y‖ ^ (n + 1)` (`TauCeti.rieszKernel`), where
`c_n = Γ((n + 1) / 2) / π ^ ((n + 1) / 2)` (`TauCeti.rieszConst`).

This module establishes the classical Stein–Weiss principal-value singular integral representation
at every point `x ∈ E` (including inside the support of `f`), under standard Lean axioms:

1. **Truncated and desingularized Riesz integrals**: defines the truncated singular integral
   `MeasureTheory.rieszTruncatedIntegral v f ε x = ∫_{‖y‖ > ε} K_v(y) • f(x - y) dy` and the
   desingularized integral `MeasureTheory.rieszDesingularizedIntegral v f x` obtained by
   subtracting `f(x)` on the unit ball `B(0, 1)`, together with oddness of `K_v` and exact
   mean-zero cancellation on every open annulus `{y | ε < ‖y‖ < R}`.
2. **Principal-value convergence as `ε → 0+`**: proves radial `L¹` integrability of
   `‖y‖ ^ (1 - n)` on `B(0, 1)` and `L²` integrability of `‖y‖ ^ (-n)` and `K_v` on `B(0, 1)ᶜ`,
   deducing that `rieszTruncatedIntegral v f ε x` converges to `rieszDesingularizedIntegral v f x`
   as `ε → 0+` whenever `f ∈ L²(E, F)` is locally Lipschitz at `x` (in particular whenever `f` is
   `C¹`).
3. **Pointwise Stein–Weiss Fourier multiplier identity**: via Gaussian subordination and Fubini's
   theorem in frequency and space, proves that for every `C¹` function `f ∈ L¹(E, F) ∩ L²(E, F)`
   with `𝓕 f ∈ L¹(E, F)` (and in particular for every Schwartz function `f ∈ 𝓢(E, F)`), the
   principal-value limit at every `x ∈ E` equals the inverse Fourier integral
   `𝓕⁻ (fun ξ ↦ rieszSymbol v ξ • 𝓕 f ξ) x`, which in turn represents `rieszTransform F v f`
   almost everywhere when `F` is a complex Hilbert space.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter III, §1 and Chapter VI, §3.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, §5.1.4.
* Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*,
  arXiv:2104.01500 (2021) (source licensed under CC BY 4.0).

## Main declarations

* `MeasureTheory.rieszTruncatedIntegral`, `MeasureTheory.rieszDesingularizedIntegral`:
  the `ε`-truncated Riesz singular integral and the unit-ball desingularized Riesz integral.
* `MeasureTheory.rieszKernel_neg_right`, `MeasureTheory.rieszKernel_neg_left`,
  `MeasureTheory.integrableOn_rieszKernel_annulus`,
  `MeasureTheory.setIntegral_rieszKernel_annulus_eq_zero`:
  oddness of the Riesz kernel and vanishing of its integral on every open annulus.
* `MeasureTheory.integrableOn_norm_rpow_one_sub_finrank_ball`,
  `MeasureTheory.memLp_norm_rpow_neg_finrank_compl_ball`,
  `MeasureTheory.memLp_rieszKernel_compl_ball`:
  radial `L¹` integrability near the origin and `L²` integrability near infinity.
* `MeasureTheory.rieszTruncatedIntegral_eq_add`,
  `MeasureTheory.tendsto_rieszTruncatedIntegral_nhdsGT_zero`,
  `MeasureTheory.tendsto_rieszTruncatedIntegral_nhdsGT_zero_of_contDiff`:
  annular decomposition and existence of the `ε → 0+` principal-value limit.
* `MeasureTheory.rieszDesingularizedIntegral_eq_fourierInv`,
  `MeasureTheory.tendsto_rieszTruncatedIntegral_fourierInv`,
  `MeasureTheory.rieszDesingularizedIntegral_schwartz_eq_fourierInv`,
  `MeasureTheory.tendsto_rieszTruncatedIntegral_schwartz`,
  `MeasureTheory.ae_rieszTransform_eq_fourierInv`,
  `MeasureTheory.ae_rieszTransform_eq_rieszDesingularizedIntegral`:
  pointwise Stein–Weiss Fourier multiplier representation and `L²` Riesz transform bridge.
-/

public section

open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Real LineDeriv
open FourierTransform Set Filter Topology Module Metric

namespace MeasureTheory

/-! ### Truncated and desingularized Riesz singular integrals -/

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `ε`-truncated Riesz singular integral in direction `v ∈ E` at `x ∈ E`, integrating
`K_v(y) • f(x - y)` over the exterior `{y : E | ε < ‖y‖}` against Lebesgue/Haar `volume`. -/
noncomputable def rieszTruncatedIntegral (v : E) (f : E → F) (ε : ℝ) (x : E) : F :=
  ∫ y in {y : E | ε < ‖y‖}, TauCeti.rieszKernel v y • f (x - y)

theorem rieszTruncatedIntegral_def (v : E) (f : E → F) (ε : ℝ) :
    rieszTruncatedIntegral v f ε =
      fun x ↦ ∫ y in {y : E | ε < ‖y‖}, TauCeti.rieszKernel v y • f (x - y) := by
  rfl

theorem rieszTruncatedIntegral_apply (v : E) (f : E → F) (ε : ℝ) (x : E) :
    rieszTruncatedIntegral v f ε x =
      ∫ y in {y : E | ε < ‖y‖}, TauCeti.rieszKernel v y • f (x - y) := by
  rfl

@[simp]
theorem rieszTruncatedIntegral_zero_left (f : E → F) (ε : ℝ) :
    rieszTruncatedIntegral (0 : E) f ε = 0 := by
  ext x
  simp [rieszTruncatedIntegral_apply]

@[simp]
theorem rieszTruncatedIntegral_zero_right (v : E) (ε : ℝ) :
    rieszTruncatedIntegral v (0 : E → F) ε = 0 := by
  ext x
  simp [rieszTruncatedIntegral_apply]

/-- Linearity of `rieszTruncatedIntegral` in the direction vector `v`. -/
theorem rieszTruncatedIntegral_add_left {v w : E} {f : E → F} {ε : ℝ} {x : E}
    (hv : IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • f (x - y)) {y : E | ε < ‖y‖} volume)
    (hw : IntegrableOn (fun y ↦ TauCeti.rieszKernel w y • f (x - y)) {y : E | ε < ‖y‖} volume) :
    rieszTruncatedIntegral (v + w) f ε x =
      rieszTruncatedIntegral v f ε x + rieszTruncatedIntegral w f ε x := by
  simp only [rieszTruncatedIntegral_apply, TauCeti.rieszKernel_add_left, add_smul]
  exact integral_add hv hw

/-- Real scalar homogeneity of `rieszTruncatedIntegral` in the direction vector `v`. -/
theorem rieszTruncatedIntegral_smul_left (c : ℝ) (v : E) (f : E → F) (ε : ℝ) (x : E) :
    rieszTruncatedIntegral (c • v) f ε x = c • rieszTruncatedIntegral v f ε x := by
  simp only [rieszTruncatedIntegral_apply, TauCeti.rieszKernel_smul_left, mul_smul]
  exact integral_smul c _

/-- Additivity of `rieszTruncatedIntegral` in the function argument `f`. -/
theorem rieszTruncatedIntegral_add_right (v : E) {f g : E → F} {ε : ℝ} {x : E}
    (hf : IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • f (x - y)) {y : E | ε < ‖y‖} volume)
    (hg : IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • g (x - y)) {y : E | ε < ‖y‖} volume) :
    rieszTruncatedIntegral v (f + g) ε x =
      rieszTruncatedIntegral v f ε x + rieszTruncatedIntegral v g ε x := by
  simp only [rieszTruncatedIntegral_apply, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Scalar linearity of `rieszTruncatedIntegral` in the function argument `f`. -/
theorem rieszTruncatedIntegral_smul_right {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (v : E) (f : E → F) (ε : ℝ) (x : E) :
    rieszTruncatedIntegral v (c • f) ε x = c • rieszTruncatedIntegral v f ε x := by
  simp only [rieszTruncatedIntegral_apply, Pi.smul_apply, smul_comm _ c]
  exact integral_smul c _

/-- The desingularized Riesz singular integral at `x ∈ E`, subtracting `f(x)` on the unit ball
`Metric.ball (0 : E) 1` and integrating `K_v(y) • f(x - y)` unchanged on its complement. -/
noncomputable def rieszDesingularizedIntegral (v : E) (f : E → F) (x : E) : F :=
  (∫ y in ball (0 : E) 1, TauCeti.rieszKernel v y • (f (x - y) - f x)) +
    ∫ y in (ball (0 : E) 1)ᶜ, TauCeti.rieszKernel v y • f (x - y)

theorem rieszDesingularizedIntegral_def (v : E) (f : E → F) :
    rieszDesingularizedIntegral v f = fun x ↦
      (∫ y in ball (0 : E) 1, TauCeti.rieszKernel v y • (f (x - y) - f x)) +
        ∫ y in (ball (0 : E) 1)ᶜ, TauCeti.rieszKernel v y • f (x - y) := by
  rfl

theorem rieszDesingularizedIntegral_apply (v : E) (f : E → F) (x : E) :
    rieszDesingularizedIntegral v f x =
      (∫ y in ball (0 : E) 1, TauCeti.rieszKernel v y • (f (x - y) - f x)) +
        ∫ y in (ball (0 : E) 1)ᶜ, TauCeti.rieszKernel v y • f (x - y) := by
  rfl

@[simp]
theorem rieszDesingularizedIntegral_zero_left (f : E → F) :
    rieszDesingularizedIntegral (0 : E) f = 0 := by
  ext x
  simp [rieszDesingularizedIntegral_apply]

@[simp]
theorem rieszDesingularizedIntegral_zero_right (v : E) :
    rieszDesingularizedIntegral v (0 : E → F) = 0 := by
  ext x
  simp [rieszDesingularizedIntegral_apply]

end Defs

/-! ### Oddness of the Riesz kernel and annular cancellation -/

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Riesz kernel `K_v(y)` is an odd function of the spatial variable `y`. -/
theorem rieszKernel_neg_right (v y : E) :
    TauCeti.rieszKernel v (-y) = -TauCeti.rieszKernel v y := by
  simp only [TauCeti.rieszKernel_apply, inner_neg_left, norm_neg, mul_neg, neg_div]

/-- The Riesz kernel `K_v(y)` is odd with respect to negation of the direction vector `v`. -/
theorem rieszKernel_neg_left (v y : E) :
    TauCeti.rieszKernel (-v) y = -TauCeti.rieszKernel v y := by
  simp only [TauCeti.rieszKernel_apply, inner_neg_right, mul_neg, neg_div]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For every inner radius `ε > 0` and outer radius `R`, the Riesz kernel `K_v` is integrable on
the open annulus `{y : E | ε < ‖y‖ ∧ ‖y‖ < R}`. -/
theorem integrableOn_rieszKernel_annulus (v : E) {ε R : ℝ} (hε : 0 < ε) :
    IntegrableOn (TauCeti.rieszKernel v) {y : E | ε < ‖y‖ ∧ ‖y‖ < R} volume := by
  set A : Set E := {y : E | ε < ‖y‖ ∧ ‖y‖ < R}
  have hA_meas : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hA_sub : A ⊆ ball (0 : E) R := fun y hy ↦ by simpa using hy.2
  have hA_fin : volume A < ∞ := (measure_mono hA_sub).trans_lt measure_ball_lt_top
  refine (integrableOn_const (C := TauCeti.rieszConst E * ‖v‖ / ε ^ finrank ℝ E) hA_fin.ne).mono'
    (TauCeti.measurable_rieszKernel v).aestronglyMeasurable
    (ae_restrict_of_forall_mem hA_meas fun y hy ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (TauCeti.abs_rieszKernel_le v y).trans (div_le_div_of_nonneg_left
    (mul_nonneg (TauCeti.rieszConst_nonneg E) (norm_nonneg v)) (pow_pos hε _)
    (pow_le_pow_left₀ hε.le hy.1.le _))

private theorem setIntegral_eq_zero_of_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} (hs_meas : MeasurableSet s) (hs_neg : ∀ y : E, -y ∈ s ↔ y ∈ s) {g : E → G}
    (hg_odd : ∀ y : E, g (-y) = -g y) : ∫ y in s, g y = 0 := by
  rw [← integral_indicator hs_meas]
  have hodd : ∀ y : E, s.indicator g (-y) = -s.indicator g y := fun y ↦ by
    by_cases hy : y ∈ s
    · rw [indicator_of_mem ((hs_neg y).2 hy), indicator_of_mem hy, hg_odd]
    · rw [indicator_of_notMem (mt (hs_neg y).1 hy), indicator_of_notMem hy, neg_zero]
  have hneg : ∫ y : E, s.indicator g y = -∫ y : E, s.indicator g y := by
    conv_lhs => rw [← integral_neg_eq_self]
    simp_rw [hodd]
    exact integral_neg _
  have h2 : (2 : ℝ) • ∫ y : E, s.indicator g y = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Because the Riesz kernel is odd and every open annulus `{y : E | ε < ‖y‖ ∧ ‖y‖ < R}` is
negation-invariant, its integral over any open annulus vanishes. -/
theorem setIntegral_rieszKernel_annulus_eq_zero (v : E) (ε R : ℝ) :
    ∫ y in {y : E | ε < ‖y‖ ∧ ‖y‖ < R}, TauCeti.rieszKernel v y = 0 :=
  setIntegral_eq_zero_of_neg
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet)
    (fun y ↦ by simp) (rieszKernel_neg_right v)

end Annulus

/-! ### Radial integrability and principal-value convergence as `ε → 0+` -/

section PrincipalValue

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In positive dimension, the radial singularity `y ↦ ‖y‖ ^ (1 - n)` is integrable on the unit
ball `Metric.ball (0 : E) 1`. -/
theorem integrableOn_norm_rpow_one_sub_finrank_ball [Nontrivial E] :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ (1 - (finrank ℝ E : ℝ))) (ball (0 : E) 1) volume := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ ↦ r ^ (1 - (finrank ℝ E : ℝ)))]
  have hdim : 1 ≤ finrank ℝ E := Module.finrank_pos
  refine (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).congr_fun (fun r hr ↦ ?_)
    measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast r (finrank ℝ E - 1), ← Real.rpow_add hr.1]
  have hexp : ((finrank ℝ E - 1 : ℕ) : ℝ) + (1 - (finrank ℝ E : ℝ)) = 0 := by
    rw [Nat.cast_sub hdim]
    ring
  rw [hexp, Real.rpow_zero]

/-- In positive dimension, the radial decay `y ↦ ‖y‖ ^ (-n)` belongs to `L²` on the exterior of
the unit ball `(Metric.ball (0 : E) 1)ᶜ`. -/
theorem memLp_norm_rpow_neg_finrank_compl_ball [Nontrivial E] :
    MemLp (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ))) 2 (volume.restrict (ball (0 : E) 1)ᶜ) := by
  have hmeas : AEStronglyMeasurable (fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ)))
      (volume.restrict (ball (0 : E) 1)ᶜ) :=
    (by fun_prop : Measurable fun y : E ↦ ‖y‖ ^ (-(finrank ℝ E : ℝ))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_indicator_iff measurableSet_ball.compl).mp ?_
  have hind : (ball (0 : E) 1)ᶜ.indicator (fun y : E ↦ ‖‖y‖ ^ (-(finrank ℝ E : ℝ))‖ ^ 2) =
      fun y : E ↦ (Ici (1 : ℝ)).indicator
        (fun r : ℝ ↦ ‖r ^ (-(finrank ℝ E : ℝ))‖ ^ 2) ‖y‖ := by
    ext y
    by_cases hy : 1 ≤ ‖y‖ <;> simp [not_lt, hy]
  rw [hind, integrable_fun_norm_addHaar volume]
  have hdim : 1 ≤ finrank ℝ E := Module.finrank_pos
  have hlt : -(finrank ℝ E : ℝ) - 1 < -1 := by
    have : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hdim
    linarith
  have hIoi := integrableOn_Ioi_rpow_of_lt hlt zero_lt_one
  rw [← integrable_indicator_iff measurableSet_Ioi] at hIoi ⊢
  refine hIoi.congr ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with r hr
  by_cases hr1 : 1 < r
  · have hr0 : 0 < r := zero_lt_one.trans hr1
    rw [indicator_of_mem (mem_Ioi.2 hr0), indicator_of_mem (mem_Ici.2 hr1.le),
      indicator_of_mem (mem_Ioi.2 hr1), smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _), sq, ← Real.rpow_add hr0,
      ← Real.rpow_natCast r (finrank ℝ E - 1), ← Real.rpow_add hr0]
    congr 1
    rw [Nat.cast_sub hdim]
    ring
  · have hr1' : ¬ 1 ≤ r := fun hle ↦ hr1 (hle.lt_of_ne hr.symm)
    by_cases hr0 : 0 < r
    · rw [indicator_of_mem (mem_Ioi.2 hr0), indicator_of_notMem (mem_Ici.not.2 hr1'),
        indicator_of_notMem (mem_Ioi.not.2 hr1), smul_zero]
    · rw [indicator_of_notMem (mem_Ioi.not.2 hr0), indicator_of_notMem (mem_Ioi.not.2 hr1)]

/-- The Riesz kernel `K_v` is square-integrable on the exterior `(Metric.ball (0 : E) 1)ᶜ` in
every finite dimension. -/
theorem memLp_rieszKernel_compl_ball (v : E) :
    MemLp (TauCeti.rieszKernel v) 2 (volume.restrict (ball (0 : E) 1)ᶜ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine (MemLp.zero (ε := ℝ) (p := 2) (μ := volume.restrict (ball (0 : E) 1)ᶜ)).ae_eq
      (.of_forall fun y ↦ ?_)
    simp [Subsingleton.elim y (0 : E)]
  · refine (memLp_norm_rpow_neg_finrank_compl_ball.const_mul
      (TauCeti.rieszConst E * ‖v‖)).mono (TauCeti.measurable_rieszKernel v).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
    have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg (TauCeti.rieszConst_nonneg E) (norm_nonneg v)) (Real.rpow_nonneg hy0.le _)),
      Real.rpow_neg hy0.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact TauCeti.abs_rieszKernel_le v y

variable [NormedAddCommGroup F]

private theorem integrableOn_abs_rieszKernel_mul_norm_sub_ball (v : E) {f : E → F}
    (hf_meas : AEStronglyMeasurable f volume) {x : E}
    (hlip : ∃ L : ℝ, ∀ y ∈ ball (0 : E) 1, ‖f (x - y) - f x‖ ≤ L * ‖y‖) :
    IntegrableOn (fun y : E ↦ |TauCeti.rieszKernel v y| * ‖f (x - y) - f x‖)
      (ball (0 : E) 1) volume := by
  have hmeas_shift : AEStronglyMeasurable (fun y : E ↦ f (x - y) - f x) volume :=
    ((hf_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
      aestronglyMeasurable_const)
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ |TauCeti.rieszKernel v y| * ‖f (x - y) - f x‖)
      (volume.restrict (ball (0 : E) 1)) :=
    ((continuous_abs.measurable.comp (TauCeti.measurable_rieszKernel v)).aestronglyMeasurable.mul
      hmeas_shift.norm).restrict
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine (integrableOn_zero (s := ball (0 : E) 1) (μ := volume)).congr_fun (fun y _ ↦ ?_)
      measurableSet_ball
    simp [Subsingleton.elim y (0 : E)]
  · obtain ⟨L, hL⟩ := hlip
    set M : ℝ := max L 0
    have hM0 : 0 ≤ M := le_max_right L 0
    refine (integrableOn_norm_rpow_one_sub_finrank_ball.const_mul
      (TauCeti.rieszConst E * ‖v‖ * M)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp only [TauCeti.rieszKernel_zero_right, abs_zero, zero_mul]
      exact mul_nonneg (by positivity [TauCeti.rieszConst_nonneg E])
        (Real.rpow_nonneg (norm_nonneg _) _)
    · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hLy : ‖f (x - y) - f x‖ ≤ M * ‖y‖ :=
        (hL y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) hyn.le)
      calc |TauCeti.rieszKernel v y| * ‖f (x - y) - f x‖
          ≤ (TauCeti.rieszConst E * ‖v‖ / ‖y‖ ^ finrank ℝ E) * (M * ‖y‖) :=
            mul_le_mul (TauCeti.abs_rieszKernel_le v y) hLy (norm_nonneg _)
              (by positivity [TauCeti.rieszConst_nonneg E])
        _ = (TauCeti.rieszConst E * ‖v‖ * M) * (‖y‖ * (‖y‖ ^ finrank ℝ E)⁻¹) := by ring
        _ = (TauCeti.rieszConst E * ‖v‖ * M) * ‖y‖ ^ (1 - (finrank ℝ E : ℝ)) := by
            congr 1
            rw [sub_eq_add_neg, Real.rpow_add hyn, Real.rpow_one, Real.rpow_neg hyn.le,
              Real.rpow_natCast]

private theorem integrableOn_abs_rieszKernel_mul_norm_compl_ball (v : E) {f : E → F}
    (hf_l2 : MemLp f 2 volume) (x : E) :
    IntegrableOn (fun y : E ↦ |TauCeti.rieszKernel v y| * ‖f (x - y)‖)
      (ball (0 : E) 1)ᶜ volume := by
  have hf_shift : MemLp (fun y : E ↦ f (x - y)) 2 (volume.restrict (ball (0 : E) 1)ᶜ) :=
    (hf_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).restrict _
  exact ((memLp_rieszKernel_compl_ball v).norm.integrable_mul hf_shift.norm).congr
    (.of_forall fun y ↦ by simp)

variable [NormedSpace ℝ F]

private theorem integrableOn_rieszKernel_smul_sub_ball (v : E) {f : E → F}
    (hf_meas : AEStronglyMeasurable f volume) {x : E}
    (hlip : ∃ L : ℝ, ∀ y ∈ ball (0 : E) 1, ‖f (x - y) - f x‖ ≤ L * ‖y‖) :
    IntegrableOn (fun y : E ↦ TauCeti.rieszKernel v y • (f (x - y) - f x))
      (ball (0 : E) 1) volume := by
  have hmeas_shift : AEStronglyMeasurable (fun y : E ↦ f (x - y) - f x) volume :=
    ((hf_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
      aestronglyMeasurable_const)
  refine (integrableOn_abs_rieszKernel_mul_norm_sub_ball v hf_meas hlip).mono'
    (((TauCeti.measurable_rieszKernel v).aestronglyMeasurable.smul hmeas_shift).restrict)
    (.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

private theorem integrableOn_rieszKernel_smul_compl_ball (v : E) {f : E → F}
    (hf_l2 : MemLp f 2 volume) (x : E) :
    IntegrableOn (fun y : E ↦ TauCeti.rieszKernel v y • f (x - y))
      (ball (0 : E) 1)ᶜ volume := by
  have hmeas_shift : AEStronglyMeasurable (fun y : E ↦ f (x - y)) volume :=
    hf_l2.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  refine (integrableOn_abs_rieszKernel_mul_norm_compl_ball v hf_l2 x).mono'
    (((TauCeti.measurable_rieszKernel v).aestronglyMeasurable.smul hmeas_shift).restrict)
    (.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every `C¹` function `f : E → F` is locally Lipschitz on the unit ball around `x`. -/
private theorem exists_lipschitz_ball_of_contDiff {f : E → F} (hf : ContDiff ℝ 1 f) (x : E) :
    ∃ L : ℝ, ∀ y ∈ ball (0 : E) 1, ‖f (x - y) - f x‖ ≤ L * ‖y‖ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨L, fun y hy ↦ ?_⟩
  have hxy : x - y ∈ closedBall x 1 := by
    rw [mem_closedBall, dist_eq_norm, show x - y - x = -y by abel, norm_neg]
    exact (mem_ball_zero_iff.1 hy).le
  have hx : x ∈ closedBall x 1 := mem_closedBall_self zero_le_one
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall x 1)
    (fun z _ ↦ (hf.differentiable one_ne_zero).differentiableAt) hL (convex_closedBall x 1) hx hxy
  simpa [show x - y - x = -y by abel] using hmv

/-- For `0 < ε < 1`, if `f ∈ L²(E, F)` is Lipschitz near `x`, annular cancellation of the Riesz
kernel decomposes `rieszTruncatedIntegral v f ε x` into the desingularized integral over the
annulus `{y | ε < ‖y‖ < 1}` plus the exterior integral over `B(0, 1)ᶜ`. -/
theorem rieszTruncatedIntegral_eq_add (v : E) {f : E → F} (hf_l2 : MemLp f 2 volume) {x : E}
    (hlip : ∃ L : ℝ, ∀ y ∈ ball (0 : E) 1, ‖f (x - y) - f x‖ ≤ L * ‖y‖)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    rieszTruncatedIntegral v f ε x =
      (∫ y in {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}, TauCeti.rieszKernel v y • (f (x - y) - f x)) +
        ∫ y in (ball (0 : E) 1)ᶜ, TauCeti.rieszKernel v y • f (x - y) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [rieszTruncatedIntegral_apply, integral_of_not_completeSpace hF]
  set A : Set E := {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}
  have hA_meas : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hunion : {y : E | ε < ‖y‖} = A ∪ (ball (0 : E) 1)ᶜ := by
    ext y
    simp only [A, Set.mem_ofPred_eq, mem_union, mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact ⟨fun hy ↦ (lt_or_ge ‖y‖ 1).imp (fun h1 ↦ ⟨hy, h1⟩) id,
      fun h ↦ h.elim And.left (hε1.trans_le)⟩
  have hdisj : Disjoint A (ball (0 : E) 1)ᶜ :=
    Set.disjoint_left.2 fun y hyA hyc ↦ hyc (mem_ball_zero_iff.2 hyA.2)
  have hint_sub : IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • (f (x - y) - f x)) A volume :=
    (integrableOn_rieszKernel_smul_sub_ball v hf_l2.aestronglyMeasurable hlip).mono_set
      (fun y hy ↦ mem_ball_zero_iff.2 hy.2)
  have hint_const : IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • f x) A volume :=
    (integrableOn_rieszKernel_annulus v hε).smul_const (f x)
  have hint_A : IntegrableOn (fun y ↦ TauCeti.rieszKernel v y • f (x - y)) A volume := by
    refine (hint_sub.add hint_const).congr_fun (fun y _ ↦ ?_) hA_meas
    simp [smul_sub]
  have hint_compl := integrableOn_rieszKernel_smul_compl_ball v hf_l2 x
  rw [rieszTruncatedIntegral_apply, hunion,
    setIntegral_union hdisj measurableSet_ball.compl hint_A hint_compl]
  congr 1
  have hsplit : ∫ y in A, TauCeti.rieszKernel v y • f (x - y) =
      (∫ y in A, TauCeti.rieszKernel v y • (f (x - y) - f x)) +
        ∫ y in A, TauCeti.rieszKernel v y • f x := by
    rw [← integral_add hint_sub hint_const]
    exact setIntegral_congr_fun hA_meas fun y _ ↦ by simp [smul_sub]
  rw [hsplit, integral_smul_const, setIntegral_rieszKernel_annulus_eq_zero, zero_smul, add_zero]

/-- **Existence of the Riesz principal-value limit.** If `f ∈ L²(E, F)` satisfies a local
Lipschitz bound at `x`, then `rieszTruncatedIntegral v f ε x` converges to
`rieszDesingularizedIntegral v f x` as `ε → 0+`. -/
theorem tendsto_rieszTruncatedIntegral_nhdsGT_zero (v : E) {f : E → F}
    (hf_l2 : MemLp f 2 volume) {x : E}
    (hlip : ∃ L : ℝ, ∀ y ∈ ball (0 : E) 1, ‖f (x - y) - f x‖ ≤ L * ‖y‖) :
    Tendsto (fun ε : ℝ ↦ rieszTruncatedIntegral v f ε x) (𝓝[>] 0)
      (𝓝 (rieszDesingularizedIntegral v f x)) := by
  set g : E → F := fun y ↦ TauCeti.rieszKernel v y • (f (x - y) - f x)
  have hg_int : IntegrableOn g (ball (0 : E) 1) volume :=
    integrableOn_rieszKernel_smul_sub_ball v hf_l2.aestronglyMeasurable hlip
  have hlim_ball : Tendsto (fun ε : ℝ ↦ ∫ y in ball (0 : E) 1,
      {y : E | ε < ‖y‖}.indicator g y) (𝓝[>] 0) (𝓝 (∫ y in ball (0 : E) 1, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖) ?_ ?_ hg_int.norm ?_
    · refine Filter.Eventually.of_forall fun ε ↦ ?_
      exact hg_int.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet
    · refine Filter.Eventually.of_forall fun ε ↦ .of_forall fun y ↦ ?_
      exact norm_indicator_le_norm_self _ _
    · refine .of_forall fun y ↦ ?_
      rcases eq_or_ne y 0 with rfl | hy0
      · have h0 : ∀ ε : ℝ, {z : E | ε < ‖z‖}.indicator g 0 = 0 :=
          fun ε ↦ indicator_apply_eq_zero.2 fun _ ↦ by simp [g]
        simp [h0, g]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hy0)] with ε hε
        exact (indicator_of_mem hε.2 g).symm
  rw [rieszDesingularizedIntegral_apply]
  refine (hlim_ball.add_const
    (∫ y in (ball (0 : E) 1)ᶜ, TauCeti.rieszKernel v y • f (x - y))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [rieszTruncatedIntegral_eq_add v hf_l2 hlip hε.1 hε.2]
  congr 1
  have hmeas_ext : MeasurableSet {y : E | ε < ‖y‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [setIntegral_indicator hmeas_ext]
  have hinter : ball (0 : E) 1 ∩ {y : E | ε < ‖y‖} = {y : E | ε < ‖y‖ ∧ ‖y‖ < 1} := by
    ext y
    simp [and_comm]
  rw [hinter]

/-- Every `C¹` function `f ∈ L²(E, F)` admits the principal-value Riesz singular integral at every
point `x ∈ E`, equal to `rieszDesingularizedIntegral v f x`. -/
theorem tendsto_rieszTruncatedIntegral_nhdsGT_zero_of_contDiff (v : E) {f : E → F}
    (hf_diff : ContDiff ℝ 1 f) (hf_l2 : MemLp f 2 volume) (x : E) :
    Tendsto (fun ε : ℝ ↦ rieszTruncatedIntegral v f ε x) (𝓝[>] 0)
      (𝓝 (rieszDesingularizedIntegral v f x)) :=
  tendsto_rieszTruncatedIntegral_nhdsGT_zero v hf_l2 (exists_lipschitz_ball_of_contDiff hf_diff x)

end PrincipalValue

/-! ### Gaussian subordination and the Stein–Weiss Fourier multiplier theorem -/

section SteinWeiss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem re_pi_div_pos {t : ℝ} (ht : 0 < t) : 0 < (((π / t : ℝ)) : ℂ).re := by
  rw [Complex.ofReal_re]
  positivity

private noncomputable def rieszGaussian (v : E) {t : ℝ} (ht : 0 < t) : 𝓢(E, ℂ) :=
  ((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) •
    ∂_{v} (SchwartzMap.gaussian (V := E) (re_pi_div_pos ht))

private noncomputable def rieszGaussianProfile (v : E) (t : ℝ) (z : E) : ℝ :=
  -(2 * π) * ⟪z, v⟫ *
    (t ^ (-((finrank ℝ E : ℝ) + 2) / 2) * Real.exp (-(π * ‖z‖ ^ 2 / t)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rieszGaussian_apply (v : E) {t : ℝ} (ht : 0 < t) (z : E) :
    rieszGaussian v ht z = (rieszGaussianProfile v t z : ℂ) := by
  have hder : HasFDerivAt (fun x : E ↦ Complex.exp (-(((π / t : ℝ)) : ℂ) * ‖x‖ ^ 2))
      (Complex.exp (-(((π / t : ℝ)) : ℂ) * ‖z‖ ^ 2) •
        ((-(((π / t : ℝ)) : ℂ)) • (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ z)))) z := by
    have h1 : HasFDerivAt (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    simpa only [Complex.ofReal_pow] using (h1.const_mul (-(((π / t : ℝ)) : ℂ))).cexp
  rw [rieszGaussian, rieszGaussianProfile, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.coe_gaussian, hder.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  have ht' : (t : ℝ) ^ (-((finrank ℝ E : ℝ) + 2) / 2) = t ^ (-(finrank ℝ E : ℝ) / 2) * t⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    ring_nf
  rw [ht']
  push_cast
  rw [show (-(π / t : ℂ) * (‖z‖ : ℂ) ^ 2) = -(π * (‖z‖ : ℂ) ^ 2 / t) by ring, nsmul_eq_mul]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem rieszGaussian_neg (v : E) {t : ℝ} (ht : 0 < t) (z : E) :
    rieszGaussian v ht (-z) = -rieszGaussian v ht z := by
  simp only [rieszGaussian_apply, rieszGaussianProfile, inner_neg_left, norm_neg]
  push_cast
  ring

private theorem fourier_rieszGaussian_apply (v : E) {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (rieszGaussian v ht) ξ =
      Complex.I * ((2 * π * ⟪ξ, v⟫ * Real.exp (-(π * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) := by
  have hg : (inner ℝ · v : E → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [rieszGaussian, FourierTransform.fourier_smul, smul_apply,
    SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian,
    fourier_gaussian_innerProductSpace (re_pi_div_pos ht)]
  have hπt : (π : ℂ) / (((π / t : ℝ)) : ℂ) = (t : ℂ) := by push_cast; field_simp
  have hcpow : (t : ℂ) ^ ((finrank ℝ E : ℂ) / 2) = ((t ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ht.le, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
  have hexp : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (((π / t : ℝ)) : ℂ) =
      ((-(π * ‖ξ‖ ^ 2 * t) : ℝ) : ℂ) := by push_cast; field_simp
  rw [hπt, hcpow, hexp, ← Complex.ofReal_exp]
  have hpow : ((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)
      = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ht, neg_div, neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (2 * π * Complex.I * ⟪ξ, v⟫ * Complex.exp (-(π * ‖ξ‖ ^ 2 * t))) * hpow

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integral_symbolProfile {ξ : E} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(π * ‖ξ‖ ^ 2 * t)) = ‖ξ‖⁻¹ := by
  have hr : 0 < π * ‖ξ‖ ^ 2 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) one_half_pos hr
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.Gamma_one_half_eq] at h
  rw [h, one_div, Real.inv_rpow hr.le, Real.mul_rpow Real.pi_pos.le (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
    mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', one_mul]

private theorem rpow_neg_half_mul_rpow_mul {t : ℝ} (ht : 0 < t) (n e : ℝ) :
    t ^ (-(1 / 2) : ℝ) * (t ^ (-(n + 2) / 2) * e) = t ^ (-((n + 1) / 2 + 1)) * e := by
  rw [← mul_assoc, ← Real.rpow_add ht]
  ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integral_kernelProfile {z : E} (hz : z ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) *
        (t ^ (-((finrank ℝ E : ℝ) + 2) / 2) * Real.exp (-(π * ‖z‖ ^ 2 / t))) =
      TauCeti.rieszConst E / ‖z‖ ^ (finrank ℝ E + 1) := by
  have hr : 0 < π * ‖z‖ ^ 2 := by positivity
  have ha : (0 : ℝ) < ((finrank ℝ E : ℝ) + 1) / 2 := by positivity
  rw [← setIntegral_congr_fun measurableSet_Ioi (f := fun t : ℝ ↦
      t ^ (-(((finrank ℝ E : ℝ) + 1) / 2 + 1)) * Real.exp (-(π * ‖z‖ ^ 2 / t))) fun t ht ↦
      (rpow_neg_half_mul_rpow_mul (mem_Ioi.1 ht) _ _).symm,
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    Real.mul_rpow Real.pi_pos.le (by positivity)]
  have hz' : (‖z‖ ^ 2) ^ (((finrank ℝ E : ℝ) + 1) / 2) = ‖z‖ ^ (finrank ℝ E + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [hz', TauCeti.rieszConst_def]
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integrableOn_kernelSubordination (v z : E) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) * rieszGaussianProfile v t z) (Ioi 0) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [rieszGaussianProfile]
  refine IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := ((finrank ℝ E : ℝ) + 1) / 2)
      (by positivity) (by positivity : 0 < π * ‖z‖ ^ 2)).const_mul (-(2 * π) * ⟪z, v⟫))
    (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [rieszGaussianProfile, ← rpow_neg_half_mul_rpow_mul (mem_Ioi.1 ht)]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integral_kernelSubordination (v z : E) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * rieszGaussianProfile v t z =
      -(2 * π) * TauCeti.rieszKernel v z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [rieszGaussianProfile]
  have heq : (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ) * rieszGaussianProfile v t z) =
      fun t : ℝ ↦ (-(2 * π) * ⟪z, v⟫) * (t ^ (-(1 / 2) : ℝ) *
        (t ^ (-((finrank ℝ E : ℝ) + 2) / 2) * Real.exp (-(π * ‖z‖ ^ 2 / t)))) := by
    ext t; simp only [rieszGaussianProfile]; ring
  rw [heq, integral_const_mul, integral_kernelProfile hz, TauCeti.rieszKernel_apply]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integral_abs_kernelSubordination (v z : E) :
    ∫ t in Ioi (0 : ℝ), |t ^ (-(1 / 2) : ℝ) * rieszGaussianProfile v t z| =
      2 * π * |TauCeti.rieszKernel v z| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [rieszGaussianProfile]
  rw [← setIntegral_congr_fun measurableSet_Ioi (f := fun t ↦ |-(2 * π) * ⟪z, v⟫| *
      (t ^ (-(1 / 2) : ℝ) * (t ^ (-((finrank ℝ E : ℝ) + 2) / 2) *
        Real.exp (-(π * ‖z‖ ^ 2 / t))))) fun t (ht : 0 < t) ↦ by
      simp only [rieszGaussianProfile, mul_left_comm (t ^ (-(1 / 2) : ℝ))]
      rw [abs_mul (-(2 * π) * ⟪z, v⟫), abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))],
    integral_const_mul, integral_kernelProfile hz, TauCeti.rieszKernel_apply, abs_mul (-(2 * π)),
    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div, abs_mul _ ⟪z, v⟫,
    abs_of_nonneg (TauCeti.rieszConst_nonneg E), abs_of_pos (pow_pos (norm_pos_iff.2 hz) _)]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem integral_neg_two_pi_smul_rieszSymbol [Nontrivial E] (v : E) {Ψ : E → F}
    (hΨ : Integrable Ψ volume) :
    (-(2 * π) : ℂ) • ∫ ξ : E, TauCeti.rieszSymbol v ξ • Ψ ξ =
      ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
        ∫ ξ : E, (Complex.I * ((2 * π * ⟪ξ, v⟫ * Real.exp (-(π * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ)) •
          Ψ ξ := by
  set G : ℝ → E → F := fun t ξ ↦
    (Complex.I * ((2 * π * ⟪ξ, v⟫ *
      (t ^ (-(1 / 2) : ℝ) * Real.exp (-(π * ‖ξ‖ ^ 2 * t))) : ℝ) : ℂ)) • Ψ ξ
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (by fun_prop : Measurable fun p : ℝ × E ↦
      Complex.I * ((2 * π * ⟪p.2, v⟫ * (p.1 ^ (-(1 / 2) : ℝ) *
        Real.exp (-(π * ‖p.2‖ ^ 2 * p.1))) : ℝ) : ℂ)).aestronglyMeasurable.smul hΨ.1.comp_snd
  have hnorm : ∀ ξ ≠ 0, ∫ t in Ioi (0 : ℝ), ‖G t ξ‖ =
      2 * π * |⟪ξ, v⟫| * ‖ξ‖⁻¹ * ‖Ψ ξ‖ := fun ξ hξ ↦ by
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ‖G t ξ‖ =
        (2 * π * |⟪ξ, v⟫| * ‖Ψ ξ‖) *
          (t ^ (-(1 / 2) : ℝ) * Real.exp (-(π * ‖ξ‖ ^ 2 * t))) := fun t (ht : 0 < t) ↦ by
      dsimp only [G]
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
        abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos (Real.exp_pos _)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_symbolProfile hξ]
    ring
  have hint : Integrable (Function.uncurry G) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      simp only [Function.uncurry_apply_pair, G]
      have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi one_half_pos
        (by positivity : 0 < π * ‖ξ‖ ^ 2)
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at h
      exact ((h.const_mul (2 * π * ⟪ξ, v⟫)).ofReal.const_mul Complex.I).smul_const (Ψ ξ)
    · refine Integrable.congr (f := fun ξ ↦ (2 * π * |⟪ξ, v⟫| * ‖ξ‖⁻¹) * ‖Ψ ξ‖) ?_ ?_
      · refine hΨ.norm.bdd_mul (c := 2 * π * ‖v‖) (by fun_prop) (.of_forall fun ξ ↦ ?_)
        rcases eq_or_ne ξ 0 with rfl | hξ
        · simpa using by positivity
        have h1 : |⟪ξ, v⟫| * ‖ξ‖⁻¹ ≤ ‖v‖ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 hξ), mul_comm]
          exact abs_real_inner_le_norm _ _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        simp only [Function.uncurry_apply_pair, hnorm ξ hξ, mul_assoc]
  calc (-(2 * π) : ℂ) • ∫ ξ : E, TauCeti.rieszSymbol v ξ • Ψ ξ
      = ∫ ξ : E, ((-(2 * π) : ℂ) * TauCeti.rieszSymbol v ξ) • Ψ ξ := by
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun ξ ↦ (mul_smul _ _ _).symm)
    _ = ∫ ξ : E, ∫ t in Ioi (0 : ℝ), G t ξ := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        have hscalar : ∫ t in Ioi (0 : ℝ),
            Complex.I * ((2 * π * ⟪ξ, v⟫ *
              (t ^ (-(1 / 2) : ℝ) * Real.exp (-(π * ‖ξ‖ ^ 2 * t))) : ℝ) : ℂ) =
            (-(2 * π) : ℂ) * TauCeti.rieszSymbol v ξ := by
          have hpull : (fun t : ℝ ↦ Complex.I * ((2 * π * ⟪ξ, v⟫ *
              (t ^ (-(1 / 2) : ℝ) * Real.exp (-(π * ‖ξ‖ ^ 2 * t))) : ℝ) : ℂ)) =
              fun t : ℝ ↦ (Complex.I * ((2 * π * ⟪ξ, v⟫ : ℝ) : ℂ)) *
                ((t ^ (-(1 / 2) : ℝ) * Real.exp (-(π * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) := by
            ext t; push_cast; ring
          rw [hpull, integral_const_mul, integral_complex_ofReal, integral_symbolProfile hξ,
            TauCeti.rieszSymbol_apply]
          push_cast; field_simp
        rw [← hscalar, ← integral_smul_const]
    _ = ∫ t in Ioi (0 : ℝ), ∫ ξ : E, G t ξ := (integral_integral_swap hint).symm
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp only [G, ← mul_smul]; congr 1; push_cast; ring

private theorem integral_fourier_rieszGaussian_smul_eq (v : E) {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hFf : Integrable (𝓕 f) volume) (x : E) :
    ∫ ξ : E, 𝓕 (rieszGaussian v ht) ξ • (Real.fourierChar ⟪x, ξ⟫ • 𝓕 f ξ) =
      ∫ z : E, rieszGaussian v ht z • f (x - z) := by
  have hphase_int : Integrable (fun ξ : E ↦ Real.fourierChar ⟪x, ξ⟫ • 𝓕 f ξ) volume := by
    have hL : Continuous fun p : E × E ↦ (-innerₗ E) p.1 p.2 := continuous_inner.neg
    simpa [real_inner_comm] using
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar hL x).2 hFf
  have hparseval := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner
    ((rieszGaussian v ht).integrable (μ := volume)) hphase_int
  simp_rw [SchwartzMap.fourier_coe]
  refine hparseval.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
  dsimp only
  congr 1
  have hflip : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E).flip
      (fun ξ : E ↦ Real.fourierChar ⟪x, ξ⟫ • 𝓕 f ξ) z = 𝓕⁻ (𝓕 f) (x - z) := by
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, inner_sub_right, real_inner_comm x ξ,
      real_inner_comm z ξ]
    ring
  rw [hflip, hf_cont.fourierInv_fourier_eq hf_int hFf]

private theorem integral_rieszGaussian_eq_add (v : E) {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf_int : Integrable f volume) (x : E) :
    ∫ z : E, rieszGaussian v ht z • f (x - z) =
      (∫ z in ball (0 : E) 1, rieszGaussian v ht z • (f (x - z) - f x)) +
        ∫ z in (ball (0 : E) 1)ᶜ, rieszGaussian v ht z • f (x - z) := by
  have hint : Integrable (fun z : E ↦ rieszGaussian v ht z • f (x - z)) volume :=
    (hf_int.comp_sub_left x).smul_of_top_right
      ((rieszGaussian v ht).memLp ∞ ENNReal.top_ne_zero volume)
  rw [← integral_add_compl measurableSet_ball hint]
  congr 1
  have hint_const : IntegrableOn (fun z : E ↦ rieszGaussian v ht z • f x) (ball (0 : E) 1)
      volume :=
    ((rieszGaussian v ht).integrable (μ := volume)).integrableOn.smul_const (f x)
  have hint_sub : IntegrableOn (fun z : E ↦ rieszGaussian v ht z • (f (x - z) - f x))
      (ball (0 : E) 1) volume :=
    (hint.integrableOn.sub hint_const).congr_fun (fun z _ ↦ by simp [smul_sub]) measurableSet_ball
  have hball_zero : ∫ z in ball (0 : E) 1, rieszGaussian v ht z = 0 :=
    setIntegral_eq_zero_of_neg measurableSet_ball (fun z ↦ by simp) (rieszGaussian_neg v ht)
  have hadd : ∫ z in ball (0 : E) 1, rieszGaussian v ht z • f (x - z) =
      (∫ z in ball (0 : E) 1, rieszGaussian v ht z • (f (x - z) - f x)) +
        ∫ z in ball (0 : E) 1, rieszGaussian v ht z • f x := by
    rw [← integral_add hint_sub hint_const]
    exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ by simp [smul_sub]
  rw [hadd, integral_smul_const, hball_zero, zero_smul, add_zero]

private theorem integral_rieszGaussian_subordination (v : E) {S : Set E} (hS : MeasurableSet S)
    {g : E → F} (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (hg_int : IntegrableOn (fun z : E ↦ |TauCeti.rieszKernel v z| * ‖g z‖) S volume) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
      ∫ z in S, (rieszGaussianProfile v t z : ℂ) • g z) (Ioi 0) volume ∧
    ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
        (∫ z in S, (rieszGaussianProfile v t z : ℂ) • g z) =
      (-(2 * π) : ℂ) • ∫ z in S, TauCeti.rieszKernel v z • g z := by
  set H : ℝ → E → F := fun t z ↦ ((t ^ (-(1 / 2) : ℝ) * rieszGaussianProfile v t z : ℝ) : ℂ) • g z
  have hmeas : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict S)) :=
    (by dsimp only [rieszGaussianProfile]; fun_prop : Measurable fun p : ℝ × E ↦
      ((p.1 ^ (-(1 / 2) : ℝ) * rieszGaussianProfile v p.1 p.2 : ℝ) : ℂ)).aestronglyMeasurable.smul
      hg_meas.comp_snd
  have hint : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict S)) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨.of_forall fun z ↦ ((integrableOn_kernelSubordination v z).ofReal
      (𝕜 := ℂ)).smul_const (g z), ?_⟩
    refine IntegrableOn.congr_fun (hg_int.const_mul (2 * π)) (fun z _ ↦ ?_) hS
    simp only [Function.uncurry_apply_pair, H, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      integral_mul_const, integral_abs_kernelSubordination]
    ring
  have ht_eq : ∀ t : ℝ, ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
      (∫ z in S, (rieszGaussianProfile v t z : ℂ) • g z) = ∫ z in S, H t z := fun t ↦ by
    rw [← integral_smul]
    exact setIntegral_congr_fun hS fun z _ ↦ by simp only [H, Complex.ofReal_mul, mul_smul]
  refine ⟨IntegrableOn.congr_fun hint.integral_prod_left (fun t _ ↦ (ht_eq t).symm)
    measurableSet_Ioi, ?_⟩
  calc ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
          (∫ z in S, (rieszGaussianProfile v t z : ℂ) • g z)
      = ∫ t in Ioi (0 : ℝ), ∫ z in S, H t z :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ht_eq t
    _ = ∫ z in S, ∫ t in Ioi (0 : ℝ), H t z := integral_integral_swap hint
    _ = ∫ z in S, ((-(2 * π) * TauCeti.rieszKernel v z : ℝ) : ℂ) • g z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [H, integral_smul_const, integral_complex_ofReal, integral_kernelSubordination]
    _ = (-(2 * π) : ℂ) • ∫ z in S, TauCeti.rieszKernel v z • g z := by
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        push_cast; rw [mul_smul]
        exact congrArg ((-(2 * π) : ℂ) • ·)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) (TauCeti.rieszKernel v z) (g z)).symm

/-- **Pointwise desingularized Stein–Weiss Riesz multiplier formula.** For every `C¹` function
`f ∈ L¹(E, F) ∩ L²(E, F)` with `𝓕 f ∈ L¹(E, F)`, the desingularized Riesz singular integral at
every point `x ∈ E` equals the inverse Fourier integral of `ξ ↦ rieszSymbol v ξ • 𝓕 f ξ`. -/
theorem rieszDesingularizedIntegral_eq_fourierInv (v : E) {f : E → F}
    (hf_diff : ContDiff ℝ 1 f) (hf_int : Integrable f volume) (hf_l2 : MemLp f 2 volume)
    (hFf : Integrable (𝓕 f) volume) (x : E) :
    rieszDesingularizedIntegral v f x =
      𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 f ξ) x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim v (0 : E)]
    simp [Real.fourierInv_eq]
  set Ψ : E → F := fun ξ ↦ Real.fourierChar ⟪x, ξ⟫ • 𝓕 f ξ
  have hΨ : Integrable Ψ volume := by
    have hL : Continuous fun p : E × E ↦ (-innerₗ E) p.1 p.2 := continuous_inner.neg
    simpa [Ψ, real_inner_comm] using
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar hL x).2 hFf
  have hF_inv : 𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 f ξ) x =
      ∫ ξ : E, TauCeti.rieszSymbol v ξ • Ψ ξ := by
    rw [Real.fourierInv_eq]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      simp only [Ψ, smul_comm _ (TauCeti.rieszSymbol v ξ), real_inner_comm])
  have hmeas_sub : AEStronglyMeasurable (fun z : E ↦ f (x - z) - f x)
      (volume.restrict (ball (0 : E) 1)) :=
    (((hf_diff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).sub
      aestronglyMeasurable_const).restrict
  have hmeas_compl : AEStronglyMeasurable (fun z : E ↦ f (x - z))
      (volume.restrict (ball (0 : E) 1)ᶜ) :=
    (hf_diff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.restrict
  obtain ⟨hint1, hball_fub⟩ := integral_rieszGaussian_subordination v measurableSet_ball hmeas_sub
    (integrableOn_abs_rieszKernel_mul_norm_sub_ball v hf_l2.aestronglyMeasurable
      (exists_lipschitz_ball_of_contDiff hf_diff x))
  obtain ⟨hint2, hcompl_fub⟩ := integral_rieszGaussian_subordination v measurableSet_ball.compl
    hmeas_compl (integrableOn_abs_rieszKernel_mul_norm_compl_ball v hf_l2 x)
  have hne : (-(2 * π) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine smul_right_injective F hne ?_
  symm
  calc (-(2 * π) : ℂ) • 𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 f ξ) x
      = (-(2 * π) : ℂ) • ∫ ξ : E, TauCeti.rieszSymbol v ξ • Ψ ξ := by rw [hF_inv]
    _ = ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
          ∫ ξ : E, (Complex.I * ((2 * π * ⟪ξ, v⟫ * Real.exp (-(π * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ)) •
            Ψ ξ := integral_neg_two_pi_smul_rieszSymbol v hΨ
    _ = ∫ t in Ioi (0 : ℝ),
          (((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
            (∫ z in ball (0 : E) 1, (rieszGaussianProfile v t z : ℂ) • (f (x - z) - f x)) +
          ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
            (∫ z in (ball (0 : E) 1)ᶜ, (rieszGaussianProfile v t z : ℂ) • f (x - z))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hstep1 := integral_fourier_rieszGaussian_smul_eq v ht hf_diff.continuous hf_int hFf x
        simp only [fourier_rieszGaussian_apply v ht] at hstep1
        rw [show (∫ ξ : E, (Complex.I * ((2 * π * ⟪ξ, v⟫ *
            Real.exp (-(π * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ)) • Ψ ξ) =
            ∫ z : E, rieszGaussian v ht z • f (x - z) from hstep1,
          integral_rieszGaussian_eq_add v ht hf_int x, smul_add]
        simp only [rieszGaussian_apply v ht]
    _ = (∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
          (∫ z in ball (0 : E) 1, (rieszGaussianProfile v t z : ℂ) • (f (x - z) - f x))) +
        ∫ t in Ioi (0 : ℝ), ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) •
          (∫ z in (ball (0 : E) 1)ᶜ, (rieszGaussianProfile v t z : ℂ) • f (x - z)) :=
        integral_add hint1 hint2
    _ = (-(2 * π) : ℂ) • rieszDesingularizedIntegral v f x := by
        rw [hball_fub, hcompl_fub, ← smul_add, ← rieszDesingularizedIntegral_apply]

/-- **Pointwise Stein–Weiss Principal-Value Riesz Multiplier Theorem.** For every `C¹` function
`f ∈ L¹(E, F) ∩ L²(E, F)` whose Fourier transform `𝓕 f` is integrable, the truncated singular
integral `rieszTruncatedIntegral v f ε x` converges as `ε → 0+` at every point `x ∈ E` to
`𝓕⁻ (fun ξ ↦ rieszSymbol v ξ • 𝓕 f ξ) x`. -/
theorem tendsto_rieszTruncatedIntegral_fourierInv (v : E) {f : E → F}
    (hf_diff : ContDiff ℝ 1 f) (hf_int : Integrable f volume) (hf_l2 : MemLp f 2 volume)
    (hFf : Integrable (𝓕 f) volume) (x : E) :
    Tendsto (fun ε : ℝ ↦ rieszTruncatedIntegral v f ε x) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 f ξ) x)) := by
  rw [← rieszDesingularizedIntegral_eq_fourierInv v hf_diff hf_int hf_l2 hFf x]
  exact tendsto_rieszTruncatedIntegral_nhdsGT_zero_of_contDiff v hf_diff hf_l2 x

/-- For every Schwartz function `φ : 𝓢(E, F)`, the desingularized Riesz singular integral at
`x ∈ E` equals the inverse Fourier integral `𝓕⁻ (fun ξ ↦ rieszSymbol v ξ • 𝓕 φ ξ) x`. -/
theorem rieszDesingularizedIntegral_schwartz_eq_fourierInv (v : E) (φ : 𝓢(E, F)) (x : E) :
    rieszDesingularizedIntegral v φ x =
      𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 (φ : E → F) ξ) x :=
  rieszDesingularizedIntegral_eq_fourierInv v (φ.smooth 1) (φ.integrable (μ := volume))
    (φ.memLp 2 (by norm_num) volume)
    (SchwartzMap.fourier_coe φ ▸ (𝓕 φ).integrable (μ := volume)) x

/-- For every Schwartz function `φ : 𝓢(E, F)`, the truncated Riesz singular integral converges
pointwise everywhere as `ε → 0+` to `𝓕⁻ (fun ξ ↦ rieszSymbol v ξ • 𝓕 φ ξ) x`. -/
theorem tendsto_rieszTruncatedIntegral_schwartz (v : E) (φ : 𝓢(E, F)) (x : E) :
    Tendsto (fun ε : ℝ ↦ rieszTruncatedIntegral v φ ε x) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 (φ : E → F) ξ) x)) :=
  tendsto_rieszTruncatedIntegral_fourierInv v (φ.smooth 1) (φ.integrable (μ := volume))
    (φ.memLp 2 (by norm_num) volume)
    (SchwartzMap.fourier_coe φ ▸ (𝓕 φ).integrable (μ := volume)) x

end SteinWeiss

/-! ### Bridge to the `L²` Riesz transform -/

section L2Bridge

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- For `f ∈ L¹(E, F) ∩ L²(E, F)` with `𝓕 f ∈ L¹(E, F)`, the `L²` Riesz transform
`TauCeti.rieszTransform F v (hf_l2.toLp f)` agrees almost everywhere with the continuous inverse
Fourier integral `x ↦ 𝓕⁻ (fun ξ ↦ rieszSymbol v ξ • 𝓕 f ξ) x`. -/
theorem ae_rieszTransform_eq_fourierInv (v : E) {f : E → F}
    (hf_int : Integrable f volume) (hf_l2 : MemLp f 2 volume)
    (hFf : Integrable (𝓕 f) volume) :
    ∀ᵐ x : E ∂volume, TauCeti.rieszTransform F v (hf_l2.toLp f) x =
      𝓕⁻ (fun ξ : E ↦ TauCeti.rieszSymbol v ξ • 𝓕 f ξ) x := by
  set Ψ : E → F := fun ξ ↦ TauCeti.rieszSymbol v ξ • 𝓕 f ξ
  have hΨ : Integrable Ψ volume :=
    hFf.bdd_smul (‖v‖) (TauCeti.measurable_rieszSymbol v).aestronglyMeasurable
      (.of_forall (TauCeti.norm_rieszSymbol_le v))
  set w : Lp F 2 (volume : Measure E) := TauCeti.rieszSymbolLp v • 𝓕 (hf_l2.toLp f)
  have hwΨ : (w : E → F) =ᵐ[volume] Ψ := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp v) (𝓕 (hf_l2.toLp f)),
      TauCeti.coeFn_rieszSymbolLp v, hf_int.coeFn_fourier_toLp hf_l2] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3]
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (TauCeti.rieszTransform F v (hf_l2.toLp f)) hΨ.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  rw [TauCeti.rieszTransform_def, Lp.fourierMultiplierCLM_apply,
    ← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply w hΨ hwΨ φ

/-- For a `C¹` function `f ∈ L¹(E, F) ∩ L²(E, F)` with `𝓕 f ∈ L¹(E, F)`, the `L²` Riesz transform
agrees almost everywhere with the desingularized Riesz singular integral. -/
theorem ae_rieszTransform_eq_rieszDesingularizedIntegral (v : E) {f : E → F}
    (hf_diff : ContDiff ℝ 1 f) (hf_int : Integrable f volume) (hf_l2 : MemLp f 2 volume)
    (hFf : Integrable (𝓕 f) volume) :
    ∀ᵐ x : E ∂volume, TauCeti.rieszTransform F v (hf_l2.toLp f) x =
      rieszDesingularizedIntegral v f x := by
  filter_upwards [ae_rieszTransform_eq_fourierInv v hf_int hf_l2 hFf] with x hx
  rw [hx, rieszDesingularizedIntegral_eq_fourierInv v hf_diff hf_int hf_l2 hFf x]

end L2Bridge

end MeasureTheory
