module

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Smoothness Bootstrapping, Iterates, Spectral Excess, and Complexification for `volterraL2CLM`

Building on `PaperLib.Analysis.IntegralEquation.ClassicalVolterra` for the canonical classical
Volterra operator `MeasureTheory.volterraL2CLM` on $L^2([0, 1], dx; \mathbb{K})$ (`[RCLike 𝕜]`),
this module develops:

1. **Continuous-function density and pointwise primitive bootstrapping**: density of bounded
   continuous functions in `Lp 𝕜 2 unitIccMeasure`, the pointwise forward and backward primitive
   maps `MeasureTheory.l2VolterraFun` and `MeasureTheory.l2VolterraAdjFun` with Fundamental Theorem
   of Calculus derivatives and $C^n \to C^{n+1}$ smoothness bootstrapping on $[0, 1]$, agreement
   with `volterraL2CLM 𝕜` and `(volterraL2CLM 𝕜).adjoint` on continuous functions, and the pointwise
   interval-integral formula $(V^{n + 1} u)(x) = \int_0^x \frac{(x - t)^n}{n!}\,u(t)\,dt$.
2. **Polynomial norm lower bounds and shifted positive spectral excess**: spectral lower bound
   $\|p(V)\| \ge 1$ whenever $p(0) = 1$, and the exact norm characterization of compact
   perturbations $A = K + c I \ge 0$ on infinite-dimensional Hilbert spaces via the greatest
   positive spectral excess $\delta > 0$ above $c$.
3. **Hilbert-space complexification bridge**: the unitary $\mathbb{C}$-linear identification
   `MeasureTheory.lpUnitIccComplexifyEquiv` intertwining `(volterraL2CLM ℝ).complexifyL2` with
   `volterraL2CLM ℂ` and preserving operator norms of real polynomials.

## Main declarations

- `MeasureTheory.memLp_unitIcc_of_continuousOn`, `MeasureTheory.volterraL2CLM_ne_zero`,
  `MeasureTheory.denseRange_boundedContinuousFunction_toLp_unitIcc`,
  `MeasureTheory.exists_boundedContinuousFunction_toLp_norm_sub_lt`.
- `MeasureTheory.l2VolterraFun`, `MeasureTheory.l2VolterraAdjFun`,
  `MeasureTheory.hasDerivWithinAt_l2VolterraFun`, `MeasureTheory.hasDerivWithinAt_l2VolterraAdjFun`,
  `MeasureTheory.contDiffOn_succ_l2VolterraFun`, `MeasureTheory.contDiffOn_succ_l2VolterraAdjFun`,
  `MeasureTheory.volterraL2CLM_toLp_eq`, `MeasureTheory.adjoint_volterraL2CLM_toLp_eq`,
  `MeasureTheory.volterraL2CLM_pow_succ_apply_ae_eq_intervalIntegral`,
  `MeasureTheory.volterraL2CLM_sq_apply_ae_eq_intervalIntegral`.
- `MeasureTheory.one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one`,
  `ContinuousLinearMap.opNorm_eq_of_isCompactOperator_sub_smul_one`.
- `MeasureTheory.lpUnitIccComplexifyEquiv`, `MeasureTheory.volterraL2CLM_complexify_conj`,
  `MeasureTheory.norm_aeval_map_volterraL2CLM`,
  `MeasureTheory.one_le_norm_aeval_volterraL2CLM_real_of_eval_zero_eq_one`.

## References

* Thomas Ransford, Nathan Walsh, *Norms of polynomials of the Volterra operator*,
  arXiv:2206.09947 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology ContDiff

namespace MeasureTheory

private theorem integrableOn_unitIcc_of_lp {𝕜 : Type*} [RCLike 𝕜]
    (u : Lp 𝕜 2 unitIccMeasure) : IntegrableOn (u : ℝ → 𝕜) (Set.Icc 0 1) volume :=
  (Lp.memLp u).integrable one_le_two

private theorem ae_restrict_uIoc_of_ae_unitIcc {α : Type*} {f g : ℝ → α}
    (h : f =ᵐ[unitIccMeasure] g) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = g t := by
  have hsub : Set.uIoc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)
  have hres : f =ᵐ[volume.restrict (Set.uIoc a b)] g :=
    ae_restrict_of_ae_restrict_of_subset hsub h
  exact (ae_restrict_iff' measurableSet_uIoc).1 hres

/-- Any function continuous on $[0, 1]$ belongs to $L^2([0, 1], dx; \mathbb{K})$. -/
theorem memLp_unitIcc_of_continuousOn {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContinuousOn f (Set.Icc 0 1)) : MemLp f 2 unitIccMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (hC x hx).trans (le_max_left C 0)

/-! ### 1. Nonzero property and continuous-function density on $L^2([0, 1])$ -/

section DensityAndNonzero

/-- The classical Volterra operator on $L^2([0, 1])$ is nonzero. -/
theorem volterraL2CLM_ne_zero (𝕜 : Type*) [RCLike 𝕜] : volterraL2CLM 𝕜 ≠ 0 := by
  intro h0
  have hn : ‖volterraL2CLM 𝕜‖ = 0 := by rw [h0, norm_zero]
  rw [norm_volterraL2CLM 𝕜] at hn
  exact (div_pos two_pos Real.pi_pos).ne' hn

/-- Bounded continuous functions on $\mathbb{R}$ are dense in $L^2([0, 1], dx; \mathbb{K})$. -/
theorem denseRange_boundedContinuousFunction_toLp_unitIcc (𝕜 : Type*) [RCLike 𝕜] :
    DenseRange (BoundedContinuousFunction.toLp 2 unitIccMeasure 𝕜 :
      BoundedContinuousFunction ℝ 𝕜 →L[𝕜] Lp 𝕜 2 unitIccMeasure) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : unitIccMeasure.WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact BoundedContinuousFunction.toLp_denseRange 𝕜 unitIccMeasure 𝕜 ENNReal.ofNat_ne_top

/-- Approximation of arbitrary $u \in L^2([0, 1])$ by bounded continuous functions. -/
theorem exists_boundedContinuousFunction_toLp_norm_sub_lt (𝕜 : Type*) [RCLike 𝕜]
    (u : Lp 𝕜 2 unitIccMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : BoundedContinuousFunction ℝ 𝕜,
      ‖BoundedContinuousFunction.toLp 2 unitIccMeasure 𝕜 f - u‖ < ε := by
  have hmem : u ∈ closure (Set.range (BoundedContinuousFunction.toLp 2 unitIccMeasure 𝕜 :
      BoundedContinuousFunction ℝ 𝕜 →L[𝕜] Lp 𝕜 2 unitIccMeasure)) :=
    (denseRange_boundedContinuousFunction_toLp_unitIcc 𝕜).closure_range ▸ Set.mem_univ u
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 hmem ε hε
  exact ⟨f, by simpa only [dist_eq_norm, norm_sub_rev] using hf⟩

end DensityAndNonzero

/-! ### 2. Pointwise Volterra operators, FTC, smoothness bootstrapping, and iterates -/

section PointwiseVolterra

section PointwiseDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Volterra integral function $(V f)(x) = \int_0^x f(t)\,dt$. -/
@[expose] def l2VolterraFun (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..x, f t

/-- Defining formula for `MeasureTheory.l2VolterraFun`. -/
theorem l2VolterraFun_def (f : ℝ → E) :
    l2VolterraFun f = fun x ↦ ∫ t in (0 : ℝ)..x, f t := rfl

theorem l2VolterraFun_apply (f : ℝ → E) (x : ℝ) :
    l2VolterraFun f x = ∫ t in (0 : ℝ)..x, f t := rfl

@[simp, grind =]
theorem l2VolterraFun_zero (f : ℝ → E) : l2VolterraFun f 0 = 0 := by
  simp [l2VolterraFun_def]

/-- Pointwise adjoint Volterra integral function $(V^* f)(x) = \int_x^1 f(t)\,dt$. -/
@[expose] def l2VolterraAdjFun (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in x..(1 : ℝ), f t

/-- Defining formula for `MeasureTheory.l2VolterraAdjFun`. -/
theorem l2VolterraAdjFun_def (f : ℝ → E) :
    l2VolterraAdjFun f = fun x ↦ ∫ t in x..(1 : ℝ), f t := rfl

theorem l2VolterraAdjFun_apply (f : ℝ → E) (x : ℝ) :
    l2VolterraAdjFun f x = ∫ t in x..(1 : ℝ), f t := rfl

@[simp, grind =]
theorem l2VolterraAdjFun_one (f : ℝ → E) : l2VolterraAdjFun f 1 = 0 := by
  simp [l2VolterraAdjFun_def]

/-- Continuity of `l2VolterraFun f` on $[0, 1]$ whenever $f$ is integrable on $[0, 1]$. -/
theorem continuousOn_l2VolterraFun_of_integrableOn {f : ℝ → E}
    (hf : IntegrableOn f (Set.Icc 0 1) volume) :
    ContinuousOn (l2VolterraFun f) (Set.Icc 0 1) := by
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval hf

/-- Continuity of `l2VolterraAdjFun f` on $[0, 1]$ whenever $f$ is integrable on $[0, 1]$. -/
theorem continuousOn_l2VolterraAdjFun_of_integrableOn {f : ℝ → E}
    (hf : IntegrableOn f (Set.Icc 0 1) volume) :
    ContinuousOn (l2VolterraAdjFun f) (Set.Icc 0 1) := by
  rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval_left hf

/-- Continuity of `l2VolterraFun f` on $[0, 1]$ when `ContinuousOn f (Set.Icc 0 1)`. -/
theorem continuousOn_l2VolterraFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (l2VolterraFun f) (Set.Icc 0 1) :=
  continuousOn_l2VolterraFun_of_integrableOn hf.integrableOn_Icc

/-- Continuity of `l2VolterraAdjFun f` on $[0, 1]$ when `ContinuousOn f (Set.Icc 0 1)`. -/
theorem continuousOn_l2VolterraAdjFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (l2VolterraAdjFun f) (Set.Icc 0 1) :=
  continuousOn_l2VolterraAdjFun_of_integrableOn hf.integrableOn_Icc

section PointwiseDeriv

variable [CompleteSpace E]

/-- Fundamental theorem of calculus on $[0, 1]$ for `l2VolterraFun`. -/
theorem hasDerivWithinAt_l2VolterraFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (l2VolterraFun f) (f x) (Set.Icc 0 1) x := by
  have : Fact (x ∈ Set.Icc (0 : ℝ) 1) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hf.continuousWithinAt hx)

/-- Fundamental theorem of calculus on $[0, 1]$ for `l2VolterraAdjFun`. -/
theorem hasDerivWithinAt_l2VolterraAdjFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (l2VolterraAdjFun f) (-f x) (Set.Icc 0 1) x := by
  have : Fact (x ∈ Set.Icc (0 : ℝ) 1) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_left
    ((hf.mono (Set.Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hf.continuousWithinAt hx)

/-- Interior differentiability on $(0, 1)$ for `l2VolterraFun`. -/
theorem hasDerivAt_l2VolterraFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (l2VolterraFun f) (f x) x :=
  (hasDerivWithinAt_l2VolterraFun hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Interior differentiability on $(0, 1)$ for `l2VolterraAdjFun`. -/
theorem hasDerivAt_l2VolterraAdjFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (l2VolterraAdjFun f) (-f x) x :=
  (hasDerivWithinAt_l2VolterraAdjFun hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Derivative within $[0, 1]$ of `l2VolterraFun f`. -/
theorem derivWithin_l2VolterraFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (l2VolterraFun f) (Set.Icc 0 1) x = f x :=
  (hasDerivWithinAt_l2VolterraFun hf hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Derivative within $[0, 1]$ of `l2VolterraAdjFun f`. -/
theorem derivWithin_l2VolterraAdjFun {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (l2VolterraAdjFun f) (Set.Icc 0 1) x = -f x :=
  (hasDerivWithinAt_l2VolterraAdjFun hf hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Smoothness bootstrapping on $[0, 1]$: if $f$ is $C^n$ on $[0, 1]$ ($n \in \mathbb{N} \cup
\{\infty\}$), then `l2VolterraFun f` is $C^{n + 1}$ on $[0, 1]$. -/
theorem contDiffOn_succ_l2VolterraFun {n : ℕ∞} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (l2VolterraFun f) (Set.Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_derivWithin hud]
  refine ⟨fun x hx ↦ (hasDerivWithinAt_l2VolterraFun hf.continuousOn hx).differentiableWithinAt,
    fun h ↦ False.elim (WithTop.coe_ne_top h), ?_⟩
  exact hf.congr fun x hx ↦ derivWithin_l2VolterraFun hf.continuousOn hx

/-- Smoothness bootstrapping on $[0, 1]$: if $f$ is $C^n$ on $[0, 1]$ ($n \in \mathbb{N} \cup
\{\infty\}$), then `l2VolterraAdjFun f` is $C^{n + 1}$ on $[0, 1]$. -/
theorem contDiffOn_succ_l2VolterraAdjFun {n : ℕ∞} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Set.Icc 0 1)) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (l2VolterraAdjFun f) (Set.Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_derivWithin hud]
  refine ⟨fun x hx ↦
      (hasDerivWithinAt_l2VolterraAdjFun hf.continuousOn hx).differentiableWithinAt,
    fun h ↦ False.elim (WithTop.coe_ne_top h), ?_⟩
  exact hf.neg.congr fun x hx ↦ derivWithin_l2VolterraAdjFun hf.continuousOn hx

end PointwiseDeriv

end PointwiseDefs

section PointwiseLpAgreement

/-- Continuity of `l2VolterraFun u` on $[0, 1]$ for any $u \in L^2([0, 1])$. -/
theorem continuousOn_l2VolterraFun_lp {𝕜 : Type*} [RCLike 𝕜] (u : Lp 𝕜 2 unitIccMeasure) :
    ContinuousOn (l2VolterraFun (u : ℝ → 𝕜)) (Set.Icc 0 1) :=
  continuousOn_l2VolterraFun_of_integrableOn (integrableOn_unitIcc_of_lp u)

/-- Continuity of `l2VolterraAdjFun u` on $[0, 1]$ for any $u \in L^2([0, 1])$. -/
theorem continuousOn_l2VolterraAdjFun_lp {𝕜 : Type*} [RCLike 𝕜] (u : Lp 𝕜 2 unitIccMeasure) :
    ContinuousOn (l2VolterraAdjFun (u : ℝ → 𝕜)) (Set.Icc 0 1) :=
  continuousOn_l2VolterraAdjFun_of_integrableOn (integrableOn_unitIcc_of_lp u)

/-- Agreement between `volterraL2CLM 𝕜` and `l2VolterraFun` on `toLp` of continuous functions on
$[0, 1]$. -/
theorem volterraL2CLM_toLp_eq {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    volterraL2CLM 𝕜 ((memLp_unitIcc_of_continuousOn hf).toLp f) =
      (memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraFun hf)).toLp
        (l2VolterraFun f) := by
  refine Lp.ext ?_
  have hmem := memLp_unitIcc_of_continuousOn hf
  have hV := memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraFun hf)
  filter_upwards [coeFn_volterraL2CLM (hmem.toLp f),
    hV.coeFn_toLp, ae_restrict_mem (μ := volume) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    with x hx1 hx2 hx_icc
  rw [hx1, hx2, l2VolterraFun_apply]
  exact intervalIntegral.integral_congr_ae
    (ae_restrict_uIoc_of_ae_unitIcc hmem.coeFn_toLp ⟨le_rfl, zero_le_one⟩ hx_icc)

/-- Agreement between `(volterraL2CLM 𝕜).adjoint` and `l2VolterraAdjFun` on `toLp` of continuous
functions on $[0, 1]$. -/
theorem adjoint_volterraL2CLM_toLp_eq {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    (volterraL2CLM 𝕜).adjoint ((memLp_unitIcc_of_continuousOn hf).toLp f) =
      (memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraAdjFun hf)).toLp
        (l2VolterraAdjFun f) := by
  refine Lp.ext ?_
  have hmem := memLp_unitIcc_of_continuousOn hf
  have hV := memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraAdjFun hf)
  filter_upwards [coeFn_adjoint_volterraL2CLM (hmem.toLp f),
    hV.coeFn_toLp, ae_restrict_mem (μ := volume) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    with x hx1 hx2 hx_icc
  rw [hx1, hx2, l2VolterraAdjFun_apply]
  exact intervalIntegral.integral_congr_ae
    (ae_restrict_uIoc_of_ae_unitIcc hmem.coeFn_toLp hx_icc ⟨zero_le_one, le_rfl⟩)

private theorem integral_sub_pow_div_factorial (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    {t x : ℝ} :
    ∫ s in t..x, (((s - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) =
      (((x - t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : 𝕜) := by
  have hint : ∫ s in t..x, (s - t) ^ n / (n.factorial : ℝ) =
      (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun y ↦ y ^ n) t, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add_one]
  have hf : Continuous fun s : ℝ ↦ (s - t) ^ n / (n.factorial : ℝ) := by fun_prop
  have hint' := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).intervalIntegral_comp_comm
    (hf.intervalIntegrable t x (μ := volume))
  simp only [RCLike.ofRealCLM_apply] at hint'
  rw [hint', hint]

private theorem volterra_iter_fubini_step {𝕜 : Type*} [RCLike 𝕜] (n : ℕ)
    {u : ℝ → 𝕜} (hu : IntegrableOn u (Set.Icc 0 1) volume)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s,
      (((s - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) * u t =
      ∫ t in (0 : ℝ)..x, (((x - t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : 𝕜) * u t := by
  let μx : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) x)
  have hfin : IsFiniteMeasure μx := Real.isFiniteMeasure_restrict_Ioc 0 x
  let K : ℝ × ℝ → 𝕜 := fun p ↦
    if p.2 ≤ p.1 then (((p.1 - p.2 : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) else 0
  let F : ℝ × ℝ → 𝕜 := fun p ↦ K p * u p.2
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact RCLike.continuous_ofReal.measurable.comp
      (((measurable_fst.sub measurable_snd).pow_const n).div_const _)
  have hu_int : Integrable u μx := hu.mono_set (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc le_rfl hx.2))
  have hF_int : Integrable F (μx.prod μx) := by
    have hFu : Integrable (fun p : ℝ × ℝ ↦ u p.2) (μx.prod μx) := hu_int.comp_snd μx
    have hmeas : AEStronglyMeasurable F (μx.prod μx) :=
      hK_meas.aestronglyMeasurable.mul hFu.aestronglyMeasurable
    have hfst : ∀ᵐ p ∂(μx.prod μx), p.1 ∈ Set.Ioc (0 : ℝ) x :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hsnd : ∀ᵐ p ∂(μx.prod μx), p.2 ∈ Set.Ioc (0 : ℝ) x :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    refine (hFu.norm.const_mul ((max 1 x) ^ n / (n.factorial : ℝ))).mono' hmeas ?_
    filter_upwards [hfst, hsnd] with p hp1 hp2
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hle : p.2 ≤ p.1
    · simp only [K, hle, ↓reduceIte, RCLike.norm_ofReal, abs_div,
        abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos n) : (0 : ℝ) < _)]
      gcongr
      rw [abs_pow, abs_of_nonneg (sub_nonneg.2 hle)]
      exact pow_le_pow_left₀ (sub_nonneg.2 hle)
        ((sub_le_self p.1 hp2.1.le).trans (hp1.2.trans (le_max_right 1 x))) n
    · simp only [K, hle, ↓reduceIte, norm_zero]
      positivity
  have hswap := integral_integral_swap (f := fun s t ↦ F (s, t)) hF_int
  have hlhs : ∫ s, ∫ t, F (s, t) ∂μx ∂μx =
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s,
        (((s - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) * u t := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsub : ∫ t, F (s, t) ∂μx =
        ∫ t, Set.indicator (Set.Iic s)
          (fun t ↦ (((s - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) * u t) t ∂μx := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases hts : t ≤ s <;> simp [F, K, hts]
    rw [hsub, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic s ∩ Set.Ioc (0 : ℝ) x = Set.Ioc 0 s := by
      ext t; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hinter, intervalIntegral.integral_of_le hs.1.le]
  have hrhs : ∫ t, ∫ s, F (s, t) ∂μx ∂μx =
      ∫ t in (0 : ℝ)..x, (((x - t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : 𝕜) * u t := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsub : ∫ s, F (s, t) ∂μx =
        (∫ s, Set.indicator (Set.Ici t)
          (fun s ↦ (((s - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜)) s ∂μx) * u t := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hts : t ≤ s <;> simp [F, K, hts]
    rw [hsub, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hinter : Set.Ici t ∩ Set.Ioc (0 : ℝ) x = Set.Icc t x := by
      ext s; exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans_le h1, h2⟩⟩
    rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      integral_sub_pow_div_factorial]
  rw [← hlhs, hswap, hrhs]

/-- Iterated action of `volterraL2CLM 𝕜` on any $u \in L^2([0, 1])$:
$(V^{n + 1} u)(x) = \int_0^x \frac{(x - t)^n}{n!}\,u(t)\,dt$ a.e. on $[0, 1]$. -/
theorem volterraL2CLM_pow_succ_apply_ae_eq_intervalIntegral (𝕜 : Type*) [RCLike 𝕜] :
    ∀ (n : ℕ) (u : Lp 𝕜 2 unitIccMeasure),
      ((volterraL2CLM 𝕜 ^ (n + 1)) u : ℝ → 𝕜) =ᵐ[unitIccMeasure]
        fun x ↦ ∫ t in (0 : ℝ)..x, (((x - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) * u t
  | 0, u => by
      simpa only [zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        RCLike.ofReal_one, one_mul] using coeFn_volterraL2CLM u
  | n + 1, u => by
      have ih := volterraL2CLM_pow_succ_apply_ae_eq_intervalIntegral 𝕜 n u
      have hpow : (volterraL2CLM 𝕜 ^ (n + 2)) u =
          volterraL2CLM 𝕜 ((volterraL2CLM 𝕜 ^ (n + 1)) u) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hpow]
      filter_upwards [coeFn_volterraL2CLM ((volterraL2CLM 𝕜 ^ (n + 1)) u),
        ae_restrict_mem (μ := volume) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
        with x hx_step hx_icc
      rw [hx_step]
      have hcongr : ∫ s in (0 : ℝ)..x, ((volterraL2CLM 𝕜 ^ (n + 1)) u) s =
          ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..s,
            (((s - t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) * u t :=
        intervalIntegral.integral_congr_ae
          (ae_restrict_uIoc_of_ae_unitIcc ih ⟨le_rfl, zero_le_one⟩ hx_icc)
      rw [hcongr]
      exact volterra_iter_fubini_step n (integrableOn_unitIcc_of_lp u) hx_icc

/-- Square of the Volterra operator on $L^2([0, 1])$:
$(V^2 u)(x) = \int_0^x (x - t)\,u(t)\,dt$ a.e. on $[0, 1]$. -/
theorem volterraL2CLM_sq_apply_ae_eq_intervalIntegral (𝕜 : Type*) [RCLike 𝕜]
    (u : Lp 𝕜 2 unitIccMeasure) :
    ((volterraL2CLM 𝕜 ^ 2) u : ℝ → 𝕜) =ᵐ[unitIccMeasure]
      fun x ↦ ∫ t in (0 : ℝ)..x, ((x - t : ℝ) : 𝕜) * u t := by
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
    volterraL2CLM_pow_succ_apply_ae_eq_intervalIntegral 𝕜 1 u

/-- For any complex polynomial $p$ with $p(0) = 1$, $\|p(V)\| \ge 1$ on
$L^2([0, 1]; \mathbb{C})$. -/
theorem one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one (p : Polynomial ℂ)
    (hp : p.eval 0 = 1) :
    1 ≤ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ := by
  have hnt_op : Nontrivial (Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :=
    ⟨⟨volterraL2CLM ℂ, 0, volterraL2CLM_ne_zero ℂ⟩⟩
  have hnt_lp : Nontrivial (Lp ℂ 2 unitIccMeasure) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact volterraL2CLM_ne_zero ℂ (Subsingleton.elim _ _)
  have hmem : (1 : ℂ) ∈ spectrum ℂ (Polynomial.aeval (volterraL2CLM ℂ) p) := by
    rw [spectrum.map_polynomial_aeval, spectrum_volterraL2CLM ℂ, Set.image_singleton, hp]
    exact Set.mem_singleton 1
  simpa only [norm_one] using spectrum.norm_le_norm_of_mem hmem

end PointwiseLpAgreement

end PointwiseVolterra

end MeasureTheory

/-! ### 3. Compactly shifted self-adjoint operators and complexification bridge -/

namespace ContinuousLinearMap

/-- **Exact operator norm of a compactly shifted positive self-adjoint operator on an
infinite-dimensional Hilbert space**: if $\dim H = \infty$, $A = K + c I$ with $K$ compact,
$c \ge 0$, $A = A^*$, and $\mathrm{Re}\langle x, A x \rangle \ge 0$, then $c \le \|A\|$,
$c < \|A\|$ holds if and only if $A$ has an eigenvalue strictly above $c$, and $\|A\| = c + \delta$
whenever $\delta$ is the largest positive spectral excess above $c$ (or $\|A\| = c$ if no such
eigenvalue exists). -/
theorem opNorm_eq_of_isCompactOperator_sub_smul_one {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) {A K : H →L[𝕜] H} {c : ℝ} (hc : 0 ≤ c)
    (hAsa : IsSelfAdjoint A) (hAnn : ∀ x, 0 ≤ RCLike.re ⟪x, A x⟫_𝕜)
    (hKc : IsCompactOperator K) (hAK : A = K + (c : 𝕜) • (1 : H →L[𝕜] H)) :
    c ≤ ‖A‖ ∧
      (c < ‖A‖ ↔ ∃ δ : ℝ, 0 < δ ∧
        Module.End.eigenspace (A : Module.End 𝕜 H) ((c + δ : ℝ) : 𝕜) ≠ ⊥) ∧
      ({δ : ℝ | 0 < δ ∧
        Module.End.eigenspace (A : Module.End 𝕜 H) ((c + δ : ℝ) : 𝕜) ≠ ⊥}.Nonempty →
        IsGreatest {δ : ℝ | 0 < δ ∧
          Module.End.eigenspace (A : Module.End 𝕜 H) ((c + δ : ℝ) : 𝕜) ≠ ⊥} (‖A‖ - c)) ∧
      ((¬ ∃ δ : ℝ, 0 < δ ∧
        Module.End.eigenspace (A : Module.End 𝕜 H) ((c + δ : ℝ) : 𝕜) ≠ ⊥) → ‖A‖ = c) := by
  have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 fun _ ↦ hH inferInstance
  have hc_le : c ≤ ‖A‖ := by
    rcases hc.eq_or_lt with rfl | hc_pos
    · exact norm_nonneg A
    · by_contra! hlt
      have hnorm : ‖(c⁻¹ : 𝕜) • A‖ < 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos, inv_mul_lt_one₀ hc_pos]
        exact hlt
      let u := Units.oneSub ((c⁻¹ : 𝕜) • A) hnorm
      have hu_eq : (u : H →L[𝕜] H) = -(c⁻¹ : 𝕜) • K := by
        change 1 - (c⁻¹ : 𝕜) • A = -(c⁻¹ : 𝕜) • K
        rw [hAK, smul_add, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hc_pos.ne', RCLike.ofReal_one, one_smul]
        module
      have hid_eq :
          (1 : H →L[𝕜] H) = (-(c⁻¹ : 𝕜) • K).comp ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by
        calc (1 : H →L[𝕜] H) = ((u * u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by simp
          _ = (u : H →L[𝕜] H).comp ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := rfl
          _ = (-(c⁻¹ : 𝕜) • K).comp ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by rw [hu_eq]
      have hid_comp : IsCompactOperator (id : H → H) := by
        change IsCompactOperator (1 : H →L[𝕜] H)
        rw [hid_eq]
        exact (hKc.smul (-(c⁻¹ : 𝕜))).comp_clm ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
      exact hH (FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hid_comp)
  have hle_of_eig : ∀ {δ : ℝ}, 0 < δ →
      Module.End.eigenspace (A : Module.End 𝕜 H) ((c + δ : ℝ) : 𝕜) ≠ ⊥ → c + δ ≤ ‖A‖ := by
    intro δ hδ hne
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hAv : A v = ((c + δ : ℝ) : 𝕜) • v := Module.End.mem_eigenspace_iff.1 hv_mem
    have hle : (c + δ) * ‖v‖ ≤ ‖A‖ * ‖v‖ := by
      calc (c + δ) * ‖v‖ = ‖((c + δ : ℝ) : 𝕜) • v‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by linarith)]
        _ = ‖A v‖ := by rw [hAv]
        _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hv_ne)
  have hmem_of_lt : c < ‖A‖ →
      Module.End.eigenspace (A : Module.End 𝕜 H) (‖A‖ : 𝕜) ≠ ⊥ := by
    intro hlt
    have heig_of_spec : ∀ {μ : ℝ}, μ ≠ c → (μ : 𝕜) ∈ spectrum 𝕜 A →
        Module.End.eigenspace (A : Module.End 𝕜 H) (μ : 𝕜) ≠ ⊥ := by
      intro μ hμc hμ_spec
      have hsub_spec : ((μ - c : ℝ) : 𝕜) ∈ spectrum 𝕜 K := by
        rw [spectrum.mem_iff] at hμ_spec ⊢
        have heq : algebraMap 𝕜 (H →L[𝕜] H) ((μ - c : ℝ) : 𝕜) - K =
            algebraMap 𝕜 (H →L[𝕜] H) (μ : 𝕜) - A := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hAK,
            RCLike.ofReal_sub, sub_smul]
          module
        simpa only [heq] using hμ_spec
      have hne0 : ((μ - c : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (sub_ne_zero.2 hμc)
      have hK_eig := (hKc.hasEigenvalue_iff_mem_spectrum hne0).2 hsub_spec
      obtain ⟨v, hv_mem, hv_ne⟩ := hK_eig.exists_hasEigenvector
      have hKv : K v = ((μ - c : ℝ) : 𝕜) • v := Module.End.mem_eigenspace_iff.1 hv_mem
      have hAv : A v = (μ : 𝕜) • v := by
        rw [hAK, add_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, hKv,
          RCLike.ofReal_sub]
        module
      intro hbot
      have hv_in : v ∈ Module.End.eigenspace (A : Module.End 𝕜 H) (μ : 𝕜) :=
        Module.End.mem_eigenspace_iff.2 hAv
      rw [hbot, Submodule.mem_bot] at hv_in
      exact hv_ne hv_in
    have hnorm_or_neg : (‖A‖ : 𝕜) ∈ spectrum 𝕜 A ∨ (-‖A‖ : 𝕜) ∈ spectrum 𝕜 A := by
      by_contra! h
      obtain ⟨ε, hε0, hε⟩ := A.abs_rayleighQuotient_le_of_norm_mem_resolventSet
        (Set.notMem_compl_iff.1 h.1) (Set.notMem_compl_iff.1 h.2)
      have hsup : ‖A‖ ≤ ‖A‖ - ε := by
        rw [A.norm_eq_iSup_rayleighQuotient hAsa.isSymmetric] at hε ⊢
        exact ciSup_le hε
      linarith
    rcases hnorm_or_neg with hpos | hneg
    · exact heig_of_spec hlt.ne' hpos
    · exfalso
      have hne_c : -‖A‖ ≠ c := by linarith
      have hneg_eig : Module.End.eigenspace (A : Module.End 𝕜 H) ((-‖A‖ : ℝ) : 𝕜) ≠ ⊥ :=
        heig_of_spec hne_c (by simpa using hneg)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneg_eig
      have hAv : A v = ((-‖A‖ : ℝ) : 𝕜) • v := Module.End.mem_eigenspace_iff.1 hv_mem
      have h0 : 0 ≤ RCLike.re ⟪v, A v⟫_𝕜 := hAnn v
      rw [hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_mul, RCLike.ofReal_re] at h0
      have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_iff.2 (norm_ne_zero_iff.2 hv_ne)
      have : 0 ≤ -‖A‖ := nonneg_of_mul_nonneg_left h0 hv_sq
      linarith
  have hiff : c < ‖A‖ ↔ ∃ δ : ℝ, 0 < δ ∧
      Module.End.eigenspace (A : Module.End 𝕜 H) ((c + δ : ℝ) : 𝕜) ≠ ⊥ := by
    refine ⟨fun hlt ↦ ⟨‖A‖ - c, sub_pos.2 hlt, ?_⟩, ?_⟩
    · simpa only [add_sub_cancel] using hmem_of_lt hlt
    · rintro ⟨δ, hδ, hne⟩
      linarith [hle_of_eig hδ hne]
  refine ⟨hc_le, hiff, fun hne ↦ ?_, fun hempty ↦ ?_⟩
  · have hlt : c < ‖A‖ := hiff.2 hne
    refine ⟨⟨sub_pos.2 hlt, by simpa only [add_sub_cancel] using hmem_of_lt hlt⟩, ?_⟩
    rintro δ ⟨hδ, hδ_ne⟩
    linarith [hle_of_eig hδ hδ_ne]
  · exact le_antisymm (not_lt.1 (hiff.not.2 hempty)) hc_le

end ContinuousLinearMap

namespace MeasureTheory

open TauCeti WithLp

section ComplexificationBridge

private theorem coeFn_ofRealLp (x : Lp ℝ 2 unitIccMeasure) :
    (Complex.ofRealCLM.compLpL 2 unitIccMeasure x : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun t ↦ (x t : ℂ) := by
  simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.coeFn_compLpL x

private theorem coeFn_reLp (w : Lp ℂ 2 unitIccMeasure) :
    (Complex.reCLM.compLpL 2 unitIccMeasure w : ℝ → ℝ) =ᵐ[unitIccMeasure] fun t ↦ (w t).re := by
  simpa only [Complex.reCLM_apply] using Complex.reCLM.coeFn_compLpL w

private theorem coeFn_imLp (w : Lp ℂ 2 unitIccMeasure) :
    (Complex.imCLM.compLpL 2 unitIccMeasure w : ℝ → ℝ) =ᵐ[unitIccMeasure] fun t ↦ (w t).im := by
  simpa only [Complex.imCLM_apply] using Complex.imCLM.coeFn_compLpL w

private theorem inner_ofRealLp_I_smul_ofRealLp (x y : Lp ℝ 2 unitIccMeasure) :
    (⟪Complex.ofRealCLM.compLpL 2 unitIccMeasure x,
        Complex.I • Complex.ofRealCLM.compLpL 2 unitIccMeasure y⟫_ℂ).re = 0 := by
  let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
  have hinner : ⟪ofR x, Complex.I • ofR y⟫_ℂ = Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    calc ∫ t, ⟪ofR x t, (Complex.I • ofR y) t⟫_ℂ ∂unitIccMeasure
        = ∫ t, Complex.I * ((x t * y t : ℝ) : ℂ) ∂unitIccMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul Complex.I (ofR y),
              coeFn_ofRealLp x, coeFn_ofRealLp y] with t hsmul hx hy
            rw [hsmul, Pi.smul_apply, hx, hy, RCLike.inner_apply, smul_eq_mul,
              Complex.conj_ofReal]
            push_cast; ring
      _ = Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) := by
            rw [integral_const_mul, L2.inner_def]
            have hcomm : Complex.ofRealCLM (∫ t, ⟪x t, y t⟫_ℝ ∂unitIccMeasure) =
                ∫ t, Complex.ofRealCLM ⟪x t, y t⟫_ℝ ∂unitIccMeasure :=
              (Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) x y)).symm
            have hreal : ((∫ t, ⟪x t, y t⟫_ℝ ∂unitIccMeasure : ℝ) : ℂ) =
                ∫ t, ((x t * y t : ℝ) : ℂ) ∂unitIccMeasure := by
              calc ((∫ t, ⟪x t, y t⟫_ℝ ∂unitIccMeasure : ℝ) : ℂ)
                  = ∫ t, ((⟪x t, y t⟫_ℝ : ℝ) : ℂ) ∂unitIccMeasure := by
                      simpa only [Complex.ofRealCLM_apply] using hcomm
                _ = ∫ t, ((x t * y t : ℝ) : ℂ) ∂unitIccMeasure := by
                      refine integral_congr_ae (.of_forall fun t ↦ ?_)
                      dsimp only; rw [Real.inner_apply]
            rw [hreal]
  rw [hinner, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem norm_ofRealLp (x : Lp ℝ 2 unitIccMeasure) :
    ‖Complex.ofRealCLM.compLpL 2 unitIccMeasure x‖ = ‖x‖ := by
  let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def, L2.inner_def]
  have hre : RCLike.re (∫ t, ⟪ofR x t, ofR x t⟫_ℂ ∂unitIccMeasure) =
      ∫ t, (⟪ofR x t, ofR x t⟫_ℂ).re ∂unitIccMeasure := by
    change (∫ t, ⟪ofR x t, ofR x t⟫_ℂ ∂unitIccMeasure).re =
      ∫ t, (⟪ofR x t, ofR x t⟫_ℂ).re ∂unitIccMeasure
    simpa only [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (ofR x) (ofR x))).symm
  rw [hre]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealLp x] with t hx
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    Real.inner_apply]

/-- Isometric $\mathbb{C}$-linear identification
`WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure)) ≃ₗᵢ[ℂ] Lp ℂ 2 unitIccMeasure`. -/
@[expose] def lpUnitIccComplexifyEquiv :
    WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure)) ≃ₗᵢ[ℂ] Lp ℂ 2 unitIccMeasure where
  toFun z :=
    Complex.ofRealCLM.compLpL 2 unitIccMeasure z.ofLp.re +
      Complex.I • Complex.ofRealCLM.compLpL 2 unitIccMeasure z.ofLp.im
  invFun w :=
    toLp 2 ⟨Complex.reCLM.compLpL 2 unitIccMeasure w,
      Complex.imCLM.compLpL 2 unitIccMeasure w⟩
  map_add' z₁ z₂ := by
    simp only [ofLp_add, Complexification.add_re, Complexification.add_im, map_add, smul_add]
    abel
  map_smul' c z := by
    let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
    ext1
    filter_upwards [Lp.coeFn_add (ofR (c • z).ofLp.re) (Complex.I • ofR (c • z).ofLp.im),
      Lp.coeFn_smul c (ofR z.ofLp.re + Complex.I • ofR z.ofLp.im),
      Lp.coeFn_add (ofR z.ofLp.re) (Complex.I • ofR z.ofLp.im),
      Lp.coeFn_smul Complex.I (ofR (c • z).ofLp.im),
      Lp.coeFn_smul Complex.I (ofR z.ofLp.im),
      coeFn_ofRealLp (c • z).ofLp.re, coeFn_ofRealLp (c • z).ofLp.im,
      coeFn_ofRealLp z.ofLp.re, coeFn_ofRealLp z.ofLp.im,
      Lp.coeFn_sub (c.re • z.ofLp.re) (c.im • z.ofLp.im),
      Lp.coeFn_add (c.im • z.ofLp.re) (c.re • z.ofLp.im),
      Lp.coeFn_smul c.re z.ofLp.re, Lp.coeFn_smul c.im z.ofLp.im,
      Lp.coeFn_smul c.im z.ofLp.re, Lp.coeFn_smul c.re z.ofLp.im]
      with t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [ofLp_smul, Complexification.smul_re, Complexification.smul_im,
      RingHom.id_apply] at h1 h4 h6 h7 ⊢
    dsimp only [ofR] at *
    rw [h1, h2, Pi.add_apply, Pi.smul_apply, h3, h4, Pi.smul_apply, h6, h7, h10, h11, Pi.sub_apply,
      Pi.add_apply, h12, h13, h14, h15, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, h5, Pi.smul_apply, h8, h9]
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;> ring
  left_inv z := by
    let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
    apply ofLp_injective 2
    refine Complexification.ext (Lp.ext ?_) (Lp.ext ?_) <;> dsimp only [ofLp_toLp]
    · filter_upwards [coeFn_reLp (ofR z.ofLp.re + Complex.I • ofR z.ofLp.im),
        Lp.coeFn_add (ofR z.ofLp.re) (Complex.I • ofR z.ofLp.im),
        Lp.coeFn_smul Complex.I (ofR z.ofLp.im),
        coeFn_ofRealLp z.ofLp.re, coeFn_ofRealLp z.ofLp.im] with t h1 h2 h3 h4 h5
      dsimp only [ofR] at *
      simp only [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    · filter_upwards [coeFn_imLp (ofR z.ofLp.re + Complex.I • ofR z.ofLp.im),
        Lp.coeFn_add (ofR z.ofLp.re) (Complex.I • ofR z.ofLp.im),
        Lp.coeFn_smul Complex.I (ofR z.ofLp.im),
        coeFn_ofRealLp z.ofLp.re, coeFn_ofRealLp z.ofLp.im] with t h1 h2 h3 h4 h5
      dsimp only [ofR] at *
      simp only [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, zero_add]
  right_inv w := by
    let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
    let reR := Complex.reCLM.compLpL 2 unitIccMeasure
    let imR := Complex.imCLM.compLpL 2 unitIccMeasure
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (ofR (reR w)) (Complex.I • ofR (imR w)),
      Lp.coeFn_smul Complex.I (ofR (imR w)),
      coeFn_ofRealLp (reR w), coeFn_ofRealLp (imR w),
      coeFn_reLp w, coeFn_imLp w] with t h1 h2 h3 h4 h5 h6
    dsimp only [ofR, reR, imR] at *
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6]
    simp [smul_eq_mul, mul_comm Complex.I]
  norm_map' z := by
    change ‖Complex.ofRealCLM.compLpL 2 unitIccMeasure z.ofLp.re +
        Complex.I • Complex.ofRealCLM.compLpL 2 unitIccMeasure z.ofLp.im‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq (𝕜 := ℂ),
      complexification_norm_sq_eq, norm_ofRealLp, norm_smul, Complex.norm_I, one_mul,
      norm_ofRealLp, RCLike.re_to_complex, inner_ofRealLp_I_smul_ofRealLp, mul_zero, add_zero]

@[simp, grind =]
theorem lpUnitIccComplexifyEquiv_apply (z : WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure))) :
    lpUnitIccComplexifyEquiv z =
      Complex.ofRealCLM.compLpL 2 unitIccMeasure z.ofLp.re +
        Complex.I • Complex.ofRealCLM.compLpL 2 unitIccMeasure z.ofLp.im := rfl

@[simp, grind =]
theorem lpUnitIccComplexifyEquiv_symm_apply (w : Lp ℂ 2 unitIccMeasure) :
    lpUnitIccComplexifyEquiv.symm w =
      toLp 2 ⟨Complex.reCLM.compLpL 2 unitIccMeasure w,
        Complex.imCLM.compLpL 2 unitIccMeasure w⟩ := rfl

/-- Pointwise a.e. evaluation of `lpUnitIccComplexifyEquiv`:
`lpUnitIccComplexifyEquiv z x = (z.ofLp.re x : ℂ) + i * (z.ofLp.im x : ℂ)`. -/
theorem coeFn_lpUnitIccComplexifyEquiv (z : WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure))) :
    (lpUnitIccComplexifyEquiv z : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) := by
  let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
  filter_upwards [Lp.coeFn_add (ofR z.ofLp.re) (Complex.I • ofR z.ofLp.im),
    Lp.coeFn_smul Complex.I (ofR z.ofLp.im),
    coeFn_ofRealLp z.ofLp.re, coeFn_ofRealLp z.ofLp.im] with x h1 h2 h3 h4
  rw [lpUnitIccComplexifyEquiv_apply, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

/-- Intertwining of `(volterraL2CLM ℝ).complexifyL2` and `volterraL2CLM ℂ` under
`lpUnitIccComplexifyEquiv`. -/
theorem volterraL2CLM_complexify_conj
    (z : WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure))) :
    lpUnitIccComplexifyEquiv ((volterraL2CLM ℝ).complexifyL2 z) =
      volterraL2CLM ℂ (lpUnitIccComplexifyEquiv z) := by
  let ofR := Complex.ofRealCLM.compLpL 2 unitIccMeasure
  have hreal : ∀ x : Lp ℝ 2 unitIccMeasure,
      lpUnitIccComplexifyEquiv
          ((volterraL2CLM ℝ).complexifyL2 (toLp 2 (Complexification.ofReal x))) =
        volterraL2CLM ℂ (lpUnitIccComplexifyEquiv (toLp 2 (Complexification.ofReal x))) := by
    intro x
    rw [ContinuousLinearMap.complexifyL2_toLp_ofReal, lpUnitIccComplexifyEquiv_apply,
      lpUnitIccComplexifyEquiv_apply]
    simp only [Complexification.ofReal_re, Complexification.ofReal_im, map_zero,
      smul_zero, add_zero]
    refine Lp.ext ?_
    filter_upwards [coeFn_ofRealLp (volterraL2CLM ℝ x),
      coeFn_volterraL2CLM x,
      coeFn_volterraL2CLM (ofR x),
      ae_restrict_mem (μ := volume) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
      with t ht1 ht_real ht2 ht_icc
    rw [ht1, ht2, ht_real]
    have hint1 : ∫ r in (0 : ℝ)..t, ofR x r = ∫ r in (0 : ℝ)..t, (x r : ℂ) :=
      intervalIntegral.integral_congr_ae
        (ae_restrict_uIoc_of_ae_unitIcc (coeFn_ofRealLp x) ⟨le_rfl, zero_le_one⟩ ht_icc)
    rw [hint1]
    have hx_int : IntervalIntegrable (x : ℝ → ℝ) volume 0 t :=
      ((integrableOn_unitIcc_of_lp x).mono_set
        (by rw [Set.uIcc_of_le ht_icc.1]; exact Set.Icc_subset_Icc le_rfl ht_icc.2))
        |>.intervalIntegrable
    have hcomm := (Complex.ofRealCLM.intervalIntegral_comp_comm hx_int).symm
    simpa only [Complex.ofRealCLM_apply] using hcomm
  have hz : z = toLp 2 (Complexification.ofReal z.ofLp.re) +
      Complex.I • toLp 2 (Complexification.ofReal z.ofLp.im) := by
    rw [← toLp_smul, ← toLp_add, Complexification.re_add_I_smul_im, toLp_ofLp]
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  simp only [map_add, map_smul, hreal]

private theorem volterraL2CLM_pow_conj_eq (n : ℕ) :
    (volterraL2CLM ℂ) ^ n =
      (lpUnitIccComplexifyEquiv :
          WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure)) →L[ℂ] Lp ℂ 2 unitIccMeasure) ∘L
        ((volterraL2CLM ℝ) ^ n).complexifyL2 ∘L
          (lpUnitIccComplexifyEquiv.symm :
            Lp ℂ 2 unitIccMeasure →L[ℂ] WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure))) := by
  induction n with
  | zero =>
      ext1 w
      simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        ContinuousLinearMap.complexifyL2_id, LinearIsometryEquiv.apply_symm_apply]
  | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, pow_succ',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.complexifyL2_comp, ih]
      ext1 w
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'']
      exact (volterraL2CLM_complexify_conj
        (((volterraL2CLM ℝ ^ n).complexifyL2) (lpUnitIccComplexifyEquiv.symm w))).symm

/-- Exact norm preservation across complexification for real polynomials of `volterraL2CLM`:
`‖Polynomial.aeval (volterraL2CLM ℂ) (Polynomial.map (algebraMap ℝ ℂ) p)‖ =
  ‖Polynomial.aeval (volterraL2CLM ℝ) p‖`. -/
theorem norm_aeval_map_volterraL2CLM (p : Polynomial ℝ) :
    ‖Polynomial.aeval (volterraL2CLM ℂ) (Polynomial.map (algebraMap ℝ ℂ) p)‖ =
      ‖Polynomial.aeval (volterraL2CLM ℝ) p‖ := by
  let J := lpUnitIccComplexifyEquiv
  let T := Polynomial.aeval (volterraL2CLM ℝ) p
  have hconj_op :
      Polynomial.aeval (volterraL2CLM ℂ) (Polynomial.map (algebraMap ℝ ℂ) p) =
        (J : WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure)) →L[ℂ]
            Lp ℂ 2 unitIccMeasure) ∘L T.complexifyL2 ∘L
          (J.symm : Lp ℂ 2 unitIccMeasure →L[ℂ]
            WithLp 2 (Complexification (Lp ℝ 2 unitIccMeasure))) := by
    dsimp [T]
    induction p using Polynomial.induction_on' with
    | add q r hq hr =>
        simp only [Polynomial.map_add, map_add, ContinuousLinearMap.complexifyL2_add,
          ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hq, hr]
    | monomial n a =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
          ← Algebra.smul_def, ← Algebra.smul_def, ContinuousLinearMap.complexifyL2_smul,
          volterraL2CLM_pow_conj_eq n]
        ext1 w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'']
        dsimp only [J]
        rw [← algebraMap_smul ℂ a, map_smul]; rfl
  rw [hconj_op, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, ContinuousLinearMap.norm_complexifyL2]

/-- Real counterpart of `one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one`: for any real
polynomial $p$ with $p(0) = 1$, $\|p(V_{\mathbb{R}})\| \ge 1$ on $L^2([0, 1]; \mathbb{R})$. -/
theorem one_le_norm_aeval_volterraL2CLM_real_of_eval_zero_eq_one (p : Polynomial ℝ)
    (hp : p.eval 0 = 1) :
    1 ≤ ‖Polynomial.aeval (volterraL2CLM ℝ) p‖ := by
  rw [← norm_aeval_map_volterraL2CLM p]
  refine one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one (Polynomial.map (algebraMap ℝ ℂ) p) ?_
  rw [Polynomial.eval_map, ← RingHom.map_zero (algebraMap ℝ ℂ), Polynomial.eval₂_hom, hp, map_one]

end ComplexificationBridge

end MeasureTheory
