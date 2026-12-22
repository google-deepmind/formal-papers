/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.MeasureHarmonicBergman
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.Complex.RadialBergman.Basic

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Measure-Weighted Analytic Bergman Spaces and Harmonic Orthogonal Decomposition

Develops the measure-weighted analytic Bergman spaces `Complex.DiskMeasureBergmanSpace p w`
(realized via `Complex.MeasureLpBergmanSpace (ENNReal.ofReal p) (Complex.diskWeightMeasure w)`)
on the open unit disc `Metric.ball (0 : ℂ) 1`, their Hilbert space structure and Riesz
reproducing kernels `analyticReproducingKernel w z` at exponent `p = 2` under
`[Complex.IsAdmissibleDiskWeight w]`, the `p = 2` specialization bridges onto
`Complex.MeasureBergmanSpace (Complex.diskWeightMeasure w)` and `Complex.IsBergmanRKHS`, and the
probability-normalized standard radial weights `Complex.standardRadialWeight α` ($\alpha > -1$)
under standard Lean axioms.

For `Complex.standardRadialWeight α` ($\alpha > -1$), `DiskMeasureBergmanSpace 2` is continuously
linearly equivalent to `Complex.DiskWeightedBergmanSpace 2 α` with dense monomial span, and every
harmonic function in `DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)` decomposes
uniquely and orthogonally as `g.toHarmonic + h.toHarmonic.conj` with holomorphic `g, h` satisfying
`g 0 = 0`.

## Main declarations

* `Complex.DiskMeasureBergmanSpace`, `Complex.DiskMeasureBergmanSpace.mkOfDifferentiableOn`,
  `Complex.DiskMeasureBergmanSpace.toHarmonic`, `Complex.DiskMeasureBergmanSpace.toLp`,
  `Complex.DiskMeasureBergmanSpace.toHarmonicLI`,
  `Complex.DiskMeasureBergmanSpace.instCompleteSpace`,
  `Complex.DiskMeasureBergmanSpace.evalCLM`,
  `Complex.DiskMeasureBergmanSpace.analyticReproducingKernel`,
  `Complex.DiskMeasureBergmanSpace.analyticReproducingKernel_symm`,
  `Complex.DiskMeasureBergmanSpace.analyticReproducingKernel_diag_eq_norm_sq`,
  `Complex.DiskMeasureBergmanSpace.dense_span_analyticReproducingKernel`:
  measure-weighted analytic Bergman Hilbert spaces, isometric inclusion into the harmonic Bergman
  space, and analytic Riesz reproducing kernels.
* `Complex.DiskMeasureBergmanSpace.equivMeasureBergman`,
  `Complex.DiskMeasureBergmanSpace.isBergmanRKHS_diskWeightMeasure`,
  `Complex.DiskMeasureBergmanSpace.instIsBergmanRKHSDiskWeightMeasureStandardRadial`,
  `Complex.DiskMeasureBergmanSpace.equivMeasureBergmanLI`,
  `Complex.DiskMeasureBergmanSpace.analyticReproducingKernel_eq_measureBergmanKernel`:
  `p = 2` bridges onto `Complex.MeasureBergmanSpace` and `Complex.IsBergmanRKHS`.
* `Complex.standardRadialWeight`, `Complex.instIsAdmissibleDiskWeightStandardRadial`,
  `Complex.instIsProbabilityMeasureStandardRadial`,
  `Complex.diskWeightMeasure_standardRadialWeight_eq`,
  `Complex.integral_standardRadialWeight_eq_eval_zero`,
  `Complex.DiskMeasureBergmanSpace.equivWeightedBergman`,
  `Complex.DiskMeasureBergmanSpace.monomialStandardRadial`,
  `Complex.DiskMeasureBergmanSpace.dense_span_monomial_standardRadialWeight`:
  probability-normalized radial weights $\omega_\alpha(z) = (1 + \alpha)(1 - |z|^2)^\alpha$,
  harmonic origin mean-value identity, equivalence with `DiskWeightedBergmanSpace 2 α`, and
  monomial density.
* `Complex.DiskMeasureHarmonicBergmanSpace.inner_toHarmonic_conj_eq_zero`,
  `Complex.DiskMeasureHarmonicBergmanSpace.exists_orthogonal_decomposition`,
  `Complex.DiskMeasureHarmonicBergmanSpace.orthogonal_decomposition_unique`,
  `Complex.DiskMeasureHarmonicBergmanSpace.exists_ne_decomposition_without_zero_norm`:
  orthogonal decomposition $b^2(\omega_\alpha) = A^2_0(\omega_\alpha) \oplus
  \overline{A^2(\omega_\alpha)}$, uniqueness, and necessity of the origin normalization $g(0) = 0$.

## References

* Zipeng Wang, Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*,
  arXiv:1603.06085 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### 1. Measure-Weighted Analytic Bergman Spaces -/

/-- The measure-weighted analytic Bergman space $A^p(w)$ on the open unit disc,
realized as `Complex.MeasureLpBergmanSpace (ENNReal.ofReal p) (Complex.diskWeightMeasure w)`. -/
abbrev DiskMeasureBergmanSpace (p : ℝ) (w : ℂ → ℝ≥0∞) : Type :=
  MeasureLpBergmanSpace (ENNReal.ofReal p) (diskWeightMeasure w)

namespace DiskMeasureBergmanSpace

section BasicAPI

variable {p : ℝ} {w : ℂ → ℝ≥0∞}

/-- Coercion of `DiskMeasureBergmanSpace p w` to functions `ℂ → ℂ`. -/
abbrev instFunLike : FunLike (DiskMeasureBergmanSpace p w) ℂ ℂ :=
  MeasureLpBergmanSpace.instFunLike

@[simp]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (diskWeightMeasure w))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : DiskMeasureBergmanSpace p w) z = f z := by rfl

/-- Every `f : DiskMeasureBergmanSpace p w` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskMeasureBergmanSpace p w) :
    DifferentiableOn ℂ (f : ℂ → ℂ) (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Every `f : DiskMeasureBergmanSpace p w` is complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskMeasureBergmanSpace p w) :
    AnalyticOnNhd ℂ (f : ℂ → ℂ) (ball (0 : ℂ) 1) :=
  MeasureLpBergmanSpace.analyticOnNhd f

/-- Every `f : DiskMeasureBergmanSpace p w` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskMeasureBergmanSpace p w) :
    ContinuousOn (f : ℂ → ℂ) (ball (0 : ℂ) 1) :=
  MeasureLpBergmanSpace.continuousOn f

/-- Every `f : DiskMeasureBergmanSpace p w` belongs to `MemLp`. -/
theorem memLp (f : DiskMeasureBergmanSpace p w) :
    MemLp (f : ℂ → ℂ) (ENNReal.ofReal p) (diskWeightMeasure w) := f.memLp'

/-- Outside `Metric.ball (0 : ℂ) 1`, `f : DiskMeasureBergmanSpace p w` vanishes. -/
theorem eq_zero_of_notMem (f : DiskMeasureBergmanSpace p w) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

@[ext]
theorem ext {f g : DiskMeasureBergmanSpace p w} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    f = g :=
  MeasureLpBergmanSpace.ext h

/-- Construct an element of `DiskMeasureBergmanSpace p w` by zero-extending outside the disc. -/
abbrev mkOfDifferentiableOn (p : ℝ) (w : ℂ → ℝ≥0∞) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (diskWeightMeasure w)) : DiskMeasureBergmanSpace p w :=
  MeasureLpBergmanSpace.mkOfDifferentiableOn (ENNReal.ofReal p) (diskWeightMeasure w) f hf hm

/-- Definitional expansion of `DiskMeasureBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p : ℝ) (w : ℂ → ℝ≥0∞) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (diskWeightMeasure w)) (z : ℂ) :
    mkOfDifferentiableOn p w f hf hm z = (ball (0 : ℂ) 1).indicator f z := by rfl

@[grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) (w : ℂ → ℝ≥0∞) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (diskWeightMeasure w)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p w f hf hm z = f z := Set.indicator_of_mem hz f

@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p : ℝ) (w : ℂ → ℝ≥0∞) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) (diskWeightMeasure w)) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p w f hf hm z = 0 := Set.indicator_of_notMem hz f

/-- `Zero` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instZero : Zero (DiskMeasureBergmanSpace p w) := MeasureLpBergmanSpace.instZero
/-- `Add` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instAdd : Add (DiskMeasureBergmanSpace p w) := MeasureLpBergmanSpace.instAdd
/-- `Neg` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instNeg : Neg (DiskMeasureBergmanSpace p w) := MeasureLpBergmanSpace.instNeg
/-- `Sub` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instSub : Sub (DiskMeasureBergmanSpace p w) := MeasureLpBergmanSpace.instSub
/-- Complex `SMul` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instSMulComplex : SMul ℂ (DiskMeasureBergmanSpace p w) :=
  MeasureLpBergmanSpace.instSMulComplex
/-- Real `SMul` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instSMulReal : SMul ℝ (DiskMeasureBergmanSpace p w) := MeasureLpBergmanSpace.instSMulReal

@[simp] theorem zero_apply (z : ℂ) : (0 : DiskMeasureBergmanSpace p w) z = 0 := by rfl
@[simp, grind =] theorem add_apply (f g : DiskMeasureBergmanSpace p w) (z : ℂ) :
    (f + g) z = f z + g z := by rfl
@[simp, grind =] theorem neg_apply (f : DiskMeasureBergmanSpace p w) (z : ℂ) :
    (-f) z = -f z := by rfl
@[simp, grind =] theorem sub_apply (f g : DiskMeasureBergmanSpace p w) (z : ℂ) :
    (f - g) z = f z - g z := by rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskMeasureBergmanSpace p w) (z : ℂ) :
    (c • f) z = c * f z := by rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : DiskMeasureBergmanSpace p w) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by rfl

/-- `AddCommGroup` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instAddCommGroup : AddCommGroup (DiskMeasureBergmanSpace p w) :=
  MeasureLpBergmanSpace.instAddCommGroup
/-- Complex `Module` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instModuleComplex : Module ℂ (DiskMeasureBergmanSpace p w) :=
  MeasureLpBergmanSpace.instModuleComplex
/-- Real `Module` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instModuleReal : Module ℝ (DiskMeasureBergmanSpace p w) :=
  MeasureLpBergmanSpace.instModuleReal
/-- `IsScalarTower ℝ ℂ` alias for `DiskMeasureBergmanSpace p w`. -/
abbrev instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskMeasureBergmanSpace p w) :=
  MeasureLpBergmanSpace.instIsScalarTowerRealComplex

/-- Canonical inclusion of `DiskMeasureBergmanSpace p w` into
`DiskMeasureHarmonicBergmanSpace p w`. -/
def toHarmonic (f : DiskMeasureBergmanSpace p w) : DiskMeasureHarmonicBergmanSpace p w where
  toFun := f
  harmonicOnNhd' z hz := (f.analyticOnNhd z hz).harmonicAt
  memLp' := f.memLp
  eq_zero_of_notMem' := f.eq_zero_of_notMem'

/-- Pointwise expansion of `DiskMeasureBergmanSpace.toHarmonic`. -/
theorem toHarmonic_def (f : DiskMeasureBergmanSpace p w) (z : ℂ) :
    f.toHarmonic z = f z :=
  DiskMeasureHarmonicBergmanSpace.coe_mk _ _ _ _ z

@[simp, grind =]
theorem toHarmonic_apply (f : DiskMeasureBergmanSpace p w) (z : ℂ) :
    f.toHarmonic z = f z :=
  DiskMeasureHarmonicBergmanSpace.coe_mk _ _ _ _ z

/-- `toHarmonic` is injective. -/
theorem toHarmonic_injective :
    Function.Injective
      (toHarmonic : DiskMeasureBergmanSpace p w → DiskMeasureHarmonicBergmanSpace p w) :=
  fun _ _ h ↦ ext fun z _ ↦ by
    simpa using congrArg (fun u : DiskMeasureHarmonicBergmanSpace p w ↦ u z) h

@[simp] theorem toHarmonic_zero : (0 : DiskMeasureBergmanSpace p w).toHarmonic = 0 := by
  ext z _; simp

@[simp] theorem toHarmonic_add (f g : DiskMeasureBergmanSpace p w) :
    (f + g).toHarmonic = f.toHarmonic + g.toHarmonic := by ext z _; simp

@[simp] theorem toHarmonic_sub (f g : DiskMeasureBergmanSpace p w) :
    (f - g).toHarmonic = f.toHarmonic - g.toHarmonic := by ext z _; simp

@[simp] theorem toHarmonic_smul (c : ℂ) (f : DiskMeasureBergmanSpace p w) :
    (c • f).toHarmonic = c • f.toHarmonic := by ext z _; simp

end BasicAPI

/-! #### Hilbert Space Structure and Reproducing Kernel on `DiskMeasureBergmanSpace 2 w` -/

section Hilbert

variable {w : ℂ → ℝ≥0∞}

/-- Canonical `ℂ`-linear map into `Lp ℂ 2 (diskWeightMeasure w)`. -/
def toLpLinearMap (w : ℂ → ℝ≥0∞) :
    DiskMeasureBergmanSpace 2 w →ₗ[ℂ] Lp ℂ 2 (diskWeightMeasure w) where
  toFun f := DiskMeasureHarmonicBergmanSpace.toLpLinearMap w f.toHarmonic
  map_add' f g := by
    rw [toHarmonic_add]
    exact (DiskMeasureHarmonicBergmanSpace.toLpLinearMap w).map_add f.toHarmonic g.toHarmonic
  map_smul' c f := by
    rw [toHarmonic_smul]
    exact (DiskMeasureHarmonicBergmanSpace.toLpLinearMap w).map_smul c f.toHarmonic

/-- Definitional expansion of `DiskMeasureBergmanSpace.toLpLinearMap`. -/
theorem toLpLinearMap_def (w : ℂ → ℝ≥0∞) (f : DiskMeasureBergmanSpace 2 w) :
    toLpLinearMap w f = DiskMeasureHarmonicBergmanSpace.toLpLinearMap w f.toHarmonic := by rfl

/-- Under `[IsAdmissibleDiskWeight w]`, `toLpLinearMap w` is injective. -/
theorem toLpLinearMap_injective (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    Function.Injective (toLpLinearMap w) :=
  (DiskMeasureHarmonicBergmanSpace.toLpLinearMap_injective w).comp toHarmonic_injective

/-- Normed group structure on `DiskMeasureBergmanSpace 2 w` induced from `L^2`. -/
instance instNormedAddCommGroup [IsAdmissibleDiskWeight w] :
    NormedAddCommGroup (DiskMeasureBergmanSpace 2 w) :=
  NormedAddCommGroup.induced (DiskMeasureBergmanSpace 2 w) (Lp ℂ 2 (diskWeightMeasure w))
    (toLpLinearMap w).toAddMonoidHom (toLpLinearMap_injective w)

/-- Complex inner product space structure on `DiskMeasureBergmanSpace 2 w` induced from `L^2`. -/
instance instInnerProductSpace [IsAdmissibleDiskWeight w] :
    InnerProductSpace ℂ (DiskMeasureBergmanSpace 2 w) where
  toNormedSpace := NormedSpace.induced ℂ (DiskMeasureBergmanSpace 2 w)
    (Lp ℂ 2 (diskWeightMeasure w)) (toLpLinearMap w)
  inner f g := ⟪toLpLinearMap w f, toLpLinearMap w g⟫_ℂ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (toLpLinearMap w f)
  conj_inner_symm f g := inner_conj_symm (toLpLinearMap w f) (toLpLinearMap w g)
  add_left f g h := by rw [map_add, inner_add_left]
  smul_left f g c := by rw [map_smul, inner_smul_left]

/-- Real `NormedSpace` structure on `DiskMeasureBergmanSpace 2 w`. -/
instance instNormedSpaceReal [IsAdmissibleDiskWeight w] :
    NormedSpace ℝ (DiskMeasureBergmanSpace 2 w) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskMeasureBergmanSpace 2 w)

/-- Canonical `ℂ`-linear isometric embedding into `Lp ℂ 2 (diskWeightMeasure w)`. -/
def toLp (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    DiskMeasureBergmanSpace 2 w →ₗᵢ[ℂ] Lp ℂ 2 (diskWeightMeasure w) where
  toLinearMap := toLpLinearMap w
  norm_map' _ := rfl

/-- Definitional expansion of `DiskMeasureBergmanSpace.toLp`. -/
theorem toLp_def [IsAdmissibleDiskWeight w] (f : DiskMeasureBergmanSpace 2 w) :
    toLp w f = DiskMeasureHarmonicBergmanSpace.toLpLinearMap w f.toHarmonic := by rfl

/-- Canonical `ℂ`-linear isometric inclusion into `DiskMeasureHarmonicBergmanSpace 2 w`. -/
def toHarmonicLI (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    DiskMeasureBergmanSpace 2 w →ₗᵢ[ℂ] DiskMeasureHarmonicBergmanSpace 2 w where
  toFun := toHarmonic
  map_add' := toHarmonic_add
  map_smul' := toHarmonic_smul
  norm_map' f := DiskMeasureHarmonicBergmanSpace.norm_eq_norm_toLpLinearMap f.toHarmonic

@[simp]
theorem toHarmonicLI_apply [IsAdmissibleDiskWeight w] (f : DiskMeasureBergmanSpace 2 w) :
    toHarmonicLI w f = f.toHarmonic := by rfl

@[simp]
theorem inner_toHarmonic [IsAdmissibleDiskWeight w] (f g : DiskMeasureBergmanSpace 2 w) :
    ⟪f.toHarmonic, g.toHarmonic⟫_ℂ = ⟪f, g⟫_ℂ :=
  DiskMeasureHarmonicBergmanSpace.inner_eq_inner_toLpLinearMap f.toHarmonic g.toHarmonic

@[simp]
theorem norm_toHarmonic [IsAdmissibleDiskWeight w] (f : DiskMeasureBergmanSpace 2 w) :
    ‖f.toHarmonic‖ = ‖f‖ :=
  DiskMeasureHarmonicBergmanSpace.norm_eq_norm_toLpLinearMap f.toHarmonic

/-- `toLp w f` agrees almost everywhere with `f` under `diskWeightMeasure w`. -/
theorem toLp_coeFn_ae [IsAdmissibleDiskWeight w] (f : DiskMeasureBergmanSpace 2 w) :
    (toLp w f : ℂ → ℂ) =ᵐ[diskWeightMeasure w] f := by
  have hae := f.toHarmonic.toLp_coeFn_ae
  rw [DiskMeasureHarmonicBergmanSpace.toLp_def, ← DiskMeasureHarmonicBergmanSpace.toLpLinearMap_def,
    ← toLp_def] at hae
  exact hae.mono fun z hz ↦ hz.trans (toHarmonic_apply f z)

/-- Integral formula for the inner product on `DiskMeasureBergmanSpace 2 w`. -/
theorem inner_def [IsAdmissibleDiskWeight w] (f g : DiskMeasureBergmanSpace 2 w) :
    ⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂diskWeightMeasure w := by
  rw [← inner_toHarmonic, DiskMeasureHarmonicBergmanSpace.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp)

/-- Integral formula for the squared norm on `DiskMeasureBergmanSpace 2 w`. -/
theorem norm_sq_eq_integral [IsAdmissibleDiskWeight w] (f : DiskMeasureBergmanSpace 2 w) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂diskWeightMeasure w := by
  rw [← norm_toHarmonic, DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp)

/-- Uniform interior point-evaluation bound on compact subsets of `Metric.ball (0 : ℂ) 1` for
`DiskMeasureBergmanSpace 2 w`. -/
theorem exists_norm_eval_le_on_compact [IsAdmissibleDiskWeight w] {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DiskMeasureBergmanSpace 2 w, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    DiskMeasureHarmonicBergmanSpace.exists_norm_eval_le_on_compact (w := w) hK hKsub
  exact ⟨C, hC0, fun f z hz ↦ by simpa using hC f.toHarmonic z hz⟩

/-- `DiskMeasureBergmanSpace 2 w` is a complete Hilbert space under
`[IsAdmissibleDiskWeight w]`. -/
instance instCompleteSpace [IsAdmissibleDiskWeight w] :
    CompleteSpace (DiskMeasureBergmanSpace 2 w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨hF, hhF⟩ := cauchySeq_tendsto_of_complete
    ((toHarmonicLI w).isometry.uniformContinuous.comp_cauchySeq hf)
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) hF atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKsub hK
    obtain ⟨C, _, hC⟩ :=
      DiskMeasureHarmonicBergmanSpace.exists_norm_eval_le_on_compact (w := w) hK hKsub
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hhF (ε / (C + 1)) (div_pos hε (by linarith))] with n hn
    intro z hz
    have hbd := hC (hF - (f n).toHarmonic) z hz
    rw [DiskMeasureHarmonicBergmanSpace.sub_apply, toHarmonic_apply, ← dist_eq_norm] at hbd
    calc dist (hF z) (f n z) ≤ C * ‖hF - (f n).toHarmonic‖ := hbd
      _ ≤ (C + 1) * dist (toHarmonicLI w (f n)) hF := by
          rw [dist_comm, dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hn (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hdiff : DifferentiableOn ℂ (hF : ℂ → ℂ) (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn) isOpen_ball
  let F : DiskMeasureBergmanSpace 2 w :=
    ⟨hF, hdiff, hF.memLp, fun _ hz ↦ hF.eq_zero_of_notMem hz⟩
  have hFhF : toHarmonicLI w F = hF := by ext z _; simp [F]
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hhF ε hε] with n hn
  rwa [← (toHarmonicLI w).isometry.dist_eq, hFhF]

/-- Bounded interior point-evaluation functional `f ↦ f z` on `DiskMeasureBergmanSpace 2 w`. -/
def evalCLM (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    DiskMeasureBergmanSpace 2 w →L[ℂ] ℂ :=
  (DiskMeasureHarmonicBergmanSpace.evalCLM w z hz).comp (toHarmonicLI w).toContinuousLinearMap

@[simp, grind =]
theorem evalCLM_apply (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (f : DiskMeasureBergmanSpace 2 w) :
    evalCLM w z hz f = f z := by
  change DiskMeasureHarmonicBergmanSpace.evalCLM w z hz (toHarmonicLI w f) = f z
  simp

/-- The analytic Riesz reproducing kernel at `z` (extended by `0` outside `Metric.ball 0 1`). -/
def analyticReproducingKernel (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] (z : ℂ) :
    DiskMeasureBergmanSpace 2 w := by
  classical
  exact if hz : z ∈ ball (0 : ℂ) 1 then
    (InnerProductSpace.toDual ℂ (DiskMeasureBergmanSpace 2 w)).symm (evalCLM w z hz)
  else 0

@[simp]
theorem analyticReproducingKernel_of_notMem (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : analyticReproducingKernel w z = 0 := by
  classical
  change (if h : z ∈ ball (0 : ℂ) 1 then _ else 0) = 0
  split_ifs; rfl

/-- Reproducing property `⟪analyticReproducingKernel w z, f⟫_ℂ = f z`. -/
@[simp]
theorem inner_analyticReproducingKernel_left [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (f : DiskMeasureBergmanSpace 2 w) :
    ⟪analyticReproducingKernel w z, f⟫_ℂ = f z := by
  classical
  change ⟪if h : z ∈ ball (0 : ℂ) 1 then _ else 0, f⟫_ℂ = f z
  split_ifs
  rw [InnerProductSpace.toDual_symm_apply, evalCLM_apply]

@[simp]
theorem inner_analyticReproducingKernel_right [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (f : DiskMeasureBergmanSpace 2 w) :
    ⟪f, analyticReproducingKernel w z⟫_ℂ = star (f z) := by
  rw [← inner_conj_symm, inner_analyticReproducingKernel_left hz, Complex.star_def]

/-- Uniqueness of the analytic reproducing kernel via the reproducing property. -/
theorem eq_analyticReproducingKernel_of_forall_inner_eq [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {K : DiskMeasureBergmanSpace 2 w}
    (hK : ∀ f : DiskMeasureBergmanSpace 2 w, ⟪K, f⟫_ℂ = f z) :
    K = analyticReproducingKernel w z :=
  ext_inner_right ℂ fun f ↦ by rw [hK f, inner_analyticReproducingKernel_left hz]

/-- Hermitian symmetry of the analytic reproducing kernel on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticReproducingKernel_symm [IsAdmissibleDiskWeight w] {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    analyticReproducingKernel w z ζ = star (analyticReproducingKernel w ζ z) := by
  rw [← inner_analyticReproducingKernel_left hζ (analyticReproducingKernel w z),
    inner_analyticReproducingKernel_right hz]

/-- Diagonal identity
`analyticReproducingKernel w z z = (‖analyticReproducingKernel w z‖ ^ 2 : ℂ)`. -/
theorem analyticReproducingKernel_diag_eq_norm_sq [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    analyticReproducingKernel w z z = ((‖analyticReproducingKernel w z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_analyticReproducingKernel_left hz (analyticReproducingKernel w z),
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- The linear span of `{analyticReproducingKernel w z | z ∈ ball 0 1}` is dense in
`DiskMeasureBergmanSpace 2 w`. -/
theorem dense_span_analyticReproducingKernel (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    Dense (Submodule.span ℂ (analyticReproducingKernel w '' ball (0 : ℂ) 1) :
      Set (DiskMeasureBergmanSpace 2 w)) := by
  set S := Submodule.span ℂ (analyticReproducingKernel w '' ball (0 : ℂ) 1)
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    exact ext fun z hz ↦ by
      rw [← inner_analyticReproducingKernel_left hz f]
      exact (Submodule.mem_orthogonal S f).mp hf _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    horth, Submodule.bot_orthogonal_eq_top]

end Hilbert

end DiskMeasureBergmanSpace

/-! ### 2. Standard Radial Weights $\omega_\alpha$ and Orthogonal Decomposition -/

/-- The probability-normalized standard radial Bergman weight
$\omega_\alpha(z) = (1 + \alpha)(1 - |z|^2)^\alpha$ on the unit disc. -/
def standardRadialWeight (α : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + α) * (1 - ‖z‖ ^ 2) ^ α)

/-- Definitional expansion of `Complex.standardRadialWeight`. -/
theorem standardRadialWeight_def (α : ℝ) :
    standardRadialWeight α = fun z ↦ ENNReal.ofReal ((1 + α) * (1 - ‖z‖ ^ 2) ^ α) := by rfl

@[simp, grind =]
theorem standardRadialWeight_apply (α : ℝ) (z : ℂ) :
    standardRadialWeight α z = ENNReal.ofReal ((1 + α) * (1 - ‖z‖ ^ 2) ^ α) := by rfl

/-- At parameter `α = 0`, `standardRadialWeight 0` is identically `1`. -/
theorem standardRadialWeight_zero (z : ℂ) : standardRadialWeight 0 z = 1 := by simp

/-- `diskWeightMeasure (standardRadialWeight α)` is `(1 + α)` times `weightedDiskAreaMeasure α`. -/
theorem diskWeightMeasure_standardRadialWeight_eq (α : ℝ) [Fact (-1 < α)] :
    diskWeightMeasure (standardRadialWeight α) =
      ENNReal.ofReal (1 + α) • weightedDiskAreaMeasure α := by
  have hα1 : 0 ≤ 1 + α := by linarith [(Fact.out : -1 < α)]
  rw [diskWeightMeasure_def, weightedDiskAreaMeasure_def,
    ← withDensity_smul' (ENNReal.ofReal (1 + α)) _ ENNReal.ofReal_ne_top]
  congr 1; ext z
  rw [standardRadialWeight_apply, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hα1]

@[simp]
theorem diskWeightMeasure_standardRadialWeight_zero :
    diskWeightMeasure (standardRadialWeight 0) = diskAreaMeasure := by
  rw [show standardRadialWeight 0 = (fun _ ↦ 1) from funext standardRadialWeight_zero]
  exact diskWeightMeasure_one

/-- For `-1 < α`, `standardRadialWeight α` is an admissible disc weight. -/
instance instIsAdmissibleDiskWeightStandardRadial (α : ℝ) [Fact (-1 < α)] :
    IsAdmissibleDiskWeight (standardRadialWeight α) := by
  have hα1 : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have hmeas : Measurable (standardRadialWeight α) := by
    rw [standardRadialWeight_def]
    exact Measurable.ennreal_ofReal <| measurable_const.mul
      ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const α)
  refine IsAdmissibleDiskWeight.of_forall_compact_bddBelow hmeas.aemeasurable
    (Eventually.of_forall fun z ↦ by rw [standardRadialWeight_apply]; exact ENNReal.ofReal_lt_top)
    fun K hK hKsub ↦ ?_
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun z : ℂ ↦ (1 + α) * (1 - ‖z‖ ^ 2) ^ α) K :=
      continuousOn_const.mul <| (continuousOn_const.sub
        (continuous_norm.continuousOn.pow 2)).rpow_const fun z hz ↦ Or.inl <| by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hKsub hz)
          change (1 : ℝ) - ‖z‖ ^ 2 ≠ 0; nlinarith [norm_nonneg z]
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hcont
    have h1z₀ : 0 < 1 - ‖z₀‖ ^ 2 := by
      have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀); nlinarith [norm_nonneg z₀]
    refine ⟨ENNReal.ofReal ((1 + α) * (1 - ‖z₀‖ ^ 2) ^ α),
      ENNReal.ofReal_pos.mpr (mul_pos hα1 (Real.rpow_pos_of_pos h1z₀ α)),
      fun z hz ↦ ?_⟩
    rw [standardRadialWeight_apply]
    exact ENNReal.ofReal_le_ofReal (hmin hz)
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ hz ↦ (hne ▸ hz).elim⟩

/-- For `-1 < α`, `diskWeightMeasure (standardRadialWeight α)` is a probability measure. -/
instance instIsProbabilityMeasureStandardRadial (α : ℝ) [Fact (-1 < α)] :
    IsProbabilityMeasure (diskWeightMeasure (standardRadialWeight α)) where
  measure_univ := by
    have hα1 : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
    rw [diskWeightMeasure_standardRadialWeight_eq, smul_apply, weightedDiskAreaMeasure_univ,
      smul_eq_mul, ← ENNReal.ofReal_mul hα1.le,
      show (1 + α) * (1 / (α + 1)) = 1 by rw [add_comm α 1]; exact mul_one_div_cancel hα1.ne',
      ENNReal.ofReal_one]

/-- Integral against `diskWeightMeasure (standardRadialWeight α)` in terms of
`weightedDiskAreaMeasure α`. -/
theorem integral_standardRadialWeight_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) [Fact (-1 < α)] (g : ℂ → E) :
    ∫ z, g z ∂diskWeightMeasure (standardRadialWeight α) =
      (1 + α) • ∫ z, g z ∂weightedDiskAreaMeasure α := by
  have hα1 : 0 ≤ 1 + α := by linarith [(Fact.out : -1 < α)]
  rw [diskWeightMeasure_standardRadialWeight_eq, integral_smul_measure, ENNReal.toReal_ofReal hα1]

/-- Integrability equivalence between `diskWeightMeasure (standardRadialWeight α)` and
`weightedDiskAreaMeasure α` for `-1 < α`. -/
theorem integrable_standardRadialWeight_iff {E : Type*} [NormedAddCommGroup E] (α : ℝ)
    [Fact (-1 < α)] {g : ℂ → E} :
    Integrable g (diskWeightMeasure (standardRadialWeight α)) ↔
      Integrable g (weightedDiskAreaMeasure α) := by
  have hα1 : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  rw [diskWeightMeasure_standardRadialWeight_eq,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hα1).ne' ENNReal.ofReal_ne_top]

/-- Mean-value formula for integrable harmonic functions against the probability measure
`diskWeightMeasure (standardRadialWeight α)`. -/
theorem integral_standardRadialWeight_eq_eval_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (α : ℝ) [Fact (-1 < α)] {g : ℂ → E}
    (hg : HarmonicOnNhd g (ball (0 : ℂ) 1))
    (hint : Integrable g (diskWeightMeasure (standardRadialWeight α))) :
    ∫ z, g z ∂diskWeightMeasure (standardRadialWeight α) = g 0 := by
  have hα1 : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have hint_w : Integrable g (weightedDiskAreaMeasure α) :=
    (integrable_standardRadialWeight_iff α).mp hint
  rw [integral_standardRadialWeight_eq,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint_w]
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      (2 * r * (1 - r ^ 2) ^ α) • Real.circleAverage g 0 r =
        (2 * r * (1 - r ^ 2) ^ α) • g 0 := fun r ⟨hr0, hr1⟩ ↦ by
    have hcb : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr0]; exact closedBall_subset_ball hr1
    rw [(hg.mono hcb).circleAverage_eq]
  rw [setIntegral_congr_fun measurableSet_Ioo havg, integral_smul_const, smul_smul]
  have hmass : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α = (α + 1)⁻¹ := by
    have h1 := integral_one_sub_norm_sq_rpow_diskAreaMeasure α
    rw [integral_diskAreaMeasure_eq_integral_circleAverage_real
      (integrable_one_sub_norm_sq_rpow_diskAreaMeasure α)] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun r ⟨hr0, _⟩ ↦ ?_
    have hc : Real.circleAverage (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α) 0 r = (1 - r ^ 2) ^ α := by
      rw [Real.circleAverage_congr_sphere (f₂ := fun _ ↦ (1 - r ^ 2) ^ α) fun z hz ↦ by
        have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
        simp [hzn]]
      exact Real.circleAverage_const _ _ _
    rw [hc]
  rw [hmass, show (1 + α) * (α + 1)⁻¹ = 1 by rw [add_comm α 1]; exact mul_inv_cancel₀ hα1.ne',
    one_smul]

namespace DiskMeasureBergmanSpace

local instance instFactOneLeTwoMeasureBergman : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-- Continuous linear equivalence between `DiskMeasureBergmanSpace 2 (standardRadialWeight α)` and
`DiskWeightedBergmanSpace 2 α` for `-1 < α`. -/
def equivWeightedBergman (α : ℝ) [Fact (-1 < α)] :
    DiskMeasureBergmanSpace 2 (standardRadialWeight α) ≃L[ℂ] DiskWeightedBergmanSpace 2 α := by
  have hα1 : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have hmem1 : ∀ f : DiskMeasureBergmanSpace 2 (standardRadialWeight α),
      MemLp (f : ℂ → ℂ) (ENNReal.ofReal 2) (weightedDiskAreaMeasure α) := fun f ↦ by
    let fn : ℂ → ℂ := f
    have hm : MemLp fn (ENNReal.ofReal 2) (diskWeightMeasure (standardRadialWeight α)) := f.memLp
    rw [diskWeightMeasure_standardRadialWeight_eq] at hm
    have hm' := hm.smul_measure (c := (ENNReal.ofReal (1 + α))⁻¹)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hα1).ne')
    rwa [smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα1).ne' ENNReal.ofReal_ne_top,
      one_smul] at hm'
  have hmem2 : ∀ f : DiskWeightedBergmanSpace 2 α,
      MemLp (f : ℂ → ℂ) (ENNReal.ofReal 2) (diskWeightMeasure (standardRadialWeight α)) :=
    fun f ↦ by
      rw [diskWeightMeasure_standardRadialWeight_eq]
      exact f.memLp.smul_measure ENNReal.ofReal_ne_top
  let e : DiskMeasureBergmanSpace 2 (standardRadialWeight α) ≃ₗ[ℂ]
      DiskWeightedBergmanSpace 2 α :=
    { toFun := fun f ↦ ⟨f, f.differentiableOn, hmem1 f, fun _ hz ↦ f.eq_zero_of_notMem hz⟩
      invFun := fun g ↦ ⟨g, g.differentiableOn, hmem2 g, fun _ hz ↦ g.eq_zero_of_notMem hz⟩
      left_inv := fun _ ↦ by ext z _; simp
      right_inv := fun _ ↦ by ext z _; simp
      map_add' := fun _ _ ↦ by ext z _; simp
      map_smul' := fun _ _ ↦ by ext z _; simp }
  have hnorm_sq : ∀ f : DiskMeasureBergmanSpace 2 (standardRadialWeight α),
      ‖f‖ ^ 2 = (1 + α) * ‖e f‖ ^ 2 := fun f ↦ by
    have hg : ‖e f‖ ^ (2 : ℝ) = ∫ z, ‖(e f) z‖ ^ (2 : ℝ) ∂weightedDiskAreaMeasure α :=
      DiskWeightedBergmanSpace.norm_rpow_eq_integral (e f)
    simp only [Real.rpow_ofNat] at hg
    rw [norm_sq_eq_integral, integral_standardRadialWeight_eq, smul_eq_mul, hg]; rfl
  refine LinearEquiv.toContinuousLinearEquivOfBounds e ((1 + α) ^ (-(1 / 2 : ℝ)))
    ((1 + α) ^ (1 / 2 : ℝ)) (fun f ↦ ?_) (fun g ↦ ?_)
  · refine sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
    rw [mul_pow, ← Real.rpow_natCast ((1 + α) ^ _), ← Real.rpow_mul hα1.le,
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, hnorm_sq f,
      inv_mul_cancel_left₀ hα1.ne']
  · refine sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
    rw [mul_pow, ← Real.rpow_natCast ((1 + α) ^ _), ← Real.rpow_mul hα1.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, hnorm_sq (e.symm g),
      e.apply_symm_apply]

@[simp, grind =]
theorem equivWeightedBergman_apply (α : ℝ) [Fact (-1 < α)]
    (f : DiskMeasureBergmanSpace 2 (standardRadialWeight α)) (z : ℂ) :
    equivWeightedBergman α f z = f z :=
  DiskWeightedBergmanSpace.coe_mk _ _ _ _ z

@[simp, grind =]
theorem equivWeightedBergman_symm_apply (α : ℝ) [Fact (-1 < α)]
    (g : DiskWeightedBergmanSpace 2 α) (z : ℂ) :
    (equivWeightedBergman α).symm g z = g z := by rfl

/-- The monomial `z ↦ z ^ n` in `DiskMeasureBergmanSpace 2 (standardRadialWeight α)`. -/
def monomialStandardRadial (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    DiskMeasureBergmanSpace 2 (standardRadialWeight α) :=
  (equivWeightedBergman α).symm (DiskWeightedBergmanSpace.monomial 2 α n)

/-- Definitional expansion of `DiskMeasureBergmanSpace.monomialStandardRadial`. -/
theorem monomialStandardRadial_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    monomialStandardRadial α n =
      (equivWeightedBergman α).symm (DiskWeightedBergmanSpace.monomial 2 α n) := by rfl

@[simp, grind =]
theorem monomialStandardRadial_apply_of_mem (α : ℝ) [Fact (-1 < α)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : monomialStandardRadial α n z = z ^ n := by
  rw [monomialStandardRadial_def, equivWeightedBergman_symm_apply,
    DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz]

@[grind =]
theorem monomialStandardRadial_apply_of_notMem (α : ℝ) [Fact (-1 < α)] (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : monomialStandardRadial α n z = 0 := by
  rw [monomialStandardRadial_def, equivWeightedBergman_symm_apply,
    DiskWeightedBergmanSpace.monomial_apply_of_notMem _ _ _ hz]

/-- Monomials span a dense subspace of `DiskMeasureBergmanSpace 2 (standardRadialWeight α)`. -/
theorem dense_span_monomial_standardRadialWeight (α : ℝ) [Fact (-1 < α)] :
    Dense (Submodule.span ℂ (Set.range (monomialStandardRadial α)) :
      Set (DiskMeasureBergmanSpace 2 (standardRadialWeight α))) := by
  have himg : (Submodule.span ℂ (Set.range (monomialStandardRadial α)) :
      Set (DiskMeasureBergmanSpace 2 (standardRadialWeight α))) =
      (equivWeightedBergman α).symm ''
        (Submodule.span ℂ (Set.range (DiskWeightedBergmanSpace.monomial 2 α)) :
          Set (DiskWeightedBergmanSpace 2 α)) := by
    have hmap := Submodule.map_span (equivWeightedBergman α).symm.toLinearMap
      (Set.range (DiskWeightedBergmanSpace.monomial 2 α))
    rw [← Set.range_comp] at hmap
    exact congrArg SetLike.coe hmap.symm
  rw [himg]
  exact (equivWeightedBergman α).symm.surjective.denseRange.dense_image
    (equivWeightedBergman α).symm.continuous DiskWeightedBergmanSpace.dense_span_monomial

/-- Reindexing equivalence identifying `DiskMeasureBergmanSpace 2 w` with
`MeasureBergmanSpace (diskWeightMeasure w)`. -/
def equivMeasureBergman (w : ℂ → ℝ≥0∞) :
    DiskMeasureBergmanSpace 2 w ≃ₗ[ℂ] MeasureBergmanSpace (diskWeightMeasure w) :=
  MeasureLpBergmanSpace.cast (ENNReal.ofReal_ofNat (n := 2))

@[simp, grind =]
theorem equivMeasureBergman_apply (w : ℂ → ℝ≥0∞)
    (f : DiskMeasureBergmanSpace 2 w) (z : ℂ) :
    equivMeasureBergman w f z = f z := by rfl

@[simp, grind =]
theorem equivMeasureBergman_symm_apply (w : ℂ → ℝ≥0∞)
    (g : MeasureBergmanSpace (diskWeightMeasure w)) (z : ℂ) :
    (equivMeasureBergman w).symm g z = g z := by rfl

/-- Any admissible disc weight whose weighted disc measure is finite satisfies `IsBergmanRKHS`. -/
theorem isBergmanRKHS_diskWeightMeasure (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w]
    [IsFiniteMeasure (diskWeightMeasure w)] :
    IsBergmanRKHS (diskWeightMeasure w) := by
  refine IsBergmanRKHS.of_compact_eval_bound ?_ inferInstance ?_ ?_
  · simpa [compl_def] using ae_iff.mp (ae_mem_ball_diskWeightMeasure w)
  · intro f hf hae
    have hm : MemLp f (ENNReal.ofReal 2) (diskWeightMeasure w) := by
      rw [ENNReal.ofReal_ofNat]; exact (MemLp.zero).ae_eq (EventuallyEq.symm hae)
    let F : DiskMeasureBergmanSpace 2 w := mkOfDifferentiableOn 2 w f hf hm
    have hF0 : toLpLinearMap w F = 0 := by
      rw [toLpLinearMap_def, DiskMeasureHarmonicBergmanSpace.toLpLinearMap_def]
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp F.toHarmonic.memLp_two,
        Lp.coeFn_zero ℂ 2 (diskWeightMeasure w), hae,
        ae_mem_ball_diskWeightMeasure w] with z hF hz0 hf0 hzB
      rw [hF, hz0, toHarmonic_apply, mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hzB, hf0,
        Pi.zero_apply]
    have hF_eq : F = 0 := toLpLinearMap_injective w (hF0.trans (map_zero (toLpLinearMap w)).symm)
    intro z hz
    have hFz := congrArg (fun g : DiskMeasureBergmanSpace 2 w ↦ g z) hF_eq
    simpa [F, mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz] using hFz
  · intro K hK hKsub
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (w := w) hK hKsub
    refine ⟨C ^ 2, sq_nonneg C, fun f hf hm z hz ↦ ?_⟩
    let hm2 : MemLp f (ENNReal.ofReal 2) (diskWeightMeasure w) := by simpa using hm
    let F : DiskMeasureBergmanSpace 2 w := mkOfDifferentiableOn 2 w f hf hm2
    have hFz := hC F z hz
    rw [mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ (hKsub hz)] at hFz
    have hnorm2 : ‖F‖ ^ 2 = ∫ ζ, ‖f ζ‖ ^ 2 ∂diskWeightMeasure w := by
      rw [norm_sq_eq_integral]
      exact integral_congr_ae ((ae_mem_ball_diskWeightMeasure w).mono fun ζ hζ ↦ by
        simp [F, hζ])
    have hsq : ‖f z‖ ^ 2 ≤ (C * ‖F‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFz 2
    rwa [mul_pow, hnorm2] at hsq

/-- For `-1 < α`, `diskWeightMeasure (standardRadialWeight α)` satisfies `IsBergmanRKHS`. -/
instance instIsBergmanRKHSDiskWeightMeasureStandardRadial (α : ℝ) [Fact (-1 < α)] :
    IsBergmanRKHS (diskWeightMeasure (standardRadialWeight α)) :=
  isBergmanRKHS_diskWeightMeasure (standardRadialWeight α)

/-- Isometric equivalence identifying `DiskMeasureBergmanSpace 2 w` with
`MeasureBergmanSpace (diskWeightMeasure w)` whenever `[IsAdmissibleDiskWeight w]` and
`[IsBergmanRKHS (diskWeightMeasure w)]`. -/
def equivMeasureBergmanLI (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w]
    [IsBergmanRKHS (diskWeightMeasure w)] :
    DiskMeasureBergmanSpace 2 w ≃ₗᵢ[ℂ] MeasureBergmanSpace (diskWeightMeasure w) where
  toLinearEquiv := equivMeasureBergman w
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖equivMeasureBergman w f‖ ^ 2 = ‖f‖ ^ 2
    rw [MeasureBergmanSpace.norm_sq_eq_integral, norm_sq_eq_integral]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [equivMeasureBergman_apply])

@[simp, grind =]
theorem equivMeasureBergmanLI_apply (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w]
    [IsBergmanRKHS (diskWeightMeasure w)] (f : DiskMeasureBergmanSpace 2 w) (z : ℂ) :
    equivMeasureBergmanLI w f z = f z := by rfl

@[simp, grind =]
theorem equivMeasureBergmanLI_symm_apply (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w]
    [IsBergmanRKHS (diskWeightMeasure w)] (g : MeasureBergmanSpace (diskWeightMeasure w))
    (z : ℂ) :
    (equivMeasureBergmanLI w).symm g z = g z := by rfl

/-- Under `[IsAdmissibleDiskWeight w]` and `[IsBergmanRKHS (diskWeightMeasure w)]`, the
analytic reproducing kernel of `DiskMeasureBergmanSpace 2 w` coincides with
`Complex.measureBergmanKernel (diskWeightMeasure w)`. -/
theorem analyticReproducingKernel_eq_measureBergmanKernel (w : ℂ → ℝ≥0∞)
    [IsAdmissibleDiskWeight w] [IsBergmanRKHS (diskWeightMeasure w)] (z ζ : ℂ) :
    analyticReproducingKernel w z ζ = measureBergmanKernel (diskWeightMeasure w) ζ z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · refine (measureBergmanKernel_eq_of_mem_of_reproducing (μ := diskWeightMeasure w)
        (k := fun u v ↦ analyticReproducingKernel w v u) z
        (analyticReproducingKernel w z).differentiableOn ?_ (fun f ↦ ?_) ζ hζ).symm
      · simpa only [ENNReal.ofReal_ofNat] using (analyticReproducingKernel w z).memLp
      · let F : DiskMeasureBergmanSpace 2 w := (equivMeasureBergman w).symm f
        have hrep := inner_analyticReproducingKernel_left hz F
        rw [inner_def] at hrep
        have hFz : F z = f z := equivMeasureBergman_symm_apply w f z
        rw [hFz] at hrep
        rw [← hrep]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [equivMeasureBergman_symm_apply, mul_comm]
    · rw [(analyticReproducingKernel w z).eq_zero_of_notMem hζ,
        measureBergmanKernel_of_notMem_left _ hζ z]
  · rw [analyticReproducingKernel_of_notMem w hz, measureBergmanKernel_of_notMem_right _ ζ hz,
      zero_apply]

@[simp, grind =]
theorem equivMeasureBergman_monomialStandardRadial (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    equivMeasureBergman (standardRadialWeight α) (monomialStandardRadial α n) =
      MeasureBergmanSpace.monomial (diskWeightMeasure (standardRadialWeight α)) n := by
  ext z hz
  rw [equivMeasureBergman_apply, monomialStandardRadial_apply_of_mem α n hz,
    MeasureBergmanSpace.monomial_apply_of_mem _ _ hz]

end DiskMeasureBergmanSpace

namespace DiskMeasureHarmonicBergmanSpace

/-- In `DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)`, every holomorphic function `g`
vanishing at `0` is orthogonal to the complex conjugate of every holomorphic function `h`. -/
theorem inner_toHarmonic_conj_eq_zero (α : ℝ) [Fact (-1 < α)]
    {g h : DiskMeasureBergmanSpace 2 (standardRadialWeight α)} (hg0 : g 0 = 0) :
    ⟪g.toHarmonic, h.toHarmonic.«conj»⟫_ℂ = 0 := by
  rw [inner_def]
  have hint : Integrable (fun z ↦ g z * h z) (diskWeightMeasure (standardRadialWeight α)) := by
    have hi := integrable_star_mul g.toHarmonic h.toHarmonic.«conj»
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp hi).congr
      (Eventually.of_forall fun z ↦ ?_)
    simp
  have hharm : HarmonicOnNhd (fun z ↦ g z * h z) (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((g.analyticOnNhd z hz).mul (h.analyticOnNhd z hz)).harmonicAt
  have heq : (∫ z, star (g.toHarmonic z) * h.toHarmonic.«conj» z
      ∂diskWeightMeasure (standardRadialWeight α)) =
      star (∫ z, g z * h z ∂diskWeightMeasure (standardRadialWeight α)) := by
    rw [Complex.star_def, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
  rw [heq, integral_standardRadialWeight_eq_eval_zero α hharm hint, hg0, zero_mul, star_zero]

/-- **Orthogonal Decomposition of Harmonic Bergman Spaces**: for `-1 < α`, every
`f : DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)` decomposes as
`f = g.toHarmonic + h.toHarmonic.conj` with
`g, h : DiskMeasureBergmanSpace 2 (standardRadialWeight α)`, `g 0 = 0`,
`⟪g.toHarmonic, h.toHarmonic.conj⟫_ℂ = 0`, and `‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖h‖ ^ 2`. -/
theorem exists_orthogonal_decomposition (α : ℝ) [Fact (-1 < α)]
    (f : DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)) :
    ∃ g h : DiskMeasureBergmanSpace 2 (standardRadialWeight α),
      g 0 = 0 ∧ f = g.toHarmonic + h.toHarmonic.«conj» ∧
      ⟪g.toHarmonic, h.toHarmonic.«conj»⟫_ℂ = 0 ∧ ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
  obtain ⟨F₁, hF₁, hF₁_eq⟩ :=
    (f.harmonicOnNhd.comp_CLM Complex.reCLM).exists_analyticOnNhd_ball_re_eq
  obtain ⟨F₂, hF₂, hF₂_eq⟩ :=
    (f.harmonicOnNhd.comp_CLM Complex.imCLM).exists_analyticOnNhd_ball_re_eq
  set G₀ : ℂ → ℂ := fun z ↦ (F₁ z + Complex.I * F₂ z) * (2 : ℂ)⁻¹
  set H₀ : ℂ → ℂ := fun z ↦ (F₁ z - Complex.I * F₂ z) * (2 : ℂ)⁻¹
  set G : ℂ → ℂ := fun z ↦ G₀ z - G₀ 0
  set H : ℂ → ℂ := fun z ↦ H₀ z + star (G₀ 0)
  have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) :=
    fun z hz ↦ (((hF₁ z hz).add (analyticAt_const.mul (hF₂ z hz))).mul analyticAt_const).sub
      analyticAt_const
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
    fun z hz ↦ (((hF₁ z hz).sub (analyticAt_const.mul (hF₂ z hz))).mul analyticAt_const).add
      analyticAt_const
  have hG0 : G 0 = 0 := sub_self _
  have hdecomp : ∀ z ∈ ball (0 : ℂ) 1, f z = G z + star (H z) := fun z hz ↦ by
    have h1 : (F₁ z).re = (f z).re := hF₁_eq hz
    have h2 : (F₂ z).re = (f z).im := hF₂_eq hz
    have htwo : ((2 : ℂ)⁻¹).re = 2⁻¹ ∧ ((2 : ℂ)⁻¹).im = 0 := by norm_num
    apply Complex.ext
    · simp only [G, H, G₀, H₀, add_re, sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
        star_def, conj_re, htwo.1, htwo.2, mul_zero, sub_zero]
      linarith
    · simp only [G, H, G₀, H₀, add_im, sub_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
        star_def, conj_im, htwo.1, htwo.2, mul_zero]
      linarith
  have hcircle : ∀ r ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r =
        Real.circleAverage (fun z ↦ ‖G z‖ ^ 2) 0 r +
          Real.circleAverage (fun z ↦ ‖H z‖ ^ 2) 0 r := fun r ⟨hr0, hr1⟩ ↦ by
    have hcb : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr0]; exact closedBall_subset_ball hr1
    have hciG : CircleIntegrable (fun z ↦ ‖G z‖ ^ 2) 0 r :=
      ((continuous_norm.comp_continuousOn (hG_an.continuousOn.mono
        (sphere_subset_closedBall.trans hcb))).pow 2).circleIntegrable'
    have hciH : CircleIntegrable (fun z ↦ ‖H z‖ ^ 2) 0 r :=
      ((continuous_norm.comp_continuousOn (hH_an.continuousOn.mono
        (sphere_subset_closedBall.trans hcb))).pow 2).circleIntegrable'
    have hciGH : CircleIntegrable (fun z ↦ 2 * (G z * H z).re) 0 r :=
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((hG_an.continuousOn.mono (sphere_subset_closedBall.trans hcb)).mul
          (hH_an.continuousOn.mono (sphere_subset_closedBall.trans hcb))))).circleIntegrable'
    have hpt : Set.EqOn (fun z ↦ ‖f z‖ ^ 2)
        (fun z ↦ (‖G z‖ ^ 2 + ‖H z‖ ^ 2) + 2 * (G z * H z).re) (sphere (0 : ℂ) |r|) := by
      intro z hz
      dsimp only
      rw [hdecomp z (hcb (sphere_subset_closedBall hz))]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_conj,
        Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hcross : Real.circleAverage (fun z ↦ 2 * (G z * H z).re) 0 r = 0 := by
      have hGH_harm : HarmonicOnNhd (fun z ↦ (G z * H z).re) (closedBall (0 : ℂ) |r|) :=
        fun z hz ↦ ((hG_an z (hcb hz)).mul (hH_an z (hcb hz))).harmonicAt_re
      rw [show (fun z ↦ 2 * (G z * H z).re) = fun z ↦ (2 : ℝ) • (G z * H z).re from rfl,
        Real.circleAverage_fun_smul, hGH_harm.circleAverage_eq, hG0, zero_mul, zero_re, smul_zero]
    have hadd1 : Real.circleAverage
        (fun z ↦ (‖G z‖ ^ 2 + ‖H z‖ ^ 2) + 2 * (G z * H z).re) 0 r =
        Real.circleAverage (fun z ↦ ‖G z‖ ^ 2 + ‖H z‖ ^ 2) 0 r +
          Real.circleAverage (fun z ↦ 2 * (G z * H z).re) 0 r :=
      Real.circleAverage_fun_add (c := (0 : ℂ)) (R := r) (hciG.add hciH) hciGH
    have hadd2 := Real.circleAverage_fun_add (c := (0 : ℂ)) (R := r) hciG hciH
    rw [Real.circleAverage_congr_sphere hpt, hadd1, hadd2, hcross, add_zero]
  have hmem_of_le : ∀ {U : ℂ → ℂ}, AnalyticOnNhd ℂ U (ball (0 : ℂ) 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖U z‖ ^ 2) 0 r ≤
        Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) →
      MemLp U (ENNReal.ofReal 2) (diskWeightMeasure (standardRadialWeight α)) := by
    intro U hU_an hU_le
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_diskWeightMeasure_of_continuousOn _ hU_an.continuousOn)).mpr ?_
    rw [integrable_standardRadialWeight_iff α, integrable_weightedDiskAreaMeasure_iff]
    have hsm : AEStronglyMeasurable (fun z ↦ ((1 - ‖z‖ ^ 2) ^ α) • ‖U z‖ ^ 2) diskAreaMeasure :=
      (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).rpow_const fun z hz ↦
          Or.inl (by have hz1 := mem_ball_zero_iff.mp hz; change (1 : ℝ) - ‖z‖ ^ 2 ≠ 0
                     nlinarith [norm_nonneg z]))).smul
        (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
          ((continuous_norm.comp_continuousOn hU_an.continuousOn).pow 2))
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral]
    have hf_rad : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α *
        Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) (Ioo (0 : ℝ) 1) volume :=
      integrableOn_radial_circleAverage_weighted
        ((integrable_standardRadialWeight_iff α).mp f.integrable_norm_sq)
    have hlint : ∫⁻ z, ‖((1 - ‖z‖ ^ 2) ^ α) • ‖U z‖ ^ 2‖ₑ ∂diskAreaMeasure ≤
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
          Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
      set hU : ℂ → ℝ≥0∞ :=
        (ball (0 : ℂ) 1).indicator fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α * ‖U w‖ ^ 2)
      have hhU_meas : Measurable hU := by
        classical
        have hreal_cont : ContinuousOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ α * ‖U w‖ ^ 2)
            (ball (0 : ℂ) 1) :=
          ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).rpow_const fun z hz ↦
            Or.inl (by
              have hz1 := mem_ball_zero_iff.mp hz
              change (1 : ℝ) - ‖z‖ ^ 2 ≠ 0
              nlinarith [norm_nonneg z])).mul
            ((continuous_norm.comp_continuousOn hU_an.continuousOn).pow 2)
        dsimp only [hU]
        rw [← Set.piecewise_eq_indicator]
        exact (ENNReal.continuous_ofReal.comp_continuousOn hreal_cont).measurable_piecewise
          continuousOn_const isOpen_ball.measurableSet
      have hae_eq : (fun z ↦ ‖((1 - ‖z‖ ^ 2) ^ α) • ‖U z‖ ^ 2‖ₑ) =ᵐ[diskAreaMeasure] hU := by
        filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
        have h1z : 0 ≤ (1 - ‖z‖ ^ 2) ^ α :=
          Real.rpow_nonneg (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) α
        change _ = (ball (0 : ℂ) 1).indicator _ z
        rw [indicator_of_mem hz, smul_eq_mul, Real.eNorm_eq_ofReal (mul_nonneg h1z (sq_nonneg _))]
      rw [lintegral_congr_ae hae_eq, lintegral_diskAreaMeasure_eq_polar hU hhU_meas,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r ⟨hr0, hr1⟩ ↦ ?_)
      have h1r : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
      have hcb : closedBall (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
        rw [abs_of_pos hr0]; exact closedBall_subset_ball hr1
      have hU_cont_θ : Continuous (fun θ : ℝ ↦ ‖U (circleMap 0 r θ)‖ ^ 2) :=
        (continuous_norm.comp ((hU_an.continuousOn.mono hcb).comp_continuous
          (continuous_circleMap 0 r) fun θ ↦ by
            rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr0])).pow 2
      have hθ_int : ∫⁻ θ in Ioo (-Real.pi) Real.pi, hU (circleMap 0 r θ) =
          ENNReal.ofReal ((1 - r ^ 2) ^ α * (2 * Real.pi *
            Real.circleAverage (fun z ↦ ‖U z‖ ^ 2) 0 r)) := by
        have hpt : ∀ θ : ℝ, hU (circleMap 0 r θ) =
            ENNReal.ofReal ((1 - r ^ 2) ^ α * ‖U (circleMap 0 r θ)‖ ^ 2) := fun θ ↦ by
          have hm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
          change (ball (0 : ℂ) 1).indicator _ _ = _
          rw [indicator_of_mem hm, norm_circleMap_zero, abs_of_pos hr0]
        simp_rw [hpt]
        have hintθ : IntegrableOn (fun θ : ℝ ↦ (1 - r ^ 2) ^ α * ‖U (circleMap 0 r θ)‖ ^ 2)
            (Ioo (-Real.pi) Real.pi) volume :=
          (continuous_const.mul hU_cont_θ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hintθ
          (Eventually.of_forall fun _ ↦ mul_nonneg h1r (sq_nonneg _)),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_const_mul]
        have hper : Function.Periodic (fun θ ↦ ‖U (circleMap 0 r θ)‖ ^ 2) (2 * Real.pi) := by
          intro θ; dsimp only; rw [periodic_circleMap]
        have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
        rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
        rw [hshift, Real.circleAverage_def, smul_eq_mul,
          mul_inv_cancel_left₀ Real.two_pi_pos.ne']
      rw [hθ_int, ← ENNReal.ofReal_mul hr0.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsimp : Real.pi⁻¹ * (r * ((1 - r ^ 2) ^ α *
          (2 * Real.pi * Real.circleAverage (fun z ↦ ‖U z‖ ^ 2) 0 r))) =
          2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖U z‖ ^ 2) 0 r := by
        field_simp [Real.pi_pos.ne']
      rw [hsimp]
      exact mul_le_mul_of_nonneg_left (hU_le r ⟨hr0, hr1⟩) (by positivity)
    exact hlint.trans_lt (by
      have hfin := hf_rad.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo
        (Eventually.of_forall fun r ⟨hr0, hr1⟩ ↦ ?_)) hfin
      have hnonneg : 0 ≤ 2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr0.le)
          (Real.rpow_nonneg (by nlinarith) α))
          (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Real.eNorm_eq_ofReal hnonneg])
  have hG_mem : MemLp G (ENNReal.ofReal 2) (diskWeightMeasure (standardRadialWeight α)) :=
    hmem_of_le hG_an fun r hr ↦ by
      rw [hcircle r hr]
      linarith [Real.circleAverage_nonneg_of_nonneg (c := (0 : ℂ)) (R := r)
        (f := fun z ↦ ‖H z‖ ^ 2) fun _ _ ↦ sq_nonneg _]
  have hH_mem : MemLp H (ENNReal.ofReal 2) (diskWeightMeasure (standardRadialWeight α)) :=
    hmem_of_le hH_an fun r hr ↦ by
      rw [hcircle r hr]
      linarith [Real.circleAverage_nonneg_of_nonneg (c := (0 : ℂ)) (R := r)
        (f := fun z ↦ ‖G z‖ ^ 2) fun _ _ ↦ sq_nonneg _]
  let g : DiskMeasureBergmanSpace 2 (standardRadialWeight α) :=
    DiskMeasureBergmanSpace.mkOfDifferentiableOn 2 _ G hG_an.differentiableOn hG_mem
  let h : DiskMeasureBergmanSpace 2 (standardRadialWeight α) :=
    DiskMeasureBergmanSpace.mkOfDifferentiableOn 2 _ H hH_an.differentiableOn hH_mem
  have hg0 : g 0 = 0 := by
    rw [DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _
      (mem_ball_self zero_lt_one), hG0]
  have hfg : f = g.toHarmonic + h.toHarmonic.«conj» := by
    ext z hz
    simp only [add_apply, DiskMeasureBergmanSpace.toHarmonic_apply, conj_apply, g, h,
      DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
    exact hdecomp z hz
  have horth : ⟪g.toHarmonic, h.toHarmonic.«conj»⟫_ℂ = 0 := inner_toHarmonic_conj_eq_zero α hg0
  have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖h‖ ^ 2 := by
    rw [hfg, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
      DiskMeasureBergmanSpace.norm_toHarmonic, norm_conj, DiskMeasureBergmanSpace.norm_toHarmonic]
  exact ⟨g, h, hg0, hfg, horth, hpyth⟩

/-- Uniqueness of the orthogonal decomposition `f = g.toHarmonic + h.toHarmonic.conj` with
`g 0 = 0` in `DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)`. -/
theorem orthogonal_decomposition_unique (α : ℝ) [Fact (-1 < α)]
    {g₁ g₂ h₁ h₂ : DiskMeasureBergmanSpace 2 (standardRadialWeight α)}
    (hg₁ : g₁ 0 = 0) (hg₂ : g₂ 0 = 0)
    (heq : g₁.toHarmonic + h₁.toHarmonic.«conj» = g₂.toHarmonic + h₂.toHarmonic.«conj») :
    g₁ = g₂ ∧ h₁ = h₂ := by
  have hdiff : (g₁ - g₂).toHarmonic + (h₁ - h₂).toHarmonic.«conj» = 0 := by
    rw [DiskMeasureBergmanSpace.toHarmonic_sub, DiskMeasureBergmanSpace.toHarmonic_sub, conj_sub]
    calc g₁.toHarmonic - g₂.toHarmonic + (h₁.toHarmonic.«conj» - h₂.toHarmonic.«conj»)
        = (g₁.toHarmonic + h₁.toHarmonic.«conj») - (g₂.toHarmonic + h₂.toHarmonic.«conj») := by
            abel
      _ = 0 := sub_eq_zero.mpr heq
  have horth : ⟪(g₁ - g₂).toHarmonic, (h₁ - h₂).toHarmonic.«conj»⟫_ℂ = 0 :=
    inner_toHarmonic_conj_eq_zero α (by simp [hg₁, hg₂])
  have hsq : ‖g₁ - g₂‖ ^ 2 + ‖h₁ - h₂‖ ^ 2 = 0 := by
    have h0 : ‖(g₁ - g₂).toHarmonic + (h₁ - h₂).toHarmonic.«conj»‖ ^ 2 = 0 := by
      rw [hdiff, norm_zero, sq, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
      DiskMeasureBergmanSpace.norm_toHarmonic, norm_conj,
      DiskMeasureBergmanSpace.norm_toHarmonic] at h0
    exact h0
  have hg_zero : ‖g₁ - g₂‖ = 0 := by nlinarith [sq_nonneg ‖g₁ - g₂‖, sq_nonneg ‖h₁ - h₂‖]
  have hh_zero : ‖h₁ - h₂‖ = 0 := by nlinarith [sq_nonneg ‖g₁ - g₂‖, sq_nonneg ‖h₁ - h₂‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hg_zero), sub_eq_zero.mp (norm_eq_zero.mp hh_zero)⟩

/-- Necessity of the origin normalization `g 0 = 0` in `orthogonal_decomposition_unique`:
without `g 0 = 0`, the constant function `1` admits two distinct decompositions
`1 + conj 0 = 0 + conj 1` in `DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)`. -/
theorem exists_ne_decomposition_without_zero_norm (α : ℝ) [Fact (-1 < α)] :
    ∃ g₁ g₂ h₁ h₂ : DiskMeasureBergmanSpace 2 (standardRadialWeight α),
      g₁ ≠ g₂ ∧ h₁ ≠ h₂ ∧
      g₁.toHarmonic + h₁.toHarmonic.«conj» = g₂.toHarmonic + h₂.toHarmonic.«conj» := by
  refine ⟨DiskMeasureBergmanSpace.monomialStandardRadial α 0, 0, 0,
    DiskMeasureBergmanSpace.monomialStandardRadial α 0, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun u : DiskMeasureBergmanSpace 2 (standardRadialWeight α) ↦ u 0) h
    simp [mem_ball_self zero_lt_one] at h0
  · intro h
    have h0 := congrArg (fun u : DiskMeasureBergmanSpace 2 (standardRadialWeight α) ↦ u 0) h
    simp [mem_ball_self zero_lt_one] at h0
  · ext z hz
    simp [hz]

end DiskMeasureHarmonicBergmanSpace

end Complex
