module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Pullback
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Coupling
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Integral Operators and Operator Norm of Symmetric Kernels and Graphons

Every bounded symmetric kernel `K : SymmKernel Ω μ` on a finite measure space `(Ω, μ)` induces a
self-adjoint bounded linear integral operator `symmKernelOp K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` acting by
`(T_K f)(x) = ∫ y, K x y * f y ∂μ`. For a graphon `W : Graphon Ω μ` on a probability space, this
yields `graphonOp W` and its `L² → L²` operator norm `graphonOpNorm W ∈ [0, 1]`.

## Main definitions

- `DenseGraphLimits.symmKernelOp`: the `L² → L²` integral operator of a symmetric kernel.
- `DenseGraphLimits.graphonOp`: the `L² → L²` integral operator of a graphon.
- `DenseGraphLimits.graphonOpNorm`: the `L² → L²` operator norm `‖graphonOp W‖`.
- `DenseGraphLimits.graphonOpNormOnSpace`: the quotient lift to `GraphonSpace Ω μ`.
- `DenseGraphLimits.graphonOpNormBCF`: the bounded continuous function on `GraphonSpace Ω μ`.

## Main results

- `DenseGraphLimits.adjoint_symmKernelOp`: self-adjointness of `symmKernelOp K`.
- `DenseGraphLimits.norm_symmKernelOp_le_cutNorm`: cut-norm bound
  `‖symmKernelOp K‖ ≤ 6 * (cutNorm μ K) ^ (1 / 3 : ℝ)` for `|K| ≤ 1`.
- `DenseGraphLimits.graphonOpNorm_comap`: invariance under measure-preserving pullbacks.
- `DenseGraphLimits.abs_graphonOpNorm_sub_le_cutDist`: Hölder-`1/3` continuity in `cutDist`.
- `DenseGraphLimits.continuous_graphonOpNormOnSpace`: continuity on `GraphonSpace Ω μ`.
- `DenseGraphLimits.graphonOpNorm_finiteGraphGraphonOnFin`,
  `DenseGraphLimits.graphonOpNorm_finiteGraphGraphon`,
  `DenseGraphLimits.graphonOpNorm_finiteGraphGraphon_eq_adjEigenvalues_zero`: spectral bridge
  identifying the step-graphon operator norm with `ρ(G) / n = λ₁(G) / n`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open TauCeti TauCeti.DenseGraphLimits
open scoped ENNReal NNReal unitInterval RealInnerProductSpace BoundedContinuousFunction

namespace DenseGraphLimits

section IntegralOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def kernelCLM (K : SymmKernel Ω μ) (x y : Ω) : ℝ →L[ℝ] ℝ :=
  K x y • ContinuousLinearMap.id ℝ ℝ

private lemma kernelCLM_aestronglyMeasurable (K : SymmKernel Ω μ) :
    AEStronglyMeasurable (Function.uncurry (kernelCLM K)) (μ.prod μ) :=
  (continuous_id.smul continuous_const).comp_aestronglyMeasurable
    K.measurable.aestronglyMeasurable

private lemma enorm_kernelCLM (K : SymmKernel Ω μ) (x y : Ω) : ‖kernelCLM K x y‖ₑ = ‖K x y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, kernelCLM, norm_smul, ContinuousLinearMap.norm_id, mul_one]

private lemma lintegral_enorm_kernelCLM_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    {C : ℝ} (hK : ∀ x y, |K x y| ≤ C) (x : Ω) :
    ∫⁻ y, ‖kernelCLM K x y‖ₑ ∂μ ≤ ((C.toNNReal * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  calc ∫⁻ y, ‖kernelCLM K x y‖ₑ ∂μ = ∫⁻ y, ‖K x y‖ₑ ∂μ := by simp [enorm_kernelCLM]
    _ ≤ ∫⁻ _y, (C.toNNReal : ℝ≥0∞) ∂μ := lintegral_mono fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hK x y)
    _ = ((C.toNNReal * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        simp [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]

private lemma lintegral_enorm_kernelCLM_col_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    {C : ℝ} (hK : ∀ x y, |K x y| ≤ C) (y : Ω) :
    ∫⁻ x, ‖kernelCLM K x y‖ₑ ∂μ ≤ ((C.toNNReal * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  have hsymm : ∀ x, ‖kernelCLM K x y‖ₑ = ‖kernelCLM K y x‖ₑ := fun x ↦ by
    rw [enorm_kernelCLM, enorm_kernelCLM, K.symm x y]
  simp_rw [hsymm]; exact lintegral_enorm_kernelCLM_le K hK y

private lemma opNorm_comp_comp_le {E F G H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (A : G →L[ℝ] H) (B : F →L[ℝ] G) (C : E →L[ℝ] F) (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖A ∘L B ∘L C‖ ≤ ‖B‖ := by
  calc ‖A ∘L B ∘L C‖ ≤ ‖A‖ * ‖B ∘L C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * 1) := by gcongr
    _ = ‖B‖ := by ring

/-- The `L²(Ω, μ) → L²(Ω, μ)` Hilbert–Schmidt integral operator induced by a bounded symmetric
kernel `K : SymmKernel Ω μ` on a finite measure space `(Ω, μ)`, acting a.e. by
`f ↦ (x ↦ ∫ y, K x y * f y ∂μ)`. -/
def symmKernelOp [IsFiniteMeasure μ] (K : SymmKernel Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  integralOperatorLp (kernelCLM K) 2 (kernelCLM_aestronglyMeasurable K)
    (Eventually.of_forall (lintegral_enorm_kernelCLM_le K K.exists_bound.choose_spec))
    (Eventually.of_forall (lintegral_enorm_kernelCLM_col_le K K.exists_bound.choose_spec))

/-- Almost everywhere, `symmKernelOp K f` evaluates to `x ↦ ∫ y, K x y * f y ∂μ`. -/
theorem coeFn_symmKernelOp [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (f : Lp ℝ 2 μ) :
    (symmKernelOp K f : Ω → ℝ) =ᵐ[μ] fun x ↦ ∫ y, K x y * f y ∂μ := by
  simpa [symmKernelOp, kernelCLM] using
    coeFn_integralOperatorLp (K := kernelCLM K) (p := 2)
      (hK := kernelCLM_aestronglyMeasurable K)
      (hA := Eventually.of_forall (lintegral_enorm_kernelCLM_le K K.exists_bound.choose_spec))
      (hB := Eventually.of_forall
        (lintegral_enorm_kernelCLM_col_le K K.exists_bound.choose_spec)) f

/-- Characterization of equality `symmKernelOp K f = g` via the a.e. integral formula. -/
theorem symmKernelOp_eq_iff [IsFiniteMeasure μ] (K : SymmKernel Ω μ) {f g : Lp ℝ 2 μ} :
    symmKernelOp K f = g ↔ (fun x ↦ ∫ y, K x y * f y ∂μ) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (coeFn_symmKernelOp K f).symm, fun h ↦ Lp.ext ((coeFn_symmKernelOp K f).trans h)⟩

/-- Schur's test bound for `symmKernelOp K` from any uniform pointwise bound `|K x y| ≤ C`. -/
theorem norm_symmKernelOp_le_of_bound [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    {C : ℝ} (hC : 0 ≤ C) (hK : ∀ x y, |K x y| ≤ C) :
    ‖symmKernelOp K‖ ≤ C * μ.real Set.univ := by
  let B : ℝ≥0 := C.toNNReal * (μ Set.univ).toNNReal
  have hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖kernelCLM K x y‖ₑ ∂μ ≤ B :=
    Eventually.of_forall (lintegral_enorm_kernelCLM_le K hK)
  have hB : ∀ᵐ y ∂μ, ∫⁻ x, ‖kernelCLM K x y‖ₑ ∂μ ≤ B :=
    Eventually.of_forall (lintegral_enorm_kernelCLM_col_le K hK)
  let T := integralOperatorLp (kernelCLM K) 2 (kernelCLM_aestronglyMeasurable K) hA hB
  have hEq : symmKernelOp K = T := ContinuousLinearMap.ext fun f ↦ Lp.ext <|
    (coeFn_symmKernelOp K f).trans (coeFn_integralOperatorLp (hA := hA) (hB := hB) f).symm
  rw [hEq]
  refine (norm_integralOperatorLp_le_max (hA := hA) (hB := hB)).trans_eq ?_
  rw [max_self, NNReal.coe_mul, Real.coe_toNNReal C hC, Measure.real]; rfl

/-- The zero symmetric kernel induces the zero integral operator. -/
@[simp]
theorem symmKernelOp_zero [IsFiniteMeasure μ] : symmKernelOp (0 : SymmKernel Ω μ) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ (symmKernelOp_eq_iff (0 : SymmKernel Ω μ)).2 ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  change ∫ y, (0 : SymmKernel Ω μ) x y * f y ∂μ = ((0 : Lp ℝ 2 μ) : Ω → ℝ) x
  rw [hx, Pi.zero_apply]; simp [SymmKernel.coe_zero]

/-- The integral operator of a difference of symmetric kernels is the difference of their
operators. -/
theorem symmKernelOp_sub [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    symmKernelOp (K - L) = symmKernelOp K - symmKernelOp L := by
  refine ContinuousLinearMap.ext fun f ↦ (symmKernelOp_eq_iff (K - L)).2 ?_
  have hint : ∀ (M : SymmKernel Ω μ) (x : Ω), Integrable (fun y ↦ M x y * f y) μ := fun M x ↦ by
    obtain ⟨C, hC⟩ := M.exists_bound
    refine (((Lp.memLp f).integrable one_le_two).norm.const_mul (max C 0)).mono'
      ((M.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC x y).trans (le_max_left _ _)) (abs_nonneg _)
  filter_upwards [Lp.coeFn_sub (symmKernelOp K f) (symmKernelOp L f),
    coeFn_symmKernelOp K f, coeFn_symmKernelOp L f] with x hsub hK hL
  change ∫ y, (K - L) x y * f y ∂μ = ((symmKernelOp K f - symmKernelOp L f : Lp ℝ 2 μ) : Ω → ℝ) x
  rw [hsub, Pi.sub_apply, hK, hL, ← integral_sub (hint K x) (hint L x)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [SymmKernel.coe_sub, sub_mul])

/-- The integral operator of a negated symmetric kernel is the negation of its operator. -/
theorem symmKernelOp_neg [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    symmKernelOp (-K) = -symmKernelOp K := by simpa using symmKernelOp_sub (0 : SymmKernel Ω μ) K

/-- The integral operator of a sum of symmetric kernels is the sum of their operators. -/
theorem symmKernelOp_add [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    symmKernelOp (K + L) = symmKernelOp K + symmKernelOp L := by
  simpa [sub_neg_eq_add, symmKernelOp_neg] using symmKernelOp_sub K (-L)

/-- The integral operator scales linearly with the kernel. -/
theorem symmKernelOp_smul [IsFiniteMeasure μ] (c : ℝ) (K : SymmKernel Ω μ) :
    symmKernelOp (c • K) = c • symmKernelOp K := by
  refine ContinuousLinearMap.ext fun f ↦ (symmKernelOp_eq_iff (c • K)).2 ?_
  filter_upwards [Lp.coeFn_smul c (symmKernelOp K f), coeFn_symmKernelOp K f] with x hsmul hK
  change ∫ y, (c • K) x y * f y ∂μ = ((c • (symmKernelOp K f) : Lp ℝ 2 μ) : Ω → ℝ) x
  rw [hsmul, Pi.smul_apply, hK, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [SymmKernel.coe_smul, mul_assoc])

private lemma integrable_symmKernel_mul_prod [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f g : Lp ℝ 2 μ) :
    Integrable (fun p : Ω × Ω ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  refine ((((Lp.memLp g).integrable one_le_two).abs.mul_prod
    ((Lp.memLp f).integrable one_le_two).abs).const_mul (max C 0)).mono'
    (((K.measurable.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable g).comp_fst)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |K p.1 p.2| * |f p.2| * |g p.1| ≤ max C 0 * |f p.2| * |g p.1| := by
        gcongr; exact (hC p.1 p.2).trans (le_max_left _ _)
    _ = max C 0 * (|g p.1| * |f p.2|) := by ring

/-- Bilinear product-integral formula for `⟪symmKernelOp K f, g⟫`. -/
theorem inner_symmKernelOp_eq_prod [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (f g : Lp ℝ 2 μ) :
    ⟪symmKernelOp K f, g⟫ = ∫ p : Ω × Ω, K p.1 p.2 * f p.2 * g p.1 ∂(μ.prod μ) := by
  rw [L2.inner_def]
  have h1 : ∫ x, ⟪(symmKernelOp K f) x, g x⟫ ∂μ = ∫ x, (∫ y, K x y * f y ∂μ) * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_symmKernelOp K f] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [h1, integral_prod _ (integrable_symmKernel_mul_prod K f g)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (integral_mul_const _ _).symm)

/-- Every symmetric kernel induces a self-adjoint operator on `L²(Ω, μ)`. -/
theorem adjoint_symmKernelOp [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    (symmKernelOp K).adjoint = symmKernelOp K := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_symmKernelOp_eq_prod,
    real_inner_comm, inner_symmKernelOp_eq_prod,
    integral_prod _ (integrable_symmKernel_mul_prod K g f),
    integral_prod_symm _ (integrable_symmKernel_mul_prod K f g)]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ integral_congr_ae <|
    Eventually.of_forall fun y ↦ by dsimp only; rw [K.symm y x]; ring

/-- The `L²(Ω, μ) → L²(Ω, μ)` integral operator of a graphon `W : Graphon Ω μ`. -/
def graphonOp [IsProbabilityMeasure μ] (W : Graphon Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  symmKernelOp W.toSymmKernel

/-- Definitional expansion of `graphonOp`. -/
theorem graphonOp_def [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    graphonOp W = symmKernelOp W.toSymmKernel := by rfl

/-- Almost everywhere, `graphonOp W f` evaluates to `x ↦ ∫ y, W x y * f y ∂μ`. -/
theorem coeFn_graphonOp [IsProbabilityMeasure μ] (W : Graphon Ω μ) (f : Lp ℝ 2 μ) :
    (graphonOp W f : Ω → ℝ) =ᵐ[μ] fun x ↦ ∫ y, W x y * f y ∂μ := by
  simpa [graphonOp_def, Graphon.coe_toSymmKernel] using coeFn_symmKernelOp W.toSymmKernel f

/-- Every graphon integral operator has `L² → L²` operator norm at most `1`. -/
theorem norm_graphonOp_le_one [IsProbabilityMeasure μ] (W : Graphon Ω μ) : ‖graphonOp W‖ ≤ 1 := by
  have hK : ∀ x y, |W.toSymmKernel x y| ≤ 1 := fun x y ↦ by
    rw [Graphon.coe_toSymmKernel, abs_of_nonneg (W.nonneg x y)]; exact W.le_one x y
  simpa [graphonOp_def] using norm_symmKernelOp_le_of_bound W.toSymmKernel zero_le_one hK

/-- The `L² → L²` operator norm of a graphon `W : Graphon Ω μ`. -/
def graphonOpNorm [IsProbabilityMeasure μ] (W : Graphon Ω μ) : ℝ := ‖graphonOp W‖

/-- Definitional expansion of `graphonOpNorm`. -/
theorem graphonOpNorm_def [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    graphonOpNorm W = ‖graphonOp W‖ := by rfl

/-- The operator norm of any graphon is nonnegative. -/
theorem graphonOpNorm_nonneg [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    0 ≤ graphonOpNorm W := norm_nonneg _

/-- The operator norm of any graphon is at most `1`. -/
theorem graphonOpNorm_le_one [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    graphonOpNorm W ≤ 1 := norm_graphonOp_le_one W

/-- The operator norm of the constant graphon `Graphon.const μ p` equals `p`. -/
@[simp]
theorem graphonOpNorm_const [IsProbabilityMeasure μ] (p : I) :
    graphonOpNorm (Graphon.const μ p) = (p : ℝ) := by
  refine le_antisymm ?_ ?_
  · have hK : ∀ x y, |(Graphon.const μ p).toSymmKernel x y| ≤ (p : ℝ) := fun x y ↦ by
      rw [Graphon.coe_toSymmKernel, Graphon.const_apply, abs_of_nonneg p.property.1]
    simpa [graphonOpNorm_def, graphonOp_def] using
      norm_symmKernelOp_le_of_bound (Graphon.const μ p).toSymmKernel p.property.1 hK
  · let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hone_norm : ‖oneLp‖ = 1 := by
      rw [Lp.norm_toLp (fun _ ↦ (1 : ℝ)) (memLp_const 1),
        eLpNorm_const (1 : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero μ)]
      simp
    have hT_one : graphonOp (Graphon.const μ p) oneLp = (p : ℝ) • oneLp := by
      refine Lp.ext ?_
      filter_upwards [coeFn_graphonOp (Graphon.const μ p) oneLp,
        Lp.coeFn_smul (p : ℝ) oneLp, (memLp_const (1 : ℝ)).coeFn_toLp] with x hTx hsmul h1
      rw [hTx, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
      have hInt : ∫ y, Graphon.const μ p x y * oneLp y ∂μ = ∫ _y, (p : ℝ) ∂μ :=
        integral_congr_ae <| (memLp_const (1 : ℝ)).coeFn_toLp.mono fun y hy ↦ by
          dsimp only; rw [Graphon.const_apply, hy, mul_one]
      rw [hInt]; simp
    have hle := (graphonOp (Graphon.const μ p)).le_opNorm oneLp
    rw [hT_one, norm_smul, hone_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg p.property.1] at hle
    simpa [graphonOpNorm_def] using hle

end IntegralOperator

section CutNormAndPullback

variable {Ω Ω' Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

private lemma integral_abs_le_norm_L2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Lp ℝ 2 μ) :
    ∫ x, |f x| ∂μ ≤ ‖f‖ := by
  have h1 : eLpNorm (f : Ω → ℝ) 1 μ ≤ eLpNorm (f : Ω → ℝ) 2 μ := by
    simpa [measure_univ] using eLpNorm_le_eLpNorm_of_exponent_le
      (μ := μ) (f := (f : Ω → ℝ)) (p := 1) (q := 2) (by norm_num)
  have h2 : ∫ x, |f x| ∂μ = (eLpNorm (f : Ω → ℝ) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    simp only [Real.norm_eq_abs]
  rw [h2, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h1

private lemma integrable_abs_indicator {μ : Measure Ω} {h : Ω → ℝ} {A : Set Ω}
    (hh : Measurable h) (hA : MeasurableSet A) (hint : Integrable (fun x ↦ |h x|) μ) :
    Integrable (fun x ↦ |A.indicator h x|) μ :=
  hint.mono' (continuous_abs.measurable.comp (hh.indicator hA)).aestronglyMeasurable <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      by_cases hx : x ∈ A <;> simp [hx]

private lemma abs_integral_prod_kernel_le {μ : Measure Ω} [IsFiniteMeasure μ]
    (K : SymmKernel Ω μ) (hK : ∀ x y, |K x y| ≤ 1) {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu_int : Integrable (fun x ↦ |u x|) μ) (hv_int : Integrable (fun x ↦ |v x|) μ) :
    Integrable (fun p : Ω × Ω ↦ K p.1 p.2 * u p.2 * v p.1) (μ.prod μ) ∧
      |∫ p : Ω × Ω, K p.1 p.2 * u p.2 * v p.1 ∂(μ.prod μ)| ≤
        (∫ x, |v x| ∂μ) * (∫ y, |u y| ∂μ) := by
  have hpw : ∀ p : Ω × Ω, |K p.1 p.2 * u p.2 * v p.1| ≤ |v p.1| * |u p.2| := fun p ↦ by
    rw [abs_mul, abs_mul]
    calc
      |K p.1 p.2| * |u p.2| * |v p.1| ≤ 1 * |u p.2| * |v p.1| := by gcongr; exact hK p.1 p.2
      _ = |v p.1| * |u p.2| := by ring
  have hI : Integrable (fun p : Ω × Ω ↦ K p.1 p.2 * u p.2 * v p.1) (μ.prod μ) :=
    (hv_int.mul_prod hu_int).mono'
      (((K.measurable.aestronglyMeasurable).mul
        hu.aestronglyMeasurable.comp_snd).mul hv.aestronglyMeasurable.comp_fst)
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hpw p)
  refine ⟨hI, abs_integral_le_integral_abs.trans <|
    (integral_mono hI.abs (hv_int.mul_prod hu_int) hpw).trans_eq
      (integral_prod_mul (fun x ↦ |v x|) (fun y ↦ |u y|))⟩

private lemma integral_abs_tail_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Lp ℝ 2 μ} {h₀ : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hh : ‖h‖ ≤ 1)
    (hh_ae : (h : Ω → ℝ) =ᵐ[μ] h₀) (hh₀_meas : Measurable h₀) :
    ∫ x, |({x | |h₀ x| ≤ M}ᶜ.indicator h₀) x| ∂μ ≤ 1 / M := by
  let U : Set Ω := {x | |h₀ x| ≤ M}
  have hU : MeasurableSet U :=
    measurableSet_le (continuous_abs.measurable.comp hh₀_meas) measurable_const
  have hsq_int : Integrable (fun x ↦ (h₀ x) ^ 2) μ := by
    have hinner : Integrable (fun x ↦ ⟪(h : Ω → ℝ) x, (h : Ω → ℝ) x⟫) μ := L2.integrable_inner h h
    exact (by simpa [RCLike.inner_apply, conj_trivial, sq] using hinner :
      Integrable (fun x ↦ (h x) ^ 2) μ).congr (hh_ae.mono fun x hx ↦ by simp [hx])
  have hind_int : Integrable (fun x ↦ |Uᶜ.indicator h₀ x|) μ :=
    integrable_abs_indicator hh₀_meas hU.compl
      (((Lp.memLp h).integrable one_le_two).abs.congr (hh_ae.mono fun x hx ↦ by simp [hx]))
  have hmul : M * ∫ x, |Uᶜ.indicator h₀ x| ∂μ ≤ ∫ x, (h₀ x) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hind_int.const_mul M) hsq_int fun x ↦ ?_
    by_cases hx : x ∈ U
    · simp [hx, sq_nonneg]
    · have hgt : M < |h₀ x| := lt_of_not_ge hx
      simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
      calc M * |h₀ x| ≤ |h₀ x| * |h₀ x| := by gcongr
        _ = (h₀ x) ^ 2 := by rw [← sq, sq_abs]
  have hsq_le : ∫ x, (h₀ x) ^ 2 ∂μ ≤ 1 := by
    have hnorm_sq : ∫ x, (h₀ x) ^ 2 ∂μ = ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hh_ae.mono fun x hx ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [hnorm_sq]; nlinarith [norm_nonneg h]
  rw [le_div_iff₀' hM]
  exact hmul.trans hsq_le

private lemma abs_inner_symmKernelOp_le_split {μ : Measure Ω} [IsProbabilityMeasure μ]
    (K : SymmKernel Ω μ) (hK : ∀ x y, |K x y| ≤ 1)
    {f g : Lp ℝ 2 μ} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) {M : ℝ} (hM : 0 < M) :
    |⟪symmKernelOp K f, g⟫| ≤ 4 * M ^ 2 * cutNorm μ K + 2 / M := by
  let f₀ := (Lp.aestronglyMeasurable f).mk f; let g₀ := (Lp.aestronglyMeasurable g).mk g
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hf_ae : (f : Ω → ℝ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_ae : (g : Ω → ℝ) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  let S : Set Ω := {x | |f₀ x| ≤ M}; let T : Set Ω := {x | |g₀ x| ≤ M}
  have hS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp hf₀_meas)
    measurable_const
  have hT : MeasurableSet T := measurableSet_le (continuous_abs.measurable.comp hg₀_meas)
    measurable_const
  let f₁ := S.indicator f₀; let f₂ := Sᶜ.indicator f₀
  let g₁ := T.indicator g₀; let g₂ := Tᶜ.indicator g₀
  have hf₀_int : Integrable (fun x ↦ |f₀ x|) μ :=
    ((Lp.memLp f).integrable one_le_two).abs.congr (hf_ae.mono fun x hx ↦ by simp [hx])
  have hg₀_int : Integrable (fun x ↦ |g₀ x|) μ :=
    ((Lp.memLp g).integrable one_le_two).abs.congr (hg_ae.mono fun x hx ↦ by simp [hx])
  have hf₁_int := integrable_abs_indicator hf₀_meas hS hf₀_int
  have hEq : ⟪symmKernelOp K f, g⟫ = ∫ p : Ω × Ω, K p.1 p.2 * f₀ p.2 * g₀ p.1 ∂(μ.prod μ) := by
    rw [inner_symmKernelOp_eq_prod]
    exact integral_congr_ae <| ((Measure.quasiMeasurePreserving_snd.ae hf_ae).and
      (Measure.quasiMeasurePreserving_fst.ae hg_ae)).mono fun p ⟨hpf, hpg⟩ ↦ by
        dsimp only; rw [hpf, hpg]
  have hsplit : ∀ p : Ω × Ω, K p.1 p.2 * f₀ p.2 * g₀ p.1 =
      (K p.1 p.2 * f₁ p.2 * g₁ p.1 + K p.1 p.2 * f₁ p.2 * g₂ p.1) +
        K p.1 p.2 * f₂ p.2 * g₀ p.1 := fun p ↦ by
    have hfx : f₀ p.2 = f₁ p.2 + f₂ p.2 := by by_cases h : p.2 ∈ S <;> simp [f₁, f₂, h]
    have hgx : g₀ p.1 = g₁ p.1 + g₂ p.1 := by by_cases h : p.1 ∈ T <;> simp [g₁, g₂, h]
    rw [hfx, hgx]; ring
  obtain ⟨hI1, -⟩ := abs_integral_prod_kernel_le K hK (hf₀_meas.indicator hS)
    (hg₀_meas.indicator hT) hf₁_int (integrable_abs_indicator hg₀_meas hT hg₀_int)
  obtain ⟨hI2, hB2⟩ := abs_integral_prod_kernel_le K hK (hf₀_meas.indicator hS)
    (hg₀_meas.indicator hT.compl) hf₁_int (integrable_abs_indicator hg₀_meas hT.compl hg₀_int)
  obtain ⟨hI3, hB3⟩ := abs_integral_prod_kernel_le K hK (hf₀_meas.indicator hS.compl) hg₀_meas
    (integrable_abs_indicator hf₀_meas hS.compl hf₀_int) hg₀_int
  rw [hEq, integral_congr_ae (Eventually.of_forall hsplit),
    integral_add (by exact hI1.add hI2 : Integrable (fun p : Ω × Ω ↦ _) _) hI3,
    integral_add hI1 hI2]
  have hcut_mem : ∀ (h₀ : Ω → ℝ) (x : Ω),
      ({y | |h₀ y| ≤ M}.indicator h₀ x) / M ∈ Set.Icc (-1 : ℝ) 1 := fun h₀ x ↦ by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hM, div_le_one hM]
    by_cases hx : x ∈ {y | |h₀ y| ≤ M}
    · rw [Set.indicator_of_mem hx]; exact hx
    · simp [Set.indicator_of_notMem hx, hM.le]
  have hT1 : |∫ p : Ω × Ω, K p.1 p.2 * f₁ p.2 * g₁ p.1 ∂(μ.prod μ)| ≤
      4 * M ^ 2 * cutNorm μ K := by
    have hscale : ∫ p : Ω × Ω, K p.1 p.2 * f₁ p.2 * g₁ p.1 ∂(μ.prod μ) =
        M ^ 2 * K.testIntegral μ (fun x ↦ g₁ x / M) (fun x ↦ f₁ x / M) := by
      rw [SymmKernel.testIntegral_def, ← integral_const_mul]
      exact integral_congr_ae <| Eventually.of_forall fun p ↦ by field_simp [hM.ne']
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg M)]
    calc M ^ 2 * |K.testIntegral μ (fun x ↦ g₁ x / M) (fun x ↦ f₁ x / M)|
        ≤ M ^ 2 * cutNormSigned μ K := by
          gcongr; exact abs_testIntegral_le_cutNormSigned μ K
            ((hg₀_meas.indicator hT).div_const M) ((hf₀_meas.indicator hS).div_const M)
            (hcut_mem g₀) (hcut_mem f₀)
      _ ≤ M ^ 2 * (4 * cutNorm μ K) := by gcongr; exact cutNormSigned_le_four_mul_cutNorm μ K
      _ = 4 * M ^ 2 * cutNorm μ K := by ring
  have hL1 : ∀ {h : Lp ℝ 2 μ} {h₀ : Ω → ℝ}, ‖h‖ ≤ 1 → (h : Ω → ℝ) =ᵐ[μ] h₀ →
      ∫ x, |h₀ x| ∂μ ≤ 1 := fun {h h₀} hh hh_ae ↦
    (integral_congr_ae (hh_ae.symm.mono fun x hx ↦ congrArg abs hx)).trans_le
      ((integral_abs_le_norm_L2 h).trans hh)
  have hf₁_le : ∫ x, |f₁ x| ∂μ ≤ 1 :=
    (integral_mono hf₁_int hf₀_int fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]).trans
      (hL1 hf hf_ae)
  have hT2 : |∫ p : Ω × Ω, K p.1 p.2 * f₁ p.2 * g₂ p.1 ∂(μ.prod μ)| ≤ 1 / M :=
    hB2.trans <| (mul_le_mul (integral_abs_tail_le hM hg hg_ae hg₀_meas) hf₁_le
      (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hT3 : |∫ p : Ω × Ω, K p.1 p.2 * f₂ p.2 * g₀ p.1 ∂(μ.prod μ)| ≤ 1 / M :=
    hB3.trans <| (mul_le_mul (hL1 hg hg_ae) (integral_abs_tail_le hM hf hf_ae hf₀_meas)
      (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (abs_add_le _ _).trans <|
    (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3).trans_eq (by ring)

/-- Cut-norm control of the `L² → L²` operator norm: if `K` is a symmetric kernel on a probability
space satisfying `|K x y| ≤ 1`, then `‖symmKernelOp K‖ ≤ 6 * (cutNorm μ K) ^ (1 / 3 : ℝ)`. -/
theorem norm_symmKernelOp_le_cutNorm {μ : Measure Ω} [IsProbabilityMeasure μ]
    (K : SymmKernel Ω μ) (hK : ∀ x y, |K x y| ≤ 1) :
    ‖symmKernelOp K‖ ≤ 6 * (cutNorm μ K) ^ (1 / 3 : ℝ) := by
  have hM_bound : ∀ M : ℝ, 0 < M → ‖symmKernelOp K‖ ≤ 4 * M ^ 2 * cutNorm μ K + 2 / M := by
    intro M hM
    have hB_nonneg : 0 ≤ 4 * M ^ 2 * cutNorm μ K + 2 / M := by
      have hc := cutNorm_nonneg (μ := μ) K; positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hB_nonneg fun f ↦ ?_
    by_cases hf0 : f = 0; · simp [hf0]
    by_cases hTf0 : symmKernelOp K f = 0
    · rw [hTf0, norm_zero]; exact mul_nonneg hB_nonneg (norm_nonneg f)
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hTf_pos : 0 < ‖symmKernelOp K f‖ := norm_pos_iff.mpr hTf0
    have hunit : ∀ {x : Lp ℝ 2 μ}, 0 < ‖x‖ → ‖‖x‖⁻¹ • x‖ ≤ 1 := fun hx ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
    have hinner : ⟪symmKernelOp K (‖f‖⁻¹ • f), ‖symmKernelOp K f‖⁻¹ • symmKernelOp K f⟫ =
        ‖symmKernelOp K f‖ / ‖f‖ := by
      simp only [map_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hf_pos.ne', hTf_pos.ne']
    have hle := abs_inner_symmKernelOp_le_split K hK (hunit hf_pos) (hunit hTf_pos) hM
    rwa [hinner, abs_of_nonneg (div_nonneg hTf_pos.le hf_pos.le), div_le_iff₀ hf_pos] at hle
  set c : ℝ := cutNorm μ K
  have hc_nonneg : 0 ≤ c := cutNorm_nonneg (μ := μ) K
  rcases hc_nonneg.eq_or_lt with hc0 | hc_pos
  · rw [← hc0]
    have hnorm0 : ‖symmKernelOp K‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖symmKernelOp K‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hle := hM_bound (4 / ‖symmKernelOp K‖) (div_pos (by norm_num) hpos)
      rw [← hc0, mul_zero, zero_add] at hle
      have hsimp : 2 / (4 / ‖symmKernelOp K‖) = ‖symmKernelOp K‖ / 2 := by
        field_simp [hpos.ne']; norm_num
      linarith
    rw [hnorm0]; positivity
  · let M : ℝ := c ^ (-(1 / 3 : ℝ))
    have hM_sq : M ^ 2 * c = c ^ (1 / 3 : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_natCast (c ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hc_pos.le]
      nth_rw 2 [← Real.rpow_one c]; rw [← Real.rpow_add hc_pos]; norm_num
    have hM_inv : 1 / M = c ^ (1 / 3 : ℝ) := by
      dsimp only [M]; rw [one_div, ← Real.rpow_neg hc_pos.le, neg_neg]
    calc ‖symmKernelOp K‖ ≤ 4 * M ^ 2 * c + 2 / M := hM_bound M (Real.rpow_pos_of_pos hc_pos _)
      _ = 6 * c ^ (1 / 3 : ℝ) := by
        have h1 : 4 * M ^ 2 * c + 2 / M = 4 * (M ^ 2 * c) + 2 * (1 / M) := by ring
        rw [h1, hM_sq, hM_inv]; ring

/-- Under a measure-preserving map `f : Ω' → Ω`, the integral operator of the pullback kernel
`K.comap f hf.measurable ν` factors as `ι ∘ symmKernelOp K ∘ ι†`, where `ι` is the Koopman
isometry `Lp.compMeasurePreservingₗᵢ ℝ f hf`. -/
theorem symmKernelOp_comap {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : SymmKernel Ω μ) {f : Ω' → Ω} (hf : MeasurePreserving f ν μ) :
    symmKernelOp (K.comap f hf.measurable ν) =
      (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap ∘L
        symmKernelOp K ∘L
        (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap.adjoint := by
  let ι : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ f hf
  let ιL := ι.toContinuousLinearMap
  change symmKernelOp (K.comap f hf.measurable ν) = ιL ∘L symmKernelOp K ∘L ιL.adjoint
  refine ContinuousLinearMap.ext fun u ↦ ?_
  let u₀ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu_ae : (u : Ω' → ℝ) =ᵐ[ν] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu₀_int : Integrable (fun y' ↦ |u₀ y'|) ν :=
    ((Lp.memLp u).integrable one_le_two).abs.congr (hu_ae.mono fun y' hy' ↦ by simp [hy'])
  let g : Ω → ℝ := fun x ↦ ∫ y', K x (f y') * u₀ y' ∂ν
  have hg_smeas : StronglyMeasurable g :=
    ((K.measurable.comp (measurable_fst.prodMk (hf.measurable.comp measurable_snd))).mul
      (hu₀_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  obtain ⟨C, hC⟩ := K.exists_bound
  have hpw : ∀ x y', |K x (f y') * u₀ y'| ≤ max C 0 * |u₀ y'| := fun x y' ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hC x (f y')).trans (le_max_left _ _))
      (abs_nonneg _)
  have hg_memLp : MemLp g 2 μ :=
    MemLp.of_bound hg_smeas.aestronglyMeasurable (max C 0 * ∫ y', |u₀ y'| ∂ν) <|
      Eventually.of_forall fun x ↦ by
        have hslice : Integrable (fun y' ↦ |K x (f y') * u₀ y'|) ν :=
          (hu₀_int.const_mul (max C 0)).mono'
            (continuous_abs.measurable.comp ((K.measurable.comp
              (measurable_const.prodMk hf.measurable)).mul hu₀_meas)).aestronglyMeasurable
            (Eventually.of_forall fun y' ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpw x y')
        rw [Real.norm_eq_abs, ← integral_const_mul]
        exact abs_integral_le_integral_abs.trans
          (integral_mono hslice (hu₀_int.const_mul (max C 0)) (hpw x))
  let v : Lp ℝ 2 μ := hg_memLp.toLp g
  have hv_eq : v = symmKernelOp K (ιL.adjoint u) := by
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [← adjoint_symmKernelOp K, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    have hLHS : ∫ x, ⟪v x, h x⟫ ∂μ = ∫ x, (∫ y', K x (f y') * u₀ y' ∂ν) * h x ∂μ :=
      integral_congr_ae <| hg_memLp.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have hRHS : ∫ y', ⟪u y', (ιL (symmKernelOp K h)) y'⟫ ∂ν =
        ∫ y', u₀ y' * (∫ x, K (f y') x * h x ∂μ) ∂ν := by
      have hIf : (ιL (symmKernelOp K h) : Ω' → ℝ) =ᵐ[ν] fun y' ↦ ∫ x, K (f y') x * h x ∂μ :=
        (Lp.coeFn_compMeasurePreserving (symmKernelOp K h) hf).trans
          (hf.quasiMeasurePreserving.ae_eq_comp (coeFn_symmKernelOp K h))
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hIf] with y' hy' hIy'
      rw [RCLike.inner_apply, conj_trivial, hy', hIy', mul_comm]
    have hFub : Integrable (fun p : Ω × Ω' ↦ K p.1 (f p.2) * u₀ p.2 * h p.1) (μ.prod ν) := by
      refine ((((Lp.memLp h).integrable one_le_two).abs.mul_prod hu₀_int).const_mul
        (max C 0)).mono'
        ((((K.measurable.comp
          (measurable_fst.prodMk (hf.measurable.comp measurable_snd))).aestronglyMeasurable).mul
          hu₀_meas.aestronglyMeasurable.comp_snd).mul (Lp.aestronglyMeasurable h).comp_fst)
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |K p.1 (f p.2) * u₀ p.2| * |h p.1| ≤ (max C 0 * |u₀ p.2|) * |h p.1| := by
            gcongr; exact hpw p.1 p.2
        _ = max C 0 * (|h p.1| * |u₀ p.2|) := by ring
    rw [hLHS, hRHS]
    calc ∫ x, (∫ y', K x (f y') * u₀ y' ∂ν) * h x ∂μ
        = ∫ x, ∫ y', K x (f y') * u₀ y' * h x ∂ν ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦ (integral_mul_const _ _).symm)
      _ = ∫ y', ∫ x, K x (f y') * u₀ y' * h x ∂μ ∂ν := integral_integral_swap hFub
      _ = ∫ y', u₀ y' * (∫ x, K (f y') x * h x ∂μ) ∂ν :=
          integral_congr_ae <| Eventually.of_forall fun y' ↦ by
            dsimp only; rw [← integral_const_mul]
            exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
              dsimp only; rw [K.symm x (f y')]; ring
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hv_eq]
  refine (symmKernelOp_eq_iff (K.comap f hf.measurable ν)).2 ?_
  have hIv : (ιL v : Ω' → ℝ) =ᵐ[ν] g ∘ f :=
    (Lp.coeFn_compMeasurePreserving v hf).trans
      (hf.quasiMeasurePreserving.ae_eq_comp hg_memLp.coeFn_toLp)
  filter_upwards [hIv] with x' hx'
  rw [hx', Function.comp_apply]
  exact integral_congr_ae <|
    hu_ae.mono fun y' hy' ↦ by dsimp only; rw [SymmKernel.comap_apply, hy']

/-- Measure-preserving pullbacks preserve the `L² → L²` operator norm of any symmetric kernel. -/
theorem norm_symmKernelOp_comap {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : SymmKernel Ω μ) {f : Ω' → Ω} (hf : MeasurePreserving f ν μ) :
    ‖symmKernelOp (K.comap f hf.measurable ν)‖ = ‖symmKernelOp K‖ := by
  let ι : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ f hf
  let ιL := ι.toContinuousLinearMap
  have hfac := symmKernelOp_comap K hf
  change symmKernelOp (K.comap f hf.measurable ν) = ιL ∘L symmKernelOp K ∘L ιL.adjoint at hfac
  have hI_le : ‖ιL‖ ≤ 1 := ι.norm_toContinuousLinearMap_le
  have hIadj_le : ‖ιL.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hI_le
  refine le_antisymm ?_ ?_
  · rw [hfac]; exact opNorm_comp_comp_le ιL (symmKernelOp K) ιL.adjoint hI_le hIadj_le
  · have hleft :
        ιL.adjoint ∘L symmKernelOp (K.comap f hf.measurable ν) ∘L ιL = symmKernelOp K := by
      have hcomp : ιL.adjoint ∘L ιL = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := ι.adjoint_comp_self
      rw [hfac]
      calc ιL.adjoint ∘L (ιL ∘L symmKernelOp K ∘L ιL.adjoint) ∘L ιL
          = (ιL.adjoint ∘L ιL) ∘L symmKernelOp K ∘L (ιL.adjoint ∘L ιL) := by
            simp [ContinuousLinearMap.comp_assoc]
        _ = symmKernelOp K := by simp [hcomp]
    rw [← hleft]
    exact opNorm_comp_comp_le ιL.adjoint
      (symmKernelOp (K.comap f hf.measurable ν)) ιL hIadj_le hI_le

/-- Measure-preserving pullbacks preserve the operator norm of a graphon. -/
theorem graphonOpNorm_comap {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : Graphon Ω μ) {f : Ω' → Ω} (hf : MeasurePreserving f ν μ) :
    graphonOpNorm (W.comap f hf.measurable ν) = graphonOpNorm W := by
  simpa [graphonOpNorm_def, graphonOp_def, Graphon.toSymmKernel_comap] using
    norm_symmKernelOp_comap W.toSymmKernel hf

/-- Hölder-`1/3` continuity of `graphonOpNorm` with respect to the cross-carrier cut distance:
`|graphonOpNorm U - graphonOpNorm W| ≤ 6 * (cutDist U W) ^ (1 / 3 : ℝ)`. -/
theorem abs_graphonOpNorm_sub_le_cutDist {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    |graphonOpNorm U - graphonOpNorm W| ≤ 6 * (cutDist U W) ^ (1 / 3 : ℝ) := by
  have hcoupling : ∀ (π : Measure (Ω₁ × Ω₂)) (hπ : IsCoupling π μ₁ μ₂),
      |graphonOpNorm U - graphonOpNorm W| ≤
        6 * (@cutNorm _ _ π hπ.isFiniteMeasure (overlayDiff U W π)) ^ (1 / 3 : ℝ) := by
    intro π hπ
    have hprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let U' := U.comap Prod.fst measurable_fst π
    let W' := W.comap Prod.snd measurable_snd π
    have hdiff : U'.toSymmKernel - W'.toSymmKernel = overlayDiff U W π := by
      ext p q; simp [U', W', SymmKernel.coe_sub, Graphon.coe_toSymmKernel, overlayDiff_apply]
    calc |graphonOpNorm U - graphonOpNorm W| = |‖graphonOp U'‖ - ‖graphonOp W'‖| := by
          rw [← graphonOpNorm_comap U hπ.measurePreserving_fst,
            ← graphonOpNorm_comap W hπ.measurePreserving_snd,
            graphonOpNorm_def, graphonOpNorm_def]
      _ ≤ ‖graphonOp U' - graphonOp W'‖ := abs_norm_sub_norm_le _ _
      _ = ‖symmKernelOp (overlayDiff U W π)‖ := by
          rw [graphonOp_def, graphonOp_def, ← symmKernelOp_sub, hdiff]
      _ ≤ 6 * (cutNorm π (overlayDiff U W π)) ^ (1 / 3 : ℝ) :=
          norm_symmKernelOp_le_cutNorm (overlayDiff U W π) (abs_overlayDiff_apply_le_one U W π)
  have hcont : Continuous (fun ε : ℝ ↦ 6 * (cutDist U W + ε) ^ (1 / 3 : ℝ)) :=
    continuous_const.mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num))
  have htend : Tendsto (fun ε : ℝ ↦ 6 * (cutDist U W + ε) ^ (1 / 3 : ℝ))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (6 * (cutDist U W) ^ (1 / 3 : ℝ))) := by
    simpa only [add_zero] using
      (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ ?_)
  obtain ⟨π, hπ, hlt⟩ := exists_isCoupling_cutNorm_lt U W (lt_add_of_pos_right _ hε_pos)
  refine (hcoupling π hπ).trans ?_
  gcongr
  exact @cutNorm_nonneg _ _ π hπ.isFiniteMeasure (overlayDiff U W π)

/-- Graphons at vanishing cut distance have the same operator norm. -/
theorem graphonOpNorm_eq_of_cutDist_eq_zero {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : cutDist U W = 0) :
    graphonOpNorm U = graphonOpNorm W := by
  have hle := abs_graphonOpNorm_sub_le_cutDist U W
  rw [h, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end CutNormAndPullback

section QuotientLift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The `L² → L²` operator norm lifted to `GraphonSpace Ω μ`. -/
def graphonOpNormOnSpace : GraphonSpace Ω μ → ℝ :=
  SeparationQuotient.lift graphonOpNorm fun U W h ↦
    graphonOpNorm_eq_of_cutDist_eq_zero <|
      (graphonSpace_mk_eq_mk_iff U W).mp (SeparationQuotient.mk_eq_mk.mpr h)

/-- Definitional expansion of `graphonOpNormOnSpace`. -/
theorem graphonOpNormOnSpace_def :
    (graphonOpNormOnSpace (μ := μ)) =
      SeparationQuotient.lift graphonOpNorm fun U W h ↦
        graphonOpNorm_eq_of_cutDist_eq_zero <|
          (graphonSpace_mk_eq_mk_iff U W).mp (SeparationQuotient.mk_eq_mk.mpr h) := by rfl

/-- On a representative `W`, `graphonOpNormOnSpace` evaluates to `graphonOpNorm W`. -/
@[simp, grind =]
theorem graphonOpNormOnSpace_mk (W : Graphon Ω μ) :
    graphonOpNormOnSpace (SeparationQuotient.mk W) = graphonOpNorm W := by
  rw [graphonOpNormOnSpace_def]; exact SeparationQuotient.lift_mk _ _

/-- The lifted operator norm on `GraphonSpace Ω μ` is nonnegative. -/
theorem graphonOpNormOnSpace_nonneg (x : GraphonSpace Ω μ) : 0 ≤ graphonOpNormOnSpace x := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x; simpa using graphonOpNorm_nonneg W

/-- The lifted operator norm on `GraphonSpace Ω μ` is at most `1`. -/
theorem graphonOpNormOnSpace_le_one (x : GraphonSpace Ω μ) : graphonOpNormOnSpace x ≤ 1 := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x; simpa using graphonOpNorm_le_one W

/-- On the class of a constant graphon `Graphon.const μ p`, `graphonOpNormOnSpace` equals `p`. -/
theorem graphonOpNormOnSpace_const (p : I) :
    graphonOpNormOnSpace (SeparationQuotient.mk (Graphon.const μ p)) = (p : ℝ) := by simp

/-- Hölder-`1/3` continuity of `graphonOpNormOnSpace` on `GraphonSpace Ω μ`. -/
theorem abs_graphonOpNormOnSpace_sub_le (x y : GraphonSpace Ω μ) :
    |graphonOpNormOnSpace x - graphonOpNormOnSpace y| ≤ 6 * (dist x y) ^ (1 / 3 : ℝ) := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk y
  simpa [dist_graphonSpace_mk_mk] using abs_graphonOpNorm_sub_le_cutDist U W

/-- The lifted operator norm is uniformly continuous on `GraphonSpace Ω μ`. -/
theorem uniformContinuous_graphonOpNormOnSpace :
    UniformContinuous (graphonOpNormOnSpace (μ := μ)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨(ε / 7) ^ 3, by positivity, fun {x y} hxy ↦ ?_⟩
  have h1 : (dist x y) ^ (1 / 3 : ℝ) < ε / 7 := by
    have hpow : ((ε / 7) ^ 3) ^ (1 / 3 : ℝ) = ε / 7 := by
      rw [← Real.rpow_natCast (ε / 7) 3, ← Real.rpow_mul (by positivity)]; norm_num
    rw [← hpow]; exact Real.rpow_lt_rpow dist_nonneg hxy (by norm_num)
  rw [Real.dist_eq]
  linarith [abs_graphonOpNormOnSpace_sub_le x y]

/-- The lifted operator norm is continuous on `GraphonSpace Ω μ`. -/
@[fun_prop]
theorem continuous_graphonOpNormOnSpace : Continuous (graphonOpNormOnSpace (μ := μ)) :=
  uniformContinuous_graphonOpNormOnSpace.continuous

/-- The graphon operator norm packaged as a bounded continuous function on `GraphonSpace Ω μ`. -/
def graphonOpNormBCF : GraphonSpace Ω μ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨graphonOpNormOnSpace, continuous_graphonOpNormOnSpace⟩ 1 fun x y ↦ by
      rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
      exact abs_le.mpr
        ⟨by linarith [graphonOpNormOnSpace_nonneg x, graphonOpNormOnSpace_le_one y],
         by linarith [graphonOpNormOnSpace_le_one x, graphonOpNormOnSpace_nonneg y]⟩

/-- Evaluation of `graphonOpNormBCF` at a graphon equivalence class. -/
@[simp, grind =]
theorem graphonOpNormBCF_apply (x : GraphonSpace Ω μ) :
    graphonOpNormBCF x = graphonOpNormOnSpace x := by rfl

/-- Underlying function of `graphonOpNormBCF`. -/
theorem graphonOpNormBCF_coe :
    (graphonOpNormBCF (μ := μ) : GraphonSpace Ω μ → ℝ) = graphonOpNormOnSpace := by
  ext x; exact graphonOpNormBCF_apply x

end QuotientLift

section FiniteGraphBridge

private lemma uniformOn_univ_real_singleton {n : ℕ} (i : Fin n) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))).real {i} = (n : ℝ)⁻¹ := by
  rw [Measure.real, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    Fintype.card_fin, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma integral_uniformOn_univ_fin {n : ℕ} (f : Fin n → ℝ) :
    ∫ i, f i ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [uniformOn_univ_real_singleton, smul_eq_mul]

private lemma ae_iff_forall_uniformOn_univ {n : ℕ} {P : Fin n → Prop} :
    (∀ᵐ i ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))), P i) ↔ ∀ i, P i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hi
  have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hi) (ae_iff.mp h)
  have hne : ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) {i} ≠ 0 := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  exact hne h0

private lemma toLp_discrete_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ((MemLp.of_discrete (p := 2) (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))
      (f := f)).toLp f : Fin n → ℝ) i = f i :=
  ae_iff_forall_uniformOn_univ.mp
    (MemLp.of_discrete (p := 2) (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))
      (f := f)).coeFn_toLp i

private def euclideanToLpUniformOn (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) :=
  let μ : Measure (Fin n) := ProbabilityTheory.uniformOn Set.univ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  let toFun : EuclideanSpace ℝ (Fin n) → Lp ℝ 2 μ := fun v ↦
    (MemLp.of_discrete (p := 2) (μ := μ) (f := fun i ↦ Real.sqrt n * v i)).toLp
      (fun i ↦ Real.sqrt n * v i)
  let invFun : Lp ℝ 2 μ → EuclideanSpace ℝ (Fin n) := fun f ↦
    WithLp.toLp 2 (fun i ↦ (Real.sqrt n)⁻¹ * f i)
  { toFun := toFun
    invFun := invFun
    map_add' := fun v w ↦ Lp.ext <| Eventually.of_forall fun i ↦ by
      have hadd := ae_iff_forall_uniformOn_univ.mp (Lp.coeFn_add (toFun v) (toFun w)) i
      dsimp only [toFun] at hadd ⊢
      rw [hadd, Pi.add_apply, toLp_discrete_apply, toLp_discrete_apply, toLp_discrete_apply,
        PiLp.add_apply, mul_add]
    map_smul' := fun c v ↦ Lp.ext <| Eventually.of_forall fun i ↦ by
      have hsmul := ae_iff_forall_uniformOn_univ.mp (Lp.coeFn_smul c (toFun v)) i
      dsimp only [toFun] at hsmul ⊢
      rw [RingHom.id_apply, hsmul, Pi.smul_apply, toLp_discrete_apply, toLp_discrete_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    left_inv := fun v ↦ by
      ext i; dsimp only [invFun, toFun]; rw [WithLp.ofLp_toLp, toLp_discrete_apply]
      field_simp [hsqrt_ne]
    right_inv := fun f ↦ Lp.ext <| Eventually.of_forall fun i ↦ by
      dsimp only [toFun]; rw [toLp_discrete_apply]; dsimp only [invFun]; field_simp [hsqrt_ne]
    norm_map' := fun v ↦ by
      have hsq : ‖toFun v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, EuclideanSpace.norm_sq_eq]
        have hcongr : ∫ i, ⟪toFun v i, toFun v i⟫ ∂μ = ∫ i, (Real.sqrt n * v i) ^ 2 ∂μ :=
          integral_congr_ae <| Eventually.of_forall fun i ↦ by
            dsimp only [toFun]; rw [RCLike.inner_apply, conj_trivial, toLp_discrete_apply, sq]
        rw [hcongr, integral_uniformOn_univ_fin]
        have hsum : ∑ i : Fin n, (Real.sqrt n * v i) ^ 2 = (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [mul_pow, Real.sq_sqrt hn_pos.le, Real.norm_eq_abs, sq_abs]
        rw [hsum, inv_mul_cancel_left₀ hn_pos.ne']
      dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg (toFun v), norm_nonneg v] }

/-- For a finite simple graph `G` on `Fin n` (`n > 0`), the `L² → L²` operator norm of its
discrete graphon `finiteGraphGraphonOnFin G` equals `G.spectralRadius / n`. -/
theorem graphonOpNorm_finiteGraphGraphonOnFin {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphonOpNorm (finiteGraphGraphonOnFin G) = G.spectralRadius / (n : ℝ) := by
  let e := euclideanToLpUniformOn n
  let eL := e.toLinearIsometry.toContinuousLinearMap
  let eSymmL := e.symm.toLinearIsometry.toContinuousLinearMap
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let A_clm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (G.adjMatrix ℝ).toEuclideanLin.toContinuousLinearMap
  have hconj :
      eSymmL ∘L graphonOp (finiteGraphGraphonOnFin G) ∘L eL = (n : ℝ)⁻¹ • A_clm := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change e.symm (graphonOp (finiteGraphGraphonOnFin G) (e v)) = (n : ℝ)⁻¹ • A_clm v
    apply e.injective
    rw [e.apply_symm_apply]
    refine (symmKernelOp_eq_iff (finiteGraphGraphonOnFin G).toSymmKernel).2 <|
      Eventually.of_forall fun i ↦ ?_
    dsimp only
    have he_rhs : (e ((n : ℝ)⁻¹ • A_clm v)) i = Real.sqrt n * ((n : ℝ)⁻¹ • A_clm v) i :=
      toLp_discrete_apply _ i
    rw [he_rhs, integral_uniformOn_univ_fin]
    have hsum : ∑ j : Fin n, (finiteGraphGraphonOnFin G).toSymmKernel i j * (e v) j =
        Real.sqrt n * ∑ j : Fin n, G.adjMatrix ℝ i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he_j : (e v) j = Real.sqrt n * v j := toLp_discrete_apply _ j
      rw [he_j, Graphon.coe_toSymmKernel, finiteGraphGraphonOnFin_apply,
        SimpleGraph.adjMatrix_apply]; ring_nf
    have hA_apply : (A_clm v) i = ∑ j : Fin n, G.adjMatrix ℝ i j * v j := by
      change ((G.adjMatrix ℝ).toLpLin 2 2 v) i = _
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hsum, PiLp.smul_apply, smul_eq_mul, hA_apply]; ring
  have hnorm_eq : ‖graphonOp (finiteGraphGraphonOnFin G)‖ = ‖(n : ℝ)⁻¹ • A_clm‖ := by
    rw [← hconj]
    refine le_antisymm ?_
      (opNorm_comp_comp_le eSymmL _ eL e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
        e.toLinearIsometry.norm_toContinuousLinearMap_le)
    have hrec : eL ∘L (eSymmL ∘L graphonOp (finiteGraphGraphonOnFin G) ∘L eL) ∘L eSymmL =
        graphonOp (finiteGraphGraphonOnFin G) :=
      ContinuousLinearMap.ext fun v ↦ by simp [eL, eSymmL]
    nth_rw 1 [← hrec]
    exact opNorm_comp_comp_le eL _ eSymmL e.toLinearIsometry.norm_toContinuousLinearMap_le
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  rw [graphonOpNorm_def, hnorm_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
  open scoped Matrix.Norms.L2Operator in
  have hA_norm : ‖A_clm‖ = G.spectralRadius := by
    rw [← SimpleGraph.l2_opNorm_adjMatrix_eq_spectralRadius G, Matrix.l2_opNorm_def]; rfl
  rw [hA_norm, div_eq_inv_mul]

/-- For a finite simple graph `G` on `Fin n` (`0 < n`), the operator norm of the step graphon
`finiteGraphGraphon G` on `[0, 1]` equals `G.spectralRadius / n`. -/
theorem graphonOpNorm_finiteGraphGraphon {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphonOpNorm (finiteGraphGraphon G) = G.spectralRadius / (n : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [finiteGraphGraphon_eq_comap, graphonOpNorm_comap _ unitInterval.measurePreserving_cellFin,
    graphonOpNorm_finiteGraphGraphonOnFin]

/-- For a finite simple graph `G` on `Fin n` (`0 < n`), the operator norm of
`finiteGraphGraphon G` equals its largest adjacency eigenvalue divided by `n`. -/
theorem graphonOpNorm_finiteGraphGraphon_eq_adjEigenvalues_zero {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphonOpNorm (finiteGraphGraphon G) = G.adjEigenvalues ⟨0, by simp [hn]⟩ / (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [graphonOpNorm_finiteGraphGraphon hn G, SimpleGraph.spectralRadius_eq_adjEigenvalues_zero G]

/-- The step graphon of the edgeless graph `⊥` on `Fin n` has operator norm `0`. -/
@[simp]
theorem graphonOpNorm_finiteGraphGraphon_bot (n : ℕ) :
    graphonOpNorm (finiteGraphGraphon (⊥ : SimpleGraph (Fin n))) = 0 := by
  classical
  cases n with
  | zero => rw [finiteGraphGraphon_eq_const_zero, graphonOpNorm_const]; rfl
  | succ m =>
    rw [graphonOpNorm_finiteGraphGraphon (Nat.succ_pos m),
      SimpleGraph.spectralRadius_bot, zero_div]

/-- The step graphon of `K₂` (`⊤ : SimpleGraph (Fin 2)`) has operator norm `1 / 2`. -/
theorem graphonOpNorm_finiteGraphGraphon_top_fin_two :
    graphonOpNorm (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) = 1 / 2 := by
  rw [graphonOpNorm_finiteGraphGraphon (by decide : 0 < 2),
    SimpleGraph.spectralRadius_top_fin_two]; norm_num

end FiniteGraphBridge

end DenseGraphLimits
