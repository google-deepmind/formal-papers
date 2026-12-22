module

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.MeasureTheory.Function.Lp.Subtype

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Integral Operators of Reproducing Kernels and Square-Root Isometries

Develops the Hilbert–Schmidt and trace-class integral-operator theory of continuous scalar
reproducing kernels on compact second-countable Borel spaces, together with Wahba's square-root
isometric equivalence `Lp ℝ 2 μ ≃ₗᵢ[ℝ] H`, specialization to Lebesgue measure on `[0, 1]`,
and concrete examples on `TaylorSobolevSpace 1 0 1` and the constant-function RKHS.

## Main declarations

- Scalar kernel and `L²` inclusion: `RKHS.ContinuousKernel.scalarKernel`,
  `RKHS.ContinuousKernel.scalarKernel_def`, `RKHS.ContinuousKernel.scalarKernel_symm`,
  `RKHS.ContinuousKernel.scalarKernel_diag_nonneg`, `RKHS.ContinuousKernel.norm_sq_kerFun_one`,
  `RKHS.ContinuousKernel.continuous_uncurry_scalarKernel`,
  `RKHS.ContinuousKernel.memLp_uncurry_scalarKernel`,
  `RKHS.ContinuousKernel.toContinuousMapCLM`, `RKHS.ContinuousKernel.toL2CLM`,
  `RKHS.ContinuousKernel.coeFn_toL2CLM`, `RKHS.ContinuousKernel.inner_adjoint_toL2CLM`,
  `RKHS.ContinuousKernel.adjoint_toL2CLM_apply`.
- Integral operator, factorization, and trace-class theory: `RKHS.ContinuousKernel.integralOp`,
  `RKHS.ContinuousKernel.integralOp_def`, `RKHS.ContinuousKernel.coeFn_integralOp`,
  `RKHS.ContinuousKernel.integralOp_eq_toL2CLM_comp_adjoint`,
  `RKHS.ContinuousKernel.isSelfAdjoint_integralOp`,
  `RKHS.ContinuousKernel.isPositive_integralOp`, `RKHS.ContinuousKernel.nonneg_integralOp`,
  `RKHS.ContinuousKernel.isCompactOperator_integralOp`,
  `RKHS.ContinuousKernel.norm_cfcSqrt_integralOp_eq_norm_adjoint`,
  `RKHS.ContinuousKernel.separableSpace_of_continuous_kernel`,
  `RKHS.ContinuousKernel.isHilbertSchmidt_toL2CLM`,
  `RKHS.ContinuousKernel.sq_hilbertSchmidtNorm_toL2CLM`,
  `RKHS.ContinuousKernel.integralOp_mem_traceClass`,
  `RKHS.ContinuousKernel.operatorTrace_integralOp`,
  `RKHS.ContinuousKernel.nuclearENorm_integralOp`.
- Square-root isometry (Wahba's lemma):
  `RKHS.ContinuousKernel.injective_toL2CLM_of_isOpenPosMeasure`,
  `RKHS.ContinuousKernel.l2EquivRKHS`,
  `RKHS.ContinuousKernel.l2EquivRKHS_cfcSqrt_integralOp`,
  `RKHS.ContinuousKernel.toL2CLM_comp_l2EquivRKHS`,
  `RKHS.ContinuousKernel.toL2CLM_l2EquivRKHS_apply`,
  `RKHS.ContinuousKernel.norm_l2EquivRKHS`,
  `RKHS.ContinuousKernel.inner_toL2CLM_l2EquivRKHS`.
- Unit-interval specialization and examples: `RKHS.ContinuousKernel.unitIccMeasure`,
  `RKHS.ContinuousKernel.instIsFiniteMeasureUnitIccMeasure`,
  `RKHS.ContinuousKernel.instIsOpenPosMeasureUnitIccMeasure`,
  `RKHS.ContinuousKernel.lpUnitIccEquiv`, `RKHS.ContinuousKernel.toL2UnitIccCLM`,
  `RKHS.ContinuousKernel.integralOpUnitIcc`, `RKHS.ContinuousKernel.l2UnitIccEquivRKHS`,
  `RKHS.ContinuousKernel.continuous_kernel_taylorSobolev1`,
  `RKHS.ContinuousKernel.injective_toL2UnitIccCLM_taylorSobolev1`,
  `RKHS.ContinuousKernel.integralOpUnitIcc_taylorSobolev1_ne_zero`,
  `RKHS.ContinuousKernel.ker_integralOpUnitIcc_taylorSobolev1_eq_bot`,
  `RKHS.ContinuousKernel.l2UnitIccEquivTaylorSobolev1`,
  `RKHS.ContinuousKernel.operatorTrace_integralOpUnitIcc_taylorSobolev1`.

## References

* Ling Peng, Xiaohui Liu, Heng Lian, *Functional Adaptive Huber Linear Regression*,
  arXiv:2409.11053 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology

namespace RKHS.ContinuousKernel

/-! ### 1. Scalar kernel and RKHS inclusion into `Lp ℝ 2 μ` -/

section ScalarKernel

variable {T : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H T ℝ]

/-- The real scalar reproducing kernel `K(x, y) := RKHS.kernel H x y 1` of a scalar RKHS `H`
over `T`. -/
def scalarKernel (x y : T) : ℝ :=
  RKHS.kernel H x y 1

/-- Definitional formula for `scalarKernel`. -/
theorem scalarKernel_def (x y : T) : scalarKernel H x y = RKHS.kernel H x y 1 := by
  rfl

/-- Evaluation of `scalarKernel` as the inner product of kernel vectors
`⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ`. -/
theorem scalarKernel_eq_inner_kerFun (x y : T) :
    scalarKernel H x y = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by
  rw [scalarKernel_def, ← RKHS.kernel_inner H x y 1 1]
  simp

/-- Pointwise evaluation of `RKHS.kerFun H y 1` at `x` equals `scalarKernel H x y`. -/
@[grind =]
theorem scalarKernel_kerFun (x y : T) : RKHS.kerFun H y 1 x = scalarKernel H x y := by
  rw [scalarKernel_def, RKHS.kerFun_apply]

/-- Symmetry of the real scalar reproducing kernel: `scalarKernel H x y = scalarKernel H y x`. -/
theorem scalarKernel_symm (x y : T) : scalarKernel H x y = scalarKernel H y x := by
  rw [scalarKernel_eq_inner_kerFun, real_inner_comm, ← scalarKernel_eq_inner_kerFun]

/-- Nonnegativity on the diagonal: `0 ≤ scalarKernel H x x`. -/
theorem scalarKernel_diag_nonneg (x : T) : 0 ≤ scalarKernel H x x := by
  rw [scalarKernel_eq_inner_kerFun, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Squared norm of the scalar kernel vector: `‖RKHS.kerFun H x 1‖ ^ 2 = scalarKernel H x x`. -/
theorem norm_sq_kerFun_one (x : T) : ‖RKHS.kerFun H x 1‖ ^ 2 = scalarKernel H x x := by
  rw [scalarKernel_eq_inner_kerFun, real_inner_self_eq_norm_sq]

/-- Norm of the scalar kernel vector: `‖RKHS.kerFun H x 1‖ = √(scalarKernel H x x)`. -/
theorem norm_kerFun_one (x : T) : ‖RKHS.kerFun H x 1‖ = Real.sqrt (scalarKernel H x x) := by
  rw [← norm_sq_kerFun_one, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz pointwise bound for `scalarKernel`:
`|scalarKernel H x y| ≤ √(scalarKernel H x x) * √(scalarKernel H y y)`. -/
theorem abs_scalarKernel_le (x y : T) :
    |scalarKernel H x y| ≤ Real.sqrt (scalarKernel H x x) * Real.sqrt (scalarKernel H y y) := by
  rw [scalarKernel_eq_inner_kerFun, ← norm_kerFun_one, ← norm_kerFun_one, ← Real.norm_eq_abs,
    mul_comm]
  exact norm_inner_le_norm (RKHS.kerFun H y 1) (RKHS.kerFun H x 1)

end ScalarKernel

section ContinuityAndToContinuousMap

variable {T : Type*} [TopologicalSpace T] (H : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]

/-- Joint continuity of `Function.uncurry (scalarKernel H)` from joint continuity of
`RKHS.kernel H`. -/
theorem continuous_uncurry_scalarKernel
    (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2)) :
    Continuous (Function.uncurry (scalarKernel H)) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcont

/-- Continuity of `x ↦ RKHS.kerFun H x 1` from joint continuity of `RKHS.kernel H`. -/
theorem continuous_kerFun_one
    (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2)) :
    Continuous (fun x : T ↦ RKHS.kerFun H x 1) :=
  (ContinuousLinearMap.apply ℝ H (1 : ℝ)).continuous.comp
    ((RKHS.continuous_kernel_iff_continuous_kerFun H).mp hcont)

variable [CompactSpace T]
  (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2))

include hcont in
private lemma exists_bound_norm_kerFun_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T, ‖RKHS.kerFun H x 1‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_kerFun_one H hcont).continuousOn
  exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x (Set.mem_univ x)).trans (le_max_left C 0)⟩

/-- Canonical continuous linear embedding of a continuous-kernel RKHS `H` over a compact space
`T` into the Banach space `C(T, ℝ)` of continuous functions. -/
def toContinuousMapCLM : H →L[ℝ] C(T, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨f, RKHS.continuous_of_continuous_kernel hcont f⟩
      map_add' f₁ f₂ := ContinuousMap.ext fun x ↦ by simp [RKHS.coe_add]
      map_smul' c f := ContinuousMap.ext fun x ↦ by simp [RKHS.coe_smul] }
    (exists_bound_norm_kerFun_one H hcont).choose
    fun f ↦ by
      obtain ⟨hC0, hC⟩ := (exists_bound_norm_kerFun_one H hcont).choose_spec
      refine (ContinuousMap.norm_le _ (mul_nonneg hC0 (norm_nonneg f))).2 fun x ↦ ?_
      change ‖f x‖ ≤ _
      have hfx : f x = ⟪RKHS.kerFun H x 1, f⟫_ℝ := by
        rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
      rw [hfx]
      exact (norm_inner_le_norm (RKHS.kerFun H x 1) f).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg f))

/-- Definitional formula for `toContinuousMapCLM`. -/
theorem toContinuousMapCLM_def (f : H) :
    toContinuousMapCLM H hcont f = ⟨f, RKHS.continuous_of_continuous_kernel hcont f⟩ := by
  rfl

/-- Pointwise evaluation of `toContinuousMapCLM`. -/
@[simp, grind =]
theorem toContinuousMapCLM_apply (f : H) (x : T) : toContinuousMapCLM H hcont f x = f x := by
  rfl

/-- `toContinuousMapCLM` is injective. -/
theorem toContinuousMapCLM_injective : Function.Injective (toContinuousMapCLM H hcont) := by
  intro f g h
  exact RKHS.ext fun x ↦ DFunLike.congr_fun h x

end ContinuityAndToContinuousMap

section ToL2AndAdjoint

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
  (μ : Measure T) [IsFiniteMeasure μ]
  (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2))

/-- Canonical continuous linear inclusion `H →L[ℝ] Lp ℝ 2 μ` sending each element of the RKHS
`H` to its `L²(μ)` equivalence class. -/
def toL2CLM : H →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp (toContinuousMapCLM H hcont)

/-- Definitional formula for `toL2CLM`. -/
theorem toL2CLM_def :
    toL2CLM H μ hcont = (ContinuousMap.toLp 2 μ ℝ).comp (toContinuousMapCLM H hcont) := by
  rfl

/-- Almost-everywhere representative of `toL2CLM H μ hcont f`. -/
theorem coeFn_toL2CLM (f : H) : (toL2CLM H μ hcont f : T → ℝ) =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (toContinuousMapCLM H hcont f)

/-- Adjoint pairing identity: `⟪(toL2CLM H μ hcont).adjoint g, f⟫_ℝ = ∫ x, g x * f x ∂μ`. -/
theorem inner_adjoint_toL2CLM (g : Lp ℝ 2 μ) (f : H) :
    ⟪(toL2CLM H μ hcont).adjoint g, f⟫_ℝ = ∫ x, g x * f x ∂μ := by
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2CLM H μ hcont f] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- Pointwise integral formula for the Hilbert adjoint `(toL2CLM H μ hcont).adjoint`:
for every `g : Lp ℝ 2 μ` and `y : T`,
`(toL2CLM H μ hcont).adjoint g y = ∫ x, scalarKernel H y x * g x ∂μ`. -/
theorem adjoint_toL2CLM_apply (g : Lp ℝ 2 μ) (y : T) :
    (toL2CLM H μ hcont).adjoint g y = ∫ x, scalarKernel H y x * g x ∂μ := by
  have h1 : (toL2CLM H μ hcont).adjoint g y =
      ⟪RKHS.kerFun H y 1, (toL2CLM H μ hcont).adjoint g⟫_ℝ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [h1, real_inner_comm, inner_adjoint_toL2CLM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_comm, scalarKernel_kerFun, scalarKernel_symm]

include hcont in
/-- Continuity and integrability of the kernel diagonal `x ↦ scalarKernel H x x`. -/
theorem integrable_scalarKernel_diag : Integrable (fun x : T ↦ scalarKernel H x x) μ := by
  have hdiag : Continuous (fun x : T ↦ scalarKernel H x x) :=
    (continuous_uncurry_scalarKernel H hcont).comp (continuous_id.prodMk continuous_id)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hdiag.continuousOn
  exact Integrable.of_bound hdiag.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ hM x (Set.mem_univ x))

end ToL2AndAdjoint

/-! ### 2. Integral operator, factorization, Hilbert–Schmidt, and trace-class theory -/

section IntegralOperator

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
  (μ : Measure T) [IsFiniteMeasure μ]
  (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2))

include hcont in
/-- On a compact second-countable Borel space with a finite measure `μ`, a continuous scalar
reproducing kernel belongs to `L²(μ.prod μ)`. -/
theorem memLp_uncurry_scalarKernel :
    MemLp (Function.uncurry (scalarKernel H)) 2 (μ.prod μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_uncurry_scalarKernel H hcont).continuousOn
  exact MemLp.of_bound (continuous_uncurry_scalarKernel H hcont).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p ↦ hM p (Set.mem_univ p))

/-- The self-adjoint compact positive integral operator `L_K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`
with kernel `scalarKernel H`, realized via `MeasureTheory.regularKernelCLM`. -/
def integralOp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  MeasureTheory.regularKernelCLM (scalarKernel H) 2
    (MeasureTheory.isRegularKernelLp_two_of_memLp (memLp_uncurry_scalarKernel H μ hcont))

/-- Definitional formula for `integralOp`. -/
theorem integralOp_def :
    integralOp H μ hcont =
      MeasureTheory.regularKernelCLM (scalarKernel H) 2
        (MeasureTheory.isRegularKernelLp_two_of_memLp (memLp_uncurry_scalarKernel H μ hcont)) := by
  rfl

/-- Almost-everywhere integral representation of `integralOp`:
`(integralOp H μ hcont g : T → ℝ) =ᵐ[μ] fun y ↦ ∫ x, scalarKernel H y x * g x ∂μ`. -/
theorem coeFn_integralOp (g : Lp ℝ 2 μ) :
    (integralOp H μ hcont g : T → ℝ) =ᵐ[μ] fun y ↦ ∫ x, scalarKernel H y x * g x ∂μ :=
  MeasureTheory.coeFn_regularKernelCLM _ g

/-- **Fundamental factorization `L_K = J ∘L J†`**: the reproducing-kernel integral operator factors
through the inclusion `toL2CLM` and its Hilbert adjoint. -/
theorem integralOp_eq_toL2CLM_comp_adjoint :
    integralOp H μ hcont = (toL2CLM H μ hcont).comp (toL2CLM H μ hcont).adjoint := by
  refine ContinuousLinearMap.ext fun g ↦ Lp.ext ?_
  filter_upwards [coeFn_integralOp H μ hcont g,
    coeFn_toL2CLM H μ hcont ((toL2CLM H μ hcont).adjoint g)] with y hy1 hy2
  rw [hy1, ContinuousLinearMap.comp_apply, hy2, adjoint_toL2CLM_apply]

/-- `integralOp` is self-adjoint on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_integralOp : IsSelfAdjoint (integralOp H μ hcont) := by
  rw [integralOp_eq_toL2CLM_comp_adjoint]
  exact (ContinuousLinearMap.isPositive_self_comp_adjoint (toL2CLM H μ hcont)).isSelfAdjoint

/-- `integralOp` is a positive operator on `Lp ℝ 2 μ`. -/
theorem isPositive_integralOp : (integralOp H μ hcont).IsPositive := by
  rw [integralOp_eq_toL2CLM_comp_adjoint]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (toL2CLM H μ hcont)

/-- `integralOp` is nonnegative in the Loewner order on `Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
theorem nonneg_integralOp : 0 ≤ integralOp H μ hcont :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_integralOp H μ hcont)

/-- `integralOp` is a compact operator on `Lp ℝ 2 μ`. -/
theorem isCompactOperator_integralOp : IsCompactOperator (integralOp H μ hcont) :=
  MeasureTheory.isCompactOperator_regularKernelCLM_two (memLp_uncurry_scalarKernel H μ hcont) _

/-- Squared norm identity for the operator square root:
`‖CFC.sqrt (integralOp H μ hcont) g‖ = ‖(toL2CLM H μ hcont).adjoint g‖`. -/
theorem norm_cfcSqrt_integralOp_eq_norm_adjoint (g : Lp ℝ 2 μ) :
    ‖CFC.sqrt (integralOp H μ hcont) g‖ = ‖(toL2CLM H μ hcont).adjoint g‖ := by
  have hsq : ‖CFC.sqrt (integralOp H μ hcont) g‖ ^ 2 =
      ‖(toL2CLM H μ hcont).adjoint g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner (nonneg_integralOp H μ hcont),
      integralOp_eq_toL2CLM_comp_adjoint, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

end IntegralOperator

section Separability

variable {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
  (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2))

include hcont in
/-- A reproducing kernel Hilbert space over a separable topological space with jointly
continuous kernel is separable. -/
theorem separableSpace_of_continuous_kernel : TopologicalSpace.SeparableSpace H := by
  have hsep_range :
      TopologicalSpace.IsSeparable (Set.range fun x : T ↦ RKHS.kerFun H x 1) :=
    TopologicalSpace.isSeparable_range (continuous_kerFun_one H hcont)
  have hsep_span : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range fun x : T ↦ RKHS.kerFun H x 1) : Set H) :=
    hsep_range.span
  have hspan_eq : Submodule.span ℝ (Set.range fun x : T ↦ RKHS.kerFun H x 1) =
      Submodule.span ℝ {RKHS.kerFun H x v | (x : T) (v : ℝ)} := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, 1, rfl⟩
    · rintro _ ⟨x, v, rfl⟩
      have hsmul : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
        rw [← (RKHS.kerFun H x).map_smul, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
  have hdense :
      Dense (Submodule.span ℝ (Set.range fun x : T ↦ RKHS.kerFun H x 1) : Set H) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hspan_eq, RKHS.kerFun_dense H,
      Submodule.top_coe]
  exact hdense.isSeparable_iff.1 hsep_span

private lemma countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  obtain ⟨U, hUc, hUd⟩ := TopologicalSpace.exists_countable_dense E
  have hmem : ∀ i : ι, ∃ u ∈ Metric.ball (v i) (1 / 2) ∩ U, True := fun i ↦ by
    obtain ⟨u, hu⟩ := hUd.inter_open_nonempty (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
      ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨u, hu, trivial⟩
  choose u hu _ using hmem
  have hinj : Function.Injective (fun i : ι ↦ (⟨u i, (hu i).2⟩ : U)) := by
    intro i j hij
    by_contra hne
    have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hv.1 i, hv.1 j, hv.2 hne, hv.2 (Ne.symm hne)]
      norm_num
    have h1lt : (1 : ℝ) < dist (v i) (v j) := by
      have hsq : (1 : ℝ) ^ 2 < dist (v i) (v j) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := v i) (y := v j)]
    have hueq : u i = u j := congrArg Subtype.val hij
    have htri : dist (v i) (v j) ≤ dist (v i) (u i) + dist (u j) (v j) := by
      simpa only [hueq] using dist_triangle (v i) (u i) (v j)
    have hi : dist (v i) (u i) < 1 / 2 := by
      rw [dist_comm]
      exact Metric.mem_ball.1 (hu i).1
    have hj : dist (u j) (v j) < 1 / 2 := Metric.mem_ball.1 (hu j).1
    linarith
  have : Countable U := hUc.to_subtype
  exact hinj.countable

end Separability

section HilbertSchmidtAndTraceClass

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
  (μ : Measure T) [IsFiniteMeasure μ]
  (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2))

/-- Exact Hilbert–Schmidt energy of `toL2CLM H μ hcont` in any Hilbert basis `b` of `H`:
`E_b(toL2CLM H μ hcont) = ENNReal.ofReal (∫ x, scalarKernel H x x ∂μ)`. -/
theorem hilbertSchmidtEnergy_toL2CLM {ι : Type*} (b : HilbertBasis ι ℝ H) :
    (toL2CLM H μ hcont).hilbertSchmidtEnergy b = ENNReal.ofReal (∫ x, scalarKernel H x x ∂μ) := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_continuous_kernel H hcont
  have : Countable ι := countable_of_orthonormal b.orthonormal
  have hcol (i : ι) :
      ‖toL2CLM H μ hcont (b i)‖ₑ ^ 2 = ∫⁻ x, ‖(b i : T → ℝ) x‖ₑ ^ 2 ∂μ := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_toL2CLM H μ hcont (b i)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2top
        (RKHS.continuous_of_continuous_kernel hcont (b i)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hmeas (i : ι) : AEMeasurable (fun x : T ↦ ‖(b i : T → ℝ) x‖ₑ ^ 2) μ :=
    ((RKHS.continuous_of_continuous_kernel hcont (b i)).measurable.eNorm.pow_const 2).aemeasurable
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [hcol]
  rw [← lintegral_tsum hmeas]
  have hparseval (x : T) :
      (∑' i : ι, ‖(b i : T → ℝ) x‖ₑ ^ 2) = ENNReal.ofReal (scalarKernel H x x) := by
    have hpt (i : ι) : (b i : T → ℝ) x = ⟪b i, RKHS.kerFun H x 1⟫_ℝ := by
      rw [real_inner_comm, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    simp_rw [hpt]
    rw [b.tsum_eNorm_inner_sq (RKHS.kerFun H x 1), ← ofReal_norm, ← ENNReal.ofReal_pow
      (norm_nonneg _), norm_sq_kerFun_one]
  simp_rw [hparseval]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_scalarKernel_diag H μ hcont)
    (.of_forall (scalarKernel_diag_nonneg H))).symm

/-- `toL2CLM H μ hcont` is a Hilbert–Schmidt operator. -/
theorem isHilbertSchmidt_toL2CLM : (toL2CLM H μ hcont).IsHilbertSchmidt := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    hilbertSchmidtEnergy_toL2CLM]
  exact ENNReal.ofReal_ne_top

/-- Exact Hilbert–Schmidt norm-squared identity:
`‖toL2CLM H μ hcont‖_HS ^ 2 = ∫ x, scalarKernel H x x ∂μ`. -/
theorem sq_hilbertSchmidtNorm_toL2CLM :
    (toL2CLM H μ hcont).hilbertSchmidtNorm ^ 2 = ∫ x, scalarKernel H x x ∂μ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [(toL2CLM H μ hcont).sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_toL2CLM,
    ENNReal.toReal_ofReal (integral_nonneg (scalarKernel_diag_nonneg H))]

/-- `integralOp H μ hcont` belongs to the trace-class ideal on `Lp ℝ 2 μ`. -/
theorem integralOp_mem_traceClass :
    integralOp H μ hcont ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
  rw [integralOp_eq_toL2CLM_comp_adjoint]
  exact (isHilbertSchmidt_toL2CLM H μ hcont).comp_mem_traceClass
    (isHilbertSchmidt_toL2CLM H μ hcont).adjoint

private lemma operatorTrace_comp_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : F →L[ℝ] E) (hJ : J.IsHilbertSchmidt) :
    (J ∘L J.adjoint).operatorTrace = J.hilbertSchmidtNorm ^ 2 := by
  rw [ContinuousLinearMap.operatorTrace_def]
  have hterm : ∀ i,
      ⟪(exists_hilbertBasis ℝ E).choose_spec.choose i,
        (J ∘L J.adjoint) ((exists_hilbertBasis ℝ E).choose_spec.choose i)⟫_ℝ =
      ‖J.adjoint ((exists_hilbertBasis ℝ E).choose_spec.choose i)‖ ^ 2 := fun i ↦ by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  simp_rw [hterm]
  rw [hJ.adjoint.tsum_norm_sq_apply (exists_hilbertBasis ℝ E).choose_spec.choose,
    ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- Exact Mercer trace formula:
`(integralOp H μ hcont).operatorTrace = ∫ x, scalarKernel H x x ∂μ`. -/
theorem operatorTrace_integralOp :
    (integralOp H μ hcont).operatorTrace = ∫ x, scalarKernel H x x ∂μ := by
  rw [integralOp_eq_toL2CLM_comp_adjoint,
    operatorTrace_comp_adjoint (toL2CLM H μ hcont) (isHilbertSchmidt_toL2CLM H μ hcont),
    sq_hilbertSchmidtNorm_toL2CLM]

/-- Exact nuclear singular-value norm of `integralOp`:
`(integralOp H μ hcont).nuclearENorm = ENNReal.ofReal (∫ x, scalarKernel H x x ∂μ)`. -/
theorem nuclearENorm_integralOp :
    (integralOp H μ hcont).nuclearENorm = ENNReal.ofReal (∫ x, scalarKernel H x x ∂μ) := by
  have hle : (integralOp H μ hcont).nuclearENorm ≤
      ENNReal.ofReal (∫ x, scalarKernel H x x ∂μ) := by
    rw [integralOp_eq_toL2CLM_comp_adjoint]
    refine ((isHilbertSchmidt_toL2CLM H μ hcont).nuclearENorm_comp_le_ofReal
      (isHilbertSchmidt_toL2CLM H μ hcont).adjoint).trans_eq ?_
    rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint, ← sq, sq_hilbertSchmidtNorm_toL2CLM]
  have hnonneg : 0 ≤ (integralOp H μ hcont).operatorTrace := by
    rw [operatorTrace_integralOp]
    exact integral_nonneg (scalarKernel_diag_nonneg H)
  have hge : ∫ x, scalarKernel H x x ∂μ ≤ (integralOp H μ hcont).nuclearENorm.toReal := by
    rw [← operatorTrace_integralOp H μ hcont, ← Real.norm_of_nonneg hnonneg]
    exact ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
      (integralOp_mem_traceClass H μ hcont)
  have hfin : (integralOp H μ hcont).nuclearENorm ≠ ∞ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm hle ?_
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hge

end HilbertSchmidtAndTraceClass

/-! ### 3. Square-root isometry `Lp ℝ 2 μ ≃ₗᵢ[ℝ] H` (Wahba's lemma) -/

section SqrtIsometry

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ]
  (μ : Measure T) [IsFiniteMeasure μ]
  (hcont : Continuous (fun p : T × T ↦ RKHS.kernel H p.1 p.2))

/-- When `μ` assigns positive measure to every nonempty open set, the inclusion `toL2CLM H μ hcont`
is injective. -/
theorem injective_toL2CLM_of_isOpenPosMeasure [μ.IsOpenPosMeasure] :
    Function.Injective (toL2CLM H μ hcont) :=
  (ContinuousMap.toLp_injective μ).comp (toContinuousMapCLM_injective H hcont)

/-- When `μ` assigns positive measure to every nonempty open set,
`LinearMap.ker (toL2CLM H μ hcont)` is trivial. -/
theorem ker_toL2CLM_eq_bot_of_isOpenPosMeasure [μ.IsOpenPosMeasure] :
    LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_toL2CLM_of_isOpenPosMeasure H μ hcont)

private lemma polarFactor_adjoint_toL2CLM_surjective
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥) :
    Function.Surjective (toL2CLM H μ hcont).adjoint.polarFactor := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
  rw [ContinuousLinearMap.range_polarFactor, ← ContinuousLinearMap.orthogonal_ker]
  change (LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ))ᗮ = ⊤
  rw [hkerJ, Submodule.bot_orthogonal_eq_top]

variable [SecondCountableTopology T]

/-- Kernel of `integralOp H μ hcont` equals kernel of `(toL2CLM H μ hcont).adjoint`. -/
theorem ker_integralOp_eq_ker_adjoint :
    LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) =
      LinearMap.ker ((toL2CLM H μ hcont).adjoint : Lp ℝ 2 μ →ₗ[ℝ] H) := by
  rw [integralOp_eq_toL2CLM_comp_adjoint]
  have hcomp : toL2CLM H μ hcont ∘L (toL2CLM H μ hcont).adjoint =
      ContinuousLinearMap.adjoint ((toL2CLM H μ hcont).adjoint) ∘L
        (toL2CLM H μ hcont).adjoint := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  change (toL2CLM H μ hcont ∘L (toL2CLM H μ hcont).adjoint).ker =
    ((toL2CLM H μ hcont).adjoint).ker
  rw [hcomp]
  exact ContinuousLinearMap.ker_adjoint_comp_self ((toL2CLM H μ hcont).adjoint)

/-- The modulus `|J†|` of the adjoint inclusion equals `CFC.sqrt (integralOp H μ hcont)`. -/
theorem modulus_adjoint_toL2CLM :
    (toL2CLM H μ hcont).adjoint.modulus = CFC.sqrt (integralOp H μ hcont) := by
  rw [ContinuousLinearMap.modulus_eq_sqrt, ContinuousLinearMap.adjoint_adjoint,
    integralOp_eq_toL2CLM_comp_adjoint]

private lemma polarFactor_adjoint_toL2CLM_isometry
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (g : Lp ℝ 2 μ) :
    ‖(toL2CLM H μ hcont).adjoint.polarFactor g‖ = ‖g‖ := by
  have hinj : Function.Injective (toL2CLM H μ hcont).adjoint := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]
    change LinearMap.ker ((toL2CLM H μ hcont).adjoint : Lp ℝ 2 μ →ₗ[ℝ] H) = ⊥
    rw [← ker_integralOp_eq_ker_adjoint]
    exact hkerL
  exact ContinuousLinearMap.norm_polarFactor_apply_of_injective _ hinj g

variable {H μ hcont}

/-- **Wahba's Square-Root Isometry**: whenever the RKHS inclusion
`J := toL2CLM H μ hcont` and the integral operator `L_K := integralOp H μ hcont` both have trivial
kernels, the polar factor of `J†` yields a canonical linear isometric equivalence
`Lp ℝ 2 μ ≃ₗᵢ[ℝ] H` intertwining `CFC.sqrt L_K` with `J†` and `J`. -/
def l2EquivRKHS
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toL2CLM H μ hcont).adjoint.polarFactor.toLinearMap
      norm_map' := polarFactor_adjoint_toL2CLM_isometry H μ hcont hkerL }
    (polarFactor_adjoint_toL2CLM_surjective H μ hcont hkerJ)

/-- Underlying bounded linear action of `l2EquivRKHS`. -/
theorem l2EquivRKHS_apply
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (g : Lp ℝ 2 μ) :
    l2EquivRKHS hkerJ hkerL g = (toL2CLM H μ hcont).adjoint.polarFactor g := by
  rfl

/-- `l2EquivRKHS` sends `CFC.sqrt (integralOp H μ hcont) g` to `(toL2CLM H μ hcont).adjoint g`. -/
theorem l2EquivRKHS_cfcSqrt_integralOp
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (g : Lp ℝ 2 μ) :
    l2EquivRKHS hkerJ hkerL (CFC.sqrt (integralOp H μ hcont) g) =
      (toL2CLM H μ hcont).adjoint g := by
  rw [l2EquivRKHS_apply, ← modulus_adjoint_toL2CLM, ContinuousLinearMap.polarFactor_modulus_apply]

/-- Composition identity `toL2CLM ∘L l2EquivRKHS = CFC.sqrt (integralOp H μ hcont)`. -/
theorem toL2CLM_comp_l2EquivRKHS
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥) :
    (toL2CLM H μ hcont).comp (l2EquivRKHS hkerJ hkerL : Lp ℝ 2 μ →L[ℝ] H) =
      CFC.sqrt (integralOp H μ hcont) := by
  let U := l2EquivRKHS hkerJ hkerL
  have hU_clm : (U : Lp ℝ 2 μ →L[ℝ] H) = (toL2CLM H μ hcont).adjoint.polarFactor := by
    ext g
    rfl
  have hmod := ContinuousLinearMap.modulus_comp_adjoint_polarFactor (toL2CLM H μ hcont).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, modulus_adjoint_toL2CLM, ← hU_clm,
    LinearIsometryEquiv.adjoint_eq_symm] at hmod
  rw [← hmod]
  ext1 g
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (⇑(CFC.sqrt (integralOp H μ hcont))) (U.symm_apply_apply g)

/-- Pointwise evaluation of the composition identity:
`toL2CLM H μ hcont (l2EquivRKHS hkerJ hkerL g) = CFC.sqrt (integralOp H μ hcont) g`. -/
@[simp, grind =]
theorem toL2CLM_l2EquivRKHS_apply
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (g : Lp ℝ 2 μ) :
    toL2CLM H μ hcont (l2EquivRKHS hkerJ hkerL g) = CFC.sqrt (integralOp H μ hcont) g :=
  DFunLike.congr_fun (toL2CLM_comp_l2EquivRKHS hkerJ hkerL) g

/-- Norm preservation of `l2EquivRKHS`: `‖l2EquivRKHS hkerJ hkerL g‖ = ‖g‖`. -/
@[grind =]
theorem norm_l2EquivRKHS
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (g : Lp ℝ 2 μ) :
    ‖l2EquivRKHS hkerJ hkerL g‖ = ‖g‖ :=
  (l2EquivRKHS hkerJ hkerL).norm_map g

/-- Inner-product self-adjointness relation for `toL2CLM ∘ l2EquivRKHS`:
`⟪X, toL2CLM H μ hcont (l2EquivRKHS hkerJ hkerL g)⟫_ℝ = ⟪CFC.sqrt (integralOp H μ hcont) X, g⟫_ℝ`.
-/
theorem inner_toL2CLM_l2EquivRKHS
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (X g : Lp ℝ 2 μ) :
    ⟪X, toL2CLM H μ hcont (l2EquivRKHS hkerJ hkerL g)⟫_ℝ =
      ⟪CFC.sqrt (integralOp H μ hcont) X, g⟫_ℝ := by
  rw [toL2CLM_l2EquivRKHS_apply, ← ContinuousLinearMap.adjoint_inner_left,
    (ContinuousLinearMap.nonneg_iff_isPositive.1
      (CFC.sqrt_nonneg (integralOp H μ hcont))).isSelfAdjoint.adjoint_eq]

/-- Inverse characterization:
`toL2CLM H μ hcont f = CFC.sqrt (integralOp H μ hcont) ((l2EquivRKHS hkerJ hkerL).symm f)`. -/
theorem toL2CLM_eq_cfcSqrt_l2EquivRKHS_symm
    (hkerJ : LinearMap.ker (toL2CLM H μ hcont : H →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (hkerL : LinearMap.ker (integralOp H μ hcont : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) = ⊥)
    (f : H) :
    toL2CLM H μ hcont f =
      CFC.sqrt (integralOp H μ hcont) ((l2EquivRKHS hkerJ hkerL).symm f) := by
  rw [← toL2CLM_l2EquivRKHS_apply hkerJ hkerL ((l2EquivRKHS hkerJ hkerL).symm f),
    LinearIsometryEquiv.apply_symm_apply]

end SqrtIsometry

/-! ### 4. Unit-interval Lebesgue measure specialization and concrete examples -/

section UnitIccSpecialization

/-- Canonical Lebesgue pullback measure on the compact unit interval `Set.Icc (0 : ℝ) 1`. -/
@[expose]
def unitIccMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

/-- Definitional formula for `unitIccMeasure`. -/
theorem unitIccMeasure_def : unitIccMeasure = Measure.comap Subtype.val volume := by
  rfl

/-- `unitIccMeasure` gives total mass `1` to `Set.Icc (0 : ℝ) 1`. -/
theorem unitIccMeasure_univ : unitIccMeasure Set.univ = 1 := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  rw [unitIccMeasure_def, hemb.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
  change volume (Set.Icc (0 : ℝ) 1) = 1
  rw [Real.volume_Icc]
  norm_num

/-- `unitIccMeasure` is a finite measure. -/
instance instIsFiniteMeasureUnitIccMeasure : IsFiniteMeasure unitIccMeasure :=
  ⟨by rw [unitIccMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- `unitIccMeasure` assigns strictly positive measure to every nonempty open subset of
`Set.Icc (0 : ℝ) 1`. -/
instance instIsOpenPosMeasureUnitIccMeasure : unitIccMeasure.IsOpenPosMeasure where
  open_pos U hU hUne := by
    rcases hUne with ⟨⟨x, hx⟩, hxU⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hxU
    let a : ℝ := max 0 (x - ε)
    let b : ℝ := min 1 (x + ε)
    have hab : a < b := by
      have ha1 : a < 1 := max_lt zero_lt_one (by linarith [hx.2])
      have ha2 : a < x + ε := max_lt (by linarith [hx.1]) (by linarith)
      exact lt_min ha1 ha2
    have hsub : Set.Ioo a b ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 1)) := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_max_left 0 (x - ε)).trans ht.1.le, ht.2.le.trans (min_le_left 1 (x + ε))⟩
      have ht_ball : t ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (x - ε), ht.1],
          by linarith [min_le_right 1 (x + ε), ht.2]⟩
      exact ⟨⟨t, ht_icc⟩, hball ht_ball, rfl⟩
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Icc
    have hpos : 0 < unitIccMeasure (Subtype.val ⁻¹' V) := by
      rw [unitIccMeasure_def, hemb.comap_apply]
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    exact hpos.ne'

/-- Canonical linear isometric equivalence between `Lp ℝ 2 unitIccMeasure` and
`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def lpUnitIccEquiv :
    Lp ℝ 2 unitIccMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (MeasureTheory.Lp.comapSubtypeEquivₗᵢ ℝ volume measurableSet_Icc).symm

/-- Definitional formula for `lpUnitIccEquiv`. -/
theorem lpUnitIccEquiv_def :
    lpUnitIccEquiv = (MeasureTheory.Lp.comapSubtypeEquivₗᵢ ℝ volume measurableSet_Icc).symm := by
  rfl

/-- Almost-everywhere representative of `lpUnitIccEquiv g` on `volume.restrict (Set.Icc 0 1)`. -/
theorem coeFn_lpUnitIccEquiv (g : Lp ℝ 2 unitIccMeasure) :
    (lpUnitIccEquiv g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Function.extend Subtype.val (⇑g) 0 :=
  MeasureTheory.Lp.coeFn_comapSubtypeEquivₗᵢ_symm measurableSet_Icc g

/-- Almost-everywhere representative of `lpUnitIccEquiv.symm f` on `unitIccMeasure`. -/
theorem coeFn_lpUnitIccEquiv_symm (f : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (lpUnitIccEquiv.symm f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccMeasure] f ∘ Subtype.val :=
  MeasureTheory.Lp.coeFn_comapSubtypeEquivₗᵢ measurableSet_Icc f

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ]
  (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ RKHS.kernel H p.1 p.2))

/-- Canonical continuous inclusion `H →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`
transported along `lpUnitIccEquiv`. -/
def toL2UnitIccCLM : H →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (lpUnitIccEquiv : Lp ℝ 2 unitIccMeasure →L[ℝ]
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).comp (toL2CLM H unitIccMeasure hcont)

/-- Definitional formula for `toL2UnitIccCLM`. -/
theorem toL2UnitIccCLM_def :
    toL2UnitIccCLM H hcont =
      (lpUnitIccEquiv : Lp ℝ 2 unitIccMeasure →L[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).comp (toL2CLM H unitIccMeasure hcont) := by
  rfl

/-- Almost-everywhere representative of `toL2UnitIccCLM H hcont f` on
`volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem coeFn_toL2UnitIccCLM (f : H) :
    (toL2UnitIccCLM H hcont f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Function.extend Subtype.val (⇑f) 0 := by
  refine (coeFn_lpUnitIccEquiv (toL2CLM H unitIccMeasure hcont f)).trans ?_
  rw [Filter.EventuallyEq, ae_restrict_iff_subtype measurableSet_Icc]
  filter_upwards [coeFn_toL2CLM H unitIccMeasure hcont f] with x hx
  rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
  exact hx

/-- `toL2UnitIccCLM` is unconditionally injective for any continuous-kernel RKHS on `[0, 1]`. -/
theorem injective_toL2UnitIccCLM : Function.Injective (toL2UnitIccCLM H hcont) :=
  lpUnitIccEquiv.injective.comp (injective_toL2CLM_of_isOpenPosMeasure H unitIccMeasure hcont)

/-- Triviality of the kernel of `toL2UnitIccCLM`. -/
theorem ker_toL2UnitIccCLM_eq_bot :
    LinearMap.ker (toL2UnitIccCLM H hcont :
      H →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_toL2UnitIccCLM H hcont)

/-- Reproducing-kernel integral operator transported to
`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def integralOpUnitIcc :
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  lpUnitIccEquiv.conjStarAlgEquiv (integralOp H unitIccMeasure hcont)

/-- Definitional formula for `integralOpUnitIcc`. -/
theorem integralOpUnitIcc_def :
    integralOpUnitIcc H hcont =
      lpUnitIccEquiv.conjStarAlgEquiv (integralOp H unitIccMeasure hcont) := by
  rfl

/-- Factorization `integralOpUnitIcc = toL2UnitIccCLM ∘L toL2UnitIccCLM†`. -/
theorem integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint :
    integralOpUnitIcc H hcont = (toL2UnitIccCLM H hcont).comp (toL2UnitIccCLM H hcont).adjoint := by
  rw [integralOpUnitIcc_def, toL2UnitIccCLM_def, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.conjStarAlgEquiv_apply, integralOp_eq_toL2CLM_comp_adjoint,
    lpUnitIccEquiv.adjoint_eq_symm]
  simp only [ContinuousLinearMap.comp_assoc]

/-- `integralOpUnitIcc` is self-adjoint. -/
theorem isSelfAdjoint_integralOpUnitIcc : IsSelfAdjoint (integralOpUnitIcc H hcont) := by
  rw [integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint]
  exact (ContinuousLinearMap.isPositive_self_comp_adjoint (toL2UnitIccCLM H hcont)).isSelfAdjoint

/-- `integralOpUnitIcc` is a positive operator. -/
theorem isPositive_integralOpUnitIcc : (integralOpUnitIcc H hcont).IsPositive := by
  rw [integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (toL2UnitIccCLM H hcont)

/-- `integralOpUnitIcc` is nonnegative in the Loewner order. -/
theorem nonneg_integralOpUnitIcc : 0 ≤ integralOpUnitIcc H hcont :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_integralOpUnitIcc H hcont)

/-- `integralOpUnitIcc` is a compact operator. -/
theorem isCompactOperator_integralOpUnitIcc :
    IsCompactOperator (integralOpUnitIcc H hcont) := by
  rw [integralOpUnitIcc_def, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  have hc : IsCompactOperator (integralOp H unitIccMeasure hcont) :=
    isCompactOperator_integralOp H unitIccMeasure hcont
  exact (hc.clm_comp (lpUnitIccEquiv : Lp ℝ 2 unitIccMeasure →L[ℝ]
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))).comp_clm
    (lpUnitIccEquiv.symm : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 unitIccMeasure)

/-- `integralOpUnitIcc` belongs to the trace-class ideal. -/
theorem integralOpUnitIcc_mem_traceClass :
    integralOpUnitIcc H hcont ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))).finiteSubmodule := by
  rw [integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint]
  have hhs : (toL2UnitIccCLM H hcont).IsHilbertSchmidt := by
    rw [toL2UnitIccCLM_def]
    exact (isHilbertSchmidt_toL2CLM H unitIccMeasure hcont).comp_left _
  exact hhs.comp_mem_traceClass hhs.adjoint

/-- Exact trace formula for `integralOpUnitIcc`:
`(integralOpUnitIcc H hcont).operatorTrace` equals
`∫ x : Set.Icc (0 : ℝ) 1, scalarKernel H x x ∂unitIccMeasure`. -/
theorem operatorTrace_integralOpUnitIcc :
    (integralOpUnitIcc H hcont).operatorTrace =
      ∫ x : Set.Icc (0 : ℝ) 1, scalarKernel H x x ∂unitIccMeasure := by
  have hhs : (toL2UnitIccCLM H hcont).IsHilbertSchmidt := by
    rw [toL2UnitIccCLM_def]
    exact (isHilbertSchmidt_toL2CLM H unitIccMeasure hcont).comp_left _
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hnorm_eq : (toL2UnitIccCLM H hcont).hilbertSchmidtNorm =
      (toL2CLM H unitIccMeasure hcont).hilbertSchmidtNorm := by
    rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
      ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    congr 2
    refine tsum_congr fun i ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    congr 2
    exact lpUnitIccEquiv.norm_map (toL2CLM H unitIccMeasure hcont (b i))
  rw [integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint,
    operatorTrace_comp_adjoint (toL2UnitIccCLM H hcont) hhs, hnorm_eq,
    sq_hilbertSchmidtNorm_toL2CLM]

/-- Triviality of `ker (integralOpUnitIcc H hcont)` is equivalent to triviality of
`ker (integralOp H unitIccMeasure hcont)`. -/
theorem ker_integralOpUnitIcc_eq_iff :
    LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥ ↔
      LinearMap.ker (integralOp H unitIccMeasure hcont :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure) = ⊥ := by
  simp only [LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]
  rw [integralOpUnitIcc_def, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  constructor
  · intro hinj g₁ g₂ hg
    apply lpUnitIccEquiv.injective
    apply hinj
    simpa [ContinuousLinearMap.comp_apply] using congrArg lpUnitIccEquiv hg
  · intro hinj f₁ f₂ hf
    apply lpUnitIccEquiv.symm.injective
    apply hinj
    apply lpUnitIccEquiv.injective
    simpa [ContinuousLinearMap.comp_apply] using hf

variable {H hcont}

/-- **Unit-interval square-root isometry**: when `ker (integralOpUnitIcc H hcont) = ⊥`,
`l2UnitIccEquivRKHS` is a linear isometric equivalence
`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℝ] H`. -/
def l2UnitIccEquivRKHS
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥) :
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℝ] H :=
  lpUnitIccEquiv.symm.trans
    (l2EquivRKHS (ker_toL2CLM_eq_bot_of_isOpenPosMeasure H unitIccMeasure hcont)
      ((ker_integralOpUnitIcc_eq_iff H hcont).1 hkerL))

private lemma cfcSqrt_integralOpUnitIcc :
    CFC.sqrt (integralOpUnitIcc H hcont) =
      lpUnitIccEquiv.conjStarAlgEquiv (CFC.sqrt (integralOp H unitIccMeasure hcont)) := by
  refine CFC.sqrt_unique ?_ (map_nonneg lpUnitIccEquiv.conjStarAlgEquiv
    (CFC.sqrt_nonneg (integralOp H unitIccMeasure hcont)))
  rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (nonneg_integralOp H unitIccMeasure hcont),
    integralOpUnitIcc_def]

/-- `l2UnitIccEquivRKHS` sends `CFC.sqrt (integralOpUnitIcc H hcont) g` to
`(toL2UnitIccCLM H hcont).adjoint g`. -/
theorem l2UnitIccEquivRKHS_cfcSqrt_integralOpUnitIcc
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    l2UnitIccEquivRKHS hkerL (CFC.sqrt (integralOpUnitIcc H hcont) g) =
      (toL2UnitIccCLM H hcont).adjoint g := by
  rw [l2UnitIccEquivRKHS, LinearIsometryEquiv.trans_apply, cfcSqrt_integralOpUnitIcc,
    LinearIsometryEquiv.conjStarAlgEquiv_apply, toL2UnitIccCLM_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    lpUnitIccEquiv.adjoint_eq_symm]
  change l2EquivRKHS _ _ (lpUnitIccEquiv.symm (lpUnitIccEquiv
      (CFC.sqrt (integralOp H unitIccMeasure hcont) (lpUnitIccEquiv.symm g)))) =
    (toL2CLM H unitIccMeasure hcont).adjoint (lpUnitIccEquiv.symm g)
  rw [LinearIsometryEquiv.symm_apply_apply, l2EquivRKHS_cfcSqrt_integralOp]

/-- Composition identity
`toL2UnitIccCLM ∘L l2UnitIccEquivRKHS = CFC.sqrt (integralOpUnitIcc H hcont)`. -/
theorem toL2UnitIccCLM_comp_l2UnitIccEquivRKHS
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥) :
    (toL2UnitIccCLM H hcont).comp
        (l2UnitIccEquivRKHS hkerL : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] H) =
      CFC.sqrt (integralOpUnitIcc H hcont) := by
  ext1 g
  simp only [ContinuousLinearMap.comp_apply, toL2UnitIccCLM_def, cfcSqrt_integralOpUnitIcc,
    LinearIsometryEquiv.conjStarAlgEquiv_apply]
  change lpUnitIccEquiv (toL2CLM H unitIccMeasure hcont
      (l2EquivRKHS (ker_toL2CLM_eq_bot_of_isOpenPosMeasure H unitIccMeasure hcont)
        ((ker_integralOpUnitIcc_eq_iff H hcont).1 hkerL) (lpUnitIccEquiv.symm g))) =
    lpUnitIccEquiv (CFC.sqrt (integralOp H unitIccMeasure hcont) (lpUnitIccEquiv.symm g))
  rw [toL2CLM_l2EquivRKHS_apply]

/-- Pointwise evaluation of `toL2UnitIccCLM` composed with `l2UnitIccEquivRKHS`. -/
@[simp, grind =]
theorem toL2UnitIccCLM_l2UnitIccEquivRKHS_apply
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    toL2UnitIccCLM H hcont (l2UnitIccEquivRKHS hkerL g) =
      CFC.sqrt (integralOpUnitIcc H hcont) g :=
  DFunLike.congr_fun (toL2UnitIccCLM_comp_l2UnitIccEquivRKHS hkerL) g

/-- Norm preservation of `l2UnitIccEquivRKHS`. -/
@[grind =]
theorem norm_l2UnitIccEquivRKHS
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ‖l2UnitIccEquivRKHS hkerL g‖ = ‖g‖ :=
  (l2UnitIccEquivRKHS hkerL).norm_map g

/-- Inner-product self-adjointness relation for `toL2UnitIccCLM ∘ l2UnitIccEquivRKHS`. -/
theorem inner_toL2UnitIccCLM_l2UnitIccEquivRKHS
    (hkerL : LinearMap.ker (integralOpUnitIcc H hcont :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥)
    (X g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⟪X, toL2UnitIccCLM H hcont (l2UnitIccEquivRKHS hkerL g)⟫_ℝ =
      ⟪CFC.sqrt (integralOpUnitIcc H hcont) X, g⟫_ℝ := by
  rw [toL2UnitIccCLM_l2UnitIccEquivRKHS_apply, ← ContinuousLinearMap.adjoint_inner_left,
    (ContinuousLinearMap.nonneg_iff_isPositive.1
      (CFC.sqrt_nonneg (integralOpUnitIcc H hcont))).isSelfAdjoint.adjoint_eq]

end UnitIccSpecialization

section Witnesses

private local instance instFactZeroLtOneUnitIcc : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The reproducing kernel of `TaylorSobolevSpace 1 0 1` (`W_2^1[0, 1]`) is jointly continuous on
`[0, 1] × [0, 1]`. -/
theorem continuous_kernel_taylorSobolev1 :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      RKHS.kernel (TaylorSobolev.TaylorSobolevSpace 1 0 1) p.1 p.2) :=
  (RKHS.continuous_kernel_iff_continuous_kerFun (TaylorSobolev.TaylorSobolevSpace 1 0 1)).mpr
    (TaylorSobolev.continuous_kerFun 1 0 1)

/-- On `TaylorSobolevSpace 1 0 1`, `scalarKernel` evaluates to `1 + min x y`. -/
theorem scalarKernel_taylorSobolev1_apply (x y : Set.Icc (0 : ℝ) 1) :
    scalarKernel (TaylorSobolev.TaylorSobolevSpace 1 0 1) x y = 1 + min (x : ℝ) (y : ℝ) := by
  rw [scalarKernel_def, ← RKHS.scalarKer_apply, TaylorSobolev.scalarKer_unit1_apply,
    TaylorSobolev.unitKernel1_eq_one_add_min, min_comm]

/-- The canonical `L²` inclusion of `TaylorSobolevSpace 1 0 1` is injective. -/
theorem injective_toL2UnitIccCLM_taylorSobolev1 :
    Function.Injective
      (toL2UnitIccCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1) continuous_kernel_taylorSobolev1) :=
  injective_toL2UnitIccCLM _ continuous_kernel_taylorSobolev1

/-- The integral operator `integralOpUnitIcc` for `TaylorSobolevSpace 1 0 1` is nonzero. -/
theorem integralOpUnitIcc_taylorSobolev1_ne_zero :
    integralOpUnitIcc (TaylorSobolev.TaylorSobolevSpace 1 0 1)
      continuous_kernel_taylorSobolev1 ≠ 0 := by
  intro h0
  have h1 : toL2UnitIccCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
      continuous_kernel_taylorSobolev1 (TaylorSobolev.constOne 1 0 1) = 0 := by
    have hnorm : ‖(toL2UnitIccCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
        continuous_kernel_taylorSobolev1).adjoint
        (toL2UnitIccCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
          continuous_kernel_taylorSobolev1 (TaylorSobolev.constOne 1 0 1))‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, ← integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint,
        h0, zero_apply, inner_zero_left]
    have hadj0 : (toL2UnitIccCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
        continuous_kernel_taylorSobolev1).adjoint
        (toL2UnitIccCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
          continuous_kernel_taylorSobolev1 (TaylorSobolev.constOne 1 0 1)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hinner := congrArg (fun u ↦ ⟪TaylorSobolev.constOne 1 0 1, u⟫_ℝ) hadj0
    simp only [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      inner_zero_right, sq_eq_zero_iff, norm_eq_zero] at hinner
    exact hinner
  have hne : TaylorSobolev.constOne 1 0 1 ≠ 0 := by
    intro hc
    have h0' := congrArg (fun u : TaylorSobolev.TaylorSobolevSpace 1 0 1 ↦ u.initJet 0) hc
    simp at h0'
  exact hne (injective_toL2UnitIccCLM_taylorSobolev1 (h1.trans (map_zero _).symm))

/-- The inclusion `toL2CLM (TaylorSobolevSpace 1 0 1) unitIccMeasure` has dense range in
`Lp ℝ 2 unitIccMeasure`, via Weierstrass polynomial approximation and `TaylorSobolev.ofContDiffOn`.
-/
theorem denseRange_toL2CLM_taylorSobolev1 :
    DenseRange (toL2CLM (TaylorSobolev.TaylorSobolevSpace 1 0 1) unitIccMeasure
      continuous_kernel_taylorSobolev1) := by
  have hpoly_cd : ∀ P : Polynomial ℝ,
      ContDiffOn ℝ (1 : ℕ) (fun x : ℝ ↦ P.eval x) (Set.Icc 0 1) := fun P ↦ by
    have heq : (fun x : ℝ ↦ P.eval x) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i :=
      funext fun x ↦ P.eval_eq_sum_range x
    rw [heq]
    exact (ContDiff.sum fun i _ ↦ (contDiff_id.pow i).const_smul (P.coeff i)).contDiffOn
  have hpoly : DenseRange (fun P : Polynomial ℝ ↦
      toContinuousMapCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
        continuous_kernel_taylorSobolev1
        (TaylorSobolev.ofContDiffOn 1 0 1 (fun x : ℝ ↦ P.eval x) (hpoly_cd P))) := by
    rw [denseRange_iff_closure_range]
    ext f
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    have hf := continuousMap_mem_polynomialFunctions_closure 0 1 f
    refine closure_mono ?_ hf
    rintro g hg
    change g ∈ (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) at hg
    rw [polynomialFunctions_coe] at hg
    obtain ⟨P, rfl⟩ := hg
    refine ⟨P, ContinuousMap.ext fun x ↦ ?_⟩
    rw [toContinuousMapCLM_apply]
    change (TaylorSobolev.ofContDiffOn 1 0 1 (fun t : ℝ ↦ P.eval t) (hpoly_cd P)) x =
      P.eval (x : ℝ)
    exact TaylorSobolev.ofContDiffOn_apply 1 0 1 (fun t : ℝ ↦ P.eval t) (hpoly_cd P) x
  have hcont_range :
      DenseRange (toContinuousMapCLM (TaylorSobolev.TaylorSobolevSpace 1 0 1)
        continuous_kernel_taylorSobolev1) :=
    hpoly.mono (Set.range_subset_iff.2 fun P ↦ ⟨_, rfl⟩)
  rw [toL2CLM_def, ContinuousLinearMap.coe_comp]
  exact (ContinuousMap.toLp_denseRange (α := Set.Icc (0 : ℝ) 1) (E := ℝ) (μ := unitIccMeasure)
    (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top).comp hcont_range
    (ContinuousMap.toLp 2 unitIccMeasure ℝ).continuous

/-- Joint non-vacuity witness: `ker (integralOpUnitIcc)` is trivial on `TaylorSobolevSpace 1 0 1`.
-/
theorem ker_integralOpUnitIcc_taylorSobolev1_eq_bot :
    LinearMap.ker (integralOpUnitIcc (TaylorSobolev.TaylorSobolevSpace 1 0 1)
      continuous_kernel_taylorSobolev1 :
      Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) = ⊥ := by
  rw [ker_integralOpUnitIcc_eq_iff, ker_integralOp_eq_ker_adjoint]
  change ((toL2CLM (TaylorSobolev.TaylorSobolevSpace 1 0 1) unitIccMeasure
    continuous_kernel_taylorSobolev1).adjoint).ker = ⊥
  have htop : ((toL2CLM (TaylorSobolev.TaylorSobolevSpace 1 0 1) unitIccMeasure
      continuous_kernel_taylorSobolev1 :
        TaylorSobolev.TaylorSobolevSpace 1 0 1 →ₗ[ℝ]
          Lp ℝ 2 unitIccMeasure).range).topologicalClosure = ⊤ :=
    eq_top_iff.2 fun x _ ↦ denseRange_toL2CLM_taylorSobolev1 x
  rw [← ContinuousLinearMap.orthogonal_range, ← Submodule.orthogonal_closure]
  exact (Submodule.orthogonal_eq_bot_iff.2 htop)

/-- Concrete infinite-dimensional instance of Wahba's square-root isometry
`Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℝ] TaylorSobolevSpace 1 0 1`. -/
def l2UnitIccEquivTaylorSobolev1 :
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℝ]
      TaylorSobolev.TaylorSobolevSpace 1 0 1 :=
  l2UnitIccEquivRKHS ker_integralOpUnitIcc_taylorSobolev1_eq_bot

/-- Exact trace of the `W_2^1[0, 1]` integral operator:
`(integralOpUnitIcc (TaylorSobolevSpace 1 0 1) ...).operatorTrace = 3 / 2`. -/
theorem operatorTrace_integralOpUnitIcc_taylorSobolev1 :
    (integralOpUnitIcc (TaylorSobolev.TaylorSobolevSpace 1 0 1)
      continuous_kernel_taylorSobolev1).operatorTrace = 3 / 2 := by
  rw [operatorTrace_integralOpUnitIcc]
  have hdiag : (fun x : Set.Icc (0 : ℝ) 1 ↦
      scalarKernel (TaylorSobolev.TaylorSobolevSpace 1 0 1) x x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ 1 + (x : ℝ) := funext fun x ↦ by
    rw [scalarKernel_taylorSobolev1_apply, min_self]
  rw [hdiag, unitIccMeasure_def]
  change ∫ x : Set.Icc (0 : ℝ) 1, (fun y : ℝ ↦ 1 + y) x ∂(volume.comap Subtype.val) = 3 / 2
  rw [integral_subtype_comap measurableSet_Icc (fun y : ℝ ↦ 1 + y),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y)
      (continuous_const.intervalIntegrable 0 1) (continuous_id'.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]
  norm_num

/-- Sharpness witness for `hkerL`: on the nontrivial 1D constant-function RKHS over `[0, 1]`,
`toL2UnitIccCLM` is injective (`ker J = ⊥`), yet `ker (integralOpUnitIcc) ≠ ⊥` (witnessed by
`1_{[0, 1/2]} - 1_{(1/2, 1]}`), showing `hkerL` is not redundant in `l2UnitIccEquivRKHS`. -/
theorem exists_injective_toL2UnitIccCLM_ker_integralOpUnitIcc_ne_bot :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Set.Icc (0 : ℝ) 1) ℝ)
      (hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        RKHS.kernel H p.1 p.2)),
      Nontrivial H ∧
      Function.Injective (toL2UnitIccCLM H hcont) ∧
      integralOpUnitIcc H hcont ≠ 0 ∧
      LinearMap.ker (integralOpUnitIcc H hcont :
        Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
          Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ≠ ⊥ := by
  let K : Matrix (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) (ℝ →L[ℝ] ℝ) :=
    RKHS.outerKernel ℝ (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))
  let H := RKHS.OfKernel K
  have hker_eq : ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      RKHS.kernel H p.1 p.2 = ContinuousLinearMap.id ℝ ℝ := fun p ↦ by
    rw [RKHS.OfKernel.kernel_ofKernel]
    apply ContinuousLinearMap.ext_ring
    simp [K]
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      RKHS.kernel H p.1 p.2) := by
    simp_rw [hker_eq]
    exact continuous_const
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hk_at : RKHS.kerFun H x₀ (1 : ℝ) x₀ = 1 := by
    rw [RKHS.kerFun_apply, hker_eq (x₀, x₀), ContinuousLinearMap.id_apply]
  have hnt : Nontrivial H := by
    refine ⟨⟨RKHS.kerFun H x₀ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun f : H ↦ f x₀) h
    rw [hk_at, RKHS.coe_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hcont, hnt,
    injective_toL2UnitIccCLM H hcont, ?_, ?_⟩
  · intro h0
    let hk : H := RKHS.kerFun H x₀ (1 : ℝ)
    have hne : hk ≠ 0 := by
      intro hhk
      have hev := congrArg (fun f : H ↦ f x₀) hhk
      rw [RKHS.coe_zero, Pi.zero_apply] at hev
      exact one_ne_zero (hk_at.symm.trans hev)
    have hadj0 : (toL2UnitIccCLM H hcont).adjoint (toL2UnitIccCLM H hcont hk) = 0 := by
      have hnorm : ‖(toL2UnitIccCLM H hcont).adjoint (toL2UnitIccCLM H hcont hk)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.comp_apply, ← integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint,
          h0, zero_apply, inner_zero_left]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hzero : toL2UnitIccCLM H hcont hk = 0 := by
      have hin := congrArg (fun u : H ↦ ⟪hk, u⟫_ℝ) hadj0
      simp only [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
        inner_zero_right, sq_eq_zero_iff, norm_eq_zero] at hin
      exact hin
    exact hne (injective_toL2UnitIccCLM H hcont (hzero.trans (map_zero _).symm))
  · let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let s₁ : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
    let s₂ : Set ℝ := Set.Ioc (1 / 2) 1
    have hs₁m : MeasurableSet s₁ := measurableSet_Icc
    have hs₂m : MeasurableSet s₂ := measurableSet_Ioc
    have hμs₁ : μI s₁ = ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_apply hs₁m, Set.inter_eq_left.2
        (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
      norm_num
    have hμs₂ : μI s₂ = ENNReal.ofReal (1 / 2) := by
      rw [Measure.restrict_apply hs₂m, Set.inter_eq_left.2
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))), Real.volume_Ioc]
      norm_num
    have hμs₁_top : μI s₁ ≠ ∞ := by rw [hμs₁]; exact ENNReal.ofReal_ne_top
    have hμs₂_top : μI s₂ ≠ ∞ := by rw [hμs₂]; exact ENNReal.ofReal_ne_top
    let u₁ : Lp ℝ 2 μI := MeasureTheory.indicatorConstLp 2 hs₁m hμs₁_top (1 : ℝ)
    let u₂ : Lp ℝ 2 μI := MeasureTheory.indicatorConstLp 2 hs₂m hμs₂_top (1 : ℝ)
    let g : Lp ℝ 2 μI := u₁ - u₂
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.2 fun t ht1 ht2 ↦ by
        linarith [ht1.2, ht2.1]
      have horth : ⟪u₁, u₂⟫_ℝ = 0 := by
        rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hs₁m hs₂m
          hμs₁_top hμs₂_top, hdisj.inter_eq]
        simp
      have hsq : ‖g‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
        simp only [g, sub_eq_add_neg, sq]
        simpa only [norm_neg] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) u₁ (-u₂)
            (by rw [inner_neg_right, horth, neg_zero])
      have hu₁_norm : ‖u₁‖ ^ 2 = 1 / 2 := by
        rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Measure.real_def, hμs₁,
          ENNReal.toReal_ofReal (by norm_num), norm_one, one_mul, ENNReal.toReal_ofNat,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hg0, norm_zero, zero_pow two_ne_zero, hu₁_norm] at hsq
      linarith [sq_nonneg ‖u₂‖]
    have hg_ker : g ∈ LinearMap.ker (integralOpUnitIcc H hcont : Lp ℝ 2 μI →ₗ[ℝ] Lp ℝ 2 μI) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        integralOpUnitIcc_eq_toL2UnitIccCLM_comp_adjoint, ContinuousLinearMap.comp_apply]
      have hadj : (toL2UnitIccCLM H hcont).adjoint g = 0 := by
        refine RKHS.ext fun y ↦ ?_
        have hconst : (toL2UnitIccCLM H hcont).adjoint g y =
            ⟪RKHS.kerFun H y 1, (toL2UnitIccCLM H hcont).adjoint g⟫_ℝ := by
          rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
        rw [hconst, real_inner_comm, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
        have hker_one : (toL2UnitIccCLM H hcont (RKHS.kerFun H y 1) : ℝ → ℝ) =ᵐ[μI]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [coeFn_toL2UnitIccCLM H hcont (RKHS.kerFun H y 1),
            ae_restrict_mem measurableSet_Icc] with t ht hticc
          rw [ht]
          change Function.extend Subtype.val (⇑(RKHS.kerFun H y 1)) 0
            (⟨t, hticc⟩ : Set.Icc (0 : ℝ) 1).val = 1
          rw [Subtype.val_injective.extend_apply, RKHS.kerFun_apply,
            hker_eq (⟨t, hticc⟩, y)]
          simp
        have hint_eq : ∫ t, ⟪g t, (toL2UnitIccCLM H hcont (RKHS.kerFun H y 1)) t⟫_ℝ ∂μI =
            ∫ t, g t ∂μI := by
          refine integral_congr_ae (hker_one.mono fun t ht ↦ ?_)
          dsimp only
          rw [ht, RCLike.inner_apply, conj_trivial, one_mul]
        rw [hint_eq]
        have hg_ae : (g : ℝ → ℝ) =ᵐ[μI]
            (s₁.indicator (fun _ ↦ (1 : ℝ)) - s₂.indicator (fun _ ↦ (1 : ℝ))) := by
          filter_upwards [Lp.coeFn_sub u₁ u₂,
            indicatorConstLp_coeFn (p := 2) (μ := μI) (hs := hs₁m) (hμs := hμs₁_top)
              (c := (1 : ℝ)),
            indicatorConstLp_coeFn (p := 2) (μ := μI) (hs := hs₂m) (hμs := hμs₂_top)
              (c := (1 : ℝ))]
            with t hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
          rfl
        have hint_sub :
            ∫ t, (s₁.indicator (fun _ ↦ (1 : ℝ)) - s₂.indicator (fun _ ↦ (1 : ℝ))) t ∂μI =
              (∫ t, s₁.indicator (fun _ ↦ (1 : ℝ)) t ∂μI) -
                ∫ t, s₂.indicator (fun _ ↦ (1 : ℝ)) t ∂μI := by
          simp_rw [Pi.sub_apply]
          exact integral_sub
            ((integrable_indicator_iff hs₁m).2 (integrableOn_const (C := (1 : ℝ)) hμs₁_top))
            ((integrable_indicator_iff hs₂m).2 (integrableOn_const (C := (1 : ℝ)) hμs₂_top))
        rw [integral_congr_ae hg_ae, hint_sub,
          integral_indicator hs₁m, integral_indicator hs₂m, setIntegral_const, setIntegral_const,
          Measure.real_def, Measure.real_def, hμs₁, hμs₂, RKHS.coe_zero, Pi.zero_apply]
        simp
      rw [hadj, map_zero]
    intro hbot
    rw [hbot, Submodule.mem_bot] at hg_ker
    exact hg_ne hg_ker

end Witnesses

end RKHS.ContinuousKernel
