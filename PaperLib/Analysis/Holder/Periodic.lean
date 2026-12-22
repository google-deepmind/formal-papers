module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Bilinear
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Periodic Banach-Valued Hölder Spaces and Fourier Modes

Canonical `T`-periodic Banach-valued Hölder spaces `C_T^{0,β}(ℝ, E)` (`PeriodicHolderSpace`) and
`C_T^{1,β}(ℝ, E)` (`PeriodicC1HolderSpace`) built directly atop `TauCeti.HolderSpace`.

## Main declarations

* `TauCeti.holderWith_of_lipschitzWith`, `TauCeti.nnHolderNorm_le_of_lipschitzWith`:
  multiplicative Lipschitz-to-Hölder interpolation bound `[f]_β ≤ (2 M)^(1 - β) L^β` (`β ≤ 1`).
* `TauCeti.periodicHolderSubmodule`, `TauCeti.isClosed_periodicHolderSubmodule`,
  `TauCeti.PeriodicHolderSpace`: closed `ℝ`-submodule and Banach space of `T`-periodic `C^{0,β}`
  functions with exact `HolderSpace` norm, `NormedSpace ℝ`/`ℂ`, `CompleteSpace`, CLMs (`toHolderL`,
  `toBoundedContinuousFunctionCLM`, `evalCLM`, `constL` with closed range, `compLeftL`,
  `compLeftCLM`, isometric `phaseShiftL`), `compPeriodicHolder₂`, normed ring/algebra instances,
  and `tendsto_of_tendstoUniformly_of_lipschitzWith`.
* `TauCeti.PeriodicC1HolderSpace`: `T`-periodic `C^{1,β}` Banach space with exact sum norm
  `‖u‖ = ‖u.toHolder‖ + ‖u.derivHolder‖`, `NormedSpace ℝ`/`ℂ`, `CompleteSpace`, CLMs (`toHolderL`,
  `derivL`, `evalCLM`, `constL` with closed range, `compLeftL`, isometric `phaseShiftL`).
* `TauCeti.periodicHolderComplexifyCLE`, `TauCeti.periodicC1HolderComplexifyCLE`:
  complexification continuous linear equivalences.
* `PeriodicHolderSpace.cosModeL`, `sinModeL`, `expModeL`, `PeriodicC1HolderSpace.cosModeC1L`,
  `sinModeC1L`, `expModeC1L`, `toAddCircleContinuousMap`, `fourierCoeffL`,
  `fourierCoeff_toAddCircleContinuousMap`, `fourierCoeffL_phaseShiftL`, `fourierCoeffL_expModeL`,
  `eq_zero_of_forall_fourierCoeffL_eq_zero`, `PeriodicC1HolderSpace.fourierCoeffL_derivHolder`:
  `2π`-periodic modes, Bochner Fourier coefficients, integration by parts, and Fejér uniqueness.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti

private theorem normedSpace_real_eq_complexToReal {E : Type*} [NormedAddCommGroup E]
    [instR : NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    instR = NormedSpace.complexToReal := by
  ext r x; change r • x = (r : ℂ) • x
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

/-! ### 1. Lipschitz-to-Hölder Interpolation -/

section LipschitzInterpolation
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
/-- **Multiplicative Lipschitz-to-Hölder bound.** If `‖f x‖ ≤ M` (`0 ≤ M`) and `f` is
`L`-Lipschitz, then for `β ≤ 1`, `f` is `β`-Hölder with constant `(2 * M)^(1 - β) * L^β`. -/
theorem holderWith_of_lipschitzWith {β L : ℝ≥0} (hβ : β ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    {f : X → E} (hM : ∀ x, ‖f x‖ ≤ M) (hL : LipschitzWith L f) :
    HolderWith ⟨(2 * M) ^ (1 - (β : ℝ)) * (L : ℝ) ^ (β : ℝ),
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg L.coe_nonneg _)⟩
      β f := by
  have hβ0 : (0 : ℝ) ≤ (β : ℝ) := β.coe_nonneg
  have h1β : (0 : ℝ) ≤ 1 - (β : ℝ) := sub_nonneg.mpr (by exact_mod_cast hβ)
  refine (holderOnWith_univ (C := _) (r := β) (f := f)).mp
    (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  have hbound : dist (f x) (f y) ≤ 2 * M := by
    rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hM x, hM y])
  have hlip : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hL.dist_le_mul x y
  rcases eq_or_lt_of_le (dist_nonneg (x := f x) (y := f y)) with hd0 | hdpos
  · rw [← hd0]; exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  · rw [show dist (f x) (f y) = dist (f x) (f y) ^ (1 - (β : ℝ)) * dist (f x) (f y) ^ (β : ℝ) by
      rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]]
    calc dist (f x) (f y) ^ (1 - (β : ℝ)) * dist (f x) (f y) ^ (β : ℝ)
        ≤ (2 * M) ^ (1 - (β : ℝ)) * ((L : ℝ) * dist x y) ^ (β : ℝ) := by gcongr
      _ = (2 * M) ^ (1 - (β : ℝ)) * (L : ℝ) ^ (β : ℝ) * dist x y ^ (β : ℝ) := by
          rw [Real.mul_rpow L.coe_nonneg dist_nonneg, mul_assoc]
/-- **Multiplicative Lipschitz-to-Hölder seminorm bound:**
`[f]_β ≤ (2 * M)^(1 - β) * L^β` for `β ≤ 1`, `0 ≤ M`, `‖f x‖ ≤ M`, `LipschitzWith L f`. -/
theorem nnHolderNorm_le_of_lipschitzWith {β L : ℝ≥0} (hβ : β ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    {f : X → E} (hM : ∀ x, ‖f x‖ ≤ M) (hL : LipschitzWith L f) :
    (nnHolderNorm β f : ℝ) ≤ (2 * M) ^ (1 - (β : ℝ)) * (L : ℝ) ^ (β : ℝ) := by
  exact_mod_cast (holderWith_of_lipschitzWith hβ hM0 hM hL).nnholderNorm_le
end LipschitzInterpolation

/-! ### 2. The Closed Periodic Submodule and `PeriodicHolderSpace` -/

section PeriodicSubmodule
variable (T : ℝ) (β : ℝ≥0) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The `ℝ`-submodule of `T`-periodic functions inside `HolderSpace β ℝ E`. -/
def periodicHolderSubmodule : Submodule ℝ (HolderSpace β ℝ E) where
  carrier := {f | Function.Periodic f T}
  zero_mem' t := by simp
  add_mem' hf hg t := by simp [hf t, hg t]
  smul_mem' c f hf t := by simp [hf t]
variable {T β E} in
@[simp, grind =] theorem mem_periodicHolderSubmodule_iff {f : HolderSpace β ℝ E} :
    f ∈ periodicHolderSubmodule T β E ↔ ∀ t : ℝ, f (t + T) = f t := by rfl
/-- `periodicHolderSubmodule T β E` is closed in `HolderSpace β ℝ E`. -/
theorem isClosed_periodicHolderSubmodule :
    IsClosed (periodicHolderSubmodule T β E : Set (HolderSpace β ℝ E)) := by
  have h : (periodicHolderSubmodule T β E : Set (HolderSpace β ℝ E)) =
      ⋂ t : ℝ, (HolderSpace.evalCLM (α := β) (Y := E) (t + T) -
        HolderSpace.evalCLM (α := β) (Y := E) t) ⁻¹' {0} := by
    ext f; simp [sub_eq_zero]
  rw [h]; exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
/-- The periodic Hölder submodule is complete whenever `E` is complete. -/
instance instCompleteSpace_periodicHolderSubmodule [CompleteSpace E] :
    CompleteSpace (periodicHolderSubmodule T β E) :=
  (isClosed_periodicHolderSubmodule T β E).completeSpace_coe
end PeriodicSubmodule

/-- The Banach space `C_T^{0,β}(ℝ, E)` of `T`-periodic bounded globally `β`-Hölder functions
`ℝ → E`, carrying the exact norm `‖u‖ = ‖u.toHolderSpace‖ = ‖u‖_∞ + [u]_β` inherited from
`TauCeti.HolderSpace`. -/
structure PeriodicHolderSpace (T : ℝ) (β : ℝ≥0) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying element of the closed periodic submodule `periodicHolderSubmodule T β E`. -/
  toSubmodule : periodicHolderSubmodule T β E

namespace PeriodicHolderSpace
section Basic
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The underlying element of `TauCeti.HolderSpace β ℝ E`. -/
@[expose] def toHolderSpace (u : PeriodicHolderSpace T β E) : HolderSpace β ℝ E := u.toSubmodule.val
/-- The underlying bounded continuous function `ℝ →ᵇ E`. -/
def toBoundedContinuousFunction (u : PeriodicHolderSpace T β E) : ℝ →ᵇ E :=
  u.toHolderSpace.toBoundedContinuousFunction
/-- Construct a `PeriodicHolderSpace` element from a `T`-periodic `HolderSpace` element. -/
def ofHolderSpace (f : HolderSpace β ℝ E) (hf : Function.Periodic f T) :
    PeriodicHolderSpace T β E := ⟨⟨f, mem_periodicHolderSubmodule_iff.mpr hf⟩⟩
/-- Construct a `PeriodicHolderSpace` element from a `T`-periodic bounded continuous Hölder map. -/
def ofBoundedContinuousFunction (f : ℝ →ᵇ E) (hf : MemHolder β (f : ℝ → E))
    (hp : Function.Periodic f T) : PeriodicHolderSpace T β E :=
  ofHolderSpace (HolderSpace.ofBoundedContinuousFunction f hf) fun t ↦ by
    simpa only [HolderSpace.ofBoundedContinuousFunction_apply] using hp t
instance : FunLike (PeriodicHolderSpace T β E) ℝ E where
  coe u := u.toHolderSpace
  coe_injective u v h := by
    cases u; cases v; congr 1; exact Subtype.ext (HolderSpace.ext fun t ↦ congrFun h t)
/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext] theorem ext {u v : PeriodicHolderSpace T β E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

section SimpAPI
variable (u v : PeriodicHolderSpace T β E) (t : ℝ)
@[simp] theorem toHolderSpace_apply : u.toHolderSpace t = u t := rfl
@[simp] theorem coe_toHolderSpace : (u.toHolderSpace : ℝ → E) = u := rfl
@[simp] theorem toBoundedContinuousFunction_apply : u.toBoundedContinuousFunction t = u t :=
  HolderSpace.toBoundedContinuousFunction_apply u.toHolderSpace t
@[simp] theorem coe_toBoundedContinuousFunction : (u.toBoundedContinuousFunction : ℝ → E) = u :=
  funext fun s ↦ toBoundedContinuousFunction_apply u s
@[simp] theorem toHolderSpace_ofHolderSpace (f : HolderSpace β ℝ E) (hf : Function.Periodic f T) :
    (ofHolderSpace f hf).toHolderSpace = f := by rfl
@[simp] theorem ofHolderSpace_apply (f : HolderSpace β ℝ E) (hf : Function.Periodic f T)
    (t : ℝ) : ofHolderSpace f hf t = f t := by rfl
@[simp] theorem ofBoundedContinuousFunction_apply (f : ℝ →ᵇ E) (hf : MemHolder β (f : ℝ → E))
    (hp : Function.Periodic f T) (t : ℝ) : ofBoundedContinuousFunction f hf hp t = f t :=
  HolderSpace.ofBoundedContinuousFunction_apply f hf t
@[simp] theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : ℝ →ᵇ E)
    (hf : MemHolder β (f : ℝ → E)) (hp : Function.Periodic f T) :
    (ofBoundedContinuousFunction f hf hp).toBoundedContinuousFunction = f :=
  HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction f hf
theorem toHolderSpace_injective :
    Function.Injective (toHolderSpace : PeriodicHolderSpace T β E → HolderSpace β ℝ E) :=
  fun _ _ h ↦ ext fun s ↦ by rw [← toHolderSpace_apply, ← toHolderSpace_apply, h]
theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : PeriodicHolderSpace T β E → ℝ →ᵇ E) :=
  fun _ _ h ↦ ext fun s ↦ by
    rw [← toBoundedContinuousFunction_apply, ← toBoundedContinuousFunction_apply, h]
theorem periodic : Function.Periodic u T :=
    mem_periodicHolderSubmodule_iff.mp u.toSubmodule.property
@[simp, grind =] theorem apply_add_period : u (t + T) = u t := u.periodic t
@[simp, grind =] theorem apply_sub_period : u (t - T) = u t := u.periodic.sub_eq t
theorem continuous : Continuous (u : ℝ → E) := u.toHolderSpace.continuous
theorem memHolder : MemHolder β (u : ℝ → E) := by simpa using u.toHolderSpace.memHolder
theorem holderWith : HolderWith (nnHolderNorm β (u : ℝ → E)) β (u : ℝ → E) :=
  u.toHolderSpace.holderWith
end SimpAPI

instance : Zero (PeriodicHolderSpace T β E) := ⟨⟨0⟩⟩
instance : Add (PeriodicHolderSpace T β E) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
instance : Neg (PeriodicHolderSpace T β E) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
instance : Sub (PeriodicHolderSpace T β E) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
instance : SMul ℝ (PeriodicHolderSpace T β E) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
instance : SMul ℕ (PeriodicHolderSpace T β E) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩
instance : SMul ℤ (PeriodicHolderSpace T β E) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

section AlgSimp
variable (u v : PeriodicHolderSpace T β E) (c t : ℝ) (n : ℕ) (m : ℤ)
@[simp] theorem toHolderSpace_zero : (0 : PeriodicHolderSpace T β E).toHolderSpace = 0 := rfl
@[simp] theorem toHolderSpace_add : (u + v).toHolderSpace = u.toHolderSpace + v.toHolderSpace := rfl
@[simp] theorem toHolderSpace_neg : (-u).toHolderSpace = -u.toHolderSpace := rfl
@[simp] theorem toHolderSpace_sub : (u - v).toHolderSpace = u.toHolderSpace - v.toHolderSpace := rfl
@[simp] theorem toHolderSpace_smul : (c • u).toHolderSpace = c • u.toHolderSpace := rfl
@[simp] theorem toHolderSpace_nsmul : (n • u).toHolderSpace = n • u.toHolderSpace := rfl
@[simp] theorem toHolderSpace_zsmul : (m • u).toHolderSpace = m • u.toHolderSpace := rfl
@[simp] theorem toBoundedContinuousFunction_zero :
    (0 : PeriodicHolderSpace T β E).toBoundedContinuousFunction = 0 :=
  HolderSpace.toBoundedContinuousFunction_zero
@[simp] theorem toBoundedContinuousFunction_add :
    (u + v).toBoundedContinuousFunction =
      u.toBoundedContinuousFunction + v.toBoundedContinuousFunction :=
  HolderSpace.toBoundedContinuousFunction_add u.toHolderSpace v.toHolderSpace
@[simp] theorem toBoundedContinuousFunction_sub :
    (u - v).toBoundedContinuousFunction =
      u.toBoundedContinuousFunction - v.toBoundedContinuousFunction :=
  HolderSpace.toBoundedContinuousFunction_sub u.toHolderSpace v.toHolderSpace
@[simp, grind =] theorem zero_apply : (0 : PeriodicHolderSpace T β E) t = 0 :=
  HolderSpace.zero_apply t
@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := by rw [← toHolderSpace_apply]; simp
@[simp, grind =] theorem neg_apply : (-u) t = -u t := HolderSpace.neg_apply u.toHolderSpace t
@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := by rw [← toHolderSpace_apply]; simp
@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := by rw [← toHolderSpace_apply]; simp
end AlgSimp

instance : AddCommGroup (PeriodicHolderSpace T β E) :=
  Function.Injective.addCommGroup toHolderSpace toHolderSpace_injective toHolderSpace_zero
    toHolderSpace_add toHolderSpace_neg toHolderSpace_sub
    (fun u n ↦ toHolderSpace_nsmul u n) (fun u m ↦ toHolderSpace_zsmul u m)
instance : Module ℝ (PeriodicHolderSpace T β E) :=
  Function.Injective.module ℝ
    ({ toFun := toHolderSpace, map_zero' := toHolderSpace_zero, map_add' := toHolderSpace_add } :
      PeriodicHolderSpace T β E →+ HolderSpace β ℝ E)
    toHolderSpace_injective fun c u ↦ toHolderSpace_smul u c
/-- Exact norm inherited from `TauCeti.HolderSpace`: `‖u‖ = ‖u.toHolderSpace‖`. -/
instance instNorm : Norm (PeriodicHolderSpace T β E) := ⟨fun u ↦ ‖u.toHolderSpace‖⟩
theorem norm_eq_toHolderSpace (u : PeriodicHolderSpace T β E) : ‖u‖ = ‖u.toHolderSpace‖ := rfl
theorem norm_def (u : PeriodicHolderSpace T β E) :
    ‖u‖ = ‖u.toBoundedContinuousFunction‖ + (nnHolderNorm β (u : ℝ → E) : ℝ) := by
  simpa [norm_eq_toHolderSpace, toBoundedContinuousFunction] using u.toHolderSpace.norm_def
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicHolderSpace T β E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toHolderSpace
      norm_smul := fun (c : ℝ) u ↦ norm_smul c u.toHolderSpace
      norm_triangle := fun u v ↦ norm_add_le u.toHolderSpace v.toHolderSpace
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_eq_toHolderSpace, norm_eq_zero]
        exact ⟨fun h ↦ toHolderSpace_injective h, fun h ↦ by rw [h, toHolderSpace_zero]⟩ }
instance instNormedSpace : NormedSpace ℝ (PeriodicHolderSpace T β E) where
  norm_smul_le c u := (norm_smul c u.toHolderSpace).le
private theorem isometry_toSubmodule :
    Isometry (toSubmodule : PeriodicHolderSpace T β E → periodicHolderSubmodule T β E) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact (Submodule.norm_coe (u.toSubmodule - v.toSubmodule)).symm
/-- `PeriodicHolderSpace T β E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicHolderSpace T β E) :=
  (isometry_toSubmodule.isUniformInducing.completeSpace_congr (fun s ↦ ⟨⟨s⟩, rfl⟩)).2 inferInstance
theorem norm_toBoundedContinuousFunction_le (u : PeriodicHolderSpace T β E) :
    ‖u.toBoundedContinuousFunction‖ ≤ ‖u‖ := u.toHolderSpace.norm_toBoundedContinuousFunction_le
theorem nnHolderNorm_le (u : PeriodicHolderSpace T β E) :
    (nnHolderNorm β (u : ℝ → E) : ℝ) ≤ ‖u‖ := by
  simpa [norm_eq_toHolderSpace] using u.toHolderSpace.nnHolderNorm_le
theorem norm_apply_le (u : PeriodicHolderSpace T β E) (t : ℝ) : ‖u t‖ ≤ ‖u‖ :=
  u.toHolderSpace.norm_apply_le t
theorem norm_le_of_norm_le_of_holderWith {u : PeriodicHolderSpace T β E} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hM : ∀ t, ‖u t‖ ≤ M) (hK : HolderWith K β u) : ‖u‖ ≤ M + K :=
  HolderSpace.norm_le_of_norm_le_of_holderWith hM0 hM hK

section Complex
variable [NormedSpace ℂ E]
/-- Complex scalar multiplication on `PeriodicHolderSpace T β E`. -/
instance instSMulComplex : SMul ℂ (PeriodicHolderSpace T β E) where
  smul c u := ofBoundedContinuousFunction (c • u.toBoundedContinuousFunction)
    (by simpa using u.memHolder.smul (c := c)) fun t ↦ by
      change c • u.toBoundedContinuousFunction (t + T) = c • u.toBoundedContinuousFunction t
      rw [toBoundedContinuousFunction_apply, toBoundedContinuousFunction_apply, u.apply_add_period]
@[simp] theorem toBoundedContinuousFunction_smul_complex (c : ℂ) (u : PeriodicHolderSpace T β E) :
    (c • u).toBoundedContinuousFunction = c • u.toBoundedContinuousFunction :=
  toBoundedContinuousFunction_ofBoundedContinuousFunction _ _ _
@[simp, grind =] theorem smul_complex_apply (c : ℂ) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    (c • u) t = c • u t := by
  rw [← toBoundedContinuousFunction_apply, toBoundedContinuousFunction_smul_complex]; simp
instance instModuleComplex : Module ℂ (PeriodicHolderSpace T β E) :=
  Function.Injective.module ℂ
    ({ toFun := toBoundedContinuousFunction, map_zero' := toBoundedContinuousFunction_zero,
       map_add' := toBoundedContinuousFunction_add } : PeriodicHolderSpace T β E →+ ℝ →ᵇ E)
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_smul_complex
instance instNormedSpaceComplex : NormedSpace ℂ (PeriodicHolderSpace T β E) where
  norm_smul_le c u := by
    rw [norm_eq_toHolderSpace, HolderSpace.norm_eq_holderNorm,
      norm_eq_toHolderSpace, HolderSpace.norm_eq_holderNorm]
    exact (congrArg (holderNorm β) (toBoundedContinuousFunction_smul_complex c u)).trans_le
      (holderNorm_smul c u.toBoundedContinuousFunction).le
instance instIsScalarTowerComplex [IsScalarTower ℝ ℂ E] :
    IsScalarTower ℝ ℂ (PeriodicHolderSpace T β E) where
  smul_assoc r c u := ext fun t ↦ by
    rw [smul_complex_apply, smul_apply, smul_complex_apply, smul_assoc]
end Complex

/-- Canonical isometric inclusion `PeriodicHolderSpace T β E →L[ℝ] HolderSpace β ℝ E`. -/
def toHolderL : PeriodicHolderSpace T β E →L[ℝ] HolderSpace β ℝ E :=
  LinearMap.mkContinuous
    { toFun := toHolderSpace, map_add' := toHolderSpace_add,
      map_smul' := fun c u ↦ toHolderSpace_smul u c }
    1 fun u ↦ by rw [one_mul]; exact le_rfl
@[simp] theorem toHolderL_apply (u : PeriodicHolderSpace T β E) :
    toHolderL u = u.toHolderSpace := by rfl
theorem norm_toHolderL_apply (u : PeriodicHolderSpace T β E) : ‖toHolderL u‖ = ‖u‖ := by rfl
theorem norm_toHolderL_le_one : ‖toHolderL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Forgetting the Hölder seminorm as a continuous linear map into `ℝ →ᵇ E`. -/
def toBoundedContinuousFunctionCLM : PeriodicHolderSpace T β E →L[ℝ] (ℝ →ᵇ E) :=
  HolderSpace.toBoundedContinuousFunctionCLM.comp toHolderL
@[simp] theorem toBoundedContinuousFunctionCLM_apply (u : PeriodicHolderSpace T β E) :
    toBoundedContinuousFunctionCLM u = u.toBoundedContinuousFunction := by
  simp [toBoundedContinuousFunctionCLM, toBoundedContinuousFunction]
theorem norm_toBoundedContinuousFunctionCLM_le_one :
    ‖toBoundedContinuousFunctionCLM (T := T) (β := β) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using u.norm_toBoundedContinuousFunction_le
/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map. -/
def evalCLM (t : ℝ) : PeriodicHolderSpace T β E →L[ℝ] E := (HolderSpace.evalCLM t).comp toHolderL
theorem evalCLM_def (t : ℝ) :
    evalCLM (T := T) (β := β) (E := E) t = (HolderSpace.evalCLM t).comp toHolderL := by rfl
@[simp, grind =] theorem evalCLM_apply (t : ℝ) (u : PeriodicHolderSpace T β E) :
    evalCLM t u = u t := by simp [evalCLM]
@[simp] theorem evalCLM_add_period (t : ℝ) :
    evalCLM (T := T) (β := β) (E := E) (t + T) = evalCLM t := by ext u; simp [u.apply_add_period t]
theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (β := β) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simpa using u.norm_apply_le t
/-- Constant function as an element of `PeriodicHolderSpace T β E`. -/
def const (a : E) : PeriodicHolderSpace T β E := ofHolderSpace (HolderSpace.const a) fun _ ↦ by simp
@[simp, grind =] theorem const_apply (a : E) (t : ℝ) : const (T := T) (β := β) a t = a :=
  HolderSpace.const_apply a t
@[simp] theorem toHolderSpace_const (a : E) :
    (const (T := T) (β := β) a).toHolderSpace = HolderSpace.const a := by rfl
@[simp] theorem norm_const (a : E) : ‖const (T := T) (β := β) a‖ = ‖a‖ := HolderSpace.norm_const a
@[simp] theorem const_zero : const (T := T) (β := β) (0 : E) = 0 := ext fun _ ↦ by simp
@[simp] theorem const_neg (a : E) : const (T := T) (β := β) (-a) = -const a := ext fun _ ↦ by simp
@[simp] theorem const_add (a b : E) : const (T := T) (β := β) (a + b) = const a + const b :=
  ext fun _ ↦ by simp
@[simp] theorem const_smul (c : ℝ) (a : E) : const (T := T) (β := β) (c • a) = c • const a :=
  ext fun _ ↦ by simp
/-- Constant-function embedding `E →L[ℝ] PeriodicHolderSpace T β E`. -/
def constL : E →L[ℝ] PeriodicHolderSpace T β E :=
  LinearMap.mkContinuous { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun a ↦ by simp
@[simp] theorem constL_apply (a : E) : constL (T := T) (β := β) a = const a := by rfl
theorem norm_constL_le_one : ‖constL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
@[simp] theorem norm_constL [Nontrivial E] : ‖constL (T := T) (β := β) (E := E)‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E); refine le_antisymm norm_constL_le_one ?_
  simpa only [constL_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr ha)] using
    (constL (T := T) (β := β) (E := E)).le_opNorm a
@[simp] theorem norm_evalCLM [Nontrivial E] (t : ℝ) :
    ‖evalCLM (T := T) (β := β) (E := E) t‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E); refine le_antisymm (norm_evalCLM_le_one t) ?_
  simpa only [evalCLM_apply, const_apply, norm_const,
    le_mul_iff_one_le_left (norm_pos_iff.mpr ha)] using
    (evalCLM (T := T) (β := β) (E := E) t).le_opNorm (const a)
/-- The subspace of constant functions `Set.range constL` is closed in `PeriodicHolderSpace`. -/
theorem isClosed_range_constL : IsClosed (Set.range (constL (T := T) (β := β) (E := E))) := by
  have h : Set.range (constL (T := T) (β := β) (E := E)) =
      ⋂ t : ℝ, (evalCLM (T := T) (β := β) (E := E) t -
        evalCLM (T := T) (β := β) (E := E) 0) ⁻¹' {0} := by
    ext u; simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, _root_.sub_apply,
      evalCLM_apply, sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ t ↦ by rw [← ha]; simp, fun hu ↦ ⟨u 0, ext fun t ↦ by simp [hu t]⟩⟩
  rw [h]; exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

section Maps
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
private def compLeftFun (L : E →L[ℝ] F) (u : PeriodicHolderSpace T β E) :
    PeriodicHolderSpace T β F :=
  ofHolderSpace (HolderSpace.compLeftL L u.toHolderSpace) fun t ↦ by simp [u.apply_add_period t]
private theorem compLeftFun_apply (L : E →L[ℝ] F) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    compLeftFun L u t = L (u t) := by exact HolderSpace.compLeftL_apply L u.toHolderSpace t
/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
def compLeftL (L : E →L[ℝ] F) : PeriodicHolderSpace T β E →L[ℝ] PeriodicHolderSpace T β F :=
  LinearMap.mkContinuous
    { toFun := compLeftFun L
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp [compLeftFun_apply]
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [compLeftFun_apply] }
    ‖L‖ fun u ↦ ((HolderSpace.compLeftL L).le_opNorm u.toHolderSpace).trans
      (mul_le_mul_of_nonneg_right (HolderSpace.norm_compLeftL_le L) (norm_nonneg _))
@[simp, grind =] theorem compLeftL_apply (L : E →L[ℝ] F) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    compLeftL L u t = L (u t) := compLeftFun_apply L u t
theorem norm_compLeftL_le (L : E →L[ℝ] F) : ‖compLeftL (T := T) (β := β) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

section ComplexMap
variable [NormedSpace ℂ E] [NormedSpace ℂ F]
private def compLeftCFun (L : E →L[ℂ] F) (u : PeriodicHolderSpace T β E) :
    PeriodicHolderSpace T β F :=
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ L (u t))
      (L.continuous.comp u.continuous) (‖L‖ * ‖u.toBoundedContinuousFunction‖) fun t ↦
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (by simpa only [toBoundedContinuousFunction_apply] using
            u.toBoundedContinuousFunction.norm_coe_le_norm t) (norm_nonneg L)))
    (by
      have h := (holderWith_one.2 L.lipschitzWith).comp u.holderWith
      rw [NNReal.coe_one, one_mul] at h; exact h.memHolder)
    fun t ↦ by change L (u (t + T)) = L (u t); rw [u.apply_add_period t]
private theorem compLeftCFun_apply (L : E →L[ℂ] F) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    compLeftCFun L u t = L (u t) := ofBoundedContinuousFunction_apply _ _ _ t
/-- Postcomposition with a continuous `ℂ`-linear map `L : E →L[ℂ] F`. -/
def compLeftCLM (L : E →L[ℂ] F) : PeriodicHolderSpace T β E →L[ℂ] PeriodicHolderSpace T β F :=
  LinearMap.mkContinuous
    { toFun := compLeftCFun L
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp [compLeftCFun_apply]
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [compLeftCFun_apply] }
    ‖L‖ fun u ↦ by
      have hH : HolderWith (‖L‖₊ * nnHolderNorm β (u : ℝ → E)) β (fun t ↦ L (u t)) := by
        have h := (holderWith_one.2 L.lipschitzWith).comp u.holderWith
        rwa [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
      change ‖compLeftCFun L u‖ ≤ ‖L‖ * ‖u‖
      refine (norm_le_of_norm_le_of_holderWith (M := ‖L‖ * ‖u.toBoundedContinuousFunction‖)
        (K := ‖L‖₊ * nnHolderNorm β (u : ℝ → E)) (by positivity)
        (fun t ↦ by
          rw [compLeftCFun_apply]
          exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (by simpa only [toBoundedContinuousFunction_apply] using
              u.toBoundedContinuousFunction.norm_coe_le_norm t) (norm_nonneg L)))
        (by convert hH using 1; exact funext (compLeftCFun_apply L u))).trans_eq ?_
      rw [norm_def u, mul_add]; push_cast; rfl
@[simp, grind =] theorem compLeftCLM_apply (L : E →L[ℂ] F) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    compLeftCLM L u t = L (u t) := compLeftCFun_apply L u t
theorem norm_compLeftCLM_le (L : E →L[ℂ] F) : ‖compLeftCLM (T := T) (β := β) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _
end ComplexMap

private theorem lipschitzWith_sub_const (θ : ℝ) : LipschitzWith 1 (fun t : ℝ ↦ t - θ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm]
private def phaseShiftFun (θ : ℝ) (u : PeriodicHolderSpace T β E) : PeriodicHolderSpace T β E :=
  ofHolderSpace (HolderSpace.compLipschitzL (fun t : ℝ ↦ t - θ) (lipschitzWith_sub_const θ)
    u.toHolderSpace) fun t ↦ by
      simp only [HolderSpace.compLipschitzL_apply, toHolderSpace_apply]
      rw [add_sub_right_comm, u.apply_add_period]
private theorem phaseShiftFun_apply (θ : ℝ) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    phaseShiftFun θ u t = u (t - θ) := by
  exact HolderSpace.compLipschitzL_apply _ u.toHolderSpace t
/-- Phase shift operator `(phaseShiftL θ u)(t) = u (t - θ)` on `PeriodicHolderSpace T β E`. -/
def phaseShiftL (θ : ℝ) : PeriodicHolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := phaseShiftFun θ
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp [phaseShiftFun_apply]
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [phaseShiftFun_apply] }
    1 fun u ↦ by
      rw [one_mul]
      exact ((HolderSpace.compLipschitzL (α := β) (Y := E) (fun t : ℝ ↦ t - θ)
        (lipschitzWith_sub_const θ)).le_opNorm u.toHolderSpace).trans
        (mul_le_of_le_one_left (norm_nonneg _) (HolderSpace.norm_compLipschitzL_le_one _))
@[simp, grind =] theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) := phaseShiftFun_apply θ u t
@[simp] theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicHolderSpace T β E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by ext t; simp [sub_sub]
@[simp] theorem phaseShiftL_zero :
    phaseShiftL (T := T) (β := β) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by ext u t; simp
@[simp] theorem phaseShiftL_period :
    phaseShiftL (T := T) (β := β) (E := E) T = ContinuousLinearMap.id ℝ _ := by ext u t; simp
/-- `phaseShiftL θ` is a linear isometry: `‖phaseShiftL θ u‖ = ‖u‖`. -/
@[simp] theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicHolderSpace T β E) :
    ‖phaseShiftL θ u‖ = ‖u‖ := by
  have hle : ∀ (φ : ℝ) (v : PeriodicHolderSpace T β E), ‖phaseShiftL φ v‖ ≤ ‖v‖ := fun φ v ↦
    ((phaseShiftL φ).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  refine le_antisymm (hle θ u) ?_
  calc ‖u‖ = ‖phaseShiftL (-θ) (phaseShiftL θ u)‖ := by
        rw [phaseShiftL_phaseShiftL, neg_add_cancel, phaseShiftL_zero]; rfl
    _ ≤ ‖phaseShiftL θ u‖ := hle (-θ) _
@[simp] theorem phaseShiftL_smul_complex [NormedSpace ℂ E] (θ : ℝ) (c : ℂ)
    (u : PeriodicHolderSpace T β E) : phaseShiftL θ (c • u) = c • phaseShiftL θ u := by
  ext t; simp

private def comp₂Fun (B : E →L[ℝ] F →L[ℝ] G) (u : PeriodicHolderSpace T β E)
    (v : PeriodicHolderSpace T β F) : PeriodicHolderSpace T β G :=
  ofHolderSpace (B.compHolder₂ u.toHolderSpace v.toHolderSpace) fun t ↦ by
    simp [u.apply_add_period t, v.apply_add_period t]
private theorem comp₂Fun_apply (B : E →L[ℝ] F →L[ℝ] G) (u : PeriodicHolderSpace T β E)
    (v : PeriodicHolderSpace T β F) (t : ℝ) : comp₂Fun B u v t = B (u t) (v t) := by
  exact B.compHolder₂_apply u.toHolderSpace v.toHolderSpace t
/-- Pointwise bilinear pairing on `PeriodicHolderSpace`, via `ContinuousLinearMap.compHolder₂`. -/
def compPeriodicHolder₂ (B : E →L[ℝ] F →L[ℝ] G) :
    PeriodicHolderSpace T β E →L[ℝ] PeriodicHolderSpace T β F →L[ℝ]
      PeriodicHolderSpace T β G :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (comp₂Fun B)
      (fun _ _ _ ↦ ext fun _ ↦ by simp [comp₂Fun_apply])
      (fun _ _ _ ↦ ext fun _ ↦ by simp [comp₂Fun_apply])
      (fun _ _ _ ↦ ext fun _ ↦ by simp [comp₂Fun_apply])
      (fun _ _ _ ↦ ext fun _ ↦ by simp [comp₂Fun_apply]))
    ‖B‖ fun u v ↦ B.norm_compHolder₂_apply_le u.toHolderSpace v.toHolderSpace
@[simp, grind =] theorem compPeriodicHolder₂_apply (B : E →L[ℝ] F →L[ℝ] G)
    (u : PeriodicHolderSpace T β E) (v : PeriodicHolderSpace T β F) (t : ℝ) :
    compPeriodicHolder₂ B u v t = B (u t) (v t) := comp₂Fun_apply B u v t
theorem norm_compPeriodicHolder₂_le (B : E →L[ℝ] F →L[ℝ] G) :
    ‖compPeriodicHolder₂ (T := T) (β := β) B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _
theorem norm_compPeriodicHolder₂_apply_le (B : E →L[ℝ] F →L[ℝ] G)
    (u : PeriodicHolderSpace T β E) (v : PeriodicHolderSpace T β F) :
    ‖compPeriodicHolder₂ B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  B.norm_compHolder₂_apply_le u.toHolderSpace v.toHolderSpace
end Maps

/-- If `β < 1` and a uniformly `L`-Lipschitz sequence `u : ℕ → PeriodicHolderSpace T β E`
converges uniformly to `v`, then `u` converges to `v` in `PeriodicHolderSpace T β E`. -/
theorem tendsto_of_tendstoUniformly_of_lipschitzWith {L : ℝ≥0} (hβ : β < 1)
    {u : ℕ → PeriodicHolderSpace T β E} {v : PeriodicHolderSpace T β E}
    (hL : ∀ n, LipschitzWith L (u n))
    (hunif : TendstoUniformly (fun n ↦ (u n : ℝ → E)) (v : ℝ → E) atTop) :
    Tendsto u atTop (𝓝 v) := by
  have hLv : LipschitzWith L (v : ℝ → E) := fun x y ↦
    le_of_tendsto ((hunif.tendsto_at x).edist (hunif.tendsto_at y))
      (Eventually.of_forall fun n ↦ hL n x y)
  have hsup : Tendsto (fun n ↦ ‖(u n - v).toBoundedContinuousFunction‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop
        (𝓝 v.toBoundedContinuousFunction) :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
        (by simpa only [coe_toBoundedContinuousFunction] using hunif)
    simpa [toBoundedContinuousFunction_sub] using tendsto_iff_norm_sub_tendsto_zero.mp ht
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  have hbound : ∀ n, ‖u n - v‖ ≤ ‖(u n - v).toBoundedContinuousFunction‖ +
      (2 * ‖(u n - v).toBoundedContinuousFunction‖) ^ (1 - (β : ℝ)) *
        ((L + L : ℝ≥0) : ℝ) ^ (β : ℝ) := fun n ↦ by
    rw [norm_def]; gcongr
    refine nnHolderNorm_le_of_lipschitzWith hβ.le (norm_nonneg _) (fun t ↦ by
        rw [← toBoundedContinuousFunction_apply]
        exact (u n - v).toBoundedContinuousFunction.norm_coe_le_norm t)
      (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    have h1 := (hL n).dist_le_mul x y; have h2 := hLv.dist_le_mul x y
    simp only [sub_apply, dist_eq_norm, NNReal.coe_add] at h1 h2 ⊢
    calc ‖(u n x - v x) - (u n y - v y)‖ = ‖(u n x - u n y) - (v x - v y)‖ := by congr 1; abel
      _ ≤ ‖u n x - u n y‖ + ‖v x - v y‖ := norm_sub_le _ _
      _ ≤ (L : ℝ) * ‖x - y‖ + (L : ℝ) * ‖x - y‖ := add_le_add h1 h2
      _ = ((L : ℝ) + L) * ‖x - y‖ := by ring
  have hpow : Tendsto (fun n ↦ (2 * ‖(u n - v).toBoundedContinuousFunction‖) ^ (1 - (β : ℝ)))
      atTop (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 (1 - (β : ℝ)) (Or.inr h1β.le)
    have h2 : Tendsto (fun n ↦ 2 * ‖(u n - v).toBoundedContinuousFunction‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsup
    simpa [Function.comp_def, Real.zero_rpow h1β.ne'] using hc.tendsto.comp h2
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using hsup.add (hpow.mul tendsto_const_nhds)))

/-- Nontriviality of `PeriodicHolderSpace T β E` when `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicHolderSpace T β E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩

end Basic

section Algebra
variable {T : ℝ} {β : ℝ≥0} {A : Type*}
section NonUnital
variable [NonUnitalNormedRing A] [NormedSpace ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
instance : Mul (PeriodicHolderSpace T β A) :=
  ⟨fun u v ↦ compPeriodicHolder₂ (ContinuousLinearMap.mul ℝ A) u v⟩
@[simp, grind =] theorem mul_apply (u v : PeriodicHolderSpace T β A) (t : ℝ) :
    (u * v) t = u t * v t := compPeriodicHolder₂_apply (ContinuousLinearMap.mul ℝ A) u v t
@[simp] theorem toHolderSpace_mul (u v : PeriodicHolderSpace T β A) :
    (u * v).toHolderSpace = u.toHolderSpace * v.toHolderSpace := HolderSpace.ext fun _ ↦ by simp
instance : NonUnitalRing (PeriodicHolderSpace T β A) where
  __ := (inferInstance : AddCommGroup (PeriodicHolderSpace T β A))
  mul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  left_distrib _ _ _ := ext fun _ ↦ by simp [mul_add]
  right_distrib _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_mul _ := ext fun _ ↦ by simp
  mul_zero _ := ext fun _ ↦ by simp
/-- Submultiplicativity `‖u * v‖ ≤ ‖u‖ * ‖v‖` inherited from `HolderSpace`. -/
instance : NonUnitalNormedRing (PeriodicHolderSpace T β A) where
  __ := (inferInstance : NonUnitalRing (PeriodicHolderSpace T β A))
  __ := (inferInstance : NormedAddCommGroup (PeriodicHolderSpace T β A))
  norm_mul_le u v := by
    rw [norm_eq_toHolderSpace, norm_eq_toHolderSpace, norm_eq_toHolderSpace, toHolderSpace_mul]
    exact norm_mul_le _ _
instance : IsScalarTower ℝ (PeriodicHolderSpace T β A) (PeriodicHolderSpace T β A) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [smul_mul_assoc]
instance : SMulCommClass ℝ (PeriodicHolderSpace T β A) (PeriodicHolderSpace T β A) where
  smul_comm _ _ _ := ext fun _ ↦ by simp [mul_smul_comm]
end NonUnital

section Unital
variable [NormedRing A] [NormedAlgebra ℝ A]
instance : One (PeriodicHolderSpace T β A) := ⟨const 1⟩
@[simp, grind =] theorem one_apply (t : ℝ) : (1 : PeriodicHolderSpace T β A) t = 1 :=
  const_apply 1 t
@[simp] theorem toHolderSpace_one : (1 : PeriodicHolderSpace T β A).toHolderSpace = 1 :=
  HolderSpace.ext fun _ ↦ by simp
instance : Ring (PeriodicHolderSpace T β A) where
  __ := (inferInstance : NonUnitalRing (PeriodicHolderSpace T β A))
  one_mul _ := ext fun _ ↦ by simp
  mul_one _ := ext fun _ ↦ by simp
  natCast n := const (n : A)
  natCast_zero := by rw [Nat.cast_zero, const_zero]
  natCast_succ n := by rw [Nat.cast_add, Nat.cast_one, const_add]; rfl
  intCast n := const (n : A)
  intCast_ofNat n := by rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by rw [Int.cast_negSucc, const_neg]; rfl
/-- Unital normed ring instance on `PeriodicHolderSpace T β A`. -/
instance : NormedRing (PeriodicHolderSpace T β A) where
  __ := (inferInstance : Ring (PeriodicHolderSpace T β A))
  __ := (inferInstance : NonUnitalNormedRing (PeriodicHolderSpace T β A))
instance : Algebra ℝ (PeriodicHolderSpace T β A) where
  algebraMap := RingHom.comp
    { toFun := const, map_zero' := const_zero, map_one' := rfl, map_add' := const_add,
      map_mul' := fun _ _ ↦ ext fun _ ↦ by rw [mul_apply, const_apply, const_apply, const_apply] }
    (algebraMap ℝ A)
  commutes' c u := ext fun t ↦ by
    rw [mul_apply, mul_apply]
    simpa [const_apply] using Algebra.commutes (R := ℝ) (A := A) c (u t)
  smul_def' c u := ext fun t ↦ by
    rw [smul_apply, mul_apply]
    simpa [const_apply] using Algebra.smul_def (R := ℝ) (A := A) c (u t)
/-- Normed `ℝ`-algebra instance on `PeriodicHolderSpace T β A`. -/
instance : NormedAlgebra ℝ (PeriodicHolderSpace T β A) where norm_smul_le c u := (norm_smul c u).le
instance [NormOneClass A] : NormOneClass (PeriodicHolderSpace T β A) where
  norm_one := by change ‖const (T := T) (β := β) (1 : A)‖ = 1; rw [norm_const, norm_one]
end Unital
instance [NormedCommRing A] [NormedAlgebra ℝ A] : NormedCommRing (PeriodicHolderSpace T β A) where
  __ := (inferInstance : NormedRing (PeriodicHolderSpace T β A))
  mul_comm u v := ext fun t ↦ by rw [mul_apply, mul_apply, mul_comm]
end Algebra
end PeriodicHolderSpace

/-! ### 3. The `C_T^{1,β}` Space `PeriodicC1HolderSpace` -/

/-- The Banach space `C_T^{1,β}(ℝ, E)` of `T`-periodic `C¹` functions `u : ℝ → E` with both `u`
and `u'` in `PeriodicHolderSpace T β E`, carrying the exact sum norm
`‖u‖ = ‖u.toHolder‖ + ‖u.derivHolder‖`. -/
structure PeriodicC1HolderSpace (T : ℝ) (β : ℝ≥0) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `T`-periodic `C^{0,β}` function. -/
  toHolder : PeriodicHolderSpace T β E
  /-- The `T`-periodic `C^{0,β}` first derivative. -/
  derivHolder : PeriodicHolderSpace T β E
  /-- Pointwise differentiability `HasDerivAt u (u' t) t`. -/
  hasDerivAt' : ∀ t : ℝ, HasDerivAt (toHolder : ℝ → E) (derivHolder t) t

namespace PeriodicC1HolderSpace
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : FunLike (PeriodicC1HolderSpace T β E) ℝ E where
  coe u := u.toHolder
  coe_injective u v h := by
    cases u with | mk u u' hu =>
    cases v with | mk v v' hv =>
    have huv : u = v := PeriodicHolderSpace.ext fun t ↦ congrFun h t
    subst huv; have huv' : u' = v' := PeriodicHolderSpace.ext fun t ↦ (hu t).unique (hv t)
    subst huv'; rfl
/-- Extensionality by pointwise equality of the underlying function. -/
@[ext] theorem ext {u v : PeriodicC1HolderSpace T β E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h
@[simp, grind =] theorem toHolder_apply (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    u.toHolder t = u t := rfl
theorem toHolder_injective :
    Function.Injective (toHolder : PeriodicC1HolderSpace T β E → PeriodicHolderSpace T β E) :=
  fun _ _ h ↦ ext fun t ↦ by rw [← toHolder_apply, ← toHolder_apply, h]
theorem hasDerivAt (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    HasDerivAt (u : ℝ → E) (u.derivHolder t) t := u.hasDerivAt' t
@[simp, grind =] theorem deriv_eq (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    deriv (u : ℝ → E) t = u.derivHolder t := (u.hasDerivAt t).deriv
theorem periodic (u : PeriodicC1HolderSpace T β E) : Function.Periodic u T := u.toHolder.periodic
theorem periodic_deriv (u : PeriodicC1HolderSpace T β E) :
    Function.Periodic (deriv (u : ℝ → E)) T := u.periodic.deriv

private theorem periodic_coe_nsmul (n : ℕ) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    (n • u) t = n • u t := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, PeriodicHolderSpace.add_apply, ih]
private theorem periodic_coe_zsmul (n : ℤ) (u : PeriodicHolderSpace T β E) (t : ℝ) :
    (n • u) t = n • u t := by
  cases n with
  | ofNat n => simpa using periodic_coe_nsmul n u t
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, PeriodicHolderSpace.neg_apply, periodic_coe_nsmul]

instance : Zero (PeriodicC1HolderSpace T β E) :=
  ⟨⟨0, 0, fun t ↦ by convert hasDerivAt_const t (0 : E) using 1
    <;> simp [funext_iff]⟩⟩
instance : Add (PeriodicC1HolderSpace T β E) :=
  ⟨fun u v ↦ ⟨u.toHolder + v.toHolder, u.derivHolder + v.derivHolder, fun t ↦ by
    convert (u.hasDerivAt t).add (v.hasDerivAt t) using 1 <;> simp [funext_iff]⟩⟩
instance : Neg (PeriodicC1HolderSpace T β E) :=
  ⟨fun u ↦ ⟨-u.toHolder, -u.derivHolder, fun t ↦ by
    convert (u.hasDerivAt t).neg using 1 <;> simp [funext_iff]⟩⟩
instance : Sub (PeriodicC1HolderSpace T β E) :=
  ⟨fun u v ↦ ⟨u.toHolder - v.toHolder, u.derivHolder - v.derivHolder, fun t ↦ by
    convert (u.hasDerivAt t).sub (v.hasDerivAt t) using 1 <;> simp [funext_iff]⟩⟩
instance : SMul ℝ (PeriodicC1HolderSpace T β E) :=
  ⟨fun c u ↦ ⟨c • u.toHolder, c • u.derivHolder, fun t ↦ by
    convert (u.hasDerivAt t).const_smul c using 1 <;> simp [funext_iff]⟩⟩
instance : SMul ℕ (PeriodicC1HolderSpace T β E) :=
  ⟨fun n u ↦ ⟨n • u.toHolder, n • u.derivHolder, fun t ↦ by
    convert (u.hasDerivAt t).const_smul (n : ℝ) using 1
    · exact funext fun s ↦ by rw [periodic_coe_nsmul, Nat.cast_smul_eq_nsmul]; rfl
    · rw [periodic_coe_nsmul, Nat.cast_smul_eq_nsmul]⟩⟩
instance : SMul ℤ (PeriodicC1HolderSpace T β E) :=
  ⟨fun n u ↦ ⟨n • u.toHolder, n • u.derivHolder, fun t ↦ by
    convert (u.hasDerivAt t).const_smul (n : ℝ) using 1
    · exact funext fun s ↦ by rw [periodic_coe_zsmul, Int.cast_smul_eq_zsmul]; rfl
    · rw [periodic_coe_zsmul, Int.cast_smul_eq_zsmul]⟩⟩

section AlgSimp
variable (u v : PeriodicC1HolderSpace T β E) (c t : ℝ) (n : ℕ) (m : ℤ)
@[simp] theorem toHolder_zero : (0 : PeriodicC1HolderSpace T β E).toHolder = 0 := rfl
@[simp] theorem toHolder_add : (u + v).toHolder = u.toHolder + v.toHolder := rfl
@[simp] theorem toHolder_neg : (-u).toHolder = -u.toHolder := rfl
@[simp] theorem toHolder_sub : (u - v).toHolder = u.toHolder - v.toHolder := rfl
@[simp] theorem toHolder_smul : (c • u).toHolder = c • u.toHolder := rfl
@[simp] theorem toHolder_nsmul : (n • u).toHolder = n • u.toHolder := rfl
@[simp] theorem toHolder_zsmul : (m • u).toHolder = m • u.toHolder := rfl
@[simp] theorem derivHolder_zero : (0 : PeriodicC1HolderSpace T β E).derivHolder = 0 := rfl
@[simp] theorem derivHolder_add : (u + v).derivHolder = u.derivHolder + v.derivHolder := rfl
@[simp] theorem derivHolder_neg : (-u).derivHolder = -u.derivHolder := rfl
@[simp] theorem derivHolder_sub : (u - v).derivHolder = u.derivHolder - v.derivHolder := rfl
@[simp] theorem derivHolder_smul : (c • u).derivHolder = c • u.derivHolder := rfl
@[simp, grind =] theorem zero_apply :
    (0 : PeriodicC1HolderSpace T β E) t = 0 := PeriodicHolderSpace.zero_apply t
@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := by rw [← toHolder_apply]; simp
@[simp, grind =] theorem neg_apply : (-u) t = -u t := PeriodicHolderSpace.neg_apply u.toHolder t
@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := by rw [← toHolder_apply]; simp
@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := by rw [← toHolder_apply]; simp
end AlgSimp

instance : AddCommGroup (PeriodicC1HolderSpace T β E) :=
  Function.Injective.addCommGroup toHolder toHolder_injective toHolder_zero toHolder_add
    toHolder_neg toHolder_sub (fun u n ↦ toHolder_nsmul u n) (fun u m ↦ toHolder_zsmul u m)
instance : Module ℝ (PeriodicC1HolderSpace T β E) :=
  Function.Injective.module ℝ
    ({ toFun := toHolder, map_zero' := toHolder_zero, map_add' := toHolder_add } :
      PeriodicC1HolderSpace T β E →+ PeriodicHolderSpace T β E)
    toHolder_injective fun c u ↦ toHolder_smul u c
/-- Exact `ℓ¹`-sum norm `‖u‖ = ‖u.toHolder‖ + ‖u.derivHolder‖`. -/
instance instNorm : Norm (PeriodicC1HolderSpace T β E) := ⟨fun u ↦ ‖u.toHolder‖ + ‖u.derivHolder‖⟩
theorem norm_def (u : PeriodicC1HolderSpace T β E) : ‖u‖ = ‖u.toHolder‖ + ‖u.derivHolder‖ := rfl
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC1HolderSpace T β E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ add_nonneg (norm_nonneg u.toHolder) (norm_nonneg u.derivHolder)
      norm_smul := fun (c : ℝ) u ↦ by
        rw [norm_def, norm_def, toHolder_smul, derivHolder_smul, norm_smul, norm_smul, mul_add]
      norm_triangle := fun u v ↦ by
        rw [norm_def, norm_def, norm_def, toHolder_add, derivHolder_add]
        linarith [norm_add_le u.toHolder v.toHolder, norm_add_le u.derivHolder v.derivHolder]
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_def]
        refine ⟨fun h ↦ toHolder_injective (norm_eq_zero.mp
          (le_antisymm (by linarith [norm_nonneg u.derivHolder]) (norm_nonneg _))), ?_⟩
        rintro rfl; simp }
instance instNormedSpace : NormedSpace ℝ (PeriodicC1HolderSpace T β E) where
  norm_smul_le c u := by
    rw [norm_def, toHolder_smul, derivHolder_smul, norm_smul, norm_smul, ← mul_add, norm_def]

/-- `PeriodicC1HolderSpace T β E` is complete whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicC1HolderSpace T β E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hlip₀ : LipschitzWith 1 (toHolder : PeriodicC1HolderSpace T β E →
        PeriodicHolderSpace T β E) := LipschitzWith.of_dist_le_mul fun _ _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, toHolder_sub]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hlip₁ : LipschitzWith 1 (derivHolder : PeriodicC1HolderSpace T β E →
        PeriodicHolderSpace T β E) := LipschitzWith.of_dist_le_mul fun _ _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, derivHolder_sub]
      exact le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hlip₀.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hlip₁.uniformContinuous.comp_cauchySeq hu)
    have toUnif : ∀ (w : ℕ → PeriodicHolderSpace T β E) (z : PeriodicHolderSpace T β E),
        Tendsto w atTop (𝓝 z) → TendstoUniformly (fun n ↦ (w n : ℝ → E)) (z : ℝ → E) atTop := by
      intro w z hw
      have h : Tendsto (fun n ↦ (w n).toBoundedContinuousFunction) atTop
          (𝓝 z.toBoundedContinuousFunction) := by
        simpa only [Function.comp_def, PeriodicHolderSpace.toBoundedContinuousFunctionCLM_apply]
          using (PeriodicHolderSpace.toBoundedContinuousFunctionCLM.continuous.tendsto z).comp hw
      simpa only [PeriodicHolderSpace.coe_toBoundedContinuousFunction] using
        BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h
    have hf_unif := toUnif (fun n ↦ (u n).toHolder) f hf
    have hg_unif := toUnif (fun n ↦ (u n).derivHolder) g hg
    refine ⟨⟨f, g, fun t ↦ hasDerivAt_of_tendstoUniformly hg_unif
      (Eventually.of_forall fun n x ↦ (u n).hasDerivAt x) (fun x ↦ hf_unif.tendsto_at x) t⟩,
      tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    simpa [norm_def] using (tendsto_iff_norm_sub_tendsto_zero.mp hf).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hg)

section Complex
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
/-- Complex scalar multiplication on `PeriodicC1HolderSpace T β E`. -/
instance instSMulComplex : SMul ℂ (PeriodicC1HolderSpace T β E) where
  smul c u := ⟨c • u.toHolder, c • u.derivHolder, fun t ↦ by
    let L : E →L[ℝ] E := (ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ
    convert L.hasFDerivAt.comp_hasDerivAt t (u.hasDerivAt t) using 1
    · exact funext fun s ↦ PeriodicHolderSpace.smul_complex_apply c u.toHolder s
    · exact PeriodicHolderSpace.smul_complex_apply c u.derivHolder t⟩
@[simp, grind =] theorem smul_complex_apply (c : ℂ) (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    (c • u) t = c • u t := PeriodicHolderSpace.smul_complex_apply c u.toHolder t
@[simp] theorem toHolder_smul_complex (c : ℂ) (u : PeriodicC1HolderSpace T β E) :
    (c • u).toHolder = c • u.toHolder := rfl
@[simp] theorem derivHolder_smul_complex (c : ℂ) (u : PeriodicC1HolderSpace T β E) :
    (c • u).derivHolder = c • u.derivHolder := rfl
instance instModuleComplex : Module ℂ (PeriodicC1HolderSpace T β E) :=
  Function.Injective.module ℂ
    ({ toFun := toHolder, map_zero' := toHolder_zero, map_add' := toHolder_add } :
      PeriodicC1HolderSpace T β E →+ PeriodicHolderSpace T β E)
    toHolder_injective toHolder_smul_complex
instance instNormedSpaceComplex : NormedSpace ℂ (PeriodicC1HolderSpace T β E) where
  norm_smul_le c u := by
    rw [norm_def, toHolder_smul_complex, derivHolder_smul_complex, norm_smul, norm_smul,
      ← mul_add, norm_def]
instance instIsScalarTowerComplex : IsScalarTower ℝ ℂ (PeriodicC1HolderSpace T β E) where
  smul_assoc r c u := ext fun t ↦ by
    rw [smul_complex_apply, smul_apply, smul_complex_apply, smul_assoc]
end Complex

/-- Inclusion `PeriodicC1HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E`. -/
def toHolderL : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := toHolder, map_add' := toHolder_add, map_smul' := fun c u ↦ toHolder_smul u c }
    1 fun u ↦ by rw [one_mul, norm_def]; exact le_add_of_nonneg_right (norm_nonneg _)
@[simp] theorem toHolderL_apply (u : PeriodicC1HolderSpace T β E) :
    toHolderL u = u.toHolder := by rfl
theorem norm_toHolderL_le_one : ‖toHolderL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Differentiation operator `PeriodicC1HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E`. -/
def derivL : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := derivHolder, map_add' := derivHolder_add,
      map_smul' := fun c u ↦ derivHolder_smul u c }
    1 fun u ↦ by rw [one_mul, norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
@[simp] theorem derivL_apply (u : PeriodicC1HolderSpace T β E) :
    derivL u = u.derivHolder := by rfl
theorem norm_derivL_le_one : ‖derivL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map. -/
def evalCLM (t : ℝ) : PeriodicC1HolderSpace T β E →L[ℝ] E :=
  (PeriodicHolderSpace.evalCLM t).comp toHolderL
@[simp, grind =] theorem evalCLM_apply (t : ℝ) (u : PeriodicC1HolderSpace T β E) :
    evalCLM t u = u t := by simp [evalCLM]
theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (β := β) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, evalCLM_apply]
    exact (u.toHolder.norm_apply_le t).trans
      (by rw [norm_def]; exact le_add_of_nonneg_right (norm_nonneg _))
/-- Constant function as an element of `PeriodicC1HolderSpace T β E`. -/
def const (a : E) : PeriodicC1HolderSpace T β E :=
  ⟨PeriodicHolderSpace.const a, 0, fun t ↦ by
    convert hasDerivAt_const t a using 1 <;> simp [funext_iff]⟩
@[simp, grind =] theorem const_apply (a : E) (t : ℝ) : const (T := T) (β := β) a t = a :=
  PeriodicHolderSpace.const_apply a t
@[simp] theorem toHolder_const (a : E) :
    (const (T := T) (β := β) a).toHolder = PeriodicHolderSpace.const a := by rfl
@[simp] theorem derivHolder_const (a : E) : (const (T := T) (β := β) a).derivHolder = 0 := by rfl
@[simp] theorem norm_const (a : E) : ‖const (T := T) (β := β) a‖ = ‖a‖ := by simp [norm_def]
/-- Constant-function embedding `E →L[ℝ] PeriodicC1HolderSpace T β E`. -/
def constL : E →L[ℝ] PeriodicC1HolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := const, map_add' := fun _ _ ↦ ext fun _ ↦ by simp,
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp } 1 fun a ↦ by simp
@[simp] theorem constL_apply (a : E) : constL (T := T) (β := β) a = const a := by rfl
/-- The subspace of constant functions `Set.range constL` is closed in `PeriodicC1HolderSpace`. -/
theorem isClosed_range_constL : IsClosed (Set.range (constL (T := T) (β := β) (E := E))) := by
  have h : Set.range (constL (T := T) (β := β) (E := E)) =
      ⋂ t : ℝ, (evalCLM (T := T) (β := β) (E := E) t -
        evalCLM (T := T) (β := β) (E := E) 0) ⁻¹' {0} := by
    ext u; simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, _root_.sub_apply,
      evalCLM_apply, sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ t ↦ by rw [← ha]; simp, fun hu ↦ ⟨u 0, ext fun t ↦ by simp [hu t]⟩⟩
  rw [h]; exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
section CompLeft
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private def compLeftC1Fun (L : E →L[ℝ] F) (u : PeriodicC1HolderSpace T β E) :
    PeriodicC1HolderSpace T β F :=
  ⟨PeriodicHolderSpace.compLeftL L u.toHolder, PeriodicHolderSpace.compLeftL L u.derivHolder,
    fun t ↦ by
      convert L.hasFDerivAt.comp_hasDerivAt t (u.hasDerivAt t) using 1
      · exact funext fun s ↦ PeriodicHolderSpace.compLeftL_apply L u.toHolder s
      · exact PeriodicHolderSpace.compLeftL_apply L u.derivHolder t⟩
private theorem compLeftC1Fun_apply (L : E →L[ℝ] F) (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    compLeftC1Fun L u t = L (u t) := PeriodicHolderSpace.compLeftL_apply L u.toHolder t
/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
def compLeftL (L : E →L[ℝ] F) : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β F :=
  LinearMap.mkContinuous
    { toFun := compLeftC1Fun L, map_add' := fun _ _ ↦ ext fun _ ↦ by simp [compLeftC1Fun_apply],
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [compLeftC1Fun_apply] }
    ‖L‖ fun u ↦ by
      have hL := fun w : PeriodicHolderSpace T β E ↦
        ((PeriodicHolderSpace.compLeftL L).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (PeriodicHolderSpace.norm_compLeftL_le L) (norm_nonneg _))
      change ‖PeriodicHolderSpace.compLeftL L u.toHolder‖ +
        ‖PeriodicHolderSpace.compLeftL L u.derivHolder‖ ≤ ‖L‖ * ‖u‖
      rw [norm_def u, mul_add]; exact add_le_add (hL u.toHolder) (hL u.derivHolder)
@[simp, grind =] theorem compLeftL_apply (L : E →L[ℝ] F) (u : PeriodicC1HolderSpace T β E)
    (t : ℝ) : compLeftL L u t = L (u t) := compLeftC1Fun_apply L u t
@[simp] theorem toHolder_compLeftL (L : E →L[ℝ] F) (u : PeriodicC1HolderSpace T β E) :
    (compLeftL L u).toHolder = PeriodicHolderSpace.compLeftL L u.toHolder := by rfl
@[simp] theorem derivHolder_compLeftL (L : E →L[ℝ] F) (u : PeriodicC1HolderSpace T β E) :
    (compLeftL L u).derivHolder = PeriodicHolderSpace.compLeftL L u.derivHolder := by rfl
theorem norm_compLeftL_le (L : E →L[ℝ] F) : ‖compLeftL (T := T) (β := β) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _
end CompLeft
private def phaseShiftC1Fun (θ : ℝ) (u : PeriodicC1HolderSpace T β E) :
    PeriodicC1HolderSpace T β E :=
  ⟨PeriodicHolderSpace.phaseShiftL θ u.toHolder, PeriodicHolderSpace.phaseShiftL θ u.derivHolder,
    fun t ↦ by
      have h := (u.hasDerivAt (t - θ)).scomp t ((hasDerivAt_id t).sub_const θ)
      rw [one_smul] at h; convert h using 1
      · exact funext fun s ↦ PeriodicHolderSpace.phaseShiftL_apply θ u.toHolder s
      · exact PeriodicHolderSpace.phaseShiftL_apply θ u.derivHolder t⟩
private theorem phaseShiftC1Fun_apply (θ : ℝ) (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    phaseShiftC1Fun θ u t = u (t - θ) := PeriodicHolderSpace.phaseShiftL_apply θ u.toHolder t
/-- Phase shift operator `(phaseShiftL θ u)(t) = u (t - θ)` on `PeriodicC1HolderSpace T β E`. -/
def phaseShiftL (θ : ℝ) : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := phaseShiftC1Fun θ, map_add' := fun _ _ ↦ ext fun _ ↦ by simp [phaseShiftC1Fun_apply],
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [phaseShiftC1Fun_apply] }
    1 fun u ↦ by
      change ‖PeriodicHolderSpace.phaseShiftL θ u.toHolder‖ +
        ‖PeriodicHolderSpace.phaseShiftL θ u.derivHolder‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_def u, PeriodicHolderSpace.norm_phaseShiftL,
        PeriodicHolderSpace.norm_phaseShiftL]
@[simp, grind =] theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) := phaseShiftC1Fun_apply θ u t
@[simp] theorem toHolder_phaseShiftL (θ : ℝ) (u : PeriodicC1HolderSpace T β E) :
    (phaseShiftL θ u).toHolder = PeriodicHolderSpace.phaseShiftL θ u.toHolder := by rfl
@[simp] theorem derivHolder_phaseShiftL (θ : ℝ) (u : PeriodicC1HolderSpace T β E) :
    (phaseShiftL θ u).derivHolder = PeriodicHolderSpace.phaseShiftL θ u.derivHolder := by rfl
@[simp] theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicC1HolderSpace T β E) :
    ‖phaseShiftL θ u‖ = ‖u‖ := by
  rw [norm_def, toHolder_phaseShiftL, derivHolder_phaseShiftL,
    PeriodicHolderSpace.norm_phaseShiftL, PeriodicHolderSpace.norm_phaseShiftL, ← norm_def]
@[simp] theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicC1HolderSpace T β E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by ext t; simp [sub_sub]
@[simp] theorem phaseShiftL_zero :
    phaseShiftL (T := T) (β := β) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by ext u t; simp
@[simp] theorem phaseShiftL_period :
    phaseShiftL (T := T) (β := β) (E := E) T = ContinuousLinearMap.id ℝ _ := by
  ext u t; rw [phaseShiftL_apply]; exact u.toHolder.apply_sub_period t
/-- Nontriviality of `PeriodicC1HolderSpace T β E` when `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicC1HolderSpace T β E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩
end PeriodicC1HolderSpace

/-! ### 4. Complexification Equivalences -/

section ComplexificationCLE
variable {T : ℝ} {β : ℝ≥0} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem norm_reCLM_le_one : ‖Complexification.reCLM V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using Complexification.norm_re_le z
private theorem norm_imCLM_le_one : ‖Complexification.imCLM V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using Complexification.norm_im_le z

section MkCLE
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedSpace ℂ Y]
private def mkComplexifyCLE (j : X →L[ℝ] Y) (p q : Y →L[ℝ] X) (hj : ‖j‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (hq : ‖q‖ ≤ 1) (hpj : ∀ x, p (j x) = x) (hqj : ∀ x, q (j x) = 0)
    (hpi : ∀ x, p (Complex.I • j x) = 0) (hqi : ∀ x, q (Complex.I • j x) = x)
    (hsmul : ∀ (c : ℂ) (z : Complexification X),
      j (c • z).re + Complex.I • j (c • z).im = c • (j z.re + Complex.I • j z.im))
    (hright : ∀ w : Y, j (p w) + Complex.I • j (q w) = w) : Complexification X ≃L[ℂ] Y :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun z ↦ j z.re + Complex.I • j z.im, invFun := fun w ↦ ⟨p w, q w⟩
      map_add' := fun _ _ ↦ by
        simp only [Complexification.add_re, Complexification.add_im, j.map_add, smul_add]; abel
      map_smul' := fun c z ↦ by simpa using hsmul c z
      left_inv := fun _ ↦ by ext <;> simp [hpj, hpi, hqj, hqi]
      right_inv := hright }
    2 2
    (fun z ↦ by
      have h1 : ‖j z.re‖ ≤ ‖z‖ := (j.le_opNorm z.re).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hj).trans (Complexification.norm_re_le z))
      have h2 : ‖Complex.I • j z.im‖ ≤ ‖z‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact (j.le_opNorm z.im).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hj).trans (Complexification.norm_im_le z))
      exact (norm_add_le _ _).trans (by linarith))
    (fun w ↦ by
      have h1 : ‖p w‖ ≤ ‖w‖ := (p.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
      have h2 : ‖q w‖ ≤ ‖w‖ := (q.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hq)
      exact (Complexification.norm_le_norm_re_add_norm_im ⟨p w, q w⟩).trans (by dsimp; linarith))
private theorem mkComplexifyCLE_apply {j : X →L[ℝ] Y} {p q : Y →L[ℝ] X}
    {hj hp hq hpj hqj hpi hqi hsmul hright} (z : Complexification X) :
    mkComplexifyCLE j p q hj hp hq hpj hqj hpi hqi hsmul hright z =
      j z.re + Complex.I • j z.im := by rfl
private theorem mkComplexifyCLE_symm_apply {j : X →L[ℝ] Y} {p q : Y →L[ℝ] X}
    {hj hp hq hpj hqj hpi hqi hsmul hright} (w : Y) :
    (mkComplexifyCLE j p q hj hp hq hpj hqj hpi hqi hsmul hright).symm w = ⟨p w, q w⟩ := by rfl
end MkCLE

/-- Canonical complex-linear homeomorphism
`Complexification (PeriodicHolderSpace T β V) ≃L[ℂ] PeriodicHolderSpace T β (Complexification V)`.
Both forward and inverse maps have operator norm at most `2`. -/
def periodicHolderComplexifyCLE :
    Complexification (PeriodicHolderSpace T β V) ≃L[ℂ]
      PeriodicHolderSpace T β (Complexification V) :=
  mkComplexifyCLE
    (PeriodicHolderSpace.compLeftL (Complexification.ofRealLI V).toContinuousLinearMap)
    (PeriodicHolderSpace.compLeftL (Complexification.reCLM V))
    (PeriodicHolderSpace.compLeftL (Complexification.imCLM V))
    ((PeriodicHolderSpace.norm_compLeftL_le _).trans
      (LinearIsometry.norm_toContinuousLinearMap_le _))
    ((PeriodicHolderSpace.norm_compLeftL_le _).trans norm_reCLM_le_one)
    ((PeriodicHolderSpace.norm_compLeftL_le _).trans norm_imCLM_le_one)
    (fun _ ↦ by ext _; simp) (fun _ ↦ by ext _; simp) (fun _ ↦ by ext _; simp)
    (fun _ ↦ by ext _; simp) (fun _ _ ↦ by ext _ <;> simp [sub_eq_add_neg])
    (fun _ ↦ by ext _ <;> simp)
@[simp, grind =] theorem periodicHolderComplexifyCLE_apply
    (z : Complexification (PeriodicHolderSpace T β V)) (t : ℝ) :
    periodicHolderComplexifyCLE z t = ⟨z.re t, z.im t⟩ := by
  rw [periodicHolderComplexifyCLE, mkComplexifyCLE_apply]; ext <;> simp
@[simp, grind =] theorem periodicHolderComplexifyCLE_symm_re_apply
    (w : PeriodicHolderSpace T β (Complexification V)) (t : ℝ) :
    (periodicHolderComplexifyCLE.symm w).re t = (w t).re := by
  rw [periodicHolderComplexifyCLE, mkComplexifyCLE_symm_apply]; simp
@[simp, grind =] theorem periodicHolderComplexifyCLE_symm_im_apply
    (w : PeriodicHolderSpace T β (Complexification V)) (t : ℝ) :
    (periodicHolderComplexifyCLE.symm w).im t = (w t).im := by
  rw [periodicHolderComplexifyCLE, mkComplexifyCLE_symm_apply]; simp
/-- Canonical complex-linear homeomorphism between `Complexification (PeriodicC1HolderSpace T β V)`
and `PeriodicC1HolderSpace T β (Complexification V)` (forward/inverse norm ≤ `2`). -/
def periodicC1HolderComplexifyCLE :
    Complexification (PeriodicC1HolderSpace T β V) ≃L[ℂ]
      PeriodicC1HolderSpace T β (Complexification V) :=
  mkComplexifyCLE
    (PeriodicC1HolderSpace.compLeftL (Complexification.ofRealLI V).toContinuousLinearMap)
    (PeriodicC1HolderSpace.compLeftL (Complexification.reCLM V))
    (PeriodicC1HolderSpace.compLeftL (Complexification.imCLM V))
    ((PeriodicC1HolderSpace.norm_compLeftL_le _).trans
      (LinearIsometry.norm_toContinuousLinearMap_le _))
    ((PeriodicC1HolderSpace.norm_compLeftL_le _).trans norm_reCLM_le_one)
    ((PeriodicC1HolderSpace.norm_compLeftL_le _).trans norm_imCLM_le_one)
    (fun _ ↦ by ext _; simp) (fun _ ↦ by ext _; simp) (fun _ ↦ by ext _; simp)
    (fun _ ↦ by ext _; simp) (fun _ _ ↦ by ext _ <;> simp [sub_eq_add_neg])
    (fun _ ↦ by ext _ <;> simp)
@[simp, grind =] theorem periodicC1HolderComplexifyCLE_apply
    (z : Complexification (PeriodicC1HolderSpace T β V)) (t : ℝ) :
    periodicC1HolderComplexifyCLE z t = ⟨z.re t, z.im t⟩ := by
  rw [periodicC1HolderComplexifyCLE, mkComplexifyCLE_apply]; ext <;> simp
@[simp, grind =] theorem periodicC1HolderComplexifyCLE_symm_re_apply
    (w : PeriodicC1HolderSpace T β (Complexification V)) (t : ℝ) :
    (periodicC1HolderComplexifyCLE.symm w).re t = (w t).re := by
  rw [periodicC1HolderComplexifyCLE, mkComplexifyCLE_symm_apply]; simp
@[simp, grind =] theorem periodicC1HolderComplexifyCLE_symm_im_apply
    (w : PeriodicC1HolderSpace T β (Complexification V)) (t : ℝ) :
    (periodicC1HolderComplexifyCLE.symm w).im t = (w t).im := by
  rw [periodicC1HolderComplexifyCLE, mkComplexifyCLE_symm_apply]; simp
end ComplexificationCLE

/-! ### 5. `2π`-Periodic Trigonometric Modes, Bochner Fourier Coefficients, and Fejér Uniqueness -/

section TrigAndFourier
local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem lipschitzWith_mul_nat (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (fun t : ℝ ↦ (n : ℝ) * t) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    simp only [dist_eq_norm, Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast,
      NNReal.coe_natCast, le_refl]
private theorem hasDerivAt_cexp_mul (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I))
      (((k : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℂ) * (s : ℂ) * Complex.I) ((k : ℂ) * Complex.I) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (k : ℂ)).mul_const Complex.I
  simpa [mul_comm] using hlin.cexp
private theorem norm_cexp_mul_I (k : ℤ) (t : ℝ) :
    ‖Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  rw [show (k : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private theorem lipschitzWith_cexp_mul (k : ℤ) :
    LipschitzWith (k.natAbs : ℝ≥0) (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_cexp_mul k t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_cexp_mul k t).deriv]; apply NNReal.coe_le_coe.mp
  simp only [coe_nnNorm, norm_mul, Complex.norm_I, mul_one, norm_cexp_mul_I,
    Complex.norm_intCast, NNReal.coe_natCast]
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
private theorem periodic_cexp_mul (k : ℤ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) (2 * Real.pi) :=
  fun t ↦ by
    dsimp only
    rw [show (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (t : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

namespace PeriodicHolderSpace

private def ofLipschitzPeriodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β L : ℝ≥0} (hβ : β ≤ 1) {M : ℝ} (hM0 : 0 ≤ M) (f : ℝ → E)
    (hM : ∀ t, ‖f t‖ ≤ M) (hL : LipschitzWith L f) (hp : Function.Periodic f (2 * Real.pi)) :
    PeriodicHolderSpace (2 * Real.pi) β E :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.ofNormedAddCommGroup f hL.continuous M hM)
    (by
      have h : ⇑(BoundedContinuousFunction.ofNormedAddCommGroup f hL.continuous M hM) = f := rfl
      rw [h]; exact (holderWith_of_lipschitzWith hβ hM0 hM hL).memHolder) hp
private theorem ofLipschitzPeriodic_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β L : ℝ≥0} (hβ : β ≤ 1) {M : ℝ} (hM0 : 0 ≤ M) (f : ℝ → E) (hM : ∀ t, ‖f t‖ ≤ M)
    (hL : LipschitzWith L f) (hp : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    ofLipschitzPeriodic hβ hM0 f hM hL hp t = f t := ofBoundedContinuousFunction_apply _ _ _ t

section ScalarModes
variable {β : ℝ≥0}
/-- Scalar `2π`-periodic cosine mode `t ↦ Real.cos (n * t)` for `β ≤ 1`. -/
def cosMode (hβ : β ≤ 1) (n : ℕ) : PeriodicHolderSpace (2 * Real.pi) β ℝ :=
  ofLipschitzPeriodic hβ zero_le_one (fun t ↦ Real.cos ((n : ℝ) * t))
    (fun _ ↦ by simpa using Real.abs_cos_le_one _)
    (by simpa only [one_mul, Function.comp_def] using
      Real.lipschitzWith_cos.comp (lipschitzWith_mul_nat n))
    fun t ↦ by dsimp only; rw [mul_add]; exact Real.cos_add_nat_mul_two_pi ((n : ℝ) * t) n
/-- Scalar `2π`-periodic sine mode `t ↦ Real.sin (n * t)` for `β ≤ 1`. -/
def sinMode (hβ : β ≤ 1) (n : ℕ) : PeriodicHolderSpace (2 * Real.pi) β ℝ :=
  ofLipschitzPeriodic hβ zero_le_one (fun t ↦ Real.sin ((n : ℝ) * t))
    (fun _ ↦ by simpa using Real.abs_sin_le_one _)
    (by simpa only [one_mul, Function.comp_def] using
      Real.lipschitzWith_sin.comp (lipschitzWith_mul_nat n))
    fun t ↦ by dsimp only; rw [mul_add]; exact Real.sin_add_nat_mul_two_pi ((n : ℝ) * t) n
/-- Scalar `2π`-periodic complex exponential mode `t ↦ Complex.exp (k * t * I)` for `β ≤ 1`. -/
def expMode (hβ : β ≤ 1) (k : ℤ) : PeriodicHolderSpace (2 * Real.pi) β ℂ :=
  ofLipschitzPeriodic hβ zero_le_one (fun t ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I))
    (fun t ↦ (norm_cexp_mul_I k t).le) (lipschitzWith_cexp_mul k) (periodic_cexp_mul k)
@[simp, grind =] theorem cosMode_apply (hβ : β ≤ 1) (n : ℕ) (t : ℝ) :
    cosMode hβ n t = Real.cos ((n : ℝ) * t) := ofLipschitzPeriodic_apply ..
@[simp, grind =] theorem sinMode_apply (hβ : β ≤ 1) (n : ℕ) (t : ℝ) :
    sinMode hβ n t = Real.sin ((n : ℝ) * t) := ofLipschitzPeriodic_apply ..
@[simp, grind =] theorem expMode_apply (hβ : β ≤ 1) (k : ℤ) (t : ℝ) :
    expMode hβ k t = Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := ofLipschitzPeriodic_apply ..

section RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Bundled cosine mode operator `a ↦ (t ↦ Real.cos (n * t) • a)` for `β ≤ 1`. -/
def cosModeL (hβ : β ≤ 1) (n : ℕ) : E →L[ℝ] PeriodicHolderSpace (2 * Real.pi) β E :=
  (compPeriodicHolder₂ (ContinuousLinearMap.lsmul ℝ ℝ) (cosMode hβ n)).comp constL
/-- Bundled sine mode operator `a ↦ (t ↦ Real.sin (n * t) • a)` for `β ≤ 1`. -/
def sinModeL (hβ : β ≤ 1) (n : ℕ) : E →L[ℝ] PeriodicHolderSpace (2 * Real.pi) β E :=
  (compPeriodicHolder₂ (ContinuousLinearMap.lsmul ℝ ℝ) (sinMode hβ n)).comp constL
@[simp, grind =] theorem cosModeL_apply (hβ : β ≤ 1) (n : ℕ) (a : E) (t : ℝ) :
    cosModeL hβ n a t = Real.cos ((n : ℝ) * t) • a := by simp [cosModeL]
@[simp, grind =] theorem sinModeL_apply (hβ : β ≤ 1) (n : ℕ) (a : E) (t : ℝ) :
    sinModeL hβ n a t = Real.sin ((n : ℝ) * t) • a := by simp [sinModeL]
section ExpMode
variable [NormedSpace ℂ E]
private def expModeFun (hβ : β ≤ 1) (k : ℤ) (a : E) : PeriodicHolderSpace (2 * Real.pi) β E :=
  compLeftCLM (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a) (expMode hβ k)
private theorem expModeFun_apply (hβ : β ≤ 1) (k : ℤ) (a : E) (t : ℝ) :
    expModeFun hβ k a t = Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) • a := by
  rw [expModeFun, compLeftCLM_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    expMode_apply]
/-- Bundled complex exponential mode operator `a ↦ (t ↦ Complex.exp (k * t * I) • a)` (`β ≤ 1`). -/
def expModeL (hβ : β ≤ 1) (k : ℤ) : E →L[ℂ] PeriodicHolderSpace (2 * Real.pi) β E :=
  LinearMap.mkContinuous
    { toFun := expModeFun hβ k
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp only [expModeFun_apply, add_apply, smul_add]
      map_smul' := fun _ _ ↦ ext fun _ ↦ by
        simp only [expModeFun_apply, RingHom.id_apply, smul_complex_apply]; rw [smul_comm] }
    ‖expMode hβ k‖ fun a ↦ by
      have hL : ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a‖ ≤ ‖a‖ := by simp
      have h := (compLeftCLM (T := 2 * Real.pi) (β := β)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a)).le_opNorm (expMode hβ k)
      exact h.trans ((mul_le_mul_of_nonneg_right
        ((norm_compLeftCLM_le _).trans hL) (norm_nonneg _)).trans_eq (mul_comm _ _))
@[simp, grind =] theorem expModeL_apply (hβ : β ≤ 1) (k : ℤ) (a : E) (t : ℝ) :
    expModeL hβ k a t = Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) • a :=
  expModeFun_apply hβ k a t
end ExpMode
end RealModes
end ScalarModes

/-- Canonical descent of a `T`-periodic Hölder function to `C(AddCircle T, E)`. -/
def toAddCircleContinuousMap {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : PeriodicHolderSpace T β E) : C(AddCircle T, E) :=
  ⟨u.periodic.lift, continuous_quot_lift _ u.continuous⟩
@[simp, grind =] theorem toAddCircleContinuousMap_coe {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : PeriodicHolderSpace T β E) (t : ℝ) :
    u.toAddCircleContinuousMap (t : AddCircle T) = u t := u.periodic.lift_coe t

private theorem fourier_two_pi_coe (k : ℤ) (t : ℝ) :
    AddCircle.fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

section FourierDef
variable {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
private def fourierCoeffFun (k : ℤ) (u : PeriodicHolderSpace (2 * Real.pi) β E) : E :=
  (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • u t
/-- The `k`-th Bochner Fourier coefficient CLM `PeriodicHolderSpace (2 * π) β E →L[ℂ] E`:
`u ↦ (2π)⁻¹ • ∫ t in 0..2π, Complex.exp (-(k * t * I)) • u t`. -/
def fourierCoeffL (k : ℤ) : PeriodicHolderSpace (2 * Real.pi) β E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fourierCoeffFun k
      map_add' := fun u v ↦ by
        have hint : ∀ w : PeriodicHolderSpace (2 * Real.pi) β E,
            IntervalIntegrable (fun t : ℝ ↦
              Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • w t) volume 0 (2 * Real.pi) :=
          fun w ↦ (Continuous.smul (by fun_prop) w.continuous).intervalIntegrable _ _
        change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • (u + v) t = _
        simp_rw [add_apply, smul_add]
        rw [intervalIntegral.integral_add (hint u) (hint v), smul_add]; rfl
      map_smul' := fun c u ↦ by
        change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • (c • u) t = _
        simp_rw [smul_complex_apply, smul_comm _ c, intervalIntegral.integral_smul,
          RingHom.id_apply]; rw [smul_comm]; rfl }
    1 fun u ↦ by
      rw [one_mul]; change ‖fourierCoeffFun k u‖ ≤ ‖u‖; unfold fourierCoeffFun
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • u t‖ ≤ ‖u‖ := fun t _ ↦ by
        rw [norm_smul, show -((k : ℂ) * (t : ℂ) * Complex.I) =
            ((-k : ℤ) : ℂ) * (t : ℂ) * Complex.I by push_cast; ring, norm_cexp_mul_I, one_mul]
        exact u.norm_apply_le t
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • u t‖
          ≤ (2 * Real.pi)⁻¹ * (‖u‖ * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ‖u‖ := by field_simp [Real.two_pi_pos.ne']
theorem fourierCoeffL_def (k : ℤ) (u : PeriodicHolderSpace (2 * Real.pi) β E) :
    fourierCoeffL k u = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • u t := by rfl
theorem norm_fourierCoeffL_le_one (k : ℤ) : ‖fourierCoeffL (β := β) (E := E) k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
end FourierDef

private theorem fourierCoeff_toAddCircle_aux {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (instR : NormedSpace ℝ E)
    (htower : @IsScalarTower ℝ ℂ E _ _ instR.toModule.toSMul) (k : ℤ)
    (u : @PeriodicHolderSpace (2 * Real.pi) β E _ instR) :
    AddCircle.fourierCoeff ((@toAddCircleContinuousMap _ β E _ instR u : AddCircle
        (2 * Real.pi) → E)) k =
      @fourierCoeffL β E _ instR _ htower k u := by
  have heq : instR = NormedSpace.complexToReal :=
    @normedSpace_real_eq_complexToReal E _ instR _ htower
  subst heq
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ k 0, zero_add, one_div, fourierCoeffL_def]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [fourier_two_pi_coe, toAddCircleContinuousMap_coe]; push_cast; ring_nf

private theorem fourierCoeffL_expModeL_aux {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (instR : NormedSpace ℝ E)
    (htower : @IsScalarTower ℝ ℂ E _ _ instR.toModule.toSMul) {hβ : β ≤ 1} (k m : ℤ) (a : E) :
    @fourierCoeffL β E _ instR _ htower k (@expModeL β E _ instR _ hβ m a) =
      if k = m then a else 0 := by
  have heq : instR = NormedSpace.complexToReal :=
    @normedSpace_real_eq_complexToReal E _ instR _ htower
  subst heq
  rw [← fourierCoeff_toAddCircle_aux inferInstance inferInstance]
  have hfun : (expModeL hβ m a).toAddCircleContinuousMap =
      (fun x : AddCircle (2 * Real.pi) ↦ AddCircle.fourier m x • a) := by
    funext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change (expModeL hβ m a).toAddCircleContinuousMap (t : AddCircle (2 * Real.pi)) =
      AddCircle.fourier (T := 2 * Real.pi) m (t : AddCircle (2 * Real.pi)) • a
    rw [toAddCircleContinuousMap_coe, expModeL_apply, fourier_two_pi_coe]
  change AddCircle.fourierCoeff (fun x ↦ (expModeL hβ m a).toAddCircleContinuousMap x) k = _
  rw [hfun]
  have h1 : AddCircle.fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ AddCircle.fourier m x • a) k =
      AddCircle.fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
          (AddCircle.fourier m x : ℂ)) k • a := by
    simp only [AddCircle.fourierCoeff, ← smul_assoc]; exact integral_smul_const _ a
  rw [h1, AddCircle.fourierCoeff_fourier]; by_cases hkm : k = m <;> simp [hkm]

section FourierTheorems
variable {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
/-- `fourierCoeffL k u` matches Mathlib's `fourierCoeff` on `u.toAddCircleContinuousMap`. -/
@[simp] theorem fourierCoeff_toAddCircleContinuousMap (k : ℤ)
    (u : PeriodicHolderSpace (2 * Real.pi) β E) :
    AddCircle.fourierCoeff (u.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E) k =
      fourierCoeffL k u :=
  fourierCoeff_toAddCircle_aux inferInstance inferInstance k u
/-- Phase-shift equivariance:
`fourierCoeffL k (phaseShiftL θ u) = exp (-(k * θ * I)) • fourierCoeffL k u`. -/
@[simp] theorem fourierCoeffL_phaseShiftL (k : ℤ) (θ : ℝ)
    (u : PeriodicHolderSpace (2 * Real.pi) β E) :
    fourierCoeffL k (phaseShiftL θ u) =
      Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) • fourierCoeffL k u := by
  let f : ℝ → E := fun t ↦ Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • u t
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    dsimp only [f]
    have h1 : Complex.exp (-((k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) := by
      have hp := periodic_cexp_mul (-k) t; dsimp only at hp
      simpa only [Int.cast_neg, neg_mul] using hp
    rw [h1, u.apply_add_period t]
  rw [fourierCoeffL_def, fourierCoeffL_def]
  have hcomp : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • (phaseShiftL θ u) t =
      Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) •
        ∫ s in (-θ)..(-θ + 2 * Real.pi), f s := by
    have hpt (t : ℝ) : Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) • (phaseShiftL θ u) t =
        Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) • f (t - θ) := by
      dsimp only [f]; rw [phaseShiftL_apply, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_smul]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_right f θ (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_sub, sub_eq_add_neg, add_comm (2 * Real.pi)] at hsub; exact hsub
  rw [hcomp, hf_per.intervalIntegral_add_eq (-θ) 0, zero_add, smul_comm]
/-- Orthogonality of `expModeL`: `fourierCoeffL k (expModeL hβ m a) = if k = m then a else 0`. -/
@[simp] theorem fourierCoeffL_expModeL [CompleteSpace E] {hβ : β ≤ 1} (k m : ℤ) (a : E) :
    fourierCoeffL k (expModeL hβ m a) = if k = m then a else 0 :=
  fourierCoeffL_expModeL_aux inferInstance inferInstance (hβ := hβ) k m a
/-- **Fejér uniqueness theorem** for `PeriodicHolderSpace (2 * π) β E`: if `E` is a complex
Banach space and all Bochner Fourier coefficients of `u` vanish, then `u = 0`. -/
theorem eq_zero_of_forall_fourierCoeffL_eq_zero [CompleteSpace E]
    {u : PeriodicHolderSpace (2 * Real.pi) β E}
    (hu : ∀ k : ℤ, fourierCoeffL k u = 0) : u = 0 := by
  have hzero_coeff : ∀ k : ℤ,
      AddCircle.fourierCoeff (u.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E) k = 0 :=
          fun k ↦ by
    rw [fourierCoeff_toAddCircleContinuousMap, hu k]
  have hcesaro : ∀ (N : ℕ) (x : AddCircle (2 * Real.pi)), AddCircle.circleCesaroMean N
      (u.toAddCircleContinuousMap : AddCircle (2 * Real.pi) → E) x = 0 := fun N x ↦ by
    rw [AddCircle.circleCesaroMean_eq_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hzero_coeff k, smul_zero, smul_zero]
  have hlim := AddCircle.tendstoUniformly_circleCesaroMean u.toAddCircleContinuousMap
  ext t; have ht := hlim.tendsto_at (t : AddCircle (2 * Real.pi))
  simp_rw [hcesaro, toAddCircleContinuousMap_coe] at ht
  exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
end FourierTheorems
end PeriodicHolderSpace

namespace PeriodicC1HolderSpace
section ModesAndIBP
variable {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private def mkRealModeC1L (F G : E →L[ℝ] PeriodicHolderSpace (2 * Real.pi) β E) (c : ℝ)
    (hderiv : ∀ a t, HasDerivAt (F a : ℝ → E) ((c • G a) t) t) :
    E →L[ℝ] PeriodicC1HolderSpace (2 * Real.pi) β E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨F a, c • G a, hderiv a⟩
      map_add' := fun a b ↦ ext fun t ↦ by change F (a + b) t = F a t + F b t; simp
      map_smul' := fun r a ↦ ext fun t ↦ by change F (r • a) t = r • F a t; simp }
    (‖F‖ + |c| * ‖G‖) fun a ↦ by
      change ‖F a‖ + ‖c • G a‖ ≤ (‖F‖ + |c| * ‖G‖) * ‖a‖
      rw [add_mul, mul_assoc, norm_smul, Real.norm_eq_abs]
      exact add_le_add (F.le_opNorm a) (mul_le_mul_of_nonneg_left (G.le_opNorm a) (abs_nonneg c))
/-- Bundled cosine mode operator `a ↦ (t ↦ Real.cos (n * t) • a)` into `C_{2π}^{1,β}`. -/
def cosModeC1L (hβ : β ≤ 1) (n : ℕ) : E →L[ℝ] PeriodicC1HolderSpace (2 * Real.pi) β E :=
  mkRealModeC1L (PeriodicHolderSpace.cosModeL hβ n) (PeriodicHolderSpace.sinModeL hβ n) (-(n : ℝ))
    fun a t ↦ by
      convert ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (n : ℝ))).smul_const a using 1
      · funext s; simp
      · simp [mul_comm, smul_smul]
/-- Bundled sine mode operator `a ↦ (t ↦ Real.sin (n * t) • a)` into `C_{2π}^{1,β}`. -/
def sinModeC1L (hβ : β ≤ 1) (n : ℕ) : E →L[ℝ] PeriodicC1HolderSpace (2 * Real.pi) β E :=
  mkRealModeC1L (PeriodicHolderSpace.sinModeL hβ n) (PeriodicHolderSpace.cosModeL hβ n) (n : ℝ)
    fun a t ↦ by
      convert ((Real.hasDerivAt_sin ((n : ℝ) * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (n : ℝ))).smul_const a using 1
      · funext s; simp
      · simp [mul_comm, smul_smul]
@[simp, grind =] theorem cosModeC1L_apply (hβ : β ≤ 1) (n : ℕ) (a : E) (t : ℝ) :
    cosModeC1L hβ n a t = Real.cos ((n : ℝ) * t) • a := by
  change PeriodicHolderSpace.cosModeL hβ n a t = _; simp
@[simp, grind =] theorem sinModeC1L_apply (hβ : β ≤ 1) (n : ℕ) (a : E) (t : ℝ) :
    sinModeC1L hβ n a t = Real.sin ((n : ℝ) * t) • a := by
  change PeriodicHolderSpace.sinModeL hβ n a t = _; simp
theorem derivL_cosModeC1L (hβ : β ≤ 1) (n : ℕ) (a : E) :
    derivL (cosModeC1L hβ n a) = -(n : ℝ) • PeriodicHolderSpace.sinModeL hβ n a := by
  change (-(n : ℝ)) • PeriodicHolderSpace.sinModeL hβ n a = _; rw [neg_smul]
theorem derivL_sinModeC1L (hβ : β ≤ 1) (n : ℕ) (a : E) :
    derivL (sinModeC1L hβ n a) = (n : ℝ) • PeriodicHolderSpace.cosModeL hβ n a := by rfl
section ComplexModes
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
private def expModeC1Fun (hβ : β ≤ 1) (k : ℤ) (a : E) : PeriodicC1HolderSpace (2 * Real.pi) β E :=
  ⟨PeriodicHolderSpace.expModeL hβ k a,
    ((k : ℂ) * Complex.I) • PeriodicHolderSpace.expModeL hβ k a, fun t ↦ by
      convert (hasDerivAt_cexp_mul k t).smul_const a using 1
      · exact funext fun s ↦ PeriodicHolderSpace.expModeL_apply hβ k a s
      · rw [PeriodicHolderSpace.smul_complex_apply, PeriodicHolderSpace.expModeL_apply, smul_smul]⟩
private theorem expModeC1Fun_apply (hβ : β ≤ 1) (k : ℤ) (a : E) (t : ℝ) :
    expModeC1Fun hβ k a t = Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) • a :=
  PeriodicHolderSpace.expModeL_apply hβ k a t
/-- Complex exponential mode operator `a ↦ (t ↦ exp (k * t * I) • a)` into `C_{2π}^{1,β}`. -/
def expModeC1L (hβ : β ≤ 1) (k : ℤ) : E →L[ℂ] PeriodicC1HolderSpace (2 * Real.pi) β E :=
  LinearMap.mkContinuous
    { toFun := expModeC1Fun hβ k
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp only [expModeC1Fun_apply, add_apply, smul_add]
      map_smul' := fun _ _ ↦ ext fun _ ↦ by
        simp only [expModeC1Fun_apply, RingHom.id_apply, smul_complex_apply]; rw [smul_comm] }
    ((1 + ‖(k : ℂ) * Complex.I‖) * ‖PeriodicHolderSpace.expModeL (β := β) (E := E) hβ k‖)
    fun a ↦ by
      have h := (PeriodicHolderSpace.expModeL (β := β) (E := E) hβ k).le_opNorm a
      change ‖PeriodicHolderSpace.expModeL hβ k a‖ +
        ‖((k : ℂ) * Complex.I) • PeriodicHolderSpace.expModeL hβ k a‖ ≤ _
      rw [add_mul, one_mul, add_mul, mul_assoc, norm_smul]
      exact add_le_add h (mul_le_mul_of_nonneg_left h (norm_nonneg _))
@[simp, grind =] theorem expModeC1L_apply (hβ : β ≤ 1) (k : ℤ) (a : E) (t : ℝ) :
    expModeC1L hβ k a t = Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) • a :=
  expModeC1Fun_apply hβ k a t
theorem derivL_expModeC1L (hβ : β ≤ 1) (k : ℤ) (a : E) :
    derivL (expModeC1L hβ k a) =
      ((k : ℂ) * Complex.I) • PeriodicHolderSpace.expModeL hβ k a := by rfl

/-- **Integration by parts for Bochner Fourier coefficients:**
`fourierCoeffL k u.derivHolder = (k * I) • fourierCoeffL k u.toHolder`. -/
theorem fourierCoeffL_derivHolder [CompleteSpace E]
    (k : ℤ) (u : PeriodicC1HolderSpace (2 * Real.pi) β E) :
    PeriodicHolderSpace.fourierCoeffL k u.derivHolder =
      ((k : ℂ) * Complex.I) • PeriodicHolderSpace.fourierCoeffL k u.toHolder := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))
  let e' : ℝ → ℂ := fun t ↦ (-((k : ℂ) * Complex.I)) * e t
  have he : ∀ t : ℝ, HasDerivAt e (e' t) t := fun t ↦ by
    convert hasDerivAt_cexp_mul (-k) t using 1
    · funext s; simp only [e, Int.cast_neg, neg_mul]
    · simp only [e, e', Int.cast_neg, neg_mul]
  have hint1 : IntervalIntegrable (fun t ↦ e' t • u t) volume 0 (2 * Real.pi) :=
    (Continuous.smul (by fun_prop) u.toHolder.continuous).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ e t • u.derivHolder t) volume 0 (2 * Real.pi) :=
    (Continuous.smul (by fun_prop) u.derivHolder.continuous).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (he t).smul (u.hasDerivAt t)) (hint2.add hint1)
  change ∫ t in (0 : ℝ)..(2 * Real.pi), (e t • u.derivHolder t + e' t • u t) =
    e (2 * Real.pi) • u (2 * Real.pi) - e 0 • u 0 at hftc
  have he2pi : e (2 * Real.pi) = 1 := by
    have hp := periodic_cexp_mul (-k) 0; dsimp only at hp
    simpa [e] using hp
  have hbdry : e (2 * Real.pi) • u (2 * Real.pi) - e 0 • u 0 = 0 := by
    rw [he2pi, show e 0 = 1 by simp [e], show u (2 * Real.pi) = u 0 by simpa using u.periodic 0,
      sub_self]
  rw [hbdry, intervalIntegral.integral_add hint2 hint1] at hftc
  have hI : ∫ t in (0 : ℝ)..(2 * Real.pi), e t • u.derivHolder t =
      ((k : ℂ) * Complex.I) • ∫ t in (0 : ℝ)..(2 * Real.pi), e t • u t := by
    have heq : ∫ t in (0 : ℝ)..(2 * Real.pi), e' t • u t =
        (-((k : ℂ) * Complex.I)) • ∫ t in (0 : ℝ)..(2 * Real.pi), e t • u t := by
      simp_rw [e', mul_smul]; exact intervalIntegral.integral_smul _ _
    rw [eq_neg_of_add_eq_zero_left hftc, heq, neg_smul, neg_neg]
  rw [PeriodicHolderSpace.fourierCoeffL_def, PeriodicHolderSpace.fourierCoeffL_def]
  change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), e t • u.derivHolder t =
    ((k : ℂ) * Complex.I) • ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), e t • u t)
  rw [hI, smul_comm]
end ComplexModes
end ModesAndIBP
end PeriodicC1HolderSpace

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
variable {β : ℝ≥0}
/-- Positive witness: for `β ≤ 1`, `cosModeC1L hβ 1 (1 : ℝ)` is nontrivial and non-constant. -/
theorem PeriodicC1HolderSpace.cosModeC1L_one_nonconstant (hβ : β ≤ 1) :
    let u := PeriodicC1HolderSpace.cosModeC1L hβ 1 (1 : ℝ)
    u ≠ 0 ∧ u 0 = 1 ∧ u Real.pi = -1 ∧ u 0 ≠ u Real.pi := by
  refine ⟨fun h ↦ ?_, by simp, by simp [Real.cos_pi], by simp [Real.cos_pi]; norm_num⟩
  have h0 := DFunLike.congr_fun h 0; simp at h0
/-- Negative witness: for `β ≤ 1`, `t ↦ Real.sin (t / 2)` belongs to `HolderSpace β ℝ ℝ` but is
NOT `2π`-periodic, so `periodicHolderSubmodule (2 * π) β ℝ` is a proper closed subspace. -/
theorem exists_holderSpace_not_mem_periodicHolderSubmodule (hβ : β ≤ 1) :
    ∃ f : HolderSpace β ℝ ℝ, f ∉ periodicHolderSubmodule (2 * Real.pi) β ℝ := by
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun t : ℝ ↦ Real.sin (t / 2)) := by
    have hhalf : LipschitzWith (1 / 2 : ℝ≥0) (fun t : ℝ ↦ t / 2) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [dist_eq_norm, Real.norm_eq_abs, ← sub_div, abs_div,
          abs_of_pos (two_pos : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        linarith
    simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_sin.comp hhalf
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ ↦ Real.sin (t / 2))
    (by fun_prop) 1 (fun t ↦ by simpa using Real.abs_sin_le_one _)
  have hg : MemHolder β (g : ℝ → ℝ) := (holderWith_of_lipschitzWith hβ zero_le_one
    (fun t ↦ by simpa using Real.abs_sin_le_one _) hlip).memHolder
  refine ⟨HolderSpace.ofBoundedContinuousFunction g hg, fun hf ↦ ?_⟩
  have h := (mem_periodicHolderSubmodule_iff.mp hf) Real.pi
  rw [show HolderSpace.ofBoundedContinuousFunction g hg (Real.pi + 2 * Real.pi) =
      Real.sin ((Real.pi + 2 * Real.pi) / 2) from HolderSpace.ofBoundedContinuousFunction_apply ..,
    show HolderSpace.ofBoundedContinuousFunction g hg Real.pi = Real.sin (Real.pi / 2) from
      HolderSpace.ofBoundedContinuousFunction_apply ..,
    show (Real.pi + 2 * Real.pi) / 2 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two] at h
  norm_num at h
end Witnesses
end TrigAndFourier
end TauCeti
