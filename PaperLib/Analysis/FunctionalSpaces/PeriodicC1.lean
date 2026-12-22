module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Periodic `C¹` Banach Spaces, Arzelà–Ascoli Compactness, and Positive Cones

This module constructs the Banach space `FunctionalSpaces.PeriodicC1 T E` of `T`-periodic
continuously differentiable bounded functions `ℝ → E` equipped with the exact norm
`‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖`, together with its continuous linear operators, a periodic
Arzelà–Ascoli compactness criterion for bounded sets with equicontinuous derivatives, scalar
period extrema (`FunctionalSpaces.periodicFunMin`, `FunctionalSpaces.periodicFunMax`), and the
proper closed convex cone `FunctionalSpaces.posPeriodicCone T σ δ` combining a global Harnack-type
minimum bound with a derivative-slope domination inequality.

## Main declarations

- `FunctionalSpaces.boundedContOfPeriodic`, `FunctionalSpaces.periodicFunMin`,
  `FunctionalSpaces.periodicFunMax`: bounded continuous embeddings, period minima, and period maxima
  for continuous `T`-periodic maps.
- `FunctionalSpaces.PeriodicC1`: `T`-periodic `C¹` Banach space with exact sum norm
  `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖`, smart constructors (`ofContDiff`, `ofPeriodicDeriv`),
  `CompleteSpace`, and CLMs (`toFunCLM`, `derivCLM`, `evalCLM`, `derivEvalCLM`, `constL`,
  `compLeftL`, `phaseShiftL`).
- `FunctionalSpaces.PeriodicC1.isCompact_closure_of_isBounded_of_equicontinuousDeriv`: periodic
  Arzelà–Ascoli compactness criterion in `PeriodicC1 T E`.
- `FunctionalSpaces.PeriodicC1.periodicMin`, `FunctionalSpaces.PeriodicC1.periodicMax`,
  `FunctionalSpaces.PeriodicC1.continuous_periodicMin`,
  `FunctionalSpaces.PeriodicC1.continuous_periodicMax`: continuous period extrema on
  `PeriodicC1 T ℝ`.
- `FunctionalSpaces.posPeriodicCone`, `FunctionalSpaces.isProperConvexCone_posPeriodicCone`,
  `FunctionalSpaces.const_one_mem_posPeriodicCone`,
  `FunctionalSpaces.neg_const_one_notMem_posPeriodicCone`: positive periodic cone, properness, and
  witnesses.

## References

* Xiaoxiao Cui, Yonghui Xia, *Second-order differential equation with indefinite and repulsive
  singularities*, arXiv:2204.03908 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace FunctionalSpaces

/-! ### 1. Bounded Continuous Helpers and Period Extrema -/

section PeriodicHelpers

/-- Package a continuous `T`-periodic function `f : ℝ → E` (`T ≠ 0`) as a bounded continuous
function `ℝ →ᵇ E`. -/
def boundedContOfPeriodic {T : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) (hp : Periodic f T) (hT : T ≠ 0) : ℝ →ᵇ E :=
  have hcomp : IsCompact (range f) := by
    rw [← hp.image_uIcc hT 0]
    exact isCompact_uIcc.image hf
  have hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C := by
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : E)
    refine ⟨C, fun t ↦ ?_⟩
    simpa [mem_closedBall_zero_iff] using hC (mem_range_self t)
  BoundedContinuousFunction.ofNormedAddCommGroup f hf hbdd.choose hbdd.choose_spec

@[simp, grind =]
theorem boundedContOfPeriodic_apply {T : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) (hp : Periodic f T) (hT : T ≠ 0) (t : ℝ) :
    boundedContOfPeriodic hf hp hT t = f t := rfl

/-- Minimum value of `f : ℝ → ℝ` on `[0, T]`, equal to the global infimum when `f` is continuous
and `T`-periodic with `0 < T`. -/
def periodicFunMin (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf (f '' Icc 0 T)

/-- Definitional equality expanding `periodicFunMin T f`. -/
theorem periodicFunMin_def (T : ℝ) (f : ℝ → ℝ) :
    periodicFunMin T f = sInf (f '' Icc 0 T) := rfl

/-- Maximum value of `f : ℝ → ℝ` on `[0, T]`, equal to the global supremum when `f` is continuous
and `T`-periodic with `0 < T`. -/
def periodicFunMax (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (f '' Icc 0 T)

/-- Definitional equality expanding `periodicFunMax T f`. -/
theorem periodicFunMax_def (T : ℝ) (f : ℝ → ℝ) :
    periodicFunMax T f = sSup (f '' Icc 0 T) := rfl

private theorem isCompact_image_Icc (T : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsCompact (f '' Icc 0 T) :=
  isCompact_Icc.image hf

private theorem nonempty_image_Icc {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    (f '' Icc 0 T).Nonempty :=
  ⟨f 0, 0, ⟨le_rfl, hT⟩, rfl⟩

/-- `periodicFunMin T f` is attained at some point of `[0, T]`. -/
theorem exists_eq_periodicFunMin {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T) (hf : Continuous f) :
    ∃ t ∈ Icc 0 T, f t = periodicFunMin T f := by
  have hc := isCompact_image_Icc T hf
  have hne := nonempty_image_Icc hT f
  obtain ⟨t, ht, hmin⟩ := hc.sInf_mem hne
  exact ⟨t, ht, hmin⟩

/-- `periodicFunMax T f` is attained at some point of `[0, T]`. -/
theorem exists_eq_periodicFunMax {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T) (hf : Continuous f) :
    ∃ t ∈ Icc 0 T, f t = periodicFunMax T f := by
  have hc := isCompact_image_Icc T hf
  have hne := nonempty_image_Icc hT f
  obtain ⟨t, ht, hmax⟩ := hc.sSup_mem hne
  exact ⟨t, ht, hmax⟩

/-- Lower bound `periodicFunMin T f ≤ f t` for any `t ∈ [0, T]` under continuity on `ℝ`. -/
theorem periodicFunMin_le_of_mem_Icc {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : periodicFunMin T f ≤ f t :=
  csInf_le (isCompact_image_Icc T hf).bddBelow ⟨t, ht, rfl⟩

/-- Upper bound `f t ≤ periodicFunMax T f` for any `t ∈ [0, T]` under continuity on `ℝ`. -/
theorem le_periodicFunMax_of_mem_Icc {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t ≤ periodicFunMax T f :=
  le_csSup (isCompact_image_Icc T hf).bddAbove ⟨t, ht, rfl⟩

/-- Global lower bound `periodicFunMin T f ≤ f t` for continuous `T`-periodic `f` (`0 < T`). -/
theorem periodicFunMin_le {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : Continuous f)
    (hp : Periodic f T) (t : ℝ) : periodicFunMin T f ≤ f t := by
  obtain ⟨y, hy, hfy⟩ := hp.exists_mem_Ico₀ hT t
  rw [hfy]
  exact periodicFunMin_le_of_mem_Icc hf (Ico_subset_Icc_self hy)

/-- Global upper bound `f t ≤ periodicFunMax T f` for continuous `T`-periodic `f` (`0 < T`). -/
theorem le_periodicFunMax {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : Continuous f)
    (hp : Periodic f T) (t : ℝ) : f t ≤ periodicFunMax T f := by
  obtain ⟨y, hy, hfy⟩ := hp.exists_mem_Ico₀ hT t
  rw [hfy]
  exact le_periodicFunMax_of_mem_Icc hf (Ico_subset_Icc_self hy)

/-- Inequality `periodicFunMin T f ≤ periodicFunMax T f` for `0 ≤ T` and continuous `f`. -/
theorem periodicFunMin_le_periodicFunMax {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T) (hf : Continuous f) :
    periodicFunMin T f ≤ periodicFunMax T f :=
  csInf_le_csSup (nonempty_image_Icc hT f) (isCompact_image_Icc T hf).bddBelow
    (isCompact_image_Icc T hf).bddAbove

/-- Strict positivity of `periodicFunMin T f` holds iff `f` is everywhere positive (`0 < T`). -/
theorem periodicFunMin_pos_iff {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : Continuous f)
    (hp : Periodic f T) : 0 < periodicFunMin T f ↔ ∀ t : ℝ, 0 < f t := by
  refine ⟨fun h t ↦ lt_of_lt_of_le h (periodicFunMin_le hT hf hp t), fun h ↦ ?_⟩
  obtain ⟨t, _, ht⟩ := exists_eq_periodicFunMin hT.le hf
  simpa only [← ht] using h t

/-- Nonnegativity of `periodicFunMin T f` holds iff `f` is everywhere nonnegative (`0 < T`). -/
theorem periodicFunMin_nonneg_iff {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : Continuous f)
    (hp : Periodic f T) : 0 ≤ periodicFunMin T f ↔ ∀ t : ℝ, 0 ≤ f t := by
  refine ⟨fun h t ↦ le_trans h (periodicFunMin_le hT hf hp t), fun h ↦ ?_⟩
  obtain ⟨t, _, ht⟩ := exists_eq_periodicFunMin hT.le hf
  simpa only [← ht] using h t

/-- Period minimum of a constant function on `[0, T]` (`0 ≤ T`). -/
theorem periodicFunMin_const {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    periodicFunMin T (fun _ ↦ a) = a := by
  have heq : (fun _ : ℝ ↦ a) '' Icc 0 T = {a} := by
    ext x
    simp only [mem_image, mem_Icc, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, hT⟩, h.symm⟩⟩
  rw [periodicFunMin_def, heq, csInf_singleton]

/-- Period maximum of a constant function on `[0, T]` (`0 ≤ T`). -/
theorem periodicFunMax_const {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    periodicFunMax T (fun _ ↦ a) = a := by
  have heq : (fun _ : ℝ ↦ a) '' Icc 0 T = {a} := by
    ext x
    simp only [mem_image, mem_Icc, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, hT⟩, h.symm⟩⟩
  rw [periodicFunMax_def, heq, csSup_singleton]

/-- Superadditivity of `periodicFunMin T` for continuous functions when `0 ≤ T`. -/
theorem periodicFunMin_add_ge {T : ℝ} {f g : ℝ → ℝ} (hT : 0 ≤ T) (hf : Continuous f)
    (hg : Continuous g) :
    periodicFunMin T f + periodicFunMin T g ≤ periodicFunMin T (fun t ↦ f t + g t) := by
  obtain ⟨t, ht, hmin⟩ := exists_eq_periodicFunMin hT (f := fun s ↦ f s + g s) (hf.add hg)
  rw [← hmin]
  exact add_le_add (periodicFunMin_le_of_mem_Icc hf ht) (periodicFunMin_le_of_mem_Icc hg ht)

/-- Positive homogeneity of `periodicFunMin T` for `0 ≤ c` and `0 ≤ T`. -/
theorem periodicFunMin_smul {T c : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hf : Continuous f) :
    periodicFunMin T (fun t ↦ c * f t) = c * periodicFunMin T f := by
  obtain ⟨t₁, ht₁, h1⟩ :=
    exists_eq_periodicFunMin hT (f := fun s ↦ c * f s) (continuous_const.mul hf)
  obtain ⟨t₂, ht₂, h2⟩ := exists_eq_periodicFunMin hT hf
  refine le_antisymm ?_ ?_
  · rw [← h2]
    exact h1 ▸ periodicFunMin_le_of_mem_Icc (f := fun s ↦ c * f s) (continuous_const.mul hf) ht₂
  · rw [← h1]
    exact mul_le_mul_of_nonneg_left (periodicFunMin_le_of_mem_Icc hf ht₁) hc

/-- Subadditivity of `periodicFunMax T` for continuous functions when `0 ≤ T`. -/
theorem periodicFunMax_add_le {T : ℝ} {f g : ℝ → ℝ} (hT : 0 ≤ T) (hf : Continuous f)
    (hg : Continuous g) :
    periodicFunMax T (fun t ↦ f t + g t) ≤ periodicFunMax T f + periodicFunMax T g := by
  obtain ⟨t, ht, hmax⟩ := exists_eq_periodicFunMax hT (f := fun s ↦ f s + g s) (hf.add hg)
  rw [← hmax]
  exact add_le_add (le_periodicFunMax_of_mem_Icc hf ht) (le_periodicFunMax_of_mem_Icc hg ht)

/-- Positive homogeneity of `periodicFunMax T` for `0 ≤ c` and `0 ≤ T`. -/
theorem periodicFunMax_smul {T c : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hf : Continuous f) :
    periodicFunMax T (fun t ↦ c * f t) = c * periodicFunMax T f := by
  obtain ⟨t₁, ht₁, h1⟩ :=
    exists_eq_periodicFunMax hT (f := fun s ↦ c * f s) (continuous_const.mul hf)
  obtain ⟨t₂, ht₂, h2⟩ := exists_eq_periodicFunMax hT hf
  refine le_antisymm ?_ ?_
  · rw [← h1]
    exact mul_le_mul_of_nonneg_left (le_periodicFunMax_of_mem_Icc hf ht₁) hc
  · rw [← h2]
    exact h1 ▸ le_periodicFunMax_of_mem_Icc (f := fun s ↦ c * f s) (continuous_const.mul hf) ht₂

end PeriodicHelpers

/-! ### 2. The Periodic `C¹` Banach Space `PeriodicC1` -/

/-- The Banach space `C_T¹(ℝ, E)` of `T`-periodic continuously differentiable bounded functions
`u : ℝ → E`, equipped with the exact norm `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖`. -/
structure PeriodicC1 (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `T`-periodic bounded continuous function. -/
  toFun : ℝ →ᵇ E
  /-- The bounded continuous first derivative. -/
  derivFun : ℝ →ᵇ E
  /-- Pointwise derivative relation `HasDerivAt toFun (derivFun t) t`. -/
  hasDerivAt' : ∀ t : ℝ, HasDerivAt (toFun : ℝ → E) (derivFun t) t
  /-- Periodicity `toFun (t + T) = toFun t`. -/
  periodic' : Periodic (toFun : ℝ → E) T

namespace PeriodicC1

section Basic

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : FunLike (PeriodicC1 T E) ℝ E where
  coe u := u.toFun
  coe_injective u v h := by
    cases u with | mk u u' hu hpu =>
    cases v with | mk v v' hv hpv =>
    have huv : u = v := BoundedContinuousFunction.ext fun t ↦ congrFun h t
    subst huv
    have huv' : u' = v' := BoundedContinuousFunction.ext fun t ↦ (hu t).unique (hv t)
    subst huv'
    rfl

/-- Extensionality for `PeriodicC1 T E` by pointwise equality on `ℝ`. -/
@[ext]
theorem ext {u v : PeriodicC1 T E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

@[simp, grind =]
theorem toFun_apply (u : PeriodicC1 T E) (t : ℝ) : u.toFun t = u t := rfl

theorem coe_toFun (u : PeriodicC1 T E) : (u.toFun : ℝ → E) = u := rfl

theorem toFun_injective : Function.Injective (toFun : PeriodicC1 T E → (ℝ →ᵇ E)) :=
  fun _ _ h ↦ ext fun t ↦ by rw [← toFun_apply, ← toFun_apply, h]

/-- Pointwise derivative `HasDerivAt (u : ℝ → E) (u.derivFun t) t`. -/
theorem hasDerivAt (u : PeriodicC1 T E) (t : ℝ) : HasDerivAt (u : ℝ → E) (u.derivFun t) t :=
  u.hasDerivAt' t

@[simp, grind =]
theorem deriv_eq (u : PeriodicC1 T E) (t : ℝ) : deriv (u : ℝ → E) t = u.derivFun t :=
  (u.hasDerivAt t).deriv

theorem continuous (u : PeriodicC1 T E) : Continuous (u : ℝ → E) := u.toFun.continuous

theorem continuous_derivFun (u : PeriodicC1 T E) : Continuous (u.derivFun : ℝ → E) :=
  u.derivFun.continuous

theorem periodic (u : PeriodicC1 T E) : Periodic u T := u.periodic'

@[simp, grind =]
theorem apply_add_period (u : PeriodicC1 T E) (t : ℝ) : u (t + T) = u t := u.periodic t

@[simp, grind =]
theorem apply_sub_period (u : PeriodicC1 T E) (t : ℝ) : u (t - T) = u t := u.periodic.sub_eq t

/-- The derivative `u.derivFun` is automatically `T`-periodic. -/
theorem periodic_derivFun (u : PeriodicC1 T E) : Periodic u.derivFun T := fun t ↦ by
  rw [← u.deriv_eq (t + T), ← u.deriv_eq t]
  exact u.periodic.deriv t

@[simp, grind =]
theorem derivFun_apply_add_period (u : PeriodicC1 T E) (t : ℝ) :
    u.derivFun (t + T) = u.derivFun t :=
  u.periodic_derivFun t

@[simp, grind =]
theorem derivFun_apply_sub_period (u : PeriodicC1 T E) (t : ℝ) :
    u.derivFun (t - T) = u.derivFun t :=
  u.periodic_derivFun.sub_eq t

/-- Construct an element of `PeriodicC1 T E` (`T ≠ 0`) from a continuous `T`-periodic function `f`,
a continuous derivative candidate `f'`, and `∀ t, HasDerivAt f (f' t) t`. -/
def ofPeriodicDeriv {f f' : ℝ → E} (hf : Continuous f) (hf' : Continuous f') (hp : Periodic f T)
    (hT : T ≠ 0) (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) : PeriodicC1 T E :=
  have hp' : Periodic f' T := fun t ↦ by
    rw [← (hd (t + T)).deriv, ← (hd t).deriv]
    exact hp.deriv t
  { toFun := boundedContOfPeriodic hf hp hT
    derivFun := boundedContOfPeriodic hf' hp' hT
    hasDerivAt' := fun t ↦ hd t
    periodic' := hp }

@[simp, grind =]
theorem ofPeriodicDeriv_apply {f f' : ℝ → E} (hf : Continuous f) (hf' : Continuous f')
    (hp : Periodic f T) (hT : T ≠ 0) (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (t : ℝ) :
    ofPeriodicDeriv hf hf' hp hT hd t = f t := rfl

@[simp, grind =]
theorem derivFun_ofPeriodicDeriv {f f' : ℝ → E} (hf : Continuous f) (hf' : Continuous f')
    (hp : Periodic f T) (hT : T ≠ 0) (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (t : ℝ) :
    (ofPeriodicDeriv hf hf' hp hT hd).derivFun t = f' t := rfl

/-- Construct an element of `PeriodicC1 T E` (`T ≠ 0`) from a `T`-periodic `C¹` function. -/
def ofContDiff {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hp : Periodic f T) (hT : T ≠ 0) :
    PeriodicC1 T E :=
  ofPeriodicDeriv hf.continuous (ContDiff.continuous_deriv hf le_rfl) hp hT
    fun t ↦ (hf.differentiable one_ne_zero t).hasDerivAt

@[simp, grind =]
theorem ofContDiff_apply {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hp : Periodic f T) (hT : T ≠ 0)
    (t : ℝ) : ofContDiff hf hp hT t = f t := rfl

@[simp, grind =]
theorem derivFun_ofContDiff {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hp : Periodic f T) (hT : T ≠ 0)
    (t : ℝ) : (ofContDiff hf hp hT).derivFun t = deriv f t := rfl

end Basic

section BanachSpace

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_toFun (u : PeriodicC1 T E) (t : ℝ) :
    HasDerivAt (u.toFun : ℝ → E) (u.derivFun t) t :=
  u.hasDerivAt t

private lemma periodic_toFun (u : PeriodicC1 T E) (t : ℝ) :
    (u.toFun : ℝ → E) (t + T) = u.toFun t :=
  u.periodic t

omit [NormedSpace ℝ E] in
private theorem bcf_coe_nsmul (n : ℕ) (f : ℝ →ᵇ E) (t : ℝ) : (n • f) t = n • f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, FunLike.coe_add, Pi.add_apply, ih]

omit [NormedSpace ℝ E] in
private theorem bcf_coe_zsmul (n : ℤ) (f : ℝ →ᵇ E) (t : ℝ) : (n • f) t = n • f t := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, bcf_coe_nsmul]
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, FunLike.coe_neg, Pi.neg_apply, bcf_coe_nsmul]

instance : Zero (PeriodicC1 T E) :=
  ⟨⟨0, 0, fun t ↦ by simp, fun _ ↦ rfl⟩⟩

instance : Add (PeriodicC1 T E) :=
  ⟨fun u v ↦ ⟨u.toFun + v.toFun, u.derivFun + v.derivFun,
    fun t ↦ by
      rw [FunLike.coe_add, FunLike.coe_add, Pi.add_apply]
      exact (hasDerivAt_toFun u t).add (hasDerivAt_toFun v t),
    fun t ↦ by
      simp only [FunLike.coe_add, Pi.add_apply, periodic_toFun u t, periodic_toFun v t]⟩⟩

instance : Neg (PeriodicC1 T E) :=
  ⟨fun u ↦ ⟨-u.toFun, -u.derivFun,
    fun t ↦ by
      rw [FunLike.coe_neg, FunLike.coe_neg, Pi.neg_apply]
      exact (hasDerivAt_toFun u t).neg,
    fun t ↦ by
      simp only [FunLike.coe_neg, Pi.neg_apply, periodic_toFun u t]⟩⟩

instance : Sub (PeriodicC1 T E) :=
  ⟨fun u v ↦ ⟨u.toFun - v.toFun, u.derivFun - v.derivFun,
    fun t ↦ by
      rw [FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply]
      exact (hasDerivAt_toFun u t).sub (hasDerivAt_toFun v t),
    fun t ↦ by
      simp only [FunLike.coe_sub, Pi.sub_apply, periodic_toFun u t, periodic_toFun v t]⟩⟩

instance : SMul ℝ (PeriodicC1 T E) :=
  ⟨fun c u ↦ ⟨c • u.toFun, c • u.derivFun,
    fun t ↦ by
      rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply]
      exact (hasDerivAt_toFun u t).const_smul c,
    fun t ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, periodic_toFun u t]⟩⟩

instance : SMul ℕ (PeriodicC1 T E) :=
  ⟨fun n u ↦ ⟨n • u.toFun, n • u.derivFun,
    fun t ↦ by
      have h1 : (⇑(n • u.toFun) : ℝ → E) = fun s ↦ (n : ℝ) • u.toFun s :=
        funext fun s ↦ by rw [bcf_coe_nsmul, Nat.cast_smul_eq_nsmul]
      have h2 : (n • u.derivFun) t = (n : ℝ) • u.derivFun t := by
        rw [bcf_coe_nsmul, Nat.cast_smul_eq_nsmul]
      rw [h1, h2]
      exact (hasDerivAt_toFun u t).const_smul (n : ℝ),
    fun t ↦ by simp only [bcf_coe_nsmul, periodic_toFun u t]⟩⟩

instance : SMul ℤ (PeriodicC1 T E) :=
  ⟨fun n u ↦ ⟨n • u.toFun, n • u.derivFun,
    fun t ↦ by
      have h1 : (⇑(n • u.toFun) : ℝ → E) = fun s ↦ (n : ℝ) • u.toFun s :=
        funext fun s ↦ by rw [bcf_coe_zsmul, Int.cast_smul_eq_zsmul]
      have h2 : (n • u.derivFun) t = (n : ℝ) • u.derivFun t := by
        rw [bcf_coe_zsmul, Int.cast_smul_eq_zsmul]
      rw [h1, h2]
      exact (hasDerivAt_toFun u t).const_smul (n : ℝ),
    fun t ↦ by simp only [bcf_coe_zsmul, periodic_toFun u t]⟩⟩

instance instAddCommGroup : AddCommGroup (PeriodicC1 T E) :=
  Function.Injective.addCommGroup toFun toFun_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Exact sum norm `‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖` on `PeriodicC1 T E`. -/
instance instNorm : Norm (PeriodicC1 T E) := ⟨fun u ↦ ‖u.toFun‖ + ‖u.derivFun‖⟩

/-- Definitional equality expanding the `C¹` periodic norm as `‖u.toFun‖ + ‖u.derivFun‖`. -/
theorem norm_def (u : PeriodicC1 T E) : ‖u‖ = ‖u.toFun‖ + ‖u.derivFun‖ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC1 T E) where
  toAddCommGroup := instAddCommGroup
  toNorm := instNorm
  dist u v := ‖u - v‖
  dist_self u := by
    change ‖u.toFun - u.toFun‖ + ‖u.derivFun - u.derivFun‖ = 0
    simp
  dist_comm u v := by
    change ‖u.toFun - v.toFun‖ + ‖u.derivFun - v.derivFun‖ =
      ‖v.toFun - u.toFun‖ + ‖v.derivFun - u.derivFun‖
    rw [norm_sub_rev u.toFun v.toFun, norm_sub_rev u.derivFun v.derivFun]
  dist_triangle u v w := by
    change ‖u.toFun - w.toFun‖ + ‖u.derivFun - w.derivFun‖ ≤
      (‖u.toFun - v.toFun‖ + ‖u.derivFun - v.derivFun‖) +
        (‖v.toFun - w.toFun‖ + ‖v.derivFun - w.derivFun‖)
    linarith [norm_sub_le_norm_sub_add_norm_sub u.toFun v.toFun w.toFun,
      norm_sub_le_norm_sub_add_norm_sub u.derivFun v.derivFun w.derivFun]
  eq_of_dist_eq_zero {u v} h := by
    change ‖u.toFun - v.toFun‖ + ‖u.derivFun - v.derivFun‖ = 0 at h
    have ht : ‖(u - v).toFun‖ = 0 := le_antisymm
      (by change ‖u.toFun - v.toFun‖ ≤ 0; linarith [norm_nonneg (u.derivFun - v.derivFun)])
      (norm_nonneg _)
    exact sub_eq_zero.mp (toFun_injective (norm_eq_zero.mp ht))
  dist_eq u v := by
    change ‖u.toFun - v.toFun‖ + ‖u.derivFun - v.derivFun‖ =
      ‖(-u + v).toFun‖ + ‖(-u + v).derivFun‖
    have ht : (-u + v).toFun = v.toFun - u.toFun := by
      change -u.toFun + v.toFun = v.toFun - u.toFun
      rw [sub_eq_add_neg, add_comm]
    have hd : (-u + v).derivFun = v.derivFun - u.derivFun := by
      change -u.derivFun + v.derivFun = v.derivFun - u.derivFun
      rw [sub_eq_add_neg, add_comm]
    rw [ht, hd, norm_sub_rev u.toFun v.toFun, norm_sub_rev u.derivFun v.derivFun]

instance instModule : Module ℝ (PeriodicC1 T E) :=
  Function.Injective.module ℝ
    ({ toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      PeriodicC1 T E →+ (ℝ →ᵇ E))
    toFun_injective fun _ _ ↦ rfl

instance instNormedSpace : NormedSpace ℝ (PeriodicC1 T E) where
  toModule := instModule
  norm_smul_le c u := by
    change ‖c • u.toFun‖ + ‖c • u.derivFun‖ ≤ ‖c‖ * (‖u.toFun‖ + ‖u.derivFun‖)
    rw [norm_smul, norm_smul, mul_add]

section AlgSimp

variable (u v : PeriodicC1 T E) (c t : ℝ) (n : ℕ) (m : ℤ)

@[simp] theorem toFun_zero : (0 : PeriodicC1 T E).toFun = 0 := rfl

@[simp] theorem toFun_add : (u + v).toFun = u.toFun + v.toFun := rfl

@[simp] theorem toFun_neg : (-u).toFun = -u.toFun := rfl

@[simp] theorem toFun_sub : (u - v).toFun = u.toFun - v.toFun := rfl

@[simp] theorem toFun_smul : (c • u).toFun = c • u.toFun := rfl

@[simp] theorem toFun_nsmul : (n • u).toFun = n • u.toFun := rfl

@[simp] theorem toFun_zsmul : (m • u).toFun = m • u.toFun := rfl

@[simp] theorem derivFun_zero : (0 : PeriodicC1 T E).derivFun = 0 := rfl

@[simp] theorem derivFun_add : (u + v).derivFun = u.derivFun + v.derivFun := rfl

@[simp] theorem derivFun_neg : (-u).derivFun = -u.derivFun := rfl

@[simp] theorem derivFun_sub : (u - v).derivFun = u.derivFun - v.derivFun := rfl

@[simp] theorem derivFun_smul : (c • u).derivFun = c • u.derivFun := rfl

@[simp, grind =] theorem zero_apply : (0 : PeriodicC1 T E) t = 0 := rfl

@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := rfl

@[simp, grind =] theorem neg_apply : (-u) t = -u t := rfl

@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := rfl

@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := rfl

end AlgSimp

/-- `‖u.toFun‖ ≤ ‖u‖` in `PeriodicC1 T E`. -/
theorem norm_toFun_le (u : PeriodicC1 T E) : ‖u.toFun‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- `‖u.derivFun‖ ≤ ‖u‖` in `PeriodicC1 T E`. -/
theorem norm_derivFun_le (u : PeriodicC1 T E) : ‖u.derivFun‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- Pointwise value bound `‖u t‖ ≤ ‖u‖` in `PeriodicC1 T E`. -/
theorem norm_apply_le (u : PeriodicC1 T E) (t : ℝ) : ‖u t‖ ≤ ‖u‖ :=
  (u.toFun.norm_coe_le_norm t).trans u.norm_toFun_le

/-- Pointwise derivative bound `‖u.derivFun t‖ ≤ ‖u‖` in `PeriodicC1 T E`. -/
theorem norm_derivFun_apply_le (u : PeriodicC1 T E) (t : ℝ) : ‖u.derivFun t‖ ≤ ‖u‖ :=
  (u.derivFun.norm_coe_le_norm t).trans u.norm_derivFun_le

/-- `PeriodicC1 T E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicC1 T E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hlip₀ : LipschitzWith 1 (toFun : PeriodicC1 T E → (ℝ →ᵇ E)) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, toFun_sub]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hlip₁ : LipschitzWith 1 (derivFun : PeriodicC1 T E → (ℝ →ᵇ E)) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, derivFun_sub]
        exact le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hlip₀.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hlip₁.uniformContinuous.comp_cauchySeq hu)
    have hf_unif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf
    have hg_unif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
    have hper : Periodic (f : ℝ → E) T := fun t ↦ tendsto_nhds_unique
      (hf_unif.tendsto_at (t + T))
      ((hf_unif.tendsto_at t).congr fun n ↦ ((u n).apply_add_period t).symm)
    have hder : ∀ t : ℝ, HasDerivAt (f : ℝ → E) (g t) t :=
      hasDerivAt_of_tendstoUniformly hg_unif
        (Eventually.of_forall fun n x ↦ (u n).hasDerivAt x) (fun x ↦ hf_unif.tendsto_at x)
    let v : PeriodicC1 T E := ⟨f, g, hder, hper⟩
    refine ⟨v, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hsum : Tendsto (fun n ↦ ‖(u n).toFun - f‖ + ‖(u n).derivFun - g‖) atTop (𝓝 (0 + 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hf).add (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    rw [add_zero] at hsum
    simpa only [v, norm_def, toFun_sub, derivFun_sub] using hsum

/-- Canonical continuous linear map forgetting the derivative: `PeriodicC1 T E →L[ℝ] (ℝ →ᵇ E)`. -/
def toFunCLM : PeriodicC1 T E →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := toFun, map_add' := toFun_add, map_smul' := fun c u ↦ toFun_smul u c }
    1 fun u ↦ by rw [one_mul]; exact u.norm_toFun_le

@[simp]
theorem toFunCLM_apply (u : PeriodicC1 T E) : toFunCLM u = u.toFun := rfl

theorem norm_toFunCLM_le_one : ‖toFunCLM (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous differentiation operator `PeriodicC1 T E →L[ℝ] (ℝ →ᵇ E)`. -/
def derivCLM : PeriodicC1 T E →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := derivFun, map_add' := derivFun_add, map_smul' := fun c u ↦ derivFun_smul u c }
    1 fun u ↦ by rw [one_mul]; exact u.norm_derivFun_le

@[simp]
theorem derivCLM_apply (u : PeriodicC1 T E) : derivCLM u = u.derivFun := rfl

theorem norm_derivCLM_le_one : ‖derivCLM (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise evaluation `u ↦ u t` as a continuous `ℝ`-linear map `PeriodicC1 T E →L[ℝ] E`. -/
def evalCLM (t : ℝ) : PeriodicC1 T E →L[ℝ] E :=
  (BoundedContinuousFunction.evalCLM ℝ t).comp toFunCLM

@[simp, grind =]
theorem evalCLM_apply (t : ℝ) (u : PeriodicC1 T E) : evalCLM t u = u t := rfl

theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, evalCLM_apply]; exact u.norm_apply_le t

/-- Pointwise derivative evaluation `u ↦ u.derivFun t` as a continuous `ℝ`-linear map. -/
def derivEvalCLM (t : ℝ) : PeriodicC1 T E →L[ℝ] E :=
  (BoundedContinuousFunction.evalCLM ℝ t).comp derivCLM

@[simp, grind =]
theorem derivEvalCLM_apply (t : ℝ) (u : PeriodicC1 T E) : derivEvalCLM t u = u.derivFun t := rfl

theorem norm_derivEvalCLM_le_one (t : ℝ) : ‖derivEvalCLM (T := T) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, derivEvalCLM_apply]; exact u.norm_derivFun_apply_le t

/-- Constant function as an element of `PeriodicC1 T E`. -/
def const (a : E) : PeriodicC1 T E :=
  { toFun := BoundedContinuousFunction.const ℝ a
    derivFun := 0
    hasDerivAt' := fun t ↦ by simpa using hasDerivAt_const t a
    periodic' := fun _ ↦ rfl }

@[simp, grind =]
theorem const_apply (a : E) (t : ℝ) : const (T := T) a t = a := rfl

@[simp]
theorem toFun_const (a : E) : (const (T := T) a).toFun = BoundedContinuousFunction.const ℝ a := rfl

@[simp]
theorem derivFun_const (a : E) : (const (T := T) a).derivFun = 0 := rfl

@[simp]
theorem norm_const (a : E) : ‖const (T := T) a‖ = ‖a‖ := by
  rw [norm_def, toFun_const, derivFun_const, norm_zero, add_zero,
    BoundedContinuousFunction.norm_const_eq]

/-- Constant-function embedding `E →L[ℝ] PeriodicC1 T E`. -/
def constL : E →L[ℝ] PeriodicC1 T E :=
  LinearMap.mkContinuous
    { toFun := const, map_add' := fun _ _ ↦ ext fun _ ↦ rfl,
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun a ↦ by simp

@[simp]
theorem constL_apply (a : E) : constL (T := T) a = const a := rfl

@[simp]
theorem norm_constL [Nontrivial E] : ‖constL (T := T) (E := E)‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hle := (constL (T := T) (E := E)).le_opNorm a
  simpa only [constL_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr ha)] using hle

/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F` on `PeriodicC1`. -/
def compLeftL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    PeriodicC1 T E →L[ℝ] PeriodicC1 T F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toFun := u.toFun.comp L L.lipschitzWith
          derivFun := u.derivFun.comp L L.lipschitzWith
          hasDerivAt' := fun t ↦ HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt (u.hasDerivAt t)
          periodic' := fun t ↦ by
            change L (u (t + T)) = L (u t)
            rw [u.apply_add_period t] }
      map_add' := fun u v ↦ ext fun t ↦ by
        change L ((u.toFun + v.toFun) t) = L (u t) + L (v t)
        rw [FunLike.coe_add, Pi.add_apply, map_add]
        rfl
      map_smul' := fun c u ↦ ext fun t ↦ by
        change L ((c • u.toFun) t) = c • L (u t)
        rw [FunLike.coe_smul, Pi.smul_apply, map_smul]
        rfl }
    ‖L‖ fun u ↦ by
      change ‖u.toFun.comp L L.lipschitzWith‖ + ‖u.derivFun.comp L L.lipschitzWith‖ ≤ ‖L‖ * ‖u‖
      rw [norm_def u, mul_add]
      refine add_le_add ?_ ?_
      · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦
          (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u.toFun.norm_coe_le_norm t)
            (norm_nonneg L))
      · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦
          (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u.derivFun.norm_coe_le_norm t)
            (norm_nonneg L))

@[simp, grind =]
theorem compLeftL_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (u : PeriodicC1 T E) (t : ℝ) : compLeftL L u t = L (u t) := rfl

@[simp, grind =]
theorem derivFun_compLeftL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (u : PeriodicC1 T E) (t : ℝ) : (compLeftL L u).derivFun t = L (u.derivFun t) := rfl

/-- Phase shift operator `(phaseShiftL θ u)(t) = u (t - θ)` as a linear isometry on `PeriodicC1`. -/
def phaseShiftL (θ : ℝ) : PeriodicC1 T E →L[ℝ] PeriodicC1 T E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toFun := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ u.toFun (t - θ))
            (u.toFun.continuous.comp (continuous_id.sub continuous_const)) ‖u.toFun‖ fun t ↦
              u.toFun.norm_coe_le_norm (t - θ)
          derivFun := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ u.derivFun (t - θ))
            (u.derivFun.continuous.comp (continuous_id.sub continuous_const)) ‖u.derivFun‖ fun t ↦
              u.derivFun.norm_coe_le_norm (t - θ)
          hasDerivAt' := fun t ↦ by
            have h := (u.hasDerivAt (t - θ)).scomp t ((hasDerivAt_id t).sub_const θ)
            simpa [Function.comp_def, one_smul] using h
          periodic' := fun t ↦ by change u (t + T - θ) = u (t - θ); rw [add_sub_right_comm]; simp }
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul, norm_def, norm_def]
      refine add_le_add ?_ ?_
      · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦
          u.toFun.norm_coe_le_norm (t - θ)
      · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦
          u.derivFun.norm_coe_le_norm (t - θ)

@[simp, grind =]
theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicC1 T E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) := rfl

@[simp, grind =]
theorem derivFun_phaseShiftL (θ : ℝ) (u : PeriodicC1 T E) (t : ℝ) :
    (phaseShiftL θ u).derivFun t = u.derivFun (t - θ) := rfl

@[simp]
theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicC1 T E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by
  ext t; simp [sub_sub]

@[simp]
theorem phaseShiftL_zero :
    phaseShiftL (T := T) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  ext u t; simp

@[simp]
theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicC1 T E) : ‖phaseShiftL θ u‖ = ‖u‖ := by
  have hnorm : ∀ φ : ℝ, ‖phaseShiftL (T := T) (E := E) φ‖ ≤ 1 := fun φ ↦
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hle : ∀ (φ : ℝ) (v : PeriodicC1 T E), ‖phaseShiftL φ v‖ ≤ ‖v‖ := fun φ v ↦
    ((phaseShiftL φ).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) (hnorm φ))
  refine le_antisymm (hle θ u) ?_
  calc ‖u‖ = ‖phaseShiftL (-θ) (phaseShiftL θ u)‖ := by
        rw [phaseShiftL_phaseShiftL, neg_add_cancel, phaseShiftL_zero]; rfl
    _ ≤ ‖phaseShiftL θ u‖ := hle (-θ) _

/-- `PeriodicC1 T E` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicC1 T E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩

end BanachSpace

/-! ### 3. Periodic Arzelà–Ascoli Compactness in `PeriodicC1 T E` -/

section ArzelaAscoli

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private lemma periodicC1_has_subseq_of_bounds_of_equicontinuousDeriv (hT : 0 < T)
    (M₀ M₁ : ℝ) (hM₁ : 0 ≤ M₁) {u : ℕ → PeriodicC1 T E}
    (hu0 : ∀ n, ‖(u n).toFun‖ ≤ M₀) (hu1 : ∀ n, ‖(u n).derivFun‖ ≤ M₁)
    (hequi : Equicontinuous fun n ↦ ((u n).derivFun : ℝ → E)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : PeriodicC1 T E, Tendsto (u ∘ φ) atTop (𝓝 v) := by
  let M₁' : ℝ≥0 := ⟨M₁, hM₁⟩
  have hM₁' : (M₁' : ℝ) = M₁ := rfl
  have hLip : ∀ n, LipschitzWith M₁' ((u n) : ℝ → E) := fun n ↦
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (u n).hasDerivAt t |>.differentiableAt)
      fun t ↦ NNReal.coe_le_coe.mp <| by
        rw [coe_nnNorm, hM₁', (u n).deriv_eq t]
        exact ((u n).derivFun.norm_coe_le_norm t).trans (hu1 n)
  let F : ℕ → C(Icc (0 : ℝ) T, E × E) := fun n ↦
    ⟨fun t ↦ (u n t, (u n).derivFun t),
      ((u n).continuous.prodMk (u n).continuous_derivFun).comp continuous_subtypeVal⟩
  have h0 : Equicontinuous fun n (s : Icc (0 : ℝ) T) ↦ u n s :=
    (LipschitzWith.uniformEquicontinuous (fun n (s : Icc (0 : ℝ) T) ↦ u n s) M₁' fun n ↦ by
      rw [← mul_one M₁']
      exact (hLip n).comp (LipschitzWith.subtypeVal (Icc (0 : ℝ) T))) |>.equicontinuous
  have hFeq : Equicontinuous fun n ↦ ⇑(F n) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.equicontinuousAt_iff.mp (h0 t) ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.equicontinuousAt_iff.mp (hequi ↑t) ε hε
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy n ↦ ?_⟩
    exact max_lt (h₀ y (hy.trans_le (min_le_left _ _)) n)
      (h₁ ↑y (hy.trans_le (min_le_right _ _)) n)
  have hFpt : ∀ t : Icc (0 : ℝ) T, ∃ Q : Set (E × E), IsCompact Q ∧ ∀ n, F n t ∈ Q := by
    intro t
    refine ⟨closedBall (0 : E) M₀ ×ˢ closedBall (0 : E) M₁,
      (isCompact_closedBall 0 M₀).prod (isCompact_closedBall 0 M₁), fun n ↦ ⟨?_, ?_⟩⟩
    · exact mem_closedBall_zero_iff.mpr (((u n).toFun.norm_coe_le_norm t).trans (hu0 n))
    · exact mem_closedBall_zero_iff.mpr (((u n).derivFun.norm_coe_le_norm t).trans (hu1 n))
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hFeq hFpt).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hcauchyF : CauchySeq (F ∘ φ) := hlim.cauchySeq
  have hcauchyU : CauchySeq (u ∘ φ) := by
    rw [Metric.cauchySeq_iff] at hcauchyF ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchyF (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hFij : dist (F (φ i)) (F (φ j)) < ε / 3 := hN i hi j hj
    have hFij_pt : ∀ y : Icc (0 : ℝ) T, dist (F (φ i) y) (F (φ j) y) < ε / 3 := fun y ↦
      (ContinuousMap.dist_apply_le_dist y).trans_lt hFij
    have hval0 : ∀ t : ℝ, ‖(u (φ i) - u (φ j)).toFun t‖ ≤ ε / 3 := fun t ↦ by
      obtain ⟨y, hy, hyeq⟩ := (u (φ i) - u (φ j)).periodic.exists_mem_Ico₀ hT t
      change ‖(u (φ i) - u (φ j)) t‖ ≤ ε / 3
      rw [show (u (φ i) - u (φ j)) t = (u (φ i) - u (φ j)) y from hyeq]
      change ‖u (φ i) y - u (φ j) y‖ ≤ ε / 3
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans (hFij_pt ⟨y, Ico_subset_Icc_self hy⟩).le
    have hval1 : ∀ t : ℝ, ‖(u (φ i) - u (φ j)).derivFun t‖ ≤ ε / 3 := fun t ↦ by
      obtain ⟨y, hy, hyeq⟩ := (u (φ i) - u (φ j)).periodic_derivFun.exists_mem_Ico₀ hT t
      rw [show (u (φ i) - u (φ j)).derivFun t = (u (φ i) - u (φ j)).derivFun y from hyeq]
      change ‖(u (φ i)).derivFun y - (u (φ j)).derivFun y‖ ≤ ε / 3
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans (hFij_pt ⟨y, Ico_subset_Icc_self hy⟩).le
    have hbd0 : ‖(u (φ i) - u (φ j)).toFun‖ ≤ ε / 3 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr hval0
    have hbd1 : ‖(u (φ i) - u (φ j)).derivFun‖ ≤ ε / 3 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr hval1
    change dist (u (φ i)) (u (φ j)) < ε
    rw [dist_eq_norm, norm_def]
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchyU
  exact ⟨φ, hφ, v, hv⟩

/-- **Periodic Arzelà–Ascoli compactness in `PeriodicC1 T E`.** Any bounded subset
`S : Set (PeriodicC1 T E)` (`0 < T`, `[ProperSpace E]`) whose derivatives `u.derivFun` form an
equicontinuous family has compact closure in `PeriodicC1 T E`. -/
theorem isCompact_closure_of_isBounded_of_equicontinuousDeriv (hT : 0 < T)
    {S : Set (PeriodicC1 T E)} (hbdd : Bornology.IsBounded S)
    (hequi : Equicontinuous fun u : S ↦ (u.val.derivFun : ℝ → E)) :
    IsCompact (closure S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
  have hM0 : 0 ≤ M := (norm_nonneg u₀).trans (by simpa [mem_closedBall_zero_iff] using hM hu₀)
  have hseq : IsSeqCompact (closure S) := by
    intro v hv
    have hex : ∀ n : ℕ, ∃ w : S, dist w.val (v n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨w, hwS, hwv⟩ := Metric.mem_closure_iff.mp (hv n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨w, hwS⟩, by simpa [dist_comm] using hwv⟩
    choose w hwdist using hex
    obtain ⟨φ, hφ, l, hl⟩ := periodicC1_has_subseq_of_bounds_of_equicontinuousDeriv hT M M hM0
      (fun n ↦ (w n).val.norm_toFun_le.trans
        (by simpa [mem_closedBall_zero_iff] using hM (w n).property))
      (fun n ↦ (w n).val.norm_derivFun_le.trans
        (by simpa [mem_closedBall_zero_iff] using hM (w n).property))
      (hequi.comp fun n ↦ w n)
    have hlmem : l ∈ closure S :=
      isClosed_closure.mem_of_tendsto hl
        (Eventually.of_forall fun n ↦ subset_closure (w (φ n)).property)
    have hdist0 : Tendsto (fun n ↦ dist (w (φ n)).val (v (φ n))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hwdist (φ n)).le) ?_
      have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact htend.comp hφ.tendsto_atTop
    have hvlim : Tendsto (v ∘ φ) atTop (𝓝 l) := by
      rw [tendsto_iff_dist_tendsto_zero] at hl ⊢
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hdist0.add hl)
      simpa [Function.comp_def] using dist_triangle_left (v (φ n)) l (w (φ n)).val
    exact ⟨l, hlmem, φ, hφ, hvlim⟩
  exact hseq.isCompact

/-- Periodic Arzelà–Ascoli compactness when `u.derivFun` is uniformly `L`-Lipschitz on `S`. -/
theorem isCompact_closure_of_isBounded_of_lipschitzDeriv (hT : 0 < T) {S : Set (PeriodicC1 T E)}
    (hbdd : Bornology.IsBounded S) {L : ℝ≥0}
    (hL : ∀ u ∈ S, LipschitzWith L (u.derivFun : ℝ → E)) :
    IsCompact (closure S) :=
  isCompact_closure_of_isBounded_of_equicontinuousDeriv hT hbdd
    ((LipschitzWith.uniformEquicontinuous (fun u : S ↦ (u.val.derivFun : ℝ → E)) L
      fun u ↦ hL u.val u.property).equicontinuous)

end ArzelaAscoli

/-! ### 4. Scalar Extrema on `PeriodicC1 T ℝ` -/

section ScalarExtrema

variable {T : ℝ}

/-- Period minimum `min_{[0, T]} u` of a scalar `T`-periodic `C¹` function `u`. -/
def periodicMin (u : PeriodicC1 T ℝ) : ℝ :=
  periodicFunMin T u

/-- Definitional equality expanding `u.periodicMin`. -/
theorem periodicMin_def (u : PeriodicC1 T ℝ) : u.periodicMin = periodicFunMin T u := rfl

/-- Period maximum `max_{[0, T]} u` of a scalar `T`-periodic `C¹` function `u`. -/
def periodicMax (u : PeriodicC1 T ℝ) : ℝ :=
  periodicFunMax T u

/-- Definitional equality expanding `u.periodicMax`. -/
theorem periodicMax_def (u : PeriodicC1 T ℝ) : u.periodicMax = periodicFunMax T u := rfl

theorem exists_eq_periodicMin (hT : 0 ≤ T) (u : PeriodicC1 T ℝ) :
    ∃ t ∈ Icc 0 T, u t = u.periodicMin :=
  exists_eq_periodicFunMin hT u.continuous

theorem exists_eq_periodicMax (hT : 0 ≤ T) (u : PeriodicC1 T ℝ) :
    ∃ t ∈ Icc 0 T, u t = u.periodicMax :=
  exists_eq_periodicFunMax hT u.continuous

theorem periodicMin_le (hT : 0 < T) (u : PeriodicC1 T ℝ) (t : ℝ) : u.periodicMin ≤ u t :=
  periodicFunMin_le hT u.continuous u.periodic t

theorem le_periodicMax (hT : 0 < T) (u : PeriodicC1 T ℝ) (t : ℝ) : u t ≤ u.periodicMax :=
  le_periodicFunMax hT u.continuous u.periodic t

theorem periodicMin_le_periodicMax (hT : 0 ≤ T) (u : PeriodicC1 T ℝ) :
    u.periodicMin ≤ u.periodicMax :=
  periodicFunMin_le_periodicFunMax hT u.continuous

theorem periodicMin_const (hT : 0 ≤ T) (a : ℝ) : (const (T := T) a).periodicMin = a :=
  periodicFunMin_const hT a

theorem periodicMin_zero (hT : 0 ≤ T) : (0 : PeriodicC1 T ℝ).periodicMin = 0 := by
  have h0 : (0 : PeriodicC1 T ℝ) = const 0 := ext fun _ ↦ rfl
  rw [h0, periodicMin_const hT 0]

theorem periodicMax_const (hT : 0 ≤ T) (a : ℝ) : (const (T := T) a).periodicMax = a :=
  periodicFunMax_const hT a

theorem periodicMin_pos_iff (hT : 0 < T) (u : PeriodicC1 T ℝ) :
    0 < u.periodicMin ↔ ∀ t : ℝ, 0 < u t :=
  periodicFunMin_pos_iff hT u.continuous u.periodic

theorem periodicMin_add_ge (hT : 0 ≤ T) (u v : PeriodicC1 T ℝ) :
    u.periodicMin + v.periodicMin ≤ (u + v).periodicMin :=
  periodicFunMin_add_ge hT u.continuous v.continuous

theorem periodicMin_smul (hT : 0 ≤ T) {c : ℝ} (hc : 0 ≤ c) (u : PeriodicC1 T ℝ) :
    (c • u).periodicMin = c * u.periodicMin :=
  periodicFunMin_smul hT hc u.continuous

theorem periodicMax_add_le (hT : 0 ≤ T) (u v : PeriodicC1 T ℝ) :
    (u + v).periodicMax ≤ u.periodicMax + v.periodicMax :=
  periodicFunMax_add_le hT u.continuous v.continuous

theorem periodicMax_smul (hT : 0 ≤ T) {c : ℝ} (hc : 0 ≤ c) (u : PeriodicC1 T ℝ) :
    (c • u).periodicMax = c * u.periodicMax :=
  periodicFunMax_smul hT hc u.continuous

theorem periodicMin_le_norm (hT : 0 < T) (u : PeriodicC1 T ℝ) : u.periodicMin ≤ ‖u‖ :=
  (u.periodicMin_le hT 0).trans ((le_abs_self (u 0)).trans (u.norm_apply_le 0))

/-- `u ↦ u.periodicMin` is `1`-Lipschitz on `PeriodicC1 T ℝ` for `0 < T`. -/
theorem lipschitzWith_periodicMin (hT : 0 < T) :
    LipschitzWith 1 (periodicMin (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff, dist_eq_norm]
  have hle : ∀ x y : PeriodicC1 T ℝ, x.periodicMin - y.periodicMin ≤ ‖x - y‖ := fun x y ↦ by
    obtain ⟨t, _, ht⟩ := y.exists_eq_periodicMin hT.le
    have hxt := x.periodicMin_le hT t
    have hxy : x t - y t ≤ ‖x - y‖ := (le_abs_self _).trans <| by
      rw [← PeriodicC1.sub_apply, ← Real.norm_eq_abs]
      exact (x - y).norm_apply_le t
    linarith
  exact ⟨hle u v, by rw [norm_sub_rev]; exact hle v u⟩

/-- `u ↦ u.periodicMin` is continuous on `PeriodicC1 T ℝ` for `0 < T`. -/
theorem continuous_periodicMin (hT : 0 < T) : Continuous (periodicMin (T := T)) :=
  (lipschitzWith_periodicMin hT).continuous

/-- `u ↦ u.periodicMax` is `1`-Lipschitz on `PeriodicC1 T ℝ` for `0 < T`. -/
theorem lipschitzWith_periodicMax (hT : 0 < T) :
    LipschitzWith 1 (periodicMax (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff, dist_eq_norm]
  have hle : ∀ x y : PeriodicC1 T ℝ, x.periodicMax - y.periodicMax ≤ ‖x - y‖ := fun x y ↦ by
    obtain ⟨t, _, ht⟩ := x.exists_eq_periodicMax hT.le
    have hyt := y.le_periodicMax hT t
    have hxy : x t - y t ≤ ‖x - y‖ := (le_abs_self _).trans <| by
      rw [← PeriodicC1.sub_apply, ← Real.norm_eq_abs]
      exact (x - y).norm_apply_le t
    linarith
  exact ⟨hle u v, by rw [norm_sub_rev]; exact hle v u⟩

/-- `u ↦ u.periodicMax` is continuous on `PeriodicC1 T ℝ` for `0 < T`. -/
theorem continuous_periodicMax (hT : 0 < T) : Continuous (periodicMax (T := T)) :=
  (lipschitzWith_periodicMax hT).continuous

end ScalarExtrema

end PeriodicC1

/-! ### 5. Positive Periodic Cones `posPeriodicCone T σ δ` -/

section PositivePeriodicCone

/-- Positive periodic cone `{u ∈ PeriodicC1 T ℝ | σ ‖u‖ ≤ min_{[0, T]} u ∧ ∀ t, |u'(t)| ≤ δ u(t)}`
in `PeriodicC1 T ℝ`. -/
def posPeriodicCone (T σ δ : ℝ) : Set (PeriodicC1 T ℝ) :=
  {u : PeriodicC1 T ℝ | σ * ‖u‖ ≤ u.periodicMin ∧ ∀ t : ℝ, |u.derivFun t| ≤ δ * u t}

/-- Definitional equality expanding `posPeriodicCone T σ δ`. -/
theorem posPeriodicCone_def (T σ δ : ℝ) :
    posPeriodicCone T σ δ =
      {u : PeriodicC1 T ℝ | σ * ‖u‖ ≤ u.periodicMin ∧ ∀ t : ℝ, |u.derivFun t| ≤ δ * u t} := rfl

/-- Membership characterization for `posPeriodicCone T σ δ`. -/
@[simp, grind =]
theorem mem_posPeriodicCone_iff {T σ δ : ℝ} {u : PeriodicC1 T ℝ} :
    u ∈ posPeriodicCone T σ δ ↔ σ * ‖u‖ ≤ u.periodicMin ∧ ∀ t : ℝ, |u.derivFun t| ≤ δ * u t :=
  Iff.rfl

/-- Characterization of `posPeriodicCone T σ δ` using derivative bounds restricted to `[0, T]` when
`0 < T`. -/
theorem mem_posPeriodicCone_iff_Icc {T σ δ : ℝ} (hT : 0 < T) {u : PeriodicC1 T ℝ} :
    u ∈ posPeriodicCone T σ δ ↔
      σ * ‖u‖ ≤ u.periodicMin ∧ ∀ t ∈ Icc 0 T, |u.derivFun t| ≤ δ * u t := by
  refine and_congr_right fun _ ↦ ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  obtain ⟨n, hn, _⟩ := existsUnique_zsmul_near_of_pos' hT t
  rw [← u.periodic.sub_zsmul_eq n, ← u.periodic_derivFun.sub_zsmul_eq n]
  exact h (t - n • T) (Ico_subset_Icc_self hn)

/-- Lower bound `σ * ‖u‖ ≤ u t` for every `u ∈ posPeriodicCone T σ δ` (`0 < T`). -/
theorem sigma_mul_norm_le_apply_of_mem_posPeriodicCone {T σ δ : ℝ} (hT : 0 < T)
    {u : PeriodicC1 T ℝ} (hu : u ∈ posPeriodicCone T σ δ) (t : ℝ) : σ * ‖u‖ ≤ u t :=
  hu.1.trans (u.periodicMin_le hT t)

/-- Strict positivity `0 < u t` for every nonzero `u ∈ posPeriodicCone T σ δ` (`0 < T`, `0 < σ`). -/
theorem pos_of_mem_posPeriodicCone_of_ne_zero {T σ δ : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {u : PeriodicC1 T ℝ} (hu : u ∈ posPeriodicCone T σ δ) (hne : u ≠ 0) (t : ℝ) : 0 < u t :=
  lt_of_lt_of_le (mul_pos hσ (norm_pos_iff.mpr hne))
    (sigma_mul_norm_le_apply_of_mem_posPeriodicCone hT hu t)

/-- `posPeriodicCone T σ δ` is a proper closed convex cone in `PeriodicC1 T ℝ` for `0 < T` and
`0 < σ`. -/
theorem isProperConvexCone_posPeriodicCone {T σ δ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    IsProperConvexCone (posPeriodicCone T σ δ) := by
  rw [isProperConvexCone_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hset : posPeriodicCone T σ δ =
        {u : PeriodicC1 T ℝ | σ * ‖u‖ ≤ u.periodicMin} ∩
          ⋂ t : ℝ, {u : PeriodicC1 T ℝ | |u.derivFun t| ≤ δ * u t} := by
      ext u
      simp [posPeriodicCone]
    rw [hset]
    refine IsClosed.inter
      (isClosed_le (continuous_const.mul continuous_norm) (PeriodicC1.continuous_periodicMin hT))
      (isClosed_iInter fun t ↦ isClosed_le
        (continuous_abs.comp (PeriodicC1.derivEvalCLM t).continuous)
        (continuous_const.mul (PeriodicC1.evalCLM t).continuous))
  · intro u hu v hv a b ha hb _
    refine ⟨?_, fun t ↦ ?_⟩
    · calc σ * ‖a • u + b • v‖
          ≤ σ * (‖a • u‖ + ‖b • v‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hσ.le
        _ = a * (σ * ‖u‖) + b * (σ * ‖v‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
        _ ≤ a * u.periodicMin + b * v.periodicMin :=
            add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
        _ = (a • u).periodicMin + (b • v).periodicMin := by
            rw [PeriodicC1.periodicMin_smul hT.le ha u, PeriodicC1.periodicMin_smul hT.le hb v]
        _ ≤ (a • u + b • v).periodicMin :=
            PeriodicC1.periodicMin_add_ge hT.le (a • u) (b • v)
    · calc |(a • u + b • v).derivFun t|
          = |a * u.derivFun t + b * v.derivFun t| := rfl
        _ ≤ |a * u.derivFun t| + |b * v.derivFun t| := abs_add_le _ _
        _ = a * |u.derivFun t| + b * |v.derivFun t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (δ * u t) + b * (δ * v t) :=
            add_le_add (mul_le_mul_of_nonneg_left (hu.2 t) ha)
              (mul_le_mul_of_nonneg_left (hv.2 t) hb)
        _ = δ * (a • u + b • v) t := by
            simp only [PeriodicC1.add_apply, PeriodicC1.smul_apply, smul_eq_mul]
            ring
  · refine ⟨?_, fun t ↦ ?_⟩
    · simp [PeriodicC1.periodicMin_zero hT.le]
    · simp
  · intro c hc u hu
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [PeriodicC1.periodicMin_smul hT.le hc u, norm_smul, Real.norm_of_nonneg hc]
      calc σ * (c * ‖u‖) = c * (σ * ‖u‖) := by ring
        _ ≤ c * u.periodicMin := mul_le_mul_of_nonneg_left hu.1 hc
    · rw [PeriodicC1.derivFun_smul, FunLike.coe_smul, Pi.smul_apply, PeriodicC1.smul_apply,
        smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg hc]
      calc c * |u.derivFun t| ≤ c * (δ * u t) := mul_le_mul_of_nonneg_left (hu.2 t) hc
        _ = δ * (c * u t) := by ring
  · intro u hu hnu
    have h1 : σ * ‖u‖ ≤ u 0 := sigma_mul_norm_le_apply_of_mem_posPeriodicCone hT hu 0
    have h2 : σ * ‖u‖ ≤ -u 0 := by
      have h2' := sigma_mul_norm_le_apply_of_mem_posPeriodicCone hT hnu 0
      rwa [norm_neg, PeriodicC1.neg_apply] at h2'
    have hle0 : σ * ‖u‖ ≤ 0 := by linarith
    have hnorm0 : ‖u‖ = 0 := le_antisymm
      ((mul_nonpos_iff.mp hle0).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hσ.not_ge))
      (norm_nonneg u)
    exact norm_eq_zero.mp hnorm0

/-- Non-vacuity witness: constant function `1` belongs to `posPeriodicCone T σ δ` when `0 < T`,
`σ ≤ 1`, and `0 ≤ δ`. -/
theorem const_one_mem_posPeriodicCone {T σ δ : ℝ} (hT : 0 < T) (hσ : σ ≤ 1) (hδ : 0 ≤ δ) :
    PeriodicC1.const (T := T) (1 : ℝ) ∈ posPeriodicCone T σ δ := by
  refine ⟨?_, fun t ↦ ?_⟩
  · simpa [PeriodicC1.periodicMin_const hT.le, PeriodicC1.norm_const] using hσ
  · simpa using hδ

/-- Non-tautology witness: constant function `-1` does not belong to `posPeriodicCone T σ δ`
when `0 < T` and `0 < σ`. -/
theorem neg_const_one_notMem_posPeriodicCone {T σ δ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    PeriodicC1.const (T := T) (-1 : ℝ) ∉ posPeriodicCone T σ δ := by
  intro h
  have hle := h.1
  rw [PeriodicC1.periodicMin_const hT.le, PeriodicC1.norm_const, norm_neg, norm_one, mul_one] at hle
  linarith

end PositivePeriodicCone

end FunctionalSpaces
