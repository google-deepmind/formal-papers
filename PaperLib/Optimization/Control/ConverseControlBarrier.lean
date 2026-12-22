module

public import PaperLib.Optimization.Control.ControlBarrier
public import PaperLib.Analysis.ODE.ControlBarrier
import PaperLib.Optimization.Control.TimeVaryingBarrier.Viability
public import TauCeti.Geometry.Manifold.RegularValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology

/-!
# Converse Control Barrier Functions and Safety Filters

This module develops regular-value characterizations of superlevel safe sets, direct forward
invariance and safety-filter well-posedness for Control Barrier Functions (CBFs) and extended CBFs
(eCBFs), and converse safety theorems establishing CBF existence on compact safe sets and eCBF
existence on general closed safe sets in finite-dimensional Euclidean spaces.

## Main declarations

* `Dynamics.IsRegularValue`, `Dynamics.regularValue_iff_tauCeti`,
  `Dynamics.interior_safeSet_eq`, `Dynamics.frontier_safeSet_eq`: regular values and topological
  interior/frontier characterizations for `C¹` superlevel safe sets `Dynamics.safeSet`.
* `Dynamics.IsClassKK`, `Dynamics.IsCBF`, `Dynamics.IsECBF`: class-$\mathcal{K}_\infty\mathcal{K}$
  comparison functions, CBFs, and extended CBFs, reusing `Dynamics.safeSet` and
  `Dynamics.lieDeriv`.
* `Dynamics.IsLocalSafe`, `Dynamics.IsStrictlySafe`, `Dynamics.isForwardInvariant_of_isCBF`,
  `Dynamics.isForwardInvariant_of_isECBF`, `Dynamics.isLocalSafe_of_isCBF`,
  `Dynamics.isLocalSafe_of_isECBF`: local and global forward invariance from CBF and eCBF
  controllers.
* `Dynamics.cbfSafetyFilterSet`, `Dynamics.ecbfSafetyFilterSet`,
  `Dynamics.IsCBFSafetyFilterMinimizer`, `Dynamics.IsECBFSafetyFilterMinimizer`,
  `Dynamics.existsUnique_cbfSafetyFilterMinimizer`,
  `Dynamics.isCBFSafetyFilterMinimizer_affineSafetyFilter`,
  `Dynamics.isForwardInvariant_of_cbfSafetyFilter`,
  `Dynamics.isForwardInvariant_of_ecbfSafetyFilter`: safety filter feasibility, unique Hilbert-space
  projection minimizers, and closed-loop safety.
* `Dynamics.converse_compact_controller`, `Dynamics.converse_compact`,
  `Dynamics.converse_general`: converse safety theorems for compact and general closed safe sets.

## References

* Anil Alan, Bart De Schutter, *Uniform Feasibility For Smoothed Backup Control Barrier
  Functions*, arXiv:2511.13499 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped Interval NNReal RealInnerProductSpace

namespace Dynamics

open Filter intervalIntegral MeasureTheory Metric Set Topology
open scoped Manifold NNReal RealInnerProductSpace

/-! ## 1. Regular Values, Interior, and Frontier of Superlevel Safe Sets -/

section RegularValues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Regular value predicate on a finite-dimensional real inner product space: `y : ℝ` is a
regular value of `h : E → ℝ` if `gradient h x ≠ 0` whenever `h x = y`. -/
@[expose] def IsRegularValue (h : E → ℝ) (y : ℝ) : Prop :=
  ∀ x, h x = y → gradient h x ≠ 0

theorem isRegularValue_def (h : E → ℝ) (y : ℝ) :
    IsRegularValue h y = (∀ x, h x = y → gradient h x ≠ 0) := rfl

@[grind =]
theorem isRegularValue_iff {h : E → ℝ} {y : ℝ} :
    IsRegularValue h y ↔ ∀ x, h x = y → gradient h x ≠ 0 := Iff.rfl

theorem IsRegularValue.ne_zero {h : E → ℝ} {y : ℝ} (hreg : IsRegularValue h y) {x : E}
    (hx : h x = y) : gradient h x ≠ 0 :=
  hreg x hx

theorem IsRegularValue.fderiv_ne_zero {h : E → ℝ} {y : ℝ} (hreg : IsRegularValue h y) {x : E}
    (hx : h x = y) : fderiv ℝ h x ≠ 0 := by
  intro hfd
  apply hreg.ne_zero hx
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  rw [InnerProductSpace.toDual_apply_apply, map_zero]
  change ⟪gradient h x, v⟫ = 0
  rw [inner_gradient_left, hfd, zero_apply]

/-- Equivalence between `Dynamics.IsRegularValue` and manifold regularity
`TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ)`. -/
theorem regularValue_iff_tauCeti (h : E → ℝ) (y : ℝ) :
    IsRegularValue h y ↔ TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) h y := by
  rw [isRegularValue_iff, TauCeti.isRegularValue_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [TauCeti.isRegularPoint_iff_mvfderiv_ne_zero]
  refine ⟨fun hg hfd ↦ hg ?_, fun hfd hg ↦ hfd ?_⟩
  · apply (InnerProductSpace.toDual ℝ E).injective
    ext v
    rw [InnerProductSpace.toDual_apply_apply, map_zero]
    change ⟪gradient h x, v⟫ = 0
    rw [inner_gradient_left]
    exact DFunLike.congr_fun (mvfderiv_eq_fderiv.symm.trans hfd) v
  · ext v
    have hfd0 : ∀ w : E, fderiv ℝ h x w = 0 := fun w ↦ by
      rw [← inner_gradient_left, hg, inner_zero_left]
    rw [mvfderiv_eq_fderiv]
    exact hfd0 (NormedSpace.fromTangentSpace x v)

/-- Bridge between Euclidean Lie derivative and `Dynamics.lieDeriv`. -/
@[simp, grind =]
theorem lieDeriv_eq_inner_gradient (v : E → E) (h : E → ℝ) (x : E) :
    lieDeriv v h x = ⟪gradient h x, v x⟫ := by
  rw [lieDeriv_def, inner_gradient_left]

omit [FiniteDimensional ℝ E] in
/-- Continuity of `x ↦ lieDeriv F h x` on `S` when `h` is `C¹` and `F` is continuous on `S`. -/
theorem continuousOn_lieDeriv {h : E → ℝ} {F : E → E} {S : Set E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F S) :
    ContinuousOn (fun x ↦ lieDeriv F h x) S := by
  have hfd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  simpa only [lieDeriv_def] using hfd.continuousOn.clm_apply hF

/-- When `h` is `C¹` and `0` is a regular value of `h`, the interior of `safeSet h` is
`{x | 0 < h x}`. -/
theorem interior_safeSet_eq {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) :
    interior (safeSet h) = {x | 0 < h x} := by
  have hreg' : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (-h) 0 :=
    TauCeti.isRegularValue_neg_iff.mpr (by simpa using (regularValue_iff_tauCeti h 0).mp hreg)
  have hEq : safeSet h = {x | (-h) x ≤ 0} := by
    ext x; simp [mem_safeSet_iff]
  rw [hEq, hreg'.interior_setOfPred_le hh.continuous.neg]
  ext x; simp

/-- When `h` is `C¹` and `0` is a regular value of `h`, the frontier of `safeSet h` is
`{x | h x = 0}`. -/
theorem frontier_safeSet_eq {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) :
    frontier (safeSet h) = {x | h x = 0} := by
  have hreg' : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (-h) 0 :=
    TauCeti.isRegularValue_neg_iff.mpr (by simpa using (regularValue_iff_tauCeti h 0).mp hreg)
  have hEq : safeSet h = {x | (-h) x ≤ 0} := by
    ext x; simp [mem_safeSet_iff]
  rw [hEq, hreg'.frontier_setOfPred_le hh.continuous.neg]
  ext x; simp

end RegularValues

/-! ## 2. Class $\mathcal{K}_\infty\mathcal{K}$, CBFs, Extended CBFs, and Safety -/

section ComparisonAndCBF

/-- Standard class-$\mathcal{K}_\infty\mathcal{K}$ predicate: jointly continuous on
`[0, ∞) × [0, ∞)`, class $\mathcal{K}_\infty$ in the first argument for all `s ≥ 0`, monotone
nondecreasing in the second argument on `[0, ∞)` for `r ≥ 0`, and strictly increasing in the
second argument on `[0, ∞)` for `r > 0`. -/
@[expose] def IsClassKK (γ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
    (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
    (∀ r ≥ 0, MonotoneOn (fun s ↦ γ r s) (Ici 0)) ∧
    (∀ r > 0, StrictMonoOn (fun s ↦ γ r s) (Ici 0))

theorem isClassKK_def (γ : ℝ → ℝ → ℝ) :
    IsClassKK γ = (ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r ≥ 0, MonotoneOn (fun s ↦ γ r s) (Ici 0)) ∧
      (∀ r > 0, StrictMonoOn (fun s ↦ γ r s) (Ici 0))) := rfl

@[grind =]
theorem isClassKK_iff {γ : ℝ → ℝ → ℝ} :
    IsClassKK γ ↔ ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r ≥ 0, MonotoneOn (fun s ↦ γ r s) (Ici 0)) ∧
      (∀ r > 0, StrictMonoOn (fun s ↦ γ r s) (Ici 0)) := Iff.rfl

namespace IsClassKK
variable {γ : ℝ → ℝ → ℝ}

theorem continuousOn (hγ : IsClassKK γ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) := hγ.1

theorem isClassKInf_left (hγ : IsClassKK γ) {s : ℝ} (hs : 0 ≤ s) :
    ODE.IsClassKInf (fun r ↦ γ r s) := hγ.2.1 s hs

theorem monotoneOn_right (hγ : IsClassKK γ) {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun s ↦ γ r s) (Ici 0) := hγ.2.2.1 r hr

theorem strictMonoOn_right (hγ : IsClassKK γ) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun s ↦ γ r s) (Ici 0) := hγ.2.2.2 r hr

theorem map_zero_left (hγ : IsClassKK γ) {s : ℝ} (hs : 0 ≤ s) : γ 0 s = 0 :=
  (hγ.isClassKInf_left hs).isClassK.map_zero

theorem nonneg (hγ : IsClassKK γ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ γ r s :=
  (hγ.isClassKInf_left hs).isClassK.nonneg hr

theorem pos (hγ : IsClassKK γ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : 0 < γ r s :=
  (hγ.isClassKInf_left hs).isClassK.pos hr

end IsClassKK

section BarrierPredicates

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Control Barrier Function (CBF) predicate for `h : E → ℝ` with respect to dynamics
`f : E → U → E` and input constraint set `Uset : Set U`, formulated via `ε`-slackened witness
inputs so as to avoid totalized `sSup` junk values. -/
@[expose] def IsCBF (f : E → U → E) (Uset : Set U) (h : E → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧
    ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -α (h x) - ε < lieDeriv (fun y ↦ f y u) h x

theorem isCBF_def (f : E → U → E) (Uset : Set U) (h : E → ℝ) :
    IsCBF f Uset h = (ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -α (h x) - ε < lieDeriv (fun y ↦ f y u) h x) := rfl

@[grind =]
theorem isCBF_iff {f : E → U → E} {Uset : Set U} {h : E → ℝ} :
    IsCBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -α (h x) - ε < lieDeriv (fun y ↦ f y u) h x := Iff.rfl

theorem IsCBF.of_controller {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {α : ℝ → ℝ} (hα : ODE.IsClassK α)
    (k : E → U) (hk_mem : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hk_lie : ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv (fun y ↦ f y (k x)) h x) :
    IsCBF f Uset h :=
  ⟨hh, α, hα, fun x hx ε hε ↦ ⟨k x, hk_mem x hx, by linarith [hk_lie x hx]⟩⟩

theorem IsCBF.le_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hcbf : IsCBF f Uset h)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset)) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h,
      -α (h x) ≤ sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) := by
  rcases hcbf with ⟨_, α, hα, hspec⟩
  refine ⟨α, hα, fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨u, hu, hlt⟩ := hspec x hx ε hε
  have hle : lieDeriv (fun y ↦ f y u) h x ≤ sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) :=
    le_csSup (hbdd x hx) ⟨u, hu, rfl⟩
  linarith

theorem isCBF_iff_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hU : Uset.Nonempty)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset)) :
    IsCBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h,
      -α (h x) ≤ sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) := by
  refine ⟨fun hcbf ↦ ⟨hcbf.1, hcbf.le_sSup hbdd⟩, fun ⟨hh, α, hα, hsup⟩ ↦ ⟨hh, α, hα, ?_⟩⟩
  intro x hx ε hε
  have hne : ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset).Nonempty :=
    let ⟨u₀, hu₀⟩ := hU; ⟨lieDeriv (fun y ↦ f y u₀) h x, u₀, hu₀, rfl⟩
  have hlt_sup : -α (h x) - ε < sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) :=
    (sub_lt_self (-α (h x)) hε).trans_le (hsup x hx)
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hlt_sup
  exact ⟨u, hu, hlt⟩

theorem exists_mem_ge_of_isCompact_of_isCBF {U : Type*} [TopologicalSpace U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} (hcbf : IsCBF f Uset h)
    (hU_comp : IsCompact Uset) (hU_ne : Uset.Nonempty)
    (hf_cont : ∀ x ∈ safeSet h, ContinuousOn (fun u ↦ f x u) Uset) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h, ∃ u ∈ Uset, -α (h x) ≤ lieDeriv (fun y ↦ f y u) h x := by
  rcases hcbf with ⟨hh, α, hα, hspec⟩
  refine ⟨α, hα, fun x hx ↦ ?_⟩
  have hcont_lie : ContinuousOn (fun u ↦ lieDeriv (fun y ↦ f y u) h x) Uset := by
    have hcont_lin : Continuous (fun v : E ↦ fderiv ℝ h x v) := (fderiv ℝ h x).continuous
    exact Continuous.comp_continuousOn hcont_lin (hf_cont x hx)
  obtain ⟨u, hu, hmax⟩ := hU_comp.exists_isMaxOn hU_ne hcont_lie
  refine ⟨u, hu, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨u', hu', hlt⟩ := hspec x hx ε hε
  have hle : lieDeriv (fun y ↦ f y u') h x ≤ lieDeriv (fun y ↦ f y u) h x := hmax hu'
  linarith

/-- Extended Control Barrier Function (eCBF) predicate using `IsClassKK`. -/
@[expose] def IsECBF (f : E → U → E) (Uset : Set U) (h : E → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧
    ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv (fun y ↦ f y u) h x

theorem isECBF_def (f : E → U → E) (Uset : Set U) (h : E → ℝ) :
    IsECBF f Uset h = (ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv (fun y ↦ f y u) h x) := rfl

@[grind =]
theorem isECBF_iff {f : E → U → E} {Uset : Set U} {h : E → ℝ} :
    IsECBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv (fun y ↦ f y u) h x :=
        Iff.rfl

theorem IsECBF.of_controller {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {γ : ℝ → ℝ → ℝ} (hγ : IsClassKK γ)
    (k : E → U) (hk_mem : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hk_lie : ∀ x ∈ safeSet h, -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y (k x)) h x) :
    IsECBF f Uset h :=
  ⟨hh, γ, hγ, fun x hx ε hε ↦ ⟨k x, hk_mem x hx, by linarith [hk_lie x hx]⟩⟩

theorem IsECBF.le_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hecbf : IsECBF f Uset h)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset)) :
    ∃ γ, IsClassKK γ ∧ ∀ x ∈ safeSet h,
      -γ (h x) ‖x‖ ≤ sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) := by
  rcases hecbf with ⟨_, γ, hγ, hspec⟩
  refine ⟨γ, hγ, fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨u, hu, hlt⟩ := hspec x hx ε hε
  have hle : lieDeriv (fun y ↦ f y u) h x ≤ sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) :=
    le_csSup (hbdd x hx) ⟨u, hu, rfl⟩
  linarith

theorem isECBF_iff_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hU : Uset.Nonempty)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset)) :
    IsECBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧ ∀ x ∈ safeSet h,
      -γ (h x) ‖x‖ ≤ sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) := by
  refine ⟨fun hecbf ↦ ⟨hecbf.1, hecbf.le_sSup hbdd⟩, fun ⟨hh, γ, hγ, hsup⟩ ↦ ⟨hh, γ, hγ, ?_⟩⟩
  intro x hx ε hε
  have hne : ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset).Nonempty :=
    let ⟨u₀, hu₀⟩ := hU; ⟨lieDeriv (fun y ↦ f y u₀) h x, u₀, hu₀, rfl⟩
  have hlt_sup : -γ (h x) ‖x‖ - ε < sSup ((fun u ↦ lieDeriv (fun y ↦ f y u) h x) '' Uset) :=
    (sub_lt_self (-γ (h x) ‖x‖) hε).trans_le (hsup x hx)
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hlt_sup
  exact ⟨u, hu, hlt⟩

theorem IsCBF.isECBF {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hcbf : IsCBF f Uset h) : IsECBF f Uset h := by
  rcases hcbf with ⟨hh, α, hα, hspec⟩
  let γ : ℝ → ℝ → ℝ := fun r s ↦ (α r + r) * (1 + s)
  have hγ : IsClassKK γ := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
      ((hα.continuousOn.comp continuousOn_fst (fun p hp ↦ (mem_prod.mp hp).1)).add
        continuousOn_fst).mul (continuousOn_const.add continuousOn_snd)
    refine ⟨hcont, fun s hs ↦ ⟨⟨?_, by simp [γ, hα.map_zero], ?_⟩, ?_⟩, ?_, ?_⟩
    · exact ((hα.continuousOn.add continuousOn_id).mul continuousOn_const)
    · intro r₁ hr₁ r₂ hr₂ hlt
      exact mul_lt_mul_of_pos_right (add_lt_add (hα.strictMonoOn hr₁ hr₂ hlt) hlt) (by linarith)
    · refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨max B 0, fun r hr ↦ ?_⟩
      have hr0 : 0 ≤ r := (le_max_right B 0).trans hr
      have hα0 : 0 ≤ α r := hα.nonneg hr0
      have h1 : r ≤ (α r + r) * (1 + s) := by nlinarith
      exact (le_max_left B 0).trans (hr.trans h1)
    · intro r hr s₁ hs₁ s₂ hs₂ hle
      exact mul_le_mul_of_nonneg_left (by linarith) (add_nonneg (hα.nonneg hr) hr)
    · intro r hr s₁ hs₁ s₂ hs₂ hlt
      exact mul_lt_mul_of_pos_left (by linarith) (add_pos (hα.pos hr) hr)
  refine ⟨hh, γ, hγ, fun x hx ε hε ↦ ?_⟩
  obtain ⟨u, hu, hlt⟩ := hspec x hx ε hε
  refine ⟨u, hu, ?_⟩
  have hhx : 0 ≤ h x := (mem_safeSet_iff h x).mp hx
  have hle : α (h x) ≤ γ (h x) ‖x‖ :=
    (le_add_of_nonneg_right hhx).trans
      (le_mul_of_one_le_right (add_nonneg (hα.nonneg hhx) hhx) (by linarith [norm_nonneg x]))
  linarith

end BarrierPredicates

end ComparisonAndCBF

/-! ## 3. Local Safety, Strict Safety, Direct Sufficiency, and Safety Filters -/

section SafetyAndDirect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local forward safety of `S : Set E` for `ẋ = F x`: every initial state `x₀ ∈ S` admits a local
forward trajectory on some `[0, δ)` (`δ > 0`) remaining in `S`. -/
@[expose] def IsLocalSafe (F : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∃ δ > (0 : ℝ), ∃ x : ℝ → E, x 0 = x₀ ∧
    ∀ t ∈ Ico 0 δ, HasDerivWithinAt x (F (x t)) (Ici 0) t ∧ x t ∈ S

theorem isLocalSafe_def (F : E → E) (S : Set E) :
    IsLocalSafe F S = (∀ x₀ ∈ S, ∃ δ > (0 : ℝ), ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ico 0 δ, HasDerivWithinAt x (F (x t)) (Ici 0) t ∧ x t ∈ S) := rfl

@[grind =]
theorem isLocalSafe_iff {F : E → E} {S : Set E} :
    IsLocalSafe F S ↔ ∀ x₀ ∈ S, ∃ δ > (0 : ℝ), ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ico 0 δ, HasDerivWithinAt x (F (x t)) (Ici 0) t ∧ x t ∈ S := Iff.rfl

/-- Strict safety of `S : Set E` for `ẋ = F x`: every initial state `x₀ ∈ S` admits a global
forward ODE solution on `[0, ∞)` in `Set.univ`, and every such global solution satisfies
`x t ∈ interior S` for all `t > 0`. -/
@[expose] def IsStrictlySafe (F : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, (∃ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x) ∧
    ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x → ∀ t > (0 : ℝ), x t ∈ interior S

theorem isStrictlySafe_def (F : E → E) (S : Set E) :
    IsStrictlySafe F S = (∀ x₀ ∈ S, (∃ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x) ∧
      ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x → ∀ t > (0 : ℝ), x t ∈ interior S) := rfl

@[grind =]
theorem isStrictlySafe_iff {F : E → E} {S : Set E} :
    IsStrictlySafe F S ↔ ∀ x₀ ∈ S, (∃ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x) ∧
      ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x → ∀ t > (0 : ℝ), x t ∈ interior S :=
  Iff.rfl

theorem IsStrictlySafe.isLocalSafe {F : E → E} {S : Set E} (hss : IsStrictlySafe F S) :
    IsLocalSafe F S := by
  intro x₀ hx₀
  obtain ⟨⟨x, hx_sol⟩, hx_int⟩ := hss x₀ hx₀
  refine ⟨1, zero_lt_one, x, hx_sol.apply_zero, fun t ht ↦ ⟨hx_sol.hasDerivWithinAt ht.1, ?_⟩⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa [hx_sol.apply_zero] using hx₀
  · exact interior_subset (hx_int x hx_sol t ht_pos)

theorem IsStrictlySafe.isForwardInvariant {F : E → E} {S : Set E} (hss : IsStrictlySafe F S) :
    ODE.IsForwardInvariant F S := by
  intro x₀ hx₀ x hx_sol t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [hx_sol.apply_zero] using hx₀
  · exact interior_subset ((hss x₀ hx₀).2 x hx_sol t ht_pos)

end SafetyAndDirect

section DirectSufficiencyAndSafetyFilter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma tangentConeAt_safeSet_of_frontier_nonneg {h : E → ℝ} {F : E → E} {b : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hb0 : ∀ x, h x = 0 → b x = 0)
    (hk_lie : ∀ x ∈ safeSet h, -b x ≤ lieDeriv F h x) :
    ∀ x ∈ safeSet h, F x ∈ tangentConeAt ℝ≥0 (safeSet h) x := by
  refine (ODE.forall_mem_tangentConeAt_iff_frontier (isClosed_safeSet hh.continuous) F).mpr ?_
  intro x hx_front
  have hx0 : h x = 0 := by
    rw [frontier_safeSet_eq hh hreg] at hx_front
    exact hx_front
  have hxS : x ∈ safeSet h := (mem_safeSet_iff h x).mpr hx0.ge
  have hle := hk_lie x hxS
  rw [hb0 x hx0, neg_zero, lieDeriv_def] at hle
  exact PaperLib.ODE.mem_tangentConeAt_superlevel_of_fderiv_ne_zero hx0
    (hh.differentiable one_ne_zero x) hle (hreg.fderiv_ne_zero hx0)

/-- **Direct CBF safety sufficiency**: if `h` is `C¹` with regular value `0`, `α` is
class-$\mathcal{K}$, and `k` is a feedback controller whose closed-loop vector field
`F x = f x (k x)` is locally Lipschitz and satisfies `lieDeriv F h x ≥ -α (h x)` on
`safeSet h`, then `safeSet h` is globally forward invariant under `F`
(`ODE.IsForwardInvariant F (safeSet h)`). -/
theorem isForwardInvariant_of_isCBF {U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hα : ODE.IsClassK α)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv (fun y ↦ f y (k x)) h x) :
    ODE.IsForwardInvariant (fun x ↦ f x (k x)) (safeSet h) := by
  intro x₀ hx₀ x hx_sol t ht
  have htan := tangentConeAt_safeSet_of_frontier_nonneg (b := fun z ↦ α (h z)) hh hreg
    (fun z hz ↦ by rw [hz, hα.map_zero])
    (fun z hz ↦ by simpa only [lieDeriv_def] using hk_lie z hz)
  exact PaperLib.ODE.nagumo_viability_Ici_of_locallyLipschitz (isClosed_safeSet hh.continuous) hF
    htan (by simpa [hx_sol.apply_zero] using hx₀) (fun s hs ↦ hx_sol.hasDerivWithinAt hs) t ht

/-- **Local safety from CBF controller**: under the hypotheses of `isForwardInvariant_of_isCBF`,
`safeSet h` is `IsLocalSafe` under `x ↦ f x (k x)`. -/
theorem isLocalSafe_of_isCBF {U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hα : ODE.IsClassK α)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv (fun y ↦ f y (k x)) h x) :
    IsLocalSafe (fun x ↦ f x (k x)) (safeSet h) := by
  have htan := tangentConeAt_safeSet_of_frontier_nonneg (b := fun z ↦ α (h z)) hh hreg
    (fun z hz ↦ by rw [hz, hα.map_zero])
    (fun z hz ↦ by simpa only [lieDeriv_def] using hk_lie z hz)
  intro x₀ hx₀
  obtain ⟨δ, hδ, x, hx_sol⟩ :=
    ODE.exists_localForwardODESol isOpen_univ hF.locallyLipschitzOn (mem_univ x₀)
  refine ⟨δ, hδ, x, hx_sol.apply_zero, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (hx_sol.hasDerivWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1,
        hs.2.le⟩)
  · exact PaperLib.ODE.nagumo_viability_of_locallyLipschitz (isClosed_safeSet hh.continuous) hF
      htan (by simpa [hx_sol.apply_zero] using hx₀)
      (fun s hs ↦ hx_sol.hasDerivWithinAt hs) t ⟨ht.1, ht.2.le⟩

/-- **Direct extended CBF safety sufficiency**: if `h` is `C¹` with regular value `0`, `γ` is
class-$\mathcal{K}_\infty\mathcal{K}$, and `k` is a feedback controller whose closed-loop vector
field `F x = f x (k x)` is locally Lipschitz and satisfies `lieDeriv F h x ≥ -γ (h x) ‖x‖` on
`safeSet h`, then `safeSet h` is globally forward invariant under `F`
(`ODE.IsForwardInvariant F (safeSet h)`). -/
theorem isForwardInvariant_of_isECBF {U : Type*} {f : E → U → E} {h : E → ℝ} {γ : ℝ → ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hγ : IsClassKK γ)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y (k x)) h x) :
    ODE.IsForwardInvariant (fun x ↦ f x (k x)) (safeSet h) := by
  intro x₀ hx₀ x hx_sol t ht
  have htan := tangentConeAt_safeSet_of_frontier_nonneg (b := fun z ↦ γ (h z) ‖z‖) hh hreg
    (fun z hz ↦ by rw [hz, hγ.map_zero_left (norm_nonneg z)])
    (fun z hz ↦ by simpa only [lieDeriv_def] using hk_lie z hz)
  exact PaperLib.ODE.nagumo_viability_Ici_of_locallyLipschitz (isClosed_safeSet hh.continuous) hF
    htan (by simpa [hx_sol.apply_zero] using hx₀) (fun s hs ↦ hx_sol.hasDerivWithinAt hs) t ht

theorem isLocalSafe_of_isECBF {U : Type*} {f : E → U → E} {h : E → ℝ} {γ : ℝ → ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hγ : IsClassKK γ)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y (k x)) h x) :
    IsLocalSafe (fun x ↦ f x (k x)) (safeSet h) := by
  have htan := tangentConeAt_safeSet_of_frontier_nonneg (b := fun z ↦ γ (h z) ‖z‖) hh hreg
    (fun z hz ↦ by rw [hz, hγ.map_zero_left (norm_nonneg z)])
    (fun z hz ↦ by simpa only [lieDeriv_def] using hk_lie z hz)
  intro x₀ hx₀
  obtain ⟨δ, hδ, x, hx_sol⟩ :=
    ODE.exists_localForwardODESol isOpen_univ hF.locallyLipschitzOn (mem_univ x₀)
  refine ⟨δ, hδ, x, hx_sol.apply_zero, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (hx_sol.hasDerivWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨hs.1,
        hs.2.le⟩)
  · exact PaperLib.ODE.nagumo_viability_of_locallyLipschitz (isClosed_safeSet hh.continuous) hF
      htan (by simpa [hx_sol.apply_zero] using hx₀)
      (fun s hs ↦ hx_sol.hasDerivWithinAt hs) t ⟨ht.1, ht.2.le⟩

omit [FiniteDimensional ℝ E] in
/-- Admissible CBF safety-filter constraint set at state `x`:
`{u ∈ Uset | -α (h x) ≤ lieDeriv (fun y ↦ f y u) h x}`. -/
@[expose] def cbfSafetyFilterSet {U : Type*} (f : E → U → E) (Uset : Set U) (h : E → ℝ) (α : ℝ → ℝ)
    (x : E) : Set U :=
  {u ∈ Uset | -α (h x) ≤ lieDeriv (fun y ↦ f y u) h x}

omit [FiniteDimensional ℝ E] in
theorem cbfSafetyFilterSet_def {U : Type*} (f : E → U → E) (Uset : Set U) (h : E → ℝ)
    (α : ℝ → ℝ) (x : E) :
    cbfSafetyFilterSet f Uset h α x = {u ∈ Uset | -α (h x) ≤ lieDeriv (fun y ↦ f y u) h x} := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem mem_cbfSafetyFilterSet_iff {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    {α : ℝ → ℝ} {x : E} {u : U} :
    u ∈ cbfSafetyFilterSet f Uset h α x ↔ u ∈ Uset ∧ -α (h x) ≤ lieDeriv (fun y ↦ f y u) h x :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Admissible extended CBF safety-filter constraint set at state `x`:
`{u ∈ Uset | -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y u) h x}`. -/
@[expose] def ecbfSafetyFilterSet {U : Type*} (f : E → U → E) (Uset : Set U) (h : E → ℝ)
    (γ : ℝ → ℝ → ℝ) (x : E) : Set U :=
  {u ∈ Uset | -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y u) h x}

omit [FiniteDimensional ℝ E] in
theorem ecbfSafetyFilterSet_def {U : Type*} (f : E → U → E) (Uset : Set U) (h : E → ℝ)
    (γ : ℝ → ℝ → ℝ) (x : E) :
    ecbfSafetyFilterSet f Uset h γ x =
      {u ∈ Uset | -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y u) h x} := rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem mem_ecbfSafetyFilterSet_iff {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    {γ : ℝ → ℝ → ℝ} {x : E} {u : U} :
    u ∈ ecbfSafetyFilterSet f Uset h γ x ↔
      u ∈ Uset ∧ -γ (h x) ‖x‖ ≤ lieDeriv (fun y ↦ f y u) h x := Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- CBF safety filter minimizer predicate: `u* ∈ cbfSafetyFilterSet f Uset h α x` and
`‖u* - k_des x‖ ≤ ‖u - k_des x‖` for every `u ∈ cbfSafetyFilterSet f Uset h α x`. -/
@[expose] def IsCBFSafetyFilterMinimizer {U : Type*} [SeminormedAddCommGroup U]
    (f : E → U → E) (Uset : Set U) (h : E → ℝ) (α : ℝ → ℝ) (k_des : E → U)
    (x : E) (uStar : U) : Prop :=
  uStar ∈ cbfSafetyFilterSet f Uset h α x ∧
    IsMinOn (fun u ↦ ‖u - k_des x‖) (cbfSafetyFilterSet f Uset h α x) uStar

omit [FiniteDimensional ℝ E] in
@[grind =]
theorem isCBFSafetyFilterMinimizer_iff {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {α : ℝ → ℝ} {k_des : E → U}
    {x : E} {uStar : U} :
    IsCBFSafetyFilterMinimizer f Uset h α k_des x uStar ↔
      uStar ∈ cbfSafetyFilterSet f Uset h α x ∧
        ∀ u ∈ cbfSafetyFilterSet f Uset h α x, ‖uStar - k_des x‖ ≤ ‖u - k_des x‖ :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Extended CBF safety filter minimizer predicate: `u* ∈ ecbfSafetyFilterSet f Uset h γ x` and
`‖u* - k_des x‖ ≤ ‖u - k_des x‖` for every `u ∈ ecbfSafetyFilterSet f Uset h γ x`. -/
@[expose] def IsECBFSafetyFilterMinimizer {U : Type*} [SeminormedAddCommGroup U]
    (f : E → U → E) (Uset : Set U) (h : E → ℝ) (γ : ℝ → ℝ → ℝ) (k_des : E → U)
    (x : E) (uStar : U) : Prop :=
  uStar ∈ ecbfSafetyFilterSet f Uset h γ x ∧
    IsMinOn (fun u ↦ ‖u - k_des x‖) (ecbfSafetyFilterSet f Uset h γ x) uStar

omit [FiniteDimensional ℝ E] in
@[grind =]
theorem isECBFSafetyFilterMinimizer_iff {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {γ : ℝ → ℝ → ℝ} {k_des : E → U}
    {x : E} {uStar : U} :
    IsECBFSafetyFilterMinimizer f Uset h γ k_des x uStar ↔
      uStar ∈ ecbfSafetyFilterSet f Uset h γ x ∧
        ∀ u ∈ ecbfSafetyFilterSet f Uset h γ x, ‖uStar - k_des x‖ ≤ ‖u - k_des x‖ :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- When `Uset = univ`, `IsCBFSafetyFilterMinimizer` coincides with
`Dynamics.IsSafetyFilterMinimizer` with `dBar = 0`. -/
theorem isCBFSafetyFilterMinimizer_univ_iff {U : Type*} [SeminormedAddCommGroup U]
    (f : E → U → E) (h : E → ℝ) (α : ℝ → ℝ) (k_des : E → U) (x : E) (uStar : U) :
    IsCBFSafetyFilterMinimizer f univ h α k_des x uStar ↔
      IsSafetyFilterMinimizer f h 0 α k_des x uStar := by
  rw [isCBFSafetyFilterMinimizer_iff, isSafetyFilterMinimizer_iff]
  simp only [mem_cbfSafetyFilterSet_iff, mem_univ, true_and, cbfCondition_apply, mul_zero,
    sub_zero, neg_le_iff_add_nonneg]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

omit [FiniteDimensional ℝ E] in
/-- For a control-affine system `f x u = f₀ x + g x u`, `Dynamics.affineSafetyFilter` satisfies
`IsCBFSafetyFilterMinimizer f univ h α k_des x`. -/
theorem isCBFSafetyFilterMinimizer_affineSafetyFilter
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (α : ℝ → ℝ) (k_des : E → U) (x : E)
    (hfeas : -α (h x) ≤ lieDeriv (fun y ↦ f₀ y + g y (k_des x)) h x ∨
      (fderiv ℝ h x).comp (g x) ≠ 0) :
    IsCBFSafetyFilterMinimizer (fun y u ↦ f₀ y + g y u) univ h α k_des x
      (affineSafetyFilter f₀ g h 0 α k_des x) := by
  rw [isCBFSafetyFilterMinimizer_univ_iff]
  refine isSafetyFilterMinimizer_affineSafetyFilter f₀ g h 0 α k_des x ?_
  simpa only [cbfCondition_apply, mul_zero, sub_zero, ← neg_le_iff_add_nonneg] using hfeas

omit [FiniteDimensional ℝ E] in
/-- Existence and uniqueness of the QP safety filter minimizer in a Hilbert space `U` for
control-affine dynamics `f x u = f₀ x + g x u` and closed convex `Uset`. -/
theorem existsUnique_cbfSafetyFilterMinimizer
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) {Uset : Set U} (hU_closed : IsClosed Uset)
    (hU_conv : Convex ℝ Uset) (h : E → ℝ) (α : ℝ → ℝ) (k_des : E → U) (x : E)
    (hne : (cbfSafetyFilterSet (fun y u ↦ f₀ y + g y u) Uset h α x).Nonempty) :
    ∃! uStar, IsCBFSafetyFilterMinimizer (fun y u ↦ f₀ y + g y u) Uset h α k_des x uStar := by
  let S : Set U := {u ∈ Uset | -α (h x) ≤ lieDeriv (fun y ↦ f₀ y + g y u) h x}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun u : U ↦ lieDeriv (fun y ↦ f₀ y + g y u) h x) := by
      simp only [lieDeriv_def, map_add]
      exact continuous_const.add ((fderiv ℝ h x).continuous.comp (g x).continuous)
    exact hU_closed.inter (isClosed_le continuous_const hcont)
  have hconv2 : Convex ℝ {u : U | -α (h x) ≤ lieDeriv (fun y ↦ f₀ y + g y u) h x} := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, lieDeriv_def, map_add, map_smul, smul_eq_mul] at hu₁ hu₂ ⊢
    have hmul1 : a * (-α (h x)) ≤ a * (fderiv ℝ h x (f₀ x) + fderiv ℝ h x (g x u₁)) :=
      mul_le_mul_of_nonneg_left hu₁ ha
    have hmul2 : b * (-α (h x)) ≤ b * (fderiv ℝ h x (f₀ x) + fderiv ℝ h x (g x u₂)) :=
      mul_le_mul_of_nonneg_left hu₂ hb
    have hsum : (a + b) * (-α (h x)) = -α (h x) := by rw [hab, one_mul]
    have h0eq : (a + b) * fderiv ℝ h x (f₀ x) = fderiv ℝ h x (f₀ x) := by rw [hab, one_mul]
    linarith [add_le_add hmul1 hmul2, hsum, h0eq]
  have hS_conv : Convex ℝ S := Convex.inter hU_conv hconv2
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hS_closed.isComplete hS_conv (k_des x)
  have huStar_minOn : IsMinOn (fun u : U ↦ ‖u - k_des x‖) S uStar := by
    intro u hu
    change ‖uStar - k_des x‖ ≤ ‖u - k_des x‖
    rw [norm_sub_rev uStar (k_des x), norm_sub_rev u (k_des x), huStar_min]
    exact ciInf_le ⟨(0 : ℝ), fun y ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩ (⟨u, hu⟩ : S)
  refine ⟨uStar, ⟨huStar_mem, huStar_minOn⟩, fun u₂ hu₂ ↦ ?_⟩
  have huStar_mem' : uStar ∈ S := huStar_mem
  have hu₂_mem' : u₂ ∈ S := hu₂.1
  have hnorm_eq : ‖uStar - k_des x‖ = ‖u₂ - k_des x‖ := by
    have h1 : ‖uStar - k_des x‖ ≤ ‖u₂ - k_des x‖ := huStar_minOn hu₂_mem'
    have h2 : ‖u₂ - k_des x‖ ≤ ‖uStar - k_des x‖ := hu₂.2 huStar_mem'
    exact le_antisymm h1 h2
  let mid : U := (1 / 2 : ℝ) • uStar + (1 / 2 : ℝ) • u₂
  have hmid_mem : mid ∈ S := hS_conv huStar_mem' hu₂_mem' (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : ‖uStar - k_des x‖ ≤ ‖mid - k_des x‖ := huStar_minOn hmid_mem
  have hpar : ‖(uStar - k_des x) + (u₂ - k_des x)‖ ^ 2 +
      ‖(uStar - k_des x) - (u₂ - k_des x)‖ ^ 2 =
      2 * (‖uStar - k_des x‖ ^ 2 + ‖u₂ - k_des x‖ ^ 2) :=
    parallelogram_law_with_norm ℝ (uStar - k_des x) (u₂ - k_des x)
  have hhalf_eq : mid - k_des x = (1 / 2 : ℝ) • ((uStar - k_des x) + (u₂ - k_des x)) := by
    dsimp [mid]; module
  have hnorm_mid : ‖mid - k_des x‖ = (1 / 2 : ℝ) * ‖(uStar - k_des x) + (u₂ - k_des x)‖ := by
    rw [hhalf_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hnorm_mid_sq :
      ‖mid - k_des x‖ ^ 2 = (1 / 4 : ℝ) * ‖(uStar - k_des x) + (u₂ - k_des x)‖ ^ 2 := by
    rw [hnorm_mid, mul_pow]
    ring
  have hdiff_zero : ‖uStar - u₂‖ ^ 2 ≤ (0 : ℝ) := by
    have hsq1 : ‖uStar - k_des x‖ ^ 2 ≤ ‖mid - k_des x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmid_ge 2
    have hsum_sq :
        ‖(uStar - k_des x) + (u₂ - k_des x)‖ ^ 2 + ‖uStar - u₂‖ ^ 2 =
          4 * ‖uStar - k_des x‖ ^ 2 := by
      have hdiff_sub : (uStar - k_des x) - (u₂ - k_des x) = uStar - u₂ := by module
      rw [hdiff_sub, ← hnorm_eq] at hpar
      linarith [hpar]
    linarith [hsq1, hnorm_mid_sq, hsum_sq]
  have hdiff_eq : ‖uStar - u₂‖ ^ 2 = (0 : ℝ) := le_antisymm hdiff_zero (sq_nonneg _)
  have hnorm_diff : ‖uStar - u₂‖ = (0 : ℝ) := by
    simpa [sq_eq_zero_iff] using hdiff_eq
  have hsub_zero : uStar - u₂ = 0 := by
    simpa [norm_eq_zero] using hnorm_diff
  exact (sub_eq_zero.mp hsub_zero).symm

/-- Any locally Lipschitz safety-filter controller `k_SF` renders `safeSet h` forward invariant. -/
theorem isForwardInvariant_of_cbfSafetyFilter {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {α : ℝ → ℝ} {k_des k_SF : E → U}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hα : ODE.IsClassK α)
    (hF : LocallyLipschitz (fun x ↦ f x (k_SF x)))
    (hk_SF : ∀ x ∈ safeSet h, IsCBFSafetyFilterMinimizer f Uset h α k_des x (k_SF x)) :
    ODE.IsForwardInvariant (fun x ↦ f x (k_SF x)) (safeSet h) :=
  isForwardInvariant_of_isCBF hh hreg hα hF (fun x hx ↦ (hk_SF x hx).1.2)

/-- Any locally Lipschitz eCBF safety-filter controller `k_SF` renders `safeSet h` forward
invariant. -/
theorem isForwardInvariant_of_ecbfSafetyFilter {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {γ : ℝ → ℝ → ℝ} {k_des k_SF : E → U}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hγ : IsClassKK γ)
    (hF : LocallyLipschitz (fun x ↦ f x (k_SF x)))
    (hk_SF : ∀ x ∈ safeSet h, IsECBFSafetyFilterMinimizer f Uset h γ k_des x (k_SF x)) :
    ODE.IsForwardInvariant (fun x ↦ f x (k_SF x)) (safeSet h) :=
  isForwardInvariant_of_isECBF hh hreg hγ hF (fun x hx ↦ (hk_SF x hx).1.2)

end DirectSufficiencyAndSafetyFilter

/-! ## 4. Converse Safety Theorems for Compact and Unbounded Safe Sets -/

section ConverseSafety

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma lieDeriv_nonneg_of_isLocalSafe_frontier {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hsafe : IsLocalSafe F (safeSet h))
    {x₀ : E} (hx₀ : x₀ ∈ frontier (safeSet h)) : 0 ≤ lieDeriv F h x₀ := by
  have hx₀_eq : h x₀ = 0 := by
    rw [frontier_safeSet_eq hh hreg] at hx₀
    exact hx₀
  have hx₀_S : x₀ ∈ safeSet h := (mem_safeSet_iff h x₀).mpr hx₀_eq.ge
  obtain ⟨δ, hδ, x, hx0, htraj⟩ := hsafe x₀ hx₀_S
  have hx_deriv : HasDerivWithinAt x (F x₀) (Ici 0) 0 := by
    simpa only [hx0] using (htraj 0 ⟨le_rfl, hδ⟩).1
  have hcomp : HasDerivWithinAt (h ∘ x) (lieDeriv F h x₀) (Ici 0) 0 := by
    rw [lieDeriv_def]
    exact (hh.differentiable one_ne_zero x₀).hasFDerivAt.comp_hasDerivWithinAt_of_eq
      0 hx_deriv hx0.symm
  have hslope : Tendsto (slope (h ∘ x) 0) (𝓝[>] 0) (𝓝 (lieDeriv F h x₀)) := by
    have hsub : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) \ {0} := fun _ ht ↦ ⟨ht.le, ne_of_gt ht⟩
    exact (hasDerivWithinAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hxt_nonneg : 0 ≤ h (x t) := (mem_safeSet_iff h (x t)).mp (htraj t ⟨ht.1.le, ht.2⟩).2
  rw [slope_def_field, Function.comp_def]
  dsimp only
  rw [hx0, hx₀_eq, sub_zero, sub_zero]
  exact div_nonneg hxt_nonneg ht.1.le

private noncomputable def negLieSup (h : E → ℝ) (F : E → E) (r s : ℝ) : ℝ :=
  max 0 (sSup {y | ∃ x ∈ safeSet h, h x ≤ r ∧ ‖x‖ ≤ s ∧ y = -lieDeriv F h x})

omit [FiniteDimensional ℝ E] in
private lemma negLieSup_nonneg (h : E → ℝ) (F : E → E) (r s : ℝ) : 0 ≤ negLieSup h F r s :=
  le_max_left _ _

private lemma bddAbove_negLieSupSet {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h)) (r s : ℝ) :
    BddAbove {y | ∃ x ∈ safeSet h, h x ≤ r ∧ ‖x‖ ≤ s ∧ y = -lieDeriv F h x} := by
  let K : Set E := safeSet h ∩ closedBall 0 s
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 s).inter_left (isClosed_safeSet hh.continuous)
  have hcont : ContinuousOn (fun x ↦ -lieDeriv F h x) K :=
    (continuousOn_lieDeriv hh hF).neg.mono inter_subset_left
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn hcont).bddAbove
  refine ⟨M, fun y hy ↦ ?_⟩
  rcases hy with ⟨x, hxS, _, hnorm, rfl⟩
  exact hM ⟨x, ⟨hxS, mem_closedBall_zero_iff.mpr hnorm⟩, rfl⟩

private lemma negLieSup_mono {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h))
    {r₁ r₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    negLieSup h F r₁ s₁ ≤ negLieSup h F r₂ s₂ := by
  let S₁ := {y | ∃ x ∈ safeSet h, h x ≤ r₁ ∧ ‖x‖ ≤ s₁ ∧ y = -lieDeriv F h x}
  let S₂ := {y | ∃ x ∈ safeSet h, h x ≤ r₂ ∧ ‖x‖ ≤ s₂ ∧ y = -lieDeriv F h x}
  have hsub : S₁ ⊆ S₂ := fun y ⟨x, hxS, hxr, hxs, hy_eq⟩ ↦
    ⟨x, hxS, hxr.trans hr, hxs.trans hs, hy_eq⟩
  rcases S₁.eq_empty_or_nonempty with hemp | hne
  · change max 0 (sSup S₁) ≤ _
    rw [hemp, Real.sSup_empty, max_self]
    exact negLieSup_nonneg h F r₂ s₂
  · exact max_le_max_left 0 (csSup_le_csSup (bddAbove_negLieSupSet hh hF r₂ s₂) hne hsub)

private lemma negLieSup_zero_left {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hsafe : IsLocalSafe F (safeSet h)) (s : ℝ) :
    negLieSup h F 0 s = 0 := by
  let S₀ := {y | ∃ x ∈ safeSet h, h x ≤ 0 ∧ ‖x‖ ≤ s ∧ y = -lieDeriv F h x}
  rcases S₀.eq_empty_or_nonempty with hemp | hne
  · change max 0 (sSup S₀) = 0
    rw [hemp, Real.sSup_empty, max_self]
  · refine max_eq_left (csSup_le hne fun y ⟨x, hxS, hxr, _, hy_eq⟩ ↦ ?_)
    have hx0 : h x = 0 := le_antisymm hxr ((mem_safeSet_iff h x).mp hxS)
    have hx_front : x ∈ frontier (safeSet h) := by
      rw [frontier_safeSet_eq hh hreg]; exact hx0
    rw [hy_eq]
    linarith [lieDeriv_nonneg_of_isLocalSafe_frontier hh hreg hsafe hx_front]

private lemma neg_lieDeriv_le_negLieSup {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h))
    {x : E} (hx : x ∈ safeSet h) :
    -lieDeriv F h x ≤ negLieSup h F (h x) ‖x‖ :=
  (le_csSup (bddAbove_negLieSupSet hh hF (h x) ‖x‖)
    ⟨x, hx, le_rfl, le_rfl, rfl⟩).trans (le_max_right _ _)

private lemma tendsto_negLieSup_zero {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0) (hF : ContinuousOn F (safeSet h))
    (hsafe : IsLocalSafe F (safeSet h)) (S : ℝ) :
    Tendsto (fun r ↦ negLieSup h F r S) (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  suffices hδ : ∃ δ > (0 : ℝ), ∀ r, 0 ≤ r → r < δ → negLieSup h F r S < ε by
    obtain ⟨δ, hδ_pos, hbound⟩ := hδ
    refine ⟨δ, hδ_pos, fun r hr_mem hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (negLieSup_nonneg h F r S)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_mem] at hdist
    exact hbound r hr_mem hdist
  by_contra hnot
  push Not at hnot
  choose r _ hr_lt hr_ge using fun n : ℕ ↦ hnot (1 / (n + 1 : ℝ)) (by positivity)
  have hmem : ∀ n : ℕ, ∃ x ∈ safeSet h, h x ≤ r n ∧ ‖x‖ ≤ S ∧
      ε / 2 < -lieDeriv F h x := fun n ↦ by
    let Sn := {y | ∃ x ∈ safeSet h, h x ≤ r n ∧ ‖x‖ ≤ S ∧ y = -lieDeriv F h x}
    have hsSup_ge : ε ≤ sSup Sn := by
      rcases le_max_iff.mp (hr_ge n) with h0 | hs
      · linarith
      · exact hs
    have hne : Sn.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hsSup_ge
      linarith
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup hne (by linarith : ε / 2 < sSup Sn)
    rcases hy with ⟨x, hxS, hxr, hxs, rfl⟩
    exact ⟨x, hxS, hxr, hxs, hylt⟩
  choose x hxS hxr hxs hx_lie using hmem
  let K : Set E := safeSet h ∩ closedBall 0 S
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 S).inter_left (isClosed_safeSet hh.continuous)
  have hxK : ∀ n, x n ∈ K := fun n ↦ ⟨hxS n, mem_closedBall_zero_iff.mpr (hxs n)⟩
  obtain ⟨xstar, hxstarK, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hxK
  have hxstar_eq : h xstar = 0 := tendsto_nhds_unique
    ((hh.continuous.continuousAt.tendsto).comp hφ_lim)
    (squeeze_zero (fun n ↦ (mem_safeSet_iff h (x (φ n))).mp (hxS (φ n)))
      (fun n ↦ (hxr (φ n)).trans (hr_lt (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop))
  have hlim_lie : Tendsto (fun n ↦ -lieDeriv F h (x (φ n))) atTop (𝓝 (-lieDeriv F h xstar)) :=
    (((continuousOn_lieDeriv hh hF).neg.mono inter_subset_left) xstar hxstarK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun n ↦ hxK (φ n)))
  have hle_lie : ε / 2 ≤ -lieDeriv F h xstar :=
    ge_of_tendsto hlim_lie (Eventually.of_forall fun n ↦ (hx_lie (φ n)).le)
  have hxstar_front : xstar ∈ frontier (safeSet h) := by
    rw [frontier_safeSet_eq hh hreg]; exact hxstar_eq
  linarith [lieDeriv_nonneg_of_isLocalSafe_frontier hh hreg hsafe hxstar_front]

/-- **Controller-witnessed converse safety theorem for compact safe sets**: if `safeSet h` is
compact, `h` is `C¹` with regular value `0`, and `F x = f x (k x)` is continuous on `safeSet h`
and locally safe on `safeSet h`, then there exists `α ∈ ODE.IsClassK` with
`-α (h x) ≤ lieDeriv (fun y ↦ f y (k x)) h x` on `safeSet h`. -/
theorem converse_compact_controller {U : Type*} {f : E → U → E} {h : E → ℝ}
    (hcomp : IsCompact (safeSet h)) (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0)
    (k : E → U) (hFcont : ContinuousOn (fun x ↦ f x (k x)) (safeSet h))
    (hsafe : IsLocalSafe (fun x ↦ f x (k x)) (safeSet h)) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv (fun y ↦ f y (k x)) h x := by
  let F : E → E := fun x ↦ f x (k x)
  let S_ψ : ℝ → Set ℝ := fun r ↦ {y | ∃ x ∈ safeSet h, h x ≤ r ∧ y = -lieDeriv F h x}
  let ψ : ℝ → ℝ := fun r ↦ max 0 (sSup (S_ψ r))
  have hbdd : ∀ r, BddAbove (S_ψ r) := fun r ↦ by
    obtain ⟨M, hM⟩ := (hcomp.image_of_continuousOn
      ((continuousOn_lieDeriv hh hFcont).neg)).bddAbove
    exact ⟨M, fun y ⟨x, hxS, _, hy⟩ ↦ hy ▸ hM ⟨x, hxS, rfl⟩⟩
  have hψ_nonneg : ∀ r, 0 ≤ ψ r := fun _ ↦ le_max_left _ _
  have hψ_mono : Monotone ψ := fun r₁ r₂ hr ↦ by
    rcases (S_ψ r₁).eq_empty_or_nonempty with hemp | hne
    · change max 0 (sSup (S_ψ r₁)) ≤ _
      rw [hemp, Real.sSup_empty, max_self]
      exact hψ_nonneg r₂
    · exact max_le_max_left 0 (csSup_le_csSup (hbdd r₂) hne
        fun y ⟨x, hxS, hxr, hy⟩ ↦ ⟨x, hxS, hxr.trans hr, hy⟩)
  have hψ_zero : ψ 0 = 0 := by
    rcases (S_ψ 0).eq_empty_or_nonempty with hemp | hne
    · change max 0 (sSup (S_ψ 0)) = 0
      rw [hemp, Real.sSup_empty, max_self]
    · refine max_eq_left (csSup_le hne fun y ⟨x, hxS, hxr, hy⟩ ↦ ?_)
      have hx0 : h x = 0 := le_antisymm hxr ((mem_safeSet_iff h x).mp hxS)
      have hx_front : x ∈ frontier (safeSet h) := by
        rw [frontier_safeSet_eq hh hreg]; exact hx0
      rw [hy]
      linarith [lieDeriv_nonneg_of_isLocalSafe_frontier hh hreg hsafe hx_front]
  have hψ_tendsto : Tendsto ψ (𝓝[≥] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    suffices hδ : ∃ δ > (0 : ℝ), ∀ r, 0 ≤ r → r < δ → ψ r < ε by
      obtain ⟨δ, hδ_pos, hbound⟩ := hδ
      refine ⟨δ, hδ_pos, fun r hr_mem hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nonneg r)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_mem] at hdist
      exact hbound r hr_mem hdist
    by_contra hnot
    push Not at hnot
    choose r _ hr_lt hr_ge using fun n : ℕ ↦ hnot (1 / (n + 1 : ℝ)) (by positivity)
    have hmem : ∀ n : ℕ, ∃ x ∈ safeSet h, h x ≤ r n ∧ ε / 2 < -lieDeriv F h x := fun n ↦ by
      have hsSup_ge : ε ≤ sSup (S_ψ (r n)) := by
        rcases le_max_iff.mp (hr_ge n) with h0 | hs
        · linarith
        · exact hs
      have hne : (S_ψ (r n)).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hsSup_ge
        linarith
      obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup hne (by linarith : ε / 2 < sSup (S_ψ (r n)))
      rcases hy with ⟨x, hxS, hxr, rfl⟩
      exact ⟨x, hxS, hxr, hylt⟩
    choose x hxS hxr hx_lie using hmem
    obtain ⟨xstar, hxstarS, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hxS
    have hxstar_eq : h xstar = 0 := tendsto_nhds_unique
      ((hh.continuous.continuousAt.tendsto).comp hφ_lim)
      (squeeze_zero (fun n ↦ (mem_safeSet_iff h (x (φ n))).mp (hxS (φ n)))
        (fun n ↦ (hxr (φ n)).trans (hr_lt (φ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop))
    have hlim_lie : Tendsto (fun n ↦ -lieDeriv F h (x (φ n))) atTop (𝓝 (-lieDeriv F h xstar)) :=
      ((continuousOn_lieDeriv hh hFcont).neg xstar hxstarS).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Eventually.of_forall fun n ↦ hxS (φ n)))
    have hle_lie : ε / 2 ≤ -lieDeriv F h xstar :=
      ge_of_tendsto hlim_lie (Eventually.of_forall fun n ↦ (hx_lie (φ n)).le)
    have hxstar_front : xstar ∈ frontier (safeSet h) := by
      rw [frontier_safeSet_eq hh hreg]; exact hxstar_eq
    linarith [lieDeriv_nonneg_of_isLocalSafe_frontier hh hreg hsafe hxstar_front]
  let α : ℝ → ℝ := fun r ↦ r + ∫ u in (1 : ℝ)..2, ψ (r * u)
  have hψ_mul_int : ∀ r, 0 ≤ r → ∀ a b, IntervalIntegrable (fun u ↦ ψ (r * u)) volume a b :=
    fun r hr a b ↦ (hψ_mono.comp (fun _ _ hle ↦ mul_le_mul_of_nonneg_left hle hr) :
      Monotone (fun u ↦ ψ (r * u))).monotoneOn _ |>.intervalIntegrable
  have hα_zero : α 0 = 0 := by simp [α, hψ_zero]
  have hα_mono : StrictMonoOn α (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hint : (∫ u in (1 : ℝ)..2, ψ (r₁ * u)) ≤ ∫ u in (1 : ℝ)..2, ψ (r₂ * u) :=
      intervalIntegral.integral_mono_on one_le_two (hψ_mul_int r₁ hr₁ 1 2)
        (hψ_mul_int r₂ hr₂ 1 2) fun u hu ↦ hψ_mono (mul_le_mul_of_nonneg_right hlt.le
          (by linarith [hu.1]))
    dsimp [α]; linarith
  have hα_cont : ContinuousOn α (Ici 0) := by
    intro r₀ hr₀
    rcases hr₀.eq_or_lt with rfl | hr₀_pos
    · have hI_tend : Tendsto (fun r ↦ ∫ u in (1 : ℝ)..2, ψ (r * u)) (𝓝[Ici 0] 0) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (h := fun r ↦ ψ (2 * r)) ?_ ?_ ?_
        · have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[Ici 0] 0) (𝓝[≥] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have hc2 : Continuous (fun r : ℝ ↦ 2 * r) := by fun_prop
              simpa using (hc2.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            · exact eventually_nhdsWithin_of_forall fun r hr ↦ mul_nonneg zero_le_two hr
          exact hψ_tendsto.comp h2
        · filter_upwards [self_mem_nhdsWithin] with r _
          exact intervalIntegral.integral_nonneg one_le_two fun u _ ↦ hψ_nonneg _
        · filter_upwards [self_mem_nhdsWithin] with r hr
          have hr' : 0 ≤ r := hr
          have hle := intervalIntegral.integral_mono_on (f := fun u ↦ ψ (r * u))
            (g := fun _ ↦ ψ (2 * r)) one_le_two (hψ_mul_int r hr 1 2)
            intervalIntegrable_const fun u hu ↦ hψ_mono (by nlinarith [hu.1, hu.2])
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
          norm_num at hle
          exact hle
      change ContinuousWithinAt (fun r ↦ r + ∫ u in (1 : ℝ)..2, ψ (r * u)) (Ici 0) 0
      rw [ContinuousWithinAt, show (0 : ℝ) + ∫ u in (1 : ℝ)..2, ψ (0 * u) = 0 from hα_zero]
      have h00 : (∫ u in (1 : ℝ)..2, ψ ((0 : ℝ) * u)) = 0 := by
        simp_rw [zero_mul, hψ_zero]; norm_num
      have hI_cont : ContinuousWithinAt (fun r ↦ ∫ u in (1 : ℝ)..2, ψ (r * u)) (Ici 0) 0 := by
        rw [ContinuousWithinAt, h00]; exact hI_tend
      have hsum := (continuousWithinAt_id (s := Ici (0 : ℝ)) (x := (0 : ℝ))).add hI_cont
      rw [ContinuousWithinAt, Pi.add_apply, id_eq, zero_add, h00] at hsum
      exact hsum
    · let Φ : ℝ → ℝ := fun R ↦ ∫ v in (0 : ℝ)..R, ψ v
      have hΦ_cont : ContinuousOn Φ (Ici 0) := by
        intro R₀ hR₀
        let M : ℝ := R₀ + 1
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        let δ : ℝ := min (1 / 2) (ε / (ψ M + 1))
        have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith [hψ_nonneg M]))
        refine ⟨δ, hδ, fun R hR0 hdist ↦ ?_⟩
        have hR_le : R ≤ M := by
          have : R - R₀ < 1 / 2 := (le_abs_self _).trans_lt <|
            by simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
          linarith
        have hsub : Φ R - Φ R₀ = ∫ v in R₀..R, ψ v :=
          intervalIntegral.integral_interval_sub_left (hψ_mono.monotoneOn _).intervalIntegrable
            (hψ_mono.monotoneOn _).intervalIntegrable
        have hbd : ‖∫ v in R₀..R, ψ v‖ ≤ ψ M * |R - R₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
            have hv_le : v ≤ M := ((uIoc_subset_uIcc.trans
              (uIcc_subset_Icc ⟨hR₀, by linarith⟩ ⟨hR0, hR_le⟩)) hv).2
            rw [Real.norm_of_nonneg (hψ_nonneg v)]
            exact hψ_mono hv_le
        rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
        have hlt_dist : |R - R₀| < ε / (ψ M + 1) := by
          simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
        calc ‖∫ v in R₀..R, ψ v‖ ≤ ψ M * |R - R₀| := hbd
          _ < (ψ M + 1) * (ε / (ψ M + 1)) := by
              rcases eq_or_lt_of_le (hψ_nonneg M) with h0 | hpos
              · rw [← h0, zero_mul]; exact mul_pos (by linarith) (div_pos hε (by linarith))
              · exact mul_lt_mul' (by linarith) hlt_dist (abs_nonneg _) (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith [hψ_nonneg M])
      have heq : ∀ r ∈ Ioi (0 : ℝ), α r = r + r⁻¹ * (Φ (2 * r) - Φ r) := fun r hr ↦ by
        dsimp [α]; congr 1
        rw [intervalIntegral.integral_comp_mul_left ψ hr.ne', smul_eq_mul, mul_one,
          show r * 2 = 2 * r from mul_comm r 2]
        congr 1
        exact (intervalIntegral.integral_interval_sub_left
          (hψ_mono.monotoneOn _).intervalIntegrable
          (hψ_mono.monotoneOn _).intervalIntegrable).symm
      have hcont_rhs : ContinuousWithinAt (fun r ↦ r + r⁻¹ * (Φ (2 * r) - Φ r)) (Ioi 0) r₀ := by
        refine continuousWithinAt_id.add ((continuousWithinAt_id.inv₀ hr₀_pos.ne').mul ?_)
        exact ((hΦ_cont.comp (s := Ioi 0)
          (Continuous.continuousOn (f := fun r : ℝ ↦ 2 * r) (by fun_prop))
          fun r hr ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hr])) r₀ hr₀_pos).sub
          ((hΦ_cont.mono Ioi_subset_Ici_self).continuousWithinAt hr₀_pos)
      have hnhds : Ioi (0 : ℝ) ∈ 𝓝[Ici 0] r₀ :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      exact (hcont_rhs.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun r hr ↦ heq r hr) (heq r₀ hr₀_pos)
  refine ⟨α, ⟨hα_cont, hα_zero, hα_mono⟩, fun x hx ↦ ?_⟩
  have hhx : 0 ≤ h x := (mem_safeSet_iff h x).mp hx
  have hψ_le : ψ (h x) ≤ α (h x) := by
    have h1 : ψ (h x) ≤ ∫ u in (1 : ℝ)..2, ψ (h x * u) := by
      have hle := intervalIntegral.integral_mono_on (f := fun _ ↦ ψ (h x))
        (g := fun u ↦ ψ (h x * u)) one_le_two intervalIntegrable_const (hψ_mul_int (h x) hhx 1 2)
        fun u hu ↦ hψ_mono (le_mul_of_one_le_right hhx hu.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      norm_num at hle
      exact hle
    dsimp [α]; linarith
  have hlie : -lieDeriv F h x ≤ ψ (h x) :=
    (le_csSup (hbdd (h x)) ⟨x, hx, le_rfl, rfl⟩).trans (le_max_right _ _)
  have htarget : -lieDeriv F h x ≤ α (h x) := hlie.trans hψ_le
  have hle_neg : -α (h x) ≤ lieDeriv F h x := neg_le.mp htarget
  simpa only [F, lieDeriv_def] using hle_neg

/-- **Converse safety theorem for compact safe sets**: if `safeSet h` is compact, `h` is `C¹` with
regular value `0`, and there is an admissible feedback controller `k` whose closed-loop vector field
`x ↦ f x (k x)` is continuous on `safeSet h` and locally safe, then `h` is a CBF. -/
theorem converse_compact {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hcomp : IsCompact (safeSet h)) (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0)
    (k : E → U) (hk : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hFcont : ContinuousOn (fun x ↦ f x (k x)) (safeSet h))
    (hsafe : IsLocalSafe (fun x ↦ f x (k x)) (safeSet h)) :
    IsCBF f Uset h :=
  let ⟨_, hα, hlie⟩ := converse_compact_controller hcomp hh hreg k hFcont hsafe
  IsCBF.of_controller hh hα k hk hlie

private lemma intervalIntegrable_negLieSup_right {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h)) (r a b : ℝ) :
    IntervalIntegrable (fun v ↦ negLieSup h F r v) volume a b :=
  MonotoneOn.intervalIntegrable fun _ _ _ _ hle ↦ negLieSup_mono hh hF le_rfl hle

private lemma intervalIntegrable_negLieSup_mul_right {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h))
    {c : ℝ} (hc : 0 ≤ c) (r a b : ℝ) :
    IntervalIntegrable (fun v ↦ negLieSup h F r (c * v)) volume a b :=
  MonotoneOn.intervalIntegrable fun _ _ _ _ hle ↦
    negLieSup_mono hh hF le_rfl (mul_le_mul_of_nonneg_left hle hc)

private noncomputable def negLieInner (h : E → ℝ) (F : E → E) (x s : ℝ) : ℝ :=
  ∫ v in (1 : ℝ)..2, negLieSup h F x ((s + 1) * v)

private lemma intervalIntegrable_negLieInner_mul {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ negLieInner h F (r * u) s) volume a b := by
  refine MonotoneOn.intervalIntegrable fun u₁ _ u₂ _ hu ↦ ?_
  refine intervalIntegral.integral_mono_on one_le_two
    (intervalIntegrable_negLieSup_mul_right hh hF (by linarith) _ 1 2)
    (intervalIntegrable_negLieSup_mul_right hh hF (by linarith) _ 1 2)
    fun v _ ↦ negLieSup_mono hh hF (mul_le_mul_of_nonneg_left hu hr) le_rfl

private noncomputable def negLiePrim (h : E → ℝ) (F : E → E) (x S : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..S, negLieSup h F x w

private noncomputable def negLieDoublePrim (h : E → ℝ) (F : E → E) (R S : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..R, negLiePrim h F y S

private lemma negLieDoublePrim_continuousOn {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ negLieDoublePrim h F p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  intro ⟨R₀, S₀⟩ ⟨hR₀, hS₀⟩
  have hR₀' : 0 ≤ R₀ := hR₀
  have hS₀' : 0 ≤ S₀ := hS₀
  let M : ℝ := max R₀ S₀ + 1
  have hM_nonneg : 0 ≤ M := by linarith [le_max_left R₀ S₀]
  have hR₀_lt : R₀ < M := by linarith [le_max_left R₀ S₀]
  have hS₀_lt : S₀ < M := by linarith [le_max_right R₀ S₀]
  let C : ℝ := M * negLieSup h F M M
  have hC_nonneg : 0 ≤ C := mul_nonneg hM_nonneg (negLieSup_nonneg h F M M)
  have hLip : ∀ p ∈ Icc 0 M ×ˢ Icc 0 M,
      |negLieDoublePrim h F p.1 p.2 - negLieDoublePrim h F R₀ S₀| ≤
        C * (|p.1 - R₀| + |p.2 - S₀|) := by
    intro ⟨R, S⟩ ⟨⟨hR0, hRM⟩, ⟨hS0, hSM⟩⟩
    have hG_int : ∀ T, 0 ≤ T → ∀ u v, IntervalIntegrable (fun y ↦ negLiePrim h F y T) volume u v :=
      fun T hT u v ↦ MonotoneOn.intervalIntegrable fun y₁ _ y₂ _ hy ↦
        intervalIntegral.integral_mono_on hT
          (intervalIntegrable_negLieSup_right hh hF y₁ 0 T)
          (intervalIntegrable_negLieSup_right hh hF y₂ 0 T)
          fun w _ ↦ negLieSup_mono hh hF hy le_rfl
    have hdiff_S : |negLieDoublePrim h F R S - negLieDoublePrim h F R S₀| ≤ C * |S - S₀| := by
      have hsub : negLieDoublePrim h F R S - negLieDoublePrim h F R S₀ =
          ∫ y in (0 : ℝ)..R, (negLiePrim h F y S - negLiePrim h F y S₀) :=
        (intervalIntegral.integral_sub (hG_int S hS0 0 R) (hG_int S₀ hS₀ 0 R)).symm
      rw [hsub]
      have hbd_y : ∀ y ∈ Ι (0 : ℝ) R,
          ‖negLiePrim h F y S - negLiePrim h F y S₀‖ ≤ negLieSup h F M M * |S - S₀| := by
        intro y hy
        have hy_le : y ≤ M := (Set.mem_Icc.mp ((uIoc_subset_uIcc.trans (uIcc_subset_Icc
          (by constructor <;> linarith) ⟨hR0, hRM⟩)) hy)).2
        have hsub_G : negLiePrim h F y S - negLiePrim h F y S₀ =
            ∫ w in S₀..S, negLieSup h F y w :=
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_negLieSup_right hh hF y 0 S)
            (intervalIntegrable_negLieSup_right hh hF y 0 S₀)
        rw [hsub_G, Real.norm_eq_abs, ← Real.norm_eq_abs]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := S₀) (b := S)
          (f := fun w ↦ negLieSup h F y w) (C := negLieSup h F M M) fun w hw ↦ by
            have hw_le : w ≤ M := ((uIoc_subset_uIcc.trans
              (uIcc_subset_Icc ⟨hS₀, hS₀_lt.le⟩ ⟨hS0, hSM⟩)) hw).2
            rw [Real.norm_of_nonneg (negLieSup_nonneg h F y w)]
            exact negLieSup_mono hh hF hy_le hw_le
        simpa [mul_comm] using hle
      have hnorm : ‖∫ y in (0 : ℝ)..R, (negLiePrim h F y S - negLiePrim h F y S₀)‖ ≤
          negLieSup h F M M * |S - S₀| * |R - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hR0] at hnorm
      have hnonneg : 0 ≤ negLieSup h F M M * |S - S₀| :=
        mul_nonneg (negLieSup_nonneg h F M M) (abs_nonneg _)
      calc |∫ y in (0 : ℝ)..R, (negLiePrim h F y S - negLiePrim h F y S₀)|
          ≤ negLieSup h F M M * |S - S₀| * R := hnorm
        _ ≤ negLieSup h F M M * |S - S₀| * M := mul_le_mul_of_nonneg_left hRM hnonneg
        _ = C * |S - S₀| := by dsimp [C]; ring
    have hdiff_R : |negLieDoublePrim h F R S₀ - negLieDoublePrim h F R₀ S₀| ≤ C * |R - R₀| := by
      have hsub : negLieDoublePrim h F R S₀ - negLieDoublePrim h F R₀ S₀ =
          ∫ y in R₀..R, negLiePrim h F y S₀ :=
        intervalIntegral.integral_interval_sub_left (hG_int S₀ hS₀ 0 R) (hG_int S₀ hS₀ 0 R₀)
      rw [hsub, ← Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := R₀) (b := R)
        (f := fun y ↦ negLiePrim h F y S₀) (C := C) fun y hy ↦ by
          have hy_le : y ≤ M := ((uIoc_subset_uIcc.trans
            (uIcc_subset_Icc ⟨hR₀, hR₀_lt.le⟩ ⟨hR0, hRM⟩)) hy).2
          have hG_nonneg : 0 ≤ negLiePrim h F y S₀ :=
            intervalIntegral.integral_nonneg hS₀ fun _ _ ↦ negLieSup_nonneg h F y _
          rw [Real.norm_of_nonneg hG_nonneg]
          have hG_le : negLiePrim h F y S₀ ≤ S₀ * negLieSup h F M M := by
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := S₀) (f := fun w ↦ negLieSup h F y w) (C := negLieSup h F M M) fun w hw ↦ by
                have hw_le : w ≤ M := ((uIoc_subset_uIcc.trans
                  (uIcc_subset_Icc ⟨le_rfl, hM_nonneg⟩ ⟨hS₀, hS₀_lt.le⟩)) hw).2
                rw [Real.norm_of_nonneg (negLieSup_nonneg h F y w)]
                exact negLieSup_mono hh hF hy_le hw_le
            change ‖negLiePrim h F y S₀‖ ≤ _ at hnorm
            rw [Real.norm_of_nonneg hG_nonneg, sub_zero, abs_of_nonneg hS₀, mul_comm] at hnorm
            exact hnorm
          exact hG_le.trans (mul_le_mul_of_nonneg_right hS₀_lt.le (negLieSup_nonneg h F M M))
      simpa [mul_comm] using hle
    calc |negLieDoublePrim h F R S - negLieDoublePrim h F R₀ S₀|
        ≤ |negLieDoublePrim h F R S - negLieDoublePrim h F R S₀| +
            |negLieDoublePrim h F R S₀ - negLieDoublePrim h F R₀ S₀| := abs_sub_le _ _ _
      _ ≤ C * |S - S₀| + C * |R - R₀| := add_le_add hdiff_S hdiff_R
      _ = C * (|R - R₀| + |S - S₀|) := by ring
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun ⟨R, S⟩ ⟨hR0, hS0⟩ hdist ↦ ?_⟩
  have hR_dist : |R - R₀| < δ := by
    have := (le_max_left (dist R R₀) (dist S S₀)).trans_lt hdist
    simpa [Real.dist_eq] using this
  have hS_dist : |S - S₀| < δ := by
    have := (le_max_right (dist R R₀) (dist S S₀)).trans_lt hdist
    simpa [Real.dist_eq] using this
  have hR_le : R ≤ M := by
    have : R - R₀ < 1 / 2 := (le_abs_self _).trans_lt (hR_dist.trans_le (min_le_left _ _))
    linarith [le_max_left R₀ S₀]
  have hS_le : S ≤ M := by
    have : S - S₀ < 1 / 2 := (le_abs_self _).trans_lt (hS_dist.trans_le (min_le_left _ _))
    linarith [le_max_right R₀ S₀]
  have h1 := hLip (R, S) ⟨⟨hR0, hR_le⟩, ⟨hS0, hS_le⟩⟩
  have h2 : C * (|R - R₀| + |S - S₀|) < ε := by
    have hsum : |R - R₀| + |S - S₀| < 2 * (ε / (2 * (C + 1))) := by
      linarith [hR_dist.trans_le (min_le_right _ _), hS_dist.trans_le (min_le_right _ _)]
    have hbound : C * (2 * (ε / (2 * (C + 1)))) ≤ ε := by
      have hdiv_eq : C * (2 * (ε / (2 * (C + 1)))) = (C / (C + 1)) * ε := by field_simp
      rw [hdiv_eq]
      exact mul_le_of_le_one_left hε.le ((div_le_one (by linarith)).mpr (by linarith))
    rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
    · simpa [← hC0] using hε
    · exact (mul_lt_mul_of_pos_left hsum hCpos).trans_le hbound
  simpa [Real.dist_eq] using h1.trans_lt h2

private lemma negLieDouble_eq_prim {h : E → ℝ} {F : E → E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F (safeSet h))
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s) =
      (r * (s + 1))⁻¹ *
        (negLieDoublePrim h F (2 * r) (2 * (s + 1)) - negLieDoublePrim h F (2 * r) (s + 1) -
          negLieDoublePrim h F r (2 * (s + 1)) + negLieDoublePrim h F r (s + 1)) := by
  have hs1 : (s + 1) ≠ 0 := by linarith
  have hinner : ∀ u, negLieInner h F (r * u) s =
      (s + 1)⁻¹ * (negLiePrim h F (r * u) (2 * (s + 1)) - negLiePrim h F (r * u) (s + 1)) := by
    intro u
    rw [negLieInner, intervalIntegral.integral_comp_mul_left (fun w ↦ negLieSup h F (r * u) w) hs1,
      smul_eq_mul, mul_one, mul_comm (s + 1) 2]
    congr 1
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_negLieSup_right hh hF (r * u) 0 (2 * (s + 1)))
      (intervalIntegrable_negLieSup_right hh hF (r * u) 0 (s + 1))).symm
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hprim_int : ∀ S, 0 ≤ S →
      IntervalIntegrable (fun u ↦ negLiePrim h F (r * u) S) volume 1 2 := fun S hS ↦
    MonotoneOn.intervalIntegrable fun u₁ _ u₂ _ hu ↦
      intervalIntegral.integral_mono_on hS
        (intervalIntegrable_negLieSup_right hh hF (r * u₁) 0 S)
        (intervalIntegrable_negLieSup_right hh hF (r * u₂) 0 S)
        fun _ _ ↦ negLieSup_mono hh hF (mul_le_mul_of_nonneg_left hu hr.le) le_rfl
  rw [intervalIntegral.integral_sub (hprim_int _ (by linarith)) (hprim_int _ (by linarith))]
  have hcomp_prim : ∀ S, 0 ≤ S → (∫ u in (1 : ℝ)..2, negLiePrim h F (r * u) S) =
      r⁻¹ * (negLieDoublePrim h F (2 * r) S - negLieDoublePrim h F r S) := fun S hS ↦ by
    rw [intervalIntegral.integral_comp_mul_left (fun y ↦ negLiePrim h F y S) hr.ne',
      smul_eq_mul, mul_one, show r * 2 = 2 * r from mul_comm r 2]
    have hG_int : ∀ R, IntervalIntegrable (fun y ↦ negLiePrim h F y S) volume 0 R := fun R ↦
      MonotoneOn.intervalIntegrable fun y₁ _ y₂ _ hy ↦
        intervalIntegral.integral_mono_on hS
          (intervalIntegrable_negLieSup_right hh hF y₁ 0 S)
          (intervalIntegrable_negLieSup_right hh hF y₂ 0 S)
          fun _ _ ↦ negLieSup_mono hh hF hy le_rfl
    congr 1
    exact (intervalIntegral.integral_interval_sub_left (hG_int (2 * r)) (hG_int r)).symm
  rw [hcomp_prim _ (by linarith), hcomp_prim _ (by linarith)]
  have hinv_eq : (s + 1)⁻¹ * r⁻¹ = (r * (s + 1))⁻¹ := by rw [mul_inv, mul_comm]
  linear_combination
    (negLieDoublePrim h F (2 * r) (2 * (s + 1)) - negLieDoublePrim h F r (2 * (s + 1)) -
      (negLieDoublePrim h F (2 * r) (s + 1) - negLieDoublePrim h F r (s + 1))) * hinv_eq

/-- **Converse safety theorem for general (possibly unbounded) safe sets**: if `h` is `C¹` with
regular value `0`, and there is an admissible feedback controller `k` whose closed-loop vector field
`x ↦ f x (k x)` is continuous on `safeSet h` and locally safe, then `h` is an extended CBF. -/
theorem converse_general {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hreg : IsRegularValue h 0)
    (k : E → U) (hk : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hFcont : ContinuousOn (fun x ↦ f x (k x)) (safeSet h))
    (hsafe : IsLocalSafe (fun x ↦ f x (k x)) (safeSet h)) :
    IsECBF f Uset h := by
  let F : E → E := fun x ↦ f x (k x)
  let γ : ℝ → ℝ → ℝ := fun r s ↦ r * (1 + s) + ∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s
  have hγ_zero : ∀ s ≥ 0, γ 0 s = 0 := fun s _ ↦ by
    have hinner0 : ∀ u, negLieInner h F (0 * u) s = 0 := fun u ↦ by
      rw [zero_mul, negLieInner, intervalIntegral.integral_congr
        (g := fun _ ↦ (0 : ℝ)) fun v _ ↦ negLieSup_zero_left hh hreg hsafe _]
      simp
    dsimp [γ]; simp_rw [hinner0]; norm_num
  have hγ_mono_r : ∀ s ≥ 0, StrictMonoOn (fun r ↦ γ r s) (Ici 0) := fun s hs r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hint : (∫ u in (1 : ℝ)..2, negLieInner h F (r₁ * u) s) ≤
        ∫ u in (1 : ℝ)..2, negLieInner h F (r₂ * u) s := by
      refine intervalIntegral.integral_mono_on one_le_two
        (intervalIntegrable_negLieInner_mul hh hFcont hr₁ hs 1 2)
        (intervalIntegrable_negLieInner_mul hh hFcont hr₂ hs 1 2) fun u hu ↦ ?_
      refine intervalIntegral.integral_mono_on one_le_two
        (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
        (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
        fun v _ ↦ negLieSup_mono hh hFcont (mul_le_mul_of_nonneg_right hlt.le (by linarith [hu.1]))
          le_rfl
    dsimp [γ]; nlinarith
  have hγ_atTop : ∀ s ≥ 0, Tendsto (fun r ↦ γ r s) atTop atTop := fun s hs ↦ by
    refine tendsto_atTop_mono' _ (Filter.eventually_atTop.mpr ⟨0, fun r hr ↦ ?_⟩) tendsto_id
    have hint0 : 0 ≤ ∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s :=
      intervalIntegral.integral_nonneg one_le_two fun u _ ↦
        intervalIntegral.integral_nonneg one_le_two fun v _ ↦ negLieSup_nonneg h F _ _
    dsimp [γ]; nlinarith
  have hγ_mono_s : ∀ r ≥ 0, MonotoneOn (fun s ↦ γ r s) (Ici 0) := fun r hr s₁ hs₁ s₂ hs₂ _ ↦ by
    have hs₁' : 0 ≤ s₁ := hs₁
    have hs₂' : 0 ≤ s₂ := hs₂
    have hint : (∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s₁) ≤
        ∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s₂ := by
      refine intervalIntegral.integral_mono_on one_le_two
        (intervalIntegrable_negLieInner_mul hh hFcont hr hs₁ 1 2)
        (intervalIntegrable_negLieInner_mul hh hFcont hr hs₂ 1 2) fun u _ ↦ ?_
      refine intervalIntegral.integral_mono_on one_le_two
        (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
        (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
        fun v hv ↦ negLieSup_mono hh hFcont le_rfl (mul_le_mul_of_nonneg_right
          (by linarith) (by linarith [hv.1]))
    dsimp [γ]; nlinarith
  have hγ_strict_s : ∀ r > 0, StrictMonoOn (fun s ↦ γ r s) (Ici 0) :=
    fun r hr s₁ hs₁ s₂ hs₂ _ ↦ by
      have hs₁' : 0 ≤ s₁ := hs₁
      have hs₂' : 0 ≤ s₂ := hs₂
      have hint : (∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s₁) ≤
          ∫ u in (1 : ℝ)..2, negLieInner h F (r * u) s₂ := by
        refine intervalIntegral.integral_mono_on one_le_two
          (intervalIntegrable_negLieInner_mul hh hFcont hr.le hs₁ 1 2)
          (intervalIntegrable_negLieInner_mul hh hFcont hr.le hs₂ 1 2) fun u _ ↦ ?_
        refine intervalIntegral.integral_mono_on one_le_two
          (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
          (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
          fun v hv ↦ negLieSup_mono hh hFcont le_rfl (mul_le_mul_of_nonneg_right
            (by linarith) (by linarith [hv.1]))
      dsimp [γ]; nlinarith
  have hγ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    intro ⟨r₀, s₀⟩ ⟨hr₀, hs₀⟩
    have hr₀' : 0 ≤ r₀ := hr₀
    have hs₀' : 0 ≤ s₀ := hs₀
    rcases hr₀'.eq_or_lt with rfl | hr₀_pos
    · have hI_tend : Tendsto (fun p : ℝ × ℝ ↦ ∫ u in (1 : ℝ)..2, negLieInner h F (p.1 * u) p.2)
          (𝓝[Ici 0 ×ˢ Ici 0] (0, s₀)) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (h := fun p : ℝ × ℝ ↦ negLieSup h F (2 * p.1) (2 * (s₀ + 2))) ?_ ?_ ?_
        · have h2 : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1) (𝓝[Ici 0 ×ˢ Ici 0] (0, s₀)) (𝓝[≥] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have hc2 : Continuous (fun p : ℝ × ℝ ↦ 2 * p.1) := by fun_prop
              simpa using (hc2.continuousAt (x := (0, s₀))).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with p hp; exact mul_nonneg zero_le_two hp.1
          exact (tendsto_negLieSup_zero hh hreg hFcont hsafe (2 * (s₀ + 2))).comp h2
        · filter_upwards [self_mem_nhdsWithin] with p _
          exact intervalIntegral.integral_nonneg one_le_two fun u _ ↦
            intervalIntegral.integral_nonneg one_le_two fun v _ ↦ negLieSup_nonneg h F _ _
        · have hs_nhds : {p : ℝ × ℝ | p.2 ≤ s₀ + 1} ∈ 𝓝[Ici 0 ×ˢ Ici 0] (0, s₀) := by
            refine mem_nhdsWithin_of_mem_nhds ?_
            have hopen : IsOpen {p : ℝ × ℝ | p.2 < s₀ + 1} :=
              isOpen_lt continuous_snd continuous_const
            exact Filter.mem_of_superset (hopen.mem_nhds (show s₀ < s₀ + 1 by linarith))
              fun _ hp ↦ le_of_lt (Set.mem_ofPred_eq.mp hp)
          filter_upwards [self_mem_nhdsWithin, hs_nhds] with p hp hp_s
          have hp1 : 0 ≤ p.1 := (mem_prod.mp hp).1
          have hp2 : 0 ≤ p.2 := (mem_prod.mp hp).2
          have hle := intervalIntegral.integral_mono_on (f := fun u ↦ negLieInner h F (p.1 * u) p.2)
            (g := fun _ ↦ negLieSup h F (2 * p.1) (2 * (s₀ + 2))) one_le_two
            (intervalIntegrable_negLieInner_mul hh hFcont hp1 hp2 1 2)
            intervalIntegrable_const fun u hu ↦ by
              have hle_v := intervalIntegral.integral_mono_on
                (f := fun v ↦ negLieSup h F (p.1 * u) ((p.2 + 1) * v))
                (g := fun _ ↦ negLieSup h F (2 * p.1) (2 * (s₀ + 2))) one_le_two
                (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2)
                intervalIntegrable_const fun v hv ↦
                  negLieSup_mono hh hFcont (by nlinarith [hu.1, hu.2, hp1])
                    (by nlinarith [hv.1, hv.2, hp_s])
              simp only [intervalIntegral.integral_const, smul_eq_mul] at hle_v
              norm_num at hle_v
              exact hle_v
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
          norm_num at hle
          exact hle
      have hlin : Tendsto (fun p : ℝ × ℝ ↦ p.1 * (1 + p.2))
          (𝓝[Ici 0 ×ˢ Ici 0] (0, s₀)) (𝓝 0) := by
        have hc : Continuous (fun p : ℝ × ℝ ↦ p.1 * (1 + p.2)) := by fun_prop
        simpa using (hc.continuousAt (x := (0, s₀))).tendsto.mono_left nhdsWithin_le_nhds
      change ContinuousWithinAt (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) (0, s₀)
      rw [ContinuousWithinAt, hγ_zero s₀ hs₀]
      have h00 : (∫ u in (1 : ℝ)..2, negLieInner h F ((0 : ℝ) * u) s₀) = 0 := by
        have hinner0 : ∀ u, negLieInner h F (0 * u) s₀ = 0 := fun u ↦ by
          rw [zero_mul, negLieInner, intervalIntegral.integral_congr
            (g := fun _ ↦ (0 : ℝ)) fun v _ ↦ negLieSup_zero_left hh hreg hsafe _]
          simp
        simp_rw [hinner0]; norm_num
      have hI_cont : ContinuousWithinAt
          (fun p : ℝ × ℝ ↦ ∫ u in (1 : ℝ)..2, negLieInner h F (p.1 * u) p.2)
          (Ici 0 ×ˢ Ici 0) (0, s₀) := by rw [ContinuousWithinAt, h00]; exact hI_tend
      have hlin_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ p.1 * (1 + p.2))
          (Ici 0 ×ˢ Ici 0) (0, s₀) := by rw [ContinuousWithinAt, zero_mul]; exact hlin
      have hsum := hlin_cont.add hI_cont
      rw [ContinuousWithinAt, Pi.add_apply, zero_mul, zero_add, h00] at hsum
      exact hsum
    · let S_open : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ici 0
      have hnhds : S_open ∈ 𝓝[Ici 0 ×ˢ Ici 0] (r₀, s₀) := by
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ioi 0 ×ˢ univ, ?_, ?_⟩
        · exact (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hr₀_pos, trivial⟩
        · rintro ⟨r, s⟩ ⟨⟨hr, _⟩, ⟨_, hs⟩⟩; exact ⟨hr, hs⟩
      let rhs : ℝ × ℝ → ℝ := fun p ↦ p.1 * (1 + p.2) + (p.1 * (p.2 + 1))⁻¹ *
        (negLieDoublePrim h F (2 * p.1) (2 * (p.2 + 1)) -
          negLieDoublePrim h F (2 * p.1) (p.2 + 1) -
          negLieDoublePrim h F p.1 (2 * (p.2 + 1)) +
          negLieDoublePrim h F p.1 (p.2 + 1))
      have heq : ∀ p ∈ S_open, γ p.1 p.2 = rhs p := fun ⟨r, s⟩ ⟨hr, hs⟩ ↦ by
        dsimp [γ, rhs]; rw [negLieDouble_eq_prim hh hFcont hr hs]
      have hFcont_dp := negLieDoublePrim_continuousOn hh hFcont
      have hcont_rhs : ContinuousWithinAt rhs S_open (r₀, s₀) := by
        have h1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ p.1 * (1 + p.2)) S_open (r₀, s₀) :=
          (continuous_fst.mul (continuous_const.add continuous_snd)).continuousWithinAt
        have hden : r₀ * (s₀ + 1) ≠ 0 := mul_ne_zero hr₀_pos.ne' (by linarith)
        have hinv : ContinuousWithinAt (fun p : ℝ × ℝ ↦ (p.1 * (p.2 + 1))⁻¹) S_open (r₀, s₀) :=
          ((continuous_fst.mul (continuous_snd.add continuous_const)).continuousWithinAt).inv₀ hden
        have h21 : ContinuousWithinAt
            (fun p : ℝ × ℝ ↦ negLieDoublePrim h F (2 * p.1) (2 * (p.2 + 1))) S_open (r₀, s₀) :=
          (hFcont_dp.comp (s := S_open)
            (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (2 * p.1, 2 * (p.2 + 1))) (by fun_prop))
            fun p hp ↦ ⟨mem_Ici.mpr (by linarith [mem_Ioi.mp (mem_prod.mp hp).1]),
              mem_Ici.mpr (by linarith [mem_Ici.mp (mem_prod.mp hp).2])⟩)
            (r₀, s₀) ⟨hr₀_pos, hs₀⟩
        have h22 : ContinuousWithinAt
            (fun p : ℝ × ℝ ↦ negLieDoublePrim h F (2 * p.1) (p.2 + 1)) S_open (r₀, s₀) :=
          (hFcont_dp.comp (s := S_open)
            (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (2 * p.1, p.2 + 1)) (by fun_prop))
            fun p hp ↦ ⟨mem_Ici.mpr (by linarith [mem_Ioi.mp (mem_prod.mp hp).1]),
              mem_Ici.mpr (by linarith [mem_Ici.mp (mem_prod.mp hp).2])⟩)
            (r₀, s₀) ⟨hr₀_pos, hs₀⟩
        have h12 : ContinuousWithinAt
            (fun p : ℝ × ℝ ↦ negLieDoublePrim h F p.1 (2 * (p.2 + 1))) S_open (r₀, s₀) :=
          (hFcont_dp.comp (s := S_open)
            (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.1, 2 * (p.2 + 1))) (by fun_prop))
            fun p hp ↦ ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp (mem_prod.mp hp).1)),
              mem_Ici.mpr (by linarith [mem_Ici.mp (mem_prod.mp hp).2])⟩)
            (r₀, s₀) ⟨hr₀_pos, hs₀⟩
        have h11 : ContinuousWithinAt
            (fun p : ℝ × ℝ ↦ negLieDoublePrim h F p.1 (p.2 + 1)) S_open (r₀, s₀) :=
          (hFcont_dp.comp (s := S_open)
            (Continuous.continuousOn (f := fun p : ℝ × ℝ ↦ (p.1, p.2 + 1)) (by fun_prop))
            fun p hp ↦ ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp (mem_prod.mp hp).1)),
              mem_Ici.mpr (by linarith [mem_Ici.mp (mem_prod.mp hp).2])⟩)
            (r₀, s₀) ⟨hr₀_pos, hs₀⟩
        exact h1.add (hinv.mul (((h21.sub h22).sub h12).add h11))
      exact (hcont_rhs.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun p hp ↦ heq p hp) (heq (r₀, s₀) ⟨hr₀_pos, hs₀⟩)
  have hγ_class : IsClassKK γ := by
    refine ⟨hγ_cont, fun s hs ↦ ⟨⟨?_, hγ_zero s hs, hγ_mono_r s hs⟩, hγ_atTop s hs⟩,
      hγ_mono_s, hγ_strict_s⟩
    exact (hγ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, hs⟩)
  refine IsECBF.of_controller hh hγ_class k hk fun x hx ↦ ?_
  have hhx : 0 ≤ h x := (mem_safeSet_iff h x).mp hx
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  have hψ_le : negLieSup h F (h x) ‖x‖ ≤ γ (h x) ‖x‖ := by
    have h1 : negLieSup h F (h x) ‖x‖ ≤
        ∫ u in (1 : ℝ)..2, negLieInner h F (h x * u) ‖x‖ := by
      have hle := intervalIntegral.integral_mono_on (f := fun _ ↦ negLieSup h F (h x) ‖x‖)
        (g := fun u ↦ negLieInner h F (h x * u) ‖x‖) one_le_two intervalIntegrable_const
        (intervalIntegrable_negLieInner_mul hh hFcont hhx hnx 1 2) fun u hu ↦ by
          have hle_v := intervalIntegral.integral_mono_on
            (f := fun _ ↦ negLieSup h F (h x) ‖x‖)
            (g := fun v ↦ negLieSup h F (h x * u) ((‖x‖ + 1) * v)) one_le_two
            intervalIntegrable_const
            (intervalIntegrable_negLieSup_mul_right hh hFcont (by linarith) _ 1 2) fun v hv ↦
              negLieSup_mono hh hFcont (le_mul_of_one_le_right hhx hu.1)
                (by nlinarith [hv.1, hnx])
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hle_v
          norm_num at hle_v
          exact hle_v
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      norm_num at hle
      exact hle
    have hmul_nn : 0 ≤ h x * (1 + ‖x‖) := mul_nonneg hhx (by linarith)
    dsimp [γ]; linarith
  have htarget : -lieDeriv F h x ≤ γ (h x) ‖x‖ :=
    (neg_lieDeriv_le_negLieSup hh hFcont hx).trans hψ_le
  have hle_neg : -γ (h x) ‖x‖ ≤ lieDeriv F h x := neg_le.mp htarget
  simpa only [F, lieDeriv_def] using hle_neg

end ConverseSafety

end Dynamics
