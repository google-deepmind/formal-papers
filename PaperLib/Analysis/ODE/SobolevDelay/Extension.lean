module

public import PaperLib.Analysis.ODE.SobolevDelay.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Almost Uniform Lipschitz Extensions and Hilbert Projections in Interval `H¹`

Almost uniform Lipschitz regularity on bounded weak-derivative slices $V_\alpha$, continuous
$C^0$-radial retraction extensions from $C^0$-neighborhoods, Hilbert closest-point projections
onto nonempty closed convex subsets with fixed-slice global Lipschitz extensions, and sharpness
counterexamples showing that global Lipschitz extension fails across all slices simultaneously.

## Main declarations

* Almost uniform Lipschitz regularity: `ODE.IsAlmostUniformlyLipschitz`,
  `ODE.IsAlmostUniformlyLipschitzOn`, `ODE.isAlmostUniformlyLipschitz_def`,
  `ODE.isAlmostUniformlyLipschitz_iff`, `ODE.isAlmostUniformlyLipschitzOn_def`,
  `ODE.isAlmostUniformlyLipschitzOn_iff`, `ODE.IsAlmostUniformlyLipschitz.continuousOn`,
  `ODE.IsAlmostUniformlyLipschitz.continuous_eval`,
  `ODE.IsAlmostUniformlyLipschitz.lipschitzOnWith`, `ODE.IsAlmostUniformlyLipschitz.mono`,
  `ODE.IsAlmostUniformlyLipschitzOn.continuousOn`, `ODE.IsAlmostUniformlyLipschitzOn.continuous`,
  `ODE.IsAlmostUniformlyLipschitzOn.lipschitzOnWith`, `ODE.IsAlmostUniformlyLipschitzOn.mono`,
  `ODE.IsAlmostUniformlyLipschitzOn.to_isAlmostUniformlyLipschitz`, algebraic closure (`zero`,
  `const`, `add`, `sub`, `neg`, `const_smul`).
* $C^0$ balls & radial retraction extension: `ODE.c0Ball`, `ODE.c0ClosedBall`,
  `ODE.mem_c0Ball_iff`, `ODE.mem_c0ClosedBall_iff`, `ODE.isOpen_c0Ball`,
  `ODE.isClosed_c0ClosedBall`, `ODE.convex_c0ClosedBall`, `ODE.c0ClosedBall_subset_c0Ball`,
  `ODE.c0Ball_mem_nhds`, `ODE.c0RadialRetract`, `ODE.c0RadialRetract_def`,
  `ODE.dist_rep_c0RadialRetract_le`, `ODE.c0RadialRetract_mem_c0ClosedBall`,
  `ODE.c0RadialRetract_mem_c0Ball`, `ODE.c0RadialRetract_eq_self`,
  `ODE.continuous_c0RadialRetract`, `ODE.hasBoundedWeakDerivVec_c0RadialRetract`,
  `ODE.norm_c0RadialRetract_sub_le`, `ODE.lipschitzOnWith_c0RadialRetract`,
  `ODE.isAlmostUniformlyLipschitzOn_comp_c0RadialRetract`,
  `ODE.exists_almostUniformlyLipschitz_extension`.
* Hilbert closest-point projection & fixed-$\alpha$ extension: `ODE.hilbertConvexProj`,
  `ODE.hilbertConvexProj_def`, `ODE.hilbertConvexProj_mem`,
  `ODE.norm_sub_hilbertConvexProj_eq_iInf`, `ODE.inner_sub_hilbertConvexProj_nonpos`,
  `ODE.hilbertConvexProj_eq_self`, `ODE.hilbertConvexProj_idem`,
  `ODE.hilbertConvexProj_eq_iff`, `ODE.lipschitzWith_one_hilbertConvexProj`,
  `ODE.continuous_hilbertConvexProj`, `ODE.exists_lipschitzWith_fixedBoundedDeriv_extension`.
* Sharpness & non-vacuity witnesses: `ODE.stateDelayEval`, `ODE.stateDelayEvalVec`,
  `ODE.isAlmostUniformlyLipschitzOn_stateDelayEvalVec`,
  `ODE.isAlmostUniformlyLipschitz_stateDelayEvalVec`,
  `ODE.not_exists_globalLipschitz_extension_all_boundedDeriv`,
  `ODE.not_exists_globalLipschitz_extension_all_boundedDerivVec`, `ODE.sqrtEvalVec`,
  `ODE.not_isAlmostUniformlyLipschitzOn_sqrtEvalVec`,
  `ODE.not_isAlmostUniformlyLipschitz_sqrtEvalVec`.

## References

* Bernhard Aigner, Marcus Waurick, *A simple way to well-posedness in $H^{1}$ of a delay
  differential equation from cell biology*, arXiv:2406.06630 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology
namespace ODE

local instance instSobolevDelayExtensionIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. Almost Uniform Lipschitz Continuity -/

section AlmostUniformLipschitz

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A time-dependent vector field `G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ` is almost uniformly
Lipschitz on `[0, T]` if `(t, u) ↦ G t u` is continuous on `[0, T] × univ` and for every
`α > 0`, `G t` is uniformly Lipschitz on `{u | HasBoundedWeakDerivVec α u}` across
`t ∈ [0, T]`. -/
@[expose] def IsAlmostUniformlyLipschitz (h T : ℝ)
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) ∧
    ∀ α : ℝ, 0 < α →
      ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (G t) {u | HasBoundedWeakDerivVec α u}

/-- A map `f : IntervalH1Vec ι (-h) 0 → κ → ℝ` is almost uniformly Lipschitz on `U` if it is
continuous on `U` and Lipschitz on `U ∩ {u | HasBoundedWeakDerivVec α u}` for every `α > 0`. -/
@[expose] def IsAlmostUniformlyLipschitzOn (h : ℝ) (U : Set (IntervalH1Vec ι (-h) 0))
    (f : IntervalH1Vec ι (-h) 0 → κ → ℝ) : Prop :=
  ContinuousOn f U ∧
    ∀ α : ℝ, 0 < α →
      ∃ L : ℝ≥0, LipschitzOnWith L f (U ∩ {u | HasBoundedWeakDerivVec α u})

/-- Unfolding identity for `ODE.IsAlmostUniformlyLipschitz`. -/
theorem isAlmostUniformlyLipschitz_def (h T : ℝ)
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsAlmostUniformlyLipschitz h T G =
      (ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) ∧
        ∀ α : ℝ, 0 < α →
          ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (G t) {u | HasBoundedWeakDerivVec α u}) :=
  rfl

/-- Logical equivalence unfolding `ODE.IsAlmostUniformlyLipschitz`. -/
@[grind =] theorem isAlmostUniformlyLipschitz_iff (h T : ℝ)
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsAlmostUniformlyLipschitz h T G ↔
      ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) ∧
        ∀ α : ℝ, 0 < α →
          ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (G t) {u | HasBoundedWeakDerivVec α u} :=
  Iff.rfl

/-- Unfolding identity for `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem isAlmostUniformlyLipschitzOn_def (h : ℝ) (U : Set (IntervalH1Vec ι (-h) 0))
    (f : IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsAlmostUniformlyLipschitzOn h U f =
      (ContinuousOn f U ∧
        ∀ α : ℝ, 0 < α →
          ∃ L : ℝ≥0, LipschitzOnWith L f (U ∩ {u | HasBoundedWeakDerivVec α u})) :=
  rfl

/-- Logical equivalence unfolding `ODE.IsAlmostUniformlyLipschitzOn`. -/
@[grind =] theorem isAlmostUniformlyLipschitzOn_iff (h : ℝ) (U : Set (IntervalH1Vec ι (-h) 0))
    (f : IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsAlmostUniformlyLipschitzOn h U f ↔
      ContinuousOn f U ∧
        ∀ α : ℝ, 0 < α →
          ∃ L : ℝ≥0, LipschitzOnWith L f (U ∩ {u | HasBoundedWeakDerivVec α u}) :=
  Iff.rfl

section TimeDependentAPI

variable {h T : ℝ} {G G₁ G₂ : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}

/-- Joint continuity on `[0, T] × IntervalH1Vec ι (-h) 0` from `ODE.IsAlmostUniformlyLipschitz`.
-/
theorem IsAlmostUniformlyLipschitz.continuousOn (hG : IsAlmostUniformlyLipschitz h T G) :
    ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) :=
  hG.1

/-- Spatial continuity of `G t` for each `t ∈ [0, T]` from `ODE.IsAlmostUniformlyLipschitz`. -/
theorem IsAlmostUniformlyLipschitz.continuous_eval (hG : IsAlmostUniformlyLipschitz h T G)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (G t) :=
  continuousOn_univ.mp <|
    hG.1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ ↦ mk_mem_prod ht (mem_univ _)

/-- Uniform Lipschitz bound on the slice `{u | HasBoundedWeakDerivVec α u}` for arbitrary `α : ℝ`
(via the inclusion `V_α ⊆ V_{max α 1}`). -/
theorem IsAlmostUniformlyLipschitz.lipschitzOnWith (hG : IsAlmostUniformlyLipschitz h T G)
    (α : ℝ) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith L (G t) {u | HasBoundedWeakDerivVec α u} := by
  have hmax : 0 < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
  obtain ⟨L, hL⟩ := hG.2 (max α 1) hmax
  refine ⟨L, fun t ht ↦ (hL t ht).mono fun u hu ↦ ?_⟩
  exact hasBoundedWeakDerivVec_mono (le_max_left α 1) hu

/-- Monotonicity of `ODE.IsAlmostUniformlyLipschitz` under shrinking `[0, T'] ⊆ [0, T]`. -/
theorem IsAlmostUniformlyLipschitz.mono {T' : ℝ} (hG : IsAlmostUniformlyLipschitz h T G)
    (hTT' : T' ≤ T) : IsAlmostUniformlyLipschitz h T' G := by
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hTT'
  refine ⟨hG.1.mono (prod_mono_left hsub), fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hG.2 α hα
  exact ⟨L, fun t ht ↦ hL t (hsub ht)⟩

/-- Constant-in-time vector fields on `[0, T]` are `ODE.IsAlmostUniformlyLipschitz`. -/
theorem isAlmostUniformlyLipschitz_const (h T : ℝ) (c : κ → ℝ) :
    IsAlmostUniformlyLipschitz h T
      (fun (_ : ℝ) (_ : IntervalH1Vec ι (-h) 0) ↦ c) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩⟩

/-- Zero vector field is `ODE.IsAlmostUniformlyLipschitz`. -/
theorem isAlmostUniformlyLipschitz_zero (h T : ℝ) :
    IsAlmostUniformlyLipschitz h T
      (0 : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :=
  isAlmostUniformlyLipschitz_const h T 0

/-- Negation preserves `ODE.IsAlmostUniformlyLipschitz`. -/
theorem IsAlmostUniformlyLipschitz.neg (hG : IsAlmostUniformlyLipschitz h T G) :
    IsAlmostUniformlyLipschitz h T (-G) := by
  refine ⟨hG.1.neg, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hG.2 α hα
  exact ⟨L, fun t ht ↦ (hL t ht).neg⟩

/-- Addition preserves `ODE.IsAlmostUniformlyLipschitz`. -/
theorem IsAlmostUniformlyLipschitz.add (hG₁ : IsAlmostUniformlyLipschitz h T G₁)
    (hG₂ : IsAlmostUniformlyLipschitz h T G₂) :
    IsAlmostUniformlyLipschitz h T (G₁ + G₂) := by
  refine ⟨hG₁.1.add hG₂.1, fun α hα ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hG₁.2 α hα
  obtain ⟨L₂, hL₂⟩ := hG₂.2 α hα
  exact ⟨L₁ + L₂, fun t ht ↦ (hL₁ t ht).add (hL₂ t ht)⟩

/-- Subtraction preserves `ODE.IsAlmostUniformlyLipschitz`. -/
theorem IsAlmostUniformlyLipschitz.sub (hG₁ : IsAlmostUniformlyLipschitz h T G₁)
    (hG₂ : IsAlmostUniformlyLipschitz h T G₂) :
    IsAlmostUniformlyLipschitz h T (G₁ - G₂) := by
  refine ⟨hG₁.1.sub hG₂.1, fun α hα ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hG₁.2 α hα
  obtain ⟨L₂, hL₂⟩ := hG₂.2 α hα
  exact ⟨L₁ + L₂, fun t ht ↦ (hL₁ t ht).sub (hL₂ t ht)⟩

/-- Scalar multiplication preserves `ODE.IsAlmostUniformlyLipschitz`. -/
theorem IsAlmostUniformlyLipschitz.const_smul (hG : IsAlmostUniformlyLipschitz h T G)
    (c : ℝ) : IsAlmostUniformlyLipschitz h T (c • G) := by
  refine ⟨hG.1.const_smul c, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hG.2 α hα
  exact ⟨‖c‖₊ * L, fun t ht ↦ (lipschitzWith_smul c).comp_lipschitzOnWith (hL t ht)⟩

end TimeDependentAPI

section AutonomousAPI

variable {h : ℝ} {U V : Set (IntervalH1Vec ι (-h) 0)}
  {f f₁ f₂ : IntervalH1Vec ι (-h) 0 → κ → ℝ}

/-- Continuity on `U` from `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.continuousOn (hf : IsAlmostUniformlyLipschitzOn h U f) :
    ContinuousOn f U :=
  hf.1

/-- Global continuity when `U = univ` from `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.continuous
    (hf : IsAlmostUniformlyLipschitzOn h univ f) : Continuous f :=
  continuousOn_univ.mp hf.1

/-- Slice Lipschitz bound on `U ∩ {u | HasBoundedWeakDerivVec α u}` for arbitrary `α : ℝ`
(via `V_α ⊆ V_{max α 1}`). -/
theorem IsAlmostUniformlyLipschitzOn.lipschitzOnWith
    (hf : IsAlmostUniformlyLipschitzOn h U f) (α : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (U ∩ {u | HasBoundedWeakDerivVec α u}) := by
  have hmax : 0 < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
  obtain ⟨L, hL⟩ := hf.2 (max α 1) hmax
  exact ⟨L, hL.mono (inter_subset_inter_right U fun _ hu ↦
    hasBoundedWeakDerivVec_mono (le_max_left α 1) hu)⟩

/-- Restriction to a subset `V ⊆ U` preserves `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.mono (hf : IsAlmostUniformlyLipschitzOn h U f)
    (hVU : V ⊆ U) : IsAlmostUniformlyLipschitzOn h V f := by
  refine ⟨hf.1.mono hVU, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf.2 α hα
  exact ⟨L, hL.mono (inter_subset_inter_left _ hVU)⟩

/-- A globally `ODE.IsAlmostUniformlyLipschitzOn` autonomous map induces a time-independent
`ODE.IsAlmostUniformlyLipschitz` field on `[0, T]` for every `T : ℝ`. -/
theorem IsAlmostUniformlyLipschitzOn.to_isAlmostUniformlyLipschitz
    (hf : IsAlmostUniformlyLipschitzOn h univ f) (T : ℝ) :
    IsAlmostUniformlyLipschitz h T (fun _ ↦ f) := by
  refine ⟨(hf.continuous.comp continuous_snd).continuousOn, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf.2 α hα
  exact ⟨L, fun _ _ ↦ by simpa only [univ_inter] using hL⟩

/-- Constant maps are `ODE.IsAlmostUniformlyLipschitzOn` on any set `U`. -/
theorem isAlmostUniformlyLipschitzOn_const (h : ℝ) (U : Set (IntervalH1Vec ι (-h) 0))
    (c : κ → ℝ) : IsAlmostUniformlyLipschitzOn h U (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- Zero map is `ODE.IsAlmostUniformlyLipschitzOn` on any set `U`. -/
theorem isAlmostUniformlyLipschitzOn_zero (h : ℝ) (U : Set (IntervalH1Vec ι (-h) 0)) :
    IsAlmostUniformlyLipschitzOn h U (0 : IntervalH1Vec ι (-h) 0 → κ → ℝ) :=
  isAlmostUniformlyLipschitzOn_const h U (0 : κ → ℝ)

/-- Negation preserves `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.neg (hf : IsAlmostUniformlyLipschitzOn h U f) :
    IsAlmostUniformlyLipschitzOn h U (-f) := by
  refine ⟨hf.1.neg, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf.2 α hα
  exact ⟨L, hL.neg⟩

/-- Addition preserves `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.add (hf₁ : IsAlmostUniformlyLipschitzOn h U f₁)
    (hf₂ : IsAlmostUniformlyLipschitzOn h U f₂) :
    IsAlmostUniformlyLipschitzOn h U (f₁ + f₂) := by
  refine ⟨hf₁.1.add hf₂.1, fun α hα ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hf₁.2 α hα
  obtain ⟨L₂, hL₂⟩ := hf₂.2 α hα
  exact ⟨L₁ + L₂, hL₁.add hL₂⟩

/-- Subtraction preserves `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.sub (hf₁ : IsAlmostUniformlyLipschitzOn h U f₁)
    (hf₂ : IsAlmostUniformlyLipschitzOn h U f₂) :
    IsAlmostUniformlyLipschitzOn h U (f₁ - f₂) := by
  refine ⟨hf₁.1.sub hf₂.1, fun α hα ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hf₁.2 α hα
  obtain ⟨L₂, hL₂⟩ := hf₂.2 α hα
  exact ⟨L₁ + L₂, hL₁.sub hL₂⟩

/-- Scalar multiplication preserves `ODE.IsAlmostUniformlyLipschitzOn`. -/
theorem IsAlmostUniformlyLipschitzOn.const_smul (hf : IsAlmostUniformlyLipschitzOn h U f)
    (c : ℝ) : IsAlmostUniformlyLipschitzOn h U (c • f) := by
  refine ⟨hf.1.const_smul c, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf.2 α hα
  exact ⟨‖c‖₊ * L, (lipschitzWith_smul c).comp_lipschitzOnWith hL⟩

end AutonomousAPI

end AlmostUniformLipschitz

/-! ### 2. $C^0$ Balls and Radial Retraction Extension -/

section C0BallsAndRadialRetract

variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- Open $C^0$-ball of radius `δ` around `Φ` in `IntervalH1Vec ι (-h) 0` (for `-h < 0`),
consisting of classes whose continuous representative on `[-h, 0]` lies within distance `< δ` of
the representative of `Φ`. -/
@[expose] def c0Ball (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    Set (IntervalH1Vec ι (-h) 0) :=
  {ψ | dist (intervalH1VecRepL hneg ψ) (intervalH1VecRepL hneg Φ) < δ}

/-- Closed $C^0$-ball of radius `δ` around `Φ` in `IntervalH1Vec ι (-h) 0` (for `-h < 0`),
consisting of classes whose continuous representative on `[-h, 0]` lies within distance `≤ δ` of
the representative of `Φ`. -/
@[expose] def c0ClosedBall (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    Set (IntervalH1Vec ι (-h) 0) :=
  {ψ | dist (intervalH1VecRepL hneg ψ) (intervalH1VecRepL hneg Φ) ≤ δ}

/-- Unfolding identity for `ODE.c0Ball`. -/
theorem c0Ball_def (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    c0Ball hneg Φ δ =
      {ψ | dist (intervalH1VecRepL hneg ψ) (intervalH1VecRepL hneg Φ) < δ} :=
  rfl

/-- Membership characterization for `ODE.c0Ball`. -/
@[simp, grind =] theorem mem_c0Ball_iff {hneg : -h < 0} {Φ ψ : IntervalH1Vec ι (-h) 0} {δ : ℝ} :
    ψ ∈ c0Ball hneg Φ δ ↔
      dist (intervalH1VecRepL hneg ψ) (intervalH1VecRepL hneg Φ) < δ :=
  Iff.rfl

/-- Unfolding identity for `ODE.c0ClosedBall`. -/
theorem c0ClosedBall_def (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    c0ClosedBall hneg Φ δ =
      {ψ | dist (intervalH1VecRepL hneg ψ) (intervalH1VecRepL hneg Φ) ≤ δ} :=
  rfl

/-- Membership characterization for `ODE.c0ClosedBall`. -/
@[simp, grind =] theorem mem_c0ClosedBall_iff {hneg : -h < 0} {Φ ψ : IntervalH1Vec ι (-h) 0}
    {δ : ℝ} :
    ψ ∈ c0ClosedBall hneg Φ δ ↔
      dist (intervalH1VecRepL hneg ψ) (intervalH1VecRepL hneg Φ) ≤ δ :=
  Iff.rfl

/-- `ODE.c0Ball hneg Φ δ` is open in `IntervalH1Vec ι (-h) 0`. -/
theorem isOpen_c0Ball (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    IsOpen (c0Ball hneg Φ δ) := by
  have heq : c0Ball hneg Φ δ =
      (intervalH1VecRepL hneg) ⁻¹' Metric.ball (intervalH1VecRepL hneg Φ) δ := by
    ext ψ; simp only [mem_c0Ball_iff, mem_preimage, Metric.mem_ball]
  rw [heq]
  exact Metric.isOpen_ball.preimage (intervalH1VecRepL hneg).continuous

/-- `ODE.c0ClosedBall hneg Φ δ` is closed in `IntervalH1Vec ι (-h) 0`. -/
theorem isClosed_c0ClosedBall (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    IsClosed (c0ClosedBall hneg Φ δ) := by
  have heq : c0ClosedBall hneg Φ δ =
      (intervalH1VecRepL hneg) ⁻¹' Metric.closedBall (intervalH1VecRepL hneg Φ) δ := by
    ext ψ; simp only [mem_c0ClosedBall_iff, mem_preimage, Metric.mem_closedBall]
  rw [heq]
  exact Metric.isClosed_closedBall.preimage (intervalH1VecRepL hneg).continuous

/-- `ODE.c0ClosedBall hneg Φ δ` is convex in `IntervalH1Vec ι (-h) 0`. -/
theorem convex_c0ClosedBall (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ) :
    Convex ℝ (c0ClosedBall hneg Φ δ) := by
  have heq : c0ClosedBall hneg Φ δ =
      (intervalH1VecRepL hneg) ⁻¹' Metric.closedBall (intervalH1VecRepL hneg Φ) δ := by
    ext ψ; simp only [mem_c0ClosedBall_iff, mem_preimage, Metric.mem_closedBall]
  rw [heq]
  exact (convex_closedBall (intervalH1VecRepL hneg Φ) δ).linear_preimage
    (intervalH1VecRepL hneg).toLinearMap

/-- Every closed $C^0$-ball of radius `r < δ` lies inside the open $C^0$-ball of radius `δ`. -/
theorem c0ClosedBall_subset_c0Ball (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {r δ : ℝ}
    (hr : r < δ) : c0ClosedBall hneg Φ r ⊆ c0Ball hneg Φ δ :=
  fun _ hψ ↦ (mem_c0ClosedBall_iff.mp hψ).trans_lt hr

/-- When `0 < δ`, the open $C^0$-ball around `Φ` is a neighborhood of `Φ`. -/
theorem c0Ball_mem_nhds (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ} (hδ : 0 < δ) :
    c0Ball hneg Φ δ ∈ 𝓝 Φ :=
  (isOpen_c0Ball hneg Φ δ).mem_nhds (by simpa only [mem_c0Ball_iff, dist_self] using hδ)

/-- Center membership in `ODE.c0ClosedBall` for `0 ≤ δ`. -/
theorem self_mem_c0ClosedBall (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Φ ∈ c0ClosedBall hneg Φ δ := by
  simpa only [mem_c0ClosedBall_iff, dist_self] using hδ

/-- Radial $C^0$-retraction onto the closed $C^0$-ball of radius `δ / 2` around `Φ`:
`Φ + ((δ / 2) / max ‖rep ψ - rep Φ‖ (δ / 2)) • (ψ - Φ)`. -/
@[expose] def c0RadialRetract (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ)
    (ψ : IntervalH1Vec ι (-h) 0) : IntervalH1Vec ι (-h) 0 :=
  Φ + ((δ / 2) / max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)) •
    (ψ - Φ)

/-- Unfolding identity for `ODE.c0RadialRetract`. -/
theorem c0RadialRetract_def (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) (δ : ℝ)
    (ψ : IntervalH1Vec ι (-h) 0) :
    c0RadialRetract hneg Φ δ ψ =
      Φ + ((δ / 2) / max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)) •
        (ψ - Φ) :=
  rfl

private lemma c0RadialRetract_eq_convex_comb (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0)
    (δ : ℝ) (ψ : IntervalH1Vec ι (-h) 0) :
    c0RadialRetract hneg Φ δ ψ =
      (1 - (δ / 2) / max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)) • Φ +
        ((δ / 2) / max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)) • ψ := by
  rw [c0RadialRetract_def]
  match_scalars <;> ring

/-- For `0 < δ`, the representative of `c0RadialRetract hneg Φ δ ψ` stays within distance `δ / 2`
of the representative of `Φ`. -/
theorem dist_rep_c0RadialRetract_le (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ}
    (hδ : 0 < δ) (ψ : IntervalH1Vec ι (-h) 0) :
    dist (intervalH1VecRepL hneg (c0RadialRetract hneg Φ δ ψ)) (intervalH1VecRepL hneg Φ) ≤
      δ / 2 := by
  set r := ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖
  set m := max r (δ / 2)
  set θ := (δ / 2) / m
  have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hδ) (le_max_right _ _)
  have hθ_nn : 0 ≤ θ := div_nonneg (half_pos hδ).le hm_pos.le
  rw [dist_eq_norm, c0RadialRetract_def, map_add, map_smul, map_sub, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ_nn]
  calc θ * r = (δ / 2) * (r / m) := by dsimp only [θ]; ring
    _ ≤ (δ / 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hm_pos).mpr (le_max_left _ _)) (half_pos hδ).le
    _ = δ / 2 := mul_one _

/-- For `0 < δ`, `ODE.c0RadialRetract` maps every class into `c0ClosedBall hneg Φ (δ / 2)`. -/
theorem c0RadialRetract_mem_c0ClosedBall (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ}
    (hδ : 0 < δ) (ψ : IntervalH1Vec ι (-h) 0) :
    c0RadialRetract hneg Φ δ ψ ∈ c0ClosedBall hneg Φ (δ / 2) :=
  dist_rep_c0RadialRetract_le hneg Φ hδ ψ

/-- For `0 < δ`, `ODE.c0RadialRetract` maps every class into `c0Ball hneg Φ δ`. -/
theorem c0RadialRetract_mem_c0Ball (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ}
    (hδ : 0 < δ) (ψ : IntervalH1Vec ι (-h) 0) :
    c0RadialRetract hneg Φ δ ψ ∈ c0Ball hneg Φ δ :=
  c0ClosedBall_subset_c0Ball hneg Φ (half_lt_self hδ)
    (c0RadialRetract_mem_c0ClosedBall hneg Φ hδ ψ)

/-- For `0 < δ`, `ODE.c0RadialRetract` fixes every `ψ ∈ c0ClosedBall hneg Φ (δ / 2)`. -/
theorem c0RadialRetract_eq_self (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ}
    (hδ : 0 < δ) {ψ : IntervalH1Vec ι (-h) 0} (hψ : ψ ∈ c0ClosedBall hneg Φ (δ / 2)) :
    c0RadialRetract hneg Φ δ ψ = ψ := by
  have hle : ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ ≤ δ / 2 := by
    simpa only [mem_c0ClosedBall_iff, dist_eq_norm] using hψ
  rw [c0RadialRetract_def, max_eq_right hle, div_self (half_pos hδ).ne', one_smul,
    add_sub_cancel]

/-- For `0 < δ`, `ODE.c0RadialRetract` is continuous on `IntervalH1Vec ι (-h) 0`. -/
theorem continuous_c0RadialRetract (hneg : -h < 0) (Φ : IntervalH1Vec ι (-h) 0) {δ : ℝ}
    (hδ : 0 < δ) : Continuous (c0RadialRetract hneg Φ δ) := by
  have hr : Continuous (fun ψ : IntervalH1Vec ι (-h) 0 ↦
      ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖) :=
    ((intervalH1VecRepL hneg).continuous.sub continuous_const).norm
  have hm : Continuous (fun ψ : IntervalH1Vec ι (-h) 0 ↦
      max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)) :=
    hr.max continuous_const
  have hm_ne : ∀ ψ : IntervalH1Vec ι (-h) 0,
      max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2) ≠ 0 := fun ψ ↦
    (lt_of_lt_of_le (half_pos hδ) (le_max_right _ _)).ne'
  have hθ : Continuous (fun ψ : IntervalH1Vec ι (-h) 0 ↦
      (δ / 2) / max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)) :=
    continuous_const.div hm hm_ne
  exact Continuous.add continuous_const
    (Continuous.smul hθ (continuous_id.sub continuous_const))

/-- For `0 < δ`, if `Φ ∈ V_{α₀}` and `ψ ∈ V_α`, then `c0RadialRetract hneg Φ δ ψ ∈ V_{max α₀ α}`.
-/
theorem hasBoundedWeakDerivVec_c0RadialRetract (hneg : -h < 0) {Φ : IntervalH1Vec ι (-h) 0}
    {δ α₀ α : ℝ} (hδ : 0 < δ) (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    {ψ : IntervalH1Vec ι (-h) 0} (hψ : HasBoundedWeakDerivVec α ψ) :
    HasBoundedWeakDerivVec (max α₀ α) (c0RadialRetract hneg Φ δ ψ) := by
  set m := max ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖ (δ / 2)
  have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hδ) (le_max_right _ _)
  have hθ₀ : 0 ≤ (δ / 2) / m := div_nonneg (half_pos hδ).le hm_pos.le
  have hθ₁ : (δ / 2) / m ≤ 1 := (div_le_one hm_pos).mpr (le_max_right _ _)
  rw [c0RadialRetract_eq_convex_comb]
  exact hasBoundedWeakDerivVec_convex_comb hθ₀ hθ₁ hΦ hψ

private lemma l2_value_sq_integral_le_of_rep_norm {u : IntervalH1Vec ι (-h) 0}
    (hneg : -h < 0) (i : ι) :
    ∫ s in Ioo (-h) 0, TauCeti.W1p.value (u i) s ^ 2 ≤
      h * ‖intervalH1VecRepL hneg u‖ ^ 2 := by
  have hpos : 0 < h := by linarith
  have hsub : ∀ s ∈ Ioo (-h) 0,
      TauCeti.W1p.intervalRepresentativeL hneg (u i) (projIcc (-h) 0 hneg.le s) ^ 2 ≤
        ‖intervalH1VecRepL hneg u‖ ^ 2 := fun s _ ↦ by
    have hpt := (intervalH1VecRepL hneg u).norm_coe_le_norm (projIcc (-h) 0 hneg.le s)
    have hpi : |TauCeti.W1p.intervalRepresentativeL hneg (u i) (projIcc (-h) 0 hneg.le s)| ≤
        ‖intervalH1VecRepL hneg u (projIcc (-h) 0 hneg.le s)‖ := by
      simpa only [intervalH1VecRepL_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (intervalH1VecRepL hneg u (projIcc (-h) 0 hneg.le s)) i
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpi.trans hpt) 2
  have hv_int : Integrable (fun s ↦ TauCeti.W1p.value (u i) s ^ 2)
      (volume.restrict (Ioo (-h) 0)) := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (TauCeti.W1p.value (u i))).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.value (u i)))
  have hfin : volume (Ioo (-h) 0) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hint_rep : IntegrableOn
      (fun s ↦ TauCeti.W1p.intervalRepresentativeL hneg (u i) (projIcc (-h) 0 hneg.le s) ^ 2)
      (Ioo (-h) 0) volume := by
    refine hv_int.congr ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hneg (u i)] with s hs
    simp only [Opens.coe_mk] at hs ⊢; rw [hs]
  have hae_eq : ∫ s in Ioo (-h) 0, TauCeti.W1p.value (u i) s ^ 2 =
      ∫ s in Ioo (-h) 0,
        TauCeti.W1p.intervalRepresentativeL hneg (u i) (projIcc (-h) 0 hneg.le s) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hneg (u i)] with s hs
    simp only [Opens.coe_mk] at hs ⊢; rw [hs]
  rw [hae_eq]
  refine (setIntegral_mono_on hint_rep (integrableOn_const hfin) measurableSet_Ioo hsub).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, zero_sub, neg_neg,
    ENNReal.toReal_ofReal hpos.le]

omit [Fintype ι] in
private lemma l2_gradient_sq_integral_le_of_bounded {u : IntervalH1 (-h) 0}
    (hneg : -h < 0) {β : ℝ} (hu : HasBoundedWeakDeriv β u) :
    ∫ s in Ioo (-h) 0, TauCeti.W1p.gradient u s ^ 2 ≤ h * β ^ 2 := by
  have hpos : 0 < h := by linarith
  have hg_int : Integrable (fun s ↦ TauCeti.W1p.gradient u s ^ 2)
      (volume.restrict (Ioo (-h) 0)) := by
    have hmem := Lp.memLp (TauCeti.W1p.gradient u)
    simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hfin : volume (Ioo (-h) 0) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hbd : ∀ᵐ s ∂(volume.restrict (Ioo (-h) 0)),
      TauCeti.W1p.gradient u s ^ 2 ≤ β ^ 2 := by
    filter_upwards [hasBoundedWeakDeriv_iff.mp hu] with s hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  refine (setIntegral_mono_ae_restrict hg_int (integrableOn_const hfin) hbd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, zero_sub, neg_neg,
    ENNReal.toReal_ofReal hpos.le]

private lemma norm_sub_le_of_hasBoundedWeakDerivVec {u Φ : IntervalH1Vec ι (-h) 0}
    (hneg : -h < 0) {α₀ α : ℝ} (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    (hu : HasBoundedWeakDerivVec α u) :
    ‖u - Φ‖ ≤
      Real.sqrt (h * (Fintype.card ι : ℝ)) *
        (‖intervalH1VecRepL hneg u - intervalH1VecRepL hneg Φ‖ + (max α₀ 0 + max α 0)) := by
  have hpos : 0 < h := by linarith
  have hΦ' : HasBoundedWeakDerivVec (max α₀ 0) Φ :=
    hasBoundedWeakDerivVec_mono (le_max_left α₀ 0) hΦ
  have hu' : HasBoundedWeakDerivVec (max α 0) u :=
    hasBoundedWeakDerivVec_mono (le_max_left α 0) hu
  have hsub : HasBoundedWeakDerivVec (max α₀ 0 + max α 0) (u - Φ) :=
    add_comm (max α 0) (max α₀ 0) ▸ hasBoundedWeakDerivVec_sub hu' hΦ'
  have hβ : 0 ≤ max α₀ 0 + max α 0 := add_nonneg (le_max_right α₀ 0) (le_max_right α 0)
  set r := ‖intervalH1VecRepL hneg u - intervalH1VecRepL hneg Φ‖
  set B := max α₀ 0 + max α 0
  have hsq_sum : ‖u - Φ‖ ^ 2 ≤ h * (Fintype.card ι : ℝ) * (r ^ 2 + B ^ 2) := by
    rw [norm_sq_intervalH1Vec]
    calc ∑ i : ι, ‖(u - Φ) i‖ ^ 2
        = ∑ i : ι, ((∫ s in Ioo (-h) 0, TauCeti.W1p.value ((u - Φ) i) s ^ 2) +
            (∫ s in Ioo (-h) 0, TauCeti.W1p.gradient ((u - Φ) i) s ^ 2)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hv : Integrable (fun s ↦ TauCeti.W1p.value ((u - Φ) i) s ^ 2)
              (volume.restrict (Ioo (-h) 0)) := by
            simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
              (memLp_two_iff_integrable_sq_norm
                (Lp.memLp (TauCeti.W1p.value ((u - Φ) i))).aestronglyMeasurable).mp
                (Lp.memLp (TauCeti.W1p.value ((u - Φ) i)))
          have hg : Integrable (fun s ↦ TauCeti.W1p.gradient ((u - Φ) i) s ^ 2)
              (volume.restrict (Ioo (-h) 0)) := by
            have hmem := Lp.memLp (TauCeti.W1p.gradient ((u - Φ) i))
            simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
              (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
          exact (TauCeti.W1p.norm_sq_eq_setIntegral_Ioo _).trans (integral_add hv hg)
      _ ≤ ∑ _i : ι, (h * r ^ 2 + h * B ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ∫ s in Ioo (-h) 0, TauCeti.W1p.value ((u - Φ) i) s ^ 2 ≤ h * r ^ 2 := by
            simpa only [r, map_sub] using l2_value_sq_integral_le_of_rep_norm (u := u - Φ) hneg i
          exact add_le_add h1 (l2_gradient_sq_integral_le_of_bounded hneg (hsub i))
      _ = h * (Fintype.card ι : ℝ) * (r ^ 2 + B ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsq_rhs : ‖u - Φ‖ ^ 2 ≤ (Real.sqrt (h * (Fintype.card ι : ℝ)) * (r + B)) ^ 2 := by
    have hr_nn : 0 ≤ r := norm_nonneg _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq_sum.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_rhs

/-- Quantitative $H^1$-Lipschitz estimate for `ODE.c0RadialRetract` on `V_α` when `Φ ∈ V_{α₀}` and
`0 < δ`. -/
theorem norm_c0RadialRetract_sub_le (hneg : -h < 0) {Φ : IntervalH1Vec ι (-h) 0} {δ α₀ α : ℝ}
    (hδ : 0 < δ) (hΦ : HasBoundedWeakDerivVec α₀ Φ) {ψ₁ ψ₂ : IntervalH1Vec ι (-h) 0}
    (hψ₂ : HasBoundedWeakDerivVec α ψ₂) :
    ‖c0RadialRetract hneg Φ δ ψ₁ - c0RadialRetract hneg Φ δ ψ₂‖ ≤
      (1 + TauCeti.sobolevIntervalConst h * Real.sqrt (h * (Fintype.card ι : ℝ)) *
        (1 + (max α₀ 0 + max α 0) / (δ / 2))) * ‖ψ₁ - ψ₂‖ := by
  have hpos : 0 < h := by linarith
  let r : IntervalH1Vec ι (-h) 0 → ℝ :=
    fun ψ ↦ ‖intervalH1VecRepL hneg ψ - intervalH1VecRepL hneg Φ‖
  let m : IntervalH1Vec ι (-h) 0 → ℝ := fun ψ ↦ max (r ψ) (δ / 2)
  let θ : IntervalH1Vec ι (-h) 0 → ℝ := fun ψ ↦ (δ / 2) / m ψ
  have hm_pos : ∀ ψ, 0 < m ψ := fun ψ ↦ lt_of_lt_of_le (half_pos hδ) (le_max_right _ _)
  have hm_ge : ∀ ψ, δ / 2 ≤ m ψ := fun ψ ↦ le_max_right _ _
  have hθ_nn : ∀ ψ, 0 ≤ θ ψ := fun ψ ↦ div_nonneg (half_pos hδ).le (hm_pos ψ).le
  have hθ_le : ∀ ψ, θ ψ ≤ 1 := fun ψ ↦ (div_le_one (hm_pos ψ)).mpr (le_max_right _ _)
  have hdiff_id :
      c0RadialRetract hneg Φ δ ψ₁ - c0RadialRetract hneg Φ δ ψ₂ =
        θ ψ₁ • (ψ₁ - ψ₂) + (θ ψ₁ - θ ψ₂) • (ψ₂ - Φ) := by
    rw [c0RadialRetract_def, c0RadialRetract_def]; dsimp only [θ, m, r]; module
  have htri : ‖c0RadialRetract hneg Φ δ ψ₁ - c0RadialRetract hneg Φ δ ψ₂‖ ≤
      ‖ψ₁ - ψ₂‖ + |θ ψ₁ - θ ψ₂| * ‖ψ₂ - Φ‖ := by
    rw [hdiff_id]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ_nn ψ₁)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ_le ψ₁)
    · rw [norm_smul, Real.norm_eq_abs]
  have hr_lip : |r ψ₂ - r ψ₁| ≤ TauCeti.sobolevIntervalConst h * ‖ψ₁ - ψ₂‖ := by
    have h1 : |r ψ₂ - r ψ₁| ≤
        ‖(intervalH1VecRepL hneg ψ₂ - intervalH1VecRepL hneg Φ) -
          (intervalH1VecRepL hneg ψ₁ - intervalH1VecRepL hneg Φ)‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : (intervalH1VecRepL hneg ψ₂ - intervalH1VecRepL hneg Φ) -
        (intervalH1VecRepL hneg ψ₁ - intervalH1VecRepL hneg Φ) =
        -(intervalH1VecRepL hneg (ψ₁ - ψ₂)) := by rw [map_sub]; abel
    rw [h2, norm_neg] at h1
    refine h1.trans ?_
    simpa only [sub_neg_eq_add, zero_add] using norm_intervalH1VecRepL_le hneg (ψ₁ - ψ₂)
  have hθ_lip : |θ ψ₁ - θ ψ₂| ≤
      (TauCeti.sobolevIntervalConst h / m ψ₂) * ‖ψ₁ - ψ₂‖ := by
    have hdiv_eq : θ ψ₁ - θ ψ₂ = (δ / 2) * (m ψ₂ - m ψ₁) / (m ψ₁ * m ψ₂) := by
      dsimp only [θ]
      have h1 := (hm_pos ψ₁).ne'
      have h2 := (hm_pos ψ₂).ne'
      field_simp
    have hm_lip : |m ψ₂ - m ψ₁| ≤ |r ψ₂ - r ψ₁| := by
      simpa only [m] using abs_max_sub_max_le_abs (r ψ₂) (r ψ₁) (δ / 2)
    rw [hdiv_eq, abs_div, abs_mul, abs_mul, abs_of_pos (half_pos hδ),
      abs_of_pos (hm_pos ψ₁), abs_of_pos (hm_pos ψ₂)]
    calc ((δ / 2) * |m ψ₂ - m ψ₁|) / (m ψ₁ * m ψ₂)
        = ((δ / 2) / m ψ₁) * (|m ψ₂ - m ψ₁| / m ψ₂) := by ring
      _ ≤ 1 * (|r ψ₂ - r ψ₁| / m ψ₂) :=
          mul_le_mul (hθ_le ψ₁) (div_le_div_of_nonneg_right hm_lip (hm_pos ψ₂).le)
            (div_nonneg (abs_nonneg _) (hm_pos ψ₂).le) zero_le_one
      _ = |r ψ₂ - r ψ₁| / m ψ₂ := one_mul _
      _ ≤ (TauCeti.sobolevIntervalConst h * ‖ψ₁ - ψ₂‖) / m ψ₂ :=
          div_le_div_of_nonneg_right hr_lip (hm_pos ψ₂).le
      _ = (TauCeti.sobolevIntervalConst h / m ψ₂) * ‖ψ₁ - ψ₂‖ := by ring
  have hratio : ‖ψ₂ - Φ‖ / m ψ₂ ≤
      Real.sqrt (h * (Fintype.card ι : ℝ)) * (1 + (max α₀ 0 + max α 0) / (δ / 2)) := by
    have hnorm := norm_sub_le_of_hasBoundedWeakDerivVec hneg hΦ hψ₂
    have hr_le : r ψ₂ / m ψ₂ ≤ 1 := (div_le_one (hm_pos ψ₂)).mpr (le_max_left _ _)
    have hB_le : (max α₀ 0 + max α 0) / m ψ₂ ≤ (max α₀ 0 + max α 0) / (δ / 2) :=
      div_le_div_of_nonneg_left (add_nonneg (le_max_right _ _) (le_max_right _ _))
        (half_pos hδ) (hm_ge ψ₂)
    calc ‖ψ₂ - Φ‖ / m ψ₂
        ≤ (Real.sqrt (h * (Fintype.card ι : ℝ)) * (r ψ₂ + (max α₀ 0 + max α 0))) / m ψ₂ :=
          div_le_div_of_nonneg_right hnorm (hm_pos ψ₂).le
      _ = Real.sqrt (h * (Fintype.card ι : ℝ)) *
            (r ψ₂ / m ψ₂ + (max α₀ 0 + max α 0) / m ψ₂) := by ring
      _ ≤ Real.sqrt (h * (Fintype.card ι : ℝ)) * (1 + (max α₀ 0 + max α 0) / (δ / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hr_le hB_le) (Real.sqrt_nonneg _)
  have hprod : |θ ψ₁ - θ ψ₂| * ‖ψ₂ - Φ‖ ≤
      TauCeti.sobolevIntervalConst h * Real.sqrt (h * (Fintype.card ι : ℝ)) *
        (1 + (max α₀ 0 + max α 0) / (δ / 2)) * ‖ψ₁ - ψ₂‖ := by
    calc |θ ψ₁ - θ ψ₂| * ‖ψ₂ - Φ‖
        ≤ (TauCeti.sobolevIntervalConst h / m ψ₂ * ‖ψ₁ - ψ₂‖) * ‖ψ₂ - Φ‖ :=
          mul_le_mul_of_nonneg_right hθ_lip (norm_nonneg _)
      _ = TauCeti.sobolevIntervalConst h * (‖ψ₂ - Φ‖ / m ψ₂) * ‖ψ₁ - ψ₂‖ := by ring
      _ ≤ TauCeti.sobolevIntervalConst h *
            (Real.sqrt (h * (Fintype.card ι : ℝ)) * (1 + (max α₀ 0 + max α 0) / (δ / 2))) *
            ‖ψ₁ - ψ₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (TauCeti.sobolevIntervalConst_nonneg h))
            (norm_nonneg _)
      _ = _ := by ring
  linarith

/-- For `0 < δ` and `Φ ∈ V_{α₀}`, `ODE.c0RadialRetract` is globally Lipschitz on every bounded
weak-derivative slice `V_α`. -/
theorem lipschitzOnWith_c0RadialRetract (hneg : -h < 0) {Φ : IntervalH1Vec ι (-h) 0}
    {δ α₀ : ℝ} (hδ : 0 < δ) (hΦ : HasBoundedWeakDerivVec α₀ Φ) (α : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (c0RadialRetract hneg Φ δ) {ψ | HasBoundedWeakDerivVec α ψ} := by
  let C : ℝ := 1 + TauCeti.sobolevIntervalConst h * Real.sqrt (h * (Fintype.card ι : ℝ)) *
    (1 + (max α₀ 0 + max α 0) / (δ / 2))
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ TauCeti.sobolevIntervalConst h := TauCeti.sobolevIntervalConst_nonneg h
    have h2 : 0 ≤ Real.sqrt (h * (Fintype.card ι : ℝ)) := Real.sqrt_nonneg _
    have h3 : 0 ≤ 1 + (max α₀ 0 + max α 0) / (δ / 2) := by positivity
    dsimp only [C]; linarith [mul_nonneg (mul_nonneg h1 h2) h3]
  refine ⟨⟨C, hC_nn⟩, LipschitzOnWith.of_dist_le_mul fun ψ₁ _ ψ₂ hψ₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_c0RadialRetract_sub_le hneg hδ hΦ hψ₂

/-- **Radial retraction composition preserves almost uniform Lipschitz continuity**: if `0 < δ`,
`Φ ∈ V_{α₀}`, and `f` is `IsAlmostUniformlyLipschitzOn h (c0Ball hneg Φ δ) f`, then
`f ∘ c0RadialRetract hneg Φ δ` is globally `IsAlmostUniformlyLipschitzOn h univ`. -/
theorem isAlmostUniformlyLipschitzOn_comp_c0RadialRetract {κ : Type*} [Fintype κ]
    (hneg : -h < 0) {Φ : IntervalH1Vec ι (-h) 0} {δ α₀ : ℝ} (hδ : 0 < δ)
    (hΦ : HasBoundedWeakDerivVec α₀ Φ) {f : IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hf : IsAlmostUniformlyLipschitzOn h (c0Ball hneg Φ δ) f) :
    IsAlmostUniformlyLipschitzOn h univ (f ∘ c0RadialRetract hneg Φ δ) := by
  refine ⟨hf.continuousOn.comp (continuous_c0RadialRetract hneg Φ hδ).continuousOn
    (fun ψ _ ↦ c0RadialRetract_mem_c0Ball hneg Φ hδ ψ), fun α _ ↦ ?_⟩
  obtain ⟨Kr, hKr⟩ := lipschitzOnWith_c0RadialRetract hneg hδ hΦ α
  obtain ⟨Lf, hLf⟩ := hf.lipschitzOnWith (max α₀ α)
  refine ⟨Lf * Kr, ?_⟩
  refine hLf.comp (hKr.mono (by simp only [univ_inter, Subset.rfl])) ?_
  intro ψ hψ
  exact ⟨c0RadialRetract_mem_c0Ball hneg Φ hδ ψ,
    hasBoundedWeakDerivVec_c0RadialRetract hneg hδ hΦ (by simpa using hψ)⟩

/-- **Global almost uniformly Lipschitz extension from a $C^0$-neighborhood**: if `0 < δ`,
`Φ ∈ V_{α₀}`, and `f` is almost uniformly Lipschitz on `c0Ball hneg Φ δ`, then there exists a
globally almost uniformly Lipschitz `F : IntervalH1Vec ι (-h) 0 → κ → ℝ` agreeing with `f` on
`c0ClosedBall hneg Φ (δ / 2)`. -/
theorem exists_almostUniformlyLipschitz_extension {κ : Type*} [Fintype κ]
    (hneg : -h < 0) {Φ : IntervalH1Vec ι (-h) 0} {δ α₀ : ℝ} (hδ : 0 < δ)
    (hΦ : HasBoundedWeakDerivVec α₀ Φ) {f : IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hf : IsAlmostUniformlyLipschitzOn h (c0Ball hneg Φ δ) f) :
    ∃ F : IntervalH1Vec ι (-h) 0 → κ → ℝ,
      IsAlmostUniformlyLipschitzOn h univ F ∧ EqOn F f (c0ClosedBall hneg Φ (δ / 2)) :=
  ⟨f ∘ c0RadialRetract hneg Φ δ,
    isAlmostUniformlyLipschitzOn_comp_c0RadialRetract hneg hδ hΦ hf,
    fun ψ hψ ↦ by simp only [Function.comp_apply, c0RadialRetract_eq_self hneg Φ hδ hψ]⟩

end C0BallsAndRadialRetract

/-! ### 3. Hilbert Closest-Point Projection and Fixed-`α` Extension -/

section HilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Closest-point projection onto a nonempty closed convex subset `K` of a real Hilbert space `H`.
-/
def hilbertConvexProj (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K) (hKx : Convex ℝ K)
    (u : H) : H :=
  (exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKx u).choose

/-- Unfolding identity for `ODE.hilbertConvexProj`. -/
theorem hilbertConvexProj_def {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) (u : H) :
    hilbertConvexProj K hKne hKc hKx u =
      (exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKx u).choose := by
  rfl

/-- `ODE.hilbertConvexProj` always lands in `K`. -/
theorem hilbertConvexProj_mem {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) (u : H) : hilbertConvexProj K hKne hKc hKx u ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKx u).choose_spec.1

/-- `ODE.hilbertConvexProj` attains the minimum distance from `u` to `K`. -/
theorem norm_sub_hilbertConvexProj_eq_iInf {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) (u : H) :
    ‖u - hilbertConvexProj K hKne hKc hKx u‖ = ⨅ w : K, ‖u - w‖ :=
  (exists_norm_eq_iInf_of_complete_convex hKne hKc.isComplete hKx u).choose_spec.2

/-- Obtuse-angle variational characterization of `ODE.hilbertConvexProj`:
`⟪u - P_K u, w - P_K u⟫_ℝ ≤ 0` for all `w ∈ K`. -/
theorem inner_sub_hilbertConvexProj_nonpos {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) (u : H) {w : H} (hw : w ∈ K) :
    ⟪u - hilbertConvexProj K hKne hKc hKx u, w - hilbertConvexProj K hKne hKc hKx u⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hKx (hilbertConvexProj_mem hKne hKc hKx u)).mp
    (norm_sub_hilbertConvexProj_eq_iInf hKne hKc hKx u) w hw

/-- Unique characterization of `ODE.hilbertConvexProj`: `v = P_K u` iff `v ∈ K` and
`⟪u - v, w - v⟫_ℝ ≤ 0` for all `w ∈ K`. -/
theorem hilbertConvexProj_eq_iff {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) {u v : H} :
    hilbertConvexProj K hKne hKc hKx u = v ↔
      v ∈ K ∧ ∀ w ∈ K, ⟪u - v, w - v⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨hilbertConvexProj_mem hKne hKc hKx u,
      fun _ hw ↦ inner_sub_hilbertConvexProj_nonpos hKne hKc hKx u hw⟩
  · rintro ⟨hvK, hv⟩
    set p := hilbertConvexProj K hKne hKc hKx u
    have hpK : p ∈ K := hilbertConvexProj_mem hKne hKc hKx u
    have h1 : ⟪u - p, v - p⟫_ℝ ≤ 0 := inner_sub_hilbertConvexProj_nonpos hKne hKc hKx u hvK
    have h2 : ⟪u - v, p - v⟫_ℝ ≤ 0 := hv p hpK
    have hid : ⟪p - v, p - v⟫_ℝ = ⟪u - v, p - v⟫_ℝ + ⟪u - p, v - p⟫_ℝ := by
      rw [show ⟪u - p, v - p⟫_ℝ = ⟪p - u, p - v⟫_ℝ by
        rw [show p - u = -(u - p) by abel, show p - v = -(v - p) by abel,
          inner_neg_left, inner_neg_right, neg_neg], ← inner_add_left]
      congr 1; abel
    have hle : ⟪p - v, p - v⟫_ℝ ≤ 0 := by linarith
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hle)

/-- Points already in `K` are fixed by `ODE.hilbertConvexProj`. -/
@[simp] theorem hilbertConvexProj_eq_self {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) {u : H} (hu : u ∈ K) :
    hilbertConvexProj K hKne hKc hKx u = u :=
  (hilbertConvexProj_eq_iff hKne hKc hKx).mpr ⟨hu, fun _ _ ↦ by simp⟩

/-- Idempotence of `ODE.hilbertConvexProj`. -/
@[simp] theorem hilbertConvexProj_idem (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) (u : H) :
    hilbertConvexProj K hKne hKc hKx (hilbertConvexProj K hKne hKc hKx u) =
      hilbertConvexProj K hKne hKc hKx u :=
  hilbertConvexProj_eq_self hKne hKc hKx (hilbertConvexProj_mem hKne hKc hKx u)

/-- `ODE.hilbertConvexProj` is nonexpansive (`1`-Lipschitz) on `H`. -/
theorem lipschitzWith_one_hilbertConvexProj {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) : LipschitzWith 1 (hilbertConvexProj K hKne hKc hKx) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set pu := hilbertConvexProj K hKne hKc hKx u
  set pv := hilbertConvexProj K hKne hKc hKx v
  have h1 : ⟪u - pu, pv - pu⟫_ℝ ≤ 0 :=
    inner_sub_hilbertConvexProj_nonpos hKne hKc hKx u (hilbertConvexProj_mem hKne hKc hKx v)
  have h2 : ⟪v - pv, pu - pv⟫_ℝ ≤ 0 :=
    inner_sub_hilbertConvexProj_nonpos hKne hKc hKx v (hilbertConvexProj_mem hKne hKc hKx u)
  have hsq : ‖pu - pv‖ ^ 2 ≤ ⟪u - v, pu - pv⟫_ℝ := by
    have hid : ⟪u - v, pu - pv⟫_ℝ =
        ⟪pu - pv, pu - pv⟫_ℝ + ⟪u - pu, pu - pv⟫_ℝ - ⟪v - pv, pu - pv⟫_ℝ := by
      rw [← inner_add_left, ← inner_sub_left]; congr 1; abel
    have h1' : 0 ≤ ⟪u - pu, pu - pv⟫_ℝ := by
      rw [show pu - pv = -(pv - pu) by abel, inner_neg_right]; linarith
    rw [hid, real_inner_self_eq_norm_sq]; linarith
  have hcs : ⟪u - v, pu - pv⟫_ℝ ≤ ‖u - v‖ * ‖pu - pv‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (pu - pv)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- `ODE.hilbertConvexProj` is continuous on `H`. -/
theorem continuous_hilbertConvexProj {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKx : Convex ℝ K) : Continuous (hilbertConvexProj K hKne hKc hKx) :=
  (lipschitzWith_one_hilbertConvexProj hKne hKc hKx).continuous

end HilbertProjection

section FixedSliceExtension

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Fixed-slice Hilbert closest-point Lipschitz extension**: fixing `α : ℝ`, `δ : ℝ`, and
`Φ : IntervalH1Vec ι (-h) 0`, if
`K := c0ClosedBall hneg Φ δ ∩ {u | HasBoundedWeakDerivVec α u}` is nonempty and `f` is `L`-Lipschitz
on `K`, then `F := f ∘ hilbertConvexProj K ...` is globally `L`-Lipschitz on
`IntervalH1Vec ι (-h) 0` and agrees with `f` on `K`. -/
theorem exists_lipschitzWith_fixedBoundedDeriv_extension {h : ℝ} (hneg : -h < 0)
    (Φ : IntervalH1Vec ι (-h) 0) (δ α : ℝ)
    (hKne : (c0ClosedBall hneg Φ δ ∩ {u | HasBoundedWeakDerivVec α u}).Nonempty)
    {L : ℝ≥0} {f : IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hf : LipschitzOnWith L f (c0ClosedBall hneg Φ δ ∩ {u | HasBoundedWeakDerivVec α u})) :
    ∃ F : IntervalH1Vec ι (-h) 0 → κ → ℝ,
      LipschitzWith L F ∧
        EqOn F f (c0ClosedBall hneg Φ δ ∩ {u | HasBoundedWeakDerivVec α u}) := by
  let K : Set (IntervalH1Vec ι (-h) 0) :=
    c0ClosedBall hneg Φ δ ∩ {u | HasBoundedWeakDerivVec α u}
  have hKc : IsClosed K :=
    (isClosed_c0ClosedBall hneg Φ δ).inter isClosed_hasBoundedWeakDerivVec
  have hKx : Convex ℝ K :=
    (convex_c0ClosedBall hneg Φ δ).inter convex_hasBoundedWeakDerivVec
  refine ⟨f ∘ hilbertConvexProj K hKne hKc hKx, ?_, ?_⟩
  · rw [← lipschitzOnWith_univ]
    simpa only [mul_one] using
      hf.comp (lipschitzWith_one_hilbertConvexProj hKne hKc hKx).lipschitzOnWith
        (fun u _ ↦ hilbertConvexProj_mem hKne hKc hKx u)
  · intro u hu
    simp only [Function.comp_apply]
    rw [hilbertConvexProj_eq_self hKne hKc hKx hu]

end FixedSliceExtension

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

private lemma neg_min_one_abs_mem_Icc (x : ℝ) :
    -min 1 |x| ∈ Icc (-1 : ℝ) 0 := by
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · linarith [min_le_left 1 |x|]
  · linarith [le_min zero_le_one (abs_nonneg x)]

/-- State-dependent delay evaluation functional `φ ↦ φ(-min 1 |φ(0)|)` on `IntervalH1 (-1) 0`. -/
def stateDelayEval (φ : IntervalH1 (-1) 0) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) φ
    ⟨-min 1 |TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) φ
        ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩|,
      neg_min_one_abs_mem_Icc _⟩

/-- Unfolding identity for `ODE.stateDelayEval`. -/
theorem stateDelayEval_def (φ : IntervalH1 (-1) 0) :
    stateDelayEval φ =
      TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) φ
        ⟨-min 1 (abs (TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) φ
            ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩)),
          mem_Icc.mpr ⟨by
              linarith [min_le_left 1 (abs (TauCeti.W1p.intervalRepresentativeL
                (by norm_num : (-1 : ℝ) < 0) φ
                ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩))],
            by
              linarith [le_min zero_le_one (abs_nonneg (TauCeti.W1p.intervalRepresentativeL
                (by norm_num : (-1 : ℝ) < 0) φ
                ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩))]⟩⟩ := by
  rfl

/-- Vector-codomain wrapper `φ ↦ fun _ ↦ stateDelayEval (φ i₀)` on
`IntervalH1Vec ι (-1) 0 → κ → ℝ`. -/
def stateDelayEvalVec {ι κ : Type*} (i₀ : ι) (φ : IntervalH1Vec ι (-1) 0) : κ → ℝ :=
  fun _ ↦ stateDelayEval (φ i₀)

/-- Unfolding identity for `ODE.stateDelayEvalVec`. -/
theorem stateDelayEvalVec_def {ι κ : Type*} (i₀ : ι) (φ : IntervalH1Vec ι (-1) 0) :
    stateDelayEvalVec (κ := κ) i₀ φ = fun _ ↦ stateDelayEval (φ i₀) := by
  rfl

@[simp, grind =] theorem stateDelayEvalVec_apply {ι κ : Type*} (i₀ : ι)
    (φ : IntervalH1Vec ι (-1) 0) (k : κ) :
    stateDelayEvalVec (κ := κ) i₀ φ k = stateDelayEval (φ i₀) := by
  rfl

private lemma continuous_eval_rep_joint :
    Continuous (fun p : IntervalH1 (-1) 0 × Icc (-1 : ℝ) 0 ↦
      TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) p.1 p.2) := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have heval : Continuous (fun q : C(Icc (-1 : ℝ) 0, ℝ) × Icc (-1 : ℝ) 0 ↦ q.1 q.2) :=
    continuous_eval
  exact heval.comp ((TauCeti.W1p.intervalRepresentativeL hneg).continuous.prodMap continuous_id)

private lemma continuous_stateDelayEval : Continuous stateDelayEval := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let t0 : Icc (-1 : ℝ) 0 := ⟨0, right_mem_Icc.2 hneg.le⟩
  have h0 : Continuous (fun φ : IntervalH1 (-1) 0 ↦
      TauCeti.W1p.intervalRepresentativeL hneg φ t0) :=
    ((ContinuousMap.evalCLM ℝ t0).comp (TauCeti.W1p.intervalRepresentativeL hneg)).continuous
  have hs : Continuous (fun φ : IntervalH1 (-1) 0 ↦
      (⟨-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ t0|,
        neg_min_one_abs_mem_Icc _⟩ : Icc (-1 : ℝ) 0)) :=
    (Continuous.neg (continuous_const.min h0.abs)).subtype_mk _
  have heq : stateDelayEval = fun φ : IntervalH1 (-1) 0 ↦
      TauCeti.W1p.intervalRepresentativeL hneg φ
        ⟨-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ t0|,
          neg_min_one_abs_mem_Icc _⟩ :=
    funext fun φ ↦ stateDelayEval_def φ
  rw [heq]
  exact continuous_eval_rep_joint.comp (continuous_id.prodMk hs)

private lemma abs_stateDelayEval_sub_le {α : ℝ} (hα : 0 ≤ α) {φ ψ : IntervalH1 (-1) 0}
    (hφ : HasBoundedWeakDeriv α φ) :
    |stateDelayEval φ - stateDelayEval ψ| ≤ (1 + α) * Real.sqrt 2 * ‖φ - ψ‖ := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let t0 : Icc (-1 : ℝ) 0 := ⟨0, right_mem_Icc.2 hneg.le⟩
  let sφ : Icc (-1 : ℝ) 0 :=
    ⟨-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ t0|, neg_min_one_abs_mem_Icc _⟩
  let sψ : Icc (-1 : ℝ) 0 :=
    ⟨-min 1 |TauCeti.W1p.intervalRepresentativeL hneg ψ t0|, neg_min_one_abs_mem_Icc _⟩
  have hconst1 : TauCeti.sobolevIntervalConst (0 - (-1)) = Real.sqrt 2 := by
    rw [sub_neg_eq_add, zero_add, TauCeti.sobolevIntervalConst_one]
  have hs_dist : dist sφ sψ ≤ Real.sqrt 2 * ‖φ - ψ‖ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hm1 : |(-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ t0|) -
        (-min 1 |TauCeti.W1p.intervalRepresentativeL hneg ψ t0|)| ≤
        |(|TauCeti.W1p.intervalRepresentativeL hneg φ t0| -
          |TauCeti.W1p.intervalRepresentativeL hneg ψ t0|)| := by
      rw [neg_sub_neg]
      have hm := abs_min_sub_min_le_max (1 : ℝ) |TauCeti.W1p.intervalRepresentativeL hneg φ t0|
        1 |TauCeti.W1p.intervalRepresentativeL hneg ψ t0|
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hm
      rw [abs_sub_comm]; exact hm
    have hm2 : |(|TauCeti.W1p.intervalRepresentativeL hneg φ t0| -
        |TauCeti.W1p.intervalRepresentativeL hneg ψ t0|)| ≤
        |TauCeti.W1p.intervalRepresentativeL hneg (φ - ψ) t0| := by
      rw [map_sub, sub_apply]
      exact abs_abs_sub_abs_le_abs_sub _ _
    have hm3 := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hneg (φ - ψ) t0
    rw [hconst1] at hm3
    exact hm1.trans (hm2.trans hm3)
  have h1 : |TauCeti.W1p.intervalRepresentativeL hneg φ sφ -
      TauCeti.W1p.intervalRepresentativeL hneg φ sψ| ≤ α * dist sφ sψ :=
    ((hasBoundedWeakDeriv_iff_lipschitzWith hneg hα φ).mp hφ).dist_le_mul sφ sψ
  have h2 : |TauCeti.W1p.intervalRepresentativeL hneg φ sψ -
      TauCeti.W1p.intervalRepresentativeL hneg ψ sψ| ≤ Real.sqrt 2 * ‖φ - ψ‖ := by
    have hemb := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hneg (φ - ψ) sψ
    rw [map_sub, sub_apply, hconst1] at hemb
    exact hemb
  have hφ_eq : stateDelayEval φ = TauCeti.W1p.intervalRepresentativeL hneg φ sφ :=
    stateDelayEval_def φ
  have hψ_eq : stateDelayEval ψ = TauCeti.W1p.intervalRepresentativeL hneg ψ sψ :=
    stateDelayEval_def ψ
  calc |stateDelayEval φ - stateDelayEval ψ|
      = |TauCeti.W1p.intervalRepresentativeL hneg φ sφ -
          TauCeti.W1p.intervalRepresentativeL hneg ψ sψ| := by rw [hφ_eq, hψ_eq]
    _ ≤ |TauCeti.W1p.intervalRepresentativeL hneg φ sφ -
          TauCeti.W1p.intervalRepresentativeL hneg φ sψ| +
        |TauCeti.W1p.intervalRepresentativeL hneg φ sψ -
          TauCeti.W1p.intervalRepresentativeL hneg ψ sψ| := abs_sub_le _ _ _
    _ ≤ α * dist sφ sψ + Real.sqrt 2 * ‖φ - ψ‖ := add_le_add h1 h2
    _ ≤ α * (Real.sqrt 2 * ‖φ - ψ‖) + Real.sqrt 2 * ‖φ - ψ‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hs_dist hα) le_rfl
    _ = (1 + α) * Real.sqrt 2 * ‖φ - ψ‖ := by ring

/-- **Positive witness**: `ODE.stateDelayEvalVec i₀` is globally `IsAlmostUniformlyLipschitzOn 1`
on `IntervalH1Vec ι (-1) 0 → κ → ℝ` (for arbitrary finite index types `ι, κ`). -/
theorem isAlmostUniformlyLipschitzOn_stateDelayEvalVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (i₀ : ι) :
    IsAlmostUniformlyLipschitzOn 1 univ (stateDelayEvalVec (κ := κ) i₀) := by
  refine ⟨?_, fun α hα ↦ ?_⟩
  · have hcomp : Continuous (fun φ : IntervalH1Vec ι (-1) 0 ↦ stateDelayEval (φ i₀)) :=
      continuous_stateDelayEval.comp (PiLp.continuous_apply 2 _ i₀)
    have heq : stateDelayEvalVec (κ := κ) i₀ = fun φ _ ↦ stateDelayEval (φ i₀) := by
      ext φ k; rw [stateDelayEvalVec_apply]
    rw [heq]
    exact (continuous_pi fun _ ↦ hcomp).continuousOn
  · let L : ℝ≥0 := ⟨(1 + α) * Real.sqrt 2, by positivity⟩
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun φ hφ ψ _ ↦ ?_⟩
    have hφ' : HasBoundedWeakDeriv α (φ i₀) :=
      (hasBoundedWeakDerivVec_iff.mp hφ.2) i₀
    have hcoord : ‖φ i₀ - ψ i₀‖ ≤ ‖φ - ψ‖ := by
      simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (φ - ψ) i₀
    have hbound : |stateDelayEval (φ i₀) - stateDelayEval (ψ i₀)| ≤
        ((1 + α) * Real.sqrt 2) * ‖φ - ψ‖ :=
      (abs_stateDelayEval_sub_le hα.le hφ').trans
        (mul_le_mul_of_nonneg_left hcoord (by positivity))
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.val_nonneg (norm_nonneg _))).mpr fun k ↦ ?_
    rw [Pi.sub_apply, stateDelayEvalVec_apply, stateDelayEvalVec_apply, Real.norm_eq_abs]
    exact hbound

/-- **Positive time-dependent witness**: for every `T : ℝ`, `fun _ ↦ stateDelayEvalVec i₀` is
`ODE.IsAlmostUniformlyLipschitz 1 T`. -/
theorem isAlmostUniformlyLipschitz_stateDelayEvalVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ℝ) (i₀ : ι) :
    IsAlmostUniformlyLipschitz 1 T (fun _ ↦ stateDelayEvalVec (κ := κ) i₀) :=
  (isAlmostUniformlyLipschitzOn_stateDelayEvalVec (κ := κ) i₀).to_isAlmostUniformlyLipschitz T

/-- **Sharpness counterexample (scalar form)**: for any `δ > 0`, no globally Lipschitz map
`F : IntervalH1 (-1) 0 → ℝ` can agree with `ODE.stateDelayEval` (that is,
`φ ↦ rep φ (-min 1 |rep φ 0|)`) on `{φ | dist (rep φ) 0 < δ} ∩ {φ | HasBoundedWeakDeriv α φ}`
simultaneously for all `α > 0`. -/
theorem not_exists_globalLipschitz_extension_all_boundedDeriv {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ (F : IntervalH1 (-1) 0 → ℝ) (L : ℝ≥0), LipschitzWith L F ∧
      ∀ α : ℝ, 0 < α → ∀ φ : IntervalH1 (-1) 0,
        dist (TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) φ) 0 < δ →
        HasBoundedWeakDeriv α φ →
        F φ = stateDelayEval φ := by
  rintro ⟨F, L, hLip, hAgree⟩
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let r : ℝ := min (δ / 4) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_le_d : r ≤ δ / 4 := min_le_left _ _
  have hr_le_one : r ≤ 1 / 4 := min_le_right _ _
  let N : ℝ := max (4 / r) (4 * (L : ℝ) / r + 1)
  have hN_ge_4r : 4 / r ≤ N := le_max_left _ _
  have hN_gt_4Lr : 4 * (L : ℝ) / r < N := by linarith [le_max_right (4 / r) (4 * (L : ℝ) / r + 1)]
  have hN_pos : 0 < N := lt_of_lt_of_le (div_pos (by norm_num) hr_pos) hN_ge_4r
  have hNr_ge : 4 ≤ N * r := by
    have hm := mul_le_mul_of_nonneg_right hN_ge_4r hr_pos.le
    rwa [div_mul_cancel₀ _ hr_pos.ne'] at hm
  have hNr_gt_L : 4 * (L : ℝ) < N * r := by
    have hm := mul_lt_mul_of_pos_right hN_gt_4Lr hr_pos
    rwa [div_mul_cancel₀ _ hr_pos.ne'] at hm
  have hinvN_pos : 0 < 1 / N := one_div_pos.mpr hN_pos
  have hinvN_le : 1 / N ≤ r / 4 := by
    rw [one_div, div_eq_mul_inv, inv_le_iff_one_le_mul₀ hN_pos]
    linarith
  have hL_div_N : (L : ℝ) * (1 / N) < r / 4 := by
    rw [mul_one_div, div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  let g : ℝ → ℝ := fun t ↦ min r (max 0 (N * r * (t + r)))
  have hg_lip : LipschitzWith ⟨N * r, by positivity⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    change |g s - g t| ≤ (N * r) * |s - t|
    calc |min r (max 0 (N * r * (s + r))) - min r (max 0 (N * r * (t + r)))|
        ≤ |max 0 (N * r * (s + r)) - max 0 (N * r * (t + r))| := by
          have hm := abs_min_sub_min_le_max r (max 0 (N * r * (s + r)))
            r (max 0 (N * r * (t + r)))
          simpa only [sub_self, abs_zero] using hm.trans (by simp)
      _ ≤ |N * r * (s + r) - N * r * (t + r)| := by
          rw [max_comm 0 (N * r * (s + r)), max_comm 0 (N * r * (t + r))]
          exact abs_max_sub_max_le_abs (N * r * (s + r)) (N * r * (t + r)) 0
      _ = (N * r) * |s - t| := by
          rw [show N * r * (s + r) - N * r * (t + r) = (N * r) * (s - t) by ring, abs_mul,
            abs_of_nonneg (by positivity)]
  have hg_ac : AbsolutelyContinuousOnInterval g (-1) 0 :=
    hg_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hg_mem : MemLp (deriv g) 2 (volume.restrict (Ioo (-1) 0)) := by
    have hbd : ∀ t : ℝ, ‖deriv g t‖ ≤ N * r := fun t ↦ norm_deriv_le_of_lipschitz hg_lip
    refine MemLp.of_bound (aestronglyMeasurable_deriv g _) (N * r) ?_
    exact Eventually.of_forall hbd
  obtain ⟨φ₁, hφ₁_rep, -⟩ :=
    TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) hneg hg_ac hg_mem
  have hφ₁_lip : LipschitzWith ⟨N * r, by positivity⟩
      (TauCeti.W1p.intervalRepresentativeL hneg φ₁) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      change dist (TauCeti.W1p.intervalRepresentativeL hneg φ₁ s)
        (TauCeti.W1p.intervalRepresentativeL hneg φ₁ t) ≤ N * r * dist s t
      rw [hφ₁_rep s, hφ₁_rep t]
      exact hg_lip.dist_le_mul s.val t.val
  have hφ₁_bd : HasBoundedWeakDeriv (N * r) φ₁ :=
    (hasBoundedWeakDeriv_iff_lipschitzWith hneg (by positivity) φ₁).mpr hφ₁_lip
  let φ₂ : IntervalH1 (-1) 0 := φ₁ - TauCeti.W1p.const (1 / N)
  have hφ₂_rep : ∀ t : Icc (-1 : ℝ) 0,
      TauCeti.W1p.intervalRepresentativeL hneg φ₂ t = g t.val - 1 / N := fun t ↦ by
    simp only [φ₂, map_sub, sub_apply, TauCeti.W1p.intervalRepresentativeL_const,
      ContinuousMap.const_apply, hφ₁_rep t]
  have hφ₂_bd : HasBoundedWeakDeriv (N * r) φ₂ := by
    have hsub := hasBoundedWeakDeriv_sub hφ₁_bd (hasBoundedWeakDeriv_const (1 / N) le_rfl)
    simpa only [add_zero] using hsub
  have hg_bounds : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ r := fun t ↦
    ⟨le_min hr_pos.le (le_max_left _ _), min_le_left _ _⟩
  have hφ₁_ball : dist (TauCeti.W1p.intervalRepresentativeL hneg φ₁) 0 < δ := by
    rw [dist_zero_right]
    have hle : ‖TauCeti.W1p.intervalRepresentativeL hneg φ₁‖ ≤ r :=
      (ContinuousMap.norm_le _ hr_pos.le).mpr fun t ↦ by
        rw [Real.norm_eq_abs, hφ₁_rep t, abs_of_nonneg (hg_bounds t.val).1]
        exact (hg_bounds t.val).2
    linarith
  have hφ₂_ball : dist (TauCeti.W1p.intervalRepresentativeL hneg φ₂) 0 < δ := by
    rw [dist_zero_right]
    have hle : ‖TauCeti.W1p.intervalRepresentativeL hneg φ₂‖ ≤ r :=
      (ContinuousMap.norm_le _ hr_pos.le).mpr fun t ↦ by
        rw [Real.norm_eq_abs, hφ₂_rep t, abs_le]
        exact ⟨by linarith [(hg_bounds t.val).1], by linarith [(hg_bounds t.val).2]⟩
    linarith
  have hF₁ : F φ₁ = stateDelayEval φ₁ :=
    hAgree (N * r) (by positivity) φ₁ hφ₁_ball hφ₁_bd
  have hF₂ : F φ₂ = stateDelayEval φ₂ :=
    hAgree (N * r) (by positivity) φ₂ hφ₂_ball hφ₂_bd
  have hg_zero : g 0 = r := by
    dsimp only [g]
    have hge : r ≤ N * r * (0 + r) := by nlinarith
    rw [max_eq_right (hr_pos.le.trans hge), min_eq_left hge]
  have hg_neg_r : g (-r) = 0 := by
    dsimp only [g]
    simp only [neg_add_cancel, mul_zero, max_self]
    exact min_eq_right hr_pos.le
  have hg_neg_r_add : g (-r + 1 / N) = r := by
    dsimp only [g]
    have heq : N * r * (-r + 1 / N + r) = r := by
      have hN0 : N ≠ 0 := hN_pos.ne'
      field_simp; ring
    rw [heq, max_eq_right hr_pos.le, min_eq_left le_rfl]
  have hr_mem : -r ∈ Icc (-1 : ℝ) 0 := mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hr_add_mem : -r + 1 / N ∈ Icc (-1 : ℝ) 0 :=
    mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hval₁ : stateDelayEval φ₁ = 0 := by
    have h0 : TauCeti.W1p.intervalRepresentativeL hneg φ₁
        ⟨0, right_mem_Icc.2 hneg.le⟩ = r := by rw [hφ₁_rep, hg_zero]
    have hs : (-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ₁
        ⟨0, right_mem_Icc.2 hneg.le⟩|) = -r := by
      rw [h0, abs_of_pos hr_pos, min_eq_right (by linarith)]
    rw [stateDelayEval_def, hφ₁_rep]
    have hsub : (⟨-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ₁
        ⟨0, right_mem_Icc.2 hneg.le⟩|,
        neg_min_one_abs_mem_Icc _⟩ : Icc (-1 : ℝ) 0).val = -r := hs
    rw [hsub, hg_neg_r]
  have hval₂ : stateDelayEval φ₂ = r - 1 / N := by
    have h0 : TauCeti.W1p.intervalRepresentativeL hneg φ₂
        ⟨0, right_mem_Icc.2 hneg.le⟩ = r - 1 / N := by rw [hφ₂_rep, hg_zero]
    have h0_nn : 0 ≤ r - 1 / N := by linarith
    have hs : (-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ₂
        ⟨0, right_mem_Icc.2 hneg.le⟩|) = -r + 1 / N := by
      rw [h0, abs_of_nonneg h0_nn, min_eq_right (by linarith)]
      ring
    rw [stateDelayEval_def, hφ₂_rep]
    have hsub : (⟨-min 1 |TauCeti.W1p.intervalRepresentativeL hneg φ₂
        ⟨0, right_mem_Icc.2 hneg.le⟩|,
        neg_min_one_abs_mem_Icc _⟩ : Icc (-1 : ℝ) 0).val = -r + 1 / N := hs
    rw [hsub, hg_neg_r_add]
  have hnorm_diff : ‖φ₁ - φ₂‖ = 1 / N := by
    have hdiff : φ₁ - φ₂ = (TauCeti.W1p.const (1 / N) : IntervalH1 (-1) 0) := by
      dsimp only [φ₂]; abel
    rw [hdiff, TauCeti.W1p.norm_const_Ioo hneg.le (1 / N), abs_of_pos hinvN_pos]
    norm_num
  have hF_dist := hLip.dist_le_mul φ₁ φ₂
  rw [Real.dist_eq, dist_eq_norm, hnorm_diff, hF₁, hF₂, hval₁, hval₂, zero_sub, abs_neg,
    abs_of_nonneg (by linarith : 0 ≤ r - 1 / N)] at hF_dist
  linarith

/-- **Sharpness counterexample (vector `c0Ball` form)**: for any nonempty finite index types
`ι, κ`, `i₀ : ι`, and `δ > 0`, no globally Lipschitz map `F : IntervalH1Vec ι (-1) 0 → κ → ℝ`
can agree with `ODE.stateDelayEvalVec i₀` on
`c0Ball hneg 0 δ ∩ {φ | HasBoundedWeakDerivVec α φ}` simultaneously for all `α > 0`. -/
theorem not_exists_globalLipschitz_extension_all_boundedDerivVec
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (i₀ : ι) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ (F : IntervalH1Vec ι (-1) 0 → κ → ℝ) (L : ℝ≥0), LipschitzWith L F ∧
      ∀ α : ℝ, 0 < α → ∀ φ ∈ c0Ball (by norm_num : (-1 : ℝ) < 0) 0 δ,
        HasBoundedWeakDerivVec α φ →
        F φ = stateDelayEvalVec i₀ φ := by
  rintro ⟨F, L, hLip, hAgree⟩
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let embed : IntervalH1 (-1) 0 → IntervalH1Vec ι (-1) 0 :=
    fun φ ↦ WithLp.toLp 2 (fun i ↦ if i = i₀ then φ else 0)
  have hnorm_embed : ∀ φ : IntervalH1 (-1) 0, ‖embed φ‖ = ‖φ‖ := fun φ ↦ by
    have hsq : ‖embed φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [norm_sq_intervalH1Vec]
      have hterm : ∀ i : ι, ‖embed φ i‖ ^ 2 = if i = i₀ then ‖φ‖ ^ 2 else 0 := fun i ↦ by
        by_cases hi : i = i₀ <;> simp [embed, hi]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let F' : IntervalH1 (-1) 0 → ℝ := fun φ ↦ F (embed φ) k₀
  refine not_exists_globalLipschitz_extension_all_boundedDeriv hδ ⟨F', L, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_
    have hdiff : embed φ₁ - embed φ₂ = embed (φ₁ - φ₂) := by
      ext i : 1; by_cases hi : i = i₀ <;> simp [embed, hi]
    have hnorm : dist (embed φ₁) (embed φ₂) = dist φ₁ φ₂ := by
      rw [dist_eq_norm, dist_eq_norm, hdiff, hnorm_embed]
    have hF := hLip.dist_le_mul (embed φ₁) (embed φ₂)
    rw [hnorm] at hF
    have hcomp : dist (F' φ₁) (F' φ₂) ≤ dist (F (embed φ₁)) (F (embed φ₂)) := by
      rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
      simpa only [Pi.sub_apply] using norm_le_pi_norm (F (embed φ₁) - F (embed φ₂)) k₀
    exact hcomp.trans hF
  · intro α hα φ hball hbd
    have hneg : (-1 : ℝ) < 0 := by norm_num
    have hemb_ball : embed φ ∈ c0Ball hneg 0 δ := by
      rw [mem_c0Ball_iff, map_zero, dist_zero_right]
      have hrep : ‖intervalH1VecRepL hneg (embed φ)‖ =
          ‖TauCeti.W1p.intervalRepresentativeL hneg φ‖ := by
        refine le_antisymm ?_ ?_
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
          rw [intervalH1VecRepL_apply, Real.norm_eq_abs]
          dsimp only [embed]
          split_ifs
          · exact (TauCeti.W1p.intervalRepresentativeL hneg φ).norm_coe_le_norm t
          · rw [map_zero, zero_apply, abs_zero]; exact norm_nonneg _
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_
          have h1 : |TauCeti.W1p.intervalRepresentativeL hneg φ t| =
              |intervalH1VecRepL hneg (embed φ) t i₀| := by
            simp only [intervalH1VecRepL_apply, embed, ite_true]
          rw [Real.norm_eq_abs, h1]
          have h2 : |intervalH1VecRepL hneg (embed φ) t i₀| ≤
              ‖intervalH1VecRepL hneg (embed φ) t‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_le_pi_norm (intervalH1VecRepL hneg (embed φ) t) i₀
          exact h2.trans ((intervalH1VecRepL hneg (embed φ)).norm_coe_le_norm t)
      rwa [hrep, ← dist_zero_right]
    have hemb_bd : HasBoundedWeakDerivVec α (embed φ) := fun i ↦ by
      dsimp only [embed]
      split_ifs
      · exact hbd
      · exact hasBoundedWeakDeriv_zero hα.le
    have hEq := congrFun (hAgree α hα (embed φ) hemb_ball hemb_bd) k₀
    simpa only [F', stateDelayEvalVec_apply, embed, ite_true] using hEq

/-- Continuous non-slice-Lipschitz witness `φ ↦ fun _ ↦ √|(rep (φ i₀)) 0|` on
`IntervalH1Vec ι (-1) 0 → κ → ℝ`. -/
def sqrtEvalVec {ι κ : Type*} (i₀ : ι) (φ : IntervalH1Vec ι (-1) 0) : κ → ℝ :=
  fun _ ↦ Real.sqrt |TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) (φ i₀)
    ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩|

/-- Unfolding identity for `ODE.sqrtEvalVec`. -/
theorem sqrtEvalVec_def {ι κ : Type*} (i₀ : ι) (φ : IntervalH1Vec ι (-1) 0) :
    sqrtEvalVec (κ := κ) i₀ φ = fun _ ↦
      Real.sqrt |TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) (φ i₀)
        ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩| := by
  rfl

@[simp, grind =] theorem sqrtEvalVec_apply {ι κ : Type*} (i₀ : ι) (φ : IntervalH1Vec ι (-1) 0)
    (k : κ) :
    sqrtEvalVec (κ := κ) i₀ φ k =
      Real.sqrt |TauCeti.W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 0) (φ i₀)
        ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩| := by
  rfl

private lemma not_lipschitzOn_sqrtEvalVec {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (i₀ : ι) :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L (sqrtEvalVec (κ := κ) i₀) {u | HasBoundedWeakDerivVec 1 u} := by
  rintro ⟨L, hL⟩
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let c : ℝ := ((2 * (L : ℝ) + 1) ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  let Φc : IntervalH1Vec ι (-1) 0 :=
    WithLp.toLp 2 (fun i ↦ if i = i₀ then TauCeti.W1p.const c else 0)
  have h0_bd : HasBoundedWeakDerivVec 1 (0 : IntervalH1Vec ι (-1) 0) :=
    hasBoundedWeakDerivVec_zero zero_le_one
  have hΦc_bd : HasBoundedWeakDerivVec 1 Φc := fun i ↦ by
    dsimp only [Φc]; split_ifs
    · exact hasBoundedWeakDeriv_const c zero_le_one
    · exact hasBoundedWeakDeriv_zero zero_le_one
  have hΦc_norm : ‖Φc‖ = c := by
    have hsq : ‖Φc‖ ^ 2 = c ^ 2 := by
      rw [norm_sq_intervalH1Vec]
      have hterm : ∀ i : ι,
          ‖Φc i‖ ^ 2 = if i = i₀ then ‖(TauCeti.W1p.const c : IntervalH1 (-1) 0)‖ ^ 2 else 0 :=
        fun i ↦ by by_cases hi : i = i₀ <;> simp [Φc, hi]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [TauCeti.W1p.norm_const_Ioo hneg.le c, abs_of_pos hc_pos]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) hc_pos.le).mp hsq
  have hdist := hL hΦc_bd h0_bd
  rw [edist_dist, edist_dist, dist_eq_norm, dist_zero_right, hΦc_norm] at hdist
  have hdist_real : ‖sqrtEvalVec (κ := κ) i₀ Φc - sqrtEvalVec (κ := κ) i₀ 0‖ ≤ (L : ℝ) * c := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)] at hdist
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg L) hc_pos.le)).mp hdist
  have h0_eval : sqrtEvalVec (κ := κ) i₀ 0 k₀ = 0 := by
    simp only [sqrtEvalVec_apply, PiLp.zero_apply, map_zero, zero_apply, abs_zero,
      Real.sqrt_zero]
  have hc_eval : sqrtEvalVec (κ := κ) i₀ Φc k₀ = (2 * (L : ℝ) + 1)⁻¹ := by
    simp only [sqrtEvalVec_apply, Φc, ite_true, TauCeti.W1p.intervalRepresentativeL_const,
      ContinuousMap.const_apply, abs_of_pos hc_pos]
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]
  have hle : (2 * (L : ℝ) + 1)⁻¹ ≤ (L : ℝ) * c := by
    have hpt : |sqrtEvalVec (κ := κ) i₀ Φc k₀ - sqrtEvalVec (κ := κ) i₀ 0 k₀| ≤
        ‖sqrtEvalVec (κ := κ) i₀ Φc - sqrtEvalVec (κ := κ) i₀ 0‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (sqrtEvalVec (κ := κ) i₀ Φc - sqrtEvalVec (κ := κ) i₀ 0) k₀
    rw [hc_eval, h0_eval, sub_zero, abs_of_pos (by positivity)] at hpt
    exact hpt.trans hdist_real
  have hmul : (2 * (L : ℝ) + 1) ^ 2 * (2 * (L : ℝ) + 1)⁻¹ ≤
      (2 * (L : ℝ) + 1) ^ 2 * ((L : ℝ) * c) :=
    mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hpos2L : 0 < 2 * (L : ℝ) + 1 := by positivity
  have h1 : (2 * (L : ℝ) + 1) ^ 2 * (2 * (L : ℝ) + 1)⁻¹ = 2 * (L : ℝ) + 1 := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hpos2L.ne', mul_one]
  have h2 : (2 * (L : ℝ) + 1) ^ 2 * ((L : ℝ) * c) = L := by
    dsimp only [c]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 hpos2L.ne'), mul_one]
  linarith [NNReal.coe_nonneg L]

/-- **Negative non-tautology witness for `ODE.IsAlmostUniformlyLipschitzOn`**: `ODE.sqrtEvalVec` is
continuous on `IntervalH1Vec ι (-1) 0` yet fails `ODE.IsAlmostUniformlyLipschitzOn 1 univ`
(failing Lipschitz continuity already on `V_1`). -/
theorem not_isAlmostUniformlyLipschitzOn_sqrtEvalVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (i₀ : ι) :
    Continuous (sqrtEvalVec (κ := κ) i₀) ∧
      ¬ IsAlmostUniformlyLipschitzOn 1 univ (sqrtEvalVec (κ := κ) i₀) := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let t0 : Icc (-1 : ℝ) 0 := ⟨0, right_mem_Icc.2 hneg.le⟩
  have heval : Continuous (fun φ : IntervalH1Vec ι (-1) 0 ↦
      Real.sqrt |TauCeti.W1p.intervalRepresentativeL hneg (φ i₀) t0|) :=
    (((((ContinuousMap.evalCLM ℝ t0).comp (TauCeti.W1p.intervalRepresentativeL hneg)).continuous
      |>.comp (PiLp.continuous_apply 2 _ i₀)).abs).sqrt)
  have heq : sqrtEvalVec (κ := κ) i₀ = fun φ _ ↦
      Real.sqrt |TauCeti.W1p.intervalRepresentativeL hneg (φ i₀) t0| := by
    ext φ k; rw [sqrtEvalVec_apply]
  refine ⟨by rw [heq]; exact continuous_pi fun _ ↦ heval,
    fun h ↦ not_lipschitzOn_sqrtEvalVec (κ := κ) i₀ ?_⟩
  simpa only [univ_inter] using h.2 1 zero_lt_one

/-- **Negative non-tautology witness for `ODE.IsAlmostUniformlyLipschitz`**: for `0 ≤ T`, the
time-independent vector field `fun _ ↦ sqrtEvalVec i₀` fails `ODE.IsAlmostUniformlyLipschitz 1 T`.
-/
theorem not_isAlmostUniformlyLipschitz_sqrtEvalVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (i₀ : ι) :
    ¬ IsAlmostUniformlyLipschitz 1 T (fun _ ↦ sqrtEvalVec (κ := κ) i₀) := by
  intro h
  obtain ⟨L, hL⟩ := h.2 1 zero_lt_one
  exact not_lipschitzOn_sqrtEvalVec (κ := κ) i₀ ⟨L, hL 0 (left_mem_Icc.2 hT)⟩

end Witnesses

end ODE
