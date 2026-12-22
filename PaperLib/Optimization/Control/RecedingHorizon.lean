module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sampled-Data Receding-Horizon Optimal Control and Control-Lyapunov Dissipation

Continuous-time sampled-data receding-horizon optimal control (model predictive control via
control-Lyapunov terminal pairs) on real normed vector spaces along Carathéodory / absolutely
continuous trajectories:

1. **Carathéodory controlled trajectories and shift-concatenation calculus**:
   `Dynamics.IsACTrajectoryOn`, `Dynamics.mpcShiftState`, `Dynamics.mpcShiftControl`,
   `Dynamics.isACTrajectoryOn_mpcShift`, `Dynamics.lipschitzOnWith_of_isACTrajectoryOn_bound`,
   and `Dynamics.uniformContinuousOn_of_isACTrajectoryOn_bound`.
2. **Constrained finite-horizon Bolza problem and control-Lyapunov terminal pairs**:
   `Dynamics.IsFeasibleOCP`, `Dynamics.isFeasibleOCP_inter_preimage_iff`, `Dynamics.IsOptimalOCP`,
   `Dynamics.IsTerminalCLFPair`, `Dynamics.mem_terminal_at_end_of_isClosed`, and
   `Dynamics.IsTerminalCLFPair.of_Ico`.
3. **Recursive feasibility and fundamental one-step Bolza dissipation**:
   `Dynamics.isFeasibleOCP_mpcShift`, `Dynamics.intervalIntegrable_mpcShift`,
   `Dynamics.bolzaCost_mpcShift_eq`, `Dynamics.bolzaCost_mpcShift_le`,
   `Dynamics.exists_isFeasibleOCP_step_dissipation`, and
   `Dynamics.bolzaCost_step_le_of_isOptimalOCP`.
4. **Sampled-data closed-loop rollouts and asymptotic output regulation**:
   `Dynamics.sampledDataState`, `Dynamics.sampledDataControl`,
   `Dynamics.IsSampledDataMPCSequence`, `Dynamics.sampledDataMPC_recursiveFeasibility`,
   `Dynamics.sampledDataMPC_integrable_stageCost`, and
   `Dynamics.sampledDataMPC_tendsto_output_zero` (with bounded-velocity and compact-constraint
   specializations) under standard Lean axioms.
5. **Linear-quadratic convergence witness and hypothesis-sharpness counterexamples**:
   `Dynamics.exists_sampledDataMPC_exponential_witness`,
   `Dynamics.exists_not_recursiveFeasible_of_horizon_lt_sampling`, and
   `Dynamics.exists_not_recursiveFeasible_without_terminalInvariance`.

## Main declarations

- `Dynamics.IsACTrajectoryOn`, `Dynamics.mpcShiftState`, `Dynamics.mpcShiftControl`,
  `Dynamics.isACTrajectoryOn_mpcShift`.
- `Dynamics.IsFeasibleOCP`, `Dynamics.IsOptimalOCP`, `Dynamics.IsTerminalCLFPair`.
- `Dynamics.isFeasibleOCP_mpcShift`, `Dynamics.bolzaCost_mpcShift_le`.
- `Dynamics.sampledDataState`, `Dynamics.sampledDataControl`,
  `Dynamics.IsSampledDataMPCSequence`, `Dynamics.sampledDataMPC_recursiveFeasibility`,
  `Dynamics.sampledDataMPC_integrable_stageCost`, `Dynamics.sampledDataMPC_tendsto_output_zero`.

## References

* Janine Matschek, Johanna Bethge, Rolf Findeisen, *Safe Machine-Learning-supported Model
  Predictive Force and Motion Control in Robotics*, arXiv:2303.04569 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Dynamics

/-! ### 1. Carathéodory controlled trajectories and shift-concatenation calculus -/

section ShiftDefs

variable {E U : Type*}

/-- **Shifted-tail candidate state trajectory** on `[0, T]` shifting `x` by `Ts` on `[0, T - Ts]`
and appending `x_F` on `(T - Ts, T]`. -/
noncomputable def mpcShiftState (Ts T : ℝ) (x x_F : ℝ → E) (τ : ℝ) : E :=
  if τ ≤ T - Ts then x (τ + Ts) else x_F (τ - (T - Ts))

theorem mpcShiftState_def (Ts T : ℝ) (x x_F : ℝ → E) :
    mpcShiftState Ts T x x_F = fun τ ↦ if τ ≤ T - Ts then x (τ + Ts) else x_F (τ - (T - Ts)) := by
  rfl

@[simp, grind =] theorem mpcShiftState_apply (Ts T : ℝ) (x x_F : ℝ → E) (τ : ℝ) :
    mpcShiftState Ts T x x_F τ = if τ ≤ T - Ts then x (τ + Ts) else x_F (τ - (T - Ts)) := by rfl

theorem mpcShiftState_of_le {Ts T : ℝ} (x x_F : ℝ → E) {τ : ℝ} (hτ : τ ≤ T - Ts) :
    mpcShiftState Ts T x x_F τ = x (τ + Ts) := ite_eq_left_iff.mpr fun h ↦ absurd hτ h

theorem mpcShiftState_of_lt {Ts T : ℝ} (x x_F : ℝ → E) {τ : ℝ} (hτ : T - Ts < τ) :
    mpcShiftState Ts T x x_F τ = x_F (τ - (T - Ts)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ)

theorem mpcShiftState_zero {Ts T : ℝ} (hTs : Ts ≤ T) (x x_F : ℝ → E) :
    mpcShiftState Ts T x x_F 0 = x Ts := by
  rw [mpcShiftState_of_le _ _ (sub_nonneg.mpr hTs), zero_add]

theorem mpcShiftState_end {Ts T : ℝ} (hTs : 0 ≤ Ts) {x x_F : ℝ → E} (hx_F0 : x_F 0 = x T) :
    mpcShiftState Ts T x x_F T = x_F Ts := by
  rcases eq_or_lt_of_le hTs with rfl | hpos
  · simp [mpcShiftState_apply, hx_F0]
  · rw [mpcShiftState_of_lt _ _ (sub_lt_self T hpos), sub_sub_cancel]

/-- **Shifted-tail candidate control input** on `[0, T]` shifting `u` by `Ts` on `[0, T - Ts)`
and switching to `u_F` on `[T - Ts, T]`. -/
noncomputable def mpcShiftControl (Ts T : ℝ) (u u_F : ℝ → U) (τ : ℝ) : U :=
  if τ < T - Ts then u (τ + Ts) else u_F (τ - (T - Ts))

theorem mpcShiftControl_def (Ts T : ℝ) (u u_F : ℝ → U) :
    mpcShiftControl Ts T u u_F = fun τ ↦ if τ < T - Ts then u (τ + Ts) else u_F (τ - (T - Ts)) := by
  rfl

@[simp, grind =] theorem mpcShiftControl_apply (Ts T : ℝ) (u u_F : ℝ → U) (τ : ℝ) :
    mpcShiftControl Ts T u u_F τ =
      if τ < T - Ts then u (τ + Ts) else u_F (τ - (T - Ts)) := by rfl

theorem mpcShiftControl_of_lt {Ts T : ℝ} (u u_F : ℝ → U) {τ : ℝ} (hτ : τ < T - Ts) :
    mpcShiftControl Ts T u u_F τ = u (τ + Ts) := ite_eq_left_iff.mpr fun h ↦ absurd hτ h

theorem mpcShiftControl_of_le {Ts T : ℝ} (u u_F : ℝ → U) {τ : ℝ} (hτ : T - Ts ≤ τ) :
    mpcShiftControl Ts T u u_F τ = u_F (τ - (T - Ts)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)

end ShiftDefs

section Trajectories

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma uIoc_subset_uIoc_of_uIcc_subset {a b c d : ℝ} (h : uIcc c d ⊆ uIcc a b) :
    uIoc c d ⊆ uIoc a b := fun _ ht ↦
  ⟨lt_of_le_of_lt (h ⟨le_rfl, min_le_max⟩).1 ht.1, ht.2.trans (h ⟨min_le_max, le_rfl⟩).2⟩

private lemma mem_uIcc_add_right_iff {a b s τ : ℝ} :
    τ + s ∈ uIcc (a + s) (b + s) ↔ τ ∈ uIcc a b := by
  simp only [uIcc, mem_Icc, min_add_add_right, max_add_add_right, add_le_add_iff_right]

private lemma mem_uIoc_add_right_iff {a b s τ : ℝ} :
    τ + s ∈ uIoc (a + s) (b + s) ↔ τ ∈ uIoc a b := by
  simp only [uIoc, mem_Ioc, min_add_add_right, max_add_add_right, add_lt_add_iff_right,
    add_le_add_iff_right]

private lemma absolutelyContinuousOnInterval_comp_add_right {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {a b s : ℝ} (hγ : AbsolutelyContinuousOnInterval γ (a + s) (b + s)) :
    AbsolutelyContinuousOnInterval (fun τ ↦ γ (τ + s)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hγ ε hε
  refine ⟨δ, hδ, fun E hEd hsum ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ ((E.2 i).1 + s, (E.2 i).2 + s))
  have hE'd : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (a + s) (b + s) := by
    refine ⟨fun i hi ↦ ⟨mem_uIcc_add_right_iff.mpr (hEd.1 i hi).1,
      mem_uIcc_add_right_iff.mpr (hEd.1 i hi).2⟩, fun i hi j hj hij ↦ ?_⟩
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hy₁' : (y - s) + s ∈ uIoc ((E.2 i).1 + s) ((E.2 i).2 + s) := by
      simpa [E', sub_add_cancel] using hy₁
    have hy₂' : (y - s) + s ∈ uIoc ((E.2 j).1 + s) ((E.2 j).2 + s) := by
      simpa [E', sub_add_cancel] using hy₂
    exact Set.disjoint_left.mp (hEd.2 hi hj hij)
      (mem_uIoc_add_right_iff.mp hy₁') (mem_uIoc_add_right_iff.mp hy₂')
  exact hE E' hE'd (by simpa only [E', dist_add_right] using hsum)

/-- **Carathéodory / absolutely continuous controlled trajectory** between `a` and `b`:
`x a = x₀`, `x` is absolutely continuous on `[[a, b]]`, `τ ↦ f (x τ) (u τ)` is Bochner
interval-integrable on `a..b`, and `x` has derivative `f (x τ) (u τ)` a.e. on `uIoc a b`. -/
def IsACTrajectoryOn (f : E → U → E) (a b : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
    IntervalIntegrable (fun τ ↦ f (x τ) (u τ)) volume a b ∧
    ∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt x (f (x τ) (u τ)) τ

theorem isACTrajectoryOn_def (f : E → U → E) (a b : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsACTrajectoryOn f a b x₀ x u = (x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
      IntervalIntegrable (fun τ ↦ f (x τ) (u τ)) volume a b ∧
      ∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt x (f (x τ) (u τ)) τ) := by rfl

@[simp, grind =]
theorem isACTrajectoryOn_iff {f : E → U → E} {a b : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} :
    IsACTrajectoryOn f a b x₀ x u ↔ x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
      IntervalIntegrable (fun τ ↦ f (x τ) (u τ)) volume a b ∧
      ∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt x (f (x τ) (u τ)) τ := Iff.rfl

section TrajectoryAPI

variable {f : E → U → E} {a b : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}

theorem IsACTrajectoryOn.init (h : IsACTrajectoryOn f a b x₀ x u) : x a = x₀ := h.1

theorem IsACTrajectoryOn.absolutelyContinuousOnInterval (h : IsACTrajectoryOn f a b x₀ x u) :
    AbsolutelyContinuousOnInterval x a b := h.2.1

theorem IsACTrajectoryOn.continuousOn (h : IsACTrajectoryOn f a b x₀ x u) :
    ContinuousOn x (uIcc a b) := h.2.1.continuousOn

theorem IsACTrajectoryOn.intervalIntegrable (h : IsACTrajectoryOn f a b x₀ x u) :
    IntervalIntegrable (fun τ ↦ f (x τ) (u τ)) volume a b := h.2.2.1

theorem IsACTrajectoryOn.ae_hasDerivAt (h : IsACTrajectoryOn f a b x₀ x u) :
    ∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt x (f (x τ) (u τ)) τ := h.2.2.2

/-- Congruence for `Dynamics.IsACTrajectoryOn` under `EqOn` on `uIcc a b` and a.e. control
equality on `uIoc a b`. -/
theorem IsACTrajectoryOn.congr {x' : ℝ → E} {u' : ℝ → U} (h : IsACTrajectoryOn f a b x₀ x u)
    (hx : EqOn x x' (uIcc a b)) (hu : ∀ᵐ τ, τ ∈ uIoc a b → u τ = u' τ) :
    IsACTrajectoryOn f a b x₀ x' u' := by
  refine ⟨(hx left_mem_uIcc).symm.trans h.init, h.absolutelyContinuousOnInterval.congr hx, ?_, ?_⟩
  · refine h.intervalIntegrable.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hu] with τ hτ hmem using by rw [hx (uIoc_subset_uIcc hmem), hτ hmem]
  · filter_upwards [h.ae_hasDerivAt, hu, (by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ max a b)] with
      τ hd hτ hne hmem
    have hev : x =ᶠ[𝓝 τ] x' :=
      eventuallyEq_of_mem (Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hne)) fun _ hs ↦ hx hs
    rw [← hx (uIoc_subset_uIcc hmem), ← hτ hmem]
    exact (hd hmem).congr_of_eventuallyEq hev.symm

/-- Sufficient condition for `Dynamics.IsACTrajectoryOn` from continuity and differentiability
outside a countable breakpoint set `s`. -/
theorem IsACTrajectoryOn.of_hasDerivAt_off_countable {s : Set ℝ} (hinit : x a = x₀)
    (hcont : ContinuousOn x (uIcc a b)) (hs : s.Countable)
    (hderiv : ∀ τ ∈ Ioo (min a b) (max a b) \ s, HasDerivAt x (f (x τ) (u τ)) τ)
    (hint : IntervalIntegrable (fun τ ↦ f (x τ) (u τ)) volume a b) :
    IsACTrajectoryOn f a b x₀ x u := by
  refine ⟨hinit, hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hs hderiv hint,
    hint, ?_⟩
  filter_upwards [(hs.insert (max a b)).ae_notMem volume] with τ hτ hmem
  exact hderiv τ ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ hτ (Or.inl h))⟩, fun h ↦ hτ (Or.inr h)⟩

/-- Along `Dynamics.IsACTrajectoryOn`, the directional derivative of any `C¹` scalar map `φ` is
interval-integrable. -/
theorem IsACTrajectoryOn.intervalIntegrable_fderiv (h : IsACTrajectoryOn f a b x₀ x u)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IntervalIntegrable (fun τ ↦ fderiv ℝ φ (x τ) (f (x τ) (u τ))) volume a b := by
  have hcomp : AbsolutelyContinuousOnInterval (φ ∘ x) a b :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt h.absolutelyContinuousOnInterval
      fun _ _ ↦ hφ.contDiffAt
  refine hcomp.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [h.ae_hasDerivAt] with τ hd hmem
  exact ((hφ.differentiable one_ne_zero (x τ)).hasFDerivAt.comp_hasDerivAt τ (hd hmem)).deriv

/-- **Fundamental theorem of calculus along a controlled trajectory** for `C¹` `φ : E → ℝ`. -/
theorem IsACTrajectoryOn.integral_fderiv_apply_eq_sub (h : IsACTrajectoryOn f a b x₀ x u)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ τ in a..b, fderiv ℝ φ (x τ) (f (x τ) (u τ)) = φ (x b) - φ x₀ := by
  rw [← h.init]
  exact h.absolutelyContinuousOnInterval.integral_fderiv_apply_eq_sub h.ae_hasDerivAt hφ

/-- **Hahn–Banach norm-displacement bound** along a controlled trajectory on `[a, b]` (`a ≤ b`). -/
theorem IsACTrajectoryOn.norm_sub_le_integral_norm (hab : a ≤ b)
    (h : IsACTrajectoryOn f a b x₀ x u) :
    ‖x b - x₀‖ ≤ ∫ τ in a..b, ‖f (x τ) (u τ)‖ := by
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (x b - x₀)
  have hg_eq' : g (x b - x₀) = ‖x b - x₀‖ := by simpa using hg_eq
  have hftc := h.integral_fderiv_apply_eq_sub g.contDiff
  simp only [ContinuousLinearMap.fderiv] at hftc
  rw [← hg_eq', map_sub, ← hftc]
  refine intervalIntegral.integral_mono_on hab ?_ h.intervalIntegrable.norm fun τ _ ↦ ?_
  · simpa only [ContinuousLinearMap.fderiv] using h.intervalIntegrable_fderiv g.contDiff
  · exact (le_abs_self _).trans ((g.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hg_norm))

/-- Subinterval restriction of `Dynamics.IsACTrajectoryOn` under `uIcc c d ⊆ uIcc a b`. -/
theorem IsACTrajectoryOn.mono {c d : ℝ} (h : IsACTrajectoryOn f a b x₀ x u)
    (hsub : uIcc c d ⊆ uIcc a b) : IsACTrajectoryOn f c d (x c) x u := by
  refine ⟨rfl, h.absolutelyContinuousOnInterval.mono hsub, h.intervalIntegrable.mono_set hsub, ?_⟩
  filter_upwards [h.ae_hasDerivAt] with τ hd hmem
  exact hd (uIoc_subset_uIoc_of_uIcc_subset hsub hmem)

/-- Oriented subinterval restriction of `Dynamics.IsACTrajectoryOn` for `a ≤ c ≤ d ≤ b`. -/
theorem IsACTrajectoryOn.mono_Icc {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (h : IsACTrajectoryOn f a b x₀ x u) : IsACTrajectoryOn f c d (x c) x u :=
  h.mono (by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb)

end TrajectoryAPI

/-- Degenerate zero-length controlled trajectory at `a`. -/
theorem IsACTrajectoryOn.refl (f : E → U → E) (a : ℝ) (x : ℝ → E) (u : ℝ → U) :
    IsACTrajectoryOn f a a (x a) x u :=
  ⟨rfl, .refl x a, IntervalIntegrable.refl, by simp⟩

/-- Time-shift invariance of `Dynamics.IsACTrajectoryOn`. -/
theorem IsACTrajectoryOn.shift {f : E → U → E} {a b : ℝ} (s : ℝ) {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} (h : IsACTrajectoryOn f (a + s) (b + s) x₀ x u) :
    IsACTrajectoryOn f a b x₀ (fun τ ↦ x (τ + s)) (fun τ ↦ u (τ + s)) := by
  refine ⟨h.init, absolutelyContinuousOnInterval_comp_add_right h.absolutelyContinuousOnInterval,
    by simpa only [add_sub_cancel_right] using h.intervalIntegrable.comp_add_right s, ?_⟩
  have hmp : MeasurePreserving (fun τ : ℝ ↦ τ + s) volume volume :=
    measurePreserving_add_right volume s
  filter_upwards [hmp.quasiMeasurePreserving.ae h.ae_hasDerivAt] with τ hd hmem
  simpa only [Function.comp_def, one_smul] using
    (hd (mem_uIoc_add_right_iff.mpr hmem)).scomp τ ((hasDerivAt_id' τ).add_const s)

/-- Transitive gluing of `Dynamics.IsACTrajectoryOn` across `a ≤ b ≤ c`. -/
theorem IsACTrajectoryOn.trans {f : E → U → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {x₀ : E} {x : ℝ → E} {u : ℝ → U} (h₁ : IsACTrajectoryOn f a b x₀ x u)
    (h₂ : IsACTrajectoryOn f b c (x b) x u) : IsACTrajectoryOn f a c x₀ x u := by
  refine ⟨h₁.init, h₁.absolutelyContinuousOnInterval.trans h₂.absolutelyContinuousOnInterval,
    h₁.intervalIntegrable.trans h₂.intervalIntegrable, ?_⟩
  filter_upwards [h₁.ae_hasDerivAt, h₂.ae_hasDerivAt] with τ hd₁ hd₂ hmem
  rw [uIoc_of_le (hab.trans hbc)] at hmem
  rcases le_or_gt τ b with hτb | hbτ
  · exact hd₁ (by rw [uIoc_of_le hab]; exact ⟨hmem.1, hτb⟩)
  · exact hd₂ (by rw [uIoc_of_le hbc]; exact ⟨hbτ, hmem.2⟩)

/-- **Shifted-tail trajectory concatenation**: gluing `(x, u)` shifted by `Ts` on `[0, T - Ts]`
with `(x_F, u_F)` on `[T - Ts, T]` yields a controlled trajectory on `[0, T]` from `x Ts`. -/
theorem isACTrajectoryOn_mpcShift {f : E → U → E} {Ts T : ℝ} (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    {x₀ : E} {x x_F : ℝ → E} {u u_F : ℝ → U} (hx : IsACTrajectoryOn f 0 T x₀ x u)
    (hx_F : IsACTrajectoryOn f 0 Ts (x T) x_F u_F) :
    IsACTrajectoryOn f 0 T (x Ts) (mpcShiftState Ts T x x_F) (mpcShiftControl Ts T u u_F) := by
  have h1 : IsACTrajectoryOn f 0 (T - Ts) (x Ts)
      (mpcShiftState Ts T x x_F) (mpcShiftControl Ts T u u_F) := by
    have hsub : IsACTrajectoryOn f (0 + Ts) ((T - Ts) + Ts) (x Ts) x u := by
      simpa only [zero_add, sub_add_cancel] using hx.mono_Icc hTs hTsT le_rfl
    refine (hsub.shift Ts).congr (fun τ hτ ↦ ?_) ?_
    · rw [uIcc_of_le (sub_nonneg.mpr hTsT)] at hτ
      exact (mpcShiftState_of_le x x_F hτ.2).symm
    · filter_upwards [(by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ T - Ts)] with τ hne hmem
      rw [uIoc_of_le (sub_nonneg.mpr hTsT)] at hmem
      exact (mpcShiftControl_of_lt u u_F (lt_of_le_of_ne hmem.2 hne)).symm
  have hmid : mpcShiftState Ts T x x_F (T - Ts) = x T := by
    rw [mpcShiftState_of_le _ _ le_rfl, sub_add_cancel]
  have h2 : IsACTrajectoryOn f (T - Ts) T (mpcShiftState Ts T x x_F (T - Ts))
      (mpcShiftState Ts T x x_F) (mpcShiftControl Ts T u u_F) := by
    have hsh : IsACTrajectoryOn f ((T - Ts) + -(T - Ts)) (T + -(T - Ts)) (x T) x_F u_F := by
      simpa only [add_neg_cancel, ← sub_eq_add_neg, sub_sub_cancel] using hx_F
    rw [hmid]
    refine (hsh.shift (-(T - Ts))).congr (fun τ hτ ↦ ?_) ?_
    · rw [uIcc_of_le (sub_le_self T hTs)] at hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hlt
      · simp [hx_F.init]
      · simp only [← sub_eq_add_neg, mpcShiftState_of_lt x x_F hlt]
    · filter_upwards with τ hmem
      rw [uIoc_of_le (sub_le_self T hTs)] at hmem
      simp only [← sub_eq_add_neg, mpcShiftControl_of_le u u_F hmem.1.le]
  exact h1.trans (sub_nonneg.mpr hTsT) (sub_le_self T hTs) h2

/-- Global Lipschitz continuity on `[0, ∞)` for a controlled trajectory with velocity norm bounded
almost everywhere on `(0, ∞)` by `M ≥ 0`. -/
theorem lipschitzOnWith_of_isACTrajectoryOn_bound {f : E → U → E} {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} {M : ℝ} (hM : 0 ≤ M) (hAC : ∀ b ≥ (0 : ℝ), IsACTrajectoryOn f 0 b x₀ x u)
    (hbound : ∀ᵐ t, 0 < t → ‖f (x t) (u t)‖ ≤ M) :
    LipschitzOnWith M.toNNReal x (Ici 0) := by
  have hpair : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → dist (x s) (x t) ≤ M * (t - s) := by
    intro s t hs hst
    have hsub := (hAC t (hs.trans hst)).mono_Icc hs hst le_rfl
    rw [dist_comm, dist_eq_norm]
    refine (hsub.norm_sub_le_integral_norm hst).trans ?_
    have hmono : ∫ τ in s..t, ‖f (x τ) (u τ)‖ ≤ ∫ _ in s..t, M := by
      refine intervalIntegral.integral_mono_ae_restrict hst hsub.intervalIntegrable.norm
        intervalIntegrable_const ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [hbound, (by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ s)] with τ hτ hne hmem
      exact hτ (lt_of_le_of_lt hs (lt_of_le_of_ne hmem.1 hne.symm))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) M] using hmono
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal M hM]
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hpair hs hst
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hpair ht hts

/-- Uniform continuity on `[0, ∞)` for a controlled trajectory with velocity norm bounded almost
everywhere on `(0, ∞)` by `M ≥ 0`. -/
theorem uniformContinuousOn_of_isACTrajectoryOn_bound {f : E → U → E} {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} {M : ℝ} (hM : 0 ≤ M) (hAC : ∀ b ≥ (0 : ℝ), IsACTrajectoryOn f 0 b x₀ x u)
    (hbound : ∀ᵐ t, 0 < t → ‖f (x t) (u t)‖ ≤ M) : UniformContinuousOn x (Ici 0) :=
  (lipschitzOnWith_of_isACTrajectoryOn_bound hM hAC hbound).uniformContinuousOn

end Trajectories

/-! ### 2. Constrained finite-horizon Bolza problem and control-Lyapunov terminal pairs -/

section OCPAndTerminalCLF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Admissible / feasible open-loop process** for the constrained finite-horizon optimal control
problem on `[0, T]` from `x₀`, with state set `X_set`, input set `U_set`, and terminal set
`F_term`. -/
def IsFeasibleOCP (f : E → U → E) (X_set : Set E) (U_set : Set U) (F_term : Set E)
    (T : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsACTrajectoryOn f 0 T x₀ x u ∧ (∀ τ ∈ Icc 0 T, x τ ∈ X_set ∧ u τ ∈ U_set) ∧ x T ∈ F_term

theorem isFeasibleOCP_def (f : E → U → E) (X_set : Set E) (U_set : Set U) (F_term : Set E)
    (T : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsFeasibleOCP f X_set U_set F_term T x₀ x u =
      (IsACTrajectoryOn f 0 T x₀ x u ∧
        (∀ τ ∈ Icc 0 T, x τ ∈ X_set ∧ u τ ∈ U_set) ∧ x T ∈ F_term) := by rfl

@[simp, grind =]
theorem isFeasibleOCP_iff {f : E → U → E} {X_set : Set E} {U_set : Set U} {F_term : Set E}
    {T : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} :
    IsFeasibleOCP f X_set U_set F_term T x₀ x u ↔
      IsACTrajectoryOn f 0 T x₀ x u ∧
        (∀ τ ∈ Icc 0 T, x τ ∈ X_set ∧ u τ ∈ U_set) ∧ x T ∈ F_term := Iff.rfl

/-- Decomposition of output constraints `h (x τ) ∈ Y_set` via `X_set ∩ h ⁻¹' Y_set`. -/
theorem isFeasibleOCP_inter_preimage_iff {Y : Type*} (f : E → U → E) (X_set : Set E)
    (h : E → Y) (Y_set : Set Y) (U_set : Set U) (F_term : Set E) (T : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) :
    IsFeasibleOCP f (X_set ∩ h ⁻¹' Y_set) U_set F_term T x₀ x u ↔
      IsFeasibleOCP f X_set U_set F_term T x₀ x u ∧ ∀ τ ∈ Icc 0 T, h (x τ) ∈ Y_set := by
  simp only [isFeasibleOCP_iff, mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨ha, hm, ht⟩ ↦ ⟨⟨ha, fun τ hτ ↦ ⟨(hm τ hτ).1.1, (hm τ hτ).2⟩, ht⟩,
    fun τ hτ ↦ (hm τ hτ).1.2⟩,
    fun ⟨⟨ha, hm, ht⟩, ho⟩ ↦ ⟨ha, fun τ hτ ↦ ⟨⟨(hm τ hτ).1, ho τ hτ⟩, (hm τ hτ).2⟩, ht⟩⟩

/-- **Optimal open-loop solution** of the constrained finite-horizon Bolza problem on `[0, T]`
minimizing `Dynamics.bolzaCost (fun _ ↦ L) E_term 0 T` over all feasible integrable processes. -/
def IsOptimalOCP (f : E → U → E) (L : E → U → ℝ) (E_term : E → ℝ)
    (X_set : Set E) (U_set : Set U) (F_term : Set E) (T : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsFeasibleOCP f X_set U_set F_term T x₀ x u ∧
    IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T ∧
    ∀ x' u', IsFeasibleOCP f X_set U_set F_term T x₀ x' u' →
      IntervalIntegrable (fun τ ↦ L (x' τ) (u' τ)) volume 0 T →
      bolzaCost (fun _ ↦ L) E_term 0 T x u ≤ bolzaCost (fun _ ↦ L) E_term 0 T x' u'

theorem isOptimalOCP_def (f : E → U → E) (L : E → U → ℝ) (E_term : E → ℝ)
    (X_set : Set E) (U_set : Set U) (F_term : Set E) (T : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) :
    IsOptimalOCP f L E_term X_set U_set F_term T x₀ x u =
      (IsFeasibleOCP f X_set U_set F_term T x₀ x u ∧
        IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T ∧
        ∀ x' u', IsFeasibleOCP f X_set U_set F_term T x₀ x' u' →
          IntervalIntegrable (fun τ ↦ L (x' τ) (u' τ)) volume 0 T →
          bolzaCost (fun _ ↦ L) E_term 0 T x u ≤ bolzaCost (fun _ ↦ L) E_term 0 T x' u') := by
  rfl

@[simp, grind =]
theorem isOptimalOCP_iff {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ} {X_set : Set E}
    {U_set : Set U} {F_term : Set E} {T : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} :
    IsOptimalOCP f L E_term X_set U_set F_term T x₀ x u ↔
      IsFeasibleOCP f X_set U_set F_term T x₀ x u ∧
        IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T ∧
        ∀ x' u', IsFeasibleOCP f X_set U_set F_term T x₀ x' u' →
          IntervalIntegrable (fun τ ↦ L (x' τ) (u' τ)) volume 0 T →
          bolzaCost (fun _ ↦ L) E_term 0 T x u ≤ bolzaCost (fun _ ↦ L) E_term 0 T x' u' :=
  Iff.rfl

/-- **Control-Lyapunov terminal pair** `(E_term, F_term)` on `[0, Ts]`: `E_term` is `C¹` and
nonnegative on `F_term ⊆ X_set`, and every `x_tilde ∈ F_term` admits an admissible trajectory
`(x_F, u_F)` in `F_term × U_set` on `[0, Ts]` satisfying
`D E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ) ≤ 0` a.e. on `uIoc 0 Ts`. -/
def IsTerminalCLFPair (f : E → U → E) (L : E → U → ℝ) (E_term : E → ℝ)
    (X_set : Set E) (U_set : Set U) (F_term : Set E) (Ts : ℝ) : Prop :=
  ContDiff ℝ 1 E_term ∧ (∀ x ∈ F_term, 0 ≤ E_term x) ∧ F_term ⊆ X_set ∧
    ∀ x_tilde ∈ F_term, ∃ (x_F : ℝ → E) (u_F : ℝ → U),
      IsACTrajectoryOn f 0 Ts x_tilde x_F u_F ∧
        (∀ τ ∈ Icc 0 Ts, x_F τ ∈ F_term ∧ u_F τ ∈ U_set) ∧
        IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts ∧
        ∀ᵐ τ, τ ∈ uIoc 0 Ts →
          fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ) ≤ 0

theorem isTerminalCLFPair_def (f : E → U → E) (L : E → U → ℝ) (E_term : E → ℝ)
    (X_set : Set E) (U_set : Set U) (F_term : Set E) (Ts : ℝ) :
    IsTerminalCLFPair f L E_term X_set U_set F_term Ts =
      (ContDiff ℝ 1 E_term ∧ (∀ x ∈ F_term, 0 ≤ E_term x) ∧ F_term ⊆ X_set ∧
        ∀ x_tilde ∈ F_term, ∃ (x_F : ℝ → E) (u_F : ℝ → U),
          IsACTrajectoryOn f 0 Ts x_tilde x_F u_F ∧
            (∀ τ ∈ Icc 0 Ts, x_F τ ∈ F_term ∧ u_F τ ∈ U_set) ∧
            IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts ∧
            ∀ᵐ τ, τ ∈ uIoc 0 Ts →
              fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ) ≤ 0) := by rfl

@[simp, grind =]
theorem isTerminalCLFPair_iff {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ}
    {X_set : Set E} {U_set : Set U} {F_term : Set E} {Ts : ℝ} :
    IsTerminalCLFPair f L E_term X_set U_set F_term Ts ↔
      ContDiff ℝ 1 E_term ∧ (∀ x ∈ F_term, 0 ≤ E_term x) ∧ F_term ⊆ X_set ∧
        ∀ x_tilde ∈ F_term, ∃ (x_F : ℝ → E) (u_F : ℝ → U),
          IsACTrajectoryOn f 0 Ts x_tilde x_F u_F ∧
            (∀ τ ∈ Icc 0 Ts, x_F τ ∈ F_term ∧ u_F τ ∈ U_set) ∧
            IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts ∧
            ∀ᵐ τ, τ ∈ uIoc 0 Ts →
              fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ) ≤ 0 := Iff.rfl

end OCPAndTerminalCLF

/-- **Closed-set right-endpoint persistence**: if `F_term` is closed, `0 < Ts`, `x_F` is continuous
on `[0, Ts]`, and `x_F τ ∈ F_term` for all `τ ∈ [0, Ts)`, then `x_F Ts ∈ F_term`. -/
theorem mem_terminal_at_end_of_isClosed {E : Type*} [TopologicalSpace E] {F_term : Set E}
    (hF : IsClosed F_term) {Ts : ℝ} (hTs : 0 < Ts) {x_F : ℝ → E}
    (hcont : ContinuousOn x_F (Icc 0 Ts)) (hmem : ∀ τ ∈ Ico 0 Ts, x_F τ ∈ F_term) :
    x_F Ts ∈ F_term := by
  have hcl : Ts ∈ closure (Ico 0 Ts) := by rw [closure_Ico hTs.ne]; exact ⟨hTs.le, le_rfl⟩
  have hne : (𝓝[Ico 0 Ts] Ts).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact hF.mem_of_tendsto ((hcont.continuousWithinAt ⟨hTs.le, le_rfl⟩).mono Ico_subset_Icc_self)
    (eventually_nhdsWithin_of_forall hmem)

/-- **Half-open Fontes terminal criterion**: when `F_term` is closed and `0 < Ts`, checking
invariance and the control-Lyapunov inequality on `[0, Ts)` suffices for `IsTerminalCLFPair`. -/
theorem IsTerminalCLFPair.of_Ico {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ} {X_set : Set E} {U_set : Set U}
    {F_term : Set E} {Ts : ℝ} (hTs : 0 < Ts) (hF_closed : IsClosed F_term)
    (hE_diff : ContDiff ℝ 1 E_term) (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x)
    (hFX : F_term ⊆ X_set)
    (hterm : ∀ x_tilde ∈ F_term, ∃ (x_F : ℝ → E) (u_F : ℝ → U),
      IsACTrajectoryOn f 0 Ts x_tilde x_F u_F ∧
        (∀ τ ∈ Ico 0 Ts, x_F τ ∈ F_term ∧ u_F τ ∈ U_set) ∧
        IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts ∧
        ∀ τ ∈ Ico 0 Ts,
          fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ) ≤ 0) :
    IsTerminalCLFPair f L E_term X_set U_set F_term Ts := by
  refine ⟨hE_diff, hE_nonneg, hFX, fun x_tilde hx_tilde ↦ ?_⟩
  obtain ⟨x_F, u_F, hx_F, hmem, hL, hclf⟩ := hterm x_tilde hx_tilde
  let u_F' : ℝ → U := fun τ ↦ if τ < Ts then u_F τ else u_F 0
  have hae_u : ∀ᵐ τ, τ ∈ uIoc 0 Ts → u_F τ = u_F' τ := by
    filter_upwards [(by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ Ts)] with τ hne hmem_u
    rw [uIoc_of_le hTs.le] at hmem_u
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hmem_u.2 hne) h).symm
  have hx_end : x_F Ts ∈ F_term := mem_terminal_at_end_of_isClosed hF_closed hTs
    (by simpa only [uIcc_of_le hTs.le] using hx_F.continuousOn) fun τ hτ ↦ (hmem τ hτ).1
  refine ⟨x_F, u_F', hx_F.congr (fun _ _ ↦ rfl) hae_u, fun τ hτ ↦ ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact ⟨hx_end, by simp [u_F', (hmem 0 ⟨le_rfl, hTs⟩).2]⟩
    · exact ⟨(hmem τ ⟨hτ.1, hlt⟩).1, by simp [u_F', hlt, (hmem τ ⟨hτ.1, hlt⟩).2]⟩
  · refine hL.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [hae_u] with τ hτ hmem_u using by rw [hτ hmem_u]
  · filter_upwards [hae_u, (by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ Ts)] with τ hτ hne hmem_u
    rw [← hτ hmem_u]
    rw [uIoc_of_le hTs.le] at hmem_u
    exact hclf τ ⟨hmem_u.1.le, lt_of_le_of_ne hmem_u.2 hne⟩

/-! ### 3. Recursive feasibility and fundamental one-step Bolza dissipation -/

/-- Stage-cost Bochner interval-integrability of the shifted-tail candidate on `0..T`. -/
theorem intervalIntegrable_mpcShift {E U : Type*} {L : E → U → ℝ} {Ts T : ℝ} (hTs : 0 ≤ Ts)
    (hTsT : Ts ≤ T) {x x_F : ℝ → E} {u u_F : ℝ → U}
    (hL_x : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T)
    (hL_F : IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts) :
    IntervalIntegrable
      (fun τ ↦ L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ)) volume 0 T := by
  have hsub : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume Ts T :=
    hL_x.mono_set (by
      rw [uIcc_of_le hTsT, uIcc_of_le (hTs.trans hTsT)]; exact Icc_subset_Icc hTs le_rfl)
  have h1 : IntervalIntegrable
      (fun τ ↦ L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ))
      volume 0 (T - Ts) := by
    have hsh : IntervalIntegrable (fun τ ↦ L (x (τ + Ts)) (u (τ + Ts))) volume 0 (T - Ts) := by
      simpa only [sub_self] using hsub.comp_add_right Ts
    refine hsh.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [(by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ T - Ts)] with τ hne hmem
    rw [uIoc_of_le (sub_nonneg.mpr hTsT)] at hmem
    rw [mpcShiftState_of_le _ _ hmem.2, mpcShiftControl_of_lt _ _ (lt_of_le_of_ne hmem.2 hne)]
  have h2 : IntervalIntegrable
      (fun τ ↦ L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ))
      volume (T - Ts) T := by
    have hsh : IntervalIntegrable
        (fun τ ↦ L (x_F (τ + -(T - Ts))) (u_F (τ + -(T - Ts)))) volume (T - Ts) T := by
      simpa only [← sub_eq_add_neg, sub_neg_eq_add, zero_add, add_sub_cancel] using
        hL_F.comp_add_right (-(T - Ts))
    refine hsh.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards with τ hmem
    rw [uIoc_of_le (sub_le_self T hTs)] at hmem
    simp only [← sub_eq_add_neg, mpcShiftState_of_lt x x_F hmem.1,
      mpcShiftControl_of_le u u_F hmem.1.le]
  exact h1.trans h2

/-- **Exact algebraic decomposition of the Bolza cost** of the shifted-tail candidate on `[0, T]`.
-/
theorem bolzaCost_mpcShift_eq {E U : Type*} {L : E → U → ℝ} {E_term : E → ℝ} {Ts T : ℝ}
    (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T) {x x_F : ℝ → E} {u u_F : ℝ → U} (hx_F0 : x_F 0 = x T)
    (hL_x : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T)
    (hL_F : IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts) :
    bolzaCost (fun _ ↦ L) E_term 0 T (mpcShiftState Ts T x x_F) (mpcShiftControl Ts T u u_F) =
      bolzaCost (fun _ ↦ L) E_term 0 T x u - (∫ τ in (0 : ℝ)..Ts, L (x τ) (u τ)) +
        ((∫ τ in (0 : ℝ)..Ts, L (x_F τ) (u_F τ)) + E_term (x_F Ts) - E_term (x T)) := by
  have hint_shift := intervalIntegrable_mpcShift hTs hTsT hL_x hL_F
  have hint1 := hint_shift.mono_set (c := 0) (d := T - Ts) (by
    rw [uIcc_of_le (sub_nonneg.mpr hTsT), uIcc_of_le (hTs.trans hTsT)]
    exact Icc_subset_Icc le_rfl (sub_le_self T hTs))
  have hint2 := hint_shift.mono_set (c := T - Ts) (d := T) (by
    rw [uIcc_of_le (sub_le_self T hTs), uIcc_of_le (hTs.trans hTsT)]
    exact Icc_subset_Icc (sub_nonneg.mpr hTsT) le_rfl)
  have hI1 : (∫ τ in (0 : ℝ)..(T - Ts),
      L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ)) =
      ∫ s in Ts..T, L (x s) (u s) := by
    have hc : (∫ τ in (0 : ℝ)..(T - Ts),
        L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ)) =
        ∫ τ in (0 : ℝ)..(T - Ts), L (x (τ + Ts)) (u (τ + Ts)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ T - Ts)] with τ hne hmem
      rw [uIoc_of_le (sub_nonneg.mpr hTsT)] at hmem
      rw [mpcShiftState_of_le _ _ hmem.2, mpcShiftControl_of_lt _ _ (lt_of_le_of_ne hmem.2 hne)]
    rw [hc, intervalIntegral.integral_comp_add_right (fun s ↦ L (x s) (u s)) Ts, zero_add,
      sub_add_cancel]
  have hI2 : (∫ τ in (T - Ts)..T,
      L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ)) =
      ∫ s in (0 : ℝ)..Ts, L (x_F s) (u_F s) := by
    have hc : (∫ τ in (T - Ts)..T,
        L (mpcShiftState Ts T x x_F τ) (mpcShiftControl Ts T u u_F τ)) =
        ∫ τ in (T - Ts)..T, L (x_F (τ - (T - Ts))) (u_F (τ - (T - Ts))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hmem
      rw [uIoc_of_le (sub_le_self T hTs)] at hmem
      rw [mpcShiftState_of_lt _ _ hmem.1, mpcShiftControl_of_le _ _ hmem.1.le]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun s ↦ L (x_F s) (u_F s)) (T - Ts),
      sub_self, sub_sub_cancel]
  have hx1 := hL_x.mono_set (c := 0) (d := Ts) (by
    rw [uIcc_of_le hTs, uIcc_of_le (hTs.trans hTsT)]; exact Icc_subset_Icc le_rfl hTsT)
  have hx2 := hL_x.mono_set (c := Ts) (d := T) (by
    rw [uIcc_of_le hTsT, uIcc_of_le (hTs.trans hTsT)]; exact Icc_subset_Icc hTs le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hx1 hx2
  rw [bolzaCost_apply, bolzaCost_apply, mpcShiftState_end hTs hx_F0,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2]
  linarith [hsplit]

section Dissipation

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One-step recursive feasibility of the shifted-tail candidate** from `x Ts`. -/
theorem isFeasibleOCP_mpcShift {f : E → U → E} {X_set : Set E} {U_set : Set U}
    {F_term : Set E} {Ts T : ℝ} (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T) (hFX : F_term ⊆ X_set)
    {x₀ : E} {x x_F : ℝ → E} {u u_F : ℝ → U}
    (hfeas : IsFeasibleOCP f X_set U_set F_term T x₀ x u)
    (hx_F : IsACTrajectoryOn f 0 Ts (x T) x_F u_F)
    (hmem_F : ∀ τ ∈ Icc 0 Ts, x_F τ ∈ F_term ∧ u_F τ ∈ U_set) :
    IsFeasibleOCP f X_set U_set F_term T (x Ts) (mpcShiftState Ts T x x_F)
      (mpcShiftControl Ts T u u_F) := by
  refine ⟨isACTrajectoryOn_mpcShift hTs hTsT hfeas.1 hx_F, fun τ hτ ↦ ⟨?_, ?_⟩, ?_⟩
  · by_cases hle : τ ≤ T - Ts
    · rw [mpcShiftState_of_le _ _ hle]
      exact (hfeas.2.1 (τ + Ts) ⟨add_nonneg hτ.1 hTs, by linarith⟩).1
    · rw [mpcShiftState_of_lt _ _ (not_le.mp hle)]
      exact hFX (hmem_F (τ - (T - Ts)) ⟨by linarith, by linarith [hτ.2]⟩).1
  · by_cases hlt : τ < T - Ts
    · rw [mpcShiftControl_of_lt _ _ hlt]
      exact (hfeas.2.1 (τ + Ts) ⟨add_nonneg hτ.1 hTs, by linarith⟩).2
    · rw [mpcShiftControl_of_le _ _ (not_lt.mp hlt)]
      exact (hmem_F (τ - (T - Ts)) ⟨by linarith, by linarith [hτ.2]⟩).2
  · rw [mpcShiftState_end hTs hx_F.init]
    exact (hmem_F Ts ⟨hTs, le_rfl⟩).1

/-- **Fundamental one-step Bolza dissipation inequality** for the shifted-tail candidate. -/
theorem bolzaCost_mpcShift_le {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ} {Ts T : ℝ}
    (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T) (hE_diff : ContDiff ℝ 1 E_term)
    {x x_F : ℝ → E} {u u_F : ℝ → U} (hx_F : IsACTrajectoryOn f 0 Ts (x T) x_F u_F)
    (hL_x : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T)
    (hL_F : IntervalIntegrable (fun τ ↦ L (x_F τ) (u_F τ)) volume 0 Ts)
    (hclf : ∀ᵐ τ, τ ∈ uIoc 0 Ts →
      fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ) ≤ 0) :
    bolzaCost (fun _ ↦ L) E_term 0 T (mpcShiftState Ts T x x_F) (mpcShiftControl Ts T u u_F) ≤
      bolzaCost (fun _ ↦ L) E_term 0 T x u - ∫ τ in (0 : ℝ)..Ts, L (x τ) (u τ) := by
  rw [bolzaCost_mpcShift_eq hTs hTsT hx_F.init hL_x hL_F]
  have hftc := hx_F.integral_fderiv_apply_eq_sub hE_diff
  have hdf := hx_F.intervalIntegrable_fderiv hE_diff
  have hsum : (∫ τ in (0 : ℝ)..Ts, L (x_F τ) (u_F τ)) + (E_term (x_F Ts) - E_term (x T)) =
      ∫ τ in (0 : ℝ)..Ts, (fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ)) := by
    rw [← hftc, add_comm, ← intervalIntegral.integral_add hdf hL_F]
  have hmono : (∫ τ in (0 : ℝ)..Ts,
      (fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ))) ≤
      ∫ _ in (0 : ℝ)..Ts, (0 : ℝ) := by
    refine intervalIntegral.integral_mono_ae_restrict hTs (hdf.add hL_F) intervalIntegrable_const
      ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [hclf, (by simp [ae_iff] : ∀ᵐ τ : ℝ, τ ≠ 0)] with τ hτ hne hmem
    exact hτ (by rw [uIoc_of_le hTs]; exact ⟨lt_of_le_of_ne hmem.1 hne.symm, hmem.2⟩)
  linarith [hsum, (by simpa using hmono :
    (∫ τ in (0 : ℝ)..Ts,
      (fderiv ℝ E_term (x_F τ) (f (x_F τ) (u_F τ)) + L (x_F τ) (u_F τ))) ≤ 0)]

/-- Existence of a feasible, stage-integrable shifted candidate at `x Ts` satisfying one-step
Bolza dissipation under `IsTerminalCLFPair`. -/
theorem exists_isFeasibleOCP_step_dissipation {f : E → U → E} {L : E → U → ℝ}
    {E_term : E → ℝ} {X_set : Set E} {U_set : Set U} {F_term : Set E} {Ts T : ℝ}
    (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : IsTerminalCLFPair f L E_term X_set U_set F_term Ts) {x₀ : E} {x : ℝ → E}
    {u : ℝ → U} (hfeas : IsFeasibleOCP f X_set U_set F_term T x₀ x u)
    (hL_x : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T) :
    ∃ (x_hat : ℝ → E) (u_hat : ℝ → U),
      IsFeasibleOCP f X_set U_set F_term T (x Ts) x_hat u_hat ∧
        IntervalIntegrable (fun τ ↦ L (x_hat τ) (u_hat τ)) volume 0 T ∧
        bolzaCost (fun _ ↦ L) E_term 0 T x_hat u_hat ≤
          bolzaCost (fun _ ↦ L) E_term 0 T x u - ∫ τ in (0 : ℝ)..Ts, L (x τ) (u τ) := by
  obtain ⟨hE_diff, _, hFX, hF_ext⟩ := hterm
  obtain ⟨x_F, u_F, hx_F, hmem_F, hL_F, hclf⟩ := hF_ext (x T) hfeas.2.2
  exact ⟨mpcShiftState Ts T x x_F, mpcShiftControl Ts T u u_F,
    isFeasibleOCP_mpcShift hTs hTsT hFX hfeas hx_F hmem_F,
    intervalIntegrable_mpcShift hTs hTsT hL_x hL_F,
    bolzaCost_mpcShift_le hTs hTsT hE_diff hx_F hL_x hL_F hclf⟩

/-- One-step value dissipation for an optimal receding-horizon solution `(x', u')` at `x Ts`. -/
theorem bolzaCost_step_le_of_isOptimalOCP {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ}
    {X_set : Set E} {U_set : Set U} {F_term : Set E} {Ts T : ℝ} (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : IsTerminalCLFPair f L E_term X_set U_set F_term Ts) {x₀ : E} {x x' : ℝ → E}
    {u u' : ℝ → U} (hfeas : IsFeasibleOCP f X_set U_set F_term T x₀ x u)
    (hL_x : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T)
    (hopt : IsOptimalOCP f L E_term X_set U_set F_term T (x Ts) x' u') :
    bolzaCost (fun _ ↦ L) E_term 0 T x' u' ≤
      bolzaCost (fun _ ↦ L) E_term 0 T x u - ∫ τ in (0 : ℝ)..Ts, L (x τ) (u τ) := by
  obtain ⟨x_hat, u_hat, hfeas_hat, hL_hat, hdiss⟩ :=
    exists_isFeasibleOCP_step_dissipation hTs hTsT hterm hfeas hL_x
  exact (hopt.2.2 x_hat u_hat hfeas_hat hL_hat).trans hdiss

end Dissipation

/-! ### 4. Sampled-data receding-horizon rollouts and asymptotic output regulation -/

section Splicing

variable {E U : Type*}

/-- **Sampled-data closed-loop state trajectory** spliced from open-loop segments `x_seq k` on
`[k * Ts, (k + 1) * Ts)`. -/
noncomputable def sampledDataState (Ts : ℝ) (x_seq : ℕ → ℝ → E) (t : ℝ) : E :=
  x_seq ⌊t / Ts⌋₊ (t - ⌊t / Ts⌋₊ * Ts)

theorem sampledDataState_def (Ts : ℝ) (x_seq : ℕ → ℝ → E) :
    sampledDataState Ts x_seq = fun t ↦ x_seq ⌊t / Ts⌋₊ (t - ⌊t / Ts⌋₊ * Ts) := by rfl

@[simp, grind =] theorem sampledDataState_apply (Ts : ℝ) (x_seq : ℕ → ℝ → E) (t : ℝ) :
    sampledDataState Ts x_seq t = x_seq ⌊t / Ts⌋₊ (t - ⌊t / Ts⌋₊ * Ts) := by rfl

theorem sampledDataState_of_mem_Ico {Ts : ℝ} (hTs : 0 < Ts) (x_seq : ℕ → ℝ → E) {k : ℕ}
    {t : ℝ} (ht : t ∈ Ico ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts)) :
    sampledDataState Ts x_seq t = x_seq k (t - (k : ℝ) * Ts) := by
  have hge : (k : ℝ) ≤ t / Ts := (le_div_iff₀ hTs).mpr ht.1
  have hlt : t / Ts < (k : ℝ) + 1 := (div_lt_iff₀ hTs).mpr (by push_cast at ht; exact ht.2)
  rw [sampledDataState_apply, (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hge)).mpr ⟨hge, hlt⟩]

theorem sampledDataState_mul_nat {Ts : ℝ} (hTs : 0 < Ts) (x_seq : ℕ → ℝ → E) (k : ℕ) :
    sampledDataState Ts x_seq ((k : ℝ) * Ts) = x_seq k 0 := by
  rw [sampledDataState_of_mem_Ico hTs x_seq ⟨le_rfl, by push_cast; linarith⟩, sub_self]

theorem sampledDataState_zero {Ts : ℝ} (hTs : 0 < Ts) (x_seq : ℕ → ℝ → E) :
    sampledDataState Ts x_seq 0 = x_seq 0 0 := by
  simpa only [Nat.cast_zero, zero_mul] using sampledDataState_mul_nat hTs x_seq 0

theorem sampledDataState_of_mem_Icc {Ts : ℝ} (hTs : 0 < Ts) {x_seq : ℕ → ℝ → E}
    (hcont_seq : ∀ j : ℕ, x_seq (j + 1) 0 = x_seq j Ts) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts)) :
    sampledDataState Ts x_seq t = x_seq k (t - (k : ℝ) * Ts) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [sampledDataState_mul_nat hTs x_seq (k + 1), hcont_seq k]
    congr 1; push_cast; ring
  · exact sampledDataState_of_mem_Ico hTs x_seq ⟨ht.1, hlt⟩

/-- **Sampled-data closed-loop control input** spliced from open-loop segments `u_seq k` on
`[k * Ts, (k + 1) * Ts)`. -/
noncomputable def sampledDataControl (Ts : ℝ) (u_seq : ℕ → ℝ → U) (t : ℝ) : U :=
  u_seq ⌊t / Ts⌋₊ (t - ⌊t / Ts⌋₊ * Ts)

theorem sampledDataControl_def (Ts : ℝ) (u_seq : ℕ → ℝ → U) :
    sampledDataControl Ts u_seq = fun t ↦ u_seq ⌊t / Ts⌋₊ (t - ⌊t / Ts⌋₊ * Ts) := by rfl

@[simp, grind =] theorem sampledDataControl_apply (Ts : ℝ) (u_seq : ℕ → ℝ → U) (t : ℝ) :
    sampledDataControl Ts u_seq t = u_seq ⌊t / Ts⌋₊ (t - ⌊t / Ts⌋₊ * Ts) := by rfl

theorem sampledDataControl_of_mem_Ico {Ts : ℝ} (hTs : 0 < Ts) (u_seq : ℕ → ℝ → U) {k : ℕ}
    {t : ℝ} (ht : t ∈ Ico ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts)) :
    sampledDataControl Ts u_seq t = u_seq k (t - (k : ℝ) * Ts) := by
  have hge : (k : ℝ) ≤ t / Ts := (le_div_iff₀ hTs).mpr ht.1
  have hlt : t / Ts < (k : ℝ) + 1 := (div_lt_iff₀ hTs).mpr (by push_cast at ht; exact ht.2)
  rw [sampledDataControl_apply, (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hge)).mpr ⟨hge, hlt⟩]

end Splicing

section SampledDataRollout

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dissipative sampled-data receding-horizon open-loop sequence** starting at `x₀`. -/
def IsSampledDataMPCSequence (f : E → U → E) (L : E → U → ℝ) (E_term : E → ℝ)
    (X_set : Set E) (U_set : Set U) (F_term : Set E) (Ts T : ℝ) (x₀ : E)
    (x_seq : ℕ → ℝ → E) (u_seq : ℕ → ℝ → U) : Prop :=
  x_seq 0 0 = x₀ ∧ ∀ k : ℕ,
    IsFeasibleOCP f X_set U_set F_term T (x_seq k 0) (x_seq k) (u_seq k) ∧
      IntervalIntegrable (fun τ ↦ L (x_seq k τ) (u_seq k τ)) volume 0 T ∧
      x_seq (k + 1) 0 = x_seq k Ts ∧
      bolzaCost (fun _ ↦ L) E_term 0 T (x_seq (k + 1)) (u_seq (k + 1)) ≤
        bolzaCost (fun _ ↦ L) E_term 0 T (x_seq k) (u_seq k) -
          ∫ τ in (0 : ℝ)..Ts, L (x_seq k τ) (u_seq k τ)

theorem isSampledDataMPCSequence_def (f : E → U → E) (L : E → U → ℝ) (E_term : E → ℝ)
    (X_set : Set E) (U_set : Set U) (F_term : Set E) (Ts T : ℝ) (x₀ : E)
    (x_seq : ℕ → ℝ → E) (u_seq : ℕ → ℝ → U) :
    IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq =
      (x_seq 0 0 = x₀ ∧ ∀ k : ℕ,
        IsFeasibleOCP f X_set U_set F_term T (x_seq k 0) (x_seq k) (u_seq k) ∧
          IntervalIntegrable (fun τ ↦ L (x_seq k τ) (u_seq k τ)) volume 0 T ∧
          x_seq (k + 1) 0 = x_seq k Ts ∧
          bolzaCost (fun _ ↦ L) E_term 0 T (x_seq (k + 1)) (u_seq (k + 1)) ≤
            bolzaCost (fun _ ↦ L) E_term 0 T (x_seq k) (u_seq k) -
              ∫ τ in (0 : ℝ)..Ts, L (x_seq k τ) (u_seq k τ)) := by rfl

@[simp, grind =]
theorem isSampledDataMPCSequence_iff {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ}
    {X_set : Set E} {U_set : Set U} {F_term : Set E} {Ts T : ℝ} {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U} :
    IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq ↔
      x_seq 0 0 = x₀ ∧ ∀ k : ℕ,
        IsFeasibleOCP f X_set U_set F_term T (x_seq k 0) (x_seq k) (u_seq k) ∧
          IntervalIntegrable (fun τ ↦ L (x_seq k τ) (u_seq k τ)) volume 0 T ∧
          x_seq (k + 1) 0 = x_seq k Ts ∧
          bolzaCost (fun _ ↦ L) E_term 0 T (x_seq (k + 1)) (u_seq (k + 1)) ≤
            bolzaCost (fun _ ↦ L) E_term 0 T (x_seq k) (u_seq k) -
              ∫ τ in (0 : ℝ)..Ts, L (x_seq k τ) (u_seq k τ) := Iff.rfl

section SequenceProps

variable {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ} {X_set : Set E} {U_set : Set U}
  {F_term : Set E} {Ts T : ℝ}

/-- Optimal receding-horizon OCP solutions at `x_seq (k + 1) 0 = x_seq k Ts` form an
`IsSampledDataMPCSequence` under `IsTerminalCLFPair`. -/
theorem isSampledDataMPCSequence_of_isOptimalOCP (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : IsTerminalCLFPair f L E_term X_set U_set F_term Ts) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U} (hinit : x_seq 0 0 = x₀)
    (htrans : ∀ k : ℕ, x_seq (k + 1) 0 = x_seq k Ts)
    (hopt : ∀ k : ℕ,
      IsOptimalOCP f L E_term X_set U_set F_term T (x_seq k 0) (x_seq k) (u_seq k)) :
    IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq :=
  ⟨hinit, fun k ↦ ⟨(hopt k).1, (hopt k).2.1, htrans k,
    bolzaCost_step_le_of_isOptimalOCP hTs hTsT hterm (hopt k).1 (hopt k).2.1
      (by rw [← htrans k]; exact hopt (k + 1))⟩⟩

/-- **Unconditional recursive feasibility via shifted-tail iteration** from any initial feasible,
stage-integrable trajectory `(x_init, u_init)` at `x₀`. -/
theorem exists_isSampledDataMPCSequence_of_feasible (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : IsTerminalCLFPair f L E_term X_set U_set F_term Ts) {x₀ : E}
    {x_init : ℝ → E} {u_init : ℝ → U}
    (hfeas₀ : IsFeasibleOCP f X_set U_set F_term T x₀ x_init u_init)
    (hL₀ : IntervalIntegrable (fun τ ↦ L (x_init τ) (u_init τ)) volume 0 T) :
    ∃ (x_seq : ℕ → ℝ → E) (u_seq : ℕ → ℝ → U),
      x_seq 0 = x_init ∧ u_seq 0 = u_init ∧
        IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq := by
  classical
  let StepType := { p : (ℝ → E) × (ℝ → U) //
    IsFeasibleOCP f X_set U_set F_term T (p.1 0) p.1 p.2 ∧
      IntervalIntegrable (fun τ ↦ L (p.1 τ) (p.2 τ)) volume 0 T }
  have hstep : ∀ s : StepType, ∃ s' : StepType, s'.val.1 0 = s.val.1 Ts ∧
      bolzaCost (fun _ ↦ L) E_term 0 T s'.val.1 s'.val.2 ≤
        bolzaCost (fun _ ↦ L) E_term 0 T s.val.1 s.val.2 -
          ∫ τ in (0 : ℝ)..Ts, L (s.val.1 τ) (s.val.2 τ) := fun s ↦ by
    obtain ⟨xh, uh, hfh, hLh, hd⟩ :=
      exists_isFeasibleOCP_step_dissipation hTs hTsT hterm s.property.1 s.property.2
    have h0 : xh 0 = s.val.1 Ts := hfh.1.init
    exact ⟨⟨(xh, uh), ⟨by dsimp; rwa [h0], hLh⟩⟩, h0, hd⟩
  let s₀ : StepType := ⟨(x_init, u_init), ⟨by dsimp; rwa [hfeas₀.1.init], hL₀⟩⟩
  let seq : ℕ → StepType := fun k ↦ Nat.rec s₀ (fun _ s ↦ (hstep s).choose) k
  refine ⟨fun k ↦ (seq k).val.1, fun k ↦ (seq k).val.2, rfl, rfl, hfeas₀.1.init, fun k ↦ ?_⟩
  exact ⟨(seq k).property.1, (seq k).property.2, (hstep (seq k)).choose_spec.1, (hstep
      (seq k)).choose_spec.2⟩

/-- **Sampled-data optimal recursive feasibility**: if `OCP(x₀)` is feasible and every feasible
state admits an optimal solution, there exists an optimal `IsSampledDataMPCSequence` from `x₀`. -/
theorem sampledDataMPC_recursiveFeasibility (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : IsTerminalCLFPair f L E_term X_set U_set F_term Ts) {x₀ : E}
    (hfeas₀ : ∃ x u, IsFeasibleOCP f X_set U_set F_term T x₀ x u ∧
      IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T)
    (h_att : ∀ z, (∃ x u, IsFeasibleOCP f X_set U_set F_term T z x u ∧
      IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume 0 T) →
      ∃ x_opt u_opt, IsOptimalOCP f L E_term X_set U_set F_term T z x_opt u_opt) :
    ∃ (x_seq : ℕ → ℝ → E) (u_seq : ℕ → ℝ → U),
      IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq ∧
        ∀ k : ℕ, IsOptimalOCP f L E_term X_set U_set F_term T (x_seq k 0) (x_seq k) (u_seq k) := by
  classical
  let OptStep := { p : (ℝ → E) × (ℝ → U) //
    IsOptimalOCP f L E_term X_set U_set F_term T (p.1 0) p.1 p.2 }
  have h0_ex := h_att x₀ hfeas₀
  have h0_opt := h0_ex.choose_spec.choose_spec
  let s₀ : OptStep := ⟨(h0_ex.choose, h0_ex.choose_spec.choose), by dsimp; rwa [h0_opt.1.1.init]⟩
  have hnext : ∀ s : OptStep, ∃ s' : OptStep, s'.val.1 0 = s.val.1 Ts := fun s ↦ by
    obtain ⟨xh, uh, hfh, hLh, _⟩ :=
      exists_isFeasibleOCP_step_dissipation hTs hTsT hterm s.property.1 s.property.2.1
    have hex := h_att (s.val.1 Ts) ⟨xh, uh, hfh, hLh⟩
    have hn := hex.choose_spec.choose_spec
    exact ⟨⟨(hex.choose, hex.choose_spec.choose), by dsimp; rwa [hn.1.1.init]⟩, hn.1.1.init⟩
  let seq : ℕ → OptStep := fun k ↦ Nat.rec s₀ (fun _ s ↦ (hnext s).choose) k
  exact ⟨fun k ↦ (seq k).val.1, fun k ↦ (seq k).val.2,
    isSampledDataMPCSequence_of_isOptimalOCP hTs hTsT hterm h0_opt.1.1.init
      (fun k ↦ (hnext (seq k)).choose_spec) (fun k ↦ (seq k).property),
    fun k ↦ (seq k).property⟩

private lemma isACTrajectoryOn_sampledData_step (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq) (k : ℕ) :
    IsACTrajectoryOn f ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts)
      (sampledDataState Ts x_seq ((k : ℝ) * Ts))
      (sampledDataState Ts x_seq) (sampledDataControl Ts u_seq) := by
  have hk_sub : IsACTrajectoryOn f 0 Ts (x_seq k 0) (x_seq k) (u_seq k) := by
    simpa only [(hseq.2 k).1.1.init] using (hseq.2 k).1.1.mono_Icc le_rfl hTs.le hTsT
  have h0 : IsACTrajectoryOn f (((k : ℝ) * Ts) + -((k : ℝ) * Ts))
      ((((k + 1 : ℕ) : ℝ) * Ts) + -((k : ℝ) * Ts)) (x_seq k 0) (x_seq k) (u_seq k) := by
    convert hk_sub using 2 <;> [ring; (push_cast; ring)]
  rw [sampledDataState_mul_nat hTs]
  have hle : (k : ℝ) * Ts ≤ ((k + 1 : ℕ) : ℝ) * Ts := by push_cast; linarith
  refine (h0.shift (-((k : ℝ) * Ts))).congr (fun t ht ↦ ?_) ?_
  · rw [uIcc_of_le hle] at ht
    simpa only [← sub_eq_add_neg] using
      (sampledDataState_of_mem_Icc hTs (fun j ↦ (hseq.2 j).2.2.1) ht).symm
  · filter_upwards [(by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ ((k + 1 : ℕ) : ℝ) * Ts)] with t hne hmem
    rw [uIoc_of_le hle] at hmem
    simpa only [← sub_eq_add_neg] using
      (sampledDataControl_of_mem_Ico hTs u_seq ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩).symm

/-- For every `b ≥ 0`, `(sampledDataState, sampledDataControl)` is a controlled trajectory on
`[0, b]` starting at `x₀`. -/
theorem sampledDataMPC_isACTrajectoryOn (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    {b : ℝ} (hb : 0 ≤ b) :
    IsACTrajectoryOn f 0 b x₀ (sampledDataState Ts x_seq) (sampledDataControl Ts u_seq) := by
  have hnat : ∀ N : ℕ, IsACTrajectoryOn f 0 ((N : ℝ) * Ts) x₀
      (sampledDataState Ts x_seq) (sampledDataControl Ts u_seq) := fun N ↦ by
    induction N with
    | zero =>
      rw [Nat.cast_zero, zero_mul, ← hseq.1, ← sampledDataState_zero hTs x_seq]
      exact .refl f 0 _ _
    | succ N ih =>
      exact ih.trans (by positivity) (by push_cast; linarith)
        (isACTrajectoryOn_sampledData_step hTs hTsT hseq N)
  let N : ℕ := ⌊b / Ts⌋₊ + 1
  have hbN : b ≤ (N : ℝ) * Ts :=
    ((div_lt_iff₀ hTs).mp (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (b / Ts))).le
  simpa only [sampledDataState_zero hTs, hseq.1] using (hnat N).mono_Icc le_rfl hb hbN

/-- Closed-loop state and input constraint satisfaction at all times `t ≥ 0`. -/
theorem sampledDataMPC_mem_constraints (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    {t : ℝ} (ht : 0 ≤ t) :
    sampledDataState Ts x_seq t ∈ X_set ∧ sampledDataControl Ts u_seq t ∈ U_set := by
  let k : ℕ := ⌊t / Ts⌋₊
  have hkl : (k : ℝ) * Ts ≤ t := (le_div_iff₀ hTs).mp (Nat.floor_le (div_nonneg ht hTs.le))
  have hku : t < ((k + 1 : ℕ) : ℝ) * Ts :=
    (div_lt_iff₀ hTs).mp (by push_cast; exact Nat.lt_floor_add_one (t / Ts))
  exact (hseq.2 k).1.2.1 (t - (k : ℝ) * Ts)
    ⟨sub_nonneg.mpr hkl, (by push_cast at hku; linarith : t - (k : ℝ) * Ts ≤ Ts).trans hTsT⟩

/-- Nonnegativity of the receding-horizon Bolza cost at every sampling step `k`. -/
theorem sampledDataMPC_bolzaCost_nonneg (hT : 0 ≤ T) {x₀ : E} {x_seq : ℕ → ℝ → E}
    {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hL_nonneg : ∀ x ∈ X_set, ∀ u ∈ U_set, 0 ≤ L x u)
    (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x) (k : ℕ) :
    0 ≤ bolzaCost (fun _ ↦ L) E_term 0 T (x_seq k) (u_seq k) := by
  rw [bolzaCost_apply]
  exact add_nonneg (intervalIntegral.integral_nonneg hT fun τ hτ ↦
    hL_nonneg _ ((hseq.2 k).1.2.1 τ hτ).1 _ ((hseq.2 k).1.2.1 τ hτ).2)
    (hE_nonneg _ (hseq.2 k).1.2.2)

/-- Monotone decrease (`Antitone`) of the receding-horizon Bolza cost sequence `k ↦ J_k`. -/
theorem sampledDataMPC_bolzaCost_antitone (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hL_nonneg : ∀ x ∈ X_set, ∀ u ∈ U_set, 0 ≤ L x u) :
    Antitone (fun k ↦ bolzaCost (fun _ ↦ L) E_term 0 T (x_seq k) (u_seq k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hpos : 0 ≤ ∫ τ in (0 : ℝ)..Ts, L (x_seq k τ) (u_seq k τ) :=
      intervalIntegral.integral_nonneg hTs fun τ hτ ↦
        hL_nonneg _ ((hseq.2 k).1.2.1 τ ⟨hτ.1, hτ.2.trans hTsT⟩).1 _
          ((hseq.2 k).1.2.1 τ ⟨hτ.1, hτ.2.trans hTsT⟩).2
    linarith [(hseq.2 k).2.2.2]

private lemma intervalIntegrable_and_integral_sampledData_step (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    {x₀ : E} {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq) (k : ℕ) :
    IntervalIntegrable
      (fun t ↦ L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t))
      volume ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts) ∧
      (∫ t in ((k : ℝ) * Ts)..(((k + 1 : ℕ) : ℝ) * Ts),
        L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t)) =
        ∫ τ in (0 : ℝ)..Ts, L (x_seq k τ) (u_seq k τ) := by
  have hL_sub := (hseq.2 k).2.1.mono_set (c := 0) (d := Ts) (by
    rw [uIcc_of_le hTs.le, uIcc_of_le (hTs.le.trans hTsT)]; exact Icc_subset_Icc le_rfl hTsT)
  have hsh : IntervalIntegrable
      (fun t ↦ L (x_seq k (t + -((k : ℝ) * Ts))) (u_seq k (t + -((k : ℝ) * Ts))))
      volume ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts) := by
    convert hL_sub.comp_add_right (-((k : ℝ) * Ts)) using 2 <;> [ring; (push_cast; ring)]
  have hle : (k : ℝ) * Ts ≤ ((k + 1 : ℕ) : ℝ) * Ts := by push_cast; linarith
  have hae : ∀ᵐ t, t ∈ uIoc ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts) →
      L (x_seq k (t + -((k : ℝ) * Ts))) (u_seq k (t + -((k : ℝ) * Ts))) =
        L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t) := by
    filter_upwards [(by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ ((k + 1 : ℕ) : ℝ) * Ts)] with t hne hmem
    rw [uIoc_of_le hle] at hmem
    have hIco : t ∈ Ico ((k : ℝ) * Ts) (((k + 1 : ℕ) : ℝ) * Ts) :=
      ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hne⟩
    simp only [← sub_eq_add_neg, sampledDataState_of_mem_Ico hTs x_seq hIco,
      sampledDataControl_of_mem_Ico hTs u_seq hIco]
  refine ⟨hsh.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae]
  simp only [← sub_eq_add_neg,
    intervalIntegral.integral_comp_sub_right (fun τ ↦ L (x_seq k τ) (u_seq k τ)) ((k : ℝ) * Ts)]
  congr 1 <;> [ring; (push_cast; ring)]

/-- Telescoping multi-sample stage-cost integral bound on `[0, N * Ts]`. -/
theorem sampledDataMPC_integral_stageCost_le (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hL_nonneg : ∀ x ∈ X_set, ∀ u ∈ U_set, 0 ≤ L x u)
    (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x) (N : ℕ) :
    IntervalIntegrable
      (fun t ↦ L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t))
      volume 0 ((N : ℝ) * Ts) ∧
      (∫ t in (0 : ℝ)..((N : ℝ) * Ts),
        L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t)) ≤
        bolzaCost (fun _ ↦ L) E_term 0 T (x_seq 0) (u_seq 0) := by
  suffices htele : ∀ n : ℕ,
      IntervalIntegrable
        (fun t ↦ L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t))
        volume 0 ((n : ℝ) * Ts) ∧
        (∫ t in (0 : ℝ)..((n : ℝ) * Ts),
          L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t)) ≤
          bolzaCost (fun _ ↦ L) E_term 0 T (x_seq 0) (u_seq 0) -
            bolzaCost (fun _ ↦ L) E_term 0 T (x_seq n) (u_seq n) by
    obtain ⟨hint, hle⟩ := htele N
    have hJN := sampledDataMPC_bolzaCost_nonneg (hTs.le.trans hTsT) hseq hL_nonneg hE_nonneg N
    exact ⟨hint, by linarith⟩
  intro n
  induction n with
  | zero => simp [IntervalIntegrable.refl]
  | succ n ih =>
    obtain ⟨hint_step, heq_step⟩ :=
      intervalIntegrable_and_integral_sampledData_step hTs hTsT hseq n
    refine ⟨ih.1.trans hint_step, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hint_step, heq_step]
    linarith [ih.2, (hseq.2 n).2.2.2]

/-- **Global `L¹([0, ∞))` integrability of the closed-loop stage cost** under sampled-data
receding-horizon dissipation. -/
theorem sampledDataMPC_integrable_stageCost (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E}
    {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hL_nonneg : ∀ x ∈ X_set, ∀ u ∈ U_set, 0 ≤ L x u)
    (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x) :
    IntegrableOn
      (fun t ↦ L (sampledDataState Ts x_seq t) (sampledDataControl Ts u_seq t))
      (Ici 0) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (b := fun N : ℕ ↦ (N : ℝ) * Ts) (l := atTop)
    (bolzaCost (fun _ ↦ L) E_term 0 T (x_seq 0) (u_seq 0)) 0
    (fun N ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (sampledDataMPC_integral_stageCost_le hTs hTsT hseq hL_nonneg hE_nonneg N).1)
    (Tendsto.atTop_mul_const hTs tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun N ↦ ?_)
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans_le
    (sampledDataMPC_integral_stageCost_le hTs hTsT hseq hL_nonneg hE_nonneg N).2
  rw [uIcc_of_le (by positivity)] at ht
  have hm := sampledDataMPC_mem_constraints hTs hTsT hseq ht.1
  exact Real.norm_of_nonneg (hL_nonneg _ hm.1 _ hm.2)

end SequenceProps

end SampledDataRollout

/-- **Barbalat–class-`𝒦` output regulation**: if `L (x t) (u t)` is integrable on `[0, ∞)` and
dominates `α₁ ‖φ (x t)‖` for `ODE.IsClassK α₁` with `t ↦ φ (x t)` uniformly continuous on
`[0, ∞)`, then `α₁ ‖φ (x t)‖` is integrable and both `α₁ ‖φ (x t)‖` and `φ (x t)` tend to `0`. -/
theorem tendsto_zero_of_integrableOn_stageCost_of_isClassK {E U F : Type*}
    [NormedAddCommGroup F] {L : E → U → ℝ} {φ : E → F} {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassK α₁)
    {x : ℝ → E} {u : ℝ → U}
    (hL_int : IntegrableOn (fun t ↦ L (x t) (u t)) (Ici 0) volume)
    (hcoerc : ∀ t ∈ Ici (0 : ℝ), α₁ ‖φ (x t)‖ ≤ L (x t) (u t))
    (hφ_uc : UniformContinuousOn (fun t ↦ φ (x t)) (Ici 0)) :
    IntegrableOn (fun t ↦ α₁ ‖φ (x t)‖) (Ici 0) volume ∧
      Tendsto (fun t ↦ α₁ ‖φ (x t)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ φ (x t)) atTop (𝓝 0) := by
  have hnorm_uc := uniformContinuous_norm.comp_uniformContinuousOn hφ_uc
  have hα_int : IntegrableOn (fun t ↦ α₁ ‖φ (x t)‖) (Ici 0) volume := by
    have hc := hα₁.continuousOn.comp hnorm_uc.continuousOn fun _ _ ↦ norm_nonneg _
    refine hL_int.mono' (hc.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_iff' measurableSet_Ici).mpr ?_)
    filter_upwards with t ht
    rw [Real.norm_of_nonneg (hα₁.nonneg (norm_nonneg _))]
    exact hcoerc t ht
  let ψ : ℝ → ℝ := fun t ↦ α₁ (min ‖φ (x t)‖ 1)
  have hmin_uc : UniformContinuousOn (fun t ↦ min ‖φ (x t)‖ 1) (Ici 0) :=
    (LipschitzWith.id.min (LipschitzWith.const 1)).uniformContinuous.comp_uniformContinuousOn
      hnorm_uc
  have hψ_uc : UniformContinuousOn ψ (Ici 0) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hα₁.continuousOn.mono Icc_subset_Ici_self)).comp hmin_uc
      fun _ _ ↦ ⟨le_min (norm_nonneg _) zero_le_one, min_le_right _ _⟩
  have hψ_int : IntegrableOn ψ (Ici 0) volume := by
    refine hα_int.mono' (hψ_uc.continuousOn.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_iff' measurableSet_Ici).mpr ?_)
    filter_upwards with t _
    have hm0 : 0 ≤ min ‖φ (x t)‖ 1 := le_min (norm_nonneg _) zero_le_one
    rw [Real.norm_of_nonneg (hα₁.nonneg hm0)]
    exact hα₁.monotoneOn hm0 (norm_nonneg _) (min_le_left _ _)
  have hψ_lim := ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hψ_int hψ_uc
  have hnorm_lim : Tendsto (fun t ↦ ‖φ (x t)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let r := min ε (1 / 2)
    have hr : 0 < r := lt_min hε (by norm_num)
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hψ_lim) (α₁ r) (hα₁.pos hr)
    refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
    have hd := hT₀ t ((le_max_left T₀ 0).trans ht)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (hα₁.nonneg (le_min (norm_nonneg _) zero_le_one))] at hd
    have hmin_lt := hα₁.lt_of_apply_lt (le_min (norm_nonneg _) zero_le_one) hr.le hd
    have hlt_one : min ‖φ (x t)‖ 1 < 1 :=
      hmin_lt.trans_le ((min_le_right ε (1 / 2)).trans (by norm_num))
    have heq : min ‖φ (x t)‖ 1 = ‖φ (x t)‖ :=
      min_eq_left_of_lt (by by_contra hge; exact hlt_one.ne (min_eq_right (not_lt.mp hge)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← heq]
    exact hmin_lt.trans_le (min_le_left ε (1 / 2))
  have hα_lim : Tendsto (fun t ↦ α₁ ‖φ (x t)‖) atTop (𝓝 0) := by
    rw [← hα₁.map_zero]
    exact (hα₁.continuousOn.continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnorm_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _))
  exact ⟨hα_int, hα_lim, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim⟩

section OutputRegulation

variable {E U F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- **Sampled-data receding-horizon asymptotic output convergence** under `ODE.IsClassKInf`
stage-cost coercivity and closed-loop output uniform continuity on `[0, ∞)`. -/
theorem sampledDataMPC_tendsto_output_zero {f : E → U → E} {L : E → U → ℝ} {E_term : E → ℝ}
    {X_set : Set E} {U_set : Set U} {F_term : Set E} {Ts T : ℝ} (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    {x₀ : E} {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x) {φ : E → F} {α₁ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hcoerc : ∀ x ∈ X_set, ∀ u ∈ U_set, α₁ ‖φ x‖ ≤ L x u)
    (hφ_uc : UniformContinuousOn (fun t ↦ φ (sampledDataState Ts x_seq t)) (Ici 0)) :
    Tendsto (fun t ↦ φ (sampledDataState Ts x_seq t)) atTop (𝓝 0) := by
  have hL_nonneg : ∀ x ∈ X_set, ∀ u ∈ U_set, 0 ≤ L x u :=
    fun x hx u hu ↦ (hα₁.isClassK.nonneg (norm_nonneg _)).trans (hcoerc x hx u hu)
  exact (tendsto_zero_of_integrableOn_stageCost_of_isClassK hα₁.isClassK
    (sampledDataMPC_integrable_stageCost hTs hTsT hseq hL_nonneg hE_nonneg)
    (fun t ht ↦ hcoerc _ (sampledDataMPC_mem_constraints hTs hTsT hseq ht).1 _
      (sampledDataMPC_mem_constraints hTs hTsT hseq ht).2) hφ_uc).2.2

/-- Sampled-data asymptotic output convergence under uniform velocity bound `‖f x u‖ ≤ M` on
`X_set × U_set` and uniform continuity of `φ` on `X_set`. -/
theorem sampledDataMPC_tendsto_output_zero_of_bound {f : E → U → E} {L : E → U → ℝ}
    {E_term : E → ℝ} {X_set : Set E} {U_set : Set U} {F_term : Set E} {Ts T : ℝ}
    (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E} {x_seq : ℕ → ℝ → E} {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x) {M : ℝ} (hM : 0 ≤ M)
    (hf_bound : ∀ x ∈ X_set, ∀ u ∈ U_set, ‖f x u‖ ≤ M) {φ : E → F}
    (hφ_uc : UniformContinuousOn φ X_set) {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁)
    (hcoerc : ∀ x ∈ X_set, ∀ u ∈ U_set, α₁ ‖φ x‖ ≤ L x u) :
    Tendsto (fun t ↦ φ (sampledDataState Ts x_seq t)) atTop (𝓝 0) := by
  have hx_uc : UniformContinuousOn (sampledDataState Ts x_seq) (Ici 0) := by
    refine uniformContinuousOn_of_isACTrajectoryOn_bound hM
      (fun b hb ↦ sampledDataMPC_isACTrajectoryOn hTs hTsT hseq hb) ?_
    filter_upwards with t ht
    exact hf_bound _ (sampledDataMPC_mem_constraints hTs hTsT hseq ht.le).1 _
      (sampledDataMPC_mem_constraints hTs hTsT hseq ht.le).2
  exact sampledDataMPC_tendsto_output_zero hTs hTsT hseq hE_nonneg hα₁ hcoerc
    (hφ_uc.comp hx_uc fun t ht ↦ (sampledDataMPC_mem_constraints hTs hTsT hseq ht).1)

/-- Sampled-data asymptotic output convergence on compact constraint sets `X_set` and `U_set`
with continuous `f` and continuous `φ`. -/
theorem sampledDataMPC_tendsto_output_zero_of_isCompact [TopologicalSpace U] {f : E → U → E}
    {L : E → U → ℝ} {E_term : E → ℝ} {X_set : Set E} {U_set : Set U} {F_term : Set E}
    {Ts T : ℝ} (hTs : 0 < Ts) (hTsT : Ts ≤ T) {x₀ : E} {x_seq : ℕ → ℝ → E}
    {u_seq : ℕ → ℝ → U}
    (hseq : IsSampledDataMPCSequence f L E_term X_set U_set F_term Ts T x₀ x_seq u_seq)
    (hE_nonneg : ∀ x ∈ F_term, 0 ≤ E_term x) (hX_comp : IsCompact X_set)
    (hU_comp : IsCompact U_set) (hf_cont : ContinuousOn (Function.uncurry f) (X_set ×ˢ U_set))
    {φ : E → F} (hφ_cont : ContinuousOn φ X_set) {α₁ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁)
    (hcoerc : ∀ x ∈ X_set, ∀ u ∈ U_set, α₁ ‖φ x‖ ≤ L x u) :
    Tendsto (fun t ↦ φ (sampledDataState Ts x_seq t)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := ((hX_comp.prod hU_comp).image_of_continuousOn hf_cont.norm).bddAbove
  exact sampledDataMPC_tendsto_output_zero_of_bound (M := max M 0) hTs hTsT hseq hE_nonneg
    (le_max_right M 0) (fun x hx u hu ↦ (hM ⟨(x, u), ⟨hx, hu⟩, rfl⟩).trans (le_max_left M 0))
    (hX_comp.uniformContinuousOn_of_continuous hφ_cont) hα₁ hcoerc

end OutputRegulation

/-! ### 5. Concrete linear-quadratic convergence witness and sharpness counterexamples -/

section Witnesses

/-- **Unconditional scalar linear-quadratic sampled-data MPC witness** (`ẋ = -x + u` on `[-1, 1]`
with proper terminal set `[-1/2, 1/2]`, `T = 2`, `Ts = 1`, `L(x, u) = x^2 + u^2`, `E(x) = x^2`,
and `x₀ = 1 ∉ F`). -/
theorem exists_sampledDataMPC_exponential_witness :
    let f : ℝ → ℝ → ℝ := fun x u ↦ -x + u
    let L : ℝ → ℝ → ℝ := fun x u ↦ x ^ 2 + u ^ 2
    let E_term : ℝ → ℝ := fun x ↦ x ^ 2
    let X_set : Set ℝ := Icc (-1) 1
    let U_set : Set ℝ := Icc (-1) 1
    let F_term : Set ℝ := Icc (-1 / 2) (1 / 2)
    IsTerminalCLFPair f L E_term X_set U_set F_term 1 ∧ (1 : ℝ) ∈ X_set \ F_term ∧
      ∃ (x_seq : ℕ → ℝ → ℝ) (u_seq : ℕ → ℝ → ℝ),
        IsSampledDataMPCSequence f L E_term X_set U_set F_term 1 2 1 x_seq u_seq ∧
          Tendsto (sampledDataState 1 x_seq) atTop (𝓝 0) := by
  intro f L E_term X_set U_set F_term
  have hderiv_exp : ∀ z τ : ℝ,
      HasDerivAt (fun s ↦ z * Real.exp (-s)) (f (z * Real.exp (-τ)) 0) τ := fun z τ ↦
    (((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_id τ).neg).const_mul z).congr_deriv
      (by dsimp [f]; ring)
  have hterm : IsTerminalCLFPair f L E_term X_set U_set F_term 1 := by
    refine ⟨contDiff_id.pow 2, fun x _ ↦ sq_nonneg x,
      Icc_subset_Icc (by norm_num) (by norm_num), fun z hz ↦ ⟨fun τ ↦ z * Real.exp (-τ),
      fun _ ↦ 0, ?_, fun τ hτ ↦ ⟨?_, by norm_num [U_set]⟩, ?_, ?_⟩⟩
    · exact IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) (by simp)
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
        countable_empty (fun τ _ ↦ hderiv_exp z τ)
        (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).neg.add
          continuous_const).intervalIntegrable 0 1)
    · have hexp0 : 0 ≤ Real.exp (-τ) := (Real.exp_pos (-τ)).le
      have hexp1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    · exact (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).pow 2).add
        continuous_const).intervalIntegrable 0 1
    · filter_upwards with τ _
      have hfd := (hasDerivAt_pow 2 (z * Real.exp (-τ))).hasFDerivAt.fderiv
      dsimp [E_term, f, L]
      rw [hfd, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      norm_num
      nlinarith [sq_nonneg (z * Real.exp (-τ))]
  have hfeas₀ : IsFeasibleOCP f X_set U_set F_term 2 1 (fun τ ↦ Real.exp (-τ)) (fun _ ↦ 0) := by
    refine ⟨?_, fun τ hτ ↦ ⟨⟨le_trans (by norm_num) (Real.exp_pos (-τ)).le,
      Real.exp_le_one_iff.mpr (by linarith [hτ.1])⟩, by norm_num [U_set]⟩, ?_⟩
    · exact IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) (by simp)
        (Real.continuous_exp.comp continuous_neg).continuousOn countable_empty
        (fun τ _ ↦ by simpa [one_mul] using hderiv_exp 1 τ)
        (((Real.continuous_exp.comp continuous_neg).neg.add
          continuous_const).intervalIntegrable 0 2)
    · have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hinv : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
      exact ⟨le_trans (by norm_num) (Real.exp_pos (-2)).le, hinv⟩
  have hL₀ : IntervalIntegrable
      (fun τ ↦ L (Real.exp (-τ)) ((fun _ : ℝ ↦ (0 : ℝ)) τ)) volume 0 2 :=
    (((Real.continuous_exp.comp continuous_neg).pow 2).add continuous_const).intervalIntegrable 0 2
  obtain ⟨x_seq, u_seq, _, _, hseq⟩ :=
    exists_isSampledDataMPCSequence_of_feasible (by norm_num) (by norm_num) hterm hfeas₀ hL₀
  refine ⟨hterm, ⟨by norm_num [X_set], by norm_num [F_term]⟩, x_seq, u_seq, hseq, ?_⟩
  exact sampledDataMPC_tendsto_output_zero_of_isCompact (φ := id) (α₁ := fun r ↦ r ^ 2)
    (by norm_num) (by norm_num) hseq (fun x _ ↦ sq_nonneg x) isCompact_Icc isCompact_Icc
    (continuous_fst.neg.add continuous_snd).continuousOn continuous_id.continuousOn
    (ODE.isClassKInf_pow (by decide : 2 ≠ 0))
    (fun x _ u _ ↦ by simp [L, Real.norm_eq_abs, sq_abs, sq_nonneg u])

/-- **Sharpness of `Ts ≤ T`**: when `0 < T < Ts`, recursive feasibility can fail at step `1` even
when `IsTerminalCLFPair` holds and `(x, u)` is optimal on `[0, T]` and admissible on `[0, Ts]`. -/
theorem exists_not_recursiveFeasible_of_horizon_lt_sampling :
    ∃ (f : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (E_term : ℝ → ℝ)
      (X_set U_set F_term : Set ℝ) (Ts T x₀ : ℝ) (x u : ℝ → ℝ),
      0 < T ∧ T < Ts ∧ IsTerminalCLFPair f L E_term X_set U_set F_term Ts ∧
        IsOptimalOCP f L E_term X_set U_set F_term T x₀ x u ∧
        IsACTrajectoryOn f 0 Ts x₀ x u ∧ (∀ τ ∈ Icc 0 Ts, x τ ∈ X_set ∧ u τ ∈ U_set) ∧
        ¬ ∃ x' u', IsFeasibleOCP f X_set U_set F_term T (x Ts) x' u' := by
  refine ⟨fun _ u ↦ u, fun _ _ ↦ 0, fun _ ↦ 0, Icc (-3) 3, Icc (-1 / 2) 1, {0}, 2, 1, -1,
    fun τ ↦ -1 + τ, fun _ ↦ 1, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, fun _ _ ↦ le_rfl,
      fun z hz ↦ by rw [mem_singleton_iff.mp hz]; norm_num, fun z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    exact ⟨fun _ ↦ 0, fun _ ↦ 0,
      IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl continuousOn_const countable_empty
        (fun _ _ ↦ hasDerivAt_const _ 0) intervalIntegrable_const,
      fun _ _ ↦ ⟨rfl, by norm_num⟩, intervalIntegrable_const, by simp⟩
  · refine ⟨⟨IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) (by norm_num)
      (continuous_const.add continuous_id).continuousOn countable_empty
      (fun τ _ ↦ by simpa using (hasDerivAt_id τ).const_add (-1)) intervalIntegrable_const,
      fun τ hτ ↦ ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by norm_num⟩, by simp⟩,
      intervalIntegrable_const, fun _ _ _ _ ↦ by simp [bolzaCost_apply]⟩
  · exact IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) (by norm_num)
      (continuous_const.add continuous_id).continuousOn countable_empty
      (fun τ _ ↦ by simpa using (hasDerivAt_id τ).const_add (-1)) intervalIntegrable_const
  · exact fun τ hτ ↦ ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by norm_num⟩
  · rintro ⟨x', u', hx', hmem', hterm'⟩
    let idL : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    have hftc := hx'.integral_fderiv_apply_eq_sub idL.contDiff
    simp only [idL, ContinuousLinearMap.fderiv, ContinuousLinearMap.id_apply] at hftc
    have hmono : (∫ _ in (0 : ℝ)..1, (-1 / 2 : ℝ)) ≤ ∫ τ in (0 : ℝ)..1, u' τ :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        hx'.intervalIntegrable fun τ hτ ↦ (hmem' τ hτ).2.1
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    have hx1 : x' 1 = 0 := mem_singleton_iff.mp hterm'
    linarith

/-- **Sharpness of terminal forward invariance**: when `0 < Ts ≤ T` and `OCP(x₀)` admits an
optimal solution, omitting terminal invariance allows `OCP(x Ts)` to be infeasible. -/
theorem exists_not_recursiveFeasible_without_terminalInvariance :
    ∃ (f : ℝ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) (E_term : ℝ → ℝ)
      (X_set U_set F_term : Set ℝ) (Ts T x₀ : ℝ) (x u : ℝ → ℝ),
      0 < Ts ∧ Ts ≤ T ∧ IsOptimalOCP f L E_term X_set U_set F_term T x₀ x u ∧
        ¬ ∃ x' u', IsFeasibleOCP f X_set U_set F_term T (x Ts) x' u' := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 0, Icc 0 2, {1}, {2}, 1, 2, 0,
    fun τ ↦ τ, fun _ ↦ 1, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨⟨IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl continuous_id.continuousOn
      countable_empty (fun τ _ ↦ hasDerivAt_id τ) intervalIntegrable_const,
      fun τ hτ ↦ ⟨hτ, rfl⟩, rfl⟩,
      intervalIntegrable_const, fun _ _ _ _ ↦ by simp [bolzaCost_apply]⟩
  · rintro ⟨x', u', hx', _, hterm'⟩
    let idL : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    have hftc := hx'.integral_fderiv_apply_eq_sub idL.contDiff
    simp only [idL, ContinuousLinearMap.fderiv, ContinuousLinearMap.id_apply,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hftc
    have hx2 : x' 2 = 2 := mem_singleton_iff.mp hterm'
    linarith

end Witnesses

end Dynamics
