module

public import PaperLib.Analysis.ODE.Caratheodory

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Horizon Bolza Optimal Control and Dynamic Programming

Finite-horizon deterministic Bolza optimal control on Banach state spaces `E` with admissible
Borel-measurable open-loop controls valued in a subset `A` of a second-countable Borel control
space `U`. Under Bardi–Capuzzo-Dolcetta regularity (`OptimalControl.IsBolzaRegularOn`), each
admissible control induces an $L^1$-Carathéodory-Lipschitz vector field
(`ODE.IsCaratheodoryLipschitzOn`), yielding a unique global continuous and absolutely continuous
state trajectory (`OptimalControl.bolzaTrajectory`), Grönwall state-perturbation estimates,
semigroup cocycle and control-splicing identities, Bellman's Dynamic Programming Principle (DPP)
for the discounted value function (`OptimalControl.bolzaValue`), and explicit spatial and temporal
Lipschitz bounds on `E × [t₀, T]`.

## Main declarations

* `OptimalControl.admissibleControls`, `OptimalControl.constControl`,
  `OptimalControl.spliceControl`: Borel-measurable admissible controls on `[t, T]`, constant
  controls, and piecewise splicing at `τ`.
* `OptimalControl.IsBolzaRegularOn`, `OptimalControl.isBolzaRegularOn_iff`,
  `OptimalControl.IsBolzaRegularOn.isCaratheodoryLipschitzOn`: Bardi–Capuzzo-Dolcetta uniform
  boundedness and state-Lipschitz hypotheses and bridge to `ODE.IsCaratheodoryLipschitzOn`.
* `OptimalControl.bolzaTrajectory`, `OptimalControl.bolzaTrajectory_init`,
  `OptimalControl.continuousOn_bolzaTrajectory`,
  `OptimalControl.absolutelyContinuousOnInterval_bolzaTrajectory`,
  `OptimalControl.bolzaTrajectory_eq_add_intervalIntegral`,
  `OptimalControl.eqOn_bolzaTrajectory_of_eq_add_intervalIntegral`,
  `OptimalControl.ae_hasDerivAt_bolzaTrajectory`,
  `OptimalControl.hasDerivWithinAt_bolzaTrajectory_of_continuousWithinAt`,
  `OptimalControl.hasDerivAt_bolzaTrajectory_of_continuousAt`,
  `OptimalControl.norm_bolzaTrajectory_sub_init_le`,
  `OptimalControl.norm_bolzaTrajectory_sub_bolzaTrajectory_le`,
  `OptimalControl.bolzaTrajectory_cocycle`,
  `OptimalControl.bolzaTrajectory_spliceControl_left`,
  `OptimalControl.bolzaTrajectory_spliceControl_right`: Carathéodory trajectories, uniqueness,
  classical derivative at continuity points, linear growth, Grönwall stability, and cocycle laws.
* `OptimalControl.bolzaCostFun`, `OptimalControl.bolzaValue`,
  `OptimalControl.nonempty_image_bolzaCostFun`, `OptimalControl.bddBelow_image_bolzaCostFun`,
  `OptimalControl.bolzaValue_terminal`, `OptimalControl.abs_bolzaValue_le`,
  `OptimalControl.bolzaValue_dpp`: discounted Bolza cost, value function, terminal condition,
  uniform bounds, and Bellman Dynamic Programming Principle.
* `OptimalControl.bolzaSpatialLip`, `OptimalControl.bolzaTemporalLip`,
  `OptimalControl.abs_bolzaValue_sub_le_state`, `OptimalControl.abs_bolzaValue_sub_le_time`,
  `OptimalControl.lipschitzOnWith_uncurry_bolzaValue`,
  `OptimalControl.continuousOn_uncurry_bolzaValue`: quantitative spatial and temporal Lipschitz
  continuity and joint continuity of the value function on `E × [t₀, T]`.

## References

* Maurizio Falcone, Gerhard Kirsten, Luca Saluzzi, *Approximation of Optimal Control Problems
  for the Navier-Stokes equation via multilinear HJB-POD*, arXiv:2207.07349 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace OptimalControl

/-! ### Admissible open-loop controls, constant controls, and time splicing -/

section BasicControls

variable {U : Type*}

/-- Constant open-loop control equal to `a : U` at all times. -/
def constControl (a : U) : ℝ → U := fun _ ↦ a

/-- Definitional unfolding of `OptimalControl.constControl`. -/
theorem constControl_def (a : U) : constControl a = fun _ ↦ a := rfl

@[simp, grind =]
theorem constControl_apply (a : U) (s : ℝ) : constControl a s = a := rfl

/-- Piecewise time-spliced control following `α₁` on `(-∞, τ]` and `α₂` on `(τ, ∞)`. -/
noncomputable def spliceControl (τ : ℝ) (α₁ α₂ : ℝ → U) : ℝ → U :=
  Set.piecewise (Iic τ) α₁ α₂

/-- Definitional unfolding of `OptimalControl.spliceControl`. -/
theorem spliceControl_def (τ : ℝ) (α₁ α₂ : ℝ → U) :
    spliceControl τ α₁ α₂ = Set.piecewise (Iic τ) α₁ α₂ := rfl

@[simp]
theorem spliceControl_of_le {τ s : ℝ} (hs : s ≤ τ) (α₁ α₂ : ℝ → U) :
    spliceControl τ α₁ α₂ s = α₁ s :=
  Set.piecewise_eq_of_mem (Iic τ) α₁ α₂ hs

@[simp]
theorem spliceControl_of_gt {τ s : ℝ} (hs : τ < s) (α₁ α₂ : ℝ → U) :
    spliceControl τ α₁ α₂ s = α₂ s :=
  Set.piecewise_eq_of_notMem (Iic τ) α₁ α₂ (not_le.mpr hs)

end BasicControls

section AdmissibleControls

variable {U : Type*} [MeasurableSpace U]

/-- Borel-measurable open-loop controls `α : ℝ → U` taking values in `A` on `Icc t T`. -/
def admissibleControls (A : Set U) (t T : ℝ) : Set (ℝ → U) :=
  {α | Measurable α ∧ ∀ s ∈ Icc t T, α s ∈ A}

/-- Definitional unfolding of `OptimalControl.admissibleControls`. -/
theorem admissibleControls_def (A : Set U) (t T : ℝ) :
    admissibleControls A t T = {α | Measurable α ∧ ∀ s ∈ Icc t T, α s ∈ A} := rfl

@[simp, grind =]
theorem mem_admissibleControls_iff {A : Set U} {t T : ℝ} {α : ℝ → U} :
    α ∈ admissibleControls A t T ↔ Measurable α ∧ ∀ s ∈ Icc t T, α s ∈ A := Iff.rfl

/-- Every constant control is measurable. -/
theorem measurable_constControl (a : U) : Measurable (constControl a) := measurable_const

/-- A constant control with value `a ∈ A` belongs to `admissibleControls A t T`. -/
theorem constControl_mem_admissibleControls {A : Set U} {a : U} (ha : a ∈ A) (t T : ℝ) :
    constControl a ∈ admissibleControls A t T :=
  ⟨measurable_constControl a, fun _ _ ↦ ha⟩

/-- Nonemptiness of `admissibleControls A t T` when `A` is nonempty. -/
theorem nonempty_admissibleControls {A : Set U} (hA : A.Nonempty) (t T : ℝ) :
    (admissibleControls A t T).Nonempty :=
  let ⟨a, ha⟩ := hA
  ⟨constControl a, constControl_mem_admissibleControls ha t T⟩

/-- Subinterval restriction monotonicity for `admissibleControls`. -/
theorem admissibleControls_mono_interval {A : Set U} {t₁ T₁ t₂ T₂ : ℝ}
    (ht : t₁ ≤ t₂) (hT : T₂ ≤ T₁) :
    admissibleControls A t₁ T₁ ⊆ admissibleControls A t₂ T₂ :=
  fun _ ⟨hm, hA⟩ ↦ ⟨hm, fun s hs ↦ hA s (Icc_subset_Icc ht hT hs)⟩

/-- Splicing two measurable controls at `τ` produces a measurable control. -/
theorem measurable_spliceControl (τ : ℝ) {α₁ α₂ : ℝ → U}
    (h₁ : Measurable α₁) (h₂ : Measurable α₂) :
    Measurable (spliceControl τ α₁ α₂) :=
  Measurable.piecewise measurableSet_Iic h₁ h₂

/-- Splicing `α₁ ∈ admissibleControls A t τ` and `α₂ ∈ admissibleControls A τ T` at any `τ : ℝ`
produces a control in `admissibleControls A t T`. -/
theorem spliceControl_mem_admissibleControls {A : Set U} {t T : ℝ} (τ : ℝ)
    {α₁ α₂ : ℝ → U} (h₁ : α₁ ∈ admissibleControls A t τ) (h₂ : α₂ ∈ admissibleControls A τ T) :
    spliceControl τ α₁ α₂ ∈ admissibleControls A t T := by
  refine ⟨measurable_spliceControl τ h₁.1 h₂.1, fun s hs ↦ ?_⟩
  rcases le_or_gt s τ with hle | hgt
  · rw [spliceControl_of_le hle]; exact h₁.2 s ⟨hs.1, hle⟩
  · rw [spliceControl_of_gt hgt]; exact h₂.2 s ⟨hgt.le, hs.2⟩

end AdmissibleControls

/-! ### Bardi–Capuzzo-Dolcetta regularity on `E × A × [t₀, T]` -/

section BolzaRegularity

variable {E U : Type*} [NormedAddCommGroup E] [TopologicalSpace U]

/-- **Bardi–Capuzzo-Dolcetta regularity** for a finite-horizon Bolza optimal control problem on
`E × A × Icc t₀ T`: joint continuity of `f`, `L`, `g`, uniform bounds `(M_f, M_L, M_g)`, and
uniform state-Lipschitz constants `(L_f, L_L, L_g)`. -/
structure IsBolzaRegularOn (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (A : Set U) (t₀ T M_f M_L M_g L_f L_L L_g : ℝ) : Prop where
  /-- Joint continuity of the drift `f` on `E × U × ℝ`. -/
  continuous_f : Continuous (fun p : E × U × ℝ ↦ f p.1 p.2.1 p.2.2)
  /-- Joint continuity of the running cost `L` on `E × U × ℝ`. -/
  continuous_L : Continuous (fun p : E × U × ℝ ↦ L p.1 p.2.1 p.2.2)
  /-- Continuity of the terminal cost `g` on `E`. -/
  continuous_g : Continuous g
  /-- Nonnegativity of `M_f`. -/
  nonneg_M_f : 0 ≤ M_f
  /-- Nonnegativity of `M_L`. -/
  nonneg_M_L : 0 ≤ M_L
  /-- Nonnegativity of `M_g`. -/
  nonneg_M_g : 0 ≤ M_g
  /-- Nonnegativity of `L_f`. -/
  nonneg_L_f : 0 ≤ L_f
  /-- Nonnegativity of `L_L`. -/
  nonneg_L_L : 0 ≤ L_L
  /-- Nonnegativity of `L_g`. -/
  nonneg_L_g : 0 ≤ L_g
  /-- Uniform bound on `f` over `E × A × Icc t₀ T`. -/
  norm_f_le : ∀ x, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, ‖f x a s‖ ≤ M_f
  /-- Uniform bound on `L` over `E × A × Icc t₀ T`. -/
  abs_L_le : ∀ x, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, |L x a s| ≤ M_L
  /-- Uniform bound on `g` over `E`. -/
  abs_g_le : ∀ x, |g x| ≤ M_g
  /-- Uniform state-Lipschitz bound on `f` over `E × A × Icc t₀ T`. -/
  norm_f_sub_le : ∀ x y, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, ‖f x a s - f y a s‖ ≤ L_f * ‖x - y‖
  /-- Uniform state-Lipschitz bound on `L` over `E × A × Icc t₀ T`. -/
  abs_L_sub_le : ∀ x y, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, |L x a s - L y a s| ≤ L_L * ‖x - y‖
  /-- Uniform Lipschitz bound on `g` over `E`. -/
  abs_g_sub_le : ∀ x y, |g x - g y| ≤ L_g * ‖x - y‖

/-- Characterization of `IsBolzaRegularOn` as a conjunction of its regularity fields. -/
theorem isBolzaRegularOn_iff {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g : ℝ} :
    IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g ↔
      Continuous (fun p : E × U × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : E × U × ℝ ↦ L p.1 p.2.1 p.2.2) ∧
      Continuous g ∧
      0 ≤ M_f ∧ 0 ≤ M_L ∧ 0 ≤ M_g ∧ 0 ≤ L_f ∧ 0 ≤ L_L ∧ 0 ≤ L_g ∧
      (∀ x, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, ‖f x a s‖ ≤ M_f) ∧
      (∀ x, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, |L x a s| ≤ M_L) ∧
      (∀ x, |g x| ≤ M_g) ∧
      (∀ x y, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, ‖f x a s - f y a s‖ ≤ L_f * ‖x - y‖) ∧
      (∀ x y, ∀ a ∈ A, ∀ s ∈ Icc t₀ T, |L x a s - L y a s| ≤ L_L * ‖x - y‖) ∧
      (∀ x y, |g x - g y| ≤ L_g * ‖x - y‖) :=
  ⟨fun h ↦ ⟨h.continuous_f, h.continuous_L, h.continuous_g, h.nonneg_M_f, h.nonneg_M_L,
    h.nonneg_M_g, h.nonneg_L_f, h.nonneg_L_L, h.nonneg_L_g, h.norm_f_le, h.abs_L_le, h.abs_g_le,
    h.norm_f_sub_le, h.abs_L_sub_le, h.abs_g_sub_le⟩,
   fun ⟨hcf, hcL, hcg, hMf, hML, hMg, hLf, hLL, hLg, hnf, haL, hag, hlf, hlL, hlg⟩ ↦
    ⟨hcf, hcL, hcg, hMf, hML, hMg, hLf, hLL, hLg, hnf, haL, hag, hlf, hlL, hlg⟩⟩

/-- Subinterval restriction of `IsBolzaRegularOn`. -/
theorem IsBolzaRegularOn.mono_interval {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
    {A : Set U} {t₀ T t₁ T₁ M_f M_L M_g L_f L_L L_g : ℝ}
    (h : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t₀ ≤ t₁) (hT : T₁ ≤ T) :
    IsBolzaRegularOn f L g A t₁ T₁ M_f M_L M_g L_f L_L L_g :=
  ⟨h.continuous_f, h.continuous_L, h.continuous_g, h.nonneg_M_f, h.nonneg_M_L, h.nonneg_M_g,
    h.nonneg_L_f, h.nonneg_L_L, h.nonneg_L_g,
    fun x a ha s hs ↦ h.norm_f_le x a ha s (Icc_subset_Icc ht hT hs),
    fun x a ha s hs ↦ h.abs_L_le x a ha s (Icc_subset_Icc ht hT hs),
    h.abs_g_le,
    fun x y a ha s hs ↦ h.norm_f_sub_le x y a ha s (Icc_subset_Icc ht hT hs),
    fun x y a ha s hs ↦ h.abs_L_sub_le x y a ha s (Icc_subset_Icc ht hT hs),
    h.abs_g_sub_le⟩

end BolzaRegularity

/-! ### Carathéodory bridge and controlled state trajectories -/

section CaratheodoryBridge

variable {E U : Type*} [NormedAddCommGroup E]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

/-- **Bridge to `ODE.IsCaratheodoryLipschitzOn`.** Under `IsBolzaRegularOn`, for every
`t ∈ Icc t₀ T` and every `α ∈ admissibleControls A t T`, the controlled vector field
`(s, z) ↦ f z (α s) s` is $L^1$-Carathéodory-Lipschitz on `[t, T]` with constant weight `L_f`. -/
theorem IsBolzaRegularOn.isCaratheodoryLipschitzOn
    {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
    {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) :
    ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s) s) t T (fun _ ↦ L_f) := by
  have hmeas_f : ∀ z : E, StronglyMeasurable (fun s ↦ f z (α s) s) := fun z ↦ by
    have hcont : Continuous (fun q : U × ℝ ↦ f z q.1 q.2) :=
      hreg.continuous_f.comp (continuous_const.prodMk continuous_id)
    exact hcont.stronglyMeasurable.comp_measurable (hα.1.prodMk measurable_id)
  refine ⟨ht.2, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun _ ↦ hreg.nonneg_L_f,
    fun z ↦ (hmeas_f z).aestronglyMeasurable, ?_, ?_⟩
  · refine (integrableOn_const (C := M_f) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
      (hmeas_f 0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hreg.norm_f_le 0 (α s) (hα.2 s hs) s ⟨ht.1.trans hs.1, hs.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
    exact hreg.norm_f_sub_le x y (α s) (hα.2 s hs) s ⟨ht.1.trans hs.1, hs.2⟩

end CaratheodoryBridge

section Trajectories

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The unique continuous Carathéodory trajectory on `Icc t T` solving
`y s = x + ∫ r in t..s, f (y r) (α r) r` (clamped constantly outside `Icc t T`), defaulting to the
constant curve `fun _ ↦ x` when no Carathéodory-Lipschitz weight exists on `[t, T]`. -/
noncomputable def bolzaTrajectory (f : E → U → ℝ → E) (α : ℝ → U) (x : E) (t T : ℝ) : ℝ → E :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s) s) t T k then
    let hf := Classical.choose_spec h
    IccExtend hf.le ((Icc t T).domRestrict (hf.forwardSol x))
  else fun _ ↦ x

/-- Definitional unfolding of `OptimalControl.bolzaTrajectory`. -/
theorem bolzaTrajectory_def (f : E → U → ℝ → E) (α : ℝ → U) (x : E) (t T : ℝ) :
    bolzaTrajectory f α x t T =
      let _ := Classical.propDecidable
      if h : ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s) s) t T k then
        let hf := Classical.choose_spec h
        IccExtend hf.le ((Icc t T).domRestrict (hf.forwardSol x))
      else fun _ ↦ x := rfl

@[simp, grind =]
theorem bolzaTrajectory_init (f : E → U → ℝ → E) (α : ℝ → U) (x : E) (t T : ℝ) :
    bolzaTrajectory f α x t T t = x := by
  classical
  rw [bolzaTrajectory_def]
  split_ifs with h
  · let hf := Classical.choose_spec h
    rw [IccExtend_of_mem hf.le _ (left_mem_Icc.mpr hf.le)]
    exact hf.forwardSol_initial x
  · rfl

@[simp, grind =]
theorem bolzaTrajectory_same (f : E → U → ℝ → E) (α : ℝ → U) (x : E) (T s : ℝ) :
    bolzaTrajectory f α x T T s = x := by
  classical
  rw [bolzaTrajectory_def]
  split_ifs with h
  · let hf := Classical.choose_spec h
    have hp : (projIcc T T hf.le s : ℝ) = T :=
      le_antisymm (projIcc T T hf.le s).property.2 (projIcc T T hf.le s).property.1
    change hf.forwardSol x (projIcc T T hf.le s : ℝ) = x
    rw [hp, hf.forwardSol_initial]
  · rfl

/-- Global continuity of `bolzaTrajectory f α x t T` on `ℝ`. -/
theorem continuous_bolzaTrajectory (f : E → U → ℝ → E) (α : ℝ → U) (x : E) (t T : ℝ) :
    Continuous (bolzaTrajectory f α x t T) := by
  classical
  rw [bolzaTrajectory_def]
  split_ifs with h
  · let hf := Classical.choose_spec h
    exact Continuous.Icc_extend' (hf.continuousOn_forwardSol x).domRestrict
  · exact continuous_const

/-- Continuity of `bolzaTrajectory f α x t T` on `Icc t T`. -/
theorem continuousOn_bolzaTrajectory (f : E → U → ℝ → E) (α : ℝ → U) (x : E) (t T : ℝ) :
    ContinuousOn (bolzaTrajectory f α x t T) (Icc t T) :=
  (continuous_bolzaTrajectory f α x t T).continuousOn

/-- Agreement of `bolzaTrajectory` on `Icc t T` with `hf.forwardSol x` for any Carathéodory weight
`k` witnessing `ODE.IsCaratheodoryLipschitzOn`. -/
theorem eqOn_bolzaTrajectory_forwardSol {f : E → U → ℝ → E} {α : ℝ → U} {x : E} {t T : ℝ}
    {k : ℝ → ℝ} (hf : ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s) s) t T k) :
    EqOn (bolzaTrajectory f α x t T) (hf.forwardSol x) (Icc t T) := by
  classical
  have hex : ∃ k' : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s) s) t T k' :=
    ⟨k, hf⟩
  let hf₀ := Classical.choose_spec hex
  have heq : EqOn (hf₀.forwardSol x) (hf.forwardSol x) (Icc t T) :=
    hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hf₀.continuousOn_forwardSol x)
      (hf₀.forwardSol_eq_add_intervalIntegral x)
  intro s hs
  rw [bolzaTrajectory_def, dite_eq_left_of_eq_true (eq_true hex), IccExtend_of_mem hf₀.le _ hs]
  exact heq hs

section RegularTrajectories

variable [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g : ℝ}

/-- Integral equation satisfied by `bolzaTrajectory` on `Icc t T` under `IsBolzaRegularOn`. -/
theorem bolzaTrajectory_eq_add_intervalIntegral {t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E) :
    ∀ s ∈ Icc t T, bolzaTrajectory f α x t T s =
      x + ∫ r in t..s, f (bolzaTrajectory f α x t T r) (α r) r := by
  have hf := hreg.isCaratheodoryLipschitzOn ht hα
  have heq := eqOn_bolzaTrajectory_forwardSol (x := x) hf
  intro s hs
  rw [heq hs, hf.forwardSol_eq_add_intervalIntegral x s hs]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs.1] at hr
  rw [heq ⟨hr.1, hr.2.trans hs.2⟩]

/-- **Trajectory uniqueness:** any curve `y` continuous on `Icc t T` solving
`y s = x + ∫ r in t..s, f (y r) (α r) r` on `Icc t T` agrees with `bolzaTrajectory` on `Icc t T`. -/
theorem eqOn_bolzaTrajectory_of_eq_add_intervalIntegral {t : ℝ} {α : ℝ → U} {x : E} {y : ℝ → E}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T)
    (hy : ContinuousOn y (Icc t T))
    (hsol : ∀ s ∈ Icc t T, y s = x + ∫ r in t..s, f (y r) (α r) r) :
    EqOn y (bolzaTrajectory f α x t T) (Icc t T) := by
  have hf := hreg.isCaratheodoryLipschitzOn ht hα
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hy hsol).trans
    (eqOn_bolzaTrajectory_forwardSol hf).symm

/-- Absolute continuity of `bolzaTrajectory f α x t T` on `[t, T]`. -/
theorem absolutelyContinuousOnInterval_bolzaTrajectory {t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E) :
    AbsolutelyContinuousOnInterval (bolzaTrajectory f α x t T) t T := by
  have hf := hreg.isCaratheodoryLipschitzOn ht hα
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht.2
    (hf.integrableOn_comp (continuousOn_bolzaTrajectory f α x t T))).mpr fun s hs ↦ by
      rw [bolzaTrajectory_init]
      exact bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x s hs).1

/-- Almost-everywhere differential equation satisfied by `bolzaTrajectory` on `Icc t T`. -/
theorem ae_hasDerivAt_bolzaTrajectory {t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E) :
    ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt (bolzaTrajectory f α x t T) (f (bolzaTrajectory f α x t T s) (α s) s) s := by
  have hf := hreg.isCaratheodoryLipschitzOn ht hα
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht.2
    (hf.integrableOn_comp (continuousOn_bolzaTrajectory f α x t T))).mpr fun s hs ↦ by
      rw [bolzaTrajectory_init]
      exact bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x s hs).2

/-- Classical derivative of `bolzaTrajectory` within `Icc t T` at any point `s ∈ Icc t T` where `α`
is continuous within `Icc t T` (including the endpoints `t` and `T`). -/
theorem hasDerivWithinAt_bolzaTrajectory_of_continuousWithinAt {t s : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E)
    (hs : s ∈ Icc t T) (hcont : ContinuousWithinAt α (Icc t T) s) :
    HasDerivWithinAt (bolzaTrajectory f α x t T)
      (f (bolzaTrajectory f α x t T s) (α s) s) (Icc t T) s := by
  let y := bolzaTrajectory f α x t T
  let F : ℝ → E := fun r ↦ f (y r) (α r) r
  have hf_int : IntegrableOn F (Icc t T) :=
    (hreg.isCaratheodoryLipschitzOn ht hα).integrableOn_comp
      (continuousOn_bolzaTrajectory f α x t T)
  have hi : IntervalIntegrable F volume t s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right hs.2))
  have hF_cont : ContinuousWithinAt F (Icc t T) s :=
    hreg.continuous_f.continuousAt.comp_continuousWithinAt
      ((continuous_bolzaTrajectory f α x t T).continuousWithinAt.prodMk
        (hcont.prodMk continuousWithinAt_id))
  have hmeas : StronglyMeasurableAtFilter F (𝓝[Icc t T] s) volume :=
    ⟨Icc t T, self_mem_nhdsWithin, hf_int.aestronglyMeasurable⟩
  let _ : Fact (s ∈ Icc t T) := ⟨hs⟩
  have hint_deriv : HasDerivWithinAt (fun u ↦ x + ∫ r in t..u, F r) (F s) (Icc t T) s :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi hmeas hF_cont).const_add x
  exact hint_deriv.congr (bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x)
    (bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x s hs)

/-- Classical two-sided ODE derivative of `bolzaTrajectory` at any interior time `s ∈ Ioo t T` where
`α` is continuous within `Icc t T`. -/
theorem hasDerivAt_bolzaTrajectory_of_continuousAt {t s : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E)
    (hs : s ∈ Ioo t T) (hcont : ContinuousWithinAt α (Icc t T) s) :
    HasDerivAt (bolzaTrajectory f α x t T) (f (bolzaTrajectory f α x t T s) (α s) s) s :=
  (hasDerivWithinAt_bolzaTrajectory_of_continuousWithinAt hreg ht hα x
    (Ioo_subset_Icc_self hs) hcont).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Classical derivative within `Icc t T` of `bolzaTrajectory` under a constant control `a ∈ A`. -/
theorem hasDerivWithinAt_bolzaTrajectory_constControl {t s : ℝ} {a : U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (ha : a ∈ A) (x : E) (hs : s ∈ Icc t T) :
    HasDerivWithinAt (bolzaTrajectory f (constControl a) x t T)
      (f (bolzaTrajectory f (constControl a) x t T s) a s) (Icc t T) s :=
  hasDerivWithinAt_bolzaTrajectory_of_continuousWithinAt hreg ht
    (constControl_mem_admissibleControls ha t T) x hs continuousWithinAt_const

/-- Classical two-sided derivative on `Ioo t T` of `bolzaTrajectory` under a constant control
`a ∈ A`. -/
theorem hasDerivAt_bolzaTrajectory_constControl {t s : ℝ} {a : U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (ha : a ∈ A) (x : E) (hs : s ∈ Ioo t T) :
    HasDerivAt (bolzaTrajectory f (constControl a) x t T)
      (f (bolzaTrajectory f (constControl a) x t T s) a s) s :=
  hasDerivAt_bolzaTrajectory_of_continuousAt hreg ht
    (constControl_mem_admissibleControls ha t T) x hs continuousWithinAt_const

/-- **Linear displacement bound:** `‖bolzaTrajectory f α x t T s - x‖ ≤ M_f * (s - t)` for all
`s ∈ Icc t T`. -/
theorem norm_bolzaTrajectory_sub_init_le {t s : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E) (hs : s ∈ Icc t T) :
    ‖bolzaTrajectory f α x t T s - x‖ ≤ M_f * (s - t) := by
  rw [bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x s hs, add_sub_cancel_left]
  have hbnd : ∀ r ∈ uIoc t s, ‖f (bolzaTrajectory f α x t T r) (α r) r‖ ≤ M_f := by
    rw [uIoc_of_le hs.1]
    intro r hr
    have hrT : r ∈ Icc t T := ⟨hr.1.le, hr.2.trans hs.2⟩
    exact hreg.norm_f_le _ (α r) (hα.2 r hrT) r ⟨ht.1.trans hrT.1, hrT.2⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbnd

/-- **Grönwall state-perturbation bound:** for any `x₁, x₂ : E` and `s ∈ Icc t T`,
`‖bolzaTrajectory f α x₁ t T s - bolzaTrajectory f α x₂ t T s‖ ≤ ‖x₁ - x₂‖ * exp(L_f * (s - t))`. -/
theorem norm_bolzaTrajectory_sub_bolzaTrajectory_le {t s : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x₁ x₂ : E) (hs : s ∈ Icc t T) :
    ‖bolzaTrajectory f α x₁ t T s - bolzaTrajectory f α x₂ t T s‖ ≤
      ‖x₁ - x₂‖ * Real.exp (L_f * (s - t)) := by
  have hf := hreg.isCaratheodoryLipschitzOn ht hα
  let y₁ := bolzaTrajectory f α x₁ t T
  let y₂ := bolzaTrajectory f α x₂ t T
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun r z ↦ f z (α r) r) hf
    (continuousOn_bolzaTrajectory f α x₁ t T) (continuousOn_bolzaTrajectory f α x₂ t T)
    (hf.integrableOn_comp (continuousOn_bolzaTrajectory f α x₂ t T))
    (fun r hr ↦ by
      rw [bolzaTrajectory_init]
      exact bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x₁ r hr)
    (fun r hr ↦ by
      rw [bolzaTrajectory_init]
      exact bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x₂ r hr)
    s hs
  simpa only [y₁, y₂, bolzaTrajectory_init, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t) L_f] using hgr

/-- Right-endpoint restriction invariance of `bolzaTrajectory` on `Icc t τ` (`τ ∈ Icc t T`). -/
theorem bolzaTrajectory_restrict_right {t τ s : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T) (hα : α ∈ admissibleControls A t T)
    (x : E) (hs : s ∈ Icc t τ) :
    bolzaTrajectory f α x t τ s = bolzaTrajectory f α x t T s := by
  have hreg_τ := hreg.mono_interval le_rfl hτ.2
  have hα_τ : α ∈ admissibleControls A t τ := admissibleControls_mono_interval le_rfl hτ.2 hα
  exact (eqOn_bolzaTrajectory_of_eq_add_intervalIntegral hreg_τ ⟨ht.1, hτ.1⟩ hα_τ
    ((continuousOn_bolzaTrajectory f α x t T).mono (Icc_subset_Icc_right hτ.2))
    (fun r hr ↦ bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x r
      ⟨hr.1, hr.2.trans hτ.2⟩) hs).symm

/-- **Trajectory cocycle (semigroup) identity:** at any intermediate `τ ∈ Icc t T` and
`s ∈ Icc τ T`, starting from `bolzaTrajectory f α x t T τ` at `τ` reproduces
`bolzaTrajectory f α x t T s`. -/
theorem bolzaTrajectory_cocycle {t τ s : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T) (hα : α ∈ admissibleControls A t T)
    (x : E) (hs : s ∈ Icc τ T) :
    bolzaTrajectory f α (bolzaTrajectory f α x t T τ) τ T s =
      bolzaTrajectory f α x t T s := by
  have hf := hreg.isCaratheodoryLipschitzOn ht hα
  have hint := hf.integrableOn_comp (continuousOn_bolzaTrajectory f α x t T)
  have hα_τ : α ∈ admissibleControls A τ T := admissibleControls_mono_interval hτ.1 le_rfl hα
  refine (eqOn_bolzaTrajectory_of_eq_add_intervalIntegral hreg ⟨ht.1.trans hτ.1, hτ.2⟩ hα_τ
    ((continuousOn_bolzaTrajectory f α x t T).mono (Icc_subset_Icc_left hτ.1)) (fun r hr ↦ ?_)
    hs).symm
  have hr_tT : r ∈ Icc t T := ⟨hτ.1.trans hr.1, hr.2⟩
  have hi₁ : IntervalIntegrable (fun u ↦ f (bolzaTrajectory f α x t T u) (α u) u) volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      (hint.mono_set (Icc_subset_Icc_right hτ.2))
  have hi₂ : IntervalIntegrable (fun u ↦ f (bolzaTrajectory f α x t T u) (α u) u) volume τ r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hint.mono_set (Icc_subset_Icc hτ.1 hr.2))
  rw [bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x r hr_tT,
    bolzaTrajectory_eq_add_intervalIntegral hreg ht hα x τ hτ,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, add_assoc]

/-- Left-branch splicing law: on `Icc t τ`, `bolzaTrajectory` under `spliceControl τ α₁ α₂` agrees
with `bolzaTrajectory f α₁ x t τ`. -/
theorem bolzaTrajectory_spliceControl_left {t τ s : ℝ} {α₁ α₂ : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T)
    (hα₁ : α₁ ∈ admissibleControls A t τ) (hα₂ : α₂ ∈ admissibleControls A τ T)
    (x : E) (hs : s ∈ Icc t τ) :
    bolzaTrajectory f (spliceControl τ α₁ α₂) x t T s =
      bolzaTrajectory f α₁ x t τ s := by
  have hsp := spliceControl_mem_admissibleControls τ hα₁ hα₂
  rw [← bolzaTrajectory_restrict_right hreg ht hτ hsp x hs]
  have hreg_τ := hreg.mono_interval le_rfl hτ.2
  have hsp_τ : spliceControl τ α₁ α₂ ∈ admissibleControls A t τ :=
    admissibleControls_mono_interval le_rfl hτ.2 hsp
  refine (eqOn_bolzaTrajectory_of_eq_add_intervalIntegral hreg_τ ⟨ht.1, hτ.1⟩ hsp_τ
    (continuousOn_bolzaTrajectory f α₁ x t τ) (fun r hr ↦ ?_) hs).symm
  rw [bolzaTrajectory_eq_add_intervalIntegral hreg_τ ⟨ht.1, hτ.1⟩ hα₁ x r hr]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hr.1] at hu
  rw [spliceControl_of_le (hu.2.trans hr.2)]

/-- Right-branch splicing law: on `Icc τ T`, `bolzaTrajectory` under `spliceControl τ α₁ α₂` agrees
with `bolzaTrajectory f α₂ (bolzaTrajectory f α₁ x t τ τ) τ T`. -/
theorem bolzaTrajectory_spliceControl_right {t τ s : ℝ} {α₁ α₂ : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T)
    (hα₁ : α₁ ∈ admissibleControls A t τ) (hα₂ : α₂ ∈ admissibleControls A τ T)
    (x : E) (hs : s ∈ Icc τ T) :
    bolzaTrajectory f (spliceControl τ α₁ α₂) x t T s =
      bolzaTrajectory f α₂ (bolzaTrajectory f α₁ x t τ τ) τ T s := by
  have hsp := spliceControl_mem_admissibleControls τ hα₁ hα₂
  have hτ_eq : bolzaTrajectory f (spliceControl τ α₁ α₂) x t T τ =
      bolzaTrajectory f α₁ x t τ τ :=
    bolzaTrajectory_spliceControl_left hreg ht hτ hα₁ hα₂ x ⟨hτ.1, le_rfl⟩
  rw [← bolzaTrajectory_cocycle hreg ht hτ hsp x hs, hτ_eq]
  set x_τ := bolzaTrajectory f α₁ x t τ τ
  have hsp_τ : spliceControl τ α₁ α₂ ∈ admissibleControls A τ T :=
    admissibleControls_mono_interval hτ.1 le_rfl hsp
  have ht_τ : τ ∈ Icc t₀ T := ⟨ht.1.trans hτ.1, hτ.2⟩
  refine (eqOn_bolzaTrajectory_of_eq_add_intervalIntegral hreg ht_τ hsp_τ
    (continuousOn_bolzaTrajectory f α₂ x_τ τ T) (fun r hr ↦ ?_) hs).symm
  rw [bolzaTrajectory_eq_add_intervalIntegral hreg ht_τ hα₂ x_τ r hr]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
  rw [uIoc_of_le hr.1] at hu
  rw [spliceControl_of_gt hu.1]

end RegularTrajectories
end Trajectories

/-! ### Discounted Bolza cost, value function, DPP, and Lipschitz regularity -/

section CostFunDefs

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Discounted finite-horizon Bolza cost functional on `[t, T]` with discount rate `lam`. -/
noncomputable def bolzaCostFun (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (lam T : ℝ) (x : E) (t : ℝ) (α : ℝ → U) : ℝ :=
  (∫ s in t..T, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
    g (bolzaTrajectory f α x t T T) * Real.exp (-lam * (T - t))

/-- Definitional unfolding of `OptimalControl.bolzaCostFun`. -/
theorem bolzaCostFun_def (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (lam T : ℝ) (x : E) (t : ℝ) (α : ℝ → U) :
    bolzaCostFun f L g lam T x t α =
      (∫ s in t..T, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
        g (bolzaTrajectory f α x t T T) * Real.exp (-lam * (T - t)) := rfl

@[simp, grind =]
theorem bolzaCostFun_apply (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (lam T : ℝ) (x : E) (t : ℝ) (α : ℝ → U) :
    bolzaCostFun f L g lam T x t α =
      (∫ s in t..T, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
        g (bolzaTrajectory f α x t T T) * Real.exp (-lam * (T - t)) := rfl

section ValueDefs

variable [MeasurableSpace U]

/-- Finite-horizon Bolza value function on `admissibleControls A t T`. -/
noncomputable def bolzaValue (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (A : Set U) (lam T : ℝ) (x : E) (t : ℝ) : ℝ :=
  sInf (bolzaCostFun f L g lam T x t '' admissibleControls A t T)

/-- Definitional unfolding of `OptimalControl.bolzaValue`. -/
theorem bolzaValue_def (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (A : Set U) (lam T : ℝ) (x : E) (t : ℝ) :
    bolzaValue f L g A lam T x t =
      sInf (bolzaCostFun f L g lam T x t '' admissibleControls A t T) := rfl

@[simp, grind =]
theorem bolzaValue_apply (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    (A : Set U) (lam T : ℝ) (x : E) (t : ℝ) :
    bolzaValue f L g A lam T x t =
      sInf (bolzaCostFun f L g lam T x t '' admissibleControls A t T) := rfl

/-- Nonemptiness of the Bolza cost image set whenever `A` is nonempty. -/
theorem nonempty_image_bolzaCostFun (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    {A : Set U} (hA : A.Nonempty) (lam T : ℝ) (x : E) (t : ℝ) :
    (bolzaCostFun f L g lam T x t '' admissibleControls A t T).Nonempty :=
  (nonempty_admissibleControls hA t T).image _

/-- Terminal condition `bolzaValue f L g A lam T x T = g x` for any nonempty control set `A`. -/
@[grind =]
theorem bolzaValue_terminal (f : E → U → ℝ → E) (L : E → U → ℝ → ℝ) (g : E → ℝ)
    {A : Set U} (hA : A.Nonempty) (lam T : ℝ) (x : E) :
    bolzaValue f L g A lam T x T = g x := by
  have himg : bolzaCostFun f L g lam T x T '' admissibleControls A T T = {g x} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨nonempty_image_bolzaCostFun f L g hA lam T x T, ?_⟩
    rintro _ ⟨α, _, rfl⟩
    simp [bolzaCostFun_apply]
  rw [bolzaValue_def, himg, csInf_singleton]

end ValueDefs

section BoundedValue

variable [TopologicalSpace U] [MeasurableSpace U]
  {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}

private lemma exp_neg_mul_sub_le_one {lam a b : ℝ} (hlam : 0 ≤ lam) (hab : a ≤ b) :
    Real.exp (-lam * (b - a)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
    (sub_nonneg.mpr hab))

/-- Bound on the discounted running-cost integral over any subinterval `[t, τ] ⊆ [t, T]`. -/
theorem abs_integral_bolzaStageCost_le {t τ : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T)
    (hα : α ∈ admissibleControls A t T) (x : E) :
    |∫ s in t..τ, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))| ≤
      M_L * (τ - t) := by
  have hbnd : ∀ s ∈ uIoc t τ,
      ‖L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))‖ ≤ M_L := by
    rw [uIoc_of_le hτ.1]; intro s hs
    have hsT : s ∈ Icc t T := ⟨hs.1.le, hs.2.trans hτ.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |L (bolzaTrajectory f α x t T s) (α s) s| * Real.exp (-lam * (s - t))
      _ ≤ M_L * 1 := mul_le_mul (hreg.abs_L_le _ (α s) (hα.2 s hsT) s ⟨ht.1.trans hsT.1, hsT.2⟩)
          (exp_neg_mul_sub_le_one hlam hs.1.le) (Real.exp_nonneg _) hreg.nonneg_M_L
      _ = M_L := mul_one M_L
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbnd

/-- Uniform bound on `bolzaCostFun` over `admissibleControls A t T` when `0 ≤ lam`. -/
theorem abs_bolzaCostFun_le {t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x : E) :
    |bolzaCostFun f L g lam T x t α| ≤ M_L * (T - t) + M_g := by
  rw [bolzaCostFun_apply]
  have hg_le : |g (bolzaTrajectory f α x t T T) * Real.exp (-lam * (T - t))| ≤ M_g := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hreg.abs_g_le _) (exp_neg_mul_sub_le_one hlam ht.2)
      (Real.exp_nonneg _) hreg.nonneg_M_g).trans_eq (mul_one M_g)
  exact (abs_add_le _ _).trans
    (add_le_add (abs_integral_bolzaStageCost_le hreg hlam ht ⟨ht.2, le_rfl⟩ hα x) hg_le)

/-- `BddBelow` guard for the image set defining `bolzaValue`. -/
theorem bddBelow_image_bolzaCostFun {t : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (x : E) :
    BddBelow (bolzaCostFun f L g lam T x t '' admissibleControls A t T) :=
  ⟨-(M_L * (T - t) + M_g), by
    rintro _ ⟨α, hα, rfl⟩
    exact neg_le_of_abs_le (abs_bolzaCostFun_le hreg hlam ht hα x)⟩

/-- Optimality lower bound: `bolzaValue` is at most the Bolza cost of any admissible control. -/
theorem bolzaValue_le_bolzaCostFun {t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (x : E) (hα : α ∈ admissibleControls A t T) :
    bolzaValue f L g A lam T x t ≤ bolzaCostFun f L g lam T x t α :=
  csInf_le (bddBelow_image_bolzaCostFun hreg hlam ht x) ⟨α, hα, rfl⟩

/-- Greatest-lower-bound characterization of `bolzaValue`. -/
theorem le_bolzaValue_iff {t c : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (x : E) :
    c ≤ bolzaValue f L g A lam T x t ↔
      ∀ α ∈ admissibleControls A t T, c ≤ bolzaCostFun f L g lam T x t α := by
  rw [bolzaValue_def, le_csInf_iff (bddBelow_image_bolzaCostFun hreg hlam ht x)
    (nonempty_image_bolzaCostFun f L g hA lam T x t)]
  exact ⟨fun h α hα ↦ h _ ⟨α, hα, rfl⟩, by rintro h _ ⟨α, hα, rfl⟩; exact h α hα⟩

/-- Uniform bound `|bolzaValue f L g A lam T x t| ≤ M_L * (T - t) + M_g`. -/
theorem abs_bolzaValue_le {t : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (x : E) :
    |bolzaValue f L g A lam T x t| ≤ M_L * (T - t) + M_g := by
  rw [abs_le]
  refine ⟨(le_bolzaValue_iff hreg hA hlam ht x).mpr fun α hα ↦
    neg_le_of_abs_le (abs_bolzaCostFun_le hreg hlam ht hα x), ?_⟩
  obtain ⟨a, ha⟩ := hA
  have hca := constControl_mem_admissibleControls ha t T
  exact (bolzaValue_le_bolzaCostFun hreg hlam ht x hca).trans
    (le_of_abs_le (abs_bolzaCostFun_le hreg hlam ht hca x))

/-- Horizon-uniform bound `|bolzaValue f L g A lam T x t| ≤ M_L * (T - t₀) + M_g` on `[t₀, T]`. -/
theorem abs_bolzaValue_le_horizon {t : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (x : E) :
    |bolzaValue f L g A lam T x t| ≤ M_L * (T - t₀) + M_g := by
  refine (abs_bolzaValue_le hreg hA hlam ht x).trans ?_
  gcongr
  · exact hreg.nonneg_M_L
  · exact ht.1

/-- `BddBelow` guard for the Dynamic Programming Principle image set at `τ ∈ Icc t T`. -/
theorem bddBelow_bolzaDPP_image {t τ : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T) (x : E) :
    BddBelow ((fun α ↦
      (∫ s in t..τ, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
        bolzaValue f L g A lam T (bolzaTrajectory f α x t T τ) τ * Real.exp (-lam * (τ - t))) ''
      admissibleControls A t T) := by
  refine ⟨-(M_L * (T - t) + M_g), ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have hi_le := abs_integral_bolzaStageCost_le hreg hlam ht hτ hα x
  have hv_le := abs_bolzaValue_le hreg hA hlam ⟨ht.1.trans hτ.1, hτ.2⟩
    (bolzaTrajectory f α x t T τ)
  have hm_le : |bolzaValue f L g A lam T (bolzaTrajectory f α x t T τ) τ *
      Real.exp (-lam * (τ - t))| ≤ M_L * (T - τ) + M_g := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hv_le (exp_neg_mul_sub_le_one hlam hτ.1) (Real.exp_nonneg _)
      (add_nonneg (mul_nonneg hreg.nonneg_M_L (sub_nonneg.mpr hτ.2))
        hreg.nonneg_M_g)).trans_eq (mul_one _)
  linarith [neg_le_of_abs_le hi_le, neg_le_of_abs_le hm_le]

end BoundedValue
end CostFunDefs

section RunningCostIntegrable

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
  {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g : ℝ}

/-- Integrability of the running cost `s ↦ L (y s) (α s) s` along any continuous curve `y` on
`Icc t T`. -/
theorem IsBolzaRegularOn.integrableOn_runningCost {t : ℝ} {α : ℝ → U} {y : ℝ → E}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (hy : ContinuousOn y (Icc t T)) :
    IntegrableOn (fun s ↦ L (y s) (α s) s) (Icc t T) := by
  let G : ℝ → E × ℝ → E × ℝ := fun s p ↦ (0, L p.1 (α s) s)
  have hG : ODE.IsCaratheodoryLipschitzOn G t T (fun _ ↦ L_L) := by
    have hmeas_L : ∀ z : E, Measurable (fun s ↦ L z (α s) s) := fun z ↦
      (hreg.continuous_L.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (hα.1.prodMk measurable_id)
    refine ⟨ht.2, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
      Eventually.of_forall fun _ ↦ hreg.nonneg_L_L,
      fun p ↦ aestronglyMeasurable_const.prodMk (hmeas_L p.1).aestronglyMeasurable, ?_, ?_⟩
    · refine (integrableOn_const (C := M_L) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
        (aestronglyMeasurable_const.prodMk (hmeas_L 0).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnorm0 : ‖G s 0‖ = |L 0 (α s) s| := by simp [G, Prod.norm_mk, abs_nonneg]
      rw [hnorm0]
      exact hreg.abs_L_le 0 (α s) (hα.2 s hs) s ⟨ht.1.trans hs.1, hs.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs p q
      have h1 := hreg.abs_L_sub_le p.1 q.1 (α s) (hα.2 s hs) s ⟨ht.1.trans hs.1, hs.2⟩
      have h2 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
      have hnorm : ‖G s p - G s q‖ = |L p.1 (α s) s - L q.1 (α s) s| := by
        simp [G, Prod.norm_mk, abs_nonneg]
      rw [hnorm]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hreg.nonneg_L_L)
  have hcomp := hG.integrableOn_comp (hy.prodMk (continuousOn_const (c := (0 : ℝ))))
  exact (ContinuousLinearMap.snd ℝ E ℝ).integrable_comp hcomp

end RunningCostIntegrable

section CostFunRegular

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
  {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}

/-- Interval integrability of the discounted stage cost on any subinterval `[s₁, s₂] ⊆ [t, T]`. -/
theorem intervalIntegrable_bolzaStageCost {t s₁ s₂ : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (lam r₀ : ℝ) (x : E)
    (hs₁ : s₁ ∈ Icc t T) (hs₂ : s₂ ∈ Icc t T) (hle : s₁ ≤ s₂) :
    IntervalIntegrable
      (fun s ↦ L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - r₀)))
      volume s₁ s₂ := by
  have hint_L := (hreg.integrableOn_runningCost ht hα
    (continuousOn_bolzaTrajectory f α x t T)).mono_set (Icc_subset_Icc hs₁.1 hs₂.2)
  have hi_L : IntervalIntegrable (fun s ↦ L (bolzaTrajectory f α x t T s) (α s) s) volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hint_L
  have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (-lam * (s - r₀))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  exact hi_L.mul_continuousOn hcont_exp.continuousOn

variable [SecondCountableTopology U]

/-- **Bellman Dynamic Programming Principle (DPP):** for any `t ∈ Icc t₀ T` and `τ ∈ Icc t T`,
`bolzaValue` at `(x, t)` equals the infimum over `α ∈ admissibleControls A t T` of the running cost
on `[t, τ]` plus the discounted continuation value at `(bolzaTrajectory f α x t T τ, τ)`. -/
theorem bolzaValue_dpp {t τ : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (hτ : τ ∈ Icc t T) (x : E) :
    bolzaValue f L g A lam T x t =
      sInf ((fun α ↦
        (∫ s in t..τ, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
          bolzaValue f L g A lam T (bolzaTrajectory f α x t T τ) τ * Real.exp (-lam * (τ - t))) ''
        admissibleControls A t T) := by
  rcases hτ.2.eq_or_lt with hτT | hτ_lt
  · subst hτT
    simp only [bolzaValue_terminal f L g hA lam]
    rfl
  have ht_τ : τ ∈ Icc t₀ T := ⟨ht.1.trans hτ.1, hτ.2⟩
  let dppObj : (ℝ → U) → ℝ := fun α ↦
    (∫ s in t..τ, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
      bolzaValue f L g A lam T (bolzaTrajectory f α x t T τ) τ * Real.exp (-lam * (τ - t))
  have hcost_split : ∀ α ∈ admissibleControls A t T,
      bolzaCostFun f L g lam T x t α =
        (∫ s in t..τ, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) +
          bolzaCostFun f L g lam T (bolzaTrajectory f α x t T τ) τ α *
            Real.exp (-lam * (τ - t)) := by
    intro α hα
    have hi₁ := intervalIntegrable_bolzaStageCost hreg ht hα lam t x ⟨le_rfl, ht.2⟩ hτ hτ.1
    have hi₂ := intervalIntegrable_bolzaStageCost hreg ht hα lam t x hτ ⟨ht.2, le_rfl⟩ hτ.2
    have htail :
        (∫ s in τ..T, L (bolzaTrajectory f α x t T s) (α s) s * Real.exp (-lam * (s - t))) =
        (∫ s in τ..T, L (bolzaTrajectory f α (bolzaTrajectory f α x t T τ) τ T s) (α s) s *
          Real.exp (-lam * (s - τ))) * Real.exp (-lam * (τ - t)) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ.2] at hs
      rw [bolzaTrajectory_cocycle hreg ht hτ hα x hs, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hg_tail : g (bolzaTrajectory f α x t T T) * Real.exp (-lam * (T - t)) =
        g (bolzaTrajectory f α (bolzaTrajectory f α x t T τ) τ T T) *
          Real.exp (-lam * (T - τ)) * Real.exp (-lam * (τ - t)) := by
      rw [bolzaTrajectory_cocycle hreg ht hτ hα x ⟨hτ.2, le_rfl⟩, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [bolzaCostFun_apply, bolzaCostFun_apply,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, htail, hg_tail]
    ring
  have hbdd_dpp : BddBelow (dppObj '' admissibleControls A t T) :=
    bddBelow_bolzaDPP_image hreg hA hlam ht hτ x
  have hne_adm := nonempty_admissibleControls hA t T
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h_all : ∀ α₁ ∈ admissibleControls A t T,
        bolzaValue f L g A lam T x t - ε / 2 ≤ dppObj α₁ := by
      intro α₁ hα₁
      set x_τ := bolzaTrajectory f α₁ x t T τ
      obtain ⟨_, ⟨α₂, hα₂, rfl⟩, hα₂_lt⟩ := exists_lt_of_csInf_lt
        (nonempty_image_bolzaCostFun f L g hA lam T x_τ τ)
        (lt_add_of_pos_right (bolzaValue f L g A lam T x_τ τ) (half_pos hε))
      have hα₁_τ : α₁ ∈ admissibleControls A t τ := admissibleControls_mono_interval le_rfl hτ.2 hα₁
      let α := spliceControl τ α₁ α₂
      have hα : α ∈ admissibleControls A t T := spliceControl_mem_admissibleControls τ hα₁_τ hα₂
      have hx_τ_eq : bolzaTrajectory f α₁ x t τ τ = x_τ :=
        bolzaTrajectory_restrict_right hreg ht hτ hα₁ x ⟨hτ.1, le_rfl⟩
      have hleft_int : (∫ s in t..τ, L (bolzaTrajectory f α x t T s) (α s) s *
          Real.exp (-lam * (s - t))) =
          ∫ s in t..τ, L (bolzaTrajectory f α₁ x t T s) (α₁ s) s * Real.exp (-lam * (s - t)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hτ.1] at hs
        have hsp_s : α s = α₁ s := spliceControl_of_le hs.2 α₁ α₂
        rw [bolzaTrajectory_spliceControl_left hreg ht hτ hα₁_τ hα₂ x hs,
          bolzaTrajectory_restrict_right hreg ht hτ hα₁ x hs, hsp_s]
      have hright_cost : bolzaCostFun f L g lam T (bolzaTrajectory f α x t T τ) τ α =
          bolzaCostFun f L g lam T x_τ τ α₂ := by
        have hτ_sp : bolzaTrajectory f α x t T τ = x_τ := by
          rw [bolzaTrajectory_spliceControl_left hreg ht hτ hα₁_τ hα₂ x ⟨hτ.1, le_rfl⟩, hx_τ_eq]
        have hy_sp : ∀ s ∈ Icc τ T,
            bolzaTrajectory f α x_τ τ T s = bolzaTrajectory f α₂ x_τ τ T s := by
          intro s hs
          have h1 := bolzaTrajectory_cocycle hreg ht hτ hα x hs
          rw [hτ_sp] at h1
          rw [h1, bolzaTrajectory_spliceControl_right hreg ht hτ hα₁_τ hα₂ x hs, hx_τ_eq]
        rw [hτ_sp, bolzaCostFun_apply, bolzaCostFun_apply]
        congr 1
        · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le hτ.2] at hs
          have hsp_s : α s = α₂ s := spliceControl_of_gt hs.1 α₁ α₂
          rw [hy_sp s ⟨hs.1.le, hs.2⟩, hsp_s]
        · rw [hy_sp T ⟨hτ.2, le_rfl⟩]
      have hv_le := (bolzaValue_le_bolzaCostFun hreg hlam ht x hα).trans_eq (hcost_split α hα)
      rw [hleft_int, hright_cost] at hv_le
      have hmul := mul_le_mul_of_nonneg_right hα₂_lt.le (Real.exp_nonneg (-lam * (τ - t)))
      have he_le : ε / 2 * Real.exp (-lam * (τ - t)) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left (exp_neg_mul_sub_le_one hlam hτ.1)
          (by positivity)).trans_eq (mul_one _)
      dsimp only [dppObj, x_τ] at hmul ⊢
      linarith
    have hle_inf :
        bolzaValue f L g A lam T x t - ε / 2 ≤ sInf (dppObj '' admissibleControls A t T) := by
      refine le_csInf (hne_adm.image dppObj) ?_
      rintro _ ⟨α₁, hα₁, rfl⟩
      exact h_all α₁ hα₁
    linarith
  · refine (le_bolzaValue_iff hreg hA hlam ht x).mpr fun α hα ↦ ?_
    rw [hcost_split α hα]
    have hα_τ : α ∈ admissibleControls A τ T := admissibleControls_mono_interval hτ.1 le_rfl hα
    have hv_le := bolzaValue_le_bolzaCostFun hreg hlam ht_τ (bolzaTrajectory f α x t T τ) hα_τ
    refine (csInf_le hbdd_dpp ⟨α, hα, rfl⟩).trans ?_
    dsimp only [dppObj]
    gcongr

end CostFunRegular

/-! ### Explicit spatial and temporal Lipschitz constants -/

section LipConsts

/-- Spatial Lipschitz constant `K_x = (L_L * (T - t₀) + L_g) * exp (L_f * (T - t₀))` for the Bolza
value function on `E × [t₀, T]`. -/
noncomputable def bolzaSpatialLip (L_f L_L L_g t₀ T : ℝ) : ℝ :=
  (L_L * (T - t₀) + L_g) * Real.exp (L_f * (T - t₀))

/-- Definitional unfolding of `OptimalControl.bolzaSpatialLip`. -/
theorem bolzaSpatialLip_def (L_f L_L L_g t₀ T : ℝ) :
    bolzaSpatialLip L_f L_L L_g t₀ T =
      (L_L * (T - t₀) + L_g) * Real.exp (L_f * (T - t₀)) := rfl

@[simp, grind =]
theorem bolzaSpatialLip_apply (L_f L_L L_g t₀ T : ℝ) :
    bolzaSpatialLip L_f L_L L_g t₀ T =
      (L_L * (T - t₀) + L_g) * Real.exp (L_f * (T - t₀)) := rfl

/-- Nonnegativity of `bolzaSpatialLip` when `0 ≤ L_L`, `0 ≤ L_g`, and `t₀ ≤ T`. -/
theorem bolzaSpatialLip_nonneg {L_f L_L L_g t₀ T : ℝ}
    (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g) (ht₀ : t₀ ≤ T) :
    0 ≤ bolzaSpatialLip L_f L_L L_g t₀ T :=
  mul_nonneg (add_nonneg (mul_nonneg hLL (sub_nonneg.mpr ht₀)) hLg) (Real.exp_nonneg _)

/-- Temporal Lipschitz constant `K_t = M_L + K_x * M_f + lam * (M_L * (T - t₀) + M_g)` for the Bolza
value function on `E × [t₀, T]`. -/
noncomputable def bolzaTemporalLip (M_f M_L M_g L_f L_L L_g lam t₀ T : ℝ) : ℝ :=
  M_L + bolzaSpatialLip L_f L_L L_g t₀ T * M_f + lam * (M_L * (T - t₀) + M_g)

/-- Definitional unfolding of `OptimalControl.bolzaTemporalLip`. -/
theorem bolzaTemporalLip_def (M_f M_L M_g L_f L_L L_g lam t₀ T : ℝ) :
    bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T =
      M_L + bolzaSpatialLip L_f L_L L_g t₀ T * M_f + lam * (M_L * (T - t₀) + M_g) := rfl

@[simp, grind =]
theorem bolzaTemporalLip_apply (M_f M_L M_g L_f L_L L_g lam t₀ T : ℝ) :
    bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T =
      M_L + bolzaSpatialLip L_f L_L L_g t₀ T * M_f + lam * (M_L * (T - t₀) + M_g) := rfl

/-- Nonnegativity of `bolzaTemporalLip` under nonnegative parameters and `t₀ ≤ T`. -/
theorem bolzaTemporalLip_nonneg {M_f M_L M_g L_f L_L L_g lam t₀ T : ℝ}
    (hMf : 0 ≤ M_f) (hML : 0 ≤ M_L) (hMg : 0 ≤ M_g)
    (hLL : 0 ≤ L_L) (hLg : 0 ≤ L_g) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T) :
    0 ≤ bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T := by
  have hKx := bolzaSpatialLip_nonneg (L_f := L_f) hLL hLg ht₀
  have hdt : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀
  rw [bolzaTemporalLip_apply]; positivity

end LipConsts

section ValueLipschitz

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  {f : E → U → ℝ → E} {L : E → U → ℝ → ℝ} {g : E → ℝ}
  {A : Set U} {t₀ T M_f M_L M_g L_f L_L L_g lam : ℝ}

/-- Uniform state-Lipschitz bound on `bolzaCostFun` over `admissibleControls A t T`. -/
theorem abs_bolzaCostFun_sub_le_state {t : ℝ} {α : ℝ → U}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (hα : α ∈ admissibleControls A t T) (x₁ x₂ : E) :
    |bolzaCostFun f L g lam T x₁ t α - bolzaCostFun f L g lam T x₂ t α| ≤
      bolzaSpatialLip L_f L_L L_g t₀ T * ‖x₁ - x₂‖ := by
  let y₁ := bolzaTrajectory f α x₁ t T
  let y₂ := bolzaTrajectory f α x₂ t T
  have hi₁ := intervalIntegrable_bolzaStageCost hreg ht hα lam t x₁
    ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have hi₂ := intervalIntegrable_bolzaStageCost hreg ht hα lam t x₂
    ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  have hdiff : bolzaCostFun f L g lam T x₁ t α - bolzaCostFun f L g lam T x₂ t α =
      (∫ s in t..T, (L (y₁ s) (α s) s - L (y₂ s) (α s) s) * Real.exp (-lam * (s - t))) +
        (g (y₁ T) - g (y₂ T)) * Real.exp (-lam * (T - t)) := by
    rw [bolzaCostFun_apply, bolzaCostFun_apply]
    have hsub : (fun s ↦ (L (y₁ s) (α s) s - L (y₂ s) (α s) s) * Real.exp (-lam * (s - t))) =
        fun s ↦ L (y₁ s) (α s) s * Real.exp (-lam * (s - t)) -
          L (y₂ s) (α s) s * Real.exp (-lam * (s - t)) := funext fun _ ↦ sub_mul _ _ _
    rw [hsub, intervalIntegral.integral_sub hi₁ hi₂]; ring
  have hy_le : ∀ s ∈ Icc t T, ‖y₁ s - y₂ s‖ ≤ ‖x₁ - x₂‖ * Real.exp (L_f * (T - t₀)) :=
    fun s hs ↦ (norm_bolzaTrajectory_sub_bolzaTrajectory_le hreg ht hα x₁ x₂ hs).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hreg.nonneg_L_f)) (norm_nonneg _))
  have hint_le : |∫ s in t..T, (L (y₁ s) (α s) s - L (y₂ s) (α s) s) *
      Real.exp (-lam * (s - t))| ≤
      L_L * (T - t₀) * Real.exp (L_f * (T - t₀)) * ‖x₁ - x₂‖ := by
    have hbnd : ∀ s ∈ uIoc t T,
        ‖(L (y₁ s) (α s) s - L (y₂ s) (α s) s) * Real.exp (-lam * (s - t))‖ ≤
          L_L * (‖x₁ - x₂‖ * Real.exp (L_f * (T - t₀))) := by
      rw [uIoc_of_le ht.2]; intro s hs
      have hsT : s ∈ Icc t T := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |L (y₁ s) (α s) s - L (y₂ s) (α s) s| * Real.exp (-lam * (s - t))
        _ ≤ (L_L * ‖y₁ s - y₂ s‖) * 1 := mul_le_mul
            (hreg.abs_L_sub_le _ _ (α s) (hα.2 s hsT) s ⟨ht.1.trans hsT.1, hsT.2⟩)
            (exp_neg_mul_sub_le_one hlam hs.1.le)
            (Real.exp_nonneg _) (mul_nonneg hreg.nonneg_L_L (norm_nonneg _))
        _ ≤ L_L * (‖x₁ - x₂‖ * Real.exp (L_f * (T - t₀))) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (hy_le s hsT) hreg.nonneg_L_L
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
    have hC_nn : 0 ≤ L_L * (‖x₁ - x₂‖ * Real.exp (L_f * (T - t₀))) :=
      mul_nonneg hreg.nonneg_L_L (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith [ht.1] : T - t ≤ T - t₀) hC_nn).trans_eq
      (by ring))
  have hg_le : |(g (y₁ T) - g (y₂ T)) * Real.exp (-lam * (T - t))| ≤
      L_g * Real.exp (L_f * (T - t₀)) * ‖x₁ - x₂‖ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |g (y₁ T) - g (y₂ T)| * Real.exp (-lam * (T - t))
      _ ≤ (L_g * ‖y₁ T - y₂ T‖) * 1 := mul_le_mul (hreg.abs_g_sub_le _ _)
          (exp_neg_mul_sub_le_one hlam ht.2)
          (Real.exp_nonneg _) (mul_nonneg hreg.nonneg_L_g (norm_nonneg _))
      _ ≤ L_g * (‖x₁ - x₂‖ * Real.exp (L_f * (T - t₀))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (hy_le T ⟨ht.2, le_rfl⟩) hreg.nonneg_L_g
      _ = L_g * Real.exp (L_f * (T - t₀)) * ‖x₁ - x₂‖ := by ring
  rw [hdiff, bolzaSpatialLip_apply]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **Spatial Lipschitz continuity of `bolzaValue`:**
`|bolzaValue f L g A lam T x₁ t - bolzaValue f L g A lam T x₂ t| ≤ K_x * ‖x₁ - x₂‖`. -/
theorem abs_bolzaValue_sub_le_state {t : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht : t ∈ Icc t₀ T) (x₁ x₂ : E) :
    |bolzaValue f L g A lam T x₁ t - bolzaValue f L g A lam T x₂ t| ≤
      bolzaSpatialLip L_f L_L L_g t₀ T * ‖x₁ - x₂‖ := by
  have hone : ∀ z₁ z₂ : E,
      bolzaValue f L g A lam T z₁ t - bolzaSpatialLip L_f L_L L_g t₀ T * ‖z₁ - z₂‖ ≤
        bolzaValue f L g A lam T z₂ t := fun z₁ z₂ ↦
    (le_bolzaValue_iff hreg hA hlam ht z₂).mpr fun α hα ↦ by
      have h1 := bolzaValue_le_bolzaCostFun hreg hlam ht z₁ hα
      have h2 := le_of_abs_le (abs_bolzaCostFun_sub_le_state hreg hlam ht hα z₁ z₂)
      linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hone x₂ x₁; rw [norm_sub_rev] at h; linarith
  · linarith [hone x₁ x₂]

/-- **Temporal Lipschitz continuity of `bolzaValue`:**
`|bolzaValue f L g A lam T x t₁ - bolzaValue f L g A lam T x t₂| ≤ K_t * |t₁ - t₂|`. -/
theorem abs_bolzaValue_sub_le_time {t₁ t₂ : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₁ : t₁ ∈ Icc t₀ T) (ht₂ : t₂ ∈ Icc t₀ T) (x : E) :
    |bolzaValue f L g A lam T x t₁ - bolzaValue f L g A lam T x t₂| ≤
      bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * |t₁ - t₂| := by
  have hord : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc t₀ T → s₂ ∈ Icc t₀ T → s₁ ≤ s₂ →
      |bolzaValue f L g A lam T x s₁ - bolzaValue f L g A lam T x s₂| ≤
        bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₂ hle
    have hs₂_mem : s₂ ∈ Icc s₁ T := ⟨hle, hs₂.2⟩
    let dppObj : (ℝ → U) → ℝ := fun α ↦
      (∫ s in s₁..s₂, L (bolzaTrajectory f α x s₁ T s) (α s) s * Real.exp (-lam * (s - s₁))) +
        bolzaValue f L g A lam T (bolzaTrajectory f α x s₁ T s₂) s₂ * Real.exp (-lam * (s₂ - s₁))
    have hdpp_bd : ∀ α ∈ admissibleControls A s₁ T,
        |dppObj α - bolzaValue f L g A lam T x s₂| ≤
          bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * (s₂ - s₁) := by
      intro α hα
      let y := bolzaTrajectory f α x s₁ T
      have hdecomp : dppObj α - bolzaValue f L g A lam T x s₂ =
          (∫ s in s₁..s₂, L (y s) (α s) s * Real.exp (-lam * (s - s₁))) +
            (bolzaValue f L g A lam T (y s₂) s₂ - bolzaValue f L g A lam T x s₂) *
              Real.exp (-lam * (s₂ - s₁)) +
            bolzaValue f L g A lam T x s₂ * (Real.exp (-lam * (s₂ - s₁)) - 1) := by
        dsimp only [dppObj, y]; ring
      have hint_le := abs_integral_bolzaStageCost_le hreg hlam hs₁ hs₂_mem hα x
      have hv_sp : |(bolzaValue f L g A lam T (y s₂) s₂ - bolzaValue f L g A lam T x s₂) *
          Real.exp (-lam * (s₂ - s₁))| ≤
          bolzaSpatialLip L_f L_L L_g t₀ T * M_f * (s₂ - s₁) := by
        have hKx := bolzaSpatialLip_nonneg (L_f := L_f) hreg.nonneg_L_L hreg.nonneg_L_g
          (hs₁.1.trans hs₁.2)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |bolzaValue f L g A lam T (y s₂) s₂ - bolzaValue f L g A lam T x s₂| *
              Real.exp (-lam * (s₂ - s₁))
          _ ≤ (bolzaSpatialLip L_f L_L L_g t₀ T * ‖y s₂ - x‖) * 1 := mul_le_mul
              (abs_bolzaValue_sub_le_state hreg hA hlam hs₂ (y s₂) x)
              (exp_neg_mul_sub_le_one hlam hle)
              (Real.exp_nonneg _) (mul_nonneg hKx (norm_nonneg _))
          _ ≤ bolzaSpatialLip L_f L_L L_g t₀ T * (M_f * (s₂ - s₁)) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left
                (norm_bolzaTrajectory_sub_init_le hreg hs₁ hα x hs₂_mem) hKx
          _ = bolzaSpatialLip L_f L_L L_g t₀ T * M_f * (s₂ - s₁) := by ring
      have hexp_diff : |bolzaValue f L g A lam T x s₂ * (Real.exp (-lam * (s₂ - s₁)) - 1)| ≤
          lam * (M_L * (T - t₀) + M_g) * (s₂ - s₁) := by
        have habs_e : |Real.exp (-lam * (s₂ - s₁)) - 1| ≤ lam * (s₂ - s₁) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (exp_neg_mul_sub_le_one hlam hle))]
          linarith [Real.add_one_le_exp (-lam * (s₂ - s₁))]
        rw [abs_mul]
        calc |bolzaValue f L g A lam T x s₂| * |Real.exp (-lam * (s₂ - s₁)) - 1|
          _ ≤ (M_L * (T - t₀) + M_g) * (lam * (s₂ - s₁)) := mul_le_mul
              (abs_bolzaValue_le_horizon hreg hA hlam hs₂ x) habs_e (abs_nonneg _)
              (add_nonneg (mul_nonneg hreg.nonneg_M_L (sub_nonneg.mpr (hs₁.1.trans hs₁.2)))
                hreg.nonneg_M_g)
          _ = lam * (M_L * (T - t₀) + M_g) * (s₂ - s₁) := by ring
      rw [hdecomp, bolzaTemporalLip_apply]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      linarith
    rw [bolzaValue_dpp hreg hA hlam hs₁ hs₂_mem x]
    set S := dppObj '' admissibleControls A s₁ T
    set v₂ := bolzaValue f L g A lam T x s₂
    set Kt := bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T
    have hne : S.Nonempty := (nonempty_admissibleControls hA s₁ T).image dppObj
    have hbdd : BddBelow S := bddBelow_bolzaDPP_image hreg hA hlam hs₁ hs₂_mem x
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hle_inf : v₂ - Kt * (s₂ - s₁) ≤ sInf S := by
        refine le_csInf hne ?_
        rintro _ ⟨α, hα, rfl⟩
        linarith [(abs_le.mp (hdpp_bd α hα)).1]
      linarith
    · obtain ⟨_, ⟨α, hα, rfl⟩⟩ := hne
      have h1 := csInf_le hbdd ⟨α, hα, rfl⟩
      have h2 := (abs_le.mp (hdpp_bd α hα)).2
      linarith
  rcases le_total t₁ t₂ with hle | hge
  · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord t₁ t₂ ht₁ ht₂ hle
  · rw [abs_sub_comm (bolzaValue f L g A lam T x t₁), abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hord t₂ t₁ ht₂ ht₁ hge

/-- Joint space-time Lipschitz estimate for `bolzaValue` on `E × Icc t₀ T`. -/
theorem abs_bolzaValue_sub_le {t₁ t₂ : ℝ}
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam)
    (ht₁ : t₁ ∈ Icc t₀ T) (ht₂ : t₂ ∈ Icc t₀ T) (x₁ x₂ : E) :
    |bolzaValue f L g A lam T x₁ t₁ - bolzaValue f L g A lam T x₂ t₂| ≤
      bolzaSpatialLip L_f L_L L_g t₀ T * ‖x₁ - x₂‖ +
        bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * |t₁ - t₂| := by
  calc |bolzaValue f L g A lam T x₁ t₁ - bolzaValue f L g A lam T x₂ t₂|
    _ = |(bolzaValue f L g A lam T x₁ t₁ - bolzaValue f L g A lam T x₂ t₁) +
          (bolzaValue f L g A lam T x₂ t₁ - bolzaValue f L g A lam T x₂ t₂)| := by ring_nf
    _ ≤ |bolzaValue f L g A lam T x₁ t₁ - bolzaValue f L g A lam T x₂ t₁| +
          |bolzaValue f L g A lam T x₂ t₁ - bolzaValue f L g A lam T x₂ t₂| := abs_add_le _ _
    _ ≤ bolzaSpatialLip L_f L_L L_g t₀ T * ‖x₁ - x₂‖ +
          bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * |t₁ - t₂| :=
        add_le_add (abs_bolzaValue_sub_le_state hreg hA hlam ht₁ x₁ x₂)
          (abs_bolzaValue_sub_le_time hreg hA hlam ht₁ ht₂ x₂)

/-- Global `LipschitzOnWith` regularity of `Function.uncurry (bolzaValue f L g A lam T)` on
`univ ×ˢ Icc t₀ T`. -/
theorem lipschitzOnWith_uncurry_bolzaValue
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T) :
    LipschitzOnWith
      (Real.toNNReal (bolzaSpatialLip L_f L_L L_g t₀ T +
        bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T))
      (Function.uncurry (bolzaValue f L g A lam T)) (univ ×ˢ Icc t₀ T) := by
  have hKx := bolzaSpatialLip_nonneg (L_f := L_f) hreg.nonneg_L_L hreg.nonneg_L_g ht₀
  have hKt := bolzaTemporalLip_nonneg (L_f := L_f) hreg.nonneg_M_f hreg.nonneg_M_L hreg.nonneg_M_g
    hreg.nonneg_L_L hreg.nonneg_L_g hlam ht₀
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Real.coe_toNNReal _ (add_nonneg hKx hKt), Real.dist_eq]
  have hx_le : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have ht_le : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq]; exact le_max_right _ _
  calc |bolzaValue f L g A lam T p₁.1 p₁.2 - bolzaValue f L g A lam T p₂.1 p₂.2|
    _ ≤ bolzaSpatialLip L_f L_L L_g t₀ T * ‖p₁.1 - p₂.1‖ +
          bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * |p₁.2 - p₂.2| :=
        abs_bolzaValue_sub_le hreg hA hlam hp₁.2 hp₂.2 p₁.1 p₂.1
    _ ≤ bolzaSpatialLip L_f L_L L_g t₀ T * dist p₁ p₂ +
          bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T * dist p₁ p₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hx_le hKx) (mul_le_mul_of_nonneg_left ht_le hKt)
    _ = (bolzaSpatialLip L_f L_L L_g t₀ T +
          bolzaTemporalLip M_f M_L M_g L_f L_L L_g lam t₀ T) * dist p₁ p₂ := by ring

/-- Joint continuity of `Function.uncurry (bolzaValue f L g A lam T)` on `univ ×ˢ Icc t₀ T`. -/
theorem continuousOn_uncurry_bolzaValue
    (hreg : IsBolzaRegularOn f L g A t₀ T M_f M_L M_g L_f L_L L_g)
    (hA : A.Nonempty) (hlam : 0 ≤ lam) (ht₀ : t₀ ≤ T) :
    ContinuousOn (Function.uncurry (bolzaValue f L g A lam T)) (univ ×ˢ Icc t₀ T) :=
  (lipschitzOnWith_uncurry_bolzaValue hreg hA hlam ht₀).continuousOn

end ValueLipschitz

end OptimalControl
