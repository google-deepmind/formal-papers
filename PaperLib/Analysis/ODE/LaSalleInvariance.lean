module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.DomainStability
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Analysis.ODE.PoincareBendixson.LimitSet

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Autonomous ODE Trajectories, Invariant Sets, and LaSalle's Invariance Principle

Reusable dynamical systems foundation for autonomous ordinary differential equations
$\dot{x} = f(x)$ on real normed spaces, built on `ODE.DomainStability`
(`ODE.largestInvariantSubset`, `ODE.IsDomainInvariant`, `ODE.lasalle_invariance_of_continuousOn`),
`ODE.IsGlobalForwardODESol`, `PaperLib.ODE.IsTwoSidedODESol`, `ODE.IsForwardInvariant`,
`ODE.lieDeriv`, `ODE.omegaLimitSet`, and `PaperLib.ODE.exists_isTwoSidedODESol_omegaLimitSet`:

1. **Autonomous ODE trajectories and invariant sets**:
   `ODE.IsTrajectoryOn`, `ODE.IsGlobalForwardTrajectory`, `ODE.IsTwoSidedTrajectory`,
   equivalence bridges to `ODE.IsGlobalForwardODESol` and `PaperLib.ODE.IsTwoSidedODESol`,
   `ODE.isForwardInvariant_iff_forall_trajectory`, `ODE.IsInvariant`,
   `ODE.isInvariant_iff_isDomainInvariant`, `ODE.isInvariant_largestInvariantSubset`,
   `ODE.subset_largestInvariantSubset_of_isInvariant`, and `ODE.largestInvariantSubset_eq_iUnion`.
2. **Lie derivatives along trajectories and Lyapunov predicates**:
   `ODE.hasDerivAt_comp_trajectory`, `ODE.lieDeriv_linear`,
   `ODE.IsLyapunovFunctionOn`, and `ODE.IsStrictLyapunovFunctionOn`.
3. **LaSalle's invariance principle and periodic-orbit exclusion**:
   `ODE.mem_omegaLimitSet_iff_exists_strictMono_seq`, `ODE.lasalle_invariance_principle`,
   `ODE.not_nonconst_periodic_of_strictLyapunov`, and the concrete planar damped witness
   `ODE.lasalleInvariance_witnesses`.

## Main declarations

* `ODE.IsTrajectoryOn`, `ODE.IsTrajectoryOn.continuousOn`,
  `ODE.IsTrajectoryOn.hasDerivAt_of_mem_interior`
* `ODE.IsGlobalForwardTrajectory`, `ODE.IsGlobalForwardTrajectory.hasDerivAt`,
  `ODE.isGlobalForwardTrajectory_iff_isGlobalForwardODESol`
* `ODE.IsTwoSidedTrajectory`, `ODE.IsTwoSidedTrajectory.continuous`,
  `ODE.IsTwoSidedTrajectory.isGlobalForwardTrajectory`,
  `ODE.isTwoSidedTrajectory_iff_isTwoSidedODESol`
* `ODE.isForwardInvariant_iff_forall_trajectory`, `ODE.IsInvariant`,
  `ODE.isInvariant_iff_isDomainInvariant`, `ODE.isInvariant_largestInvariantSubset`,
  `ODE.subset_largestInvariantSubset_of_isInvariant`, `ODE.largestInvariantSubset_eq_iUnion`
* `ODE.hasDerivAt_comp_trajectory`, `ODE.lieDeriv_linear`, `ODE.IsLyapunovFunctionOn`,
  `ODE.IsLyapunovFunctionOn.of_contDiff`, `ODE.IsStrictLyapunovFunctionOn`
* `ODE.mem_omegaLimitSet_iff_exists_strictMono_seq`, `ODE.lasalle_invariance_principle`,
  `ODE.not_nonconst_periodic_of_strictLyapunov`, `ODE.lasalleInvariance_witnesses`

## References

* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace ODE

/-! ## 1. Autonomous ODE Trajectories and Invariant Sets -/

section TrajectoriesAndInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a trajectory of $\dot{x} = f(x)$ on `I : Set ℝ` if
`HasDerivWithinAt x (f (x t)) I t` holds for every `t ∈ I`. -/
@[expose] def IsTrajectoryOn (f : E → E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt x (f (x t)) I t

/-- Definitional unfolding of `ODE.IsTrajectoryOn`. -/
theorem isTrajectoryOn_def (f : E → E) (I : Set ℝ) (x : ℝ → E) :
    IsTrajectoryOn f I x = (∀ t ∈ I, HasDerivWithinAt x (f (x t)) I t) := rfl

/-- Membership equivalence for `ODE.IsTrajectoryOn`. -/
@[simp, grind =]
theorem isTrajectoryOn_iff {f : E → E} {I : Set ℝ} {x : ℝ → E} :
    IsTrajectoryOn f I x ↔ ∀ t ∈ I, HasDerivWithinAt x (f (x t)) I t := Iff.rfl

/-- Every trajectory on `I` is continuous on `I`. -/
theorem IsTrajectoryOn.continuousOn {f : E → E} {I : Set ℝ} {x : ℝ → E}
    (hx : IsTrajectoryOn f I x) : ContinuousOn x I :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- At any interior point of `I`, a trajectory on `I` is Fréchet differentiable with derivative
`f (x t)`. -/
theorem IsTrajectoryOn.hasDerivAt_of_mem_interior {f : E → E} {I : Set ℝ} {x : ℝ → E}
    (hx : IsTrajectoryOn f I x) {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt x (f (x t)) t :=
  (hx t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

/-- A global forward trajectory of $\dot{x} = f(x)$ on `[0, ∞)` starting at `x₀`. -/
@[expose] def IsGlobalForwardTrajectory (f : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ IsTrajectoryOn f (Ici 0) x

/-- Definitional unfolding of `ODE.IsGlobalForwardTrajectory`. -/
theorem isGlobalForwardTrajectory_def (f : E → E) (x₀ : E) (x : ℝ → E) :
    IsGlobalForwardTrajectory f x₀ x = (x 0 = x₀ ∧ IsTrajectoryOn f (Ici 0) x) := rfl

/-- Membership equivalence for `ODE.IsGlobalForwardTrajectory`. -/
@[simp, grind =]
theorem isGlobalForwardTrajectory_iff {f : E → E} {x₀ : E} {x : ℝ → E} :
    IsGlobalForwardTrajectory f x₀ x ↔
      x 0 = x₀ ∧ ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t)) (Ici 0) t := Iff.rfl

/-- At every strictly positive time `0 < t`, a global forward trajectory satisfies
`HasDerivAt x (f (x t)) t`. -/
theorem IsGlobalForwardTrajectory.hasDerivAt {f : E → E} {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalForwardTrajectory f x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (f (x t)) t :=
  hx.2.hasDerivAt_of_mem_interior (by rw [interior_Ici]; exact ht)

/-- `ODE.IsGlobalForwardTrajectory f x₀ x` is equivalent to
`ODE.IsGlobalForwardODESol f Set.univ x₀ x`. -/
theorem isGlobalForwardTrajectory_iff_isGlobalForwardODESol {f : E → E} {x₀ : E} {x : ℝ → E} :
    IsGlobalForwardTrajectory f x₀ x ↔ IsGlobalForwardODESol f Set.univ x₀ x :=
  ⟨fun hx ↦ ⟨hx.1, fun _ _ ↦ mem_univ _, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩

/-- A two-sided trajectory of $\dot{x} = f(x)$ defined on all of `ℝ`. -/
@[expose] def IsTwoSidedTrajectory (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t)) t

/-- Definitional unfolding of `ODE.IsTwoSidedTrajectory`. -/
theorem isTwoSidedTrajectory_def (f : E → E) (x : ℝ → E) :
    IsTwoSidedTrajectory f x = (∀ t : ℝ, HasDerivAt x (f (x t)) t) := rfl

/-- Membership equivalence for `ODE.IsTwoSidedTrajectory`. -/
@[simp, grind =]
theorem isTwoSidedTrajectory_iff {f : E → E} {x : ℝ → E} :
    IsTwoSidedTrajectory f x ↔ ∀ t : ℝ, HasDerivAt x (f (x t)) t := Iff.rfl

/-- Every two-sided trajectory is continuous on `ℝ`. -/
theorem IsTwoSidedTrajectory.continuous {f : E → E} {x : ℝ → E}
    (hx : IsTwoSidedTrajectory f x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt

/-- Restricting a two-sided trajectory to `[0, ∞)` yields a global forward trajectory starting
at `x 0`. -/
theorem IsTwoSidedTrajectory.isGlobalForwardTrajectory {f : E → E} {x : ℝ → E}
    (hx : IsTwoSidedTrajectory f x) : IsGlobalForwardTrajectory f (x 0) x :=
  ⟨rfl, fun t _ ↦ (hx t).hasDerivWithinAt⟩

/-- `ODE.IsTwoSidedTrajectory f x` is equivalent to
`PaperLib.ODE.IsTwoSidedODESol f Set.univ (x 0) x`. -/
theorem isTwoSidedTrajectory_iff_isTwoSidedODESol {f : E → E} {x : ℝ → E} :
    IsTwoSidedTrajectory f x ↔ PaperLib.ODE.IsTwoSidedODESol f Set.univ (x 0) x :=
  ⟨fun hx ↦ ⟨rfl, fun _ ↦ mem_univ _, hx⟩, fun hx ↦ hx.2.2⟩

/-- Characterization of `ODE.IsForwardInvariant f T` in terms of forward trajectories on
`[0, ∞)`. -/
theorem isForwardInvariant_iff_forall_trajectory {f : E → E} {T : Set E} :
    IsForwardInvariant f T ↔
      ∀ x : ℝ → E, IsTrajectoryOn f (Ici 0) x → x 0 ∈ T → ∀ t ≥ 0, x t ∈ T :=
  ⟨fun h x hx hx0 t ht ↦ h (x 0) hx0 x ⟨rfl, fun _ _ ↦ mem_univ _, hx⟩ t ht,
    fun h _ hx0 x hx t ht ↦ h x hx.2.2 (hx.1.symm ▸ hx0) t ht⟩

/-- A set `T : Set E` is two-sided invariant for $\dot{x} = f(x)$ if every point `y ∈ T` lies
on a two-sided trajectory `x : ℝ → E` with `x 0 = y` and `x t ∈ T` for all `t ∈ ℝ`. -/
@[expose] def IsInvariant (f : E → E) (T : Set E) : Prop :=
  ∀ y ∈ T, ∃ x : ℝ → E, IsTwoSidedTrajectory f x ∧ x 0 = y ∧ ∀ t : ℝ, x t ∈ T

/-- Definitional unfolding of `ODE.IsInvariant`. -/
theorem isInvariant_def (f : E → E) (T : Set E) :
    IsInvariant f T =
      (∀ y ∈ T, ∃ x : ℝ → E, IsTwoSidedTrajectory f x ∧ x 0 = y ∧ ∀ t : ℝ, x t ∈ T) := rfl

/-- Membership equivalence for `ODE.IsInvariant`. -/
@[simp, grind =]
theorem isInvariant_iff {f : E → E} {T : Set E} :
    IsInvariant f T ↔
      ∀ y ∈ T, ∃ x : ℝ → E, (∀ t : ℝ, HasDerivAt x (f (x t)) t) ∧ x 0 = y ∧ ∀ t : ℝ, x t ∈ T :=
  Iff.rfl

/-- Two-sided invariance `ODE.IsInvariant f T` is equivalent to domain invariance
`ODE.IsDomainInvariant f Set.univ T` on the whole space. -/
theorem isInvariant_iff_isDomainInvariant {f : E → E} {T : Set E} :
    IsInvariant f T ↔ IsDomainInvariant f Set.univ T := by
  rw [isInvariant_iff, isDomainInvariant_iff]
  exact ⟨fun h ↦ ⟨subset_univ T, fun y hy ↦ by
    obtain ⟨x, hx_traj, hx0, hxT⟩ := h y hy
    exact ⟨x, hx0, fun t ↦ ⟨hxT t, hx_traj t⟩⟩⟩,
   fun h y hy ↦ by
    obtain ⟨δ, hδ0, hδ⟩ := h.2 y hy
    exact ⟨δ, fun t ↦ (hδ t).2, hδ0, fun t ↦ (hδ t).1⟩⟩

/-- `ODE.largestInvariantSubset f Φ` is itself invariant under `f`. -/
theorem isInvariant_largestInvariantSubset (f : E → E) (Φ : Set E) :
    IsInvariant f (largestInvariantSubset f Φ) :=
  isInvariant_iff_isDomainInvariant.mpr (isDomainInvariant_largestInvariantSubset (subset_univ Φ))

/-- Any invariant subset `S ⊆ Φ` is contained in `ODE.largestInvariantSubset f Φ`. -/
theorem subset_largestInvariantSubset_of_isInvariant {f : E → E} {Φ S : Set E}
    (hS_sub : S ⊆ Φ) (hS_inv : IsInvariant f S) :
    S ⊆ largestInvariantSubset f Φ :=
  subset_largestInvariantSubset_of_isDomainInvariant hS_sub
    (isInvariant_iff_isDomainInvariant.mp hS_inv)

/-- Characterization of `ODE.largestInvariantSubset f Φ` as the union of all two-sided
invariant subsets of `Φ`. -/
theorem largestInvariantSubset_eq_iUnion (f : E → E) (Φ : Set E) :
    largestInvariantSubset f Φ = ⋃ (S : Set E) (_ : S ⊆ Φ ∧ IsInvariant f S), S := by
  ext z
  simp only [mem_largestInvariantSubset_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hzΦ, x, hx0, hx⟩
    exact ⟨largestInvariantSubset f Φ,
      ⟨largestInvariantSubset_subset f Φ, isInvariant_largestInvariantSubset f Φ⟩,
      hzΦ, x, hx0, hx⟩
  · rintro ⟨S, ⟨hS_sub, hS_inv⟩, hzS⟩
    exact subset_largestInvariantSubset_of_isInvariant hS_sub hS_inv hzS

end TrajectoriesAndInvariance

/-! ## 2. Lie Derivatives Along Trajectories and Lyapunov Functions -/

section LyapunovFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a differentiable curve `x` with `HasDerivAt x (f (x t)) t`, the derivative of
`s ↦ V (x s)` at `t` equals `ODE.lieDeriv f V (x t)`. -/
theorem hasDerivAt_comp_trajectory {V : E → ℝ} {f : E → E} {x : ℝ → E} {t : ℝ}
    (hV : DifferentiableAt ℝ V (x t)) (hx : HasDerivAt x (f (x t)) t) :
    HasDerivAt (fun s ↦ V (x s)) (lieDeriv f V (x t)) t := by
  rw [lieDeriv_def]
  exact hV.hasFDerivAt.comp_hasDerivAt t hx

/-- For a linear functional `z ↦ ∑ i, w i * z i` on `σ → ℝ`, the Lie derivative along `f` at `x`
is `∑ i, w i * f x i`. -/
theorem lieDeriv_linear {σ : Type*} [Fintype σ] (w : σ → ℝ)
    (f : (σ → ℝ) → (σ → ℝ)) (x : σ → ℝ) :
    lieDeriv f (fun z : σ → ℝ ↦ ∑ i : σ, w i * z i) x = ∑ i : σ, w i * f x i := by
  let L : (σ → ℝ) →L[ℝ] ℝ :=
    ∑ i : σ, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i
  have hV : (fun z : σ → ℝ ↦ ∑ i : σ, w i * z i) = L := by
    ext z
    simp [L, smul_eq_mul]
  rw [lieDeriv_def, hV, ContinuousLinearMap.fderiv]
  simp [L, smul_eq_mul]

/-- A function `V : E → ℝ` is a **Lyapunov function** for $\dot{x} = f(x)$ on `D : Set E` if `V` is
`C¹` on an open neighborhood of `D`, non-constant on `D`, and satisfies `ODE.lieDeriv f V x ≤ 0`
for every `x ∈ D`. -/
@[expose] def IsLyapunovFunctionOn (f : E → E) (D : Set E) (V : E → ℝ) : Prop :=
  (∃ U : Set E, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 1 V U) ∧
    (¬ ∃ c : ℝ, ∀ x ∈ D, V x = c) ∧
    ∀ x ∈ D, lieDeriv f V x ≤ 0

/-- Definitional unfolding of `ODE.IsLyapunovFunctionOn`. -/
theorem isLyapunovFunctionOn_def (f : E → E) (D : Set E) (V : E → ℝ) :
    IsLyapunovFunctionOn f D V =
      ((∃ U : Set E, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 1 V U) ∧
        (¬ ∃ c : ℝ, ∀ x ∈ D, V x = c) ∧
        ∀ x ∈ D, lieDeriv f V x ≤ 0) := rfl

/-- Membership equivalence for `ODE.IsLyapunovFunctionOn`. -/
@[simp, grind =]
theorem isLyapunovFunctionOn_iff {f : E → E} {D : Set E} {V : E → ℝ} :
    IsLyapunovFunctionOn f D V ↔
      (∃ U : Set E, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 1 V U) ∧
        (¬ ∃ c : ℝ, ∀ x ∈ D, V x = c) ∧
        ∀ x ∈ D, lieDeriv f V x ≤ 0 := Iff.rfl

/-- Constructor for `ODE.IsLyapunovFunctionOn` from a globally `C¹` function `V : E → ℝ`. -/
theorem IsLyapunovFunctionOn.of_contDiff {f : E → E} {D : Set E} {V : E → ℝ}
    (hV : ContDiff ℝ 1 V) (hnonconst : ¬ ∃ c : ℝ, ∀ x ∈ D, V x = c)
    (hnonpos : ∀ x ∈ D, lieDeriv f V x ≤ 0) :
    IsLyapunovFunctionOn f D V :=
  ⟨⟨Set.univ, isOpen_univ, subset_univ D, hV.contDiffOn⟩, hnonconst, hnonpos⟩

/-- A Lyapunov function `V` on `D` is a **strict Lyapunov function** on `D` if
`ODE.lieDeriv f V x = 0 ↔ f x = 0` for all `x ∈ D`. -/
@[expose] def IsStrictLyapunovFunctionOn (f : E → E) (D : Set E) (V : E → ℝ) : Prop :=
  IsLyapunovFunctionOn f D V ∧ ∀ x ∈ D, (lieDeriv f V x = 0 ↔ f x = 0)

/-- Definitional unfolding of `ODE.IsStrictLyapunovFunctionOn`. -/
theorem isStrictLyapunovFunctionOn_def (f : E → E) (D : Set E) (V : E → ℝ) :
    IsStrictLyapunovFunctionOn f D V =
      (IsLyapunovFunctionOn f D V ∧ ∀ x ∈ D, (lieDeriv f V x = 0 ↔ f x = 0)) := rfl

/-- Membership equivalence for `ODE.IsStrictLyapunovFunctionOn`. -/
@[simp, grind =]
theorem isStrictLyapunovFunctionOn_iff {f : E → E} {D : Set E} {V : E → ℝ} :
    IsStrictLyapunovFunctionOn f D V ↔
      ((∃ U : Set E, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 1 V U) ∧
        (¬ ∃ c : ℝ, ∀ x ∈ D, V x = c) ∧
        ∀ x ∈ D, lieDeriv f V x ≤ 0) ∧
      ∀ x ∈ D, (lieDeriv f V x = 0 ↔ f x = 0) := Iff.rfl

end LyapunovFunctions

/-! ## 3. LaSalle's Invariance Principle and Non-Existence of Periodic Orbits -/

section LaSalle

/-- In a first-countable topological space, `z ∈ ODE.omegaLimitSet γ` if and only if there exists
a strictly increasing sequence of times `t : ℕ → ℝ` tending to `+∞` with `γ (t k) → z`. -/
theorem mem_omegaLimitSet_iff_exists_strictMono_seq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {γ : ℝ → X} {z : X} :
    z ∈ omegaLimitSet γ ↔
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto (γ ∘ t) atTop (𝓝 z) := by
  refine ⟨fun hz ↦ ?_, fun ⟨t, _, ht, hlim⟩ ↦ mem_omegaLimitSet_iff_exists_seq.mpr ⟨t, ht, hlim⟩⟩
  obtain ⟨s, hs_top, hs_lim⟩ := mem_omegaLimitSet_iff_exists_seq.mp hz
  have hex : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ s n < s m := fun n ↦ by
    obtain ⟨a, ha⟩ := eventually_atTop.mp
      ((hs_top.eventually (eventually_gt_atTop (s n))).and (eventually_gt_atTop n))
    exact ⟨a, (ha a le_rfl).2, (ha a le_rfl).1⟩
  choose step hstep_gt hstep_lt using hex
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ step prev)
  have hφ_succ : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦ hstep_gt (φ k)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  have ht_mono : StrictMono (s ∘ φ) :=
    strictMono_nat_of_lt_succ fun k ↦ hstep_lt (φ k)
  exact ⟨s ∘ φ, ht_mono, hs_top.comp hφ_mono.tendsto_atTop, hs_lim.comp hφ_mono.tendsto_atTop⟩

private lemma differentiableAt_of_contDiffOn_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → ℝ} {Θ : Set E}
    (hV_cd : ∃ U : Set E, IsOpen U ∧ Θ ⊆ U ∧ ContDiffOn ℝ 1 V U) {z : E} (hz : z ∈ Θ) :
    DifferentiableAt ℝ V z := by
  obtain ⟨U, hU_open, hΘU, hV_U⟩ := hV_cd
  exact (hV_U.differentiableOn one_ne_zero z (hΘU hz)).differentiableAt
    (hU_open.mem_nhds (hΘU hz))

/-- **LaSalle's Invariance Principle**: Let `Θ` be a compact forward-invariant subset of a real
normed space `E` for $\dot{x} = f(x)$ (`f` continuous on `Θ`), and let `V : E → ℝ` be `C¹` on an
open neighborhood of `Θ` with `ODE.lieDeriv f V z ≤ 0` for all `z ∈ Θ`. Then for every global
forward trajectory `x` starting at `x₀ ∈ Θ`, `ODE.omegaLimitSet x` is contained in the largest
invariant subset of `{z ∈ Θ | ODE.lieDeriv f V z = 0}`. -/
theorem lasalle_invariance_principle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Θ : Set E} (hΘ_comp : IsCompact Θ)
    (hΘ_inv : IsForwardInvariant f Θ) (hf_cont : ContinuousOn f Θ)
    {V : E → ℝ} (hV_cd : ∃ U : Set E, IsOpen U ∧ Θ ⊆ U ∧ ContDiffOn ℝ 1 V U)
    (hV_nonpos : ∀ z ∈ Θ, lieDeriv f V z ≤ 0)
    {x₀ : E} (hx₀ : x₀ ∈ Θ) {x : ℝ → E} (hx : IsGlobalForwardTrajectory f x₀ x) :
    omegaLimitSet x ⊆ largestInvariantSubset f {z ∈ Θ | lieDeriv f V z = 0} := by
  obtain ⟨U, hU_open, hΘU, hV_U⟩ := hV_cd
  have hxΘ : ∀ t ≥ 0, x t ∈ Θ :=
    (isForwardInvariant_iff_forall_trajectory.mp hΘ_inv) x hx.2 (hx.1.symm ▸ hx₀)
  have hV_deriv : ∀ z ∈ U, HasFDerivAt V (fderiv ℝ V z) z := fun z hz ↦
    ((hV_U.differentiableOn one_ne_zero z hz).differentiableAt
      (hU_open.mem_nhds hz)).hasFDerivAt
  simpa only [lieDeriv_def] using
    (lasalle_invariance_of_continuousOn hΘ_comp hΘU hf_cont hV_deriv
      (fun z hz ↦ by simpa only [lieDeriv_def] using hV_nonpos z hz)
      (fun t ht ↦ ⟨hxΘ t ht, hx.2 t ht⟩)).1

/-- **Non-existence of non-constant periodic orbits under a strict Lyapunov function**: if `V` is
a strict Lyapunov function for $\dot{x} = f(x)$ on `D`, `x` is a two-sided trajectory remaining in
`D`, and `x` is `T`-periodic with `0 < T`, then `x` is constant (`∀ t, x t = x 0`). -/
theorem not_nonconst_periodic_of_strictLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {D : Set E} {V : E → ℝ}
    (hV : IsStrictLyapunovFunctionOn f D V)
    {x : ℝ → E} (hx : IsTwoSidedTrajectory f x) (hxD : ∀ t : ℝ, x t ∈ D)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic x T) :
    ∀ t : ℝ, x t = x 0 := by
  have hV_diff : ∀ z ∈ D, DifferentiableAt ℝ V z :=
    fun z hz ↦ differentiableAt_of_contDiffOn_open hV.1.1 hz
  have hV_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ V (x s)) (lieDeriv f V (x t)) t := fun t ↦
    hasDerivAt_comp_trajectory (hV_diff (x t) (hxD t)) (hx t)
  have hV_anti : Antitone (fun t ↦ V (x t)) :=
    antitone_of_hasDerivAt_nonpos hV_deriv fun t ↦ hV.1.2.2 (x t) (hxD t)
  have hV_const : ∀ t : ℝ, V (x t) = V (x 0) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (|t| / T)
    have hmul : |t| ≤ (n : ℝ) * T := (div_le_iff₀ hT).mp hn
    have hlow : -((n : ℝ) * T) ≤ t := neg_le_of_abs_le hmul
    have hhigh : t ≤ (n : ℝ) * T := le_of_abs_le hmul
    have hper_neg : x (-((n : ℝ) * T)) = x 0 := by
      rw [← hper.nat_mul n (-((n : ℝ) * T)), neg_add_cancel]
    have hper_pos : x ((n : ℝ) * T) = x 0 := by
      rw [← hper.nat_mul n 0, zero_add]
    have hle1 : V (x ((n : ℝ) * T)) ≤ V (x t) := hV_anti hhigh
    have hle2 : V (x t) ≤ V (x (-((n : ℝ) * T))) := hV_anti hlow
    rw [hper_pos] at hle1
    rw [hper_neg] at hle2
    exact le_antisymm hle2 hle1
  have hf_zero : ∀ t : ℝ, f (x t) = 0 := by
    intro t
    have hd0 : HasDerivAt (fun s ↦ V (x s)) 0 t :=
      (hasDerivAt_const t (V (x 0))).congr_of_eventuallyEq (Eventually.of_forall hV_const)
    have hlie0 : lieDeriv f V (x t) = 0 := (hV_deriv t).unique hd0
    exact (hV.2 (x t) (hxD t)).mp hlie0
  have hx_deriv0 : ∀ t : ℝ, HasDerivAt x 0 t := fun t ↦ by
    simpa only [hf_zero t] using hx t
  intro t
  have hnorm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hx_deriv0 s).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le)
    (mem_univ 0) (mem_univ t)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

end LaSalle

/-! ## 4. Concrete Planar Witness -/

section Witnesses

/-- Active witness for `ODE.lasalle_invariance_principle` and
`ODE.not_nonconst_periodic_of_strictLyapunov`: on `Θ = Metric.closedBall (0 : ℝ × ℝ) 1`, the
damped linear vector field `f(x, y) = (-x, -y)` admits the strict Lyapunov function
`V(x, y) = x^2 + y^2` with `ODE.lieDeriv f V (x, y) = -2(x^2 + y^2)`, largest invariant subset
`{(0, 0)}` inside `{z ∈ Θ | ODE.lieDeriv f V z = 0}`, global forward trajectory
`x(t) = (e^{-t}, 0)` satisfying `ODE.omegaLimitSet x ⊆ {(0, 0)}`, and no non-constant periodic
orbits in `Θ`. -/
theorem lasalleInvariance_witnesses :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, -p.2)
    let Θ : Set (ℝ × ℝ) := Metric.closedBall 0 1
    let V : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    let x : ℝ → ℝ × ℝ := fun t ↦ (Real.exp (-t), 0)
    IsStrictLyapunovFunctionOn f Θ V ∧
      IsForwardInvariant f Θ ∧
      IsGlobalForwardTrajectory f (1, 0) x ∧
      largestInvariantSubset f {z ∈ Θ | lieDeriv f V z = 0} = {(0, 0)} ∧
      omegaLimitSet x ⊆ largestInvariantSubset f {z ∈ Θ | lieDeriv f V z = 0} ∧
      ∀ (y : ℝ → ℝ × ℝ) (T : ℝ),
        IsTwoSidedTrajectory f y → (∀ t : ℝ, y t ∈ Θ) → 0 < T → Function.Periodic y T →
        ∀ t : ℝ, y t = y 0 := by
  intro f Θ V x
  have hV_cd : ContDiff ℝ 1 V := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2) := (contDiff_fst.pow 2)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ 2) := (contDiff_snd.pow 2)
    exact h1.add h2
  have hlie : ∀ p : ℝ × ℝ, lieDeriv f V p = -2 * (p.1 ^ 2 + p.2 ^ 2) := by
    intro p
    let L : (ℝ × ℝ) →L[ℝ] ℝ :=
      (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
    have hd2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2
    have hdV : HasFDerivAt V L p := hd1.add hd2
    rw [lieDeriv_def, hdV.fderiv]
    simp only [L, f, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hV_strict : IsStrictLyapunovFunctionOn f Θ V := by
    refine ⟨IsLyapunovFunctionOn.of_contDiff hV_cd ?_ ?_, ?_⟩
    · rintro ⟨c, hc⟩
      have h0 : V (0, 0) = c := hc (0, 0) (Metric.mem_closedBall_self zero_le_one)
      have h1 : V (1, 0) = c := hc (1, 0) (by simp [Θ, Metric.mem_closedBall])
      simp only [V] at h0 h1
      linarith
    · intro p _
      rw [hlie p]
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    · intro p _
      rw [hlie p]
      constructor
      · intro h0
        have hp1 : p.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
        have hp2 : p.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
        ext <;> simp [f, hp1, hp2]
      · intro hf0
        have hp1 : p.1 = 0 := by
          have := congrArg Prod.fst hf0
          simpa [f] using this
        have hp2 : p.2 = 0 := by
          have := congrArg Prod.snd hf0
          simpa [f] using this
        simp [hp1, hp2]
  have hΘ_inv : IsForwardInvariant f Θ := by
    rw [isForwardInvariant_iff_forall_trajectory]
    intro y hy hy0 t ht
    have hcoord : ∀ (g : ℝ → ℝ), ContinuousOn g (Ici 0) →
        (∀ s ∈ Ioo 0 t, HasDerivAt g (-g s) s) → g t = Real.exp (-t) * g 0 := by
      intro g hg_cont hg_deriv
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      let h : ℝ → ℝ := fun s ↦ Real.exp s * g s
      have hh_cont : ContinuousOn h (Icc 0 t) :=
        Real.continuous_exp.continuousOn.mul (hg_cont.mono fun _ hs ↦ hs.1)
      have hh_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt h 0 (interior (Icc 0 t)) s := by
        intro s hs
        rw [interior_Icc] at hs
        have hd : HasDerivAt h (Real.exp s * g s + Real.exp s * (-g s)) s :=
          (Real.hasDerivAt_exp s).mul (hg_deriv s hs)
        have hd0 : HasDerivAt h 0 s := by
          convert hd using 1
          ring
        exact hd0.hasDerivWithinAt
      have hmono : MonotoneOn h (Icc 0 t) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hh_cont hh_deriv (fun _ _ ↦ le_rfl)
      have hanti : AntitoneOn h (Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hh_cont hh_deriv (fun _ _ ↦ le_rfl)
      have heq : h t = h 0 :=
        le_antisymm (hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
          (hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
      simp only [h, Real.exp_zero, one_mul] at heq
      calc g t = Real.exp (-t) * (Real.exp t * g t) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-t) * g 0 := by rw [heq]
    have hy1 : (y t).1 = Real.exp (-t) * (y 0).1 := by
      refine hcoord (fun s ↦ (y s).1) (continuous_fst.comp_continuousOn hy.continuousOn) ?_
      intro s hs
      have hd := hy.hasDerivAt_of_mem_interior (by rw [interior_Ici]; exact hs.1)
      simpa [f, Function.comp_def] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := y s)).comp_hasDerivAt s hd
    have hy2 : (y t).2 = Real.exp (-t) * (y 0).2 := by
      refine hcoord (fun s ↦ (y s).2) (continuous_snd.comp_continuousOn hy.continuousOn) ?_
      intro s hs
      have hd := hy.hasDerivAt_of_mem_interior (by rw [interior_Ici]; exact hs.1)
      simpa [f, Function.comp_def] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := y s)).comp_hasDerivAt s hd
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h0_norm : max |(y 0).1| |(y 0).2| ≤ 1 := by
      simpa [Θ, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hy0
    simp only [Θ, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    rw [hy1, hy2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact max_le
      ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h0_norm)
        (Real.exp_pos (-t)).le).trans (by linarith))
      ((mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h0_norm)
        (Real.exp_pos (-t)).le).trans (by linarith))
  have hx_traj : IsGlobalForwardTrajectory f (1, 0) x := by
    refine ⟨by simp [x], fun t _ ↦ ?_⟩
    have hd1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id' t).neg.exp)
    have hd : HasDerivAt x (f (x t)) t := by
      simpa [f, x] using hd1.prodMk (hasDerivAt_const t (0 : ℝ))
    exact hd.hasDerivWithinAt
  have hsub_zero : {z ∈ Θ | lieDeriv f V z = 0} = {(0, 0)} := by
    ext p
    simp only [mem_ofPred_eq, mem_singleton_iff, hlie p]
    constructor
    · rintro ⟨_, h0⟩
      have hp1 : p.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      have hp2 : p.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      ext <;> simp [hp1, hp2]
    · rintro rfl
      exact ⟨Metric.mem_closedBall_self zero_le_one, by norm_num⟩
  have hinv_zero : IsInvariant f {(0, 0)} := by
    rintro y rfl
    refine ⟨fun _ ↦ (0, 0), fun t ↦ ?_, rfl, fun _ ↦ mem_singleton _⟩
    have hz : f (0, 0) = 0 := by simp [f]
    rw [hz]
    exact hasDerivAt_const t ((0 : ℝ), (0 : ℝ))
  have hlargest : largestInvariantSubset f {z ∈ Θ | lieDeriv f V z = 0} = {(0, 0)} := by
    rw [hsub_zero]
    exact subset_antisymm (largestInvariantSubset_subset f {(0, 0)})
      (subset_largestInvariantSubset_of_isInvariant Subset.rfl hinv_zero)
  have hlasalle : omegaLimitSet x ⊆ largestInvariantSubset f {z ∈ Θ | lieDeriv f V z = 0} :=
    lasalle_invariance_principle (isCompact_closedBall 0 1) hΘ_inv
      (by fun_prop : Continuous f).continuousOn hV_strict.1.1 hV_strict.1.2.2
      (by simp [Metric.mem_closedBall]) hx_traj
  exact ⟨hV_strict, hΘ_inv, hx_traj, hlargest, hlasalle,
    fun y T hy hyΘ hT hper ↦ not_nonconst_periodic_of_strictLyapunov hV_strict hy hyΘ hT hper⟩

end Witnesses

end ODE
