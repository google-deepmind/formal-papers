module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Lyapunov

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hybrid Stability, Proper Indicators, Relaxed Class $\mathcal{KL}$, and Lyapunov UGpAS

Asymptotic stability and Lyapunov theory for hybrid inclusions:

1. **Relaxed class $\mathcal{KL}$ functions (`Dynamics.IsRelaxedClassKL`)**:
   nonnegative $\beta : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ that
   is nondecreasing in its first argument with $\lim_{r \to 0^+} \beta(r, s) = 0$ and nonincreasing
   in its second argument with $\lim_{s \to \infty} \beta(r, s) = 0$. Includes
   `ODE.IsClassKL.isRelaxedClassKL`, closure laws, and the strict separation witness
   `Dynamics.exists_isRelaxedClassKL_not_isClassKL`.
2. **Proper indicators (`Dynamics.IsProperIndicatorOn`)**: continuous nonnegative functions $\omega$
   on $B$ vanishing precisely on $A \cap B$ with compact sublevel sets $\{x \in B \mid \omega(x)
   \le c\}$, sublevel metric separation bounds, convergence transfer, and proper-space validation
   `Dynamics.isProperIndicatorOn_infDist_univ` for `Metric.infDist · A`.
3. **Hybrid stability predicates, class-$\mathcal{KL}$ characterization, and basin of
   pre-attraction**: `Dynamics.HybridInclusion.IsUniformlyGloballyStable`,
   `Dynamics.HybridInclusion.IsUniformlyGloballyPreAttractive`,
   `Dynamics.HybridInclusion.IsUGpAS`, `Dynamics.HybridInclusion.IsKLStableOn`, the equivalence
   `Dynamics.HybridInclusion.isUGpAS_iff_isKLStableOn_univ`, and the basin of pre-attraction
   `Dynamics.HybridInclusion.basinOfPreAttraction` with forward invariance for deterministic
   systems and global equality `basinOfPreAttraction_eq_univ_of_isUGpAS`.
4. **Hybrid Lyapunov UGpAS theorems**:
   - Strict flow-and-jump Lyapunov UGpAS (`Dynamics.HybridInclusion.isUGpAS_of_lyapunov`).
   - Nonincreasing-with-window-decay Lyapunov UGpAS
     (`Dynamics.HybridInclusion.isUGpAS_of_nonincreasing_window_lyapunov`,
     `Dynamics.HybridInclusion.isUGpAS_of_fderiv_nonpos_window_lyapunov`), covering sampled-data and
     timer-resetting hybrid systems without strict flow or jump decay at every instant.
5. **Non-vacuity, non-tautology, and separation witnesses**: `[Nontrivial]` witnesses on
   $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$ for every new predicate.

## Main declarations

- `Dynamics.IsRelaxedClassKL`, `ODE.IsClassKL.isRelaxedClassKL`,
  `Dynamics.exists_isRelaxedClassKL_not_isClassKL`.
- `Dynamics.IsProperIndicatorOn`, `Dynamics.IsProperIndicatorOn.exists_pos_le_of_le_infDist`,
  `Dynamics.IsProperIndicatorOn.tendsto_infDist_zero_of_tendsto_zero`,
  `Dynamics.isProperIndicatorOn_infDist_univ`.
- `Dynamics.HybridInclusion.IsUniformlyGloballyStable`,
  `Dynamics.HybridInclusion.IsUniformlyGloballyPreAttractive`, `Dynamics.HybridInclusion.IsUGpAS`,
  `Dynamics.HybridInclusion.IsKLStableOn`, `Dynamics.HybridInclusion.isUGpAS_iff_isKLStableOn_univ`,
  `Dynamics.HybridInclusion.basinOfPreAttraction`,
  `Dynamics.HybridInclusion.isForwardInvariant_basinOfPreAttraction_ofDeterministic`,
  `Dynamics.HybridInclusion.basinOfPreAttraction_eq_univ_of_isUGpAS`.
- `Dynamics.invClassKInf`, `Dynamics.IsHybridTimeDomain.antitone_along`,
  `Dynamics.IsHybridTimeDomain.exists_step_le_add`,
  `Dynamics.HybridInclusion.isUGpAS_of_lyapunov`,
  `Dynamics.HybridInclusion.isUGpAS_of_nonincreasing_window_lyapunov`,
  `Dynamics.HybridInclusion.isUGpAS_of_fderiv_nonpos_window_lyapunov`.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Relaxed Goebel–Sanfelice–Teel class $\mathcal{KL}$ functions -/

section RelaxedClassKL

/-- Relaxed Goebel–Sanfelice–Teel class $\mathcal{KL}$: `β : ℝ → ℝ → ℝ` is nonnegative on
`[0, ∞) × [0, ∞)`, nondecreasing in `r` with `lim_{r → 0^+} β r s = 0` for each `s ≥ 0`, and
nonincreasing in `s` with `lim_{s → ∞} β r s = 0` for each `r ≥ 0`. -/
def IsRelaxedClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ s, 0 ≤ s → (∀ r, 0 ≤ r → 0 ≤ β r s) ∧ MonotoneOn (fun r ↦ β r s) (Set.Ici 0) ∧
    Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ r, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Set.Ici 0) ∧
    Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝 0))

lemma isRelaxedClassKL_def (β : ℝ → ℝ → ℝ) :
    IsRelaxedClassKL β =
      ((∀ s, 0 ≤ s → (∀ r, 0 ≤ r → 0 ≤ β r s) ∧ MonotoneOn (fun r ↦ β r s) (Set.Ici 0) ∧
        Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ r, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Set.Ici 0) ∧
        Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝 0))) := rfl

@[simp, grind =] lemma isRelaxedClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsRelaxedClassKL β ↔
      (∀ s, 0 ≤ s → (∀ r, 0 ≤ r → 0 ≤ β r s) ∧ MonotoneOn (fun r ↦ β r s) (Set.Ici 0) ∧
        Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ r, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Set.Ici 0) ∧
        Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝 0)) := Iff.rfl

namespace IsRelaxedClassKL

variable {β β₁ β₂ : ℝ → ℝ → ℝ}

lemma nonneg (h : IsRelaxedClassKL β) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ β r s :=
  (h.1 s hs).1 r hr

lemma monotoneOn_left (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun r ↦ β r s) (Set.Ici 0) := (h.1 s hs).2.1

lemma tendsto_zero_left (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0) := (h.1 s hs).2.2

lemma antitoneOn_right (h : IsRelaxedClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun s ↦ β r s) (Set.Ici 0) := (h.2 r hr).1

lemma tendsto_atTop_right (h : IsRelaxedClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝 0) := (h.2 r hr).2

/-- Every relaxed class-$\mathcal{KL}$ function vanishes at `r = 0` for all `s ≥ 0`. -/
lemma map_zero_left (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) : β 0 s = 0 := by
  have hle : β 0 s ≤ 0 := ge_of_tendsto (h.tendsto_zero_left hs)
    (eventually_nhdsWithin_of_forall fun r hr ↦
      h.monotoneOn_left hs le_rfl (Set.mem_Ioi.mp hr).le (Set.mem_Ioi.mp hr).le)
  exact le_antisymm hle (h.nonneg le_rfl hs)

/-- Right-continuity of `r ↦ β r s` at `0` on `[0, ∞)` for every `s ≥ 0`. -/
lemma tendsto_zero_nhdsWithin_left (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun r ↦ β r s) (𝓝[≥] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h.tendsto_zero_left hs) ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa [h.map_zero_left hs] using hε
  · exact hball hr_pos hdist

lemma mono_left (h : IsRelaxedClassKL β) {r₁ r₂ s : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂)
    (hs : 0 ≤ s) : β r₁ s ≤ β r₂ s :=
  h.monotoneOn_left hs hr₁ (hr₁.trans hrr) hrr

lemma anti_right (h : IsRelaxedClassKL β) {r s₁ s₂ : ℝ} (hr : 0 ≤ r) (hs₁ : 0 ≤ s₁)
    (hss : s₁ ≤ s₂) : β r s₂ ≤ β r s₁ :=
  h.antitoneOn_right hr hs₁ (hs₁.trans hss) hss

lemma le_of_le_of_ge (h : IsRelaxedClassKL β) {r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂)
    (hs₂ : 0 ≤ s₂) (hss : s₂ ≤ s₁) : β r₁ s₁ ≤ β r₂ s₂ :=
  (h.anti_right hr₁ hs₂ hss).trans (h.mono_left hr₁ hrr hs₂)

/-- Every relaxed class-$\mathcal{KL}$ function is arbitrarily small on a right neighborhood of
`r = 0`. -/
lemma exists_pos_forall_lt (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Set.Ico (0 : ℝ) δ, β r s < ε := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (h.tendsto_zero_nhdsWithin_left hs) ε hε
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  have hdist : dist (β r s) 0 < ε :=
    hball hr.1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hr.2)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg hr.1 hs)] at hdist

/-- Relaxed class $\mathcal{KL}$ is closed under nonnegative scalar multiplication. -/
lemma const_mul (h : IsRelaxedClassKL β) {c : ℝ} (hc : 0 ≤ c) :
    IsRelaxedClassKL (fun r s ↦ c * β r s) := by
  refine ⟨fun s hs ↦ ⟨fun r hr ↦ mul_nonneg hc (h.nonneg hr hs),
      fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (h.monotoneOn_left hs ha hb hab) hc, ?_⟩,
    fun r hr ↦ ⟨fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (h.antitoneOn_right hr ha hb hab) hc,
      by simpa only [mul_zero] using (h.tendsto_atTop_right hr).const_mul c⟩⟩
  simpa only [mul_zero] using (h.tendsto_zero_left hs).const_mul c

/-- Relaxed class $\mathcal{KL}$ is closed under pointwise addition. -/
lemma add (h₁ : IsRelaxedClassKL β₁) (h₂ : IsRelaxedClassKL β₂) :
    IsRelaxedClassKL (fun r s ↦ β₁ r s + β₂ r s) := by
  refine ⟨fun s hs ↦ ⟨fun r hr ↦ add_nonneg (h₁.nonneg hr hs) (h₂.nonneg hr hs),
      fun a ha b hb hab ↦ add_le_add (h₁.monotoneOn_left hs ha hb hab)
        (h₂.monotoneOn_left hs ha hb hab), ?_⟩,
    fun r hr ↦ ⟨fun a ha b hb hab ↦ add_le_add (h₁.antitoneOn_right hr ha hb hab)
        (h₂.antitoneOn_right hr ha hb hab),
      by simpa only [add_zero] using (h₁.tendsto_atTop_right hr).add (h₂.tendsto_atTop_right hr)⟩⟩
  simpa only [add_zero] using (h₁.tendsto_zero_left hs).add (h₂.tendsto_zero_left hs)

/-- Precomposition in the spatial argument by an `ODE.IsClassK` function preserves
`IsRelaxedClassKL`. -/
lemma comp_left (h : IsRelaxedClassKL β) {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) :
    IsRelaxedClassKL (fun r s ↦ β (γ r) s) := by
  refine ⟨fun s hs ↦ ⟨fun r hr ↦ h.nonneg (hγ.nonneg hr) hs,
      fun a ha b hb hab ↦ h.monotoneOn_left hs (hγ.nonneg ha) (hγ.nonneg hb)
        (hγ.monotoneOn ha hb hab), ?_⟩,
    fun r hr ↦ ⟨h.antitoneOn_right (hγ.nonneg hr), h.tendsto_atTop_right (hγ.nonneg hr)⟩⟩
  have hγ_tend : Filter.Tendsto γ (𝓝[>] 0) (𝓝 0) := by
    simpa [hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hlim : Filter.Tendsto γ (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_tend
      (eventually_nhdsWithin_of_forall fun r hr ↦ hγ.pos (Set.mem_Ioi.mp hr))
  exact (h.tendsto_zero_left hs).comp hlim

/-- Postcomposition by an `ODE.IsClassK` function preserves `IsRelaxedClassKL`. -/
lemma comp_outer {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) (h : IsRelaxedClassKL β) :
    IsRelaxedClassKL (fun r s ↦ γ (β r s)) := by
  refine ⟨fun s hs ↦ ⟨fun r hr ↦ hγ.nonneg (h.nonneg hr hs),
      fun a ha b hb hab ↦ hγ.monotoneOn (h.nonneg ha hs) (h.nonneg hb hs)
        (h.monotoneOn_left hs ha hb hab), ?_⟩,
    fun r hr ↦ ⟨fun a ha b hb hab ↦ hγ.monotoneOn (h.nonneg hr hb) (h.nonneg hr ha)
        (h.antitoneOn_right hr ha hb hab), ?_⟩⟩
  · have hlim : Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.tendsto_zero_left hs)
        (eventually_nhdsWithin_of_forall fun r hr ↦ h.nonneg (Set.mem_Ioi.mp hr).le hs)
    simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim
  · have hlim : Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.tendsto_atTop_right hr)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact h.nonneg hr hs)
    simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim

end IsRelaxedClassKL

/-- The zero function is a relaxed class-$\mathcal{KL}$ function. -/
lemma isRelaxedClassKL_zero : IsRelaxedClassKL (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds⟩,
    fun _ _ ↦ ⟨fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds⟩⟩

/-- Every Hahn–Khalil class-$\mathcal{KL}$ function (`ODE.IsClassKL`) is a relaxed
Goebel–Sanfelice–Teel class-$\mathcal{KL}$ function (`IsRelaxedClassKL`). -/
theorem _root_.ODE.IsClassKL.isRelaxedClassKL {β : ℝ → ℝ → ℝ} (h : ODE.IsClassKL β) :
    IsRelaxedClassKL β := by
  refine ⟨fun s hs ↦ ⟨fun r hr ↦ h.nonneg hr hs, (h.isClassK_left hs).monotoneOn, ?_⟩,
    fun r hr ↦ ⟨h.antitoneOn_right hr, h.tendsto_right hr⟩⟩
  have hcont := ((h.isClassK_left hs).continuousOn 0 le_rfl).tendsto.mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  simpa [h.map_zero_left hs] using hcont

/-- Separation witness: `(r, s) ↦ min r 1 * Real.exp (-s)` belongs to `IsRelaxedClassKL` yet fails
`ODE.IsClassKL` because it is flat for `r ≥ 1`. -/
theorem exists_isRelaxedClassKL_not_isClassKL :
    ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧ ¬ ODE.IsClassKL β := by
  let β : ℝ → ℝ → ℝ := fun r s ↦ min r 1 * Real.exp (-s)
  refine ⟨β, ⟨fun s _ ↦ ⟨fun r hr ↦ mul_nonneg (le_min hr zero_le_one) (Real.exp_pos _).le,
      fun a _ b _ hab ↦ mul_le_mul_of_nonneg_right (min_le_min hab le_rfl) (Real.exp_pos _).le,
      ?_⟩,
    fun r hr ↦ ⟨fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg hab)) (le_min hr zero_le_one), ?_⟩⟩, fun hKL ↦ ?_⟩
  · have hlim : Filter.Tendsto (fun r : ℝ ↦ min r 1) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ min r 1) := continuous_id.min continuous_const
      have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa using ht
    simpa [β] using hlim.mul_const (Real.exp (-s))
  · have hneg : Filter.Tendsto (fun s : ℝ ↦ -s) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot
    simpa [β] using (Real.tendsto_exp_atBot.comp hneg).const_mul (min r 1)
  · have hlt := (hKL.isClassK_left le_rfl).strictMonoOn
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
    simp [β] at hlt

end RelaxedClassKL

/-! ### Proper indicators and distance to compact sets -/

section ProperIndicator

/-- A function `ω : X → ℝ` is a *proper indicator* of `A` on `B` if `ω` is continuous and
nonnegative on `B`, vanishes on `B` precisely at `A`, and every sublevel set `{x ∈ B | ω x ≤ c}`
(`0 ≤ c`) is compact in `X`. -/
def IsProperIndicatorOn {X : Type*} [TopologicalSpace X] (ω : X → ℝ) (A B : Set X) : Prop :=
  ContinuousOn ω B ∧ (∀ x ∈ B, 0 ≤ ω x) ∧ (∀ x ∈ B, ω x = 0 ↔ x ∈ A) ∧
    ∀ c : ℝ, 0 ≤ c → IsCompact {x ∈ B | ω x ≤ c}

lemma isProperIndicatorOn_def {X : Type*} [TopologicalSpace X] (ω : X → ℝ) (A B : Set X) :
    IsProperIndicatorOn ω A B =
      (ContinuousOn ω B ∧ (∀ x ∈ B, 0 ≤ ω x) ∧ (∀ x ∈ B, ω x = 0 ↔ x ∈ A) ∧
        ∀ c : ℝ, 0 ≤ c → IsCompact {x ∈ B | ω x ≤ c}) := rfl

@[simp, grind =] lemma isProperIndicatorOn_iff {X : Type*} [TopologicalSpace X]
    {ω : X → ℝ} {A B : Set X} :
    IsProperIndicatorOn ω A B ↔
      ContinuousOn ω B ∧ (∀ x ∈ B, 0 ≤ ω x) ∧ (∀ x ∈ B, ω x = 0 ↔ x ∈ A) ∧
        ∀ c : ℝ, 0 ≤ c → IsCompact {x ∈ B | ω x ≤ c} := Iff.rfl

namespace IsProperIndicatorOn

section Topological

variable {X : Type*} [TopologicalSpace X] {ω : X → ℝ} {A B : Set X}

lemma continuousOn (h : IsProperIndicatorOn ω A B) : ContinuousOn ω B := h.1

lemma nonneg (h : IsProperIndicatorOn ω A B) {x : X} (hx : x ∈ B) : 0 ≤ ω x := h.2.1 x hx

lemma eq_zero_iff (h : IsProperIndicatorOn ω A B) {x : X} (hx : x ∈ B) : ω x = 0 ↔ x ∈ A :=
  h.2.2.1 x hx

lemma isCompact_sublevel_of_nonneg (h : IsProperIndicatorOn ω A B) {c : ℝ} (hc : 0 ≤ c) :
    IsCompact {x ∈ B | ω x ≤ c} := h.2.2.2 c hc

/-- Every sublevel set `{x ∈ B | ω x ≤ c}` (`c : ℝ`) of a proper indicator is compact. -/
lemma isCompact_sublevel (h : IsProperIndicatorOn ω A B) (c : ℝ) :
    IsCompact {x ∈ B | ω x ≤ c} := by
  by_cases hc : 0 ≤ c
  · exact h.isCompact_sublevel_of_nonneg hc
  · have hemp : {x ∈ B | ω x ≤ c} = ∅ := by
      ext x; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hle; linarith [h.nonneg hx]
    rw [hemp]; exact isCompact_empty

lemma isCompact_inter (h : IsProperIndicatorOn ω A B) : IsCompact (B ∩ A) := by
  have heq : B ∩ A = {x ∈ B | ω x ≤ 0} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sep_iff]
    exact ⟨fun ⟨hxB, hxA⟩ ↦ ⟨hxB, ((h.eq_zero_iff hxB).mpr hxA).le⟩,
      fun ⟨hxB, hle⟩ ↦ ⟨hxB, (h.eq_zero_iff hxB).mp (le_antisymm hle (h.nonneg hxB))⟩⟩
  rw [heq]; exact h.isCompact_sublevel_of_nonneg le_rfl

lemma isCompact_of_subset (h : IsProperIndicatorOn ω A B) (hAB : A ⊆ B) : IsCompact A := by
  rw [← Set.inter_eq_right.mpr hAB]; exact h.isCompact_inter

lemma pos_of_not_mem (h : IsProperIndicatorOn ω A B) {x : X} (hx : x ∈ B) (hxA : x ∉ A) :
    0 < ω x :=
  lt_of_le_of_ne (h.nonneg hx) (Ne.symm (mt (h.eq_zero_iff hx).mp hxA))

/-- Restricting a proper indicator on `B₂` to a closed subset `B₁ ⊆ B₂` yields a proper
indicator on `B₁`. -/
lemma mono_closed {B₂ : Set X} (h : IsProperIndicatorOn ω A B₂) {B₁ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : IsClosed B₁) : IsProperIndicatorOn ω A B₁ := by
  refine ⟨h.continuousOn.mono hsub, fun x hx ↦ h.nonneg (hsub hx),
    fun x hx ↦ h.eq_zero_iff (hsub hx), fun c hc ↦ ?_⟩
  have heq : {x ∈ B₁ | ω x ≤ c} = {x ∈ B₂ | ω x ≤ c} ∩ B₁ := by
    ext x; exact ⟨fun ⟨hx1, hle⟩ ↦ ⟨⟨hsub hx1, hle⟩, hx1⟩, fun ⟨⟨_, hle⟩, hx1⟩ ↦ ⟨hx1, hle⟩⟩
  rw [heq]; exact (h.isCompact_sublevel_of_nonneg hc).inter_right hB₁

end Topological

section Metric

variable {X : Type*} [MetricSpace X] {ω : X → ℝ} {A B : Set X}

/-- On any sublevel set `{x ∈ B | ω x ≤ c}` of a proper indicator, points at distance `≥ ε > 0`
from `A` admit a uniform strictly positive lower bound `δ > 0` on `ω x`. -/
theorem exists_pos_le_of_le_infDist (h : IsProperIndicatorOn ω A B) {c ε : ℝ} (hc : 0 ≤ c)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ B, ω x ≤ c → ε ≤ Metric.infDist x A → δ ≤ ω x := by
  let K : Set X := {x ∈ B | ω x ≤ c ∧ ε ≤ Metric.infDist x A}
  have hK_eq : K = {x ∈ B | ω x ≤ c} ∩ (fun x ↦ Metric.infDist x A) ⁻¹' Set.Ici ε := by
    ext x; exact ⟨fun ⟨hx, hc, hε⟩ ↦ ⟨⟨hx, hc⟩, hε⟩, fun ⟨⟨hx, hc⟩, hε⟩ ↦ ⟨hx, hc, hε⟩⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (h.isCompact_sublevel_of_nonneg hc).inter_right
      (isClosed_Ici.preimage (Metric.continuous_infDist_pt A))
  rcases K.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun x hx hc_le hε_le ↦ ?_⟩
    exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp x) ⟨hx, hc_le, hε_le⟩)
  · obtain ⟨xstar, hxstar, hmin⟩ := hK_comp.exists_isMinOn hne
      (h.continuousOn.mono fun _ hx ↦ hx.1)
    have hxA : xstar ∉ A := fun hx_mem ↦ by
      linarith [hxstar.2.2, Metric.infDist_zero_of_mem hx_mem]
    exact ⟨ω xstar, h.pos_of_not_mem hxstar.1 hxA, fun x hx hc_le hε_le ↦
      hmin ⟨hx, hc_le, hε_le⟩⟩

/-- Along any sequence in `B` on which a proper indicator `ω` converges to `0`,
`Metric.infDist (φ n) A` converges to `0`. -/
theorem tendsto_infDist_zero_of_tendsto_zero (h : IsProperIndicatorOn ω A B)
    {φ : ℕ → X} (hB : ∀ n, φ n ∈ B)
    (hlim : Filter.Tendsto (fun n ↦ ω (φ n)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ Metric.infDist (φ n) A) Filter.atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hlb⟩ := h.exists_pos_le_of_le_infDist zero_le_one hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (min δ 1) (lt_min hδ zero_lt_one)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hω_lt : ω (φ n) < min δ 1 := by
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg (hB n))] at h1
  have hdist_lt : Metric.infDist (φ n) A < ε := by
    by_contra hnot
    linarith [hlb (φ n) (hB n) (hω_lt.le.trans (min_le_right _ _)) (not_lt.mp hnot),
      hω_lt.trans_le (min_le_left _ _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hdist_lt

end Metric

end IsProperIndicatorOn

/-- In a proper metric space, the distance function `x ↦ Metric.infDist x A` to any nonempty compact
set `A` is a proper indicator of `A` on `Set.univ`. -/
theorem isProperIndicatorOn_infDist_univ {X : Type*} [MetricSpace X] [ProperSpace X]
    {A : Set X} (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    IsProperIndicatorOn (fun x ↦ Metric.infDist x A) A Set.univ := by
  refine ⟨(Metric.continuous_infDist_pt A).continuousOn, fun _ _ ↦ Metric.infDist_nonneg,
    fun x _ ↦ hA_comp.isClosed.mem_iff_infDist_zero hA_ne |>.symm, fun c hc ↦ ?_⟩
  have ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨R, hR⟩ := hA_comp.isBounded.subset_closedBall a₀
  have hcl : IsClosed {x : X | x ∈ Set.univ ∧ Metric.infDist x A ≤ c} :=
    isClosed_univ.inter (isClosed_Iic.preimage (Metric.continuous_infDist_pt A))
  have hbdd : Bornology.IsBounded {x : X | x ∈ Set.univ ∧ Metric.infDist x A ≤ c} := by
    refine (Metric.isBounded_closedBall (x := a₀) (r := c + 1 + R)).subset fun x hx ↦ ?_
    have hlt : Metric.infDist x A < c + 1 := lt_of_le_of_lt hx.2 (by linarith)
    obtain ⟨a, haA, hxa⟩ := (Metric.infDist_lt_iff hA_ne).mp hlt
    have haR : dist a a₀ ≤ R := Metric.mem_closedBall.mp (hR haA)
    exact Metric.mem_closedBall.mpr ((dist_triangle x a a₀).trans (by linarith))
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

end ProperIndicator

/-! ### Helper infrastructure for $\mathcal{K}_\infty$ inversion and hybrid time stepping -/

section Helpers

/-- Inverse of an `ODE.IsClassKInf` function on `[0, ∞)`, extended by `0` on `(-∞, 0)`. -/
noncomputable def invClassKInf (α : ℝ → ℝ) (_ : ODE.IsClassKInf α) (y : ℝ) : ℝ :=
  if 0 ≤ y then Function.invFunOn (fun x : ℝ ↦ α x) (Set.Ici 0) y else 0

private lemma exists_eq_of_isClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ Set.Ici (0 : ℝ), α x = y := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hα.tendsto_atTop.eventually_ge_atTop y)
  let b : ℝ := max R 0
  have hb0 : 0 ≤ b := le_max_right R 0
  have hyb : y ≤ α b := hR b (le_max_left R 0)
  have hy_mem : y ∈ Set.Icc (α 0) (α b) := ⟨by rwa [hα.isClassK.map_zero], hyb⟩
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hb0
    (hα.isClassK.continuousOn.mono Set.Icc_subset_Ici_self) hy_mem
  exact ⟨x, hx.1, hxeq⟩

lemma invClassKInf_mem_Ici {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    invClassKInf α hα y ∈ Set.Ici (0 : ℝ) := by
  have hex := exists_eq_of_isClassKInf hα hy
  simp only [invClassKInf, hy, ↓reduceIte]
  exact Function.invFunOn_mem hex

lemma apply_invClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    α (invClassKInf α hα y) = y := by
  have hex := exists_eq_of_isClassKInf hα hy
  simp only [invClassKInf, hy, ↓reduceIte]
  exact Function.invFunOn_eq hex

lemma invClassKInf_apply {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x : ℝ} (hx : 0 ≤ x) :
    invClassKInf α hα (α x) = x := by
  have hy : 0 ≤ α x := hα.isClassK.nonneg hx
  exact hα.isClassK.strictMonoOn.injOn (invClassKInf_mem_Ici hα hy) hx (apply_invClassKInf hα hy)

lemma invClassKInf_zero {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) : invClassKInf α hα 0 = 0 := by
  simpa [hα.isClassK.map_zero] using invClassKInf_apply hα le_rfl

lemma invClassKInf_strictMonoOn {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    StrictMonoOn (invClassKInf α hα) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  have hle : invClassKInf α hα y₂ ≤ invClassKInf α hα y₁ := not_lt.mp hnot
  have hmono := hα.isClassK.monotoneOn (invClassKInf_mem_Ici hα hy₂)
    (invClassKInf_mem_Ici hα hy₁) hle
  rw [apply_invClassKInf hα hy₂, apply_invClassKInf hα hy₁] at hmono
  linarith

/-- The inverse `invClassKInf α hα` of an `ODE.IsClassKInf` function is itself `ODE.IsClassKInf`. -/
theorem isClassKInf_invClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    ODE.IsClassKInf (invClassKInf α hα) := by
  refine ⟨⟨?_, invClassKInf_zero hα, invClassKInf_strictMonoOn hα⟩, ?_⟩
  · intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let x₀ : ℝ := invClassKInf α hα y₀
    have hx₀ : 0 ≤ x₀ := invClassKInf_mem_Ici hα hy₀
    have hx₀_app : α x₀ = y₀ := apply_invClassKInf hα hy₀
    rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
    · refine ⟨α ε, hα.isClassK.pos hε, fun y hy hdist ↦ ?_⟩
      have hy_lt : y < α ε := by
        have h1 : |y - 0| < α ε := by simpa [Real.dist_eq] using hdist
        rwa [sub_zero, abs_of_nonneg hy] at h1
      have hlt := invClassKInf_strictMonoOn hα hy (hα.isClassK.nonneg hε.le) hy_lt
      rw [invClassKInf_apply hα hε.le] at hlt
      rw [Real.dist_eq, invClassKInf_zero hα, sub_zero, abs_of_nonneg (invClassKInf_mem_Ici hα hy)]
      exact hlt
    · have hx₀_pos : 0 < x₀ := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) hx₀, hα.isClassK.map_zero] at hx₀_app; linarith
      let a : ℝ := max 0 (x₀ - ε / 2); let b : ℝ := x₀ + ε / 2
      have ha0 : 0 ≤ a := le_max_left _ _; have hb0 : 0 ≤ b := by dsimp [b]; linarith
      have hα_a : α a < y₀ := by
        simpa [hx₀_app] using hα.isClassK.strictMonoOn ha0 hx₀ (max_lt hx₀_pos (by linarith))
      have hα_b : y₀ < α b := by
        simpa [hx₀_app] using hα.isClassK.strictMonoOn hx₀ hb0 (by dsimp [b]; linarith)
      refine ⟨min (y₀ - α a) (α b - y₀), lt_min (sub_pos.mpr hα_a) (sub_pos.mpr hα_b),
        fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hy_lo : α a < y := by linarith [min_le_left (y₀ - α a) (α b - y₀)]
      have hy_hi : y < α b := by linarith [min_le_right (y₀ - α a) (α b - y₀)]
      have hlt_lo : a < invClassKInf α hα y := by
        simpa [invClassKInf_apply hα ha0] using
          invClassKInf_strictMonoOn hα (hα.isClassK.nonneg ha0) hy hy_lo
      have hlt_hi : invClassKInf α hα y < b := by
        simpa [invClassKInf_apply hα hb0] using
          invClassKInf_strictMonoOn hα hy (hα.isClassK.nonneg hb0) hy_hi
      rw [Real.dist_eq, abs_lt]
      have hx₀_le : x₀ - ε / 2 ≤ a := le_max_right _ _
      change -ε < invClassKInf α hα y - x₀ ∧ invClassKInf α hα y - x₀ < ε
      exact ⟨by linarith, by dsimp [b] at hlt_hi; linarith⟩
  · refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    let N : ℝ := max M 0; have hN : 0 ≤ N := le_max_right M 0
    refine ⟨α N, fun y hy ↦ ?_⟩
    have hmono := (invClassKInf_strictMonoOn hα).monotoneOn
      (hα.isClassK.nonneg hN) ((hα.isClassK.nonneg hN).trans hy) hy
    rw [invClassKInf_apply hα hN] at hmono
    exact (le_max_left M 0).trans hmono

lemma le_invClassKInf_of_le {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : α x ≤ y) : x ≤ invClassKInf α hα y := by
  simpa [invClassKInf_apply hα hx] using
    (invClassKInf_strictMonoOn hα).monotoneOn (hα.isClassK.nonneg hx) hy hle

/-- Every nonnegative monotone function `f` on `[0, ∞)` with `lim_{r → 0^+} f r = 0` is
dominated by an `ODE.IsClassKInf` function (`α(r) = (1/r) ∫_r^{2r} f(u) du + r`). -/
private theorem exists_isClassKInf_ge {f : ℝ → ℝ} (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_zero : Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hab ↦ (hf_mono.mono fun _ hx ↦ ha.trans (Set.uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr.le) (hint hr.le (by linarith))).symm)
  have hα_eq_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right f hr.ne' (a := (1 : ℝ)) (b := 2)
    have hadd := intervalIntegral.integral_comp_add_left
      (fun x ↦ f (x * r)) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd; rw [← hcomp, ← hadd]
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : MeasureTheory.IntegrableOn f (Set.uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (Set.uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Set.Icc 0 (x₀ + 1)) := by
      simpa [Set.uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    have hmem : Set.Icc 0 (x₀ + 1) ∈ 𝓝[Set.Ici 0] x₀ :=
      mem_nhdsWithin.mpr ⟨Set.Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hα_pos_bounds : ∀ {r : ℝ}, 0 < r → f r ≤ (F (2 * r) - F r) / r ∧
      (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi : IntervalIntegrable f MeasureTheory.volume r (2 * r) := hint hr.le (by linarith)
    constructor
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const hi fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
            intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · have hnonneg := (hf_nonneg r₂ hlt.le).trans (hα_pos_bounds hlt).1
      rw [hα0, hα_pos hlt]; linarith
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_eq_avg hr₁_pos, hα_eq_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (Set.uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1])
          (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])
      linarith
  have hα_cont : ContinuousOn α (Set.Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, hα0]
      have h20 : Filter.Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have h2 : Filter.Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h20
          (eventually_nhdsWithin_of_forall fun _ hr ↦ by
            change 0 < 2 * _; linarith [Set.mem_Ioi.mp hr])
      have hf2 : Filter.Tendsto (fun r ↦ f (2 * r) + r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf_zero.comp h2).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hlim_pos : Filter.Tendsto α (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1])
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).2]) hf2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [hα0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Set.Ioi 0 ∈ 𝓝[Set.Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Set.Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [Set.mem_Ioi.mp hx]
      have hcont_pos : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Set.Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Set.Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      exact (hcont_pos.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hα_pos hr)
        (hα_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  have hα_tendsto : Filter.Tendsto α Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max B 1, fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hr)
      rw [hα_pos hr0]
      have := (hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1
      linarith [le_max_left B 1]⟩
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, hα_tendsto⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr0
  · rw [hα0]
    exact ge_of_tendsto hf_zero (eventually_nhdsWithin_of_forall fun _ hs ↦
      hf_mono le_rfl (Set.mem_Ioi.mp hs).le (Set.mem_Ioi.mp hs).le)
  · rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).1]

/-- A function `f : ℝ × ℕ → ℝ` that is nonincreasing on each flow slice of a hybrid time domain
`E` and nonincreasing across each discrete jump in `E` is antitone with respect to the componentwise
hybrid order `(a, i) ≤ (b, k)` on `E`. -/
theorem IsHybridTimeDomain.antitone_along {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {f : ℝ × ℕ → ℝ}
    (hflow : ∀ (j : ℕ) ⦃a b : ℝ⦄, a ≤ b → (a, j) ∈ E → (b, j) ∈ E → f (b, j) ≤ f (a, j))
    (hjump : ∀ (t : ℝ) (j : ℕ), (t, j) ∈ E → (t, j + 1) ∈ E → f (t, j + 1) ≤ f (t, j))
    {a b : ℝ} {i k : ℕ} (ha : (a, i) ∈ E) (hb : (b, k) ∈ E) (hab : a ≤ b) (hik : i ≤ k) :
    f (b, k) ≤ f (a, i) := by
  obtain ⟨τ, _, hτk, hstep, htrunc⟩ := hE.exists_truncation_of_mem hb
  have hmem : ∀ {x : ℝ} {j : ℕ}, j ≤ k → x ∈ Set.Icc (τ j) (τ (j + 1)) → (x, j) ∈ E :=
    fun {x j} hj hx ↦ by
      have h1 : (x, j) ∈ ⋃ m ≤ k, Set.Icc (τ m) (τ (m + 1)) ×ˢ {m} :=
        Set.mem_iUnion₂.mpr ⟨j, hj, hx, rfl⟩
      rw [← htrunc] at h1; exact h1.1
  rcases eq_or_lt_of_le hik with rfl | hik_lt
  · exact hflow i hab ha hb
  · have ha_mem : (a, i) ∈ E ∩ (Set.Icc 0 b ×ˢ Set.Iic k) :=
      ⟨ha, ⟨hE.nonneg_of_mem ha, hab⟩, Set.mem_Iic.mpr hik⟩
    rw [htrunc, Set.mem_iUnion₂] at ha_mem
    rcases ha_mem with ⟨_, _, ha_Icc, hmi⟩; cases hmi
    have h_end_i := hflow i ha_Icc.2 ha (hmem hik ⟨hstep i hik, le_rfl⟩)
    have h_start_succ :=
      hjump (τ (i + 1)) i (hmem hik ⟨hstep i hik, le_rfl⟩) (hmem hik_lt ⟨le_rfl, hstep _ hik_lt⟩)
    have h_prop : ∀ j ≤ k, i + 1 ≤ j → f (τ j, j) ≤ f (τ (i + 1), i + 1) := by
      intro j hj hle
      induction j with
      | zero => omega
      | succ p ih =>
        rcases eq_or_lt_of_le hle with h_eq | h_lt
        · cases h_eq; exact le_rfl
        · have hp : p ≤ k := Nat.le_of_succ_le hj
          exact (hjump (τ (p + 1)) p (hmem hp ⟨hstep p hp, le_rfl⟩)
            (hmem hj ⟨le_rfl, hstep _ hj⟩)).trans
            ((hflow p (hstep p hp) (hmem hp ⟨le_rfl, hstep p hp⟩)
              (hmem hp ⟨hstep p hp, le_rfl⟩)).trans (ih hp (Nat.le_of_lt_succ h_lt)))
    have h_k : f (b, k) ≤ f (τ k, k) := by
      rw [← hτk]
      exact hflow k (hstep k le_rfl) (hmem le_rfl ⟨le_rfl, hstep k le_rfl⟩)
        (hmem le_rfl ⟨hstep k le_rfl, le_rfl⟩)
    exact h_k.trans ((h_prop k le_rfl hik_lt).trans (h_start_succ.trans h_end_i))

/-- Window-stepping lemma on any hybrid time domain `E`: given `(t₁, j₁), (t₂, j₂) ∈ E` with
`t₁ ≤ t₂`, `j₁ ≤ j₂`, and `0 < Δ` such that `(t₁ + j₁) + Δ ≤ t₂ + j₂`, there exists `(s, k) ∈ E`
between `(t₁, j₁)` and `(t₂, j₂)` advancing hybrid time `s + k` by `[Δ, Δ + 1]`. -/
theorem IsHybridTimeDomain.exists_step_le_add {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {t₁ t₂ Δ : ℝ} {j₁ j₂ : ℕ} (ht₁ : (t₁, j₁) ∈ E) (ht₂ : (t₂, j₂) ∈ E)
    (ht : t₁ ≤ t₂) (hj : j₁ ≤ j₂) (hΔ : 0 < Δ)
    (hspan : t₁ + (j₁ : ℝ) + Δ ≤ t₂ + (j₂ : ℝ)) :
    ∃ (s : ℝ) (k : ℕ), (s, k) ∈ E ∧ t₁ ≤ s ∧ s ≤ t₂ ∧ j₁ ≤ k ∧ k ≤ j₂ ∧
      t₁ + (j₁ : ℝ) + Δ ≤ s + (k : ℝ) ∧ s + (k : ℝ) ≤ t₁ + (j₁ : ℝ) + Δ + 1 := by
  classical
  obtain ⟨τ, _, hτJ, hstep, htrunc⟩ := hE.exists_truncation_of_mem ht₂
  have ht₁_mem : (t₁, j₁) ∈ E ∩ (Set.Icc 0 t₂ ×ˢ Set.Iic j₂) :=
    ⟨ht₁, ⟨hE.nonneg_of_mem ht₁, ht⟩, Set.mem_Iic.mpr hj⟩
  rw [htrunc, Set.mem_iUnion₂] at ht₁_mem
  rcases ht₁_mem with ⟨m, _, ht₁_Icc, hmj⟩
  cases hmj
  have hτ_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ j₂ + 1 → τ a ≤ τ b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact (ih (Nat.le_of_succ_le hb)).trans (hstep m (Nat.le_of_succ_le_succ hb))
  have hex : ∃ k : ℕ, j₁ ≤ k ∧ k ≤ j₂ ∧ t₁ + (j₁ : ℝ) + Δ ≤ τ (k + 1) + (k : ℝ) :=
    ⟨j₂, hj, le_rfl, by rwa [hτJ]⟩
  let k : ℕ := Nat.find hex
  have hk_spec : j₁ ≤ k ∧ k ≤ j₂ ∧ t₁ + (j₁ : ℝ) + Δ ≤ τ (k + 1) + (k : ℝ) := Nat.find_spec hex
  have hk_j₁ : j₁ ≤ k := hk_spec.1
  have hk_j₂ : k ≤ j₂ := hk_spec.2.1
  have hk_hi : t₁ + (j₁ : ℝ) + Δ ≤ τ (k + 1) + (k : ℝ) := hk_spec.2.2
  have hmem_of_Icc : ∀ {x : ℝ}, x ∈ Set.Icc (τ k) (τ (k + 1)) → (x, k) ∈ E := fun {x} hx ↦ by
    have h1 : (x, k) ∈ ⋃ p ≤ j₂, Set.Icc (τ p) (τ (p + 1)) ×ˢ {p} :=
      Set.mem_iUnion₂.mpr ⟨k, hk_j₂, hx, rfl⟩
    rw [← htrunc] at h1; exact h1.1
  rcases eq_or_lt_of_le hk_j₁ with hk_eq | hk_gt
  · have hk_hi' : t₁ + Δ ≤ τ (k + 1) := by
      have hcast : (j₁ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      linarith
    refine ⟨t₁ + Δ, k, hmem_of_Icc ⟨?_, hk_hi'⟩, by linarith,
      hk_hi'.trans (hτJ ▸ hτ_mono (Nat.succ_le_succ hk_j₂) le_rfl),
      hk_j₁, hk_j₂, by rw [← hk_eq]; linarith, by rw [← hk_eq]; linarith⟩
    rw [← hk_eq]; exact ht₁_Icc.1.trans (by linarith)
  · have hprev : τ k + ((k - 1 : ℕ) : ℝ) < t₁ + (j₁ : ℝ) + Δ := by
      have hk_prev : k - 1 < k := Nat.sub_lt (Nat.zero_lt_of_lt hk_gt) Nat.zero_lt_one
      have hnot := Nat.find_min hex hk_prev
      push Not at hnot
      have h1 := hnot (by omega) (by omega)
      rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hk_gt)] at h1
    have hprev' : τ k + (k : ℝ) < t₁ + (j₁ : ℝ) + Δ + 1 := by
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_of_lt hk_gt)
      linarith
    let s : ℝ := max (τ k) (t₁ + (j₁ : ℝ) + Δ - (k : ℝ))
    have hs_Icc : s ∈ Set.Icc (τ k) (τ (k + 1)) :=
      ⟨le_max_left _ _, max_le (hstep k hk_j₂) (by linarith)⟩
    have ht₁_le_τk : t₁ ≤ τ k :=
      ht₁_Icc.2.trans (hτ_mono hk_gt (Nat.le_succ_of_le hk_j₂))
    have hs_le : s ≤ t₁ + (j₁ : ℝ) + Δ + 1 - (k : ℝ) :=
      max_le (by linarith) (by linarith)
    refine ⟨s, k, hmem_of_Icc hs_Icc, ht₁_le_τk.trans (le_max_left _ _),
      hs_Icc.2.trans (hτJ ▸ hτ_mono (Nat.succ_le_succ hk_j₂) le_rfl), hk_gt.le, hk_j₂,
      by dsimp [s]; linarith [le_max_right (τ k) (t₁ + (j₁ : ℝ) + Δ - (k : ℝ))], by linarith⟩

end Helpers

/-! ### Hybrid stability predicates, class-$\mathcal{KL}$ characterization, and basin -/

namespace HybridInclusion

section StabilityPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `A ⊆ E` is *uniformly globally stable* for `H : HybridInclusion E` if there exists an
`ODE.IsClassKInf` function `α` such that every hybrid solution `(E_dom, φ)` of `H` satisfies
`Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A)` for all `(t, j) ∈ E_dom`. -/
def IsUniformlyGloballyStable (H : HybridInclusion E) (A : Set E) : Prop :=
  ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
    ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
        Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A)

lemma isUniformlyGloballyStable_def (H : HybridInclusion E) (A : Set E) :
    H.IsUniformlyGloballyStable A =
      (∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A)) := rfl

@[simp, grind =] lemma isUniformlyGloballyStable_iff {H : HybridInclusion E} {A : Set E} :
    H.IsUniformlyGloballyStable A ↔
      ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A) := Iff.rfl

/-- A set `A ⊆ E` is *uniformly globally pre-attractive* for `H : HybridInclusion E` if for all
`δ > 0` and `r > 0`, there exists `T > 0` such that every solution `(E_dom, φ)` with
`Metric.infDist (φ (0, 0)) A ≤ r` satisfies `Metric.infDist (φ (t, j)) A ≤ δ` whenever
`(t, j) ∈ E_dom` and `T ≤ t + j`. -/
def IsUniformlyGloballyPreAttractive (H : HybridInclusion E) (A : Set E) : Prop :=
  ∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
    ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      Metric.infDist (φ (0, 0)) A ≤ r →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
        Metric.infDist (φ (t, j)) A ≤ δ

lemma isUniformlyGloballyPreAttractive_def (H : HybridInclusion E) (A : Set E) :
    H.IsUniformlyGloballyPreAttractive A =
      (∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          Metric.infDist (φ (0, 0)) A ≤ r →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
            Metric.infDist (φ (t, j)) A ≤ δ) := rfl

@[simp, grind =] lemma isUniformlyGloballyPreAttractive_iff {H : HybridInclusion E} {A : Set E} :
    H.IsUniformlyGloballyPreAttractive A ↔
      ∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          Metric.infDist (φ (0, 0)) A ≤ r →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
            Metric.infDist (φ (t, j)) A ≤ δ := Iff.rfl

/-- A set `A ⊆ E` is *uniformly globally pre-asymptotically stable (UGpAS)* for
`H : HybridInclusion E` if it is both uniformly globally stable and uniformly globally
pre-attractive. -/
def IsUGpAS (H : HybridInclusion E) (A : Set E) : Prop :=
  H.IsUniformlyGloballyStable A ∧ H.IsUniformlyGloballyPreAttractive A

lemma isUGpAS_def (H : HybridInclusion E) (A : Set E) :
    H.IsUGpAS A = (H.IsUniformlyGloballyStable A ∧ H.IsUniformlyGloballyPreAttractive A) := rfl

@[simp, grind =] lemma isUGpAS_iff {H : HybridInclusion E} {A : Set E} :
    H.IsUGpAS A ↔ H.IsUniformlyGloballyStable A ∧ H.IsUniformlyGloballyPreAttractive A := Iff.rfl

lemma IsUGpAS.isUniformlyGloballyStable {H : HybridInclusion E} {A : Set E}
    (h : H.IsUGpAS A) : H.IsUniformlyGloballyStable A := h.1

lemma IsUGpAS.isUniformlyGloballyPreAttractive {H : HybridInclusion E} {A : Set E}
    (h : H.IsUGpAS A) : H.IsUniformlyGloballyPreAttractive A := h.2

/-- A set `A ⊆ E` is *class-$\mathcal{KL}$ stable on `B`* for `H` if there exists a relaxed
class-$\mathcal{KL}$ function `β` bounding `Metric.infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A)
(t + j)` for all solutions starting in `B`. -/
def IsKLStableOn (H : HybridInclusion E) (A B : Set E) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
    ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
        Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ))

lemma isKLStableOn_def (H : HybridInclusion E) (A B : Set E) :
    H.IsKLStableOn A B =
      (∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ))) := rfl

@[simp, grind =] lemma isKLStableOn_iff {H : HybridInclusion E} {A B : Set E} :
    H.IsKLStableOn A B ↔
      ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) := Iff.rfl

/-- Uniform global stability of a nonempty closed set `A` implies forward invariance of `A`. -/
theorem IsUniformlyGloballyStable.isForwardInvariant {H : HybridInclusion E} {A : Set E}
    (h : H.IsUniformlyGloballyStable A) (hA_closed : IsClosed A) (hA_ne : A.Nonempty) :
    H.IsForwardInvariant A := by
  obtain ⟨α, hα, hbound⟩ := h
  rintro E_dom φ hsol _ hinit ⟨t, j⟩ hp
  have hle : Metric.infDist (φ (t, j)) A ≤ 0 := by
    calc
      Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A) := hbound hsol hp
      _ = α 0 := by rw [Metric.infDist_zero_of_mem hinit]
      _ = 0 := hα.isClassK.map_zero
  exact (hA_closed.mem_iff_infDist_zero hA_ne).mpr (le_antisymm hle Metric.infDist_nonneg)

/-- Forward class-$\mathcal{KL}$ characterization: uniform global pre-asymptotic stability implies
a global relaxed class-$\mathcal{KL}$ trajectory bound (`IsKLStableOn H A Set.univ`). -/
theorem IsUGpAS.isKLStableOn_univ {H : HybridInclusion E} {A : Set E} (h : H.IsUGpAS A) :
    H.IsKLStableOn A Set.univ := by
  classical
  obtain ⟨α, hα, hstab⟩ := h.isUniformlyGloballyStable
  have hattr := h.isUniformlyGloballyPreAttractive
  let S : ℝ → ℝ → Set ℝ := fun r s ↦
    {d : ℝ | ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) (t : ℝ) (j : ℕ),
      H.IsSolution E_dom φ ∧ Metric.infDist (φ (0, 0)) A ≤ r ∧
        (t, j) ∈ E_dom ∧ s ≤ t + (j : ℝ) ∧ d = Metric.infDist (φ (t, j)) A}
  let β : ℝ → ℝ → ℝ := fun r s ↦ sSup (S r s)
  have hS_bdd : ∀ {r s : ℝ}, 0 ≤ r → ∀ d ∈ S r s, 0 ≤ d ∧ d ≤ α r := by
    rintro r s hr d ⟨E_dom, φ, t, j, hsol, h0, hp, _, rfl⟩
    refine ⟨Metric.infDist_nonneg, (hstab hsol hp).trans ?_⟩
    exact hα.isClassK.monotoneOn Metric.infDist_nonneg hr h0
  have hBdd : ∀ {r s : ℝ}, 0 ≤ r → BddAbove (S r s) := fun {r _} hr ↦
    ⟨α r, fun d hd ↦ (hS_bdd hr d hd).2⟩
  have hβ_bounds : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ β r s ∧ β r s ≤ α r := by
    intro r s hr
    rcases (S r s).eq_empty_or_nonempty with hemp | hne
    · simp [β, hemp, hα.isClassK.nonneg hr]
    · have ⟨d, hd⟩ := hne
      exact ⟨(hS_bdd hr d hd).1.trans (le_csSup (hBdd hr) hd),
        csSup_le hne fun d' hd' ↦ (hS_bdd hr d' hd').2⟩
  have hβ_mono : ∀ {r₁ r₂ s : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → β r₁ s ≤ β r₂ s := by
    intro r₁ r₂ s hr₁ hrr
    rcases (S r₁ s).eq_empty_or_nonempty with hemp | hne
    · simp only [β, hemp, Real.sSup_empty]
      exact (hβ_bounds (hr₁.trans hrr)).1
    · refine csSup_le_csSup (hBdd (hr₁.trans hrr)) hne ?_
      rintro d ⟨E_dom, φ, t, j, hsol, h0, hp, hs, heq⟩
      exact ⟨E_dom, φ, t, j, hsol, h0.trans hrr, hp, hs, heq⟩
  have hβ_anti : ∀ {r s₁ s₂ : ℝ}, 0 ≤ r → s₁ ≤ s₂ → β r s₂ ≤ β r s₁ := by
    intro r s₁ s₂ hr hss
    rcases (S r s₂).eq_empty_or_nonempty with hemp | hne
    · simp only [β, hemp, Real.sSup_empty]
      exact (hβ_bounds hr).1
    · refine csSup_le_csSup (hBdd hr) hne ?_
      rintro d ⟨E_dom, φ, t, j, hsol, h0, hp, hs, heq⟩
      exact ⟨E_dom, φ, t, j, hsol, h0, hp, hss.trans hs, heq⟩
  refine ⟨β, ⟨fun s _ ↦ ⟨fun r hr ↦ (hβ_bounds hr).1, fun a ha b _ hab ↦ hβ_mono ha hab, ?_⟩,
      fun r hr ↦ ⟨fun a _ b _ hab ↦ hβ_anti hr hab, ?_⟩⟩, ?_⟩
  · have hα_lim : Filter.Tendsto α (𝓝[>] 0) (𝓝 0) := by
      simpa [hα.isClassK.map_zero] using (hα.isClassK.continuousOn 0 le_rfl).tendsto.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    exact squeeze_zero'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ_bounds (Set.mem_Ioi.mp hr).le).1)
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ_bounds (Set.mem_Ioi.mp hr).le).2) hα_lim
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine ⟨0, fun s _ ↦ ?_⟩
      have h0 : β 0 s = 0 := le_antisymm
        (by simpa [hα.isClassK.map_zero] using (hβ_bounds le_rfl).2) (hβ_bounds le_rfl).1
      simpa [h0] using hε
    · obtain ⟨T, _, hT⟩ := hattr (ε / 2) (half_pos hε) r hr_pos
      refine ⟨T, fun s hs ↦ ?_⟩
      have hle : β r s ≤ ε / 2 := by
        rcases (S r s).eq_empty_or_nonempty with hemp | hne
        · simp [β, hemp, (half_pos hε).le]
        · refine csSup_le hne fun d ⟨E_dom, φ, t, j, hsol, h0, hp, hts, heq⟩ ↦ ?_
          rw [heq]; exact hT hsol h0 hp (hs.trans hts)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ_bounds hr).1]
      linarith
  · intro E_dom φ hsol _ _ t j hp
    have hd : Metric.infDist (φ (t, j)) A ∈ S (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) :=
      ⟨E_dom, φ, t, j, hsol, le_rfl, hp, le_rfl, rfl⟩
    exact le_csSup (hBdd Metric.infDist_nonneg) hd

/-- Converse class-$\mathcal{KL}$ characterization: a global relaxed class-$\mathcal{KL}$ bound
implies uniform global pre-asymptotic stability (`IsUGpAS`). -/
theorem IsKLStableOn.isUGpAS_of_univ {H : HybridInclusion E} {A : Set E}
    (h : H.IsKLStableOn A Set.univ) : H.IsUGpAS A := by
  obtain ⟨β, hβ, hbound⟩ := h
  obtain ⟨α, hα, hα_ge⟩ := exists_isClassKInf_ge (f := fun r ↦ β r 0)
    (fun r hr ↦ hβ.nonneg hr le_rfl) (hβ.monotoneOn_left le_rfl) (hβ.tendsto_zero_left le_rfl)
  refine ⟨⟨α, hα, fun E_dom φ hsol t j hp ↦ ?_⟩, fun δ hδ r hr ↦ ?_⟩
  · have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
    have ht0 : 0 ≤ t + (j : ℝ) :=
      add_nonneg (hsol.isHybridTimeDomain.nonneg_of_mem hp) (Nat.cast_nonneg j)
    calc
      Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) :=
        hbound hsol h0 (Set.mem_univ _) hp
      _ ≤ β (Metric.infDist (φ (0, 0)) A) 0 :=
        hβ.anti_right Metric.infDist_nonneg le_rfl ht0
      _ ≤ α (Metric.infDist (φ (0, 0)) A) := hα_ge _ Metric.infDist_nonneg
  · obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_atTop_right hr.le) δ hδ
    refine ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1),
      fun E_dom φ hsol h0_le t j hp hT ↦ ?_⟩
    have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
    have hT₁_le : T₁ ≤ max T₁ 1 := le_max_left T₁ 1
    have hT₁_nonneg : 0 ≤ max T₁ 1 := zero_le_one.trans (le_max_right T₁ 1)
    have hβ_lt : β r (max T₁ 1) < δ := by
      have h1 := hT₁ (max T₁ 1) hT₁_le
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg hr.le hT₁_nonneg)] at h1
    exact (hbound hsol h0 (Set.mem_univ _) hp).trans
      ((hβ.le_of_le_of_ge Metric.infDist_nonneg h0_le hT₁_nonneg hT).trans hβ_lt.le)

/-- Characterization of UGpAS: `IsUGpAS` is equivalent to `IsKLStableOn H A Set.univ`. -/
theorem isUGpAS_iff_isKLStableOn_univ {H : HybridInclusion E} {A : Set E} :
    H.IsUGpAS A ↔ H.IsKLStableOn A Set.univ :=
  ⟨IsUGpAS.isKLStableOn_univ, IsKLStableOn.isUGpAS_of_univ⟩

/-- The *basin of pre-attraction* of `A ⊆ E` for `H`: initial states `ζ ∈ E` from which every
solution `(E_dom, φ)` of `H` is bounded and, whenever `E_dom` is complete, converges to `A`
(`Metric.infDist (φ (t, j)) A → 0`) as `t + j → ∞`. -/
def basinOfPreAttraction (H : HybridInclusion E) (A : Set E) : Set E :=
  {ζ : E | ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
    (0, 0) ∈ E_dom → φ (0, 0) = ζ →
    Bornology.IsBounded (φ '' E_dom) ∧
      (IsCompleteHybridTimeDomain E_dom →
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε)}

lemma basinOfPreAttraction_def (H : HybridInclusion E) (A : Set E) :
    H.basinOfPreAttraction A =
      {ζ : E | ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) = ζ →
        Bornology.IsBounded (φ '' E_dom) ∧
          (IsCompleteHybridTimeDomain E_dom →
            ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
              (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε)} := rfl

@[simp, grind =] lemma mem_basinOfPreAttraction_iff {H : HybridInclusion E} {A : Set E} {ζ : E} :
    ζ ∈ H.basinOfPreAttraction A ↔
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) = ζ →
        Bornology.IsBounded (φ '' E_dom) ∧
          (IsCompleteHybridTimeDomain E_dom →
            ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
              (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε) := Iff.rfl

/-- Forward invariance of `basinOfPreAttraction` when `H` is closed under hybrid solution
concatenation. -/
theorem isForwardInvariant_basinOfPreAttraction_of_concat {H : HybridInclusion E} {A : Set E}
    (hconcat : ∀ ⦃E₁ E₂ : Set (ℝ × ℕ)⦄ ⦃φ ψ : ℝ × ℕ → E⦄,
      H.IsSolution E₁ φ → H.IsSolution E₂ ψ →
      ∀ ⦃t₀ : ℝ⦄ ⦃j₀ : ℕ⦄, (t₀, j₀) ∈ E₁ → (0, 0) ∈ E₂ → ψ (0, 0) = φ (t₀, j₀) →
      ∃ (E_cat : Set (ℝ × ℕ)) (χ : ℝ × ℕ → E),
        H.IsSolution E_cat χ ∧ (0, 0) ∈ E_cat ∧ χ (0, 0) = φ (0, 0) ∧
        (∀ ⦃s : ℝ⦄ ⦃k : ℕ⦄, (s, k) ∈ E₂ →
          (t₀ + s, j₀ + k) ∈ E_cat ∧ χ (t₀ + s, j₀ + k) = ψ (s, k)) ∧
        (IsCompleteHybridTimeDomain E₂ → IsCompleteHybridTimeDomain E_cat)) :
    H.IsForwardInvariant (H.basinOfPreAttraction A) := by
  intro E₁ φ hφ h0₁ hinit ⟨t₀, j₀⟩ ht₀ E₂ ψ hψ h0₂ heq
  obtain ⟨E_cat, χ, hχ, h0_cat, hχ0, hmap, hcomp⟩ := hconcat hφ hψ ht₀ h0₂ heq
  have hbas := hinit hχ h0_cat hχ0
  refine ⟨hbas.1.subset (fun x ⟨⟨s, k⟩, hs₂, hx⟩ ↦ ?_), fun hcomp₂ ε hε ↦ ?_⟩
  · obtain ⟨hmem, hχ_eq⟩ := hmap hs₂
    exact ⟨(t₀ + s, j₀ + k), hmem, by rw [hχ_eq, hx]⟩
  · obtain ⟨T, hT⟩ := hbas.2 (hcomp hcomp₂) ε hε
    refine ⟨T - (t₀ + (j₀ : ℝ)), fun s k hs₂ hsk ↦ ?_⟩
    obtain ⟨hmem, hχ_eq⟩ := hmap hs₂
    rw [← hχ_eq]
    refine hT hmem ?_
    push_cast; linarith

/-- Under global UGpAS for a nonempty bounded set `A`, the basin of pre-attraction equals
`Set.univ`. -/
theorem basinOfPreAttraction_eq_univ_of_isUGpAS {H : HybridInclusion E} {A : Set E}
    (h : H.IsUGpAS A) (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    H.basinOfPreAttraction A = Set.univ := by
  ext ζ
  simp only [Set.mem_univ, iff_true, mem_basinOfPreAttraction_iff]
  intro E_dom φ hsol _ hinit
  obtain ⟨α, _, hstab⟩ := h.isUniformlyGloballyStable
  have hattr := h.isUniformlyGloballyPreAttractive
  refine ⟨?_, fun _ ε hε ↦ ?_⟩
  · have ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall a₀
    refine (Metric.isBounded_closedBall (x := a₀)
      (r := α (Metric.infDist ζ A) + 1 + R)).subset ?_
    rintro x ⟨⟨t, j⟩, hp, rfl⟩
    have hlt : Metric.infDist (φ (t, j)) A < α (Metric.infDist ζ A) + 1 :=
      lt_of_le_of_lt ((hstab hsol hp).trans_eq (by rw [hinit])) (by linarith)
    obtain ⟨a, haA, hxa⟩ := (Metric.infDist_lt_iff hA_ne).mp hlt
    have haR : dist a a₀ ≤ R := Metric.mem_closedBall.mp (hR haA)
    exact Metric.mem_closedBall.mpr ((dist_triangle (φ (t, j)) a a₀).trans (by linarith))
  · obtain ⟨T, _, hT⟩ := hattr (ε / 2) (half_pos hε) (max (Metric.infDist ζ A) 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    refine ⟨T, fun t j hp htj ↦ ?_⟩
    exact (hT hsol (by rw [hinit]; exact le_max_left _ _) hp htj).trans_lt (half_lt_self hε)

/-- Under global UGpAS for a nonempty bounded set `A`, `basinOfPreAttraction` is forward invariant.
-/
theorem isForwardInvariant_basinOfPreAttraction_of_isUGpAS {H : HybridInclusion E} {A : Set E}
    (h : H.IsUGpAS A) (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    H.IsForwardInvariant (H.basinOfPreAttraction A) := by
  rw [basinOfPreAttraction_eq_univ_of_isUGpAS h hA_ne hA_bdd]
  exact isForwardInvariant_univ H

/-- Deterministic hybrid systems satisfy forward invariance of `basinOfPreAttraction` whenever
hybrid solutions admit forward concatenation. -/
theorem isForwardInvariant_basinOfPreAttraction_ofDeterministic {C D : Set E} {f g : E → E}
    (hconcat : ∀ ⦃E₁ E₂ : Set (ℝ × ℕ)⦄ ⦃φ ψ : ℝ × ℕ → E⦄,
      (HybridInclusion.ofDeterministic C f D g).IsSolution E₁ φ →
      (HybridInclusion.ofDeterministic C f D g).IsSolution E₂ ψ →
      ∀ ⦃t₀ : ℝ⦄ ⦃j₀ : ℕ⦄, (t₀, j₀) ∈ E₁ → (0, 0) ∈ E₂ → ψ (0, 0) = φ (t₀, j₀) →
      ∃ (E_cat : Set (ℝ × ℕ)) (χ : ℝ × ℕ → E),
        (HybridInclusion.ofDeterministic C f D g).IsSolution E_cat χ ∧ (0, 0) ∈ E_cat ∧
        χ (0, 0) = φ (0, 0) ∧
        (∀ ⦃s : ℝ⦄ ⦃k : ℕ⦄, (s, k) ∈ E₂ →
          (t₀ + s, j₀ + k) ∈ E_cat ∧ χ (t₀ + s, j₀ + k) = ψ (s, k)) ∧
        (IsCompleteHybridTimeDomain E₂ → IsCompleteHybridTimeDomain E_cat))
    (A : Set E) :
    (HybridInclusion.ofDeterministic C f D g).IsForwardInvariant
      ((HybridInclusion.ofDeterministic C f D g).basinOfPreAttraction A) :=
  isForwardInvariant_basinOfPreAttraction_of_concat hconcat

end StabilityPredicates

section LyapunovUGpAS

/-- Positive definiteness on `[0, ∞)`: continuous on `[0, ∞)`, `ρ 0 = 0`, and `0 < ρ r` for
`0 < r`. -/
def IsPosDefScalar (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < ρ r

lemma isPosDefScalar_def (ρ : ℝ → ℝ) :
    IsPosDefScalar ρ = (ContinuousOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < ρ r) :=
  rfl

@[simp, grind =] lemma isPosDefScalar_iff {ρ : ℝ → ℝ} :
    IsPosDefScalar ρ ↔ ContinuousOn ρ (Set.Ici 0) ∧ ρ 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < ρ r :=
  Iff.rfl

lemma IsPosDefScalar.nonneg {ρ : ℝ → ℝ} (h : IsPosDefScalar ρ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ρ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact h.2.1.symm.le
  · exact (h.2.2 r hpos).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `V : E → ℝ` is a *Lyapunov certificate for UGpAS* of `A ⊆ E` for `H` if it satisfies
a $\mathcal{K}_\infty$ sandwich in `Metric.infDist · A`, decays along flows at rate `-ρ` on `C`,
and decays across jumps at rate `-ρ` on `D`. -/
def IsLyapunovUGpAS (H : HybridInclusion E) (A : Set E) (V : E → ℝ) : Prop :=
  ∃ α₁ α₂ ρ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ IsPosDefScalar ρ ∧
    (∀ x : E, α₁ (Metric.infDist x A) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x A)) ∧
    (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j : ℕ⦄, t₁ ≤ t₂ → (t₁, j) ∈ E_dom → (t₂, j) ∈ E_dom →
        V (φ (t₂, j)) - V (φ (t₁, j)) ≤ -∫ t in t₁..t₂, ρ (Metric.infDist (φ (t, j)) A)) ∧
    (∀ ⦃x xPlus : E⦄, x ∈ H.jumpSet → xPlus ∈ H.jumpMap x → V xPlus - V x ≤ -ρ (Metric.infDist x A))

lemma isLyapunovUGpAS_def (H : HybridInclusion E) (A : Set E) (V : E → ℝ) :
    H.IsLyapunovUGpAS A V =
      (∃ α₁ α₂ ρ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ IsPosDefScalar ρ ∧
        (∀ x : E, α₁ (Metric.infDist x A) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x A)) ∧
        (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j : ℕ⦄, t₁ ≤ t₂ → (t₁, j) ∈ E_dom → (t₂, j) ∈ E_dom →
            V (φ (t₂, j)) - V (φ (t₁, j)) ≤ -∫ t in t₁..t₂, ρ (Metric.infDist (φ (t, j)) A)) ∧
        (∀ ⦃x xPlus : E⦄, x ∈ H.jumpSet → xPlus ∈ H.jumpMap x →
          V xPlus - V x ≤ -ρ (Metric.infDist x A))) := rfl

@[simp, grind =] lemma isLyapunovUGpAS_iff {H : HybridInclusion E} {A : Set E} {V : E → ℝ} :
    H.IsLyapunovUGpAS A V ↔
      ∃ α₁ α₂ ρ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ IsPosDefScalar ρ ∧
        (∀ x : E, α₁ (Metric.infDist x A) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x A)) ∧
        (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
          ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j : ℕ⦄, t₁ ≤ t₂ → (t₁, j) ∈ E_dom → (t₂, j) ∈ E_dom →
            V (φ (t₂, j)) - V (φ (t₁, j)) ≤ -∫ t in t₁..t₂, ρ (Metric.infDist (φ (t, j)) A)) ∧
        (∀ ⦃x xPlus : E⦄, x ∈ H.jumpSet → xPlus ∈ H.jumpMap x →
          V xPlus - V x ≤ -ρ (Metric.infDist x A)) := Iff.rfl

private lemma invClassKInf_le_of_le {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ α y) : invClassKInf α hα x ≤ y := by
  simpa [invClassKInf_apply hα hy] using
    (invClassKInf_strictMonoOn hα).monotoneOn hx (hα.isClassK.nonneg hy) hle

private lemma isUniformlyGloballyStable_of_lyapunov {H : HybridInclusion E} {A : Set E}
    {α₁ α₂ : ℝ → ℝ} (Vfun : E → ℝ) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hsand : ∀ x : E, α₁ (Metric.infDist x A) ≤ Vfun x ∧ Vfun x ≤ α₂ (Metric.infDist x A))
    (hanti : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
        t₁ ≤ t₂ → j₁ ≤ j₂ → Vfun (φ (t₂, j₂)) ≤ Vfun (φ (t₁, j₁))) :
    H.IsUniformlyGloballyStable A := by
  refine ⟨fun r ↦ invClassKInf α₁ hα₁ (α₂ r), ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun E_dom φ hsol t j hp ↦ ?_⟩
  · exact (isClassKInf_invClassKInf hα₁).isClassK.continuousOn.comp
      hα₂.isClassK.continuousOn fun _ hx ↦ hα₂.isClassK.nonneg hx
  · simp [hα₂.isClassK.map_zero, invClassKInf_zero]
  · intro a ha b hb hab
    exact (invClassKInf_strictMonoOn hα₁) (hα₂.isClassK.nonneg ha) (hα₂.isClassK.nonneg hb)
      (hα₂.isClassK.strictMonoOn ha hb hab)
  · exact (isClassKInf_invClassKInf hα₁).tendsto_atTop.comp hα₂.tendsto_atTop
  · have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
    have hV : Vfun (φ (t, j)) ≤ Vfun (φ (0, 0)) :=
      hanti hsol h0 hp (hsol.isHybridTimeDomain.nonneg_of_mem hp) (Nat.zero_le j)
    exact le_invClassKInf_of_le hα₁ Metric.infDist_nonneg
      (hα₂.isClassK.nonneg Metric.infDist_nonneg)
      ((hsand (φ (t, j))).1.trans (hV.trans (hsand (φ (0, 0))).2))

private lemma exists_pos_min_on_band {α₁ α₂ ρ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁)
    (hα₂ : ODE.IsClassKInf α₂) (hρ : IsPosDefScalar ρ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ η > (0 : ℝ), ∀ d ∈ Set.Icc (invClassKInf α₂ hα₂ (α₁ (min δ r)))
      (invClassKInf α₁ hα₁ (α₂ r)), η ≤ ρ d := by
  have hc₀ : 0 < α₁ (min δ r) := hα₁.isClassK.pos (lt_min hδ hr)
  have hlo : 0 < invClassKInf α₂ hα₂ (α₁ (min δ r)) := by
    rw [← invClassKInf_zero hα₂]; exact invClassKInf_strictMonoOn hα₂ le_rfl hc₀.le hc₀
  rcases lt_or_ge (invClassKInf α₁ hα₁ (α₂ r)) (invClassKInf α₂ hα₂ (α₁ (min δ r))) with
    hra | har
  · exact ⟨1, zero_lt_one, fun d hd ↦ False.elim (by linarith [hd.1, hd.2])⟩
  · obtain ⟨dmin, hdmin, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨invClassKInf α₂ hα₂ (α₁ (min δ r)), le_rfl, har⟩
      (hρ.1.mono fun _ hx ↦ hlo.le.trans hx.1)
    exact ⟨ρ dmin, hρ.2.2 dmin (hlo.trans_le hdmin.1), fun d hd ↦ hmin hd⟩

/-- Window-decay Lyapunov UGpAS theorem (covering sampled-data and timer-resetting hybrid systems
where flow or jump decay is only nonincreasing pointwise and strict over every hybrid window
`Δ > 0`). -/
theorem isUGpAS_of_nonincreasing_window_lyapunov {H : HybridInclusion E} {A : Set E} {V : E → ℝ}
    {α₁ α₂ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hsand : ∀ x : E, α₁ (Metric.infDist x A) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x A))
    (hflow_mono : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j : ℕ⦄, t₁ ≤ t₂ → (t₁, j) ∈ E_dom → (t₂, j) ∈ E_dom →
        V (φ (t₂, j)) ≤ V (φ (t₁, j)))
    (hjump_mono : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
        V (φ (t, j + 1)) ≤ V (φ (t, j)))
    (hwindow : ∃ Δ > (0 : ℝ), ∃ ρ : ℝ → ℝ, IsPosDefScalar ρ ∧
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
        ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
          t₁ ≤ t₂ → j₁ ≤ j₂ → t₁ + (j₁ : ℝ) + Δ ≤ t₂ + (j₂ : ℝ) →
          t₂ + (j₂ : ℝ) ≤ t₁ + (j₁ : ℝ) + Δ + 1 →
          V (φ (t₂, j₂)) ≤ V (φ (t₁, j₁)) - ρ (Metric.infDist (φ (t₁, j₁)) A)) :
    H.IsUGpAS A := by
  classical
  have hanti : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
        t₁ ≤ t₂ → j₁ ≤ j₂ → V (φ (t₂, j₂)) ≤ V (φ (t₁, j₁)) :=
    fun _ φ hsol _ _ _ _ ht₁ ht₂ ht hj ↦
      Dynamics.IsHybridTimeDomain.antitone_along hsol.isHybridTimeDomain (f := fun p ↦ V (φ p))
        (fun j a b hab ha hb ↦ hflow_mono hsol hab ha hb)
        (fun t j ht₁' ht₂' ↦ hjump_mono hsol ht₁' ht₂') ht₁ ht₂ ht hj
  refine ⟨isUniformlyGloballyStable_of_lyapunov V hα₁ hα₂ hsand hanti, ?_⟩
  obtain ⟨Δ, hΔ, ρ, hρ, hwin⟩ := hwindow
  intro δ hδ r hr
  let δ₀ : ℝ := min δ r
  have hδ₀ : 0 < δ₀ := lt_min hδ hr
  have hV_top : 0 ≤ α₂ r := hα₂.isClassK.nonneg hr.le
  let c₀ : ℝ := α₁ δ₀
  have hc₀_pos : 0 < c₀ := hα₁.isClassK.pos hδ₀
  obtain ⟨η, hη_pos, hη_le⟩ := exists_pos_min_on_band hα₁ hα₂ hρ hδ hr
  obtain ⟨N, hN⟩ := exists_nat_gt (α₂ r / η)
  refine ⟨((N + 1 : ℕ) : ℝ) * (Δ + 1), by positivity, fun E_dom φ hsol h0_le t j hp hT ↦ ?_⟩
  have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
  by_contra hnot
  have hV_end : c₀ ≤ V (φ (t, j)) :=
    (hα₁.isClassK.monotoneOn hδ₀.le Metric.infDist_nonneg
      ((min_le_left _ _).trans_lt (lt_of_not_ge hnot)).le).trans (hsand (φ (t, j))).1
  have hstep_chain : ∀ n : ℕ, (n : ℝ) * (Δ + 1) ≤ t + (j : ℝ) →
      ∃ (tₙ : ℝ) (jₙ : ℕ), (tₙ, jₙ) ∈ E_dom ∧ tₙ ≤ t ∧ jₙ ≤ j ∧
        (n : ℝ) * Δ ≤ tₙ + (jₙ : ℝ) ∧ tₙ + (jₙ : ℝ) ≤ (n : ℝ) * (Δ + 1) ∧
        V (φ (tₙ, jₙ)) ≤ V (φ (0, 0)) - (n : ℝ) * η := by
    intro n
    induction n with
    | zero =>
      intro _; exact ⟨0, 0, h0, hsol.isHybridTimeDomain.nonneg_of_mem hp, Nat.zero_le j,
        by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn_le
      have hn_prev : (n : ℝ) * (Δ + 1) ≤ t + (j : ℝ) :=
        (mul_le_mul_of_nonneg_right (by norm_cast; omega) (by linarith)).trans hn_le
      obtain ⟨tₙ, jₙ, htₙ, htₙt, hjₙj, _, htₙ_hi, hVₙ⟩ := ih hn_prev
      have hspan : tₙ + (jₙ : ℝ) + Δ ≤ t + (j : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) * (Δ + 1) = (n : ℝ) * (Δ + 1) + Δ + 1 := by push_cast; ring
        linarith
      obtain ⟨s, k, hsk, htₙs, hst, hjₙk, hkj, hsk_lo, hsk_hi⟩ :=
        Dynamics.IsHybridTimeDomain.exists_step_le_add hsol.isHybridTimeDomain
          htₙ hp htₙt hjₙj hΔ hspan
      have ha_le : invClassKInf α₂ hα₂ c₀ ≤ Metric.infDist (φ (tₙ, jₙ)) A :=
        invClassKInf_le_of_le hα₂ hc₀_pos.le Metric.infDist_nonneg
          (((hV_end.trans (hanti hsol hsk hp hst hkj)).trans
            (hanti hsol htₙ hsk htₙs hjₙk)).trans (hsand (φ (tₙ, jₙ))).2)
      have hd_le_R : Metric.infDist (φ (tₙ, jₙ)) A ≤ invClassKInf α₁ hα₁ (α₂ r) :=
        le_invClassKInf_of_le hα₁ Metric.infDist_nonneg hV_top ((hsand (φ (tₙ, jₙ))).1.trans
          ((hanti hsol h0 htₙ (hsol.isHybridTimeDomain.nonneg_of_mem htₙ) (Nat.zero_le jₙ)).trans
            ((hsand (φ (0, 0))).2.trans
              (hα₂.isClassK.monotoneOn Metric.infDist_nonneg hr.le h0_le))))
      have hdec := hwin hsol htₙ hsk htₙs hjₙk hsk_lo hsk_hi
      have hη_n : η ≤ ρ (Metric.infDist (φ (tₙ, jₙ)) A) := hη_le _ ⟨ha_le, hd_le_R⟩
      have hc1 : ((n + 1 : ℕ) : ℝ) * Δ = (n : ℝ) * Δ + Δ := by push_cast; ring
      have hc2 : ((n + 1 : ℕ) : ℝ) * (Δ + 1) = (n : ℝ) * (Δ + 1) + Δ + 1 := by push_cast; ring
      have hc3 : ((n + 1 : ℕ) : ℝ) * η = (n : ℝ) * η + η := by push_cast; ring
      exact ⟨s, k, hsk, hst, hkj, by linarith, by linarith, by linarith⟩
  obtain ⟨tN, jN, _, _, _, _, _, hVN⟩ := hstep_chain (N + 1) hT
  have hV0_le : V (φ (0, 0)) ≤ α₂ r :=
    (hsand (φ (0, 0))).2.trans (hα₂.isClassK.monotoneOn Metric.infDist_nonneg hr.le h0_le)
  have hVN_nonneg : 0 ≤ V (φ (tN, jN)) :=
    (hα₁.isClassK.nonneg Metric.infDist_nonneg).trans (hsand (φ (tN, jN))).1
  have hN_mul : α₂ r < ((N + 1 : ℕ) : ℝ) * η := by
    have h2 : α₂ r < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN
    have h3 : (N : ℝ) * η ≤ ((N + 1 : ℕ) : ℝ) * η := by push_cast; nlinarith [hη_pos]
    linarith
  linarith

/-- Strict hybrid Lyapunov UGpAS theorem: a Lyapunov certificate `H.IsLyapunovUGpAS A V` implies
`H.IsUGpAS A`. -/
theorem isUGpAS_of_lyapunov {H : HybridInclusion E} {A : Set E} {V : E → ℝ}
    (hV : H.IsLyapunovUGpAS A V) : H.IsUGpAS A := by
  obtain ⟨α₁, α₂, ρ, hα₁, hα₂, hρ, hsand, hflow, hjump⟩ := hV
  have hflow_mono : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j : ℕ⦄, t₁ ≤ t₂ → (t₁, j) ∈ E_dom → (t₂, j) ∈ E_dom →
        V (φ (t₂, j)) ≤ V (φ (t₁, j)) := fun E_dom φ hsol t₁ t₂ j h12 ht₁ ht₂ ↦ by
    have hi : 0 ≤ ∫ t in t₁..t₂, ρ (Metric.infDist (φ (t, j)) A) :=
      intervalIntegral.integral_nonneg h12 fun _ _ ↦ hρ.nonneg Metric.infDist_nonneg
    linarith [hflow hsol h12 ht₁ ht₂]
  have hjump_mono : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
        V (φ (t, j + 1)) ≤ V (φ (t, j)) := fun _ φ hsol t j htj htj1 ↦ by
    linarith [hjump (hsol.mem_jumpSet htj htj1) (hsol.mem_jumpMap htj htj1),
      hρ.nonneg (Metric.infDist_nonneg (x := φ (t, j)) (s := A))]
  have hanti : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
        t₁ ≤ t₂ → j₁ ≤ j₂ → V (φ (t₂, j₂)) ≤ V (φ (t₁, j₁)) :=
    fun _ φ hsol _ _ _ _ ht₁ ht₂ ht hj ↦
      Dynamics.IsHybridTimeDomain.antitone_along hsol.isHybridTimeDomain (f := fun p ↦ V (φ p))
        (fun j a b hab ha hb ↦ hflow_mono hsol hab ha hb)
        (fun t j ht₁' ht₂' ↦ hjump_mono hsol ht₁' ht₂') ht₁ ht₂ ht hj
  refine ⟨isUniformlyGloballyStable_of_lyapunov V hα₁ hα₂ hsand hanti, ?_⟩
  intro δ hδ r hr
  let δ₀ : ℝ := min δ r; have hδ₀ : 0 < δ₀ := lt_min hδ hr
  have hV_top : 0 ≤ α₂ r := hα₂.isClassK.nonneg hr.le
  let c₀ : ℝ := α₁ δ₀; have hc₀_pos : 0 < c₀ := hα₁.isClassK.pos hδ₀
  obtain ⟨η, hη_pos, hη_le⟩ := exists_pos_min_on_band hα₁ hα₂ hρ hδ hr
  refine ⟨max ((α₂ r / η + 1) * 2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun E_dom φ hsol h0_le t j hp hT ↦ ?_⟩
  have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
  by_contra hnot
  have hV_end : c₀ ≤ V (φ (t, j)) :=
    (hα₁.isClassK.monotoneOn hδ₀.le Metric.infDist_nonneg
      ((min_le_left _ _).trans_lt (lt_of_not_ge hnot)).le).trans (hsand (φ (t, j))).1
  obtain ⟨τ, hτ0, hτj, hstep, htrunc⟩ := hsol.isHybridTimeDomain.exists_truncation_of_mem hp
  have hmem_Icc : ∀ ⦃s : ℝ⦄ ⦃m : ℕ⦄, m ≤ j → s ∈ Set.Icc (τ m) (τ (m + 1)) → (s, m) ∈ E_dom :=
    fun {s m} hm hs ↦ by
      have h1 : (s, m) ∈ ⋃ q ≤ j, Set.Icc (τ q) (τ (q + 1)) ×ˢ {q} :=
        Set.mem_iUnion₂.mpr ⟨m, hm, hs, rfl⟩
      rw [← htrunc] at h1; exact h1.1
  have hτ_le_t : ∀ m ≤ j + 1, τ m ≤ t := fun m hm ↦ by
    have hτ_mono : ∀ ⦃p q : ℕ⦄, p ≤ q → q ≤ j + 1 → τ p ≤ τ q := fun p q hpq hq ↦ by
      induction hpq with
      | refl => exact le_rfl
      | @step q _ ih =>
        exact (ih (Nat.le_of_succ_le hq)).trans (hstep q (Nat.le_of_succ_le_succ hq))
    exact (hτ_mono hm le_rfl).trans_eq hτj
  have hd_band : ∀ ⦃s : ℝ⦄ ⦃m : ℕ⦄, (s, m) ∈ E_dom → s ≤ t → m ≤ j →
      Metric.infDist (φ (s, m)) A ∈ Set.Icc (invClassKInf α₂ hα₂ c₀) (invClassKInf α₁ hα₁ (α₂ r)) :=
    fun s m hsm hst hmj ↦
      ⟨invClassKInf_le_of_le hα₂ hc₀_pos.le Metric.infDist_nonneg
          ((hV_end.trans (hanti hsol hsm hp hst hmj)).trans (hsand (φ (s, m))).2),
        le_invClassKInf_of_le hα₁ Metric.infDist_nonneg hV_top ((hsand (φ (s, m))).1.trans
          ((hanti hsol h0 hsm (hsol.isHybridTimeDomain.nonneg_of_mem hsm) (Nat.zero_le m)).trans
            ((hsand (φ (0, 0))).2.trans
              (hα₂.isClassK.monotoneOn Metric.infDist_nonneg hr.le h0_le))))⟩
  have hslice_decay : ∀ m ≤ j,
      V (φ (τ (m + 1), m)) - V (φ (τ m, m)) ≤ -η * (τ (m + 1) - τ m) := fun m hm ↦ by
    have hl := hmem_Icc hm ⟨le_rfl, hstep m hm⟩
    have hr' := hmem_Icc hm ⟨hstep m hm, le_rfl⟩
    have hcont : ContinuousOn (fun s ↦ ρ (Metric.infDist (φ (s, m)) A))
        (Set.Icc (τ m) (τ (m + 1))) :=
      hρ.1.comp ((Metric.continuous_infDist_pt A).continuousOn.comp
        (hsol.isHybridArc.continuousOn_Icc_of_mem hl hr') (fun _ _ ↦ Set.mem_univ _))
        (fun _ _ ↦ Metric.infDist_nonneg)
    have hmono := intervalIntegral.integral_mono_on (hstep m hm)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable_of_Icc (hstep m hm)) fun s hs ↦
        hη_le _ (hd_band (hmem_Icc hm hs) (hs.2.trans (hτ_le_t (m + 1) (Nat.succ_le_succ hm))) hm)
    have hconst : ∫ _ in (τ m)..(τ (m + 1)), η = η * (τ (m + 1) - τ m) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith [hflow hsol (hstep m hm) hl hr']
  have hchain : ∀ m ≤ j,
      V (φ (τ (m + 1), m)) ≤ V (φ (0, 0)) - η * (τ (m + 1) - τ 0 + (m : ℝ)) := by
    intro m; induction m with
    | zero =>
      intro _; have hslice := hslice_decay 0 (Nat.zero_le j)
      rw [hτ0] at hslice ⊢; simp only [Nat.cast_zero, add_zero, sub_zero]; linarith
    | succ m ih =>
      intro hm; have hm_j : m ≤ j := Nat.le_of_succ_le hm; have ih_m := ih hm_j
      have hm1 := hmem_Icc hm_j ⟨hstep m hm_j, le_rfl⟩
      have hm2 := hmem_Icc hm ⟨le_rfl, hstep (m + 1) hm⟩
      have hjump_d : V (φ (τ (m + 1), m + 1)) - V (φ (τ (m + 1), m)) ≤ -η := by
        linarith [hjump (hsol.mem_jumpSet hm1 hm2) (hsol.mem_jumpMap hm1 hm2),
          hη_le _ (hd_band hm1 (hτ_le_t (m + 1) (Nat.succ_le_succ hm_j)) hm_j)]
      have hslice := hslice_decay (m + 1) hm
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
  have hfin := hchain j le_rfl; rw [hτj, hτ0, sub_zero] at hfin
  have hV0_le : V (φ (0, 0)) ≤ α₂ r :=
    (hsand (φ (0, 0))).2.trans (hα₂.isClassK.monotoneOn Metric.infDist_nonneg hr.le h0_le)
  have hVj_nonneg : 0 ≤ V (φ (t, j)) :=
    (hα₁.isClassK.nonneg Metric.infDist_nonneg).trans (hsand (φ (t, j))).1
  have hT_lt : α₂ r / η < t + (j : ℝ) := by
    have h2 : (α₂ r / η + 1) * 2 ≤ t + (j : ℝ) := (le_max_left _ _).trans hT
    linarith [div_nonneg hV_top hη_pos.le]
  have hmul : α₂ r < η * (t + (j : ℝ)) := by
    calc α₂ r = η * (α₂ r / η) := by field_simp [hη_pos.ne']
      _ < η * (t + (j : ℝ)) := mul_lt_mul_of_pos_left hT_lt hη_pos
  linarith

/-- Fréchet-derivative variant of `isUGpAS_of_nonincreasing_window_lyapunov` for smooth Lyapunov
functions `V` along `H.IsSolution`. -/
theorem isUGpAS_of_fderiv_nonpos_window_lyapunov {H : HybridInclusion E} {A : Set E} {V : E → ℝ}
    {α₁ α₂ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hsand : ∀ x : E, α₁ (Metric.infDist x A) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x A))
    (hV_diff : Differentiable ℝ V)
    (hflow_fderiv : ∀ x ∈ H.flowSet, ∀ v ∈ H.flowMap x, fderiv ℝ V x v ≤ 0)
    (hjump_mono : ∀ ⦃x xPlus : E⦄, x ∈ H.jumpSet → xPlus ∈ H.jumpMap x → V xPlus ≤ V x)
    (hwindow : ∃ Δ > (0 : ℝ), ∃ ρ : ℝ → ℝ, IsPosDefScalar ρ ∧
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsSolution E_dom φ →
        ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
          t₁ ≤ t₂ → j₁ ≤ j₂ → t₁ + (j₁ : ℝ) + Δ ≤ t₂ + (j₂ : ℝ) →
          t₂ + (j₂ : ℝ) ≤ t₁ + (j₁ : ℝ) + Δ + 1 →
          V (φ (t₂, j₂)) ≤ V (φ (t₁, j₁)) - ρ (Metric.infDist (φ (t₁, j₁)) A)) :
    H.IsUGpAS A := by
  refine isUGpAS_of_nonincreasing_window_lyapunov hα₁ hα₂ hsand ?_ ?_ hwindow
  · intro E_dom φ hsol t₁ t₂ j h12 ht₁ ht₂
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hIoo := hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ht₁ ht₂ hlt
      have hcont : ContinuousOn (fun t ↦ V (φ (t, j))) (Set.Icc t₁ t₂) :=
        hV_diff.continuous.continuousOn.comp (hsol.isHybridArc.continuousOn_Icc_of_mem ht₁ ht₂)
          (fun _ _ ↦ Set.mem_univ _)
      have hstep : ∀ t ∈ Set.Ioo t₁ t₂,
          ∃ v' : ℝ, HasDerivAt (fun s ↦ V (φ (s, j))) v' t ∧ v' ≤ 0 := fun t ht ↦ by
        obtain ⟨v, hv, hderiv⟩ := hsol.exists_hasDerivAt (hIoo ht)
        exact ⟨fderiv ℝ V (φ (t, j)) v, (hV_diff (φ (t, j))).hasFDerivAt.comp_hasDerivAt t hderiv,
          hflow_fderiv _ (hsol.mem_flowSet (hIoo ht)) v hv⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s ↦ V (φ (s, j))) hlt hcont
        fun t ht ↦ (hstep t ht).choose_spec.1.differentiableAt.differentiableWithinAt
      obtain ⟨v', hv', _⟩ := hstep ξ hξ
      have hslope_le : (V (φ (t₂, j)) - V (φ (t₁, j))) / (t₂ - t₁) ≤ 0 := by
        rwa [← hslope, hv'.deriv]
      nlinarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hslope_le]
  · intro E_dom φ hsol t j htj htj1
    exact hjump_mono (hsol.mem_jumpSet htj htj1) (hsol.mem_jumpMap htj htj1)

end LyapunovUGpAS

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsRelaxedClassKL`. -/
theorem exists_isRelaxedClassKL_nontrivial : ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β :=
  let ⟨β, hβ, _⟩ := exists_isRelaxedClassKL_not_isClassKL; ⟨β, hβ⟩

/-- Negative `[Nontrivial]` witness for `IsRelaxedClassKL`. -/
theorem exists_not_isRelaxedClassKL_nontrivial : ∃ β : ℝ → ℝ → ℝ, ¬ IsRelaxedClassKL β := by
  refine ⟨fun _ _ ↦ 1, fun h ↦ ?_⟩; have h1 := h.map_zero_left le_rfl; norm_num at h1

/-- Positive `[Nontrivial]` witness for `IsPosDefScalar`. -/
theorem exists_isPosDefScalar_nontrivial : ∃ ρ : ℝ → ℝ, IsPosDefScalar ρ :=
  ⟨fun r ↦ r ^ 2, (continuous_pow 2).continuousOn, by simp, fun _ hr ↦ by positivity⟩

/-- Negative `[Nontrivial]` witness for `IsPosDefScalar`. -/
theorem exists_not_isPosDefScalar_nontrivial : ∃ ρ : ℝ → ℝ, ¬ IsPosDefScalar ρ :=
  ⟨fun _ ↦ 0, fun h ↦ lt_irrefl 0 (h.2.2 1 zero_lt_one)⟩

/-- Positive `[Nontrivial]` witness for `IsProperIndicatorOn`. -/
theorem exists_isProperIndicatorOn_nontrivial :
    ∃ (ω : ℝ → ℝ) (A B : Set ℝ), IsProperIndicatorOn ω A B :=
  ⟨fun x ↦ Metric.infDist x {(0 : ℝ)}, {(0 : ℝ)}, Set.univ,
    isProperIndicatorOn_infDist_univ isCompact_singleton (Set.singleton_nonempty 0)⟩

/-- Negative `[Nontrivial]` witness for `IsProperIndicatorOn`. -/
theorem exists_not_isProperIndicatorOn_nontrivial :
    ∃ (ω : ℝ → ℝ) (A B : Set ℝ), ¬ IsProperIndicatorOn ω A B :=
  ⟨fun _ ↦ 0, {(0 : ℝ)}, Set.univ,
    fun h ↦ lt_irrefl 0 (h.pos_of_not_mem (Set.mem_univ (1 : ℝ)) (by simp))⟩

/-- Positive `[Nontrivial]` witness for `HybridInclusion.IsUGpAS` (and `IsKLStableOn`). -/
theorem exists_isUGpAS_nontrivial :
    ∃ (H : HybridInclusion ℝ) (A : Set ℝ), H.IsUGpAS A ∧ H.IsKLStableOn A Set.univ := by
  let H : HybridInclusion ℝ := HybridInclusion.ofDeterministic Set.univ (fun x ↦ -x) ∅ id
  have hL : H.IsLyapunovUGpAS {0} (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ 2 * r ^ 2,
      ODE.isClassKInf_pow (by norm_num), ODE.isClassKInf_pow (by norm_num),
      ⟨(continuous_const.mul (continuous_pow 2)).continuousOn, by simp, fun r hr ↦ by positivity⟩,
      fun x ↦ by simp [Metric.infDist_singleton, sq_abs], ?_, fun x _ hxD ↦ by simp [H] at hxD⟩
    intro E_dom φ hsol t₁ t₂ j h12 ht₁ ht₂
    have hVcont : ContinuousOn (fun s ↦ (φ (s, j)) ^ 2) (Set.Icc t₁ t₂) :=
      (hsol.isHybridArc.continuousOn_Icc_of_mem ht₁ ht₂).pow 2
    have hneg_cont : ContinuousOn (fun s ↦ -2 * (φ (s, j)) ^ 2) (Set.Icc t₁ t₂) :=
      continuousOn_const.mul hVcont
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp only [sub_self, intervalIntegral.integral_same, neg_zero, le_refl]
    · have hIoo := hsol.isHybridTimeDomain.Ioo_subset_interior_hybridTimeSlice ht₁ ht₂ hlt
      have hderiv : ∀ t ∈ Set.Ioo t₁ t₂,
          HasDerivAt (fun s ↦ (φ (s, j)) ^ 2) (-2 * (φ (t, j)) ^ 2) t := fun t ht ↦ by
        obtain ⟨v, hv, hd⟩ := hsol.exists_hasDerivAt (hIoo ht)
        have hveq : v = -φ (t, j) := by simpa [H] using hv
        convert HasDerivAt.pow hd 2 using 1; rw [hveq]; ring
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 hVcont hderiv
        (hneg_cont.intervalIntegrable_of_Icc h12)
      have hint_eq : ∫ t in t₁..t₂, -2 * (φ (t, j)) ^ 2 =
          -∫ t in t₁..t₂, 2 * (φ (t, j)) ^ 2 := by
        simp [neg_mul]
      have hdist_sq : ∀ x : ℝ, Metric.infDist x {(0 : ℝ)} ^ 2 = x ^ 2 := fun x ↦ by
        simp [Metric.infDist_singleton, sq_abs]
      simp_rw [hdist_sq]; linarith
  have hug : H.IsUGpAS {0} := isUGpAS_of_lyapunov hL
  exact ⟨H, {0}, hug, hug.isKLStableOn_univ⟩

/-- Positive `[Nontrivial]` witness for `HybridInclusion.IsUniformlyGloballyStable`. -/
theorem exists_isUniformlyGloballyStable_nontrivial :
    ∃ (H : HybridInclusion ℝ) (A : Set ℝ), H.IsUniformlyGloballyStable A :=
  let ⟨H, A, hug, _⟩ := exists_isUGpAS_nontrivial; ⟨H, A, hug.isUniformlyGloballyStable⟩

/-- Positive `[Nontrivial]` witness for `HybridInclusion.IsUniformlyGloballyPreAttractive`. -/
theorem exists_isUniformlyGloballyPreAttractive_nontrivial :
    ∃ (H : HybridInclusion ℝ) (A : Set ℝ), H.IsUniformlyGloballyPreAttractive A :=
  let ⟨H, A, hug, _⟩ := exists_isUGpAS_nontrivial; ⟨H, A, hug.isUniformlyGloballyPreAttractive⟩

/-- Positive `[Nontrivial]` witness for `HybridInclusion.IsKLStableOn`. -/
theorem exists_isKLStableOn_nontrivial :
    ∃ (H : HybridInclusion ℝ) (A B : Set ℝ), H.IsKLStableOn A B :=
  let ⟨H, A, _, hkl⟩ := exists_isUGpAS_nontrivial; ⟨H, A, Set.univ, hkl⟩

/-- Negative `[Nontrivial]` witness for `HybridInclusion.IsUniformlyGloballyPreAttractive`,
`IsUGpAS`, and `IsKLStableOn`. -/
theorem exists_not_isUGpAS_nontrivial :
    ∃ (H : HybridInclusion ℝ) (A : Set ℝ),
      ¬ H.IsUniformlyGloballyPreAttractive A ∧ ¬ H.IsUGpAS A ∧ ¬ H.IsKLStableOn A Set.univ := by
  let H : HybridInclusion ℝ := HybridInclusion.ofDeterministic Set.univ (fun _ ↦ 0) ∅ id
  have hnot_attr : ¬ H.IsUniformlyGloballyPreAttractive {0} := fun h ↦ by
    obtain ⟨T, _, hT⟩ := h (1 / 2) (by norm_num) 1 zero_lt_one
    have hsol : H.IsSolution pureFlowTimeDomain (pureFlowArc (fun _ ↦ (1 : ℝ))) :=
      (HybridInclusion.isCompleteSolution_pureFlowArc_ofDeterministic
        continuousOn_const fun _ _ ↦ ⟨Set.mem_univ _, hasDerivAt_const _ _⟩).isSolution
    have hle := hT hsol (by simp [Metric.infDist_singleton])
      (show (max T 0, 0) ∈ pureFlowTimeDomain by simp) (by simp)
    simp [Metric.infDist_singleton] at hle; linarith
  exact ⟨H, {0}, hnot_attr, fun h ↦ hnot_attr h.isUniformlyGloballyPreAttractive,
    fun h ↦ hnot_attr h.isUGpAS_of_univ.isUniformlyGloballyPreAttractive⟩

/-- Negative `[Nontrivial]` witness for `HybridInclusion.IsUniformlyGloballyStable`. -/
theorem exists_not_isUniformlyGloballyStable_nontrivial :
    ∃ (H : HybridInclusion ℝ) (A : Set ℝ), ¬ H.IsUniformlyGloballyStable A := by
  let H : HybridInclusion ℝ := HybridInclusion.ofDeterministic Set.univ (fun _ ↦ 1) ∅ id
  refine ⟨H, {0}, fun ⟨α, hα, hstab⟩ ↦ ?_⟩
  have hsol : H.IsSolution pureFlowTimeDomain (pureFlowArc (fun t ↦ t)) :=
    (HybridInclusion.isCompleteSolution_pureFlowArc_ofDeterministic
      continuous_id.continuousOn fun t _ ↦ ⟨Set.mem_univ _, hasDerivAt_id t⟩).isSolution
  have hle := hstab hsol (show (α 0 + 1, 0) ∈ pureFlowTimeDomain by simp [hα.isClassK.map_zero])
  simp [Metric.infDist_singleton, hα.isClassK.map_zero] at hle
  linarith [abs_nonneg (α 0 + 1), le_abs_self (α 0 + 1)]
end Witnesses
end HybridInclusion
end Dynamics
