module

public import PaperLib.Analysis.Calculus.PoincareGradient
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Topology.UniformSpace.EquicontinuousClosure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.OmegaLimit

/-!
# Two-Sided Limit Sets, Complete Invariant ODE Orbits, and LaSalle Convergence

This module develops two-sided dynamical limit-set theory for autonomous ordinary differential
equations $\dot{x} = v(x)$ on real normed spaces, extending the forward $\omega$-limit geometry of
`PaperLib.Analysis.ODE.QuasiFejer` and `PaperLib.Analysis.ODE.OmegaLimitCompact` as well as
`ODE.alphaLimitSet` from `PaperLib.Analysis.Calculus.PoincareGradient`:

1. **Backward $\alpha$-limit sets, tail containment, shift invariance, and convergence**:
   reusing `ODE.alphaLimitSet` (`MapClusterPt x atBot γ`) and its basic API
   (`ODE.alphaLimitSet_def`, `ODE.mem_alphaLimitSet_iff`, `ODE.alphaLimitSet_eq_iInter_closure`,
   `ODE.isClosed_alphaLimitSet`, `ODE.mem_alphaLimitSet_iff_exists_seq_le`,
   `ODE.mem_alphaLimitSet_iff_exists_seq`) from `PaperLib.Analysis.Calculus.PoincareGradient`,
   we establish exact time-reversal duality `ODE.alphaLimitSet_eq_omegaLimitSet_neg` /
   `ODE.omegaLimitSet_neg`, compact-closure and `ProperSpace`-bounded geometry (nonemptiness,
   compactness, `Metric.infDist` convergence, connectedness), tail containment in closed/compact
   sets, time-translation invariance `ODE.omegaLimitSet_shift` / `ODE.alphaLimitSet_shift`, and
   convergence into totally disconnected or finite limit targets.
2. **Complete (two-sided) autonomous ODE solutions and invariance**: we define
   `ODE.IsCompleteODESol` for curves defined on all of `ℝ` solving `HasDerivAt z (v (z t)) t`
   inside `K`, prove uniqueness under `LipschitzOnWith` and `LocallyLipschitzOn` (on arbitrary,
   compact, or open domains), and apply Arzelà–Ascoli
   (`EquicontinuousOn.exists_subseq_tendstoUniformly`) and Cantor diagonalization across
   `[-m - 1, m + 1]` to construct complete two-sided orbits inside `ODE.omegaLimitSet γ` and
   `ODE.alphaLimitSet γ` through every limit point, yielding Peano invariance, locally Lipschitz
   strong invariance, and global flow `IsInvariant` results.
3. **LaSalle zero-dissipation $\omega$-limit criterion**: when `V, W` are continuous on compact `K`,
   `W ≥ 0` on `K`, and `(V ∘ γ)' ≤ -W ∘ γ` along forward trajectories in `K`, we prove
   `ODE.omegaLimitSet γ ⊆ {y ∈ K | W y = 0}`, constancy of `V` on `ODE.omegaLimitSet γ`, complete
   invariant orbits inside `{y ∈ K | W y = 0}`, convergence for totally disconnected zero sets
   (`ODE.tendsto_atTop_of_lasalle_totallyDisconnected`), and convergence when the largest complete
   invariant subset of `{y ∈ K | W y = 0}` is a singleton equilibrium
   (`ODE.tendsto_of_lasalle_completeSol`).
4. **Active and sharpness witnesses**: planar rotation on `EuclideanSpace ℝ (Fin 2)` with
   `ω(γ) = α(γ) = Metric.sphere 0 1`, unbounded exponential and linear trajectories on `ℝ` showing
   necessity of compact trapping, a two-point totally disconnected logistic LaSalle witness on `ℝ`,
   and the damped harmonic oscillator on `EuclideanSpace ℝ (Fin 2)` where `W` vanishes on a full
   horizontal segment yet complete-orbit invariance forces convergence to `0`.

## Main declarations

* `ODE.alphaLimitSet_eq_omegaLimitSet_neg`, `ODE.omegaLimitSet_neg`,
  `ODE.mem_alphaLimitSet_of_tendsto`, `ODE.alphaLimitSet_eq_singleton_of_tendsto`,
  `ODE.eventually_mem_of_isOpen_of_isCompact_closure_atBot`,
  `ODE.nonempty_alphaLimitSet_of_isCompact_closure`,
  `ODE.isCompact_alphaLimitSet_of_isCompact_closure`,
  `ODE.tendsto_infDist_alphaLimitSet_zero_of_isCompact_closure`,
  `ODE.isConnected_alphaLimitSet_of_isCompact_closure`,
  `ODE.nonempty_alphaLimitSet_of_isBounded`, `ODE.isCompact_alphaLimitSet_of_isBounded`,
  `ODE.tendsto_infDist_alphaLimitSet_zero_of_isBounded`,
  `ODE.isConnected_alphaLimitSet_of_isBounded`.
* `ODE.omegaLimitSet_subset_of_isClosed`, `ODE.omegaLimitSet_subset_of_isCompact`,
  `ODE.alphaLimitSet_subset_of_isClosed`, `ODE.alphaLimitSet_subset_of_isCompact`,
  `ODE.omegaLimitSet_shift`, `ODE.alphaLimitSet_shift`,
  `ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_isTotallyDisconnected`,
  `ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_finite`,
  `ODE.exists_tendsto_atBot_of_alphaLimitSet_subset_isTotallyDisconnected`,
  `ODE.exists_tendsto_atBot_of_alphaLimitSet_subset_finite`.
* `ODE.IsCompleteODESol`, `ODE.isCompleteODESol_def`, `ODE.isCompleteODESol_iff`,
  `ODE.eq_of_isCompleteODESol_of_lipschitzOnWith`,
  `ODE.eq_of_isCompleteODESol_of_locallyLipschitzOn`,
  `ODE.exists_completeSol_tendstoUniformlyOn_omegaLimitSet_of_isCompact`,
  `ODE.exists_completeSol_mem_omegaLimitSet_of_isCompact`,
  `ODE.exists_completeSol_tendstoUniformlyOn_alphaLimitSet_of_isCompact`,
  `ODE.exists_completeSol_mem_alphaLimitSet_of_isCompact`,
  `ODE.isInvariant_omegaLimitSet_of_isCompact`, `ODE.isInvariant_alphaLimitSet_of_isCompact`,
  `ODE.isInvariant_omegaLimitSet_of_locallyLipschitzOn`,
  `ODE.isInvariant_alphaLimitSet_of_locallyLipschitzOn`,
  `ODE.isInvariant_flowOfLipschitz_omegaLimitSet_of_isCompact`,
  `ODE.isInvariant_flowOfLipschitz_alphaLimitSet_of_isCompact`.
* `ODE.omegaLimitSet_subset_zeroSet_of_isCompact`,
  `ODE.exists_completeSol_mem_zeroSet_of_lasalle`,
  `ODE.tendsto_atTop_of_lasalle_totallyDisconnected`, `ODE.tendsto_of_lasalle_completeSol`.
* `ODE.planarRotation_twoSidedLimit_witness`, `ODE.unbounded_exp_and_linear_limitSet_witness`,
  `ODE.lasalle_totallyDisconnected_logistic_witness`,
  `ODE.dampedOscillator_lasalle_completeSol_witness`.

## References

* Ester Beatriz, Everaldo M. Bonotto, Phillipo Lappicy, *The Bianchi IX attractor in modified
  gravity*, arXiv:2603.13104 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace ODE

/-! ### 1. Backward α-Limit Sets, Tail Containment, Shift Invariance, and Convergence -/

section AlphaLimitSet

/-- Time-reversal duality: the α-limit set of `γ` equals the ω-limit set of `t ↦ γ (-t)`. -/
theorem alphaLimitSet_eq_omegaLimitSet_neg {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    alphaLimitSet γ = omegaLimitSet (fun t ↦ γ (-t)) :=
  alphaLimitSet_def γ

/-- Time-reversal duality in the reverse direction: `ω(t ↦ γ (-t)) = α(γ)`. -/
theorem omegaLimitSet_neg {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    omegaLimitSet (fun t ↦ γ (-t)) = alphaLimitSet γ :=
  (alphaLimitSet_def γ).symm

/-- If `γ t → x` as `t → -∞`, then `x ∈ ODE.alphaLimitSet γ`. -/
theorem mem_alphaLimitSet_of_tendsto {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x : X}
    (h : Tendsto γ atBot (𝓝 x)) : x ∈ alphaLimitSet γ :=
  mem_alphaLimitSet_iff.mpr h.mapClusterPt

/-- In a Hausdorff space, if `γ t → x` as `t → -∞`, then `ODE.alphaLimitSet γ = {x}`. -/
theorem alphaLimitSet_eq_singleton_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → X} {x : X} (h : Tendsto γ atBot (𝓝 x)) : alphaLimitSet γ = {x} := by
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  exact omegaLimitSet_eq_singleton_of_tendsto (h.comp tendsto_neg_atTop_atBot)

private lemma image_neg_Ici_eq_Iic {X : Type*} (γ : ℝ → X) (t₀ : ℝ) :
    (fun s ↦ γ (-s)) '' Ici (-t₀) = γ '' Iic t₀ := by
  ext y; simp only [mem_image, mem_Ici, mem_Iic]
  exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨-s, by linarith, hy⟩,
    fun ⟨s, hs, hy⟩ ↦ ⟨-s, by linarith, by simpa⟩⟩

/-- If the backward tail `γ '' Iic t₀` has compact closure, every open neighborhood of
`ODE.alphaLimitSet γ` eventually contains `γ t` as `t → -∞`. -/
theorem eventually_mem_of_isOpen_of_isCompact_closure_atBot {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {t₀ : ℝ} {U : Set X} (hcomp : IsCompact (closure (γ '' Iic t₀)))
    (hU : IsOpen U) (hsub : alphaLimitSet γ ⊆ U) :
    ∀ᶠ t in atBot, γ t ∈ U := by
  rw [← image_neg_Ici_eq_Iic] at hcomp
  rw [alphaLimitSet_eq_omegaLimitSet_neg] at hsub
  have hev := eventually_mem_of_isOpen_of_isCompact_closure hcomp hU hsub
  simpa [Function.comp_def] using tendsto_neg_atBot_atTop.eventually hev

/-- If `closure (γ '' Set.Iic t₀)` is compact, then `ODE.alphaLimitSet γ` is nonempty. -/
theorem nonempty_alphaLimitSet_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Iic t₀))) :
    (alphaLimitSet γ).Nonempty := by
  rw [← image_neg_Ici_eq_Iic] at hcomp
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  exact nonempty_omegaLimitSet_of_isCompact_closure hcomp

/-- If `closure (γ '' Set.Iic t₀)` is compact, then `ODE.alphaLimitSet γ` is compact. -/
theorem isCompact_alphaLimitSet_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Iic t₀))) :
    IsCompact (alphaLimitSet γ) := by
  rw [← image_neg_Ici_eq_Iic] at hcomp
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  exact isCompact_omegaLimitSet_of_isCompact_closure hcomp

/-- In a pseudometric space, if `closure (γ '' Set.Iic t₀)` is compact, then
`Metric.infDist (γ t) (ODE.alphaLimitSet γ) → 0` as `t → -∞`. -/
theorem tendsto_infDist_alphaLimitSet_zero_of_isCompact_closure {X : Type*}
    [PseudoMetricSpace X] {γ : ℝ → X} {t₀ : ℝ} (hcomp : IsCompact (closure (γ '' Iic t₀))) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (alphaLimitSet γ)) atBot (𝓝 0) := by
  rw [← image_neg_Ici_eq_Iic] at hcomp
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  have h := tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp
  simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop

/-- In a normal topological space, if `γ` is continuous on `(-∞, t₀]` and `closure (γ '' Iic t₀)`
is compact, then `ODE.alphaLimitSet γ` is connected. -/
theorem isConnected_alphaLimitSet_of_isCompact_closure {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {γ : ℝ → X} {t₀ : ℝ} (hcont : ContinuousOn γ (Iic t₀))
    (hcomp : IsCompact (closure (γ '' Iic t₀))) :
    IsConnected (alphaLimitSet γ) := by
  rw [← image_neg_Ici_eq_Iic] at hcomp
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  have hcont_neg : ContinuousOn (fun s ↦ γ (-s)) (Ici (-t₀)) :=
    hcont.comp continuousOn_neg fun _ hs ↦ neg_le.mp hs
  exact isConnected_omegaLimitSet_of_isCompact_closure hcont_neg hcomp

/-- For a curve `γ` bounded on `(-∞, t₀]` in a proper metric space, `ODE.alphaLimitSet γ` is
nonempty. -/
theorem nonempty_alphaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Iic t₀)) :
    (alphaLimitSet γ).Nonempty :=
  nonempty_alphaLimitSet_of_isCompact_closure hbdd.isCompact_closure

/-- For a curve `γ` bounded on `(-∞, t₀]` in a proper metric space, `ODE.alphaLimitSet γ` is
compact. -/
theorem isCompact_alphaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Iic t₀)) :
    IsCompact (alphaLimitSet γ) :=
  isCompact_alphaLimitSet_of_isCompact_closure hbdd.isCompact_closure

/-- For a curve `γ` bounded on `(-∞, t₀]` in a proper metric space, the distance from `γ t` to
`ODE.alphaLimitSet γ` tends to `0` as `t → -∞`. -/
theorem tendsto_infDist_alphaLimitSet_zero_of_isBounded {X : Type*} [MetricSpace X]
    [ProperSpace X] {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Iic t₀)) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (alphaLimitSet γ)) atBot (𝓝 0) :=
  tendsto_infDist_alphaLimitSet_zero_of_isCompact_closure hbdd.isCompact_closure

/-- For a continuous curve `γ` bounded on `(-∞, t₀]` in a proper metric space,
`ODE.alphaLimitSet γ` is connected. -/
theorem isConnected_alphaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcont : ContinuousOn γ (Iic t₀))
    (hbdd : Bornology.IsBounded (γ '' Iic t₀)) :
    IsConnected (alphaLimitSet γ) :=
  isConnected_alphaLimitSet_of_isCompact_closure hcont hbdd.isCompact_closure

end AlphaLimitSet

section LimitSetProperties

/-- Tail containment in a closed set: if `K` is closed and `γ t ∈ K` for all `t ≥ t₀`, then
`ODE.omegaLimitSet γ ⊆ K`. -/
theorem omegaLimitSet_subset_of_isClosed {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    {K : Set X} (hK : IsClosed K) {t₀ : ℝ} (hγ : ∀ t ≥ t₀, γ t ∈ K) :
    omegaLimitSet γ ⊆ K := by
  have himg : γ '' Ici t₀ ⊆ K := by rintro _ ⟨t, ht, rfl⟩; exact hγ t ht
  rw [omegaLimitSet_eq_iInter_closure]
  exact (iInter_subset _ t₀).trans (closure_minimal himg hK)

/-- Tail containment in a compact set of a Hausdorff space: if `K` is compact and `γ t ∈ K` for all
`t ≥ t₀`, then `ODE.omegaLimitSet γ ⊆ K`. -/
theorem omegaLimitSet_subset_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → X} {K : Set X} (hK : IsCompact K) {t₀ : ℝ} (hγ : ∀ t ≥ t₀, γ t ∈ K) :
    omegaLimitSet γ ⊆ K :=
  omegaLimitSet_subset_of_isClosed hK.isClosed hγ

/-- Backward tail containment in a closed set: if `K` is closed and `γ t ∈ K` for all `t ≤ t₀`,
then `ODE.alphaLimitSet γ ⊆ K`. -/
theorem alphaLimitSet_subset_of_isClosed {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    {K : Set X} (hK : IsClosed K) {t₀ : ℝ} (hγ : ∀ t ≤ t₀, γ t ∈ K) :
    alphaLimitSet γ ⊆ K := by
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  exact omegaLimitSet_subset_of_isClosed hK (t₀ := -t₀) fun t ht ↦ hγ (-t) (by linarith)

/-- Backward tail containment in a compact set of a Hausdorff space: if `K` is compact and
`γ t ∈ K` for all `t ≤ t₀`, then `ODE.alphaLimitSet γ ⊆ K`. -/
theorem alphaLimitSet_subset_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → X} {K : Set X} (hK : IsCompact K) {t₀ : ℝ} (hγ : ∀ t ≤ t₀, γ t ∈ K) :
    alphaLimitSet γ ⊆ K :=
  alphaLimitSet_subset_of_isClosed hK.isClosed hγ

private lemma map_add_const_atTop (u : ℝ) : Filter.map (fun s : ℝ ↦ u + s) atTop = atTop := by
  refine le_antisymm (tendsto_atTop_add_const_left atTop u tendsto_id) ?_
  have heq : ((fun s : ℝ ↦ u + s) ∘ (fun s : ℝ ↦ -u + s)) = id := funext fun s ↦ by simp
  calc atTop = Filter.map id atTop := Filter.map_id.symm
    _ = Filter.map (fun s ↦ u + s) (Filter.map (fun s ↦ -u + s) atTop) := by
        rw [Filter.map_map, heq]
    _ ≤ Filter.map (fun s ↦ u + s) atTop :=
        Filter.map_mono (tendsto_atTop_add_const_left atTop (-u) tendsto_id)

/-- Shift invariance of `ODE.omegaLimitSet`: `ω(s ↦ γ (u + s)) = ω(γ)` for every `u : ℝ`. -/
theorem omegaLimitSet_shift {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (u : ℝ) :
    omegaLimitSet (fun s ↦ γ (u + s)) = omegaLimitSet γ := by
  ext x
  have hcomp : (fun s ↦ γ (u + s)) = γ ∘ (fun s ↦ u + s) := rfl
  rw [mem_omegaLimitSet_iff, mem_omegaLimitSet_iff, MapClusterPt, MapClusterPt, hcomp,
    ← Filter.map_map, map_add_const_atTop]

/-- Shift invariance of `ODE.alphaLimitSet`: `α(s ↦ γ (u + s)) = α(γ)` for every `u : ℝ`. -/
theorem alphaLimitSet_shift {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (u : ℝ) :
    alphaLimitSet (fun s ↦ γ (u + s)) = alphaLimitSet γ := by
  rw [alphaLimitSet_eq_omegaLimitSet_neg, alphaLimitSet_eq_omegaLimitSet_neg]
  have heq : (fun s ↦ γ (u + -s)) = (fun s ↦ γ (-(-u + s))) := by ext s; congr 1; ring
  rw [heq]
  exact omegaLimitSet_shift (fun s ↦ γ (-s)) (-u)

/-- If a curve `γ` continuous on `[t₀, ∞)` stays in a compact set `K` and `ODE.omegaLimitSet γ` is
contained in a totally disconnected set `C`, then `γ` converges as `t → ∞` to a point of `C`. -/
theorem exists_tendsto_atTop_of_omegaLimitSet_subset_isTotallyDisconnected {X : Type*}
    [TopologicalSpace X] [T2Space X] {K C : Set X} {γ : ℝ → X} {t₀ : ℝ}
    (hK : IsCompact K) (hcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, γ t ∈ K)
    (hC : IsTotallyDisconnected C) (hsub : omegaLimitSet γ ⊆ C) :
    ∃ x ∈ C, Tendsto γ atTop (𝓝 x) :=
  TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected
    hK hcont hγ hC (by simpa only [omegaLimitSet_def] using hsub)

/-- Finite-target specialization of
`ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_isTotallyDisconnected`. -/
theorem exists_tendsto_atTop_of_omegaLimitSet_subset_finite {X : Type*}
    [TopologicalSpace X] [T2Space X] {K C : Set X} {γ : ℝ → X} {t₀ : ℝ}
    (hK : IsCompact K) (hcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, γ t ∈ K)
    (hC : C.Finite) (hsub : omegaLimitSet γ ⊆ C) :
    ∃ x ∈ C, Tendsto γ atTop (𝓝 x) :=
  exists_tendsto_atTop_of_omegaLimitSet_subset_isTotallyDisconnected
    hK hcont hγ hC.isDiscrete.isTotallyDisconnected hsub

/-- Backward convergence into a totally disconnected α-limit target: if `γ` is continuous on
`(-∞, t₀]`, stays in compact `K`, and `ODE.alphaLimitSet γ ⊆ C` with `C` totally disconnected,
then `γ` converges as `t → -∞` to a point of `C`. -/
theorem exists_tendsto_atBot_of_alphaLimitSet_subset_isTotallyDisconnected {X : Type*}
    [TopologicalSpace X] [T2Space X] {K C : Set X} {γ : ℝ → X} {t₀ : ℝ}
    (hK : IsCompact K) (hcont : ContinuousOn γ (Iic t₀)) (hγ : ∀ t ≤ t₀, γ t ∈ K)
    (hC : IsTotallyDisconnected C) (hsub : alphaLimitSet γ ⊆ C) :
    ∃ x ∈ C, Tendsto γ atBot (𝓝 x) := by
  have hcont_neg : ContinuousOn (fun s ↦ γ (-s)) (Ici (-t₀)) :=
    hcont.comp continuousOn_neg fun _ hs ↦ neg_le.mp hs
  rw [alphaLimitSet_eq_omegaLimitSet_neg] at hsub
  obtain ⟨x, hxC, hlim⟩ := exists_tendsto_atTop_of_omegaLimitSet_subset_isTotallyDisconnected
    hK hcont_neg (fun t ht ↦ hγ (-t) (by linarith)) hC hsub
  exact ⟨x, hxC, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

/-- Finite-target specialization of
`ODE.exists_tendsto_atBot_of_alphaLimitSet_subset_isTotallyDisconnected`. -/
theorem exists_tendsto_atBot_of_alphaLimitSet_subset_finite {X : Type*}
    [TopologicalSpace X] [T2Space X] {K C : Set X} {γ : ℝ → X} {t₀ : ℝ}
    (hK : IsCompact K) (hcont : ContinuousOn γ (Iic t₀)) (hγ : ∀ t ≤ t₀, γ t ∈ K)
    (hC : C.Finite) (hsub : alphaLimitSet γ ⊆ C) :
    ∃ x ∈ C, Tendsto γ atBot (𝓝 x) :=
  exists_tendsto_atBot_of_alphaLimitSet_subset_isTotallyDisconnected
    hK hcont hγ hC.isDiscrete.isTotallyDisconnected hsub

end LimitSetProperties

/-! ### 2. Complete Autonomous ODE Solutions, Uniqueness, and Limit-Set Invariance -/

section CompleteSolDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `z : ℝ → E` is a **complete autonomous ODE solution** of $\dot{z} = v(z)$ inside
`K : Set E` if for every `t : ℝ`, `z t ∈ K` and `HasDerivAt z (v (z t)) t`. -/
def IsCompleteODESol (v : E → E) (K : Set E) (z : ℝ → E) : Prop :=
  (∀ t : ℝ, z t ∈ K) ∧ ∀ t : ℝ, HasDerivAt z (v (z t)) t

/-- Defining equality for `ODE.IsCompleteODESol`. -/
theorem isCompleteODESol_def (v : E → E) (K : Set E) (z : ℝ → E) :
    IsCompleteODESol v K z = ((∀ t : ℝ, z t ∈ K) ∧ ∀ t : ℝ, HasDerivAt z (v (z t)) t) := rfl

/-- Characterization of `ODE.IsCompleteODESol`. -/
@[simp, grind =]
theorem isCompleteODESol_iff {v : E → E} {K : Set E} {z : ℝ → E} :
    IsCompleteODESol v K z ↔ (∀ t : ℝ, z t ∈ K) ∧ ∀ t : ℝ, HasDerivAt z (v (z t)) t := Iff.rfl

namespace IsCompleteODESol

variable {v : E → E} {K K' : Set E} {z w : ℝ → E}

/-- State containment for a complete ODE solution. -/
theorem mem (hz : IsCompleteODESol v K z) (t : ℝ) : z t ∈ K := hz.1 t

/-- Global derivative condition for a complete ODE solution. -/
theorem hasDerivAt (hz : IsCompleteODESol v K z) (t : ℝ) : HasDerivAt z (v (z t)) t := hz.2 t

/-- Bridge from `ODE.IsCompleteODESol` to Mathlib's `IsIntegralCurve`. -/
theorem isIntegralCurve (hz : IsCompleteODESol v K z) : IsIntegralCurve z (fun _ ↦ v) := hz.2

/-- A complete ODE solution is continuous on `ℝ`. -/
theorem continuous (hz : IsCompleteODESol v K z) : Continuous z :=
  continuous_iff_continuousAt.mpr fun t ↦ (hz.hasDerivAt t).continuousAt

/-- Time-shift invariance: `t ↦ z (u + t)` is also a complete ODE solution in `K`. -/
theorem shift (hz : IsCompleteODESol v K z) (u : ℝ) :
    IsCompleteODESol v K (fun t ↦ z (u + t)) :=
  ⟨fun t ↦ hz.mem (u + t), fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ u + s) 1 t := (hasDerivAt_id' t).const_add u
    simpa only [Function.comp_def, one_smul] using (hz.hasDerivAt (u + t)).scomp t hd⟩

/-- Monotonicity in the invariant domain `K ⊆ K'`. -/
theorem mono (hz : IsCompleteODESol v K z) (hsub : K ⊆ K') : IsCompleteODESol v K' z :=
  ⟨fun t ↦ hsub (hz.mem t), hz.2⟩

/-- Pointwise congruence for complete ODE solutions. -/
theorem congr (hz : IsCompleteODESol v K z) (hzw : ∀ t : ℝ, w t = z t) :
    IsCompleteODESol v K w :=
  ⟨fun t ↦ hzw t ▸ hz.mem t, fun t ↦ by
    rw [hzw t]
    exact (hz.hasDerivAt t).congr_of_eventuallyEq (Eventually.of_forall hzw)⟩

end IsCompleteODESol

/-- **Uniqueness of complete ODE solutions under a global `LipschitzOnWith` bound on `K`**. -/
theorem eq_of_isCompleteODESol_of_lipschitzOnWith {v : E → E} {K : Set E} {L : ℝ≥0}
    (hv : LipschitzOnWith L v K) {z₁ z₂ : ℝ → E}
    (hz₁ : IsCompleteODESol v K z₁) (hz₂ : IsCompleteODESol v K z₂)
    {t₀ : ℝ} (h0 : z₁ t₀ = z₂ t₀) :
    z₁ = z₂ :=
  ODE_solution_unique_univ (v := fun _ ↦ v) (s := fun _ ↦ K) (K := L) (t₀ := t₀)
    (fun _ ↦ hv) (fun t ↦ ⟨hz₁.hasDerivAt t, hz₁.mem t⟩)
    (fun t ↦ ⟨hz₂.hasDerivAt t, hz₂.mem t⟩) h0

/-- **Uniqueness of complete ODE solutions for locally Lipschitz vector fields** on an arbitrary
domain `Ω : Set E` (including open neighborhoods `Ω` and compact sets `K`): any two complete
solutions in `Ω` agreeing at one time `t₀ : ℝ` agree everywhere on `ℝ`. -/
theorem eq_of_isCompleteODESol_of_locallyLipschitzOn {v : E → E} {Ω : Set E}
    (hv : LocallyLipschitzOn Ω v) {z₁ z₂ : ℝ → E}
    (hz₁ : IsCompleteODESol v Ω z₁) (hz₂ : IsCompleteODESol v Ω z₂)
    {t₀ : ℝ} (h0 : z₁ t₀ = z₂ t₀) :
    z₁ = z₂ := by
  ext t
  let A : ℝ := min t t₀ - 1
  let B : ℝ := max t t₀ + 1
  let K' : Set E := (z₁ '' Icc A B) ∪ (z₂ '' Icc A B)
  have hK'_comp : IsCompact K' :=
    (isCompact_Icc.image_of_continuousOn hz₁.continuous.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hz₂.continuous.continuousOn)
  have hK'_sub : K' ⊆ Ω := union_subset
    (by rintro _ ⟨s, _, rfl⟩; exact hz₁.mem s)
    (by rintro _ ⟨s, _, rfl⟩; exact hz₂.mem s)
  obtain ⟨L, hL⟩ := (hv.mono hK'_sub).exists_lipschitzOnWith_of_compact hK'_comp
  have ht₀ : t₀ ∈ Ioo A B := ⟨by dsimp [A]; linarith [min_le_right t t₀],
    by dsimp [B]; linarith [le_max_right t t₀]⟩
  have ht : t ∈ Ioo A B := ⟨by dsimp [A]; linarith [min_le_left t t₀],
    by dsimp [B]; linarith [le_max_left t t₀]⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ v) (s := fun _ ↦ K') (K := L)
    (fun _ _ ↦ hL) ht₀
    (fun s hs ↦ ⟨hz₁.hasDerivAt s, Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩)
    (fun s hs ↦ ⟨hz₂.hasDerivAt s, Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩) h0 ht

end CompleteSolDefs

section CompleteSolExtraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_strictMono_subseq_ge_add {s₀ : ℕ → ℝ} (hs₀ : Tendsto s₀ atTop atTop)
    (t₀ : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s₀ ∘ φ) ∧ ∀ k : ℕ, t₀ + (k : ℝ) ≤ s₀ (φ k) := by
  classical
  have hex : ∀ (k p : ℕ), ∃ m : ℕ,
      p < m ∧ max (s₀ p + 1) (t₀ + ((k + 1 : ℕ) : ℝ)) ≤ s₀ m := fun k p ↦ by
    let R : ℝ := max (s₀ p + 1) (t₀ + ((k + 1 : ℕ) : ℝ))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hs₀.eventually (eventually_ge_atTop R))
    exact ⟨max M (p + 1), by omega, hM _ (le_max_left _ _)⟩
  have hex0 : ∃ m : ℕ, t₀ ≤ s₀ m := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hs₀.eventually (eventually_ge_atTop t₀))
    exact ⟨M, hM M le_rfl⟩
  let step : ∀ k p : ℕ,
      {m : ℕ // p < m ∧ max (s₀ p + 1) (t₀ + ((k + 1 : ℕ) : ℝ)) ≤ s₀ m} := fun k p ↦
    ⟨Nat.find (hex k p), Nat.find_spec (hex k p)⟩
  let base : {m : ℕ // t₀ ≤ s₀ m} := ⟨Nat.find hex0, Nat.find_spec hex0⟩
  let φ₀ : ℕ → ℕ := fun k ↦ Nat.rec base.val (fun j prev ↦ (step j prev).val) k
  have h0 : t₀ + (0 : ℕ) ≤ s₀ (φ₀ 0) := by simpa [φ₀] using base.property
  have hstep : ∀ j,
      φ₀ j < φ₀ (j + 1) ∧ max (s₀ (φ₀ j) + 1) (t₀ + ((j + 1 : ℕ) : ℝ)) ≤ s₀ (φ₀ (j + 1)) :=
    fun j ↦ (step j (φ₀ j)).property
  refine ⟨φ₀, strictMono_nat_of_lt_succ fun j ↦ (hstep j).1,
    strictMono_nat_of_lt_succ fun j ↦ ?_, fun k ↦ ?_⟩
  · simp only [Function.comp_apply]
    linarith [(hstep j).2, le_max_left (s₀ (φ₀ j) + 1) (t₀ + ((j + 1 : ℕ) : ℝ))]
  · cases k with
    | zero => exact h0
    | succ j => exact (le_max_right _ _).trans (hstep j).2

omit [NormedSpace ℝ E] in
private lemma equicontinuousOn_of_lipschitzOn {F : ℕ → ℝ → E} {I : Set ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ k, ∀ s ∈ I, ∀ t ∈ I, ‖F k t - F k s‖ ≤ M * ‖t - s‖) :
    EquicontinuousOn F I := by
  refine (equicontinuous_restrict_iff F).mp fun t ↦ Metric.equicontinuousAt_iff.mpr ?_
  intro ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun s hst k ↦ ?_⟩
  change dist (F k t.val) (F k s.val) < ε
  rw [dist_eq_norm]
  calc ‖F k t.val - F k s.val‖ ≤ M * ‖t.val - s.val‖ := hlip k s.val s.property t.val t.property
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (by simpa [Subtype.dist_eq, Real.dist_eq,
        abs_sub_comm] using hst.le) hM
    _ < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma hasDerivWithinAt_shift_Icc {γ : ℝ → E} {v : E → E} {t₀ τ a b : ℝ}
    (hγ : ∀ t ≥ t₀, HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hτ : t₀ - a ≤ τ) {u : ℝ} (hu : u ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ γ (τ + s)) (v (γ (τ + u))) (Icc a b) u := by
  have hmaps : MapsTo (fun s : ℝ ↦ τ + s) (Icc a b) (Ici t₀) := fun s hs ↦
    mem_Ici.mpr (by linarith [hs.1, hτ])
  have hshift : HasDerivWithinAt (fun s ↦ τ + s) 1 (Icc a b) u :=
    ((hasDerivAt_id' u).const_add τ).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using (hγ (τ + u) (hmaps hu)).scomp u hshift hmaps

private lemma isLipschitz_of_isCompact_hasDerivWithinAt {K : Set E} {v : E → E} {γ : ℝ → E}
    {t₀ M : ℝ} (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hM : ∀ x ∈ K, ‖v x‖ ≤ M) {s t : ℝ} (hs : t₀ ≤ s) (ht : t₀ ≤ t) :
    ‖γ t - γ s‖ ≤ M * |t - s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hγ r hr).2) (fun r hr ↦ hM _ (hγ r hr).1) hs ht

private lemma hasDerivAt_of_tendstoUniformlyOn_shifted {K : Set E} {v : E → E} {γ z : ℝ → E}
    {t₀ : ℝ} {τ : ℕ → ℝ} (hv : ContinuousOn v K)
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hτ_top : Tendsto τ atTop atTop) (hzK : ∀ t : ℝ, z t ∈ K)
    (hz_unif : ∀ a b : ℝ, TendstoUniformlyOn (fun k s ↦ γ (τ k + s)) z atTop (Icc a b))
    (t : ℝ) :
    HasDerivAt z (v (z t)) t := by
  have hz_cont : ContinuousOn z (Icc (t - 1) (t + 1)) := by
    have hev_cont : ∀ᶠ k in atTop,
        ContinuousOn (fun s ↦ γ (τ k + s)) (Icc (t - 1) (t + 1)) := by
      filter_upwards [hτ_top.eventually (eventually_ge_atTop (t₀ - (t - 1)))] with k hk s hs
      have hmaps : MapsTo (fun r : ℝ ↦ τ k + r) (Icc (t - 1) (t + 1)) (Ici t₀) := fun r hr ↦
        mem_Ici.mpr (by linarith [hr.1, hk])
      exact ((hγ (τ k + s) (hmaps hs)).2.continuousWithinAt).comp
        (continuousWithinAt_const.add continuousWithinAt_id) hmaps
    exact (hz_unif (t - 1) (t + 1)).continuousOn hev_cont.frequently
  have hz_at : ContinuousAt z t :=
    hz_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hhv⟩ := Metric.continuousOn_iff.mp hv (z t) (hzK t) ε hε
  obtain ⟨δ₀, hδ₀, hhz⟩ := Metric.continuousAt_iff.mp hz_at (η / 2) (half_pos hη)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hz_unif (t - 1) (t + 1)) (η / 2) (half_pos hη)
  have hτ_ev := hτ_top.eventually (eventually_ge_atTop (t₀ - (t - 1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif.and hτ_ev)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  have hu_Icc : u ∈ Icc (t - 1) (t + 1) := by
    have habs : |u - t| < 1 := by simpa [Real.dist_eq] using hu.trans_le (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have ht_Icc : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hsub_uIcc : uIcc t u ⊆ Icc (t - 1) (t + 1) := uIcc_subset_Icc ht_Icc hu_Icc
  have hbound : ∀ k ≥ N, ‖γ (τ k + u) - γ (τ k + t) - (u - t) • v (z t)‖ ≤ ε * ‖u - t‖ := by
    intro k hk
    obtain ⟨hk_unif, hk_τ⟩ := hN k hk
    let fk : ℝ → E := fun s ↦ γ (τ k + s) - s • v (z t)
    have hfk_deriv : ∀ s ∈ uIcc t u,
        HasDerivWithinAt fk (v (γ (τ k + s)) - v (z t)) (uIcc t u) s := fun s hs ↦
      ((hasDerivWithinAt_shift_Icc (fun r hr ↦ (hγ r hr).2) hk_τ (hsub_uIcc hs)).mono
        hsub_uIcc).sub (by simpa using ((hasDerivAt_id s).smul_const (v (z t))).hasDerivWithinAt)
    have hfk_le : ∀ s ∈ uIcc t u, ‖v (γ (τ k + s)) - v (z t)‖ ≤ ε := fun s hs ↦ by
      have hs_dist_t : dist s t < δ₀ := by
        have hs_le : dist s t ≤ dist u t := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total t u with htu | hut
          · rw [uIcc_of_le htu] at hs
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr htu)]
            linarith [hs.2]
          · rw [uIcc_of_ge hut] at hs
            rw [abs_sub_comm s t, abs_sub_comm u t,
              abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr hut)]
            linarith [hs.1]
        exact hs_le.trans_lt (hu.trans_le (min_le_left _ _))
      have h1 : dist (z s) (z t) < η / 2 := hhz hs_dist_t
      have h2 : dist (z s) (γ (τ k + s)) < η / 2 := hk_unif s (hsub_uIcc hs)
      have h3 : dist (γ (τ k + s)) (z t) < η :=
        (dist_triangle_left (γ (τ k + s)) (z t) (z s)).trans_lt (by linarith)
      have hsK : γ (τ k + s) ∈ K := (hγ _ (by linarith [(hsub_uIcc hs).1, hk_τ])).1
      simpa only [dist_eq_norm] using (hhv (γ (τ k + s)) hsK h3).le
    have hmvi := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le hfk_deriv hfk_le
      left_mem_uIcc right_mem_uIcc
    have heq : fk u - fk t = γ (τ k + u) - γ (τ k + t) - (u - t) • v (z t) := by
      simp only [fk, sub_smul]; abel
    rwa [heq] at hmvi
  have hlim_u : Tendsto (fun k ↦ γ (τ k + u)) atTop (𝓝 (z u)) :=
    (hz_unif (t - 1) (t + 1)).tendsto_at hu_Icc
  have hlim_t : Tendsto (fun k ↦ γ (τ k + t)) atTop (𝓝 (z t)) :=
    (hz_unif (t - 1) (t + 1)).tendsto_at ht_Icc
  exact le_of_tendsto (((hlim_u.sub hlim_t).sub_const _).norm) (eventually_atTop.mpr ⟨N, hbound⟩)

/-- **Two-sided Arzelà–Ascoli complete-orbit extraction at an ω-limit point** (with uniform
convergence on every compact interval `[a, b]`): given a compact set `K`, a continuous vector field
`v` on `K`, a forward trajectory `γ` on `[t₀, ∞)` staying in `K`, and `x₀ ∈ ODE.omegaLimitSet γ`,
there exist a complete two-sided solution `z` with `z 0 = x₀` staying in `ODE.omegaLimitSet γ` and
a strictly increasing sequence `τ k → ∞` (`t₀ ≤ τ k`) such that `γ (τ k + ·) → z` uniformly on
every compact interval `Set.Icc a b`. -/
theorem exists_completeSol_tendstoUniformlyOn_omegaLimitSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : ContinuousOn v K)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    {x₀ : E} (hx₀ : x₀ ∈ omegaLimitSet γ) :
    ∃ (z : ℝ → E) (τ : ℕ → ℝ),
      z 0 = x₀ ∧ IsCompleteODESol v (omegaLimitSet γ) z ∧
      StrictMono τ ∧ (∀ k : ℕ, t₀ ≤ τ k) ∧ Tendsto τ atTop atTop ∧
      ∀ a b : ℝ, TendstoUniformlyOn (fun k s ↦ γ (τ k + s)) z atTop (Icc a b) := by
  classical
  obtain ⟨s₀, -, hs₀_top, hs₀_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge t₀).mp hx₀
  obtain ⟨φ₀, hφ₀_mono, hτ₀_mono, hφ₀_ge⟩ := exists_strictMono_subseq_ge_add hs₀_top t₀
  let τ₀ : ℕ → ℝ := s₀ ∘ φ₀
  have hτ₀_lim : Tendsto (γ ∘ τ₀) atTop (𝓝 x₀) := hs₀_lim.comp hφ₀_mono.tendsto_atTop
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn hv).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ x ∈ K, ‖v x‖ ≤ M := fun x hx ↦ (hM₀ _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let I : ℕ → Set ℝ := fun m ↦ Icc (-(m + 1 : ℝ)) (m + 1)
  have hstep : ∀ (m : ℕ) (idx : {idx : ℕ → ℕ // StrictMono idx}),
      {pair : {idx' : ℕ → ℕ // StrictMono idx'} × (ℝ → E) //
        (∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (∀ k, k < ρ k) ∧ pair.1.val = idx.val ∘ ρ) ∧
        TendstoUniformlyOn (fun k s ↦ γ (τ₀ (pair.1.val k) + s)) pair.2 atTop (I m)} := by
    intro m idx
    let F : ℕ → ℝ → E := fun k s ↦ γ (τ₀ (idx.val (k + (m + 1))) + s)
    have hge_t₀ : ∀ k, ∀ s ∈ I m, t₀ ≤ τ₀ (idx.val (k + (m + 1))) + s := fun k s hs ↦ by
      have hk_le : (m + 1 : ℝ) ≤ idx.val (k + (m + 1)) := by
        exact_mod_cast (Nat.le_add_left (m + 1) k).trans (idx.property.id_le _)
      have hτ_ge : t₀ + (m + 1 : ℝ) ≤ τ₀ (idx.val (k + (m + 1))) := by
        dsimp only [τ₀, Function.comp_apply]
        linarith [hφ₀_ge (idx.val (k + (m + 1)))]
      linarith [hs.1]
    have hF_mem : ∀ k, ∀ s ∈ I m, F k s ∈ K := fun k s hs ↦ (hγ _ (hge_t₀ k s hs)).1
    have hF_lip : ∀ k, ∀ s ∈ I m, ∀ t ∈ I m, ‖F k t - F k s‖ ≤ M * ‖t - s‖ := fun k s hs t ht ↦
      by simpa only [Real.norm_eq_abs, add_sub_add_left_eq_sub] using
        isLipschitz_of_isCompact_hasDerivWithinAt hγ hM_bd (hge_t₀ k s hs) (hge_t₀ k t ht)
    have hF_eq : EquicontinuousOn F (I m) := equicontinuousOn_of_lipschitzOn hM_nn hF_lip
    have hex_unif := hF_eq.exists_subseq_tendstoUniformly isCompact_Icc hK hF_mem
    let g : I m →ᵇ E := Classical.choose hex_unif
    let φ : ℕ → ℕ := Classical.choose (Classical.choose_spec hex_unif)
    have hφ_spec := Classical.choose_spec (Classical.choose_spec hex_unif)
    let f : ℝ → E := fun s ↦ if hs : s ∈ I m then g ⟨s, hs⟩ else x₀
    let ρ : ℕ → ℕ := fun k ↦ φ k + (m + 1)
    have hρ_mono : StrictMono ρ := fun a b hab ↦ Nat.add_lt_add_right (hφ_spec.1 hab) _
    have hρ_lt : ∀ k, k < ρ k := fun k ↦ by
      have hk_id : k ≤ φ k := hφ_spec.1.id_le k
      dsimp [ρ]
      omega
    have hunif_on : TendstoUniformlyOn (fun k s ↦ γ (τ₀ (idx.val (ρ k)) + s)) f atTop (I m) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hφ_spec.2 ε hε] with k hk s hs
      simpa only [f, dite_eq_left hs, F, ρ] using hk ⟨s, hs⟩
    exact ⟨⟨⟨idx.val ∘ ρ, idx.property.comp hρ_mono⟩, f⟩, ⟨ρ, hρ_mono, hρ_lt, rfl⟩, hunif_on⟩
  let stage : ℕ → {idx : ℕ → ℕ // StrictMono idx} × (ℝ → E) := fun m ↦
    Nat.rec (⟨id, strictMono_id⟩, fun _ ↦ x₀)
      (fun j prev ↦ (hstep j prev.1).val) m
  have hstage_unif : ∀ m : ℕ,
      TendstoUniformlyOn (fun k s ↦ γ (τ₀ ((stage (m + 1)).1.val k) + s))
        (stage (m + 1)).2 atTop (I m) := fun m ↦ (hstep m (stage m).1).property.2
  have hstage_sub : ∀ m r j : ℕ, ∃ p : ℕ, j ≤ p ∧
      (stage (m + r)).1.val j = (stage m).1.val p := by
    intro m r
    induction r with
    | zero => intro j; exact ⟨j, le_rfl, rfl⟩
    | succ r ih =>
      intro j
      obtain ⟨ρ, -, hρ_lt, hcomp⟩ := (hstep (m + r) (stage (m + r)).1).property.1
      have hst : (stage (m + r + 1)).1.val j = (stage (m + r)).1.val (ρ j) :=
        congrFun hcomp j
      obtain ⟨p, hp_ge, hp_eq⟩ := ih (ρ j)
      exact ⟨p, le_trans (hρ_lt j).le hp_ge, hst.trans hp_eq⟩
  let diag : ℕ → ℕ := fun k ↦ (stage k).1.val k
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨ρ, -, hρ_lt, hcomp⟩ := (hstep k (stage k).1).property.1
    have heq : diag (k + 1) = (stage k).1.val (ρ (k + 1)) := congrFun hcomp (k + 1)
    rw [heq]
    exact (stage k).1.property (lt_trans (Nat.lt_succ_self k) (hρ_lt (k + 1)))
  let τ : ℕ → ℝ := τ₀ ∘ diag
  have hτ_mono : StrictMono τ := hτ₀_mono.comp hdiag_mono
  have hτ_ge : ∀ k : ℕ, t₀ ≤ τ k := fun k ↦
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hφ₀_ge (diag k))
  have hτ_top : Tendsto τ atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ ↦ t₀ + (k : ℝ)) (fun k ↦ by
        have hkd : (k : ℝ) ≤ diag k := by exact_mod_cast hdiag_mono.id_le k
        dsimp only [τ, τ₀, Function.comp_apply]
        linarith [hφ₀_ge (diag k)])
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have hdiag_unif : ∀ m : ℕ,
      TendstoUniformlyOn (fun k s ↦ γ (τ k + s)) (stage (m + 1)).2 atTop (I m) := by
    intro m
    choose ρ_m hρ_ge hρ_eq using fun r ↦ hstage_sub (m + 1) r (m + 1 + r)
    have hρ_top : Tendsto ρ_m atTop atTop :=
      tendsto_atTop_mono (fun r ↦ (Nat.le_add_left r (m + 1)).trans (hρ_ge r)) tendsto_id
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hstage_unif m) ε hε)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hρ_top.eventually (eventually_ge_atTop K₀))
    refine eventually_atTop.mpr ⟨m + 1 + R₀, fun k hk s hs ↦ ?_⟩
    have hsub_add : m + 1 + (k - (m + 1)) = k := by omega
    have hdiag_eq : diag k = (stage (m + 1)).1.val (ρ_m (k - (m + 1))) := by
      have := hρ_eq (k - (m + 1))
      rwa [hsub_add] at this
    change dist ((stage (m + 1)).2 s) (γ (τ₀ (diag k) + s)) < ε
    rw [hdiag_eq]
    exact hK₀ _ (hR₀ _ (by omega)) s hs
  let z : ℝ → E := fun s ↦ (stage (Nat.floor |s| + 1)).2 s
  have hz_eq : ∀ m : ℕ, ∀ s ∈ I m, z s = (stage (m + 1)).2 s := fun m s hs ↦ by
    let n : ℕ := Nat.floor |s|
    have hsn : s ∈ I n := by
      have habs : |s| < (n : ℝ) + 1 := Nat.lt_floor_add_one |s|
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    exact tendsto_nhds_unique ((hdiag_unif n).tendsto_at hsn) ((hdiag_unif m).tendsto_at hs)
  have hz_unif_I : ∀ m : ℕ, TendstoUniformlyOn (fun k s ↦ γ (τ k + s)) z atTop (I m) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hdiag_unif m) ε hε] with k hk s hs
    simpa only [hz_eq m s hs] using hk s hs
  have hz_unif : ∀ a b : ℝ, TendstoUniformlyOn (fun k s ↦ γ (τ k + s)) z atTop (Icc a b) := by
    intro a b
    let m : ℕ := Nat.ceil (max |a| |b|)
    have hsub : Icc a b ⊆ I m := fun s hs ↦ by
      have hmax : max |a| |b| ≤ (m : ℝ) := Nat.le_ceil _
      have habs : |s| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [hs.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hs.2, le_abs_self b, le_max_right |a| |b|]⟩
      have hsm : |s| ≤ m + 1 := habs.trans (hmax.trans (by linarith))
      exact ⟨by linarith [(abs_le.mp hsm).1], by linarith [(abs_le.mp hsm).2]⟩
    exact (hz_unif_I m).mono hsub
  have hz0_lim : Tendsto (fun k ↦ γ (τ k)) atTop (𝓝 (z 0)) := by
    have h0I : (0 : ℝ) ∈ I 0 := by simp [I]
    simpa only [add_zero] using (hz_unif_I 0).tendsto_at h0I
  have hz0 : z 0 = x₀ :=
    tendsto_nhds_unique hz0_lim (hτ₀_lim.comp hdiag_mono.tendsto_atTop)
  have hz_omega : ∀ s : ℝ, z s ∈ omegaLimitSet γ := fun s ↦ by
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun k ↦ τ k + s, tendsto_atTop_add_const_right atTop s hτ_top, ?_⟩
    exact (hz_unif s s).tendsto_at ⟨le_rfl, le_rfl⟩
  have hz_K : ∀ s : ℝ, z s ∈ K := fun s ↦
    omegaLimitSet_subset_of_isCompact hK (fun t ht ↦ (hγ t ht).1) (hz_omega s)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (v (z s)) s := fun s ↦
    hasDerivAt_of_tendstoUniformlyOn_shifted hv hγ hτ_top hz_K hz_unif s
  exact ⟨z, τ, hz0, ⟨hz_omega, hz_deriv⟩, hτ_mono, hτ_ge, hτ_top, hz_unif⟩

/-- **Two-sided Arzelà–Ascoli complete-orbit existence at an ω-limit point**: every
`x₀ ∈ ODE.omegaLimitSet γ` of a forward trajectory `γ` in a compact set `K` (with `v` continuous on
`K`) is the `t = 0` value of a complete two-sided solution `z` staying in `ODE.omegaLimitSet γ`. -/
theorem exists_completeSol_mem_omegaLimitSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : ContinuousOn v K)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    {x₀ : E} (hx₀ : x₀ ∈ omegaLimitSet γ) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ IsCompleteODESol v (omegaLimitSet γ) z := by
  obtain ⟨z, -, hz0, hz_sol, -⟩ :=
    exists_completeSol_tendstoUniformlyOn_omegaLimitSet_of_isCompact hK hv hγ hx₀
  exact ⟨z, hz0, hz_sol⟩

/-- **Two-sided Arzelà–Ascoli complete-orbit extraction at an α-limit point** (with uniform
convergence on every compact interval `[a, b]`): time-reversed counterpart of
`ODE.exists_completeSol_tendstoUniformlyOn_omegaLimitSet_of_isCompact`. -/
theorem exists_completeSol_tendstoUniformlyOn_alphaLimitSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : ContinuousOn v K)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≤ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Iic t₀) t)
    {x₀ : E} (hx₀ : x₀ ∈ alphaLimitSet γ) :
    ∃ (z : ℝ → E) (τ : ℕ → ℝ),
      z 0 = x₀ ∧ IsCompleteODESol v (alphaLimitSet γ) z ∧
      StrictAnti τ ∧ (∀ k : ℕ, τ k ≤ t₀) ∧ Tendsto τ atTop atBot ∧
      ∀ a b : ℝ, TendstoUniformlyOn (fun k s ↦ γ (τ k + s)) z atTop (Icc a b) := by
  let γ_rev : ℝ → E := fun t ↦ γ (-t)
  let v_rev : E → E := fun x ↦ -v x
  have hγ_rev : ∀ t ≥ -t₀, γ_rev t ∈ K ∧ HasDerivWithinAt γ_rev (v_rev (γ_rev t)) (Ici (-t₀)) t :=
    fun t ht ↦ by
      have hnt : -t ≤ t₀ := by linarith
      have hmaps : MapsTo (Neg.neg : ℝ → ℝ) (Ici (-t₀)) (Iic t₀) := fun s hs ↦ by
        change -s ≤ t₀; linarith [mem_Ici.mp hs]
      have hd := (hγ (-t) hnt).2.scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
      refine ⟨(hγ (-t) hnt).1, ?_⟩
      simpa only [γ_rev, v_rev, Function.comp_def, neg_smul, one_smul] using hd
  have hx₀_rev : x₀ ∈ omegaLimitSet γ_rev := by rwa [omegaLimitSet_neg]
  obtain ⟨z_rev, τ_rev, hz0, hz_sol, hτ_mono, hτ_ge, hτ_top, hunif⟩ :=
    exists_completeSol_tendstoUniformlyOn_omegaLimitSet_of_isCompact hK hv.neg hγ_rev hx₀_rev
  let z : ℝ → E := fun s ↦ z_rev (-s)
  let τ : ℕ → ℝ := fun k ↦ -τ_rev k
  have hz_sol' : IsCompleteODESol v (alphaLimitSet γ) z := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [alphaLimitSet_eq_omegaLimitSet_neg]; exact hz_sol.mem (-t)
    · have hd := (hz_sol.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)
      simpa only [z, v_rev, Function.comp_def, neg_smul, one_smul, Pi.neg_apply, neg_neg] using hd
  refine ⟨z, τ, by simp [z, hz0], hz_sol', fun a b hab ↦ neg_lt_neg (hτ_mono hab),
    fun k ↦ by dsimp [τ]; linarith [hτ_ge k], tendsto_neg_atTop_atBot.comp hτ_top, fun a b ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif (-b) (-a)) ε hε] with k hk s hs
  have hneg : -s ∈ Icc (-b) (-a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have heq : γ (τ k + s) = γ_rev (τ_rev k + (-s)) := by
    simp only [γ_rev, τ]; ring_nf
  simpa only [z, heq] using hk (-s) hneg

/-- **Two-sided Arzelà–Ascoli complete-orbit existence at an α-limit point**: every
`x₀ ∈ ODE.alphaLimitSet γ` of a backward trajectory `γ` in a compact set `K` (with `v` continuous
on `K`) is the `t = 0` value of a complete two-sided solution `z` staying in `ODE.alphaLimitSet γ`.
-/
theorem exists_completeSol_mem_alphaLimitSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : ContinuousOn v K)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≤ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Iic t₀) t)
    {x₀ : E} (hx₀ : x₀ ∈ alphaLimitSet γ) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ IsCompleteODESol v (alphaLimitSet γ) z := by
  obtain ⟨z, -, hz0, hz_sol, -⟩ :=
    exists_completeSol_tendstoUniformlyOn_alphaLimitSet_of_isCompact hK hv hγ hx₀
  exact ⟨z, hz0, hz_sol⟩

/-- **Invariance of `ODE.omegaLimitSet` (Peano form)**: for every `x₀ ∈ ODE.omegaLimitSet γ` and
every `t : ℝ`, there exists a complete solution `z` in `K` with `z 0 = x₀` and
`z t ∈ ODE.omegaLimitSet γ`. -/
theorem isInvariant_omegaLimitSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : ContinuousOn v K)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t) :
    ∀ x₀ ∈ omegaLimitSet γ, ∀ t : ℝ,
      ∃ z : ℝ → E, z 0 = x₀ ∧ IsCompleteODESol v K z ∧ z t ∈ omegaLimitSet γ := by
  intro x₀ hx₀ t
  obtain ⟨z, hz0, hz_sol⟩ := exists_completeSol_mem_omegaLimitSet_of_isCompact hK hv hγ hx₀
  exact ⟨z, hz0, hz_sol.mono (omegaLimitSet_subset_of_isCompact hK fun s hs ↦ (hγ s hs).1),
    hz_sol.mem t⟩

/-- **Invariance of `ODE.alphaLimitSet` (Peano form)**: for every `x₀ ∈ ODE.alphaLimitSet γ` and
every `t : ℝ`, there exists a complete solution `z` in `K` with `z 0 = x₀` and
`z t ∈ ODE.alphaLimitSet γ`. -/
theorem isInvariant_alphaLimitSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : ContinuousOn v K)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≤ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Iic t₀) t) :
    ∀ x₀ ∈ alphaLimitSet γ, ∀ t : ℝ,
      ∃ z : ℝ → E, z 0 = x₀ ∧ IsCompleteODESol v K z ∧ z t ∈ alphaLimitSet γ := by
  intro x₀ hx₀ t
  obtain ⟨z, hz0, hz_sol⟩ := exists_completeSol_mem_alphaLimitSet_of_isCompact hK hv hγ hx₀
  exact ⟨z, hz0, hz_sol.mono (alphaLimitSet_subset_of_isCompact hK fun s hs ↦ (hγ s hs).1),
    hz_sol.mem t⟩

/-- **Strong invariance of `ODE.omegaLimitSet` under `LocallyLipschitzOn`**: any complete ODE
solution `z` in `K` meeting `ODE.omegaLimitSet γ` at one time `t₁` remains in `ODE.omegaLimitSet γ`
for all `t : ℝ`. -/
theorem isInvariant_omegaLimitSet_of_locallyLipschitzOn
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : LocallyLipschitzOn K v)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    {z : ℝ → E} (hz : IsCompleteODESol v K z) {t₁ : ℝ} (hz₁ : z t₁ ∈ omegaLimitSet γ) :
    ∀ t : ℝ, z t ∈ omegaLimitSet γ := by
  obtain ⟨w, hw0, hw_sol⟩ :=
    exists_completeSol_mem_omegaLimitSet_of_isCompact hK hv.continuousOn hγ hz₁
  have hwK : IsCompleteODESol v K w :=
    hw_sol.mono (omegaLimitSet_subset_of_isCompact hK fun s hs ↦ (hγ s hs).1)
  have heq : (fun s ↦ z (t₁ + s)) = w :=
    eq_of_isCompleteODESol_of_locallyLipschitzOn hv (hz.shift t₁) hwK
      (by simp [hw0]) (t₀ := 0)
  intro t
  have hzt : z t = w (t - t₁) := by
    have := congrFun heq (t - t₁)
    simpa [add_sub_cancel] using this
  rw [hzt]
  exact hw_sol.mem (t - t₁)

/-- **Strong invariance of `ODE.alphaLimitSet` under `LocallyLipschitzOn`**: any complete ODE
solution `z` in `K` meeting `ODE.alphaLimitSet γ` at one time `t₁` remains in `ODE.alphaLimitSet γ`
for all `t : ℝ`. -/
theorem isInvariant_alphaLimitSet_of_locallyLipschitzOn
    {K : Set E} (hK : IsCompact K) {v : E → E} (hv : LocallyLipschitzOn K v)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≤ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Iic t₀) t)
    {z : ℝ → E} (hz : IsCompleteODESol v K z) {t₁ : ℝ} (hz₁ : z t₁ ∈ alphaLimitSet γ) :
    ∀ t : ℝ, z t ∈ alphaLimitSet γ := by
  obtain ⟨w, hw0, hw_sol⟩ :=
    exists_completeSol_mem_alphaLimitSet_of_isCompact hK hv.continuousOn hγ hz₁
  have hwK : IsCompleteODESol v K w :=
    hw_sol.mono (alphaLimitSet_subset_of_isCompact hK fun s hs ↦ (hγ s hs).1)
  have heq : (fun s ↦ z (t₁ + s)) = w :=
    eq_of_isCompleteODESol_of_locallyLipschitzOn hv (hz.shift t₁) hwK
      (by simp [hw0]) (t₀ := 0)
  intro t
  have hzt : z t = w (t - t₁) := by
    have := congrFun heq (t - t₁)
    simpa [add_sub_cancel] using this
  rw [hzt]
  exact hw_sol.mem (t - t₁)

/-- For a globally Lipschitz vector field `v` on a Banach space `E`, `ODE.omegaLimitSet γ` of any
forward trajectory staying in a compact set `K` is `IsInvariant` under `TauCeti.flowOfLipschitz`. -/
theorem isInvariant_flowOfLipschitz_omegaLimitSet_of_isCompact [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t) :
    IsInvariant (TauCeti.flowOfLipschitz v hv) (omegaLimitSet γ) := by
  intro t x₀ hx₀
  obtain ⟨z, hz0, hz_sol⟩ :=
    exists_completeSol_mem_omegaLimitSet_of_isCompact hK hv.continuous.continuousOn hγ hx₀
  have hflow := TauCeti.eq_flowOfLipschitz hv hz_sol.hasDerivAt t
  rw [hz0] at hflow
  rw [← hflow]
  exact hz_sol.mem t

/-- For a globally Lipschitz vector field `v` on a Banach space `E`, `ODE.alphaLimitSet γ` of any
backward trajectory staying in a compact set `K` is `IsInvariant` under
`TauCeti.flowOfLipschitz`. -/
theorem isInvariant_flowOfLipschitz_alphaLimitSet_of_isCompact [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≤ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Iic t₀) t) :
    IsInvariant (TauCeti.flowOfLipschitz v hv) (alphaLimitSet γ) := by
  intro t x₀ hx₀
  obtain ⟨z, hz0, hz_sol⟩ :=
    exists_completeSol_mem_alphaLimitSet_of_isCompact hK hv.continuous.continuousOn hγ hx₀
  have hflow := TauCeti.eq_flowOfLipschitz hv hz_sol.hasDerivAt t
  rw [hz0] at hflow
  rw [← hflow]
  exact hz_sol.mem t

end CompleteSolExtraction

/-! ### 3. LaSalle Zero-Dissipation Omega-Limit Criterion -/

section LaSalle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **LaSalle zero-dissipation ω-limit criterion**: if `γ` stays in a compact set `K` for `t ≥ t₀`
solving `HasDerivWithinAt γ (v (γ t)) (Ici t₀) t` with `v, V, W` continuous on `K`, `W ≥ 0` on
`K`, and right-derivative dissipation `(V ∘ γ)' ≤ -W ∘ γ` on `[t₀, ∞)`, then:
1. `ODE.omegaLimitSet γ ⊆ {y ∈ K | W y = 0}`;
2. `V ∘ γ` converges as `t → ∞` to a limit `c`, and `V y = c` for every `y ∈ ODE.omegaLimitSet γ`.
-/
theorem omegaLimitSet_subset_zeroSet_of_isCompact
    {K : Set E} (hK : IsCompact K) {v : E → E} {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hv : ContinuousOn v K) {V W : E → ℝ} (hV : ContinuousOn V K) (hW : ContinuousOn W K)
    (hW_nonneg : ∀ y ∈ K, 0 ≤ W y) {vd : ℝ → ℝ}
    (hVd : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ γ) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ t₀, vd t ≤ -W (γ t)) :
    omegaLimitSet γ ⊆ {y ∈ K | W y = 0} ∧
      ∃ c : ℝ, Tendsto (V ∘ γ) atTop (𝓝 c) ∧ ∀ y ∈ omegaLimitSet γ, V y = c := by
  have hγ_cont : ContinuousOn γ (Ici t₀) := fun t ht ↦ (hγ t ht).2.continuousWithinAt
  have hVγ_cont : ContinuousOn (V ∘ γ) (Ici t₀) :=
    hV.comp hγ_cont fun t ht ↦ (hγ t ht).1
  have hanti : AntitoneOn (V ∘ γ) (Ici t₀) := by
    intro a ha b _ hab
    have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := V ∘ γ) (f' := vd)
      (δ := V (γ a)) (K := 0) (ε := 0) (a := a) (b := b)
      (hVγ_cont.mono fun s hs ↦ ha.trans hs.1)
      (fun s hs _ hr ↦ (hVd s (ha.trans hs.1)).liminf_right_slope_le hr)
      le_rfl
      (fun s hs ↦ by
        have hs0 : t₀ ≤ s := ha.trans hs.1
        simpa using (hVd_le s hs0).trans (neg_nonpos.mpr (hW_nonneg _ (hγ s hs0).1)))
      b ⟨hab, le_rfl⟩
    simpa [gronwallBound_K0] using hgr
  have hV_bdd : BddBelow ((V ∘ γ) '' Ici t₀) := by
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hV).bddBelow
    exact ⟨m, fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hm ⟨γ t, (hγ t ht).1, rfl⟩⟩
  let c : ℝ := sInf ((V ∘ γ) '' Ici t₀)
  have hV_lim : Tendsto (V ∘ γ) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne : ((V ∘ γ) '' Ici t₀).Nonempty := ⟨V (γ t₀), t₀, le_rfl, rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTc⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right c hε)
    refine ⟨max T t₀, fun s hs ↦ ?_⟩
    have hs0 : t₀ ≤ s := (le_max_right T t₀).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hV_bdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T t₀).trans hs)]
  have hω_K : omegaLimitSet γ ⊆ K := omegaLimitSet_subset_of_isCompact hK fun t ht ↦ (hγ t ht).1
  have hω_V : ∀ y ∈ omegaLimitSet γ, V y = c := fun y hy ↦ by
    have hyK : y ∈ K := hω_K hy
    obtain ⟨s, hs_ge, hs_top, hs_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge t₀).mp hy
    have h1 : Tendsto (fun k ↦ V (γ (s k))) atTop (𝓝 (V y)) :=
      (hV.continuousWithinAt hyK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (Eventually.of_forall fun k ↦ (hγ _ (hs_ge k)).1))
    have h2 : Tendsto (fun k ↦ V (γ (s k))) atTop (𝓝 c) := hV_lim.comp hs_top
    exact tendsto_nhds_unique h1 h2
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn hv).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_bd : ∀ x ∈ K, ‖v x‖ ≤ M := fun x hx ↦ (hM₀ _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hω_W : omegaLimitSet γ ⊆ {y ∈ K | W y = 0} := fun y hy ↦ by
    have hyK : y ∈ K := hω_K hy
    refine ⟨hyK, ?_⟩
    by_contra hne
    have hWy_pos : 0 < W y := lt_of_le_of_ne (hW_nonneg y hyK) (Ne.symm hne)
    set d : ℝ := W y / 2
    obtain ⟨η, hη, hWη⟩ := Metric.continuousOn_iff.mp hW y hyK d (half_pos hWy_pos)
    set δ : ℝ := η / (2 * max M 1)
    have hδ : 0 < δ := div_pos hη (mul_pos zero_lt_two hM'pos)
    obtain ⟨τ, hτ_ge, hτ_top, hτ_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge t₀).mp hy
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hτ_lim (η / 2) (half_pos hη)
    have hev_drop : ∀ᶠ k in atTop, V (γ (τ k + δ)) - V (γ (τ k)) ≤ -d * δ := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hτk : t₀ ≤ τ k := hτ_ge k
      have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := V ∘ γ) (f' := vd)
        (δ := V (γ (τ k))) (K := 0) (ε := -d) (a := τ k) (b := τ k + δ)
        (hVγ_cont.mono fun s hs ↦ hτk.trans hs.1)
        (fun s hs _ hr ↦ (hVd s (hτk.trans hs.1)).liminf_right_slope_le hr)
        le_rfl
        (fun s hs ↦ by
          have hs0 : t₀ ≤ s := hτk.trans hs.1
          have hdist : dist (γ s) y < η := by
            rw [dist_eq_norm]
            calc ‖γ s - y‖ ≤ ‖γ s - γ (τ k)‖ + ‖γ (τ k) - y‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ M * |s - τ k| + ‖γ (τ k) - y‖ := by
                  gcongr; exact isLipschitz_of_isCompact_hasDerivWithinAt hγ hM_bd hτk hs0
              _ ≤ max M 1 * |s - τ k| + ‖γ (τ k) - y‖ := by
                  gcongr; exact le_max_left M 1
              _ ≤ max M 1 * δ + ‖γ (τ k) - y‖ := by
                  gcongr
                  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
                  linarith [hs.2]
              _ < max M 1 * δ + η / 2 := by
                  have hnk : ‖γ (τ k) - y‖ < η / 2 := by
                    simpa only [dist_eq_norm, Function.comp_apply] using hN k hk
                  linarith
              _ = η := by dsimp [δ]; field_simp [hM'pos.ne']; ring
          have hclose := hWη (γ s) (hγ s hs0).1 hdist
          rw [Real.dist_eq] at hclose
          have hd_eq : W y - d = d := by dsimp [d]; ring
          linarith [(abs_lt.mp hclose).1, hVd_le s hs0, hd_eq])
        (τ k + δ) ⟨le_add_of_nonneg_right hδ.le, le_rfl⟩
      simp only [gronwallBound_K0, add_sub_cancel_left, Function.comp_apply] at hgr
      linarith
    have hdiff : Tendsto (fun k ↦ V (γ (τ k + δ)) - V (γ (τ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        (hV_lim.comp (tendsto_atTop_add_const_right atTop δ hτ_top)).sub (hV_lim.comp hτ_top)
    have hle0 : (0 : ℝ) ≤ -d * δ := le_of_tendsto hdiff hev_drop
    have hd_pos : 0 < d := half_pos hWy_pos
    nlinarith
  exact ⟨hω_W, c, hV_lim, hω_V⟩

/-- **LaSalle complete-orbit invariance**: under the hypotheses of
`ODE.omegaLimitSet_subset_zeroSet_of_isCompact`, every `x₀ ∈ ODE.omegaLimitSet γ` lies on a
complete two-sided ODE solution `z` remaining in `{y ∈ K | W y = 0} ∩ ODE.omegaLimitSet γ` with
`V (z t) = V x₀` for all `t : ℝ`. -/
theorem exists_completeSol_mem_zeroSet_of_lasalle
    {K : Set E} (hK : IsCompact K) {v : E → E} {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hv : ContinuousOn v K) {V W : E → ℝ} (hV : ContinuousOn V K) (hW : ContinuousOn W K)
    (hW_nonneg : ∀ y ∈ K, 0 ≤ W y) {vd : ℝ → ℝ}
    (hVd : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ γ) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ t₀, vd t ≤ -W (γ t)) {x₀ : E} (hx₀ : x₀ ∈ omegaLimitSet γ) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ IsCompleteODESol v {y ∈ K | W y = 0} z ∧
      ∀ t : ℝ, z t ∈ omegaLimitSet γ ∧ V (z t) = V x₀ := by
  obtain ⟨hsub, c, -, hVc⟩ :=
    omegaLimitSet_subset_zeroSet_of_isCompact hK hγ hv hV hW hW_nonneg hVd hVd_le
  obtain ⟨z, hz0, hz_sol⟩ := exists_completeSol_mem_omegaLimitSet_of_isCompact hK hv hγ hx₀
  exact ⟨z, hz0, hz_sol.mono hsub, fun t ↦ ⟨hz_sol.mem t, (hVc _ (hz_sol.mem t)).trans
    (hVc x₀ hx₀).symm⟩⟩

/-- **LaSalle convergence for totally disconnected zero sets**: under the hypotheses of
`ODE.omegaLimitSet_subset_zeroSet_of_isCompact`, if `{y ∈ K | W y = 0}` is totally disconnected,
then `γ t` converges as `t → ∞` to a point of `{y ∈ K | W y = 0}`. -/
theorem tendsto_atTop_of_lasalle_totallyDisconnected
    {K : Set E} (hK : IsCompact K) {v : E → E} {γ : ℝ → E} {t₀ : ℝ}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hv : ContinuousOn v K) {V W : E → ℝ} (hV : ContinuousOn V K) (hW : ContinuousOn W K)
    (hW_nonneg : ∀ y ∈ K, 0 ≤ W y) {vd : ℝ → ℝ}
    (hVd : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ γ) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ t₀, vd t ≤ -W (γ t))
    (hTD : IsTotallyDisconnected {y ∈ K | W y = 0}) :
    ∃ y ∈ {y ∈ K | W y = 0}, Tendsto γ atTop (𝓝 y) := by
  obtain ⟨hsub, -⟩ :=
    omegaLimitSet_subset_zeroSet_of_isCompact hK hγ hv hV hW hW_nonneg hVd hVd_le
  exact exists_tendsto_atTop_of_omegaLimitSet_subset_isTotallyDisconnected hK
    (fun t ht ↦ (hγ t ht).2.continuousWithinAt) (fun t ht ↦ (hγ t ht).1) hTD hsub

/-- **Full two-sided LaSalle convergence theorem**: under the hypotheses of
`ODE.omegaLimitSet_subset_zeroSet_of_isCompact`, if every complete two-sided ODE solution staying
in `{y ∈ K | W y = 0}` is identically equal to `eqPt`, then `γ t → eqPt` as `t → ∞`. -/
theorem tendsto_of_lasalle_completeSol
    {K : Set E} (hK : IsCompact K) {v : E → E} {γ : ℝ → E} {t₀ : ℝ} {eqPt : E}
    (hγ : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici t₀) t)
    (hv : ContinuousOn v K) {V W : E → ℝ} (hV : ContinuousOn V K) (hW : ContinuousOn W K)
    (hW_nonneg : ∀ y ∈ K, 0 ≤ W y) {vd : ℝ → ℝ}
    (hVd : ∀ t ≥ t₀, HasDerivWithinAt (V ∘ γ) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ t₀, vd t ≤ -W (γ t))
    (hinv : ∀ z : ℝ → E, IsCompleteODESol v {y ∈ K | W y = 0} z → ∀ t : ℝ, z t = eqPt) :
    Tendsto γ atTop (𝓝 eqPt) := by
  have hsub_sing : omegaLimitSet γ ⊆ {eqPt} := fun x₀ hx₀ ↦ by
    obtain ⟨z, hz0, hz_sol, -⟩ :=
      exists_completeSol_mem_zeroSet_of_lasalle hK hγ hv hV hW hW_nonneg hVd hVd_le hx₀
    exact hz0.symm.trans (hinv z hz_sol 0)
  obtain ⟨y, hy, hlim⟩ := exists_tendsto_atTop_of_omegaLimitSet_subset_finite hK
    (fun t ht ↦ (hγ t ht).2.continuousWithinAt) (fun t ht ↦ (hγ t ht).1)
    (Set.finite_singleton eqPt) hsub_sing
  rw [mem_singleton_iff] at hy
  exact hy ▸ hlim

end LaSalle

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

private lemma omegaLimitSet_eq_empty_of_tendsto_atTop {f : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) : omegaLimitSet f = ∅ := by
  ext x
  simp only [mem_omegaLimitSet_iff, mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨s, hs_top, hs_lim⟩ := mem_omegaLimitSet_iff_exists_seq.mp hx
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((hf.comp hs_top).eventually (eventually_gt_atTop (x + 1)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hs_lim.eventually (Iio_mem_nhds (lt_add_one x)))
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := mem_Iio.mp (hN₂ (max N₁ N₂) (le_max_right _ _))
  simp only [Function.comp_apply] at h1 h2
  linarith

private lemma omegaLimitSet_eq_empty_of_tendsto_atBot {f : ℝ → ℝ}
    (hf : Tendsto f atTop atBot) : omegaLimitSet f = ∅ := by
  ext x
  simp only [mem_omegaLimitSet_iff, mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨s, hs_top, hs_lim⟩ := mem_omegaLimitSet_iff_exists_seq.mp hx
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp ((hf.comp hs_top).eventually (eventually_lt_atBot (x - 1)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hs_lim.eventually (Ioi_mem_nhds (sub_one_lt x)))
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := mem_Ioi.mp (hN₂ (max N₁ N₂) (le_max_right _ _))
  simp only [Function.comp_apply] at h1 h2
  linarith

private lemma norm_toLp_cos_sin (t : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos t, Real.sin t]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![Real.cos t, Real.sin t]‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t])]

/-- **Positive planar rotation / circle witness on `EuclideanSpace ℝ (Fin 2)`**:
`γ t = (cos t, sin t)` for `v (x, y) = (-y, x)` is a complete two-sided ODE solution on
`Metric.sphere 0 1`, satisfies `ODE.omegaLimitSet γ = Metric.sphere 0 1` and
`ODE.alphaLimitSet γ = Metric.sphere 0 1`, and is `IsInvariant` under `TauCeti.flowOfLipschitz`. -/
theorem planarRotation_twoSidedLimit_witness :
    ∃ (v : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsCompleteODESol v (Metric.sphere 0 1) γ ∧
      omegaLimitSet γ = Metric.sphere 0 1 ∧
      alphaLimitSet γ = Metric.sphere 0 1 ∧
      IsInvariant (TauCeti.flowOfLipschitz v v.lipschitzWith) (omegaLimitSet γ) ∧
      IsInvariant (TauCeti.flowOfLipschitz v v.lipschitzWith) (alphaLimitSet γ) := by
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let vLin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y ↦ ![-(y 1), y 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.comp (vLin.toContinuousLinearMap.comp p)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hv_apply : ∀ x : EuclideanSpace ℝ (Fin 2), v x = WithLp.toLp 2 ![-(x 1), x 0] := by
    intro x; ext i; fin_cases i <;> simp [v, e, p, vLin]
  have hγ_eq : ∀ t : ℝ, γ t = Real.cos t • e₀ + Real.sin t • e₁ := fun t ↦ by
    ext i; fin_cases i <;> simp [γ, e₀, e₁]
  have hγ_sphere : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm]; exact norm_toLp_cos_sin t
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s • e₀ + Real.sin s • e₁)
        ((-Real.sin t) • e₀ + Real.cos t • e₁) t :=
      ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)).congr_deriv ?_
    rw [hv_apply]
    ext i; fin_cases i <;> simp [γ, e₀, e₁]
  have hsub_ω : omegaLimitSet γ ⊆ Metric.sphere 0 1 :=
    omegaLimitSet_subset_of_isClosed isClosed_sphere (t₀ := 0) fun t _ ↦ hγ_sphere t
  have hsub_α : alphaLimitSet γ ⊆ Metric.sphere 0 1 :=
    alphaLimitSet_subset_of_isClosed isClosed_sphere (t₀ := 0) fun t _ ↦ hγ_sphere t
  have hsup : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      p ∈ omegaLimitSet γ ∧ p ∈ alphaLimitSet γ := fun p hp ↦ by
    rw [mem_sphere_zero_iff_norm] at hp
    have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have h1 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_add_mul_I]
      simp [hsq]
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hz_norm
    let θ : ℝ := Complex.arg z
    have hcos : Real.cos θ = p 0 := by
      have h := Complex.cos_arg hz_ne
      simpa [z, hz_norm] using h
    have hsin : Real.sin θ = p 1 := by
      have h := Complex.sin_arg z
      simpa [z, hz_norm] using h
    have hγ_per : ∀ k : ℤ, γ (θ + (k : ℝ) * (2 * Real.pi)) = p := fun k ↦ by
      ext i
      fin_cases i
      · simp [γ, Real.cos_add_int_mul_two_pi, hcos]
      · simp [γ, Real.sin_add_int_mul_two_pi, hsin]
    have hg_top : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos
    have hg_bot : Tendsto (fun k : ℕ ↦ θ + (-(k : ℤ) : ℝ) * (2 * Real.pi)) atTop atBot := by
      have heq_f : (fun k : ℕ ↦ θ + (-(k : ℤ) : ℝ) * (2 * Real.pi)) =
          fun k : ℕ ↦ θ + -((k : ℝ) * (2 * Real.pi)) := by
        ext k; push_cast; ring
      rw [heq_f]
      exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hg_top)
    refine ⟨(mem_omegaLimitSet_iff_exists_seq).2 ⟨fun k : ℕ ↦ θ + (k : ℝ) * (2 * Real.pi),
        tendsto_atTop_add_const_left atTop θ hg_top, ?_⟩,
      (mem_alphaLimitSet_iff_exists_seq).2 ⟨fun k : ℕ ↦ θ + (-(k : ℤ) : ℝ) * (2 * Real.pi),
        hg_bot, ?_⟩⟩
    · have heq : (fun k : ℕ ↦ γ (θ + (k : ℝ) * (2 * Real.pi))) = fun _ ↦ p :=
        funext fun k ↦ by simpa using hγ_per (k : ℤ)
      simp [Function.comp_def, heq]
    · have heq : (fun k : ℕ ↦ γ (θ + (-(k : ℤ) : ℝ) * (2 * Real.pi))) = fun _ ↦ p :=
        funext fun k ↦ by simpa using hγ_per (-(k : ℤ))
      change Tendsto (fun k : ℕ ↦ γ (θ + (-(k : ℤ) : ℝ) * (2 * Real.pi))) atTop (𝓝 p)
      rw [heq]
      exact tendsto_const_nhds
  have hω_eq : omegaLimitSet γ = Metric.sphere 0 1 :=
    le_antisymm hsub_ω fun p hp ↦ (hsup p hp).1
  have hα_eq : alphaLimitSet γ = Metric.sphere 0 1 :=
    le_antisymm hsub_α fun p hp ↦ (hsup p hp).2
  refine ⟨v, γ, ⟨hγ_sphere, hγ_deriv⟩, hω_eq, hα_eq, ?_, ?_⟩
  · exact isInvariant_flowOfLipschitz_omegaLimitSet_of_isCompact
      (isCompact_sphere 0 1) v.lipschitzWith (t₀ := 0) fun t _ ↦
        ⟨hγ_sphere t, (hγ_deriv t).hasDerivWithinAt⟩
  · exact isInvariant_flowOfLipschitz_alphaLimitSet_of_isCompact
      (isCompact_sphere 0 1) v.lipschitzWith (t₀ := 0) fun t _ ↦
        ⟨hγ_sphere t, (hγ_deriv t).hasDerivWithinAt⟩

/-- **Sharpness (non-compact) witness**: without compact confinement, `γ₁ t = Real.exp t` solves
`IsCompleteODESol id univ γ₁` with `ODE.omegaLimitSet γ₁ = ∅` and `ODE.alphaLimitSet γ₁ = {0}`,
while `γ₂ t = t` solves `IsCompleteODESol (fun _ ↦ 1) univ γ₂` with both limit sets empty. -/
theorem unbounded_exp_and_linear_limitSet_witness :
    IsCompleteODESol (id : ℝ → ℝ) univ Real.exp ∧
      omegaLimitSet Real.exp = ∅ ∧
      alphaLimitSet Real.exp = {0} ∧
      IsCompleteODESol (fun _ : ℝ ↦ (1 : ℝ)) univ (id : ℝ → ℝ) ∧
      omegaLimitSet (id : ℝ → ℝ) = ∅ ∧
      alphaLimitSet (id : ℝ → ℝ) = ∅ := by
  refine ⟨⟨fun _ ↦ trivial, fun t ↦ Real.hasDerivAt_exp t⟩,
    omegaLimitSet_eq_empty_of_tendsto_atTop Real.tendsto_exp_atTop,
    alphaLimitSet_eq_singleton_of_tendsto Real.tendsto_exp_atBot,
    ⟨fun _ ↦ trivial, fun t ↦ hasDerivAt_id t⟩,
    omegaLimitSet_eq_empty_of_tendsto_atTop tendsto_id, ?_⟩
  rw [alphaLimitSet_eq_omegaLimitSet_neg]
  exact omegaLimitSet_eq_empty_of_tendsto_atBot tendsto_neg_atTop_atBot

/-- **Positive totally disconnected LaSalle convergence witness**: on `K = [0, 1]`, the logistic
equation `x' = -x * (1 - x)` with `V x = x` and `W x = x * (1 - x)` has disconnected two-point
zero set `{y ∈ K | W y = 0} = {0, 1}`, and `γ t = (1 + exp t)⁻¹` satisfies the hypotheses of
`ODE.tendsto_atTop_of_lasalle_totallyDisconnected`, converging to `0`. -/
theorem lasalle_totallyDisconnected_logistic_witness :
    let K : Set ℝ := Icc 0 1
    let v : ℝ → ℝ := fun x ↦ -x * (1 - x)
    let γ : ℝ → ℝ := fun t ↦ (1 + Real.exp t)⁻¹
    let W : ℝ → ℝ := fun x ↦ x * (1 - x)
    {y ∈ K | W y = 0} = {0, 1} ∧
      IsTotallyDisconnected {y ∈ K | W y = 0} ∧
      (∀ t ≥ (0 : ℝ), γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) ∧
      omegaLimitSet γ ⊆ {0, 1} ∧
      Tendsto γ atTop (𝓝 0) := by
  intro K v γ W
  have hzero : {y ∈ K | W y = 0} = {0, 1} := by
    ext y
    simp only [K, W, mem_ofPred_eq, mem_Icc, mem_insert_iff, mem_singleton_iff, mul_eq_zero,
      sub_eq_zero]
    constructor
    · rintro ⟨_, rfl | rfl⟩ <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> norm_num
  have hTD : IsTotallyDisconnected {y ∈ K | W y = 0} := by
    rw [hzero]
    have hfin : ({0, 1} : Set ℝ).Finite := by simp
    exact hfin.isDiscrete.isTotallyDisconnected
  have hγ_mem : ∀ t : ℝ, γ t ∈ K := fun t ↦ by
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hden : 1 < 1 + Real.exp t := by linarith
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hden.le⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := fun t ↦ by
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hden_ne : 1 + Real.exp t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)).congr_deriv (zero_add _)
    convert h1.inv hden_ne using 1
    dsimp [v, γ]
    field_simp
    ring
  have hγ_sol : ∀ t ≥ (0 : ℝ), γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t := fun t _ ↦
    ⟨hγ_mem t, (hγ_deriv t).hasDerivWithinAt⟩
  have hv_cont : ContinuousOn v K := by fun_prop
  have hW_cont : ContinuousOn W K := by fun_prop
  have hW_nn : ∀ y ∈ K, 0 ≤ W y := fun y hy ↦ mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have hω_sub : omegaLimitSet γ ⊆ {0, 1} := by
    rw [← hzero]
    exact (omegaLimitSet_subset_zeroSet_of_isCompact isCompact_Icc hγ_sol hv_cont
      continuousOn_id hW_cont hW_nn (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt)
      (fun t _ ↦ by simp [v, W])).1
  have hlim_zero : Tendsto γ atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ 1 + Real.exp t) atTop atTop :=
      tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop
    exact tendsto_inv_atTop_zero.comp hden
  exact ⟨hzero, hTD, hγ_sol, hω_sub, hlim_zero⟩

/-- **Positive complete-orbit LaSalle convergence witness**: on `EuclideanSpace ℝ (Fin 2)`, the
damped harmonic oscillator `v (x, y) = (y, -x - y)` with `V (x, y) = ‖(x, y)‖ ^ 2 / 2` and
`W (x, y) = y ^ 2` has a full non-singleton horizontal diameter segment inside `{p ∈ K | W p = 0}`
for `K = Metric.closedBall 0 1`, yet every complete ODE solution remaining in `{p ∈ K | W p = 0}`
is identically `0`, so `ODE.tendsto_of_lasalle_completeSol` yields `γ t → 0` and
`ODE.omegaLimitSet γ = {0}`. -/
theorem dampedOscillator_lasalle_completeSol_witness :
    ∃ (v : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (W : EuclideanSpace ℝ (Fin 2) → ℝ)
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
      (∀ p ∈ K, 0 ≤ W p) ∧
      (WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {p ∈ K | W p = 0}) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ {p ∈ K | W p = 0}) ∧
      (∀ t ≥ (0 : ℝ), γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) ∧
      (∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
        IsCompleteODESol v {p ∈ K | W p = 0} z → ∀ t : ℝ, z t = 0) ∧
      Tendsto γ atTop (𝓝 0) ∧
      omegaLimitSet γ = {0} := by
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let vLin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y ↦ ![y 1, -(y 0) - y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.comp (vLin.toContinuousLinearMap.comp p)
  have hv_apply : ∀ q : EuclideanSpace ℝ (Fin 2), v q = WithLp.toLp 2 ![q 1, -(q 0) - q 1] := by
    intro q; ext i; fin_cases i <;> simp [v, e, p, vLin]
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 1) ^ 2
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ TauCeti.flowOfLipschitz v v.lipschitzWith t x₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := fun t ↦
    TauCeti.hasDerivAt_flowOfLipschitz v.lipschitzWith x₀ t
  have hV_deriv : ∀ t : ℝ, HasDerivAt (V ∘ γ) (-W (γ t)) t := fun t ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hd0 : HasDerivAt (fun s ↦ γ s 0) (v (γ t) 0) t :=
      p0.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hd1 : HasDerivAt (fun s ↦ γ s 1) (v (γ t) 1) t :=
      p1.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hsq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2)
        (2 * γ t 0 * v (γ t) 0 + 2 * γ t 1 * v (γ t) 1) t := by
      have hsum := ((hd0.pow 2).add (hd1.pow 2))
      have heq : (fun s ↦ (γ s 0) ^ 2 + (γ s 1) ^ 2) = fun s ↦ ‖γ s‖ ^ 2 := by
        ext s; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (congrFun heq s).symm))
        |>.congr_deriv ?_
      ring
    have hv0 : v (γ t) 0 = γ t 1 := by rw [hv_apply]; simp
    have hv1 : v (γ t) 1 = -(γ t 0) - γ t 1 := by rw [hv_apply]; simp
    have hmul := hsq.const_mul (1 / 2 : ℝ)
    refine hmul.congr_deriv ?_
    dsimp [W]
    rw [hv0, hv1]
    ring
  have hV_anti : AntitoneOn (V ∘ γ) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ ↦ (hV_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hV_deriv t).hasDerivWithinAt)
      (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _))
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    nlinarith [norm_nonneg x₀]
  have hγ_mem : ∀ t ≥ (0 : ℝ), γ t ∈ K := fun t ht ↦ by
    have hle : V (γ t) ≤ V (γ 0) := hV_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hγ0 : γ 0 = x₀ := Flow.map_zero_apply _ x₀
    rw [hγ0] at hle
    dsimp [V] at hle
    rw [hx₀_norm, one_pow] at hle
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (γ t)]
  have hx₀_zero : x₀ ∈ {p ∈ K | W p = 0} := by
    refine ⟨?_, by simp [W, x₀]⟩
    rw [mem_closedBall_zero_iff, hx₀_norm]
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {p ∈ K | W p = 0} :=
    ⟨mem_closedBall_self zero_le_one, by simp [W]⟩
  have hγ_sol : ∀ t ≥ (0 : ℝ), γ t ∈ K ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t :=
    fun t ht ↦ ⟨hγ_mem t ht, (hγ_deriv t).hasDerivWithinAt⟩
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCompleteODESol v {p ∈ K | W p = 0} z → ∀ t : ℝ, z t = 0 := fun z hz t ↦ by
    have hz1 : ∀ s : ℝ, z s 1 = 0 := fun s ↦ sq_eq_zero_iff.mp (hz.mem s).2
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hp1_deriv1 : HasDerivAt (p1 ∘ z) (p1 (v (z t))) t :=
      p1.hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt t)
    have hp1_deriv0 : HasDerivAt (p1 ∘ z) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [p1, hz1 s])
    have hv1 : p1 (v (z t)) = 0 := hp1_deriv1.unique hp1_deriv0
    have hz0 : z t 0 = 0 := by
      have hv_eq : p1 (v (z t)) = -(z t 0) - z t 1 := by
        change (v (z t)) 1 = _
        rw [hv_apply]
        simp
      linarith [hv_eq, hv1, hz1 t]
    ext i; fin_cases i <;> [exact hz0; exact hz1 t]
  have hV_cont : ContinuousOn V K := (continuous_norm.pow 2).const_mul _ |>.continuousOn
  have hW_cont : ContinuousOn W K :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.pow 2).continuousOn
  have hlim : Tendsto γ atTop (𝓝 0) :=
    tendsto_of_lasalle_completeSol (isCompact_closedBall 0 1) hγ_sol v.continuous.continuousOn
      hV_cont hW_cont (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ (hV_deriv t).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hinv
  exact ⟨v, W, γ, fun _ _ ↦ sq_nonneg _, hx₀_zero, hzero_mem, hγ_sol, hinv, hlim,
    omegaLimitSet_eq_singleton_of_tendsto hlim⟩

end Witnesses

end ODE
