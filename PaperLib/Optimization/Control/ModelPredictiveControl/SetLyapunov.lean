/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.InvariantSet

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discrete-Time Set Stability, Set Lyapunov Functions, and Telescoping Dissipation

Foundational discrete-time set stability and Lyapunov dissipation theory on pseudometric spaces for
nonlinear model predictive control (MPC) and constrained discrete-time dynamical systems, built on
`ODE.IsClassK`, `ODE.IsClassKInf`, `Dynamics.IsPositiveInvariantSet`, and `Metric.infDist`:

1. **Minimum-distance attainment and class-$\mathcal{K}$ limit characterizations**:
   point-to-set minimum-distance attainment `PaperLib.IsCompact.exists_dist_eq_infDist`,
   `PaperLib.IsCompact.exists_norm_sub_eq_infDist`, and
   `PaperLib.IsClosed.exists_norm_sub_eq_infDist`, together with the zero-limit equivalence
   `PaperLib.ODE.IsClassK.tendsto_zero_iff` for nonnegative functions composed with
   class-$\mathcal{K}$ comparison functions.
2. **Forward-invariance and trajectory bridges (`namespace PaperLib.Dynamics`)**:
   equivalence `PaperLib.Dynamics.mapsTo_iff_isPositiveInvariantSet_self` between
   `Set.MapsTo g D D` and `Dynamics.IsPositiveInvariantSet g D D`, and recursive sequence
   identification `PaperLib.Dynamics.eq_iterate_of_forall_succ` connecting closed-loop trajectories
   `x (n + 1) = g (x n)` to `g^[n] x₀`.
3. **Discrete-time set stability, attraction, and set Lyapunov predicates**:
   `PaperLib.Dynamics.IsDiscreteSetStableOn`, `PaperLib.Dynamics.IsDiscreteSetAttractiveOn`,
   `PaperLib.Dynamics.IsDiscreteSetAsympStableOn`, and
   `PaperLib.Dynamics.IsDiscreteSetLyapunovOn`, with `_def` and `@[grind =] _iff` APIs,
   `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.of_same_lower_decay`, sequence characterizations,
   domain restriction monotonicity, and singleton equilibrium bridges.
4. **Fundamental properties of discrete-time set Lyapunov functions**:
   nonnegativity `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.nonneg`, vanishing on `S` and on the
   zero-distance locus (`eq_zero_of_infDist_eq_zero`, `eq_zero_of_mem`), orbit monotonicity and
   order-limit convergence (`antitone_iterate`, `exists_tendsto_iterate`), sublevel invariance
   (`mapsTo_sublevel`), and positive invariance of `D ∩ {x | Metric.infDist x S = 0}` and `D ∩ S`
   (`mapsTo_infDist_zero`, `mapsTo_inter_of_isClosed`).
5. **Telescoping dissipation and set Lyapunov asymptotic stability**:
   finite-horizon telescoping bounds (`PaperLib.Dynamics.sum_stage_le_sub_of_dissipation`,
   `PaperLib.Dynamics.sum_stage_le_of_dissipation`), infinite-horizon stage-cost summability and
   performance bounds (`PaperLib.Dynamics.summable_of_dissipation`,
   `PaperLib.Dynamics.tsum_le_of_dissipation`, plus recursive sequence variants), and set asymptotic
   stability (`isDiscreteSetStableOn`, `isDiscreteSetAttractiveOn`, `isDiscreteSetAsympStableOn`).
6. **Active and sharpness witnesses** (under standard Lean axioms):
   non-singleton coordinate-subspace contraction on `EuclideanSpace ℝ (Fin 2)` with exact
   finite-horizon and infinite-horizon telescoping stage-cost sums, sharpness of strict decrease
   `α₃ ∈ \mathcal{K}` for attraction, and sharpness of `IsClosed S` for `D ∩ S` invariance.

## Main declarations

- `PaperLib.IsCompact.exists_dist_eq_infDist`, `PaperLib.IsCompact.exists_norm_sub_eq_infDist`,
  `PaperLib.IsClosed.exists_norm_sub_eq_infDist`, `PaperLib.ODE.IsClassK.tendsto_zero_iff`.
- `PaperLib.Dynamics.mapsTo_iff_isPositiveInvariantSet_self`,
  `PaperLib.Dynamics.isPositiveInvariantSet_self_iff`,
  `PaperLib.Dynamics.eq_iterate_of_forall_succ`,
  `PaperLib.Dynamics.funext_eq_iterate_of_forall_succ`,
  `PaperLib.Dynamics.mem_of_forall_succ_of_mapsTo`.
- `PaperLib.Dynamics.IsDiscreteSetStableOn`, `PaperLib.Dynamics.IsDiscreteSetAttractiveOn`,
  `PaperLib.Dynamics.IsDiscreteSetAsympStableOn`, `PaperLib.Dynamics.IsDiscreteSetLyapunovOn`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.of_same_lower_decay`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.mk_of_bounds`.
- `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.nonneg`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.eq_zero_of_infDist_eq_zero`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.eq_zero_of_mem`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.step_le`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.antitone_iterate`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.exists_tendsto_iterate`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.mapsTo_sublevel`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.mapsTo_infDist_zero`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.mapsTo_inter_of_isClosed`.
- `PaperLib.Dynamics.sum_stage_le_sub_of_dissipation`,
  `PaperLib.Dynamics.sum_stage_le_of_dissipation`,
  `PaperLib.Dynamics.summable_of_dissipation`, `PaperLib.Dynamics.tsum_le_of_dissipation`,
  `PaperLib.Dynamics.sum_stage_seq_le_sub_of_dissipation`,
  `PaperLib.Dynamics.sum_stage_seq_le_of_dissipation`,
  `PaperLib.Dynamics.summable_seq_of_dissipation`, `PaperLib.Dynamics.tsum_seq_le_of_dissipation`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.isDiscreteSetStableOn`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.isDiscreteSetAttractiveOn`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.isDiscreteSetAsympStableOn`,
  `PaperLib.Dynamics.IsDiscreteSetLyapunovOn.tendsto_iterate_zero`.
- `PaperLib.Dynamics.planarHorizAxis`, `PaperLib.Dynamics.planarHalfCollapse`,
  `PaperLib.Dynamics.isDiscreteSetLyapunovOn_planarHalfCollapse`,
  `PaperLib.Dynamics.isDiscreteSetAsympStableOn_planarHalfCollapse`,
  `PaperLib.Dynamics.tsum_stage_planarHalfCollapse`,
  `PaperLib.Dynamics.not_isDiscreteSetAttractiveOn_id_singleton_zero`.

## References

- L. Grüne and J. Pannek, *Nonlinear Model Predictive Control*, Springer-Verlag, London, 2011,
  doi:10.1007/978-0-85729-501-9.
- D. Q. Mayne, J. B. Rawlings, C. V. Rao, and P. O. M. Scokaert, *Constrained model predictive
  control: Stability and optimality*, Automatica 36 (2000), 789–814,
  doi:10.1016/s0005-1098(99)00214-9.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  doi:10.1007/978-3-642-02431-3.
* Candy Sonveaux, Morgane Dumont, Mirko Fiacchini, Mohamad Ajami, *An Age-Structured Vaccination
  Strategy for Epidemic Containment: A Model Predictive Control Approach*, arXiv:2602.14758
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open _root_.Dynamics (IsPositiveInvariantSet)
open _root_.ODE (IsClassK IsClassKInf isClassKInf_id isClassK_mul_left)

namespace PaperLib

/-! ## 1. Minimum-Distance Attainment and Class-$\mathcal{K}$ Zero-Limit Equivalence -/

section DistanceAttainment

/-- Every nonempty compact subset `S` of a pseudometric space attains the point-to-set infimal
distance `Metric.infDist x S` at some `z ∈ S`. -/
theorem IsCompact.exists_dist_eq_infDist {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) (x : E) :
    ∃ z ∈ S, dist x z = Metric.infDist x S :=
  let ⟨z, hz, hdist⟩ := hS.exists_infDist_eq_dist hne x
  ⟨z, hz, hdist.symm⟩

/-- Every nonempty compact subset `S` of a seminormed additive commutative group attains the
infimal distance `Metric.infDist x S` in norm `‖x - z‖` at some `z ∈ S`. -/
theorem IsCompact.exists_norm_sub_eq_infDist {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    (hS : IsCompact S) (hne : S.Nonempty) (x : E) :
    ∃ z ∈ S, ‖x - z‖ = Metric.infDist x S := by
  obtain ⟨z, hz, hdist⟩ := PaperLib.IsCompact.exists_dist_eq_infDist hS hne x
  exact ⟨z, hz, by rwa [← dist_eq_norm]⟩

/-- Every nonempty closed subset `S` of a proper seminormed additive commutative group attains the
infimal distance `Metric.infDist x S` in norm `‖x - z‖` at some `z ∈ S`. -/
theorem IsClosed.exists_norm_sub_eq_infDist {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) (hne : S.Nonempty) (x : E) :
    ∃ z ∈ S, ‖x - z‖ = Metric.infDist x S := by
  obtain ⟨z, hz, hdist⟩ := hS.exists_infDist_eq_dist hne x
  exact ⟨z, hz, by rw [← dist_eq_norm, hdist]⟩

/-- For a class-$\mathcal{K}$ comparison function `γ` and an eventually nonnegative function `f`,
`γ (f a) → 0` along `l` if and only if `f a → 0` along `l`. -/
theorem ODE.IsClassK.tendsto_zero_iff {γ : ℝ → ℝ} (hγ : IsClassK γ) {α : Type*} {l : Filter α}
    {f : α → ℝ} (hf : ∀ᶠ a in l, 0 ≤ f a) :
    Tendsto (fun a ↦ γ (f a)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro ht
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hf, ht.eventually (Iio_mem_nhds (hγ.pos hε))] with a ha hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha]
    exact hγ.lt_of_apply_lt ha hε.le hlt
  · intro ht
    have hlim : Tendsto f l (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f ht hf
    simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim

end DistanceAttainment

namespace Dynamics

/-! ## 2. Forward-Invariance and Recursive Trajectory Bridges -/

section TrajectoryBridges

variable {X : Type*}

/-- Positive invariance of `D` under `g` as `Set.MapsTo g D D` is equivalent to
`Dynamics.IsPositiveInvariantSet g D D`. -/
@[grind =]
theorem isPositiveInvariantSet_self_iff {g : X → X} {D : Set X} :
    IsPositiveInvariantSet g D D ↔ Set.MapsTo g D D :=
  ⟨fun h _ hx ↦ h.2 _ hx, fun h ↦ ⟨Subset.rfl, fun _ hx ↦ h hx⟩⟩

/-- Bridge from `Set.MapsTo g D D` to `Dynamics.IsPositiveInvariantSet g D D`. -/
theorem mapsTo_iff_isPositiveInvariantSet_self {g : X → X} {D : Set X} :
    Set.MapsTo g D D ↔ IsPositiveInvariantSet g D D :=
  isPositiveInvariantSet_self_iff.symm

/-- Every forward iterate `g^[n] x` starting in a positively invariant set `Ω ⊆ 𝕏` remains in
`Ω`. -/
theorem IsPositiveInvariantSet.iterate_mem {g : X → X} {𝕏 Ω : Set X}
    (h : IsPositiveInvariantSet g 𝕏 Ω) {x : X} (hx : x ∈ Ω) (n : ℕ) :
    g^[n] x ∈ Ω :=
  (h.mapsTo.iterate n) hx

/-- Any sequence `x : ℕ → X` satisfying `x 0 = x₀` and `x (n + 1) = g (x n)` coincides at step `n`
with the `n`-th iterate `g^[n] x₀`. -/
theorem eq_iterate_of_forall_succ {g : X → X} {x : ℕ → X} {x₀ : X} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) (n : ℕ) :
    x n = g^[n] x₀ := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [hstep n, ih, Function.iterate_succ_apply']

/-- Functional form of `PaperLib.Dynamics.eq_iterate_of_forall_succ`. -/
theorem funext_eq_iterate_of_forall_succ {g : X → X} {x : ℕ → X} {x₀ : X} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) :
    x = fun n : ℕ ↦ g^[n] x₀ :=
  funext (eq_iterate_of_forall_succ h0 hstep)

/-- If `D` is positively invariant under `g` and `x : ℕ → X` satisfies `x 0 = x₀ ∈ D` and
`x (n + 1) = g (x n)`, then `x n ∈ D` for every `n : ℕ`. -/
theorem mem_of_forall_succ_of_mapsTo {g : X → X} {D : Set X} {x : ℕ → X} {x₀ : X}
    (hD : Set.MapsTo g D D) (hx₀ : x₀ ∈ D) (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) (n : ℕ) :
    x n ∈ D := by
  rw [eq_iterate_of_forall_succ h0 hstep n]
  exact (hD.iterate n) hx₀

end TrajectoryBridges

/-! ## 3. Telescoping One-Step Dissipation Inequalities -/

section DissipationTelescoping

variable {X : Type*} {g : X → X} {D : Set X} {V ℓ : X → ℝ} {x₀ : X}

/-- **Finite-horizon telescoping dissipation bound**: if `D` is positively invariant under `g` and
`V (g x) - V x ≤ -ℓ x` for all `x ∈ D`, then for every `x₀ ∈ D` and horizon `T : ℕ`,
`∑ n ∈ Finset.range T, ℓ (g^[n] x₀) ≤ V x₀ - V (g^[T] x₀)`. -/
theorem sum_stage_le_sub_of_dissipation (hD : Set.MapsTo g D D)
    (hdec : ∀ x ∈ D, V (g x) - V x ≤ -ℓ x) (hx₀ : x₀ ∈ D) (T : ℕ) :
    ∑ n ∈ Finset.range T, ℓ (g^[n] x₀) ≤ V x₀ - V (g^[T] x₀) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    have hmem : g^[T] x₀ ∈ D := (hD.iterate T) hx₀
    linarith [hdec (g^[T] x₀) hmem]

/-- **Finite-horizon dissipation upper bound**: if in addition `0 ≤ V x` on `D`, then
`∑ n ∈ Finset.range T, ℓ (g^[n] x₀) ≤ V x₀` for every horizon `T : ℕ`. -/
theorem sum_stage_le_of_dissipation (hD : Set.MapsTo g D D) (hV : ∀ x ∈ D, 0 ≤ V x)
    (hdec : ∀ x ∈ D, V (g x) - V x ≤ -ℓ x) (hx₀ : x₀ ∈ D) (T : ℕ) :
    ∑ n ∈ Finset.range T, ℓ (g^[n] x₀) ≤ V x₀ := by
  have hsub := sum_stage_le_sub_of_dissipation hD hdec hx₀ T
  have hVT : 0 ≤ V (g^[T] x₀) := hV _ ((hD.iterate T) hx₀)
  linarith

/-- **Infinite-horizon stage-cost summability under dissipation**: if `D` is positively invariant
under `g`, `0 ≤ V` and `0 ≤ ℓ` on `D`, and `V (g x) - V x ≤ -ℓ x` on `D`, then
`n ↦ ℓ (g^[n] x₀)` is summable for every `x₀ ∈ D`. -/
theorem summable_of_dissipation (hD : Set.MapsTo g D D) (hV : ∀ x ∈ D, 0 ≤ V x)
    (hℓ : ∀ x ∈ D, 0 ≤ ℓ x) (hdec : ∀ x ∈ D, V (g x) - V x ≤ -ℓ x) (hx₀ : x₀ ∈ D) :
    Summable (fun n : ℕ ↦ ℓ (g^[n] x₀)) :=
  summable_of_sum_range_le (fun n ↦ hℓ _ ((hD.iterate n) hx₀))
    (sum_stage_le_of_dissipation hD hV hdec hx₀)

/-- **Infinite-horizon dissipation performance bound**: under nonnegative `V` and `ℓ` on positively
invariant `D` with `V (g x) - V x ≤ -ℓ x`, `(∑' n : ℕ, ℓ (g^[n] x₀)) ≤ V x₀` for every
`x₀ ∈ D`. -/
theorem tsum_le_of_dissipation (hD : Set.MapsTo g D D) (hV : ∀ x ∈ D, 0 ≤ V x)
    (hℓ : ∀ x ∈ D, 0 ≤ ℓ x) (hdec : ∀ x ∈ D, V (g x) - V x ≤ -ℓ x) (hx₀ : x₀ ∈ D) :
    (∑' n : ℕ, ℓ (g^[n] x₀)) ≤ V x₀ :=
  Real.tsum_le_of_sum_range_le (fun n ↦ hℓ _ ((hD.iterate n) hx₀))
    (sum_stage_le_of_dissipation hD hV hdec hx₀)

/-- Recursive-trajectory form of `PaperLib.Dynamics.sum_stage_le_sub_of_dissipation` for a sequence
`x : ℕ → X` satisfying `x 0 = x₀` and `x (n + 1) = g (x n)`. -/
theorem sum_stage_seq_le_sub_of_dissipation {x : ℕ → X} (hD : Set.MapsTo g D D)
    (hdec : ∀ z ∈ D, V (g z) - V z ≤ -ℓ z) (hx₀ : x₀ ∈ D) (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) (T : ℕ) :
    ∑ n ∈ Finset.range T, ℓ (x n) ≤ V x₀ - V (x T) := by
  simp_rw [eq_iterate_of_forall_succ h0 hstep]
  exact sum_stage_le_sub_of_dissipation hD hdec hx₀ T

/-- Recursive-trajectory form of `PaperLib.Dynamics.sum_stage_le_of_dissipation`. -/
theorem sum_stage_seq_le_of_dissipation {x : ℕ → X} (hD : Set.MapsTo g D D)
    (hV : ∀ z ∈ D, 0 ≤ V z) (hdec : ∀ z ∈ D, V (g z) - V z ≤ -ℓ z) (hx₀ : x₀ ∈ D)
    (h0 : x 0 = x₀) (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) (T : ℕ) :
    ∑ n ∈ Finset.range T, ℓ (x n) ≤ V x₀ := by
  simp_rw [eq_iterate_of_forall_succ h0 hstep]
  exact sum_stage_le_of_dissipation hD hV hdec hx₀ T

/-- Recursive-trajectory form of `PaperLib.Dynamics.summable_of_dissipation`. -/
theorem summable_seq_of_dissipation {x : ℕ → X} (hD : Set.MapsTo g D D)
    (hV : ∀ z ∈ D, 0 ≤ V z) (hℓ : ∀ z ∈ D, 0 ≤ ℓ z) (hdec : ∀ z ∈ D, V (g z) - V z ≤ -ℓ z)
    (hx₀ : x₀ ∈ D) (h0 : x 0 = x₀) (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) :
    Summable (fun n : ℕ ↦ ℓ (x n)) := by
  rw [funext_eq_iterate_of_forall_succ h0 hstep]
  exact summable_of_dissipation hD hV hℓ hdec hx₀

/-- Recursive-trajectory form of `PaperLib.Dynamics.tsum_le_of_dissipation`. -/
theorem tsum_seq_le_of_dissipation {x : ℕ → X} (hD : Set.MapsTo g D D)
    (hV : ∀ z ∈ D, 0 ≤ V z) (hℓ : ∀ z ∈ D, 0 ≤ ℓ z) (hdec : ∀ z ∈ D, V (g z) - V z ≤ -ℓ z)
    (hx₀ : x₀ ∈ D) (h0 : x 0 = x₀) (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) :
    (∑' n : ℕ, ℓ (x n)) ≤ V x₀ := by
  rw [funext_eq_iterate_of_forall_succ h0 hstep]
  exact tsum_le_of_dissipation hD hV hℓ hdec hx₀

end DissipationTelescoping

/-! ## 4. Discrete-Time Set Stability, Attraction, and Set Lyapunov Predicates -/

section SetStabilityDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- Set `S` is *discrete-time Lyapunov stable on `D`* under `g : E → E` if `D` is positively
invariant under `g` and for every `ε > 0` there exists `δ > 0` such that every `x ∈ D` with
`Metric.infDist x S < δ` satisfies `Metric.infDist (g^[n] x) S < ε` for all `n : ℕ`. -/
def IsDiscreteSetStableOn (g : E → E) (D S : Set E) : Prop :=
  Set.MapsTo g D D ∧
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ D, Metric.infDist x S < δ →
      ∀ n : ℕ, Metric.infDist (g^[n] x) S < ε

/-- Definitional equality for `PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
theorem isDiscreteSetStableOn_def (g : E → E) (D S : Set E) :
    IsDiscreteSetStableOn g D S =
      (Set.MapsTo g D D ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ D, Metric.infDist x S < δ →
          ∀ n : ℕ, Metric.infDist (g^[n] x) S < ε) := propext Iff.rfl

/-- Characterization of `PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
@[grind =]
theorem isDiscreteSetStableOn_iff {g : E → E} {D S : Set E} :
    IsDiscreteSetStableOn g D S ↔
      Set.MapsTo g D D ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ D, Metric.infDist x S < δ →
          ∀ n : ℕ, Metric.infDist (g^[n] x) S < ε := Iff.rfl

/-- Set `S` is *globally attractive on `D`* under `g : E → E` if `D` is positively invariant under
`g` and `Metric.infDist (g^[n] x) S → 0` as `n → ∞` for every `x ∈ D`. -/
def IsDiscreteSetAttractiveOn (g : E → E) (D S : Set E) : Prop :=
  Set.MapsTo g D D ∧
    ∀ x ∈ D, Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (g^[n] x) S) Filter.atTop (nhds 0)

/-- Definitional equality for `PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
theorem isDiscreteSetAttractiveOn_def (g : E → E) (D S : Set E) :
    IsDiscreteSetAttractiveOn g D S =
      (Set.MapsTo g D D ∧
        ∀ x ∈ D, Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (g^[n] x) S) Filter.atTop (nhds 0)) :=
  propext Iff.rfl

/-- Characterization of `PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
@[grind =]
theorem isDiscreteSetAttractiveOn_iff {g : E → E} {D S : Set E} :
    IsDiscreteSetAttractiveOn g D S ↔
      Set.MapsTo g D D ∧
        ∀ x ∈ D, Filter.Tendsto (fun n : ℕ ↦ Metric.infDist (g^[n] x) S) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Set `S` is *asymptotically stable on `D`* under `g : E → E` if it is both discrete-time
Lyapunov stable on `D` and globally attractive on `D` under `g`. -/
def IsDiscreteSetAsympStableOn (g : E → E) (D S : Set E) : Prop :=
  IsDiscreteSetStableOn g D S ∧ IsDiscreteSetAttractiveOn g D S

/-- Definitional equality for `PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem isDiscreteSetAsympStableOn_def (g : E → E) (D S : Set E) :
    IsDiscreteSetAsympStableOn g D S =
      (IsDiscreteSetStableOn g D S ∧ IsDiscreteSetAttractiveOn g D S) := propext Iff.rfl

/-- Characterization of `PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
@[grind =]
theorem isDiscreteSetAsympStableOn_iff {g : E → E} {D S : Set E} :
    IsDiscreteSetAsympStableOn g D S ↔
      IsDiscreteSetStableOn g D S ∧ IsDiscreteSetAttractiveOn g D S := Iff.rfl

/-- Function `V : E → ℝ` is a *discrete-time set Lyapunov function on `D` with respect to `S`* for
`g : E → E` if `D` is positively invariant under `g` and there exist `α₁, α₂ ∈ \mathcal{K}_\infty`
and `α₃ ∈ \mathcal{K}` such that `α₁ (infDist x S) ≤ V x ≤ α₂ (infDist x S)` and
`V (g x) - V x ≤ -α₃ (infDist x S)` for all `x ∈ D`. -/
def IsDiscreteSetLyapunovOn (g : E → E) (D S : Set E) (V : E → ℝ) : Prop :=
  Set.MapsTo g D D ∧
    ∃ α₁ α₂ α₃ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassK α₃ ∧
      ∀ x ∈ D, α₁ (Metric.infDist x S) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x S) ∧
        V (g x) - V x ≤ -α₃ (Metric.infDist x S)

/-- Definitional equality for `PaperLib.Dynamics.IsDiscreteSetLyapunovOn`. -/
theorem isDiscreteSetLyapunovOn_def (g : E → E) (D S : Set E) (V : E → ℝ) :
    IsDiscreteSetLyapunovOn g D S V =
      (Set.MapsTo g D D ∧
        ∃ α₁ α₂ α₃ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassK α₃ ∧
          ∀ x ∈ D, α₁ (Metric.infDist x S) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x S) ∧
            V (g x) - V x ≤ -α₃ (Metric.infDist x S)) := propext Iff.rfl

/-- Characterization of `PaperLib.Dynamics.IsDiscreteSetLyapunovOn`. -/
@[grind =]
theorem isDiscreteSetLyapunovOn_iff {g : E → E} {D S : Set E} {V : E → ℝ} :
    IsDiscreteSetLyapunovOn g D S V ↔
      Set.MapsTo g D D ∧
        ∃ α₁ α₂ α₃ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassK α₃ ∧
          ∀ x ∈ D, α₁ (Metric.infDist x S) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x S) ∧
            V (g x) - V x ≤ -α₃ (Metric.infDist x S) := Iff.rfl

/-! ### Dot projections, constructors, trajectory characterizations, and singleton bridges -/

section SetStabilityAPI

variable {g : E → E} {D D' S : Set E} {V : E → ℝ} {xstar : E}

/-- Extract positive invariance `Set.MapsTo g D D` from
`PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
theorem IsDiscreteSetStableOn.mapsTo (h : IsDiscreteSetStableOn g D S) : Set.MapsTo g D D := h.1

/-- Extract `Dynamics.IsPositiveInvariantSet g D D` from
`PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
theorem IsDiscreteSetStableOn.isPositiveInvariantSet_self (h : IsDiscreteSetStableOn g D S) :
    IsPositiveInvariantSet g D D :=
  mapsTo_iff_isPositiveInvariantSet_self.mp h.1

/-- Forward iterates starting in `D` remain in `D` under
`PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
theorem IsDiscreteSetStableOn.iterate_mem (h : IsDiscreteSetStableOn g D S) {x : E} (hx : x ∈ D)
    (n : ℕ) : g^[n] x ∈ D :=
  (h.mapsTo.iterate n) hx

/-- Extract the `ε`-`δ` orbit bound from `PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
theorem IsDiscreteSetStableOn.exists_pos_forall_infDist_iterate_lt (h : IsDiscreteSetStableOn g D S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ D, Metric.infDist x S < δ → ∀ n : ℕ, Metric.infDist (g^[n] x) S < ε :=
  h.2 ε hε

/-- Recursive-sequence `ε`-`δ` bound for `PaperLib.Dynamics.IsDiscreteSetStableOn`. -/
theorem IsDiscreteSetStableOn.exists_pos_forall_infDist_seq_lt (h : IsDiscreteSetStableOn g D S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x₀ ∈ D, Metric.infDist x₀ S < δ → ∀ x : ℕ → E, x 0 = x₀ →
      (∀ n : ℕ, x (n + 1) = g (x n)) → ∀ n : ℕ, Metric.infDist (x n) S < ε := by
  obtain ⟨δ, hδ, hlt⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun x₀ hx₀ hd x h0 hstep n ↦ by
    rw [eq_iterate_of_forall_succ h0 hstep n]; exact hlt x₀ hx₀ hd n⟩

/-- Restriction of `PaperLib.Dynamics.IsDiscreteSetStableOn` to a positively invariant subset
`D' ⊆ D`. -/
theorem IsDiscreteSetStableOn.mono_domain (h : IsDiscreteSetStableOn g D S) (hsub : D' ⊆ D)
    (hD' : Set.MapsTo g D' D') : IsDiscreteSetStableOn g D' S :=
  ⟨hD', fun ε hε ↦ by
    obtain ⟨δ, hδ, hlt⟩ := h.2 ε hε
    exact ⟨δ, hδ, fun x hx hd n ↦ hlt x (hsub hx) hd n⟩⟩

/-- Extract positive invariance `Set.MapsTo g D D` from
`PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
theorem IsDiscreteSetAttractiveOn.mapsTo (h : IsDiscreteSetAttractiveOn g D S) :
    Set.MapsTo g D D := h.1

/-- Extract `Dynamics.IsPositiveInvariantSet g D D` from
`PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
theorem IsDiscreteSetAttractiveOn.isPositiveInvariantSet_self
    (h : IsDiscreteSetAttractiveOn g D S) : IsPositiveInvariantSet g D D :=
  mapsTo_iff_isPositiveInvariantSet_self.mp h.1

/-- Forward iterates starting in `D` remain in `D` under
`PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
theorem IsDiscreteSetAttractiveOn.iterate_mem (h : IsDiscreteSetAttractiveOn g D S) {x : E}
    (hx : x ∈ D) (n : ℕ) : g^[n] x ∈ D :=
  (h.mapsTo.iterate n) hx

/-- Extract point-to-set distance convergence along `g^[n] x` from
`PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
theorem IsDiscreteSetAttractiveOn.tendsto_infDist_iterate (h : IsDiscreteSetAttractiveOn g D S)
    {x : E} (hx : x ∈ D) :
    Tendsto (fun n : ℕ ↦ Metric.infDist (g^[n] x) S) atTop (𝓝 0) :=
  h.2 x hx

/-- Point-to-set distance convergence along any recursive trajectory `x (n + 1) = g (x n)` starting
in `D`. -/
theorem IsDiscreteSetAttractiveOn.tendsto_infDist_of_forall_succ
    (h : IsDiscreteSetAttractiveOn g D S) {x₀ : E} (hx₀ : x₀ ∈ D) {x : ℕ → E} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) :
    Tendsto (fun n : ℕ ↦ Metric.infDist (x n) S) atTop (𝓝 0) := by
  rw [funext_eq_iterate_of_forall_succ h0 hstep]
  exact h.2 x₀ hx₀

/-- Restriction of `PaperLib.Dynamics.IsDiscreteSetAttractiveOn` to a positively invariant subset
`D' ⊆ D`. -/
theorem IsDiscreteSetAttractiveOn.mono_domain (h : IsDiscreteSetAttractiveOn g D S) (hsub : D' ⊆ D)
    (hD' : Set.MapsTo g D' D') : IsDiscreteSetAttractiveOn g D' S :=
  ⟨hD', fun x hx ↦ h.2 x (hsub hx)⟩

/-- Extract `PaperLib.Dynamics.IsDiscreteSetStableOn` from
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.isDiscreteSetStableOn (h : IsDiscreteSetAsympStableOn g D S) :
    IsDiscreteSetStableOn g D S := h.1

/-- Extract `PaperLib.Dynamics.IsDiscreteSetAttractiveOn` from
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.isDiscreteSetAttractiveOn
    (h : IsDiscreteSetAsympStableOn g D S) : IsDiscreteSetAttractiveOn g D S := h.2

/-- Extract positive invariance `Set.MapsTo g D D` from
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.mapsTo (h : IsDiscreteSetAsympStableOn g D S) :
    Set.MapsTo g D D := h.1.mapsTo

/-- Extract `Dynamics.IsPositiveInvariantSet g D D` from
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.isPositiveInvariantSet_self
    (h : IsDiscreteSetAsympStableOn g D S) : IsPositiveInvariantSet g D D :=
  h.1.isPositiveInvariantSet_self

/-- Forward iterates starting in `D` remain in `D` under
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.iterate_mem (h : IsDiscreteSetAsympStableOn g D S) {x : E}
    (hx : x ∈ D) (n : ℕ) : g^[n] x ∈ D :=
  h.1.iterate_mem hx n

/-- Point-to-set distance convergence along `g^[n] x` under
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.tendsto_infDist_iterate (h : IsDiscreteSetAsympStableOn g D S)
    {x : E} (hx : x ∈ D) :
    Tendsto (fun n : ℕ ↦ Metric.infDist (g^[n] x) S) atTop (𝓝 0) :=
  h.2.tendsto_infDist_iterate hx

/-- Point-to-set distance convergence along any recursive trajectory `x (n + 1) = g (x n)` under
`PaperLib.Dynamics.IsDiscreteSetAsympStableOn`. -/
theorem IsDiscreteSetAsympStableOn.tendsto_infDist_of_forall_succ
    (h : IsDiscreteSetAsympStableOn g D S) {x₀ : E} (hx₀ : x₀ ∈ D) {x : ℕ → E} (h0 : x 0 = x₀)
    (hstep : ∀ n : ℕ, x (n + 1) = g (x n)) :
    Tendsto (fun n : ℕ ↦ Metric.infDist (x n) S) atTop (𝓝 0) :=
  h.2.tendsto_infDist_of_forall_succ hx₀ h0 hstep

/-- Restriction of `PaperLib.Dynamics.IsDiscreteSetAsympStableOn` to a positively invariant subset
`D' ⊆ D`. -/
theorem IsDiscreteSetAsympStableOn.mono_domain (h : IsDiscreteSetAsympStableOn g D S)
    (hsub : D' ⊆ D) (hD' : Set.MapsTo g D' D') : IsDiscreteSetAsympStableOn g D' S :=
  ⟨h.1.mono_domain hsub hD', h.2.mono_domain hsub hD'⟩

/-- Recursive-sequence characterization of `PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
theorem isDiscreteSetAttractiveOn_iff_forall_succ :
    IsDiscreteSetAttractiveOn g D S ↔
      Set.MapsTo g D D ∧
        ∀ x₀ ∈ D, ∀ x : ℕ → E, x 0 = x₀ → (∀ n : ℕ, x (n + 1) = g (x n)) →
          Tendsto (fun n : ℕ ↦ Metric.infDist (x n) S) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.mapsTo, fun _ hx₀ _ h0 hstep ↦ h.tendsto_infDist_of_forall_succ hx₀ h0 hstep⟩,
    fun ⟨hD, hattr⟩ ↦ ⟨hD, fun x₀ hx₀ ↦
      hattr x₀ hx₀ (fun n ↦ g^[n] x₀) rfl fun n ↦ Function.iterate_succ_apply' g n x₀⟩⟩

/-- Singleton target `{xstar}` reduces `PaperLib.Dynamics.IsDiscreteSetStableOn` to point stability
on `D`. -/
theorem isDiscreteSetStableOn_singleton_iff :
    IsDiscreteSetStableOn g D {xstar} ↔
      Set.MapsTo g D D ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ D, dist x xstar < δ →
          ∀ n : ℕ, dist (g^[n] x) xstar < ε := by
  simp only [isDiscreteSetStableOn_iff, Metric.infDist_singleton]

/-- Singleton target `{xstar}` reduces `PaperLib.Dynamics.IsDiscreteSetAttractiveOn` to orbit
convergence `g^[n] x → xstar` on `D`. -/
theorem isDiscreteSetAttractiveOn_singleton_iff :
    IsDiscreteSetAttractiveOn g D {xstar} ↔
      Set.MapsTo g D D ∧ ∀ x ∈ D, Tendsto (fun n : ℕ ↦ g^[n] x) atTop (𝓝 xstar) := by
  simp only [isDiscreteSetAttractiveOn_iff, Metric.infDist_singleton,
    ← tendsto_iff_dist_tendsto_zero]

/-- Singleton target `{xstar}` characterization of `PaperLib.Dynamics.IsDiscreteSetLyapunovOn`. -/
theorem isDiscreteSetLyapunovOn_singleton_iff :
    IsDiscreteSetLyapunovOn g D {xstar} V ↔
      Set.MapsTo g D D ∧
        ∃ α₁ α₂ α₃ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ IsClassK α₃ ∧
          ∀ x ∈ D, α₁ (dist x xstar) ≤ V x ∧ V x ≤ α₂ (dist x xstar) ∧
            V (g x) - V x ≤ -α₃ (dist x xstar) := by
  simp only [isDiscreteSetLyapunovOn_iff, Metric.infDist_singleton]

/-- Extract positive invariance `Set.MapsTo g D D` from
`PaperLib.Dynamics.IsDiscreteSetLyapunovOn`. -/
theorem IsDiscreteSetLyapunovOn.mapsTo (h : IsDiscreteSetLyapunovOn g D S V) :
    Set.MapsTo g D D := h.1

/-- Extract `Dynamics.IsPositiveInvariantSet g D D` from
`PaperLib.Dynamics.IsDiscreteSetLyapunovOn`. -/
theorem IsDiscreteSetLyapunovOn.isPositiveInvariantSet_self (h : IsDiscreteSetLyapunovOn g D S V) :
    IsPositiveInvariantSet g D D :=
  mapsTo_iff_isPositiveInvariantSet_self.mp h.1

/-- Forward iterates starting in `D` remain in `D` under
`PaperLib.Dynamics.IsDiscreteSetLyapunovOn`. -/
theorem IsDiscreteSetLyapunovOn.iterate_mem (h : IsDiscreteSetLyapunovOn g D S V) {x : E}
    (hx : x ∈ D) (n : ℕ) : g^[n] x ∈ D :=
  (h.mapsTo.iterate n) hx

/-- Constructor for `PaperLib.Dynamics.IsDiscreteSetLyapunovOn` from separate lower, upper, and
one-step decrease inequalities. -/
theorem IsDiscreteSetLyapunovOn.mk_of_bounds (hD : Set.MapsTo g D D) {α₁ α₂ α₃ : ℝ → ℝ}
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂) (hα₃ : IsClassK α₃)
    (hlow : ∀ x ∈ D, α₁ (Metric.infDist x S) ≤ V x)
    (hup : ∀ x ∈ D, V x ≤ α₂ (Metric.infDist x S))
    (hdec : ∀ x ∈ D, V (g x) - V x ≤ -α₃ (Metric.infDist x S)) :
    IsDiscreteSetLyapunovOn g D S V :=
  ⟨hD, α₁, α₂, α₃, hα₁, hα₂, hα₃, fun x hx ↦ ⟨hlow x hx, hup x hx, hdec x hx⟩⟩

/-- Constructor for `PaperLib.Dynamics.IsDiscreteSetLyapunovOn` when a single
`α₁ ∈ \mathcal{K}_\infty` serves simultaneously as the lower sandwich bound and the one-step
Lyapunov decrease rate (the standard Rawlings–Mayne–Diehl MPC value-function setting). -/
theorem IsDiscreteSetLyapunovOn.of_same_lower_decay (hD : Set.MapsTo g D D) {α₁ α₂ : ℝ → ℝ}
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂)
    (hlow : ∀ x ∈ D, α₁ (Metric.infDist x S) ≤ V x)
    (hup : ∀ x ∈ D, V x ≤ α₂ (Metric.infDist x S))
    (hdec : ∀ x ∈ D, V (g x) - V x ≤ -α₁ (Metric.infDist x S)) :
    IsDiscreteSetLyapunovOn g D S V :=
  IsDiscreteSetLyapunovOn.mk_of_bounds hD hα₁ hα₂ hα₁.isClassK hlow hup hdec

/-- Restriction of a discrete-time set Lyapunov function to a positively invariant subset
`D' ⊆ D`. -/
theorem IsDiscreteSetLyapunovOn.mono_domain (h : IsDiscreteSetLyapunovOn g D S V) (hsub : D' ⊆ D)
    (hD' : Set.MapsTo g D' D') : IsDiscreteSetLyapunovOn g D' S V := by
  obtain ⟨_, α₁, α₂, α₃, hα₁, hα₂, hα₃, hbd⟩ := h
  exact ⟨hD', α₁, α₂, α₃, hα₁, hα₂, hα₃, fun x hx ↦ hbd x (hsub hx)⟩

end SetStabilityAPI

end SetStabilityDefs

/-! ## 5. Fundamental Properties and Set Lyapunov Asymptotic Stability -/

section SetLyapunovPropertiesAndStability

variable {E : Type*} [PseudoMetricSpace E] {g : E → E} {D S : Set E} {V : E → ℝ}

/-- Every discrete-time set Lyapunov function `V` on `D` is nonnegative on `D`. -/
theorem IsDiscreteSetLyapunovOn.nonneg (hV : IsDiscreteSetLyapunovOn g D S V) {x : E}
    (hx : x ∈ D) : 0 ≤ V x := by
  obtain ⟨_, α₁, _, _, hα₁, _, _, hbd⟩ := hV
  exact (hα₁.isClassK.nonneg Metric.infDist_nonneg).trans (hbd x hx).1

/-- A discrete-time set Lyapunov function `V` on `D` vanishes at every `x ∈ D` satisfying
`Metric.infDist x S = 0`. -/
theorem IsDiscreteSetLyapunovOn.eq_zero_of_infDist_eq_zero (hV : IsDiscreteSetLyapunovOn g D S V)
    {x : E} (hx : x ∈ D) (hd : Metric.infDist x S = 0) : V x = 0 := by
  obtain ⟨_, α₁, α₂, _, hα₁, hα₂, _, hbd⟩ := hV
  obtain ⟨h1, h2, -⟩ := hbd x hx
  rw [hd, hα₁.isClassK.map_zero] at h1
  rw [hd, hα₂.isClassK.map_zero] at h2
  exact le_antisymm h2 h1

/-- A discrete-time set Lyapunov function `V` on `D` vanishes on `D ∩ S`. -/
theorem IsDiscreteSetLyapunovOn.eq_zero_of_mem (hV : IsDiscreteSetLyapunovOn g D S V) {x : E}
    (hx : x ∈ D) (hxS : x ∈ S) : V x = 0 :=
  hV.eq_zero_of_infDist_eq_zero hx (Metric.infDist_zero_of_mem hxS)

/-- A discrete-time set Lyapunov function `V` is nonincreasing across one step `x ↦ g x` on `D`. -/
theorem IsDiscreteSetLyapunovOn.step_le (hV : IsDiscreteSetLyapunovOn g D S V) {x : E}
    (hx : x ∈ D) : V (g x) ≤ V x := by
  obtain ⟨_, _, _, α₃, _, _, hα₃, hbd⟩ := hV
  have hdec := (hbd x hx).2.2
  have hnonneg : 0 ≤ α₃ (Metric.infDist x S) := hα₃.nonneg Metric.infDist_nonneg
  linarith

/-- Along every forward orbit starting at `x ∈ D`, the sequence `n ↦ V (g^[n] x)` is antitone. -/
theorem IsDiscreteSetLyapunovOn.antitone_iterate (hV : IsDiscreteSetLyapunovOn g D S V) {x : E}
    (hx : x ∈ D) : Antitone (fun n : ℕ ↦ V (g^[n] x)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hV.step_le (hV.iterate_mem hx n)

/-- Along every forward orbit starting at `x ∈ D`, `V (g^[n] x) ≤ V x` for all `n : ℕ`. -/
theorem IsDiscreteSetLyapunovOn.iterate_le (hV : IsDiscreteSetLyapunovOn g D S V) {x : E}
    (hx : x ∈ D) (n : ℕ) : V (g^[n] x) ≤ V x := by
  simpa using hV.antitone_iterate hx (Nat.zero_le n)

/-- Every relative sublevel `{x ∈ D | V x ≤ c}` of a discrete-time set Lyapunov function on `D` is
positively invariant under `g`. -/
theorem IsDiscreteSetLyapunovOn.mapsTo_sublevel (hV : IsDiscreteSetLyapunovOn g D S V) (c : ℝ) :
    Set.MapsTo g {x ∈ D | V x ≤ c} {x ∈ D | V x ≤ c} :=
  fun _ hx ↦ ⟨hV.mapsTo hx.1, (hV.step_le hx.1).trans hx.2⟩

/-- Along every orbit starting at `x ∈ D`, `n ↦ V (g^[n] x)` converges to a finite nonnegative
limit `L ≥ 0`. -/
theorem IsDiscreteSetLyapunovOn.exists_tendsto_iterate (hV : IsDiscreteSetLyapunovOn g D S V)
    {x : E} (hx : x ∈ D) :
    ∃ L ≥ (0 : ℝ), Tendsto (fun n : ℕ ↦ V (g^[n] x)) atTop (𝓝 L) :=
  ⟨⨅ n : ℕ, V (g^[n] x), le_ciInf fun n ↦ hV.nonneg (hV.iterate_mem hx n),
    tendsto_atTop_ciInf (hV.antitone_iterate hx)
      ⟨0, Set.forall_mem_range.mpr fun n ↦ hV.nonneg (hV.iterate_mem hx n)⟩⟩

/-- The zero-distance slice `D ∩ {x | Metric.infDist x S = 0}` is positively invariant under `g`
whenever `g` admits a discrete-time set Lyapunov function on `D` with respect to `S`. -/
theorem IsDiscreteSetLyapunovOn.mapsTo_infDist_zero (hV : IsDiscreteSetLyapunovOn g D S V) :
    Set.MapsTo g (D ∩ {x | Metric.infDist x S = 0}) (D ∩ {x | Metric.infDist x S = 0}) := by
  rintro x ⟨hxD, (hxd : Metric.infDist x S = 0)⟩
  refine ⟨hV.mapsTo hxD, ?_⟩
  have ⟨_, α₁, _, _, hα₁, _, _, hbd⟩ := hV
  have hVx : V x = 0 := hV.eq_zero_of_infDist_eq_zero hxD hxd
  have hVgx_le : V (g x) ≤ 0 := hVx ▸ hV.step_le hxD
  have hlow : α₁ (Metric.infDist (g x) S) ≤ α₁ 0 := by
    rw [hα₁.isClassK.map_zero]
    exact (hbd (g x) (hV.mapsTo hxD)).1.trans hVgx_le
  exact le_antisymm (hα₁.isClassK.le_of_apply_le Metric.infDist_nonneg le_rfl hlow)
    Metric.infDist_nonneg

/-- When `S` is closed and nonempty, `D ∩ S` is positively invariant under `g` whenever `g` admits
a discrete-time set Lyapunov function on `D` with respect to `S`. -/
theorem IsDiscreteSetLyapunovOn.mapsTo_inter_of_isClosed (hV : IsDiscreteSetLyapunovOn g D S V)
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    Set.MapsTo g (D ∩ S) (D ∩ S) := by
  have heq : D ∩ S = D ∩ {x | Metric.infDist x S = 0} := by
    ext z
    simp [hS_closed.mem_iff_infDist_zero hS_ne]
  rw [heq]
  exact hV.mapsTo_infDist_zero

/-- `Dynamics.IsPositiveInvariantSet` form of `IsDiscreteSetLyapunovOn.mapsTo_inter_of_isClosed`. -/
theorem IsDiscreteSetLyapunovOn.isPositiveInvariantSet_inter_of_isClosed
    (hV : IsDiscreteSetLyapunovOn g D S V) (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    IsPositiveInvariantSet g D (D ∩ S) :=
  ⟨inter_subset_left, fun _ hx ↦ hV.mapsTo_inter_of_isClosed hS_closed hS_ne hx⟩

/-- **Discrete-time set Lyapunov stability**: existence of a discrete-time set Lyapunov function on
`D` with respect to `S` implies discrete-time Lyapunov stability of `S` on `D`. -/
theorem IsDiscreteSetLyapunovOn.isDiscreteSetStableOn (hV : IsDiscreteSetLyapunovOn g D S V) :
    IsDiscreteSetStableOn g D S := by
  have ⟨hD, α₁, α₂, _, hα₁, hα₂, _, hbd⟩ := hV
  refine ⟨hD, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hα₂_lt⟩ := hα₂.isClassK.exists_pos_forall_lt (hα₁.isClassK.pos hε)
  refine ⟨δ, hδ, fun x hx hd n ↦ ?_⟩
  have hlt : α₁ (Metric.infDist (g^[n] x) S) < α₁ ε := calc
    α₁ (Metric.infDist (g^[n] x) S) ≤ V (g^[n] x) := (hbd _ (hV.iterate_mem hx n)).1
    _ ≤ V x := hV.iterate_le hx n
    _ ≤ α₂ (Metric.infDist x S) := (hbd x hx).2.1
    _ < α₁ ε := hα₂_lt (Metric.infDist x S) ⟨Metric.infDist_nonneg, hd⟩
  exact hα₁.isClassK.lt_of_apply_lt Metric.infDist_nonneg hε.le hlt

/-- **Discrete-time set Lyapunov global attraction**: existence of a discrete-time set Lyapunov
function on `D` with respect to `S` implies global attraction of `S` on `D`. -/
theorem IsDiscreteSetLyapunovOn.isDiscreteSetAttractiveOn (hV : IsDiscreteSetLyapunovOn g D S V) :
    IsDiscreteSetAttractiveOn g D S := by
  have ⟨hD, _, _, α₃, _, _, hα₃, hbd⟩ := hV
  refine ⟨hD, fun x hx ↦ ?_⟩
  have hsum : Summable (fun n : ℕ ↦ α₃ (Metric.infDist (g^[n] x) S)) :=
    summable_of_dissipation (V := V) (ℓ := fun z ↦ α₃ (Metric.infDist z S)) hD
      (fun _ hz ↦ hV.nonneg hz) (fun _ _ ↦ hα₃.nonneg Metric.infDist_nonneg)
      (fun z hz ↦ (hbd z hz).2.2) hx
  exact (PaperLib.ODE.IsClassK.tendsto_zero_iff hα₃
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)).mp hsum.tendsto_atTop_zero

/-- **Discrete-time set Lyapunov asymptotic stability**: if `V` is a discrete-time set Lyapunov
function on `D` with respect to `S` for `g`, then `S` is asymptotically stable on `D` under `g`. -/
theorem IsDiscreteSetLyapunovOn.isDiscreteSetAsympStableOn (hV : IsDiscreteSetLyapunovOn g D S V) :
    IsDiscreteSetAsympStableOn g D S :=
  ⟨hV.isDiscreteSetStableOn, hV.isDiscreteSetAttractiveOn⟩

/-- Along every orbit starting in `D`, a strict discrete-time set Lyapunov function `V` converges to
`0` as `n → ∞`. -/
theorem IsDiscreteSetLyapunovOn.tendsto_iterate_zero (hV : IsDiscreteSetLyapunovOn g D S V)
    {x : E} (hx : x ∈ D) :
    Tendsto (fun n : ℕ ↦ V (g^[n] x)) atTop (𝓝 0) := by
  have ⟨_, _, α₂, _, _, hα₂, _, hbd⟩ := hV
  have hα₂_zero : Tendsto (fun n : ℕ ↦ α₂ (Metric.infDist (g^[n] x) S)) atTop (𝓝 0) :=
    (PaperLib.ODE.IsClassK.tendsto_zero_iff hα₂.isClassK
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)).mpr
      (hV.isDiscreteSetAttractiveOn.tendsto_infDist_iterate hx)
  exact squeeze_zero (fun n ↦ hV.nonneg (hV.iterate_mem hx n))
    (fun n ↦ (hbd _ (hV.iterate_mem hx n)).2.1) hα₂_zero

end SetLyapunovPropertiesAndStability

/-! ## 6. Concrete `EuclideanSpace ℝ (Fin 2)` and Sharpness Witnesses -/

section Witnesses

/-- Non-singleton horizontal coordinate axis `{x | x 1 = 0}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarHorizAxis : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}

/-- Planar map contracting the vertical coordinate by `1 / 2` while fixing the horizontal
coordinate, attracting all of `EuclideanSpace ℝ (Fin 2)` to `planarHorizAxis`. -/
@[expose] noncomputable def planarHalfCollapse (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 1 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- First coordinate of `PaperLib.Dynamics.planarHalfCollapse`. -/
@[simp]
theorem planarHalfCollapse_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarHalfCollapse x 0 = x 0 := by
  simp [planarHalfCollapse]

/-- Second coordinate of `PaperLib.Dynamics.planarHalfCollapse`. -/
@[simp]
theorem planarHalfCollapse_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarHalfCollapse x 1 = x 1 / 2 := by
  simp [planarHalfCollapse]

/-- First coordinate of `n`-fold iterate of `PaperLib.Dynamics.planarHalfCollapse`. -/
theorem planarHalfCollapse_iterate_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (planarHalfCollapse^[n] x) 0 = x 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', planarHalfCollapse_apply_zero, ih]

/-- Second coordinate of `n`-fold iterate of `PaperLib.Dynamics.planarHalfCollapse`. -/
theorem planarHalfCollapse_iterate_apply_one (x : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (planarHalfCollapse^[n] x) 1 = x 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', planarHalfCollapse_apply_one, ih, div_div, pow_succ]

/-- `PaperLib.Dynamics.planarHorizAxis` is a closed equilibrium subspace of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarHorizAxis : IsClosed planarHorizAxis :=
  isClosed_eq (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const

/-- `PaperLib.Dynamics.planarHorizAxis` contains distinct points (`0` and `e₀`), so it is
non-singleton. -/
theorem nontrivial_planarHorizAxis : planarHorizAxis.Nontrivial :=
  ⟨0, by simp [planarHorizAxis], EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    by simp [planarHorizAxis], fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0⟩

/-- Exact point-to-set Euclidean distance from `x : EuclideanSpace ℝ (Fin 2)` to
`PaperLib.Dynamics.planarHorizAxis`. -/
theorem infDist_planarHorizAxis (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x planarHorizAxis = |x 1| := by
  let p : EuclideanSpace ℝ (Fin 2) := (x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hp : p ∈ planarHorizAxis := by simp [planarHorizAxis, p]
  have hsub : x - p = (x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [p]
  refine le_antisymm ?_ ?_
  · calc Metric.infDist x planarHorizAxis ≤ dist x p := Metric.infDist_le_dist_of_mem hp
      _ = |x 1| := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  · refine (Metric.le_infDist ⟨0, by simp [planarHorizAxis]⟩).mpr fun z hz ↦ ?_
    have hz1 : z.ofLp 1 = 0 := hz
    have hle : |x.ofLp 1 - z.ofLp 1| ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) (1 : Fin 2)
    rw [hz1, sub_zero] at hle
    rwa [dist_eq_norm]

/-- `V x = |x 1|` is a strict discrete-time set Lyapunov function on `Set.univ` with respect to the
non-singleton subspace `PaperLib.Dynamics.planarHorizAxis` under
`PaperLib.Dynamics.planarHalfCollapse`. -/
theorem isDiscreteSetLyapunovOn_planarHalfCollapse :
    IsDiscreteSetLyapunovOn planarHalfCollapse Set.univ planarHorizAxis
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) := by
  refine IsDiscreteSetLyapunovOn.mk_of_bounds (mapsTo_univ _ _) isClassKInf_id
    isClassKInf_id (isClassK_mul_left (c := (1 / 2 : ℝ)) (by positivity))
    (fun x _ ↦ by simp [infDist_planarHorizAxis])
    (fun x _ ↦ by simp [infDist_planarHorizAxis])
    (fun x _ ↦ ?_)
  rw [planarHalfCollapse_apply_one, abs_div, abs_of_pos (zero_lt_two' ℝ), infDist_planarHorizAxis]
  linarith

/-- `PaperLib.Dynamics.planarHorizAxis` is globally asymptotically stable on
`EuclideanSpace ℝ (Fin 2)` under `PaperLib.Dynamics.planarHalfCollapse`. -/
theorem isDiscreteSetAsympStableOn_planarHalfCollapse :
    IsDiscreteSetAsympStableOn planarHalfCollapse Set.univ planarHorizAxis :=
  isDiscreteSetLyapunovOn_planarHalfCollapse.isDiscreteSetAsympStableOn

/-- Exact finite-horizon telescoping stage-cost identity along
`PaperLib.Dynamics.planarHalfCollapse`. -/
theorem sum_stage_planarHalfCollapse (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    ∑ n ∈ Finset.range T, |(planarHalfCollapse^[n] x₀) 1| / 2 =
      |x₀ 1| - |(planarHalfCollapse^[T] x₀) 1| := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply', planarHalfCollapse_apply_one,
      abs_div, abs_of_pos (zero_lt_two' ℝ)]
    ring

/-- Exact infinite-horizon cumulative stage-cost identity along
`PaperLib.Dynamics.planarHalfCollapse`, attaining the dissipation upper bound `V x₀ = |x₀ 1|` with
equality. -/
theorem tsum_stage_planarHalfCollapse (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∑' n : ℕ, |(planarHalfCollapse^[n] x₀) 1| / 2) = |x₀ 1| := by
  have hterm : (fun n : ℕ ↦ |(planarHalfCollapse^[n] x₀) 1| / 2) =
      fun n : ℕ ↦ (|x₀ 1| / 2) * ((1 / 2 : ℝ) ^ n) := by
    ext n
    rw [planarHalfCollapse_iterate_apply_one, abs_div, abs_pow, abs_of_pos (zero_lt_two' ℝ),
      one_div, inv_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  ring

/-- **Active `EuclideanSpace ℝ (Fin 2)` witness**: a non-singleton closed equilibrium set `S` and
discrete-time map `g` admitting a strict set Lyapunov function `V` with exact infinite-horizon
dissipation tightness. -/
private theorem exists_planar_setLyapunov_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (S : Set (EuclideanSpace ℝ (Fin 2))) (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsClosed S ∧ S.Nontrivial ∧
      IsDiscreteSetLyapunovOn g Set.univ S V ∧
      IsDiscreteSetAsympStableOn g Set.univ S ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        (∑' n : ℕ, (1 / 2 : ℝ) * Metric.infDist (g^[n] x₀) S) = V x₀ :=
  ⟨planarHalfCollapse, planarHorizAxis, fun x ↦ |x 1|, isClosed_planarHorizAxis,
    nontrivial_planarHorizAxis, isDiscreteSetLyapunovOn_planarHalfCollapse,
    isDiscreteSetAsympStableOn_planarHalfCollapse, fun x₀ ↦ by
      simpa only [infDist_planarHorizAxis, one_div, inv_mul_eq_div] using
        tsum_stage_planarHalfCollapse x₀⟩

/-- Under the identity map on `ℝ`, `{0}` is discrete-time Lyapunov stable on `Set.univ`. -/
theorem isDiscreteSetStableOn_id_singleton_zero :
    IsDiscreteSetStableOn (id : ℝ → ℝ) Set.univ {(0 : ℝ)} :=
  ⟨mapsTo_univ _ _, fun ε hε ↦ ⟨ε, hε, fun x _ hx n ↦ by simpa using hx⟩⟩

/-- Under the identity map on `ℝ`, `{0}` is **not** attractive on `Set.univ`. -/
theorem not_isDiscreteSetAttractiveOn_id_singleton_zero :
    ¬ IsDiscreteSetAttractiveOn (id : ℝ → ℝ) Set.univ {(0 : ℝ)} := by
  intro hattr
  have hlim := hattr.tendsto_infDist_iterate (mem_univ (1 : ℝ))
  simp only [Function.iterate_id, id_eq, Metric.infDist_singleton, Real.dist_eq, sub_zero,
    abs_one] at hlim
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

/-- **Sharpness witness for strict decrease `α₃ ∈ \mathcal{K}`**: sandwiching `V` between
class-$\mathcal{K}_\infty$ bounds together with non-strict decrease `V (g x) - V x ≤ 0` guarantees
Lyapunov stability but fails to imply `PaperLib.Dynamics.IsDiscreteSetAttractiveOn`. -/
private theorem exists_nonStrict_lyapunov_not_attractive_witness :
    ∃ (g : ℝ → ℝ) (S : Set ℝ) (V : ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
      Set.MapsTo g Set.univ Set.univ ∧
      IsClassKInf α₁ ∧ IsClassKInf α₂ ∧
      (∀ x : ℝ, α₁ (Metric.infDist x S) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x S) ∧
        V (g x) - V x ≤ 0) ∧
      IsDiscreteSetStableOn g Set.univ S ∧
      ¬ IsDiscreteSetAttractiveOn g Set.univ S :=
  ⟨id, {(0 : ℝ)}, abs, id, id, mapsTo_univ _ _, isClassKInf_id, isClassKInf_id,
    fun x ↦ by simp [Metric.infDist_singleton],
    isDiscreteSetStableOn_id_singleton_zero, not_isDiscreteSetAttractiveOn_id_singleton_zero⟩

/-- **Sharpness witness for `IsClosed S` in `IsDiscreteSetLyapunovOn.mapsTo_inter_of_isClosed`**:
when `S = (-1, 0) ⊆ ℝ` is nonempty and non-closed, `g _ = 0` admits a strict discrete-time set
Lyapunov function `V x = Metric.infDist x S` on `Set.univ`, yet `Set.univ ∩ S` is not positively
invariant under `g`. -/
private theorem exists_not_mapsTo_inter_of_not_isClosed_witness :
    ∃ (g : ℝ → ℝ) (S : Set ℝ) (V : ℝ → ℝ),
      S.Nonempty ∧
      IsDiscreteSetLyapunovOn g Set.univ S V ∧
      ¬ Set.MapsTo g (Set.univ ∩ S) (Set.univ ∩ S) := by
  let S : Set ℝ := Ioo (-1 : ℝ) 0
  have hSne : S.Nonempty := ⟨-1 / 2, by norm_num [S]⟩
  have h0cl : (0 : ℝ) ∈ closure S := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    exact ⟨by norm_num, le_rfl⟩
  have hd0 : Metric.infDist (0 : ℝ) S = 0 := Metric.infDist_zero_of_mem_closure h0cl
  refine ⟨fun _ ↦ 0, S, fun x ↦ Metric.infDist x S, hSne, ?_, ?_⟩
  · exact IsDiscreteSetLyapunovOn.of_same_lower_decay (mapsTo_univ _ _) isClassKInf_id
      isClassKInf_id (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (fun x _ ↦ by simp [hd0])
  · intro hmaps
    have hmem : (-1 / 2 : ℝ) ∈ Set.univ ∩ S := ⟨trivial, by norm_num [S]⟩
    exact (hmaps hmem).2.2.ne rfl

end Witnesses

end Dynamics

end PaperLib
