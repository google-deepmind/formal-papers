/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.OmegaLimit

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Remotely Almost Periodic Motions, Equi-Almost Periodicity, and Recurrence Comparability

This module develops continuous-time dynamical recurrence, remote almost periodicity, and
Shcherbakov recurrence comparability for continuous flows `ϕ : Flow τ X` on metric and topological
spaces. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Relatively dense sets**: subsets `A ⊆ τ` meeting every closed interval `[a, a + l]` for some
   `l > 0`, upward closure, lattice-multiple relative density in `ℝ≥0` and `ℝ`, and the bridge from
   uniform thickening of a relatively dense set in `ℝ` to additive syndeticity.
2. **Remote periodicity, equi-almost periodicity, and recurrence comparability**: positive Lagrange
   stability, periodic and asymptotically periodic/stationary motions, remotely periodic and
   remotely stationary motions, equi-almost periodic sets, remotely almost periodic motions, Bohr
   almost periodic, almost recurrent, recurrent, and positively Poisson stable motions, and
   Shcherbakov return-time sequence comparability.
3. **Omega-limit characterizations and comparability theorems**: compactness and nonemptiness of
   `ω⁺ ϕ {x}` for positively Lagrange stable motions, characterization of remote periodicity and
   remote stationarity via `ω⁺ ϕ {x}`, the Ruess--Summers characterization of remote almost
   periodicity via equi-almost periodicity of `ω⁺ ϕ {x}`, Shcherbakov's continuous semiconjugacy
   theorem on orbit closures for strongly comparable motions, and preservation of stationarity,
   periodicity, almost periodicity, and recurrence.
4. **Concrete separation examples**: unit-speed circle rotation versus exponential scaling on `ℝ`.

## Main definitions

* `Set.IsRelativelyDense`: subsets `A ⊆ τ` meeting every closed interval `[a, a + l]` for some
  `l > 0`.
* `Flow.IsPosLagrangeStable`, `Flow.IsPeriodicPt`, `Flow.IsAsymptoticallyPeriodicPt`,
  `Flow.IsAsymptoticallyStationaryPt`, `Flow.IsRemotelyPeriodicPt`, `Flow.IsRemotelyStationaryPt`:
  Lagrange stability and asymptotic/remote periodicity predicates for flows.
* `Flow.IsEquiAlmostPeriodic`, `Flow.IsRemotelyAlmostPeriodicPt`, `Flow.IsAlmostPeriodicPt`,
  `Flow.IsAlmostRecurrentPt`, `Flow.IsRecurrentPt`, `Flow.IsPosPoissonStable`: equi-almost
  periodicity, remote/Bohr almost periodicity, recurrence, and positive Poisson stability.
* `Flow.returnSeqs`, `Flow.convSeqs`, `Flow.IsRecurrenceComparable`,
  `Flow.IsStronglyRecurrenceComparable`: Shcherbakov return-time and convergent-time sequence
  families and recurrence comparability relations.

## Main results

* `Set.IsRelativelyDense.mono`, `Set.isRelativelyDense_univ`,
  `Set.isRelativelyDense_range_nsmul_nnreal`, `Set.isRelativelyDense_range_zsmul_real`,
  `Set.IsRelativelyDense.isAddSyndeticSet_thickening_real`: closure, lattice-multiple, and
  syndetic-thickening properties of relatively dense sets.
* `Flow.isCompact_omegaLimit_atTop_of_isCompact_closure`,
  `Flow.nonempty_omegaLimit_atTop_of_isCompact_closure`: compactness and nonemptiness of forward
  `ω`-limit sets for positively Lagrange stable motions.
* `Flow.isRemotelyPeriodicPt_iff_forall_mem_omegaLimit`,
  `Flow.isRemotelyStationaryPt_iff_forall_mem_omegaLimit_nonneg`: `ω`-limit characterizations of
  remotely periodic and remotely stationary motions.
* `Flow.isRemotelyAlmostPeriodicPt_iff_isEquiAlmostPeriodic_omegaLimit`: Ruess--Summers
  characterization of remotely almost periodic motions via equi-almost periodicity of `ω⁺ ϕ {x}`.
* `Flow.IsStronglyRecurrenceComparable.exists_continuous_semiconj`: Shcherbakov's continuous
  semiconjugacy theorem on orbit closures for strongly comparable motions.
* `Flow.IsRecurrenceComparable.isStationaryPt`, `Flow.IsRecurrenceComparable.isPeriodicPt`,
  `Flow.IsStronglyRecurrenceComparable.isAlmostPeriodicPt`,
  `Flow.IsStronglyRecurrenceComparable.isRecurrentPt`: preservation of dynamical recurrence classes
  under Shcherbakov comparability.
* `Flow.isAlmostPeriodicPt_unitAddCircleRotFlow`,
  `Flow.not_isRemotelyStationaryPt_expScalingFlow`: concrete circle-rotation and exponential-scaling
  examples separating almost periodic from non-remotely-stationary motions.

## References

* G. D. Birkhoff, *Dynamical Systems* (1927), American Mathematical Society Colloquium Publications
  9, Chapter VII, doi:10.1090/coll/009, ISBN 978-0-8218-1009-5.
* W. H. Gottschalk and G. A. Hedlund, *Topological Dynamics* (1955), American Mathematical Society
  Colloquium Publications 36, Chapters 2, 4, and 8, doi:10.1090/coll/036, ISBN 978-0-8218-1036-1.
* J. Auslander, *Minimal Flows and Their Extensions* (1988), North-Holland Mathematics Studies 153,
  Chapters 1 and 2, ISBN 0-444-70453-1.
* See also G. R. Sell, *Topological Dynamics and Ordinary Differential Equations* (1971);
  B. A. Shcherbakov, *Topological Dynamics and Poisson Stability of Solutions of Differential
  Equations* (1972); A. Pelczar, *Asymptotically periodic motions*, Bull. Polish Acad. Sci. Math.
  33 (1985), 313--319; and W. M. Ruess and W. H. Summers, *Minimal sets of almost periodic
  motions*, Math. Ann. 276 (1986), 145--158.
* David Cheban, *The Integration of Stepanov Remotely Almost Periodic Functions*,
  arXiv:2603.07503 (2026) (source licensed under CC BY 4.0).

## Tags

topological dynamics, continuous flow, relatively dense, remotely almost periodic,
equi-almost periodic, omega-limit set, Shcherbakov comparability, semiconjugacy
-/

public section

open Filter Set Topology Metric
open scoped omegaLimit NNReal

namespace Set

section RelativelyDense

variable {τ : Type*} [AddMonoid τ] [Preorder τ]

/-- A subset `A ⊆ τ` is *relatively dense* in `τ` if there exists `l > 0` such that
`[a, a + l] ∩ A` is nonempty for every `a ∈ τ`. -/
@[expose] def IsRelativelyDense (A : Set τ) : Prop :=
  ∃ l : τ, 0 < l ∧ ∀ a : τ, (Icc a (a + l) ∩ A).Nonempty

/-- Definitional equality for `Set.IsRelativelyDense`. -/
lemma isRelativelyDense_def (A : Set τ) :
    A.IsRelativelyDense = ∃ l : τ, 0 < l ∧ ∀ a : τ, (Icc a (a + l) ∩ A).Nonempty := rfl

/-- Characterization of `Set.IsRelativelyDense`. -/
lemma isRelativelyDense_iff {A : Set τ} :
    A.IsRelativelyDense ↔ ∃ l : τ, 0 < l ∧ ∀ a : τ, (Icc a (a + l) ∩ A).Nonempty := Iff.rfl

/-- Relative density is upward closed with respect to set inclusion. -/
theorem IsRelativelyDense.mono {A B : Set τ} (hA : A.IsRelativelyDense) (hAB : A ⊆ B) :
    B.IsRelativelyDense := by
  rcases hA with ⟨l, hl, h⟩
  exact ⟨l, hl, fun a ↦ (h a).mono (inter_subset_inter_right _ hAB)⟩

/-- The whole space `Set.univ` is relatively dense whenever `∃ l : τ, 0 < l`. -/
theorem isRelativelyDense_univ [AddLeftMono τ] {l : τ} (hl : 0 < l) :
    (univ : Set τ).IsRelativelyDense :=
  ⟨l, hl, fun a ↦ ⟨a, ⟨le_rfl, le_add_of_nonneg_right hl.le⟩, mem_univ a⟩⟩

end RelativelyDense

/-- For any positive step `p > 0` in `ℝ≥0`, the semigroup of multiples `{k • p | k : ℕ}` is
relatively dense in `ℝ≥0`. -/
theorem isRelativelyDense_range_nsmul_nnreal {p : ℝ≥0} (hp : 0 < p) :
    (range (fun k : ℕ ↦ k • p)).IsRelativelyDense := by
  refine ⟨p, hp, fun a ↦ ?_⟩
  let k : ℕ := ⌈a / p⌉₊
  have h1 : a / p ≤ (k : ℝ≥0) := Nat.le_ceil (a / p)
  have h2 : (k : ℝ≥0) < a / p + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨k • p, ⟨?_, ?_⟩, k, rfl⟩
  · rw [nsmul_eq_mul]
    exact (div_le_iff₀ hp).mp h1
  · rw [nsmul_eq_mul]
    have hmul : (k : ℝ≥0) * p ≤ (a / p + 1) * p :=
      mul_le_mul_of_nonneg_right h2.le (by positivity)
    rwa [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hmul

/-- For any positive step `p > 0` in `ℝ`, the subgroup of integer multiples `{k • p | k : ℤ}` is
relatively dense in `ℝ`. -/
theorem isRelativelyDense_range_zsmul_real {p : ℝ} (hp : 0 < p) :
    (range (fun k : ℤ ↦ k • p)).IsRelativelyDense := by
  refine ⟨p, hp, fun a ↦ ?_⟩
  let k : ℤ := ⌈a / p⌉
  have h1 : a / p ≤ (k : ℝ) := Int.le_ceil (a / p)
  have h2 : (k : ℝ) < a / p + 1 := Int.ceil_lt_add_one (a / p)
  refine ⟨k • p, ⟨?_, ?_⟩, k, rfl⟩
  · rw [zsmul_eq_mul]
    exact (div_le_iff₀ hp).mp h1
  · rw [zsmul_eq_mul]
    have hmul : (k : ℝ) * p ≤ (a / p + 1) * p := mul_le_mul_of_nonneg_right h2.le hp.le
    rwa [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hmul

/-- On `ℝ`, any uniform `δ`-thickening (`δ > 0`) of a relatively dense set is additively syndetic
(`Set.IsAddSyndeticSet`). -/
theorem IsRelativelyDense.isAddSyndeticSet_thickening_real {A : Set ℝ} (hA : A.IsRelativelyDense)
    {δ : ℝ} (hδ : 0 < δ) :
    ({y : ℝ | ∃ x ∈ A, |y - x| < δ}).IsAddSyndeticSet := by
  rcases hA with ⟨l, hl, h⟩
  let N : ℕ := ⌊l / δ⌋₊ + 2
  refine ⟨Finset.image (fun k : ℕ ↦ (k : ℝ) * δ) (Finset.range N), fun a ↦ ?_⟩
  rcases h a with ⟨x, ⟨hax, hxal⟩, hxA⟩
  let k : ℕ := ⌊(x - a) / δ⌋₊
  have hk_nonneg : 0 ≤ (x - a) / δ := div_nonneg (sub_nonneg.mpr hax) hδ.le
  have hk_le : (k : ℝ) * δ ≤ x - a := (le_div_iff₀ hδ).mp (Nat.floor_le hk_nonneg)
  have hx_lt : x - a < ((k : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x - a) / δ))
  have hk_lt : k < N := by
    have h1 : (k : ℝ) ≤ l / δ := (Nat.floor_le hk_nonneg).trans
      (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hxal) hδ.le)
    have h2 : (k : ℝ) < (⌊l / δ⌋₊ + 1 : ℝ) := h1.trans_lt (Nat.lt_floor_add_one (l / δ))
    exact_mod_cast (show (k : ℝ) < (N : ℝ) by push_cast [N]; linarith)
  refine ⟨(k : ℝ) * δ, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt),
    x, hxA, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end Set

namespace Flow

section Definitions

variable {τ X Y : Type*} [TopologicalSpace τ] [MetricSpace X] [MetricSpace Y]
variable [AddMonoid τ] [Preorder τ]

section FlowPredicates

variable (ϕ : Flow τ X)

/-- A point `x ∈ X` is *positively Lagrange stable* under `ϕ` if the closure of its forward orbit
`ϕ.forwardOrbit x` is compact. -/
@[expose] def IsPosLagrangeStable [AddLeftMono τ] (x : X) : Prop :=
  IsCompact (closure (ϕ.forwardOrbit x))

/-- A point `x ∈ X` is *periodic* with period `p > 0` under `ϕ` if `ϕ p x = x`. -/
@[expose] def IsPeriodicPt (p : τ) (x : X) : Prop :=
  0 < p ∧ ϕ p x = x

/-- A point `x ∈ X` is *asymptotically periodic* with period `p > 0` if there exists a
`p`-periodic point `y ∈ X` such that `dist (ϕ t x) (ϕ t y) → 0` as `t → ∞`. -/
@[expose] def IsAsymptoticallyPeriodicPt (p : τ) (x : X) : Prop :=
  0 < p ∧ ∃ y : X, ϕ.IsPeriodicPt p y ∧ Tendsto (fun t : τ ↦ dist (ϕ t x) (ϕ t y)) atTop (𝓝 0)

/-- A point `x ∈ X` is *asymptotically stationary* if there exists a stationary point `y` of `ϕ`
such that `dist (ϕ t x) y → 0` as `t → ∞`. -/
@[expose] def IsAsymptoticallyStationaryPt (x : X) : Prop :=
  ∃ y : X, ϕ.IsStationaryPt y ∧ Tendsto (fun t : τ ↦ dist (ϕ t x) y) atTop (𝓝 0)

/-- A point `x ∈ X` is *remotely periodic* with period `p > 0` under `ϕ` if
`dist (ϕ (t + p) x) (ϕ t x) → 0` as `t → ∞`. -/
@[expose] def IsRemotelyPeriodicPt (p : τ) (x : X) : Prop :=
  0 < p ∧ Tendsto (fun t : τ ↦ dist (ϕ (t + p) x) (ϕ t x)) atTop (𝓝 0)

/-- A point `x ∈ X` is *remotely stationary* under `ϕ` if it is remotely `p`-periodic for every
`p > 0` in `τ`. -/
@[expose] def IsRemotelyStationaryPt (x : X) : Prop :=
  ∀ p : τ, 0 < p → ϕ.IsRemotelyPeriodicPt p x

/-- A subset `M ⊆ X` is *equi-almost periodic* under `ϕ` if for every `ε > 0` the set
`{p : τ | ∀ t : τ, ∀ y ∈ M, dist (ϕ (t + p) y) (ϕ t y) < ε}` is relatively dense in `τ`. -/
@[expose] def IsEquiAlmostPeriodic (M : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {p : τ | ∀ (t : τ) (y : X), y ∈ M → dist (ϕ (t + p) y) (ϕ t y) < ε}.IsRelativelyDense

/-- A point `x ∈ X` is *remotely almost periodic* under `ϕ` if for every `ε > 0` the set
`{p : τ | ∃ L : τ, ∀ t ≥ L, dist (ϕ (t + p) x) (ϕ t x) < ε}` is relatively dense in `τ`. -/
@[expose] def IsRemotelyAlmostPeriodicPt (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {p : τ | ∃ L : τ, ∀ t : τ, L ≤ t → dist (ϕ (t + p) x) (ϕ t x) < ε}.IsRelativelyDense

/-- A point `x ∈ X` is *almost periodic* (Bohr almost periodic) under `ϕ` if for every `ε > 0` the
set `{p : τ | ∀ t : τ, dist (ϕ (t + p) x) (ϕ t x) < ε}` is relatively dense in `τ`. -/
@[expose] def IsAlmostPeriodicPt (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → {p : τ | ∀ t : τ, dist (ϕ (t + p) x) (ϕ t x) < ε}.IsRelativelyDense

/-- A point `x ∈ X` is *almost recurrent* under `ϕ` if for every `ε > 0` the return-time set
`{p : τ | dist (ϕ p x) x < ε}` is relatively dense in `τ`. -/
@[expose] def IsAlmostRecurrentPt (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → {p : τ | dist (ϕ p x) x < ε}.IsRelativelyDense

/-- A point `x ∈ X` is *recurrent* under `ϕ` if it is almost recurrent and its orbit closure
`closure (ϕ.orbit x)` is compact. -/
@[expose] def IsRecurrentPt (x : X) : Prop :=
  ϕ.IsAlmostRecurrentPt x ∧ IsCompact (closure (ϕ.orbit x))

/-- A point `x ∈ X` is *positively Poisson stable* under `ϕ` if `x ∈ ω⁺ ϕ {x}`. -/
@[expose] def IsPosPoissonStable (x : X) : Prop :=
  x ∈ ω⁺ ϕ {x}

end FlowPredicates

/-- The family of return-time sequences `(u n)` in `τ` satisfying `ϕ (u n) x → x` as `n → ∞`. -/
@[expose] def returnSeqs (ϕ : Flow τ X) (x : X) : Set (ℕ → τ) :=
  {u : ℕ → τ | Tendsto (fun n : ℕ ↦ ϕ (u n) x) atTop (𝓝 x)}

/-- The family of sequences `(u n)` in `τ` for which `ϕ (u n) x` converges in `X`. -/
@[expose] def convSeqs (ϕ : Flow τ X) (x : X) : Set (ℕ → τ) :=
  {u : ℕ → τ | ∃ z : X, Tendsto (fun n : ℕ ↦ ϕ (u n) x) atTop (𝓝 z)}

/-- A point `x ∈ X` is *comparable by the character of recurrence* with `y ∈ Y` if
`ψ.returnSeqs y ⊆ ϕ.returnSeqs x`. -/
@[expose] def IsRecurrenceComparable (ϕ : Flow τ X) (ψ : Flow τ Y) (x : X) (y : Y) : Prop :=
  ψ.returnSeqs y ⊆ ϕ.returnSeqs x

/-- A point `x ∈ X` is *strongly comparable by the character of recurrence* with `y ∈ Y` if
`ψ.convSeqs y ⊆ ϕ.convSeqs x`. -/
@[expose] def IsStronglyRecurrenceComparable (ϕ : Flow τ X) (ψ : Flow τ Y) (x : X) (y : Y) : Prop :=
  ψ.convSeqs y ⊆ ϕ.convSeqs x

end Definitions

/-! ### Omega-limit properties for positively Lagrange stable motions -/

section OmegaLimitProps

variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]

/-- If `x ∈ X` is positively Lagrange stable under a continuous flow `ϕ`, then its forward
`ω`-limit set `ω⁺ ϕ {x}` is compact. -/
theorem isCompact_omegaLimit_atTop_of_isCompact_closure [AddMonoid τ] [Preorder τ] [AddLeftMono τ]
    {ϕ : Flow τ X} {x : X} (hcpt : IsCompact (closure (ϕ.forwardOrbit x))) :
    IsCompact (ω⁺ ϕ {x}) := by
  refine hcpt.of_isClosed_subset (isClosed_omegaLimit atTop ϕ {x}) ?_
  have hsub : ω⁺ ϕ {x} ⊆ closure (image2 ϕ (Ici (0 : τ)) {x}) :=
    omegaLimit_subset_closure_image2 atTop ϕ {x} (Ici_mem_atTop 0)
  refine hsub.trans (closure_mono ?_)
  rintro _ ⟨t, ht, y, rfl, rfl⟩
  exact ⟨⟨t, ht⟩, rfl⟩

/-- If `x ∈ X` is positively Lagrange stable under a continuous flow `ϕ`, then `ω⁺ ϕ {x}` is
nonempty. -/
theorem nonempty_omegaLimit_atTop_of_isCompact_closure [AddMonoid τ] [LinearOrder τ] [AddLeftMono τ]
    [Nonempty τ] {ϕ : Flow τ X} {x : X} (hcpt : IsCompact (closure (ϕ.forwardOrbit x))) :
    (ω⁺ ϕ {x}).Nonempty := by
  have : (atTop : Filter τ).NeBot := atTop_neBot
  have hev : ∀ᶠ t : τ in atTop, ϕ t x ∈ closure (ϕ.forwardOrbit x) := by
    filter_upwards [Ici_mem_atTop (0 : τ)] with t ht
    exact subset_closure ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨y, _, hy⟩ := hcpt.exists_mapClusterPt_of_frequently hev.frequently
  exact ⟨y, (mem_omegaLimit_singleton_iff_mapClusterPt atTop ϕ x y).mpr hy⟩

end OmegaLimitProps

/-! ### Omega-limit characterizations of remote periodicity and remote almost periodicity -/

section OmegaLimitCharacterizations

variable {τ X : Type*} [TopologicalSpace τ] [MetricSpace X]
variable [AddCommMonoid τ] [LinearOrder τ] [AddLeftMono τ]

private theorem eventually_mem_of_omegaLimit_subset {ϕ : Flow τ X} {x : X}
    (hlag : ϕ.IsPosLagrangeStable x) {W : Set X} (hWopen : IsOpen W) (hWsub : ω⁺ ϕ {x} ⊆ W) :
    ∀ᶠ t : τ in atTop, ϕ t x ∈ W := by
  let ψ : τ → Unit → X := fun t _ ↦ ϕ t x
  have habs : ∀ᶠ t : τ in atTop, MapsTo (ψ t) ({()} : Set Unit) (closure (ϕ.forwardOrbit x)) := by
    filter_upwards [Ici_mem_atTop (0 : τ)] with t ht _ _
    exact subset_closure ⟨⟨t, ht⟩, rfl⟩
  have hω_eq : ω⁺ ψ ({()} : Set Unit) = ω⁺ ϕ {x} := by
    ext y
    simp [ψ, omegaLimit_def]
  obtain ⟨U, hU, hUsub⟩ :=
    eventually_closure_subset_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
      (f := atTop) (ϕ := ψ) (s := ({()} : Set Unit)) hlag habs hWopen (hω_eq.symm ▸ hWsub)
  filter_upwards [hU] with t ht
  exact hUsub (subset_closure ⟨t, ht, (), mem_singleton (), rfl⟩)

/-- **Characterization of remotely periodic motions via `ω`-limit sets**: if `x ∈ X` is positively
Lagrange stable under a continuous flow `ϕ` and `p > 0` in `τ`, then `x` is remotely `p`-periodic
if and only if every point `y ∈ ω⁺ ϕ {x}` satisfies `ϕ p y = y`. -/
theorem isRemotelyPeriodicPt_iff_forall_mem_omegaLimit {ϕ : Flow τ X} {x : X}
    (hlag : ϕ.IsPosLagrangeStable x) {p : τ} (hp : 0 < p) :
    ϕ.IsRemotelyPeriodicPt p x ↔ ∀ y ∈ ω⁺ ϕ {x}, ϕ p y = y := by
  refine ⟨fun ⟨_, hlim⟩ y hy ↦ ?_, fun hper ↦ ⟨hp, ?_⟩⟩
  · rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    have hcont : ContinuousAt (fun z : X ↦ dist (ϕ p z) z) y := by fun_prop
    have hcl : MapClusterPt (dist (ϕ p y) y) atTop (fun t : τ ↦ dist (ϕ p (ϕ t x)) (ϕ t x)) :=
      hy.map (f := fun z : X ↦ dist (ϕ p z) z) hcont tendsto_map
    have hlim' : Tendsto (fun t : τ ↦ dist (ϕ p (ϕ t x)) (ϕ t x)) atTop (𝓝 0) := by
      simpa only [← ϕ.map_add, add_comm p] using hlim
    have hne : NeBot (𝓝 (dist (ϕ p y) y) ⊓ 𝓝 (0 : ℝ)) :=
      hcl.neBot.mono (inf_le_inf_left _ hlim')
    exact dist_eq_zero.mp (eq_of_nhds_neBot hne)
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun t ↦ ha.trans_le dist_nonneg, fun ε hε ↦ ?_⟩
    let W : Set X := {z : X | dist (ϕ p z) z < ε}
    have hWopen : IsOpen W := isOpen_lt (by fun_prop) continuous_const
    have hWsub : ω⁺ ϕ {x} ⊆ W := fun y hy ↦ by
      simp [W, hper y hy, hε]
    filter_upwards [eventually_mem_of_omegaLimit_subset hlag hWopen hWsub] with t ht
    simpa [W, ← ϕ.map_add, add_comm p] using ht

/-- **Characterization of remotely stationary motions via `ω`-limit sets**: if `x ∈ X` is
positively Lagrange stable under a continuous flow `ϕ` where every element of `τ` is nonnegative
(such as `τ = ℝ≥0` or `ℕ`), then `x` is remotely stationary if and only if every point
`y ∈ ω⁺ ϕ {x}` is stationary. -/
theorem isRemotelyStationaryPt_iff_forall_mem_omegaLimit_nonneg {ϕ : Flow τ X}
    [CanonicallyOrderedAdd τ] {x : X} (hlag : ϕ.IsPosLagrangeStable x) :
    ϕ.IsRemotelyStationaryPt x ↔ ∀ y ∈ ω⁺ ϕ {x}, ϕ.IsStationaryPt y := by
  refine ⟨fun hrs y hy p ↦ ?_, fun hst p hp ↦ ?_⟩
  · by_cases hp0 : p = 0
    · rw [hp0]
      exact ϕ.map_zero_apply y
    · have hp : 0 < p := lt_of_le_of_ne zero_le (Ne.symm hp0)
      exact ((ϕ.isRemotelyPeriodicPt_iff_forall_mem_omegaLimit hlag hp).mp (hrs p hp)) y hy
  · exact (ϕ.isRemotelyPeriodicPt_iff_forall_mem_omegaLimit hlag hp).mpr fun y hy ↦ hst y hy p

/-- **Ruess--Summers Characterization of Remotely Almost Periodic Motions**: if `x ∈ X` is
positively Lagrange stable under a continuous flow `ϕ` and every shift `s ↦ s + t` reaches
arbitrary upper bounds (`∀ t L : τ, ∃ c : τ, L ≤ c + t`), then `x` is remotely almost periodic if
and only if its forward `ω`-limit set `ω⁺ ϕ {x}` is equi-almost periodic. -/
theorem isRemotelyAlmostPeriodicPt_iff_isEquiAlmostPeriodic_omegaLimit {ϕ : Flow τ X} {x : X}
    (hlag : ϕ.IsPosLagrangeStable x) (hreach : ∀ t L : τ, ∃ c : τ, L ≤ c + t) :
    ϕ.IsRemotelyAlmostPeriodicPt x ↔ ϕ.IsEquiAlmostPeriodic (ω⁺ ϕ {x}) := by
  refine ⟨fun hrap ε hε ↦ ?_, fun hequi ε hε ↦ ?_⟩
  · refine (hrap (ε / 2) (half_pos hε)).mono fun p ⟨L, hL⟩ t y hy ↦ ?_
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    have hcont : ContinuousAt (fun z : X ↦ dist (ϕ (t + p) z) (ϕ t z)) y := by fun_prop
    have hcl : MapClusterPt (dist (ϕ (t + p) y) (ϕ t y)) atTop
        (fun s : τ ↦ dist (ϕ (t + p) (ϕ s x)) (ϕ t (ϕ s x))) := hy.map hcont tendsto_map
    obtain ⟨c, hc⟩ := hreach t L
    have hev : ∀ᶠ s : τ in atTop, dist (ϕ (t + p) (ϕ s x)) (ϕ t (ϕ s x)) ≤ ε / 2 := by
      filter_upwards [Ici_mem_atTop c] with s hs
      have hst : dist (ϕ ((s + t) + p) x) (ϕ (s + t) x) < ε / 2 :=
        hL (s + t) (hc.trans (add_le_add_left hs t))
      have h1 : ϕ ((s + t) + p) x = ϕ (t + p) (ϕ s x) := by
        rw [← ϕ.map_add]
        congr 1
        ac_rfl
      have h2 : ϕ (s + t) x = ϕ t (ϕ s x) := by
        rw [← ϕ.map_add, add_comm s t]
      rw [← h1, ← h2]
      exact hst.le
    have hle : dist (ϕ (t + p) y) (ϕ t y) ≤ ε / 2 :=
      isClosed_Iic.mem_of_mapClusterPt hcl hev
    exact hle.trans_lt (half_lt_self hε)
  · refine (hequi ε hε).mono fun p hp ↦ ?_
    let W : Set X := {z : X | dist (ϕ p z) z < ε}
    have hWopen : IsOpen W := isOpen_lt (by fun_prop) continuous_const
    have hWsub : ω⁺ ϕ {x} ⊆ W := fun y hy ↦ by
      simpa [W, zero_add, ϕ.map_zero_apply] using hp 0 y hy
    obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_mem_of_omegaLimit_subset hlag hWopen hWsub)
    refine ⟨L, fun t ht ↦ ?_⟩
    have hm : ϕ t x ∈ W := hL t ht
    simpa [W, ← ϕ.map_add, add_comm p] using hm

end OmegaLimitCharacterizations

/-! ### Shcherbakov comparability theorems -/

section ComparabilityTheorems

variable {τ X Y : Type*} [TopologicalSpace τ] [MetricSpace X] [MetricSpace Y]

private lemma inv_succ_lt_half_of_gt {ε : ℝ} (hε : 0 < ε) {K k : ℕ}
    (hK : 2 / ε < (K : ℝ)) (hk : K ≤ k) : (1 : ℝ) / (k + 1) < ε / 2 := by
  have hkk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlt : 2 / ε < (k : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hlt
  linarith

/-- If `x ∈ X` is comparable by the character of recurrence with a stationary point `y ∈ Y`
(under a monoid time `τ`), then `x` is stationary. -/
theorem IsRecurrenceComparable.isStationaryPt [AddMonoid τ] {ϕ : Flow τ X}
    {ψ : Flow τ Y} {x : X} {y : Y} (hcomp : IsRecurrenceComparable ϕ ψ x y)
    (hy : ψ.IsStationaryPt y) :
    ϕ.IsStationaryPt x := by
  intro t
  have hret : (fun _ : ℕ ↦ t) ∈ ψ.returnSeqs y := by
    simp [returnSeqs, hy t]
  have hx : Tendsto (fun _ : ℕ ↦ ϕ t x) atTop (𝓝 x) := hcomp hret
  exact tendsto_const_nhds_iff.mp hx

/-- If `x ∈ X` is comparable by the character of recurrence with a `p`-periodic point `y ∈ Y`, then
`x` is `p`-periodic. -/
theorem IsRecurrenceComparable.isPeriodicPt [AddMonoid τ] [Preorder τ] {ϕ : Flow τ X}
    {ψ : Flow τ Y} {x : X} {y : Y} (hcomp : IsRecurrenceComparable ϕ ψ x y)
    {p : τ} (hy : ψ.IsPeriodicPt p y) :
    ϕ.IsPeriodicPt p x := by
  refine ⟨hy.1, ?_⟩
  have hret : (fun _ : ℕ ↦ p) ∈ ψ.returnSeqs y := by
    simp [returnSeqs, hy.2]
  exact tendsto_const_nhds_iff.mp (hcomp hret)

/-- **Shcherbakov's Continuous Semiconjugacy Theorem**: if `x ∈ X` is strongly comparable by the
character of recurrence with `y ∈ Y`, then there exists a continuous map
`h : closure (ψ.orbit y) → closure (ϕ.orbit x)` such that `h y = x` and `h (ψ t q) = ϕ t (h q)` for
all `t ∈ τ` and `q ∈ closure (ψ.orbit y)`. -/
theorem IsStronglyRecurrenceComparable.exists_continuous_semiconj [AddMonoid τ]
    {ϕ : Flow τ X} {ψ : Flow τ Y} {x : X} {y : Y}
    (hcomp : IsStronglyRecurrenceComparable ϕ ψ x y) :
    ∃ h : closure (ψ.orbit y) → closure (ϕ.orbit x),
      Continuous h ∧
      (∀ (hy : y ∈ closure (ψ.orbit y)), h ⟨y, hy⟩ = ⟨x, subset_closure (ϕ.mem_orbit_self x)⟩) ∧
      ∀ (t : τ) (q : closure (ψ.orbit y)),
        (h ⟨ψ t q.val, (ψ.isInvariant_orbit y).closure t q.property⟩).val = ϕ t (h q).val := by
  classical
  -- Step 1: Assign to each `q ∈ closure (ψ.orbit y)` an approximating time sequence `u_of q`
  -- and the corresponding limit `z_of q ∈ closure (ϕ.orbit x)` obtained from strong comparability.
  have hseq : ∀ q ∈ closure (ψ.orbit y), ∃ u : ℕ → τ, Tendsto (fun n ↦ ψ (u n) y) atTop (𝓝 q) := by
    intro q hq
    rw [mem_closure_iff_seq_limit] at hq
    obtain ⟨w, hw_mem, hw_lim⟩ := hq
    choose u hu using fun n ↦ (ψ.mem_orbit_iff).mp (hw_mem n)
    exact ⟨u, by simpa only [hu] using hw_lim⟩
  choose u_of hu_of using hseq
  have hconv : ∀ q (hq : q ∈ closure (ψ.orbit y)),
      ∃ z : X, Tendsto (fun n ↦ ϕ (u_of q hq n) x) atTop (𝓝 z) :=
    fun q hq ↦ hcomp ⟨q, hu_of q hq⟩
  choose z_of hz_of using hconv
  have hz_mem : ∀ q (hq : q ∈ closure (ψ.orbit y)), z_of q hq ∈ closure (ϕ.orbit x) := fun q hq ↦
    mem_closure_of_tendsto (hz_of q hq) (Eventually.of_forall fun _ ↦ ϕ.mem_orbit x _)
  -- Step 2: Interlace any two approximating time sequences to show `z_of q` is independent of
  -- the choice of approximating sequence.
  have hz_indep : ∀ {q : Y} (hq : q ∈ closure (ψ.orbit y)) {v : ℕ → τ}
      (hv : Tendsto (fun n ↦ ψ (v n) y) atTop (𝓝 q)),
      Tendsto (fun n ↦ ϕ (v n) x) atTop (𝓝 (z_of q hq)) := by
    intro q hq v hv
    let w : ℕ → τ := fun n ↦ if Even n then u_of q hq (n / 2) else v (n / 2)
    have hw_y : Tendsto (fun n ↦ ψ (w n) y) atTop (𝓝 q) := by
      rw [Metric.tendsto_atTop] at hv ⊢
      have hu' := Metric.tendsto_atTop.mp (hu_of q hq)
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hu' ε hε
      obtain ⟨N₂, hN₂⟩ := hv ε hε
      refine ⟨2 * max N₁ N₂ + 2, fun n hn ↦ ?_⟩
      dsimp only [w]
      split_ifs with hev
      · exact hN₁ _ (by omega)
      · exact hN₂ _ (by omega)
    obtain ⟨z', hz'⟩ := hcomp ⟨q, hw_y⟩
    have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hz_even : Tendsto (fun k ↦ ϕ (w (2 * k)) x) atTop (𝓝 z') := hz'.comp h2k
    have hz_even' : Tendsto (fun k ↦ ϕ (w (2 * k)) x) atTop (𝓝 (z_of q hq)) := by
      convert hz_of q hq using 1
      ext k
      have hev : Even (2 * k) := ⟨k, by ring⟩
      simp [w, hev]
    have hzz' : z' = z_of q hq := tendsto_nhds_unique hz_even hz_even'
    have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hz_odd : Tendsto (fun k ↦ ϕ (w (2 * k + 1)) x) atTop (𝓝 z') := hz'.comp h2k1
    rw [hzz'] at hz_odd
    convert hz_odd using 1
    ext k
    have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨r, hr⟩
      omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [w, hodd, hdiv]
  let h : closure (ψ.orbit y) → closure (ϕ.orbit x) :=
      fun q ↦ ⟨z_of q.val q.property, hz_mem q.val q.property⟩
  refine ⟨h, ?_, ?_, ?_⟩
  -- Step 3: Prove sequential continuity (hence continuity) of `h` via metric diagonalization.
  · rw [continuous_iff_seqContinuous]
    intro qn q hqn
    rw [tendsto_subtype_rng] at hqn ⊢
    rw [Metric.tendsto_atTop] at hqn ⊢
    have hdiag : ∀ k : ℕ, ∃ n_k : ℕ,
        dist (ψ (u_of (qn k).val (qn k).property n_k) y) (qn k).val < (1 : ℝ) / (k + 1) ∧
        dist (ϕ (u_of (qn k).val (qn k).property n_k) x) (z_of (qn k).val (qn k).property) <
            (1 : ℝ) / (k + 1) := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / (k + 1) := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hu_of (qn k).val (qn k).property) _ hk_pos
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hz_of (qn k).val (qn k).property) _ hk_pos
      exact ⟨max N₁ N₂, hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
    choose n_of hn_y hn_x using hdiag
    let v : ℕ → τ := fun k ↦ u_of (qn k).val (qn k).property (n_of k)
    have hv_y : Tendsto (fun k ↦ ψ (v k) y) atTop (𝓝 q.val) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := hqn (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk1 : dist (qn k).val q.val < ε / 2 := hK₁ k ((le_max_left _ _).trans hk)
      have hk2 : (1 : ℝ) / (k + 1) < ε / 2 :=
        inv_succ_lt_half_of_gt hε hK₂ ((le_max_right _ _).trans hk)
      exact (dist_triangle _ (qn k).val _).trans_lt (by linarith [hn_y k])
    have hv_x : Tendsto (fun k ↦ ϕ (v k) x) atTop (𝓝 (z_of q.val q.property)) :=
        hz_indep q.property hv_y
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hv_x (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hk1 : dist (ϕ (v k) x) (z_of q.val q.property) < ε / 2 :=
        hK₁ k ((le_max_left _ _).trans hk)
    have hk2 : (1 : ℝ) / (k + 1) < ε / 2 :=
      inv_succ_lt_half_of_gt hε hK₂ ((le_max_right _ _).trans hk)
    have hk3 : dist (z_of (qn k).val (qn k).property) (ϕ (v k) x) < (1 : ℝ) / (k + 1) := by
      rw [dist_comm]
      exact hn_x k
    dsimp only [Function.comp_def, h]
    exact (dist_triangle _ (ϕ (v k) x) _).trans_lt (by linarith)
  -- Step 4: Verify `h y = x` and flow equivariance `h (ψ t q) = ϕ t (h q)`.
  · intro hy
    ext
    have h0 : Tendsto (fun _ : ℕ ↦ ψ 0 y) atTop (𝓝 y) := by simp
    have hx0 : Tendsto (fun _ : ℕ ↦ ϕ 0 x) atTop (𝓝 (z_of y hy)) := hz_indep hy h0
    simp only [ϕ.map_zero_apply, tendsto_const_nhds_iff] at hx0
    exact hx0.symm
  · intro t q
    have hq_t : Tendsto (fun n ↦ ψ (t + u_of q.val q.property n) y) atTop (𝓝 (ψ t q.val)) := by
      have hc : Tendsto (fun n ↦ ψ t (ψ (u_of q.val q.property n) y)) atTop (𝓝 (ψ t q.val)) :=
        (ψ.continuous_toFun t).continuousAt.tendsto.comp (hu_of q.val q.property)
      simpa only [← ψ.map_add] using hc
    have hphi_t : Tendsto (fun n ↦ ϕ (t +
        u_of q.val q.property n) x) atTop (𝓝 (ϕ t (z_of q.val q.property))) := by
      have hc : Tendsto (fun n ↦ ϕ t (ϕ (u_of q.val q.property n) x)) atTop (𝓝 (ϕ t
          (z_of q.val q.property))) :=
        (ϕ.continuous_toFun t).continuousAt.tendsto.comp (hz_of q.val q.property)
      simpa only [← ϕ.map_add] using hc
    exact tendsto_nhds_unique (hz_indep ((ψ.isInvariant_orbit y).closure t q.property) hq_t) hphi_t

/-- If `x ∈ X` is strongly comparable with `y ∈ Y` and `y` is almost periodic, then `x` is almost
periodic (when `closure (ψ.orbit y)` is compact). -/
theorem IsStronglyRecurrenceComparable.isAlmostPeriodicPt [AddCommMonoid τ] [Preorder τ]
    {ϕ : Flow τ X} {ψ : Flow τ Y} {x : X} {y : Y}
    (hcomp : IsStronglyRecurrenceComparable ϕ ψ x y)
    (hcpt : IsCompact (closure (ψ.orbit y))) (hy : ψ.IsAlmostPeriodicPt y) :
    ϕ.IsAlmostPeriodicPt x := by
  obtain ⟨h, hcont, hxy, hsemi⟩ := hcomp.exists_continuous_semiconj
  have hy_mem : y ∈ closure (ψ.orbit y) := subset_closure (ψ.mem_orbit_self y)
  have horb (s : τ) : (h ⟨ψ s y, subset_closure (ψ.mem_orbit y s)⟩).val = ϕ s x := by
    simpa only [hxy hy_mem] using hsemi s ⟨y, hy_mem⟩
  have : CompactSpace (closure (ψ.orbit y)) := isCompact_iff_compactSpace.mp hcpt
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hcont
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine (hy δ hδ).mono fun p hp t ↦ ?_
  change dist (ϕ (t + p) x) (ϕ t x) < ε
  rw [← horb (t + p), ← horb t]
  exact hδ_unif (hp t)

/-- If `x ∈ X` is strongly comparable with `y ∈ Y` and `y` is recurrent, then `x` is recurrent. -/
theorem IsStronglyRecurrenceComparable.isRecurrentPt [AddCommMonoid τ] [Preorder τ]
    {ϕ : Flow τ X} {ψ : Flow τ Y} {x : X} {y : Y}
    (hcomp : IsStronglyRecurrenceComparable ϕ ψ x y) (hy : ψ.IsRecurrentPt y) :
    ϕ.IsRecurrentPt x := by
  obtain ⟨h, hcont, hxy, hsemi⟩ := hcomp.exists_continuous_semiconj
  have hy_mem : y ∈ closure (ψ.orbit y) := subset_closure (ψ.mem_orbit_self y)
  have horb (s : τ) : (h ⟨ψ s y, subset_closure (ψ.mem_orbit y s)⟩).val = ϕ s x := by
    simpa only [hxy hy_mem] using hsemi s ⟨y, hy_mem⟩
  have : CompactSpace (closure (ψ.orbit y)) := isCompact_iff_compactSpace.mp hy.2
  have hcpt_img : IsCompact (range (Subtype.val ∘ h)) :=
    isCompact_range (continuous_subtypeVal.comp hcont)
  have himg : closure (ϕ.orbit x) ⊆ range (Subtype.val ∘ h) := by
    refine closure_minimal ?_ hcpt_img.isClosed
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨ψ t y, subset_closure (ψ.mem_orbit y t)⟩, horb t⟩
  refine ⟨fun ε hε ↦ ?_, hcpt_img.of_isClosed_subset isClosed_closure himg⟩
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous hcont
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine (hy.1 δ hδ).mono fun p hp ↦ ?_
  change dist (ϕ p x) x < ε
  calc
    dist (ϕ p x) x =
        dist (h ⟨ψ p y, subset_closure (ψ.mem_orbit y p)⟩).val (h ⟨y, hy_mem⟩).val := by
      rw [horb p, hxy hy_mem]
    _ < ε := hδ_unif hp

end ComparabilityTheorems

/-! ### Domain-authentic `[Nontrivial]` separation examples -/

section Examples

/-- Every point of the unit-speed circle rotation flow `Flow.unitAddCircleRotFlow` is almost
periodic (`Flow.IsAlmostPeriodicPt`). -/
theorem isAlmostPeriodicPt_unitAddCircleRotFlow (x : UnitAddCircle) :
    unitAddCircleRotFlow.IsAlmostPeriodicPt x := by
  intro ε hε
  refine (Set.isRelativelyDense_range_zsmul_real zero_lt_one).mono ?_
  rintro _ ⟨k, rfl⟩ t
  have hper : unitAddCircleRotFlow (t + k • (1 : ℝ)) x = unitAddCircleRotFlow t x := by
    rw [unitAddCircleRotFlow.map_add, zsmul_eq_mul, mul_one]
    have h1 : unitAddCircleRotFlow (k : ℝ) x = x := by
      have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨k, by simp⟩
      simp [unitAddCircleRotFlow_apply, hk0]
    rw [h1]
  change dist (unitAddCircleRotFlow (t + k • (1 : ℝ)) x) (unitAddCircleRotFlow t x) < ε
  rw [hper, dist_self]
  exact hε

/-- On `ℝ`, the exponential scaling flow `Flow.expScalingFlow` at `x = 1 ≠ 0` is not remotely
stationary (`Flow.IsRemotelyStationaryPt`). -/
theorem not_isRemotelyStationaryPt_expScalingFlow :
    ¬ expScalingFlow.IsRemotelyStationaryPt (1 : ℝ) := by
  intro hrs
  have h1 := (hrs 1 zero_lt_one).2
  have heq : (fun t : ℝ ↦ dist (expScalingFlow (t + 1) (1 : ℝ)) (expScalingFlow t (1 : ℝ))) =
      fun t : ℝ ↦ Real.exp t * (Real.exp 1 - 1) := by
    ext t
    simp only [expScalingFlow_apply, mul_one, Real.dist_eq, Real.exp_add]
    have hgt : Real.exp t < Real.exp t * Real.exp 1 :=
      lt_mul_of_one_lt_right (Real.exp_pos t) (Real.one_lt_exp_iff.mpr zero_lt_one)
    rw [abs_of_pos (sub_pos.mpr hgt)]
    ring
  rw [heq] at h1
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp t * (Real.exp 1 - 1)) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_mul_const (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  exact not_tendsto_nhds_of_tendsto_atTop hlim 0 h1

end Examples

end Flow
