module

public import PaperLib.Dynamics.Topological.MeasureExpansive.Basic
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Pseudo-Orbit Tracing in Measure and Topologically Stable Measures

This module develops closed-threshold two-sided pseudo-orbits and shadowing, the topological
pseudo-orbit tracing property (`PaperLib.Dynamics.HasPseudoOrbitTracing`), the pseudo-orbit tracing
property in measure (`PaperLib.Dynamics.HasMeasurePseudoOrbitTracing`), set-valued domain and
compact-valuedness (`PaperLib.Dynamics.setValuedDom`, `PaperLib.Dynamics.IsCompactValued`) paired
with Mathlib's `UpperHemicontinuous`, topologically stable measures
(`PaperLib.Dynamics.IsTopologicallyStableMeasure`), the Lee–Morales topological stability theorem
for expansive measures with POTP in measure on compact spaces, the POTP for dyadically weighted
bilateral shifts over bounded state spaces, and nontrivial positive and negative benchmark
witnesses.

## Main declarations

- `PaperLib.Dynamics.IsSeqThrough`, `PaperLib.Dynamics.IsClosedPseudoOrbit`,
  `PaperLib.Dynamics.IsClosedShadowedBy`, `PaperLib.Dynamics.IsClosedShadowed`,
  `PaperLib.Dynamics.HasPseudoOrbitTracing`, `PaperLib.Dynamics.HasMeasurePseudoOrbitTracing`:
  closed-threshold two-sided pseudo-orbits, sequences through a subset, closed-threshold shadowing,
  POTP, and POTP in measure.
- `PaperLib.Dynamics.hasPseudoOrbitTracing_iff_hasTwoSidedShadowing`,
  `PaperLib.Dynamics.HasPseudoOrbitTracing.hasTwoSidedShadowing`,
  `PaperLib.Dynamics.HasTwoSidedShadowing.hasPseudoOrbitTracing`,
  `PaperLib.Dynamics.hasMeasurePseudoOrbitTracing_iff_strict`,
  `PaperLib.Dynamics.HasPseudoOrbitTracing.hasMeasurePseudoOrbitTracing`,
  `PaperLib.Dynamics.HasMeasurePseudoOrbitTracing.of_absolutelyContinuous`: equivalence between
  closed and strict shadowing thresholds, inheritance of POTP in measure from topological POTP, and
  transfer under absolute continuity.
- `PaperLib.Dynamics.hasPseudoOrbitTracing_twoSidedShift_weighted`,
  `PaperLib.Dynamics.hasPseudoOrbitTracing_twoSidedShift_weighted_of_isBounded`,
  `PaperLib.Dynamics.hasPseudoOrbitTracing_twoSidedShift_weighted_of_compactSpace`: POTP for the
  bilateral full shift `Dynamics.twoSidedShift K` on `ℤ → K` equipped with
  `Dynamics.shiftWeightedPseudoMetricSpace K`.
- `PaperLib.Dynamics.setValuedDom`, `PaperLib.Dynamics.IsCompactValued`,
  `PaperLib.Dynamics.isCompact_setValuedDom_of_upperHemicontinuous`,
  `PaperLib.Dynamics.measurableSet_setValuedDom_of_upperHemicontinuous`: set-valued domain,
  compact fibers, and compactness/measurability of the domain of an `UpperHemicontinuous` map.
- `PaperLib.Dynamics.IsTopologicallyStableMeasure`,
  `PaperLib.Dynamics.isTopologicallyStableMeasure_iff_strict_close`,
  `PaperLib.Dynamics.IsTopologicallyStableMeasure.of_absolutelyContinuous`,
  `PaperLib.Dynamics.IsMeasureExpansiveWith.isTopologicallyStableMeasure_of_hasPseudoOrbitTracing`,
  `PaperLib.Dynamics.IsMeasureExpansive.isTopologicallyStableMeasure_of_hasPseudoOrbitTracing`,
  and the `hasMeasurePseudoOrbitTracing` Lee–Morales forms (in `PaperLib.Dynamics`:
  `IsMeasureExpansiveWith.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing`,
  `IsMeasureExpansive.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing`):
  topologically stable measures and the Lee–Morales stability theorem.
- `PaperLib.Dynamics.isTopologicallyStableMeasure_twoSidedShift_bool_uniform`,
  `PaperLib.Dynamics.not_isTopologicallyStableMeasure_refl_unitInterval_volume`: positive witness on
  the bilateral Bernoulli `(1/2, 1/2)` shift and negative witness for Lebesgue volume under the
  identity homeomorphism on `unitInterval`.

## References

- Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, Cambridge,
  1995, `doi:10.1017/cbo9780511809187`.
- Peter Walters, *On the pseudo orbit tracing property and its relationship to stability*, in *The
  Structure of Attractors in Dynamical Systems*, Lecture Notes in Mathematics **668**,
  Springer-Verlag, Berlin, 1978, pp. 231–244, `doi:10.1007/bfb0101795`.
- Keonhee Lee and Carlos Arnoldo Morales, *Topological stability and pseudo-orbit tracing property
  for expansive measures*, J. Differential Equations **262** (2017), no. 6, 3467–3487 (published
  online 2016), `doi:10.1016/j.jde.2016.04.029`.
* Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*, arXiv:2610.09482
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology MeasureTheory
open _root_.Dynamics
open scoped ENNReal

/-! ## Section 1: Closed-Threshold Pseudo-Orbits, POTP, and POTP in Measure -/

section PseudoOrbitDefs

/-- A bi-infinite sequence `x : ℤ → X` is *through* `B ⊆ X` if its time-zero entry `x 0` belongs
to `B`. -/
@[expose] def IsSeqThrough {X : Type*} (B : Set X) (x : ℤ → X) : Prop := x 0 ∈ B

/-- Definitional unfolding of `PaperLib.Dynamics.IsSeqThrough`. -/
lemma isSeqThrough_def {X : Type*} (B : Set X) (x : ℤ → X) : IsSeqThrough B x = (x 0 ∈ B) := rfl

@[simp, grind =]
lemma isSeqThrough_iff {X : Type*} {B : Set X} {x : ℤ → X} : IsSeqThrough B x ↔ x 0 ∈ B := Iff.rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-threshold two-sided `δ`-pseudo-orbit of a self-homeomorphism `f : X ≃ₜ X`: every
one-step error `dist (f (x n)) (x (n + 1))` is at most `δ`. -/
@[expose] def IsClosedPseudoOrbit (f : X ≃ₜ X) (δ : ℝ) (x : ℤ → X) : Prop :=
  ∀ n : ℤ, dist (f (x n)) (x (n + 1)) ≤ δ

/-- Definitional unfolding of `PaperLib.Dynamics.IsClosedPseudoOrbit`. -/
lemma isClosedPseudoOrbit_def (f : X ≃ₜ X) (δ : ℝ) (x : ℤ → X) :
    IsClosedPseudoOrbit f δ x = (∀ n : ℤ, dist (f (x n)) (x (n + 1)) ≤ δ) := rfl

@[grind =]
lemma isClosedPseudoOrbit_iff {f : X ≃ₜ X} {δ : ℝ} {x : ℤ → X} :
    IsClosedPseudoOrbit f δ x ↔ ∀ n : ℤ, dist (f (x n)) (x (n + 1)) ≤ δ := Iff.rfl

/-- Closed-threshold `ε`-shadowing of a bi-infinite sequence `x : ℤ → X` by a point `y : X` under
`f : X ≃ₜ X`: `dist ((f ^ n) y) (x n) ≤ ε` for every `n : ℤ`. -/
@[expose] def IsClosedShadowedBy (f : X ≃ₜ X) (ε : ℝ) (y : X) (x : ℤ → X) : Prop :=
  ∀ n : ℤ, dist ((f ^ n) y) (x n) ≤ ε

/-- Definitional unfolding of `PaperLib.Dynamics.IsClosedShadowedBy`. -/
lemma isClosedShadowedBy_def (f : X ≃ₜ X) (ε : ℝ) (y : X) (x : ℤ → X) :
    IsClosedShadowedBy f ε y x = (∀ n : ℤ, dist ((f ^ n) y) (x n) ≤ ε) := rfl

@[grind =]
lemma isClosedShadowedBy_iff {f : X ≃ₜ X} {ε : ℝ} {y : X} {x : ℤ → X} :
    IsClosedShadowedBy f ε y x ↔ ∀ n : ℤ, dist ((f ^ n) y) (x n) ≤ ε := Iff.rfl

/-- Existence of a point `y : X` that closed-threshold `ε`-shadows `x : ℤ → X` under `f`. -/
@[expose] def IsClosedShadowed (f : X ≃ₜ X) (ε : ℝ) (x : ℤ → X) : Prop :=
  ∃ y : X, IsClosedShadowedBy f ε y x

/-- Definitional unfolding of `PaperLib.Dynamics.IsClosedShadowed`. -/
lemma isClosedShadowed_def (f : X ≃ₜ X) (ε : ℝ) (x : ℤ → X) :
    IsClosedShadowed f ε x = (∃ y : X, IsClosedShadowedBy f ε y x) := rfl

@[grind =]
lemma isClosedShadowed_iff {f : X ≃ₜ X} {ε : ℝ} {x : ℤ → X} :
    IsClosedShadowed f ε x ↔ ∃ y : X, IsClosedShadowedBy f ε y x := Iff.rfl

/-- Two-sided pseudo-orbit tracing property (POTP) for `f : X ≃ₜ X`: for every `ε > 0`, there
exists `δ > 0` such that every closed-threshold `δ`-pseudo-orbit of `f` is closed-threshold
`ε`-shadowed by some point of `X`. -/
@[expose] def HasPseudoOrbitTracing (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsClosedPseudoOrbit f δ x → IsClosedShadowed f ε x

/-- Definitional unfolding of `PaperLib.Dynamics.HasPseudoOrbitTracing`. -/
lemma hasPseudoOrbitTracing_def (f : X ≃ₜ X) :
    HasPseudoOrbitTracing f =
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsClosedPseudoOrbit f δ x → IsClosedShadowed f ε x) := rfl

@[grind =]
lemma hasPseudoOrbitTracing_iff {f : X ≃ₜ X} :
    HasPseudoOrbitTracing f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → X, IsClosedPseudoOrbit f δ x → IsClosedShadowed f ε x := Iff.rfl

end PseudoMetric

section MeasurePseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pseudo-orbit tracing property in measure (POTP in measure) for `f : X ≃ₜ X` with respect to a
measure `μ`: for every `ε > 0`, there exist `δ > 0` and a measurable set `B` with
`μ (Set.univ \ B) = 0` such that every closed-threshold `δ`-pseudo-orbit through `B` is
closed-threshold `ε`-shadowed. -/
@[expose] def HasMeasurePseudoOrbitTracing (f : X ≃ₜ X) (μ : Measure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ μ (Set.univ \ B) = 0 ∧
    ∀ x : ℤ → X, IsSeqThrough B x → IsClosedPseudoOrbit f δ x → IsClosedShadowed f ε x

/-- Definitional unfolding of `PaperLib.Dynamics.HasMeasurePseudoOrbitTracing`. -/
lemma hasMeasurePseudoOrbitTracing_def (f : X ≃ₜ X) (μ : Measure X) :
    HasMeasurePseudoOrbitTracing f μ =
      (∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ μ (Set.univ \ B) = 0 ∧
        ∀ x : ℤ → X, IsSeqThrough B x → IsClosedPseudoOrbit f δ x → IsClosedShadowed f ε x) := rfl

@[grind =]
lemma hasMeasurePseudoOrbitTracing_iff {f : X ≃ₜ X} {μ : Measure X} :
    HasMeasurePseudoOrbitTracing f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ μ (Set.univ \ B) = 0 ∧
        ∀ x : ℤ → X, IsSeqThrough B x → IsClosedPseudoOrbit f δ x → IsClosedShadowed f ε x :=
  Iff.rfl

end MeasurePseudoMetric

end PseudoOrbitDefs

/-! ## Section 2: Threshold Equivalences, Measure Inheritance, and Weighted Shift POTP -/

section ThresholdAndShift

/-- Closed-threshold `HasPseudoOrbitTracing` is equivalent to strict-threshold
`HasTwoSidedShadowing` on any pseudometric space. -/
theorem hasPseudoOrbitTracing_iff_hasTwoSidedShadowing {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} : HasPseudoOrbitTracing f ↔ HasTwoSidedShadowing f := by
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hshad⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
    obtain ⟨y, hy⟩ := hshad ξ fun n ↦ (hξ.2 n).le
    exact ⟨y, hε, fun n ↦ (hy n).trans_lt (half_lt_self hε)⟩
  · obtain ⟨δ₀, hδ₀, hshad⟩ := hf ε hε
    refine ⟨δ₀ / 2, half_pos hδ₀, fun x hx ↦ ?_⟩
    obtain ⟨y, -, hy⟩ := hshad x ⟨hδ₀, fun n ↦ (hx n).trans_lt (half_lt_self hδ₀)⟩
    exact ⟨y, fun n ↦ (hy n).le⟩

/-- Closed-threshold POTP implies strict-threshold two-sided shadowing. -/
theorem HasPseudoOrbitTracing.hasTwoSidedShadowing {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hf : HasPseudoOrbitTracing f) : HasTwoSidedShadowing f :=
  hasPseudoOrbitTracing_iff_hasTwoSidedShadowing.mp hf

/-- Strict-threshold two-sided shadowing implies closed-threshold POTP. -/
theorem HasTwoSidedShadowing.hasPseudoOrbitTracing {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hf : HasTwoSidedShadowing f) : HasPseudoOrbitTracing f :=
  hasPseudoOrbitTracing_iff_hasTwoSidedShadowing.mpr hf

/-- Equivalence of `Dynamics.HasMeasurePseudoOrbitTracing` with the strict-threshold measure
shadowing condition. -/
theorem hasMeasurePseudoOrbitTracing_iff_strict {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {f : X ≃ₜ X} {μ : Measure X} :
    HasMeasurePseudoOrbitTracing f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ B : Set X, MeasurableSet B ∧ μ (Set.univ \ B) = 0 ∧
        ∀ x : ℤ → X, IsSeqThrough B x → IsTwoSidedPseudoOrbit f δ x →
          ∃ y : X, TwoSidedShadows f ε y x := by
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, B, hB_meas, hB_null, hshad⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, B, hB_meas, hB_null, fun x hxB hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hshad x hxB fun n ↦ (hx.2 n).le
    exact ⟨y, hε, fun n ↦ (hy n).trans_lt (half_lt_self hε)⟩
  · obtain ⟨δ₀, hδ₀, B, hB_meas, hB_null, hshad⟩ := hf ε hε
    refine ⟨δ₀ / 2, half_pos hδ₀, B, hB_meas, hB_null, fun x hxB hx ↦ ?_⟩
    obtain ⟨y, -, hy⟩ := hshad x hxB ⟨hδ₀, fun n ↦ (hx n).trans_lt (half_lt_self hδ₀)⟩
    exact ⟨y, fun n ↦ (hy n).le⟩

/-- Every self-homeomorphism satisfying topological POTP satisfies POTP in measure with respect to
every measure `μ` on `X` (witnessed by `B = Set.univ`). -/
theorem HasPseudoOrbitTracing.hasMeasurePseudoOrbitTracing {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {f : X ≃ₜ X} (hf : HasPseudoOrbitTracing f) (μ : Measure X) :
    HasMeasurePseudoOrbitTracing f μ := fun ε hε ↦ by
  obtain ⟨δ, hδ, hshad⟩ := hf ε hε
  exact ⟨δ, hδ, Set.univ, MeasurableSet.univ, by simp, fun x _ hx ↦ hshad x hx⟩

/-- POTP in measure transfers to any absolutely continuous measure `ν ≪ μ`. -/
theorem HasMeasurePseudoOrbitTracing.of_absolutelyContinuous {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {f : X ≃ₜ X} {μ ν : Measure X}
    (hf : HasMeasurePseudoOrbitTracing f μ) (hνμ : ν ≪ μ) :
    HasMeasurePseudoOrbitTracing f ν := fun ε hε ↦ by
  obtain ⟨δ, hδ, B, hB_meas, hB_null, hshad⟩ := hf ε hε
  exact ⟨δ, hδ, B, hB_meas, hνμ hB_null, hshad⟩

private lemma exists_nat_diam_tail_lt_weighted (K : Type*) [PseudoMetricSpace K] {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) < ε := by
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmul : Tendsto (fun N : ℕ ↦ (Metric.diam (Set.univ : Set K) * 2) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeom.const_mul (Metric.diam (Set.univ : Set K) * 2)
  have htend : Tendsto (fun N : ℕ ↦ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N))
      atTop (𝓝 0) := hmul.congr fun N ↦ by rw [one_div, inv_pow]; ring
  exact ((tendsto_order.mp htend).2 ε hε).exists

section Bounded

variable (K : Type*) [PseudoMetricSpace K] [BoundedSpace K]

attribute [local instance] shiftWeightedPseudoMetricSpace

private lemma dist_coord_step_le_of_isClosedPseudoOrbit {δ : ℝ} {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (k i : ℤ) :
    dist (ξ k (i + 1)) (ξ (k + 1) i) ≤ δ * (2 : ℝ) ^ i.natAbs := by
  have hdiv : dist (twoSidedShift K (ξ k) i) (ξ (k + 1) i) / (2 : ℝ) ^ i.natAbs ≤ δ :=
    (div_two_pow_le_shiftWeightedDist (twoSidedShift K (ξ k)) (ξ (k + 1)) i).trans (hξ k)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i.natAbs := by positivity
  have hmul := mul_le_mul_of_nonneg_right hdiv hpos.le
  rwa [div_mul_cancel₀ _ hpos.ne', twoSidedShift_apply] at hmul

private lemma dist_coord_telescope_nonneg {δ : ℝ} {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (m : ℕ) (k : ℤ) :
    dist (ξ (k + (m : ℤ)) 0) (ξ k (m : ℤ)) ≤ δ * ((2 : ℝ) ^ m - 1) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h1 : dist (ξ ((k + 1) + (m : ℤ)) 0) (ξ (k + 1) (m : ℤ)) ≤ δ * ((2 : ℝ) ^ m - 1) :=
      ih (k + 1)
    have h2 : dist (ξ k ((m : ℤ) + 1)) (ξ (k + 1) (m : ℤ)) ≤ δ * (2 : ℝ) ^ m := by
      simpa only [Int.natAbs_natCast] using dist_coord_step_le_of_isClosedPseudoOrbit K hξ k (m : ℤ)
    rw [show k + ((m + 1 : ℕ) : ℤ) = (k + 1) + (m : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]
    calc dist (ξ ((k + 1) + (m : ℤ)) 0) (ξ k ((m : ℤ) + 1))
        ≤ dist (ξ ((k + 1) + (m : ℤ)) 0) (ξ (k + 1) (m : ℤ)) +
            dist (ξ (k + 1) (m : ℤ)) (ξ k ((m : ℤ) + 1)) := dist_triangle _ _ _
      _ ≤ δ * ((2 : ℝ) ^ m - 1) + δ * (2 : ℝ) ^ m := by
          rw [dist_comm (ξ (k + 1) (m : ℤ))]
          exact add_le_add h1 h2
      _ = δ * ((2 : ℝ) ^ (m + 1) - 1) := by rw [pow_succ]; ring

private lemma dist_coord_telescope_neg {δ : ℝ} {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (m : ℕ) (k : ℤ) :
    dist (ξ (k - (m : ℤ)) 0) (ξ k (-(m : ℤ))) ≤ 2 * δ * ((2 : ℝ) ^ m - 1) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h1 : dist (ξ ((k - 1) - (m : ℤ)) 0) (ξ (k - 1) (-(m : ℤ))) ≤
        2 * δ * ((2 : ℝ) ^ m - 1) := ih (k - 1)
    have h2 : dist (ξ (k - 1) (-(m : ℤ))) (ξ k (-((m + 1 : ℕ) : ℤ))) ≤ 2 * δ * (2 : ℝ) ^ m := by
      have hstep := dist_coord_step_le_of_isClosedPseudoOrbit K hξ (k - 1) (-((m + 1 : ℕ) : ℤ))
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega, show k - 1 + 1 = k by omega,
        show (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 by omega, pow_succ] at hstep
      linarith
    rw [show k - ((m + 1 : ℕ) : ℤ) = (k - 1) - (m : ℤ) by omega]
    calc dist (ξ ((k - 1) - (m : ℤ)) 0) (ξ k (-((m + 1 : ℕ) : ℤ)))
        ≤ dist (ξ ((k - 1) - (m : ℤ)) 0) (ξ (k - 1) (-(m : ℤ))) +
            dist (ξ (k - 1) (-(m : ℤ))) (ξ k (-((m + 1 : ℕ) : ℤ))) := dist_triangle _ _ _
      _ ≤ 2 * δ * ((2 : ℝ) ^ m - 1) + 2 * δ * (2 : ℝ) ^ m := add_le_add h1 h2
      _ = 2 * δ * ((2 : ℝ) ^ (m + 1) - 1) := by rw [pow_succ]; ring

private lemma dist_coord_div_two_pow_le {δ : ℝ} (hδ : 0 ≤ δ) {ξ : ℤ → ℤ → K}
    (hξ : IsClosedPseudoOrbit (twoSidedShift K) δ ξ) (k i : ℤ) :
    dist (ξ (i + k) 0) (ξ k i) / (2 : ℝ) ^ i.natAbs ≤ 2 * δ := by
  set m : ℕ := i.natAbs
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpos]
  rcases Int.natAbs_eq i with hi | hi
  · rw [show i = (m : ℤ) from hi, add_comm (m : ℤ) k]
    have h := dist_coord_telescope_nonneg K hξ m k
    have hd : 0 ≤ δ * (2 : ℝ) ^ m := mul_nonneg hδ hpos.le
    linarith
  · rw [show i = -(m : ℤ) from hi, show -(m : ℤ) + k = k - (m : ℤ) by omega]
    have h := dist_coord_telescope_neg K hξ m k
    linarith

/-- Over any bounded pseudometric space `K`, the bilateral full shift `Dynamics.twoSidedShift K`
on `ℤ → K` equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the pseudo-orbit
tracing property (`Dynamics.HasPseudoOrbitTracing`). -/
theorem hasPseudoOrbitTracing_twoSidedShift_weighted :
    HasPseudoOrbitTracing (twoSidedShift K) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_diam_tail_lt_weighted K (half_pos hε)
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hI_pos : (0 : ℝ) < (I.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  let δ : ℝ := ε / (4 * (I.card : ℝ))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ⟨fun k ↦ ξ k 0, fun k ↦ ?_⟩⟩
  have hsum_le :
      (∑ i ∈ I, dist (((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) i) (ξ k i) / (2 : ℝ) ^ i.natAbs) ≤
        ε / 2 := by
    calc ∑ i ∈ I, dist (((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) i) (ξ k i) / (2 : ℝ) ^ i.natAbs
        = ∑ i ∈ I, dist (ξ (i + k) 0) (ξ k i) / (2 : ℝ) ^ i.natAbs := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [twoSidedShift_zpow_apply]
      _ ≤ ∑ _i ∈ I, (2 * δ) := Finset.sum_le_sum fun i _ ↦
          dist_coord_div_two_pow_le K hδ_pos.le hξ k i
      _ = (I.card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ε / 2 := by dsimp only [δ]; field_simp [hI_pos.ne']; ring
  have hsplit := shiftWeightedDist_le_sum_Icc_add_tail
    ((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) (ξ k) N
  change shiftWeightedDist ((twoSidedShift K ^ k) (fun m ↦ ξ m 0)) (ξ k) ≤ ε
  linarith

end Bounded

/-- Over any pseudometric space `K` with `Bornology.IsBounded (Set.univ : Set K)`, equipping
`ℤ → K` with `Dynamics.shiftWeightedPseudoMetricSpace K`, the bilateral full shift
`Dynamics.twoSidedShift K` satisfies `Dynamics.HasPseudoOrbitTracing`. -/
theorem hasPseudoOrbitTracing_twoSidedShift_weighted_of_isBounded {K : Type*}
    [PseudoMetricSpace K] (hB : Bornology.IsBounded (Set.univ : Set K)) :
    @HasPseudoOrbitTracing (ℤ → K)
      (@shiftWeightedPseudoMetricSpace K _ (Bornology.isBounded_univ.mp hB)) (twoSidedShift K) :=
  @hasPseudoOrbitTracing_twoSidedShift_weighted K _ (Bornology.isBounded_univ.mp hB)

/-- Convenience specialization of `Dynamics.hasPseudoOrbitTracing_twoSidedShift_weighted` to a
compact pseudometric alphabet `K` (such as `unitInterval` for the Hilbert cube `ℤ → unitInterval`).
-/
theorem hasPseudoOrbitTracing_twoSidedShift_weighted_of_compactSpace (K : Type*)
    [PseudoMetricSpace K] [CompactSpace K] :
    @HasPseudoOrbitTracing (ℤ → K) (shiftWeightedPseudoMetricSpace K) (twoSidedShift K) :=
  hasPseudoOrbitTracing_twoSidedShift_weighted K

end ThresholdAndShift

/-! ## Section 3: Set-Valued Semicontinuity and Lee–Morales Topological Stability Theorem -/

section SetValuedSemicontinuity

/-- Nonempty-fiber domain `{x : X | (H x).Nonempty}` of a set-valued correspondence
`H : X → Set X`. -/
@[expose] def setValuedDom {X : Type*} (H : X → Set X) : Set X := {x : X | (H x).Nonempty}

/-- Definitional unfolding of `PaperLib.Dynamics.setValuedDom`. -/
lemma setValuedDom_def {X : Type*} (H : X → Set X) : setValuedDom H = {x : X | (H x).Nonempty} :=
  rfl

@[simp, grind =]
lemma mem_setValuedDom_iff {X : Type*} {H : X → Set X} {x : X} :
    x ∈ setValuedDom H ↔ (H x).Nonempty := Iff.rfl

/-- Characterization of `PaperLib.Dynamics.setValuedDom H` as `{x : X | H x ≠ ∅}`. -/
theorem setValuedDom_eq_setOf_ne_empty {X : Type*} (H : X → Set X) :
    setValuedDom H = {x : X | H x ≠ ∅} := by
  ext x; simp

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A set-valued correspondence `H : X → Set X` is *compact-valued* if `H x` is compact for every
`x : X` (allowing empty fibers outside `PaperLib.Dynamics.setValuedDom H`). -/
@[expose] def IsCompactValued (H : X → Set X) : Prop := ∀ x : X, IsCompact (H x)

/-- Definitional unfolding of `PaperLib.Dynamics.IsCompactValued`. -/
lemma isCompactValued_def (H : X → Set X) : IsCompactValued H = (∀ x : X, IsCompact (H x)) := rfl

@[grind =]
lemma isCompactValued_iff {H : X → Set X} : IsCompactValued H ↔ ∀ x : X, IsCompact (H x) := Iff.rfl

/-- On a compact space `X`, if `H : X → Set X` is upper hemicontinuous on `X`, then
`PaperLib.Dynamics.setValuedDom H` is compact. -/
theorem isCompact_setValuedDom_of_upperHemicontinuous [CompactSpace X] {H : X → Set X}
    (hH : UpperHemicontinuous H) : IsCompact (setValuedDom H) :=
  hH.isClosed_domain.isCompact

/-- On a topological space equipped with an opens-measurable σ-algebra, if `H : X → Set X` is
upper hemicontinuous on `X`, then `PaperLib.Dynamics.setValuedDom H` is measurable. -/
theorem measurableSet_setValuedDom_of_upperHemicontinuous [MeasurableSpace X]
    [OpensMeasurableSpace X] {H : X → Set X}
    (hH : UpperHemicontinuous H) : MeasurableSet (setValuedDom H) :=
  hH.isClosed_domain.measurableSet

end Topological

end SetValuedSemicontinuity

section LeeMoralesStability

section StabilityDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Topologically stable measure (Lee–Morales, 2017): a measure `μ` on `X` is topologically stable
with respect to a self-homeomorphism `f : X ≃ₜ X` if for every `ε > 0` there exists `δ > 0` such
that for every self-homeomorphism `g : X ≃ₜ X` satisfying `∀ x, dist (f x) (g x) ≤ δ`, there exists
an upper hemicontinuous compact-valued correspondence `H : X → Set X` with measurable domain
`setValuedDom H` of full `μ`-measure (`μ (Set.univ \ setValuedDom H) = 0`), `μ`-null fibers
`μ (H x) = 0`, `ε`-closeness `H x ⊆ {y | dist x y ≤ ε}`, and equivariance `⇑f '' H x = H (g x)`. -/
@[expose] def IsTopologicallyStableMeasure (f : X ≃ₜ X) (μ : Measure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X, (∀ x : X, dist (f x) (g x) ≤ δ) →
    ∃ H : X → Set X, UpperHemicontinuous H ∧ IsCompactValued H ∧
      MeasurableSet (setValuedDom H) ∧ μ (Set.univ \ setValuedDom H) = 0 ∧
      (∀ x : X, μ (H x) = 0) ∧ (∀ x : X, H x ⊆ {y : X | dist x y ≤ ε}) ∧
      (∀ x : X, ⇑f '' H x = H (g x))

/-- Definitional unfolding of `PaperLib.Dynamics.IsTopologicallyStableMeasure`. -/
lemma isTopologicallyStableMeasure_def (f : X ≃ₜ X) (μ : Measure X) :
    IsTopologicallyStableMeasure f μ =
      (∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X, (∀ x : X, dist (f x) (g x) ≤ δ) →
        ∃ H : X → Set X, UpperHemicontinuous H ∧ IsCompactValued H ∧
          MeasurableSet (setValuedDom H) ∧ μ (Set.univ \ setValuedDom H) = 0 ∧
          (∀ x : X, μ (H x) = 0) ∧ (∀ x : X, H x ⊆ {y : X | dist x y ≤ ε}) ∧
          (∀ x : X, ⇑f '' H x = H (g x))) := rfl

@[grind =]
lemma isTopologicallyStableMeasure_iff {f : X ≃ₜ X} {μ : Measure X} :
    IsTopologicallyStableMeasure f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X, (∀ x : X, dist (f x) (g x) ≤ δ) →
        ∃ H : X → Set X, UpperHemicontinuous H ∧ IsCompactValued H ∧
          MeasurableSet (setValuedDom H) ∧ μ (Set.univ \ setValuedDom H) = 0 ∧
          (∀ x : X, μ (H x) = 0) ∧ (∀ x : X, H x ⊆ {y : X | dist x y ≤ ε}) ∧
          (∀ x : X, ⇑f '' H x = H (g x)) := Iff.rfl

/-- Equivalence of `PaperLib.Dynamics.IsTopologicallyStableMeasure` with the formulation using
strict uniform closeness `∀ x : X, dist (f x) (g x) < δ`. -/
theorem isTopologicallyStableMeasure_iff_strict_close {f : X ≃ₜ X} {μ : Measure X} :
    IsTopologicallyStableMeasure f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : X ≃ₜ X, (∀ x : X, dist (f x) (g x) < δ) →
        ∃ H : X → Set X, UpperHemicontinuous H ∧ IsCompactValued H ∧
          MeasurableSet (setValuedDom H) ∧ μ (Set.univ \ setValuedDom H) = 0 ∧
          (∀ x : X, μ (H x) = 0) ∧ (∀ x : X, H x ⊆ {y : X | dist x y ≤ ε}) ∧
          (∀ x : X, ⇑f '' H x = H (g x)) := by
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := hf ε hε
    exact ⟨δ, hδ, fun g hg ↦ hstab g fun x ↦ (hg x).le⟩
  · obtain ⟨δ₀, hδ₀, hstab⟩ := hf ε hε
    exact ⟨δ₀ / 2, half_pos hδ₀, fun g hg ↦ hstab g fun x ↦ (hg x).trans_lt (half_lt_self hδ₀)⟩

/-- Topological stability of a measure transfers to any absolutely continuous measure `ν ≪ μ`. -/
theorem IsTopologicallyStableMeasure.of_absolutelyContinuous {f : X ≃ₜ X} {μ ν : Measure X}
    (h : IsTopologicallyStableMeasure f μ) (hνμ : ν ≪ μ) :
    IsTopologicallyStableMeasure f ν := fun ε hε ↦ by
  obtain ⟨δ, hδ, hstab⟩ := h ε hε
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨H, husc, hcomp, hmeas, hdom, hfib, hball, hequiv⟩ := hstab g hg
  exact ⟨H, husc, hcomp, hmeas, hνμ hdom, fun x ↦ hνμ (hfib x), hball, hequiv⟩

end StabilityDefs

section LeeMoralesProof

private def shadowingCorrespondence {X : Type*} [PseudoMetricSpace X] (f g : X ≃ₜ X) (ε₀ : ℝ)
    (x : X) : Set X := {y : X | ∀ n : ℤ, dist ((f ^ n) y) ((g ^ n) x) ≤ ε₀}

private lemma isClosed_shadowingCorrespondence {X : Type*} [PseudoMetricSpace X] (f g : X ≃ₜ X)
    (ε₀ : ℝ) (x : X) : IsClosed (shadowingCorrespondence f g ε₀ x) := by
  rw [shadowingCorrespondence, Set.ofPred_forall]
  exact isClosed_iInter fun n ↦
    isClosed_le ((f ^ n).continuous.dist continuous_const) continuous_const

private lemma isCompactValued_shadowingCorrespondence {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] (f g : X ≃ₜ X) (ε₀ : ℝ) :
    IsCompactValued (shadowingCorrespondence f g ε₀) :=
  fun x ↦ (isClosed_shadowingCorrespondence f g ε₀ x).isCompact

private lemma upperHemicontinuous_shadowingCorrespondence {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] (f g : X ≃ₜ X) (ε₀ : ℝ) :
    UpperHemicontinuous (shadowingCorrespondence f g ε₀) := by
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hsub
  let K : ℕ → Set X := fun N ↦
    (⋂ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      {y : X | dist ((f ^ i) y) ((g ^ i) x) ≤ ε₀ + 1 / (N + 1 : ℝ)}) ∩ Uᶜ
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    (isClosed_biInter fun i _ ↦
      isClosed_le ((f ^ i).continuous.dist continuous_const)
        continuous_const).inter hU.isClosed_compl
  have hK_anti : Antitone K := fun M N hMN y hy ↦ by
    refine ⟨Set.mem_iInter₂.mpr fun i hi ↦ ?_, hy.2⟩
    have hiN : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc] at hi ⊢; omega
    have h1 : 1 / (N + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMN 1)
    exact (Set.mem_iInter₂.mp hy.1 i hiN).trans (add_le_add_right h1 ε₀)
  have h_inter_empty : (⋂ N : ℕ, K N) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      (Set.mem_iInter.mp hy 0).2 (hsub fun i ↦ ?_)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
    let N : ℕ := max M i.natAbs
    have hiN : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      have hle : i.natAbs ≤ N := le_max_right M i.natAbs
      omega
    have h1 : 1 / (N + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left M i.natAbs) 1)
    exact (Set.mem_iInter₂.mp (Set.mem_iInter.mp hy N).1 i hiN).trans
      (add_le_add_right (h1.trans hM.le) ε₀)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed K hK_closed
    (by rw [h_inter_empty]; exact disjoint_bot_right)
  let N : ℕ := t.sup id
  have hKN_empty : K N = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
    Set.disjoint_left.mp ht (Set.mem_univ y)
      (Set.mem_iInter₂.mpr fun m hm ↦ hK_anti (Finset.le_sup (f := id) hm) hy)
  let V : Set X := ⋂ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    {x' : X | dist ((g ^ i) x) ((g ^ i) x') < 1 / (N + 1 : ℝ)}
  refine ⟨V, ?_, isOpen_biInter_finset fun i _ ↦
    isOpen_lt (continuous_const.dist (g ^ i).continuous) continuous_const, ?_⟩
  · intro x' hx' y hy
    by_contra hyU
    have hyK : y ∈ K N := by
      refine ⟨Set.mem_iInter₂.mpr fun i hi ↦ ?_, hyU⟩
      have hx'i : dist ((g ^ i) x) ((g ^ i) x') < 1 / (N + 1 : ℝ) :=
        Set.mem_iInter₂.mp hx' i hi
      change dist ((f ^ i) y) ((g ^ i) x) ≤ ε₀ + 1 / (N + 1 : ℝ)
      linarith [dist_triangle ((f ^ i) y) ((g ^ i) x') ((g ^ i) x),
        dist_comm ((g ^ i) x) ((g ^ i) x'), hy i]
    rw [hKN_empty] at hyK
    exact hyK
  · refine Set.mem_iInter₂.mpr fun i _ ↦ ?_
    change dist ((g ^ i) x) ((g ^ i) x) < 1 / (N + 1 : ℝ)
    rw [dist_self]; positivity

private lemma image_shadowingCorrespondence {X : Type*} [PseudoMetricSpace X] (f g : X ≃ₜ X)
    (ε₀ : ℝ) (x : X) :
    ⇑f '' shadowingCorrespondence f g ε₀ x = shadowingCorrespondence f g ε₀ (g x) := by
  have hzpow_apply : ∀ (h : X ≃ₜ X) (m : ℤ) (w : X), (h ^ m) (h w) = (h ^ (m + 1)) w :=
    fun h m w ↦ by rw [homeomorph_zpow_add_apply, zpow_one]
  ext z
  simp only [Set.mem_image, shadowingCorrespondence, Set.mem_ofPred_eq]
  refine ⟨?_, fun hz ↦ ⟨f.symm z, fun n ↦ ?_, f.apply_symm_apply z⟩⟩
  · rintro ⟨y, hy, rfl⟩ m
    rw [hzpow_apply f m y, hzpow_apply g m x]
    exact hy (m + 1)
  · have hm := hz (n - 1)
    rwa [hzpow_apply g (n - 1) x, sub_add_cancel, ← f.apply_symm_apply z,
      hzpow_apply f (n - 1) (f.symm z), sub_add_cancel] at hm

/-- **Lee–Morales Topological Stability Theorem (`IsMeasureExpansiveWith` form)**: on a compact
pseudometric space equipped with an opens-measurable σ-algebra, if `f : X ≃ₜ X` is `e`-expansive
with respect to `μ` and satisfies `HasMeasurePseudoOrbitTracing f μ`, then `μ` is topologically
stable with respect to `f`. -/
theorem IsMeasureExpansiveWith.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {e : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (hexp : IsMeasureExpansiveWith e f μ) (hpotp : HasMeasurePseudoOrbitTracing f μ) :
    IsTopologicallyStableMeasure f μ := by
  intro ε hε
  let ε₀ : ℝ := min ε (e / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hexp.pos)
  obtain ⟨δ, hδ_pos, B, _, hB_null, hB_shad⟩ := hpotp ε₀ hε₀_pos
  refine ⟨δ, hδ_pos, fun g hg ↦ ?_⟩
  let H : X → Set X := shadowingCorrespondence f g ε₀
  have husc : UpperHemicontinuous H :=
    upperHemicontinuous_shadowingCorrespondence f g ε₀
  refine ⟨H, husc, isCompactValued_shadowingCorrespondence f g ε₀,
    measurableSet_setValuedDom_of_upperHemicontinuous husc, ?_, ?_, ?_,
    image_shadowingCorrespondence f g ε₀⟩
  · have hB_sub : B ⊆ setValuedDom H := fun x hxB ↦ by
      have hpo : IsClosedPseudoOrbit f δ (fun n ↦ (g ^ n) x) := fun n ↦ by
        dsimp only
        rw [add_comm n 1, homeomorph_zpow_add_apply, zpow_one]
        exact hg ((g ^ n) x)
      have hthr : IsSeqThrough B (fun n ↦ (g ^ n) x) := by
        simpa only [IsSeqThrough, zpow_zero, Homeomorph.one_apply] using hxB
      exact hB_shad (fun n ↦ (g ^ n) x) hthr hpo
    exact measure_mono_null (Set.sdiff_subset_sdiff_right hB_sub) hB_null
  · intro x
    rcases (H x).eq_empty_or_nonempty with hempty | ⟨y₀, hy₀⟩
    · rw [hempty, measure_empty]
    · have hsub : H x ⊆ twoSidedBowenClosedBall f e y₀ := fun y hy n ↦ by
        have h2ε₀ : 2 * ε₀ ≤ e := by linarith [min_le_right ε (e / 2)]
        linarith [dist_triangle ((f ^ n) y₀) ((g ^ n) x) ((f ^ n) y),
          dist_comm ((f ^ n) y) ((g ^ n) x), hy₀ n, hy n]
      exact measure_mono_null hsub (hexp.measure_twoSidedBowenClosedBall_eq_zero y₀)
  · intro x y hy
    have hy0 := hy 0
    simp only [zpow_zero, Homeomorph.one_apply] at hy0
    rw [Set.mem_ofPred_eq, dist_comm]
    exact hy0.trans (min_le_left ε (e / 2))

/-- **Lee–Morales Topological Stability Theorem**: on a compact pseudometric space equipped with an
opens-measurable σ-algebra, every expansive measure `μ` for `f : X ≃ₜ X` that satisfies
`HasMeasurePseudoOrbitTracing f μ` is topologically stable with respect to `f`. -/
theorem IsMeasureExpansive.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X ≃ₜ X} {μ : Measure X}
    (hexp : IsMeasureExpansive f μ) (hpotp : HasMeasurePseudoOrbitTracing f μ) :
    IsTopologicallyStableMeasure f μ :=
  let ⟨_, he⟩ := hexp; he.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing hpotp

/-- Specialization of the Lee–Morales theorem when `f` has topological `HasPseudoOrbitTracing` and
`μ` is `e`-expansive for `f`. -/
theorem IsMeasureExpansiveWith.isTopologicallyStableMeasure_of_hasPseudoOrbitTracing
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {e : ℝ} {f : X ≃ₜ X} {μ : Measure X}
    (hexp : IsMeasureExpansiveWith e f μ) (hpotp : HasPseudoOrbitTracing f) :
    IsTopologicallyStableMeasure f μ :=
  hexp.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing
    (hpotp.hasMeasurePseudoOrbitTracing μ)

/-- Specialization of the Lee–Morales theorem when `f` has topological `HasPseudoOrbitTracing` and
`μ` is expansive for `f`. -/
theorem IsMeasureExpansive.isTopologicallyStableMeasure_of_hasPseudoOrbitTracing
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X ≃ₜ X} {μ : Measure X}
    (hexp : IsMeasureExpansive f μ) (hpotp : HasPseudoOrbitTracing f) :
    IsTopologicallyStableMeasure f μ :=
  hexp.isTopologicallyStableMeasure_of_hasMeasurePseudoOrbitTracing
    (hpotp.hasMeasurePseudoOrbitTracing μ)

end LeeMoralesProof

end LeeMoralesStability

/-! ## Section 4: Positive and Negative Benchmark Witnesses -/

section PositiveShiftWitness

attribute [local instance] twoSidedShiftMetricSpace

private lemma nullSingletonClass_infinitePi_uniformOn_bool :
    NullSingletonClass
      (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)) := by
  let ν : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have hν_sing : ∀ b : Bool, ν {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
      ENNReal.div_eq_inv_mul, mul_one]
    norm_num
  refine ⟨fun x ↦ nonpos_iff_eq_zero.mp ?_⟩
  have hle : ∀ N : ℕ, (Measure.infinitePi fun _ : ℤ ↦ ν) {x} ≤ ((2 : ℝ≥0∞)⁻¹) ^ N := fun N ↦ by
    let S : Finset ℤ := (Finset.range N).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩
    have hsub : ({x} : Set (ℤ → Bool)) ⊆ (S : Set ℤ).pi fun i ↦ {x i} := by
      intro y hy i _; rw [Set.mem_singleton_iff.mp hy]; exact Set.mem_singleton _
    have hcyl : (Measure.infinitePi fun _ : ℤ ↦ ν) ((S : Set ℤ).pi fun i ↦ {x i}) =
        ((2 : ℝ≥0∞)⁻¹) ^ N := by
      rw [Measure.infinitePi_pi _ (fun i _ ↦ MeasurableSet.singleton (x i))]
      calc ∏ i ∈ S, ν {x i}
          = ∏ _i ∈ S, (2 : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun i _ ↦ hν_sing (x i)
        _ = ((2 : ℝ≥0∞)⁻¹) ^ S.card := Finset.prod_const _
        _ = ((2 : ℝ≥0∞)⁻¹) ^ N := by rw [Finset.card_map, Finset.card_range]
    exact (measure_mono hsub).trans_eq hcyl
  have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  exact ge_of_tendsto htend (Eventually.of_forall hle)

/-- **Positive witness**: on `ℤ → Bool` equipped with `Dynamics.twoSidedShiftMetricSpace Bool`, the
two-sided Bernoulli `(1/2, 1/2)` product measure
`Measure.infinitePi (fun _ : ℤ ↦ ProbabilityTheory.uniformOn Set.univ)` is topologically stable for
`Dynamics.twoSidedShift Bool`. -/
theorem isTopologicallyStableMeasure_twoSidedShift_bool_uniform :
    IsTopologicallyStableMeasure (twoSidedShift Bool)
      (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)) := by
  have hnull : NullSingletonClass
      (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    nullSingletonClass_infinitePi_uniformOn_bool
  have hexp : IsMeasureExpansive (twoSidedShift Bool)
      (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    PaperLib.Dynamics.IsTwoSidedExpansive.isMeasureExpansive
      (isTwoSidedExpansive_twoSidedShift Bool)
  have hpotp : HasPseudoOrbitTracing (twoSidedShift Bool) :=
    PaperLib.Dynamics.HasTwoSidedShadowing.hasPseudoOrbitTracing
      (hasTwoSidedShadowing_twoSidedShift Bool)
  exact hexp.isTopologicallyStableMeasure_of_hasPseudoOrbitTracing hpotp

end PositiveShiftWitness

section NegativeUnitIntervalWitness

private noncomputable def shearHomeomorph {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    unitInterval ≃ₜ unitInterval := by
  let φReal : ℝ → ℝ := fun t ↦ t + c * t * (1 - t)
  have hφ_mem : ∀ t : unitInterval, φReal t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    have ht0 : 0 ≤ (t : ℝ) := _root_.unitInterval.nonneg t
    have ht1 : (t : ℝ) ≤ 1 := _root_.unitInterval.le_one t
    refine ⟨add_nonneg ht0 (mul_nonneg (mul_nonneg hc0.le ht0) (sub_nonneg.mpr ht1)), ?_⟩
    have : 1 - φReal t = (1 - (t : ℝ)) * (1 - c * (t : ℝ)) := by dsimp only [φReal]; ring
    have hct : c * (t : ℝ) ≤ 1 := by nlinarith
    have hnonneg : 0 ≤ (1 - (t : ℝ)) * (1 - c * (t : ℝ)) := mul_nonneg (by linarith) (by linarith)
    linarith
  let φ : unitInterval → unitInterval := fun t ↦ ⟨φReal t, hφ_mem t⟩
  have hφ_cont : Continuous φ := Continuous.subtype_mk (by dsimp only [φReal]; fun_prop) hφ_mem
  have hφ_strictMono : StrictMono φ := fun s t hst ↦ by
    have hst' : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr hst
    have hs1 : (s : ℝ) ≤ 1 := _root_.unitInterval.le_one s
    have ht1 : (t : ℝ) ≤ 1 := _root_.unitInterval.le_one t
    change φReal s < φReal t
    have : φReal t - φReal s =
        ((t : ℝ) - (s : ℝ)) * (1 + c * (1 - ((s : ℝ) + (t : ℝ)))) := by
      dsimp only [φReal]; ring
    have hpos : 0 < ((t : ℝ) - (s : ℝ)) * (1 + c * (1 - ((s : ℝ) + (t : ℝ)))) :=
      mul_pos (sub_pos.mpr hst') (by nlinarith)
    linarith
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hcontR : Continuous φReal := by dsimp only [φReal]; fun_prop
    have hy_mem : (y : ℝ) ∈ Set.Icc (φReal 0) (φReal 1) := by
      have h0 : φReal 0 = 0 := by dsimp only [φReal]; ring
      have h1 : φReal 1 = 1 := by dsimp only [φReal]; ring
      exact h0.symm ▸ h1.symm ▸ y.property
    obtain ⟨x, hxIcc, hxy⟩ := intermediate_value_Icc zero_le_one hcontR.continuousOn hy_mem
    exact ⟨⟨x, hxIcc⟩, Subtype.ext hxy⟩
  exact hφ_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ ⟨hφ_strictMono.injective, hφ_surj⟩)

private lemma shearHomeomorph_coe {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (t : unitInterval) :
    ((shearHomeomorph hc0 hc1 t : unitInterval) : ℝ) = (t : ℝ) + c * (t : ℝ) * (1 - (t : ℝ)) :=
  rfl

private lemma exists_iterate_shearHomeomorph_gt_three_fourths {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1 / 2) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    ∃ n : ℕ, 3 / 4 < (((⇑(shearHomeomorph hc0 hc1))^[n] x : unitInterval) : ℝ) := by
  let g := shearHomeomorph hc0 hc1
  have hmono_iter : ∀ n : ℕ, (x : ℝ) ≤ (((⇑g)^[n] x : unitInterval) : ℝ) := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', shearHomeomorph_coe]
      have ht0 : 0 ≤ (((⇑g)^[n] x : unitInterval) : ℝ) := _root_.unitInterval.nonneg _
      have ht1 : (((⇑g)^[n] x : unitInterval) : ℝ) ≤ 1 := _root_.unitInterval.le_one _
      have hnn := mul_nonneg (mul_nonneg hc0.le ht0) (sub_nonneg.mpr ht1)
      linarith
  by_contra! hall
  let η : ℝ := c * (x : ℝ) * (1 / 4)
  have hη_pos : 0 < η := by positivity
  have hlin_growth : ∀ n : ℕ,
      (x : ℝ) + (n : ℝ) * η ≤ (((⇑g)^[n] x : unitInterval) : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', shearHomeomorph_coe, Nat.cast_add, Nat.cast_one]
      set tn : ℝ := (((⇑g)^[n] x : unitInterval) : ℝ)
      have hxt : (x : ℝ) ≤ tn := hmono_iter n
      have htn_hi : tn ≤ 3 / 4 := hall n
      have hstep : η ≤ c * tn * (1 - tn) := by
        dsimp only [η]
        have h1 : c * (x : ℝ) ≤ c * tn := mul_le_mul_of_nonneg_left hxt hc0.le
        exact mul_le_mul h1 (by linarith) (by norm_num)
          (mul_nonneg hc0.le (_root_.unitInterval.nonneg _))
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
  have hn_gt : 1 < (n : ℝ) * η := (div_lt_iff₀ hη_pos).mp hn
  have hle1 : (((⇑g)^[n] x : unitInterval) : ℝ) ≤ 1 := _root_.unitInterval.le_one _
  linarith [hlin_growth n]

/-- **Negative witness**: Lebesgue measure `MeasureTheory.volume` on `unitInterval` is not
topologically stable for the identity homeomorphism `Homeomorph.refl unitInterval`. -/
theorem not_isTopologicallyStableMeasure_refl_unitInterval_volume :
    ¬ IsTopologicallyStableMeasure (Homeomorph.refl unitInterval) MeasureTheory.volume := by
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab (1 / 4) (by norm_num)
  let c : ℝ := min δ (1 / 2)
  have hc0 : 0 < c := lt_min hδ_pos (by norm_num)
  have hc1 : c ≤ 1 / 2 := min_le_right δ (1 / 2)
  have hcδ : c ≤ δ := min_le_left δ (1 / 2)
  let g : unitInterval ≃ₜ unitInterval := shearHomeomorph hc0 hc1
  have hg_close : ∀ x : unitInterval, dist (Homeomorph.refl unitInterval x) (g x) ≤ δ := fun x ↦ by
    have hx0 : 0 ≤ (x : ℝ) := _root_.unitInterval.nonneg x
    have hx1 : (x : ℝ) ≤ 1 := _root_.unitInterval.le_one x
    change dist x (g x) ≤ δ
    rw [Subtype.dist_eq, shearHomeomorph_coe, Real.dist_eq,
      show (x : ℝ) - ((x : ℝ) + c * (x : ℝ) * (1 - (x : ℝ))) = -(c * (x : ℝ) * (1 - (x : ℝ)))
        by ring, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hc0.le hx0) (by linarith))]
    have hprod : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨H, -, -, -, hdom_null, -, hball, hequiv⟩ := hδ g hg_close
  have hH_inv : ∀ (n : ℕ) (x : unitInterval), H ((⇑g)^[n] x) = H x := fun n x ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep : H (g ((⇑g)^[n] x)) = H ((⇑g)^[n] x) := by simpa using (hequiv ((⇑g)^[n] x)).symm
      exact hstep.trans ih
  let q : unitInterval := ⟨1 / 4, by norm_num⟩
  have hsub : Set.Ioo (0 : unitInterval) q ⊆ Set.univ \ setValuedDom H := by
    intro x hx
    refine ⟨Set.mem_univ x, fun ⟨y, hy⟩ ↦ ?_⟩
    have hx_pos : 0 < (x : ℝ) := Subtype.coe_lt_coe.mpr hx.1
    have hx_lt : (x : ℝ) < 1 / 4 := Subtype.coe_lt_coe.mpr hx.2
    obtain ⟨n, hn⟩ := exists_iterate_shearHomeomorph_gt_three_fourths hc0 hc1 hx_pos
    have hy1 : dist x y ≤ 1 / 4 := hball x hy
    have hy2 : dist ((⇑g)^[n] x) y ≤ 1 / 4 := hball ((⇑g)^[n] x) ((hH_inv n x).symm ▸ hy)
    rw [Subtype.dist_eq, Real.dist_eq] at hy1 hy2
    linarith [(abs_le.mp hy1).1, (abs_le.mp hy2).2]
  have hpos : 0 < MeasureTheory.volume (Set.Ioo (0 : unitInterval) q) := by
    rw [_root_.unitInterval.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num [q])
  exact hpos.ne' (measure_mono_null hsub hdom_null)

end NegativeUnitIntervalWitness

end PaperLib.Dynamics
