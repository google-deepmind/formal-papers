module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Instances.Int

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Uniformly Perfect Metric Spaces

This module formalizes pointwise, thresholded, large-scale, and global uniform perfectness on
pseudometric spaces (`Metric.IsUniformlyPerfectAtFrom`, `Metric.IsUniformlyPerfectAt`,
`Metric.IsUniformlyPerfectAtLargeScales`, `Metric.IsUniformlyPerfect`).

The pointwise and global formulations are discussed by Björn--Björn (2023), Section 2;
see also Heinonen (2001), Chapter 11, for the classical global condition. The thresholded and
large-scale formulations are given in Björn et al. (2026), Section 2.2. Their complete metric
spaces have positive diameter and the threshold is nonnegative. The local predicates instead
use a fixed dilation constant on arbitrary pseudometric spaces, allow negative thresholds, and
include the vacuous pointwise and global cases on one-point spaces.

It establishes the full definitional and monotonicity API, isometric-equivalence invariance, the
equivalent outer-ball non-surjectivity formulation replacing $B(x, r) \ne X$ by
$B(x, \kappa r) \ne X$, threshold rescaling between any two positive minimum scales with an explicit
constant bound, uniform perfectness of connected pseudometric spaces with every constant
$\kappa > 1$, geometric annulus shell extraction (single shells, unbounded outward geometric
sequences, inward geometric sequences converging to the basepoint in nontrivial metric spaces, and
finite geometric chains connecting two radii), and concrete positive and negative witnesses on
$\mathbb{R}$, $\mathbb{Z}$, and $[0, 1] \subseteq \mathbb{R}$.

## Main declarations

* `Metric.IsUniformlyPerfectAtFrom`, `Metric.isUniformlyPerfectAtFrom_def`,
  `Metric.isUniformlyPerfectAtFrom_iff`, `Metric.IsUniformlyPerfectAtFrom.one_lt`,
  `Metric.IsUniformlyPerfectAtFrom.pos`, `Metric.IsUniformlyPerfectAtFrom.nonempty_sdiff`,
  `Metric.IsUniformlyPerfectAtFrom.mono_kappa`, `Metric.IsUniformlyPerfectAtFrom.mono_scale`:
  uniform perfectness at a point $x$ for radii $r \ge m_0$ with constant $\kappa > 1$.
* `Metric.IsUniformlyPerfectAt`, `Metric.isUniformlyPerfectAt_def`,
  `Metric.isUniformlyPerfectAt_iff`, `Metric.isUniformlyPerfectAtFrom_zero_iff`,
  `Metric.isUniformlyPerfectAtFrom_of_nonpos_iff`, `Metric.IsUniformlyPerfectAt.one_lt`,
  `Metric.IsUniformlyPerfectAt.pos`, `Metric.IsUniformlyPerfectAt.nonempty_sdiff`,
  `Metric.IsUniformlyPerfectAt.mono_kappa`, `Metric.IsUniformlyPerfectAt.isUniformlyPerfectAtFrom`,
  `Metric.IsUniformlyPerfectAt.isUniformlyPerfectAtLargeScales`:
  pointwise uniform perfectness at all positive scales.
* `Metric.IsUniformlyPerfectAtLargeScales`, `Metric.isUniformlyPerfectAtLargeScales_def`,
  `Metric.isUniformlyPerfectAtLargeScales_iff`, `Metric.isUniformlyPerfectAtLargeScales_iff_from`,
  `Metric.IsUniformlyPerfectAtLargeScales.not_isBounded_univ`,
  `Metric.IsUniformlyPerfectAtLargeScales.isUniformlyPerfectAtFrom`,
  `Metric.IsUniformlyPerfectAtLargeScales.one_lt`, `Metric.IsUniformlyPerfectAtLargeScales.pos`,
  `Metric.IsUniformlyPerfectAtLargeScales.nonempty_sdiff`,
  `Metric.IsUniformlyPerfectAtLargeScales.mono_kappa`,
  `Metric.not_isUniformlyPerfectAtLargeScales_of_isBounded`:
  uniform perfectness at large scales (unboundedness and uniform perfectness for radii $r \ge 1$).
* `Metric.IsUniformlyPerfect`, `Metric.isUniformlyPerfect_def`, `Metric.isUniformlyPerfect_iff`,
  `Metric.isUniformlyPerfect_iff_forall_at`, `Metric.IsUniformlyPerfect.one_lt`,
  `Metric.IsUniformlyPerfect.pos`, `Metric.IsUniformlyPerfect.isUniformlyPerfectAt`,
  `Metric.IsUniformlyPerfect.mono_kappa`:
  global uniform perfectness with a uniform constant $\kappa > 1$.
* `IsometryEquiv.isUniformlyPerfectAtFrom_iff`, `IsometryEquiv.isUniformlyPerfectAt_iff`,
  `IsometryEquiv.isUniformlyPerfectAtLargeScales_iff`,
  `Metric.isUniformlyPerfect_iff_of_isometryEquiv`:
  invariance of all four uniform perfectness predicates under isometric equivalences.
* `Metric.isUniformlyPerfectAtFrom_iff_ball_mul_ne_univ`,
  `Metric.isUniformlyPerfectAt_iff_ball_mul_ne_univ`,
  `Metric.IsUniformlyPerfectAtFrom.of_scale_pos`,
  `Metric.exists_isUniformlyPerfectAtFrom_iff_pos`,
  `Metric.isUniformlyPerfectAtLargeScales_iff_scale_pos`,
  `Metric.isUniformlyPerfectAt_of_isPreconnected`,
  `Metric.isUniformlyPerfect_of_connectedSpace`:
  outer-ball equivalence, positive-scale rescaling, and connectedness criterion.
* `Metric.IsUniformlyPerfectAtFrom.exists_dist_mem_Ico`,
  `Metric.IsUniformlyPerfectAtFrom.exists_seq_ge`,
  `Metric.IsUniformlyPerfectAt.exists_seq_lt`,
  `Metric.IsUniformlyPerfectAt.exists_seq_tendsto_zero`,
  `Metric.IsUniformlyPerfectAtFrom.exists_chain_between`:
  geometric shell extraction, inward and outward sequences, and finite radial chains.
* `Metric.isUniformlyPerfect_real`, `Metric.isUniformlyPerfectAtLargeScales_real`,
  `Metric.not_isUniformlyPerfectAt_int`, `Metric.not_isUniformlyPerfect_int`,
  `Metric.isUniformlyPerfectAtLargeScales_int`,
  `Metric.not_isUniformlyPerfectAtLargeScales_Icc_zero_one`:
  nontrivial positive and negative witnesses on $\mathbb{R}$, $\mathbb{Z}$, and $[0, 1]$.

## References

* Juha Heinonen, *Lectures on Analysis on Metric Spaces*, Springer (2001), Chapter 11,
  DOI: 10.1007/978-1-4613-0131-8.
* Anders Björn and Jana Björn, *Sharp Besov capacity estimates for annuli in metric spaces with
  doubling measures*, Mathematische Zeitschrift 305 (2023), article 41, Section 2,
  DOI: 10.1007/s00209-023-03360-0.
* Anders Björn, Jana Björn, Riikka Korte, Sari Rogovin, and Timo Takala, *Preserving Besov
  (fractional Sobolev) energies under sphericalization and flattening*, Journal für die reine
  und angewandte Mathematik 833 (2026), 285–315, Section 2.2, DOI: 10.1515/crelle-2026-0015.
* Claudio A. DiMarco, *Zygmund graphs are thin for doubling measures*, arXiv:2306.12852 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped Topology

namespace Metric

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A pseudometric space `X` is *uniformly perfect at `x` for radii `r ≥ m₀` with constant `κ`* if
`1 < κ` and every open ball `ball x r ≠ univ` with `0 < r` and `m₀ ≤ r` satisfies
`(ball x (κ * r) \ ball x r).Nonempty`.
This is the thresholded condition in Björn et al. (2026), Section 2.2, at a fixed `κ`,
extended from complete metric spaces of positive diameter to arbitrary pseudometric spaces.
Negative thresholds are also allowed here and give the same condition as threshold zero. -/
def IsUniformlyPerfectAtFrom (x : X) (m₀ κ : ℝ) : Prop :=
  1 < κ ∧ ∀ r : ℝ, 0 < r → m₀ ≤ r → ball x r ≠ univ → (ball x (κ * r) \ ball x r).Nonempty

/-- Explicit equational unfolding of `Metric.IsUniformlyPerfectAtFrom`. -/
lemma isUniformlyPerfectAtFrom_def (x : X) (m₀ κ : ℝ) :
    IsUniformlyPerfectAtFrom x m₀ κ =
      (1 < κ ∧ ∀ r : ℝ, 0 < r → m₀ ≤ r → ball x r ≠ univ →
        (ball x (κ * r) \ ball x r).Nonempty) :=
  rfl

/-- Characterization of `Metric.IsUniformlyPerfectAtFrom x m₀ κ` by nonempty open annuli above
scale `m₀`. -/
@[simp, grind =]
lemma isUniformlyPerfectAtFrom_iff {x : X} {m₀ κ : ℝ} :
    IsUniformlyPerfectAtFrom x m₀ κ ↔
      1 < κ ∧ ∀ r : ℝ, 0 < r → m₀ ≤ r → ball x r ≠ univ →
        (ball x (κ * r) \ ball x r).Nonempty :=
  Iff.rfl

/-- A pseudometric space `X` is *uniformly perfect at `x` with constant `κ`* if it is uniformly
perfect at `x` for all positive radii `r > 0` (equivalently `r ≥ 0`).
This is the fixed-constant version of the pointwise formulation in Björn--Björn (2023),
Section 2, which assumes metric spaces with at least two points. The local predicate also
allows one-point spaces, where the annular condition is vacuous. -/
def IsUniformlyPerfectAt (x : X) (κ : ℝ) : Prop :=
  IsUniformlyPerfectAtFrom x 0 κ

/-- Explicit equational unfolding of `Metric.IsUniformlyPerfectAt`. -/
lemma isUniformlyPerfectAt_def (x : X) (κ : ℝ) :
    IsUniformlyPerfectAt x κ = IsUniformlyPerfectAtFrom x 0 κ :=
  rfl

/-- Characterization of `Metric.IsUniformlyPerfectAt x κ` by nonempty open annuli at all positive
scales. -/
@[simp, grind =]
lemma isUniformlyPerfectAt_iff {x : X} {κ : ℝ} :
    IsUniformlyPerfectAt x κ ↔
      1 < κ ∧ ∀ r : ℝ, 0 < r → ball x r ≠ univ → (ball x (κ * r) \ ball x r).Nonempty := by
  refine and_congr_right fun _ ↦ ⟨fun h r hr hne ↦ h r hr hr.le hne, fun h r hr _ hne ↦ h r hr hne⟩

/-- Uniform perfectness from radius `0` is equivalent to pointwise uniform perfectness. -/
lemma isUniformlyPerfectAtFrom_zero_iff {x : X} {κ : ℝ} :
    IsUniformlyPerfectAtFrom x 0 κ ↔ IsUniformlyPerfectAt x κ :=
  Iff.rfl

/-- For any nonpositive threshold `m₀ ≤ 0`, uniform perfectness from radius `m₀` is equivalent to
pointwise uniform perfectness. -/
lemma isUniformlyPerfectAtFrom_of_nonpos_iff {x : X} {m₀ κ : ℝ} (hm₀ : m₀ ≤ 0) :
    IsUniformlyPerfectAtFrom x m₀ κ ↔ IsUniformlyPerfectAt x κ := by
  rw [isUniformlyPerfectAtFrom_iff, isUniformlyPerfectAt_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h r hr hne ↦ h r hr (hm₀.trans hr.le) hne, fun h r hr _ hne ↦ h r hr hne⟩

/-- A pseudometric space `X` is *uniformly perfect at large scales at `x` with constant `κ`* if `X`
is unbounded and uniformly perfect at `x` for radii `r ≥ 1` with constant `κ`.
This is the large-scale condition of Björn et al. (2026), Section 2.2, on a pseudometric
space rather than their complete metric space of positive diameter. -/
def IsUniformlyPerfectAtLargeScales (x : X) (κ : ℝ) : Prop :=
  ¬ IsBounded (univ : Set X) ∧ IsUniformlyPerfectAtFrom x 1 κ

/-- Explicit equational unfolding of `Metric.IsUniformlyPerfectAtLargeScales`. -/
lemma isUniformlyPerfectAtLargeScales_def (x : X) (κ : ℝ) :
    IsUniformlyPerfectAtLargeScales x κ =
      (¬ IsBounded (univ : Set X) ∧ IsUniformlyPerfectAtFrom x 1 κ) :=
  rfl

/-- Structural characterization of `Metric.IsUniformlyPerfectAtLargeScales` in terms of
`Metric.IsUniformlyPerfectAtFrom`. -/
lemma isUniformlyPerfectAtLargeScales_iff_from {x : X} {κ : ℝ} :
    IsUniformlyPerfectAtLargeScales x κ ↔
      ¬ IsBounded (univ : Set X) ∧ IsUniformlyPerfectAtFrom x 1 κ :=
  Iff.rfl

/-- Characterization of `Metric.IsUniformlyPerfectAtLargeScales x κ` by unboundedness and nonempty
open annuli for all radii `r ≥ 1`. -/
@[simp, grind =]
lemma isUniformlyPerfectAtLargeScales_iff {x : X} {κ : ℝ} :
    IsUniformlyPerfectAtLargeScales x κ ↔
      ¬ IsBounded (univ : Set X) ∧ 1 < κ ∧
        ∀ r : ℝ, 1 ≤ r → (ball x (κ * r) \ ball x r).Nonempty := by
  rw [isUniformlyPerfectAtLargeScales_iff_from, isUniformlyPerfectAtFrom_iff]
  refine and_congr_right fun hub ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h r hr
    refine h r (zero_lt_one.trans_le hr) hr ?_
    intro huniv
    exact hub (huniv ▸ isBounded_ball)
  · intro h r _ hr _
    exact h r hr

end Definitions

section GlobalDefinitions

/-- A pseudometric space `X` is *uniformly perfect with constant `κ`* if `1 < κ` and `X` is
uniformly perfect at every point `x : X` with the same constant `κ`.
This is the fixed-constant form of the classical global condition (Heinonen, Chapter 11;
Björn--Björn, 2023, Section 2). On empty and one-point spaces the local condition reduces
to `1 < κ`. -/
def IsUniformlyPerfect (κ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  1 < κ ∧ ∀ x : X, IsUniformlyPerfectAt x κ

/-- Explicit equational unfolding of `Metric.IsUniformlyPerfect`. -/
lemma isUniformlyPerfect_def (κ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsUniformlyPerfect κ X = (1 < κ ∧ ∀ x : X, IsUniformlyPerfectAt x κ) :=
  rfl

/-- Structural characterization of `Metric.IsUniformlyPerfect` in terms of
`Metric.IsUniformlyPerfectAt`. -/
lemma isUniformlyPerfect_iff_forall_at {κ : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyPerfect κ X ↔ 1 < κ ∧ ∀ x : X, IsUniformlyPerfectAt x κ :=
  Iff.rfl

/-- Characterization of `Metric.IsUniformlyPerfect κ X` by nonempty open annuli at every center and
positive scale. -/
@[simp, grind =]
lemma isUniformlyPerfect_iff {κ : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyPerfect κ X ↔
      1 < κ ∧ ∀ (x : X) (r : ℝ), 0 < r → ball x r ≠ univ →
        (ball x (κ * r) \ ball x r).Nonempty := by
  rw [isUniformlyPerfect_iff_forall_at]
  refine and_congr_right fun hκ ↦ ?_
  constructor
  · intro h x r hr hne
    exact ((isUniformlyPerfectAt_iff.1 (h x)).2 r hr hne)
  · intro h x
    exact isUniformlyPerfectAt_iff.2 ⟨hκ, fun r hr hne ↦ h x r hr hne⟩

end GlobalDefinitions

section BasicAPI

variable {X : Type*} [PseudoMetricSpace X]

/-- Constant bound `1 < κ` extracted from `Metric.IsUniformlyPerfectAtFrom`. -/
lemma IsUniformlyPerfectAtFrom.one_lt {x : X} {m₀ κ : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) : 1 < κ :=
  h.1

/-- Positivity `0 < κ` extracted from `Metric.IsUniformlyPerfectAtFrom`. -/
lemma IsUniformlyPerfectAtFrom.pos {x : X} {m₀ κ : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) : 0 < κ :=
  zero_lt_one.trans h.one_lt

/-- Nonempty open-annulus extraction from `Metric.IsUniformlyPerfectAtFrom`. -/
lemma IsUniformlyPerfectAtFrom.nonempty_sdiff {x : X} {m₀ κ r : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) (hr : 0 < r) (hm₀ : m₀ ≤ r) (hne : ball x r ≠ univ) :
    (ball x (κ * r) \ ball x r).Nonempty :=
  h.2 r hr hm₀ hne

/-- Monotonicity of `Metric.IsUniformlyPerfectAtFrom` in the dilation constant `κ`. -/
lemma IsUniformlyPerfectAtFrom.mono_kappa {x : X} {m₀ κ κ' : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) (hκ : κ ≤ κ') :
    IsUniformlyPerfectAtFrom x m₀ κ' := by
  refine ⟨h.one_lt.trans_le hκ, fun r hr hm₀ hne ↦ ?_⟩
  rcases h.nonempty_sdiff hr hm₀ hne with ⟨z, hz1, hz2⟩
  exact ⟨z, ball_subset_ball (mul_le_mul_of_nonneg_right hκ hr.le) hz1, hz2⟩

/-- Monotonicity of `Metric.IsUniformlyPerfectAtFrom` in the lower radius threshold `m₀`. -/
lemma IsUniformlyPerfectAtFrom.mono_scale {x : X} {m₀ m₀' κ : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) (hm : m₀ ≤ m₀') :
    IsUniformlyPerfectAtFrom x m₀' κ :=
  ⟨h.one_lt, fun _ hr hm' hne ↦ h.nonempty_sdiff hr (hm.trans hm') hne⟩

/-- Constant bound `1 < κ` extracted from `Metric.IsUniformlyPerfectAt`. -/
lemma IsUniformlyPerfectAt.one_lt {x : X} {κ : ℝ} (h : IsUniformlyPerfectAt x κ) : 1 < κ :=
  h.1

/-- Positivity `0 < κ` extracted from `Metric.IsUniformlyPerfectAt`. -/
lemma IsUniformlyPerfectAt.pos {x : X} {κ : ℝ} (h : IsUniformlyPerfectAt x κ) : 0 < κ :=
  zero_lt_one.trans h.one_lt

/-- Nonempty open-annulus extraction from `Metric.IsUniformlyPerfectAt`. -/
lemma IsUniformlyPerfectAt.nonempty_sdiff {x : X} {κ r : ℝ}
    (h : IsUniformlyPerfectAt x κ) (hr : 0 < r) (hne : ball x r ≠ univ) :
    (ball x (κ * r) \ ball x r).Nonempty :=
  (isUniformlyPerfectAt_iff.1 h).2 r hr hne

/-- Pointwise uniform perfectness implies uniform perfectness above any nonnegative threshold
`m₀ ≥ 0`. -/
lemma IsUniformlyPerfectAt.isUniformlyPerfectAtFrom {x : X} {κ : ℝ}
    (h : IsUniformlyPerfectAt x κ) {m₀ : ℝ} (hm₀ : 0 ≤ m₀) :
    IsUniformlyPerfectAtFrom x m₀ κ :=
  IsUniformlyPerfectAtFrom.mono_scale h hm₀

/-- Monotonicity of `Metric.IsUniformlyPerfectAt` in the dilation constant `κ`. -/
lemma IsUniformlyPerfectAt.mono_kappa {x : X} {κ κ' : ℝ}
    (h : IsUniformlyPerfectAt x κ) (hκ : κ ≤ κ') :
    IsUniformlyPerfectAt x κ' :=
  IsUniformlyPerfectAtFrom.mono_kappa h hκ

/-- An unbounded pseudometric space that is uniformly perfect at `x` is uniformly perfect at large
scales at `x` with the same constant. -/
lemma IsUniformlyPerfectAt.isUniformlyPerfectAtLargeScales {x : X} {κ : ℝ}
    (h : IsUniformlyPerfectAt x κ) (hub : ¬ IsBounded (univ : Set X)) :
    IsUniformlyPerfectAtLargeScales x κ :=
  ⟨hub, h.isUniformlyPerfectAtFrom zero_le_one⟩

/-- Unboundedness of `X` extracted from `Metric.IsUniformlyPerfectAtLargeScales`. -/
lemma IsUniformlyPerfectAtLargeScales.not_isBounded_univ {x : X} {κ : ℝ}
    (h : IsUniformlyPerfectAtLargeScales x κ) : ¬ IsBounded (univ : Set X) :=
  h.1

/-- Threshold-`1` uniform perfectness extracted from `Metric.IsUniformlyPerfectAtLargeScales`. -/
lemma IsUniformlyPerfectAtLargeScales.isUniformlyPerfectAtFrom {x : X} {κ : ℝ}
    (h : IsUniformlyPerfectAtLargeScales x κ) : IsUniformlyPerfectAtFrom x 1 κ :=
  h.2

/-- Constant bound `1 < κ` extracted from `Metric.IsUniformlyPerfectAtLargeScales`. -/
lemma IsUniformlyPerfectAtLargeScales.one_lt {x : X} {κ : ℝ}
    (h : IsUniformlyPerfectAtLargeScales x κ) : 1 < κ :=
  h.2.one_lt

/-- Positivity `0 < κ` extracted from `Metric.IsUniformlyPerfectAtLargeScales`. -/
lemma IsUniformlyPerfectAtLargeScales.pos {x : X} {κ : ℝ}
    (h : IsUniformlyPerfectAtLargeScales x κ) : 0 < κ :=
  h.2.pos

/-- Nonempty open-annulus extraction for `r ≥ 1` from `Metric.IsUniformlyPerfectAtLargeScales`. -/
lemma IsUniformlyPerfectAtLargeScales.nonempty_sdiff {x : X} {κ r : ℝ}
    (h : IsUniformlyPerfectAtLargeScales x κ) (hr : 1 ≤ r) :
    (ball x (κ * r) \ ball x r).Nonempty :=
  (isUniformlyPerfectAtLargeScales_iff.1 h).2.2 r hr

/-- Monotonicity of `Metric.IsUniformlyPerfectAtLargeScales` in the dilation constant `κ`. -/
lemma IsUniformlyPerfectAtLargeScales.mono_kappa {x : X} {κ κ' : ℝ}
    (h : IsUniformlyPerfectAtLargeScales x κ) (hκ : κ ≤ κ') :
    IsUniformlyPerfectAtLargeScales x κ' :=
  ⟨h.not_isBounded_univ, h.isUniformlyPerfectAtFrom.mono_kappa hκ⟩

/-- No bounded pseudometric space is uniformly perfect at large scales at any point. -/
lemma not_isUniformlyPerfectAtLargeScales_of_isBounded (hb : IsBounded (univ : Set X))
    (x : X) (κ : ℝ) : ¬ IsUniformlyPerfectAtLargeScales x κ :=
  fun h ↦ h.not_isBounded_univ hb

/-- Constant bound `1 < κ` extracted from `Metric.IsUniformlyPerfect`. -/
lemma IsUniformlyPerfect.one_lt {κ : ℝ} (h : IsUniformlyPerfect κ X) : 1 < κ :=
  h.1

/-- Positivity `0 < κ` extracted from `Metric.IsUniformlyPerfect`. -/
lemma IsUniformlyPerfect.pos {κ : ℝ} (h : IsUniformlyPerfect κ X) : 0 < κ :=
  zero_lt_one.trans h.one_lt

/-- Pointwise specialization of `Metric.IsUniformlyPerfect` at any `x : X`. -/
lemma IsUniformlyPerfect.isUniformlyPerfectAt {κ : ℝ} (h : IsUniformlyPerfect κ X) (x : X) :
    IsUniformlyPerfectAt x κ :=
  h.2 x

/-- Monotonicity of `Metric.IsUniformlyPerfect` in the dilation constant `κ`. -/
lemma IsUniformlyPerfect.mono_kappa {κ κ' : ℝ} (h : IsUniformlyPerfect κ X) (hκ : κ ≤ κ') :
    IsUniformlyPerfect κ' X :=
  ⟨h.one_lt.trans_le hκ, fun x ↦ (h.isUniformlyPerfectAt x).mono_kappa hκ⟩

end BasicAPI

section IsometricInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma isUniformlyPerfectAtFrom_of_isometryEquiv (e : X ≃ᵢ Y) {x : X} {m₀ κ : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) :
    IsUniformlyPerfectAtFrom (e x) m₀ κ := by
  refine ⟨h.one_lt, fun r hr hm₀ hne ↦ ?_⟩
  have hne' : ball x r ≠ univ := by
    intro hx
    apply hne
    ext y
    refine ⟨fun _ ↦ mem_univ y, fun _ ↦ ?_⟩
    have hmem : e.symm y ∈ ball x r := hx.symm ▸ mem_univ (e.symm y)
    have hdist : dist y (e x) = dist (e.symm y) x := by
      calc
        dist y (e x) = dist (e (e.symm y)) (e x) := by rw [e.apply_symm_apply]
        _ = dist (e.symm y) x := e.isometry.dist_eq _ _
    exact mem_ball.2 (hdist.trans_lt (mem_ball.1 hmem))
  rcases h.nonempty_sdiff hr hm₀ hne' with ⟨z, hz1, hz2⟩
  refine ⟨e z, ?_, ?_⟩
  · simpa [mem_ball, e.isometry.dist_eq] using hz1
  · simpa [mem_ball, e.isometry.dist_eq] using hz2

/-- Isometric equivalences preserve `Metric.IsUniformlyPerfectAtFrom`. -/
theorem _root_.IsometryEquiv.isUniformlyPerfectAtFrom_iff (e : X ≃ᵢ Y) (x : X) (m₀ κ : ℝ) :
    IsUniformlyPerfectAtFrom (e x) m₀ κ ↔ IsUniformlyPerfectAtFrom x m₀ κ := by
  refine ⟨fun h ↦ ?_, isUniformlyPerfectAtFrom_of_isometryEquiv e⟩
  simpa using isUniformlyPerfectAtFrom_of_isometryEquiv e.symm h

/-- Isometric equivalences preserve `Metric.IsUniformlyPerfectAt`. -/
theorem _root_.IsometryEquiv.isUniformlyPerfectAt_iff (e : X ≃ᵢ Y) (x : X) (κ : ℝ) :
    IsUniformlyPerfectAt (e x) κ ↔ IsUniformlyPerfectAt x κ :=
  e.isUniformlyPerfectAtFrom_iff x 0 κ

/-- Isometric equivalences preserve `Metric.IsUniformlyPerfectAtLargeScales`. -/
theorem _root_.IsometryEquiv.isUniformlyPerfectAtLargeScales_iff (e : X ≃ᵢ Y) (x : X) (κ : ℝ) :
    IsUniformlyPerfectAtLargeScales (e x) κ ↔ IsUniformlyPerfectAtLargeScales x κ := by
  rw [isUniformlyPerfectAtLargeScales_iff_from, isUniformlyPerfectAtLargeScales_iff_from,
    e.isUniformlyPerfectAtFrom_iff]
  refine and_congr_left fun _ ↦ not_congr ?_
  rw [Metric.isBounded_iff_subset_closedBall (e x), Metric.isBounded_iff_subset_closedBall x]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun z _ ↦ ?_⟩
    have hmem : dist (e z) (e x) ≤ C := mem_closedBall.1 (hC (mem_univ (e z)))
    exact mem_closedBall.2 (by rwa [e.isometry.dist_eq] at hmem)
  · rintro ⟨C, hC⟩
    refine ⟨C, fun y _ ↦ ?_⟩
    have hmem : dist (e.symm y) x ≤ C := mem_closedBall.1 (hC (mem_univ (e.symm y)))
    have hdist : dist y (e x) = dist (e.symm y) x := by
      calc
        dist y (e x) = dist (e (e.symm y)) (e x) := by rw [e.apply_symm_apply]
        _ = dist (e.symm y) x := e.isometry.dist_eq _ _
    exact mem_closedBall.2 (hdist.trans_le hmem)

/-- Isometric equivalences preserve global `Metric.IsUniformlyPerfect`. -/
theorem isUniformlyPerfect_iff_of_isometryEquiv (e : X ≃ᵢ Y) (κ : ℝ) :
    IsUniformlyPerfect κ X ↔ IsUniformlyPerfect κ Y := by
  rw [isUniformlyPerfect_iff_forall_at, isUniformlyPerfect_iff_forall_at]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h y
    have hx := (e.isUniformlyPerfectAt_iff (e.symm y) κ).2 (h (e.symm y))
    simpa using hx
  · intro h x
    exact (e.isUniformlyPerfectAt_iff x κ).1 (h (e x))

end IsometricInvariance

section EquivalencesAndConnected

variable {X : Type*} [PseudoMetricSpace X]

/-- In `Metric.IsUniformlyPerfectAtFrom x m₀ κ`, the condition `ball x r ≠ univ` can equivalently
be replaced by `ball x (κ * r) ≠ univ`. -/
theorem isUniformlyPerfectAtFrom_iff_ball_mul_ne_univ (x : X) (m₀ κ : ℝ) :
    IsUniformlyPerfectAtFrom x m₀ κ ↔
      1 < κ ∧ ∀ r : ℝ, 0 < r → m₀ ≤ r → ball x (κ * r) ≠ univ →
        (ball x (κ * r) \ ball x r).Nonempty := by
  rw [isUniformlyPerfectAtFrom_iff]
  refine and_congr_right fun hκ ↦ ⟨fun h r hr hm₀ hne ↦ ?_, fun h r hr hm₀ hne ↦ ?_⟩
  · refine h r hr hm₀ fun huniv ↦ hne ?_
    exact eq_univ_of_subset (ball_subset_ball (le_mul_of_one_le_left hr.le hκ.le)) huniv
  · by_cases hmul : ball x (κ * r) = univ
    · rw [hmul, ← compl_eq_univ_sdiff]
      exact nonempty_compl.2 hne
    · exact h r hr hm₀ hmul

/-- In `Metric.IsUniformlyPerfectAt x κ`, the condition `ball x r ≠ univ` can equivalently be
replaced by `ball x (κ * r) ≠ univ`. -/
theorem isUniformlyPerfectAt_iff_ball_mul_ne_univ (x : X) (κ : ℝ) :
    IsUniformlyPerfectAt x κ ↔
      1 < κ ∧ ∀ r : ℝ, 0 < r → ball x (κ * r) ≠ univ →
        (ball x (κ * r) \ ball x r).Nonempty := by
  rw [isUniformlyPerfectAt_def, isUniformlyPerfectAtFrom_iff_ball_mul_ne_univ]
  exact and_congr_right fun _ ↦
    ⟨fun h r hr hne ↦ h r hr hr.le hne, fun h r hr _ hne ↦ h r hr hne⟩

/-- Explicit rescaling between any two positive minimum radius thresholds: if `X` is uniformly
perfect at `x` for radii `r ≥ c > 0` with constant `κ`, then `X` is uniformly perfect at `x` for
radii `r ≥ m₀ > 0` with constant `κ * max 1 (c / m₀)`. -/
theorem IsUniformlyPerfectAtFrom.of_scale_pos {x : X} {c m₀ κ : ℝ}
    (h : IsUniformlyPerfectAtFrom x c κ) (hc : 0 < c) (hm₀ : 0 < m₀) :
    IsUniformlyPerfectAtFrom x m₀ (κ * max 1 (c / m₀)) := by
  have hκ_one : 1 < κ := h.one_lt
  have hκ_pos : 0 < κ := h.pos
  have hmax_ge : 1 ≤ max 1 (c / m₀) := le_max_left _ _
  have hκ'_ge : κ ≤ κ * max 1 (c / m₀) := le_mul_of_one_le_right hκ_pos.le hmax_ge
  refine ⟨hκ_one.trans_le hκ'_ge, fun r hr hm₀r hne ↦ ?_⟩
  by_cases hcr : c ≤ r
  · rcases h.nonempty_sdiff hr hcr hne with ⟨z, hz1, hz2⟩
    exact ⟨z, ball_subset_ball (mul_le_mul_of_nonneg_right hκ'_ge hr.le) hz1, hz2⟩
  · push Not at hcr
    have hmul_le : κ * c ≤ κ * max 1 (c / m₀) * r := by
      have h1 : κ * (c / m₀) ≤ κ * max 1 (c / m₀) :=
        mul_le_mul_of_nonneg_left (le_max_right 1 (c / m₀)) hκ_pos.le
      have h2 : κ * (c / m₀) * m₀ ≤ κ * max 1 (c / m₀) * r :=
        mul_le_mul h1 hm₀r hm₀.le (mul_nonneg hκ_pos.le (zero_le_one.trans hmax_ge))
      have heq : κ * (c / m₀) * m₀ = κ * c := by
        field_simp [hm₀.ne']
      linarith
    by_cases hcu : ball x c = univ
    · obtain ⟨z, hz⟩ : (ball x r)ᶜ.Nonempty := nonempty_compl.2 hne
      refine ⟨z, ?_, hz⟩
      have hzc : dist z x < c := by
        have : z ∈ ball x c := hcu.symm ▸ mem_univ z
        exact mem_ball.1 this
      have hcc : c < κ * c := lt_mul_of_one_lt_left hc hκ_one
      exact mem_ball.2 ((hzc.trans hcc).trans_le hmul_le)
    · rcases h.nonempty_sdiff hc le_rfl hcu with ⟨z, hz1, hz2⟩
      refine ⟨z, mem_ball.2 ((mem_ball.1 hz1).trans_le hmul_le), ?_⟩
      intro hzr
      exact hz2 (mem_ball.2 ((mem_ball.1 hzr).trans hcr))

/-- Existence of a uniform perfectness constant above a positive threshold `c₁ > 0` is equivalent
to existence above any other positive threshold `c₂ > 0`. -/
theorem exists_isUniformlyPerfectAtFrom_iff_pos {x : X} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∃ κ, IsUniformlyPerfectAtFrom x c₁ κ) ↔ ∃ κ, IsUniformlyPerfectAtFrom x c₂ κ :=
  ⟨fun ⟨_, hκ⟩ ↦ ⟨_, hκ.of_scale_pos hc₁ hc₂⟩, fun ⟨_, hκ⟩ ↦ ⟨_, hκ.of_scale_pos hc₂ hc₁⟩⟩

/-- In the definition of `Metric.IsUniformlyPerfectAtLargeScales`, the threshold `1` can
equivalently be replaced by any positive radius `c > 0` (allowing `κ` to vary). -/
theorem isUniformlyPerfectAtLargeScales_iff_scale_pos {x : X} {c : ℝ} (hc : 0 < c) :
    (¬ IsBounded (univ : Set X) ∧ ∃ κ, IsUniformlyPerfectAtFrom x c κ) ↔
      ∃ κ, IsUniformlyPerfectAtLargeScales x κ := by
  constructor
  · rintro ⟨hub, κ, hκ⟩
    exact ⟨κ * max 1 (c / 1), hub, hκ.of_scale_pos hc zero_lt_one⟩
  · rintro ⟨κ, hub, hκ⟩
    exact ⟨hub, κ * max 1 (1 / c), hκ.of_scale_pos zero_lt_one hc⟩

/-- Any preconnected pseudometric space is uniformly perfect at every point with every constant
`κ > 1`. -/
theorem isUniformlyPerfectAt_of_isPreconnected (hX : IsPreconnected (univ : Set X))
    (x : X) {κ : ℝ} (hκ : 1 < κ) : IsUniformlyPerfectAt x κ := by
  rw [isUniformlyPerfectAt_iff]
  refine ⟨hκ, fun r hr hne ↦ ?_⟩
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
  have hcl_sub : closedBall x r ⊆ ball x r :=
    (closedBall_subset_ball (lt_mul_of_one_lt_left hr hκ)).trans hemp
  have hcov : (univ : Set X) ⊆ ball x r ∪ (closedBall x r)ᶜ := fun y _ ↦ by
    by_cases hy : y ∈ closedBall x r
    · exact Or.inl (hcl_sub hy)
    · exact Or.inr hy
  have hU : (univ ∩ ball x r).Nonempty := ⟨x, mem_univ x, mem_ball_self hr⟩
  have hV : (univ ∩ (closedBall x r)ᶜ).Nonempty := by
    obtain ⟨y, hy⟩ := nonempty_compl.2 hne
    exact ⟨y, mem_univ y, fun hyc ↦ hy (hcl_sub hyc)⟩
  rcases hX (ball x r) (closedBall x r)ᶜ isOpen_ball isClosed_closedBall.isOpen_compl hcov hU hV
    with ⟨z, _, hz1, hz2⟩
  exact hz2 (ball_subset_closedBall hz1)

/-- Any connected pseudometric space is uniformly perfect with every constant `κ > 1`. -/
theorem isUniformlyPerfect_of_connectedSpace [ConnectedSpace X] {κ : ℝ} (hκ : 1 < κ) :
    IsUniformlyPerfect κ X :=
  ⟨hκ, fun x ↦ isUniformlyPerfectAt_of_isPreconnected isPreconnected_univ x hκ⟩

end EquivalencesAndConnected

section Shells

variable {X : Type*} [PseudoMetricSpace X]

/-- Single-shell extraction: if `X` is uniformly perfect at `x` from radius `m₀` with constant `κ`,
`0 < r`, `m₀ ≤ r`, and some point lies at distance at least `r` from `x`, then some point `z`
satisfies `r ≤ dist z x < κ * r`. -/
theorem IsUniformlyPerfectAtFrom.exists_dist_mem_Ico {x : X} {m₀ κ r : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) (hr : 0 < r) (hm₀ : m₀ ≤ r)
    (hy : ∃ y : X, r ≤ dist y x) :
    ∃ z : X, r ≤ dist z x ∧ dist z x < κ * r := by
  have hne : ball x r ≠ univ := by
    intro huniv
    rcases hy with ⟨y, hyr⟩
    have hyb : dist y x < r := mem_ball.1 (huniv.symm ▸ mem_univ y)
    exact hyr.not_gt hyb
  rcases h.nonempty_sdiff hr hm₀ hne with ⟨z, hz1, hz2⟩
  exact ⟨z, not_lt.1 (by simpa [mem_ball] using hz2), mem_ball.1 hz1⟩

/-- Outward geometric sequence extraction: in an unbounded space that is uniformly perfect at `x`
from `m₀` with constant `κ`, for any `0 < r` with `m₀ ≤ r` there exists a sequence `u : ℕ → X`
satisfying `κ ^ j * r ≤ dist (u j) x < κ ^ (j + 1) * r` for all `j : ℕ`. -/
theorem IsUniformlyPerfectAtFrom.exists_seq_ge {x : X} {m₀ κ r : ℝ}
    (h : IsUniformlyPerfectAtFrom x m₀ κ) (hub : ¬ IsBounded (univ : Set X))
    (hr : 0 < r) (hm₀ : m₀ ≤ r) :
    ∃ u : ℕ → X, ∀ j : ℕ, κ ^ j * r ≤ dist (u j) x ∧ dist (u j) x < κ ^ (j + 1) * r := by
  have hex : ∀ j : ℕ, ∃ z : X, κ ^ j * r ≤ dist z x ∧ dist z x < κ ^ (j + 1) * r := by
    intro j
    have hpow_ge : (1 : ℝ) ≤ κ ^ j := one_le_pow₀ h.one_lt.le
    have hr_le : r ≤ κ ^ j * r := le_mul_of_one_le_left hr.le hpow_ge
    have hrj_pos : 0 < κ ^ j * r := hr.trans_le hr_le
    have hne : ball x (κ ^ j * r) ≠ univ := fun huniv ↦ hub (huniv ▸ isBounded_ball)
    rcases h.nonempty_sdiff hrj_pos (hm₀.trans hr_le) hne with ⟨z, hz1, hz2⟩
    refine ⟨z, not_lt.1 (by simpa [mem_ball] using hz2), ?_⟩
    have hmul : κ * (κ ^ j * r) = κ ^ (j + 1) * r := by
      rw [pow_succ']
      ring
    simpa [mem_ball, hmul] using hz1
  exact Classical.axiomOfChoice hex

/-- Inward geometric sequence extraction: if `X` is uniformly perfect at `x` with constant `κ`,
`0 < R`, and some point lies at distance at least `R` from `x`, then there exists a sequence
`u : ℕ → X` satisfying `κ ^ (-(j + 1 : ℤ)) * R ≤ dist (u j) x < κ ^ (-(j : ℤ)) * R` for all
`j : ℕ`. -/
theorem IsUniformlyPerfectAt.exists_seq_lt {x : X} {κ R : ℝ}
    (h : IsUniformlyPerfectAt x κ) (hR : 0 < R) (hy : ∃ y : X, R ≤ dist y x) :
    ∃ u : ℕ → X, ∀ j : ℕ,
      κ ^ (-(j + 1 : ℤ)) * R ≤ dist (u j) x ∧ dist (u j) x < κ ^ (-(j : ℤ)) * R := by
  have hex : ∀ j : ℕ, ∃ z : X,
      κ ^ (-(j + 1 : ℤ)) * R ≤ dist z x ∧ dist z x < κ ^ (-(j : ℤ)) * R := by
    intro j
    have hzpow_pos : 0 < κ ^ (-(j + 1 : ℤ)) := zpow_pos h.pos _
    have hzpow_le : κ ^ (-(j + 1 : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ h.one_lt.le (by omega)
    have hrj_pos : 0 < κ ^ (-(j + 1 : ℤ)) * R := mul_pos hzpow_pos hR
    have hyj : ∃ y : X, κ ^ (-(j + 1 : ℤ)) * R ≤ dist y x := by
      rcases hy with ⟨y, hyR⟩
      exact ⟨y, (mul_le_of_le_one_left hR.le hzpow_le).trans hyR⟩
    rcases IsUniformlyPerfectAtFrom.exists_dist_mem_Ico h hrj_pos hrj_pos.le hyj with
      ⟨z, hz1, hz2⟩
    refine ⟨z, hz1, ?_⟩
    have hmul : κ * (κ ^ (-(j + 1 : ℤ)) * R) = κ ^ (-(j : ℤ)) * R := by
      calc
        κ * (κ ^ (-(j + 1 : ℤ)) * R)
            = (κ ^ (1 : ℤ) * κ ^ (-(j + 1 : ℤ))) * R := by rw [zpow_one, mul_assoc]
        _ = κ ^ ((1 : ℤ) + -(j + 1 : ℤ)) * R := by rw [← zpow_add₀ h.pos.ne']
        _ = κ ^ (-(j : ℤ)) * R := by congr 2; ring
    rwa [hmul] at hz2
  exact Classical.axiomOfChoice hex

/-- In a nontrivial metric space, uniform perfectness at `x` yields a sequence of points distinct
from `x` whose distances to `x` converge to `0`. -/
theorem IsUniformlyPerfectAt.exists_seq_tendsto_zero {Y : Type*} [MetricSpace Y] [Nontrivial Y]
    {x : Y} {κ : ℝ} (h : IsUniformlyPerfectAt x κ) :
    ∃ u : ℕ → Y, (∀ j, u j ≠ x) ∧ Tendsto (fun j ↦ dist (u j) x) atTop (𝓝 0) := by
  obtain ⟨y, hy⟩ := exists_ne x
  have hR : 0 < dist y x := dist_pos.2 hy
  rcases h.exists_seq_lt hR ⟨y, le_rfl⟩ with ⟨u, hu⟩
  refine ⟨u, fun j hux ↦ ?_, ?_⟩
  · have hpos : 0 < κ ^ (-(j + 1 : ℤ)) * dist y x := mul_pos (zpow_pos h.pos _) hR
    have h0 := (hu j).1
    rw [hux, dist_self] at h0
    exact hpos.not_ge h0
  · have hinv_nonneg : 0 ≤ κ⁻¹ := inv_nonneg.2 h.pos.le
    have hinv_lt : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ h.one_lt
    have htend : Tendsto (fun j : ℕ ↦ (κ⁻¹) ^ j * dist y x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt).mul_const (dist y x)
    refine squeeze_zero (fun j ↦ dist_nonneg) (fun j ↦ ?_) htend
    have heq : κ ^ (-(j : ℤ)) = (κ⁻¹) ^ j := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    exact ((hu j).2.le).trans_eq (by rw [heq])

/-- Finite radial chain extraction: given `IsUniformlyPerfectAtFrom b m₀ κ` and points `x, y` with
`0 < dist x b`, `m₀ ≤ dist x b`, and `dist x b ≤ dist y b`, there exist `n ≥ 1` and a chain
`f : Fin (n + 1) → X` with `f 0 = x`, `f (Fin.last n) = y`, and
`κ ^ j.val * dist x b ≤ dist (f j.succ) b ≤ κ ^ (j.val + 1) * dist x b` for every `j : Fin n`. -/
theorem IsUniformlyPerfectAtFrom.exists_chain_between {b x y : X} {m₀ κ : ℝ}
    (h : IsUniformlyPerfectAtFrom b m₀ κ) (hx_pos : 0 < dist x b) (hm₀ : m₀ ≤ dist x b)
    (hxy : dist x b ≤ dist y b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : Fin (n + 1) → X,
      f 0 = x ∧ f (Fin.last n) = y ∧
      ∀ j : Fin n,
        κ ^ j.val * dist x b ≤ dist (f j.succ) b ∧
          dist (f j.succ) b ≤ κ ^ (j.val + 1) * dist x b := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ dist y b ≤ κ ^ k * dist x b := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist y b / dist x b) h.one_lt
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), ?_⟩
    have hpow : κ ^ k ≤ κ ^ (k + 1) := pow_le_pow_right₀ h.one_lt.le (Nat.le_succ k)
    have hdiv : dist y b / dist x b ≤ κ ^ (k + 1) := hk.le.trans hpow
    exact (div_le_iff₀ hx_pos).1 hdiv
  let n : ℕ := Nat.find hex
  have hn_spec : 1 ≤ n ∧ dist y b ≤ κ ^ n * dist x b := Nat.find_spec hex
  have hn_pos : 1 ≤ n := hn_spec.1
  have hn_upper : dist y b ≤ κ ^ n * dist x b := hn_spec.2
  have hn_lower : κ ^ (n - 1) * dist x b ≤ dist y b := by
    by_cases hn1 : n = 1
    · simpa [hn1] using hxy
    · have hlt : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
      have hge1 : 1 ≤ n - 1 := by omega
      have hnot : ¬ (1 ≤ n - 1 ∧ dist y b ≤ κ ^ (n - 1) * dist x b) := Nat.find_min hex hlt
      exact le_of_not_ge fun hle ↦ hnot ⟨hge1, hle⟩
  have hshell : ∀ j : ℕ, j < n - 1 →
      ∃ z : X, κ ^ j * dist x b ≤ dist z b ∧ dist z b < κ ^ (j + 1) * dist x b := by
    intro j hj
    have hpow_ge : (1 : ℝ) ≤ κ ^ j := one_le_pow₀ h.one_lt.le
    have hr_le : dist x b ≤ κ ^ j * dist x b := le_mul_of_one_le_left hx_pos.le hpow_ge
    have hr_pos : 0 < κ ^ j * dist x b := hx_pos.trans_le hr_le
    have hy_ge : κ ^ j * dist x b ≤ dist y b := by
      have hpow_le : κ ^ j ≤ κ ^ (n - 1) := pow_le_pow_right₀ h.one_lt.le hj.le
      exact (mul_le_mul_of_nonneg_right hpow_le hx_pos.le).trans hn_lower
    rcases h.exists_dist_mem_Ico hr_pos (hm₀.trans hr_le) ⟨y, hy_ge⟩ with ⟨z, hz1, hz2⟩
    have hmul : κ * (κ ^ j * dist x b) = κ ^ (j + 1) * dist x b := by
      rw [pow_succ']
      ring
    exact ⟨z, hz1, by rwa [hmul] at hz2⟩
  let z : ℕ → X := fun j ↦ if hj : j < n - 1 then (hshell j hj).choose else y
  have hz_spec : ∀ j : ℕ, j < n - 1 →
      κ ^ j * dist x b ≤ dist (z j) b ∧ dist (z j) b < κ ^ (j + 1) * dist x b := by
    intro j hj
    simpa only [z, hj, ↓reduceDIte] using (hshell j hj).choose_spec
  let f : Fin (n + 1) → X := fun i ↦
    if i.val = 0 then x
    else if i.val < n then z (i.val - 1)
    else y
  have hn0 : n ≠ 0 := by omega
  refine ⟨n, hn_pos, f, rfl, ?_, ?_⟩
  · simp only [f, Fin.val_last, hn0, lt_self_iff_false, ↓reduceIte]
  · intro j
    by_cases hj : j.val + 1 < n
    · have hf_eq : f j.succ = z j.val := by
        simp only [f, Fin.val_succ, Nat.add_one_ne_zero, hj, add_tsub_cancel_right, ↓reduceIte]
      rw [hf_eq]
      have hspec := hz_spec j.val (by omega)
      exact ⟨hspec.1, hspec.2.le⟩
    · have hsucc_eq : j.val + 1 = n := by omega
      have hf_eq : f j.succ = y := by
        simp only [f, Fin.val_succ, hsucc_eq, hn0, lt_self_iff_false, ↓reduceIte]
      rw [hf_eq, hsucc_eq]
      have hj_eq : j.val = n - 1 := by omega
      rw [hj_eq]
      exact ⟨hn_lower, hn_upper⟩

end Shells

section Witnesses

/-- The real line `ℝ` is uniformly perfect with every constant `κ > 1`. -/
theorem isUniformlyPerfect_real {κ : ℝ} (hκ : 1 < κ) : IsUniformlyPerfect κ ℝ :=
  isUniformlyPerfect_of_connectedSpace hκ

/-- The real line `ℝ` is uniformly perfect at large scales at every point `x : ℝ` with every
constant `κ > 1`. -/
theorem isUniformlyPerfectAtLargeScales_real (x : ℝ) {κ : ℝ} (hκ : 1 < κ) :
    IsUniformlyPerfectAtLargeScales x κ := by
  refine (isUniformlyPerfect_real hκ).isUniformlyPerfectAt x |>.isUniformlyPerfectAtLargeScales ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  rintro ⟨C, hC⟩
  have hmem : max C 0 + 1 ∈ closedBall (0 : ℝ) C := hC (mem_univ _)
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  linarith [le_max_left C 0]

/-- The integer lattice `ℤ` is not uniformly perfect at any point `n : ℤ` for any constant `κ`. -/
theorem not_isUniformlyPerfectAt_int (n : ℤ) (κ : ℝ) : ¬ IsUniformlyPerfectAt n κ := by
  intro h
  have hκ : 1 < κ := h.one_lt
  have hκ_pos : 0 < κ := h.pos
  let r : ℝ := 1 / (2 * κ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hne : ball n r ≠ univ := by
    intro huniv
    have hmem : dist (n + 1) n < r := mem_ball.1 (huniv.symm ▸ mem_univ (n + 1))
    have hdist : dist (n + 1 : ℤ) n = 1 := by
      simp [Int.dist_eq]
    linarith
  rcases h.nonempty_sdiff hr_pos hne with ⟨m, hm1, hm2⟩
  have hlt : dist m n < 1 / 2 := by
    have hmul : κ * r = 1 / 2 := by
      dsimp [r]
      field_simp [hκ_pos.ne']
    simpa [mem_ball, hmul] using hm1
  have hge : r ≤ dist m n := not_lt.1 (by simpa [mem_ball] using hm2)
  have hne_mn : m ≠ n := by
    intro heq
    rw [heq, dist_self] at hge
    exact hr_pos.not_ge hge
  have hone_le : (1 : ℝ) ≤ dist m n := by
    rw [Int.dist_eq]
    have hsub : m - n ≠ 0 := sub_ne_zero.2 hne_mn
    have habs : (1 : ℤ) ≤ |m - n| := Int.one_le_abs hsub
    exact_mod_cast habs
  linarith

/-- The integer lattice `ℤ` is not uniformly perfect for any constant `κ`. -/
theorem not_isUniformlyPerfect_int (κ : ℝ) : ¬ IsUniformlyPerfect κ ℤ :=
  fun h ↦ not_isUniformlyPerfectAt_int 0 κ (h.isUniformlyPerfectAt 0)

/-- The integer lattice `ℤ` is uniformly perfect at large scales at every point `n : ℤ` with
constant `κ = 3`. -/
theorem isUniformlyPerfectAtLargeScales_int (n : ℤ) : IsUniformlyPerfectAtLargeScales n 3 := by
  rw [isUniformlyPerfectAtLargeScales_iff]
  refine ⟨?_, by norm_num, fun r hr ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ℤ)]
    rintro ⟨C, hC⟩
    let m : ℤ := ⌈max C 0⌉ + 1
    have hmem : m ∈ closedBall (0 : ℤ) C := hC (mem_univ m)
    have hle : max C 0 ≤ (⌈max C 0⌉ : ℝ) := Int.le_ceil _
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ max C 0 := le_max_right C 0
      push_cast [m]
      linarith
    rw [mem_closedBall, Int.dist_eq, Int.cast_zero, sub_zero, abs_of_nonneg hm_nonneg] at hmem
    push_cast [m] at hmem
    linarith [le_max_left C 0]
  · let k : ℤ := ⌈r⌉
    refine ⟨n + k, ?_, ?_⟩
    · have hk_lt : (k : ℝ) < r + 1 := Int.ceil_lt_add_one r
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := (zero_le_one.trans hr).trans (Int.le_ceil r)
      rw [mem_ball, Int.dist_eq]
      have hcast : ((n + k : ℤ) : ℝ) - (n : ℝ) = (k : ℝ) := by
        push_cast
        ring
      rw [hcast, abs_of_nonneg hk_nonneg]
      linarith
    · rw [mem_ball, Int.dist_eq]
      have hk_le : r ≤ (k : ℝ) := Int.le_ceil r
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := (zero_le_one.trans hr).trans hk_le
      have hcast : ((n + k : ℤ) : ℝ) - (n : ℝ) = (k : ℝ) := by
        push_cast
        ring
      rw [hcast, abs_of_nonneg hk_nonneg]
      exact not_lt.2 hk_le

/-- The compact unit interval `[0, 1] ⊆ ℝ` is a nontrivial bounded metric space that is not
uniformly perfect at large scales at any point. -/
theorem not_isUniformlyPerfectAtLargeScales_Icc_zero_one
    (x : Set.Icc (0 : ℝ) 1) (κ : ℝ) : ¬ IsUniformlyPerfectAtLargeScales x κ := by
  refine not_isUniformlyPerfectAtLargeScales_of_isBounded ?_ x κ
  rw [Metric.isBounded_iff_subset_closedBall x]
  refine ⟨1, fun y _ ↦ ?_⟩
  rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]
  have hx0 : (0 : ℝ) ≤ x.val := x.property.1
  have hx1 : x.val ≤ 1 := x.property.2
  have hy0 : (0 : ℝ) ≤ y.val := y.property.1
  have hy1 : y.val ≤ 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

end Witnesses

end Metric
