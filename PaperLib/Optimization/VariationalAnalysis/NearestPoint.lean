/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Metric Nearest-Point Projections and Zamfirescu's Almost-Everywhere Single-Valuedness

Nearest-point sets (bridged to `Metric.metricProjSet`), single-valued metric projection selectors,
convex and affine-subspace Hilbert-space projection theory, Zamfirescu's almost-everywhere
single-valuedness theorem, and benchmark sharpness witnesses:

1. **Metric nearest-point sets**: `nearestPts` on pseudometric spaces (bridged to
   `Metric.metricProjSet` via `nearestPts_eq_metricProjSet`), `Metric.infDist` characterization,
   closedness, unconditional boundedness, compactness and nonemptiness in proper spaces
   (`isCompact_nearestPts`, `nonempty_nearestPts_of_isClosed`), and singleton collapse on `S` in
   metric spaces (`nearestPts_eq_singleton_of_mem`).
2. **Single-valued metric projections**: `IsMetricProj` predicate, membership, optimality,
   idempotency, and existence on nonempty closed sets in proper spaces.
3. **Hilbert-space convex and affine specializations**: variational inequality characterization
   (`mem_nearestPts_iff_inner_le_zero_of_convex`), convex uniqueness and existence, firm
   nonexpansiveness (`IsMetricProj.isFirmlyNonexpansive_of_convex`), and affine-subspace
   orthogonality plus constancy along normal lines
   (`IsMetricProj.apply_eq_of_mem_affineSpan_pair`).
4. **Zamfirescu's almost-everywhere single-valuedness theorem**: deterministic Fréchet
   differentiability criterion (`subsingleton_nearestPts_of_differentiableAt_infDist`) on arbitrary
   real inner product spaces, combined with Rademacher's theorem in finite dimensions to prove
   `ae_subsingleton_nearestPts`, `measure_not_subsingleton_nearestPts_eq_zero`, and
   `ae_existsUnique_mem_nearestPts_of_isClosed` for every Haar measure.
5. **Benchmark and hypothesis-sharpness witnesses**: nonconvex two-point set `{-1, 1} ⊆ ℝ`
   exhibiting multi-valuedness at `0` alongside Lebesgue-null medial locus, plus non-closed open
   interval `(0, 1) ⊆ ℝ` with empty nearest-point set at `0`.

## Main declarations

- `VariationalAnalysis.nearestPts`, `VariationalAnalysis.nearestPts_def`,
  `VariationalAnalysis.mem_nearestPts_iff`,
  `VariationalAnalysis.nearestPts_eq_metricProjSet`,
  `VariationalAnalysis.mem_nearestPts_iff_metricProjSet`,
  `VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist`,
  `VariationalAnalysis.isClosed_nearestPts`, `VariationalAnalysis.isBounded_nearestPts`,
  `VariationalAnalysis.isCompact_nearestPts`, `VariationalAnalysis.nonempty_nearestPts_of_isClosed`.
- `VariationalAnalysis.IsMetricProj`, `VariationalAnalysis.isMetricProj_def`,
  `VariationalAnalysis.isMetricProj_iff`, `VariationalAnalysis.IsMetricProj.idempotent`,
  `VariationalAnalysis.exists_isMetricProj_of_isClosed`.
- `VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex`,
  `VariationalAnalysis.subsingleton_nearestPts_of_convex`,
  `VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex`,
  `VariationalAnalysis.IsMetricProj.isFirmlyNonexpansive_of_convex`,
  `VariationalAnalysis.isMetricProj_affineSubspace_of_orthogonal`,
  `VariationalAnalysis.nearestPts_affineSubspace_eq_singleton`,
  `VariationalAnalysis.IsMetricProj.apply_eq_of_mem_affineSpan_pair`.
- `VariationalAnalysis.subsingleton_nearestPts_of_differentiableAt_infDist`,
  `VariationalAnalysis.ae_subsingleton_nearestPts`,
  `VariationalAnalysis.measure_not_subsingleton_nearestPts_eq_zero`,
  `VariationalAnalysis.ae_existsUnique_mem_nearestPts_of_isClosed`.
- `VariationalAnalysis.nearestPts_pair_neg_one_one_zero`,
  `VariationalAnalysis.not_subsingleton_nearestPts_pair_neg_one_one_zero`,
  `VariationalAnalysis.volume_not_subsingleton_nearestPts_pair_neg_one_one`,
  `VariationalAnalysis.nearestPts_Ioo_zero_one_zero`.

## References

* Sean Deyo, Veit Elser, *Avoiding Traps in Nonconvex Problems*, arXiv:2106.05206 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace VariationalAnalysis

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of nearest points to `x` in `S`, consisting of all `y ∈ S` minimizing `dist x y`
among points of `S`. -/
@[expose]
def nearestPts (S : Set X) (x : X) : Set X :=
  {y ∈ S | ∀ z ∈ S, dist x y ≤ dist x z}

/-- Definitional unfolding of `VariationalAnalysis.nearestPts`. -/
theorem nearestPts_def (S : Set X) (x : X) :
    nearestPts S x = {y ∈ S | ∀ z ∈ S, dist x y ≤ dist x z} :=
  rfl

/-- Membership characterization of `VariationalAnalysis.nearestPts`. -/
@[grind =]
theorem mem_nearestPts_iff {S : Set X} {x y : X} :
    y ∈ nearestPts S x ↔ y ∈ S ∧ ∀ z ∈ S, dist x y ≤ dist x z :=
  Iff.rfl

/-- Exact set equality identifying `VariationalAnalysis.nearestPts` with
`Metric.metricProjSet`. -/
theorem nearestPts_eq_metricProjSet (S : Set X) (x : X) :
    nearestPts S x = Metric.metricProjSet S x := by
  ext y
  rw [mem_nearestPts_iff, Metric.mem_metricProjSet_iff]

/-- Membership bridge between `VariationalAnalysis.nearestPts` and
`Metric.metricProjSet`. -/
theorem mem_nearestPts_iff_metricProjSet {S : Set X} {x y : X} :
    y ∈ nearestPts S x ↔ y ∈ Metric.metricProjSet S x := by
  rw [nearestPts_eq_metricProjSet]

/-- Every nearest point to `x` in `S` belongs to `S`. -/
theorem nearestPts_subset (S : Set X) (x : X) : nearestPts S x ⊆ S :=
  fun _ hy ↦ Metric.metricProjSet_subset S x (mem_nearestPts_iff_metricProjSet.mp hy)

/-- The nearest-point set onto the empty set is empty. -/
@[simp]
theorem nearestPts_empty (x : X) : nearestPts (∅ : Set X) x = ∅ :=
  (nearestPts_eq_metricProjSet _ _).trans (Metric.metricProjSet_empty x)

/-- The nearest-point set onto a singleton `{y}` is `{y}`. -/
@[simp]
theorem nearestPts_singleton (y x : X) : nearestPts ({y} : Set X) x = {y} :=
  (nearestPts_eq_metricProjSet _ _).trans (Metric.metricProjSet_singleton y x)

/-- Any point `x ∈ S` belongs to `nearestPts S x`. -/
theorem self_mem_nearestPts {S : Set X} {x : X} (hx : x ∈ S) : x ∈ nearestPts S x :=
  mem_nearestPts_iff_metricProjSet.mpr (Metric.self_mem_metricProjSet hx)

/-- Characterization of `nearestPts S x` via attainment of `Metric.infDist x S`. -/
theorem mem_nearestPts_iff_dist_eq_infDist {S : Set X} {x y : X} :
    y ∈ nearestPts S x ↔ y ∈ S ∧ dist x y = Metric.infDist x S := by
  rw [mem_nearestPts_iff_metricProjSet, Metric.mem_metricProjSet_iff_dist_eq_infDist]

/-- Set equality `nearestPts S x = {y ∈ S | dist x y = Metric.infDist x S}`. -/
theorem nearestPts_eq_setOf_dist_eq_infDist (S : Set X) (x : X) :
    nearestPts S x = {y ∈ S | dist x y = Metric.infDist x S} :=
  (nearestPts_eq_metricProjSet S x).trans (Metric.metricProjSet_eq_infDist S x)

/-- All nearest points to `x` in `S` lie at the same distance from `x`. -/
theorem dist_eq_of_mem_nearestPts {S : Set X} {x y₁ y₂ : X}
    (hy₁ : y₁ ∈ nearestPts S x) (hy₂ : y₂ ∈ nearestPts S x) : dist x y₁ = dist x y₂ :=
  Metric.dist_eq_of_mem_metricProjSet (mem_nearestPts_iff_metricProjSet.mp hy₁)
    (mem_nearestPts_iff_metricProjSet.mp hy₂)

/-- If `S` is closed in a pseudometric space, then `nearestPts S x` is closed for every `x`. -/
theorem isClosed_nearestPts {S : Set X} (hS : IsClosed S) (x : X) :
    IsClosed (nearestPts S x) :=
  (nearestPts_eq_metricProjSet S x).symm ▸ Metric.isClosed_metricProjSet hS x

/-- For every set `S` and query point `x` in a pseudometric space, `nearestPts S x` is bounded. -/
theorem isBounded_nearestPts (S : Set X) (x : X) : Bornology.IsBounded (nearestPts S x) := by
  rcases (nearestPts S x).eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · rw [hemp]
    exact Bornology.isBounded_empty
  · refine (Metric.isBounded_iff_subset_closedBall x).2 ⟨dist x y₀, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hy.2 y₀ (nearestPts_subset S x hy₀)

end PseudoMetricSpace

section MetricAndProperSpace

/-- In a metric space, if `x ∈ S`, then `nearestPts S x = {x}`. -/
theorem nearestPts_eq_singleton_of_mem {X : Type*} [MetricSpace X] {S : Set X} {x : X}
    (hx : x ∈ S) : nearestPts S x = {x} :=
  (nearestPts_eq_metricProjSet S x).trans (Metric.metricProjSet_eq_singleton_of_mem hx)

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- In a proper pseudometric space, if `S` is closed, then `nearestPts S x` is compact for every
`x`. -/
theorem isCompact_nearestPts {S : Set X} (hS : IsClosed S) (x : X) :
    IsCompact (nearestPts S x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_nearestPts hS x) (isBounded_nearestPts S x)

/-- In a proper pseudometric space, every nonempty closed set `S` admits at least one nearest point
to every `x`. -/
theorem nonempty_nearestPts_of_isClosed {S : Set X} (hSne : S.Nonempty) (hS : IsClosed S)
    (x : X) : (nearestPts S x).Nonempty :=
  (nearestPts_eq_metricProjSet S x).symm ▸ Metric.metricProjSet_nonempty hSne hS x

end MetricAndProperSpace

section MetricProj

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Predicate asserting that `P : X → X` is a single-valued metric projection selector onto
`S : Set X`. -/
@[expose]
def IsMetricProj (S : Set X) (P : X → X) : Prop :=
  ∀ x : X, P x ∈ nearestPts S x

/-- Definitional unfolding of `VariationalAnalysis.IsMetricProj`. -/
theorem isMetricProj_def (S : Set X) (P : X → X) :
    IsMetricProj S P = (∀ x : X, P x ∈ nearestPts S x) :=
  rfl

/-- Equivalence characterization of `VariationalAnalysis.IsMetricProj`. -/
@[grind =]
theorem isMetricProj_iff {S : Set X} {P : X → X} :
    IsMetricProj S P ↔ ∀ x : X, P x ∈ nearestPts S x :=
  Iff.rfl

/-- A metric projection selector onto `S` takes values in `S`. -/
theorem IsMetricProj.apply_mem {S : Set X} {P : X → X} (hP : IsMetricProj S P) (x : X) :
    P x ∈ S :=
  (hP x).1

/-- A metric projection selector minimizes the distance from `x` to every point of `S`. -/
theorem IsMetricProj.dist_le {S : Set X} {P : X → X} (hP : IsMetricProj S P) (x : X)
    {z : X} (hz : z ∈ S) : dist x (P x) ≤ dist x z :=
  (hP x).2 z hz

/-- A metric projection selector realizes `Metric.infDist x S` at every `x`. -/
theorem IsMetricProj.dist_eq_infDist {S : Set X} {P : X → X} (hP : IsMetricProj S P) (x : X) :
    dist x (P x) = Metric.infDist x S :=
  (mem_nearestPts_iff_dist_eq_infDist.1 (hP x)).2

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space, any metric projection selector onto `S` fixes every point of `S`. -/
theorem IsMetricProj.apply_eq_self_of_mem {S : Set X} {P : X → X} (hP : IsMetricProj S P)
    {x : X} (hx : x ∈ S) : P x = x := by
  have hmem := hP x
  rwa [nearestPts_eq_singleton_of_mem hx, Set.mem_singleton_iff] at hmem

/-- In a metric space, every metric projection selector is idempotent. -/
theorem IsMetricProj.idempotent {S : Set X} {P : X → X} (hP : IsMetricProj S P) (x : X) :
    P (P x) = P x :=
  hP.apply_eq_self_of_mem (hP.apply_mem x)

end MetricSpace

/-- In a proper pseudometric space, every nonempty closed set admits a single-valued metric
projection selector. -/
theorem exists_isMetricProj_of_isClosed {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {S : Set X} (hSne : S.Nonempty) (hS : IsClosed S) : ∃ P : X → X, IsMetricProj S P := by
  classical
  exact ⟨fun x ↦ (nonempty_nearestPts_of_isClosed hSne hS x).some,
    fun x ↦ (nonempty_nearestPts_of_isClosed hSne hS x).some_mem⟩

end MetricProj

section HilbertConvexAndAffine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational inequality characterization of nearest points onto a convex set `S` in a real
inner product space: `y ∈ nearestPts S x` if and only if `y ∈ S` and
`⟪x - y, z - y⟫ ≤ 0` for all `z ∈ S`. -/
theorem mem_nearestPts_iff_inner_le_zero_of_convex {S : Set E} (hS : Convex ℝ S) {x y : E} :
    y ∈ nearestPts S x ↔ y ∈ S ∧ ∀ z ∈ S, ⟪x - y, z - y⟫ ≤ 0 := by
  rw [mem_nearestPts_iff_metricProjSet, Metric.mem_metricProjSet_iff_inner_le_zero hS]

/-- On any convex set `S` in a real inner product space, `nearestPts S x` has at most one
element. -/
theorem subsingleton_nearestPts_of_convex {S : Set E} (hS : Convex ℝ S) (x : E) :
    (nearestPts S x).Subsingleton :=
  (nearestPts_eq_metricProjSet S x).symm ▸ Metric.subsingleton_metricProjSet_of_convex hS x

/-- Every metric projection selector onto a convex set in a real inner product space is firmly
nonexpansive. -/
theorem IsMetricProj.isFirmlyNonexpansive_of_convex {S : Set E} {P : E → E}
    (hS : Convex ℝ S) (hP : IsMetricProj S P) : IsFirmlyNonexpansive P := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y
  have hPx : ⟪x - P x, P y - P x⟫ ≤ 0 :=
    ((mem_nearestPts_iff_inner_le_zero_of_convex hS).1 (hP x)).2 (P y) (hP.apply_mem y)
  have hPy : ⟪y - P y, P x - P y⟫ ≤ 0 :=
    ((mem_nearestPts_iff_inner_le_zero_of_convex hS).1 (hP y)).2 (P x) (hP.apply_mem x)
  have hneg : ⟪-(y - P y), P y - P x⟫ ≤ 0 := by
    rwa [inner_neg_left, ← inner_neg_right, neg_sub]
  have hsum : ⟪(x - P x) - (y - P y), P y - P x⟫ ≤ 0 := by
    rw [sub_eq_add_neg, inner_add_left]
    linarith
  have hexp : ⟪(x - P x) - (y - P y), P y - P x⟫ =
      ‖P x - P y‖ ^ 2 - ⟪P x - P y, x - y⟫ := by
    have hleft : (x - P x) - (y - P y) = (x - y) - (P x - P y) := by abel
    have hright : P y - P x = -(P x - P y) := by abel
    rw [hleft, hright, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (x - y)]
    ring
  linarith

/-- Every metric projection selector onto a convex set in a real inner product space is
`1`-Lipschitz. -/
theorem IsMetricProj.lipschitzWith_one_of_convex {S : Set E} {P : E → E}
    (hS : Convex ℝ S) (hP : IsMetricProj S P) : LipschitzWith 1 P :=
  (hP.isFirmlyNonexpansive_of_convex hS).lipschitzWith_one

/-- In a real inner product space, every nonempty complete convex set admits a unique nearest point
to every `x`. -/
theorem existsUnique_mem_nearestPts_of_isComplete_convex {S : Set E} (hSne : S.Nonempty)
    (hSc : IsComplete S) (hS : Convex ℝ S) (x : E) : ∃! y, y ∈ nearestPts S x := by
  have hmem : x ∈ Metric.unpSet S :=
    (Metric.unpSet_eq_univ_of_isComplete_convex hSne hSc hS).symm ▸ Set.mem_univ x
  simpa only [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff,
    ← mem_nearestPts_iff_metricProjSet] using hmem

/-- In a Hilbert space, every nonempty closed convex set admits a unique nearest point to every
`x`. -/
theorem existsUnique_mem_nearestPts_of_isClosed_convex [CompleteSpace E] {S : Set E}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hS : Convex ℝ S) (x : E) :
    ∃! y, y ∈ nearestPts S x :=
  existsUnique_mem_nearestPts_of_isComplete_convex hSne hScl.isComplete hS x

/-- In a Hilbert space, every nonempty closed convex set admits a single-valued metric projection
selector. -/
theorem exists_isMetricProj_of_isClosed_convex [CompleteSpace E] {S : Set E}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hS : Convex ℝ S) :
    ∃ P : E → E, IsMetricProj S P := by
  classical
  exact ⟨fun x ↦ (existsUnique_mem_nearestPts_of_isClosed_convex hSne hScl hS x).exists.choose,
    fun x ↦ (existsUnique_mem_nearestPts_of_isClosed_convex hSne hScl hS x).exists.choose_spec⟩

/-- Any map `P : E → E` sending every `x` into an affine subspace `A` with orthogonal residual
`x - P x ∈ A.directionᗮ` is a metric projection selector onto `A`. -/
theorem isMetricProj_affineSubspace_of_orthogonal {A : AffineSubspace ℝ E} {P : E → E}
    (hP : ∀ x : E, P x ∈ (A : Set E) ∧ x - P x ∈ A.directionᗮ) :
    IsMetricProj (A : Set E) P := by
  intro x
  refine (mem_nearestPts_iff_inner_le_zero_of_convex A.convex).2 ⟨(hP x).1, fun z hz ↦ ?_⟩
  have hdir : z - P x ∈ A.direction := AffineSubspace.vsub_mem_direction hz (hP x).1
  have hzero : ⟪x - P x, z - P x⟫ = 0 :=
    (Submodule.mem_orthogonal' A.direction (x - P x)).1 (hP x).2 (z - P x) hdir
  exact hzero.le

/-- Any map `P : E → E` satisfying `∀ x, P x ∈ (A : Set E) ∧ x - P x ∈ A.directionᗮ` has
`nearestPts (A : Set E) x = {P x}` for every `x`. -/
theorem nearestPts_affineSubspace_eq_singleton {A : AffineSubspace ℝ E} {P : E → E}
    (hP : ∀ x : E, P x ∈ (A : Set E) ∧ x - P x ∈ A.directionᗮ) (x : E) :
    nearestPts (A : Set E) x = {P x} := by
  ext y
  refine ⟨fun hy ↦ subsingleton_nearestPts_of_convex A.convex x hy
      (isMetricProj_affineSubspace_of_orthogonal hP x),
    fun hy ↦ hy ▸ isMetricProj_affineSubspace_of_orthogonal hP x⟩

/-- Every metric projection selector onto an affine subspace `A` produces an orthogonal residual
`x - P x ∈ A.directionᗮ`. -/
theorem IsMetricProj.sub_mem_direction_orthogonal {A : AffineSubspace ℝ E} {P : E → E}
    (hP : IsMetricProj (A : Set E) P) (x : E) : x - P x ∈ A.directionᗮ := by
  refine (Submodule.mem_orthogonal' A.direction (x - P x)).2 fun w hw ↦ ?_
  have hmem := (mem_nearestPts_iff_inner_le_zero_of_convex A.convex).1 (hP x)
  have hpos_mem : w +ᵥ P x ∈ (A : Set E) := AffineSubspace.vadd_mem_of_mem_direction hw hmem.1
  have hneg_mem : (-w) +ᵥ P x ∈ (A : Set E) :=
    AffineSubspace.vadd_mem_of_mem_direction (A.direction.neg_mem hw) hmem.1
  have h1 : ⟪x - P x, w⟫ ≤ 0 := by
    simpa [vadd_eq_add, add_sub_cancel_right] using hmem.2 (w +ᵥ P x) hpos_mem
  have h2 : ⟪x - P x, -w⟫ ≤ 0 := by
    simpa [vadd_eq_add, add_sub_cancel_right] using hmem.2 ((-w) +ᵥ P x) hneg_mem
  rw [inner_neg_right] at h2
  linarith

/-- For any metric projection selector `P` onto an affine subspace `A` and any `a : E`, every point
`z` on the affine line `affineSpan ℝ {a, P a}` satisfies `P z = P a`. -/
theorem IsMetricProj.apply_eq_of_mem_affineSpan_pair {A : AffineSubspace ℝ E} {P : E → E}
    (hP : IsMetricProj (A : Set E) P) {a z : E} (hz : z ∈ affineSpan ℝ ({a, P a} : Set E)) :
    P z = P a := by
  have hz_sub : z - P a ∈ (affineSpan ℝ ({a, P a} : Set E)).direction :=
    AffineSubspace.vsub_mem_direction hz (right_mem_affineSpan_pair ℝ a (P a))
  rw [direction_affineSpan, mem_vectorSpan_pair] at hz_sub
  obtain ⟨t, ht⟩ := hz_sub
  have horth : z - P a ∈ A.directionᗮ := by
    have hta : z - P a = t • (a - P a) := ht.symm
    rw [hta]
    exact A.directionᗮ.smul_mem t (hP.sub_mem_direction_orthogonal a)
  have hmem_z : P a ∈ nearestPts (A : Set E) z := by
    refine (mem_nearestPts_iff_inner_le_zero_of_convex A.convex).2 ⟨hP.apply_mem a, fun y hy ↦ ?_⟩
    have hdir : y - P a ∈ A.direction := AffineSubspace.vsub_mem_direction hy (hP.apply_mem a)
    exact ((Submodule.mem_orthogonal' A.direction (z - P a)).1 horth (y - P a) hdir).le
  exact subsingleton_nearestPts_of_convex A.convex z (hP z) hmem_z

/-- Every nonempty affine subspace whose direction admits an orthogonal projection (in particular
every nonempty affine subspace with complete direction) admits a metric projection selector with
orthogonal residuals and singleton nearest-point sets. -/
theorem exists_isMetricProj_affineSubspace (A : AffineSubspace ℝ E) [Nonempty A]
    [A.direction.HasOrthogonalProjection] :
    ∃ P : E → E, IsMetricProj (A : Set E) P ∧
      (∀ x : E, P x ∈ (A : Set E) ∧ x - P x ∈ A.directionᗮ) ∧
      ∀ x : E, nearestPts (A : Set E) x = {P x} := by
  let a₀ : A := Classical.arbitrary A
  let P : E → E := fun x ↦ A.direction.starProjection (x - a₀) +ᵥ (a₀ : E)
  have hP : ∀ x : E, P x ∈ (A : Set E) ∧ x - P x ∈ A.directionᗮ := fun x ↦ by
    refine ⟨AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.starProjection_apply_mem (x - a₀)) a₀.property, ?_⟩
    have hsub : x - P x = (x - a₀) - A.direction.starProjection (x - a₀) := by
      simp only [P, vadd_eq_add]
      abel
    rw [hsub]
    exact A.direction.sub_starProjection_mem_orthogonal (x - a₀)
  exact ⟨P, isMetricProj_affineSubspace_of_orthogonal hP, hP,
    nearestPts_affineSubspace_eq_singleton hP⟩

end HilbertConvexAndAffine

section Zamfirescu

/-- Deterministic differentiability criterion on any real inner product space: if
`z ↦ Metric.infDist z S` is Fréchet differentiable at `x`, then `nearestPts S x` has at most one
element. -/
theorem subsingleton_nearestPts_of_differentiableAt_infDist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {x : E} (hdiff : DifferentiableAt ℝ (fun z ↦ Metric.infDist z S) x) :
    (nearestPts S x).Subsingleton := by
  intro y₁ hy₁ y₂ hy₂
  let g : E → ℝ := fun z ↦ Metric.infDist z S ^ 2
  have hg : DifferentiableAt ℝ g x := hdiff.pow 2
  have hderiv : ∀ y ∈ nearestPts S x, 2 • innerSL ℝ (x - y) = fderiv ℝ g x := by
    intro y hy
    obtain ⟨hyS, hydist⟩ := mem_nearestPts_iff_dist_eq_infDist.1 hy
    let h_y : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 - g z
    have hφ : HasFDerivAt (fun z : E ↦ ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
      simpa [Function.comp_def] using
        (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    have hh : HasFDerivAt h_y (2 • innerSL ℝ (x - y) - fderiv ℝ g x) x :=
      hφ.sub hg.hasFDerivAt
    have hmin : IsLocalMin h_y x := by
      refine (isMinOn_univ_iff.2 fun z ↦ ?_).isLocalMin Filter.univ_mem
      have hx0 : h_y x = 0 := by
        simp only [h_y, g, ← dist_eq_norm, hydist, sub_self]
      have hz0 : 0 ≤ h_y z := by
        have hle : Metric.infDist z S ≤ ‖z - y‖ := by
          rw [← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem hyS
        have hsq : g z ≤ ‖z - y‖ ^ 2 := by
          dsimp only [g]
          exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
        exact sub_nonneg.2 hsq
      linarith
    exact sub_eq_zero.1 (hmin.hasFDerivAt_eq_zero hh)
  have heq : 2 • innerSL ℝ (x - y₁) = 2 • innerSL ℝ (x - y₂) :=
    (hderiv y₁ hy₁).trans (hderiv y₂ hy₂).symm
  have heval := DFunLike.congr_fun heq (y₂ - y₁)
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply] at heval
  have hinner : ⟪y₂ - y₁, y₂ - y₁⟫ = 0 := by
    have hsub : ⟪x - y₁, y₂ - y₁⟫ - ⟪x - y₂, y₂ - y₁⟫ = ⟪y₂ - y₁, y₂ - y₁⟫ := by
      rw [← inner_sub_left, show (x - y₁) - (x - y₂) = y₂ - y₁ by abel]
    linarith
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 hinner)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Zamfirescu's almost-everywhere single-valuedness theorem**: for every subset `S` of a
finite-dimensional real inner product space `E` and every additive Haar measure `μ`, the
nearest-point set `nearestPts S x` has at most one element for `μ`-almost every `x`. -/
theorem ae_subsingleton_nearestPts (S : Set E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, (nearestPts S x).Subsingleton :=
  (Metric.lipschitz_infDist_pt S).ae_differentiableAt.mono fun _ hx ↦
    subsingleton_nearestPts_of_differentiableAt_infDist hx

/-- Null-measure formulation of Zamfirescu's theorem: the set of points with more than one nearest
point in `S` has `μ`-measure zero for any additive Haar measure `μ`. -/
theorem measure_not_subsingleton_nearestPts_eq_zero (S : Set E) (μ : Measure E)
    [μ.IsAddHaarMeasure] : μ {x : E | ¬ (nearestPts S x).Subsingleton} = 0 :=
  MeasureTheory.ae_iff.1 (ae_subsingleton_nearestPts S μ)

/-- For every nonempty closed subset `S` of a finite-dimensional real inner product space `E` and
every additive Haar measure `μ`, a unique nearest point in `S` exists for `μ`-almost every `x`. -/
theorem ae_existsUnique_mem_nearestPts_of_isClosed {S : Set E} (hS : S.Nonempty)
    (hcl : IsClosed S) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, ∃! y, y ∈ nearestPts S x := by
  filter_upwards [ae_subsingleton_nearestPts S μ] with x hx
  obtain ⟨y, hy⟩ := nonempty_nearestPts_of_isClosed hS hcl x
  exact ⟨y, hy, fun z hz ↦ hx hz hy⟩

end Zamfirescu

section Witnesses

/-- At `0 ∈ ℝ`, the nearest-point set onto `{-1, 1}` is `{-1, 1}`. -/
theorem nearestPts_pair_neg_one_one_zero : nearestPts ({-1, 1} : Set ℝ) 0 = {-1, 1} := by
  ext y
  simp only [mem_nearestPts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun z hz ↦ ?_⟩⟩
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num [Real.dist_eq]

/-- Multi-valuedness witness: `nearestPts ({-1, 1} : Set ℝ) 0` is not a subsingleton, showing
that Zamfirescu's `∀ᵐ` conclusion cannot be upgraded to `∀` for nonconvex sets. -/
theorem not_subsingleton_nearestPts_pair_neg_one_one_zero :
    ¬ (nearestPts ({-1, 1} : Set ℝ) 0).Subsingleton := by
  intro hsub
  have h1 : (-1 : ℝ) ∈ nearestPts ({-1, 1} : Set ℝ) 0 := by
    rw [nearestPts_pair_neg_one_one_zero]
    simp
  have h2 : (1 : ℝ) ∈ nearestPts ({-1, 1} : Set ℝ) 0 := by
    rw [nearestPts_pair_neg_one_one_zero]
    simp
  have heq : (-1 : ℝ) = 1 := hsub h1 h2
  norm_num at heq

/-- For `x > 0` in `ℝ`, `nearestPts ({-1, 1} : Set ℝ) x = {1}`. -/
theorem nearestPts_pair_neg_one_one_of_pos {x : ℝ} (hx : 0 < x) :
    nearestPts ({-1, 1} : Set ℝ) x = {1} := by
  ext y
  simp only [mem_nearestPts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · have h := hle 1 (Or.inr rfl)
      rw [Real.dist_eq, Real.dist_eq] at h
      rcases abs_cases (x - (-1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (x - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro z (rfl | rfl)
    · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith : 0 < x - (-1)), abs_sub_comm]
      rcases abs_cases (1 - x) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    · exact le_rfl

/-- For `x < 0` in `ℝ`, `nearestPts ({-1, 1} : Set ℝ) x = {-1}`. -/
theorem nearestPts_pair_neg_one_one_of_neg {x : ℝ} (hx : x < 0) :
    nearestPts ({-1, 1} : Set ℝ) x = {-1} := by
  ext y
  simp only [mem_nearestPts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · rfl
    · have h := hle (-1) (Or.inl rfl)
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith : x - 1 < 0)] at h
      rcases abs_cases (x - (-1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro z (rfl | rfl)
    · exact le_rfl
    · rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith : x - 1 < 0)]
      rcases abs_cases (x - (-1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-- The set of points with non-unique nearest points in `{-1, 1} ⊆ ℝ` has Lebesgue measure
zero. -/
theorem volume_not_subsingleton_nearestPts_pair_neg_one_one :
    MeasureTheory.volume {x : ℝ | ¬ (nearestPts ({-1, 1} : Set ℝ) x).Subsingleton} = 0 :=
  measure_not_subsingleton_nearestPts_eq_zero ({-1, 1} : Set ℝ) MeasureTheory.volume

/-- Hypothesis-sharpness witness for closedness: the open interval `(0, 1) ⊆ ℝ` is nonempty and
convex, yet `nearestPts (Set.Ioo (0 : ℝ) 1) 0 = ∅`. -/
theorem nearestPts_Ioo_zero_one_zero : nearestPts (Set.Ioo (0 : ℝ) 1) 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨⟨hy0, hy1⟩, hle⟩ := mem_nearestPts_iff.1 hy
  have hzmem : y / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdist := hle (y / 2) hzmem
  rw [Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg,
    abs_of_pos hy0, abs_of_pos (by linarith)] at hdist
  linarith

/-- Non-degenerate 2D Hilbert-space witness: the coordinate line spanned by the first basis vector
in `EuclideanSpace ℝ (Fin 2)` admits a single-valued metric projection selector. -/
theorem exists_isMetricProj_line_euclideanSpace_fin_two :
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}).toAffineSubspace
    ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMetricProj (A : Set (EuclideanSpace ℝ (Fin 2))) P := by
  intro A
  have : Nonempty A := ⟨⟨0, Submodule.zero_mem _⟩⟩
  have : FiniteDimensional ℝ A.direction := by
    dsimp only [A]
    rw [Submodule.toAffineSubspace_direction]
    infer_instance
  have : CompleteSpace A.direction := FiniteDimensional.completeSpace ℝ A.direction
  obtain ⟨P, hP, _⟩ := exists_isMetricProj_affineSubspace A
  exact ⟨P, hP⟩

end Witnesses

end VariationalAnalysis
