/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import PaperLib.Analysis.MetricGraph.RealTree

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Metric Segments, Generalized Inward Sets, and Semicontinuous Correspondences

This module develops punctured metric segments in pseudometric and metric spaces (building on
`Metric.metricSegment` from `PaperLib.Analysis.MetricGraph.RealTree`), Halpern inward sets and
weakly inward sets in real vector and normed spaces, Maciejewski's generalized inward sets in
pseudometric spaces together with Maciejewski's inclusion theorem
$\overline{I_X(x)} \subseteq \widetilde{I}_X(x)$ in real normed spaces, the generalized-inward
directional distance-drop lemma (both for point distances and nearest-point infimum distances),
Browder's closed-graph theorem and lower semicontinuity of point-to-set distances for upper
hemicontinuous correspondences (`UpperHemicontinuous`), and Hausdorff-continuous correspondences
with continuity of point-to-set distances and closedness of both subspace and ambient graphs. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Metric.puncturedMetricSegment`: punctured metric segment
  $(x, t] = [x, t] \setminus \{x\}$ in a pseudometric space.
* `PaperLib.NormedSpace.inwardSet`: Halpern's inward set $I_X(x)$ in a real vector space.
* `PaperLib.NormedSpace.weaklyInwardSet`: Halpern's weakly inward set $\overline{I_X(x)}$ in a
  topological real vector space.
* `PaperLib.Metric.genInwardSet`: Maciejewski's generalized inward set $\widetilde{I}_X(x)$ in a
  pseudometric space.
* `PaperLib.Metric.IsHausdorffContinuous`: Hausdorff continuity of a set-valued correspondence into
  a pseudometric space with respect to `Metric.hausdorffEDist`.

## Main results

* `PaperLib.Metric.mem_puncturedMetricSegment_iff`, `PaperLib.Metric.puncturedMetricSegment_self`,
  `PaperLib.Metric.puncturedMetricSegment_eq_empty_iff`,
  `PaperLib.Metric.affine_mem_metricSegment`,
  `PaperLib.Metric.affine_mem_puncturedMetricSegment`: characterizations and affine segment
  membership for punctured metric segments.
* `PaperLib.NormedSpace.dist_sub_eq_of_mem_inwardSet`,
  `PaperLib.NormedSpace.exists_ne_dist_sub_eq_of_mem_inwardSet`,
  `PaperLib.NormedSpace.inwardSet_subset_genInwardSet`,
  `PaperLib.NormedSpace.weaklyInwardSet_subset_genInwardSet`: exact outward ray distance identity
  and Maciejewski's inclusion theorem in real normed spaces, with concrete interval evaluations.
* `PaperLib.Metric.exists_ne_dist_le_sub_of_mem_genInwardSet`,
  `PaperLib.Metric.exists_ne_dist_le_sub_infDist_of_mem_genInwardSet`: generalized-inward
  directional distance-drop lemma and its nearest-point infimum-distance corollary.
* `PaperLib.Topology.isClosed_graph_of_upperHemicontinuous`,
  `PaperLib.Topology.lowerSemicontinuous_infDist_of_upperHemicontinuous`: Browder's closed-graph
  theorem in regular targets and lower semicontinuity of $x \mapsto d(\iota(x), F(x))$ for upper
  hemicontinuous correspondences.
* `PaperLib.Metric.isHausdorffContinuous_of_hausdorffDist_le_mul`,
  `PaperLib.Metric.IsHausdorffContinuous.continuous_infDist`,
  `PaperLib.Metric.IsHausdorffContinuous.lowerSemicontinuous_infDist`,
  `PaperLib.Metric.IsHausdorffContinuous.isClosed_graph`,
  `PaperLib.Metric.IsHausdorffContinuous.isClosed_ambientGraph`: Lipschitz criterion, continuity and
  lower semicontinuity of point-to-set distances, and closedness of subspace and ambient graphs for
  Hausdorff-continuous correspondences, together with step-map counterexamples.

## References

* F. E. Browder, *The fixed point theory of multi-valued mappings in topological vector spaces*,
  *Math. Ann.* **177** (1968), 283–301, doi:10.1007/bf01350721.
* B. R. Halpern, *Fixed point theorems for set-valued maps in infinite dimensional spaces*,
  *Math. Ann.* **189** (1970), 87–98, doi:10.1007/bf01350295.
* J. Caristi, *Fixed point theorems for mappings satisfying inwardness conditions*,
  *Trans. Amer. Math. Soc.* **215** (1976), 241–251, doi:10.1090/s0002-9947-1976-0394329-4.
* K. Deimling, *Nonlinear Functional Analysis*, Springer, 1985, ISBN 978-3-662-00549-1,
  doi:10.1007/978-3-662-00547-7.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990, ISBN 978-0-521-38289-2, doi:10.1017/cbo9780511526152.
* A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, 2003, ISBN 978-1-441-91805-5,
  doi:10.1007/978-0-387-21593-8.
* M. Maciejewski, *Inward contractions on metric spaces*, *J. Math. Anal. Appl.* **330** (2007),
  1207–1219, doi:10.1016/j.jmaa.2006.08.025.
* L. Pasicki, *A short proof of the Caristi theorem*, *Topology Appl.* **158** (2011), 269–273,
  doi:10.1016/j.topol.2010.11.001.
* Lech Pasicki, *Contractions, inwardness, tool theorems*, arXiv:2104.12393 (2021) (source
  licensed under CC0 1.0).

## Tags

metric segment, inward set, weakly inward set, generalized inward set, upper hemicontinuous,
Hausdorff continuous, closed graph
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib

/-! ### Punctured Metric Segments -/

namespace Metric

section MetricSegment

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The punctured metric segment $(x, t] := [x, t] \setminus \{x\}$ between two points $x, t$ in a
pseudometric space. -/
@[expose]
def puncturedMetricSegment (x t : Y) : Set Y :=
  _root_.Metric.metricSegment Y x t \ {x}

/-- Membership characterization for `PaperLib.Metric.puncturedMetricSegment`. -/
@[simp, grind =]
lemma mem_puncturedMetricSegment_iff {x t s : Y} :
    s ∈ puncturedMetricSegment x t ↔ dist x s + dist s t = dist x t ∧ s ≠ x :=
  Iff.rfl

/-- Every punctured metric segment $(x, t]$ is contained in the metric segment $[x, t]$. -/
lemma puncturedMetricSegment_subset_metricSegment (x t : Y) :
    puncturedMetricSegment x t ⊆ _root_.Metric.metricSegment Y x t :=
  Set.sdiff_subset

/-- A point on the metric segment $[x, t]$ distinct from $x$ lies in the punctured metric segment
$(x, t]$. -/
lemma mem_puncturedMetricSegment_of_mem_metricSegment {x t s : Y}
    (hs : s ∈ _root_.Metric.metricSegment Y x t) (hsx : s ≠ x) :
    s ∈ puncturedMetricSegment x t :=
  ⟨hs, hsx⟩

/-- The left endpoint $x$ never belongs to the punctured metric segment $(x, t]$. -/
lemma left_notMem_puncturedMetricSegment (x t : Y) : x ∉ puncturedMetricSegment x t :=
  fun h ↦ h.2 rfl

/-- The right endpoint $t$ belongs to the punctured metric segment $(x, t]$ if and only if
$t \ne x$. -/
lemma right_mem_puncturedMetricSegment_iff {x t : Y} :
    t ∈ puncturedMetricSegment x t ↔ t ≠ x := by
  simp

/-- In a metric space, the punctured metric segment $(x, x]$ is empty. -/
@[simp]
theorem puncturedMetricSegment_self {Z : Type*} [MetricSpace Z] (x : Z) :
    puncturedMetricSegment x x = ∅ := by
  ext s
  simp only [mem_puncturedMetricSegment_iff, dist_self, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hdist hsx
  have h1 : 0 ≤ dist x s := dist_nonneg
  have h2 : 0 ≤ dist s x := dist_nonneg
  exact hsx (dist_eq_zero.mp (by linarith)).symm

/-- In a metric space, the punctured metric segment $(x, t]$ is empty if and only if $t = x$. -/
@[simp]
theorem puncturedMetricSegment_eq_empty_iff {Z : Type*} [MetricSpace Z] {x t : Z} :
    puncturedMetricSegment x t = ∅ ↔ t = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ puncturedMetricSegment_self x⟩
  by_contra htx
  have ht : t ∈ puncturedMetricSegment x t := right_mem_puncturedMetricSegment_iff.mpr htx
  rw [h] at ht
  exact ht

end MetricSegment

section NormedSegment

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every affine convex combination $x + \mu (t - x)$ with $\mu \in [0, 1]$ lies on the metric
segment $[x, t]$ in any real seminormed space. -/
theorem affine_mem_metricSegment {x t : E} {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    x + μ • (t - x) ∈ _root_.Metric.metricSegment E x t := by
  rw [_root_.Metric.mem_metricSegment_iff]
  have h1 : dist x (x + μ • (t - x)) = μ * ‖t - x‖ := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hμ.1]
  have h2 : dist (x + μ • (t - x)) t = (1 - μ) * ‖t - x‖ := by
    rw [dist_eq_norm]
    have hvec : x + μ • (t - x) - t = (μ - 1) • (t - x) := by
      rw [sub_smul, one_smul]
      abel
    rw [hvec, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hμ.2), neg_sub]
  have h3 : dist x t = ‖t - x‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  rw [h1, h2, h3]
  ring

/-- Every affine combination $x + \mu (t - x)$ with $\mu \in (0, 1]$ and $t \ne x$ lies in the
punctured metric segment $(x, t]$ in any real seminormed space. -/
theorem affine_mem_puncturedMetricSegment {x t : E} {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1)
    (htx : t ≠ x) :
    x + μ • (t - x) ∈ puncturedMetricSegment x t := by
  refine ⟨affine_mem_metricSegment ⟨hμ.1.le, hμ.2⟩, fun h ↦ ?_⟩
  have hsmul : μ • (t - x) = 0 := by simpa using congrArg (· - x) h
  rcases smul_eq_zero.mp hsmul with h0 | hsub
  · exact hμ.1.ne' h0
  · exact htx (sub_eq_zero.mp hsub)

end NormedSegment

end Metric

/-! ### Halpern Inward Sets, Weakly Inward Sets, and Generalized Inward Sets -/

namespace NormedSpace

section InwardModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Halpern inward set $I_X(x) := \{x + \lambda (z - x) \mid z \in X,\, \lambda \ge 1\}$ of
a subset $X$ at a point $x$ in a real module. -/
@[expose]
def inwardSet (X : Set E) (x : E) : Set E :=
  {y : E | ∃ z ∈ X, ∃ lam : ℝ, 1 ≤ lam ∧ y = x + lam • (z - x)}

/-- Membership characterization for `PaperLib.NormedSpace.inwardSet`. -/
@[grind =]
lemma mem_inwardSet_iff {X : Set E} {x y : E} :
    y ∈ inwardSet X x ↔ ∃ z ∈ X, ∃ lam : ℝ, 1 ≤ lam ∧ y = x + lam • (z - x) :=
  Iff.rfl

/-- If $x \in X$, then $x$ belongs to its own Halpern inward set $I_X(x)$. -/
lemma self_mem_inwardSet {X : Set E} {x : E} (hx : x ∈ X) : x ∈ inwardSet X x :=
  ⟨x, hx, 1, le_rfl, by simp⟩

/-- Every subset $X$ is contained in its Halpern inward set $I_X(x)$ at any point $x$. -/
lemma subset_inwardSet {X : Set E} {x : E} : X ⊆ inwardSet X x :=
  fun z hz ↦ ⟨z, hz, 1, le_rfl, by simp⟩

/-- Monotonicity of Halpern inward sets under subset inclusion. -/
@[gcongr]
lemma inwardSet_mono {X₁ X₂ : Set E} (hX : X₁ ⊆ X₂) (x : E) :
    inwardSet X₁ x ⊆ inwardSet X₂ x :=
  fun _ ⟨z, hz, lam, hlam, hy⟩ ↦ ⟨z, hX hz, lam, hlam, hy⟩

/-- If $y = x + \lambda (z - x)$ and $y \ne x$, then necessarily $z \ne x$. -/
lemma ne_of_eq_add_smul {x y z : E} {lam : ℝ} (hy : y = x + lam • (z - x)) (hyx : y ≠ x) :
    z ≠ x := by
  rintro rfl
  simp [hy] at hyx

end InwardModule

section WeaklyInward

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The weakly inward set $\overline{I_X(x)}$ of a subset $X$ at a point $x$ in a topological
real module. -/
@[expose]
def weaklyInwardSet (X : Set E) (x : E) : Set E :=
  closure (inwardSet X x)

/-- Membership characterization for `PaperLib.NormedSpace.weaklyInwardSet`. -/
@[simp, grind =]
lemma mem_weaklyInwardSet_iff {X : Set E} {x y : E} :
    y ∈ weaklyInwardSet X x ↔ y ∈ closure (inwardSet X x) :=
  Iff.rfl

/-- Every Halpern inward set $I_X(x)$ is contained in the weakly inward set $\overline{I_X(x)}$. -/
lemma inwardSet_subset_weaklyInwardSet {X : Set E} {x : E} :
    inwardSet X x ⊆ weaklyInwardSet X x :=
  subset_closure

/-- If $x \in X$, then $x$ belongs to its weakly inward set $\overline{I_X(x)}$. -/
lemma self_mem_weaklyInwardSet {X : Set E} {x : E} (hx : x ∈ X) : x ∈ weaklyInwardSet X x :=
  inwardSet_subset_weaklyInwardSet (self_mem_inwardSet hx)

/-- Every subset $X$ is contained in its weakly inward set $\overline{I_X(x)}$ at any point $x$. -/
lemma subset_weaklyInwardSet {X : Set E} {x : E} : X ⊆ weaklyInwardSet X x :=
  subset_inwardSet.trans inwardSet_subset_weaklyInwardSet

/-- Monotonicity of weakly inward sets under subset inclusion. -/
@[gcongr]
lemma weaklyInwardSet_mono {X₁ X₂ : Set E} (hX : X₁ ⊆ X₂) (x : E) :
    weaklyInwardSet X₁ x ⊆ weaklyInwardSet X₂ x :=
  closure_mono (inwardSet_mono hX x)

/-- Every weakly inward set $\overline{I_X(x)}$ is closed. -/
lemma isClosed_weaklyInwardSet (X : Set E) (x : E) : IsClosed (weaklyInwardSet X x) :=
  isClosed_closure

end WeaklyInward

section InwardNormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an outward ray $y = x + \lambda (z - x)$ with $\lambda \ge 1$, the distances satisfy the
exact identity $d(y, z) = d(y, x) - d(z, x)$. -/
theorem dist_sub_eq_of_mem_inwardSet {x y z : E} {lam : ℝ} (hlam : 1 ≤ lam)
    (hy : y = x + lam • (z - x)) :
    dist y z = dist y x - dist z x := by
  subst hy
  have h1 : dist (x + lam • (z - x)) z = (lam - 1) * ‖z - x‖ := by
    rw [dist_eq_norm]
    have hvec : x + lam • (z - x) - z = (lam - 1) • (z - x) := by
      rw [sub_smul, one_smul]
      abel
    rw [hvec, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam)]
  have h2 : dist (x + lam • (z - x)) x = lam * ‖z - x‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans hlam)]
  have h3 : dist z x = ‖z - x‖ := dist_eq_norm z x
  rw [h1, h2, h3]
  ring

/-- If $y \in I_X(x)$ and $y \ne x$, there exists $z \in X$ with $z \ne x$ and
$d(y, z) = d(y, x) - d(z, x)$. -/
theorem exists_ne_dist_sub_eq_of_mem_inwardSet {X : Set E} {x y : E}
    (hy : y ∈ inwardSet X x) (hyx : y ≠ x) :
    ∃ z ∈ X, z ≠ x ∧ dist y z = dist y x - dist z x := by
  rcases mem_inwardSet_iff.mp hy with ⟨z, hzX, lam, hlam, heq⟩
  exact ⟨z, hzX, ne_of_eq_add_smul heq hyx, dist_sub_eq_of_mem_inwardSet hlam heq⟩

end InwardNormed

end NormedSpace

namespace Metric

section GenInward

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Maciejewski's generalized inward set $\widetilde{I}_X(x)$ of a subset $X \subseteq Y$ at a
point $x \in Y$ in a pseudometric space, consisting of $x$ together with all points $t \in Y$
such that for every $\beta > 0$ there exist $s \in (x, t]$ and $z \in X$ with
$d(z, s) \le \beta d(x, s)$. -/
@[expose]
def genInwardSet (X : Set Y) (x : Y) : Set Y :=
  {t : Y | t = x ∨ ∀ β > 0, ∃ s ∈ puncturedMetricSegment x t, ∃ z ∈ X, dist z s ≤ β * dist x s}

/-- Membership characterization for `PaperLib.Metric.genInwardSet`. -/
@[grind =]
lemma mem_genInwardSet_iff {X : Set Y} {x t : Y} :
    t ∈ genInwardSet X x ↔
      t = x ∨ ∀ β > 0, ∃ s ∈ puncturedMetricSegment x t, ∃ z ∈ X, dist z s ≤ β * dist x s :=
  Iff.rfl

/-- The base point $x$ always belongs to the generalized inward set $\widetilde{I}_X(x)$. -/
lemma self_mem_genInwardSet {X : Set Y} {x : Y} : x ∈ genInwardSet X x :=
  Or.inl rfl

/-- Every subset $X$ is contained in its generalized inward set $\widetilde{I}_X(x)$ at any point
$x$. -/
theorem subset_genInwardSet {X : Set Y} {x : Y} : X ⊆ genInwardSet X x := by
  intro t htX
  by_cases htx : t = x
  · exact Or.inl htx
  · right
    intro β hβ
    refine ⟨t, right_mem_puncturedMetricSegment_iff.mpr htx, t, htX, ?_⟩
    rw [dist_self]
    exact mul_nonneg hβ.le dist_nonneg

/-- Monotonicity of generalized inward sets under subset inclusion. -/
@[gcongr]
lemma genInwardSet_mono {X₁ X₂ : Set Y} (hX : X₁ ⊆ X₂) (x : Y) :
    genInwardSet X₁ x ⊆ genInwardSet X₂ x := by
  intro t ht
  rcases mem_genInwardSet_iff.mp ht with rfl | hforall
  · exact self_mem_genInwardSet
  · right
    intro β hβ
    obtain ⟨s, hs, z, hz, hdist⟩ := hforall β hβ
    exact ⟨s, hs, z, hX hz, hdist⟩

/-- In a metric space, the generalized inward set of the singleton $\{x\}$ at $x$ is $\{x\}$. -/
@[simp]
theorem genInwardSet_singleton_self {Z : Type*} [MetricSpace Z] (x : Z) :
    genInwardSet ({x} : Set Z) x = {x} := by
  ext t
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ self_mem_genInwardSet⟩
  rcases mem_genInwardSet_iff.mp ht with rfl | hforall
  · rfl
  · by_contra
    obtain ⟨s, hs, y, hy, hdist⟩ := hforall (1 / 2) (by norm_num)
    rw [Set.mem_singleton_iff] at hy
    rw [hy] at hdist
    have hdxs : 0 < dist x s := dist_pos.mpr (mem_puncturedMetricSegment_iff.mp hs).2.symm
    linarith

end GenInward

end Metric

/-! ### Maciejewski's Inclusion Lemma and Concrete Benchmarks -/

namespace NormedSpace

/-- Every Halpern inward point lies in Maciejewski's generalized inward set in any real seminormed
space: $I_X(x) \subseteq \widetilde{I}_X(x)$. -/
theorem inwardSet_subset_genInwardSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {x : E} :
    inwardSet X x ⊆ Metric.genInwardSet X x := by
  intro y hy
  by_cases hyx : y = x
  · exact Or.inl hyx
  · rcases mem_inwardSet_iff.mp hy with ⟨z, hzX, lam, hlam, rfl⟩
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hμ : lam⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hlam_pos.le, inv_le_one_of_one_le₀ hlam⟩
    have hz_eq : z = x + lam⁻¹ • ((x + lam • (z - x)) - x) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      abel
    have hseg : z ∈ Metric.puncturedMetricSegment x (x + lam • (z - x)) := by
      refine ⟨?_, ne_of_eq_add_smul rfl hyx⟩
      have hseg0 := Metric.affine_mem_metricSegment (x := x) (t := x + lam • (z - x)) hμ
      rwa [← hz_eq] at hseg0
    right
    intro β hβ
    refine ⟨z, hseg, z, hzX, ?_⟩
    rw [dist_self]
    exact mul_nonneg hβ.le dist_nonneg

/-- Maciejewski's inclusion theorem: in any real normed space, the weakly inward set is contained
in the generalized inward set, $\overline{I_X(x)} \subseteq \widetilde{I}_X(x)$. -/
theorem weaklyInwardSet_subset_genInwardSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {x : E} :
    weaklyInwardSet X x ⊆ Metric.genInwardSet X x := by
  intro t ht
  by_cases htx : t = x
  · exact Or.inl htx
  · right
    intro β hβ
    have hdt : 0 < dist x t := dist_pos.mpr (Ne.symm htx)
    obtain ⟨y, hyI, hty⟩ :=
      _root_.Metric.mem_closure_iff.mp ht (β * dist x t) (mul_pos hβ hdt)
    rcases mem_inwardSet_iff.mp hyI with ⟨z, hzX, lam, hlam, hy_eq⟩
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hμ : lam⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨inv_pos.mpr hlam_pos, inv_le_one_of_one_le₀ hlam⟩
    let s : E := x + lam⁻¹ • (t - x)
    have hs : s ∈ Metric.puncturedMetricSegment x t :=
      Metric.affine_mem_puncturedMetricSegment hμ htx
    have hz_eq : z = x + lam⁻¹ • (y - x) := by
      rw [hy_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      abel
    have hdzs : dist z s = lam⁻¹ * dist y t := by
      have hsub : z - s = lam⁻¹ • (y - t) := by
        rw [hz_eq]
        dsimp [s]
        have hdiff : (x + lam⁻¹ • (y - x)) - (x + lam⁻¹ • (t - x)) =
            lam⁻¹ • (y - x) - lam⁻¹ • (t - x) := by abel
        rw [hdiff, ← smul_sub]
        congr 1
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le),
        dist_eq_norm]
    have hdxs : dist x s = lam⁻¹ * dist x t := by
      dsimp [s]
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), dist_eq_norm, norm_sub_rev]
    refine ⟨s, hs, z, hzX, ?_⟩
    rw [hdzs, hdxs]
    have hyt : dist y t ≤ β * dist x t := by
      rw [dist_comm]
      exact hty.le
    calc
      lam⁻¹ * dist y t ≤ lam⁻¹ * (β * dist x t) :=
        mul_le_mul_of_nonneg_left hyt (inv_nonneg.mpr hlam_pos.le)
      _ = β * (lam⁻¹ * dist x t) := by ring

/-- Concrete real benchmark: the Halpern inward set of $[0, 1]$ at $0$ is $[0, \infty)$. -/
theorem inwardSet_Icc_zero : inwardSet (Set.Icc (0 : ℝ) 1) 0 = Set.Ici 0 := by
  ext y
  simp only [mem_inwardSet_iff, Set.mem_Icc, smul_eq_mul, sub_zero, zero_add, Set.mem_Ici]
  constructor
  · rintro ⟨z, ⟨hz0, _⟩, lam, hlam, rfl⟩
    exact mul_nonneg (zero_le_one.trans hlam) hz0
  · intro hy
    rcases le_or_gt y 1 with hy1 | hy1
    · exact ⟨y, ⟨hy, hy1⟩, 1, le_rfl, (one_mul y).symm⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy1.le, (mul_one y).symm⟩

/-- Concrete real benchmark: the Halpern inward set of $[0, 1]$ at $1$ is $(-\infty, 1]$. -/
theorem inwardSet_Icc_one : inwardSet (Set.Icc (0 : ℝ) 1) 1 = Set.Iic 1 := by
  ext y
  simp only [mem_inwardSet_iff, Set.mem_Icc, smul_eq_mul, Set.mem_Iic]
  constructor
  · rintro ⟨z, ⟨_, hz1⟩, lam, hlam, rfl⟩
    have hle : lam * (z - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hlam) (sub_nonpos.mpr hz1)
    linarith
  · intro hy
    rcases le_or_gt 0 y with hy0 | hy0
    · exact ⟨y, ⟨hy0, hy⟩, 1, le_rfl, by ring⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1 - y, by linarith, by ring⟩

/-- Concrete real benchmark: the weakly inward set of $[0, 1]$ at $0$ is $[0, \infty)$. -/
theorem weaklyInwardSet_Icc_zero : weaklyInwardSet (Set.Icc (0 : ℝ) 1) 0 = Set.Ici 0 := by
  change closure (inwardSet (Set.Icc (0 : ℝ) 1) 0) = Set.Ici 0
  rw [inwardSet_Icc_zero, isClosed_Ici.closure_eq]

end NormedSpace

namespace Metric

/-- Concrete real benchmark: Maciejewski's generalized inward set of $[0, 1]$ at $0$ equals
$[0, \infty)$. -/
theorem genInwardSet_Icc_zero : genInwardSet (Set.Icc (0 : ℝ) 1) 0 = Set.Ici 0 := by
  ext t
  constructor
  · intro ht
    by_contra ht0
    rw [Set.mem_Ici, not_le] at ht0
    rcases mem_genInwardSet_iff.mp ht with rfl | hforall
    · exact lt_irrefl (0 : ℝ) ht0
    · obtain ⟨s, hs, z, hzIcc, hdist⟩ := hforall (1 / 2) (by norm_num)
      rcases mem_puncturedMetricSegment_iff.mp hs with ⟨hseg, hs0⟩
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg,
        abs_neg] at hseg
      have hs_nonpos : s ≤ 0 := by
        by_contra hpos
        push Not at hpos
        rw [abs_of_neg ht0, abs_of_pos hpos, abs_of_pos (by linarith)] at hseg
        linarith
      have hs_neg : s < 0 := lt_of_le_of_ne hs_nonpos hs0
      have hzs : dist z s = z - s := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hzIcc.1, hs_neg])]
      have h0s : dist (0 : ℝ) s = -s := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_neg hs_neg]
      rw [hzs, h0s] at hdist
      linarith [hzIcc.1]
  · intro ht
    rw [← NormedSpace.inwardSet_Icc_zero] at ht
    exact NormedSpace.inwardSet_subset_genInwardSet ht

/-- Concrete real benchmark: $-1$ does not belong to Maciejewski's generalized inward set of
$[0, 1]$ at $0$. -/
theorem neg_one_notMem_genInwardSet_Icc_zero :
    (-1 : ℝ) ∉ genInwardSet (Set.Icc (0 : ℝ) 1) 0 := by
  rw [genInwardSet_Icc_zero]
  norm_num

/-! ### Generalized-Inward Directional Distance Drop -/

section GenInwardDrop

variable {Y : Type*} [MetricSpace Y]

/-- Generalized-inward directional distance-drop lemma: if $t \in \widetilde{I}_X(x)$ with
$t \ne x$ in a metric space and $\varepsilon > 0$, then there exists $z \in X$ with $z \ne x$ and
$(1 - \varepsilon)\, d(x, z) \le d(x, t) - d(z, t)$. -/
theorem exists_ne_dist_le_sub_of_mem_genInwardSet {X : Set Y} {x t : Y}
    (ht : t ∈ genInwardSet X x) (htx : t ≠ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ X, z ≠ x ∧ (1 - ε) * dist x z ≤ dist x t - dist z t := by
  have hforall := (mem_genInwardSet_iff.mp ht).resolve_left htx
  let β : ℝ := ε / (2 + ε)
  have hden_pos : 0 < 2 + ε := by linarith
  have hβ_pos : 0 < β := div_pos hε hden_pos
  have hone_sub_β : 1 - β = 2 / (2 + ε) := by
    dsimp [β]
    field_simp
    ring
  have hone_sub_β_pos : 0 < 1 - β := by
    rw [hone_sub_β]
    exact div_pos two_pos hden_pos
  have htwo_β : 2 * β = ε * (1 - β) := by
    dsimp [β]
    field_simp
    ring
  obtain ⟨s, hs, z, hzX, hzs⟩ := hforall β hβ_pos
  rcases mem_puncturedMetricSegment_iff.mp hs with ⟨hseg, hsx⟩
  have hdxs_pos : 0 < dist x s := dist_pos.mpr hsx.symm
  have htri_s : dist x s ≤ dist x z + dist z s := dist_triangle x z s
  have hxs_le : (1 - β) * dist x s ≤ dist x z := by
    nlinarith
  have hxz_pos : 0 < dist x z :=
    lt_of_lt_of_le (mul_pos hone_sub_β_pos hdxs_pos) hxs_le
  have hzx : z ≠ x := (dist_pos.mp hxz_pos).symm
  have hdrop_s : dist x z + dist z t - dist x t ≤ 2 * dist z s := by
    have h1 : dist x z ≤ dist x s + dist s z := dist_triangle x s z
    have h2 : dist z t ≤ dist z s + dist s t := dist_triangle z s t
    rw [dist_comm s z] at h1
    linarith
  have hdrop : dist x z + dist z t - dist x t ≤ ε * dist x z := by
    calc
      dist x z + dist z t - dist x t ≤ 2 * dist z s := hdrop_s
      _ ≤ 2 * (β * dist x s) := by linarith
      _ = (2 * β) * dist x s := by ring
      _ = ε * ((1 - β) * dist x s) := by rw [htwo_β]; ring
      _ ≤ ε * dist x z := mul_le_mul_of_nonneg_left hxs_le hε.le
  exact ⟨z, hzX, hzx, by linarith⟩

/-- Nearest-point corollary of the generalized-inward distance-drop lemma: if
$t \in C \cap \widetilde{I}_X(x)$ with $t \ne x$ attains $d(x, t) = d(x, C)$, then for every
$\varepsilon > 0$ there exists $z \in X$ with $z \ne x$ and
$(1 - \varepsilon)\, d(x, z) \le d(x, C) - d(z, C)$. -/
theorem exists_ne_dist_le_sub_infDist_of_mem_genInwardSet {X C : Set Y} {x t : Y}
    (ht : t ∈ genInwardSet X x) (htx : t ≠ x) (htC : t ∈ C)
    (hmin : dist x t = _root_.Metric.infDist x C) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ X, z ≠ x ∧
      (1 - ε) * dist x z ≤ _root_.Metric.infDist x C - _root_.Metric.infDist z C := by
  obtain ⟨z, hzX, hzx, hineq⟩ := exists_ne_dist_le_sub_of_mem_genInwardSet ht htx hε
  have hzt : _root_.Metric.infDist z C ≤ dist z t := _root_.Metric.infDist_le_dist_of_mem htC
  refine ⟨z, hzX, hzx, ?_⟩
  linarith

end GenInwardDrop

end Metric

/-! ### Upper Hemicontinuous and Hausdorff-Continuous Correspondences -/

namespace Topology

/-- Browder's closed-graph theorem: an upper hemicontinuous correspondence with closed values in a
regular topological space has a closed graph in $X \times Y$. -/
theorem isClosed_graph_of_upperHemicontinuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace Y] {F : X → Set Y} (hF : UpperHemicontinuous F)
    (hclosed : ∀ x, IsClosed (F x)) :
    IsClosed {p : X × Y | p.2 ∈ F p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  have hy_notMem : y ∉ F x := hxy
  obtain ⟨V, hV, W, hW, hdisj⟩ :=
    Filter.disjoint_iff.mp (RegularSpace.regular (hclosed x) hy_notMem)
  obtain ⟨V₀, hV₀o, hFV₀, hV₀V⟩ := mem_nhdsSet_iff_exists.mp hV
  have hU : {z : X | F z ⊆ V} ∈ nhds x :=
    Filter.mem_of_superset (upperHemicontinuous_iff_forall_isOpen.mp hF x V₀ hV₀o hFV₀)
      fun _ hz ↦ hz.trans hV₀V
  have hmem : {z : X | F z ⊆ V} ×ˢ W ∈ nhds (x, y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU hW
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨z, w⟩ ⟨hzU, hwW⟩ hwFz
  exact hdisj.notMem_of_mem_left (hzU hwFz) hwW

/-- If $F : X \to \mathcal{P}(Y)$ is upper hemicontinuous with nonempty values in a pseudometric
space $Y$ and $\iota : X \to Y$ is continuous, then $x \mapsto d(\iota(x), F(x))$ is lower
semicontinuous. -/
theorem lowerSemicontinuous_infDist_of_upperHemicontinuous {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {ι : X → Y} {F : X → Set Y}
    (hF : UpperHemicontinuous F) (hι : Continuous ι) (hne : ∀ x, (F x).Nonempty) :
    LowerSemicontinuous (fun x : X ↦ _root_.Metric.infDist (ι x) (F x)) := by
  intro x r hr
  set d : ℝ := _root_.Metric.infDist (ι x) (F x)
  let ε : ℝ := (d - r) / 3
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  let V : Set Y := ⋃ w ∈ F x, _root_.Metric.ball w ε
  have hVo : IsOpen V := isOpen_biUnion fun _ _ ↦ _root_.Metric.isOpen_ball
  have hFV : F x ⊆ V := fun w hw ↦ Set.mem_biUnion hw (_root_.Metric.mem_ball_self hε)
  have hF_ev : ∀ᶠ z in nhds x, F z ⊆ V :=
    upperHemicontinuous_iff_forall_isOpen.mp hF x V hVo hFV
  have hι_ev : ∀ᶠ z in nhds x, dist (ι z) (ι x) < ε :=
    hι.continuousAt (_root_.Metric.ball_mem_nhds (ι x) hε)
  filter_upwards [hF_ev, hι_ev] with z hzV hzι
  have hle : r + ε ≤ _root_.Metric.infDist (ι z) (F z) := by
    refine (_root_.Metric.le_infDist (hne z)).mpr fun u huFz ↦ ?_
    obtain ⟨w, hwFx, huw⟩ := Set.mem_iUnion₂.mp (hzV huFz)
    have hdw : d ≤ dist (ι x) w := _root_.Metric.infDist_le_dist_of_mem hwFx
    have huw' : dist w u < ε := by simpa [_root_.Metric.mem_ball, dist_comm] using huw
    have hzx' : dist (ι x) (ι z) < ε := by simpa [dist_comm] using hzι
    have htri : dist (ι x) w ≤ dist (ι x) (ι z) + dist (ι z) u + dist u w := by
      linarith [dist_triangle (ι x) (ι z) w, dist_triangle (ι z) u w]
    have huw'' : dist u w < ε := by simpa [dist_comm] using huw'
    dsimp [ε] at *
    linarith
  linarith

end Topology

namespace Metric

section HausdorffContinuous

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A set-valued correspondence $F : X \to \mathcal{P}(Y)$ from a topological space to a
pseudometric space is Hausdorff-continuous (`PaperLib.Metric.IsHausdorffContinuous`) if for every
$x \in X$ and $\varepsilon > 0$, `Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε` holds
eventually along $\mathcal{N}(x)$. -/
@[expose]
def IsHausdorffContinuous (F : X → Set Y) : Prop :=
  ∀ x : X, ∀ ε > 0, ∀ᶠ z in nhds x,
    _root_.Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε

/-- Unfolding characterization of `PaperLib.Metric.IsHausdorffContinuous`. -/
@[grind =]
lemma isHausdorffContinuous_iff {F : X → Set Y} :
    IsHausdorffContinuous F ↔
      ∀ x : X, ∀ ε > 0, ∀ᶠ z in nhds x,
        _root_.Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε :=
  Iff.rfl

/-- Extensionality under pointwise equality of correspondences for `IsHausdorffContinuous`. -/
theorem IsHausdorffContinuous.congr {F G : X → Set Y} (hF : IsHausdorffContinuous F)
    (hFG : ∀ x, F x = G x) : IsHausdorffContinuous G := by
  intro x ε hε
  simpa only [hFG] using hF x ε hε

/-- Any constant correspondence $x \mapsto S$ is Hausdorff-continuous. -/
theorem isHausdorffContinuous_const (S : Set Y) :
    IsHausdorffContinuous (fun _ : X ↦ S) := by
  intro x ε hε
  filter_upwards with _
  simp [hε]

end HausdorffContinuous

section HausdorffLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Any Lipschitz-type Hausdorff bound $d_H(F(x), F(z)) \le \alpha \, d(x, z)$ (with finite
extended Hausdorff distances, for any $\alpha \in \mathbb{R}$ including $\alpha \le 0$) implies
that $F$ is Hausdorff-continuous. -/
theorem isHausdorffContinuous_of_hausdorffDist_le_mul {F : X → Set Y} {α : ℝ}
    (hF : ∀ x z, _root_.Metric.hausdorffEDist (F x) (F z) ≠ ⊤ ∧
      _root_.Metric.hausdorffDist (F x) (F z) ≤ α * dist x z) :
    IsHausdorffContinuous F := by
  intro x ε hε
  let c : ℝ := max α 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
  have hαc : α ≤ c := le_max_left α 1
  have hball : _root_.Metric.ball x (ε / c) ∈ nhds x :=
    _root_.Metric.ball_mem_nhds x (div_pos hε hc_pos)
  refine Filter.mem_of_superset hball fun z hz ↦ ?_
  have hdxz : dist z x < ε / c := _root_.Metric.mem_ball.mp hz
  have hfin : _root_.Metric.hausdorffEDist (F z) (F x) ≠ ⊤ := (hF z x).1
  have hdist_lt : _root_.Metric.hausdorffDist (F z) (F x) < ε := by
    calc
      _root_.Metric.hausdorffDist (F z) (F x) ≤ α * dist z x := (hF z x).2
      _ ≤ c * dist z x := mul_le_mul_of_nonneg_right hαc dist_nonneg
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hdxz hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  change _root_.Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε
  rw [← ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
  exact hdist_lt

end HausdorffLipschitz

section HausdorffContinuousTheorems

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

private lemma infDist_lt_infDist_add_of_hausdorffEDist_lt {a b : Y} {A B : Set Y} {δ : ℝ}
    (hδ : 0 < δ) (hA : A.Nonempty) (hAB : _root_.Metric.hausdorffEDist A B < ENNReal.ofReal δ)
    (hab : dist a b < δ) :
    _root_.Metric.infDist b B < _root_.Metric.infDist a A + 3 * δ := by
  have hlt : _root_.Metric.infDist a A < _root_.Metric.infDist a A + δ := lt_add_of_pos_right _ hδ
  obtain ⟨w, hwA, haw⟩ := (_root_.Metric.infDist_lt_iff hA).mp hlt
  obtain ⟨u, huB, hwu⟩ := _root_.Metric.exists_edist_lt_of_hausdorffEDist_lt hwA hAB
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hwu
  have hbu : _root_.Metric.infDist b B ≤ dist b u := _root_.Metric.infDist_le_dist_of_mem huB
  have hba : dist b a < δ := by simpa [dist_comm] using hab
  have htri : dist b u ≤ dist b a + dist a w + dist w u := by
    linarith [dist_triangle b a u, dist_triangle a w u]
  linarith

/-- If $F : X \to \mathcal{P}(Y)$ is Hausdorff-continuous with nonempty values in a pseudometric
space $Y$ and $\iota : X \to Y$ is continuous, then $x \mapsto d(\iota(x), F(x))$ is continuous. -/
theorem IsHausdorffContinuous.continuous_infDist {ι : X → Y} {F : X → Set Y}
    (hF : IsHausdorffContinuous F) (hι : Continuous ι) (hne : ∀ x, (F x).Nonempty) :
    Continuous (fun x : X ↦ _root_.Metric.infDist (ι x) (F x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [_root_.Metric.continuousAt_iff']
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hι_ev : ∀ᶠ z in nhds x, dist (ι z) (ι x) < δ :=
    hι.continuousAt (_root_.Metric.ball_mem_nhds (ι x) hδ)
  filter_upwards [hF x δ hδ, hι_ev] with z hFz hιz
  have hFxFz : _root_.Metric.hausdorffEDist (F x) (F z) < ENNReal.ofReal δ := by
    simpa [_root_.Metric.hausdorffEDist_comm] using hFz
  have hup : _root_.Metric.infDist (ι z) (F z) < _root_.Metric.infDist (ι x) (F x) + ε := by
    have h := infDist_lt_infDist_add_of_hausdorffEDist_lt hδ (hne x) hFxFz
      (by simpa [dist_comm] using hιz)
    dsimp [δ] at h
    linarith
  have hlow : _root_.Metric.infDist (ι x) (F x) < _root_.Metric.infDist (ι z) (F z) + ε := by
    have h := infDist_lt_infDist_add_of_hausdorffEDist_lt hδ (hne z) hFz hιz
    dsimp [δ] at h
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- If $F : X \to \mathcal{P}(Y)$ is Hausdorff-continuous with nonempty values in a pseudometric
space $Y$ and $\iota : X \to Y$ is continuous, then $x \mapsto d(\iota(x), F(x))$ is lower
semicontinuous. -/
theorem IsHausdorffContinuous.lowerSemicontinuous_infDist {ι : X → Y} {F : X → Set Y}
    (hF : IsHausdorffContinuous F) (hι : Continuous ι) (hne : ∀ x, (F x).Nonempty) :
    LowerSemicontinuous (fun x : X ↦ _root_.Metric.infDist (ι x) (F x)) :=
  (hF.continuous_infDist hι hne).lowerSemicontinuous

/-- A Hausdorff-continuous correspondence $F : X \to \mathcal{P}(Y)$ with closed nonempty values
has a closed graph in $X \times Y$. -/
theorem IsHausdorffContinuous.isClosed_graph {F : X → Set Y} (hF : IsHausdorffContinuous F)
    (hclosed : ∀ x, IsClosed (F x)) (hne : ∀ x, (F x).Nonempty) :
    IsClosed {p : X × Y | p.2 ∈ F p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  have hy_notMem : y ∉ F x := hxy
  have hr : 0 < _root_.Metric.infDist y (F x) :=
    (hclosed x).notMem_iff_infDist_pos (hne x) |>.mp hy_notMem
  let ε : ℝ := _root_.Metric.infDist y (F x) / 3
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hU : {z : X | _root_.Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε} ∈ nhds x :=
    hF x ε hε
  have hW : _root_.Metric.ball y ε ∈ nhds y := _root_.Metric.ball_mem_nhds y hε
  have hmem :
      {z : X | _root_.Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε} ×ˢ
        _root_.Metric.ball y ε ∈ nhds (x, y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU hW
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨z, w⟩ ⟨hzU, hwW⟩ hwFz
  change _root_.Metric.hausdorffEDist (F z) (F x) < ENNReal.ofReal ε at hzU
  change w ∈ F z at hwFz
  obtain ⟨v, hvFx, hwv⟩ := _root_.Metric.exists_edist_lt_of_hausdorffEDist_lt hwFz hzU
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hwv
  have hyw : dist y w < ε := by simpa [_root_.Metric.mem_ball, dist_comm] using hwW
  have hyv : _root_.Metric.infDist y (F x) ≤ dist y v :=
    _root_.Metric.infDist_le_dist_of_mem hvFx
  have htri : dist y v ≤ dist y w + dist w v := dist_triangle y w v
  dsimp [ε] at *
  linarith

end HausdorffContinuousTheorems

/-- If $X \subseteq Y$ is closed in a pseudometric space and $F : X \to \mathcal{P}(Y)$ is
Hausdorff-continuous with closed nonempty values, then its ambient graph
$\{(x, y) \in Y \times Y \mid x \in X \land y \in F(x)\}$ is closed in $Y \times Y$. -/
theorem IsHausdorffContinuous.isClosed_ambientGraph {Y : Type*} [PseudoMetricSpace Y]
    {X : Set Y} {F : X → Set Y} (hF : IsHausdorffContinuous F) (hX : IsClosed X)
    (hclosed : ∀ x, IsClosed (F x)) (hne : ∀ x, (F x).Nonempty) :
    IsClosed {p : Y × Y | ∃ hx : p.1 ∈ X, p.2 ∈ F ⟨p.1, hx⟩} := by
  let ι : X × Y → Y × Y := fun p ↦ ((p.1 : Y), p.2)
  have hι : _root_.Topology.IsClosedEmbedding ι :=
    hX.isClosedEmbedding_subtypeVal.prodMap _root_.Topology.IsClosedEmbedding.id
  have himg : ι '' {q : X × Y | q.2 ∈ F q.1} =
      {p : Y × Y | ∃ hx : p.1 ∈ X, p.2 ∈ F ⟨p.1, hx⟩} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨⟨x, hx⟩, y⟩, hyF, heq⟩
      have hxa : x = a := congrArg Prod.fst heq
      have hyb : y = b := congrArg Prod.snd heq
      subst hxa
      subst hyb
      exact ⟨hx, hyF⟩
    · rintro ⟨ha, hb⟩
      exact ⟨(⟨a, ha⟩, b), hb, rfl⟩
  rw [← himg]
  exact hι.isClosedMap _ (hF.isClosed_graph hclosed hne)

end Metric

/-! ### Examples and Separating Counterexamples -/

namespace Topology

private theorem upperHemicontinuous_Icc_half :
    UpperHemicontinuous (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x V hVo hsub
  have hcomp : IsCompact (Set.Icc (x / 2) (x / 2 + 1)) := isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hVo hsub
  have hball : _root_.Metric.ball x (2 * δ) ∈ nhds x :=
    _root_.Metric.ball_mem_nhds x (by positivity)
  refine Filter.mem_of_superset hball fun z hz y hy ↦ hthick ?_
  rw [_root_.Metric.mem_thickening_iff]
  have hzx : |z - x| < 2 * δ := by simpa [_root_.Metric.mem_ball, Real.dist_eq] using hz
  refine ⟨y + (x - z) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [Real.dist_eq]
  have heq : y - (y + (x - z) / 2) = (z - x) / 2 := by ring
  rw [heq, abs_div, abs_two]
  linarith

/-- Concrete negative real witness for `UpperHemicontinuous`: the step correspondence sending
$x \le 0$ to $\{0\}$ and $x > 0$ to $\{1\}$ is not upper hemicontinuous. -/
theorem not_upperHemicontinuous_step :
    ¬ UpperHemicontinuous (fun x : ℝ ↦ if x ≤ 0 then ({0} : Set ℝ) else {1}) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro h
  have hsub : (if (0 : ℝ) ≤ 0 then ({0} : Set ℝ) else {1}) ⊆ Set.Ioo (-1 / 2) (1 / 2) := by
    simp
    norm_num
  have hev := h 0 (Set.Ioo (-1 / 2) (1 / 2)) isOpen_Ioo hsub
  obtain ⟨δ, hδ, hball⟩ := _root_.Metric.mem_nhds_iff.mp hev
  have hmem : δ / 2 ∈ _root_.Metric.ball (0 : ℝ) δ := by
    rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hnot : ¬ δ / 2 ≤ 0 := not_le.mpr (half_pos hδ)
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hball hmem (by simp [hnot])
  norm_num at h1

end Topology

namespace Metric

private theorem isHausdorffContinuous_Icc_half :
    IsHausdorffContinuous (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) := by
  refine isHausdorffContinuous_of_hausdorffDist_le_mul (α := 1 / 2) fun x z ↦ ?_
  have hne_x : (Set.Icc (x / 2) (x / 2 + 1)).Nonempty := ⟨x / 2, le_rfl, by linarith⟩
  have hne_z : (Set.Icc (z / 2) (z / 2 + 1)).Nonempty := ⟨z / 2, le_rfl, by linarith⟩
  refine ⟨_root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_x hne_z
    (_root_.Metric.isBounded_Icc _ _) (_root_.Metric.isBounded_Icc _ _), ?_⟩
  refine _root_.Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (by norm_num) dist_nonneg) ?_ ?_
  · intro u hu
    refine ⟨u + (z - x) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : u - (u + (z - x) / 2) = (x - z) / 2 := by ring
    rw [heq, abs_div, abs_two]
    linarith
  · intro v hv
    refine ⟨v + (x - z) / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : v - (v + (x - z) / 2) = -(x - z) / 2 := by ring
    rw [heq, abs_div, abs_neg, abs_two]
    linarith

private theorem isHausdorffContinuous_const_Icc_real :
    IsHausdorffContinuous (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1) :=
  isHausdorffContinuous_of_hausdorffDist_le_mul (α := 0) fun _ _ ↦ ⟨by simp, by simp⟩

/-- Concrete negative real witness for `PaperLib.Metric.IsHausdorffContinuous`: the step
correspondence sending $x \le 0$ to $\{0\}$ and $x > 0$ to $\{1\}$ is not Hausdorff-continuous. -/
theorem not_isHausdorffContinuous_step :
    ¬ IsHausdorffContinuous (fun x : ℝ ↦ if x ≤ 0 then ({0} : Set ℝ) else {1}) := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := _root_.Metric.mem_nhds_iff.mp (h 0 (1 / 2) (by norm_num))
  have hmem : δ / 2 ∈ _root_.Metric.ball (0 : ℝ) δ := by
    rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hlt := hball hmem
  change _root_.Metric.hausdorffEDist (if δ / 2 ≤ 0 then ({0} : Set ℝ) else {1})
    (if (0 : ℝ) ≤ 0 then ({0} : Set ℝ) else {1}) < ENNReal.ofReal (1 / 2) at hlt
  have hnot : ¬ δ / 2 ≤ 0 := not_le.mpr (half_pos hδ)
  simp only [hnot, le_refl, ↓reduceIte, _root_.Metric.hausdorffEDist_singleton] at hlt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num), Real.dist_eq] at hlt
  norm_num at hlt

end Metric

end PaperLib
