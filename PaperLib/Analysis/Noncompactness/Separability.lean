module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# Countable Closed ε-Nets and the Measure of Non-Separability

This module develops countable closed `ε`-nets and the measure of non-separability
`Metric.nonseparability` on pseudometric and normed spaces:

* `Metric.IsCountableClosedNet`, `Metric.HasCountableClosedNet`: countable closed `ε`-nets,
  monotonicity, union/closure behavior, and normed-space Minkowskian ball covering
  `Q ⊆ C + ε • closedBall 0 1`.
* `Metric.nonseparability`: the infimal positive radius `ε > 0` admitting a countable closed
  `ε`-net, its bounded-set metric/normed calculus, comparison with `Metric.hausdorffNoncompactness`
  and `Metric.directedHausdorffDist`, and characterization of separable sets.
* Unit-ball `{0, 1}` dichotomy (`Metric.nonseparability_closedBall_zero_one_eq_zero_or_one`),
  predual separability transfer (`NormedSpace.separableSpace_of_separableSpace_strongDual`),
  dual unit-ball comparison (`Metric.nonseparability_closedBall_le_strongDual`), and exact value
  `1` on the unit-modulus coordinate cube in `ℓ^∞(ℕ, 𝕜)`
  (`lp.nonseparability_unitSphereCoord_eq_one`).

## Main declarations

* `Metric.IsCountableClosedNet`, `Metric.HasCountableClosedNet`, `Metric.isCountableClosedNet_def`,
  `Metric.hasCountableClosedNet_def`, `Metric.isCountableClosedNet_iff_subset_biUnion_closedBall`,
  `Metric.HasFiniteEpsNet.hasCountableClosedNet`,
  `Bornology.IsBounded.exists_hasCountableClosedNet`, `Metric.nonempty_setOf_hasCountableClosedNet`,
  `Metric.bddBelow_setOf_hasCountableClosedNet`, `Metric.HasCountableClosedNet.closure_add`,
  `IsometryEquiv.hasCountableClosedNet_image_iff`.
* `Metric.nonseparability`, `Metric.nonseparability_def`, `Metric.nonseparability_nonneg`,
  `Metric.nonseparability_empty`, `Metric.nonseparability_singleton`,
  `Metric.nonseparability_le_of_hasCountableClosedNet`,
  `Metric.exists_hasCountableClosedNet_of_nonseparability_lt`,
  `Metric.hasCountableClosedNet_of_nonseparability_lt`,
  `Metric.nonseparability_eq_zero_of_isSeparable`, `Metric.nonseparability_eq_zero_iff`,
  `Metric.nonseparability_mono`, `Metric.nonseparability_closure`, `Metric.nonseparability_union`,
  `Metric.nonseparability_inter_le`, `Metric.nonseparability_le_hausdorffNoncompactness`,
  `IsometryEquiv.nonseparability_image`, `Metric.nonseparability_image_le_of_lipschitz`,
  `Metric.nonseparability_le_directedHausdorffDist_of_isSeparable`,
  `Metric.nonseparability_closedBall_le`.
* Normed-space and operator calculus:
  `Metric.hasCountableClosedNet_iff_subset_add_smul_closedBall`,
  `Metric.nonseparability_eq_sInf_add_smul_closedBall`, `Metric.nonseparability_vadd`,
  `Metric.nonseparability_add_le`, `Metric.nonseparability_smul`,
  `ContinuousLinearMap.nonseparability_image_le`.
* Unit-ball `{0, 1}` dichotomy, dual comparison, and `ℓ^∞` / `ℓ¹` witnesses:
  `Metric.nonseparability_closedBall_zero_one_le_one`,
  `Metric.nonseparability_closedBall_zero_one_eq_zero_or_one`,
  `Metric.nonseparability_closedBall_zero_one_eq_zero_iff`,
  `Metric.nonseparability_closedBall_zero_one_eq_one_iff`,
  `NormedSpace.separableSpace_of_separableSpace_strongDual`,
  `Metric.nonseparability_closedBall_le_strongDual`,
  `lp.nonseparability_unitSphereCoord_eq_one`, `lp.nonseparability_closedBall_infty_nat`,
  `lp.not_separableSpace_infty_nat`, `Metric.nonseparability_closedBall_lp_one_eq_zero`,
  `Metric.nonseparability_lt_hausdorffNoncompactness_lp_one_witness`.

## References

* Dongyang Chen, Tomasz Kania, Yingbin Ruan, *Quantifying shrinking and boundedly complete
  bases*, arXiv:2104.06497 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

open Set Filter Topology Bornology
open scoped NNReal ENNReal Pointwise

section CountableClosedNet

variable {X : Type*} [PseudoMetricSpace X]

/-- A set `S` is a countable closed `ε`-net for `M` if `S` is countable and every point of `M`
lies within distance `≤ ε` of some point of `S`. -/
def IsCountableClosedNet (ε : ℝ) (M S : Set X) : Prop :=
  S.Countable ∧ ∀ x ∈ M, ∃ s ∈ S, dist x s ≤ ε

/-- A set `M` admits a countable closed `ε`-net if there exists a countable set `S` covering `M` by
closed balls of radius `ε`. -/
def HasCountableClosedNet (ε : ℝ) (M : Set X) : Prop :=
  ∃ S : Set X, IsCountableClosedNet ε M S

lemma isCountableClosedNet_def {ε : ℝ} {M S : Set X} :
    IsCountableClosedNet ε M S ↔ S.Countable ∧ ∀ x ∈ M, ∃ s ∈ S, dist x s ≤ ε :=
  Iff.rfl

lemma isCountableClosedNet_iff_subset_biUnion_closedBall {ε : ℝ} {M S : Set X} :
    IsCountableClosedNet ε M S ↔ S.Countable ∧ M ⊆ ⋃ s ∈ S, closedBall s ε := by
  simp only [IsCountableClosedNet, subset_def, mem_iUnion₂, mem_closedBall, exists_prop]

lemma hasCountableClosedNet_def {ε : ℝ} {M : Set X} :
    HasCountableClosedNet ε M ↔ ∃ S : Set X, IsCountableClosedNet ε M S :=
  Iff.rfl

@[simp, grind =]
lemma isCountableClosedNet_empty_left_iff {ε : ℝ} {S : Set X} :
    IsCountableClosedNet ε (∅ : Set X) S ↔ S.Countable := by
  simp only [IsCountableClosedNet, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, and_true]

@[simp, grind =]
lemma isCountableClosedNet_empty_right_iff {ε : ℝ} {M : Set X} :
    IsCountableClosedNet ε M (∅ : Set X) ↔ M = ∅ := by
  simp only [IsCountableClosedNet, countable_empty, true_and, mem_empty_iff_false, false_and,
    exists_false, eq_empty_iff_forall_notMem]

@[simp]
lemma hasCountableClosedNet_empty (ε : ℝ) : HasCountableClosedNet ε (∅ : Set X) :=
  ⟨∅, countable_empty, fun _ hx ↦ hx.elim⟩

@[simp, grind =]
lemma hasCountableClosedNet_singleton_iff {ε : ℝ} {x : X} :
    HasCountableClosedNet ε ({x} : Set X) ↔ 0 ≤ ε := by
  constructor
  · rintro ⟨S, -, hS⟩
    obtain ⟨s, -, hxs⟩ := hS x (mem_singleton x)
    exact dist_nonneg.trans hxs
  · intro hε
    refine ⟨{x}, countable_singleton x, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    exact ⟨x, mem_singleton x, by simpa only [dist_self] using hε⟩

lemma IsCountableClosedNet.mono_radius {ε₁ ε₂ : ℝ} {M S : Set X}
    (h : IsCountableClosedNet ε₁ M S) (hε : ε₁ ≤ ε₂) : IsCountableClosedNet ε₂ M S :=
  ⟨h.1, fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := h.2 x hx
    exact ⟨s, hs, hxs.trans hε⟩⟩

lemma IsCountableClosedNet.mono_set {ε : ℝ} {M₁ M₂ S : Set X}
    (h : IsCountableClosedNet ε M₂ S) (hM : M₁ ⊆ M₂) : IsCountableClosedNet ε M₁ S :=
  ⟨h.1, fun x hx ↦ h.2 x (hM hx)⟩

lemma IsCountableClosedNet.union {ε : ℝ} {M₁ M₂ S₁ S₂ : Set X}
    (h₁ : IsCountableClosedNet ε M₁ S₁) (h₂ : IsCountableClosedNet ε M₂ S₂) :
    IsCountableClosedNet ε (M₁ ∪ M₂) (S₁ ∪ S₂) := by
  refine ⟨h₁.1.union h₂.1, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨s, hs, hxs⟩ := h₁.2 x hx
    exact ⟨s, mem_union_left S₂ hs, hxs⟩
  · obtain ⟨s, hs, hxs⟩ := h₂.2 x hx
    exact ⟨s, mem_union_right S₁ hs, hxs⟩

lemma HasCountableClosedNet.mono_radius {ε₁ ε₂ : ℝ} {M : Set X}
    (h : HasCountableClosedNet ε₁ M) (hε : ε₁ ≤ ε₂) : HasCountableClosedNet ε₂ M := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hS.mono_radius hε⟩

lemma HasCountableClosedNet.mono_set {ε : ℝ} {M₁ M₂ : Set X}
    (h : HasCountableClosedNet ε M₂) (hM : M₁ ⊆ M₂) : HasCountableClosedNet ε M₁ := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hS.mono_set hM⟩

@[simp, grind =]
lemma hasCountableClosedNet_union_iff {ε : ℝ} {M₁ M₂ : Set X} :
    HasCountableClosedNet ε (M₁ ∪ M₂) ↔
      HasCountableClosedNet ε M₁ ∧ HasCountableClosedNet ε M₂ := by
  constructor
  · intro h
    exact ⟨h.mono_set subset_union_left, h.mono_set subset_union_right⟩
  · rintro ⟨⟨S₁, h₁⟩, ⟨S₂, h₂⟩⟩
    exact ⟨S₁ ∪ S₂, h₁.union h₂⟩

/-- Every set admitting a finite `ε`-net also admits a countable closed `ε`-net. -/
theorem HasFiniteEpsNet.hasCountableClosedNet {ε : ℝ} {M : Set X}
    (h : HasFiniteEpsNet ε M) : HasCountableClosedNet ε M := by
  rw [hasFiniteEpsNet_def] at h
  obtain ⟨S, hS⟩ := h
  rw [isFiniteEpsNet_def] at hS
  refine ⟨S, hS.1.countable, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := isEpsNet_def.mp hS.2 x hx
  exact ⟨s, hs, hxs.le⟩

/-- Every bounded set admits a countable closed `ε`-net for some positive radius `ε > 0`. -/
theorem _root_.Bornology.IsBounded.exists_hasCountableClosedNet {M : Set X} (hM : IsBounded M) :
    ∃ ε > 0, HasCountableClosedNet ε M := by
  obtain ⟨ε, hε, hnet⟩ := hM.exists_hasFiniteEpsNet
  exact ⟨ε, hε, hnet.hasCountableClosedNet⟩

/-- For a bounded set `Q`, the set of positive radii admitting a countable closed `ε`-net is
nonempty. -/
theorem nonempty_setOf_hasCountableClosedNet {Q : Set X} (hQ : IsBounded Q) :
    {ε : ℝ | 0 < ε ∧ HasCountableClosedNet ε Q}.Nonempty := by
  obtain ⟨ε, hε, hnet⟩ := hQ.exists_hasCountableClosedNet
  exact ⟨ε, hε, hnet⟩

/-- The set of positive radii admitting a countable closed `ε`-net for `Q` is bounded below by
`0`. -/
theorem bddBelow_setOf_hasCountableClosedNet (Q : Set X) :
    BddBelow {ε : ℝ | 0 < ε ∧ HasCountableClosedNet ε Q} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Any countable closed `ε`-net for `M` is a countable closed `(ε + δ)`-net for `closure M`
whenever `0 < δ`. -/
theorem HasCountableClosedNet.closure_add {ε δ : ℝ} {M : Set X}
    (h : HasCountableClosedNet ε M) (hδ : 0 < δ) :
    HasCountableClosedNet (ε + δ) (closure M) := by
  obtain ⟨S, hS_cnt, hS_net⟩ := h
  refine ⟨S, hS_cnt, fun x hx ↦ ?_⟩
  obtain ⟨y, hyM, hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
  obtain ⟨s, hsS, hys⟩ := hS_net y hyM
  exact ⟨s, hsS, (dist_triangle x y s).trans (by linarith)⟩

private lemma hasCountableClosedNet_image_of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {ε : ℝ} {M : Set X} (h : HasCountableClosedNet ε M) :
    HasCountableClosedNet ε (e '' M) := by
  obtain ⟨T, hT_cnt, hT_net⟩ := h
  refine ⟨e '' T, hT_cnt.image e, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht, hxt⟩ := hT_net x hx
  exact ⟨e t, mem_image_of_mem e ht, by simpa only [e.dist_eq] using hxt⟩

/-- An isometric equivalence preserves the existence of countable closed `ε`-nets. -/
theorem _root_.IsometryEquiv.hasCountableClosedNet_image_iff {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {ε : ℝ} {M : Set X} :
    HasCountableClosedNet ε (e '' M) ↔ HasCountableClosedNet ε M := by
  refine ⟨fun h ↦ ?_, hasCountableClosedNet_image_of_isometryEquiv e⟩
  have hback := hasCountableClosedNet_image_of_isometryEquiv e.symm h
  simpa only [Set.image_image, IsometryEquiv.symm_apply_apply, Set.image_id'] using hback

end CountableClosedNet

section Nonseparability

variable {X : Type*} [PseudoMetricSpace X]

/-- The measure of non-separability of a subset `Q` of a pseudometric space, defined as the infimum
of all positive radii `ε > 0` for which `Q` admits a countable closed `ε`-net.
On unbounded sets that admit no countable closed net, the underlying set of radii is empty so the
totalized real `sInf` returns `0`; metric and normed-space theorems explicitly guard against this
via `Bornology.IsBounded`. -/
noncomputable def nonseparability (Q : Set X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ HasCountableClosedNet ε Q}

/-- Definitional unfolding of `Metric.nonseparability`. -/
lemma nonseparability_def (Q : Set X) :
    nonseparability Q = sInf {ε : ℝ | 0 < ε ∧ HasCountableClosedNet ε Q} :=
  rfl

/-- The measure of non-separability is always nonnegative. -/
theorem nonseparability_nonneg (Q : Set X) : 0 ≤ nonseparability Q :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- If `Q` admits a countable closed `ε`-net for `ε > 0`, then `nonseparability Q ≤ ε`. -/
theorem nonseparability_le_of_hasCountableClosedNet {Q : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : HasCountableClosedNet ε Q) : nonseparability Q ≤ ε :=
  csInf_le (bddBelow_setOf_hasCountableClosedNet Q) ⟨hε, h⟩

/-- If `Q` is bounded and `nonseparability Q < ε`, then `Q` admits a countable closed `δ`-net for
some `0 < δ < ε`. -/
theorem exists_hasCountableClosedNet_of_nonseparability_lt {Q : Set X} (hQ : IsBounded Q)
    {ε : ℝ} (h : nonseparability Q < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ HasCountableClosedNet δ Q := by
  obtain ⟨δ, ⟨hδ_pos, hδ_net⟩, hδ_lt⟩ :=
    (csInf_lt_iff (bddBelow_setOf_hasCountableClosedNet Q)
      (nonempty_setOf_hasCountableClosedNet hQ)).mp h
  exact ⟨δ, hδ_pos, hδ_lt, hδ_net⟩

/-- If `Q` is bounded and `nonseparability Q < ε`, then `Q` admits a countable closed `ε`-net. -/
theorem hasCountableClosedNet_of_nonseparability_lt {Q : Set X} (hQ : IsBounded Q)
    {ε : ℝ} (h : nonseparability Q < ε) : HasCountableClosedNet ε Q := by
  obtain ⟨δ, -, hδ_lt, hδ_net⟩ := exists_hasCountableClosedNet_of_nonseparability_lt hQ h
  exact hδ_net.mono_radius hδ_lt.le

/-- Every separable subset has measure of non-separability `0`. -/
theorem nonseparability_eq_zero_of_isSeparable {Q : Set X}
    (hQ : TopologicalSpace.IsSeparable Q) : nonseparability Q = 0 := by
  obtain ⟨S, hS_cnt, hQS⟩ := hQ
  refine le_antisymm ?_ (nonseparability_nonneg Q)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  refine nonseparability_le_of_hasCountableClosedNet hε ⟨S, hS_cnt, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := Metric.mem_closure_iff.mp (hQS hx) ε hε
  exact ⟨s, hs, hxs.le⟩

/-- The empty set has measure of non-separability `0`. -/
@[simp, grind =]
theorem nonseparability_empty : nonseparability (∅ : Set X) = 0 :=
  nonseparability_eq_zero_of_isSeparable countable_empty.isSeparable

/-- Every singleton has measure of non-separability `0`. -/
@[simp, grind =]
theorem nonseparability_singleton (x : X) : nonseparability ({x} : Set X) = 0 :=
  nonseparability_eq_zero_of_isSeparable (countable_singleton x).isSeparable

/-- A bounded set has measure of non-separability `0` if and only if it is separable. -/
theorem nonseparability_eq_zero_iff {Q : Set X} (hQ : IsBounded Q) :
    nonseparability Q = 0 ↔ TopologicalSpace.IsSeparable Q := by
  refine ⟨fun h0 ↦ ?_, nonseparability_eq_zero_of_isSeparable⟩
  have hnet : ∀ n : ℕ, HasCountableClosedNet (1 / ((n : ℝ) + 1)) Q := fun n ↦
    hasCountableClosedNet_of_nonseparability_lt hQ (by rw [h0]; positivity)
  choose S hS_cnt hS_cov using hnet
  refine ⟨⋃ n : ℕ, S n, countable_iUnion hS_cnt, fun x hx ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨s, hs, hxs⟩ := hS_cov n x hx
  exact ⟨s, mem_iUnion.mpr ⟨n, hs⟩, hxs.trans_lt hn⟩

/-- Monotonicity of the measure of non-separability on bounded sets. -/
theorem nonseparability_mono {Q₁ Q₂ : Set X} (hsub : Q₁ ⊆ Q₂) (hQ₂ : IsBounded Q₂) :
    nonseparability Q₁ ≤ nonseparability Q₂ :=
  csInf_le_csInf (bddBelow_setOf_hasCountableClosedNet Q₁)
    (nonempty_setOf_hasCountableClosedNet hQ₂)
    fun _ ⟨hε, hnet⟩ ↦ ⟨hε, hnet.mono_set hsub⟩

/-- Closure invariance of the measure of non-separability for bounded sets. -/
theorem nonseparability_closure {Q : Set X} (hQ : IsBounded Q) :
    nonseparability (closure Q) = nonseparability Q := by
  refine le_antisymm ?_ (nonseparability_mono subset_closure hQ.closure)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : nonseparability Q < nonseparability Q + δ / 2 := by linarith
  have hcl := (hasCountableClosedNet_of_nonseparability_lt hQ hlt).closure_add (half_pos hδ)
  have hpos : 0 < nonseparability Q + δ :=
    add_pos_of_nonneg_of_pos (nonseparability_nonneg Q) hδ
  have heq : nonseparability Q + δ / 2 + δ / 2 = nonseparability Q + δ := by ring
  rw [heq] at hcl
  exact nonseparability_le_of_hasCountableClosedNet hpos hcl

/-- Finite union property: `nonseparability (Q₁ ∪ Q₂) = max (nonseparability Q₁)
(nonseparability Q₂)` for bounded sets `Q₁, Q₂`. -/
theorem nonseparability_union {Q₁ Q₂ : Set X} (h₁ : IsBounded Q₁) (h₂ : IsBounded Q₂) :
    nonseparability (Q₁ ∪ Q₂) = max (nonseparability Q₁) (nonseparability Q₂) := by
  refine le_antisymm ?_ (max_le
    (nonseparability_mono subset_union_left (h₁.union h₂))
    (nonseparability_mono subset_union_right (h₁.union h₂)))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set m := max (nonseparability Q₁) (nonseparability Q₂)
  have hnet₁ : HasCountableClosedNet (m + δ) Q₁ :=
    hasCountableClosedNet_of_nonseparability_lt h₁
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right m hδ))
  have hnet₂ : HasCountableClosedNet (m + δ) Q₂ :=
    hasCountableClosedNet_of_nonseparability_lt h₂
      (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right m hδ))
  have hm_nonneg : 0 ≤ m := (nonseparability_nonneg Q₁).trans (le_max_left _ _)
  exact nonseparability_le_of_hasCountableClosedNet (add_pos_of_nonneg_of_pos hm_nonneg hδ)
    (hasCountableClosedNet_union_iff.mpr ⟨hnet₁, hnet₂⟩)

/-- Intersection upper bound for `Metric.nonseparability` on bounded sets. -/
theorem nonseparability_inter_le {Q₁ Q₂ : Set X} (h₁ : IsBounded Q₁) (h₂ : IsBounded Q₂) :
    nonseparability (Q₁ ∩ Q₂) ≤ min (nonseparability Q₁) (nonseparability Q₂) :=
  le_min (nonseparability_mono inter_subset_left h₁) (nonseparability_mono inter_subset_right h₂)

/-- The measure of non-separability of a bounded set is bounded above by its Hausdorff measure of
noncompactness. -/
theorem nonseparability_le_hausdorffNoncompactness {Q : Set X} (hQ : IsBounded Q) :
    nonseparability Q ≤ hausdorffNoncompactness Q := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hpos : 0 < hausdorffNoncompactness Q + δ :=
    add_pos_of_nonneg_of_pos (hausdorffNoncompactness_nonneg Q) hδ
  have hfin : HasFiniteEpsNet (hausdorffNoncompactness Q + δ) Q :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ
      (lt_add_of_pos_right (hausdorffNoncompactness Q) hδ)
  exact nonseparability_le_of_hasCountableClosedNet hpos hfin.hasCountableClosedNet

/-- Isometric equivalences preserve the measure of non-separability. -/
theorem _root_.IsometryEquiv.nonseparability_image {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (Q : Set X) :
    nonseparability (e '' Q) = nonseparability Q := by
  simp only [nonseparability_def, e.hasCountableClosedNet_image_iff]

/-- Lipschitz distortion bound: if `f : X → Y` is `K`-Lipschitz and `Q` is bounded, then
`nonseparability (f '' Q) ≤ K * nonseparability Q`. -/
theorem nonseparability_image_le_of_lipschitz {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {Q : Set X} (hQ : IsBounded Q) :
    nonseparability (f '' Q) ≤ (K : ℝ) * nonseparability Q := by
  rcases eq_zero_or_pos K with rfl | hK_pos
  · simp only [NNReal.coe_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · simp
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      refine nonseparability_le_of_hasCountableClosedNet hδ
        ⟨{f x₀}, countable_singleton (f x₀), ?_⟩
      rintro _ ⟨x, -, rfl⟩
      refine ⟨f x₀, mem_singleton (f x₀), ?_⟩
      have hdist : dist (f x) (f x₀) ≤ 0 := by simpa using hf.dist_le_mul x x₀
      exact hdist.trans hδ.le
  · have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε := nonseparability Q + δ / K
    have hε_gt : nonseparability Q < ε := by
      have hdiv : 0 < δ / (K : ℝ) := div_pos hδ hK_real
      linarith
    obtain ⟨S, hS_cnt, hS_net⟩ := hasCountableClosedNet_of_nonseparability_lt hQ hε_gt
    have hpos : 0 < (K : ℝ) * nonseparability Q + δ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hK_real.le (nonseparability_nonneg Q)) hδ
    refine nonseparability_le_of_hasCountableClosedNet hpos ⟨f '' S, hS_cnt.image f, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := hS_net x hx
    refine ⟨f s, mem_image_of_mem f hs, ?_⟩
    calc
      dist (f x) (f s) ≤ (K : ℝ) * dist x s := hf.dist_le_mul x s
      _ ≤ (K : ℝ) * ε := mul_le_mul_of_nonneg_left hxs hK_real.le
      _ = (K : ℝ) * nonseparability Q + δ := by
        simp only [ε]
        field_simp [hK_real.ne']

/-- Directed Hausdorff approximation bound: if `A` is bounded and `B` is nonempty and separable,
then `nonseparability A ≤ directedHausdorffDist A B`. -/
theorem nonseparability_le_directedHausdorffDist_of_isSeparable {A B : Set X}
    (hA : IsBounded A) (hB : TopologicalSpace.IsSeparable B) (hBne : B.Nonempty) :
    nonseparability A ≤ directedHausdorffDist A B := by
  rcases A.eq_empty_or_nonempty with rfl | _
  · simpa only [nonseparability_empty] using directedHausdorffDist_nonneg
  obtain ⟨C, hC_cnt, hBC⟩ := hB
  have ⟨b₀, hb₀⟩ := hBne
  obtain ⟨R, hR⟩ := hA.subset_closedBall b₀
  have hbdd : BddAbove ((fun x ↦ infDist x B) '' A) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (infDist_le_dist_of_mem hb₀).trans (mem_closedBall.mp (hR hx))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set c := directedHausdorffDist A B + δ / 2
  have hc_gt : directedHausdorffDist A B < c := lt_add_of_pos_right _ (half_pos hδ)
  have hr_pos : 0 < directedHausdorffDist A B + δ :=
    add_pos_of_nonneg_of_pos directedHausdorffDist_nonneg hδ
  refine nonseparability_le_of_hasCountableClosedNet hr_pos ⟨C, hC_cnt, fun a ha ↦ ?_⟩
  have hinf_le : infDist a B ≤ directedHausdorffDist A B := by
    rw [directedHausdorffDist_def]
    exact le_csSup hbdd ⟨a, ha, rfl⟩
  have hinf_lt : infDist a B < c := hinf_le.trans_lt hc_gt
  obtain ⟨b, hb, hab⟩ := (infDist_lt_iff hBne).mp hinf_lt
  obtain ⟨z, hz, hbz⟩ := Metric.mem_closure_iff.mp (hBC hb) (δ / 2) (half_pos hδ)
  refine ⟨z, hz, ?_⟩
  calc
    dist a z ≤ dist a b + dist b z := dist_triangle a b z
    _ ≤ c + δ / 2 := add_le_add hab.le hbz.le
    _ = directedHausdorffDist A B + δ := by dsimp only [c]; ring

/-- Every closed ball of nonnegative radius `r` has measure of non-separability at most `r`. -/
theorem nonseparability_closedBall_le (x : X) {r : ℝ} (hr : 0 ≤ r) :
    nonseparability (closedBall x r) ≤ r :=
  (nonseparability_le_hausdorffNoncompactness isBounded_closedBall).trans
    (hausdorffNoncompactness_closedBall_le x hr)

end Nonseparability

section NormedCalculus

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation invariance of `Metric.nonseparability`. -/
theorem nonseparability_vadd (x : E) (Q : Set E) :
    nonseparability (x +ᵥ Q) = nonseparability Q := by
  have heq : (IsometryEquiv.constVAdd x : E → E) '' Q = x +ᵥ Q := by
    ext y
    simp only [Set.mem_image, IsometryEquiv.constVAdd_apply, Set.mem_vadd_set]
  rw [← heq]
  exact (IsometryEquiv.constVAdd x).nonseparability_image Q

/-- Subadditivity of `Metric.nonseparability` under Minkowski sum of bounded sets. -/
theorem nonseparability_add_le {Q₁ Q₂ : Set E} (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) :
    nonseparability (Q₁ + Q₂) ≤ nonseparability Q₁ + nonseparability Q₂ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨S₁, hS₁_cnt, hS₁_net⟩ :=
    hasCountableClosedNet_of_nonseparability_lt hQ₁
      (lt_add_of_pos_right (nonseparability Q₁) (half_pos hδ))
  obtain ⟨S₂, hS₂_cnt, hS₂_net⟩ :=
    hasCountableClosedNet_of_nonseparability_lt hQ₂
      (lt_add_of_pos_right (nonseparability Q₂) (half_pos hδ))
  have hpos : 0 < nonseparability Q₁ + nonseparability Q₂ + δ :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (nonseparability_nonneg Q₁) (nonseparability_nonneg Q₂)) hδ
  refine nonseparability_le_of_hasCountableClosedNet hpos
    ⟨S₁ + S₂, hS₁_cnt.image2 hS₂_cnt (· + ·), ?_⟩
  rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  obtain ⟨s₁, hs₁, hd₁⟩ := hS₁_net x₁ hx₁
  obtain ⟨s₂, hs₂, hd₂⟩ := hS₂_net x₂ hx₂
  refine ⟨s₁ + s₂, Set.add_mem_add hs₁ hs₂, ?_⟩
  calc
    dist (x₁ + x₂) (s₁ + s₂) ≤ dist x₁ s₁ + dist x₂ s₂ := dist_add_add_le x₁ x₂ s₁ s₂
    _ ≤ (nonseparability Q₁ + δ / 2) + (nonseparability Q₂ + δ / 2) := add_le_add hd₁ hd₂
    _ = nonseparability Q₁ + nonseparability Q₂ + δ := by ring

/-- The closed unit ball in a seminormed additive commutative group has measure of
non-separability at most `1`. -/
theorem nonseparability_closedBall_zero_one_le_one :
    nonseparability (closedBall (0 : E) 1) ≤ 1 :=
  nonseparability_closedBall_le (0 : E) zero_le_one

end SeminormedAddCommGroup

section RealNormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smul_closedBall_zero_one {ε : ℝ} (hε : 0 < ε) :
    ε • closedBall (0 : E) 1 = closedBall (0 : E) ε := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hz hε.le).trans_eq (mul_one ε)
  · intro hy
    rw [mem_closedBall_zero_iff] at hy
    refine ⟨ε⁻¹ • y, ?_, smul_inv_smul₀ hε.ne' y⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_mul_of_nonneg_left hy (inv_pos.mpr hε).le).trans_eq (inv_mul_cancel₀ hε.ne')

/-- Minkowskian unit-ball characterization of countable closed `ε`-nets in a real seminormed space
for `ε > 0`: `Q` admits a countable closed `ε`-net if and only if `Q ⊆ C + ε • closedBall 0 1` for
some countable set `C`. -/
theorem hasCountableClosedNet_iff_subset_add_smul_closedBall {Q : Set E} {ε : ℝ} (hε : 0 < ε) :
    HasCountableClosedNet ε Q ↔
      ∃ C : Set E, C.Countable ∧ Q ⊆ C + ε • closedBall (0 : E) 1 := by
  rw [smul_closedBall_zero_one hε]
  constructor
  · rintro ⟨C, hC_cnt, hC_net⟩
    refine ⟨C, hC_cnt, fun x hx ↦ ?_⟩
    obtain ⟨c, hc, hxc⟩ := hC_net x hx
    refine ⟨c, hc, x - c, ?_, add_sub_cancel c x⟩
    simpa only [mem_closedBall_zero_iff, ← dist_eq_norm] using hxc
  · rintro ⟨C, hC_cnt, hsub⟩
    refine ⟨C, hC_cnt, fun x hx ↦ ?_⟩
    obtain ⟨c, hc, z, hz, rfl⟩ := hsub hx
    refine ⟨c, hc, ?_⟩
    simpa only [dist_eq_norm, add_sub_cancel_left, ← mem_closedBall_zero_iff] using hz

/-- Additive closed-unit-ball representation of `Metric.nonseparability` in a real seminormed
space. -/
theorem nonseparability_eq_sInf_add_smul_closedBall (Q : Set E) :
    nonseparability Q =
      sInf {ε : ℝ | 0 < ε ∧ ∃ C : Set E, C.Countable ∧ Q ⊆ C + ε • closedBall (0 : E) 1} := by
  rw [nonseparability_def]
  congr 1
  ext ε
  exact and_congr_right fun hε ↦ hasCountableClosedNet_iff_subset_add_smul_closedBall hε

end RealNormedSpace

section NormSMul

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E]

/-- Positive homogeneity of `Metric.nonseparability` under scalar multiplication of bounded
sets. -/
theorem nonseparability_smul (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) :
    nonseparability (c • Q) = ‖c‖ * nonseparability Q := by
  have hlip : ∀ (a : 𝕜) {A : Set E}, IsBounded A →
      nonseparability (a • A) ≤ ‖a‖ * nonseparability A := by
    intro a A hA
    have hf : LipschitzWith ‖a‖₊ (fun x : E ↦ a • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
    simpa only [Set.image_smul, coe_nnNorm] using nonseparability_image_le_of_lipschitz hf hA
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [norm_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Set.zero_smul_set hne]
      exact nonseparability_singleton (0 : E)
  · refine le_antisymm (hlip c hQ) ?_
    have hcQ : IsBounded (c • Q) := by
      have hf : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
      simpa only [Set.image_smul] using hf.isBounded_image hQ
    have hinv := hlip c⁻¹ hcQ
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc
      ‖c‖ * nonseparability Q ≤ ‖c‖ * (‖c‖⁻¹ * nonseparability (c • Q)) :=
        mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = nonseparability (c • Q) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

end NormSMul

section ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Bounded linear operator bound for `Metric.nonseparability`: for every `T : E →L[𝕜] F` and
bounded set `Q ⊆ E`, `nonseparability (T '' Q) ≤ ‖T‖ * nonseparability Q`. -/
theorem _root_.ContinuousLinearMap.nonseparability_image_le (T : E →L[𝕜] F) {Q : Set E}
    (hQ : IsBounded Q) :
    Metric.nonseparability (T '' Q) ≤ ‖T‖ * Metric.nonseparability Q := by
  simpa only [coe_nnNorm] using Metric.nonseparability_image_le_of_lipschitz T.lipschitzWith hQ

end ContinuousLinearMap

end NormedCalculus

section UnitBallDichotomy

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unit-ball `{0, 1}` dichotomy for the measure of non-separability**: in any real seminormed
space, the measure of non-separability of the closed unit ball is either `0` or `1`. -/
theorem nonseparability_closedBall_zero_one_eq_zero_or_one :
    nonseparability (closedBall (0 : E) 1) = 0 ∨
      nonseparability (closedBall (0 : E) 1) = 1 := by
  set B : Set E := closedBall (0 : E) 1
  rcases lt_or_eq_of_le (nonseparability_closedBall_zero_one_le_one (E := E)) with hlt | heq
  · refine Or.inl (le_antisymm ?_ (nonseparability_nonneg B))
    obtain ⟨ε, hε_pos, hε_lt, hnet⟩ :=
      exists_hasCountableClosedNet_of_nonseparability_lt isBounded_closedBall hlt
    obtain ⟨C₁, hC₁_cnt, hB₁⟩ :=
      (hasCountableClosedNet_iff_subset_add_smul_closedBall hε_pos).mp hnet
    let C : ℕ → Set E := fun n ↦ Nat.rec ({0} : Set E) (fun _ Cn ↦ C₁ + ε • Cn) n
    have hC : ∀ n : ℕ, (C n).Countable ∧ B ⊆ C n + ε ^ n • B := by
      intro n
      induction n with
      | zero =>
        refine ⟨countable_singleton 0, fun x hx ↦ ?_⟩
        exact ⟨0, mem_singleton 0, x, by simpa only [pow_zero, one_smul] using hx, zero_add x⟩
      | succ n ih =>
        refine ⟨hC₁_cnt.image2 (ih.1.image (ε • ·)) (· + ·), fun x hx ↦ ?_⟩
        obtain ⟨c₁, hc₁, _, ⟨b, hb, rfl⟩, rfl⟩ := hB₁ hx
        obtain ⟨cn, hcn, _, ⟨b', hb', rfl⟩, rfl⟩ := ih.2 hb
        refine ⟨c₁ + ε • cn, Set.add_mem_add hc₁ (mem_smul_set.mpr ⟨cn, hcn, rfl⟩),
          ε ^ (n + 1) • b', mem_smul_set.mpr ⟨b', hb', rfl⟩, ?_⟩
        dsimp only
        rw [smul_add, smul_smul, ← pow_succ', add_assoc]
    have hle : ∀ n : ℕ, nonseparability B ≤ ε ^ n := fun n ↦
      nonseparability_le_of_hasCountableClosedNet (pow_pos hε_pos n)
        ((hasCountableClosedNet_iff_subset_add_smul_closedBall (pow_pos hε_pos n)).mpr
          ⟨C n, (hC n).1, (hC n).2⟩)
    exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hε_pos.le hε_lt)
      (Eventually.of_forall hle)
  · exact Or.inr heq

/-- The closed unit ball of a real seminormed space has measure of non-separability `0` if and
only if the space is separable. -/
theorem nonseparability_closedBall_zero_one_eq_zero_iff :
    nonseparability (closedBall (0 : E) 1) = 0 ↔ TopologicalSpace.SeparableSpace E := by
  rw [nonseparability_eq_zero_iff isBounded_closedBall]
  constructor
  · intro hB
    have huniv : (⋃ n : ℕ, (n : ℝ) • closedBall (0 : E) 1) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      have hn_pos : (0 : ℝ) < n := (norm_nonneg x).trans_lt hn
      refine ⟨n, mem_smul_set.mpr ⟨(n : ℝ)⁻¹ • x, ?_, smul_inv_smul₀ hn_pos.ne' x⟩⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
      exact (mul_le_mul_of_nonneg_left hn.le (inv_pos.mpr hn_pos).le).trans_eq
        (inv_mul_cancel₀ hn_pos.ne')
    refine TopologicalSpace.isSeparable_univ_iff.mp ?_
    rw [← huniv]
    exact TopologicalSpace.IsSeparable.iUnion fun n ↦ by
      rw [← Set.image_smul]
      exact hB.image (continuous_const_smul (n : ℝ))
  · intro hE
    exact TopologicalSpace.IsSeparable.of_separableSpace (h := hE) _

/-- The closed unit ball of a real seminormed space has measure of non-separability `1` if and
only if the space is non-separable. -/
theorem nonseparability_closedBall_zero_one_eq_one_iff :
    nonseparability (closedBall (0 : E) 1) = 1 ↔ ¬ TopologicalSpace.SeparableSpace E := by
  rw [← nonseparability_closedBall_zero_one_eq_zero_iff]
  rcases nonseparability_closedBall_zero_one_eq_zero_or_one (E := E) with h0 | h1
  · simp [h0]
  · simp [h1]

end UnitBallDichotomy

section StrongDualAndLp

/-- **Predual separability theorem**: if the strong dual `StrongDual 𝕜 E` of a normed space over
an `RCLike` field is separable, then `E` itself is separable. -/
theorem _root_.NormedSpace.separableSpace_of_separableSpace_strongDual
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)) :
    TopologicalSpace.SeparableSpace E := by
  obtain ⟨t, ht_cnt, ht_ne, -, hnorm⟩ :=
    (TopologicalSpace.isSeparable_univ_iff.mpr h).exists_countable_norming
  let S : Submodule 𝕜 E := Submodule.span 𝕜 t
  have hcl : closure (S : Set E) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    change x ∈ S.topologicalClosure
    rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
    intro f hf
    have hf0 : ‖f‖ ≤ 0 := by
      rw [hnorm f (mem_univ f)]
      refine csSup_le (ht_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      simp [hf z (Submodule.subset_span hz)]
    have hfeq : f = 0 := norm_le_zero_iff.mp hf0
    simp [hfeq]
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set E) := by
    rw [← hcl]
    exact (ht_cnt.isSeparable.span (R := 𝕜)).closure
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

/-- Dual unit-ball comparison for `Metric.nonseparability`: for any normed space `E` over an
`RCLike` field `𝕜`, the measure of non-separability of the closed unit ball of `E` is at most that
of the closed unit ball of `StrongDual 𝕜 E`. -/
theorem nonseparability_closedBall_le_strongDual
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    nonseparability (closedBall (0 : E) 1) ≤
      nonseparability (closedBall (0 : StrongDual 𝕜 E) 1) := by
  have : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : NormedSpace ℝ (StrongDual 𝕜 E) := NormedSpace.restrictScalars ℝ 𝕜 (StrongDual 𝕜 E)
  rcases nonseparability_closedBall_zero_one_eq_zero_or_one (E := StrongDual 𝕜 E) with h0 | h1
  · have hsepE : TopologicalSpace.SeparableSpace E :=
      NormedSpace.separableSpace_of_separableSpace_strongDual
        (nonseparability_closedBall_zero_one_eq_zero_iff.mp h0)
    rw [h0, nonseparability_closedBall_zero_one_eq_zero_iff.mpr hsepE]
  · rw [h1]
    exact nonseparability_closedBall_zero_one_le_one

private lemma norm_ite_bool_one_neg_one {𝕜 : Type*} [RCLike 𝕜] (b : Bool) :
    ‖(if b then (1 : 𝕜) else -1)‖ = 1 := by
  cases b <;> simp

private lemma norm_sub_ite_bool_eq_two {𝕜 : Type*} [RCLike 𝕜] {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    ‖(if b₁ then (1 : 𝕜) else -1) - (if b₂ then (1 : 𝕜) else -1)‖ = 2 := by
  cases b₁ <;> cases b₂
  · exact (hne rfl).elim
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show (-1 : 𝕜) - 1 = -(2 : 𝕜) by ring, norm_neg, RCLike.norm_ofNat]
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show (1 : 𝕜) - -1 = (2 : 𝕜) by ring, RCLike.norm_ofNat]
  · exact (hne rfl).elim

/-- The set of sequences in `ℓ^∞(ℕ, 𝕜)` whose coordinates all have modulus `1` has measure of
non-separability equal to `1`. -/
theorem _root_.lp.nonseparability_unitSphereCoord_eq_one {𝕜 : Type*} [RCLike 𝕜] :
    Metric.nonseparability {θ : lp (fun _ : ℕ ↦ 𝕜) ∞ | ∀ n, ‖(θ : ℕ → 𝕜) n‖ = 1} = 1 := by
  set U : Set (lp (fun _ : ℕ ↦ 𝕜) ∞) := {θ | ∀ n, ‖(θ : ℕ → 𝕜) n‖ = 1}
  have hsub : U ⊆ closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) ∞) 1 := fun θ hθ ↦ by
    rw [mem_closedBall_zero_iff]
    exact lp.norm_le_of_forall_le zero_le_one fun n ↦ (hθ n).le
  have hU_bdd : IsBounded U := isBounded_closedBall.subset hsub
  refine le_antisymm
    ((nonseparability_mono hsub isBounded_closedBall).trans
      nonseparability_closedBall_zero_one_le_one) ?_
  refine le_csInf (nonempty_setOf_hasCountableClosedNet hU_bdd) fun ε ⟨_, hnet⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hS_cnt, hS_cov⟩ := hnet
  let φ : (ℕ → Bool) → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun b ↦
    ⟨fun n ↦ if b n then 1 else -1, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (norm_ite_bool_one_neg_one (b n)).le⟩⟩
  have hφ_mem : ∀ b : ℕ → Bool, φ b ∈ U := fun b n ↦ norm_ite_bool_one_neg_one (b n)
  have hφ_sep : ∀ {b₁ b₂ : ℕ → Bool}, b₁ ≠ b₂ → 2 ≤ dist (φ b₁) (φ b₂) := by
    intro b₁ b₂ hne
    obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hne
    have hcoord : (2 : ℝ) = ‖(φ b₁ - φ b₂) n₀‖ :=
      (norm_sub_ite_bool_eq_two (𝕜 := 𝕜) hn₀).symm
    rw [dist_eq_norm, hcoord]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (φ b₁ - φ b₂) n₀
  choose g hg_mem hg_dist using fun b : ℕ → Bool ↦ hS_cov (φ b) (hφ_mem b)
  let g' : (ℕ → Bool) → S := fun b ↦ ⟨g b, hg_mem b⟩
  have hg'_inj : Function.Injective g' := by
    intro b₁ b₂ heq
    have hgb : g b₁ = g b₂ := congrArg Subtype.val heq
    by_contra hne
    have h2 : 2 ≤ dist (φ b₁) (φ b₂) := hφ_sep hne
    have htri : dist (φ b₁) (φ b₂) ≤ 2 * ε := by
      calc
        dist (φ b₁) (φ b₂) ≤ dist (φ b₁) (g b₁) + dist (g b₁) (φ b₂) :=
          dist_triangle (φ b₁) (g b₁) (φ b₂)
        _ = dist (φ b₁) (g b₁) + dist (φ b₂) (g b₂) := by rw [hgb, dist_comm (g b₂) (φ b₂)]
        _ ≤ ε + ε := add_le_add (hg_dist b₁) (hg_dist b₂)
        _ = 2 * ε := (two_mul ε).symm
    linarith
  have : Countable S := hS_cnt.to_subtype
  have : Countable (ℕ → Bool) := hg'_inj.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he (fun n ↦ !(e n n))
  have hkk : e k k = !(e k k) := congrFun hk k
  cases hval : e k k <;> simp [hval] at hkk

/-- The closed unit ball in `ℓ^∞(ℕ, 𝕜)` over an `RCLike` field has measure of non-separability
equal to `1`. -/
theorem _root_.lp.nonseparability_closedBall_infty_nat {𝕜 : Type*} [RCLike 𝕜] :
    Metric.nonseparability (closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) ∞) 1) = 1 := by
  refine le_antisymm nonseparability_closedBall_zero_one_le_one ?_
  refine (lp.nonseparability_unitSphereCoord_eq_one (𝕜 := 𝕜)).symm.trans_le
    (nonseparability_mono (fun θ hθ ↦ ?_) isBounded_closedBall)
  rw [mem_closedBall_zero_iff]
  exact lp.norm_le_of_forall_le zero_le_one fun n ↦ (hθ n).le

/-- Non-separability of `ℓ^∞(ℕ, 𝕜)` over any `RCLike` field. -/
theorem _root_.lp.not_separableSpace_infty_nat {𝕜 : Type*} [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  have : NormedSpace ℝ (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    NormedSpace.restrictScalars ℝ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)
  exact nonseparability_closedBall_zero_one_eq_one_iff.mp lp.nonseparability_closedBall_infty_nat

/-- Infinite-dimensional separable witness: the closed unit ball in `ℓ¹(ℕ, ℝ)` has measure of
non-separability `0`. -/
theorem nonseparability_closedBall_lp_one_eq_zero :
    nonseparability (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) = 0 := by
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace ENNReal.one_ne_top
  exact nonseparability_closedBall_zero_one_eq_zero_iff.mpr hsep

/-- Strict separation witness between `Metric.nonseparability` and
`Metric.hausdorffNoncompactness`: on the closed unit ball of `ℓ¹(ℕ, ℝ)`, the measure of
non-separability vanishes whereas the Hausdorff measure of noncompactness equals `1`. -/
theorem nonseparability_lt_hausdorffNoncompactness_lp_one_witness :
    nonseparability (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) = 0 ∧
      hausdorffNoncompactness (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) = 1 := by
  refine ⟨nonseparability_closedBall_lp_one_eq_zero, ?_⟩
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun _ ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 1)).finite
  exact hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional hinf 0

end StrongDualAndLp

end Metric
