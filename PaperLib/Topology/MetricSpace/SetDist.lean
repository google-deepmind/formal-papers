module

public import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Topology.FixedPoint.BestProximity

/-!
# Infimal Set Distance Extensions and Finite-Horizon Tube Distance

This module extends the pseudometric theory of the canonical infimal set distance
`Metric.setInfDist A B = (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal`
(`PaperLib.MeasureTheory.Geometric.SelfSimilarCovering`) between subsets of a pseudometric
space `X` and develops the associated finite-horizon discrete-time tube distance
`Metric.tubeDist T Y₁ Y₂ = ∑ t ∈ Finset.range (T + 1), setInfDist (Y₁ t) (Y₂ t)` between
set-valued trajectories `Y₁ Y₂ : ℕ → Set X`.

In contrast to the Pompeiu--Hausdorff metric `Metric.hausdorffDist` (which measures set equality up
to closure), `Metric.setInfDist` measures guaranteed metric separation (set-valued
distinguishability): two nonempty compact and closed subsets have strictly positive
`Metric.setInfDist` if and only if they are disjoint, and two bounded sets enclosed in balls around
centers `c₁, c₂` with radii `r₁, r₂` satisfy `max 0 (dist c₁ c₂ - r₁ - r₂) ≤ setInfDist A B`.

## Main declarations

- `Metric.setInfDist_eq_sInf_dist`, `Metric.setInfDist_eq_zero_of_not_disjoint`,
  `Metric.setInfDist_self_of_nonempty`:
  real `sInf` bridge, intersection vanishing, and nonempty self-distance identities for
  `Metric.setInfDist` (extending `Metric.setInfDist_self` from
  `PaperLib.Topology.FixedPoint.BestProximity`).
- `Metric.setInfDist_le_infDist_of_mem`, `Metric.le_setInfDist_iff_infDist`,
  `Metric.setInfDist_eq_sInf_infDist`, `Metric.setInfDist_closure_left`,
  `Metric.setInfDist_closure_right`, `Metric.setInfDist_closure`,
  `Metric.setInfDist_singleton_singleton`, `Metric.setInfDist_mono_left`,
  `Metric.setInfDist_mono_right`, `Metric.setInfDist_mono`,
  `Metric.setInfDist_le_hausdorffDist`, `Metric.setInfDist_isometry_image`:
  iterated-infimum bridge to `Metric.infDist`, closure invariance, singleton reduction, inclusion
  antitonicity, Hausdorff comparison, and isometry invariance.
- `Metric.sub_le_setInfDist_of_forall_dist_le`,
  `Metric.max_zero_sub_le_setInfDist_of_forall_dist_le`,
  `Metric.dist_sub_sSup_le_setInfDist`, `Metric.sub_sSup_le_setInfDist`,
  `Metric.sub_sSup_le_setInfDist_of_isBounded`, `Metric.sub_le_setInfDist_closedBall`,
  `Metric.max_zero_sub_le_setInfDist_closedBall`:
  four-point triangle-inequality center--radius lower bounds on `Metric.setInfDist`.
- `Metric.setInfDist_pos_of_isCompact_isClosed_disjoint`,
  `Metric.setInfDist_pos_of_isClosed_isCompact_disjoint`,
  `Metric.setInfDist_eq_zero_iff_not_disjoint_of_isCompact_isClosed`:
  strict separation and vanishing equivalence for disjoint compact and closed subsets.
- `Metric.tubeDist`, `Metric.tubeDist_def`, `Metric.tubeDist_zero`, `Metric.tubeDist_succ`,
  `Metric.tubeDist_nonneg`, `Metric.tubeDist_comm`, `Metric.tubeDist_self`,
  `Metric.tubeDist_self_of_nonempty`, `Metric.setInfDist_le_tubeDist`,
  `Metric.tubeDist_mono_horizon`, `Metric.tubeDist_pos_of_exists_le`, `Metric.tubeDist_pos_iff`,
  `Metric.tubeDist_ge_sum_of_forall_le`, `Metric.sum_max_zero_sub_le_tubeDist`,
  `Metric.sum_max_zero_sub_sSup_le_tubeDist`, `Metric.tubeDist_isometry_image`:
  finite-horizon discrete-time tube distance, positivity criteria, summed center--radius lower
  bounds, and isometry invariance.
- `Metric.setInfDist_closedBall_zero_one_four_one`,
  `Metric.setInfDist_closedBall_zero_one_four_one_pos`,
  `Metric.setInfDist_closedBall_zero_two_three_two`,
  `Metric.setInfDist_closedBall_zero_two_three_two_lt_sub_abs`,
  `Metric.setInfDist_empty_singleton_witness`,
  `Metric.setInfDist_closedBall_planar_zero_one_three_four_one`,
  `Metric.tubeDist_planar_closedBall_eq`,
  `Metric.tubeDist_planar_closedBall_pos`:
  concrete separation, overlapping-ball counterexample, empty-set boundary sharpness, and planar
  Euclidean witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## References

* Aditya Deole, Mehran Mesbahi, *Estimation-Aware Trajectory Optimization with Set-Valued
  Measurement Uncertainties*, arXiv:2501.09192 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Metric

/-! ### Infimal Set Distance Extensions -/

section SetInfDist

variable {X : Type*} [PseudoMetricSpace X]

private lemma bddBelow_setInfDist_set (A B : Set X) :
    BddBelow {d : ℝ | ∃ v ∈ A, ∃ w ∈ B, d = dist v w} :=
  ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩

private lemma nonempty_setInfDist_set {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    {d : ℝ | ∃ v ∈ A, ∃ w ∈ B, d = dist v w}.Nonempty := by
  obtain ⟨v, hv⟩ := hA
  obtain ⟨w, hw⟩ := hB
  exact ⟨dist v w, v, hv, w, hw, rfl⟩

/-- Real `sInf` characterization of `Metric.setInfDist`: under Mathlib's totalized `sInf ∅ = 0`
convention on `ℝ`, `setInfDist A B = sInf {d : ℝ | ∃ v ∈ A, ∃ w ∈ B, d = dist v w}`. -/
theorem setInfDist_eq_sInf_dist (A B : Set X) :
    setInfDist A B = sInf {d : ℝ | ∃ v ∈ A, ∃ w ∈ B, d = dist v w} := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_setInfDist_set hA hB) ?_
    rintro _ ⟨v, hv, w, hw, rfl⟩
    exact setInfDist_le_dist hv hw
  · exact (le_setInfDist_iff hA hB).mpr fun v hv w hw ↦
      csInf_le (bddBelow_setInfDist_set A B) ⟨v, hv, w, hw, rfl⟩

/-- If `A` and `B` are not disjoint, their infimal distance vanishes. -/
theorem setInfDist_eq_zero_of_not_disjoint {A B : Set X} (h : ¬ Disjoint A B) :
    setInfDist A B = 0 := by
  obtain ⟨x, hxA, hxB⟩ := Set.not_disjoint_iff.mp h
  exact le_antisymm ((setInfDist_le_dist hxA hxB).trans_eq (dist_self x)) (setInfDist_nonneg A B)

/-- The infimal distance from a nonempty set `A` to itself vanishes. -/
theorem setInfDist_self_of_nonempty {A : Set X} (hA : A.Nonempty) : setInfDist A A = 0 := by
  obtain ⟨x, hx⟩ := hA
  exact le_antisymm ((setInfDist_le_dist hx hx).trans_eq (dist_self x)) (setInfDist_nonneg A A)

/-- For `v ∈ A` and nonempty `B`, `setInfDist A B` is bounded above by the point-to-set distance
`infDist v B`. -/
theorem setInfDist_le_infDist_of_mem {A B : Set X} {v : X} (hv : v ∈ A) (hB : B.Nonempty) :
    setInfDist A B ≤ infDist v B :=
  (le_infDist hB).mpr fun _ hw ↦ setInfDist_le_dist hv hw

/-- For nonempty subsets `A` and `B`, `c ≤ setInfDist A B` holds if and only if `c ≤ infDist v B`
for every `v ∈ A`. -/
theorem le_setInfDist_iff_infDist {A B : Set X} {c : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    c ≤ setInfDist A B ↔ ∀ v ∈ A, c ≤ infDist v B := by
  simp_rw [le_setInfDist_iff hA hB, le_infDist hB]

private lemma bddBelow_image_infDist (A B : Set X) :
    BddBelow ((fun v ↦ infDist v B) '' A) :=
  ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ infDist_nonneg⟩

/-- Iterated-infimum representation of `Metric.setInfDist` in terms of `Metric.infDist`. -/
theorem setInfDist_eq_sInf_infDist (A B : Set X) :
    setInfDist A B = sInf ((fun v ↦ infDist v B) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · refine (setInfDist_empty_right A).trans (le_antisymm ?_ ?_).symm
    · obtain ⟨v, hv⟩ := hA
      exact (csInf_le (bddBelow_image_infDist A ∅) ⟨v, hv, rfl⟩).trans_eq infDist_empty
    · exact Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ infDist_nonneg
  · refine le_antisymm ?_ ?_
    · refine le_csInf (hA.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact setInfDist_le_infDist_of_mem hv hB
    · refine (le_setInfDist_iff hA hB).mpr fun v hv w hw ↦ ?_
      exact (csInf_le (bddBelow_image_infDist A B) ⟨v, hv, rfl⟩).trans
        (infDist_le_dist_of_mem hw)

/-- Replacing the right-hand set by its closure does not change `Metric.setInfDist`. -/
@[simp, grind =]
theorem setInfDist_closure_right (A B : Set X) : setInfDist A (closure B) = setInfDist A B := by
  simp_rw [setInfDist_eq_sInf_infDist, infDist_closure]

/-- Replacing the left-hand set by its closure does not change `Metric.setInfDist`. -/
@[simp, grind =]
theorem setInfDist_closure_left (A B : Set X) : setInfDist (closure A) B = setInfDist A B := by
  rw [setInfDist_comm, setInfDist_closure_right, setInfDist_comm]

/-- Replacing both sets by their closures does not change `Metric.setInfDist`. -/
theorem setInfDist_closure (A B : Set X) :
    setInfDist (closure A) (closure B) = setInfDist A B := by
  simp

/-- The infimal distance between two singletons `{a}` and `{b}` equals `dist a b`. -/
theorem setInfDist_singleton_singleton (a b : X) : setInfDist {a} {b} = dist a b := by
  rw [setInfDist_singleton_left, infDist_singleton]

/-- Left-hand inclusion antitonicity of `Metric.setInfDist`: if `A₁` is nonempty and `A₁ ⊆ A₂`,
then `setInfDist A₂ B ≤ setInfDist A₁ B`. -/
theorem setInfDist_mono_left {A₁ A₂ B : Set X} (hA₁ : A₁.Nonempty) (hsub : A₁ ⊆ A₂) :
    setInfDist A₂ B ≤ setInfDist A₁ B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · exact (le_setInfDist_iff hA₁ hB).mpr fun _ hv _ hw ↦ setInfDist_le_dist (hsub hv) hw

/-- Right-hand inclusion antitonicity of `Metric.setInfDist`: if `B₁` is nonempty and `B₁ ⊆ B₂`,
then `setInfDist A B₂ ≤ setInfDist A B₁`. -/
theorem setInfDist_mono_right {A B₁ B₂ : Set X} (hB₁ : B₁.Nonempty) (hsub : B₁ ⊆ B₂) :
    setInfDist A B₂ ≤ setInfDist A B₁ := by
  rw [setInfDist_comm A B₂, setInfDist_comm A B₁]
  exact setInfDist_mono_left hB₁ hsub

/-- Two-sided inclusion antitonicity of `Metric.setInfDist` on nonempty subsets. -/
theorem setInfDist_mono {A₁ A₂ B₁ B₂ : Set X} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : setInfDist A₂ B₂ ≤ setInfDist A₁ B₁ :=
  (setInfDist_mono_left hA₁ hA).trans (setInfDist_mono_right hB₁ hB)

/-- For nonempty subsets at finite Hausdorff extended distance, `Metric.setInfDist` is bounded
above by `Metric.hausdorffDist`. -/
theorem setInfDist_le_hausdorffDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hfin : hausdorffEDist A B ≠ ⊤) : setInfDist A B ≤ hausdorffDist A B := by
  obtain ⟨v, hv⟩ := hA
  exact (setInfDist_le_infDist_of_mem hv hB).trans (infDist_le_hausdorffDist_of_mem hv hfin)

/-! ### Center--Radius Lower Bounds and Compact Separation -/

/-- Four-point triangle-inequality lower bound on `Metric.setInfDist`: if `A` and `B` are
nonempty, every point of `A` lies within `r₁` of `c₁`, and every point of `B` lies within `r₂` of
`c₂`, then `dist c₁ c₂ - r₁ - r₂ ≤ setInfDist A B`. -/
theorem sub_le_setInfDist_of_forall_dist_le {A B : Set X} {c₁ c₂ : X} {r₁ r₂ : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hc₁ : ∀ v ∈ A, dist c₁ v ≤ r₁)
    (hc₂ : ∀ w ∈ B, dist c₂ w ≤ r₂) : dist c₁ c₂ - r₁ - r₂ ≤ setInfDist A B := by
  refine (le_setInfDist_iff hA hB).mpr fun v hv w hw ↦ ?_
  have htri : dist c₁ c₂ ≤ dist c₁ v + dist v w + dist w c₂ := dist_triangle4 c₁ v w c₂
  have hwc₂ : dist w c₂ ≤ r₂ := (dist_comm w c₂).trans_le (hc₂ w hw)
  linarith [hc₁ v hv]

/-- Clamped nonnegativity-preserving center--radius lower bound on `Metric.setInfDist`: under the
hypotheses of `Metric.sub_le_setInfDist_of_forall_dist_le`,
`max 0 (dist c₁ c₂ - r₁ - r₂) ≤ setInfDist A B`. -/
theorem max_zero_sub_le_setInfDist_of_forall_dist_le {A B : Set X} {c₁ c₂ : X} {r₁ r₂ : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hc₁ : ∀ v ∈ A, dist c₁ v ≤ r₁)
    (hc₂ : ∀ w ∈ B, dist c₂ w ≤ r₂) : max 0 (dist c₁ c₂ - r₁ - r₂) ≤ setInfDist A B :=
  max_le (setInfDist_nonneg A B) (sub_le_setInfDist_of_forall_dist_le hA hB hc₁ hc₂)

/-- Unclamped supremum-radius lower bound on `Metric.setInfDist` for nonempty subsets whose
distances from centers `c₁` and `c₂` are bounded above. -/
theorem dist_sub_sSup_le_setInfDist {A B : Set X} {c₁ c₂ : X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : BddAbove ((dist c₁ ·) '' A)) (hbB : BddAbove ((dist c₂ ·) '' B)) :
    dist c₁ c₂ - sSup ((dist c₁ ·) '' A) - sSup ((dist c₂ ·) '' B) ≤ setInfDist A B :=
  sub_le_setInfDist_of_forall_dist_le hA hB
    (fun v hv ↦ le_csSup hbA ⟨v, hv, rfl⟩)
    (fun w hw ↦ le_csSup hbB ⟨w, hw, rfl⟩)

/-- Supremum-radius lower bound on `Metric.setInfDist`: for nonempty subsets `A` and `B` with
bounded distances from `c₁` and `c₂`,
`max 0 (dist c₁ c₂ - sSup ((dist c₁ ·) '' A) - sSup ((dist c₂ ·) '' B)) ≤ setInfDist A B`. -/
theorem sub_sSup_le_setInfDist {A B : Set X} {c₁ c₂ : X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : BddAbove ((dist c₁ ·) '' A)) (hbB : BddAbove ((dist c₂ ·) '' B)) :
    max 0 (dist c₁ c₂ - sSup ((dist c₁ ·) '' A) - sSup ((dist c₂ ·) '' B)) ≤ setInfDist A B :=
  max_le (setInfDist_nonneg A B) (dist_sub_sSup_le_setInfDist hA hB hbA hbB)

/-- Bounded-set specialization of `Metric.sub_sSup_le_setInfDist`. -/
theorem sub_sSup_le_setInfDist_of_isBounded {A B : Set X} (c₁ c₂ : X) (hA : A.Nonempty)
    (hB : B.Nonempty) (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    max 0 (dist c₁ c₂ - sSup ((dist c₁ ·) '' A) - sSup ((dist c₂ ·) '' B)) ≤ setInfDist A B := by
  obtain ⟨R₁, hR₁⟩ := hbA.subset_closedBall c₁
  obtain ⟨R₂, hR₂⟩ := hbB.subset_closedBall c₂
  refine sub_sSup_le_setInfDist hA hB ⟨R₁, ?_⟩ ⟨R₂, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (dist_comm c₁ v).trans_le (mem_closedBall.mp (hR₁ hv))
  · rintro _ ⟨w, hw, rfl⟩
    exact (dist_comm c₂ w).trans_le (mem_closedBall.mp (hR₂ hw))

/-- Unclamped lower bound on `Metric.setInfDist` between two closed balls of nonnegative radii. -/
theorem sub_le_setInfDist_closedBall {c₁ c₂ : X} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    dist c₁ c₂ - r₁ - r₂ ≤ setInfDist (closedBall c₁ r₁) (closedBall c₂ r₂) :=
  sub_le_setInfDist_of_forall_dist_le ⟨c₁, mem_closedBall_self hr₁⟩ ⟨c₂, mem_closedBall_self hr₂⟩
    (fun _ hv ↦ mem_closedBall'.mp hv) (fun _ hw ↦ mem_closedBall'.mp hw)

/-- Closed-ball specialization of the center--radius lower bound: for `0 ≤ r₁` and `0 ≤ r₂`,
`max 0 (dist c₁ c₂ - r₁ - r₂) ≤ setInfDist (closedBall c₁ r₁) (closedBall c₂ r₂)`. -/
theorem max_zero_sub_le_setInfDist_closedBall {c₁ c₂ : X} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) :
    max 0 (dist c₁ c₂ - r₁ - r₂) ≤ setInfDist (closedBall c₁ r₁) (closedBall c₂ r₂) :=
  max_le (setInfDist_nonneg _ _) (sub_le_setInfDist_closedBall hr₁ hr₂)

/-- If `A` is compact and nonempty, `B` is closed and nonempty, and `A` and `B` are disjoint in a
pseudometric space, then `0 < setInfDist A B`. -/
theorem setInfDist_pos_of_isCompact_isClosed_disjoint {A B : Set X} (hA : IsCompact A)
    (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hd : Disjoint A B) :
    0 < setInfDist A B := by
  obtain ⟨v, hv, hvmin⟩ := hA.exists_isMinOn hAne (continuous_infDist_pt B).continuousOn
  have hvnotB : v ∉ B := hd.notMem_of_mem_left hv
  have hpos : 0 < infDist v B := (hB.notMem_iff_infDist_pos hBne).mp hvnotB
  refine hpos.trans_le ?_
  exact (le_setInfDist_iff_infDist hAne hBne).mpr fun v' hv' ↦ hvmin hv'

/-- Symmetric form of `Metric.setInfDist_pos_of_isCompact_isClosed_disjoint` when `A` is closed
and `B` is compact. -/
theorem setInfDist_pos_of_isClosed_isCompact_disjoint {A B : Set X} (hA : IsClosed A)
    (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) (hd : Disjoint A B) :
    0 < setInfDist A B := by
  rw [setInfDist_comm]
  exact setInfDist_pos_of_isCompact_isClosed_disjoint hB hA hBne hAne hd.symm

/-- For a nonempty compact set `A` and a nonempty closed set `B` in a pseudometric space,
`setInfDist A B = 0` holds if and only if `A` and `B` are not disjoint. -/
theorem setInfDist_eq_zero_iff_not_disjoint_of_isCompact_isClosed {A B : Set X} (hA : IsCompact A)
    (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    setInfDist A B = 0 ↔ ¬ Disjoint A B := by
  constructor
  · intro h0 hd
    exact (setInfDist_pos_of_isCompact_isClosed_disjoint hA hB hAne hBne hd).ne' h0
  · exact setInfDist_eq_zero_of_not_disjoint

end SetInfDist

section SetInfDistIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Invariance of `Metric.setInfDist` under isometries. -/
theorem setInfDist_isometry_image {f : X → Y} (hf : Isometry f) (A B : Set X) :
    setInfDist (f '' A) (f '' B) = setInfDist A B := by
  simp only [setInfDist_eq_sInf_infDist, Set.image_image, infDist_image hf]

end SetInfDistIsometry

/-! ### Finite-Horizon Tube Distance -/

section TubeDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The finite-horizon discrete-time tube distance
$\sum_{t = 0}^{T} \mathrm{setInfDist}(Y_1(t), Y_2(t))$ between two set-valued trajectories
`Y₁ Y₂ : ℕ → Set X` over `{0, …, T}`. -/
noncomputable def tubeDist (T : ℕ) (Y₁ Y₂ : ℕ → Set X) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), setInfDist (Y₁ t) (Y₂ t)

/-- Unfolding lemma for `Metric.tubeDist`. -/
theorem tubeDist_def (T : ℕ) (Y₁ Y₂ : ℕ → Set X) :
    tubeDist T Y₁ Y₂ = ∑ t ∈ Finset.range (T + 1), setInfDist (Y₁ t) (Y₂ t) :=
  rfl

/-- At horizon `T = 0`, `Metric.tubeDist 0 Y₁ Y₂` reduces to `setInfDist (Y₁ 0) (Y₂ 0)`. -/
@[simp, grind =]
theorem tubeDist_zero (Y₁ Y₂ : ℕ → Set X) :
    tubeDist 0 Y₁ Y₂ = setInfDist (Y₁ 0) (Y₂ 0) := by
  simp [tubeDist_def]

/-- Horizon-step recurrence for `Metric.tubeDist`. -/
theorem tubeDist_succ (T : ℕ) (Y₁ Y₂ : ℕ → Set X) :
    tubeDist (T + 1) Y₁ Y₂ = tubeDist T Y₁ Y₂ + setInfDist (Y₁ (T + 1)) (Y₂ (T + 1)) := by
  simp [tubeDist_def, Finset.sum_range_succ]

/-- Nonnegativity of `Metric.tubeDist`. -/
theorem tubeDist_nonneg {T : ℕ} {Y₁ Y₂ : ℕ → Set X} : 0 ≤ tubeDist T Y₁ Y₂ :=
  Finset.sum_nonneg fun _ _ ↦ setInfDist_nonneg _ _

/-- Symmetry of `Metric.tubeDist`. -/
theorem tubeDist_comm (T : ℕ) (Y₁ Y₂ : ℕ → Set X) :
    tubeDist T Y₁ Y₂ = tubeDist T Y₂ Y₁ := by
  simp_rw [tubeDist_def, setInfDist_comm]

/-- Self-distance vanishes for `Metric.tubeDist` when every set along the horizon is nonempty. -/
theorem tubeDist_self_of_nonempty {T : ℕ} {Y : ℕ → Set X} (hY : ∀ t ≤ T, (Y t).Nonempty) :
    tubeDist T Y Y = 0 := by
  rw [tubeDist_def]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  exact setInfDist_self_of_nonempty (hY t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))

/-- Self-distance vanishes unconditionally for `Metric.tubeDist`. -/
@[simp, grind =]
theorem tubeDist_self (T : ℕ) (Y : ℕ → Set X) : tubeDist T Y Y = 0 := by
  simp [tubeDist_def, setInfDist_self]

/-- Every instantaneous set distance `setInfDist (Y₁ t) (Y₂ t)` for `t ≤ T` bounds
`tubeDist T Y₁ Y₂` from below. -/
theorem setInfDist_le_tubeDist {T t : ℕ} (ht : t ≤ T) (Y₁ Y₂ : ℕ → Set X) :
    setInfDist (Y₁ t) (Y₂ t) ≤ tubeDist T Y₁ Y₂ := by
  rw [tubeDist_def]
  exact Finset.single_le_sum (fun _ _ ↦ setInfDist_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Monotonicity of `Metric.tubeDist` with respect to the horizon length. -/
theorem tubeDist_mono_horizon {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (Y₁ Y₂ : ℕ → Set X) :
    tubeDist T₁ Y₁ Y₂ ≤ tubeDist T₂ Y₁ Y₂ := by
  rw [tubeDist_def, tubeDist_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hT 1))
    fun _ _ _ ↦ setInfDist_nonneg _ _

/-- If `0 < setInfDist (Y₁ t) (Y₂ t)` holds at some step `t ≤ T`, then `0 < tubeDist T Y₁ Y₂`. -/
theorem tubeDist_pos_of_exists_le {T : ℕ} {Y₁ Y₂ : ℕ → Set X}
    (h : ∃ t ≤ T, 0 < setInfDist (Y₁ t) (Y₂ t)) : 0 < tubeDist T Y₁ Y₂ := by
  obtain ⟨t, ht, hpos⟩ := h
  exact hpos.trans_le (setInfDist_le_tubeDist ht Y₁ Y₂)

/-- Strict positivity characterization of `Metric.tubeDist`: `0 < tubeDist T Y₁ Y₂` holds if and
only if `0 < setInfDist (Y₁ t) (Y₂ t)` at some step `t ≤ T`. -/
theorem tubeDist_pos_iff {T : ℕ} {Y₁ Y₂ : ℕ → Set X} :
    0 < tubeDist T Y₁ Y₂ ↔ ∃ t ≤ T, 0 < setInfDist (Y₁ t) (Y₂ t) := by
  constructor
  · intro hpos
    rw [tubeDist_def, Finset.sum_pos_iff_of_nonneg fun _ _ ↦ setInfDist_nonneg _ _] at hpos
    obtain ⟨t, ht, htpos⟩ := hpos
    exact ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), htpos⟩
  · exact tubeDist_pos_of_exists_le

/-- Pointwise lower bounds `b t ≤ setInfDist (Y₁ t) (Y₂ t)` for all `t ≤ T` sum to a lower bound
on `Metric.tubeDist T Y₁ Y₂`. -/
theorem tubeDist_ge_sum_of_forall_le {T : ℕ} {Y₁ Y₂ : ℕ → Set X} {b : ℕ → ℝ}
    (h : ∀ t ≤ T, b t ≤ setInfDist (Y₁ t) (Y₂ t)) :
    ∑ t ∈ Finset.range (T + 1), b t ≤ tubeDist T Y₁ Y₂ := by
  rw [tubeDist_def]
  exact Finset.sum_le_sum fun t ht ↦ h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))

/-- Summed center--radius lower bound on `Metric.tubeDist` over the horizon `{0, …, T}`. -/
theorem sum_max_zero_sub_le_tubeDist {T : ℕ} {Y₁ Y₂ : ℕ → Set X} {c₁ c₂ : ℕ → X}
    {r₁ r₂ : ℕ → ℝ} (hY₁ : ∀ t ≤ T, (Y₁ t).Nonempty) (hY₂ : ∀ t ≤ T, (Y₂ t).Nonempty)
    (hr₁ : ∀ t ≤ T, ∀ v ∈ Y₁ t, dist (c₁ t) v ≤ r₁ t)
    (hr₂ : ∀ t ≤ T, ∀ w ∈ Y₂ t, dist (c₂ t) w ≤ r₂ t) :
    ∑ t ∈ Finset.range (T + 1), max 0 (dist (c₁ t) (c₂ t) - r₁ t - r₂ t) ≤
      tubeDist T Y₁ Y₂ :=
  tubeDist_ge_sum_of_forall_le fun t ht ↦
    max_zero_sub_le_setInfDist_of_forall_dist_le (hY₁ t ht) (hY₂ t ht) (hr₁ t ht) (hr₂ t ht)

/-- Summed supremum-radius lower bound on `Metric.tubeDist` over `{0, …, T}`. -/
theorem sum_max_zero_sub_sSup_le_tubeDist {T : ℕ} {Y₁ Y₂ : ℕ → Set X} {c₁ c₂ : ℕ → X}
    (hY₁ : ∀ t ≤ T, (Y₁ t).Nonempty) (hY₂ : ∀ t ≤ T, (Y₂ t).Nonempty)
    (hb₁ : ∀ t ≤ T, BddAbove ((dist (c₁ t) ·) '' Y₁ t))
    (hb₂ : ∀ t ≤ T, BddAbove ((dist (c₂ t) ·) '' Y₂ t)) :
    ∑ t ∈ Finset.range (T + 1),
        max 0 (dist (c₁ t) (c₂ t) - sSup ((dist (c₁ t) ·) '' Y₁ t) -
          sSup ((dist (c₂ t) ·) '' Y₂ t)) ≤
      tubeDist T Y₁ Y₂ :=
  tubeDist_ge_sum_of_forall_le fun t ht ↦
    sub_sSup_le_setInfDist (hY₁ t ht) (hY₂ t ht) (hb₁ t ht) (hb₂ t ht)

end TubeDist

section TubeDistIsometry

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Invariance of `Metric.tubeDist` under pointwise image by an isometry. -/
theorem tubeDist_isometry_image {f : X → Y} (hf : Isometry f) (T : ℕ) (Y₁ Y₂ : ℕ → Set X) :
    tubeDist T (fun t ↦ f '' Y₁ t) (fun t ↦ f '' Y₂ t) = tubeDist T Y₁ Y₂ := by
  simp only [tubeDist_def, setInfDist_isometry_image hf]

end TubeDistIsometry

/-! ### Concrete Separation, Sharpness, and Planar Euclidean Witnesses -/

section Witnesses

/-- Disjoint unit closed balls `closedBall 0 1` and `closedBall 4 1` in `ℝ` have exact infimal
distance `2`, attaining the center--radius lower bound `max 0 (dist 0 4 - 1 - 1) = 2`. -/
theorem setInfDist_closedBall_zero_one_four_one :
    setInfDist (closedBall (0 : ℝ) 1) (closedBall (4 : ℝ) 1) = 2 := by
  refine le_antisymm ?_ ?_
  · have h1 : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by
      rw [mem_closedBall, Real.dist_eq]
      norm_num
    have h3 : (3 : ℝ) ∈ closedBall (4 : ℝ) 1 := by
      rw [mem_closedBall, Real.dist_eq]
      norm_num
    refine (setInfDist_le_dist h1 h3).trans_eq ?_
    rw [Real.dist_eq]
    norm_num
  · refine le_trans ?_ (sub_le_setInfDist_closedBall (c₁ := (0 : ℝ)) (c₂ := 4)
      (by norm_num) (by norm_num))
    rw [Real.dist_eq]
    norm_num

/-- Strict positivity witness on `ℝ`: `0 < setInfDist (closedBall 0 1) (closedBall 4 1)`. -/
theorem setInfDist_closedBall_zero_one_four_one_pos :
    0 < setInfDist (closedBall (0 : ℝ) 1) (closedBall (4 : ℝ) 1) := by
  rw [setInfDist_closedBall_zero_one_four_one]
  norm_num

/-- Equal-radius overlapping balls `closedBall 0 2` and `closedBall 3 2` in `ℝ` have zero infimal
distance because `2 ∈ closedBall 0 2 ∩ closedBall 3 2`. -/
theorem setInfDist_closedBall_zero_two_three_two :
    setInfDist (closedBall (0 : ℝ) 2) (closedBall (3 : ℝ) 2) = 0 := by
  refine setInfDist_eq_zero_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨2, ?_, ?_⟩)
  · rw [mem_closedBall, Real.dist_eq]
    norm_num
  · rw [mem_closedBall, Real.dist_eq]
    norm_num

/-- Counterexample on `ℝ` showing that the center--radius lower bound requires subtracting
`r₁ + r₂` (`- r₁ - r₂`) rather than `|r₁ - r₂|`: for equal-radius overlapping balls
`closedBall 0 2` and `closedBall 3 2`, `setInfDist = 0` whereas
`max 0 (dist 0 3 - |2 - 2|) = 3`. -/
theorem setInfDist_closedBall_zero_two_three_two_lt_sub_abs :
    setInfDist (closedBall (0 : ℝ) 2) (closedBall (3 : ℝ) 2) = 0 ∧
      setInfDist (closedBall (0 : ℝ) 2) (closedBall (3 : ℝ) 2) <
        max 0 (dist (0 : ℝ) 3 - |(2 : ℝ) - 2|) := by
  refine ⟨setInfDist_closedBall_zero_two_three_two, ?_⟩
  rw [setInfDist_closedBall_zero_two_three_two, Real.dist_eq]
  norm_num

/-- Empty-set boundary witness on `ℝ` confirming that `A.Nonempty` is required in both
`Metric.setInfDist_pos_of_isCompact_isClosed_disjoint` and `Metric.setInfDist_mono_left`:
`∅` and `{1}` are compact, closed, and disjoint with `setInfDist ∅ {1} = 0`, and `∅ ⊆ {0}`
satisfies `setInfDist ∅ {1} = 0 < 1 = setInfDist {0} {1}`. -/
theorem setInfDist_empty_singleton_witness :
    Disjoint (∅ : Set ℝ) {1} ∧
      setInfDist (∅ : Set ℝ) {1} = 0 ∧
      (∅ : Set ℝ) ⊆ {0} ∧
      setInfDist (∅ : Set ℝ) {1} < setInfDist ({0} : Set ℝ) {1} := by
  refine ⟨empty_disjoint _, setInfDist_empty_left _, empty_subset _, ?_⟩
  rw [setInfDist_empty_left, setInfDist_singleton_singleton, Real.dist_eq]
  norm_num

private lemma euclidean_fin2_dist_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Exact infimal distance `3` between non-axis-aligned unit disks centered at `(0, 0)` and
`(3, 4)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem setInfDist_closedBall_planar_zero_one_three_four_one :
    setInfDist (closedBall (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1)
      (closedBall (!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) 1) = 3 := by
  refine le_antisymm ?_ ?_
  · have hv : (!₂[(3 / 5 : ℝ), 4 / 5] : EuclideanSpace ℝ (Fin 2)) ∈
        closedBall !₂[(0 : ℝ), 0] 1 := by
      rw [mem_closedBall, euclidean_fin2_dist_eq]
      norm_num
    have hw : (!₂[(12 / 5 : ℝ), 16 / 5] : EuclideanSpace ℝ (Fin 2)) ∈
        closedBall !₂[(3 : ℝ), 4] 1 := by
      rw [mem_closedBall, euclidean_fin2_dist_eq]
      norm_num
    refine (setInfDist_le_dist hv hw).trans_eq ?_
    rw [euclidean_fin2_dist_eq, show ((3 / 5 : ℝ) - 12 / 5) ^ 2 + (4 / 5 - 16 / 5) ^ 2 = 3 ^ 2 by
      norm_num]
    exact Real.sqrt_sq (by norm_num)
  · refine le_trans ?_ (sub_le_setInfDist_closedBall
      (c₁ := (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))
      (c₂ := !₂[(3 : ℝ), 4]) (by norm_num) (by norm_num))
    rw [euclidean_fin2_dist_eq, show ((0 : ℝ) - 3) ^ 2 + (0 - 4) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

/-- Exact evaluation of `Metric.tubeDist` in `EuclideanSpace ℝ (Fin 2)` over horizon `T = 1` for
unit-disk trajectories that coincide at `(0, 0)` at `t = 0` and separate to `(0, 0)` and `(3, 4)`
at `t = 1`. -/
theorem tubeDist_planar_closedBall_eq :
    tubeDist 1
      (fun _ ↦ closedBall (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1)
      (fun t ↦ if t = 0
        then closedBall (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1
        else closedBall (!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) 1) = 3 := by
  rw [tubeDist_succ, tubeDist_zero]
  simp only [↓reduceIte, one_ne_zero, setInfDist_self, zero_add]
  exact setInfDist_closedBall_planar_zero_one_three_four_one

/-- Planar witness in `EuclideanSpace ℝ (Fin 2)` for strict positivity of `Metric.tubeDist`: even
when two set-valued tubes coincide at `t = 0`, separation at `t = 1` yields
`0 < tubeDist 1 Y₁ Y₂`. -/
theorem tubeDist_planar_closedBall_pos :
    0 < tubeDist 1
      (fun _ ↦ closedBall (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1)
      (fun t ↦ if t = 0
        then closedBall (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1
        else closedBall (!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine tubeDist_pos_of_exists_le ⟨1, le_rfl, ?_⟩
  simp only [one_ne_zero, ↓reduceIte, setInfDist_closedBall_planar_zero_one_three_four_one]
  norm_num

end Witnesses

end Metric

end
