/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.MeanInequalities

/-!
# Padded Decompositions, Non-Expansive Maps, and Excluded-Minor Genus Bounds

This module develops finite pseudometric padded decompositions, the Biswal–Lee–Rao non-expansive
embedding theorem (together with bridges to Mathlib's `PseudoMetricSpace`, `Metric.closedBall`, and
`LipschitzWith 1`), and the unconditional Heawood excluded-clique-minor and complete-graph genus
bounds from combinatorial orientable genus.

## Main declarations

* `PaperLib.Metric.IsDislocatedPseudoMetric`, `PaperLib.Metric.IsPseudoMetric`,
  `PaperLib.Metric.isPseudoMetric_dist`, `PaperLib.Metric.closedMetricBall`,
  `PaperLib.Metric.coe_closedMetricBall_dist`, `PaperLib.Metric.IsPartition`,
  `PaperLib.Metric.IsKappaBoundedPartition`, `PaperLib.Metric.paddedProb`,
  `PaperLib.Metric.IsPaddedRandomPartition`, `PaperLib.Metric.paddedModulusAt`,
  `PaperLib.Metric.paddedModulus`, `PaperLib.Metric.paddedModulusAt_nonneg`,
  `PaperLib.Metric.bddAbove_paddedModulusAt`, `PaperLib.Metric.paddedModulus_nonneg`,
  `PaperLib.Metric.paddedModulusAt_le_paddedModulus`,
  `PaperLib.Metric.sInf_paddedModulusAt_eq_zero`,
  `PaperLib.Metric.le_paddedModulusAt_of_lt_dist`,
  `PaperLib.Metric.one_le_paddedModulus_of_exists_pos`.
* `PaperLib.Metric.IsNonExpansive`, `PaperLib.Metric.isNonExpansive_dist_iff_lipschitzWith_one`,
  `PaperLib.Metric.distToFinset`, `PaperLib.Metric.isNonExpansive_distToFinset`,
  `PaperLib.Metric.boundaryScaleLp`, `PaperLib.Metric.nonExpansiveMapConst`,
  `PaperLib.Metric.exists_isNonExpansive_sum_rpow_le_max_paddedModulusAt`,
  `PaperLib.Metric.exists_isNonExpansive_sum_rpow_le_paddedModulus`,
  `PaperLib.Metric.exists_lipschitzWith_one_sum_rpow_le_paddedModulus`,
  `PaperLib.Metric.not_exists_nonExpansive_bound_sInf_paddedModulusAt_fin2`,
  `PaperLib.Metric.not_exists_nonExpansive_bound_of_self_dist_pos_fin2`.
* `PaperLib.SimpleGraph.completeGraph_edges_le_of_graphGenus`,
  `PaperLib.SimpleGraph.graphGenus_completeGraph_fin4`,
  `PaperLib.SimpleGraph.one_le_graphGenus_completeGraph_fin5`,
  `PaperLib.SimpleGraph.not_isMinor_completeGraph_fin5_of_graphGenus_eq_zero`,
  `PaperLib.SimpleGraph.not_isMinor_completeGraph_of_graphGenus_le`.
-/

public section

open Finset

namespace PaperLib.Metric

section DislocatedAndPseudoMetric

variable {X : Type*}

/-- A real-valued function `d : X → X → ℝ` is a **dislocated pseudometric**
(`PaperLib.Metric.IsDislocatedPseudoMetric d`) if it is non-negative, symmetric, and satisfies the
triangle inequality (without requiring `d x x = 0`). -/
@[expose] def IsDislocatedPseudoMetric (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y)

lemma isDislocatedPseudoMetric_iff (d : X → X → ℝ) :
    IsDislocatedPseudoMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x y ≤ d x z + d z y) := Iff.rfl

lemma IsDislocatedPseudoMetric.nonneg {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d)
    (x y : X) : 0 ≤ d x y := hd.1 x y

lemma IsDislocatedPseudoMetric.symm {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d) (x y : X) :
    d x y = d y x := hd.2.1 x y

lemma IsDislocatedPseudoMetric.triangle {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d)
    (x y z : X) : d x y ≤ d x z + d z y := hd.2.2 x y z

/-- A real-valued function `d : X → X → ℝ` is a **pseudometric**
(`PaperLib.Metric.IsPseudoMetric d`) if it is a dislocated pseudometric satisfying `d x x = 0` for
all `x : X`. -/
@[expose] def IsPseudoMetric (d : X → X → ℝ) : Prop :=
  IsDislocatedPseudoMetric d ∧ ∀ x, d x x = 0

lemma isPseudoMetric_iff (d : X → X → ℝ) :
    IsPseudoMetric d ↔ IsDislocatedPseudoMetric d ∧ ∀ x, d x x = 0 := Iff.rfl

lemma IsPseudoMetric.isDislocatedPseudoMetric {d : X → X → ℝ} (hd : IsPseudoMetric d) :
    IsDislocatedPseudoMetric d := hd.1

lemma IsPseudoMetric.nonneg {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    0 ≤ d x y := hd.1.nonneg x y

lemma IsPseudoMetric.symm {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    d x y = d y x := hd.1.symm x y

lemma IsPseudoMetric.triangle {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y z : X) :
    d x y ≤ d x z + d z y := hd.1.triangle x y z

lemma IsPseudoMetric.self {d : X → X → ℝ} (hd : IsPseudoMetric d) (x : X) : d x x = 0 := hd.2 x

/-- The distance function of any Mathlib `PseudoMetricSpace` satisfies `IsPseudoMetric`. -/
theorem isPseudoMetric_dist [PseudoMetricSpace X] : IsPseudoMetric (dist : X → X → ℝ) :=
  ⟨⟨fun _ _ ↦ dist_nonneg, dist_comm, fun x y z ↦ dist_triangle x z y⟩, dist_self⟩

/-- The closed metric ball $\{y \in X : d(x, y) \le r\}$ in a finite space `X`. -/
@[expose] noncomputable def closedMetricBall [Fintype X] (d : X → X → ℝ) (x : X) (r : ℝ) :
    Finset X :=
  @Finset.filter X (fun y ↦ d x y ≤ r) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_closedMetricBall_iff [Fintype X] {d : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ closedMetricBall d x r ↔ d x y ≤ r := by simp [closedMetricBall]

lemma self_mem_closedMetricBall [Fintype X] {d : X → X → ℝ} (hd : IsPseudoMetric d) {x : X}
    {r : ℝ} (hr : 0 ≤ r) : x ∈ closedMetricBall d x r := by
  rw [mem_closedMetricBall_iff, hd.self]; exact hr

/-- On a finite `PseudoMetricSpace`, `closedMetricBall dist x r` coincides as a set with Mathlib's
`Metric.closedBall x r`. -/
theorem coe_closedMetricBall_dist [PseudoMetricSpace X] [Fintype X] (x : X) (r : ℝ) :
    (closedMetricBall (dist : X → X → ℝ) x r : Set X) = _root_.Metric.closedBall x r := by
  ext y
  simp [mem_closedMetricBall_iff, _root_.Metric.mem_closedBall, dist_comm]

end DislocatedAndPseudoMetric

section PartitionsAndModuli

variable {X : Type*}

/-- A map `P : X → Finset X` is a **partition** of `X` (`PaperLib.Metric.IsPartition P`) if
`x ∈ P x` for all `x` and `y ∈ P x` implies `P y = P x`. -/
@[expose] def IsPartition (P : X → Finset X) : Prop :=
  (∀ x, x ∈ P x) ∧ ∀ x y, y ∈ P x → P y = P x

lemma isPartition_iff (P : X → Finset X) :
    IsPartition P ↔ (∀ x, x ∈ P x) ∧ ∀ x y, y ∈ P x → P y = P x := Iff.rfl

lemma IsPartition.mem_self {P : X → Finset X} (hP : IsPartition P) (x : X) : x ∈ P x := hP.1 x

lemma IsPartition.eq_of_mem {P : X → Finset X} (hP : IsPartition P) {x y : X} (hy : y ∈ P x) :
    P y = P x := hP.2 x y hy

/-- A partition `P : X → Finset X` is **$\kappa$-bounded**
(`PaperLib.Metric.IsKappaBoundedPartition d κ P`) if every cluster has $d$-diameter at most
$\kappa$. -/
@[expose] def IsKappaBoundedPartition (d : X → X → ℝ) (κ : ℝ) (P : X → Finset X) : Prop :=
  IsPartition P ∧ ∀ x, ∀ y ∈ P x, ∀ z ∈ P x, d y z ≤ κ

lemma isKappaBoundedPartition_iff (d : X → X → ℝ) (κ : ℝ) (P : X → Finset X) :
    IsKappaBoundedPartition d κ P ↔
      IsPartition P ∧ ∀ x, ∀ y ∈ P x, ∀ z ∈ P x, d y z ≤ κ := Iff.rfl

lemma IsKappaBoundedPartition.isPartition {d : X → X → ℝ} {κ : ℝ} {P : X → Finset X}
    (hP : IsKappaBoundedPartition d κ P) : IsPartition P := hP.1

lemma IsKappaBoundedPartition.diam_le {d : X → X → ℝ} {κ : ℝ} {P : X → Finset X}
    (hP : IsKappaBoundedPartition d κ P) {x y z : X} (hy : y ∈ P x) (hz : z ∈ P x) :
    d y z ≤ κ := hP.2 x y hy z hz

/-- The total convex weight of partitions in `(w, P)` whose cluster at `x` contains
`closedMetricBall d x (κ / α)`. -/
@[expose] noncomputable def paddedProb [Fintype X] {m : ℕ} (d : X → X → ℝ) (κ α : ℝ)
    (w : Fin m → ℝ) (P : Fin m → X → Finset X) (x : X) : ℝ :=
  ∑ i, Set.indicator {j : Fin m | closedMetricBall d x (κ / α) ⊆ P j x} w i

lemma paddedProb_eq_sum_ite [Fintype X] [DecidableEq X] {m : ℕ} (d : X → X → ℝ) (κ α : ℝ)
    (w : Fin m → ℝ) (P : Fin m → X → Finset X) (x : X) :
    paddedProb d κ α w P x =
      ∑ i, if closedMetricBall d x (κ / α) ⊆ P i x then w i else 0 := by
  classical exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator]

lemma paddedProb_le_sum [Fintype X] {m : ℕ} {d : X → X → ℝ} {κ α : ℝ}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (P : Fin m → X → Finset X) (x : X) :
    paddedProb d κ α w P x ≤ ∑ i, w i := by
  classical
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs
  · exact le_rfl
  · exact hw i

/-- Existence of a finite convex $\kappa$-bounded $(\alpha, \delta)$-padded random partition on
`(X, d)` (`PaperLib.Metric.IsPaddedRandomPartition d κ α δ`). -/
@[expose] def IsPaddedRandomPartition [Fintype X] (d : X → X → ℝ) (κ α δ : ℝ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → X → Finset X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsKappaBoundedPartition d κ (P i)) ∧
    ∀ x, δ ≤ paddedProb d κ α w P x

lemma isPaddedRandomPartition_iff [Fintype X] (d : X → X → ℝ) (κ α δ : ℝ) :
    IsPaddedRandomPartition d κ α δ ↔
      ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → X → Finset X),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsKappaBoundedPartition d κ (P i)) ∧
        ∀ x, δ ≤ paddedProb d κ α w P x := Iff.rfl

lemma isPaddedRandomPartition_iff_ite [Fintype X] [DecidableEq X] (d : X → X → ℝ) (κ α δ : ℝ) :
    IsPaddedRandomPartition d κ α δ ↔
      ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → X → Finset X),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsKappaBoundedPartition d κ (P i)) ∧
        ∀ x, δ ≤ ∑ i, if closedMetricBall d x (κ / α) ⊆ P i x then w i else 0 := by
  simp [isPaddedRandomPartition_iff, paddedProb_eq_sum_ite]

/-- The scale-specific padded decomposition modulus $\alpha(X, d; \delta, \kappa)$. -/
@[expose] noncomputable def paddedModulusAt [Fintype X] (d : X → X → ℝ) (δ κ : ℝ) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ IsPaddedRandomPartition d κ α δ}

/-- The global padded decomposition modulus $\alpha(X, d; \delta) :=
\sup_{\kappa > 0} \alpha(X, d; \delta, \kappa)$. -/
@[expose] noncomputable def paddedModulus [Fintype X] (d : X → X → ℝ) (δ : ℝ) : ℝ :=
  sSup {a : ℝ | ∃ κ > 0, paddedModulusAt d δ κ = a}

/-- The scale-specific padded decomposition modulus is always non-negative. -/
theorem paddedModulusAt_nonneg [Fintype X] (d : X → X → ℝ) (δ κ : ℝ) :
    0 ≤ paddedModulusAt d δ κ := Real.sInf_nonneg fun _ hα ↦ hα.1.le

/-- The global padded decomposition modulus is always non-negative. -/
theorem paddedModulus_nonneg [Fintype X] (d : X → X → ℝ) (δ : ℝ) :
    0 ≤ paddedModulus d δ :=
  Real.sSup_nonneg fun _ ⟨κ, _, hκ⟩ ↦ hκ ▸ paddedModulusAt_nonneg d δ κ

private lemma isPaddedRandomPartition_of_single [Fintype X] {d : X → X → ℝ} {κ α δ : ℝ}
    {P : X → Finset X} (hP : IsKappaBoundedPartition d κ P) (hδ : δ ≤ 1)
    (hsub : ∀ x, closedMetricBall d x (κ / α) ⊆ P x) : IsPaddedRandomPartition d κ α δ := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ P, fun _ ↦ zero_le_one, by simp, fun _ ↦ hP, fun x ↦ ?_⟩
  classical
  simp only [paddedProb_eq_sum_ite, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hsub x, ↓reduceIte]
  exact hδ

private lemma isKappaBoundedPartition_zeroBall [Fintype X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsKappaBoundedPartition d κ (fun x ↦ closedMetricBall d x 0) := by
  refine ⟨⟨fun x ↦ self_mem_closedMetricBall hd le_rfl, fun x y hy ↦ ?_⟩, fun x y hy z hz ↦ ?_⟩
  · have hxy : d x y ≤ 0 := mem_closedMetricBall_iff.mp hy
    ext z; simp only [mem_closedMetricBall_iff]
    exact ⟨fun hyz ↦ by linarith [hd.triangle x z y],
      fun hxz ↦ by have := hd.triangle y z x; rw [hd.symm y x] at this; linarith⟩
  · have hxy : d x y ≤ 0 := mem_closedMetricBall_iff.mp hy
    have hxz : d x z ≤ 0 := mem_closedMetricBall_iff.mp hz
    have htri := hd.triangle y z x; rw [hd.symm y x] at htri; linarith

private lemma paddedModulusAt_eq_zero_of_all_le [Fintype X] {d : X → X → ℝ} {δ κ : ℝ}
    (hδ : δ ≤ 1) (hκ : ∀ y z : X, d y z ≤ κ) : paddedModulusAt d δ κ = 0 := by
  refine le_antisymm ?_ (paddedModulusAt_nonneg d δ κ)
  by_contra hpos; push Not at hpos
  have htriv : IsKappaBoundedPartition d κ (fun _ ↦ Finset.univ) :=
    ⟨⟨fun _ ↦ Finset.mem_univ _, fun _ _ _ ↦ rfl⟩, fun _ y _ z _ ↦ hκ y z⟩
  have hle := csInf_le (s := {α : ℝ | 0 < α ∧ IsPaddedRandomPartition d κ α δ})
    ⟨0, fun _ h ↦ h.1.le⟩ ⟨half_pos hpos,
      isPaddedRandomPartition_of_single htriv hδ fun _ ↦ Finset.subset_univ _⟩
  change paddedModulusAt d δ κ ≤ paddedModulusAt d δ κ / 2 at hle; linarith

private lemma isPaddedRandomPartition_zeroBall_of_lt_pos [Fintype X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) {κ α δ : ℝ} (hκ : 0 ≤ κ) (hδ : δ ≤ 1)
    (hsep : ∀ x y : X, 0 < d x y → κ / α < d x y) : IsPaddedRandomPartition d κ α δ :=
  isPaddedRandomPartition_of_single (isKappaBoundedPartition_zeroBall hd hκ) hδ fun x y hy ↦ by
    rw [mem_closedMetricBall_iff] at hy ⊢
    by_contra hpos; push Not at hpos; linarith [hsep x y hpos]

private lemma exists_pos_padded_of_isPseudoMetric [Fintype X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) {κ δ : ℝ} (hκ : 0 < κ) (hδ : δ ≤ 1) :
    ∃ α > 0, IsPaddedRandomPartition d κ α δ := by
  classical
  set posPairs : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ 0 < d p.1 p.2
  by_cases hne : posPairs.Nonempty
  · set m := posPairs.inf' hne (fun p : X × X ↦ d p.1 p.2) with hm_def
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨2 * κ / m, by positivity, isPaddedRandomPartition_zeroBall_of_lt_pos hd hκ.le hδ ?_⟩
    intro x y hxy
    have hm_le : m ≤ d x y := hm_def ▸ Finset.inf'_le (fun p : X × X ↦ d p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
    have hdiv : κ / (2 * κ / m) = m / 2 := by field_simp
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ y z : X, d y z ≤ κ := fun y z ↦ by
      by_contra hlt; push Not at hlt
      have : (y, z) ∈ posPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ.trans hlt⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
    exact ⟨1, zero_lt_one, isPaddedRandomPartition_of_single
      ⟨⟨fun _ ↦ Finset.mem_univ _, fun _ _ _ ↦ rfl⟩, fun _ y _ z _ ↦ hall y z⟩ hδ
      fun _ ↦ Finset.subset_univ _⟩

/-- On any finite pseudometric space, the family $\{\alpha(X, d; \delta, \kappa) : \kappa > 0\}$ is
uniformly bounded above across all positive scales $\kappa > 0$. -/
theorem bddAbove_paddedModulusAt [Fintype X] {d : X → X → ℝ} (hd : IsPseudoMetric d) (δ : ℝ) :
    BddAbove {a : ℝ | ∃ κ > 0, paddedModulusAt d δ κ = a} := by
  classical
  by_cases hδ : δ ≤ 1
  · set posPairs : Finset (X × X) := Finset.univ.filter fun p : X × X ↦ 0 < d p.1 p.2
    by_cases hne : posPairs.Nonempty
    · set m := posPairs.inf' hne (fun p : X × X ↦ d p.1 p.2) with hm_def
      set M := posPairs.sup' hne (fun p : X × X ↦ d p.1 p.2) with hM_def
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
      have hM_pos : 0 < M := by
        obtain ⟨p₀, hp₀⟩ := hne
        have h1 : m ≤ d p₀.1 p₀.2 := hm_def ▸ Finset.inf'_le (fun p : X × X ↦ d p.1 p.2) hp₀
        have h2 : d p₀.1 p₀.2 ≤ M := hM_def ▸ Finset.le_sup' (fun p : X × X ↦ d p.1 p.2) hp₀
        linarith
      refine ⟨2 * M / m, ?_⟩; rintro a ⟨κ, hκ, rfl⟩
      by_cases hκM : κ ≤ M
      · have hpad : IsPaddedRandomPartition d κ (2 * M / m) δ :=
          isPaddedRandomPartition_zeroBall_of_lt_pos hd hκ.le hδ fun x y hxy ↦ by
            have hm_le : m ≤ d x y := hm_def ▸ Finset.inf'_le (fun p : X × X ↦ d p.1 p.2)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
            have hstep : κ / (2 * M / m) ≤ m / 2 := by
              rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            linarith
        exact csInf_le (s := {α : ℝ | 0 < α ∧ IsPaddedRandomPartition d κ α δ})
          ⟨0, fun _ h ↦ h.1.le⟩ ⟨by positivity, hpad⟩
      · push Not at hκM
        rw [paddedModulusAt_eq_zero_of_all_le hδ fun y z ↦ by
          by_cases hyz : 0 < d y z
          · have hleM : d y z ≤ M := hM_def ▸ Finset.le_sup' (fun p : X × X ↦ d p.1 p.2)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (y, z), hyz⟩)
            linarith
          · linarith]
        positivity
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, ?_⟩; rintro a ⟨κ, hκ, rfl⟩
      rw [paddedModulusAt_eq_zero_of_all_le hδ fun y z ↦ by
        by_contra hlt; push Not at hlt
        have : (y, z) ∈ posPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ.trans hlt⟩
        rw [hne] at this; exact Finset.notMem_empty _ this]
  · push Not at hδ; refine ⟨0, ?_⟩; rintro a ⟨κ, _, rfl⟩
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      have hempty : {α : ℝ | 0 < α ∧ IsPaddedRandomPartition d κ α δ} = ∅ := by
        ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ ⟨m, w, P, hw, hwsum, _, hpad⟩
        linarith [(hpad x₀).trans (paddedProb_le_sum hw P x₀)]
      rw [paddedModulusAt, hempty, Real.sInf_empty]
    · have hzero : paddedModulusAt d δ κ = 0 := by
        refine le_antisymm ?_ (paddedModulusAt_nonneg d δ κ)
        by_contra hpos; push Not at hpos
        have hpad : IsPaddedRandomPartition d κ (paddedModulusAt d δ κ / 2) δ :=
          ⟨1, fun _ ↦ 1, fun _ x ↦ (hX ⟨x⟩).elim, fun _ ↦ zero_le_one, by simp,
            fun _ ↦ ⟨⟨fun x ↦ (hX ⟨x⟩).elim, fun x ↦ (hX ⟨x⟩).elim⟩, fun x ↦ (hX ⟨x⟩).elim⟩,
            fun x ↦ (hX ⟨x⟩).elim⟩
        have hle := csInf_le (s := {α : ℝ | 0 < α ∧ IsPaddedRandomPartition d κ α δ})
          ⟨0, fun _ h ↦ h.1.le⟩ ⟨half_pos hpos, hpad⟩
        change paddedModulusAt d δ κ ≤ paddedModulusAt d δ κ / 2 at hle; linarith
      rw [hzero]

/-- On any finite pseudometric space, every scale-specific modulus $\alpha(X, d; \delta, \kappa)$
for $\kappa > 0$ is bounded above by the global modulus $\alpha(X, d; \delta)$. -/
theorem paddedModulusAt_le_paddedModulus [Fintype X] {d : X → X → ℝ} (hd : IsPseudoMetric d)
    (δ : ℝ) {κ : ℝ} (hκ : 0 < κ) : paddedModulusAt d δ κ ≤ paddedModulus d δ :=
  le_csSup (bddAbove_paddedModulusAt hd δ) ⟨κ, hκ, rfl⟩

/-- The infimum-over-scales variant $\inf_{\kappa > 0} \alpha(X, d; \delta, \kappa)$ vanishes
identically on every finite pseudometric space whenever $\delta \le 1$. -/
theorem sInf_paddedModulusAt_eq_zero [Fintype X] {d : X → X → ℝ} (hd : IsPseudoMetric d) {δ : ℝ}
    (hδ : δ ≤ 1) : sInf {a : ℝ | ∃ κ > 0, paddedModulusAt d δ κ = a} = 0 := by
  refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨κ, _, hκ⟩ ↦ hκ ▸ paddedModulusAt_nonneg d δ κ)
  have hsum_nn : 0 ≤ ∑ x : X, ∑ y : X, d x y :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hd.nonneg x y
  have hzero : paddedModulusAt d δ ((∑ x : X, ∑ y : X, d x y) + 1) = 0 :=
    paddedModulusAt_eq_zero_of_all_le hδ fun y z ↦ by
      have h1 : d y z ≤ ∑ b : X, d y b :=
        Finset.single_le_sum (fun b _ ↦ hd.nonneg y b) (Finset.mem_univ z)
      have h2 : (∑ b : X, d y b) ≤ ∑ a : X, ∑ b : X, d a b :=
        Finset.single_le_sum (f := fun a : X ↦ ∑ b : X, d a b)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hd.nonneg a b) (Finset.mem_univ y)
      linarith
  exact csInf_le ⟨0, fun _ ⟨κ, _, hκ⟩ ↦ hκ ▸ paddedModulusAt_nonneg d δ κ⟩
    ⟨(∑ x : X, ∑ y : X, d x y) + 1, by linarith, hzero⟩

/-- Lower bound on `paddedModulusAt`: if `κ < d x y` and `0 < δ ≤ 1`, then
`κ / d x y ≤ paddedModulusAt d δ κ`. -/
theorem le_paddedModulusAt_of_lt_dist [Fintype X] {d : X → X → ℝ} (hd : IsPseudoMetric d)
    {δ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ) {x y : X} (hxy : κ < d x y) :
    κ / d x y ≤ paddedModulusAt d δ κ := by
  have hd_pos : 0 < d x y := hκ.trans hxy
  obtain ⟨α₀, hα₀, hpad₀⟩ := exists_pos_padded_of_isPseudoMetric hd hκ hδ1
  refine le_csInf ⟨α₀, hα₀, hpad₀⟩ ?_; rintro α ⟨hα, m, w, P, _, _, hbound, hpad⟩
  by_contra hlt; push Not at hlt
  have hball : y ∈ closedMetricBall d x (κ / α) := by
    rw [mem_closedMetricBall_iff]
    exact ((lt_div_iff₀ hα).mpr (by linarith [(lt_div_iff₀ hd_pos).mp hlt])).le
  have hex : ∃ i : Fin m, closedMetricBall d x (κ / α) ⊆ P i x := by
    by_contra hall; push Not at hall
    have hzero : paddedProb d κ α w P x = 0 := by
      classical exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator, hall i]
    linarith [hpad x]
  obtain ⟨i, hi⟩ := hex
  linarith [(hbound i).diam_le ((hbound i).isPartition.mem_self x) (hi hball)]

/-- Whenever `(X, d)` is a finite pseudometric space with at least one pair at positive distance
and `0 < δ ≤ 1`, the global padded decomposition modulus satisfies `1 ≤ paddedModulus d δ`. -/
theorem one_le_paddedModulus_of_exists_pos [Fintype X] {d : X → X → ℝ} (hd : IsPseudoMetric d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hpos : ∃ x y : X, 0 < d x y) :
    1 ≤ paddedModulus d δ := by
  obtain ⟨x, y, hxy⟩ := hpos; by_contra hlt; push Not at hlt
  set t : ℝ := (1 + paddedModulus d δ) / 2 with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; linarith [paddedModulus_nonneg d δ]
  have ht_lt_one : t < 1 := by rw [ht_def]; linarith
  have hlt_t : paddedModulus d δ < t := by rw [ht_def]; linarith
  have hκ_pos : 0 < t * d x y := mul_pos ht_pos hxy
  have h1 := le_paddedModulusAt_of_lt_dist hd hδ0 hδ1 hκ_pos (by nlinarith : t * d x y < d x y)
  rw [mul_div_cancel_right₀ t hxy.ne'] at h1
  linarith [paddedModulusAt_le_paddedModulus hd δ hκ_pos]

end PartitionsAndModuli

section NonExpansiveMap

variable {X : Type*}

/-- A real-valued map `f : X → ℝ` is **$d$-non-expansive** (`PaperLib.Metric.IsNonExpansive d f`)
if $|f(x) - f(y)| \le d(x, y)$ for all $x, y \in X$. -/
@[expose] def IsNonExpansive (d : X → X → ℝ) (f : X → ℝ) : Prop := ∀ x y, |f x - f y| ≤ d x y

lemma isNonExpansive_iff (d : X → X → ℝ) (f : X → ℝ) :
    IsNonExpansive d f ↔ ∀ x y, |f x - f y| ≤ d x y := Iff.rfl

lemma isNonExpansive_zero {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d) :
    IsNonExpansive d (fun _ ↦ 0) := fun x y ↦ by simpa using hd.nonneg x y

/-- On any Mathlib `PseudoMetricSpace`, `IsNonExpansive dist f` is equivalent to
`LipschitzWith 1 f`. -/
theorem isNonExpansive_dist_iff_lipschitzWith_one [PseudoMetricSpace X] {f : X → ℝ} :
    IsNonExpansive (dist : X → X → ℝ) f ↔ LipschitzWith 1 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp [IsNonExpansive, Real.dist_eq]

/-- The distance $d(x, S) := \min_{z \in S} d(x, z)$ from a point $x \in X$ to a nonempty finite
subset $S \subseteq X$. -/
@[expose] def distToFinset (d : X → X → ℝ) (S : Finset X) (hS : S.Nonempty) (x : X) : ℝ :=
  S.inf' hS (d x ·)

lemma distToFinset_le (d : X → X → ℝ) (S : Finset X) (hS : S.Nonempty) {x z : X} (hz : z ∈ S) :
    distToFinset d S hS x ≤ d x z := Finset.inf'_le (d x ·) hz

lemma le_distToFinset_iff {d : X → X → ℝ} {S : Finset X} {hS : S.Nonempty} {x : X} {r : ℝ} :
    r ≤ distToFinset d S hS x ↔ ∀ z ∈ S, r ≤ d x z := Finset.le_inf'_iff hS (d x ·)

lemma distToFinset_nonneg {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d) (S : Finset X)
    (hS : S.Nonempty) (x : X) : 0 ≤ distToFinset d S hS x :=
  le_distToFinset_iff.mpr fun z _ ↦ hd.nonneg x z

lemma distToFinset_eq_zero_of_mem {d : X → X → ℝ} (hd : IsPseudoMetric d) {S : Finset X}
    (hS : S.Nonempty) {x : X} (hx : x ∈ S) : distToFinset d S hS x = 0 :=
  le_antisymm ((distToFinset_le d S hS hx).trans (hd.self x).le)
    (distToFinset_nonneg hd.isDislocatedPseudoMetric S hS x)

/-- For any dislocated pseudometric `d` and nonempty finite subset `S`, `distToFinset d S hS` is
$d$-non-expansive. -/
theorem isNonExpansive_distToFinset {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d)
    (S : Finset X) (hS : S.Nonempty) : IsNonExpansive d (distToFinset d S hS) := fun x y ↦ by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    exact le_distToFinset_iff.mpr fun z hz ↦ by
      linarith [distToFinset_le d S hS hz (x := x), hd.triangle x z y]
  · rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    exact le_distToFinset_iff.mpr fun z hz ↦ by
      have htri := hd.triangle y z x; rw [hd.symm y x] at htri
      linarith [distToFinset_le d S hS hz (x := y)]

/-- The $L^p$ boundary distance scale
$\kappa_p(d, B) := \bigl(\frac{1}{|B|^2} \sum_{u, v \in B} d(u, v)^p\bigr)^{1 / p}$. -/
@[expose] noncomputable def boundaryScaleLp (d : X → X → ℝ) (B : Finset X) (p : ℝ) : ℝ :=
  ((∑ u ∈ B, ∑ v ∈ B, d u v ^ p) / (#B : ℝ) ^ 2) ^ (1 / p)

lemma boundaryScaleLp_nonneg {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d) (B : Finset X)
    (p : ℝ) : 0 ≤ boundaryScaleLp d B p :=
  Real.rpow_nonneg (div_nonneg
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hd.nonneg u v) p)
    (sq_nonneg _)) _

lemma card_sq_mul_boundaryScaleLp_rpow {d : X → X → ℝ} (hd : IsDislocatedPseudoMetric d)
    {B : Finset X} (hB : B.Nonempty) {p : ℝ} (hp : 0 < p) :
    (#B : ℝ) ^ 2 * boundaryScaleLp d B p ^ p = ∑ u ∈ B, ∑ v ∈ B, d u v ^ p := by
  have hsum_nn : 0 ≤ ∑ u ∈ B, ∑ v ∈ B, d u v ^ p :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hd.nonneg u v) p
  have hcard_pos : (0 : ℝ) < (#B : ℝ) ^ 2 := by
    have : 0 < #B := Finset.card_pos.mpr hB; positivity
  rw [boundaryScaleLp, ← Real.rpow_mul (div_nonneg hsum_nn hcard_pos.le),
    one_div_mul_cancel hp.ne', Real.rpow_one, mul_div_cancel₀ _ hcard_pos.ne']

/-- Explicit universal constant in the Biswal–Lee–Rao non-expansive embedding theorem. -/
@[expose] noncomputable def nonExpansiveMapConst (p δ : ℝ) : ℝ :=
  max (20 * (2 : ℝ) ^ (2 * p)) (40 / (9 * δ) * (8 : ℝ) ^ p)

lemma nonExpansiveMapConst_pos (p δ : ℝ) : 0 < nonExpansiveMapConst p δ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma add_rpow_le_two_rpow_mul_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) : (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
  have h2eq : (2 : ℝ) ^ p * (1 / 2) = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  calc
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) := hmul
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [← h2eq]; ring

private lemma exists_isNonExpansive_of_clustered [Fintype X] [DecidableEq X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) {B : Finset X} {p : ℝ} (hp : 1 ≤ p)
    (hsum_pos : 0 < ∑ u ∈ B, ∑ v ∈ B, d u v ^ p)
    {x₀ : X} (hx₀ : (#B : ℝ) / 10 ≤ #(closedMetricBall d x₀ (boundaryScaleLp d B p / 4) ∩ B)) :
    ∃ f : X → ℝ, IsNonExpansive d f ∧
      ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤
        10 * (2 : ℝ) ^ (2 * p) * ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hB : B.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hsum_pos
  set κ_p := boundaryScaleLp d B p
  have hκ_nn : 0 ≤ κ_p := boundaryScaleLp_nonneg hd.isDislocatedPseudoMetric B p
  have hκ_pow := card_sq_mul_boundaryScaleLp_rpow hd.isDislocatedPseudoMetric hB hp_pos
  set S := closedMetricBall d x₀ (κ_p / 4)
  have hS : S.Nonempty := ⟨x₀, self_mem_closedMetricBall hd (by linarith)⟩
  set f := distToFinset d S hS with hf_def
  refine ⟨f, isNonExpansive_distToFinset hd.isDislocatedPseudoMetric S hS, ?_⟩
  have hstep1 : ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤ (2 : ℝ) ^ p * (#B : ℝ) * ∑ u ∈ B, d u x₀ ^ p := by
    have htri : ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤
        ∑ u ∈ B, ∑ v ∈ B, (2 : ℝ) ^ (p - 1) * (d u x₀ ^ p + d v x₀ ^ p) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        (Real.rpow_le_rpow (hd.nonneg u v) (by rw [hd.symm v x₀]; exact hd.triangle u v x₀)
          hp_pos.le).trans (add_rpow_le_two_rpow_mul_add_rpow (hd.nonneg u x₀) (hd.nonneg v x₀) hp)
    have h1 : ∀ u ∈ B, ∑ v ∈ B, (2 : ℝ) ^ (p - 1) * (d u x₀ ^ p + d v x₀ ^ p) =
        (2 : ℝ) ^ (p - 1) * ((#B : ℝ) * d u x₀ ^ p + ∑ v ∈ B, d v x₀ ^ p) := fun u _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul] at htri
    have h2eq : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_mul_cancel₀ _ (by norm_num)]
    calc ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤ _ := htri
      _ = (2 : ℝ) ^ p * (#B : ℝ) * ∑ u ∈ B, d u x₀ ^ p := by rw [← h2eq]; ring
  have hstep2 : ∑ u ∈ B, d u x₀ ^ p ≤
      (2 : ℝ) ^ (p - 1) * ((∑ u ∈ B, f u ^ p) + (#B : ℝ) * (κ_p / 4) ^ p) := by
    calc ∑ u ∈ B, d u x₀ ^ p
        ≤ ∑ u ∈ B, (2 : ℝ) ^ (p - 1) * (f u ^ p + (κ_p / 4) ^ p) := Finset.sum_le_sum fun u _ ↦ by
          obtain ⟨z, hzS, hfz⟩ := Finset.exists_mem_eq_inf' hS (d u ·)
          have hzx : d z x₀ ≤ κ_p / 4 := by rw [hd.symm z x₀]; exact mem_closedMetricBall_iff.mp hzS
          have hdux : d u x₀ ≤ f u + κ_p / 4 := by
            have hfeq : f u = d u z := hfz; linarith [hd.triangle u x₀ z]
          exact (Real.rpow_le_rpow (hd.nonneg u x₀) hdux hp_pos.le).trans
            (add_rpow_le_two_rpow_mul_add_rpow
              (distToFinset_nonneg hd.isDislocatedPseudoMetric S hS u) (by linarith) hp)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hstep3 : ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤ (2 : ℝ) ^ (2 * p) * (#B : ℝ) * ∑ u ∈ B, f u ^ p := by
    have hmul := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    have h2p : (2 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (2 * p - 1) := by
      rw [← Real.rpow_add zero_lt_two]; ring_nf
    have h2p4 : (2 : ℝ) ^ (2 * p - 1) * (κ_p / 4) ^ p = κ_p ^ p / 2 := by
      rw [Real.div_rpow hκ_nn (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        Real.rpow_sub zero_lt_two, Real.rpow_one]
      have hne : (2 : ℝ) ^ (2 * p) ≠ 0 := by positivity
      field_simp [hne]
    have h2p2 : 2 * (2 : ℝ) ^ (2 * p - 1) = (2 : ℝ) ^ (2 * p) := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
    have hexpand : (2 : ℝ) ^ p * (#B : ℝ) *
        ((2 : ℝ) ^ (p - 1) * ((∑ u ∈ B, f u ^ p) + (#B : ℝ) * (κ_p / 4) ^ p)) =
        (2 : ℝ) ^ (2 * p - 1) * (#B : ℝ) * (∑ u ∈ B, f u ^ p) +
          (∑ u ∈ B, ∑ v ∈ B, d u v ^ p) / 2 := by
      calc _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * (#B : ℝ) * (∑ u ∈ B, f u ^ p) +
            (#B : ℝ) ^ 2 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (p - 1) * (κ_p / 4) ^ p) := by ring
        _ = (2 : ℝ) ^ (2 * p - 1) * (#B : ℝ) * (∑ u ∈ B, f u ^ p) +
            (#B : ℝ) ^ 2 * (κ_p ^ p / 2) := by rw [h2p, h2p4]
        _ = _ := by rw [← hκ_pow]; ring
    rw [hexpand] at hmul
    rw [← h2p2]; linarith
  have hstep4 : (#(S ∩ B) : ℝ) * ∑ u ∈ B, f u ^ p ≤ ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
    have hsub : ∑ u ∈ B, ∑ v ∈ S ∩ B, |f u - f v| ^ p ≤ ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hinner : ∀ u ∈ B, ∑ v ∈ S ∩ B, |f u - f v| ^ p = (#(S ∩ B) : ℝ) * f u ^ p := fun u _ ↦ by
      have hfu_nn : 0 ≤ f u := hf_def ▸ distToFinset_nonneg hd.isDislocatedPseudoMetric S hS u
      rw [Finset.sum_congr rfl fun v hv ↦ by
        rw [hf_def, distToFinset_eq_zero_of_mem hd hS (Finset.mem_inter.mp hv).1,
          sub_zero, abs_of_nonneg hfu_nn], Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum] at hsub; exact hsub
  have hf_nn : 0 ≤ ∑ u ∈ B, f u ^ p :=
    Finset.sum_nonneg fun u _ ↦
      Real.rpow_nonneg (distToFinset_nonneg hd.isDislocatedPseudoMetric S hS u) p
  have h6 : (#B : ℝ) * ∑ u ∈ B, f u ^ p ≤ 10 * ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
    linarith [(mul_le_mul_of_nonneg_right hx₀ hf_nn).trans hstep4]
  calc ∑ u ∈ B, ∑ v ∈ B, d u v ^ p
      ≤ (2 : ℝ) ^ (2 * p) * ((#B : ℝ) * ∑ u ∈ B, f u ^ p) := by linarith
    _ ≤ (2 : ℝ) ^ (2 * p) * (10 * ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 10 * (2 : ℝ) ^ (2 * p) * ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by ring

private lemma card_two_point_bool_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    4 * #(Finset.univ.filter fun σ : ι → Bool ↦ σ a = true ∧ σ b = false) =
      Fintype.card (ι → Bool) := by
  let e : (Bool × Bool) × {σ : ι → Bool // σ a = true ∧ σ b = false} ≃ (ι → Bool) :=
    { toFun := fun ⟨⟨x, y⟩, ⟨σ, _, _⟩⟩ i ↦ if i = a then x else if i = b then y else σ i
      invFun := fun τ ↦
        ⟨⟨τ a, τ b⟩, ⟨fun i ↦ if i = a then true else if i = b then false else τ i,
          by simp, by simp [hab.symm]⟩⟩
      left_inv := fun ⟨⟨x, y⟩, ⟨σ, hσa, hσb⟩⟩ ↦
        Prod.ext (Prod.ext (by simp) (by simp [hab.symm])) (Subtype.ext (funext fun i ↦ by
          by_cases ha : i = a
          · subst ha; simp [hσa]
          · by_cases hb : i = b
            · subst hb; simp [ha, hσb]
            · simp [ha, hb]))
      right_inv := fun τ ↦ funext fun i ↦ by
        by_cases ha : i = a
        · subst ha; simp
        · by_cases hb : i = b
          · subst hb; simp [ha]
          · simp [ha, hb] }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype] at hc
  simpa [mul_assoc] using hc

private lemma exists_isNonExpansive_of_padded [Fintype X] [DecidableEq X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) {B : Finset X} {p δ α : ℝ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hα : 0 < α)
    (hsum_pos : 0 < ∑ u ∈ B, ∑ v ∈ B, d u v ^ p)
    (hunclust : ∀ x : X, (#(closedMetricBall d x (boundaryScaleLp d B p / 4) ∩ B) : ℝ) <
      (#B : ℝ) / 10)
    (hpad : IsPaddedRandomPartition d (boundaryScaleLp d B p / 4) α δ) :
    ∃ f : X → ℝ, IsNonExpansive d f ∧
      ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤
        40 / (9 * δ) * (4 : ℝ) ^ p * α ^ p * ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hB : B.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hsum_pos
  set κ_p := boundaryScaleLp d B p; set κ := κ_p / 4 with hκ_def
  have hκ_nn : 0 ≤ κ_p := boundaryScaleLp_nonneg hd.isDislocatedPseudoMetric B p
  have hκ_nonneg : 0 ≤ κ := by rw [hκ_def]; linarith
  have hκ_pow := card_sq_mul_boundaryScaleLp_rpow hd.isDislocatedPseudoMetric hB hp_pos
  obtain ⟨m, w, P, hw, hwsum, hbound, hprob⟩ := hpad
  let good (i : Fin m) : Finset X := B.filter fun x ↦ closedMetricBall d x (κ / α) ⊆ P i x
  have havg : δ * (#B : ℝ) ≤ ∑ i : Fin m, w i * (#(good i) : ℝ) := by
    have h1 : δ * (#B : ℝ) ≤ ∑ x ∈ B, paddedProb d κ α w P x := by
      calc δ * (#B : ℝ) = ∑ _x ∈ B, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hprob x
    have h2 : (∑ x ∈ B, paddedProb d κ α w P x) = ∑ i : Fin m, w i * (#(good i) : ℝ) := by
      simp only [paddedProb_eq_sum_ite]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hi0 : ∃ i : Fin m, δ * (#B : ℝ) ≤ (#(good i) : ℝ) := by
    by_contra hall; push Not at hall
    have hm_ne : ∃ i : Fin m, 0 < w i := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ le_antisymm (h0 i) (hw i)]
    obtain ⟨j, hj⟩ := hm_ne
    have hlt := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hall i).le (hw i))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hall j) hj⟩
    rw [← Finset.sum_mul, hwsum, one_mul] at hlt; linarith
  obtain ⟨i₀, hi₀⟩ := hi0; let P₀ := P i₀; have hP₀ := hbound i₀; let B₀ := good i₀
  let 𝒞 := Finset.univ.image P₀
  let cl (x : X) : 𝒞 := ⟨P₀ x, Finset.mem_image_of_mem P₀ (Finset.mem_univ x)⟩
  let S (σ : 𝒞 → Bool) : Finset X := Finset.univ.filter fun z ↦ σ (cl z) = false
  let f (σ : 𝒞 → Bool) : X → ℝ := fun u ↦
    if h : (S σ).Nonempty then distToFinset d (S σ) h u else 0
  have hf_ne : ∀ σ : 𝒞 → Bool, IsNonExpansive d (f σ) := fun σ ↦ by
    by_cases h : (S σ).Nonempty
    · rw [show f σ = distToFinset d (S σ) h from funext fun u ↦ by simp [f, h]]
      exact isNonExpansive_distToFinset hd.isDislocatedPseudoMetric (S σ) h
    · rw [show f σ = fun _ ↦ 0 from funext fun u ↦ by simp [f, h]]
      exact isNonExpansive_zero hd.isDislocatedPseudoMetric
  set N : ℝ := (Fintype.card (𝒞 → Bool) : ℝ) with hN_def
  have hN_pos : 0 < N := by
    rw [hN_def]; have : 0 < Fintype.card (𝒞 → Bool) := Fintype.card_pos; positivity
  have hpair : ∀ u ∈ B₀, ∀ v ∈ B \ P₀ u,
      (N / 4) * (κ / α) ^ p ≤ ∑ σ : 𝒞 → Bool, |f σ u - f σ v| ^ p := fun u hu v hv ↦ by
    have hcl_ne : cl u ≠ cl v := fun heq ↦ by
      have hp_eq : P₀ u = P₀ v := congrArg Subtype.val heq
      exact (Finset.mem_sdiff.mp hv).2 (hp_eq ▸ hP₀.isPartition.mem_self v)
    let goodSig : Finset (𝒞 → Bool) :=
      Finset.univ.filter fun σ : 𝒞 → Bool ↦ σ (cl u) = true ∧ σ (cl v) = false
    have hcard_sig : 4 * (#goodSig : ℝ) = N := by
      rw [hN_def]; exact_mod_cast card_two_point_bool_filter hcl_ne
    have hterm : ∀ σ ∈ goodSig, (κ / α) ^ p ≤ |f σ u - f σ v| ^ p := fun σ hσ ↦ by
      obtain ⟨hσu, hσv⟩ := (Finset.mem_filter.mp hσ).2
      have hvS : v ∈ S σ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hσv⟩
      have hSne : (S σ).Nonempty := ⟨v, hvS⟩
      have hfv : f σ v = 0 := by simp [f, hSne, distToFinset_eq_zero_of_mem hd hSne hvS]
      have hfu : κ / α ≤ f σ u := by
        simp only [f, hSne, ↓reduceDIte]
        refine le_distToFinset_iff.mpr fun z hzS ↦ ?_
        have hσz : σ (cl z) = false := (Finset.mem_filter.mp hzS).2
        have hz_not : z ∉ P₀ u := fun hzu ↦ by
          have : cl z = cl u := Subtype.ext (hP₀.isPartition.eq_of_mem hzu)
          rw [this, hσu] at hσz; simp at hσz
        have hnotball : z ∉ closedMetricBall d u (κ / α) :=
          fun h ↦ hz_not ((Finset.mem_filter.mp hu).2 h)
        rw [mem_closedMetricBall_iff] at hnotball; linarith
      have hκa_nn : 0 ≤ κ / α := div_nonneg hκ_nonneg hα.le
      rw [hfv, sub_zero, abs_of_nonneg (hκa_nn.trans hfu)]
      exact Real.rpow_le_rpow hκa_nn hfu hp_pos.le
    calc (N / 4) * (κ / α) ^ p = (#goodSig : ℝ) * (κ / α) ^ p := by
          rw [show N / 4 = (#goodSig : ℝ) by linarith]
      _ = ∑ _σ ∈ goodSig, (κ / α) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ goodSig, |f σ u - f σ v| ^ p := Finset.sum_le_sum hterm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsdiff : ∀ u : X, 9 / 10 * (#B : ℝ) ≤ (#(B \ P₀ u) : ℝ) := fun u ↦ by
    have hinter_le : #(B ∩ P₀ u) ≤ #(closedMetricBall d u κ ∩ B) :=
      Finset.card_le_card fun y hy ↦ Finset.mem_inter.mpr
        ⟨mem_closedMetricBall_iff.mpr (hP₀.diam_le (hP₀.isPartition.mem_self u)
          (Finset.mem_inter.mp hy).2), (Finset.mem_inter.mp hy).1⟩
    have hsplit : (#(B \ P₀ u) : ℝ) + (#(B ∩ P₀ u) : ℝ) = (#B : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter B (P₀ u)
    have hinter_lt : (#(B ∩ P₀ u) : ℝ) < (#B : ℝ) / 10 :=
      lt_of_le_of_lt (by exact_mod_cast hinter_le) (hunclust u)
    linarith
  let rhsConst : ℝ := 9 * δ / (40 * (4 : ℝ) ^ p * α ^ p) * ∑ u ∈ B, ∑ v ∈ B, d u v ^ p
  have htotal : ∑ _σ : 𝒞 → Bool, rhsConst ≤
      ∑ σ : 𝒞 → Bool, ∑ u ∈ B, ∑ v ∈ B, |f σ u - f σ v| ^ p := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN_def, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    have hrestrict : ∑ u ∈ B₀, ∑ v ∈ B \ P₀ u, ∑ σ : 𝒞 → Bool, |f σ u - f σ v| ^ p ≤
        ∑ u ∈ B, ∑ v ∈ B, ∑ σ : 𝒞 → Bool, |f σ u - f σ v| ^ p :=
      (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) p)
    have hconst_nn : 0 ≤ (N / 4) * (κ / α) ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hκ_nonneg hα.le) p)
    have hcalc : δ * (#B : ℝ) * (9 / 10 * (#B : ℝ)) * ((N / 4) * (κ / α) ^ p) ≤
        ∑ u ∈ B₀, ∑ v ∈ B \ P₀ u, (N / 4) * (κ / α) ^ p := by
      calc δ * (#B : ℝ) * (9 / 10 * (#B : ℝ)) * ((N / 4) * (κ / α) ^ p)
          ≤ (#B₀ : ℝ) * (9 / 10 * (#B : ℝ)) * ((N / 4) * (κ / α) ^ p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi₀ (by positivity)) hconst_nn
        _ = ∑ _u ∈ B₀, 9 / 10 * (#B : ℝ) * ((N / 4) * (κ / α) ^ p) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ B₀, (#(B \ P₀ u) : ℝ) * ((N / 4) * (κ / α) ^ p) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hsdiff u) hconst_nn
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    have hκ_div : (κ / α) ^ p = κ_p ^ p / ((4 : ℝ) ^ p * α ^ p) := by
      rw [show κ / α = κ_p / (4 * α) by rw [hκ_def]; ring,
        Real.div_rpow hκ_nn (by positivity : 0 ≤ 4 * α),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hα.le]
    have hlhs : N * rhsConst = δ * (#B : ℝ) * (9 / 10 * (#B : ℝ)) * ((N / 4) * (κ / α) ^ p) := by
      dsimp [rhsConst]; rw [← hκ_pow, hκ_div]; ring
    exact hlhs.le.trans (hcalc.trans ((Finset.sum_le_sum fun u hu ↦
      Finset.sum_le_sum fun v hv ↦ hpair u hu v hv).trans hrestrict))
  obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_le_of_sum_le
    (f := fun _ : 𝒞 → Bool ↦ rhsConst)
    (g := fun σ : 𝒞 → Bool ↦ ∑ u ∈ B, ∑ v ∈ B, |f σ u - f σ v| ^ p)
    Finset.univ_nonempty htotal
  refine ⟨f σ₀, hf_ne σ₀, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hσ₀ (show 0 ≤ 40 / (9 * δ) * (4 : ℝ) ^ p * α ^ p by
    positivity)
  have hcancel : 40 / (9 * δ) * (4 : ℝ) ^ p * α ^ p * rhsConst = ∑ u ∈ B, ∑ v ∈ B, d u v ^ p := by
    dsimp [rhsConst]
    have h4 : (4 : ℝ) ^ p ≠ 0 := by positivity
    have hαp : α ^ p ≠ 0 := by positivity
    field_simp [hδ0.ne', h4, hαp]
  linarith

/-- **Scale-specific Biswal–Lee–Rao non-expansive map theorem**: for any finite pseudometric space
`(X, d)`, subset `B : Finset X`, exponent `1 ≤ p`, and padding probability `0 < δ ≤ 1`, there
exists a $d$-non-expansive map `f : X → ℝ` recovering the boundary $L^p$ pairwise distance sum up
to `nonExpansiveMapConst p δ * (max 1 (paddedModulusAt d δ (boundaryScaleLp d B p / 4))) ^ p`. -/
theorem exists_isNonExpansive_sum_rpow_le_max_paddedModulusAt [Fintype X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) (B : Finset X) {p δ : ℝ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ f : X → ℝ, IsNonExpansive d f ∧
      ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤
        nonExpansiveMapConst p δ *
          (max 1 (paddedModulusAt d δ (boundaryScaleLp d B p / 4))) ^ p *
          ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
  classical
  have hp_pos : 0 < p := by linarith
  have hsum_nn : 0 ≤ ∑ u ∈ B, ∑ v ∈ B, d u v ^ p :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hd.nonneg u v) p
  rcases eq_or_lt_of_le hsum_nn with hzero | hsum_pos
  · refine ⟨fun _ ↦ 0, isNonExpansive_zero hd.isDislocatedPseudoMetric, ?_⟩; rw [← hzero]
    have h1 := (nonExpansiveMapConst_pos p δ).le
    have h2 : 0 ≤ (max 1 (paddedModulusAt d δ (boundaryScaleLp d B p / 4))) ^ p :=
      Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) p
    have h3 : 0 ≤ ∑ u ∈ B, ∑ v ∈ B, |(0 : ℝ) - 0| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    positivity
  · set κ_p := boundaryScaleLp d B p; set κ := κ_p / 4 with hκ_def
    have hB : B.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hsum_pos
    have hκ_pos : 0 < κ := by
      have hκ_pow := card_sq_mul_boundaryScaleLp_rpow hd.isDislocatedPseudoMetric hB hp_pos
      have hκ_nn := boundaryScaleLp_nonneg hd.isDislocatedPseudoMetric B p
      have hκp_pos : 0 < κ_p := by
        by_contra hle; push Not at hle
        have hle' : boundaryScaleLp d B p ≤ 0 := hle
        rw [le_antisymm hle' hκ_nn, Real.zero_rpow hp_pos.ne', mul_zero] at hκ_pow; linarith
      rw [hκ_def]; linarith
    by_cases hclust : ∃ x₀ : X, (#B : ℝ) / 10 ≤ #(closedMetricBall d x₀ κ ∩ B)
    · obtain ⟨x₀, hx₀⟩ := hclust
      obtain ⟨f, hf_ne, hbound⟩ := exists_isNonExpansive_of_clustered hd hp hsum_pos hx₀
      refine ⟨f, hf_ne, hbound.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p))⟩
      have hC1 : 10 * (2 : ℝ) ^ (2 * p) ≤ 20 * (2 : ℝ) ^ (2 * p) := by
        have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := by positivity
        linarith
      have hmax : (1 : ℝ) ≤ (max 1 (paddedModulusAt d δ κ)) ^ p :=
        Real.one_le_rpow (le_max_left _ _) hp_pos.le
      calc 10 * (2 : ℝ) ^ (2 * p) = 10 * (2 : ℝ) ^ (2 * p) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul (hC1.trans (le_max_left _ _)) hmax zero_le_one
            (nonExpansiveMapConst_pos p δ).le
    · push Not at hclust; obtain ⟨x₀, hx₀B⟩ := hB
      have hy_ex : ∃ y ∈ B, κ < d x₀ y := by
        by_contra hall; push Not at hall
        have hle : (#B : ℝ) ≤ #(closedMetricBall d x₀ κ ∩ B) := by
          exact_mod_cast Finset.card_le_card fun y hy ↦
            Finset.mem_inter.mpr ⟨mem_closedMetricBall_iff.mpr (hall y hy), hy⟩
        have hcard_pos : (0 : ℝ) < (#B : ℝ) := by
          have : 0 < #B := Finset.card_pos.mpr ⟨x₀, hx₀B⟩; positivity
        linarith [hclust x₀]
      obtain ⟨y₀, _, hy₀⟩ := hy_ex
      have hα₀_pos : 0 < paddedModulusAt d δ κ :=
        lt_of_lt_of_le (div_pos hκ_pos (hκ_pos.trans hy₀))
          (le_paddedModulusAt_of_lt_dist hd hδ0 hδ1 hκ_pos hy₀)
      obtain ⟨α₀, hα₀, hpad₀⟩ := exists_pos_padded_of_isPseudoMetric hd hκ_pos hδ1
      obtain ⟨α, ⟨hα, hpad⟩, hα_lt⟩ :=
        (csInf_lt_iff (s := {α : ℝ | 0 < α ∧ IsPaddedRandomPartition d κ α δ})
          ⟨0, fun _ h ↦ h.1.le⟩ ⟨α₀, hα₀, hpad₀⟩).mp
          (by linarith : paddedModulusAt d δ κ < 2 * paddedModulusAt d δ κ)
      obtain ⟨f, hf_ne, hbound⟩ :=
        exists_isNonExpansive_of_padded hd hp hδ0 hα hsum_pos hclust hpad
      refine ⟨f, hf_ne, hbound.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p))⟩
      have hα_pow : α ^ p ≤ (2 : ℝ) ^ p * (paddedModulusAt d δ κ) ^ p :=
        (Real.rpow_le_rpow hα.le hα_lt.le hp_pos.le).trans_eq (Real.mul_rpow zero_le_two hα₀_pos.le)
      have h42 : (4 : ℝ) ^ p * (2 : ℝ) ^ p = (8 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
      have hmod_pow : (paddedModulusAt d δ κ) ^ p ≤ (max 1 (paddedModulusAt d δ κ)) ^ p :=
        Real.rpow_le_rpow hα₀_pos.le (le_max_right _ _) hp_pos.le
      calc 40 / (9 * δ) * (4 : ℝ) ^ p * α ^ p
          ≤ 40 / (9 * δ) * (4 : ℝ) ^ p * ((2 : ℝ) ^ p * (paddedModulusAt d δ κ) ^ p) :=
            mul_le_mul_of_nonneg_left hα_pow (by positivity)
        _ = 40 / (9 * δ) * (8 : ℝ) ^ p * (paddedModulusAt d δ κ) ^ p := by rw [← h42]; ring
        _ ≤ _ := mul_le_mul (le_max_right _ _) hmod_pow (by positivity)
            (nonExpansiveMapConst_pos p δ).le

/-- **Global Biswal–Lee–Rao non-expansive map theorem**: for any finite pseudometric space
`(X, d)`, subset `B : Finset X`, exponent `1 ≤ p`, and padding probability `0 < δ ≤ 1`, there
exists a $d$-non-expansive map `f : X → ℝ` recovering the boundary $L^p$ pairwise distance sum up
to `nonExpansiveMapConst p δ * (paddedModulus d δ) ^ p`. -/
theorem exists_isNonExpansive_sum_rpow_le_paddedModulus [Fintype X] {d : X → X → ℝ}
    (hd : IsPseudoMetric d) (B : Finset X) {p δ : ℝ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ f : X → ℝ, IsNonExpansive d f ∧
      ∑ u ∈ B, ∑ v ∈ B, d u v ^ p ≤
        nonExpansiveMapConst p δ * (paddedModulus d δ) ^ p *
          ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hsum_nn : 0 ≤ ∑ u ∈ B, ∑ v ∈ B, d u v ^ p :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (hd.nonneg u v) p
  rcases eq_or_lt_of_le hsum_nn with hzero | hsum_pos
  · refine ⟨fun _ ↦ 0, isNonExpansive_zero hd.isDislocatedPseudoMetric, ?_⟩; rw [← hzero]
    have h1 := (nonExpansiveMapConst_pos p δ).le
    have h2 : 0 ≤ (paddedModulus d δ) ^ p := Real.rpow_nonneg (paddedModulus_nonneg d δ) p
    have h3 : 0 ≤ ∑ u ∈ B, ∑ v ∈ B, |(0 : ℝ) - 0| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    positivity
  · have hex_pos : ∃ u ∈ B, ∃ v ∈ B, 0 < d u v := by
      by_contra hall; push Not at hall
      have h0 : ∑ u ∈ B, ∑ v ∈ B, d u v ^ p = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
          rw [le_antisymm (hall u hu v hv) (hd.nonneg u v), Real.zero_rpow hp_pos.ne']
      linarith
    obtain ⟨u₀, hu₀, v₀, _, huv₀⟩ := hex_pos
    have h1_le := one_le_paddedModulus_of_exists_pos hd hδ0 hδ1 ⟨u₀, v₀, huv₀⟩
    have hκ_pos : 0 < boundaryScaleLp d B p / 4 := by
      have hκ_pow := card_sq_mul_boundaryScaleLp_rpow hd.isDislocatedPseudoMetric ⟨u₀, hu₀⟩ hp_pos
      have hκ_nn := boundaryScaleLp_nonneg hd.isDislocatedPseudoMetric B p
      have hpos : 0 < boundaryScaleLp d B p := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle hκ_nn, Real.zero_rpow hp_pos.ne', mul_zero] at hκ_pow; linarith
      linarith
    have hmax_le : max 1 (paddedModulusAt d δ (boundaryScaleLp d B p / 4)) ≤ paddedModulus d δ :=
      max_le h1_le (paddedModulusAt_le_paddedModulus hd δ hκ_pos)
    obtain ⟨f, hf_ne, hbound⟩ :=
      exists_isNonExpansive_sum_rpow_le_max_paddedModulusAt hd B hp hδ0 hδ1
    refine ⟨f, hf_ne, hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _))
        hmax_le hp_pos.le) (nonExpansiveMapConst_pos p δ).le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) p))⟩

/-- **Biswal–Lee–Rao theorem on Mathlib `PseudoMetricSpace`**: for any finite `PseudoMetricSpace X`,
subset `B : Finset X`, exponent `1 ≤ p`, and padding probability `0 < δ ≤ 1`, there exists a
`1`-Lipschitz map `f : X → ℝ` recovering the boundary $L^p$ pairwise distance sum up to
`nonExpansiveMapConst p δ * (paddedModulus dist δ) ^ p`. -/
theorem exists_lipschitzWith_one_sum_rpow_le_paddedModulus [PseudoMetricSpace X] [Fintype X]
    (B : Finset X) {p δ : ℝ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      ∑ u ∈ B, ∑ v ∈ B, dist u v ^ p ≤
        nonExpansiveMapConst p δ * (paddedModulus (dist : X → X → ℝ) δ) ^ p *
          ∑ u ∈ B, ∑ v ∈ B, |f u - f v| ^ p := by
  obtain ⟨f, hf, hbound⟩ :=
    exists_isNonExpansive_sum_rpow_le_paddedModulus (isPseudoMetric_dist (X := X)) B hp hδ0 hδ1
  exact ⟨f, isNonExpansive_dist_iff_lipschitzWith_one.mp hf, hbound⟩

private lemma isPseudoMetric_discreteFin2 :
    IsPseudoMetric (fun x y : Fin 2 ↦ if x = y then (0 : ℝ) else 1) := by
  refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x ↦ by simp⟩
  · fin_cases x <;> fin_cases y <;> norm_num
  · fin_cases x <;> fin_cases y <;> norm_num
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num

/-- **Sharpness counterexample for infimum-over-scales modulus**: on `Fin 2` with the discrete
metric, `sInf {a | ∃ κ > 0, paddedModulusAt d δ κ = a} = 0`, refuting the non-expansive embedding
bound when the supremum over scales is replaced by an infimum. -/
theorem not_exists_nonExpansive_bound_sInf_paddedModulusAt_fin2 {p δ : ℝ} (hp : 1 ≤ p)
    (hδ : δ ≤ 1) :
    let d : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 0 else 1
    let αInf : ℝ := sInf {a : ℝ | ∃ κ > 0, paddedModulusAt d δ κ = a}
    IsPseudoMetric d ∧
      ∀ C : ℝ, ¬ ∃ f : Fin 2 → ℝ, IsNonExpansive d f ∧
        ∑ u : Fin 2, ∑ v : Fin 2, d u v ^ p ≤
          C * αInf ^ p * ∑ u : Fin 2, ∑ v : Fin 2, |f u - f v| ^ p := by
  intro d αInf; have hd : IsPseudoMetric d := isPseudoMetric_discreteFin2
  refine ⟨hd, fun C ⟨f, _, hle⟩ ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have hzero : αInf = 0 := sInf_paddedModulusAt_eq_zero hd hδ
  rw [hzero, Real.zero_rpow hp_pos.ne', mul_zero, zero_mul] at hle
  have hsum : ∑ u : Fin 2, ∑ v : Fin 2, d u v ^ p = 2 := by
    simp only [d, Fin.sum_univ_two, ↓reduceIte, Real.zero_rpow hp_pos.ne',
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, Real.one_rpow]; norm_num
  linarith

/-- **Sharpness counterexample for omitting `d x x = 0`**: on `Fin 2` with `d ≡ 1`,
`IsDislocatedPseudoMetric d` holds while `IsPseudoMetric d` fails, and on `{0}` no constant `M` and
non-expansive map `f` can satisfy the $L^p$ embedding bound. -/
theorem not_exists_nonExpansive_bound_of_self_dist_pos_fin2 {p : ℝ} (hp : 1 ≤ p) :
    let d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    IsDislocatedPseudoMetric d ∧ ¬ IsPseudoMetric d ∧
      ∀ M : ℝ, ¬ ∃ f : Fin 2 → ℝ, IsNonExpansive d f ∧
        ∑ u ∈ ({0} : Finset (Fin 2)), ∑ v ∈ ({0} : Finset (Fin 2)), d u v ^ p ≤
          M * ∑ u ∈ ({0} : Finset (Fin 2)), ∑ v ∈ ({0} : Finset (Fin 2)), |f u - f v| ^ p := by
  intro d
  refine ⟨⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩,
    fun h ↦ by have h0 := h.self 0; norm_num [d] at h0, fun M ⟨f, _, hle⟩ ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  simp [d, Real.zero_rpow hp_pos.ne'] at hle; linarith

end NonExpansiveMap

end PaperLib.Metric

namespace PaperLib.SimpleGraph

section HeawoodExcludedMinor

open _root_.SimpleGraph Equiv Equiv.Perm MulAction TauCeti

private lemma card_orbitRelQuotient_eq_one {G α : Type*} [Group G] [MulAction G α]
    [Nonempty α] [MulAction.IsPretransitive G α] :
    Nat.card (MulAction.orbitRel.Quotient G α) = 1 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have : Unique (MulAction.orbitRel.Quotient G α) :=
    { default := Quotient.mk'' a
      uniq := fun q ↦ Quotient.inductionOn q fun b ↦
        Quotient.sound' (MulAction.exists_smul_eq G a b) }
  exact Nat.card_unique

private lemma completeGraph_connected_of_two_le {h : ℕ} (hh : 2 ≤ h) :
    (completeGraph (Fin h)).Connected where
  nonempty := ⟨⟨0, by omega⟩⟩
  preconnected u v := by
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons (by simp [huv]) Walk.nil⟩

private lemma card_dart_completeGraph (h : ℕ) [Fintype (completeGraph (Fin h)).Dart] :
    Fintype.card (completeGraph (Fin h)).Dart = h * (h - 1) := by
  classical
  let e : (completeGraph (Fin h)).Dart ≃ {p : Fin h × Fin h // p.1 ≠ p.2} :=
    ⟨fun d ↦ ⟨d.toProd, d.adj⟩, fun p ↦ ⟨p.val, p.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hcompl : #{p : Fin h × Fin h | p.1 = p.2} + #{p : Fin h × Fin h | p.1 ≠ p.2} =
      Fintype.card (Fin h × Fin h) := by
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p : Fin h × Fin h ↦ p.1 = p.2)
  have hdiag : #{p : Fin h × Fin h | p.1 = p.2} = h := by
    have heq : Finset.univ.filter (fun p : Fin h × Fin h ↦ p.1 = p.2) =
        Finset.univ.image (fun x : Fin h ↦ (x, x)) := by ext ⟨a, b⟩; simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ hab ↦ (Prod.mk.inj hab).1), Finset.card_fin]
  have hprod : Fintype.card (Fin h × Fin h) = h * h := by simp
  have hsub : h * h - h = h * (h - 1) := by
    cases h with | zero => simp | succ k => simp [Nat.mul_succ]
  omega

private lemma orbitCount_isGraphRotation_completeGraph {h : ℕ} (hh : 2 ≤ h)
    {ρ : Perm (completeGraph (Fin h)).Dart} (hρ : (completeGraph (Fin h)).IsGraphRotation ρ) :
    orbitCount ρ = h := by
  let K := completeGraph (Fin h)
  let f : Quotient (SameCycle.setoid ρ) → Fin h :=
    Quotient.lift (fun d : K.Dart ↦ d.fst) fun d₁ d₂ hsc ↦ (hρ d₁ d₂).mp hsc
  have hbij : Function.Bijective f := ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound ((hρ d₁ d₂).mpr hq),
    fun u ↦ by
      by_cases hu : u.val = 0
      · exact ⟨Quotient.mk (SameCycle.setoid ρ) ⟨(u, ⟨1, by omega⟩),
          fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩, rfl⟩
      · exact ⟨Quotient.mk (SameCycle.setoid ρ) ⟨(u, ⟨0, by omega⟩),
          fun heq ↦ hu (congrArg Fin.val heq)⟩, rfl⟩⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma zpow_apply_eq_self {α : Type*} (σ : Perm α) {x : α} (hx : σ x = x) (k : ℤ) :
    (σ ^ k) x = x := by
  refine Int.induction_on k rfl (fun _ ih ↦ by rw [zpow_add, zpow_one, Perm.mul_apply, hx, ih]) ?_
  intro _ ih
  have hinv : σ⁻¹ x = x := by simpa [Perm.coe_inv] using congrArg σ.symm hx.symm
  rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih]

private lemma three_mul_orbitCount_le_card {α : Type*} [Fintype α] {φ : Perm α}
    (h1 : ∀ x : α, φ x ≠ x) (h2 : ∀ x : α, φ (φ x) ≠ x) :
    3 * orbitCount φ ≤ Fintype.card α := by
  let Q := Quotient (SameCycle.setoid φ)
  let g : Q × Fin 3 → α := fun ⟨q, i⟩ ↦
    match i with | ⟨0, _⟩ => q.out | ⟨1, _⟩ => φ q.out | ⟨2, _⟩ => φ (φ q.out)
  have hmk : ∀ q : Q, ∀ i : Fin 3, Quotient.mk (SameCycle.setoid φ) (g (q, i)) = q := by
    intro q ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact Quotient.out_eq q
    | 1, _ =>
      exact (Quotient.sound (⟨-1, by simp⟩ : φ.SameCycle (φ q.out) q.out)).trans (Quotient.out_eq q)
    | 2, _ =>
      have hsc : φ.SameCycle q.out (φ (φ q.out)) := ⟨2, by rw [zpow_two]; rfl⟩
      exact (Quotient.sound hsc.symm).trans (Quotient.out_eq q)
  have hinj : Function.Injective g := by
    rintro ⟨q₁, ⟨i₁, hi₁⟩⟩ ⟨q₂, ⟨i₂, hi₂⟩⟩ heq
    have hq : q₁ = q₂ := by
      have h1' := hmk q₁ ⟨i₁, hi₁⟩; rw [heq, hmk q₂ ⟨i₂, hi₂⟩] at h1'; exact h1'.symm
    subst hq; refine Prod.ext rfl (Fin.ext ?_)
    match i₁, hi₁, i₂, hi₂ with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
    | 0, _, 1, _ => exact (h1 q₁.out heq.symm).elim
    | 1, _, 0, _ => exact (h1 q₁.out heq).elim
    | 0, _, 2, _ => exact (h2 q₁.out heq.symm).elim
    | 2, _, 0, _ => exact (h2 q₁.out heq).elim
    | 1, _, 2, _ => exact (h1 q₁.out (φ.injective heq.symm)).elim
    | 2, _, 1, _ => exact (h1 q₁.out (φ.injective heq)).elim
  have hle := Nat.card_le_card_of_injective g hinj
  rw [Nat.card_prod, ← orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hle
  omega

/-- **Euler face-length edge bound for complete graphs**: for every $h \ge 3$, every rotation system
of $K_h$ has all face cycles of length at least $3$, yielding
$h(h - 1) + 12 \le 6h + 12\,\mathrm{graphGenus}(K_h)$. -/
theorem completeGraph_edges_le_of_graphGenus {h : ℕ} (hh : 3 ≤ h) :
    h * (h - 1) + 12 ≤ 6 * h + 12 * (completeGraph (Fin h)).graphGenus := by
  classical
  let K := completeGraph (Fin h); let _ : Fintype K.Dart := Fintype.ofFinite K.Dart
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus K
  have horb : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm K}) K.Dart) = 1 :=
    @card_orbitRelQuotient_eq_one
      (Subgroup.closure {ρ, dartSymmPerm K}) K.Dart _ _
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [K]⟩⟩
      (isPretransitive_closure_of_connected (completeGraph_connected_of_two_le (by omega)) hρ)
  have htwo := two_mul_rotationGenus K ρ; rw [hgen, horb, dartEulerChar_def] at htwo
  have hcard : Fintype.card K.Dart = h * (h - 1) := card_dart_completeGraph h
  have hedge : 2 * involutionEdgeCount (dartSymmPerm K) = h * (h - 1) := by
    rw [← hcard]
    exact two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm K)
  have hvert : orbitCount ρ = h := orbitCount_isGraphRotation_completeGraph (by omega) hρ
  have hρ_ne : ∀ d : K.Dart, ρ d ≠ d := fun d hfix ↦ by
    let s : Finset (Fin h) := {d.fst, d.snd}
    have hs : #s < #(Finset.univ : Finset (Fin h)) := by
      rw [Finset.card_univ, Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    have hwf : w ≠ d.fst := fun h1 ↦ hw_not (by simp [s, h1])
    have hws : w ≠ d.snd := fun h2 ↦ hw_not (by simp [s, h2])
    let d' : K.Dart := ⟨(d.fst, w), hwf.symm⟩
    obtain ⟨k, hk⟩ := (hρ d d').mpr rfl
    exact hws (congrArg (fun x : K.Dart ↦ x.snd) ((zpow_apply_eq_self ρ hfix k).symm.trans hk)).symm
  let φ : Perm K.Dart := dartSymmPerm K * ρ
  have hφ1 : ∀ d : K.Dart, φ d ≠ d := fun d heq ↦
    (ρ d).adj ((hρ.fst_apply d).trans ((congrArg (fun x : K.Dart ↦ x.fst) heq).symm))
  have hφ2 : ∀ d : K.Dart, φ (φ d) ≠ d := fun d heq ↦ by
    have hρφ : ρ (φ d) = d.symm := by
      simpa [φ, dartSymmPerm_apply] using congrArg (dartSymmPerm K) heq
    have hsnd : (ρ d).snd = d.snd := by
      have h1 := hρ.fst_apply (φ d); rw [hρφ] at h1; exact h1.symm
    exact hρ_ne d (Dart.ext _ _ (Prod.ext (hρ.fst_apply d) hsnd))
  have hface : 3 * orbitCount φ ≤ h * (h - 1) := by
    rw [← hcard]; exact three_mul_orbitCount_le_card hφ1 hφ2
  have htwo_z : 2 * ((completeGraph (Fin h)).graphGenus : ℤ) =
      2 - ((h : ℤ) - (involutionEdgeCount (dartSymmPerm K) : ℤ) + (orbitCount φ : ℤ)) := by
    simpa [K, hvert, φ] using htwo
  omega

/-- The complete graph $K_4$ is planar (`(completeGraph (Fin 4)).graphGenus = 0`), witnessing the
sharpness of `one_le_graphGenus_completeGraph_fin5`. -/
theorem graphGenus_completeGraph_fin4 : (completeGraph (Fin 4)).graphGenus = 0 := by
  classical
  let K := completeGraph (Fin 4); let _ : Fintype K.Dart := Fintype.ofFinite K.Dart
  let nextV : Fin 4 → Fin 4 → Fin 4 := fun u v ↦
    match u.val, v.val with
    | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1 | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0 | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0 | _, _ => v
  have hnext_ne : ∀ u v : Fin 4, u ≠ v → u ≠ nextV u v := by decide
  have hnext_cube : ∀ u v : Fin 4, u ≠ v → nextV u (nextV u (nextV u v)) = v := by decide
  let toF : K.Dart → K.Dart := fun d ↦ ⟨(d.fst, nextV d.fst d.snd), hnext_ne d.fst d.snd d.adj⟩
  let ρ : Perm K.Dart := ⟨toF, fun d ↦ toF (toF d),
    fun d ↦ Dart.ext _ _ (Prod.ext rfl (hnext_cube d.fst d.snd d.adj)),
    fun d ↦ Dart.ext _ _ (Prod.ext rfl (hnext_cube d.fst d.snd d.adj))⟩
  have hnext_reach : ∀ u v w : Fin 4, u ≠ v → u ≠ w →
      w = v ∨ w = nextV u v ∨ w = nextV u (nextV u v) := by decide
  have hrot : K.IsGraphRotation ρ := fun d₁ d₂ ↦ ⟨fun ⟨k, hk⟩ ↦ by
      have hfst : ∀ m : ℤ, ((ρ ^ m) d₁).fst = d₁.fst := fun m ↦ Int.induction_on m rfl
        (fun n ih ↦ by rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]; exact ih)
        (fun n ih ↦ by
          rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          exact ih)
      exact (hfst k).symm.trans (congrArg (fun d : K.Dart ↦ d.fst) hk),
    fun hfst ↦ by
      rcases hnext_reach d₁.fst d₁.snd d₂.snd d₁.adj (hfst ▸ d₂.adj) with h | h | h
      · exact ⟨0, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
      · exact ⟨1, Dart.ext _ _ (Prod.ext hfst h.symm)⟩
      · exact ⟨2, Dart.ext _ _ (Prod.ext hfst h.symm)⟩⟩
  let faceId : Fin 4 → Fin 4 → Fin 4 := fun u v ↦
    match u.val, v.val with
    | 0, 1 | 2, 0 | 1, 2 => 0 | 0, 2 | 3, 0 | 2, 3 => 1 | 0, 3 | 1, 0 | 3, 1 => 2 | _, _ => 3
  have hface_inv : ∀ u v : Fin 4, u ≠ v → faceId (nextV u v) u = faceId u v := by decide
  let φ : Perm K.Dart := dartSymmPerm K * ρ
  have hface_sc : ∀ d₁ d₂ : K.Dart, φ.SameCycle d₁ d₂ →
      faceId d₁.fst d₁.snd = faceId d₂.fst d₂.snd := by
    rintro d₁ d₂ ⟨k, hk⟩
    have hstep : ∀ d : K.Dart, faceId (φ d).fst (φ d).snd = faceId d.fst d.snd := fun d ↦
      hface_inv d.fst d.snd d.adj
    have hpow : ∀ m : ℤ, faceId ((φ ^ m) d₁).fst ((φ ^ m) d₁).snd = faceId d₁.fst d₁.snd := fun m ↦
      Int.induction_on m rfl
        (fun n ih ↦ by
          rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hstep]; exact ih)
        (fun n ih ↦ by
          rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
          have h := hstep (φ⁻¹ ((φ ^ (-(n : ℤ))) d₁))
          have hcan : φ (φ⁻¹ ((φ ^ (-(n : ℤ))) d₁)) = (φ ^ (-(n : ℤ))) d₁ := φ.apply_symm_apply _
          rw [hcan] at h; exact h.symm.trans ih)
    exact (hpow k).symm.trans (by rw [hk])
  have hface_ge : 4 ≤ orbitCount φ := by
    let qf : Quotient (SameCycle.setoid φ) → Fin 4 :=
      Quotient.lift (fun d : K.Dart ↦ faceId d.fst d.snd) hface_sc
    have hle := Nat.card_le_card_of_surjective qf fun c ↦ by
      fin_cases c
      · exact ⟨Quotient.mk (SameCycle.setoid φ) ⟨(0, 1), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk (SameCycle.setoid φ) ⟨(0, 2), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk (SameCycle.setoid φ) ⟨(0, 3), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk (SameCycle.setoid φ) ⟨(1, 3), by decide⟩, rfl⟩
    rwa [← orbitCount_def, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have horb : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm K}) K.Dart) = 1 :=
    @card_orbitRelQuotient_eq_one
      (Subgroup.closure {ρ, dartSymmPerm K}) K.Dart _ _ ⟨⟨(0, 1), by decide⟩⟩
      (isPretransitive_closure_of_connected (completeGraph_connected_of_two_le (by omega)) hrot)
  have hcard : Fintype.card K.Dart = 12 := by simpa using card_dart_completeGraph 4
  have hedge : 2 * involutionEdgeCount (dartSymmPerm K) = 12 := by
    rw [← hcard]
    exact two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm K)
  have hvert : orbitCount ρ = 4 := orbitCount_isGraphRotation_completeGraph (by omega) hrot
  have htwo := two_mul_rotationGenus K ρ; rw [horb, dartEulerChar_def, hvert] at htwo
  dsimp only [φ] at hface_ge
  exact Nat.eq_zero_of_le_zero
    ((graphGenus_le_rotationGenus hrot).trans (by omega : K.rotationGenus ρ ≤ 0))

/-- The complete graph $K_5$ has orientable genus at least $1$. -/
theorem one_le_graphGenus_completeGraph_fin5 :
    1 ≤ (completeGraph (Fin 5)).graphGenus := by
  have h := completeGraph_edges_le_of_graphGenus (h := 5) (by omega); omega

/-- Every finite simple graph of orientable genus $0$ excludes $K_5$ as a minor. -/
theorem not_isMinor_completeGraph_fin5_of_graphGenus_eq_zero {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hg : G.graphGenus = 0) :
    ¬ (completeGraph (Fin 5)).IsMinor G := fun hmin ↦ by
  have := hmin.graphGenus_le; have := one_le_graphGenus_completeGraph_fin5; omega

/-- **Unconditional Heawood excluded-clique-minor theorem**: every finite simple graph of orientable
genus at most $g$ excludes $K_{\lfloor\sqrt{12g}\rfloor + 8}$ as a minor. -/
theorem not_isMinor_completeGraph_of_graphGenus_le {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {g : ℕ} (hg : G.graphGenus ≤ g) :
    ¬ (completeGraph (Fin (Nat.floor (Real.sqrt (12 * (g : ℝ))) + 8))).IsMinor G := by
  intro hmin
  let h : ℕ := Nat.floor (Real.sqrt (12 * (g : ℝ))) + 8
  have heuler := completeGraph_edges_le_of_graphGenus (h := h) (by omega)
  have hle : (completeGraph (Fin h)).graphGenus ≤ g := hmin.graphGenus_le.trans hg
  have hnat : h * (h - 1) + 12 ≤ 6 * h + 12 * g := by omega
  have hcast : ((h : ℝ) - 4) * ((h : ℝ) - 3) ≤ 12 * (g : ℝ) := by
    have h1 : (h : ℝ) * ((h - 1 : ℕ) : ℝ) + 12 ≤ 6 * (h : ℝ) + 12 * (g : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at h1; linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (12 * (g : ℝ)) := Real.sqrt_nonneg _
  have hlt_floor := Nat.lt_floor_add_one (Real.sqrt (12 * (g : ℝ)))
  have hh_cast : (h : ℝ) = (Nat.floor (Real.sqrt (12 * (g : ℝ))) : ℝ) + 8 := by
    dsimp [h]; push_cast; ring
  have hsq : Real.sqrt (12 * (g : ℝ)) * Real.sqrt (12 * (g : ℝ)) <
      ((h : ℝ) - 4) * ((h : ℝ) - 3) :=
    mul_lt_mul'' (by linarith) (by linarith) hsqrt_nn hsqrt_nn
  rw [Real.mul_self_sqrt (by positivity)] at hsq; linarith

end HeawoodExcludedMinor

end PaperLib.SimpleGraph
