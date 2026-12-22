module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Metrizable.Basic

/-!
# Convex-Hull Hausdorff Non-Expansiveness, Hyperspace Separability, and Bounded Support Functions

This module develops metric and separability properties of convex hulls, hyperspaces, and
Rådström support functions for arbitrary nonempty bounded subsets of a real normed vector space `V`
without compactness or finite-dimensionality hypotheses:

- **Convex-hull non-expansiveness**: taking the real convex hull is `1`-Lipschitz with respect to
  `Metric.hausdorffDist` on all nonempty bounded subsets of a real seminormed space
  (`Metric.hausdorffDist_convexHull_le`).
- **Hyperspace separability**: separability of `TopologicalSpace.NonemptyCompacts α` for any
  separable metric space `α` (`TopologicalSpace.NonemptyCompacts.separableSpace`).
- **Rådström support embedding for bounded sets**: `NormedSpace.radstromSupport` embeds nonempty
  bounded sets `A : Set V` into
  `BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ`
  via `f ↦ sSup (f.1 '' A)` (totalized to `0` outside nonempty bounded sets), satisfying closure
  and convex-hull invariance (`NormedSpace.radstromSupport_closure`,
  `NormedSpace.radstromSupport_convexHull`), Minkowski additivity
  (`NormedSpace.radstromSupport_add`), nonnegative homogeneity
  (`NormedSpace.radstromSupport_smul_of_nonneg`), the general Hausdorff distance identity
  `dist (radstromSupport A) (radstromSupport B) =
  Metric.hausdorffDist (convexHull ℝ A) (convexHull ℝ B)`
  (`NormedSpace.dist_radstromSupport_eq_hausdorffDist_convexHull`,
  `NormedSpace.dist_radstromSupport_eq_hausdorffDist`), agreement with
  `ConvexBody.radstromEmbedding` (`NormedSpace.radstromSupport_coe_convexBody`), and separability
  of the closed linear span of Rådström support functions on `ConvexBody V` when `V` is separable
  (`NormedSpace.separableSpace_closure_span_range_radstromSupport`).

## Main declarations

- `Metric.hausdorffDist_convexHull_le`
- `TopologicalSpace.NonemptyCompacts.separableSpace`
- `NormedSpace.radstromSupport`, `NormedSpace.radstromSupport_def`,
  `NormedSpace.radstromSupport_apply`, `NormedSpace.radstromSupport_closure`,
  `NormedSpace.radstromSupport_convexHull`, `NormedSpace.radstromSupport_add`,
  `NormedSpace.radstromSupport_smul_of_nonneg`,
  `NormedSpace.dist_radstromSupport_eq_hausdorffDist_convexHull`,
  `NormedSpace.dist_radstromSupport_eq_hausdorffDist`,
  `NormedSpace.radstromSupport_coe_convexBody`,
  `NormedSpace.separableSpace_closure_span_range_radstromSupport`

## References

* Denys Slobodianiuk, *The set of limits of Riemann integral sums of a multifunction and Banach
  space geometry*, arXiv:2308.03178 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Pointwise Topology

/-! ### Convex-Hull Non-Expansiveness in Hausdorff Distance -/

section HausdorffConvexHull

private lemma infDist_convexHull_le_hausdorffDist {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {A B : Set V} (hBne : B.Nonempty)
    (hED : Metric.hausdorffEDist A B ≠ ⊤) {x : V} (hx : x ∈ convexHull ℝ A) :
    Metric.infDist x (convexHull ℝ B) ≤ Metric.hausdorffDist A B := by
  let S : Set V := {z : V | Metric.infDist z (convexHull ℝ B) ≤ Metric.hausdorffDist A B}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change Metric.infDist (a • u + b • v) (convexHull ℝ B) ≤ Metric.hausdorffDist A B
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u', hu', du⟩ := (Metric.infDist_lt_iff hBne.convexHull).mp
      (lt_add_of_pos_right (Metric.infDist u (convexHull ℝ B)) (half_pos hε))
    obtain ⟨v', hv', dv⟩ := (Metric.infDist_lt_iff hBne.convexHull).mp
      (lt_add_of_pos_right (Metric.infDist v (convexHull ℝ B)) (half_pos hε))
    have hw' : a • u' + b • v' ∈ convexHull ℝ B :=
      (convex_convexHull ℝ B) hu' hv' ha hb hab
    have hu_S : Metric.infDist u (convexHull ℝ B) ≤ Metric.hausdorffDist A B := hu
    have hv_S : Metric.infDist v (convexHull ℝ B) ≤ Metric.hausdorffDist A B := hv
    have hu_le : dist u u' < Metric.hausdorffDist A B + ε / 2 :=
      lt_of_lt_of_le du (by linarith)
    have hv_le : dist v v' < Metric.hausdorffDist A B + ε / 2 :=
      lt_of_lt_of_le dv (by linarith)
    calc
      Metric.infDist (a • u + b • v) (convexHull ℝ B)
        ≤ dist (a • u + b • v) (a • u' + b • v') := Metric.infDist_le_dist_of_mem hw'
      _ = ‖a • (u - u') + b • (v - v')‖ := by
          rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
      _ ≤ ‖a • (u - u')‖ + ‖b • (v - v')‖ := norm_add_le _ _
      _ = a * dist u u' + b * dist v v' := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ a * (Metric.hausdorffDist A B + ε / 2) +
            b * (Metric.hausdorffDist A B + ε / 2) := by
          gcongr
      _ = Metric.hausdorffDist A B + ε / 2 := by
          linear_combination (Metric.hausdorffDist A B + ε / 2) * hab
      _ ≤ Metric.hausdorffDist A B + ε := by linarith
  have hA_sub : A ⊆ S := fun z hz ↦
    (Metric.infDist_le_infDist_of_subset (subset_convexHull ℝ B) hBne).trans
      (Metric.infDist_le_hausdorffDist_of_mem hz hED)
  exact convexHull_min hA_sub hS_conv hx

namespace Metric

/-- In any real seminormed space, taking the real convex hull does not increase the Hausdorff
distance between nonempty bounded sets. -/
theorem hausdorffDist_convexHull_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Set V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist (convexHull ℝ A) (convexHull ℝ B) ≤ Metric.hausdorffDist A B := by
  have hED : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAbdd hBbdd
  refine Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg
    (fun x hx ↦ infDist_convexHull_le_hausdorffDist hBne hED hx)
    (fun y hy ↦ ?_)
  rw [Metric.hausdorffDist_comm]
  exact infDist_convexHull_le_hausdorffDist hAne (by rwa [Metric.hausdorffEDist_comm]) hy

end Metric

end HausdorffConvexHull

/-! ### Separability of `NonemptyCompacts` -/

section HyperspaceSeparability

private lemma exists_finset_hausdorffDist_lt {α : Type*} [MetricSpace α]
    (u : ℕ → α) (hu : DenseRange u) {K : Set α} (hKc : IsCompact K) (hKne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, s.Nonempty ∧ Metric.hausdorffDist K (u '' (s : Set ℕ)) < ε := by
  let I : Type _ := {n : ℕ // (K ∩ Metric.ball (u n) (ε / 2)).Nonempty}
  have hcov : K ⊆ ⋃ i : I, Metric.ball (u i.val) (ε / 2) := by
    intro x hx
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hu x (ε / 2) (half_pos hε)
    have hmem : x ∈ Metric.ball (u n) (ε / 2) := by
      simpa [Metric.mem_ball, dist_comm] using hn
    exact Set.mem_iUnion.mpr ⟨⟨n, ⟨x, hx, hmem⟩⟩, hmem⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun i : I ↦ Metric.ball (u i.val) (ε / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let s : Finset ℕ := t.image Subtype.val
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hx₀)
    exact ⟨i.val, Finset.mem_image_of_mem _ hi⟩
  refine ⟨s, hs_ne, ?_⟩
  refine lt_of_le_of_lt
    (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨u i.val, ⟨i.val, Finset.mem_image_of_mem _ hi, rfl⟩,
      (Metric.mem_ball.mp hxi).le⟩
  · rintro _ ⟨n, hn, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨x, hxK, hxi⟩ := i.property
    exact ⟨x, hxK, (Metric.mem_ball'.mp hxi).le⟩

namespace TopologicalSpace.NonemptyCompacts

/-- If `α` is a separable metric space, then `TopologicalSpace.NonemptyCompacts α` with the
Hausdorff metric is separable. -/
theorem separableSpace {α : Type*} [MetricSpace α] [SeparableSpace α] :
    SeparableSpace (NonemptyCompacts α) := by
  by_cases hne : Nonempty α
  · let u : ℕ → α := TopologicalSpace.denseSeq α
    have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq α
    let F : {s : Finset ℕ // s.Nonempty} → NonemptyCompacts α := fun s ↦
      ⟨⟨u '' (s.val : Set ℕ), (s.val.finite_toSet.image u).isCompact⟩, s.property.to_set.image u⟩
    refine ⟨Set.range F, Set.countable_range F, ?_⟩
    rw [Metric.dense_iff]
    intro K ε hε
    obtain ⟨s, hs_ne, hs_lt⟩ := exists_finset_hausdorffDist_lt u hu K.isCompact K.nonempty hε
    refine ⟨F ⟨s, hs_ne⟩, ?_, ⟨⟨s, hs_ne⟩, rfl⟩⟩
    simpa [F, Metric.mem_ball, dist_comm, NonemptyCompacts.dist_eq] using hs_lt
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have : IsEmpty (NonemptyCompacts α) := ⟨fun K ↦ IsEmpty.false K.nonempty.some⟩
    infer_instance

end TopologicalSpace.NonemptyCompacts

end HyperspaceSeparability

/-! ### Rådström Support Embedding on Arbitrary Nonempty Bounded Sets -/

namespace NormedSpace

section BoundedSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isBounded_convexHull {A : Set V} (hAbdd : Bornology.IsBounded A) :
    Bornology.IsBounded (convexHull ℝ A) := by
  obtain ⟨R, hR⟩ := hAbdd.subset_closedBall (0 : V)
  exact Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall 0 R))

omit [NormedSpace ℝ V] in
private lemma isBounded_add_sets {A B : Set V} (hAbdd : Bornology.IsBounded A)
    (hBbdd : Bornology.IsBounded B) :
    Bornology.IsBounded (A + B) := by
  obtain ⟨R₁, hR₁⟩ := hAbdd.subset_closedBall (0 : V)
  obtain ⟨R₂, hR₂⟩ := hBbdd.subset_closedBall (0 : V)
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := R₁ + R₂)).subset ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' := hR₁ hx
  have hy' := hR₂ hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx' hy' ⊢
  exact (norm_add_le x y).trans (add_le_add hx' hy')

private lemma isBounded_smul_set {A : Set V} (hAbdd : Bornology.IsBounded A) (c : ℝ) :
    Bornology.IsBounded (c • A) := by
  obtain ⟨R, _, hR⟩ := hAbdd.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := |c| * R)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hR x hx) (abs_nonneg c)

omit [NormedSpace ℝ V] in
private lemma bddAbove_norm_image {A : Set V} (hAbdd : Bornology.IsBounded A) :
    BddAbove ((‖·‖) '' A) := by
  obtain ⟨R, _, hR⟩ := hAbdd.exists_pos_norm_le
  exact ⟨R, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hR x hx⟩

omit [NormedSpace ℝ V] in
private lemma sSup_norm_image_nonneg {A : Set V} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) :
    0 ≤ sSup ((‖·‖) '' A) := by
  obtain ⟨x₀, hx₀⟩ := hAne
  exact (norm_nonneg x₀).trans (le_csSup (bddAbove_norm_image hAbdd) ⟨x₀, hx₀, rfl⟩)

private lemma bddAbove_dual_image {A : Set V} (hAbdd : Bornology.IsBounded A)
    (f : StrongDual ℝ V) :
    BddAbove (f '' A) := by
  obtain ⟨R, _, hR⟩ := hAbdd.exists_pos_norm_le
  refine ⟨‖f‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans ((f.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg f)))

private lemma abs_sSup_image_sub_le {A : Set V} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (f g : StrongDual ℝ V) :
    |sSup (f '' A) - sSup (g '' A)| ≤ sSup ((‖·‖) '' A) * ‖f - g‖ := by
  have hstep : ∀ φ ψ : StrongDual ℝ V,
      sSup (φ '' A) - sSup (ψ '' A) ≤ sSup ((‖·‖) '' A) * ‖φ - ψ‖ := by
    intro φ ψ
    rw [sub_le_iff_le_add']
    refine csSup_le (hAne.image φ) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [show φ x = ψ x + (φ - ψ) x by simp]
    refine add_le_add (le_csSup (bddAbove_dual_image hAbdd ψ) ⟨x, hx, rfl⟩) ?_
    calc (φ - ψ) x ≤ ‖(φ - ψ) x‖ := le_abs_self _
      _ ≤ ‖φ - ψ‖ * ‖x‖ := (φ - ψ).le_opNorm x
      _ ≤ ‖φ - ψ‖ * sSup ((‖·‖) '' A) :=
        mul_le_mul_of_nonneg_left (le_csSup (bddAbove_norm_image hAbdd) ⟨x, hx, rfl⟩)
          (norm_nonneg _)
      _ = sSup ((‖·‖) '' A) * ‖φ - ψ‖ := mul_comm _ _
  rw [abs_sub_le_iff]
  exact ⟨hstep f g, by simpa [norm_sub_rev] using hstep g f⟩

private lemma csSup_smul_image_of_nonneg {X : Type*} {S : Set X} (hS_ne : S.Nonempty)
    {φ : X → ℝ} (hbdd : BddAbove (φ '' S)) {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun x ↦ c * φ x) '' S) = c * sSup (φ '' S) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    have himg : (fun x : X ↦ (0 : ℝ) * φ x) '' S = {(0 : ℝ)} := by
      ext y
      simp only [mem_image, zero_mul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, zero_mul, csSup_singleton]
  · have hbdd_c : BddAbove ((fun x ↦ c * φ x) '' S) := by
      refine ⟨c * sSup (φ '' S), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine csSup_le (hS_ne.image φ) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [le_inv_mul_iff₀ hc_pos]
      exact le_csSup hbdd_c ⟨x, hx, rfl⟩

private lemma sSup_closedBall_zero_one_eq_norm (f : StrongDual ℝ V) :
    sSup (f '' Metric.closedBall (0 : V) 1) = ‖f‖ := by
  have hne : (f '' Metric.closedBall (0 : V) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image f
  have hbdd : ∀ y ∈ f '' Metric.closedBall (0 : V) 1, y ≤ ‖f‖ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (f.unit_le_opNorm x (mem_closedBall_zero_iff.mp hx))
  refine le_antisymm (csSup_le hne hbdd) ?_
  rw [← f.sSup_unitClosedBall_eq_norm]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hneg : -x ∈ Metric.closedBall (0 : V) 1 := by
    simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
  dsimp only
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, le_csSup ⟨‖f‖, hbdd⟩ ⟨x, hx, rfl⟩⟩
  have h1 : f (-x) ≤ sSup (f '' Metric.closedBall (0 : V) 1) :=
    le_csSup ⟨‖f‖, hbdd⟩ ⟨-x, hneg, rfl⟩
  linarith [map_neg f x]

/-- Continuity of `f ↦ sSup (f.1 '' A)` on the dual closed unit ball for a nonempty bounded
set `A : Set V`. -/
theorem continuous_sSup_image_closedBall {A : Set V} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) :
    Continuous fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ sSup (f.val '' A) := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' A), sSup_norm_image_nonneg hAne hAbdd⟩
      (fun f : StrongDual ℝ V ↦ sSup (f '' A)) :=
    LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_sSup_image_sub_le hAne hAbdd f g
  exact hlip.continuous.comp continuous_subtypeVal

/-- Uniform norm bound for `f ↦ sSup (f.1 '' A)` on the dual closed unit ball for a nonempty
bounded set `A : Set V`. -/
theorem norm_sSup_image_closedBall_le {A : Set V} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    ‖sSup (f.val '' A)‖ ≤ sSup ((‖·‖) '' A) := by
  rw [Real.norm_eq_abs]
  have h1 := abs_sSup_image_sub_le hAne hAbdd f.val 0
  have ⟨x₀, hx₀⟩ := hAne
  have h0 : ((0 : StrongDual ℝ V) '' A) = {(0 : ℝ)} := by
    ext y
    simp only [mem_image, zero_apply, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
  rw [h0, csSup_singleton, sub_zero, sub_zero] at h1
  exact h1.trans (mul_le_of_le_one_right (sSup_norm_image_nonneg hAne hAbdd)
    (mem_closedBall_zero_iff.mp f.property))

/-- The Rådström support map sending a nonempty bounded subset `A ⊆ V` to the bounded continuous
function `f ↦ sSup (f.1 '' A)` on the dual closed unit ball (and to `0` otherwise). -/
noncomputable def radstromSupport (A : Set V) :
    BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ := by
  classical
  exact if h : A.Nonempty ∧ Bornology.IsBounded A then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ sSup (f.val '' A))
      (continuous_sSup_image_closedBall h.1 h.2)
      (sSup ((‖·‖) '' A))
      (norm_sSup_image_closedBall_le h.1 h.2)
  else 0

/-- Definitional unfolding of `NormedSpace.radstromSupport`. -/
theorem radstromSupport_def (A : Set V) [Decidable (A.Nonempty ∧ Bornology.IsBounded A)] :
    radstromSupport A =
      if h : A.Nonempty ∧ Bornology.IsBounded A then
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun f : Metric.closedBall (0 : StrongDual ℝ V) 1 ↦ sSup (f.val '' A))
          (continuous_sSup_image_closedBall h.1 h.2)
          (sSup ((‖·‖) '' A))
          (norm_sSup_image_closedBall_le h.1 h.2)
      else 0 := by
  classical
  rw [radstromSupport]
  congr!

/-- Evaluating `radstromSupport A` at a functional `f` in the dual closed unit ball yields
`sSup (f.1 '' A)` whenever `A` is nonempty and bounded. -/
@[simp, grind =]
theorem radstromSupport_apply {A : Set V} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (f : Metric.closedBall (0 : StrongDual ℝ V) 1) :
    radstromSupport A f = sSup (f.val '' A) := by
  classical
  rw [radstromSupport_def, dite_eq_left ⟨hAne, hAbdd⟩]
  rfl

/-- Outside the nonempty bounded regime, `radstromSupport` takes the default value `0`. -/
theorem radstromSupport_eq_zero {A : Set V} (h : ¬ (A.Nonempty ∧ Bornology.IsBounded A)) :
    radstromSupport A = 0 := by
  classical
  rw [radstromSupport_def, dite_eq_right h]

/-- The Rådström support function of the empty set is `0`. -/
@[simp, grind =]
theorem radstromSupport_empty : radstromSupport (∅ : Set V) = 0 :=
  radstromSupport_eq_zero (by simp)

/-- Taking topological closure preserves `NormedSpace.radstromSupport` on nonempty bounded sets. -/
theorem radstromSupport_closure {A : Set V} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) :
    radstromSupport (closure A) = radstromSupport A := by
  ext f
  rw [radstromSupport_apply hAne.closure hAbdd.closure, radstromSupport_apply hAne hAbdd]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hAne.closure.image f.val) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hmem : f.val x ∈ closure (f.val '' A) :=
      image_closure_subset_closure_image f.val.continuous ⟨x, hx, rfl⟩
    have hsub : closure (f.val '' A) ⊆ Iic (sSup (f.val '' A)) :=
      isClosed_Iic.closure_subset_iff.mpr fun _ hy ↦ le_csSup (bddAbove_dual_image hAbdd f.val) hy
    exact hsub hmem
  · exact csSup_le_csSup (bddAbove_dual_image hAbdd.closure f.val) (hAne.image f.val)
      (Set.image_mono subset_closure)

/-- Taking the real convex hull preserves `NormedSpace.radstromSupport` on nonempty bounded sets. -/
theorem radstromSupport_convexHull {A : Set V} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) :
    radstromSupport (convexHull ℝ A) = radstromSupport A := by
  have hcbdd := isBounded_convexHull hAbdd
  ext f
  rw [radstromSupport_apply hAne.convexHull hcbdd, radstromSupport_apply hAne hAbdd]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hAne.convexHull.image f.val) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hconv : Convex ℝ {y : V | f.val y ≤ sSup (f.val '' A)} := by
      intro u hu v hv a b ha hb hab
      change f.val (a • u + b • v) ≤ sSup (f.val '' A)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hu' : f.val u ≤ sSup (f.val '' A) := hu
      have hv' : f.val v ≤ sSup (f.val '' A) := hv
      calc a * f.val u + b * f.val v
          ≤ a * sSup (f.val '' A) + b * sSup (f.val '' A) := by gcongr
        _ = sSup (f.val '' A) := by linear_combination sSup (f.val '' A) * hab
    have hsub : A ⊆ {y : V | f.val y ≤ sSup (f.val '' A)} := fun y hy ↦
      le_csSup (bddAbove_dual_image hAbdd f.val) ⟨y, hy, rfl⟩
    exact convexHull_min hsub hconv hx
  · exact csSup_le_csSup (bddAbove_dual_image hcbdd f.val) (hAne.image f.val)
      (Set.image_mono (subset_convexHull ℝ A))

/-- Minkowski addition of nonempty bounded sets corresponds to pointwise addition under
`NormedSpace.radstromSupport`. -/
theorem radstromSupport_add {A B : Set V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    radstromSupport (A + B) = radstromSupport A + radstromSupport B := by
  have hab_bdd := isBounded_add_sets hAbdd hBbdd
  ext f
  rw [add_apply,
    radstromSupport_apply (hAne.add hBne) hab_bdd,
    radstromSupport_apply hAne hAbdd,
    radstromSupport_apply hBne hBbdd]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((hAne.add hBne).image f.val) ?_
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [map_add]
    exact add_le_add (le_csSup (bddAbove_dual_image hAbdd f.val) ⟨x, hx, rfl⟩)
      (le_csSup (bddAbove_dual_image hBbdd f.val) ⟨y, hy, rfl⟩)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ :=
      exists_lt_of_lt_csSup (hAne.image f.val) (sub_lt_self (sSup (f.val '' A)) (half_pos hε))
    obtain ⟨_, ⟨y, hy, rfl⟩, hfy⟩ :=
      exists_lt_of_lt_csSup (hBne.image f.val) (sub_lt_self (sSup (f.val '' B)) (half_pos hε))
    have hsum : f.val (x + y) ≤ sSup (f.val '' (A + B)) :=
      le_csSup (bddAbove_dual_image hab_bdd f.val) ⟨x + y, Set.add_mem_add hx hy, rfl⟩
    rw [map_add] at hsum
    linarith

/-- Nonnegative scalar dilation commutes with `NormedSpace.radstromSupport`. -/
theorem radstromSupport_smul_of_nonneg {A : Set V} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) {c : ℝ} (hc : 0 ≤ c) :
    radstromSupport (c • A) = c • radstromSupport A := by
  have hcbdd := isBounded_smul_set hAbdd c
  ext f
  rw [smul_apply, smul_eq_mul,
    radstromSupport_apply hAne.smul_set hcbdd, radstromSupport_apply hAne hAbdd]
  have himg : f.val '' (c • A) = (fun x : V ↦ c * f.val x) '' A := by
    ext y
    simp only [mem_image, mem_smul_set]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, by simpa [map_smul, smul_eq_mul] using hy⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨c • x, ⟨x, hx, rfl⟩, by simpa [map_smul, smul_eq_mul] using hy⟩⟩
  rw [himg]
  exact csSup_smul_image_of_nonneg hAne (bddAbove_dual_image hAbdd f.val) hc

private lemma infDist_le_dist_radstromSupport_of_convex {A B : Set V}
    (hBconv : Convex ℝ B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B)
    {x₀ : V} (hx₀ : x₀ ∈ A) :
    Metric.infDist x₀ B ≤ dist (radstromSupport A) (radstromSupport B) := by
  set S := dist (radstromSupport A) (radstromSupport B)
  have ⟨xB, hxB⟩ := hBne
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r := S + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos dist_nonneg hε
  set W : Set V := closure (B + Metric.closedBall 0 r)
  have hW_conv : Convex ℝ W := (hBconv.add (convex_closedBall 0 r)).closure
  have hx₀W : x₀ ∈ W := by
    by_contra hx₀_notMem
    obtain ⟨f, u, hfW, hfx₀⟩ :=
      geometric_hahn_banach_closed_point hW_conv isClosed_closure hx₀_notMem
    have hxB_mem : xB ∈ W :=
      subset_closure ⟨xB, hxB, 0, Metric.mem_closedBall_self hr.le, add_zero _⟩
    have hf_ne : f ≠ 0 := by
      rintro rfl
      have h1 : (0 : ℝ) < u := by simpa using hfW xB hxB_mem
      have h2 : u < (0 : ℝ) := by simpa using hfx₀
      linarith
    have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    set g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfnorm_pos.ne']
    have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hg_norm]
    have hg_le : ∀ y ∈ B, g y + r ≤ ‖f‖⁻¹ * u := by
      intro y hy
      have hbz : ∀ z ∈ Metric.closedBall (0 : V) 1, g z ≤ r⁻¹ * (‖f‖⁻¹ * u - g y) := by
        intro z hz
        have hrz : r • z ∈ Metric.closedBall (0 : V) r := by
          rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          nlinarith
        have hgu : g (y + r • z) < ‖f‖⁻¹ * u := by
          simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left
            (hfW _ (subset_closure ⟨y, hy, r • z, hrz, rfl⟩)) (inv_pos.mpr hfnorm_pos)
        rw [map_add, map_smul, smul_eq_mul] at hgu
        rw [le_inv_mul_iff₀ hr, mul_comm r]
        linarith
      have hsup : sSup (g '' Metric.closedBall (0 : V) 1) ≤ r⁻¹ * (‖f‖⁻¹ * u - g y) :=
        csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image g)
          fun _ ⟨z, hz, hgz⟩ ↦ hgz ▸ hbz z hz
      rw [sSup_closedBall_zero_one_eq_norm g, hg_norm, le_inv_mul_iff₀ hr, mul_one] at hsup
      linarith
    have hB_sup : sSup (g '' B) ≤ ‖f‖⁻¹ * u - r :=
      csSup_le (hBne.image g) fun _ ⟨y, hy, hgy⟩ ↦ hgy ▸ by linarith [hg_le y hy]
    have hgx₀ : ‖f‖⁻¹ * u < g x₀ := by
      simpa [g, smul_eq_mul] using mul_lt_mul_of_pos_left hfx₀ (inv_pos.mpr hfnorm_pos)
    have hA_sup : g x₀ ≤ sSup (g '' A) := le_csSup (bddAbove_dual_image hAbdd g) ⟨x₀, hx₀, rfl⟩
    have hdiff : r < |sSup (g '' A) - sSup (g '' B)| :=
      lt_of_lt_of_le (by linarith) (le_abs_self _)
    have hdist_le : |sSup (g '' A) - sSup (g '' B)| ≤ S := by
      have heq : |sSup (g '' A) - sSup (g '' B)| =
          dist (radstromSupport A ⟨g, hg_mem⟩) (radstromSupport B ⟨g, hg_mem⟩) := by
        rw [radstromSupport_apply hAne hAbdd ⟨g, hg_mem⟩,
          radstromSupport_apply hBne hBbdd ⟨g, hg_mem⟩, Real.dist_eq]
      rw [heq]
      exact BoundedContinuousFunction.dist_coe_le_dist _
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨w, ⟨y, hy, z, hz, rfl⟩, hwdist⟩ := Metric.mem_closure_iff.mp hx₀W δ hδ
  have hzy : dist (y + z) y ≤ r := by
    simpa [dist_eq_norm, Metric.mem_closedBall, dist_zero_right] using hz
  calc Metric.infDist x₀ B ≤ dist x₀ y := Metric.infDist_le_dist_of_mem hy
    _ ≤ dist x₀ (y + z) + dist (y + z) y := dist_triangle _ _ _
    _ ≤ r + δ := by linarith

/-- For nonempty bounded convex sets `A, B : Set V`, the distance between their Rådström support
functions equals `Metric.hausdorffDist A B` (without compactness or closedness). -/
theorem dist_radstromSupport_eq_hausdorffDist {A B : Set V}
    (hAconv : Convex ℝ A) (hBconv : Convex ℝ B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    dist (radstromSupport A) (radstromSupport B) = Metric.hausdorffDist A B := by
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.dist_le Metric.hausdorffDist_nonneg]
    intro f
    rw [Real.dist_eq, radstromSupport_apply hAne hAbdd f, radstromSupport_apply hBne hBbdd f]
    have hf1 : ‖f.val‖ ≤ 1 := mem_closedBall_zero_iff.mp f.property
    have hdir : ∀ X Y : Set V, X.Nonempty → Y.Nonempty →
        Bornology.IsBounded X → Bornology.IsBounded Y →
        sSup (f.val '' X) - sSup (f.val '' Y) ≤ Metric.hausdorffDist X Y := by
      intro X Y hXne hYne hXbdd hYbdd
      have hED' : Metric.hausdorffEDist X Y ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hXne hYne hXbdd hYbdd
      rw [sub_le_iff_le_add']
      refine csSup_le (hXne.image f.val) ?_
      rintro _ ⟨x, hx, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : Metric.infDist x Y < Metric.hausdorffDist X Y + ε :=
        lt_of_le_of_lt (Metric.infDist_le_hausdorffDist_of_mem hx hED')
          (lt_add_of_pos_right _ hε)
      obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hYne).mp hlt
      rw [show f.val x = f.val y + f.val (x - y) by simp [map_sub]]
      have hy_le : f.val y ≤ sSup (f.val '' Y) :=
          le_csSup (bddAbove_dual_image hYbdd f.val) ⟨y, hy, rfl⟩
      have hdiff : f.val (x - y) ≤ Metric.hausdorffDist X Y + ε := by
        calc f.val (x - y) ≤ ‖f.val (x - y)‖ := le_abs_self _
          _ ≤ ‖f.val‖ * ‖x - y‖ := f.val.le_opNorm (x - y)
          _ ≤ 1 * (Metric.hausdorffDist X Y + ε) := by
              rw [← dist_eq_norm]
              exact mul_le_mul hf1 hxy.le dist_nonneg zero_le_one
          _ = Metric.hausdorffDist X Y + ε := one_mul _
      linarith
    rw [abs_sub_le_iff]
    exact ⟨hdir A B hAne hBne hAbdd hBbdd,
      by simpa [Metric.hausdorffDist_comm] using hdir B A hBne hAne hBbdd hAbdd⟩
  · refine Metric.hausdorffDist_le_of_infDist dist_nonneg
      (fun x hx ↦ infDist_le_dist_radstromSupport_of_convex hBconv hAne hBne hAbdd hBbdd hx)
      (fun y hy ↦ ?_)
    rw [dist_comm]
    exact infDist_le_dist_radstromSupport_of_convex hAconv hBne hAne hBbdd hAbdd hy

/-- For arbitrary nonempty bounded sets `A, B : Set V` (without convexity, closedness, or
compactness), the distance between `radstromSupport A` and `radstromSupport B` equals the
Hausdorff distance between their convex hulls. -/
theorem dist_radstromSupport_eq_hausdorffDist_convexHull {A B : Set V}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    dist (radstromSupport A) (radstromSupport B) =
      Metric.hausdorffDist (convexHull ℝ A) (convexHull ℝ B) := by
  rw [← radstromSupport_convexHull hAne hAbdd, ← radstromSupport_convexHull hBne hBbdd]
  exact dist_radstromSupport_eq_hausdorffDist (convex_convexHull ℝ A) (convex_convexHull ℝ B)
    hAne.convexHull hBne.convexHull (isBounded_convexHull hAbdd) (isBounded_convexHull hBbdd)

/-- On a `ConvexBody V`, `NormedSpace.radstromSupport` agrees with
`ConvexBody.radstromEmbedding`. -/
theorem radstromSupport_coe_convexBody (K : ConvexBody V) :
    radstromSupport (K : Set V) = K.radstromEmbedding := by
  ext f
  rw [radstromSupport_apply K.nonempty K.isBounded, ConvexBody.radstromEmbedding_apply,
    ConvexBody.supportFun_def]

/-- When `V` is a separable real normed space, the closed linear span of the range of
`radstromSupport` on convex bodies is separable. -/
theorem separableSpace_closure_span_range_radstromSupport [SeparableSpace V] :
    SeparableSpace
      ((Submodule.span ℝ (Set.range fun K : ConvexBody V ↦
        radstromSupport (K : Set V))).topologicalClosure) := by
  have : SeparableSpace (ConvexBody V) := by
    let u : ℕ → V := TopologicalSpace.denseSeq V
    have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq V
    let F : {s : Finset ℕ // s.Nonempty} → ConvexBody V := fun s ↦
      ⟨convexHull ℝ (u '' (s.val : Set ℕ)), convex_convexHull ℝ _,
        (s.val.finite_toSet.image u).isCompact_convexHull ℝ,
        (s.property.to_set.image u).convexHull⟩
    refine ⟨Set.range F, Set.countable_range F, ?_⟩
    rw [Metric.dense_iff]
    intro K ε hε
    obtain ⟨s, hs_ne, hs_lt⟩ := exists_finset_hausdorffDist_lt u hu K.isCompact K.nonempty hε
    refine ⟨F ⟨s, hs_ne⟩, ?_, ⟨⟨s, hs_ne⟩, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, ← ConvexBody.hausdorffDist_coe]
    have hle : Metric.hausdorffDist (K : Set V) (F ⟨s, hs_ne⟩ : Set V) ≤
        Metric.hausdorffDist (K : Set V) (u '' (s : Set ℕ)) := by
      change Metric.hausdorffDist (K : Set V) (convexHull ℝ (u '' (s : Set ℕ))) ≤ _
      conv_lhs => rw [← K.convex.convexHull_eq]
      exact Metric.hausdorffDist_convexHull_le K.nonempty (hs_ne.to_set.image u)
        K.isBounded (s.finite_toSet.image u).isBounded
    exact lt_of_le_of_lt hle hs_lt
  have hrange_sep :
      IsSeparable (Set.range fun K : ConvexBody V ↦ radstromSupport (K : Set V)) := by
    have heq : (fun K : ConvexBody V ↦ radstromSupport (K : Set V)) =
        ConvexBody.radstromEmbedding :=
      funext radstromSupport_coe_convexBody
    rw [heq]
    exact TopologicalSpace.isSeparable_range ConvexBody.isometry_radstromEmbedding.continuous
  let W : Submodule ℝ
      (BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ) :=
    Submodule.span ℝ (Set.range fun K : ConvexBody V ↦ radstromSupport (K : Set V))
  have hcl_sep : IsSeparable
      (W.topologicalClosure :
        Set (BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ V) 1) ℝ)) := by
    rw [Submodule.topologicalClosure_coe]
    exact (hrange_sep.span).closure
  exact hcl_sep.separableSpace

end BoundedSets

end NormedSpace
