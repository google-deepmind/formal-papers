module

public import PaperLib.Topology.MetricSpace.MichonTree.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Equity Measures, Khrennikov--Kozyrev Wavelets, and Join Integral Operators

This module develops harmonic analysis on a regular ultrametric Cantor set $(C, d)$ equipped with
an equity Borel probability measure $\mu$:
1. **Equity measures (`PaperLib.MeasureTheory.IsEquityMeasure`)**: Borel probability measures
   giving strictly positive mass to every Michon vertex disc and splitting mass equally among
   children (`PaperLib.MeasureTheory.exists_isEquityMeasure`,
   `PaperLib.MeasureTheory.IsEquityMeasure.measure_sphere_eq`).
2. **Finite cuts and Khrennikov--Kozyrev wavelets (`PaperLib.MichonVertex.IsFiniteCut`,
   `PaperLib.michonWavelet`, `PaperLib.michonWaveletLC`, `PaperLib.michonWaveletLp`)**: finite
   clopen partitions, discrete Fourier wavelets, mean-zero (`PaperLib.integral_michonWavelet`),
   orthonormality (`PaperLib.orthonormal_michonWavelet`), density
   (`PaperLib.locallyConstant_denseRange_toLp`), and Hilbert basis
   (`PaperLib.michonWaveletHilbertBasis`).
3. **Join-dependent integral operators (`PaperLib.michonJoinIntegralOp`,
   `PaperLib.michonJoinEigenvalue`)**: exact diagonalization on locally constant functions
   (`PaperLib.michonJoinIntegralOp_one`, `PaperLib.michonJoinIntegralOp_wavelet`,
   `PaperLib.michonJoinEigenvalue_eq_of_mem_children`).

## Main declarations

* `PaperLib.MeasureTheory.IsEquityMeasure`, `PaperLib.MeasureTheory.isEquityMeasure_def`,
  `PaperLib.MeasureTheory.isEquityMeasure_iff`, `PaperLib.MeasureTheory.exists_isEquityMeasure`,
  `PaperLib.MeasureTheory.IsEquityMeasure.measure_sphere_eq`.
* `PaperLib.MichonVertex.IsFiniteCut`, `PaperLib.MichonVertex.isFiniteCut_def`,
  `PaperLib.MichonVertex.isFiniteCut_iff`,
  `PaperLib.MichonVertex.IsFiniteCut.exists_of_locallyConstant`, `PaperLib.MichonVertex.childEnum`.
* `PaperLib.michonWavelet`, `PaperLib.michonWavelet_def`,
  `PaperLib.michonWavelet_eq_zero_of_notMem`, `PaperLib.michonWaveletLC`,
  `PaperLib.coe_michonWaveletLC`, `PaperLib.michonWaveletLp`, `PaperLib.coeFn_michonWaveletLp`,
  `PaperLib.integral_michonWavelet`.
* `PaperLib.michonWaveletSystem`, `PaperLib.michonWaveletSystem_none`,
  `PaperLib.michonWaveletSystem_some`, `PaperLib.orthonormal_michonWavelet`,
  `PaperLib.locallyConstant_denseRange_toLp`, `PaperLib.michonWaveletHilbertBasis`,
  `PaperLib.coe_michonWaveletHilbertBasis`.
* `PaperLib.michonJoinEigenvalue`, `PaperLib.michonJoinEigenvalue_def`,
  `PaperLib.michonJoinEigenvalue_eq_of_mem_children`, `PaperLib.michonJoinIntegralOp`,
  `PaperLib.michonJoinIntegralOp_apply`, `PaperLib.michonJoinIntegralOp_one`,
  `PaperLib.michonJoinIntegralOp_wavelet`.

## References

* A. Yu. Khrennikov & S. V. Kozyrev (2005), *Wavelets on ultrametric spaces*,
  Appl. Comput. Harmon. Anal. 19, 61–76, doi:10.1016/j.acha.2005.02.001.
* J. Pearson & J. Bellissard (2009), *Noncommutative Riemannian geometry and diffusion on
  ultrametric Cantor sets*, J. Noncommut. Geom. 3, 447–480, doi:10.4171/jncg/43.
* A. S. Kechris (1995), *Classical Descriptive Set Theory*, Springer, doi:10.1007/978-1-4612-4190-4.
* K. Falconer (2003), *Fractal Geometry* (2nd ed.), Wiley, doi:10.1002/0470013850.
* Patrick Erik Bradley, *Vladimirov-Pearson Operators on $ζ$-regular Ultrametric Cantor Sets*,
  arXiv:2504.20753 (2025) (CC BY 4.0).
-/
public section
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported InnerProductSpace Topology
namespace PaperLib

/-! ### Equity Borel probability measures -/
namespace MeasureTheory

/-- A probability measure `μ` on a regular ultrametric Cantor set `C` is an *equity measure* if
every Michon vertex disc has strictly positive measure and every immediate child disc has measure
`1 / v.branching` times the parent disc measure. -/
class IsEquityMeasure {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] [MeasurableSpace C] (μ : Measure C) : Prop where
  /-- `μ` is a probability measure. -/
  toIsProbabilityMeasure : IsProbabilityMeasure μ
  /-- Every Michon vertex disc has strictly positive measure. -/
  measure_disc_pos : ∀ v : MichonVertex C, 0 < μ.real v.disc
  /-- Every child disc has measure `1 / v.branching` times the parent disc measure. -/
  measure_child : ∀ (v : MichonVertex C) {u : MichonVertex C},
    u ∈ v.children → μ.real u.disc = (v.branching : ℝ)⁻¹ * μ.real v.disc

namespace IsEquityMeasure
attribute [scoped instance] toIsProbabilityMeasure
end IsEquityMeasure

open scoped IsEquityMeasure

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.IsEquityMeasure`. -/
theorem isEquityMeasure_def {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] [MeasurableSpace C] (μ : Measure C) :
    IsEquityMeasure μ =
      (IsProbabilityMeasure μ ∧ (∀ v : MichonVertex C, 0 < μ.real v.disc) ∧
        ∀ (v : MichonVertex C) {u : MichonVertex C},
          u ∈ v.children → μ.real u.disc = (v.branching : ℝ)⁻¹ * μ.real v.disc) :=
  propext ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.measure_disc_pos, h.measure_child⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `PaperLib.MeasureTheory.IsEquityMeasure`. -/
@[grind =]
theorem isEquityMeasure_iff {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] [MeasurableSpace C] (μ : Measure C) :
    IsEquityMeasure μ ↔
      IsProbabilityMeasure μ ∧ (∀ v : MichonVertex C, 0 < μ.real v.disc) ∧
        ∀ (v : MichonVertex C) {u : MichonVertex C},
          u ∈ v.children → μ.real u.disc = (v.branching : ℝ)⁻¹ * μ.real v.disc :=
  ⟨fun h ↦ ⟨h.toIsProbabilityMeasure, h.measure_disc_pos, h.measure_child⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Sphere measure identity for an equity measure: for distinct `x, z ∈ C`, the sphere of radius
`dist x z` around `z` has measure `(1 - p_{x ∧ z}⁻¹) * μ.real [x ∧ z]`. -/
theorem IsEquityMeasure.measure_sphere_eq {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] [MeasurableSpace C] [OpensMeasurableSpace C]
    {μ : Measure C} [IsEquityMeasure μ] {x z : C} (hxz : x ≠ z) :
    μ.real (Metric.sphere z (dist x z)) =
      (1 - ((MichonVertex.join x z hxz).branching : ℝ)⁻¹) *
        μ.real (MichonVertex.join x z hxz).disc := by
  let w := MichonVertex.join z x hxz.symm
  have hz : z ∈ w.disc := MichonVertex.mem_join_left z x hxz.symm
  let u := w.childContaining z hz
  have hu : u ∈ w.children := w.childContaining_mem_children hz
  rw [show Metric.sphere z (dist x z) = w.disc \ u.disc by
      rw [dist_comm]; exact MichonVertex.sphere_eq_join_diff_child hxz.symm,
    measureReal_sdiff (MichonVertex.mem_children_iff.mp hu).1.le
      u.isClopen_disc.isOpen.measurableSet (measure_ne_top μ _),
    IsEquityMeasure.measure_child w hu]
  dsimp only [w]; rw [← MichonVertex.join_symm x z hxz]; ring

end MeasureTheory

open PaperLib.MeasureTheory
open scoped PaperLib.MeasureTheory.IsEquityMeasure

/-! ### Finite cuts of Michon trees and locally constant approximation -/

namespace MichonVertex

section FiniteCut

variable {C : Type*} [MetricSpace C]

/-- A finite set `A` of Michon vertices is a *finite cut* if its vertex discs are pairwise disjoint
and cover `C`. -/
@[expose] def IsFiniteCut (A : Finset (MichonVertex C)) : Prop :=
  (A : Set (MichonVertex C)).PairwiseDisjoint MichonVertex.disc ∧ (⋃ u ∈ A, u.disc) = Set.univ

/-- Explicit equational unfolding of `MichonVertex.IsFiniteCut`. -/
theorem isFiniteCut_def (A : Finset (MichonVertex C)) :
    IsFiniteCut A =
      ((A : Set (MichonVertex C)).PairwiseDisjoint MichonVertex.disc ∧
        (⋃ u ∈ A, u.disc) = Set.univ) := rfl

/-- Characterization of `MichonVertex.IsFiniteCut`. -/
@[simp, grind =]
theorem isFiniteCut_iff (A : Finset (MichonVertex C)) :
    IsFiniteCut A ↔
      (A : Set (MichonVertex C)).PairwiseDisjoint MichonVertex.disc ∧
        (⋃ u ∈ A, u.disc) = Set.univ := Iff.rfl

section CompactUltrametric
variable [IsUltrametricDist C] [CompactSpace C]

private theorem card_Ioi_lt_of_lt {u v : MichonVertex C} (h : u < v) :
    v.finite_Ioi.toFinset.card < u.finite_Ioi.toFinset.card :=
  Finset.card_lt_card ⟨fun _ hz ↦ u.finite_Ioi.mem_toFinset.mpr
    (h.trans (v.finite_Ioi.mem_toFinset.mp hz)), fun hsub ↦ lt_irrefl v
    (v.finite_Ioi.mem_toFinset.mp (hsub (u.finite_Ioi.mem_toFinset.mpr h)))⟩

omit [CompactSpace C] in
private theorem exists_finiteCut_of_cover (S : Finset (MichonVertex C))
    (hcov : (⋃ u ∈ S, u.disc) = Set.univ) :
    ∃ A : Finset (MichonVertex C), A ⊆ S ∧ IsFiniteCut A := by
  classical
  refine ⟨S.filter fun u ↦ ∀ w ∈ S, ¬ u < w, Finset.filter_subset _ _,
    fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · rcases le_or_le_or_disjoint u₁ u₂ with h12 | h21 | hdisj
    · exact absurd (lt_of_le_of_ne h12 hne) ((Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2 u₂
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).1)
    · exact absurd (lt_of_le_of_ne h21 hne.symm)
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2 u₁
          (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).1)
    · exact hdisj
  · obtain ⟨u₀, hu₀S, hxu₀⟩ := Set.mem_iUnion₂.mp (by rw [hcov]; trivial : x ∈ _)
    obtain ⟨m, hmT, hmax⟩ := (S.filter fun w ↦ u₀ ≤ w).exists_max_image diam
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, le_rfl⟩⟩
    obtain ⟨hmS, hu₀m⟩ := Finset.mem_filter.mp hmT
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨hmS, fun w hwS hmw ↦
      (lt_iff_le_and_diam_lt.mp hmw).2.not_ge
        (hmax w (Finset.mem_filter.mpr ⟨hwS, hu₀m.trans hmw.le⟩))⟩, hu₀m hxu₀⟩

private theorem exists_finiteCut_of_point_ball (P : MichonVertex C → Prop)
    (hP : ∀ x : C, ∃ v : MichonVertex C, x ∈ v.disc ∧ P v) :
    ∃ A : Finset (MichonVertex C), IsFiniteCut A ∧ ∀ u ∈ A, P u := by
  classical
  choose v hvx hvP using hP
  obtain ⟨F, _, hF_fin, hF_cov⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set C)).elim_finite_subcover_image
      (b := Set.univ) (c := fun x ↦ (v x).disc) (fun x _ ↦ (v x).isClopen_disc.isOpen)
      fun x _ ↦ Set.mem_iUnion₂.mpr ⟨x, trivial, hvx x⟩
  have hScov : (⋃ u ∈ hF_fin.toFinset.image v, u.disc) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF_cov trivial)
      exact Set.mem_iUnion₂.mpr ⟨v c, Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hcF), hxc⟩
  obtain ⟨A, hAS, hA⟩ := exists_finiteCut_of_cover (hF_fin.toFinset.image v) hScov
  exact ⟨A, hA, fun u huA ↦ by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hAS huA); exact hvP c⟩

end CompactUltrametric

section CompactPerfect
variable [IsUltrametricDist C] [Nonempty C] [CompactSpace C] [PerfectSpace C]

private theorem card_Ioi_child {v u : MichonVertex C} (hu : u ∈ v.children) :
    u.finite_Ioi.toFinset.card = v.finite_Ioi.toFinset.card + 1 := by
  classical
  obtain ⟨hu_ne, hp⟩ := mem_children_iff_parent_eq.mp hu
  have hIoi : u.finite_Ioi.toFinset = insert v v.finite_Ioi.toFinset := by
    ext z; simp only [u.finite_Ioi.mem_toFinset, v.finite_Ioi.mem_toFinset, Finset.mem_insert,
      Set.mem_Ioi]
    exact ⟨fun huz ↦ (eq_or_lt_of_le (hp ▸ parent_le_of_lt hu_ne huz)).imp_left Eq.symm,
      fun h ↦ h.elim (fun heq ↦ heq ▸ (mem_children_iff.mp hu).1)
        (fun hvz ↦ (mem_children_iff.mp hu).1.trans hvz)⟩
  rw [hIoi, Finset.card_insert_of_notMem fun hv ↦ lt_irrefl v (v.finite_Ioi.mem_toFinset.mp hv)]

private theorem card_Ioi_root_eq_zero : (root C).finite_Ioi.toFinset.card = 0 := by
  change (⊤ : MichonVertex C).finite_Ioi.toFinset.card = 0; simp

private theorem eq_root_of_card_Ioi_eq_zero {u : MichonVertex C}
    (h : u.finite_Ioi.toFinset.card = 0) : u = root C := by
  by_contra hne
  have := Finset.card_pos.mpr ⟨root C, u.finite_Ioi.mem_toFinset.mpr
    (Set.mem_Ioi.mpr (lt_top_iff_ne_top.mpr hne))⟩; omega

/-- Every locally constant function on `C` is constant on the discs of some finite cut. -/
theorem IsFiniteCut.exists_of_locallyConstant {Y : Type*} (f : LocallyConstant C Y) :
    ∃ A : Finset (MichonVertex C), IsFiniteCut A ∧
      ∀ u ∈ A, ∀ x ∈ u.disc, ∀ y ∈ u.disc, f x = f y := by
  refine exists_finiteCut_of_point_ball (fun v ↦ ∀ x ∈ v.disc, ∀ y ∈ v.disc, f x = f y) fun x ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (f.isLocallyConstant.eventually_eq x)
  let γ := MichonBoundary.ofPoint x; obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp γ.tendsto_diam ε hε
  have hdiam : (γ.ray n).diam < ε := by
    simpa [Real.dist_eq, abs_of_pos (γ.ray n).diam_pos] using hn n le_rfl
  have hconst : ∀ y ∈ (γ.ray n).disc, f y = f x := fun y hy ↦ hball <| Metric.mem_ball.mpr
    ((Metric.dist_le_diam_of_mem (γ.ray n).isBounded_disc hy
      (MichonBoundary.mem_ofPoint_disc x n)).trans_lt hdiam)
  exact ⟨γ.ray n, MichonBoundary.mem_ofPoint_disc x n,
    fun a ha b hb ↦ (hconst a ha).trans (hconst b hb).symm⟩

end CompactPerfect
end FiniteCut

private noncomputable def depthCut (C : Type*) [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] : ℕ → Finset (MichonVertex C)
  | 0 => {root C}
  | n + 1 => by classical exact (depthCut C n).biUnion fun v ↦ v.children

private theorem isFiniteCut_depthCut {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] (n : ℕ) : IsFiniteCut (depthCut C n) := by
  classical
  induction n with
  | zero => exact ⟨by rw [depthCut, Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _,
      by simp [depthCut]⟩
  | succ n ih =>
    refine ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, ?_⟩
    · obtain ⟨v₁, hv₁, hu₁v₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu₁)
      obtain ⟨v₂, hv₂, hu₂v₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu₂)
      by_cases hv : v₁ = v₂
      · subst hv; exact v₁.pairwiseDisjoint_children_disc (Finset.mem_coe.mpr hu₁v₁)
          (Finset.mem_coe.mpr hu₂v₂) hne
      · exact Disjoint.mono (mem_children_iff.mp hu₁v₁).1.le (mem_children_iff.mp hu₂v₂).1.le
          (ih.1 (Finset.mem_coe.mpr hv₁) (Finset.mem_coe.mpr hv₂) hv)
    · rw [← ih.2]; ext x; simp only [depthCut, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨_, ⟨v, hv, huv⟩, hxu⟩ ↦ ⟨v, hv, (mem_children_iff.mp huv).1.le hxu⟩,
        fun ⟨v, hv, hxv⟩ ↦ ?_⟩
      obtain ⟨u, huv, hxu⟩ := Set.mem_iUnion₂.mp (by rw [v.biUnion_children_disc]; exact hxv)
      exact ⟨u, ⟨v, hv, huv⟩, hxu⟩

private theorem depthCut_card_Ioi {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] (n : ℕ) {u : MichonVertex C}
    (hu : u ∈ depthCut C n) : u.finite_Ioi.toFinset.card = n := by
  classical
  induction n generalizing u with
  | zero => rw [depthCut, Finset.mem_singleton] at hu; subst hu; exact card_Ioi_root_eq_zero
  | succ n ih => obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu; rw [card_Ioi_child huv, ih hv]

private theorem mem_depthCut_of_card_Ioi {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] (v : MichonVertex C) :
    v ∈ depthCut C v.finite_Ioi.toFinset.card := by
  classical
  suffices h : ∀ (k : ℕ) (w : MichonVertex C), w.finite_Ioi.toFinset.card = k →
      w ∈ depthCut C k from h _ v rfl
  intro k; induction k with
  | zero =>
    intro w hk; rw [eq_root_of_card_Ioi_eq_zero hk, depthCut]; exact Finset.mem_singleton_self _
  | succ k ih =>
    intro w hk
    have hw_ne : w ≠ root C := fun heq ↦ by rw [heq, card_Ioi_root_eq_zero] at hk; omega
    have hp_ch : w ∈ (w.parent hw_ne).children := mem_children_iff_parent_eq.mpr ⟨hw_ne, rfl⟩
    have hp_card : (w.parent hw_ne).finite_Ioi.toFinset.card = k := by
      have := card_Ioi_child hp_ch; omega
    exact Finset.mem_biUnion.mpr ⟨w.parent hw_ne, ih _ hp_card, hp_ch⟩

private def IsConstOnDepthCut {C Y : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] (n : ℕ) (f : LocallyConstant C Y) : Prop :=
  ∀ u ∈ depthCut C n, ∀ x ∈ u.disc, ∀ y ∈ u.disc, f x = f y

private theorem exists_isConstOnDepthCut {C Y : Type*} [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] (f : LocallyConstant C Y) :
    ∃ n : ℕ, IsConstOnDepthCut n f := by
  classical
  obtain ⟨A, hA, hfA⟩ := IsFiniteCut.exists_of_locallyConstant f
  let N := A.sup fun u : MichonVertex C ↦ u.finite_Ioi.toFinset.card
  refine ⟨N, fun c hcN x hxc y hyc ↦ ?_⟩
  obtain ⟨u, huA, hxu⟩ := Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : x ∈ _)
  have hcu : c ≤ u := by
    rcases le_or_le_of_nonempty_inter ⟨x, hxc, hxu⟩ with h1 | h2
    · exact h1
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact le_rfl
      · exfalso; have h1 := card_Ioi_lt_of_lt hlt
        have h2 := Finset.le_sup (f := fun v : MichonVertex C ↦ v.finite_Ioi.toFinset.card) huA
        rw [depthCut_card_Ioi N hcN] at h1; omega
  exact hfA u huA x (hcu hxc) y (hcu hyc)
end MichonVertex

private theorem coe_finset_sum_lc {α M ι : Type*} [TopologicalSpace α] [AddCommMonoid M]
    (s : Finset ι) (g : ι → LocallyConstant α M) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem locallyConstant_denseRange_toContinuousMap {C : Type*} [MetricSpace C]
    [IsUltrametricDist C] [Nonempty C] [CompactSpace C] [PerfectSpace C]
    {Y : Type*} [NormedAddCommGroup Y] :
    DenseRange (LocallyConstant.toContinuousMap : LocallyConstant C Y → C(C, Y)) := by
  classical
  rw [Metric.denseRange_iff]; intro g ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
  obtain ⟨A, hA, hAdiam⟩ := MichonVertex.exists_finiteCut_of_point_ball
    (fun v : MichonVertex C ↦ v.diam < δ) fun x ↦ by
      let γ := MichonBoundary.ofPoint x
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp γ.tendsto_diam δ hδ
      exact ⟨γ.ray n, MichonBoundary.mem_ofPoint_disc x n,
        by simpa [Real.dist_eq, abs_of_pos (γ.ray n).diam_pos] using hn n le_rfl⟩
  choose uOf huOfA hxuOf using fun x : C ↦ Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : x ∈ _)
  have huOf_eq : ∀ {y : C} {u : MichonVertex C}, u ∈ A → y ∈ u.disc → uOf y = u := fun huA hyu ↦ by
    by_contra hne; exact Set.disjoint_left.mp
      (hA.1 (Finset.mem_coe.mpr (huOfA _)) (Finset.mem_coe.mpr huA) hne) (hxuOf _) hyu
  refine ⟨{ toFun := fun x ↦ g (Classical.choose (uOf x).disc_nonempty)
            isLocallyConstant := by
              rw [IsLocallyConstant.iff_eventually_eq]; intro x
              filter_upwards [(uOf x).isClopen_disc.isOpen.mem_nhds (hxuOf x)] with y hy
              rw [huOf_eq (huOfA x) hy] }, ?_⟩
  rw [dist_comm, ContinuousMap.dist_lt_iff hε]
  exact fun x ↦ lt_trans (hunif ((Metric.dist_le_diam_of_mem (uOf x).isBounded_disc
    (Classical.choose_spec (uOf x).disc_nonempty) (hxuOf x)).trans_lt
      (hAdiam _ (huOfA x)))) (half_lt_self hε)

/-! ### Existence of equity measures via Riesz--Markov--Kakutani -/

section ExistsEquity

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]
  [Nonempty C] [CompactSpace C] [PerfectSpace C]

private noncomputable def vertexWeight : MichonVertex C → ℝ
  | v => @dite _ (v = MichonVertex.root C) (Classical.propDecidable _) (fun _ ↦ 1)
      (fun hv ↦ ((v.parent hv).branching : ℝ)⁻¹ * vertexWeight (v.parent hv))
termination_by v => v.finite_Ioi.toFinset.card
decreasing_by exact MichonVertex.card_Ioi_lt_of_lt (v.lt_parent hv)

private theorem vertexWeight_root : vertexWeight (MichonVertex.root C) = 1 := by
  rw [vertexWeight, dite_eq_left rfl]

private theorem vertexWeight_pos (v : MichonVertex C) : 0 < vertexWeight v := by
  suffices h : ∀ (n : ℕ) (w : MichonVertex C), w.finite_Ioi.toFinset.card ≤ n →
      0 < vertexWeight w from h _ v le_rfl
  intro n; induction n with
  | zero => intro w hn; rw [MichonVertex.eq_root_of_card_Ioi_eq_zero (Nat.eq_zero_of_le_zero hn),
      vertexWeight_root]; exact zero_lt_one
  | succ n ih =>
    intro w hn; rw [vertexWeight]; dsimp only; split_ifs with hw
    · exact zero_lt_one
    · have hp_lt := MichonVertex.card_Ioi_lt_of_lt (w.lt_parent hw)
      have hbr : (0 : ℝ) < ((w.parent hw).branching : ℝ) := by
        have := (w.parent hw).two_le_branching; positivity
      exact mul_pos (inv_pos.mpr hbr) (ih _ (by omega))

private theorem vertexWeight_child {v u : MichonVertex C} (hu : u ∈ v.children) :
    vertexWeight u = (v.branching : ℝ)⁻¹ * vertexWeight v := by
  obtain ⟨hu_ne, hp⟩ := MichonVertex.mem_children_iff_parent_eq.mp hu
  rw [vertexWeight, dite_eq_right hu_ne, hp]

private theorem sum_children_vertexWeight (v : MichonVertex C) :
    ∑ u ∈ v.children, vertexWeight u = vertexWeight v := by
  have hbr : (v.branching : ℝ) ≠ 0 := by have := v.two_le_branching; positivity
  rw [Finset.sum_congr rfl fun _ hu ↦ vertexWeight_child hu, Finset.sum_const, nsmul_eq_mul,
    ← v.branching_def, ← mul_assoc, mul_inv_cancel₀ hbr, one_mul]

private noncomputable def depthCutSum (n : ℕ) (f : LocallyConstant C ℝ) : ℝ :=
  ∑ u ∈ MichonVertex.depthCut C n, vertexWeight u * f (Classical.choose u.disc_nonempty)

private theorem depthCutSum_succ {n : ℕ} {f : LocallyConstant C ℝ}
    (hn : MichonVertex.IsConstOnDepthCut n f) :
    MichonVertex.IsConstOnDepthCut (n + 1) f ∧ depthCutSum (n + 1) f = depthCutSum n f := by
  classical
  refine ⟨fun c hc x hxc y hyc ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hcv⟩ := Finset.mem_biUnion.mp hc
    exact hn v hv x ((MichonVertex.mem_children_iff.mp hcv).1.le hxc) y
      ((MichonVertex.mem_children_iff.mp hcv).1.le hyc)
  · have hdisj : ((MichonVertex.depthCut C n : Set (MichonVertex C))).PairwiseDisjoint
        MichonVertex.children := fun v₁ hv₁ v₂ hv₂ hne ↦ Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
      obtain ⟨x, hxc⟩ := c.disc_nonempty
      exact Set.disjoint_left.mp ((MichonVertex.isFiniteCut_depthCut (C := C) n).1 hv₁ hv₂ hne)
        ((MichonVertex.mem_children_iff.mp hc1).1.le hxc)
        ((MichonVertex.mem_children_iff.mp hc2).1.le hxc)
    simp only [depthCutSum, MichonVertex.depthCut, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hch : ∀ c ∈ v.children,
        f (Classical.choose c.disc_nonempty) = f (Classical.choose v.disc_nonempty) := fun c hc ↦
      hn v hv _ ((MichonVertex.mem_children_iff.mp hc).1.le (Classical.choose_spec c.disc_nonempty))
        _ (Classical.choose_spec v.disc_nonempty)
    rw [Finset.sum_congr rfl fun c hc ↦ congrArg (vertexWeight c * ·) (hch c hc),
      ← Finset.sum_mul, sum_children_vertexWeight]

private theorem depthCutSum_add {n : ℕ} {f : LocallyConstant C ℝ}
    (hn : MichonVertex.IsConstOnDepthCut n f) (k : ℕ) :
    MichonVertex.IsConstOnDepthCut (n + k) f ∧ depthCutSum (n + k) f = depthCutSum n f := by
  induction k with
  | zero => exact ⟨hn, rfl⟩
  | succ k ih => obtain ⟨h1, h2⟩ := depthCutSum_succ ih.1; exact ⟨h1, h2.trans ih.2⟩

private noncomputable def equityFunctionalLC (f : LocallyConstant C ℝ) : ℝ :=
  depthCutSum (Classical.choose (MichonVertex.exists_isConstOnDepthCut f)) f

private theorem equityFunctionalLC_eq_of_isConst {f : LocallyConstant C ℝ} {n : ℕ}
    (hn : MichonVertex.IsConstOnDepthCut n f) : equityFunctionalLC f = depthCutSum n f := by
  let n₀ := Classical.choose (MichonVertex.exists_isConstOnDepthCut f)
  have h1 := (depthCutSum_add (Classical.choose_spec (MichonVertex.exists_isConstOnDepthCut f))
    (max n₀ n - n₀)).2
  have h2 := (depthCutSum_add hn (max n₀ n - n)).2
  rw [Nat.add_sub_of_le (le_max_left _ _)] at h1; rw [Nat.add_sub_of_le (le_max_right _ _)] at h2
  exact h1.symm.trans h2

private theorem equityFunctionalLC_one : equityFunctionalLC (1 : LocallyConstant C ℝ) = 1 := by
  rw [equityFunctionalLC_eq_of_isConst (n := 0) (fun _ _ _ _ _ _ ↦ rfl)]
  simp [depthCutSum, MichonVertex.depthCut, vertexWeight_root]

private theorem equityFunctionalLC_charFn (v : MichonVertex C) :
    equityFunctionalLC (LocallyConstant.charFn ℝ v.isClopen_disc) = vertexWeight v := by
  classical
  let N := v.finite_Ioi.toFinset.card
  have hvN : v ∈ MichonVertex.depthCut C N := MichonVertex.mem_depthCut_of_card_Ioi v
  have hA := MichonVertex.isFiniteCut_depthCut (C := C) N
  rw [equityFunctionalLC_eq_of_isConst (n := N)]
  · simp only [depthCutSum, LocallyConstant.coe_charFn]; rw [← Finset.add_sum_erase _ _ hvN]
    have hrest : ∑ u ∈ (MichonVertex.depthCut C N).erase v,
        vertexWeight u * v.disc.indicator (1 : C → ℝ) (Classical.choose u.disc_nonempty) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        simp [Set.disjoint_left.mp (hA.1 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hu))
          (Finset.mem_coe.mpr hvN) (Finset.ne_of_mem_erase hu))
          (Classical.choose_spec u.disc_nonempty)]
    simp [Classical.choose_spec v.disc_nonempty, hrest]
  · intro u hu x hxu y hyu; simp only [LocallyConstant.coe_charFn]
    by_cases huv : u = v
    · subst huv; simp [hxu, hyu]
    · simp [Set.disjoint_left.mp (hA.1 (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hvN) huv) hxu,
        Set.disjoint_left.mp (hA.1 (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hvN) huv) hyu]

private noncomputable def equityLinearLC : LocallyConstant C ℝ →ₗ[ℝ] ℝ where
  toFun := equityFunctionalLC
  map_add' f g := by
    obtain ⟨nf, hnf⟩ := MichonVertex.exists_isConstOnDepthCut f
    obtain ⟨ng, hng⟩ := MichonVertex.exists_isConstOnDepthCut g
    have hNf : MichonVertex.IsConstOnDepthCut (max nf ng) f := by
      simpa [Nat.add_sub_of_le (le_max_left nf ng)] using (depthCutSum_add hnf (max nf ng - nf)).1
    have hNg : MichonVertex.IsConstOnDepthCut (max nf ng) g := by
      simpa [Nat.add_sub_of_le (le_max_right nf ng)] using (depthCutSum_add hng (max nf ng - ng)).1
    rw [equityFunctionalLC_eq_of_isConst (n := max nf ng) (fun u hu x hx y hy ↦ by
          simp [hNf u hu x hx y hy, hNg u hu x hx y hy]),
      equityFunctionalLC_eq_of_isConst hNf, equityFunctionalLC_eq_of_isConst hNg]
    simp [depthCutSum, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    obtain ⟨n, hn⟩ := MichonVertex.exists_isConstOnDepthCut f
    have hcn : MichonVertex.IsConstOnDepthCut n (c • f) := fun u hu x hx y hy ↦ by
      simp [hn u hu x hx y hy]
    rw [equityFunctionalLC_eq_of_isConst hcn, equityFunctionalLC_eq_of_isConst hn]
    simp only [depthCutSum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem equityFunctionalLC_nonneg {f : LocallyConstant C ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ equityFunctionalLC f := by
  obtain ⟨n, hn⟩ := MichonVertex.exists_isConstOnDepthCut f
  rw [equityFunctionalLC_eq_of_isConst hn]
  exact Finset.sum_nonneg fun u _ ↦
    mul_nonneg (vertexWeight_pos u).le (hf (Classical.choose u.disc_nonempty))

private theorem equityFunctionalLC_dist_le (f₁ f₂ : LocallyConstant C ℝ) :
    dist (equityFunctionalLC f₁) (equityFunctionalLC f₂) ≤
      dist f₁.toContinuousMap f₂.toContinuousMap := by
  have hle : ∀ g : LocallyConstant C ℝ, (∀ x, g x ≤ dist f₁.toContinuousMap f₂.toContinuousMap) →
      equityFunctionalLC g ≤ dist f₁.toContinuousMap f₂.toContinuousMap := fun g hg ↦ by
    have h1 := equityFunctionalLC_nonneg
      (f := dist f₁.toContinuousMap f₂.toContinuousMap • (1 : LocallyConstant C ℝ) - g)
      fun x ↦ sub_nonneg.mpr (by simpa using hg x)
    change 0 ≤ equityLinearLC _ at h1; rw [map_sub, map_smul] at h1
    change 0 ≤ dist f₁.toContinuousMap f₂.toContinuousMap *
      equityFunctionalLC 1 - equityFunctionalLC g at h1
    rw [equityFunctionalLC_one, mul_one] at h1; linarith
  have hnorm1 : ‖(f₁ - f₂).toContinuousMap‖ = dist f₁.toContinuousMap f₂.toContinuousMap :=
    (dist_eq_norm f₁.toContinuousMap f₂.toContinuousMap).symm
  have hnorm2 : ‖(f₂ - f₁).toContinuousMap‖ = dist f₁.toContinuousMap f₂.toContinuousMap := by
    rw [dist_comm]; exact (dist_eq_norm f₂.toContinuousMap f₁.toContinuousMap).symm
  have hsub1 : equityFunctionalLC (f₁ - f₂) = equityFunctionalLC f₁ - equityFunctionalLC f₂ :=
    map_sub equityLinearLC f₁ f₂
  have hsub2 : equityFunctionalLC (f₂ - f₁) = equityFunctionalLC f₂ - equityFunctionalLC f₁ :=
    map_sub equityLinearLC f₂ f₁
  rw [Real.dist_eq, ← hsub1, abs_le]
  refine ⟨?_, hle (f₁ - f₂) fun x ↦ (Real.le_norm_self _).trans
    (hnorm1 ▸ ContinuousMap.norm_coe_le_norm (f₁ - f₂).toContinuousMap x)⟩
  have hneg := hle (f₂ - f₁) fun x ↦ (Real.le_norm_self _).trans
    (hnorm2 ▸ ContinuousMap.norm_coe_le_norm (f₂ - f₁).toContinuousMap x)
  rw [hsub2] at hneg; linarith

private noncomputable def equityContFn : C(C, ℝ) → ℝ :=
  Dense.extend locallyConstant_denseRange_toContinuousMap
    fun g ↦ equityFunctionalLC (Classical.choose g.property)

private theorem uniformContinuous_equityOnRange :
    UniformContinuous (fun g : Set.range (LocallyConstant.toContinuousMap :
      LocallyConstant C ℝ → C(C, ℝ)) ↦ equityFunctionalLC (Classical.choose g.property)) :=
  Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {g₁ g₂} hdist ↦
    (equityFunctionalLC_dist_le _ _).trans_lt
      (by rwa [Classical.choose_spec g₁.property, Classical.choose_spec g₂.property])⟩

private theorem equityContFn_continuous : Continuous (equityContFn (C := C)) :=
  (Dense.uniformContinuous_extend locallyConstant_denseRange_toContinuousMap
    uniformContinuous_equityOnRange).continuous

private theorem equityContFn_toContinuousMap (f : LocallyConstant C ℝ) :
    equityContFn f.toContinuousMap = equityFunctionalLC f := by
  let g : Set.range (LocallyConstant.toContinuousMap : LocallyConstant C ℝ → C(C, ℝ)) :=
    ⟨f.toContinuousMap, ⟨f, rfl⟩⟩
  have hdist : dist (equityFunctionalLC (Classical.choose g.property)) (equityFunctionalLC f) ≤
      0 := by
    have h1 := equityFunctionalLC_dist_le (Classical.choose g.property) f
    rwa [Classical.choose_spec g.property, dist_self] at h1
  exact (Dense.extend_of_ind locallyConstant_denseRange_toContinuousMap
    uniformContinuous_equityOnRange g).trans (dist_le_zero.mp hdist)

private theorem exists_approx_lc (g : C(C, ℝ)) :
    ∃ f : ℕ → LocallyConstant C ℝ,
      ∀ n : ℕ, dist (f n).toContinuousMap g < 1 / ((n : ℝ) + 1) := by
  choose f hf using fun n : ℕ ↦ Metric.denseRange_iff.mp
    locallyConstant_denseRange_toContinuousMap g (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨f, fun n ↦ by rw [dist_comm]; exact hf n⟩

omit [IsUltrametricDist C] [Nonempty C] [PerfectSpace C] in
private theorem tendsto_approx_lc {g : C(C, ℝ)} {f : ℕ → LocallyConstant C ℝ}
    (hf : ∀ n : ℕ, dist (f n).toContinuousMap g < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n ↦ (f n).toContinuousMap) atTop (𝓝 g) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hf n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem equityContFn_add (g₁ g₂ : C(C, ℝ)) :
    equityContFn (g₁ + g₂) = equityContFn g₁ + equityContFn g₂ := by
  obtain ⟨f₁, hf₁⟩ := exists_approx_lc g₁; obtain ⟨f₂, hf₂⟩ := exists_approx_lc g₂
  have hlim1 : Tendsto (fun n ↦ equityFunctionalLC (f₁ n) + equityFunctionalLC (f₂ n)) atTop
      (𝓝 (equityContFn (g₁ + g₂))) := by
    have h := (equityContFn_continuous.tendsto (g₁ + g₂)).comp
      ((tendsto_approx_lc hf₁).add (tendsto_approx_lc hf₂))
    have heq : (fun n ↦ equityContFn ((f₁ n).toContinuousMap + (f₂ n).toContinuousMap)) =
        fun n ↦ equityFunctionalLC (f₁ n) + equityFunctionalLC (f₂ n) := by
      ext n; change equityContFn (f₁ n + f₂ n).toContinuousMap = _
      rw [equityContFn_toContinuousMap]; exact map_add equityLinearLC (f₁ n) (f₂ n)
    rwa [Function.comp_def, heq] at h
  have hlim2 : Tendsto (fun n ↦ equityFunctionalLC (f₁ n) + equityFunctionalLC (f₂ n)) atTop
      (𝓝 (equityContFn g₁ + equityContFn g₂)) := by
    have h := ((equityContFn_continuous.tendsto g₁).comp (tendsto_approx_lc hf₁)).add
      ((equityContFn_continuous.tendsto g₂).comp (tendsto_approx_lc hf₂))
    simpa [Function.comp_def, equityContFn_toContinuousMap] using h
  exact tendsto_nhds_unique hlim1 hlim2

private theorem equityContFn_smul (c : ℝ) (g : C(C, ℝ)) :
    equityContFn (c • g) = c * equityContFn g := by
  obtain ⟨f, hf⟩ := exists_approx_lc g
  have hlim1 : Tendsto (fun n ↦ c * equityFunctionalLC (f n)) atTop
      (𝓝 (equityContFn (c • g))) := by
    have h := (equityContFn_continuous.tendsto (c • g)).comp
      ((tendsto_approx_lc hf).const_smul c)
    have heq : (fun n ↦ equityContFn (c • (f n).toContinuousMap)) =
        fun n ↦ c * equityFunctionalLC (f n) := by
      ext n; change equityContFn (c • f n).toContinuousMap = _
      rw [equityContFn_toContinuousMap]; exact map_smul equityLinearLC c (f n)
    rwa [Function.comp_def, heq] at h
  have hlim2 : Tendsto (fun n ↦ c * equityFunctionalLC (f n)) atTop (𝓝 (c * equityContFn g)) := by
    have h := ((equityContFn_continuous.tendsto g).comp (tendsto_approx_lc hf)).const_mul c
    simpa [Function.comp_def, equityContFn_toContinuousMap] using h
  exact tendsto_nhds_unique hlim1 hlim2

private theorem equityContFn_nonneg {g : C(C, ℝ)} (hg : ∀ x, 0 ≤ g x) : 0 ≤ equityContFn g := by
  obtain ⟨f, hf⟩ := exists_approx_lc g
  have hpos : ∀ n : ℕ, 0 ≤ equityFunctionalLC (f n) + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h1 := equityFunctionalLC_nonneg
      (f := f n + (1 / ((n : ℝ) + 1)) • (1 : LocallyConstant C ℝ)) fun x ↦ by
        have hd : |f n x - g x| ≤ 1 / ((n : ℝ) + 1) := by
          rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist x).trans (hf n).le
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
        linarith [(abs_le.mp hd).1, hg x]
    change 0 ≤ equityLinearLC _ at h1; rw [map_add, map_smul] at h1
    change 0 ≤ equityFunctionalLC (f n) + (1 / ((n : ℝ) + 1)) * equityFunctionalLC 1 at h1
    rwa [equityFunctionalLC_one, mul_one] at h1
  have hlim : Tendsto (fun n : ℕ ↦ equityFunctionalLC (f n) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (equityContFn g)) := by
    have h := ((equityContFn_continuous.tendsto g).comp (tendsto_approx_lc hf)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def, equityContFn_toContinuousMap] using h
  exact ge_of_tendsto' hlim hpos

private noncomputable def equityPositiveLinearMap : C_c(C, ℝ) →ₚ[ℝ] ℝ where
  toFun g := equityContFn g.toContinuousMap
  map_add' _ _ := equityContFn_add _ _
  map_smul' c _ := equityContFn_smul c _
  monotone' g₁ g₂ hle := by
    have hdiff : equityContFn g₂.toContinuousMap - equityContFn g₁.toContinuousMap =
        equityContFn (g₂.toContinuousMap - g₁.toContinuousMap) := by
      rw [sub_eq_add_neg, sub_eq_add_neg (a := g₂.toContinuousMap), equityContFn_add,
        show -g₁.toContinuousMap = (-1 : ℝ) • g₁.toContinuousMap by ext; simp, equityContFn_smul]
      ring
    linarith [equityContFn_nonneg (g := g₂.toContinuousMap - g₁.toContinuousMap)
      fun x ↦ sub_nonneg.mpr (hle x)]

end ExistsEquity

namespace MeasureTheory

/-- Existence of an equity Borel probability measure on any regular ultrametric Cantor set `C`. -/
theorem exists_isEquityMeasure (C : Type*) [MetricSpace C] [IsUltrametricDist C]
    [Nonempty C] [CompactSpace C] [PerfectSpace C] [MeasurableSpace C] [BorelSpace C] :
    ∃ μ : Measure C, IsEquityMeasure μ := by
  let μ := RealRMK.rieszMeasure (equityPositiveLinearMap (C := C))
  have hlc (f : LocallyConstant C ℝ) : ∫ x, f x ∂μ = equityFunctionalLC f :=
    (RealRMK.integral_rieszMeasure (equityPositiveLinearMap (C := C))
      ⟨f.toContinuousMap, HasCompactSupport.of_compactSpace _⟩).trans
      (equityContFn_toContinuousMap f)
  have huniv_one : μ.real Set.univ = 1 := by
    have h1 := hlc 1
    rw [show (∫ x, (1 : LocallyConstant C ℝ) x ∂μ) = μ.real Set.univ by
      change (∫ _ : C, (1 : ℝ) ∂μ) = μ.real Set.univ; rw [integral_const]; simp [Measure.real]]
      at h1
    exact h1.trans equityFunctionalLC_one
  refine ⟨μ,
    { toIsProbabilityMeasure := ⟨by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def, huniv_one,
          ENNReal.ofReal_one]⟩
      measure_disc_pos := fun v ↦ by
        have hv := hlc (LocallyConstant.charFn ℝ v.isClopen_disc)
        simp only [LocallyConstant.coe_charFn,
          integral_indicator_one v.isClopen_disc.isOpen.measurableSet] at hv
        rw [hv, equityFunctionalLC_charFn]; exact vertexWeight_pos v
      measure_child := fun v u hu ↦ by
        have hv := hlc (LocallyConstant.charFn ℝ v.isClopen_disc)
        have hu' := hlc (LocallyConstant.charFn ℝ u.isClopen_disc)
        simp only [LocallyConstant.coe_charFn,
          integral_indicator_one v.isClopen_disc.isOpen.measurableSet,
          integral_indicator_one u.isClopen_disc.isOpen.measurableSet] at hv hu'
        rw [hv, hu', equityFunctionalLC_charFn, equityFunctionalLC_charFn]
        exact vertexWeight_child hu }⟩
end MeasureTheory

/-! ### Khrennikov--Kozyrev ultrametric wavelets -/
namespace MichonVertex

/-- An enumeration `Fin w.branching ≃ {u : MichonVertex C // u ∈ w.children}` of the immediate
children of `w`. -/
noncomputable def childEnum {C : Type*} [MetricSpace C] [IsUltrametricDist C]
    [CompactSpace C] [PerfectSpace C] (w : MichonVertex C) :
    Fin w.branching ≃ {u : MichonVertex C // u ∈ w.children} :=
  (Finset.equivFinOfCardEq w.branching_def.symm).symm
end MichonVertex

section WaveletDef

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]
  [CompactSpace C] [PerfectSpace C] [MeasurableSpace C]

/-- The Khrennikov--Kozyrev ultrametric wavelet `ψ_{w, j} : C → ℂ` associated with a Michon
vertex `w` and frequency index `j : Fin (w.branching - 1)`. -/
@[expose] noncomputable def michonWavelet (μ : Measure C) (w : MichonVertex C)
    (j : Fin (w.branching - 1)) (x : C) : ℂ :=
  ((μ.real w.disc)⁻¹.sqrt : ℂ) * ∑ k : Fin w.branching,
    Complex.exp (2 * Real.pi * Complex.I * ((j.val + 1 : ℕ) : ℂ) * (k.val : ℂ) /
      (w.branching : ℂ)) * (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x

/-- Explicit equational unfolding of `michonWavelet`. -/
theorem michonWavelet_def (μ : Measure C) (w : MichonVertex C)
    (j : Fin (w.branching - 1)) (x : C) :
    michonWavelet μ w j x =
      ((μ.real w.disc)⁻¹.sqrt : ℂ) * ∑ k : Fin w.branching,
        Complex.exp (2 * Real.pi * Complex.I * ((j.val + 1 : ℕ) : ℂ) * (k.val : ℂ) /
          (w.branching : ℂ)) * (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x := rfl

private noncomputable def fourierPhase (m k p : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (p : ℂ))

omit [MeasurableSpace C] in
private theorem sum_child_indicator_eq (w : MichonVertex C) {k : Fin w.branching} {x : C}
    (hx : x ∈ (w.childEnum k).val.disc) (g : Fin w.branching → ℂ) :
    ∑ k' : Fin w.branching, g k' * (w.childEnum k').val.disc.indicator (fun _ ↦ (1 : ℂ)) x =
        g k := by
  rw [← Finset.add_sum_erase Finset.univ
    (fun k' : Fin w.branching ↦ g k' * (w.childEnum k').val.disc.indicator (fun _ ↦ (1 : ℂ)) x)
    (Finset.mem_univ k)]
  have hrest : ∑ k' ∈ Finset.univ.erase k,
      g k' * (w.childEnum k').val.disc.indicator (fun _ ↦ (1 : ℂ)) x = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by
      have hne : (w.childEnum k').val ≠ (w.childEnum k).val :=
        fun heq ↦ (Finset.ne_of_mem_erase hk') (w.childEnum.injective (Subtype.ext heq))
      have hnot : x ∉ (w.childEnum k').val.disc := Set.disjoint_right.mp
        (w.pairwiseDisjoint_children_disc (Finset.mem_coe.mpr (w.childEnum k').property)
          (Finset.mem_coe.mpr (w.childEnum k).property) hne) hx
      simp [hnot]
  rw [hrest, add_zero, Set.indicator_of_mem hx, mul_one]

omit [MeasurableSpace C] in
private theorem sum_child_indicator_eq_zero_of_notMem (w : MichonVertex C) {x : C}
    (hx : x ∉ w.disc) (g : Fin w.branching → ℂ) :
    ∑ k : Fin w.branching, g k * (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    have hnot : x ∉ (w.childEnum k).val.disc :=
      fun hxk ↦ hx ((MichonVertex.mem_children_iff.mp (w.childEnum k).property).1.le hxk)
    simp [hnot]

/-- The Khrennikov--Kozyrev wavelet `michonWavelet μ w j` vanishes outside `w.disc`. -/
@[simp]
theorem michonWavelet_eq_zero_of_notMem (μ : Measure C) (w : MichonVertex C)
    (j : Fin (w.branching - 1)) {x : C} (hx : x ∉ w.disc) : michonWavelet μ w j x = 0 := by
  rw [michonWavelet_def, sum_child_indicator_eq_zero_of_notMem w hx, mul_zero]

private theorem michonWavelet_eq_of_mem_child (μ : Measure C) (w : MichonVertex C)
    (j : Fin (w.branching - 1)) {k : Fin w.branching} {x : C} (hx : x ∈ (w.childEnum k).val.disc) :
    michonWavelet μ w j x =
      ((μ.real w.disc)⁻¹.sqrt : ℂ) * fourierPhase (j.val + 1 : ℕ) k.val w.branching := by
  rw [michonWavelet_def, sum_child_indicator_eq w hx]; rfl

/-- The Khrennikov--Kozyrev wavelet bundled as a locally constant function `LocallyConstant C ℂ`. -/
noncomputable def michonWaveletLC (μ : Measure C) (w : MichonVertex C)
    (j : Fin (w.branching - 1)) : LocallyConstant C ℂ :=
  ((μ.real w.disc)⁻¹.sqrt : ℂ) • ∑ k : Fin w.branching,
    Complex.exp (2 * Real.pi * Complex.I * ((j.val + 1 : ℕ) : ℂ) * (k.val : ℂ) /
      (w.branching : ℂ)) • LocallyConstant.charFn ℂ (w.childEnum k).val.isClopen_disc

/-- Pointwise evaluation of `michonWaveletLC` coincides with `michonWavelet`. -/
@[simp]
theorem coe_michonWaveletLC (μ : Measure C) (w : MichonVertex C) (j : Fin (w.branching - 1)) :
    ⇑(michonWaveletLC μ w j) = michonWavelet μ w j := by
  ext x; simp only [michonWaveletLC, michonWavelet_def, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, coe_finset_sum_lc, LocallyConstant.coe_charFn]; rfl

/-- The Khrennikov--Kozyrev wavelet as an element of `Lp ℂ 2 μ`. -/
noncomputable def michonWaveletLp [BorelSpace C] (μ : Measure C) [IsFiniteMeasure μ]
    (w : MichonVertex C) (j : Fin (w.branching - 1)) : Lp ℂ 2 μ :=
  (michonWaveletLC μ w j).toContinuousMap.toLp 2 μ ℂ

/-- Almost-everywhere representative of `michonWaveletLp` is `michonWavelet`. -/
@[simp] theorem coeFn_michonWaveletLp [BorelSpace C] (μ : Measure C) [IsFiniteMeasure μ]
    (w : MichonVertex C) (j : Fin (w.branching - 1)) :
    (michonWaveletLp μ w j : C → ℂ) =ᵐ[μ] michonWavelet μ w j := by
  filter_upwards [(michonWaveletLC μ w j).toContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)]
    with x hx using hx.trans (by simp)

private theorem fourierPhase_eq_pow (m : ℤ) (k : ℕ) (p : ℤ) :
    fourierPhase m k p = (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ k := by
  dsimp [fourierPhase]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
private theorem sum_fourierPhase_eq_zero {p : ℕ} (hp : 2 ≤ p) {m : ℤ}
    (hm_ne : m ≠ 0) (hm_low : -(p : ℤ) < m) (hm_high : m < (p : ℤ)) :
    ∑ k : Fin p, fourierPhase m k.val p = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hζp : ζ ^ p = 1 := by
    rw [← Complex.exp_natCast_mul, show (p : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hp_ne]]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hζ_ne : ζ ≠ 1 := by
    intro heq; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
    have hmul : (m : ℂ) = (n : ℂ) * (p : ℂ) := mul_left_cancel₀ h2pi_ne <| by
      have h1 : 2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ) * (p : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := by rw [hn]
      field_simp [hp_ne] at h1; linear_combination (2 * Real.pi * Complex.I) * h1
    have hint : m = n * (p : ℤ) := by exact_mod_cast hmul
    have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have := Int.mul_le_mul_of_nonneg_right (a := n) (b := -1) (by omega) hp_pos.le; omega
    · rw [zero_mul] at hint; exact hm_ne hint
    · have := Int.mul_le_mul_of_nonneg_right (a := 1) (b := n) (by omega) hp_pos.le; omega
  calc ∑ k : Fin p, fourierPhase m k.val p
      = ∑ k ∈ Finset.range p, ζ ^ k := by
        simp_rw [fourierPhase_eq_pow]; exact Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) p
    _ = (ζ ^ p - 1) / (ζ - 1) := geom_sum_eq hζ_ne p
    _ = 0 := by rw [hζp, sub_self, zero_div]
private theorem integral_sum_child_fourierPhase [Nonempty C] [OpensMeasurableSpace C]
    (μ : Measure C) [IsEquityMeasure μ] (w : MichonVertex C) (m : ℤ) :
    (∫ x, ∑ k : Fin w.branching, fourierPhase m k.val w.branching *
      (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x ∂μ) =
    (∑ k : Fin w.branching, fourierPhase m k.val w.branching) *
      (((w.branching : ℝ)⁻¹ * μ.real w.disc : ℝ) : ℂ) := by
  have hchild (k : Fin w.branching) :
      (∫ x, fourierPhase m k.val w.branching *
        (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x ∂μ) =
      fourierPhase m k.val w.branching * (((w.branching : ℝ)⁻¹ * μ.real w.disc : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_indicator_const _
      (w.childEnum k).val.isClopen_disc.isOpen.measurableSet,
      IsEquityMeasure.measure_child w (w.childEnum k).property, Complex.real_smul, mul_one,
      mul_comm]
  rw [integral_finsetSum]
  · simp_rw [hchild, ← Finset.sum_mul]
  · exact fun k _ ↦ ((integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator
      (w.childEnum k).val.isClopen_disc.isOpen.measurableSet).const_mul _
/-- Every Khrennikov--Kozyrev wavelet has zero integral with respect to an equity measure `μ`. -/
theorem integral_michonWavelet [Nonempty C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (w : MichonVertex C) (j : Fin (w.branching - 1)) :
    ∫ x, michonWavelet μ w j x ∂μ = 0 := by
  have heq : michonWavelet μ w j = fun x ↦ ((μ.real w.disc)⁻¹.sqrt : ℂ) *
      ∑ k : Fin w.branching, fourierPhase (j.val + 1 : ℕ) k.val w.branching *
        (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x := rfl
  have h2 := w.two_le_branching
  rw [heq, integral_const_mul, integral_sum_child_fourierPhase,
    sum_fourierPhase_eq_zero h2 (by omega) (by omega) (by omega), zero_mul, mul_zero]
private theorem setIntegral_disc_michonWavelet [Nonempty C] [OpensMeasurableSpace C]
    (μ : Measure C) [IsEquityMeasure μ] (w : MichonVertex C) (j : Fin (w.branching - 1)) :
    ∫ y in w.disc, michonWavelet μ w j y ∂μ = 0 := by
  have hint := integral_add_compl w.isClopen_disc.isOpen.measurableSet
    ((michonWaveletLC μ w j).continuous.integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _))
  simp only [coe_michonWaveletLC] at hint
  have hcompl : ∫ y in w.discᶜ, michonWavelet μ w j y ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hyw ↦ by
      rw [michonWavelet_eq_zero_of_notMem μ w j hyw]
  rw [hcompl, add_zero] at hint; exact hint.trans (integral_michonWavelet μ w j)
end WaveletDef

/-! ### Orthonormality and completeness in `L²(C, μ)` -/

section HilbertBasis
variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]
  [CompactSpace C] [PerfectSpace C] [MeasurableSpace C]
/-- The Khrennikov--Kozyrev orthonormal wavelet system in `Lp ℂ 2 μ`, indexed by `none` (the
constant function `1`) together with `some ⟨w, j⟩` for `w : MichonVertex C` and
`j : Fin (w.branching - 1)`. -/
@[expose] noncomputable def michonWaveletSystem [BorelSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] :
    Option (Σ w : MichonVertex C, Fin (w.branching - 1)) → Lp ℂ 2 μ
  | none => Lp.const 2 μ (1 : ℂ)
  | some ⟨w, j⟩ => michonWaveletLp μ w j
/-- Evaluation of `michonWaveletSystem` at `none`. -/
@[simp] theorem michonWaveletSystem_none [BorelSpace C] (μ : Measure C) [IsFiniteMeasure μ] :
    michonWaveletSystem μ none = Lp.const 2 μ (1 : ℂ) := rfl
/-- Evaluation of `michonWaveletSystem` at `some ⟨w, j⟩`. -/
@[simp] theorem michonWaveletSystem_some [BorelSpace C] (μ : Measure C) [IsFiniteMeasure μ]
    (w : MichonVertex C) (j : Fin (w.branching - 1)) :
    michonWaveletSystem μ (some ⟨w, j⟩) = michonWaveletLp μ w j := rfl
private theorem conj_fourierPhase (n k p : ℤ) :
    (starRingEnd ℂ) (fourierPhase n k p) = fourierPhase (-n) k p := by
  dsimp [fourierPhase]; rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
private theorem fourierPhase_add_left (m₁ m₂ k p : ℤ) :
    fourierPhase m₁ k p * fourierPhase m₂ k p = fourierPhase (m₁ + m₂) k p := by
  dsimp [fourierPhase]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem inner_michonWaveletLp_same_vertex [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (w : MichonVertex C) (j j' : Fin (w.branching - 1)) :
    ⟪michonWaveletLp μ w j, michonWaveletLp μ w j'⟫_ℂ = if j = j' then 1 else 0 := by
  rw [L2.inner_def]; let m : ℤ := (j'.val : ℤ) - (j.val : ℤ)
  have hae : (fun x ↦ ⟪(michonWaveletLp μ w j : C → ℂ) x, (michonWaveletLp μ w j' : C → ℂ) x⟫_ℂ)
      =ᵐ[μ] fun x ↦ ((μ.real w.disc)⁻¹ : ℂ) * ∑ k : Fin w.branching,
        fourierPhase m k.val w.branching *
          (w.childEnum k).val.disc.indicator (fun _ ↦ (1 : ℂ)) x := by
    filter_upwards [coeFn_michonWaveletLp μ w j, coeFn_michonWaveletLp μ w j'] with x hxj hxj'
    rw [hxj, hxj', RCLike.inner_apply]
    by_cases hxw : x ∈ w.disc
    · obtain ⟨u, hu, hxu'⟩ := Set.mem_iUnion₂.mp (by rw [w.biUnion_children_disc]; exact hxw)
      let k := w.childEnum.symm ⟨u, hu⟩
      have hxk : x ∈ (w.childEnum k).val.disc := by simpa [k] using hxu'
      have hsq : (((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ) * (((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ) =
          ((μ.real w.disc)⁻¹ : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (inv_nonneg.mpr measureReal_nonneg)
      rw [michonWavelet_eq_of_mem_child μ w j hxk, michonWavelet_eq_of_mem_child μ w j' hxk,
        sum_child_indicator_eq w hxk, map_mul (starRingEnd ℂ), Complex.conj_ofReal,
        conj_fourierPhase, mul_mul_mul_comm, hsq, fourierPhase_add_left]
      congr 2; dsimp [m]; ring
    · simp [hxw, sum_child_indicator_eq_zero_of_notMem w hxw]
  rw [integral_congr_ae hae, integral_const_mul, integral_sum_child_fourierPhase]
  by_cases hj : j = j'
  · subst hj; have hm0 : m = 0 := sub_self _
    have hbr_ne : (w.branching : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := w.two_le_branching; omega)
    have hdisc_ne : (μ.real w.disc : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (IsEquityMeasure.measure_disc_pos w).ne'
    simp only [hm0, fourierPhase, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast; field_simp [hbr_ne, hdisc_ne]
  · simp only [hj, ↓reduceIte]
    have hm_ne : m ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (Ne.symm hj)))
    have h2 := w.two_le_branching; have hj1 := j.isLt; have hj2 := j'.isLt
    rw [sum_fourierPhase_eq_zero h2 hm_ne (by omega) (by omega), zero_mul, mul_zero]

private theorem inner_michonWaveletLp_lt_vertex [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] {w w' : MichonVertex C} (hlt : w' < w)
    (j : Fin (w.branching - 1)) (j' : Fin (w'.branching - 1)) :
    ⟪michonWaveletLp μ w j, michonWaveletLp μ w' j'⟫_ℂ = 0 := by
  obtain ⟨x₀, hx₀'⟩ := w'.disc_nonempty; have hx₀ : x₀ ∈ w.disc := hlt.le hx₀'
  let u := w.childContaining x₀ hx₀; have hu : u ∈ w.children := w.childContaining_mem_children hx₀
  have hw'_le_u : w' ≤ u := by
    rcases MichonVertex.le_or_le_of_nonempty_inter
        ⟨x₀, hx₀', w.mem_childContaining_disc hx₀⟩ with h1 | h2
    · exact h1
    · rcases eq_or_lt_of_le h2 with rfl | hlt2
      · exact le_rfl
      · exact absurd ((MichonVertex.mem_children_iff.mp hu).2 w' hlt2) hlt.not_ge
  let k := w.childEnum.symm ⟨u, hu⟩
  let c : ℂ := ((μ.real w.disc)⁻¹.sqrt : ℂ) * fourierPhase (j.val + 1 : ℕ) k.val w.branching
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪(michonWaveletLp μ w j : C → ℂ) x, (michonWaveletLp μ w' j' : C → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ star c * michonWavelet μ w' j' x := by
    filter_upwards [coeFn_michonWaveletLp μ w j, coeFn_michonWaveletLp μ w' j'] with x hxj hxj'
    rw [hxj, hxj', RCLike.inner_apply, mul_comm, Complex.star_def]
    by_cases hxw' : x ∈ w'.disc
    · have hk_eq : (w.childEnum k).val = u :=
        congrArg Subtype.val (w.childEnum.apply_symm_apply ⟨u, hu⟩)
      rw [michonWavelet_eq_of_mem_child μ w j (hk_eq.symm ▸ hw'_le_u hxw')]
    · simp [hxw']
  rw [integral_congr_ae hae, integral_const_mul, integral_michonWavelet, mul_zero]

/-- The Khrennikov--Kozyrev wavelet system `{1_C} ∪ {ψ_{w, j}}` is orthonormal in `Lp ℂ 2 μ`. -/
theorem orthonormal_michonWavelet [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] : Orthonormal ℂ (michonWaveletSystem μ) := by
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases a with _ | ⟨w, j⟩
    · simp only [michonWaveletSystem_none]
      have h1 : ⟪Lp.const 2 μ (1 : ℂ), Lp.const 2 μ (1 : ℂ)⟫_ℂ = 1 := by
        rw [L2.inner_def]; have hae : (fun x ↦ ⟪(Lp.const 2 μ (1 : ℂ) : C → ℂ) x,
            (Lp.const 2 μ (1 : ℂ) : C → ℂ) x⟫_ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
          filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with x _; simp
        rw [integral_congr_ae hae]; simp [Measure.real]
      have hsq : ‖Lp.const 2 μ (1 : ℂ)‖ ^ 2 = 1 := by rw [← @inner_self_eq_norm_sq ℂ, h1]; simp
      nlinarith [norm_nonneg (Lp.const 2 μ (1 : ℂ))]
    · simp only [michonWaveletSystem_some]
      have hsq : ‖michonWaveletLp μ w j‖ ^ 2 = 1 := by
        rw [← @inner_self_eq_norm_sq ℂ, inner_michonWaveletLp_same_vertex μ w j j]; simp
      nlinarith [norm_nonneg (michonWaveletLp μ w j)]
  · rcases a with _ | ⟨w, j⟩ <;> rcases b with _ | ⟨w', j'⟩
    · exact absurd rfl hab
    · simp only [michonWaveletSystem_none, michonWaveletSystem_some]; rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(Lp.const 2 μ (1 : ℂ) : C → ℂ) x, (michonWaveletLp μ w' j' : C → ℂ) x⟫_ℂ)
          =ᵐ[μ] fun x ↦ michonWavelet μ w' j' x := by
        filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ),
          coeFn_michonWaveletLp μ w' j'] with x _ h2; simp [h2]
      rw [integral_congr_ae hae, integral_michonWavelet]
    · simp only [michonWaveletSystem_some, michonWaveletSystem_none]; rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(michonWaveletLp μ w j : C → ℂ) x, (Lp.const 2 μ (1 : ℂ) : C → ℂ) x⟫_ℂ)
          =ᵐ[μ] fun x ↦ (starRingEnd ℂ) (michonWavelet μ w j x) := by
        filter_upwards [coeFn_michonWaveletLp μ w j,
          Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with x h1 _; simp [h1]
      rw [integral_congr_ae hae, integral_conj, integral_michonWavelet, map_zero]
    · simp only [michonWaveletSystem_some]
      by_cases hw : w = w'
      · subst hw; rw [inner_michonWaveletLp_same_vertex, ite_eq_right (fun heq ↦ hab (by rw [heq]))]
      · rcases MichonVertex.le_or_le_or_disjoint w w' with h12 | h21 | hdisj
        · rw [← inner_conj_symm,
            inner_michonWaveletLp_lt_vertex μ (lt_of_le_of_ne h12 hw) j' j, map_zero]
        · exact inner_michonWaveletLp_lt_vertex μ (lt_of_le_of_ne h21 (Ne.symm hw)) j j'
        · rw [L2.inner_def]
          have hae : (fun x ↦ ⟪(michonWaveletLp μ w j : C → ℂ) x,
              (michonWaveletLp μ w' j' : C → ℂ) x⟫_ℂ) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
            filter_upwards [coeFn_michonWaveletLp μ w j,
              coeFn_michonWaveletLp μ w' j'] with x h1 h2
            rw [h1, h2, RCLike.inner_apply]; by_cases hxw : x ∈ w.disc
            · simp [Set.disjoint_left.mp hdisj hxw]
            · simp [hxw]
          rw [integral_congr_ae hae, integral_zero]

/-- Locally constant complex-valued functions have dense range in `Lp ℂ 2 μ`. -/
theorem locallyConstant_denseRange_toLp [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] :
    DenseRange (fun f : LocallyConstant C ℂ ↦ f.toContinuousMap.toLp 2 μ ℂ) :=
  (ContinuousMap.toLp_denseRange (E := ℂ) (μ := μ) (p := 2) ℂ (by norm_num)).comp
    locallyConstant_denseRange_toContinuousMap (ContinuousMap.toLp 2 μ ℂ).continuous

private noncomputable def toLpLC [BorelSpace C] (μ : Measure C) [IsFiniteMeasure μ] :
    LocallyConstant C ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := f.toContinuousMap.toLp 2 μ ℂ
  map_add' f g := (ContinuousMap.toLp 2 μ ℂ).map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := (ContinuousMap.toLp 2 μ ℂ).map_smul c f.toContinuousMap

private theorem toLpLC_charFn_root [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] :
    toLpLC μ (LocallyConstant.charFn ℂ (MichonVertex.root C).isClopen_disc) =
      Lp.const 2 μ (1 : ℂ) := by
  rw [Lp.ext_iff]
  filter_upwards [(LocallyConstant.charFn ℂ
      (MichonVertex.root C).isClopen_disc).toContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ),
    Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with x h1 h2
  change ((LocallyConstant.charFn ℂ (MichonVertex.root C).isClopen_disc).toContinuousMap.toLp
    2 μ ℂ : C → ℂ) x = _
  rw [h1, h2]; simp [LocallyConstant.coe_charFn]

private theorem charFn_child_mem_span [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (w : MichonVertex C)
    (hw_mem : toLpLC μ (LocallyConstant.charFn ℂ w.isClopen_disc) ∈
      Submodule.span ℂ (Set.range (michonWaveletSystem μ)))
    (k₀ : Fin w.branching) :
    toLpLC μ (LocallyConstant.charFn ℂ (w.childEnum k₀).val.isClopen_disc) ∈
      Submodule.span ℂ (Set.range (michonWaveletSystem μ)) := by
  let S := Submodule.span ℂ (Set.range (michonWaveletSystem μ))
  let lhs : LocallyConstant C ℂ :=
    (w.branching : ℂ)⁻¹ • LocallyConstant.charFn ℂ w.isClopen_disc +
      (((μ.real w.disc).sqrt : ℂ) / (w.branching : ℂ)) •
        ∑ j : Fin (w.branching - 1),
          fourierPhase (-(j.val + 1 : ℕ)) k₀.val w.branching • michonWaveletLC μ w j
  have hlhs_eq : lhs = LocallyConstant.charFn ℂ (w.childEnum k₀).val.isClopen_disc := by
    ext x; simp only [lhs, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, coe_finset_sum_lc, LocallyConstant.coe_charFn]
    by_cases hxw : x ∈ w.disc
    · obtain ⟨u, hu, hxu'⟩ := Set.mem_iUnion₂.mp (by rw [w.biUnion_children_disc]; exact hxw)
      let k := w.childEnum.symm ⟨u, hu⟩
      have hxk : x ∈ (w.childEnum k).val.disc := by simpa [k] using hxu'
      have hsqrt_mul : (((μ.real w.disc).sqrt : ℝ) : ℂ) *
          (((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ) = 1 := by
        have hpos := IsEquityMeasure.measure_disc_pos (μ := μ) w
        exact_mod_cast (by rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one] :
          (μ.real w.disc).sqrt * (μ.real w.disc)⁻¹.sqrt = 1)
      let m : ℤ := (k.val : ℤ) - (k₀.val : ℤ)
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (w.branching : ℂ))
      have hterm_j : ∀ j : Fin (w.branching - 1),
          fourierPhase (-(j.val + 1 : ℕ)) k₀.val w.branching * michonWaveletLC μ w j x =
          (((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ) * ζ ^ (j.val + 1) := fun j ↦ by
        rw [coe_michonWaveletLC, michonWavelet_eq_of_mem_child μ w j hxk, mul_left_comm]
        congr 1; dsimp [fourierPhase, ζ, m]
        rw [← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      simp_rw [hterm_j, ← Finset.mul_sum]
      have hbr_ne : (w.branching : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := w.two_le_branching; omega)
      have hrange : ζ ^ 0 + ∑ j : Fin (w.branching - 1), ζ ^ (j.val + 1) =
          ∑ r ∈ Finset.range w.branching, ζ ^ r := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ (j + 1)) (w.branching - 1), add_comm (ζ ^ 0),
          ← Finset.sum_range_succ' (fun r ↦ ζ ^ r) (w.branching - 1),
          Nat.sub_add_cancel (by have := w.two_le_branching; omega)]
      have hcomb : (w.branching : ℂ)⁻¹ * w.disc.indicator (1 : C → ℂ) x +
          (((μ.real w.disc).sqrt : ℝ) : ℂ) / (w.branching : ℂ) *
            ((((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ) * ∑ j : Fin (w.branching - 1), ζ ^ (j.val + 1)) =
          (w.branching : ℂ)⁻¹ * ∑ r ∈ Finset.range w.branching, ζ ^ r := by
        have h1 : w.disc.indicator (1 : C → ℂ) x = ζ ^ 0 := by
          rw [Set.indicator_of_mem hxw, pow_zero]; rfl
        calc (w.branching : ℂ)⁻¹ * w.disc.indicator (1 : C → ℂ) x +
              (((μ.real w.disc).sqrt : ℝ) : ℂ) / (w.branching : ℂ) *
                ((((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ) * ∑ j : Fin (w.branching - 1), ζ ^ (j.val + 1))
            = (w.branching : ℂ)⁻¹ * (ζ ^ 0 +
                ((((μ.real w.disc).sqrt : ℝ) : ℂ) * (((μ.real w.disc)⁻¹.sqrt : ℝ) : ℂ)) *
                  ∑ j : Fin (w.branching - 1), ζ ^ (j.val + 1)) := by rw [h1]; ring
          _ = (w.branching : ℂ)⁻¹ * ∑ r ∈ Finset.range w.branching, ζ ^ r := by
              rw [hsqrt_mul, one_mul, hrange]
      rw [hcomb]; by_cases hk : k = k₀
      · subst hk; have hζ1 : ζ = 1 := by simp [ζ, m]
        simp [hxk, hζ1, inv_mul_cancel₀ hbr_ne]
      · have hnotk₀ : x ∉ (w.childEnum k₀).val.disc := Set.disjoint_left.mp
          (w.pairwiseDisjoint_children_disc (Finset.mem_coe.mpr (w.childEnum k).property)
            (Finset.mem_coe.mpr (w.childEnum k₀).property)
            fun heq ↦ hk (w.childEnum.injective (Subtype.ext heq))) hxk
        have hm_ne : m ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hk))
        have h2 := w.two_le_branching; have hk1 := k.isLt; have hk2 := k₀.isLt
        have hsum_zero : ∑ r ∈ Finset.range w.branching, ζ ^ r = 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦ ζ ^ r) w.branching]
          exact (Finset.sum_congr rfl fun r _ ↦
            (fourierPhase_eq_pow m r.val w.branching).symm).trans
            (sum_fourierPhase_eq_zero h2 hm_ne (by omega) (by omega))
        simp [hnotk₀, hsum_zero]
    · have hnotk₀ : x ∉ (w.childEnum k₀).val.disc :=
        fun hxk ↦ hxw ((MichonVertex.mem_children_iff.mp (w.childEnum k₀).property).1.le hxk)
      simp [hxw, hnotk₀]
  rw [← hlhs_eq]; simp only [lhs, map_add, map_smul, map_sum]
  exact S.add_mem (S.smul_mem _ hw_mem) (S.smul_mem _ (S.sum_mem fun j _ ↦
    S.smul_mem _ (Submodule.subset_span ⟨some ⟨w, j⟩, rfl⟩)))

private theorem depthCut_charFn_mem_span [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (n : ℕ) :
    ∀ u ∈ MichonVertex.depthCut C n, toLpLC μ (LocallyConstant.charFn ℂ u.isClopen_disc) ∈
      Submodule.span ℂ (Set.range (michonWaveletSystem μ)) := by
  classical
  induction n with
  | zero =>
    intro u hu; rw [MichonVertex.depthCut, Finset.mem_singleton] at hu
    rw [hu, toLpLC_charFn_root]; exact Submodule.subset_span ⟨none, rfl⟩
  | succ n ih =>
    intro u hu; obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
    let k₀ := w.childEnum.symm ⟨u, huw⟩
    have hk₀_eq : (w.childEnum k₀).val = u :=
      congrArg Subtype.val (w.childEnum.apply_symm_apply ⟨u, huw⟩)
    simpa [hk₀_eq] using charFn_child_mem_span μ w (ih w hw) k₀

private theorem locallyConstant_toLp_mem_span [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (f : LocallyConstant C ℂ) :
    f.toContinuousMap.toLp 2 μ ℂ ∈ Submodule.span ℂ (Set.range (michonWaveletSystem μ)) := by
  classical
  obtain ⟨n, hn⟩ := MichonVertex.exists_isConstOnDepthCut f
  have hA := MichonVertex.isFiniteCut_depthCut (C := C) n
  have hfeq : f = ∑ u ∈ MichonVertex.depthCut C n,
      f (Classical.choose u.disc_nonempty) • LocallyConstant.charFn ℂ u.isClopen_disc := by
    ext x; simp only [coe_finset_sum_lc, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      LocallyConstant.coe_charFn]
    obtain ⟨u₀, hu₀A, hxu₀⟩ := Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : x ∈ _)
    rw [← Finset.add_sum_erase _ _ hu₀A]
    have hrest : ∑ u ∈ (MichonVertex.depthCut C n).erase u₀,
        f (Classical.choose u.disc_nonempty) * u.disc.indicator (1 : C → ℂ) x = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        simp [Set.disjoint_right.mp (hA.1 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hu))
          (Finset.mem_coe.mpr hu₀A) (Finset.ne_of_mem_erase hu)) hxu₀]
    simp [hxu₀, hrest, hn u₀ hu₀A _ (Classical.choose_spec u₀.disc_nonempty) x hxu₀]
  change toLpLC μ f ∈ Submodule.span ℂ (Set.range (michonWaveletSystem μ))
  rw [hfeq, map_sum]; exact Submodule.sum_mem _ fun u huA ↦ by
    rw [map_smul]; exact Submodule.smul_mem _ _ (depthCut_charFn_mem_span μ n u huA)

/-- The Khrennikov--Kozyrev wavelet system forms a complete orthonormal Hilbert basis of
`Lp ℂ 2 μ`. -/
noncomputable def michonWaveletHilbertBasis [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] :
    HilbertBasis (Option (Σ w : MichonVertex C, Fin (w.branching - 1))) ℂ (Lp ℂ 2 μ) := by
  refine HilbertBasis.mk (orthonormal_michonWavelet μ) ?_
  rw [top_le_iff, ← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, Submodule.top_coe]
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← (locallyConstant_denseRange_toLp μ).closure_eq]
  exact closure_mono fun _ ⟨f, hf⟩ ↦ hf ▸ locallyConstant_toLp_mem_span μ f

/-- Coercion of `michonWaveletHilbertBasis` to a family of vectors equals `michonWaveletSystem`. -/
@[simp] theorem coe_michonWaveletHilbertBasis [Nonempty C] [BorelSpace C] (μ : Measure C)
    [IsEquityMeasure μ] : ⇑(michonWaveletHilbertBasis μ) = michonWaveletSystem μ :=
  HilbertBasis.coe_mk _ _

end HilbertBasis

/-! ### Diagonalization of join-dependent integral operators -/

section JoinOperator

variable {C : Type*} [MetricSpace C] [IsUltrametricDist C]

private noncomputable def joinKernel (J : MichonVertex C → ℂ) (x y : C) : ℂ :=
  @dite _ (x = y) (Classical.propDecidable _) (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join x y h))

private theorem compl_child_eq_sdiff_union [CompactSpace C] [PerfectSpace C]
    {w v : MichonVertex C} (hv : v ∈ w.children) : v.discᶜ = (w.disc \ v.disc) ∪ w.discᶜ := by
  ext y; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
  exact ⟨fun hyv ↦ by_cases (fun hyw ↦ Or.inl ⟨hyw, hyv⟩) Or.inr,
    fun h ↦ h.elim And.right fun hyw hyv ↦ hyw ((MichonVertex.mem_children_iff.mp hv).1.le hyv)⟩

private theorem join_eq_of_mem_disc_of_notMem {w : MichonVertex C} {x z y : C}
    (hx : x ∈ w.disc) (hz : z ∈ w.disc) (hy : y ∉ w.disc) (hxy : x ≠ y) (hzy : z ≠ y) :
    MichonVertex.join x y hxy = MichonVertex.join z y hzy := by
  have hdiam_lt : w.diam < dist x y := by
    rw [w.disc_eq_closedBall_diam hx, Metric.mem_closedBall, dist_comm] at hy; exact not_le.mp hy
  have hzx_le : dist z x ≤ w.diam := Metric.dist_le_diam_of_mem w.isBounded_disc hz hx
  have hdist_eq : dist z y = dist x y := by
    rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist z x y (hzx_le.trans_lt hdiam_lt).ne,
      max_eq_right (hzx_le.trans_lt hdiam_lt).le]
  refine MichonVertex.ext ?_
  rw [MichonVertex.join_disc, MichonVertex.join_disc, hdist_eq]
  exact IsUltrametricDist.closedBall_eq_of_mem
    (Metric.mem_closedBall.mpr (hzx_le.trans hdiam_lt.le))

private theorem join_gt_of_mem_of_notMem {u : MichonVertex C} {x y : C}
    (hx : x ∈ u.disc) (hy : y ∉ u.disc) (hxy : x ≠ y) : u < MichonVertex.join x y hxy := by
  have hdiam_lt : u.diam < dist x y := by
    rw [u.disc_eq_closedBall_diam hx, Metric.mem_closedBall, dist_comm] at hy; exact not_le.mp hy
  rw [MichonVertex.lt_iff_le_and_diam_lt, MichonVertex.le_def, MichonVertex.join_disc x y hxy,
    MichonVertex.join_diam, u.disc_eq_closedBall_diam hx]
  exact ⟨Metric.closedBall_subset_closedBall hdiam_lt.le, hdiam_lt⟩

private theorem join_eq_of_mem_children_sdiff [CompactSpace C] [PerfectSpace C]
    {w v : MichonVertex C} (hv : v ∈ w.children)
    {x y : C} (hx : x ∈ v.disc) (hyw : y ∈ w.disc) (hyv : y ∉ v.disc) (hxy : x ≠ y) :
    MichonVertex.join x y hxy = w :=
  le_antisymm
    ((MichonVertex.join_le_iff hxy).mpr ⟨(MichonVertex.mem_children_iff.mp hv).1.le hx, hyw⟩)
    ((MichonVertex.mem_children_iff.mp hv).2 _ (join_gt_of_mem_of_notMem hx hyv hxy))

private theorem integrable_join_kernel_on_compl [CompactSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C] (μ : Measure C) [IsFiniteMeasure μ]
    (J : MichonVertex C → ℂ) (u : MichonVertex C) {x : C} (hx : x ∈ u.disc) :
    IntegrableOn (joinKernel J x) u.discᶜ μ := by
  classical
  let A := u.finite_Ioi.toFinset
  have hpiece_clopen : ∀ a : MichonVertex C,
      IsClopen {y : C | ∃ h : x ≠ y, y ∉ u.disc ∧ MichonVertex.join x y h = a} := by
    intro a; by_cases ha : u < a
    · have heq : {y : C | ∃ h : x ≠ y, y ∉ u.disc ∧ MichonVertex.join x y h = a} =
          (a.disc \ u.disc) \ ⋃ b ∈ A.filter (fun b ↦ b < a), b.disc := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, exists_prop, A,
          u.finite_Ioi.mem_toFinset, Set.mem_Ioi, Finset.mem_filter]
        refine ⟨fun ⟨hxy, hyu, heqa⟩ ↦ ⟨⟨heqa ▸ MichonVertex.mem_join_right x y hxy, hyu⟩,
          fun ⟨b, ⟨hub, hba⟩, hyb⟩ ↦ hba.not_ge (heqa ▸
            (MichonVertex.join_le_iff hxy).mpr ⟨hub.le hx, hyb⟩)⟩, fun ⟨⟨hya, hyu⟩, hnot⟩ ↦ ?_⟩
        have hxy : x ≠ y := fun h ↦ hyu (h ▸ hx)
        refine ⟨hxy, hyu, le_antisymm ((MichonVertex.join_le_iff hxy).mpr ⟨ha.le hx, hya⟩) ?_⟩
        by_contra hnot_le
        exact hnot ⟨MichonVertex.join x y hxy, ⟨join_gt_of_mem_of_notMem hx hyu hxy,
          lt_of_le_of_ne ((MichonVertex.join_le_iff hxy).mpr ⟨ha.le hx, hya⟩)
            (fun heq ↦ hnot_le heq.ge)⟩, MichonVertex.mem_join_right x y hxy⟩
      rw [heq]; exact (a.isClopen_disc.diff u.isClopen_disc).diff
        (isClopen_biUnion_finset fun b _ ↦ b.isClopen_disc)
    · have hemp : {y : C | ∃ h : x ≠ y, y ∉ u.disc ∧ MichonVertex.join x y h = a} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        exact fun hxy hyu heqa ↦ ha (heqa ▸ join_gt_of_mem_of_notMem hx hyu hxy)
      rw [hemp]; exact isClopen_empty
  have hsum_eq : Set.EqOn
      (fun y ↦ ∑ a ∈ A, J a *
        {y' : C | ∃ h : x ≠ y', y' ∉ u.disc ∧ MichonVertex.join x y' h = a}.indicator
          (fun _ ↦ (1 : ℂ)) y) (joinKernel J x) u.discᶜ := by
    intro y hyu; have hxy : x ≠ y := fun h ↦ hyu (h ▸ hx)
    simp only [joinKernel, dite_eq_right hxy]
    have hmemA : MichonVertex.join x y hxy ∈ A :=
      u.finite_Ioi.mem_toFinset.mpr (join_gt_of_mem_of_notMem hx hyu hxy)
    rw [← Finset.add_sum_erase A _ hmemA]
    have hrest : ∑ a ∈ A.erase (MichonVertex.join x y hxy),
        J a * {y' : C | ∃ h : x ≠ y', y' ∉ u.disc ∧ MichonVertex.join x y' h = a}.indicator
          (fun _ ↦ (1 : ℂ)) y = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hnot : y ∉ {y' : C | ∃ h : x ≠ y', y' ∉ u.disc ∧ MichonVertex.join x y' h = a} := by
          rintro ⟨_, _, rfl⟩; exact (Finset.ne_of_mem_erase ha) rfl
        rw [Set.indicator_of_notMem hnot, mul_zero]
    have hmem_set : y ∈ {y' : C | ∃ h : x ≠ y', y' ∉ u.disc ∧ MichonVertex.join x y' h =
        MichonVertex.join x y hxy} := ⟨hxy, hyu, rfl⟩
    rw [Set.indicator_of_mem hmem_set, mul_one, hrest, add_zero]
  refine (IntegrableOn.congr_fun ?_ hsum_eq u.isClopen_disc.isClosed.isOpen_compl.measurableSet)
  exact (integrable_finsetSum A fun a _ ↦
    ((integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator
      (hpiece_clopen a).isOpen.measurableSet).const_mul (J a)).integrableOn

private theorem setIntegral_sdiff_child_joinKernel [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    (J : MichonVertex C → ℂ) {w v : MichonVertex C} (hv : v ∈ w.children)
    {x : C} (hx : x ∈ v.disc) (g : C → ℂ) :
    (∫ y in w.disc \ v.disc, joinKernel J x y * g y ∂μ) =
      J w * ∫ y in w.disc \ v.disc, g y ∂μ := by
  have hcongr : Set.EqOn (fun y ↦ joinKernel J x y * g y) (fun y ↦ J w * g y) (w.disc \ v.disc) :=
    fun y hy ↦ by
      have hxy : x ≠ y := fun h ↦ hy.2 (h ▸ hx)
      simp only [joinKernel, dite_eq_right hxy, join_eq_of_mem_children_sdiff hv hx hy.1 hy.2 hxy]
  rw [setIntegral_congr_fun
      (w.isClopen_disc.isOpen.measurableSet.diff v.isClopen_disc.isOpen.measurableSet) hcongr,
    integral_const_mul]

/-- The eigenvalue `λ_w` of the join-dependent integral operator associated with `J` at vertex
`w : MichonVertex C`. -/
@[expose] noncomputable def michonJoinEigenvalue [MeasurableSpace C] (μ : Measure C)
    (J : MichonVertex C → ℂ) (w : MichonVertex C) : ℂ :=
  (μ.real w.disc : ℂ) * J w +
    ∫ y in w.discᶜ, @dite _ (Classical.choose w.disc_nonempty = y) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join (Classical.choose w.disc_nonempty) y h)) ∂μ

omit [IsUltrametricDist C] in
/-- Explicit equational unfolding of `michonJoinEigenvalue`. -/
theorem michonJoinEigenvalue_def [MeasurableSpace C] (μ : Measure C) (J : MichonVertex C → ℂ)
    (w : MichonVertex C) :
    michonJoinEigenvalue μ J w =
      (μ.real w.disc : ℂ) * J w +
        ∫ y in w.discᶜ, @dite _ (Classical.choose w.disc_nonempty = y) (Classical.propDecidable _)
          (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join (Classical.choose w.disc_nonempty) y h)) ∂μ :=
  rfl

/-- Equivalent eigenvalue formulas for `michonJoinEigenvalue` using any child `v ∈ w.children`
and any basepoint `z ∈ v.disc`. -/
theorem michonJoinEigenvalue_eq_of_mem_children [Nonempty C] [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C]
    {μ : Measure C} [IsEquityMeasure μ] (J : MichonVertex C → ℂ)
    {w v : MichonVertex C} (hv : v ∈ w.children) {z : C} (hz : z ∈ v.disc) :
    michonJoinEigenvalue μ J w =
      (μ.real w.disc : ℂ) * J w +
        ∫ y in w.discᶜ, @dite _ (z = y) (Classical.propDecidable _)
          (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join z y h)) ∂μ ∧
    michonJoinEigenvalue μ J w =
      (μ.real v.disc : ℂ) * J w +
        ∫ y in v.discᶜ, @dite _ (z = y) (Classical.propDecidable _)
          (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join z y h)) ∂μ := by
  have hzw : z ∈ w.disc := (MichonVertex.mem_children_iff.mp hv).1.le hz
  let x₀ := Classical.choose w.disc_nonempty
  have hx₀ : x₀ ∈ w.disc := Classical.choose_spec w.disc_nonempty
  have hfirst : michonJoinEigenvalue μ J w =
      (μ.real w.disc : ℂ) * J w + ∫ y in w.discᶜ, joinKernel J z y ∂μ := by
    rw [michonJoinEigenvalue_def]; congr 1
    refine setIntegral_congr_fun w.isClopen_disc.isClosed.isOpen_compl.measurableSet fun y hy ↦ ?_
    have h1 : x₀ ≠ y := fun h ↦ hy (h ▸ hx₀); have h2 : z ≠ y := fun h ↦ hy (h ▸ hzw)
    dsimp only [x₀, joinKernel]
    rw [dite_eq_right h1, dite_eq_right h2, join_eq_of_mem_disc_of_notMem hx₀ hzw hy h1 h2]
  refine ⟨hfirst, ?_⟩
  have hsplit := compl_child_eq_sdiff_union hv
  have hint_v : (∫ y in v.discᶜ, joinKernel J z y ∂μ) =
      (∫ y in w.disc \ v.disc, joinKernel J z y ∂μ) + ∫ y in w.discᶜ, joinKernel J z y ∂μ := by
    rw [hsplit]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1)
      w.isClopen_disc.isClosed.isOpen_compl.measurableSet
      ((integrable_join_kernel_on_compl μ J v hz).mono_set (hsplit ▸ Set.subset_union_left))
      (integrable_join_kernel_on_compl μ J w hzw)
  have hint_diff : (∫ y in w.disc \ v.disc, joinKernel J z y ∂μ) =
      ((μ.real w.disc - μ.real v.disc : ℝ) : ℂ) * J w := by
    have h1 := setIntegral_sdiff_child_joinKernel μ J hv hz (fun _ ↦ (1 : ℂ))
    simp only [mul_one, setIntegral_const, Complex.real_smul] at h1; rw [h1, mul_comm]; congr 1
    exact_mod_cast measureReal_sdiff (MichonVertex.mem_children_iff.mp hv).1.le
      v.isClopen_disc.isOpen.measurableSet (measure_ne_top μ _)
  change _ = (μ.real v.disc : ℂ) * J w + ∫ y in v.discᶜ, joinKernel J z y ∂μ
  rw [hfirst, hint_v, hint_diff]; push_cast; ring

private theorem integrable_join_op_integrand [Nonempty C] [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] (J : MichonVertex C → ℂ) (f : LocallyConstant C ℂ) (x : C) :
    Integrable (fun y ↦ joinKernel J x y * (f x - f y)) μ := by
  obtain ⟨A, hA, hfA⟩ := MichonVertex.IsFiniteCut.exists_of_locallyConstant f
  obtain ⟨u, huA, hxu⟩ := Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : x ∈ _)
  rw [← integrableOn_univ, ← Set.union_compl_self u.disc]
  refine IntegrableOn.union (by rw [integrableOn_congr_fun
      (fun y hyu ↦ by rw [hfA u huA x hxu y hyu, sub_self, mul_zero])
      u.isClopen_disc.isOpen.measurableSet]; exact integrableOn_zero) ?_
  have hbdd : ∀ y ∈ u.discᶜ,
      ‖f x - f y‖ ≤ ‖f x‖ + ∑ v' ∈ A, ‖f (Classical.choose v'.disc_nonempty)‖ := fun y _ ↦ by
    obtain ⟨v, hvA, hyv⟩ := Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : y ∈ _)
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ = ‖f x‖ + ‖f (Classical.choose v.disc_nonempty)‖ := by
          rw [hfA v hvA y hyv _ (Classical.choose_spec v.disc_nonempty)]
      _ ≤ ‖f x‖ + ∑ v' ∈ A, ‖f (Classical.choose v'.disc_nonempty)‖ := by
          gcongr; exact Finset.single_le_sum
            (f := fun v' : MichonVertex C ↦ ‖f (Classical.choose v'.disc_nonempty)‖)
            (fun _ _ ↦ norm_nonneg _) hvA
  exact (integrable_join_kernel_on_compl μ J u hxu).mul_bdd
    (continuous_const.sub f.continuous).aestronglyMeasurable
    (ae_restrict_of_forall_mem u.isClopen_disc.isClosed.isOpen_compl.measurableSet hbdd)

private theorem isLocallyConstant_michonJoinIntegralOp [Nonempty C] [CompactSpace C]
    [PerfectSpace C] [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] (J : MichonVertex C → ℂ) (f : LocallyConstant C ℂ) :
    IsLocallyConstant (fun x ↦ ∫ y, joinKernel J x y * (f x - f y) ∂μ) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  obtain ⟨A, hA, hfA⟩ := MichonVertex.IsFiniteCut.exists_of_locallyConstant f
  obtain ⟨u, huA, hxu⟩ := Set.mem_iUnion₂.mp (by rw [hA.2]; trivial : x ∈ _)
  have hred : ∀ z ∈ u.disc, (∫ y, joinKernel J z y * (f z - f y) ∂μ) =
      ∫ y in u.discᶜ, joinKernel J z y * (f z - f y) ∂μ := fun z hzu ↦ by
    rw [← integral_add_compl u.isClopen_disc.isOpen.measurableSet
        (integrable_join_op_integrand μ J f z),
      setIntegral_eq_zero_of_forall_eq_zero fun y hyu ↦ by
        rw [hfA u huA z hzu y hyu, sub_self, mul_zero], zero_add]
  filter_upwards [u.isClopen_disc.isOpen.mem_nhds hxu] with x' hx'u
  rw [hred x' hx'u, hred x hxu]
  refine setIntegral_congr_fun u.isClopen_disc.isClosed.isOpen_compl.measurableSet fun y hyu ↦ ?_
  have hx'y : x' ≠ y := fun h ↦ hyu (h ▸ hx'u); have hxy : x ≠ y := fun h ↦ hyu (h ▸ hxu)
  simp only [joinKernel, dite_eq_right hx'y, dite_eq_right hxy,
    join_eq_of_mem_disc_of_notMem hx'u hxu hyu hx'y hxy, hfA u huA x' hx'u x hxu]

/-- The join-dependent integral operator
`(T f)(x) = ∫ y, J (x ∧ y) * (f x - f y) ∂μ` acting on `LocallyConstant C ℂ`. -/
@[expose] noncomputable def michonJoinIntegralOp [Nonempty C] [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (J : MichonVertex C → ℂ) :
    LocallyConstant C ℂ →ₗ[ℂ] LocallyConstant C ℂ where
  toFun f :=
    { toFun := fun x ↦
        ∫ y, (@dite _ (x = y) (Classical.propDecidable _)
          (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join x y h))) * (f x - f y) ∂μ
      isLocallyConstant := by exact isLocallyConstant_michonJoinIntegralOp μ J f }
  map_add' f g := by
    ext x; simp only [LocallyConstant.coe_mk, FunLike.coe_add, Pi.add_apply]
    simp_rw [fun y : C ↦ (by dsimp only [joinKernel]; ring :
      (@dite _ (x = y) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join x y h))) * (f x + g x - (f y + g y)) =
      joinKernel J x y * (f x - f y) + joinKernel J x y * (g x - g y))]
    exact integral_add (integrable_join_op_integrand μ J f x) (integrable_join_op_integrand μ J g x)
  map_smul' c f := by
    ext x; simp only [LocallyConstant.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [fun y : C ↦ (by ring : (@dite _ (x = y) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join x y h))) * (c * f x - c * f y) =
      c * ((@dite _ (x = y) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join x y h))) * (f x - f y)))]
    exact integral_const_mul c _

/-- Pointwise evaluation of `michonJoinIntegralOp μ J f`. -/
@[simp] theorem michonJoinIntegralOp_apply [Nonempty C] [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (J : MichonVertex C → ℂ) (f : LocallyConstant C ℂ) (x : C) :
    (michonJoinIntegralOp μ J f) x =
      ∫ y, (@dite _ (x = y) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ J (MichonVertex.join x y h))) * (f x - f y) ∂μ := rfl

/-- The constant function `1` lies in the kernel of `michonJoinIntegralOp μ J`. -/
@[simp] theorem michonJoinIntegralOp_one [Nonempty C] [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (J : MichonVertex C → ℂ) : michonJoinIntegralOp μ J 1 = 0 := by
  ext x; simp

/-- Every Khrennikov--Kozyrev wavelet `michonWaveletLC μ w j` is an eigenfunction of
`michonJoinIntegralOp μ J` with eigenvalue `michonJoinEigenvalue μ J w`. -/
theorem michonJoinIntegralOp_wavelet [Nonempty C] [CompactSpace C] [PerfectSpace C]
    [MeasurableSpace C] [OpensMeasurableSpace C] (μ : Measure C)
    [IsEquityMeasure μ] (J : MichonVertex C → ℂ)
    (w : MichonVertex C) (j : Fin (w.branching - 1)) :
    michonJoinIntegralOp μ J (michonWaveletLC μ w j) =
      michonJoinEigenvalue μ J w • michonWaveletLC μ w j := by
  ext x; simp only [michonJoinIntegralOp_apply, FunLike.coe_smul, Pi.smul_apply,
    coe_michonWaveletLC, smul_eq_mul]
  change (∫ y, joinKernel J x y * (michonWavelet μ w j x - michonWavelet μ w j y) ∂μ) = _
  have hint_int : Integrable (fun y ↦
      joinKernel J x y * (michonWavelet μ w j x - michonWavelet μ w j y)) μ := by
    simpa [coe_michonWaveletLC] using integrable_join_op_integrand μ J (michonWaveletLC μ w j) x
  by_cases hxw : x ∈ w.disc
  · let v := w.childContaining x hxw; have hv : v ∈ w.children := w.childContaining_mem_children hxw
    have hxv : x ∈ v.disc := w.mem_childContaining_disc hxw; let k := w.childEnum.symm ⟨v, hv⟩
    have hk_eq : (w.childEnum k).val = v :=
      congrArg Subtype.val (w.childEnum.apply_symm_apply ⟨v, hv⟩)
    have hconst_v : ∀ y ∈ v.disc, michonWavelet μ w j y = michonWavelet μ w j x := fun y hyv ↦ by
      rw [michonWavelet_eq_of_mem_child μ w j (hk_eq.symm ▸ hyv),
        michonWavelet_eq_of_mem_child μ w j (hk_eq.symm ▸ hxv)]
    rw [← integral_add_compl v.isClopen_disc.isOpen.measurableSet hint_int,
      setIntegral_eq_zero_of_forall_eq_zero fun y hyv ↦ by
        rw [hconst_v y hyv, sub_self, mul_zero], zero_add]
    simp_rw [fun y : C ↦ (by ring : joinKernel J x y * (michonWavelet μ w j x -
      michonWavelet μ w j y) = michonWavelet μ w j x * joinKernel J x y -
      joinKernel J x y * michonWavelet μ w j y)]
    have hint1 : IntegrableOn (fun y ↦ michonWavelet μ w j x * joinKernel J x y) v.discᶜ μ :=
      (integrable_join_kernel_on_compl μ J v hxv).const_mul _
    have hint2 : IntegrableOn (fun y ↦ joinKernel J x y * michonWavelet μ w j y) v.discᶜ μ := by
      have heq : (fun y ↦ joinKernel J x y * michonWavelet μ w j y) = fun y ↦
          michonWavelet μ w j x * joinKernel J x y -
            joinKernel J x y * (michonWavelet μ w j x - michonWavelet μ w j y) := by ext y; ring
      rw [heq]; exact hint1.sub hint_int.integrableOn
    rw [integral_sub hint1 hint2, integral_const_mul]; have hsplit := compl_child_eq_sdiff_union hv
    have hint2_split : (∫ y in v.discᶜ, joinKernel J x y * michonWavelet μ w j y ∂μ) =
        (∫ y in w.disc \ v.disc, joinKernel J x y * michonWavelet μ w j y ∂μ) +
          ∫ y in w.discᶜ, joinKernel J x y * michonWavelet μ w j y ∂μ :=
      hsplit ▸ setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1)
        w.isClopen_disc.isClosed.isOpen_compl.measurableSet
        (hint2.mono_set (hsplit ▸ Set.subset_union_left))
        (hint2.mono_set (hsplit ▸ Set.subset_union_right))
    have hint2_outside : (∫ y in w.discᶜ, joinKernel J x y * michonWavelet μ w j y ∂μ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hyw ↦ by
        rw [michonWavelet_eq_zero_of_notMem μ w j hyw, mul_zero]
    have hint_diff_psi : (∫ y in w.disc \ v.disc, michonWavelet μ w j y ∂μ) =
        -((μ.real v.disc : ℂ) * michonWavelet μ w j x) := by
      have hint_psi : Integrable (michonWavelet μ w j) μ := by
        simpa [coe_michonWaveletLC] using (michonWaveletLC μ w j).continuous
          |>.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      have hsum_w : (∫ y in w.disc, michonWavelet μ w j y ∂μ) =
          (∫ y in v.disc, michonWavelet μ w j y ∂μ) +
            ∫ y in w.disc \ v.disc, michonWavelet μ w j y ∂μ := by
        conv_lhs => rw [← Set.union_sdiff_cancel (MichonVertex.mem_children_iff.mp hv).1.le]
        exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1)
          (w.isClopen_disc.isOpen.measurableSet.diff v.isClopen_disc.isOpen.measurableSet)
          (hint_psi.integrableOn (s := v.disc)) (hint_psi.integrableOn (s := w.disc \ v.disc))
      have hint_v_psi : (∫ y in v.disc, michonWavelet μ w j y ∂μ) =
          (μ.real v.disc : ℂ) * michonWavelet μ w j x := by
        rw [setIntegral_congr_fun v.isClopen_disc.isOpen.measurableSet hconst_v, setIntegral_const,
          Complex.real_smul]
      rw [setIntegral_disc_michonWavelet μ w j, hint_v_psi] at hsum_w
      exact eq_neg_of_add_eq_zero_right hsum_w.symm
    rw [hint2_split, hint2_outside, add_zero, setIntegral_sdiff_child_joinKernel μ J hv hxv,
      hint_diff_psi, (michonJoinEigenvalue_eq_of_mem_children J hv hxv).2]
    change michonWavelet μ w j x * (∫ y in v.discᶜ, joinKernel J x y ∂μ) -
        J w * -((μ.real v.disc : ℂ) * michonWavelet μ w j x) =
      ((μ.real v.disc : ℂ) * J w + ∫ y in v.discᶜ, joinKernel J x y ∂μ) * michonWavelet μ w j x
    ring
  · have hzero : michonWavelet μ w j x = 0 := michonWavelet_eq_zero_of_notMem μ w j hxw
    rw [← integral_add_compl w.isClopen_disc.isOpen.measurableSet hint_int]
    have hint_compl : (∫ y in w.discᶜ, joinKernel J x y * (michonWavelet μ w j x -
        michonWavelet μ w j y) ∂μ) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun y hyw ↦ by
      rw [hzero, michonWavelet_eq_zero_of_notMem μ w j hyw, sub_self, mul_zero]
    let z₀ := Classical.choose w.disc_nonempty; have hz₀ : z₀ ∈ w.disc := Classical.choose_spec _
    have hxz₀ : x ≠ z₀ := fun h ↦ hxw (h ▸ hz₀)
    have hcongr : Set.EqOn (fun y ↦ joinKernel J x y * (michonWavelet μ w j x -
        michonWavelet μ w j y)) (fun y ↦ (-J (MichonVertex.join x z₀ hxz₀)) *
        michonWavelet μ w j y) w.disc := fun y hyw ↦ by
      have hxy : x ≠ y := fun h ↦ hxw (h ▸ hyw)
      simp only [joinKernel, dite_eq_right hxy, hzero, MichonVertex.join_symm x y hxy,
        MichonVertex.join_symm x z₀ hxz₀,
        join_eq_of_mem_disc_of_notMem hyw hz₀ hxw hxy.symm hxz₀.symm]; ring
    rw [setIntegral_congr_fun w.isClopen_disc.isOpen.measurableSet hcongr, integral_const_mul,
      setIntegral_disc_michonWavelet μ w j, mul_zero, hint_compl, add_zero, hzero, mul_zero]
end JoinOperator
end PaperLib
end
