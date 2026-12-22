/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.ContinuityModulus
public import PaperLib.Topology.MetricSpace.PorousCovering.DyadicCube
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Vitushkin Localization Operators and Smooth Dyadic Partitions of Unity

This module constructs smooth dyadic cube partitions of unity `PotentialTheory.dyadicBump`
subordinate to the concentric $2$-dilations `Metric.dilatedGridCube` in $\mathbb{R}^d$, proves
an exterior maximum principle `PotentialTheory.norm_le_of_harmonicOnNhd_compl_closedBall` for
harmonic functions vanishing at infinity, defines the Vitushkin localization operator
`PotentialTheory.vitushkinLocalization` for $d \ge 3$, and establishes Paramonov's scale-invariant
$\omega$-modulus supremum bound `PotentialTheory.exists_norm_vitushkinLocalization_dyadicBump_le`.

## Main declarations

* `PotentialTheory.dyadicBumpZero`, `PotentialTheory.dyadicBump`,
  `PotentialTheory.contDiff_dyadicBump`,
  `PotentialTheory.tsupport_dyadicBump_subset_interior_dilatedGridCube`,
  `PotentialTheory.hasCompactSupport_dyadicBump`, `PotentialTheory.dyadicBump_nonneg`,
  `PotentialTheory.dyadicBump_le_one`, `PotentialTheory.sum_dyadicBump_eq_one_of_subset`,
  `PotentialTheory.norm_iteratedFDeriv_dyadicBump_le`: smooth dyadic partition of unity on
  `EuclideanSpace ℝ (Fin d)`.
* `PotentialTheory.norm_le_of_harmonicOnNhd_compl_closedBall`: exterior maximum principle on
  `(Metric.ball c R)ᶜ` for `2 ≤ d` under cocompact decay to `0`.
* `PotentialTheory.vitushkinLocalization`,
  `PotentialTheory.harmonicOnNhd_vitushkinLocalization`,
  `PotentialTheory.tendsto_vitushkinLocalization_cocompact`,
  `PotentialTheory.vitushkinLocalization_eq_zero_of_disjoint`,
  `PotentialTheory.sum_vitushkinLocalization_dyadicBump_eq`,
  `PotentialTheory.sum_vitushkinLocalization_gridCubeDilatedCoverFinset_eq`,
  `PotentialTheory.exists_norm_vitushkinLocalization_dyadicBump_le`: Vitushkin localization
  operator, harmonicity off `tsupport ψ`, decay at infinity, finite dyadic decomposition, and
  Paramonov's uniform $\omega(2^{-j})$ estimate.

## References

* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PotentialTheory

open Filter Finset Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped Convolution Laplacian NNReal Pointwise

/-! ### 1. Smooth Dyadic Cube Partition of Unity -/

section DyadicPartition

private def unitCubeBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) (R := 1 / 4) (by norm_num) 0

private def unitCubeMollifier (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (unitCubeBump d).normed volume

private lemma rOut_unitCubeBump (d : ℕ) : (unitCubeBump d).rOut = 1 / 4 := by
  dsimp [unitCubeBump]
  rw [ContDiffBump.rOut_shrinking]
  norm_num

private lemma tsupport_unitCubeMollifier_eq (d : ℕ) :
    tsupport (unitCubeMollifier d) = Metric.closedBall 0 (1 / 4) := by
  dsimp [unitCubeMollifier]
  rw [(unitCubeBump d).tsupport_normed_eq, rOut_unitCubeBump]

private lemma measurableSet_gridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    MeasurableSet (Metric.gridCube j a) := by
  have heq : Metric.gridCube j a =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
        (a i : ℝ) * 2⁻¹ ^ j ≤ x i ∧ x i < ((a i : ℝ) + 1) * 2⁻¹ ^ j} := by
    ext x
    simp [Metric.mem_gridCube]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma integrable_indicator_gridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    Integrable ((Metric.gridCube j a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) := by
  have hfin : volume (Metric.gridCube j a) < ⊤ :=
    (Metric.isBounded_axisCube _ _).measure_lt_top
  exact (integrableOn_const (hs := hfin.ne)).integrable_indicator (measurableSet_gridCube j a)

/-- Unit-scale smooth cube bump `𝟏_{Q_{0,a}} ⋆ φ` on `EuclideanSpace ℝ (Fin d)`. -/
def dyadicBumpZero {d : ℕ} (a : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ unitCubeMollifier d

private lemma dyadicBumpZero_apply {d : ℕ} (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicBumpZero a x =
      ∫ y in Metric.gridCube 0 a, unitCubeMollifier d (x - y) := by
  unfold dyadicBumpZero
  rw [convolution_def, ← integral_indicator (measurableSet_gridCube 0 a)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.gridCube 0 a <;> simp [hy]

/-- Level-`j` rescaled smooth dyadic bump `x ↦ dyadicBumpZero a (2 ^ j • x)` associated to
`Metric.gridCube j a`. -/
@[expose] def dyadicBump {d : ℕ} (j : ℕ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dyadicBumpZero a ((2 : ℝ) ^ j • x)

/-- Definitional unfolding of `PotentialTheory.dyadicBump`. -/
theorem dyadicBump_def {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    dyadicBump j a = fun x ↦ dyadicBumpZero a ((2 : ℝ) ^ j • x) :=
  rfl

/-- Pointwise evaluation formula for `PotentialTheory.dyadicBump`. -/
@[simp, grind =]
theorem dyadicBump_apply {d : ℕ} (j : ℕ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicBump j a x = dyadicBumpZero a ((2 : ℝ) ^ j • x) :=
  rfl

/-- At level `j = 0`, `PotentialTheory.dyadicBump` agrees with `PotentialTheory.dyadicBumpZero`. -/
@[simp]
theorem dyadicBump_zero {d : ℕ} (a : Fin d → ℤ) :
    dyadicBump 0 a = dyadicBumpZero a := by
  ext x
  simp

/-- `PotentialTheory.dyadicBumpZero` is smooth of arbitrary order. -/
theorem contDiff_dyadicBumpZero {d : ℕ} {k : ℕ∞} (a : Fin d → ℤ) :
    ContDiff ℝ k (dyadicBumpZero a) := by
  have hinf : ContDiff ℝ (⊤ : ℕ∞) (dyadicBumpZero a) :=
    (unitCubeBump d).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_indicator_gridCube 0 a).locallyIntegrable
      (unitCubeBump d).contDiff_normed
  exact hinf.of_le (WithTop.coe_le_coe.mpr (le_top : k ≤ ⊤))

/-- `PotentialTheory.dyadicBump` is smooth of arbitrary order. -/
theorem contDiff_dyadicBump {d : ℕ} {k : ℕ∞} (j : ℕ) (a : Fin d → ℤ) :
    ContDiff ℝ k (dyadicBump j a) :=
  (contDiff_dyadicBumpZero a).comp (contDiff_id.const_smul ((2 : ℝ) ^ j))

/-- Nonnegativity of `PotentialTheory.dyadicBumpZero`. -/
theorem dyadicBumpZero_nonneg {d : ℕ} (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dyadicBumpZero a x := by
  rw [dyadicBumpZero_apply]
  exact setIntegral_nonneg (measurableSet_gridCube 0 a) fun y _ ↦
    (unitCubeBump d).nonneg_normed (x - y)

/-- Nonnegativity of `PotentialTheory.dyadicBump`. -/
theorem dyadicBump_nonneg {d : ℕ} (j : ℕ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dyadicBump j a x :=
  dyadicBumpZero_nonneg a _

/-- Upper bound `dyadicBumpZero a x ≤ 1`. -/
theorem dyadicBumpZero_le_one {d : ℕ} (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicBumpZero a x ≤ 1 := by
  rw [dyadicBumpZero_apply]
  calc
    ∫ y in Metric.gridCube 0 a, unitCubeMollifier d (x - y)
        ≤ ∫ y, unitCubeMollifier d (x - y) :=
          setIntegral_le_integral
            ((unitCubeBump d).integrable_normed.comp_sub_left x)
            (Eventually.of_forall fun y ↦ (unitCubeBump d).nonneg_normed _)
    _ = ∫ y, unitCubeMollifier d y := integral_sub_left_eq_self _ _ x
    _ = 1 := (unitCubeBump d).integral_normed

/-- Upper bound `dyadicBump j a x ≤ 1`. -/
theorem dyadicBump_le_one {d : ℕ} (j : ℕ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicBump j a x ≤ 1 :=
  dyadicBumpZero_le_one a _

/-- The topological support of `dyadicBumpZero a` lies inside
`interior (Metric.dilatedGridCube 0 a)`. -/
theorem tsupport_dyadicBumpZero_subset_interior_dilatedGridCube {d : ℕ} (a : Fin d → ℤ) :
    tsupport (dyadicBumpZero a) ⊆ interior (Metric.dilatedGridCube 0 a) := by
  have hsupp : support (dyadicBumpZero a) ⊆
      closure (Metric.gridCube 0 a) + tsupport (unitCubeMollifier d) :=
    (MeasureTheory.support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans
      (Set.add_subset_add
        (support_indicator_subset.trans subset_closure)
        (subset_tsupport _))
  have hcpt1 : IsCompact (closure (Metric.gridCube 0 a)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_axisCube _ _).closure
  have hcpt2 : IsCompact (tsupport (unitCubeMollifier d)) := by
    rw [tsupport_unitCubeMollifier_eq]
    exact isCompact_closedBall 0 (1 / 4)
  have hsum_cl : IsClosed (closure (Metric.gridCube 0 a) + tsupport (unitCubeMollifier d)) :=
    (hcpt1.add hcpt2).isClosed
  intro x hx
  have hx_sum : x ∈ closure (Metric.gridCube 0 a) + tsupport (unitCubeMollifier d) :=
    (closure_minimal hsupp hsum_cl) hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx_sum
  rw [Metric.gridCube_def, Metric.closure_axisCube _ (by positivity)] at hy
  rw [tsupport_unitCubeMollifier_eq, mem_closedBall_zero_iff] at hz
  rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def, Metric.interior_axisCube]
  intro i
  obtain ⟨hy1, hy2⟩ := hy i
  change (a i : ℝ) * 2⁻¹ ^ 0 ≤ y i at hy1
  change y i ≤ (a i : ℝ) * 2⁻¹ ^ 0 + 2⁻¹ ^ 0 at hy2
  have hzi : |z i| ≤ 1 / 4 :=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i : |z i| ≤ ‖z‖).trans hz
  obtain ⟨hz1, hz2⟩ := abs_le.mp hzi
  change (a i : ℝ) * 2⁻¹ ^ 0 - 2⁻¹ ^ 0 / 2 < (y + z) i ∧
    (y + z) i < (a i : ℝ) * 2⁻¹ ^ 0 - 2⁻¹ ^ 0 / 2 + 2 * 2⁻¹ ^ 0
  simp only [PiLp.add_apply, pow_zero, mul_one] at hy1 hy2 ⊢
  constructor <;> linarith

/-- The topological support of `dyadicBump j a` lies inside `interior (Metric.dilatedGridCube j a)`.
-/
theorem tsupport_dyadicBump_subset_interior_dilatedGridCube {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    tsupport (dyadicBump j a) ⊆ interior (Metric.dilatedGridCube j a) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero ((2 : ℝ) ^ j) (by positivity)
  have heq : dyadicBump j a = dyadicBumpZero a ∘ e := rfl
  intro x hx
  rw [heq, tsupport_comp_eq_preimage _ e] at hx
  have hx0 := tsupport_dyadicBumpZero_subset_interior_dilatedGridCube a hx
  rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def, Metric.interior_axisCube] at hx0 ⊢
  intro i
  obtain ⟨h1, h2⟩ := hx0 i
  change (a i : ℝ) * 2⁻¹ ^ 0 - 2⁻¹ ^ 0 / 2 < (2 : ℝ) ^ j * x i at h1
  change (2 : ℝ) ^ j * x i < (a i : ℝ) * 2⁻¹ ^ 0 - 2⁻¹ ^ 0 / 2 + 2 * 2⁻¹ ^ 0 at h2
  simp only [pow_zero, mul_one] at h1 h2
  have hpos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have hmul1 : ((2 : ℝ) ^ j * x i) * 2⁻¹ ^ j = x i := by
    rw [mul_comm ((2 : ℝ) ^ j), mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  change (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 < x i ∧
    x i < (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 + 2 * 2⁻¹ ^ j
  constructor
  · have := mul_lt_mul_of_pos_right h1 hpos
    rw [hmul1] at this
    linarith
  · have := mul_lt_mul_of_pos_right h2 hpos
    rw [hmul1] at this
    linarith

/-- Every `dyadicBumpZero a` has compact support. -/
theorem hasCompactSupport_dyadicBumpZero {d : ℕ} (a : Fin d → ℤ) :
    HasCompactSupport (dyadicBumpZero a) := by
  have hsub : support (dyadicBumpZero a) ⊆ closure (Metric.dilatedGridCube 0 a) :=
    (subset_tsupport _).trans
      ((tsupport_dyadicBumpZero_subset_interior_dilatedGridCube a).trans
        (interior_subset.trans subset_closure))
  rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def] at hsub
  exact HasCompactSupport.of_support_subset_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_axisCube _ _).closure) hsub

/-- Every `dyadicBump j a` has compact support. -/
theorem hasCompactSupport_dyadicBump {d : ℕ} (j : ℕ) (a : Fin d → ℤ) :
    HasCompactSupport (dyadicBump j a) := by
  have hsub : support (dyadicBump j a) ⊆ closure (Metric.dilatedGridCube j a) :=
    (subset_tsupport _).trans
      ((tsupport_dyadicBump_subset_interior_dilatedGridCube j a).trans
        (interior_subset.trans subset_closure))
  rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def] at hsub
  exact HasCompactSupport.of_support_subset_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_axisCube _ _).closure) hsub

/-- Partition of unity at scale `j = 0`: `∑ a ∈ S, dyadicBumpZero a x = 1` whenever `S` contains
every lattice index `a` whose dilated cube interior contains `x`. -/
theorem sum_dyadicBumpZero_eq_one_of_subset {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin d → ℤ)}
    (hS : ∀ a : Fin d → ℤ, x ∈ interior (Metric.dilatedGridCube 0 a) → a ∈ S) :
    ∑ a ∈ S, dyadicBumpZero a x = 1 := by
  classical
  let F : Finset (Fin d → ℤ) :=
    Metric.gridCubeCoverFinset 0 (Metric.closedBall x (1 / 4)) Metric.isBounded_closedBall
  have hsum_enlarge : ∑ a ∈ S, dyadicBumpZero a x = ∑ a ∈ S ∪ F, dyadicBumpZero a x := by
    refine Finset.sum_subset Finset.subset_union_left fun a _ haS ↦ ?_
    have hnot : x ∉ tsupport (dyadicBumpZero a) := fun hmem ↦
      haS (hS a (tsupport_dyadicBumpZero_subset_interior_dilatedGridCube a hmem))
    exact image_eq_zero_of_notMem_tsupport hnot
  rw [hsum_enlarge]
  simp_rw [dyadicBumpZero, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint_term (a : Fin d → ℤ) : Integrable
      (fun y ↦ (Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
        unitCubeMollifier d (x - y)) := by
    have hbdd : ∀ᵐ y ∂volume,
        ‖(Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ≤ (1 : ℝ) :=
      Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Metric.gridCube 0 a <;> simp [hy]
    exact ((unitCubeBump d).integrable_normed.comp_sub_left x).bdd_mul
      (integrable_indicator_gridCube 0 a).aestronglyMeasurable hbdd
  have hsum_int : ∀ T : Finset (Fin d → ℤ),
      Integrable (fun y ↦ ∑ a ∈ T,
        (Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
          unitCubeMollifier d (x - y)) ∧
      (∑ a ∈ T, ∫ y,
        (Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
          unitCubeMollifier d (x - y)) =
        ∫ y, ∑ a ∈ T,
          (Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
            unitCubeMollifier d (x - y) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_term a).add ih.1, by rw [ih.2, integral_add (hint_term a) ih.1]⟩
  rw [(hsum_int (S ∪ F)).2]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ a ∈ S ∪ F,
        (Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
          unitCubeMollifier d (x - y)) =
        unitCubeMollifier d (x - y) := by
    intro y
    rw [← Finset.sum_mul]
    by_cases hφ : unitCubeMollifier d (x - y) = 0
    · simp [hφ]
    · have hxy : x - y ∈ Metric.closedBall 0 (1 / 4) := by
        rw [← tsupport_unitCubeMollifier_eq]
        exact subset_tsupport _ hφ
      have hyB : y ∈ Metric.closedBall x (1 / 4) := by
        rwa [mem_closedBall, dist_eq_norm, norm_sub_rev, ← mem_closedBall_zero_iff]
      obtain ⟨a₀, ha₀⟩ := mem_iUnion.mp ((Metric.iUnion_gridCube 0).symm ▸ mem_univ y)
      have ha₀_mem : a₀ ∈ S ∪ F :=
        Finset.mem_union_right _
          (Metric.mem_gridCubeCoverFinset.mpr ⟨y, ha₀, hyB⟩)
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro b _ hb
        have hdisj := Metric.pairwise_disjoint_gridCube (d := d) 0 hb
        have hyb : y ∉ Metric.gridCube 0 b := Set.disjoint_right.mp hdisj ha₀
        simp [hyb]
      · intro hnot
        exact False.elim (hnot ha₀_mem)
  simp_rw [hpt]
  rw [integral_sub_left_eq_self (unitCubeMollifier d) volume x]
  exact (unitCubeBump d).integral_normed

/-- Partition of unity at scale `j`: `∑ a ∈ S, dyadicBump j a x = 1` whenever `S` contains every
lattice index `a` whose dilated cube interior contains `x`. -/
theorem sum_dyadicBump_eq_one_of_subset {d : ℕ} {j : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin d → ℤ)}
    (hS : ∀ a : Fin d → ℤ, x ∈ interior (Metric.dilatedGridCube j a) → a ∈ S) :
    ∑ a ∈ S, dyadicBump j a x = 1 := by
  refine sum_dyadicBumpZero_eq_one_of_subset fun a ha ↦ hS a ?_
  rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def, Metric.interior_axisCube] at ha ⊢
  intro i
  obtain ⟨h1, h2⟩ := ha i
  change (a i : ℝ) * 2⁻¹ ^ 0 - 2⁻¹ ^ 0 / 2 < (2 : ℝ) ^ j * x i at h1
  change (2 : ℝ) ^ j * x i < (a i : ℝ) * 2⁻¹ ^ 0 - 2⁻¹ ^ 0 / 2 + 2 * 2⁻¹ ^ 0 at h2
  simp only [pow_zero, mul_one] at h1 h2
  have hpos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have hmul1 : ((2 : ℝ) ^ j * x i) * 2⁻¹ ^ j = x i := by
    rw [mul_comm ((2 : ℝ) ^ j), mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  change (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 < x i ∧
    x i < (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 + 2 * 2⁻¹ ^ j
  constructor
  · have := mul_lt_mul_of_pos_right h1 hpos
    rw [hmul1] at this
    linarith
  · have := mul_lt_mul_of_pos_right h2 hpos
    rw [hmul1] at this
    linarith

/-- Uniform derivative bound for `PotentialTheory.dyadicBumpZero` independent of the cube index `a`
and point `x`. -/
theorem norm_iteratedFDeriv_dyadicBumpZero_le (d k : ℕ) :
    ∃ C_k : ℝ, 0 ≤ C_k ∧
      ∀ (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
        ‖iteratedFDeriv ℝ k (dyadicBumpZero a) x‖ ≤ C_k := by
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ := unitCubeMollifier d
  have hψ₀_diff : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := (unitCubeBump d).contDiff_normed
  have hψ₀_cpt : HasCompactSupport ψ₀ := (unitCubeBump d).hasCompactSupport_normed
  refine ⟨∫ z, ‖iteratedFDeriv ℝ k ψ₀ z‖, integral_nonneg fun _ ↦ norm_nonneg _, fun a x ↦ ?_⟩
  let B := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ ∘SL ContinuousLinearMap.lsmul ℝ ℝ
  have hB_apply : ∀ (r : ℝ)
      (m : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ),
      B r m = r • m := fun r m ↦ by
    ext v
    simp [B, ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  have hiter :
      iteratedFDeriv ℝ k (dyadicBumpZero a) =
        ((Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) ⋆[B, volume]
          iteratedFDeriv ℝ k ψ₀ :=
    hψ₀_cpt.iteratedFDeriv_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_indicator_gridCube 0 a).locallyIntegrable hψ₀_diff (by exact_mod_cast le_top)
  have hder_cont : Continuous (iteratedFDeriv ℝ k ψ₀) :=
    hψ₀_diff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hder_cpt : HasCompactSupport (iteratedFDeriv ℝ k ψ₀) := hψ₀_cpt.iteratedFDeriv k
  have hint : Integrable (fun z ↦ ‖iteratedFDeriv ℝ k ψ₀ z‖) :=
    hder_cont.norm.integrable_of_hasCompactSupport hder_cpt.norm
  rw [hiter, convolution_def]
  calc
    ‖∫ y, B ((Metric.gridCube 0 a).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y)
        (iteratedFDeriv ℝ k ψ₀ (x - y))‖
        ≤ ∫ y, ‖iteratedFDeriv ℝ k ψ₀ (x - y)‖ := by
          refine norm_integral_le_of_norm_le (hint.comp_sub_left x)
            (Eventually.of_forall fun y ↦ ?_)
          rw [hB_apply, norm_smul]
          by_cases hy : y ∈ Metric.gridCube 0 a
          · simp [hy]
          · simp [hy]
    _ = ∫ z, ‖iteratedFDeriv ℝ k ψ₀ z‖ :=
          integral_sub_left_eq_self (fun z ↦ ‖iteratedFDeriv ℝ k ψ₀ z‖) volume x

private lemma iteratedFDeriv_comp_const_smul_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c : ℝ) :
    ∀ (k : ℕ) (x : E) (v : Fin k → E),
      iteratedFDeriv ℝ k (fun y ↦ g (c • y)) x v = c ^ k • iteratedFDeriv ℝ k g (c • x) v
  | 0, x, v => by simp
  | k + 1, x, v => by
    by_cases hc : c = 0
    · subst hc
      have hconst : (fun y : E ↦ g ((0 : ℝ) • y)) = fun _ ↦ g 0 := by ext y; simp
      rw [hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp
    · let e : (E [×k]→L[ℝ] F) ≃L[ℝ] (E [×k]→L[ℝ] F) :=
        { toFun := fun m ↦ c ^ k • m
          invFun := fun m ↦ c⁻¹ ^ k • m
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun r m ↦ (smul_comm r (c ^ k) m).symm
          left_inv := fun m ↦ by
            simp [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hc)]
          right_inv := fun m ↦ by
            simp [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hc)]
          continuous_toFun := continuous_const_smul _
          continuous_invFun := continuous_const_smul _ }
      have hfun : iteratedFDeriv ℝ k (fun y ↦ g (c • y)) =
          fun y ↦ e (iteratedFDeriv ℝ k g (c • y)) := by
        ext y w
        exact iteratedFDeriv_comp_const_smul_apply g c k y w
      rw [iteratedFDeriv_succ_apply_left, hfun]
      have he_fderiv : fderiv ℝ (fun y ↦ e (iteratedFDeriv ℝ k g (c • y))) x =
          e.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k g (c • y)) x) :=
        e.comp_fderiv
      rw [he_fderiv, ContinuousLinearMap.comp_apply]
      by_cases hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (c • x)
      · have hfd : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k g (c • y)) x =
            (fderiv ℝ (iteratedFDeriv ℝ k g) (c • x)).comp (c • ContinuousLinearMap.id ℝ E) :=
          (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)).fderiv
        rw [hfd, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
        change (c ^ k • (fderiv ℝ (iteratedFDeriv ℝ k g) (c • x)) (c • v 0)) (Fin.tail v) = _
        rw [map_smul, smul_smul, ← pow_succ]
        simp [iteratedFDeriv_succ_apply_left]
      · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ k g (c • y)) x := by
          intro hdiff
          have hsc : DifferentiableAt ℝ (fun z : E ↦ c⁻¹ • z) (c • x) :=
            differentiableAt_id.const_smul c⁻¹
          have hdiff' : DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ k g (c • y))
              (c⁻¹ • (c • x)) := by
            simpa [smul_smul, inv_mul_cancel₀ hc] using hdiff
          have hcomp : DifferentiableAt ℝ
              (fun z : E ↦ iteratedFDeriv ℝ k g (c • (c⁻¹ • z))) (c • x) :=
            hdiff'.comp (c • x) hsc
          have heq : (fun z : E ↦ iteratedFDeriv ℝ k g (c • (c⁻¹ • z))) =
              iteratedFDeriv ℝ k g := by
            ext z; simp [smul_smul, mul_inv_cancel₀ hc]
          rw [heq] at hcomp
          exact hd hcomp
        rw [iteratedFDeriv_succ_apply_left, fderiv_zero_of_not_differentiableAt hd,
          fderiv_zero_of_not_differentiableAt hnd]
        simp

/-- Scale-covariant derivative bound `‖D^k (dyadicBump j a) x‖ ≤ C_k * (2 ^ j) ^ k`. -/
theorem norm_iteratedFDeriv_dyadicBump_le (d k : ℕ) :
    ∃ C_k : ℝ, 0 ≤ C_k ∧
      ∀ (j : ℕ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
        ‖iteratedFDeriv ℝ k (dyadicBump j a) x‖ ≤ C_k * ((2 : ℝ) ^ j) ^ k := by
  obtain ⟨C_k, hC_k, hbound⟩ := norm_iteratedFDeriv_dyadicBumpZero_le d k
  refine ⟨C_k, hC_k, fun j a x ↦ ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg hC_k (pow_nonneg (by norm_num) _)) fun v ↦ ?_
  rw [dyadicBump_def, iteratedFDeriv_comp_const_smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc
    ((2 : ℝ) ^ j) ^ k * ‖iteratedFDeriv ℝ k (dyadicBumpZero a) ((2 : ℝ) ^ j • x) v‖
        ≤ ((2 : ℝ) ^ j) ^ k * (‖iteratedFDeriv ℝ k (dyadicBumpZero a) ((2 : ℝ) ^ j • x)‖ *
            ∏ i : Fin k, ‖v i‖) :=
          mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (by positivity)
    _ ≤ ((2 : ℝ) ^ j) ^ k * (C_k * ∏ i : Fin k, ‖v i‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbound a _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (by positivity)
    _ = C_k * ((2 : ℝ) ^ j) ^ k * ∏ i : Fin k, ‖v i‖ := by ring

end DyadicPartition

/-! ### 2. Exterior Maximum Principle -/

section ExteriorMaximumPrinciple

private lemma le_of_harmonicOnNhd_compl_closedBall {d : ℕ} (hd : 2 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn u (Metric.ball c R)ᶜ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall c R)ᶜ)
    (htend : Filter.Tendsto u (Filter.cocompact _) (𝓝 0))
    (hsphere : ∀ y ∈ Metric.sphere c R, u y ≤ M) :
    ∀ x ∈ (Metric.ball c R)ᶜ, u x ≤ M := by
  intro x₁ hx₁
  by_contra! hgt
  let ε : ℝ := (u x₁ - M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x ∈ (Metric.ball c R)ᶜ ∧ M + ε ≤ u x}
  have hx₁K : x₁ ∈ K := ⟨hx₁, by dsimp [ε]; linarith⟩
  have hK_closed : IsClosed K := by
    let S_compl : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball c R)ᶜ
    have hpre : IsClosed {x : S_compl | M + ε ≤ S_compl.domRestrict u x} :=
      isClosed_le continuous_const hcont.domRestrict
    exact (isClosed_induced_iff.mp hpre).elim fun F ⟨hF, hFeq⟩ ↦ by
      have hKeq : K = S_compl ∩ F := by
        ext x
        simp only [K, S_compl, Set.mem_ofPred_eq, mem_inter_iff]
        constructor
        · rintro ⟨hx, hux⟩
          have : (⟨x, hx⟩ : S_compl) ∈ {y : S_compl | M + ε ≤ S_compl.domRestrict u y} := hux
          rw [← hFeq] at this
          exact ⟨hx, this⟩
        · rintro ⟨hx, hxF⟩
          have : (⟨x, hx⟩ : S_compl) ∈ (Subtype.val ⁻¹' F : Set S_compl) := hxF
          rw [hFeq] at this
          exact ⟨hx, this⟩
      rw [hKeq]
      exact Metric.isOpen_ball.isClosed_compl.inter hF
  have hK_bdd : Bornology.IsBounded K := by
    have hev : ∀ᶠ x in Filter.cocompact (EuclideanSpace ℝ (Fin d)), u x < M + ε :=
      htend.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp hev
    refine hC_cpt.isBounded.subset fun x hxK ↦ ?_
    by_contra hxC
    exact not_lt_of_ge hxK.2 (hC_sub hxC)
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_cpt.exists_isMaxOn ⟨x₁, hx₁K⟩ (hcont.mono fun _ h ↦ h.1)
  have hx₀_ge : M + ε ≤ u x₀ := hx₀K.2
  have hx₀_not_sphere : x₀ ∉ Metric.sphere c R := fun hsp ↦ by
    have := hsphere x₀ hsp
    linarith
  have hx₀_compl : x₀ ∈ (Metric.closedBall c R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall]
    have hge : R ≤ dist x₀ c := by simpa [mem_compl_iff, mem_ball] using hx₀K.1
    have hne : dist x₀ c ≠ R := fun heq ↦ hx₀_not_sphere (mem_sphere.mpr heq)
    exact not_le.mpr (lt_of_le_of_ne hge hne.symm)
  have hmax_compl : IsMaxOn u (Metric.closedBall c R)ᶜ x₀ := by
    intro y hy
    by_cases hyK : M + ε ≤ u y
    · exact hx₀_max ⟨Set.compl_subset_compl.mpr Metric.ball_subset_closedBall hy, hyK⟩
    · push Not at hyK
      exact le_trans hyK.le hx₀_ge
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (by omega : 1 < d)
  have hconn : IsPreconnected (Metric.closedBall c R)ᶜ :=
    (TauCeti.isPathConnected_compl_closedBall hrank c R).isConnected.isPreconnected
  have hconst := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen
    Metric.isClosed_closedBall.isOpen_compl hx₀_compl hconn hharm hmax_compl
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ c + ((n : ℝ) + R + 1) • v
  have hseq_tend : Filter.Tendsto seq atTop (Filter.cocompact _) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop c ?_
    have hdist_eq : (fun n : ℕ ↦ dist (seq n) c) = fun n : ℕ ↦ (n : ℝ) + R + 1 := by
      ext n
      simp only [seq, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + R + 1)]
    rw [hdist_eq]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have hseq_mem : ∀ n : ℕ, seq n ∈ (Metric.closedBall c R)ᶜ := fun n ↦ by
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_eq : (fun n : ℕ ↦ u (seq n)) = fun _ : ℕ ↦ u x₀ :=
    funext fun n ↦ hconst (hseq_mem n)
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ u (seq n)) atTop (𝓝 0) := htend.comp hseq_tend
  rw [hseq_eq] at hlim0
  have hux₀_zero : u x₀ = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := u x₀)) hlim0
  linarith

/-- **Exterior maximum principle**: for `d ≥ 2`, if `u` is continuous on `(Metric.ball c R)ᶜ`,
harmonic on `(Metric.closedBall c R)ᶜ`, bounded by `M ≥ 0` on `Metric.sphere c R`, and tends to `0`
along the cocompact filter, then `‖u x‖ ≤ M` on all of `(Metric.ball c R)ᶜ`. -/
theorem norm_le_of_harmonicOnNhd_compl_closedBall {d : ℕ} (hd : 2 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn u (Metric.ball c R)ᶜ)
    (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall c R)ᶜ)
    (htend : Filter.Tendsto u (Filter.cocompact _) (𝓝 0))
    (hsphere : ∀ y ∈ Metric.sphere c R, ‖u y‖ ≤ M) :
    ∀ x ∈ (Metric.ball c R)ᶜ, ‖u x‖ ≤ M := by
  have hM : 0 ≤ M := by
    let y₀ : EuclideanSpace ℝ (Fin d) := c + R • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hy₀ : y₀ ∈ Metric.sphere c R := by
      simp [y₀, norm_smul, Real.norm_of_nonneg hR.le]
    exact (norm_nonneg (u y₀)).trans (hsphere y₀ hy₀)
  have htend_neg : Filter.Tendsto (-u) (Filter.cocompact _) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun x ↦ -u x) (Filter.cocompact _) (𝓝 0) := by
      simpa using htend.neg
    exact h1
  have hpos := le_of_harmonicOnNhd_compl_closedBall hd hR hM hcont hharm htend
    fun y hy ↦ (le_abs_self (u y)).trans (by simpa [Real.norm_eq_abs] using hsphere y hy)
  have hneg := le_of_harmonicOnNhd_compl_closedBall hd hR hM hcont.neg hharm.neg htend_neg
    fun y hy ↦ (neg_le_abs (u y)).trans (by simpa [Real.norm_eq_abs] using hsphere y hy)
  intro x hx
  have h1 := hpos x hx
  have h2 : -u x ≤ M := hneg x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1⟩

end ExteriorMaximumPrinciple

/-! ### 3. Vitushkin Localization Operator and Paramonov's Bound -/

section VitushkinOperator

/-- The Vitushkin localization operator `V_ψ f = -(G_d ⋆ (ψ · Δ f))` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def vitushkinLocalization (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  -(TauCeti.newtonianKernel d ⋆ fun y ↦ ψ y * Δ f y)

/-- Definitional unfolding of `PotentialTheory.vitushkinLocalization`. -/
theorem vitushkinLocalization_def (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    vitushkinLocalization d ψ f = -(TauCeti.newtonianKernel d ⋆ fun y ↦ ψ y * Δ f y) :=
  rfl

/-- Pointwise evaluation formula for `PotentialTheory.vitushkinLocalization`. -/
@[simp, grind =]
theorem vitushkinLocalization_apply (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vitushkinLocalization d ψ f x = -((TauCeti.newtonianKernel d ⋆ fun y ↦ ψ y * Δ f y) x) :=
  rfl

private lemma contDiff_laplacian_of_contDiff_add_two {d : ℕ} {n : ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (Δ f) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine ContDiff.sum fun i _ ↦ ?_
  let ev : ((EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![b i, b i]
  exact ev.contDiff.comp (hf.iteratedFDeriv_right (by exact_mod_cast le_rfl))

private lemma continuous_laplacian_of_contDiff_two {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) :=
  (contDiff_laplacian_of_contDiff_add_two (n := 0) (by simpa using hf)).continuous

private lemma tsupport_laplacian_subset {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hlap : Δ f =ᶠ[𝓝 x] Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    filter_upwards [(hzero.iteratedFDeriv ℝ 2)] with y hy
    simp [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, hy]
  have hval : Δ f x = 0 := by
    rw [hlap.eq_of_nhds, laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp
  exact hx hval

/-- For `d ≥ 3`, `vitushkinLocalization d ψ f` is harmonic on `(tsupport ψ)ᶜ`. -/
theorem harmonicOnNhd_vitushkinLocalization {d : ℕ} (hd : 3 ≤ d)
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ)
    (hf : ContDiff ℝ 4 f) :
    InnerProductSpace.HarmonicOnNhd (vitushkinLocalization d ψ f) (tsupport ψ)ᶜ := by
  let _ := hd
  have hlap : ContDiff ℝ 2 (Δ f) :=
    contDiff_laplacian_of_contDiff_add_two (n := 2) (by norm_num at hf ⊢; exact hf)
  have hg : ContDiff ℝ 2 (fun y ↦ ψ y * Δ f y) := hψ.mul hlap
  have hcg : HasCompactSupport (fun y ↦ ψ y * Δ f y) := hcψ.mul_right
  have hsub : (tsupport ψ)ᶜ ⊆ (tsupport (fun y ↦ ψ y * Δ f y))ᶜ :=
    Set.compl_subset_compl.mpr (tsupport_mul_subset_left (f := ψ) (g := Δ f))
  rw [vitushkinLocalization_def]
  exact (TauCeti.harmonicOnNhd_newtonianKernel_convolution hg hcg).neg.mono hsub

/-- For `d ≥ 3`, `vitushkinLocalization d ψ f` decays to `0` along the cocompact filter. -/
theorem tendsto_vitushkinLocalization_cocompact {d : ℕ} (hd : 3 ≤ d)
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hf : ContDiff ℝ 2 f) :
    Filter.Tendsto (vitushkinLocalization d ψ f) (Filter.cocompact _) (𝓝 0) := by
  have _ := hψ
  have _ := hf
  have hcg : HasCompactSupport (fun y ↦ ψ y * Δ f y) := hcψ.mul_right
  rw [vitushkinLocalization_def]
  have h1 : Filter.Tendsto
      (fun x ↦ -((TauCeti.newtonianKernel d ⋆ fun y ↦ ψ y * Δ f y) x))
      (Filter.cocompact _) (𝓝 0) := by
    simpa using (TauCeti.tendsto_newtonianKernel_convolution_cocompact hd hcg).neg
  exact h1

/-- If `tsupport ψ` and `tsupport f` are disjoint, `vitushkinLocalization d ψ f = 0`. -/
theorem vitushkinLocalization_eq_zero_of_disjoint {d : ℕ}
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdisj : Disjoint (tsupport ψ) (tsupport f)) :
    vitushkinLocalization d ψ f = 0 := by
  have hzero : (fun y ↦ ψ y * Δ f y) = 0 := by
    ext y
    by_cases hy : y ∈ tsupport ψ
    · have hnot : y ∉ tsupport (Δ f) := fun hmem ↦
        Set.disjoint_left.mp hdisj hy (tsupport_laplacian_subset f hmem)
      simp [image_eq_zero_of_notMem_tsupport hnot]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [vitushkinLocalization_def, hzero, convolution_zero, neg_zero]

/-- Finite dyadic decomposition `∑ a ∈ S, vitushkinLocalization d (dyadicBump j a) f = f`
whenever `S` includes every level-`j` dilated grid cube whose interior intersects `tsupport f`. -/
theorem sum_vitushkinLocalization_dyadicBump_eq {d : ℕ} (hd : 3 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (hcf : HasCompactSupport f)
    (j : ℕ) {S : Finset (Fin d → ℤ)}
    (hS : ∀ y ∈ tsupport f, ∀ a : Fin d → ℤ,
      y ∈ interior (Metric.dilatedGridCube j a) → a ∈ S) :
    ∑ a ∈ S, vitushkinLocalization d (dyadicBump j a) f = f := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hlap_cont : Continuous (Δ f) := continuous_laplacian_of_contDiff_two hf2
  have hsum_fn : (∑ a ∈ S, fun y ↦ dyadicBump j a y * Δ f y) = Δ f := by
    ext y
    rw [Finset.sum_apply, ← Finset.sum_mul]
    by_cases hy : y ∈ tsupport f
    · rw [sum_dyadicBump_eq_one_of_subset (hS y hy), one_mul]
    · have hnot : y ∉ tsupport (Δ f) := fun hmem ↦ hy (tsupport_laplacian_subset f hmem)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  ext x
  rw [Finset.sum_apply]
  simp_rw [vitushkinLocalization_apply, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  have hint_a (a : Fin d → ℤ) : Integrable
      (fun t ↦ TauCeti.newtonianKernel d t * (dyadicBump j a (x - t) * Δ f (x - t))) := by
    have hcont_prod : Continuous (fun t ↦ dyadicBump j a (x - t) * Δ f (x - t)) :=
      ((contDiff_dyadicBump (k := 0) j a).continuous.mul hlap_cont).comp
        (continuous_const.sub continuous_id)
    have hcpt_prod : HasCompactSupport (fun t ↦ dyadicBump j a (x - t) * Δ f (x - t)) :=
      ((hasCompactSupport_dyadicBump j a).mul_right).comp_homeomorph (Homeomorph.subLeft x)
    simpa [smul_eq_mul, mul_comm] using
      (TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_left_of_hasCompactSupport
        hcont_prod hcpt_prod
  have hS_ind : ∀ T : Finset (Fin d → ℤ),
      Integrable (fun t ↦
        TauCeti.newtonianKernel d t * ((∑ a ∈ T, dyadicBump j a (x - t)) * Δ f (x - t))) ∧
      (∑ a ∈ T, -∫ t, TauCeti.newtonianKernel d t * (dyadicBump j a (x - t) * Δ f (x - t))) =
        -∫ t,
          TauCeti.newtonianKernel d t * ((∑ a ∈ T, dyadicBump j a (x - t)) * Δ f (x - t)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have heq : (fun t ↦ TauCeti.newtonianKernel d t *
          ((∑ b ∈ insert a T, dyadicBump j b (x - t)) * Δ f (x - t))) =
          (fun t ↦ TauCeti.newtonianKernel d t * (dyadicBump j a (x - t) * Δ f (x - t))) +
          (fun t ↦ TauCeti.newtonianKernel d t *
            ((∑ b ∈ T, dyadicBump j b (x - t)) * Δ f (x - t))) := by
        ext t
        simp only [Finset.sum_insert ha, Pi.add_apply]
        ring
      have hint_eq :
          (∫ t, ((fun t ↦ TauCeti.newtonianKernel d t * (dyadicBump j a (x - t) * Δ f (x - t))) +
            (fun t ↦ TauCeti.newtonianKernel d t *
              ((∑ b ∈ T, dyadicBump j b (x - t)) * Δ f (x - t)))) t) =
          (∫ t, TauCeti.newtonianKernel d t * (dyadicBump j a (x - t) * Δ f (x - t))) +
            ∫ t, TauCeti.newtonianKernel d t * ((∑ b ∈ T, dyadicBump j b (x - t)) * Δ f (x - t)) :=
        integral_add (hint_a a) ih.1
      refine ⟨heq ▸ (hint_a a).add ih.1, ?_⟩
      rw [Finset.sum_insert ha, ih.2, heq, hint_eq, neg_add]
  rw [(hS_ind S).2]
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d),
      TauCeti.newtonianKernel d t * ((∑ a ∈ S, dyadicBump j a (x - t)) * Δ f (x - t)) =
        Δ f (x - t) * TauCeti.newtonianKernel d ((x - t) - x) := by
    intro t
    have hval : (∑ a ∈ S, dyadicBump j a (x - t) * Δ f (x - t)) = Δ f (x - t) := by
      simpa [Finset.sum_apply] using congrFun hsum_fn (x - t)
    rw [Finset.sum_mul, hval, TauCeti.newtonianKernel_sub_comm d (x - t) x,
      sub_sub_cancel, mul_comm]
  simp_rw [hpt]
  rw [integral_sub_left_eq_self (fun z ↦ Δ f z * TauCeti.newtonianKernel d (z - x)) volume x,
    TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega) hf2 hcf x, neg_neg]

/-- Canonical finite dyadic decomposition over `Metric.gridCubeDilatedCoverFinset` of `tsupport f`.
-/
theorem sum_vitushkinLocalization_gridCubeDilatedCoverFinset_eq {d : ℕ} (hd : 3 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (hcf : HasCompactSupport f)
    (j : ℕ) :
    ∑ a ∈ Metric.gridCubeDilatedCoverFinset j (tsupport f) hcf.isCompact.isBounded,
      vitushkinLocalization d (dyadicBump j a) f = f := by
  refine sum_vitushkinLocalization_dyadicBump_eq hd hf hcf j fun y hy a hya ↦ ?_
  obtain ⟨b, hyb⟩ := mem_iUnion.mp ((Metric.iUnion_gridCube j).symm ▸ mem_univ y)
  refine Metric.mem_gridCubeDilatedCoverFinset.mpr ⟨b, ⟨y, hyb, hy⟩, ?_⟩
  rw [Metric.mem_gridCubeNeighbors_iff]
  intro i
  rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def, Metric.interior_axisCube] at hya
  obtain ⟨ha1, ha2⟩ := hya i
  obtain ⟨hb1, hb2⟩ := Metric.mem_gridCube.mp hyb i
  have hℓ : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  change (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 < y i at ha1
  change y i < (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 + 2 * 2⁻¹ ^ j at ha2
  have hi1 : a i < b i + 2 := by exact_mod_cast (by nlinarith : (a i : ℝ) < (b i : ℝ) + 2)
  have hi2 : b i < a i + 2 := by exact_mod_cast (by nlinarith : (b i : ℝ) < (a i : ℝ) + 2)
  rw [abs_le]
  omega

private lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y ↦ u y * w y) x v = u x * fderiv ℝ w x v + fderiv ℝ u x v * w x := by
  have hfd : fderiv ℝ (fun y ↦ u y * w y) x = u x • fderiv ℝ w x + w x • fderiv ℝ u x :=
    (hu.hasFDerivAt.mul hw.hasFDerivAt).fderiv
  rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (w x)]

private lemma laplacian_mul_apply {d : ℕ} {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ u y * w y) x =
      Δ u x * w x + 2 * ∑ i : Fin d,
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin d) ℝ i) *
          fderiv ℝ w x (EuclideanSpace.basisFun (Fin d) ℝ i) +
      u x * Δ w x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hdu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hdw : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
  have hduw : ContDiff ℝ 1 (fderiv ℝ fun y ↦ u y * w y) :=
    (hu.mul hw).fderiv_right (m := 1) (by norm_num)
  have happ {F : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
      (hF : Differentiable ℝ F) (z v : EuclideanSpace ℝ (Fin d)) :
      (fderiv ℝ F z v) v = fderiv ℝ (fun y ↦ F y v) z v := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv
    change (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ F z v) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ F) z v
    rw [h1, ContinuousLinearMap.comp_apply]
  have hterm (i : Fin d) :
      iteratedFDeriv ℝ 2 (fun y ↦ u y * w y) x ![b i, b i] =
        iteratedFDeriv ℝ 2 u x ![b i, b i] * w x +
          2 * (fderiv ℝ u x (b i) * fderiv ℝ w x (b i)) +
          u x * iteratedFDeriv ℝ 2 w x ![b i, b i] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      happ (hduw.differentiable one_ne_zero),
      happ (hdu.differentiable one_ne_zero),
      happ (hdw.differentiable one_ne_zero)]
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ u z * w z) y (b i)) =
        fun y ↦ u y * fderiv ℝ w y (b i) + fderiv ℝ u y (b i) * w y :=
      funext fun y ↦ fderiv_mul_apply ((hu1.differentiable one_ne_zero) y)
        ((hw1.differentiable one_ne_zero) y) (b i)
    rw [h1]
    have hdu_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
      ((hdu.differentiable one_ne_zero x).clm_apply (differentiableAt_const (b i)))
    have hdw_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y (b i)) x :=
      ((hdw.differentiable one_ne_zero x).clm_apply (differentiableAt_const (b i)))
    have hadd : fderiv ℝ (fun y ↦ u y * fderiv ℝ w y (b i) + fderiv ℝ u y (b i) * w y) x (b i) =
        fderiv ℝ (fun y ↦ u y * fderiv ℝ w y (b i)) x (b i) +
          fderiv ℝ (fun y ↦ fderiv ℝ u y (b i) * w y) x (b i) := by
      have hd1 : HasFDerivAt (fun y ↦ u y * fderiv ℝ w y (b i)) _ x :=
        (hu1.differentiable one_ne_zero x).hasFDerivAt.mul hdw_i.hasFDerivAt
      have hd2 : HasFDerivAt (fun y ↦ fderiv ℝ u y (b i) * w y) _ x :=
        hdu_i.hasFDerivAt.mul (hw1.differentiable one_ne_zero x).hasFDerivAt
      have hadd_fd : fderiv ℝ (fun y ↦ u y * fderiv ℝ w y (b i) + fderiv ℝ u y (b i) * w y) x =
          _ := (hd1.add hd2).fderiv
      rw [hadd_fd, hd1.fderiv, hd2.fderiv, add_apply]
    rw [hadd, fderiv_mul_apply (hu1.differentiable one_ne_zero x) hdw_i (b i),
      fderiv_mul_apply hdu_i (hw1.differentiable one_ne_zero x) (b i)]
    ring
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, hterm, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma integral_newtonianKernel_sub_mul_fderiv_eq_neg {d : ℕ} (_hd : 3 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g)
    (t v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, TauCeti.newtonianKernel d (y - t) * fderiv ℝ g y v =
      -∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) v * g y := by
  let g_t : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ g (z + t)
  have hgt_cd : ContDiff ℝ 1 g_t := hg.comp (contDiff_id.add contDiff_const)
  have hgt_cpt : HasCompactSupport g_t := hcg.comp_homeomorph (Homeomorph.addRight t)
  have hibp := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hgt_cd hgt_cpt v
  have hfd : ∀ z, fderiv ℝ g_t z v = fderiv ℝ g (z + t) v := fun z ↦ by
    have h1 := ((hg.differentiable one_ne_zero (z + t)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const t)).fderiv
    change fderiv ℝ (g ∘ fun w ↦ id w + t) z v = _
    rw [h1]
    simp
  simp_rw [hfd] at hibp
  have hL : ∫ z, TauCeti.newtonianKernel d z * fderiv ℝ g (z + t) v =
      ∫ y, TauCeti.newtonianKernel d (y - t) * fderiv ℝ g y v := by
    rw [← integral_add_right_eq_self (fun z ↦ TauCeti.newtonianKernel d z * fderiv ℝ g (z + t) v)
      (-t)]
    simp [sub_eq_add_neg]
  have hR : ∫ z, fderiv ℝ (TauCeti.newtonianKernel d) z v * g (z + t) =
      ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) v * g y := by
    rw [← integral_add_right_eq_self
      (fun z ↦ fderiv ℝ (TauCeti.newtonianKernel d) z v * g (z + t)) (-t)]
    simp [sub_eq_add_neg]
  rw [← hL, ← hR]
  exact hibp

private lemma vitushkinLocalization_eq_paramonov_integral {d : ℕ} (hd : 3 ≤ d)
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ)
    (hf : ContDiff ℝ 2 f) (t : EuclideanSpace ℝ (Fin d)) :
    vitushkinLocalization d ψ f t =
      -(∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)) -
        2 * ∑ i : Fin d,
          ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t)
            (EuclideanSpace.basisFun (Fin d) ℝ i) *
            (fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin d) ℝ i) * (f y - f t)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y - f t
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hw : ContDiff ℝ 2 w := hf.sub contDiff_const
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hfdw : ∀ y v, fderiv ℝ w y v = fderiv ℝ f y v := fun y v ↦ by
    have h1 := ((hf1.differentiable one_ne_zero y).hasFDerivAt.sub_const (f t)).fderiv
    change fderiv ℝ (fun z ↦ f z - f t) y v = _
    rw [h1]
  have hΔw : Δ w = Δ f := by
    have hdw1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
    have hdf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    have happ {F : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
        (hF : Differentiable ℝ F) (z v : EuclideanSpace ℝ (Fin d)) :
        (fderiv ℝ F z v) v = fderiv ℝ (fun y ↦ F y v) z v := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv
      change (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ F z v) =
        fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ F) z v
      rw [h1, ContinuousLinearMap.comp_apply]
    ext y
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis w b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      happ (hdw1.differentiable one_ne_zero),
      happ (hdf1.differentiable one_ne_zero)]
    have hfun : (fun z ↦ fderiv ℝ w z (b i)) = fun z ↦ fderiv ℝ f z (b i) :=
      funext fun z ↦ hfdw z (b i)
    rw [hfun]
  have hg_fund : ∫ y, Δ (fun z ↦ ψ z * w z) y * TauCeti.newtonianKernel d (y - t) = 0 := by
    rw [TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
      (hψ.mul hw) hcψ.mul_right t]
    simp [w]
  have hexp : ∀ y, Δ (fun z ↦ ψ z * w z) y * TauCeti.newtonianKernel d (y - t) =
      Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t) +
        (2 * ∑ i : Fin d,
          fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) +
          ψ y * Δ f y * TauCeti.newtonianKernel d (y - t)) := fun y ↦ by
    rw [laplacian_mul_apply hψ hw y, hΔw]
    simp_rw [hfdw]
    dsimp [w]
    rw [add_mul, add_mul, mul_assoc (2 : ℝ), Finset.sum_mul, Finset.mul_sum]
    ring
  have hint_prod (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg_c : Continuous g)
      (hg_k : HasCompactSupport g) :
      Integrable (fun y ↦ g y * TauCeti.newtonianKernel d (y - t)) := by
    have h1 :=
      ((TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_left_of_hasCompactSupport
        (hg_c.comp (continuous_id.add continuous_const))
        (hg_k.comp_homeomorph (Homeomorph.addRight t))).comp_sub_right t
    simpa [sub_add_cancel, smul_eq_mul] using h1
  have hint1 : Integrable (fun y ↦ Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)) := by
    have hcont : Continuous (fun y ↦ Δ ψ y * (f y - f t)) :=
      (continuous_laplacian_of_contDiff_two hψ).mul hw.continuous
    have hcpt : HasCompactSupport (fun y ↦ Δ ψ y * (f y - f t)) :=
      (HasCompactSupport.of_support_subset_isCompact hcψ.isCompact
        ((subset_tsupport _).trans (tsupport_laplacian_subset ψ))).mul_right
    exact hint_prod _ hcont hcpt
  have hint2 (i : Fin d) : Integrable
      (fun y ↦ fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t)) := by
    have hcont : Continuous (fun y ↦ fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i)) :=
      ((hψ.continuous_fderiv two_ne_zero).clm_apply continuous_const).mul
        ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_const)
    have hcpt : HasCompactSupport (fun y ↦ fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i)) :=
      ((hcψ.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) rfl).mul_right
    exact hint_prod _ hcont hcpt
  have hint3 : Integrable (fun y ↦ ψ y * Δ f y * TauCeti.newtonianKernel d (y - t)) := by
    have hcont : Continuous (fun y ↦ ψ y * Δ f y) :=
      hψ.continuous.mul (continuous_laplacian_of_contDiff_two hf)
    have hcpt : HasCompactSupport (fun y ↦ ψ y * Δ f y) := hcψ.mul_right
    exact hint_prod _ hcont hcpt
  simp_rw [hexp] at hg_fund
  have hint_sum_aux : ∀ s : Finset (Fin d),
      Integrable (fun y ↦ ∑ i ∈ s,
        fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t)) ∧
      (∫ y, ∑ i ∈ s,
        fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t)) =
        ∑ i ∈ s, ∫ y,
          fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(hint2 i).add ih.1, by rw [integral_add (hint2 i) ih.1, ih.2]⟩
  obtain ⟨hint_sum, hint_sum_eq⟩ := hint_sum_aux Finset.univ
  have hsplit1 :
      (∫ y, (Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t) +
        (2 * ∑ i, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) +
          ψ y * Δ f y * TauCeti.newtonianKernel d (y - t)))) =
      (∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)) +
        ∫ y, (2 * ∑ i, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) +
          ψ y * Δ f y * TauCeti.newtonianKernel d (y - t)) :=
    integral_add hint1 ((hint_sum.const_mul 2).add hint3)
  have hsplit2 :
      (∫ y, (2 * ∑ i, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) +
        ψ y * Δ f y * TauCeti.newtonianKernel d (y - t))) =
      (∫ y, 2 * ∑ i, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t)) +
        ∫ y, ψ y * Δ f y * TauCeti.newtonianKernel d (y - t) :=
    integral_add (hint_sum.const_mul 2) hint3
  have hsplit3 :
      (∫ y, 2 * ∑ i, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t)) =
      2 * ∑ i,
        ∫ y, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) := by
    rw [← hint_sum_eq]
    exact integral_const_mul (2 : ℝ) _
  rw [hsplit1, hsplit2, hsplit3] at hg_fund
  have hmain : ∫ y, ψ y * Δ f y * TauCeti.newtonianKernel d (y - t) =
      -(∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)) -
        2 * ∑ i : Fin d,
          ∫ y, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) := by
    linarith
  have hibp_sum :
      (∑ i : Fin d,
        ∫ y, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t)) =
      -(∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)) -
        ∑ i : Fin d,
          ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
            (fderiv ℝ ψ y (b i) * (f y - f t)) := by
    have hint_a (i : Fin d) : Integrable (fun y ↦
        fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
          TauCeti.newtonianKernel d (y - t)) := by
      have hψi : ContDiff ℝ 1 (fun z ↦ fderiv ℝ ψ z (b i)) :=
        (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hcont : Continuous (fun y ↦
          fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t)) :=
        ((hψi.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hw.continuous
      have hcpt : HasCompactSupport (fun y ↦
          fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t)) :=
        (((hcψ.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) rfl).fderiv ℝ |>.comp_left
          (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) rfl).mul_right
      exact hint_prod _ hcont hcpt
    have hint_a_sum :
        (∑ i : Fin d,
          ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
            TauCeti.newtonianKernel d (y - t)) =
        ∫ y, ∑ i : Fin d,
          fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
            TauCeti.newtonianKernel d (y - t) := by
      suffices ∀ s : Finset (Fin d),
          Integrable (fun y ↦ ∑ i ∈ s,
            fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
              TauCeti.newtonianKernel d (y - t)) ∧
          (∑ i ∈ s,
            ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
              TauCeti.newtonianKernel d (y - t)) =
            ∫ y, ∑ i ∈ s,
              fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
                TauCeti.newtonianKernel d (y - t) from (this Finset.univ).2
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ⟨(hint_a i).add ih.1, by rw [ih.2, integral_add (hint_a i) ih.1]⟩
    have hterm_ibp (i : Fin d) :
        ∫ y, fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) =
          -(∫ y, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
              TauCeti.newtonianKernel d (y - t)) -
            ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
              (fderiv ℝ ψ y (b i) * (f y - f t)) := by
      let hi : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ ψ y (b i) * (f y - f t)
      have hψi : ContDiff ℝ 1 (fun z ↦ fderiv ℝ ψ z (b i)) :=
        (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hhi_cd : ContDiff ℝ 1 hi := hψi.mul hw1
      have hhi_cpt : HasCompactSupport hi :=
        ((hcψ.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) rfl).mul_right
      have hibp := integral_newtonianKernel_sub_mul_fderiv_eq_neg hd hhi_cd hhi_cpt t (b i)
      have hfd_hi : ∀ y, TauCeti.newtonianKernel d (y - t) * fderiv ℝ hi y (b i) =
          fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y (b i) * (f y - f t) *
            TauCeti.newtonianKernel d (y - t) +
          fderiv ℝ ψ y (b i) * fderiv ℝ f y (b i) * TauCeti.newtonianKernel d (y - t) := fun y ↦ by
        rw [fderiv_mul_apply (hψi.differentiable one_ne_zero y)
          (hw1.differentiable one_ne_zero y) (b i), hfdw]
        ring
      simp_rw [hfd_hi] at hibp
      rw [integral_add (hint_a i) (hint2 i)] at hibp
      linarith
    simp_rw [hterm_ibp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    rw [hint_a_sum]
    refine congr_arg
      (fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦ -∫ y, g y)
      (funext fun y ↦ ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
    have hfd_eval : fderiv ℝ (fun z ↦ fderiv ℝ ψ z (b i)) y =
        (ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp y hψ1.hasFDerivAt).fderiv
    rw [hfd_eval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  simp only [vitushkinLocalization_apply, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  have hconv_eq : ∫ t₁, TauCeti.newtonianKernel d t₁ * (ψ (t - t₁) * Δ f (t - t₁)) =
      ∫ y, ψ y * Δ f y * TauCeti.newtonianKernel d (y - t) := by
    have hpt : ∀ t₁ : EuclideanSpace ℝ (Fin d),
        TauCeti.newtonianKernel d t₁ * (ψ (t - t₁) * Δ f (t - t₁)) =
          ψ (t - t₁) * Δ f (t - t₁) * TauCeti.newtonianKernel d ((t - t₁) - t) := by
      intro t₁
      rw [TauCeti.newtonianKernel_sub_comm d (t - t₁) t, sub_sub_cancel, mul_comm]
    simp_rw [hpt]
    exact integral_sub_left_eq_self
      (fun z ↦ ψ z * Δ f z * TauCeti.newtonianKernel d (z - t)) volume t
  rw [hconv_eq, hmain, hibp_sum]
  ring

/-- **Paramonov's uniform supremum estimate**: for `d ≥ 3`, there exists a dimensional constant
`C_d > 0` such that for every modulus of continuity `ω`, every `ω`-Lipschitz function
`f ∈ C^4_c(ℝ^d)`, every dyadic scale `j`, every lattice index `a`, and every `t ∈ ℝ^d`,
`‖vitushkinLocalization d (dyadicBump j a) f t‖ ≤ C_d * modulusLipSeminorm ω f * ω (2⁻¹ ^ j)`. -/
theorem exists_norm_vitushkinLocalization_dyadicBump_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 4 f → HasCompactSupport f →
        Metric.IsModulusLipschitz ω f →
      ∀ (j : ℕ) (a : Fin d → ℤ) (t : EuclideanSpace ℝ (Fin d)),
        ‖vitushkinLocalization d (dyadicBump j a) f t‖ ≤
          C_d * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := norm_iteratedFDeriv_dyadicBump_le d 1
  obtain ⟨C₂, hC₂, hbound₂⟩ := norm_iteratedFDeriv_dyadicBump_le d 2
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
    rw [finrank_euclideanSpace_fin]
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_d : 0 < ω_d := TauCeti.volume_real_unitBall_pos d
  let cG : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * ω_d)⁻¹
  let cdG : ℝ := ((d : ℝ) * ω_d)⁻¹
  have hcG : 0 < cG := by
    have : 0 < (d : ℝ) - 2 := by linarith
    positivity
  have hcdG : 0 < cdG := by positivity
  let A : ℝ := 4 * Real.sqrt d + 1
  have hA : 1 ≤ A := by
    have : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    dsimp [A]; linarith
  let M_ω : ℝ := max 1 A
  let C_d : ℝ :=
    M_ω * ((d : ℝ) * C₂ * cG * ((d : ℝ) * ω_d * (A ^ 2 / 2)) +
      2 * (d : ℝ) * C₁ * cdG * ((d : ℝ) * ω_d * A)) + 1
  have hC_d : 0 < C_d := by positivity
  refine ⟨C_d, hC_d, fun ω hω f hf _ hf_lip j a ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := dyadicBump j a
  let c : EuclideanSpace ℝ (Fin d) := Metric.gridCubeCenter j a
  let R₀ : ℝ := 2 * Real.sqrt d * 2⁻¹ ^ j
  have hR₀ : 0 < R₀ := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hsupp_R₀ : tsupport ψ ⊆ Metric.closedBall c R₀ := by
    intro y hy
    rw [mem_closedBall]
    exact Metric.dist_le_two_mul_sqrt_mul_of_mem_dilatedGridCube
      (subset_closure (interior_subset
        (tsupport_dyadicBump_subset_interior_dilatedGridCube j a hy)))
      (subset_closure (Metric.gridCubeCenter_mem_gridCube j a))
  let B : ℝ := C_d * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC_d.le (Metric.modulusLipSeminorm_nonneg ω f))
      (hω.nonneg (by positivity))
  have hball_bound : ∀ t ∈ Metric.closedBall c R₀, ‖vitushkinLocalization d ψ f t‖ ≤ B := by
    intro t ht
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let R₂ : ℝ := A * 2⁻¹ ^ j
    have hR₂ : 0 < R₂ := by positivity
    have hsupp_R₂ : tsupport ψ ⊆ Metric.ball t R₂ := by
      intro y hy
      rw [mem_ball]
      have hyc : dist y c ≤ R₀ := mem_closedBall.mp (hsupp_R₀ hy)
      have htc : dist t c ≤ R₀ := mem_closedBall.mp ht
      have htri : dist y t ≤ 2 * R₀ := by
        calc
          dist y t ≤ dist y c + dist c t := dist_triangle y c t
          _ = dist y c + dist t c := by rw [dist_comm c t]
          _ ≤ R₀ + R₀ := add_le_add hyc htc
          _ = 2 * R₀ := by ring
      have hlt : 2 * R₀ < R₂ := by
        have hpow : (0 : ℝ) < 2⁻¹ ^ j := by positivity
        dsimp [R₂, A, R₀]
        nlinarith
      exact htri.trans_lt hlt
    have hf_diff_ball : ∀ y ∈ Metric.ball t R₂,
        |f y - f t| ≤ Metric.modulusLipSeminorm ω f * M_ω * ω (2⁻¹ ^ j) := by
      intro y hy
      have hdist : dist y t ≤ A * 2⁻¹ ^ j := (mem_ball.mp hy).le
      have hω1 : ω (dist y t) ≤ ω (A * 2⁻¹ ^ j) :=
        hω.monotoneOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (by positivity)) hdist
      have hω2 : ω (A * 2⁻¹ ^ j) ≤ M_ω * ω (2⁻¹ ^ j) :=
        hω.le_max_one_mul (by positivity) (by positivity)
      calc
        |f y - f t| = dist (f y) (f t) := (Real.dist_eq _ _).symm
        _ ≤ Metric.modulusLipSeminorm ω f * ω (dist y t) :=
              Metric.dist_le_modulusLipSeminorm_mul hf_lip y t
        _ ≤ Metric.modulusLipSeminorm ω f * (M_ω * ω (2⁻¹ ^ j)) :=
              mul_le_mul_of_nonneg_left (hω1.trans hω2) (Metric.modulusLipSeminorm_nonneg ω f)
        _ = Metric.modulusLipSeminorm ω f * M_ω * ω (2⁻¹ ^ j) := by ring
    have hψ1_bound : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
        |fderiv ℝ ψ y (b i)| ≤ C₁ * (2 : ℝ) ^ j := by
      intro i y
      rw [← Real.norm_eq_abs, ← iteratedFDeriv_one_apply (m := fun _ ↦ b i)]
      calc
        ‖iteratedFDeriv ℝ 1 ψ y (fun _ ↦ b i)‖
            ≤ ‖iteratedFDeriv ℝ 1 ψ y‖ * ∏ _ : Fin 1, ‖b i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 ψ y‖ := by simp [b]
        _ ≤ C₁ * ((2 : ℝ) ^ j) ^ 1 := hbound₁ j a y
        _ = C₁ * (2 : ℝ) ^ j := by ring
    have hΔψ_bound : ∀ y : EuclideanSpace ℝ (Fin d),
        |Δ ψ y| ≤ (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 := by
      intro y
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b, ← Real.norm_eq_abs]
      calc
        ‖∑ i : Fin d, iteratedFDeriv ℝ 2 ψ y ![b i, b i]‖
            ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ 2 ψ y ![b i, b i]‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, C₂ * ((2 : ℝ) ^ j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              calc
                ‖iteratedFDeriv ℝ 2 ψ y ![b i, b i]‖
                    ≤ ‖iteratedFDeriv ℝ 2 ψ y‖ * ∏ k : Fin 2, ‖(![b i, b i] : Fin 2 → _) k‖ :=
                      ContinuousMultilinearMap.le_opNorm _ _
                _ = ‖iteratedFDeriv ℝ 2 ψ y‖ := by simp [Fin.prod_univ_two, b]
                _ ≤ C₂ * ((2 : ℝ) ^ j) ^ 2 := hbound₂ j a y
        _ = (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 := by simp [mul_assoc]
    have hscale1 : (2 : ℝ) ^ j * R₂ = A := by
      dsimp [R₂]
      rw [mul_comm A, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    have hscale2 : ((2 : ℝ) ^ j) ^ 2 * R₂ ^ 2 = A ^ 2 := by
      rw [← mul_pow, hscale1]
    have hint_rpow2 : ∫ y in Metric.ball t R₂, ‖t - y‖ ^ (2 - (d : ℝ)) =
        (d : ℝ) * ω_d * (R₂ ^ 2 / 2) := by
      have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) := by
        rw [hfin]; linarith
      rw [TauCeti.integral_norm_sub_rpow_ball hs hR₂.le t, hfin]
      have hexp : (d : ℝ) + (2 - (d : ℝ)) = 2 := by ring
      rw [hexp, Real.rpow_two]
    have hint_rpow1 : ∫ y in Metric.ball t R₂, ‖t - y‖ ^ (1 - (d : ℝ)) =
        (d : ℝ) * ω_d * R₂ := by
      have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 1 - (d : ℝ) := by
        rw [hfin]; linarith
      rw [TauCeti.integral_norm_sub_rpow_ball hs hR₂.le t, hfin]
      have hexp : (d : ℝ) + (1 - (d : ℝ)) = 1 := by ring
      rw [hexp, Real.rpow_one, div_one]
    let L_val : ℝ := Metric.modulusLipSeminorm ω f
    have hL_nn : 0 ≤ L_val := Metric.modulusLipSeminorm_nonneg ω f
    have hω_nn : 0 ≤ ω (2⁻¹ ^ j) := hω.nonneg (by positivity)
    have hterm1 :
        ‖∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)‖ ≤
          M_ω * ((d : ℝ) * C₂ * cG * ((d : ℝ) * ω_d * (A ^ 2 / 2))) *
            L_val * ω (2⁻¹ ^ j) := by
      let K₁ : ℝ := (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 * (L_val * M_ω * ω (2⁻¹ ^ j)) * cG
      have hK₁ : 0 ≤ K₁ := by positivity
      have heq_set : ∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t) =
          ∫ y in Metric.ball t R₂, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t) := by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Metric.ball t R₂
        · simp [hy]
        · have hy_not : y ∉ tsupport ψ := fun hmem ↦ hy (hsupp_R₂ hmem)
          have hy_lap : y ∉ tsupport (Δ ψ) := fun hmem ↦ hy_not (tsupport_laplacian_subset ψ hmem)
          simp [hy, image_eq_zero_of_notMem_tsupport hy_lap]
      rw [heq_set]
      have hint_dom : IntegrableOn (fun y ↦ K₁ * ‖t - y‖ ^ (2 - (d : ℝ))) (Metric.ball t R₂) := by
        have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) := by
          rw [hfin]; linarith
        exact (TauCeti.integrableOn_norm_sub_rpow_ball hs t).const_mul K₁
      calc
        ‖∫ y in Metric.ball t R₂, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)‖
            ≤ ∫ y in Metric.ball t R₂, K₁ * ‖t - y‖ ^ (2 - (d : ℝ)) := by
              refine norm_integral_le_of_norm_le hint_dom ?_
              filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
              rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                TauCeti.newtonianKernel_sub_comm d y t, TauCeti.newtonianKernel_def,
                Real.norm_of_nonneg (mul_nonneg hcG.le (Real.rpow_nonneg (norm_nonneg _) _))]
              have h1 := hΔψ_bound y
              have h2 := hf_diff_ball y hy
              dsimp [K₁]
              calc
                |Δ ψ y| * |f y - f t| * (cG * ‖t - y‖ ^ (2 - (d : ℝ)))
                    ≤ ((d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2) *
                        (L_val * M_ω * ω (2⁻¹ ^ j)) * (cG * ‖t - y‖ ^ (2 - (d : ℝ))) := by
                      gcongr
                _ = (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 * (L_val * M_ω * ω (2⁻¹ ^ j)) *
                      cG * ‖t - y‖ ^ (2 - (d : ℝ)) := by ring
        _ = K₁ * ∫ y in Metric.ball t R₂, ‖t - y‖ ^ (2 - (d : ℝ)) := integral_const_mul _ _
        _ = M_ω * ((d : ℝ) * C₂ * cG * ((d : ℝ) * ω_d * (A ^ 2 / 2))) *
              L_val * ω (2⁻¹ ^ j) := by
              rw [hint_rpow2]
              dsimp [K₁]
              calc
                (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 * (L_val * M_ω * ω (2⁻¹ ^ j)) * cG *
                    ((d : ℝ) * ω_d * (R₂ ^ 2 / 2))
                    = M_ω * ((d : ℝ) * C₂ * cG * ((d : ℝ) * ω_d *
                        ((((2 : ℝ) ^ j) ^ 2 * R₂ ^ 2) / 2))) * L_val * ω (2⁻¹ ^ j) := by ring
                _ = M_ω * ((d : ℝ) * C₂ * cG * ((d : ℝ) * ω_d * (A ^ 2 / 2))) *
                      L_val * ω (2⁻¹ ^ j) := by rw [hscale2]
    have hterm2 (i : Fin d) :
        ‖∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
            (fderiv ℝ ψ y (b i) * (f y - f t))‖ ≤
          M_ω * (C₁ * cdG * ((d : ℝ) * ω_d * A)) * L_val * ω (2⁻¹ ^ j) := by
      let K₂ : ℝ := cdG * (C₁ * (2 : ℝ) ^ j) * (L_val * M_ω * ω (2⁻¹ ^ j))
      have hK₂ : 0 ≤ K₂ := by positivity
      have heq_set :
          ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
              (fderiv ℝ ψ y (b i) * (f y - f t)) =
            ∫ y in Metric.ball t R₂, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
              (fderiv ℝ ψ y (b i) * (f y - f t)) := by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Metric.ball t R₂
        · simp [hy]
        · have hy_not : y ∉ tsupport ψ := fun hmem ↦ hy (hsupp_R₂ hmem)
          have hψ_zero : fderiv ℝ ψ y (b i) = 0 := by
            have hzero : ψ =ᶠ[𝓝 y] 0 := by
              filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy_not] with z hz
              exact image_eq_zero_of_notMem_tsupport hz
            rw [hzero.fderiv_eq]
            simp
          simp [hy, hψ_zero]
      rw [heq_set]
      have hint_dom : IntegrableOn (fun y ↦ K₂ * ‖t - y‖ ^ (1 - (d : ℝ))) (Metric.ball t R₂) := by
        have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 1 - (d : ℝ) := by
          rw [hfin]; linarith
        exact (TauCeti.integrableOn_norm_sub_rpow_ball hs t).const_mul K₂
      calc
        ‖∫ y in Metric.ball t R₂, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
            (fderiv ℝ ψ y (b i) * (f y - f t))‖
            ≤ ∫ y in Metric.ball t R₂, K₂ * ‖t - y‖ ^ (1 - (d : ℝ)) := by
              have hne_ae : ∀ᵐ y ∂(volume.restrict (Metric.ball t R₂)), y ≠ t := by
                have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
                  Module.nontrivial_of_finrank_pos
                    (by rw [finrank_euclideanSpace, Fintype.card_fin]; omega)
                rw [ae_iff]
                push Not
                exact measure_mono_null (fun y hy ↦ by simpa using hy) (measure_singleton t)
              refine norm_integral_le_of_norm_le hint_dom ?_
              filter_upwards [ae_restrict_mem measurableSet_ball, hne_ae] with y hy hne
              have hyt : y - t ≠ 0 := sub_ne_zero.mpr hne
              rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              have hfdG : ‖fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i)‖ ≤
                  cdG * ‖t - y‖ ^ (1 - (d : ℝ)) := by
                calc
                  ‖fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i)‖
                      ≤ ‖fderiv ℝ (TauCeti.newtonianKernel d) (y - t)‖ * ‖b i‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                  _ = cdG * ‖y - t‖ ^ (1 - (d : ℝ)) := by
                        rw [TauCeti.norm_fderiv_newtonianKernel d (by omega) hyt]
                        simp [b, cdG, ω_d]
                  _ = cdG * ‖t - y‖ ^ (1 - (d : ℝ)) := by rw [norm_sub_rev]
              have h1 := hψ1_bound i y
              have h2 := hf_diff_ball y hy
              dsimp [K₂]
              calc
                ‖fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i)‖ *
                    (|fderiv ℝ ψ y (b i)| * |f y - f t|)
                    ≤ (cdG * ‖t - y‖ ^ (1 - (d : ℝ))) *
                        ((C₁ * (2 : ℝ) ^ j) * (L_val * M_ω * ω (2⁻¹ ^ j))) := by
                      gcongr
                _ = cdG * (C₁ * (2 : ℝ) ^ j) * (L_val * M_ω * ω (2⁻¹ ^ j)) *
                      ‖t - y‖ ^ (1 - (d : ℝ)) := by ring
        _ = K₂ * ∫ y in Metric.ball t R₂, ‖t - y‖ ^ (1 - (d : ℝ)) := integral_const_mul _ _
        _ = M_ω * (C₁ * cdG * ((d : ℝ) * ω_d * A)) * L_val * ω (2⁻¹ ^ j) := by
              rw [hint_rpow1]
              dsimp [K₂]
              calc
                cdG * (C₁ * (2 : ℝ) ^ j) * (L_val * M_ω * ω (2⁻¹ ^ j)) * ((d : ℝ) * ω_d * R₂)
                    = M_ω * (C₁ * cdG * ((d : ℝ) * ω_d * ((2 : ℝ) ^ j * R₂))) *
                        L_val * ω (2⁻¹ ^ j) := by ring
                _ = M_ω * (C₁ * cdG * ((d : ℝ) * ω_d * A)) * L_val * ω (2⁻¹ ^ j) := by
                      rw [hscale1]
    rw [vitushkinLocalization_eq_paramonov_integral hd
      (contDiff_dyadicBump j a) (hasCompactSupport_dyadicBump j a) (hf.of_le (by norm_num)) t]
    calc
      ‖-(∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t)) -
          2 * ∑ i : Fin d,
            ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
              (fderiv ℝ ψ y (b i) * (f y - f t))‖
          ≤ ‖-(∫ y, Δ ψ y * (f y - f t) * TauCeti.newtonianKernel d (y - t))‖ +
              ‖2 * ∑ i : Fin d,
                ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (y - t) (b i) *
                  (fderiv ℝ ψ y (b i) * (f y - f t))‖ := norm_sub_le _ _
      _ ≤ M_ω * ((d : ℝ) * C₂ * cG * ((d : ℝ) * ω_d * (A ^ 2 / 2))) *
              L_val * ω (2⁻¹ ^ j) +
            2 * ∑ _i : Fin d,
              M_ω * (C₁ * cdG * ((d : ℝ) * ω_d * A)) * L_val * ω (2⁻¹ ^ j) := by
            rw [norm_neg]
            refine add_le_add hterm1 ?_
            rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
            exact mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm2 i)) (by norm_num)
      _ ≤ B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [B, C_d, L_val]
            have : 0 ≤ Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) :=
              mul_nonneg (Metric.modulusLipSeminorm_nonneg ω f) hω_nn
            nlinarith
  intro t
  by_cases ht : t ∈ Metric.ball c R₀
  · exact hball_bound t (Metric.ball_subset_closedBall ht)
  · have hharm_compl : InnerProductSpace.HarmonicOnNhd (vitushkinLocalization d ψ f)
        (Metric.closedBall c R₀)ᶜ :=
      (harmonicOnNhd_vitushkinLocalization hd (contDiff_dyadicBump j a)
        (hasCompactSupport_dyadicBump j a) hf).mono (Set.compl_subset_compl.mpr hsupp_R₀)
    have hcont_compl : ContinuousOn (vitushkinLocalization d ψ f) (Metric.ball c R₀)ᶜ := by
      rw [vitushkinLocalization_def]
      exact ((TauCeti.contDiff_newtonianKernel_convolution
        ((contDiff_dyadicBump (k := (2 : ℕ∞)) j a).mul
          (contDiff_laplacian_of_contDiff_add_two (n := 2) (by norm_num at hf ⊢; exact hf)))
        (hasCompactSupport_dyadicBump j a).mul_right).neg.continuous).continuousOn
    exact norm_le_of_harmonicOnNhd_compl_closedBall (by omega) hR₀
      hcont_compl hharm_compl
      (tendsto_vitushkinLocalization_cocompact hd (contDiff_dyadicBump (k := 1) j a).continuous
        (hasCompactSupport_dyadicBump j a) (hf.of_le (by norm_num)))
      (fun y hy ↦ hball_bound y (Metric.sphere_subset_closedBall hy)) t ht

end VitushkinOperator

end PotentialTheory

end
