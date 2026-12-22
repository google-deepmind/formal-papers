/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RadialPoisson.Disk
public import PaperLib.Analysis.Complex.RadialPoisson.SeparateAnalytic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Two-Variable Bidisc Radial-Limit and Slice-Wise Disc Algebras

Develops the two-variable radial-limit Hardy algebra $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$ and
slice-wise disc algebra $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$ on $\overline{\mathbb{D}}^2$,
with Osgood coordinate-slice characterizations, distinguished-boundary uniqueness and supremum
norm on $\mathbb{T}^2$, iterated-limit Borel measurability of boundary traces, radial dilation
smoothing, the 2D rotation-invariant Poisson integral formula on $(0, 2\pi]^2$, and witnesses.

## Main declarations
* `Complex.openUnitDiskSq`, `Complex.closedUnitDiskSq`, `Complex.closedDiskTwoZeroExtend`,
  `Complex.scaleClosedUnitDisk`, `Complex.radialScaleClosedDisk`.
* `Complex.MemDiskRadialTwo`, `Complex.memDiskRadialTwo_iff_separately`,
  `Complex.DiskRadialTwoAlg`, `Complex.eq_of_eqOn_ball_diskRadialTwo`,
  `Complex.eq_of_eqOn_circle_of_separately_memDiskRadial`,
  `Complex.eq_of_eqOn_circle_diskRadialTwo`, `Complex.norm_diskRadialTwo_eq_iSup_circle`,
  `Complex.measurable_restrict_of_memDiskRadialTwo`.
* `Complex.MemDiskContBoundaryTwo`, `Complex.memDiskContBoundaryTwo_iff_diskAlgebra_slices`,
  `Complex.DiskContBoundaryTwoAlg`, `Complex.DiskContBoundaryTwoAlg.ofHInfty`.
* `Complex.diskDilateTwo`, `Complex.diskDilateTwo_mem_diskContBoundaryTwoAlg`,
  `Complex.tendsto_diskDilateTwo_of_mem_openUnitDiskSq`,
  `Complex.eq_setIntegral_poissonKernel_of_memDiskRadialTwo`,
  `Complex.diskDilateTwo_circle_eq_poissonConv`, `Complex.diskRadialTwoProd`,
  `Complex.diskCoordTwoProd`, `Complex.cayleyExpSingularLeftTwo`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section
noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex
/-! ### Two-Variable Unit Bidisc Domains, Zero Extension, and Radial Scaling -/
local notation "Disk2Lp" => lp (fun _ : closedUnitDisk × closedUnitDisk ↦ ℂ) ∞

/-- The open unit bidisc $\mathbb{D}^2 = B(0, 1) \times B(0, 1) \subseteq \mathbb{C} \times
\mathbb{C}$. -/
def openUnitDiskSq : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1

lemma openUnitDiskSq_def : openUnitDiskSq = Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := by
  rfl

@[simp, grind =] lemma mem_openUnitDiskSq_iff {p : ℂ × ℂ} :
    p ∈ openUnitDiskSq ↔ p.1 ∈ Metric.ball (0 : ℂ) 1 ∧ p.2 ∈ Metric.ball (0 : ℂ) 1 := by rfl

/-- `Complex.openUnitDiskSq` is an open subset of `ℂ × ℂ`. -/
theorem isOpen_openUnitDiskSq : IsOpen openUnitDiskSq := isOpen_ball.prod isOpen_ball

/-- The closed unit bidisc $\overline{\mathbb{D}}^2 = \overline{B}(0, 1) \times
\overline{B}(0, 1) \subseteq \mathbb{C} \times \mathbb{C}$. -/
def closedUnitDiskSq : Set (ℂ × ℂ) := closedUnitDisk ×ˢ closedUnitDisk

lemma closedUnitDiskSq_def : closedUnitDiskSq = closedUnitDisk ×ˢ closedUnitDisk := by rfl

@[simp, grind =] lemma mem_closedUnitDiskSq_iff {p : ℂ × ℂ} :
    p ∈ closedUnitDiskSq ↔ p.1 ∈ closedUnitDisk ∧ p.2 ∈ closedUnitDisk := by rfl

/-- `Complex.closedUnitDiskSq` is a closed subset of `ℂ × ℂ`. -/
theorem isClosed_closedUnitDiskSq : IsClosed closedUnitDiskSq :=
  isClosed_closedBall.prod isClosed_closedBall

/-- The closure of `Complex.openUnitDiskSq` equals `Complex.closedUnitDiskSq`. -/
theorem closure_openUnitDiskSq : closure openUnitDiskSq = closedUnitDiskSq := by
  rw [openUnitDiskSq_def, closedUnitDiskSq_def, closure_prod_eq, closedUnitDisk_def,
    closure_ball (0 : ℂ) one_ne_zero]

lemma openUnitDiskSq_subset_closedUnitDiskSq : openUnitDiskSq ⊆ closedUnitDiskSq :=
  closure_openUnitDiskSq ▸ subset_closure

/-- Canonical inclusion of `Metric.ball (0 : ℂ) 1` into `Complex.closedUnitDisk`. -/
def ofOpenDiskClosed (z : Metric.ball (0 : ℂ) 1) : closedUnitDisk :=
  ⟨z.val, ball_subset_closedBall z.property⟩

@[simp, grind =] lemma coe_ofOpenDiskClosed (z : Metric.ball (0 : ℂ) 1) :
    (ofOpenDiskClosed z : ℂ) = z.val := by rfl

/-- Extension by zero to `ℂ × ℂ` of `Φ : closedUnitDisk × closedUnitDisk → ℂ`. -/
def closedDiskTwoZeroExtend (Φ : closedUnitDisk × closedUnitDisk → ℂ) (p : ℂ × ℂ) : ℂ := by
  classical
  exact if hp : p ∈ closedUnitDiskSq then
    Φ (⟨p.1, (mem_closedUnitDiskSq_iff.mp hp).1⟩,
      ⟨p.2, (mem_closedUnitDiskSq_iff.mp hp).2⟩) else 0

lemma closedDiskTwoZeroExtend_def (Φ : closedUnitDisk × closedUnitDisk → ℂ) (p : ℂ × ℂ) :
    closedDiskTwoZeroExtend Φ p = by
      classical
      exact if hp : p ∈ closedUnitDiskSq then
        Φ (⟨p.1, (mem_closedUnitDiskSq_iff.mp hp).1⟩,
          ⟨p.2, (mem_closedUnitDiskSq_iff.mp hp).2⟩) else 0 := by rfl

@[grind =] lemma closedDiskTwoZeroExtend_of_mem (Φ : closedUnitDisk × closedUnitDisk → ℂ)
    {p : ℂ × ℂ} (hp : p ∈ closedUnitDiskSq) :
    closedDiskTwoZeroExtend Φ p = Φ (⟨p.1, (mem_closedUnitDiskSq_iff.mp hp).1⟩,
      ⟨p.2, (mem_closedUnitDiskSq_iff.mp hp).2⟩) := by
  classical rw [closedDiskTwoZeroExtend_def, dite_eq_left hp]

@[grind =] lemma closedDiskTwoZeroExtend_of_notMem (Φ : closedUnitDisk × closedUnitDisk → ℂ)
    {p : ℂ × ℂ} (hp : p ∉ closedUnitDiskSq) : closedDiskTwoZeroExtend Φ p = 0 := by
  classical rw [closedDiskTwoZeroExtend_def, dite_eq_right hp]

@[simp, grind =] lemma closedDiskTwoZeroExtend_coe (Φ : closedUnitDisk × closedUnitDisk → ℂ)
    (z w : closedUnitDisk) : closedDiskTwoZeroExtend Φ (z.val, w.val) = Φ (z, w) :=
  closedDiskTwoZeroExtend_of_mem Φ (mem_closedUnitDiskSq_iff.mpr ⟨z.property, w.property⟩)

lemma closedDiskTwoZeroExtend_coe_right (Φ : closedUnitDisk × closedUnitDisk → ℂ)
    (z : ℂ) (w : closedUnitDisk) :
    closedDiskTwoZeroExtend Φ (z, w.val) = closedDiskZeroExtend (fun u ↦ Φ (u, w)) z := by
  by_cases hz : z ∈ closedUnitDisk
  · rw [closedDiskTwoZeroExtend_of_mem Φ (mem_closedUnitDiskSq_iff.mpr ⟨hz, w.property⟩),
      closedDiskZeroExtend_of_mem _ hz]
  · rw [closedDiskTwoZeroExtend_of_notMem Φ fun h ↦ hz (mem_closedUnitDiskSq_iff.mp h).1,
      closedDiskZeroExtend_of_notMem _ hz]

lemma closedDiskTwoZeroExtend_coe_left (Φ : closedUnitDisk × closedUnitDisk → ℂ)
    (z : closedUnitDisk) (w : ℂ) :
    closedDiskTwoZeroExtend Φ (z.val, w) = closedDiskZeroExtend (fun v ↦ Φ (z, v)) w := by
  by_cases hw : w ∈ closedUnitDisk
  · rw [closedDiskTwoZeroExtend_of_mem Φ (mem_closedUnitDiskSq_iff.mpr ⟨z.property, hw⟩),
      closedDiskZeroExtend_of_mem _ hw]
  · rw [closedDiskTwoZeroExtend_of_notMem Φ fun h ↦ hw (mem_closedUnitDiskSq_iff.mp h).2,
      closedDiskZeroExtend_of_notMem _ hw]

private lemma scaleClosedUnitDisk_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : closedUnitDisk) :
    (r : ℂ) * z.val ∈ closedUnitDisk := by
  rw [mem_closedUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1 (mem_closedUnitDisk_iff.mp z.property)).trans hr.2

/-- Radial contraction `(r : ℂ) * z` on `Complex.closedUnitDisk` for `r ∈ [0, 1]`. -/
def scaleClosedUnitDisk (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : closedUnitDisk) :
    closedUnitDisk := ⟨(r : ℂ) * z.val, scaleClosedUnitDisk_mem hr z⟩

@[simp, grind =] lemma coe_scaleClosedUnitDisk (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (z : closedUnitDisk) : (scaleClosedUnitDisk r hr z : ℂ) = (r : ℂ) * z.val := by rfl

/-- Clamped radial scaling `min (max r 0) 1 * z` on `Complex.closedUnitDisk`, avoiding dependent
piecewise branches in radial limits as $r \to 1^-$. -/
def radialScaleClosedDisk (r : ℝ) (z : closedUnitDisk) : closedUnitDisk :=
  scaleClosedUnitDisk (min (max r 0) 1)
    ⟨le_min (le_max_right r 0) zero_le_one, min_le_right _ 1⟩ z

lemma radialScaleClosedDisk_def (r : ℝ) (z : closedUnitDisk) :
    (radialScaleClosedDisk r z : ℂ) = ((min (max r 0) 1 : ℝ) : ℂ) * z.val := by rfl

@[simp, grind =] lemma coe_radialScaleClosedDisk (r : ℝ) (z : closedUnitDisk) :
    (radialScaleClosedDisk r z : ℂ) = ((min (max r 0) 1 : ℝ) : ℂ) * z.val := by rfl

lemma coe_radialScaleClosedDisk_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (z : closedUnitDisk) : (radialScaleClosedDisk r z : ℂ) = (r : ℂ) * z.val := by
  simp [max_eq_left hr.1, min_eq_left hr.2]

lemma radialScaleClosedDisk_eq_scaleClosedUnitDisk {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (z : closedUnitDisk) : radialScaleClosedDisk r z = scaleClosedUnitDisk r hr z := by
  ext; exact coe_radialScaleClosedDisk_of_mem_Icc hr z

@[simp, grind =] lemma radialScaleClosedDisk_one (z : closedUnitDisk) :
    radialScaleClosedDisk 1 z = z := by ext; simp

@[simp, grind =] lemma radialScaleClosedDisk_circleToClosedDisk (r : ℝ) (ζ : Circle) :
    radialScaleClosedDisk r (circleToClosedDisk ζ) = radialClosedDiskPoint r ζ := by
  ext; rfl

@[continuity, fun_prop]
lemma continuous_radialScaleClosedDisk :
    Continuous (fun p : ℝ × closedUnitDisk ↦ radialScaleClosedDisk p.1 p.2) :=
  ((Complex.continuous_ofReal.comp
    ((continuous_fst.max continuous_const).min continuous_const)).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

lemma coe_radialScaleClosedDisk_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (z : closedUnitDisk) : (radialScaleClosedDisk r z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩]
  exact ofReal_mul_mem_ball_closedUnitDisk hr z.property

lemma tendsto_radialScaleClosedDisk_nhdsLT (z : closedUnitDisk) :
    Tendsto (fun r : ℝ ↦ radialScaleClosedDisk r z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
  have hc : Continuous (fun r : ℝ ↦ radialScaleClosedDisk r z) :=
    continuous_radialScaleClosedDisk.comp (continuous_id.prodMk (continuous_const (y := z)))
  simpa only [radialScaleClosedDisk_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds

/-! ### The Two-Variable Radial-Limit Hardy Algebra $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$ -/
private def radialSeqTwo (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeqTwo_pos (n : ℕ) : 0 < radialSeqTwo n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeqTwo]; linarith

private lemma radialSeqTwo_lt_one (n : ℕ) : radialSeqTwo n < 1 := sub_lt_self 1 (by positivity)

private lemma radialSeqTwo_mem_Ico (n : ℕ) : radialSeqTwo n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨(radialSeqTwo_pos n).le, radialSeqTwo_lt_one n⟩

private lemma tendsto_radialSeqTwo_nhdsLT : Tendsto radialSeqTwo atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall radialSeqTwo_lt_one⟩
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub h0

private def diskSliceLp (ι : closedUnitDisk → closedUnitDisk × closedUnitDisk) (Φ : Disk2Lp) :
    lp (fun _ : closedUnitDisk ↦ ℂ) ∞ :=
  ⟨fun u ↦ Φ (ι u), memℓp_infty ⟨‖Φ‖, by
    rintro _ ⟨u, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero Φ (ι u)⟩⟩

private lemma continuous_diskSliceLp (ι : closedUnitDisk → closedUnitDisk × closedUnitDisk) :
    Continuous (diskSliceLp ι) :=
  (LipschitzWith.of_dist_le_mul fun Φ Ψ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      lp.norm_le_of_forall_le (norm_nonneg (Φ - Ψ)) fun u ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero (Φ - Ψ) (ι u) :
    LipschitzWith 1 (diskSliceLp ι)).continuous

/-- Radial convergence via `Complex.radialScaleClosedDisk` at every point of
`Complex.closedUnitDisk` for `Complex.MemDiskRadial`. -/
theorem MemDiskRadial.tendsto_radialScaleClosedDisk {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) (z : closedUnitDisk) :
    Tendsto (fun r : ℝ ↦ f (radialScaleClosedDisk r z)) (𝓝[<] (1 : ℝ)) (𝓝 (f z)) := by
  refine (hf.tendsto_radial_closedDisk z).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [← closedDiskZeroExtend_coe f (radialScaleClosedDisk r z),
    coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩]

/-- Membership predicate for $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$ on
`Complex.closedUnitDisk × Complex.closedUnitDisk`. -/
def MemDiskRadialTwo (Φ : closedUnitDisk × closedUnitDisk → ℂ) : Prop :=
  Memℓp Φ ∞ ∧ DifferentiableOn ℂ (closedDiskTwoZeroExtend Φ) openUnitDiskSq ∧
    (∀ z w : closedUnitDisk,
      Tendsto (fun r : ℝ ↦ Φ (radialScaleClosedDisk r z, w)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w)))) ∧
    (∀ z w : closedUnitDisk,
      Tendsto (fun r : ℝ ↦ Φ (z, radialScaleClosedDisk r w)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w))))

lemma memDiskRadialTwo_iff (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    MemDiskRadialTwo Φ ↔
      Memℓp Φ ∞ ∧ DifferentiableOn ℂ (closedDiskTwoZeroExtend Φ) openUnitDiskSq ∧
        (∀ z w : closedUnitDisk,
          Tendsto (fun r : ℝ ↦ Φ (radialScaleClosedDisk r z, w)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w)))) ∧
        (∀ z w : closedUnitDisk,
          Tendsto (fun r : ℝ ↦ Φ (z, radialScaleClosedDisk r w)) (𝓝[<] (1 : ℝ))
            (𝓝 (Φ (z, w)))) := by rfl

/-- Equivalence between `Complex.MemDiskRadialTwo` and the `BddAbove` norm-range formulation. -/
theorem memDiskRadialTwo_iff_bddAbove (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    MemDiskRadialTwo Φ ↔
      BddAbove (Set.range fun p ↦ ‖Φ p‖) ∧
        DifferentiableOn ℂ (closedDiskTwoZeroExtend Φ) openUnitDiskSq ∧
        (∀ z w : closedUnitDisk,
          Tendsto (fun r : ℝ ↦ Φ (radialScaleClosedDisk r z, w)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w)))) ∧
        (∀ z w : closedUnitDisk,
          Tendsto (fun r : ℝ ↦ Φ (z, radialScaleClosedDisk r w)) (𝓝[<] (1 : ℝ))
            (𝓝 (Φ (z, w)))) := by
  rw [memDiskRadialTwo_iff, memℓp_infty_iff]
section Projections
variable {Φ : closedUnitDisk × closedUnitDisk → ℂ}
lemma MemDiskRadialTwo.memℓp (hΦ : MemDiskRadialTwo Φ) : Memℓp Φ ∞ := hΦ.1

lemma MemDiskRadialTwo.bddAbove (hΦ : MemDiskRadialTwo Φ) :
    BddAbove (Set.range fun p ↦ ‖Φ p‖) := hΦ.1.bddAbove

lemma MemDiskRadialTwo.differentiableOn (hΦ : MemDiskRadialTwo Φ) :
    DifferentiableOn ℂ (closedDiskTwoZeroExtend Φ) openUnitDiskSq := hΦ.2.1

lemma MemDiskRadialTwo.tendsto_radial_left (hΦ : MemDiskRadialTwo Φ) (z w : closedUnitDisk) :
    Tendsto (fun r : ℝ ↦ Φ (radialScaleClosedDisk r z, w)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w))) :=
  hΦ.2.2.1 z w

lemma MemDiskRadialTwo.tendsto_radial_right (hΦ : MemDiskRadialTwo Φ) (z w : closedUnitDisk) :
    Tendsto (fun r : ℝ ↦ Φ (z, radialScaleClosedDisk r w)) (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w))) :=
  hΦ.2.2.2 z w

lemma MemDiskRadialTwo.exists_norm_le (hΦ : MemDiskRadialTwo Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : closedUnitDisk × closedUnitDisk, ‖Φ p‖ ≤ B := by
  obtain ⟨B, hB⟩ := hΦ.bddAbove
  exact ⟨max B 0, le_max_right B 0, fun p ↦ (hB ⟨p, rfl⟩).trans (le_max_left B 0)⟩

private lemma MemDiskRadialTwo.comp_swap (hΦ : MemDiskRadialTwo Φ) :
    MemDiskRadialTwo (Φ ∘ Prod.swap) := by
  obtain ⟨B, _, hB⟩ := hΦ.exists_norm_le
  refine ⟨memℓp_infty ⟨B, by rintro _ ⟨p, rfl⟩; exact hB p.swap⟩, ?_,
    fun z w ↦ hΦ.tendsto_radial_right w z, fun z w ↦ hΦ.tendsto_radial_left w z⟩
  let sw : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  have hmaps : MapsTo sw openUnitDiskSq openUnitDiskSq := fun p hp ↦ by
    rw [mem_openUnitDiskSq_iff] at hp ⊢; exact ⟨hp.2, hp.1⟩
  refine (hΦ.differentiableOn.comp sw.differentiableOn hmaps).congr fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  rw [closedDiskTwoZeroExtend_of_mem _ (openUnitDiskSq_subset_closedUnitDiskSq hp),
    closedDiskTwoZeroExtend_of_mem Φ (openUnitDiskSq_subset_closedUnitDiskSq (hmaps hp))]; rfl

/-- The first-variable slice `z ↦ Φ (z, w)` of `MemDiskRadialTwo Φ` belongs to
`Complex.MemDiskRadial`. -/
theorem MemDiskRadialTwo.memDiskRadial_left (hΦ : MemDiskRadialTwo Φ) (w : closedUnitDisk) :
    MemDiskRadial (fun z ↦ Φ (z, w)) := by
  obtain ⟨B, _, hB⟩ := hΦ.exists_norm_le
  refine ⟨⟨B, by rintro _ ⟨z, rfl⟩; exact hB (z, w)⟩, ?_,
    fun ζ ↦ hΦ.tendsto_radial_left (circleToClosedDisk ζ) w⟩
  refine differentiableOn_of_tendsto_of_norm_le isOpen_ball
    (F := fun n z ↦ closedDiskTwoZeroExtend Φ (z, (radialScaleClosedDisk (radialSeqTwo n) w).val))
    (B := B) (fun n ↦ ?_) (fun n z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact hΦ.differentiableOn.comp (differentiableOn_id.prodMk (differentiableOn_const _))
      fun z hz ↦ mem_openUnitDiskSq_iff.mpr
        ⟨hz, coe_radialScaleClosedDisk_mem_ball (radialSeqTwo_mem_Ico n) w⟩
  · rw [closedDiskTwoZeroExtend_of_mem Φ (mem_closedUnitDiskSq_iff.mpr
      ⟨ball_subset_closedBall hz, (radialScaleClosedDisk (radialSeqTwo n) w).property⟩)]
    exact hB _
  · have hzc : z ∈ closedUnitDisk := ball_subset_closedBall hz
    rw [closedDiskZeroExtend_of_mem _ hzc]
    refine ((hΦ.tendsto_radial_right ⟨z, hzc⟩ w).comp
      tendsto_radialSeqTwo_nhdsLT).congr fun n ↦ ?_
    exact (closedDiskTwoZeroExtend_coe Φ ⟨z, hzc⟩ (radialScaleClosedDisk (radialSeqTwo n) w)).symm

/-- The second-variable slice `w ↦ Φ (z, w)` of `MemDiskRadialTwo Φ` belongs to
`Complex.MemDiskRadial`. -/
theorem MemDiskRadialTwo.memDiskRadial_right (hΦ : MemDiskRadialTwo Φ) (z : closedUnitDisk) :
    MemDiskRadial (fun w ↦ Φ (z, w)) := hΦ.comp_swap.memDiskRadial_left z

/-- **Osgood sufficiency** for $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$ from boundedness and
coordinate-slice membership in `Complex.MemDiskRadial`. -/
theorem memDiskRadialTwo_of_separately_memDiskRadial
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hℓp : Memℓp Φ ∞)
    (h₁ : ∀ w : closedUnitDisk, MemDiskRadial (fun z ↦ Φ (z, w)))
    (h₂ : ∀ z : closedUnitDisk, MemDiskRadial (fun w ↦ Φ (z, w))) : MemDiskRadialTwo Φ := by
  obtain ⟨B, hB⟩ := hℓp.bddAbove
  refine ⟨hℓp, ?_, fun z w ↦ (h₁ w).tendsto_radialScaleClosedDisk z,
    fun z w ↦ (h₂ z).tendsto_radialScaleClosedDisk w⟩
  rw [openUnitDiskSq_def]
  refine differentiableOn_prod_of_bdd_separately_differentiableOn isOpen_ball isOpen_ball
    (M := max B 0) (fun z hz w hw ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
  · rw [closedDiskTwoZeroExtend_of_mem Φ (mem_closedUnitDiskSq_iff.mpr
      ⟨ball_subset_closedBall hz, ball_subset_closedBall hw⟩)]
    exact (hB ⟨_, rfl⟩).trans (le_max_left B 0)
  · have hwc : w ∈ closedUnitDisk := ball_subset_closedBall hw
    exact (h₁ ⟨w, hwc⟩).differentiableOn.congr fun z _ ↦
      closedDiskTwoZeroExtend_coe_right Φ z ⟨w, hwc⟩
  · have hzc : z ∈ closedUnitDisk := ball_subset_closedBall hz
    exact (h₂ ⟨z, hzc⟩).differentiableOn.congr fun w _ ↦
      closedDiskTwoZeroExtend_coe_left Φ ⟨z, hzc⟩ w

/-- **Osgood slice criterion** for $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
theorem memDiskRadialTwo_iff_separately (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    MemDiskRadialTwo Φ ↔
      Memℓp Φ ∞ ∧ (∀ w : closedUnitDisk, MemDiskRadial (fun z ↦ Φ (z, w))) ∧
        (∀ z : closedUnitDisk, MemDiskRadial (fun w ↦ Φ (z, w))) :=
  ⟨fun hΦ ↦ ⟨hΦ.memℓp, hΦ.memDiskRadial_left, hΦ.memDiskRadial_right⟩,
    fun ⟨hℓp, h₁, h₂⟩ ↦ memDiskRadialTwo_of_separately_memDiskRadial hℓp h₁ h₂⟩

private lemma memDiskRadialTwo_const (c : ℂ) :
    MemDiskRadialTwo (fun _ : closedUnitDisk × closedUnitDisk ↦ c) :=
  memDiskRadialTwo_of_separately_memDiskRadial
    (memℓp_infty ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩)
    (fun _ ↦ memDiskRadial_const c) (fun _ ↦ memDiskRadial_const c)
end Projections

/-- The Banach subalgebra $H^\infty_{\mathrm{r}}(\mathbb{D}^2) \subseteq
\ell^\infty(\overline{\mathbb{D}}^2)$. -/
def DiskRadialTwoAlg : Subalgebra ℂ Disk2Lp where
  carrier := {Φ : Disk2Lp | MemDiskRadialTwo Φ}
  mul_mem' {Φ Ψ} hΦ hΨ := memDiskRadialTwo_of_separately_memDiskRadial (lp.memℓp _)
    (fun w ↦ (hΦ.memDiskRadial_left w).mul (hΨ.memDiskRadial_left w))
    (fun z ↦ (hΦ.memDiskRadial_right z).mul (hΨ.memDiskRadial_right z))
  one_mem' := by
    change MemDiskRadialTwo ⇑(1 : Disk2Lp); rw [FunLike.coe_one]
    exact memDiskRadialTwo_const 1
  add_mem' {Φ Ψ} hΦ hΨ := memDiskRadialTwo_of_separately_memDiskRadial (lp.memℓp _)
    (fun w ↦ (hΦ.memDiskRadial_left w).add (hΨ.memDiskRadial_left w))
    (fun z ↦ (hΦ.memDiskRadial_right z).add (hΨ.memDiskRadial_right z))
  zero_mem' := by
    change MemDiskRadialTwo ⇑(0 : Disk2Lp); rw [FunLike.coe_zero]
    exact memDiskRadialTwo_const 0
  algebraMap_mem' c := by
    have hconst : ⇑(algebraMap ℂ Disk2Lp c) = fun _ ↦ c := by
      ext p; simp [Algebra.algebraMap_eq_smul_one]
    simpa only [Set.mem_ofPred_eq, hconst] using memDiskRadialTwo_const c

lemma diskRadialTwoAlg_def :
    (DiskRadialTwoAlg : Set Disk2Lp) = {Φ : Disk2Lp | MemDiskRadialTwo Φ} := by rfl

@[simp, grind =] lemma mem_diskRadialTwoAlg_iff {Φ : Disk2Lp} :
    Φ ∈ DiskRadialTwoAlg ↔ MemDiskRadialTwo Φ := by rfl

/-- `Complex.DiskRadialTwoAlg` is norm-closed in $\ell^\infty(\overline{\mathbb{D}}^2)$. -/
theorem isClosed_diskRadialTwoAlg : IsClosed (DiskRadialTwoAlg : Set Disk2Lp) := by
  have heq : (DiskRadialTwoAlg : Set Disk2Lp) =
      (⋂ w, diskSliceLp (·, w) ⁻¹' (DiskRadialAlg : Set _)) ∩
        ⋂ z, diskSliceLp (z, ·) ⁻¹' (DiskRadialAlg : Set _) := by
    ext Φ; simp [memDiskRadialTwo_iff_separately, lp.memℓp Φ, diskSliceLp]
  rw [heq]
  exact (isClosed_iInter fun w ↦ isClosed_diskRadialAlg.preimage
      (continuous_diskSliceLp (·, w))).inter
    (isClosed_iInter fun z ↦ isClosed_diskRadialAlg.preimage (continuous_diskSliceLp (z, ·)))

/-- Complete Banach-algebra instance on $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
instance instCompleteSpaceDiskRadialTwoAlg : CompleteSpace DiskRadialTwoAlg :=
  isClosed_diskRadialTwoAlg.completeSpace_coe

/-- Construct an element of `Complex.DiskRadialTwoAlg` from `Complex.MemDiskRadialTwo`. -/
def DiskRadialTwoAlg.of {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskRadialTwo Φ) :
    DiskRadialTwoAlg := ⟨⟨Φ, hΦ.memℓp⟩, hΦ⟩

@[simp, grind =] lemma DiskRadialTwoAlg.of_apply {Φ : closedUnitDisk × closedUnitDisk → ℂ}
    (hΦ : MemDiskRadialTwo Φ) (p : closedUnitDisk × closedUnitDisk) :
    (DiskRadialTwoAlg.of hΦ).val p = Φ p := by rfl

lemma norm_diskRadialTwoAlg_apply_le (Φ : DiskRadialTwoAlg)
    (p : closedUnitDisk × closedUnitDisk) : ‖Φ.val p‖ ≤ ‖Φ‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero Φ.val p

/-- **Interior uniqueness** on $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$ from the open bidisc
$\mathbb{D}^2$. -/
theorem eq_of_eqOn_ball_diskRadialTwo {Φ Ψ : DiskRadialTwoAlg}
    (h : ∀ z w : Metric.ball (0 : ℂ) 1,
      Φ.val (ofOpenDiskClosed z, ofOpenDiskClosed w) =
        Ψ.val (ofOpenDiskClosed z, ofOpenDiskClosed w)) : Φ = Ψ := by
  have h1 : ∀ (z : Metric.ball (0 : ℂ) 1) (w : closedUnitDisk),
      Φ.val (ofOpenDiskClosed z, w) = Ψ.val (ofOpenDiskClosed z, w) := fun z w ↦
    congrArg (fun u : DiskRadialAlg ↦ u.val w)
      (eq_of_eqOn_ball_diskRadialAlg
        (f := toDiskRadialAlg (Φ.property.memDiskRadial_right (ofOpenDiskClosed z)))
        (g := toDiskRadialAlg (Ψ.property.memDiskRadial_right (ofOpenDiskClosed z)))
        (fun v ↦ h z v))
  apply Subtype.ext; apply lp.ext; funext ⟨z, w⟩
  exact congrArg (fun u : DiskRadialAlg ↦ u.val z)
    (eq_of_eqOn_ball_diskRadialAlg (f := toDiskRadialAlg (Φ.property.memDiskRadial_left w))
      (g := toDiskRadialAlg (Ψ.property.memDiskRadial_left w)) (fun u ↦ h1 u w))

private lemma eq_of_eqOn_circle_memDiskRadial {f g : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) (hg : MemDiskRadial g)
    (h : ∀ ζ : Circle, f (circleToClosedDisk ζ) = g (circleToClosedDisk ζ)) : f = g := by
  have heq : diskRadialToCircleLp (toDiskRadialAlg hf) =
      diskRadialToCircleLp (toDiskRadialAlg hg) := by apply lp.ext; funext ζ; exact h ζ
  funext z
  exact congrArg (fun u : DiskRadialAlg ↦ u.val z) (diskRadialToCircleLp_injective heq)

/-- **Slice-wise radial uniqueness** from the distinguished boundary $\mathbb{T} \times
\mathbb{T}$. -/
theorem eq_of_eqOn_circle_of_separately_memDiskRadial
    {Φ Ψ : closedUnitDisk × closedUnitDisk → ℂ}
    (hΦ₁ : ∀ w, MemDiskRadial (fun z ↦ Φ (z, w)))
    (hΦ₂ : ∀ z, MemDiskRadial (fun w ↦ Φ (z, w)))
    (hΨ₁ : ∀ w, MemDiskRadial (fun z ↦ Ψ (z, w)))
    (hΨ₂ : ∀ z, MemDiskRadial (fun w ↦ Ψ (z, w)))
    (heq : ∀ ζ₁ ζ₂ : Circle,
      Φ (circleToClosedDisk ζ₁, circleToClosedDisk ζ₂) =
        Ψ (circleToClosedDisk ζ₁, circleToClosedDisk ζ₂)) : Φ = Ψ := by
  have hstep1 : ∀ (ζ₁ : Circle) (w : closedUnitDisk),
      Φ (circleToClosedDisk ζ₁, w) = Ψ (circleToClosedDisk ζ₁, w) := fun ζ₁ w ↦
    congrFun (eq_of_eqOn_circle_memDiskRadial (hΦ₂ (circleToClosedDisk ζ₁))
      (hΨ₂ (circleToClosedDisk ζ₁)) (fun ζ₂ ↦ heq ζ₁ ζ₂)) w
  funext ⟨z, w⟩
  exact congrFun (eq_of_eqOn_circle_memDiskRadial (hΦ₁ w) (hΨ₁ w) (fun ζ₁ ↦ hstep1 ζ₁ w)) z

/-- **Distinguished-boundary uniqueness** on $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$ from
`Circle × Circle`. -/
theorem eq_of_eqOn_circle_diskRadialTwo {Φ Ψ : DiskRadialTwoAlg}
    (h : ∀ ζ₁ ζ₂ : Circle,
      Φ.val (circleToClosedDisk ζ₁, circleToClosedDisk ζ₂) =
        Ψ.val (circleToClosedDisk ζ₁, circleToClosedDisk ζ₂)) : Φ = Ψ := by
  apply Subtype.ext; apply lp.ext
  exact eq_of_eqOn_circle_of_separately_memDiskRadial Φ.property.memDiskRadial_left
    Φ.property.memDiskRadial_right Ψ.property.memDiskRadial_left Ψ.property.memDiskRadial_right h

/-- **Boundary supremum principle** for `Complex.MemDiskRadialTwo` from `Circle × Circle`. -/
theorem norm_le_of_forall_circle_norm_le_diskRadialTwo
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskRadialTwo Φ) {M : ℝ}
    (hM : ∀ ζ₁ ζ₂ : Circle, ‖Φ (circleToClosedDisk ζ₁, circleToClosedDisk ζ₂)‖ ≤ M)
    (z w : closedUnitDisk) : ‖Φ (z, w)‖ ≤ M :=
  norm_le_of_forall_circle_norm_le_diskRadial (hΦ.memDiskRadial_left w)
    (fun ζ₁ ↦ norm_le_of_forall_circle_norm_le_diskRadial
      (hΦ.memDiskRadial_right (circleToClosedDisk ζ₁)) (fun ζ₂ ↦ hM ζ₁ ζ₂) w) z

/-- **Distinguished-boundary supremum norm identity** on $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
theorem norm_diskRadialTwo_eq_iSup_circle (Φ : DiskRadialTwoAlg) :
    ‖Φ‖ = ⨆ p : Circle × Circle, ‖Φ.val (circleToClosedDisk p.1, circleToClosedDisk p.2)‖ := by
  have hbdd : BddAbove (Set.range fun p : Circle × Circle ↦
      ‖Φ.val (circleToClosedDisk p.1, circleToClosedDisk p.2)‖) :=
    ⟨‖Φ‖, by rintro _ ⟨p, rfl⟩; exact norm_diskRadialTwoAlg_apply_le Φ _⟩
  refine le_antisymm ?_ (ciSup_le fun p ↦ norm_diskRadialTwoAlg_apply_le Φ _)
  exact lp.norm_le_of_forall_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun q ↦
    norm_le_of_forall_circle_norm_le_diskRadialTwo Φ.property
      (fun ζ₁ ζ₂ ↦ le_ciSup hbdd (ζ₁, ζ₂)) q.1 q.2

/-- **Joint Borel measurability** of boundary traces on `Circle × Circle`, proved via iterated
coordinate radial limits without assuming diagonal boundary convergence. -/
theorem measurable_restrict_of_memDiskRadialTwo
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskRadialTwo Φ) :
    Measurable (fun p : Circle × Circle ↦
      Φ (circleToClosedDisk p.1, circleToClosedDisk p.2)) := by
  refine measurable_of_tendsto_metrizable (f := fun m (p : Circle × Circle) ↦
      Φ (radialScaleClosedDisk (radialSeqTwo m) (circleToClosedDisk p.1), circleToClosedDisk p.2))
    (fun m ↦ measurable_of_tendsto_metrizable (f := fun n (p : Circle × Circle) ↦
      Φ (radialScaleClosedDisk (radialSeqTwo m) (circleToClosedDisk p.1),
        radialScaleClosedDisk (radialSeqTwo n) (circleToClosedDisk p.2))) (fun n ↦ ?_) ?_) ?_
  · have heq : (fun p : Circle × Circle ↦
          Φ (radialScaleClosedDisk (radialSeqTwo m) (circleToClosedDisk p.1),
            radialScaleClosedDisk (radialSeqTwo n) (circleToClosedDisk p.2))) =
        fun p : Circle × Circle ↦ closedDiskTwoZeroExtend Φ
          ((radialScaleClosedDisk (radialSeqTwo m) (circleToClosedDisk p.1)).val,
            (radialScaleClosedDisk (radialSeqTwo n) (circleToClosedDisk p.2)).val) :=
      funext fun p ↦ (closedDiskTwoZeroExtend_coe Φ _ _).symm
    rw [heq]
    have hc₁ : Continuous (fun p : Circle × Circle ↦
        (radialScaleClosedDisk (radialSeqTwo m) (circleToClosedDisk p.1) : ℂ)) :=
      continuous_subtypeVal.comp (continuous_radialScaleClosedDisk.comp
        (continuous_const.prodMk (continuous_circleToClosedDisk.comp continuous_fst)))
    have hc₂ : Continuous (fun p : Circle × Circle ↦
        (radialScaleClosedDisk (radialSeqTwo n) (circleToClosedDisk p.2) : ℂ)) :=
      continuous_subtypeVal.comp (continuous_radialScaleClosedDisk.comp
        (continuous_const.prodMk (continuous_circleToClosedDisk.comp continuous_snd)))
    exact (hΦ.differentiableOn.continuousOn.comp_continuous (hc₁.prodMk hc₂) fun p ↦
      mem_openUnitDiskSq_iff.mpr
        ⟨coe_radialScaleClosedDisk_mem_ball (radialSeqTwo_mem_Ico m) _,
          coe_radialScaleClosedDisk_mem_ball (radialSeqTwo_mem_Ico n) _⟩).measurable
  · rw [tendsto_pi_nhds]; intro p
    exact (hΦ.tendsto_radial_right
      (radialScaleClosedDisk (radialSeqTwo m) (circleToClosedDisk p.1))
      (circleToClosedDisk p.2)).comp tendsto_radialSeqTwo_nhdsLT
  · rw [tendsto_pi_nhds]; intro p
    exact (hΦ.tendsto_radial_left (circleToClosedDisk p.1) (circleToClosedDisk p.2)).comp
      tendsto_radialSeqTwo_nhdsLT

/-! ### The Slice-Wise Disc Algebra $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$ -/
/-- Predicate characterizing $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$ via boundedness and
coordinate-slice membership in `Complex.DiskAlgebra`. -/
def MemDiskContBoundaryTwo (Φ : closedUnitDisk × closedUnitDisk → ℂ) : Prop :=
  Memℓp Φ ∞ ∧
    (∀ w : closedUnitDisk, ∃ f : DiskAlgebra, ∀ z : closedUnitDisk, f.val z = Φ (z, w)) ∧
    (∀ z : closedUnitDisk, ∃ g : DiskAlgebra, ∀ w : closedUnitDisk, g.val w = Φ (z, w))

lemma memDiskContBoundaryTwo_iff (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    MemDiskContBoundaryTwo Φ ↔ Memℓp Φ ∞ ∧
      (∀ w : closedUnitDisk, ∃ f : DiskAlgebra, ∀ z : closedUnitDisk, f.val z = Φ (z, w)) ∧
      (∀ z : closedUnitDisk, ∃ g : DiskAlgebra, ∀ w : closedUnitDisk, g.val w = Φ (z, w)) := by rfl

/-- By Osgood's theorem, `Complex.MemDiskContBoundaryTwo` implies `Complex.MemDiskRadialTwo`. -/
theorem MemDiskContBoundaryTwo.memDiskRadialTwo
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskContBoundaryTwo Φ) :
    MemDiskRadialTwo Φ := by
  refine memDiskRadialTwo_of_separately_memDiskRadial hΦ.1 (fun w ↦ ?_) (fun z ↦ ?_)
  · obtain ⟨f, hf⟩ := hΦ.2.1 w
    exact (funext fun z ↦ ((coe_diskAlgebraToDiskRadial_apply f z).trans (hf z)).symm) ▸
      (diskAlgebraToDiskRadial f).property
  · obtain ⟨g, hg⟩ := hΦ.2.2 z
    exact (funext fun w ↦ ((coe_diskAlgebraToDiskRadial_apply g w).trans (hg w)).symm) ▸
      (diskAlgebraToDiskRadial g).property

private lemma exists_diskAlgebra_of_radial_of_continuous {g : closedUnitDisk → ℂ}
    (hg_rad : MemDiskRadial g) (hg_cont : Continuous g) :
    ∃ f : DiskAlgebra, ∀ u : closedUnitDisk, f.val u = g u := by
  refine ⟨⟨⟨g, hg_cont⟩, ?_⟩, fun _ ↦ rfl⟩
  rw [mem_diskAlgebra_iff]; refine hg_rad.differentiableOn.congr fun u hu ↦ ?_
  have huc : u ∈ closedUnitDisk := ball_subset_closedBall hu
  rw [diskZeroExtend_of_mem _ huc, closedDiskZeroExtend_of_mem _ huc]; rfl

/-- Slice-continuity criterion for `Complex.MemDiskContBoundaryTwo` inside
`Complex.MemDiskRadialTwo`. -/
theorem memDiskContBoundaryTwo_iff_continuous_slices
    (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    MemDiskContBoundaryTwo Φ ↔ MemDiskRadialTwo Φ ∧
      (∀ w : closedUnitDisk, Continuous (fun z : closedUnitDisk ↦ Φ (z, w))) ∧
      (∀ z : closedUnitDisk, Continuous (fun w : closedUnitDisk ↦ Φ (z, w))) := by
  refine ⟨fun hΦ ↦ ⟨hΦ.memDiskRadialTwo,
    fun w ↦ let ⟨f, hf⟩ := hΦ.2.1 w; f.val.continuous.congr hf,
    fun z ↦ let ⟨g, hg⟩ := hΦ.2.2 z; g.val.continuous.congr hg⟩, ?_⟩
  rintro ⟨hΦ, hc₁, hc₂⟩
  exact ⟨hΦ.memℓp,
    fun w ↦ exists_diskAlgebra_of_radial_of_continuous (hΦ.memDiskRadial_left w) (hc₁ w),
    fun z ↦ exists_diskAlgebra_of_radial_of_continuous (hΦ.memDiskRadial_right z) (hc₂ z)⟩

/-- Interior-$H^\infty(\mathbb{D}^2)$ and `DiskAlgebra`-slice characterization of
`Complex.MemDiskContBoundaryTwo`. -/
theorem memDiskContBoundaryTwo_iff_diskAlgebra_slices
    (Φ : closedUnitDisk × closedUnitDisk → ℂ) :
    MemDiskContBoundaryTwo Φ ↔
      DifferentiableOn ℂ (closedDiskTwoZeroExtend Φ) openUnitDiskSq ∧
        BddAbove (Set.range fun p : openUnitDiskSq ↦ ‖closedDiskTwoZeroExtend Φ p.val‖) ∧
        (∀ w : closedUnitDisk, ∃ f : DiskAlgebra, ∀ z : closedUnitDisk, f.val z = Φ (z, w)) ∧
        (∀ z : closedUnitDisk, ∃ g : DiskAlgebra, ∀ w : closedUnitDisk, g.val w = Φ (z, w)) := by
  refine ⟨fun hΦ ↦ ⟨hΦ.memDiskRadialTwo.differentiableOn, ?_, hΦ.2.1, hΦ.2.2⟩, ?_⟩
  · obtain ⟨B, _, hB⟩ := hΦ.memDiskRadialTwo.exists_norm_le
    refine ⟨B, ?_⟩; rintro _ ⟨p, rfl⟩; dsimp only
    rw [closedDiskTwoZeroExtend_of_mem Φ (openUnitDiskSq_subset_closedUnitDiskSq p.property)]
    exact hB _
  · rintro ⟨_, ⟨M, hM⟩, hs₁, hs₂⟩
    have hc₁ : ∀ w : closedUnitDisk, Continuous (fun z : closedUnitDisk ↦ Φ (z, w)) :=
      fun w ↦ let ⟨f, hf⟩ := hs₁ w; f.val.continuous.congr hf
    have hc₂ : ∀ z : closedUnitDisk, Continuous (fun w : closedUnitDisk ↦ Φ (z, w)) :=
      fun z ↦ let ⟨g, hg⟩ := hs₂ z; g.val.continuous.congr hg
    have hbdd_open_left : ∀ (z : Metric.ball (0 : ℂ) 1) (w : closedUnitDisk),
        ‖Φ (ofOpenDiskClosed z, w)‖ ≤ M := fun z w ↦ by
      refine le_of_tendsto (((hc₂ (ofOpenDiskClosed z)).tendsto w).comp
        (tendsto_radialScaleClosedDisk_nhdsLT w)).norm ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hp : (z.val, (radialScaleClosedDisk r w : ℂ)) ∈ openUnitDiskSq :=
        mem_openUnitDiskSq_iff.mpr ⟨z.property, coe_radialScaleClosedDisk_mem_ball hr w⟩
      have heval : closedDiskTwoZeroExtend Φ (z.val, (radialScaleClosedDisk r w : ℂ)) =
          Φ (ofOpenDiskClosed z, radialScaleClosedDisk r w) :=
        closedDiskTwoZeroExtend_coe Φ (ofOpenDiskClosed z) (radialScaleClosedDisk r w)
      simpa only [Function.comp_apply, ← heval] using hM ⟨⟨_, hp⟩, rfl⟩
    refine ⟨memℓp_infty ⟨M, ?_⟩, hs₁, hs₂⟩
    rintro _ ⟨⟨z, w⟩, rfl⟩
    refine le_of_tendsto (((hc₁ w).tendsto z).comp
      (tendsto_radialScaleClosedDisk_nhdsLT z)).norm ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact hbdd_open_left ⟨_, coe_radialScaleClosedDisk_mem_ball hr z⟩ w

/-- The Banach subalgebra $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2) \subseteq
\ell^\infty(\overline{\mathbb{D}}^2)$. -/
def DiskContBoundaryTwoAlg : Subalgebra ℂ Disk2Lp where
  carrier := {Φ : Disk2Lp | MemDiskContBoundaryTwo Φ}
  mul_mem' {Φ Ψ} hΦ hΨ := ⟨lp.memℓp _,
    fun w ↦ let ⟨f₁, hf₁⟩ := hΦ.2.1 w; let ⟨f₂, hf₂⟩ := hΨ.2.1 w
      ⟨f₁ * f₂, fun z ↦ congrArg₂ (· * ·) (hf₁ z) (hf₂ z)⟩,
    fun z ↦ let ⟨g₁, hg₁⟩ := hΦ.2.2 z; let ⟨g₂, hg₂⟩ := hΨ.2.2 z
      ⟨g₁ * g₂, fun w ↦ congrArg₂ (· * ·) (hg₁ w) (hg₂ w)⟩⟩
  one_mem' := ⟨lp.memℓp 1, fun _ ↦ ⟨1, fun _ ↦ rfl⟩, fun _ ↦ ⟨1, fun _ ↦ rfl⟩⟩
  add_mem' {Φ Ψ} hΦ hΨ := ⟨lp.memℓp _,
    fun w ↦ let ⟨f₁, hf₁⟩ := hΦ.2.1 w; let ⟨f₂, hf₂⟩ := hΨ.2.1 w
      ⟨f₁ + f₂, fun z ↦ congrArg₂ (· + ·) (hf₁ z) (hf₂ z)⟩,
    fun z ↦ let ⟨g₁, hg₁⟩ := hΦ.2.2 z; let ⟨g₂, hg₂⟩ := hΨ.2.2 z
      ⟨g₁ + g₂, fun w ↦ congrArg₂ (· + ·) (hg₁ w) (hg₂ w)⟩⟩
  zero_mem' := ⟨lp.memℓp 0, fun _ ↦ ⟨0, fun _ ↦ rfl⟩, fun _ ↦ ⟨0, fun _ ↦ rfl⟩⟩
  algebraMap_mem' c := ⟨lp.memℓp _,
    fun _ ↦ ⟨algebraMap ℂ DiskAlgebra c, fun z ↦ by
      change (algebraMap ℂ C(closedBall (0 : ℂ) 1, ℂ) c)
        ⟨z.val, closedUnitDisk_def ▸ z.property⟩ = c
      simp⟩,
    fun _ ↦ ⟨algebraMap ℂ DiskAlgebra c, fun w ↦ by
      change (algebraMap ℂ C(closedBall (0 : ℂ) 1, ℂ) c)
        ⟨w.val, closedUnitDisk_def ▸ w.property⟩ = c
      simp⟩⟩

lemma diskContBoundaryTwoAlg_def :
    (DiskContBoundaryTwoAlg : Set Disk2Lp) = {Φ : Disk2Lp | MemDiskContBoundaryTwo Φ} := by rfl

@[simp, grind =] lemma mem_diskContBoundaryTwoAlg_iff {Φ : Disk2Lp} :
    Φ ∈ DiskContBoundaryTwoAlg ↔ MemDiskContBoundaryTwo Φ := by rfl

/-- Inclusion $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2) \le
H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
theorem diskContBoundaryTwoAlg_le_diskRadialTwoAlg :
    DiskContBoundaryTwoAlg ≤ DiskRadialTwoAlg := fun _ hΦ ↦ hΦ.memDiskRadialTwo

private def diskAlgebraToLp (f : DiskAlgebra) : lp (fun _ : closedUnitDisk ↦ ℂ) ∞ :=
  (diskAlgebraToDiskRadial f).val

private lemma isometry_diskAlgebraToLp : Isometry diskAlgebraToLp :=
  (Isometry.of_dist_eq fun _ _ ↦ rfl).comp isometry_diskAlgebraToDiskRadial

/-- `Complex.DiskContBoundaryTwoAlg` is norm-closed in $\ell^\infty(\overline{\mathbb{D}}^2)$. -/
theorem isClosed_diskContBoundaryTwoAlg : IsClosed (DiskContBoundaryTwoAlg : Set Disk2Lp) := by
  have hcl : IsClosed (Set.range diskAlgebraToLp) :=
    isometry_diskAlgebraToLp.isClosedEmbedding.isClosed_range
  have heq : (DiskContBoundaryTwoAlg : Set Disk2Lp) =
      (⋂ w, diskSliceLp (·, w) ⁻¹' Set.range diskAlgebraToLp) ∩
        ⋂ z, diskSliceLp (z, ·) ⁻¹' Set.range diskAlgebraToLp := by
    ext Φ; simp [mem_diskContBoundaryTwoAlg_iff, memDiskContBoundaryTwo_iff,
      lp.memℓp Φ, Set.mem_range, lp.ext_iff, funext_iff, diskSliceLp, diskAlgebraToLp]
  rw [heq]
  exact (isClosed_iInter fun w ↦ hcl.preimage (continuous_diskSliceLp (·, w))).inter
    (isClosed_iInter fun z ↦ hcl.preimage (continuous_diskSliceLp (z, ·)))

/-- Complete Banach-algebra instance on $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$. -/
instance instCompleteSpaceDiskContBoundaryTwoAlg : CompleteSpace DiskContBoundaryTwoAlg :=
  isClosed_diskContBoundaryTwoAlg.completeSpace_coe

section OfHInfty
variable (F : HInftyAlg openUnitDiskSq) {Φ : closedUnitDisk × closedUnitDisk → ℂ}
  (heq : ∀ z w : Metric.ball (0 : ℂ) 1,
    Φ (ofOpenDiskClosed z, ofOpenDiskClosed w) =
      F.val ⟨(z.val, w.val), mem_openUnitDiskSq_iff.mpr ⟨z.property, w.property⟩⟩)
  (hc₁ : ∀ w : closedUnitDisk, Continuous (fun z : closedUnitDisk ↦ Φ (z, w)))
  (hc₂ : ∀ z : closedUnitDisk, Continuous (fun w : closedUnitDisk ↦ Φ (z, w)))
/-- Construct an element of `Complex.DiskContBoundaryTwoAlg` from `F : HInftyAlg openUnitDiskSq`
and a separately continuous extension `Φ` to `closedUnitDisk × closedUnitDisk`. -/
def DiskContBoundaryTwoAlg.ofHInfty : DiskContBoundaryTwoAlg := by
  have hbdd_open_left : ∀ (z : Metric.ball (0 : ℂ) 1) (w : closedUnitDisk),
      ‖Φ (ofOpenDiskClosed z, w)‖ ≤ ‖F‖ := fun z w ↦ by
    refine le_of_tendsto (((hc₂ (ofOpenDiskClosed z)).tendsto w).comp
      (tendsto_radialScaleClosedDisk_nhdsLT w)).norm ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hrw := coe_radialScaleClosedDisk_mem_ball hr w
    have hpt : radialScaleClosedDisk r w = ofOpenDiskClosed ⟨_, hrw⟩ := rfl
    rw [Function.comp_apply, hpt, heq]; exact norm_coe_le_norm F.val _
  have hℓp : Memℓp Φ ∞ := memℓp_infty ⟨‖F‖, by
    rintro _ ⟨⟨z, w⟩, rfl⟩
    refine le_of_tendsto (((hc₁ w).tendsto z).comp
      (tendsto_radialScaleClosedDisk_nhdsLT z)).norm ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact hbdd_open_left ⟨_, coe_radialScaleClosedDisk_mem_ball hr z⟩ w⟩
  have hdiff : DifferentiableOn ℂ (closedDiskTwoZeroExtend Φ) openUnitDiskSq :=
    F.property.congr fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := mem_openUnitDiskSq_iff.mp hp
      rw [closedDiskTwoZeroExtend_of_mem Φ (openUnitDiskSq_subset_closedUnitDiskSq hp),
        bcfZeroExtendOn_of_mem openUnitDiskSq F.val hp]
      exact heq ⟨p.1, hp1⟩ ⟨p.2, hp2⟩
  refine ⟨⟨Φ, hℓp⟩, (memDiskContBoundaryTwo_iff_continuous_slices Φ).mpr
    ⟨⟨hℓp, hdiff,
      fun z w ↦ ((hc₁ w).tendsto z).comp (tendsto_radialScaleClosedDisk_nhdsLT z),
      fun z w ↦ ((hc₂ z).tendsto w).comp (tendsto_radialScaleClosedDisk_nhdsLT w)⟩, hc₁, hc₂⟩⟩

@[simp, grind =] lemma DiskContBoundaryTwoAlg.ofHInfty_apply
    (p : closedUnitDisk × closedUnitDisk) :
    (DiskContBoundaryTwoAlg.ofHInfty F heq hc₁ hc₂).val p = Φ p := by rfl
end OfHInfty

/-! ### Diagonal Radial Dilation and Two-Dimensional Poisson Circle Averaging -/
/-- Diagonal radial dilation `(z, w) ↦ Φ (r z, r w)` ($r \in [0, 1)$) on
$\ell^\infty(\overline{\mathbb{D}}^2)$. -/
def diskDilateTwo (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) : Disk2Lp →ₐ[ℂ] Disk2Lp where
  toFun Φ := ⟨fun p ↦ Φ (scaleClosedUnitDisk r ⟨hr.1, hr.2.le⟩ p.1,
      scaleClosedUnitDisk r ⟨hr.1, hr.2.le⟩ p.2),
    memℓp_infty ⟨‖Φ‖, by rintro _ ⟨p, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero Φ _⟩⟩
  map_one' := by apply lp.ext; funext p; rfl
  map_mul' _ _ := by apply lp.ext; funext p; rfl
  map_zero' := by apply lp.ext; funext p; rfl
  map_add' _ _ := by apply lp.ext; funext p; rfl
  commutes' c := by apply lp.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] lemma diskDilateTwo_apply (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (Φ : Disk2Lp)
    (p : closedUnitDisk × closedUnitDisk) :
    diskDilateTwo r hr Φ p = Φ (radialScaleClosedDisk r p.1, radialScaleClosedDisk r p.2) := by
  change Φ (scaleClosedUnitDisk r ⟨hr.1, hr.2.le⟩ p.1,
      scaleClosedUnitDisk r ⟨hr.1, hr.2.le⟩ p.2) =
    Φ (radialScaleClosedDisk r p.1, radialScaleClosedDisk r p.2)
  rw [radialScaleClosedDisk_eq_scaleClosedUnitDisk ⟨hr.1, hr.2.le⟩ p.1,
    radialScaleClosedDisk_eq_scaleClosedUnitDisk ⟨hr.1, hr.2.le⟩ p.2]

/-- `Complex.diskDilateTwo` is norm-contractive: `‖diskDilateTwo r hr Φ‖ ≤ ‖Φ‖`. -/
theorem norm_diskDilateTwo_le (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (Φ : Disk2Lp) :
    ‖diskDilateTwo r hr Φ‖ ≤ ‖Φ‖ :=
  lp.norm_le_of_forall_le (norm_nonneg Φ) fun p ↦ by
    rw [diskDilateTwo_apply]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero Φ _

/-- For `Φ ∈ DiskRadialTwoAlg` and `r ∈ [0, 1)`, `diskDilateTwo r hr Φ` is jointly continuous on
`closedUnitDisk × closedUnitDisk`. -/
theorem continuous_diskDilateTwo {Φ : Disk2Lp} (hΦ : Φ ∈ DiskRadialTwoAlg) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : Continuous (diskDilateTwo r hr Φ) := by
  have heq : ⇑(diskDilateTwo r hr Φ) = fun p : closedUnitDisk × closedUnitDisk ↦
      closedDiskTwoZeroExtend Φ ((r : ℂ) * p.1.val, (r : ℂ) * p.2.val) := funext fun p ↦ by
    rw [diskDilateTwo_apply, ← closedDiskTwoZeroExtend_coe Φ,
      coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩,
      coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩]
  rw [heq]
  exact hΦ.differentiableOn.continuousOn.comp_continuous
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).prodMk
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))
    fun p ↦ mem_openUnitDiskSq_iff.mpr
      ⟨ofReal_mul_mem_ball_closedUnitDisk hr p.1.property,
        ofReal_mul_mem_ball_closedUnitDisk hr p.2.property⟩

/-- **Radial dilation smoothing into $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$**: for
`Φ ∈ DiskRadialTwoAlg` and `r ∈ [0, 1)`, `diskDilateTwo r hr Φ ∈ DiskContBoundaryTwoAlg`. -/
theorem diskDilateTwo_mem_diskContBoundaryTwoAlg {Φ : Disk2Lp} (hΦ : Φ ∈ DiskRadialTwoAlg)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : diskDilateTwo r hr Φ ∈ DiskContBoundaryTwoAlg := by
  have hc := continuous_diskDilateTwo hΦ hr
  rw [mem_diskContBoundaryTwoAlg_iff, memDiskContBoundaryTwo_iff_continuous_slices]
  refine ⟨⟨lp.memℓp _, ?_,
    fun z w ↦ (hc.tendsto (z, w)).comp
      ((tendsto_radialScaleClosedDisk_nhdsLT z).prodMk_nhds tendsto_const_nhds),
    fun z w ↦ (hc.tendsto (z, w)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_radialScaleClosedDisk_nhdsLT w))⟩,
    fun w ↦ hc.comp (continuous_id.prodMk continuous_const),
    fun z ↦ hc.comp (continuous_const.prodMk continuous_id)⟩
  have hmaps : MapsTo (fun p : ℂ × ℂ ↦ ((r : ℂ) * p.1, (r : ℂ) * p.2))
      openUnitDiskSq openUnitDiskSq := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := mem_openUnitDiskSq_iff.mp hp
    exact mem_openUnitDiskSq_iff.mpr
      ⟨ofReal_mul_mem_ball_closedUnitDisk hr (ball_subset_closedBall h1),
        ofReal_mul_mem_ball_closedUnitDisk hr (ball_subset_closedBall h2)⟩
  refine (hΦ.differentiableOn.comp
    (((differentiableOn_const (r : ℂ)).mul differentiableOn_fst).prodMk
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_snd)) hmaps).congr fun p hp ↦ ?_
  have hpc := openUnitDiskSq_subset_closedUnitDiskSq hp
  obtain ⟨hz, hw⟩ := mem_closedUnitDiskSq_iff.mp hpc
  rw [closedDiskTwoZeroExtend_of_mem _ hpc, diskDilateTwo_apply, Function.comp_apply,
    ← closedDiskTwoZeroExtend_coe Φ (radialScaleClosedDisk r ⟨p.1, hz⟩)
      (radialScaleClosedDisk r ⟨p.2, hw⟩),
    coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩,
    coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩]; rfl

/-- `Complex.diskDilateTwo` preserves `Complex.DiskRadialTwoAlg` for `r ∈ [0, 1)`. -/
theorem diskDilateTwo_mem_diskRadialTwoAlg {Φ : Disk2Lp} (hΦ : Φ ∈ DiskRadialTwoAlg)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : diskDilateTwo r hr Φ ∈ DiskRadialTwoAlg :=
  diskContBoundaryTwoAlg_le_diskRadialTwoAlg (diskDilateTwo_mem_diskContBoundaryTwoAlg hΦ hr)

/-- **Interior convergence** of diagonal radial scaling on `openUnitDiskSq` as $r \to 1^-$. -/
theorem tendsto_radialScaleClosedDisk_of_mem_openUnitDiskSq
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskRadialTwo Φ)
    {z w : closedUnitDisk} (hzw : (z.val, w.val) ∈ openUnitDiskSq) :
    Tendsto (fun r : ℝ ↦ Φ (radialScaleClosedDisk r z, radialScaleClosedDisk r w))
      (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w))) := by
  have hcont : ContinuousAt (closedDiskTwoZeroExtend Φ) (z.val, w.val) :=
    hΦ.differentiableOn.continuousOn.continuousAt (isOpen_openUnitDiskSq.mem_nhds hzw)
  have hpath : Tendsto (fun r : ℝ ↦ ((radialScaleClosedDisk r z : ℂ),
      (radialScaleClosedDisk r w : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 (z.val, w.val)) :=
    ((continuous_subtypeVal.tendsto z).comp (tendsto_radialScaleClosedDisk_nhdsLT z)).prodMk_nhds
      ((continuous_subtypeVal.tendsto w).comp (tendsto_radialScaleClosedDisk_nhdsLT w))
  simpa only [Function.comp_def, closedDiskTwoZeroExtend_coe] using hcont.tendsto.comp hpath

/-- **Interior convergence** of `Complex.diskDilateTwo` on `openUnitDiskSq` as $r \to 1^-$. -/
theorem tendsto_diskDilateTwo_of_mem_openUnitDiskSq {Φ : Disk2Lp} (hΦ : Φ ∈ DiskRadialTwoAlg)
    {z w : closedUnitDisk} (hzw : (z.val, w.val) ∈ openUnitDiskSq) :
    Tendsto (fun r : ℝ ↦
        by classical exact if hr : r ∈ Set.Ico (0 : ℝ) 1 then diskDilateTwo r hr Φ (z, w) else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 (Φ (z, w))) := by
  classical
  refine (tendsto_radialScaleClosedDisk_of_mem_openUnitDiskSq hΦ hzw).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr; simp [hr]

private lemma poissonKernelDiskAngle_nonneg {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (θ : ℝ) :
    0 ≤ (2 * Real.pi)⁻¹ * poissonKernel 0 w (Circle.exp θ) :=
  mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, Circle.norm_coe]; exact (mem_ball_zero_iff.mp hw).le))

private lemma continuous_poissonKernelDiskAngle {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 w (Circle.exp θ)) := by
  have hc : Continuous (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).congr
      fun θ ↦ (Circle.coe_exp θ).symm
  exact continuous_const.mul ((TauCeti.continuousOn_poissonKernel (c := 0) (w := w)
    (s := Metric.sphere (0 : ℂ) 1) fun h ↦
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous hc
    fun θ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (Circle.exp θ)))

private lemma integrableOn_poissonKernelDiskAngle {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 w (Circle.exp θ))
      (Set.Ioc 0 (2 * Real.pi)) :=
  (continuous_poissonKernelDiskAngle hw).integrableOn_Ioc

private lemma setIntegral_poissonKernelDiskAngle {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (∫ θ : ℝ in Set.Ioc 0 (2 * Real.pi),
      (2 * Real.pi)⁻¹ * poissonKernel 0 w (Circle.exp θ)) = 1 := by
  have havg : Real.circleAverage (poissonKernel 0 w) 0 1 = 1 :=
    TauCeti.circleAverage_poissonKernel (by simpa using hw)
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    smul_eq_mul, ← integral_const_mul] at havg
  refine Eq.trans ?_ havg; congr 1; funext θ; simp [circleMap]

/-- Nonnegativity of the normalized two-dimensional disc Poisson kernel on $\mathbb{R} \times
\mathbb{R}$. -/
theorem poissonKernelDiskTwo_nonneg {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1) (p : ℝ × ℝ) :
    0 ≤ ((2 * Real.pi)⁻¹ * poissonKernel 0 w₁ (Circle.exp p.1)) *
      ((2 * Real.pi)⁻¹ * poissonKernel 0 w₂ (Circle.exp p.2)) :=
  mul_nonneg (poissonKernelDiskAngle_nonneg hw₁ p.1) (poissonKernelDiskAngle_nonneg hw₂ p.2)

/-- Integrability of the normalized two-dimensional disc Poisson kernel on $(0, 2\pi]^2$. -/
theorem integrableOn_poissonKernelDiskTwo {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        ((2 * Real.pi)⁻¹ * poissonKernel 0 w₁ (Circle.exp p.1)) *
          ((2 * Real.pi)⁻¹ * poissonKernel 0 w₂ (Circle.exp p.2)))
      (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integrableOn_poissonKernelDiskAngle hw₁).mul_prod
    (integrableOn_poissonKernelDiskAngle hw₂)

/-- Unit-mass identity for the normalized two-dimensional disc Poisson kernel on $(0, 2\pi]^2$. -/
theorem setIntegral_poissonKernelDiskTwo {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1) :
    (∫ p : ℝ × ℝ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
      ((2 * Real.pi)⁻¹ * poissonKernel 0 w₁ (Circle.exp p.1)) *
        ((2 * Real.pi)⁻¹ * poissonKernel 0 w₂ (Circle.exp p.2))) = 1 := by
  rw [Measure.volume_eq_prod]
  refine (setIntegral_prod_mul
    (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 w₁ (Circle.exp θ))
    (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 w₂ (Circle.exp θ))
    (Set.Ioc 0 (2 * Real.pi)) (Set.Ioc 0 (2 * Real.pi))).trans ?_
  rw [setIntegral_poissonKernelDiskAngle hw₁, setIntegral_poissonKernelDiskAngle hw₂, mul_one]

private lemma ofReal_mem_ball_of_mem_Ico_unit {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2

private lemma circle_exp_arg_eq (ζ : Circle) : Circle.exp (Complex.arg (ζ : ℂ)) = ζ := by
  ext; simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)

private lemma circle_exp_periodic : Function.Periodic Circle.exp (2 * Real.pi) := fun θ ↦ by
  ext; rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
    show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma poissonCircleConv_one_dim {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (ζ : Circle) :
    f (radialScaleClosedDisk r (circleToClosedDisk ζ)) =
      ∫ θ : ℝ in Set.Ioc 0 (2 * Real.pi),
        (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp θ)) : ℂ) *
          f (circleToClosedDisk (ζ * Circle.exp θ)) := by
  let w : ℂ := (r : ℂ) * (ζ : ℂ)
  have hw : w ∈ Metric.ball (0 : ℂ) 1 :=
    ofReal_mul_mem_ball_closedUnitDisk hr (circleToClosedDisk ζ).property
  have hpt : radialScaleClosedDisk r (circleToClosedDisk ζ) = ⟨w, ball_subset_closedBall hw⟩ := by
    ext; exact coe_radialScaleClosedDisk_of_mem_Icc ⟨hr.1, hr.2.le⟩ (circleToClosedDisk ζ)
  let g : ℝ → ℂ := fun θ : ℝ ↦
    (((2 * Real.pi)⁻¹ * poissonKernel 0 w (Circle.exp θ)) : ℂ) *
      f (circleToClosedDisk (Circle.exp θ))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]; rw [circle_exp_periodic θ]
  have h1 : f (radialScaleClosedDisk r (circleToClosedDisk ζ)) =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [hpt, eq_circleAverage_poissonKernel_sphere_of_memDiskRadial hf hw,
      Real.circleAverage_def, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hc : circleMap 0 1 θ = (Circle.exp θ : ℂ) := by simp [circleMap]
    have hs : (Circle.exp θ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (Circle.exp θ))
    have hce : (⟨(Circle.exp θ : ℂ), hs⟩ : Circle) = Circle.exp θ := Circle.ext rfl
    rw [hc, circleZeroExtend_of_mem _ hs, hce, Complex.real_smul, Complex.real_smul]
    dsimp only [g]; ring
  let α : ℝ := Complex.arg (ζ : ℂ)
  have hshift : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), g θ) =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), g (θ + α) := by
    rw [intervalIntegral.integral_comp_add_right g α, zero_add, add_comm (2 * Real.pi) α,
      hg_per.intervalIntegral_add_eq α 0, zero_add]
  rw [h1, hshift, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  dsimp only [g]
  have hexp : Circle.exp (θ + α) = ζ * Circle.exp θ := by
    rw [add_comm θ α, Circle.exp_add, circle_exp_arg_eq ζ]
  have hK : poissonKernel 0 w (Circle.exp (θ + α)) = poissonKernel 0 (r : ℂ) (Circle.exp θ) := by
    rw [hexp, Circle.coe_mul,
      ← TauCeti.poissonKernel_inv_mul_sub (c := 0) (a := w) (z := (ζ : ℂ) * (Circle.exp θ : ℂ))
        (q := (ζ : ℂ)) ζ.coe_ne_zero]
    have ha : (ζ : ℂ)⁻¹ * (w - 0) = (r : ℂ) := by
      dsimp only [w]; rw [sub_zero, mul_comm (r : ℂ) (ζ : ℂ), inv_mul_cancel_left₀ ζ.coe_ne_zero]
    have hz : (ζ : ℂ)⁻¹ * ((ζ : ℂ) * (Circle.exp θ : ℂ) - 0) = (Circle.exp θ : ℂ) := by
      rw [sub_zero, inv_mul_cancel_left₀ ζ.coe_ne_zero]
    rw [ha, hz]
  rw [hK, hexp]

/-- Joint integrability on $(0, 2\pi]^2$ of the rotation-shifted two-dimensional Poisson
integrand for `Complex.MemDiskRadialTwo`. -/
theorem integrableOn_poissonKernelDiskTwo_mul_circle
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskRadialTwo Φ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (ζ₁ ζ₂ : Circle) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
          ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2)) : ℂ) *
          Φ (circleToClosedDisk (ζ₁ * Circle.exp p.1), circleToClosedDisk (ζ₂ * Circle.exp p.2)))
      (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
  obtain ⟨B, _, hB⟩ := hΦ.exists_norm_le
  have hr_ball := ofReal_mem_ball_of_mem_Ico_unit hr
  have hint_K := integrableOn_poissonKernelDiskTwo hr_ball hr_ball
  have hmeas_Φ : Measurable (fun p : ℝ × ℝ ↦
      Φ (circleToClosedDisk (ζ₁ * Circle.exp p.1), circleToClosedDisk (ζ₂ * Circle.exp p.2))) :=
    (measurable_restrict_of_memDiskRadialTwo hΦ).comp
      (((continuous_const.mul (Circle.exp.continuous.comp continuous_fst)).prodMk
        (continuous_const.mul (Circle.exp.continuous.comp continuous_snd))).measurable)
  have hmeas_K : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
        ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2)) : ℂ))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) := by
    simpa only [Complex.ofReal_mul] using
      Complex.continuous_ofReal.comp_aestronglyMeasurable hint_K.aestronglyMeasurable
  refine (hint_K.const_mul B).mono' (hmeas_K.mul hmeas_Φ.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  have hcast : (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
      ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2)) : ℂ) =
      Complex.ofReal (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
        ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2))) := by push_cast; rfl
  change ‖(((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
      ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2)) : ℂ) *
      Φ (circleToClosedDisk (ζ₁ * Circle.exp p.1), circleToClosedDisk (ζ₂ * Circle.exp p.2))‖ ≤ _
  rw [hcast, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (poissonKernelDiskTwo_nonneg hr_ball hr_ball p), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (poissonKernelDiskTwo_nonneg hr_ball hr_ball p)

/-- **Two-dimensional rotation-invariant Poisson integral formula** on `Circle × Circle` for
`Complex.MemDiskRadialTwo`. -/
theorem eq_setIntegral_poissonKernel_of_memDiskRadialTwo
    {Φ : closedUnitDisk × closedUnitDisk → ℂ} (hΦ : MemDiskRadialTwo Φ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (ζ₁ ζ₂ : Circle) :
    Φ (radialScaleClosedDisk r (circleToClosedDisk ζ₁),
        radialScaleClosedDisk r (circleToClosedDisk ζ₂)) =
      ∫ p : ℝ × ℝ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
        (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
          ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2)) : ℂ) *
          Φ (circleToClosedDisk (ζ₁ * Circle.exp p.1),
            circleToClosedDisk (ζ₂ * Circle.exp p.2)) := by
  rw [poissonCircleConv_one_dim
      (hΦ.memDiskRadial_left (radialScaleClosedDisk r (circleToClosedDisk ζ₂))) hr ζ₁,
    Measure.volume_eq_prod,
    setIntegral_prod _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸
      integrableOn_poissonKernelDiskTwo_mul_circle hΦ hr ζ₁ ζ₂)]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ₁ _ ↦ ?_
  dsimp only
  rw [poissonCircleConv_one_dim (hΦ.memDiskRadial_right (circleToClosedDisk (ζ₁ * Circle.exp θ₁)))
      hr ζ₂, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun θ₂ _ ↦ by ring

/-- **Two-dimensional rotation-invariant Poisson convolution identity** for
`Complex.diskDilateTwo` on `Circle × Circle`. -/
theorem diskDilateTwo_circle_eq_poissonConv {Φ : Disk2Lp} (hΦ : Φ ∈ DiskRadialTwoAlg)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (ζ₁ ζ₂ : Circle) :
    diskDilateTwo r hr Φ (circleToClosedDisk ζ₁, circleToClosedDisk ζ₂) =
      ∫ p : ℝ × ℝ in Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
        (((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.1)) *
          ((2 * Real.pi)⁻¹ * poissonKernel 0 (r : ℂ) (Circle.exp p.2)) : ℂ) *
          Φ (circleToClosedDisk (ζ₁ * Circle.exp p.1),
            circleToClosedDisk (ζ₂ * Circle.exp p.2)) := by
  rw [diskDilateTwo_apply]; exact eq_setIntegral_poissonKernel_of_memDiskRadialTwo hΦ hr ζ₁ ζ₂

/-! ### Tensor-Product Constructors and Separation Witnesses -/
/-- Pointwise tensor product `(z, w) ↦ f.val z * g.val w` on `Complex.closedUnitDisk`. -/
def diskRadialTwoProd (f g : DiskRadialAlg) : Disk2Lp :=
  ⟨fun p ↦ f.val p.1 * g.val p.2, memℓp_infty ⟨‖f‖ * ‖g‖, by
    rintro _ ⟨p, rfl⟩; dsimp only; rw [norm_mul]
    exact mul_le_mul (norm_diskRadialAlg_apply_le f p.1)
      (norm_diskRadialAlg_apply_le g p.2) (norm_nonneg _) (norm_nonneg _)⟩⟩

lemma diskRadialTwoProd_def (f g : DiskRadialAlg) :
    ⇑(diskRadialTwoProd f g) = fun p ↦ f.val p.1 * g.val p.2 := by rfl

@[simp, grind =] lemma diskRadialTwoProd_apply (f g : DiskRadialAlg)
    (p : closedUnitDisk × closedUnitDisk) :
    diskRadialTwoProd f g p = f.val p.1 * g.val p.2 := by rfl

/-- Tensor product of $f, g \in H^\infty_{\mathrm{r}}(\mathbb{D})$ belongs to
$H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
theorem diskRadialTwoProd_mem_diskRadialTwoAlg (f g : DiskRadialAlg) :
    diskRadialTwoProd f g ∈ DiskRadialTwoAlg := by
  rw [mem_diskRadialTwoAlg_iff, memDiskRadialTwo_iff_separately]
  refine ⟨lp.memℓp _, fun w ↦ ?_, fun z ↦ ?_⟩
  · exact (show (fun z ↦ diskRadialTwoProd f g (z, w)) = (g.val w) • f.val by
      funext z; simp [smul_eq_mul, mul_comm]) ▸ f.property.smul (g.val w)
  · exact (show (fun w ↦ diskRadialTwoProd f g (z, w)) = (f.val z) • g.val by
      funext w; simp [smul_eq_mul]) ▸ g.property.smul (f.val z)

/-- Tensor product of $f, g \in A(\mathbb{D})$ belongs to
$C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$. -/
theorem diskContBoundaryTwoProd_mem (f g : DiskAlgebra) :
    diskRadialTwoProd (diskAlgebraToDiskRadial f) (diskAlgebraToDiskRadial g) ∈
      DiskContBoundaryTwoAlg :=
  ⟨lp.memℓp _,
    fun w ↦ ⟨(g.val w) • f, fun z ↦ by
      change g.val w * f.val z = f.val z * g.val w; exact mul_comm _ _⟩,
    fun z ↦ ⟨(f.val z) • g, fun _ ↦ rfl⟩⟩

/-- Non-constant positive witness `(z, w) ↦ z * w` in
$C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$. -/
def diskCoordTwoProd : Disk2Lp := diskRadialTwoProd diskRadialCoord diskRadialCoord

@[simp, grind =] lemma diskCoordTwoProd_apply (z w : closedUnitDisk) :
    diskCoordTwoProd (z, w) = z.val * w.val := by simp [diskCoordTwoProd]

/-- `Complex.diskCoordTwoProd` belongs to $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$. -/
theorem diskCoordTwoProd_mem_diskContBoundaryTwoAlg :
    diskCoordTwoProd ∈ DiskContBoundaryTwoAlg :=
  diskContBoundaryTwoProd_mem diskCoord diskCoord

/-- `Complex.diskCoordTwoProd` has supremum norm `1`. -/
theorem norm_diskCoordTwoProd : ‖diskCoordTwoProd‖ = 1 := by
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun p ↦ ?_) ?_
  · rw [diskCoordTwoProd_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.mp p.2.property)).trans (mem_closedBall_zero_iff.mp p.1.property)
  · calc (1 : ℝ) = ‖diskCoordTwoProd (circleToClosedDisk 1, circleToClosedDisk 1)‖ := by simp
      _ ≤ ‖diskCoordTwoProd‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero diskCoordTwoProd _

/-- Separating witness `(z, w) ↦ cayleyExpSingular z` in
$H^\infty_{\mathrm{r}}(\mathbb{D}^2) \setminus C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2)$. -/
def cayleyExpSingularLeftTwo : Disk2Lp :=
  diskRadialTwoProd (toDiskRadialAlg memDiskRadial_cayleyExpSingular) 1

@[simp, grind =] lemma cayleyExpSingularLeftTwo_apply (z w : closedUnitDisk) :
    cayleyExpSingularLeftTwo (z, w) = cayleyExpSingular z := by simp [cayleyExpSingularLeftTwo]

/-- `Complex.cayleyExpSingularLeftTwo` belongs to $H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
theorem cayleyExpSingularLeftTwo_mem_diskRadialTwoAlg :
    cayleyExpSingularLeftTwo ∈ DiskRadialTwoAlg :=
  diskRadialTwoProd_mem_diskRadialTwoAlg (toDiskRadialAlg memDiskRadial_cayleyExpSingular) 1

/-- Negative separation witness: `Complex.cayleyExpSingularLeftTwo` lies outside
`Complex.DiskContBoundaryTwoAlg`, proving $C^{\mathrm{S}}_{\mathrm{A}}(\mathbb{D}^2) \subsetneq
H^\infty_{\mathrm{r}}(\mathbb{D}^2)$. -/
theorem cayleyExpSingularLeftTwo_notMem_diskContBoundaryTwoAlg :
    cayleyExpSingularLeftTwo ∉ DiskContBoundaryTwoAlg := by
  intro hmem; obtain ⟨f, hf⟩ := hmem.2.1 (circleToClosedDisk 1)
  apply not_mem_range_diskAlgebraToDiskRadial_cayleyExpSingular
  refine ⟨f, ?_⟩; apply Subtype.ext; apply lp.ext; funext z
  simpa only [coe_diskAlgebraToDiskRadial_apply, coe_toDiskRadialAlg_apply,
    cayleyExpSingularLeftTwo_apply] using hf z

/-- Negative witness: `(z, w) ↦ star z` fails `Complex.MemDiskRadialTwo`. -/
theorem not_memDiskRadialTwo_conj_fst :
    ¬ MemDiskRadialTwo (fun p : closedUnitDisk × closedUnitDisk ↦ star p.1.val) :=
  fun h ↦ not_memDiskRadial_conj (h.memDiskRadial_left (circleToClosedDisk 1))

end Complex
