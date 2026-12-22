/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Radial-Limit Hardy Algebra $H^\infty_{\mathrm{r}}(\mathbb{D})$ and Poisson Representation

Develops the radial-limit Hardy algebra $H^\infty_{\mathrm{r}}(\mathbb{D})$ on
`Complex.closedUnitDisk` (`Metric.closedBall (0 : ℂ) 1`) alongside `Complex.DiskAlgebra`:

1. **Algebra and embeddings**: `Complex.MemDiskRadial`, the norm-closed unital Banach subalgebra
   `Complex.DiskRadialAlg` inside `lp (fun _ : closedUnitDisk ↦ ℂ) ∞`, and isometric embeddings
   `Complex.diskAlgebraToDiskRadial : DiskAlgebra →ₐ[ℂ] DiskRadialAlg` and
   `Complex.diskRadialToHInfty : DiskRadialAlg →ₐ[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`.
2. **Poisson representation and measurability**: `Complex.measurable_restrict_of_memDiskRadial`,
   `Complex.eq_circleAverage_poissonKernel_of_memDiskRadial`,
   `Complex.eq_circleAverage_poissonKernel_sphere_of_memDiskRadial`,
   `Complex.re_eq_planarPoissonIntegral_of_memDiskRadial`, and
   `Complex.im_eq_planarPoissonIntegral_of_memDiskRadial`.
3. **Boundary maximum modulus, sum-of-squares, and closed boundary traces**:
   `Complex.norm_le_of_forall_circle_norm_le_diskRadial`,
   `Complex.norm_diskRadialAlg_eq_ciSup_circle`,
   `Complex.norm_sq_le_circleAverage_poissonKernel_of_memDiskRadial`,
   `Complex.sum_norm_sq_le_of_forall_circle_diskRadial`,
   `Complex.tsum_norm_sq_le_of_forall_circle_diskRadial`,
   `Complex.diskRadialToCircleLp`, `Complex.isClosed_memDiskRadial_circle`,
   `Complex.diskAlgebraToCircle`, and `Complex.isClosed_range_restrict_diskAlgebra`.
4. **Witnesses**: `Complex.diskRadialCoord`, non-member witnesses (`not_memDiskRadial_conj`,
   `not_memDiskRadial_ballIndicator`, `not_memDiskRadial_invOneSub`), strict inclusion
   $A(\mathbb{D}) \subsetneq H^\infty_{\mathrm{r}}(\mathbb{D})$ via `Complex.cayleyExpSingular`,
   and an infinite $\ell^2$ sum-of-squares witness (`Complex.tsum_norm_sq_halfPowMulPow_le`).

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

section ClosedDiskAndZeroExtend

/-- Canonical embedding of the unit circle `Circle` into `Complex.closedUnitDisk`. -/
noncomputable def circleToClosedDisk (ζ : Circle) : closedUnitDisk :=
  ⟨(ζ : ℂ), mem_closedBall_zero_iff.mpr ζ.norm_coe.le⟩

/-- Definitional formula for `Complex.circleToClosedDisk`. -/
lemma circleToClosedDisk_def (ζ : Circle) :
    circleToClosedDisk ζ = ⟨(ζ : ℂ), mem_closedBall_zero_iff.mpr ζ.norm_coe.le⟩ := rfl

@[simp, grind =]
lemma coe_circleToClosedDisk (ζ : Circle) : (circleToClosedDisk ζ : ℂ) = (ζ : ℂ) := rfl

@[continuity, fun_prop]
lemma continuous_circleToClosedDisk : Continuous circleToClosedDisk :=
  continuous_subtypeVal.subtype_mk _

/-- `Complex.circleToClosedDisk` is injective. -/
theorem circleToClosedDisk_injective : Function.Injective circleToClosedDisk :=
  fun _ _ h ↦ Circle.ext (congrArg (fun z : closedUnitDisk ↦ z.val) h)

/-- Membership lemma for clamped radial points in `Complex.closedUnitDisk`. -/
lemma clamp_unit_mem_closedDisk (r : ℝ) (ζ : Circle) :
    ((min (max r 0) 1 : ℝ) : ℂ) * (ζ : ℂ) ∈ closedUnitDisk := by
  rw [closedUnitDisk_def, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Circle.norm_coe, mul_one,
    abs_of_nonneg (le_min (le_max_right r 0) zero_le_one)]
  exact min_le_right _ 1

/-- Clamped radial point `min (max r 0) 1 * ζ` inside `Complex.closedUnitDisk`. -/
noncomputable def radialClosedDiskPoint (r : ℝ) (ζ : Circle) : closedUnitDisk :=
  ⟨((min (max r 0) 1 : ℝ) : ℂ) * (ζ : ℂ), clamp_unit_mem_closedDisk r ζ⟩

/-- Definitional formula for `Complex.radialClosedDiskPoint`. -/
lemma radialClosedDiskPoint_def (r : ℝ) (ζ : Circle) :
    radialClosedDiskPoint r ζ =
      ⟨((min (max r 0) 1 : ℝ) : ℂ) * (ζ : ℂ), clamp_unit_mem_closedDisk r ζ⟩ := rfl

@[simp, grind =]
lemma coe_radialClosedDiskPoint (r : ℝ) (ζ : Circle) :
    (radialClosedDiskPoint r ζ : ℂ) = ((min (max r 0) 1 : ℝ) : ℂ) * (ζ : ℂ) := rfl

lemma radialClosedDiskPoint_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ζ : Circle) :
    (radialClosedDiskPoint r ζ : ℂ) = (r : ℂ) * (ζ : ℂ) := by
  simp [max_eq_left hr.1, min_eq_left hr.2]

@[simp]
lemma radialClosedDiskPoint_one (ζ : Circle) :
    radialClosedDiskPoint 1 ζ = circleToClosedDisk ζ := by ext; simp

@[continuity, fun_prop]
lemma continuous_radialClosedDiskPoint (ζ : Circle) :
    Continuous (fun r : ℝ ↦ radialClosedDiskPoint r ζ) :=
  ((Complex.continuous_ofReal.comp ((continuous_id.max continuous_const).min
    continuous_const)).mul continuous_const).subtype_mk _

/-- Multiplying a point of `Complex.closedUnitDisk` by `r ∈ [0, 1)` lands in `Metric.ball 0 1`. -/
lemma ofReal_mul_mem_ball_closedUnitDisk {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedUnitDisk) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1 (mem_closedBall_zero_iff.mp hz)).trans_lt hr.2

/-- Extension by zero to `ℂ` of a function on `Complex.closedUnitDisk`. -/
noncomputable def closedDiskZeroExtend (f : closedUnitDisk → ℂ) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ closedUnitDisk then f ⟨z, hz⟩ else 0

/-- Definitional formula for `Complex.closedDiskZeroExtend`. -/
lemma closedDiskZeroExtend_def (f : closedUnitDisk → ℂ) (z : ℂ) :
    closedDiskZeroExtend f z =
      by classical exact if hz : z ∈ closedUnitDisk then f ⟨z, hz⟩ else 0 := rfl

@[simp, grind =]
lemma closedDiskZeroExtend_of_mem (f : closedUnitDisk → ℂ) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    closedDiskZeroExtend f z = f ⟨z, hz⟩ := by rw [closedDiskZeroExtend_def]; exact dite_eq_left hz

@[simp, grind =]
lemma closedDiskZeroExtend_of_notMem (f : closedUnitDisk → ℂ) {z : ℂ} (hz : z ∉ closedUnitDisk) :
    closedDiskZeroExtend f z = 0 := by rw [closedDiskZeroExtend_def]; exact dite_eq_right hz

@[grind =]
lemma closedDiskZeroExtend_coe (f : closedUnitDisk → ℂ) (z : closedUnitDisk) :
    closedDiskZeroExtend f z.val = f z := closedDiskZeroExtend_of_mem f z.property

lemma closedDiskZeroExtend_coe_diskAlgebra (f : DiskAlgebra) (z : ℂ) :
    closedDiskZeroExtend (fun w : closedUnitDisk ↦ f.val w) z = diskZeroExtend f.val z := by
  by_cases hz : z ∈ closedUnitDisk
  · rw [closedDiskZeroExtend_of_mem _ hz, diskZeroExtend_of_mem _ hz]; rfl
  · rw [closedDiskZeroExtend_of_notMem _ hz, diskZeroExtend_of_notMem _ hz]

/-- Extension by zero to `ℂ` of a function on `Circle`. -/
noncomputable def circleZeroExtend (g : Circle → ℂ) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ Metric.sphere (0 : ℂ) 1 then g ⟨z, hz⟩ else 0

/-- Definitional formula for `Complex.circleZeroExtend`. -/
lemma circleZeroExtend_def (g : Circle → ℂ) (z : ℂ) :
    circleZeroExtend g z =
      by classical exact if hz : z ∈ Metric.sphere (0 : ℂ) 1 then g ⟨z, hz⟩ else 0 := rfl

@[grind =]
lemma circleZeroExtend_of_mem (g : Circle → ℂ) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    circleZeroExtend g z = g ⟨z, hz⟩ := by rw [circleZeroExtend_def]; exact dite_eq_left hz

@[grind =]
lemma circleZeroExtend_of_notMem (g : Circle → ℂ) {z : ℂ} (hz : z ∉ Metric.sphere (0 : ℂ) 1) :
    circleZeroExtend g z = 0 := by rw [circleZeroExtend_def]; exact dite_eq_right hz

private lemma closedDiskZeroExtend_eqOn_circleZeroExtend (f : closedUnitDisk → ℂ) :
    Set.EqOn (closedDiskZeroExtend f) (circleZeroExtend (fun ζ : Circle ↦ f (circleToClosedDisk ζ)))
      (Metric.sphere (0 : ℂ) 1) := fun z hz ↦ by
  rw [closedDiskZeroExtend_of_mem f (sphere_subset_closedBall hz), circleZeroExtend_of_mem _ hz]
  rfl

private noncomputable def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma radialSeq_mem_Ico (n : ℕ) : radialSeq n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨(radialSeq_pos n).le, radialSeq_lt_one n⟩

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall radialSeq_lt_one⟩
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at h1; exact h1

end ClosedDiskAndZeroExtend

section DiskRadialAlgebra

/-- A bounded function `f : closedUnitDisk → ℂ` belongs to $H^\infty_{\mathrm{r}}(\mathbb{D})$
(`Complex.MemDiskRadial`) if its zero-extension is holomorphic on `Metric.ball (0 : ℂ) 1` and
its radial slices converge to `f (circleToClosedDisk ζ)` as $r \to 1^-$ for every
`ζ : Circle`. -/
def MemDiskRadial (f : closedUnitDisk → ℂ) : Prop :=
  BddAbove (Set.range fun z ↦ ‖f z‖) ∧
    DifferentiableOn ℂ (closedDiskZeroExtend f) (Metric.ball (0 : ℂ) 1) ∧
    ∀ ζ : Circle,
      Tendsto (fun r : ℝ ↦ f (radialClosedDiskPoint r ζ)) (𝓝[<] (1 : ℝ))
        (𝓝 (f (circleToClosedDisk ζ)))

/-- Definitional formula for `Complex.MemDiskRadial`. -/
lemma memDiskRadial_def (f : closedUnitDisk → ℂ) :
    MemDiskRadial f =
      (BddAbove (Set.range fun z ↦ ‖f z‖) ∧
        DifferentiableOn ℂ (closedDiskZeroExtend f) (Metric.ball (0 : ℂ) 1) ∧
        ∀ ζ : Circle,
          Tendsto (fun r : ℝ ↦ f (radialClosedDiskPoint r ζ)) (𝓝[<] (1 : ℝ))
            (𝓝 (f (circleToClosedDisk ζ)))) := by rfl

lemma MemDiskRadial.bddAbove {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) :
    BddAbove (Set.range fun z ↦ ‖f z‖) := hf.1

lemma MemDiskRadial.memLp_infty {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) : Memℓp f ∞ :=
  memℓp_infty_iff.mpr hf.1

lemma MemDiskRadial.differentiableOn {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) :
    DifferentiableOn ℂ (closedDiskZeroExtend f) (Metric.ball (0 : ℂ) 1) := hf.2.1

lemma MemDiskRadial.tendsto_radial {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) (ζ : Circle) :
    Tendsto (fun r : ℝ ↦ f (radialClosedDiskPoint r ζ)) (𝓝[<] (1 : ℝ))
      (𝓝 (f (circleToClosedDisk ζ))) := hf.2.2 ζ

lemma MemDiskRadial.tendsto_radial_zeroExtend {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f)
    (ζ : Circle) :
    Tendsto (fun r : ℝ ↦ closedDiskZeroExtend f ((r : ℂ) * (ζ : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝 (f (circleToClosedDisk ζ))) := by
  refine (hf.tendsto_radial ζ).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [← closedDiskZeroExtend_coe f (radialClosedDiskPoint r ζ),
    radialClosedDiskPoint_of_mem_Icc ⟨hr.1, hr.2.le⟩]

/-- Radial convergence holds at every point `z : Complex.closedUnitDisk` for
`Complex.MemDiskRadial`. -/
theorem MemDiskRadial.tendsto_radial_closedDisk {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f)
    (z : closedUnitDisk) :
    Tendsto (fun r : ℝ ↦ closedDiskZeroExtend f ((r : ℂ) * z.val)) (𝓝[<] (1 : ℝ)) (𝓝 (f z)) := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hz | hz
  · have hcont : ContinuousAt (closedDiskZeroExtend f) z.val :=
      hf.differentiableOn.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
    have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * z.val) (𝓝[<] (1 : ℝ)) (𝓝 z.val) := by
      simpa only [Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.mul_const z.val).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [← closedDiskZeroExtend_coe f z]
    exact hcont.tendsto.comp hpath
  · let ζ : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
    have hz_eq : z = circleToClosedDisk ζ := Subtype.ext rfl
    rw [hz_eq]; exact hf.tendsto_radial_zeroExtend ζ

/-- Equivalence between `Complex.MemDiskRadial` and the radial-limit formulation using
`Complex.closedDiskZeroExtend`. -/
theorem memDiskRadial_iff_tendsto_zeroExtend {f : closedUnitDisk → ℂ} :
    MemDiskRadial f ↔
      BddAbove (Set.range fun z ↦ ‖f z‖) ∧
        DifferentiableOn ℂ (closedDiskZeroExtend f) (Metric.ball (0 : ℂ) 1) ∧
        ∀ ζ : Circle,
          Tendsto (fun r : ℝ ↦ closedDiskZeroExtend f ((r : ℂ) * (ζ : ℂ))) (𝓝[<] (1 : ℝ))
            (𝓝 (f (circleToClosedDisk ζ))) := by
  refine ⟨fun hf ↦ ⟨hf.bddAbove, hf.differentiableOn, hf.tendsto_radial_zeroExtend⟩,
    fun ⟨hb, hd, ht⟩ ↦ ⟨hb, hd, fun ζ ↦ (ht ζ).congr' ?_⟩⟩
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [← closedDiskZeroExtend_coe f (radialClosedDiskPoint r ζ),
    radialClosedDiskPoint_of_mem_Icc ⟨hr.1, hr.2.le⟩]

/-- Equivalence between `Complex.MemDiskRadial` and the `Ico 0 1` piecewise radial-limit
formulation. -/
theorem memDiskRadial_iff_ite {f : closedUnitDisk → ℂ} :
    MemDiskRadial f ↔
      BddAbove (Set.range fun z ↦ ‖f z‖) ∧
        DifferentiableOn ℂ (closedDiskZeroExtend f) (Metric.ball (0 : ℂ) 1) ∧
        ∀ ζ : Circle,
          Tendsto
            (fun r : ℝ ↦ by
              classical
              exact if hr : r ∈ Set.Ico (0 : ℝ) 1 then
                f ⟨(r : ℂ) * (ζ : ℂ), ball_subset_closedBall
                  (ofReal_mul_mem_ball_closedUnitDisk hr (circleToClosedDisk ζ).property)⟩
              else 0)
            (𝓝[<] (1 : ℝ)) (𝓝 (f (circleToClosedDisk ζ))) := by
  classical
  refine ⟨fun hf ↦ ⟨hf.bddAbove, hf.differentiableOn, fun ζ ↦ ?_⟩, fun ⟨hb, hd, ht⟩ ↦ ?_⟩
  · refine (hf.tendsto_radial ζ).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]; congr 1; ext; exact radialClosedDiskPoint_of_mem_Icc ⟨hr.1, hr.2.le⟩ ζ
  · refine ⟨hb, hd, fun ζ ↦ (ht ζ).congr' ?_⟩
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]; congr 1; ext
    exact (radialClosedDiskPoint_of_mem_Icc ⟨hr.1, hr.2.le⟩ ζ).symm

lemma memDiskRadial_const (c : ℂ) : MemDiskRadial (fun _ : closedUnitDisk ↦ c) := by
  refine ⟨⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, ?_, fun _ ↦ tendsto_const_nhds⟩
  exact (differentiableOn_const c).congr fun z hz ↦
    closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)

lemma memDiskRadial_zero : MemDiskRadial (0 : closedUnitDisk → ℂ) := memDiskRadial_const 0

lemma memDiskRadial_one : MemDiskRadial (1 : closedUnitDisk → ℂ) := memDiskRadial_const 1

lemma MemDiskRadial.add {f g : closedUnitDisk → ℂ} (hf : MemDiskRadial f) (hg : MemDiskRadial g) :
    MemDiskRadial (f + g) :=
  ⟨(hf.memLp_infty.add hg.memLp_infty).bddAbove,
    (hf.differentiableOn.add hg.differentiableOn).congr fun _ hz ↦ by
      simp only [Pi.add_apply]
      rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
      rfl,
    fun ζ ↦ (hf.tendsto_radial ζ).add (hg.tendsto_radial ζ)⟩

lemma MemDiskRadial.neg {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) : MemDiskRadial (-f) :=
  ⟨hf.memLp_infty.neg.bddAbove,
    hf.differentiableOn.neg.congr fun _ hz ↦ by
      simp only [Pi.neg_apply]
      rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
      rfl,
    fun ζ ↦ (hf.tendsto_radial ζ).neg⟩

lemma MemDiskRadial.sub {f g : closedUnitDisk → ℂ} (hf : MemDiskRadial f) (hg : MemDiskRadial g) :
    MemDiskRadial (f - g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma MemDiskRadial.mul {f g : closedUnitDisk → ℂ} (hf : MemDiskRadial f) (hg : MemDiskRadial g) :
    MemDiskRadial (f * g) :=
  ⟨(hf.memLp_infty.infty_mul hg.memLp_infty).bddAbove,
    (hf.differentiableOn.mul hg.differentiableOn).congr fun _ hz ↦ by
      simp only [Pi.mul_apply]
      rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
      rfl,
    fun ζ ↦ (hf.tendsto_radial ζ).mul (hg.tendsto_radial ζ)⟩

lemma MemDiskRadial.smul (c : ℂ) {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) :
    MemDiskRadial (c • f) :=
  ⟨(hf.memLp_infty.const_smul c).bddAbove,
    (hf.differentiableOn.const_smul c).congr fun _ hz ↦ by
      simp only [Pi.smul_apply]
      rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
      rfl,
    fun ζ ↦ (hf.tendsto_radial ζ).const_smul c⟩

/-- Every continuous function on `Complex.closedUnitDisk` that is holomorphic on
`Metric.ball (0 : ℂ) 1` satisfies `Complex.MemDiskRadial`. -/
theorem memDiskRadial_of_continuous {f : closedUnitDisk → ℂ} (hcont : Continuous f)
    (hdiff : DifferentiableOn ℂ (closedDiskZeroExtend f) (Metric.ball (0 : ℂ) 1)) :
    MemDiskRadial f := by
  have : CompactSpace closedUnitDisk := isCompact_iff_compactSpace.mp isCompact_closedUnitDisk
  refine ⟨(isCompact_range hcont.norm).bddAbove, hdiff, fun ζ ↦ ?_⟩
  have ht := (hcont.comp (continuous_radialClosedDiskPoint ζ)).tendsto 1
  rw [Function.comp_apply, radialClosedDiskPoint_one] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- The radial-limit Hardy algebra $H^\infty_{\mathrm{r}}(\mathbb{D})$ as a $\mathbb{C}$-subalgebra
of `lp (fun _ : closedUnitDisk ↦ ℂ) ∞`. -/
noncomputable def DiskRadialAlg : Subalgebra ℂ (lp (fun _ : closedUnitDisk ↦ ℂ) ∞) where
  carrier := {f | MemDiskRadial ⇑f}
  mul_mem' {f g} hf hg := by change MemDiskRadial ⇑(f * g); rw [FunLike.coe_mul]; exact hf.mul hg
  one_mem' := by
    change MemDiskRadial ⇑(1 : lp _ ∞); rw [FunLike.coe_one]; exact memDiskRadial_one
  add_mem' {f g} hf hg := by change MemDiskRadial ⇑(f + g); rw [FunLike.coe_add]; exact hf.add hg
  zero_mem' := by
    change MemDiskRadial ⇑(0 : lp _ ∞); rw [FunLike.coe_zero]; exact memDiskRadial_zero
  algebraMap_mem' c := by
    change MemDiskRadial ⇑(algebraMap ℂ (lp (fun _ : closedUnitDisk ↦ ℂ) ∞) c)
    rw [Algebra.algebraMap_eq_smul_one, FunLike.coe_smul, FunLike.coe_one]
    exact memDiskRadial_one.smul c

/-- Definitional carrier formula for `Complex.DiskRadialAlg`. -/
lemma diskRadialAlg_def :
    (DiskRadialAlg : Set (lp (fun _ : closedUnitDisk ↦ ℂ) ∞)) =
      {f : lp (fun _ : closedUnitDisk ↦ ℂ) ∞ | MemDiskRadial ⇑f} := by rfl

@[simp, grind =]
lemma mem_diskRadialAlg_iff {f : lp (fun _ : closedUnitDisk ↦ ℂ) ∞} :
    f ∈ DiskRadialAlg ↔ MemDiskRadial ⇑f := by rfl

/-- Constructor bundling a `Complex.MemDiskRadial` function into `Complex.DiskRadialAlg`. -/
noncomputable def toDiskRadialAlg {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) : DiskRadialAlg :=
  ⟨⟨f, hf.memLp_infty⟩, hf⟩

@[simp, grind =]
lemma coe_toDiskRadialAlg_apply {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f)
    (z : closedUnitDisk) : (toDiskRadialAlg hf).val z = f z := by rfl

/-- Pointwise evaluation bound `‖f.1 z‖ ≤ ‖f‖` on `Complex.DiskRadialAlg`. -/
lemma norm_diskRadialAlg_apply_le (f : DiskRadialAlg) (z : closedUnitDisk) : ‖f.val z‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.val z

/-- `Complex.DiskRadialAlg` is norm-closed in `lp (fun _ : closedUnitDisk ↦ ℂ) ∞`. -/
theorem isClosed_diskRadialAlg :
    IsClosed (DiskRadialAlg : Set (lp (fun _ : closedUnitDisk ↦ ℂ) ∞)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  change MemDiskRadial ⇑f
  refine ⟨f.memℓp.bddAbove, ?_, fun ζ ↦ ?_⟩
  · have hunif : TendstoUniformlyOn (fun n ↦ closedDiskZeroExtend ⇑(F n))
        (closedDiskZeroExtend ⇑f) atTop (Metric.ball (0 : ℂ) 1) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
      have hzc : z ∈ closedUnitDisk := ball_subset_closedBall hz
      rw [dist_eq_norm] at hn
      rw [closedDiskZeroExtend_of_mem _ hzc, closedDiskZeroExtend_of_mem _ hzc, dist_comm,
        dist_eq_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (F n - f) ⟨z, hzc⟩).trans_lt hn
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ (hF n).differentiableOn) isOpen_ball
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity))
    have hNF : ∀ z : closedUnitDisk, dist (F N z) (f z) < ε / 3 := fun z ↦ by
      rw [dist_eq_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (F N - f) z).trans_lt
        (by simpa only [dist_eq_norm] using hN N le_rfl)
    filter_upwards [Metric.tendsto_nhds.mp ((hF N).tendsto_radial ζ) (ε / 3) (by positivity)]
      with r hr
    calc dist (f (radialClosedDiskPoint r ζ)) (f (circleToClosedDisk ζ))
        ≤ dist (f (radialClosedDiskPoint r ζ)) (F N (radialClosedDiskPoint r ζ)) +
            dist (F N (radialClosedDiskPoint r ζ)) (F N (circleToClosedDisk ζ)) +
            dist (F N (circleToClosedDisk ζ)) (f (circleToClosedDisk ζ)) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (f (radialClosedDiskPoint r ζ))]
          exact add_lt_add (add_lt_add (hNF _) hr) (hNF _)
      _ = ε := by ring

/-- Complete Banach-algebra instance on `Complex.DiskRadialAlg`. -/
instance instCompleteSpaceDiskRadialAlg : CompleteSpace DiskRadialAlg :=
  isClosed_diskRadialAlg.completeSpace_coe

/-- The unit element `1 : Complex.DiskRadialAlg` has supremum norm `1`. -/
lemma norm_one_diskRadialAlg : ‖(1 : DiskRadialAlg)‖ = 1 := by
  have h1 : (0 : ℂ) ∈ closedUnitDisk := mem_closedBall_self zero_le_one
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp) ?_
  calc (1 : ℝ) = ‖(1 : DiskRadialAlg).val ⟨0, h1⟩‖ := by simp
    _ ≤ ‖(1 : DiskRadialAlg)‖ := norm_diskRadialAlg_apply_le 1 ⟨0, h1⟩

/-- Two elements of `Complex.DiskRadialAlg` agreeing on `Metric.ball (0 : ℂ) 1` are equal on all
of `Complex.closedUnitDisk`. -/
theorem eq_of_eqOn_ball_diskRadialAlg {f g : DiskRadialAlg}
    (h : ∀ z : Metric.ball (0 : ℂ) 1,
      f.val ⟨z.val, ball_subset_closedBall z.property⟩ =
          g.val ⟨z.val, ball_subset_closedBall z.property⟩) : f = g := by
  apply Subtype.ext; apply lp.ext; funext z
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hz | hz
  · exact h ⟨z.val, mem_ball_zero_iff.mpr hz⟩
  · let ζ : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
    have hz_eq : z = circleToClosedDisk ζ := Subtype.ext rfl
    rw [hz_eq]
    refine tendsto_nhds_unique (f.property.tendsto_radial ζ)
        ((g.property.tendsto_radial ζ).congr' ?_)
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (radialClosedDiskPoint r ζ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [radialClosedDiskPoint_of_mem_Icc ⟨hr.1, hr.2.le⟩]
      exact ofReal_mul_mem_ball_closedUnitDisk hr (circleToClosedDisk ζ).property
    exact (h ⟨_, hmem⟩).symm

/-- Canonical isometric $\mathbb{C}$-algebra embedding `Complex.DiskAlgebra →ₐ[ℂ] DiskRadialAlg`. -/
noncomputable def diskAlgebraToDiskRadial : DiskAlgebra →ₐ[ℂ] DiskRadialAlg where
  toFun f := toDiskRadialAlg (memDiskRadial_of_continuous f.val.continuous
    (f.property.congr fun z _ ↦ by rw [closedDiskZeroExtend_coe_diskAlgebra f z]))
  map_one' := by apply Subtype.ext; apply lp.ext; funext z; rfl
  map_mul' _ _ := by apply Subtype.ext; apply lp.ext; funext z; rfl
  map_zero' := by apply Subtype.ext; apply lp.ext; funext z; rfl
  map_add' _ _ := by apply Subtype.ext; apply lp.ext; funext z; rfl
  commutes' c := by
    apply Subtype.ext; apply lp.ext; funext z
    change (algebraMap ℂ C(closedBall (0 : ℂ) 1, ℂ) c) ⟨z.val, closedUnitDisk_def ▸ z.property⟩ =
      (algebraMap ℂ (lp (fun _ : closedUnitDisk ↦ ℂ) ∞) c) z
    simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional formula for `Complex.diskAlgebraToDiskRadial`. -/
lemma diskAlgebraToDiskRadial_def (f : DiskAlgebra) (z : closedUnitDisk) :
    (diskAlgebraToDiskRadial f).val z = f.val z := by rfl

@[simp, grind =]
lemma coe_diskAlgebraToDiskRadial_apply (f : DiskAlgebra) (z : closedUnitDisk) :
    (diskAlgebraToDiskRadial f).val z = f.val z := by rfl

/-- `Complex.diskAlgebraToDiskRadial` preserves the supremum norm. -/
theorem norm_diskAlgebraToDiskRadial (f : DiskAlgebra) :
    ‖diskAlgebraToDiskRadial f‖ = ‖f‖ := by
  refine le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg f) fun z ↦ norm_diskAlgebra_apply_le f z) ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_
  change ‖f.val z‖ ≤ ‖diskAlgebraToDiskRadial f‖
  rw [← coe_diskAlgebraToDiskRadial_apply f z]
  exact norm_diskRadialAlg_apply_le (diskAlgebraToDiskRadial f) z

/-- `Complex.diskAlgebraToDiskRadial` is an isometry. -/
theorem isometry_diskAlgebraToDiskRadial : Isometry diskAlgebraToDiskRadial :=
  AddMonoidHomClass.isometry_of_norm diskAlgebraToDiskRadial.toAddMonoidHom
    norm_diskAlgebraToDiskRadial

/-- `Complex.diskAlgebraToDiskRadial` is injective. -/
theorem diskAlgebraToDiskRadial_injective : Function.Injective diskAlgebraToDiskRadial :=
  isometry_diskAlgebraToDiskRadial.injective

/-- The image of `Complex.DiskAlgebra` inside `Complex.DiskRadialAlg` is norm-closed. -/
theorem isClosed_range_diskAlgebraToDiskRadial :
    IsClosed (Set.range diskAlgebraToDiskRadial) :=
  isometry_diskAlgebraToDiskRadial.isClosedEmbedding.isClosed_range

/-- Canonical restriction `Complex.DiskRadialAlg →ₐ[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
noncomputable def diskRadialToHInfty :
    DiskRadialAlg →ₐ[ℂ] HInftyBanachAlg (Metric.ball (0 : ℂ) 1) where
  toFun f :=
    toHInftyBanachAlg (f := closedDiskZeroExtend (fun w : closedUnitDisk ↦ f.val w))
      ⟨f.property.differentiableOn, ‖f‖, norm_nonneg f, fun z _ ↦ by
        by_cases hz : z ∈ closedUnitDisk
        · rw [closedDiskZeroExtend_of_mem _ hz]; exact norm_diskRadialAlg_apply_le f ⟨z, hz⟩
        · rw [closedDiskZeroExtend_of_notMem _ hz, norm_zero]; exact norm_nonneg f⟩
  map_one' := by
    apply Subtype.ext; ext z
    change closedDiskZeroExtend (fun w : closedUnitDisk ↦ (1 : DiskRadialAlg).val w) z.val = 1
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property)]
    simp
  map_mul' f g := by
    apply Subtype.ext; ext z
    change closedDiskZeroExtend (fun w : closedUnitDisk ↦ (f * g).val w) z.val =
      closedDiskZeroExtend (fun w : closedUnitDisk ↦ f.val w) z.val *
        closedDiskZeroExtend (fun w : closedUnitDisk ↦ g.val w) z.val
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property)]
    rfl
  map_zero' := by
    apply Subtype.ext; ext z
    change closedDiskZeroExtend (fun w : closedUnitDisk ↦ (0 : DiskRadialAlg).val w) z.val = 0
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property)]
    simp
  map_add' f g := by
    apply Subtype.ext; ext z
    change closedDiskZeroExtend (fun w : closedUnitDisk ↦ (f + g).val w) z.val =
      closedDiskZeroExtend (fun w : closedUnitDisk ↦ f.val w) z.val +
        closedDiskZeroExtend (fun w : closedUnitDisk ↦ g.val w) z.val
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property)]
    rfl
  commutes' c := by
    apply Subtype.ext; ext z
    change closedDiskZeroExtend
        (fun w : closedUnitDisk ↦ (algebraMap ℂ DiskRadialAlg c).val w) z.val =
      (algebraMap ℂ (HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) c).val z
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp

/-- Definitional formula for `Complex.diskRadialToHInfty`. -/
lemma diskRadialToHInfty_def (f : DiskRadialAlg) (z : Metric.ball (0 : ℂ) 1) :
    (diskRadialToHInfty f).val z = f.val ⟨z.val, ball_subset_closedBall z.property⟩ := by
  change closedDiskZeroExtend (fun w : closedUnitDisk ↦ f.val w) z.val =
    f.val ⟨z.val, ball_subset_closedBall z.property⟩
  exact closedDiskZeroExtend_of_mem _ (ball_subset_closedBall z.property)

@[simp, grind =]
lemma coe_diskRadialToHInfty_apply (f : DiskRadialAlg) (z : Metric.ball (0 : ℂ) 1) :
    (diskRadialToHInfty f).val z = f.val ⟨z.val, ball_subset_closedBall z.property⟩ :=
  diskRadialToHInfty_def f z

/-- `Complex.diskRadialToHInfty` preserves the supremum norm. -/
theorem norm_diskRadialToHInfty (f : DiskRadialAlg) : ‖diskRadialToHInfty f‖ = ‖f‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ by
    change ‖(diskRadialToHInfty f).val z‖ ≤ ‖f‖
    rw [coe_diskRadialToHInfty_apply]; exact norm_diskRadialAlg_apply_le f _) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun z ↦ ?_
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hz | hz
  · have hmem : z.val ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
    change ‖f.val z‖ ≤ ‖diskRadialToHInfty f‖
    rw [← coe_diskRadialToHInfty_apply f ⟨z.val, hmem⟩]
    exact BoundedContinuousFunction.norm_coe_le_norm (diskRadialToHInfty f).val _
  · let ζ : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
    have hz_eq : z = circleToClosedDisk ζ := Subtype.ext rfl
    rw [hz_eq]
    refine le_of_tendsto (f.property.tendsto_radial ζ).norm ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (radialClosedDiskPoint r ζ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [radialClosedDiskPoint_of_mem_Icc ⟨hr.1, hr.2.le⟩]
      exact ofReal_mul_mem_ball_closedUnitDisk hr (circleToClosedDisk ζ).property
    have heq : f.val (radialClosedDiskPoint r ζ) = (diskRadialToHInfty f).val ⟨_, hmem⟩ :=
      (coe_diskRadialToHInfty_apply f ⟨_, hmem⟩).symm
    rw [heq]; exact BoundedContinuousFunction.norm_coe_le_norm (diskRadialToHInfty f).val _

/-- `Complex.diskRadialToHInfty` is an isometry. -/
theorem isometry_diskRadialToHInfty : Isometry diskRadialToHInfty :=
  AddMonoidHomClass.isometry_of_norm diskRadialToHInfty.toAddMonoidHom norm_diskRadialToHInfty

/-- `Complex.diskRadialToHInfty` is injective. -/
theorem diskRadialToHInfty_injective : Function.Injective diskRadialToHInfty :=
  isometry_diskRadialToHInfty.injective

/-- Compatibility between `Complex.diskRadialToHInfty` and `Complex.diskAlgebraToHInfty`. -/
@[simp, grind =]
lemma diskRadialToHInfty_diskAlgebraToDiskRadial (f : DiskAlgebra) :
    diskRadialToHInfty (diskAlgebraToDiskRadial f) = diskAlgebraToHInfty f := by
  apply Subtype.ext; ext z; simp; rfl

end DiskRadialAlgebra

section PoissonAndMeasurability

/-- The boundary trace `ζ ↦ f (circleToClosedDisk ζ)` of any `Complex.MemDiskRadial` function
is Borel measurable on `Circle`. -/
theorem measurable_restrict_of_memDiskRadial {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) :
    Measurable (fun ζ : Circle ↦ f (circleToClosedDisk ζ)) := by
  refine measurable_of_tendsto_metrizable (f := fun n (ζ : Circle) ↦
    closedDiskZeroExtend f ((radialSeq n : ℂ) * (ζ : ℂ))) (fun n ↦ ?_) (tendsto_pi_nhds.mpr ?_)
  · have hcont : Continuous (fun ζ : Circle ↦ ((radialSeq n : ℂ) * (ζ : ℂ))) :=
      continuous_const.mul continuous_subtypeVal
    refine (hf.differentiableOn.continuousOn.comp_continuous hcont fun ζ ↦ ?_).measurable
    exact ofReal_mul_mem_ball_closedUnitDisk (radialSeq_mem_Ico n) (circleToClosedDisk ζ).property
  · intro ζ; exact (hf.tendsto_radial_zeroExtend ζ).comp tendsto_radialSeq

private lemma exists_norm_le_of_memDiskRadial {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : closedUnitDisk, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.bddAbove
  refine ⟨max M 0, le_max_right _ _, fun z ↦ (hM ⟨z, rfl⟩).trans (le_max_left _ _)⟩

private lemma measurable_closedDiskZeroExtend_circleMap {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) :
    Measurable (fun θ : ℝ ↦ closedDiskZeroExtend f (circleMap 0 1 θ)) := by
  have hmeas_c : Measurable (fun θ : ℝ ↦
      (⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩ : Circle)) :=
    ((continuous_circleMap 0 1).subtype_mk _).measurable
  have heq : (fun θ : ℝ ↦ closedDiskZeroExtend f (circleMap 0 1 θ)) =
      fun θ : ℝ ↦ f (circleToClosedDisk
        (⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩ : Circle)) := by
    funext θ
    exact closedDiskZeroExtend_coe f
      (circleToClosedDisk (⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩ : Circle))
  rw [heq]; exact (measurable_restrict_of_memDiskRadial hf).comp hmeas_c

private lemma circleIntegrable_of_measurable_bounded {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : ℂ → E}
    (hmeas : Measurable (fun θ : ℝ ↦ g (circleMap 0 1 θ))) {C : ℝ}
    (hbd : ∀ θ : ℝ, ‖g (circleMap 0 1 θ)‖ ≤ C) : CircleIntegrable g 0 1 := by
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  have : Fact (volume (Ioc (0 : ℝ) (2 * π)) < ⊤) :=
    ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall hbd)

private lemma circleIntegrable_closedDiskZeroExtend_of_memDiskRadial {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) : CircleIntegrable (closedDiskZeroExtend f) 0 1 := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_memDiskRadial hf
  refine circleIntegrable_of_measurable_bounded (C := M)
    (measurable_closedDiskZeroExtend_circleMap hf) fun θ ↦ ?_
  rw [closedDiskZeroExtend_of_mem _ (circleMap_mem_closedBall 0 zero_le_one θ)]; exact hM _

private lemma poissonKernel_zero_continuousOn_sphere {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) 1) :=
  TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := Metric.sphere (0 : ℂ) 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)

private lemma continuous_poissonKernel_circleMap {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun θ : ℝ ↦ poissonKernel 0 w (circleMap 0 1 θ)) :=
  (poissonKernel_zero_continuousOn_sphere hw).comp_continuous (continuous_circleMap 0 1) fun θ ↦
    circleMap_mem_sphere 0 zero_le_one θ

private lemma circleAverage_poissonKernel_dilate {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    closedDiskZeroExtend f ((ρ : ℂ) * w) =
      Real.circleAverage
        (fun ζ : ℂ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ((ρ : ℂ) * ζ)) 0 1 := by
  let g : ℂ → ℂ := fun z ↦ closedDiskZeroExtend f ((ρ : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) ρ⁻¹) := by
    refine hf.differentiableOn.comp ((differentiableOn_const (ρ : ℂ)).mul differentiableOn_id)
      fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ0).trans_eq (mul_inv_cancel₀ hρ0.ne')
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) ρ⁻¹) := hg_diff.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) ρ⁻¹ :=
    closedBall_subset_ball ((one_lt_inv₀ hρ0).mpr hρ1)
  have hharm_re : HarmonicOnNhd (fun z ↦ (g z).re) (closedBall (0 : ℂ) 1) :=
    fun z hz ↦ (hg_an z (hsub hz)).harmonicAt_re
  have hharm_im : HarmonicOnNhd (fun z ↦ (g z).im) (closedBall (0 : ℂ) 1) :=
    fun z hz ↦ (hg_an z (hsub hz)).harmonicAt_im
  have hsph : Metric.sphere (0 : ℂ) |1| ⊆ Metric.ball (0 : ℂ) ρ⁻¹ := by
    simpa only [abs_one] using sphere_subset_closedBall.trans hsub
  have hint_g : CircleIntegrable g 0 1 := (hg_diff.continuousOn.mono hsph).circleIntegrable'
  have hint_Kg : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ • g ζ) 0 1 :=
    hint_g.continuousOn_smul
      (by simpa only [abs_one] using poissonKernel_zero_continuousOn_sphere hw)
  have hre : (Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ • g ζ) 0 1).re = (g w).re := by
    have havg := hharm_re.circleAverage_poissonKernel_smul hw
    rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hint_Kg]
    refine Eq.trans ?_ havg
    congr 1; funext ζ; simp [Complex.real_smul]
  have him : (Real.circleAverage (fun ζ ↦ poissonKernel 0 w ζ • g ζ) 0 1).im = (g w).im := by
    have havg := hharm_im.circleAverage_poissonKernel_smul hw
    rw [← Complex.imCLM_apply, ← Complex.imCLM.circleAverage_comp_comm hint_Kg]
    refine Eq.trans ?_ havg
    congr 1; funext ζ; simp [Complex.real_smul]
  exact Complex.ext hre.symm him.symm

/-- **Poisson integral representation** for `Complex.MemDiskRadial`: every function in
$H^\infty_{\mathrm{r}}(\mathbb{D})$ is recovered on `Metric.ball (0 : ℂ) 1` as the Poisson
circle average of its boundary extension `Complex.closedDiskZeroExtend`. -/
theorem eq_circleAverage_poissonKernel_of_memDiskRadial {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    f ⟨w, ball_subset_closedBall hw⟩ =
      Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ζ) 0 1 := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_memDiskRadial hf
  have hK_cont := poissonKernel_zero_continuousOn_sphere hw
  obtain ⟨MK, hMK⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hK_cont
  have hlim_L : Tendsto (fun n : ℕ ↦ closedDiskZeroExtend f ((radialSeq n : ℂ) * w)) atTop
      (𝓝 (f ⟨w, ball_subset_closedBall hw⟩)) := by
    have hpath : Tendsto (fun n : ℕ ↦ (radialSeq n : ℂ) * w) atTop (𝓝 w) := by
      have h1 := tendsto_radialSeq.mono_right nhdsWithin_le_nhds
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const w
    rw [← closedDiskZeroExtend_of_mem f (ball_subset_closedBall hw)]
    exact (hf.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp
      hpath
  have hlim_R : Tendsto (fun n : ℕ ↦
      Real.circleAverage
        (fun ζ : ℂ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ((radialSeq n : ℂ) * ζ)) 0 1)
      atTop
      (𝓝 (Real.circleAverage
        (fun ζ : ℂ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ζ) 0 1)) := by
    simp_rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine tendsto_const_nhds.smul (tendsto_integral_of_dominated_convergence
      (fun _ ↦ max MK 0 * M) ?_ (integrable_const _) ?_ ?_)
    · intro n
      have hcirc : Continuous (fun θ : ℝ ↦ (radialSeq n : ℂ) * circleMap 0 1 θ) :=
        continuous_const.mul (continuous_circleMap 0 1)
      have hf_cont : Continuous (fun θ : ℝ ↦
          closedDiskZeroExtend f ((radialSeq n : ℂ) * circleMap 0 1 θ)) :=
        hf.differentiableOn.continuousOn.comp_continuous hcirc fun θ ↦
          ofReal_mul_mem_ball_closedUnitDisk (radialSeq_mem_Ico n)
            (circleMap_mem_closedBall 0 zero_le_one θ)
      exact ((continuous_poissonKernel_circleMap hw).smul hf_cont).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun θ ↦ ?_
      have hmem_s := circleMap_mem_sphere 0 zero_le_one θ
      have hmem_d : (radialSeq n : ℂ) * circleMap 0 1 θ ∈ closedUnitDisk :=
        ball_subset_closedBall (ofReal_mul_mem_ball_closedUnitDisk (radialSeq_mem_Ico n)
          (sphere_subset_closedBall hmem_s))
      rw [norm_smul, closedDiskZeroExtend_of_mem f hmem_d]
      exact mul_le_mul ((hMK _ hmem_s).trans (le_max_left _ _)) (hM _) (norm_nonneg _)
        (le_max_right _ _)
    · refine Eventually.of_forall fun θ ↦ ?_
      let ζ : Circle := ⟨circleMap 0 1 θ, circleMap_mem_sphere 0 zero_le_one θ⟩
      have heq : f (circleToClosedDisk ζ) = closedDiskZeroExtend f (circleMap 0 1 θ) :=
        (closedDiskZeroExtend_coe f (circleToClosedDisk ζ)).symm
      rw [← heq]
      exact tendsto_const_nhds.smul ((hf.tendsto_radial_zeroExtend ζ).comp tendsto_radialSeq)
  refine tendsto_nhds_unique hlim_L (hlim_R.congr fun n ↦ ?_)
  exact (circleAverage_poissonKernel_dilate hf (radialSeq_pos n) (radialSeq_lt_one n) hw).symm

/-- Boundary-sphere formulation of the Poisson integral representation for
`Complex.MemDiskRadial`, written in terms of the boundary trace on `Circle`. -/
theorem eq_circleAverage_poissonKernel_sphere_of_memDiskRadial {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    f ⟨w, ball_subset_closedBall hw⟩ =
      Real.circleAverage (fun ζ : ℂ ↦
        poissonKernel 0 w ζ • circleZeroExtend (fun u : Circle ↦ f (circleToClosedDisk u)) ζ)
        0 1 := by
  refine (eq_circleAverage_poissonKernel_of_memDiskRadial hf hw).trans ?_
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  rw [abs_one] at hζ; rw [closedDiskZeroExtend_eqOn_circleZeroExtend f hζ]

/-- Real-part Poisson integral representation via `TauCeti.planarPoissonIntegral`. -/
theorem re_eq_planarPoissonIntegral_of_memDiskRadial {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (f ⟨w, ball_subset_closedBall hw⟩).re =
      TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (closedDiskZeroExtend f ζ).re) 0 1 w := by
  have hint_Kf : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ζ) 0 1 :=
    (circleIntegrable_closedDiskZeroExtend_of_memDiskRadial hf).continuousOn_smul
      (by simpa only [abs_one] using poissonKernel_zero_continuousOn_sphere hw)
  rw [eq_circleAverage_poissonKernel_of_memDiskRadial hf hw, ← Complex.reCLM_apply,
    ← Complex.reCLM.circleAverage_comp_comm hint_Kf, TauCeti.planarPoissonIntegral_def]
  congr 1; funext ζ; simp [Complex.real_smul]

/-- Imaginary-part Poisson integral representation via `TauCeti.planarPoissonIntegral`. -/
theorem im_eq_planarPoissonIntegral_of_memDiskRadial {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (f ⟨w, ball_subset_closedBall hw⟩).im =
      TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ (closedDiskZeroExtend f ζ).im) 0 1 w := by
  have hint_Kf : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ζ) 0 1 :=
    (circleIntegrable_closedDiskZeroExtend_of_memDiskRadial hf).continuousOn_smul
      (by simpa only [abs_one] using poissonKernel_zero_continuousOn_sphere hw)
  rw [eq_circleAverage_poissonKernel_of_memDiskRadial hf hw, ← Complex.imCLM_apply,
    ← Complex.imCLM.circleAverage_comp_comm hint_Kf, TauCeti.planarPoissonIntegral_def]
  congr 1; funext ζ; simp [Complex.real_smul]

end PoissonAndMeasurability

section BoundaryMaximumAndSumOfSquares

private lemma poissonKernel_zero_nonneg_of_mem_ball {w ζ : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) : 0 ≤ poissonKernel 0 w ζ :=
  TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hζ]; exact (mem_ball_zero_iff.mp hw).le)

private lemma circleIntegrable_poissonKernel_mul_norm {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    CircleIntegrable (fun ζ : ℂ ↦ poissonKernel 0 w ζ * ‖closedDiskZeroExtend f ζ‖) 0 1 := by
  have hint_f : CircleIntegrable (fun ζ : ℂ ↦ ‖closedDiskZeroExtend f ζ‖) 0 1 :=
    (circleIntegrable_closedDiskZeroExtend_of_memDiskRadial hf).norm
  have hK : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |1|) := by
    simpa only [abs_one] using poissonKernel_zero_continuousOn_sphere hw
  convert hint_f.continuousOn_smul hK using 1

private lemma circleIntegrable_poissonKernel_mul_norm_sq {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    CircleIntegrable (fun ζ : ℂ ↦ poissonKernel 0 w ζ * ‖closedDiskZeroExtend f ζ‖ ^ 2) 0 1 := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_memDiskRadial hf
  obtain ⟨MK, hMK⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (poissonKernel_zero_continuousOn_sphere hw)
  refine circleIntegrable_of_measurable_bounded
    ((continuous_poissonKernel_circleMap hw).measurable.mul
      ((measurable_closedDiskZeroExtend_circleMap hf).norm.pow_const 2)) (C := max MK 0 * M ^ 2)
    fun θ ↦ ?_
  have hmem_s := circleMap_mem_sphere 0 zero_le_one θ
  have hK_nn : 0 ≤ poissonKernel 0 w (circleMap 0 1 θ) :=
    poissonKernel_zero_nonneg_of_mem_ball hw hmem_s
  have hK_bd : poissonKernel 0 w (circleMap 0 1 θ) ≤ max MK 0 := by
    simpa only [Real.norm_of_nonneg hK_nn] using (hMK _ hmem_s).trans (le_max_left MK 0)
  rw [Real.norm_of_nonneg (mul_nonneg hK_nn (sq_nonneg _)),
    closedDiskZeroExtend_of_mem _ (sphere_subset_closedBall hmem_s)]
  exact mul_le_mul hK_bd (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2) (sq_nonneg _)
    (le_max_right MK 0)

private lemma circleIntegrable_poissonKernel_mul_const {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (c : ℝ) : CircleIntegrable (fun ζ : ℂ ↦ poissonKernel 0 w ζ * c) 0 1 :=
  ((poissonKernel_zero_continuousOn_sphere hw).mul continuousOn_const).circleIntegrable zero_le_one

private lemma circleAverage_poissonKernel_mul_const {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (c : ℝ) : Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 w ζ * c) 0 1 = c := by
  have hsmul : (fun ζ : ℂ ↦ poissonKernel 0 w ζ * c) = c • poissonKernel 0 w := by
    funext ζ; simp [mul_comm]
  rw [hsmul, Real.circleAverage_smul, TauCeti.circleAverage_poissonKernel (by simpa using hw),
    smul_eq_mul, mul_one]

private lemma circleIntegrable_finsetSum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℝ}
    (hg : ∀ i ∈ s, CircleIntegrable (g i) 0 1) :
    CircleIntegrable (fun ζ : ℂ ↦ ∑ i ∈ s, g i ζ) 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun ζ : ℂ ↦ ∑ i ∈ (∅ : Finset ι), g i ζ) = fun _ ↦ 0 := by funext _; simp
    rw [heq]
    exact (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : ℝ)) _).circleIntegrable zero_le_one
  | @insert a t hat ih =>
    have ha := hg a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun ζ : ℂ ↦ ∑ i ∈ insert a t, g i ζ) = fun ζ ↦ g a ζ + ∑ i ∈ t, g i ζ := by
      funext ζ; rw [Finset.sum_insert hat]
    rw [heq]; exact ha.add ht

private lemma norm_le_circleAverage_poissonKernel_mul_norm {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖f ⟨w, ball_subset_closedBall hw⟩‖ ≤
      Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 w ζ * ‖closedDiskZeroExtend f ζ‖) 0 1 := by
  calc ‖f ⟨w, ball_subset_closedBall hw⟩‖
      = ‖Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 w ζ • closedDiskZeroExtend f ζ) 0 1‖ :=
        congrArg norm (eq_circleAverage_poissonKernel_of_memDiskRadial hf hw)
    _ ≤ Real.circleAverage
          (fun ζ : ℂ ↦ ‖poissonKernel 0 w ζ • closedDiskZeroExtend f ζ‖) 0 1 :=
        Real.norm_circleAverage_le_circleAverage_norm
    _ = Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 w ζ * ‖closedDiskZeroExtend f ζ‖) 0 1 := by
        refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
        rw [abs_one] at hζ
        rw [norm_smul, Real.norm_of_nonneg (poissonKernel_zero_nonneg_of_mem_ball hw hζ)]

/-- **Boundary maximum modulus principle** for $H^\infty_{\mathrm{r}}(\mathbb{D})$: if
`‖f (circleToClosedDisk ζ)‖ ≤ M` for every `ζ : Circle`, then `‖f z‖ ≤ M` for every
`z : Complex.closedUnitDisk`. -/
theorem norm_le_of_forall_circle_norm_le_diskRadial {f : closedUnitDisk → ℂ} (hf : MemDiskRadial f)
    {M : ℝ} (hcircle : ∀ ζ : Circle, ‖f (circleToClosedDisk ζ)‖ ≤ M) :
    ∀ z : closedUnitDisk, ‖f z‖ ≤ M := by
  intro z
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hz | hz
  · have hw : z.val ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
    have hmono :
        Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ‖closedDiskZeroExtend f ζ‖) 0 1 ≤
          Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * M) 0 1 := by
      refine Real.circleAverage_mono (circleIntegrable_poissonKernel_mul_norm hf hw)
        (circleIntegrable_poissonKernel_mul_const hw M) fun ζ hζ ↦ ?_
      rw [abs_one] at hζ
      refine mul_le_mul_of_nonneg_left ?_ (poissonKernel_zero_nonneg_of_mem_ball hw hζ)
      rw [closedDiskZeroExtend_eqOn_circleZeroExtend f hζ, circleZeroExtend_of_mem _ hζ]
      exact hcircle ⟨ζ, hζ⟩
    exact ((norm_le_circleAverage_poissonKernel_mul_norm hf hw).trans hmono).trans_eq
      (circleAverage_poissonKernel_mul_const hw M)
  · exact hcircle ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩

/-- **Boundary supremum norm identity** on `Complex.DiskRadialAlg`: the `lp ∞` norm on
`Complex.closedUnitDisk` equals the supremum over `Circle`. -/
theorem norm_diskRadialAlg_eq_ciSup_circle (f : DiskRadialAlg) :
    ‖f‖ = ⨆ ζ : Circle, ‖f.val (circleToClosedDisk ζ)‖ := by
  have hbdd : BddAbove (Set.range fun ζ : Circle ↦ ‖f.val (circleToClosedDisk ζ)‖) :=
    ⟨‖f‖, by rintro _ ⟨ζ, rfl⟩; exact norm_diskRadialAlg_apply_le f _⟩
  refine le_antisymm ?_ (ciSup_le fun ζ ↦ norm_diskRadialAlg_apply_le f _)
  have : Nonempty closedUnitDisk := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  refine lp.norm_le_of_forall_le' (⨆ ζ : Circle, ‖f.val (circleToClosedDisk ζ)‖) ?_
  exact norm_le_of_forall_circle_norm_le_diskRadial f.property fun ζ ↦ le_ciSup hbdd ζ

/-- Quadratic Poisson inequality: for `f` in $H^\infty_{\mathrm{r}}(\mathbb{D})$ and
`w ∈ Metric.ball (0 : ℂ) 1`, `‖f w‖ ^ 2` is bounded by the Poisson average of `‖f‖ ^ 2` on
`Circle`. -/
theorem norm_sq_le_circleAverage_poissonKernel_of_memDiskRadial {f : closedUnitDisk → ℂ}
    (hf : MemDiskRadial f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖f ⟨w, ball_subset_closedBall hw⟩‖ ^ 2 ≤
      Real.circleAverage
        (fun ζ : ℂ ↦ poissonKernel 0 w ζ * ‖closedDiskZeroExtend f ζ‖ ^ 2) 0 1 := by
  let t : ℝ := ‖f ⟨w, ball_subset_closedBall hw⟩‖
  let K : ℂ → ℝ := poissonKernel 0 w
  let g : ℂ → ℂ := closedDiskZeroExtend f
  have ht_nn : 0 ≤ t := norm_nonneg _
  have ht_le : t ≤ Real.circleAverage (fun ζ : ℂ ↦ K ζ * ‖g ζ‖) 0 1 :=
    norm_le_circleAverage_poissonKernel_mul_norm hf hw
  have hint_sq := circleIntegrable_poissonKernel_mul_norm_sq hf hw
  have hint_norm := circleIntegrable_poissonKernel_mul_norm hf hw
  have hint_const := circleIntegrable_poissonKernel_mul_const hw (t ^ 2)
  have hint_2t : CircleIntegrable (fun ζ : ℂ ↦ (2 * t) * (K ζ * ‖g ζ‖)) 0 1 :=
    IntervalIntegrable.const_mul hint_norm (2 * t)
  have hnonneg :
      0 ≤ Real.circleAverage
        (fun ζ : ℂ ↦ K ζ * ‖g ζ‖ ^ 2 - (2 * t) * (K ζ * ‖g ζ‖) + K ζ * t ^ 2) 0 1 := by
    refine Real.circleAverage_nonneg_of_nonneg fun ζ hζ ↦ ?_
    rw [abs_one] at hζ
    have hK_nn : 0 ≤ K ζ := poissonKernel_zero_nonneg_of_mem_ball hw hζ
    have hsq : K ζ * ‖g ζ‖ ^ 2 - (2 * t) * (K ζ * ‖g ζ‖) + K ζ * t ^ 2 =
        K ζ * (‖g ζ‖ - t) ^ 2 := by ring
    rw [hsq]; exact mul_nonneg hK_nn (sq_nonneg _)
  have hsm :
      Real.circleAverage (fun ζ : ℂ ↦ (2 * t) * (K ζ * ‖g ζ‖)) 0 1 =
        (2 * t) * Real.circleAverage (fun ζ : ℂ ↦ K ζ * ‖g ζ‖) 0 1 :=
    Real.circleAverage_fun_smul (a := 2 * t) (f := fun ζ ↦ K ζ * ‖g ζ‖)
  have hlin :
      Real.circleAverage
        (fun ζ : ℂ ↦ K ζ * ‖g ζ‖ ^ 2 - (2 * t) * (K ζ * ‖g ζ‖) + K ζ * t ^ 2) 0 1 =
      Real.circleAverage (fun ζ : ℂ ↦ K ζ * ‖g ζ‖ ^ 2) 0 1 -
        (2 * t) * Real.circleAverage (fun ζ : ℂ ↦ K ζ * ‖g ζ‖) 0 1 + t ^ 2 := by
    rw [Real.circleAverage_fun_add (f₁ := fun ζ ↦ K ζ * ‖g ζ‖ ^ 2 - (2 * t) * (K ζ * ‖g ζ‖))
        (f₂ := fun ζ ↦ K ζ * t ^ 2) (hint_sq.sub hint_2t) hint_const,
      Real.circleAverage_fun_sub (f₁ := fun ζ ↦ K ζ * ‖g ζ‖ ^ 2)
        (f₂ := fun ζ ↦ (2 * t) * (K ζ * ‖g ζ‖)) hint_sq hint_2t,
      hsm, circleAverage_poissonKernel_mul_const hw (t ^ 2)]
  rw [hlin] at hnonneg
  nlinarith

/-- Finite sum-of-squares boundary inequality for families in `Complex.MemDiskRadial`. -/
theorem sum_norm_sq_le_of_forall_circle_diskRadial {ι : Type*} {f : ι → closedUnitDisk → ℂ}
    (hf : ∀ i : ι, MemDiskRadial (f i)) (s : Finset ι) {C : ℝ}
    (hcircle : ∀ ζ : Circle, ∑ i ∈ s, ‖f i (circleToClosedDisk ζ)‖ ^ 2 ≤ C) :
    ∀ z : closedUnitDisk, ∑ i ∈ s, ‖f i z‖ ^ 2 ≤ C := by
  intro z
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hz | hz
  · have hw : z.val ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
    have hsum_le : ∑ i ∈ s, ‖f i z‖ ^ 2 ≤
        ∑ i ∈ s, Real.circleAverage
          (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ‖closedDiskZeroExtend (f i) ζ‖ ^ 2) 0 1 :=
      Finset.sum_le_sum fun i _ ↦ norm_sq_le_circleAverage_poissonKernel_of_memDiskRadial (hf i) hw
    have havg_sum :
        (∑ i ∈ s, Real.circleAverage
          (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ‖closedDiskZeroExtend (f i) ζ‖ ^ 2) 0 1) =
        Real.circleAverage
          (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ∑ i ∈ s, ‖closedDiskZeroExtend (f i) ζ‖ ^ 2)
          0 1 := by
      rw [← Real.circleAverage_fun_sum fun i _ ↦
        circleIntegrable_poissonKernel_mul_norm_sq (hf i) hw]
      congr 1; funext ζ; rw [Finset.mul_sum]
    have hint_sum : CircleIntegrable
        (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ∑ i ∈ s, ‖closedDiskZeroExtend
            (f i) ζ‖ ^ 2) 0 1 := by
      have heq :
          (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ∑ i ∈ s, ‖closedDiskZeroExtend (f i) ζ‖ ^ 2) =
          fun ζ : ℂ ↦ ∑ i ∈ s, poissonKernel 0 z.val ζ * ‖closedDiskZeroExtend (f i) ζ‖ ^ 2 := by
        funext ζ; rw [Finset.mul_sum]
      rw [heq]
      exact circleIntegrable_finsetSum s fun i _ ↦
        circleIntegrable_poissonKernel_mul_norm_sq (hf i) hw
    have hmono :
        Real.circleAverage
          (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * ∑ i ∈ s, ‖closedDiskZeroExtend (f i) ζ‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun ζ : ℂ ↦ poissonKernel 0 z.val ζ * C) 0 1 := by
      refine Real.circleAverage_mono hint_sum (circleIntegrable_poissonKernel_mul_const hw C)
        fun ζ hζ ↦ ?_
      rw [abs_one] at hζ
      refine mul_le_mul_of_nonneg_left ?_ (poissonKernel_zero_nonneg_of_mem_ball hw hζ)
      have htr : ∑ i ∈ s, ‖closedDiskZeroExtend (f i) ζ‖ ^ 2 =
          ∑ i ∈ s, ‖f i (circleToClosedDisk ⟨ζ, hζ⟩)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [closedDiskZeroExtend_eqOn_circleZeroExtend (f i) hζ, circleZeroExtend_of_mem _ hζ]
      rw [htr]; exact hcircle ⟨ζ, hζ⟩
    exact ((hsum_le.trans_eq havg_sum).trans hmono).trans_eq
      (circleAverage_poissonKernel_mul_const hw C)
  · exact hcircle ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩

/-- **Infinite sum-of-squares Poisson inequality**: if a sequence of functions in
`Complex.MemDiskRadial` has `∑' n, ‖f n ζ‖ ^ 2 ≤ M ^ 2` at every `ζ : Circle`, then
`∑' n, ‖f n z‖ ^ 2 ≤ M ^ 2` at every `z : Complex.closedUnitDisk`. -/
theorem tsum_norm_sq_le_of_forall_circle_diskRadial {f : ℕ → closedUnitDisk → ℂ}
    (hf : ∀ n : ℕ, MemDiskRadial (f n)) {M : ℝ}
    (hcircle : ∀ ζ : Circle,
      Summable (fun n : ℕ ↦ ‖f n (circleToClosedDisk ζ)‖ ^ 2) ∧
        ∑' n : ℕ, ‖f n (circleToClosedDisk ζ)‖ ^ 2 ≤ M ^ 2) :
    ∀ z : closedUnitDisk,
      Summable (fun n : ℕ ↦ ‖f n z‖ ^ 2) ∧ ∑' n : ℕ, ‖f n z‖ ^ 2 ≤ M ^ 2 := by
  intro z
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, ‖f n z‖ ^ 2 ≤ M ^ 2 := fun s ↦
    sum_norm_sq_le_of_forall_circle_diskRadial hf s (fun ζ ↦
      ((hcircle ζ).1.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans (hcircle ζ).2) z
  have hmem : Memℓp (fun n : ℕ ↦ ‖f n z‖ ^ 2) 1 := by
    refine memℓp_gen' (C := M ^ 2) fun s ↦ ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _)] using hfin s
  have hsum : Summable (fun n : ℕ ↦ ‖f n z‖ ^ 2) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _)] using
      hmem.summable (by norm_num)
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end BoundaryMaximumAndSumOfSquares

section BoundaryEmbeddingsAndClosedness

/-- Canonical isometric $\mathbb{C}$-algebra restriction from `Complex.DiskRadialAlg` into
`lp (fun _ : Circle ↦ ℂ) ∞`. -/
noncomputable def diskRadialToCircleLp :
    DiskRadialAlg →ₐ[ℂ] lp (fun _ : Circle ↦ ℂ) ∞ where
  toFun f :=
    ⟨fun ζ : Circle ↦ f.val (circleToClosedDisk ζ), memℓp_infty_iff.mpr
      ⟨‖f‖, by rintro _ ⟨ζ, rfl⟩; exact norm_diskRadialAlg_apply_le f _⟩⟩
  map_one' := by apply lp.ext; funext ζ; rfl
  map_mul' _ _ := by apply lp.ext; funext ζ; rfl
  map_zero' := by apply lp.ext; funext ζ; rfl
  map_add' _ _ := by apply lp.ext; funext ζ; rfl
  commutes' c := by apply lp.ext; funext ζ; simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional formula for `Complex.diskRadialToCircleLp`. -/
lemma diskRadialToCircleLp_def (f : DiskRadialAlg) (ζ : Circle) :
    diskRadialToCircleLp f ζ = f.val (circleToClosedDisk ζ) := by rfl

@[simp, grind =]
lemma coe_diskRadialToCircleLp_apply (f : DiskRadialAlg) (ζ : Circle) :
    diskRadialToCircleLp f ζ = f.val (circleToClosedDisk ζ) := by rfl

/-- `Complex.diskRadialToCircleLp` preserves the `lp ∞` norm. -/
theorem norm_diskRadialToCircleLp (f : DiskRadialAlg) : ‖diskRadialToCircleLp f‖ = ‖f‖ := by
  rw [lp.norm_eq_ciSup, norm_diskRadialAlg_eq_ciSup_circle]; rfl

/-- `Complex.diskRadialToCircleLp` is an isometry. -/
theorem isometry_diskRadialToCircleLp : Isometry diskRadialToCircleLp :=
  AddMonoidHomClass.isometry_of_norm diskRadialToCircleLp.toAddMonoidHom norm_diskRadialToCircleLp

/-- `Complex.diskRadialToCircleLp` is injective. -/
theorem diskRadialToCircleLp_injective : Function.Injective diskRadialToCircleLp :=
  isometry_diskRadialToCircleLp.injective

/-- The boundary trace image of `Complex.DiskRadialAlg` is norm-closed in
`lp (fun _ : Circle ↦ ℂ) ∞`. -/
theorem isClosed_range_diskRadialToCircleLp : IsClosed (Set.range diskRadialToCircleLp) :=
  isometry_diskRadialToCircleLp.isClosedEmbedding.isClosed_range

/-- Uniform convergence of boundary traces on `Circle` of a sequence in `Complex.DiskRadialAlg`
yields a norm-convergent limit in `Complex.DiskRadialAlg` with the prescribed boundary trace. -/
theorem isClosed_memDiskRadial_circle {F : ℕ → DiskRadialAlg} {g : Circle → ℂ}
    (hlim : TendstoUniformly (fun n ζ ↦ (F n).val (circleToClosedDisk ζ)) g atTop) :
    ∃ f : DiskRadialAlg, Tendsto F atTop (𝓝 f) ∧
      ∀ ζ : Circle, f.val (circleToClosedDisk ζ) = g ζ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hlim 1 one_pos)
  have hg_mem : Memℓp g ∞ := by
    refine memℓp_infty_iff.mpr ⟨‖F N‖ + 1, ?_⟩
    rintro _ ⟨ζ, rfl⟩
    have hd : dist (g ζ) ((F N).val (circleToClosedDisk ζ)) < 1 := hN N le_rfl ζ
    rw [dist_eq_norm] at hd
    calc ‖g ζ‖
        = ‖(g ζ - (F N).val (circleToClosedDisk ζ)) + (F N).val (circleToClosedDisk ζ)‖ := by
            ring_nf
      _ ≤ ‖g ζ - (F N).val (circleToClosedDisk ζ)‖ + ‖(F N).val (circleToClosedDisk ζ)‖ :=
          norm_add_le _ _
      _ ≤ 1 + ‖F N‖ := add_le_add hd.le (norm_diskRadialAlg_apply_le (F N) _)
      _ = ‖F N‖ + 1 := add_comm _ _
  let g_lp : lp (fun _ : Circle ↦ ℂ) ∞ := ⟨g, hg_mem⟩
  have htend_lp : Tendsto (fun n : ℕ ↦ diskRadialToCircleLp (F n)) atTop (𝓝 g_lp) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    refine (lp.norm_le_of_forall_le (half_pos hε).le fun ζ ↦ ?_).trans_lt (half_lt_self hε)
    have hd := (hn ζ).le; rwa [dist_comm, dist_eq_norm] at hd
  obtain ⟨f, hf⟩ := isClosed_range_diskRadialToCircleLp.mem_of_tendsto htend_lp
    (Eventually.of_forall fun n ↦ ⟨F n, rfl⟩)
  refine ⟨f, ?_, fun ζ ↦ congrArg (fun u : lp (fun _ : Circle ↦ ℂ) ∞ ↦ u ζ) hf⟩
  rw [isometry_diskRadialToCircleLp.isEmbedding.tendsto_nhds_iff]
  simpa only [Function.comp_def, hf] using htend_lp

/-- Canonical isometric $\mathbb{C}$-algebra restriction
`Complex.DiskAlgebra →ₐ[ℂ] C(Circle, ℂ)`. -/
noncomputable def diskAlgebraToCircle : DiskAlgebra →ₐ[ℂ] C(Circle, ℂ) where
  toFun f := ⟨fun ζ : Circle ↦ f.val (circleToClosedDisk ζ),
    f.val.continuous.comp continuous_circleToClosedDisk⟩
  map_one' := by ext ζ; rfl
  map_mul' _ _ := by ext ζ; rfl
  map_zero' := by ext ζ; rfl
  map_add' _ _ := by ext ζ; rfl
  commutes' c := by
    ext ζ
    change (algebraMap ℂ C(closedBall (0 : ℂ) 1, ℂ) c)
        ⟨ζ.val, mem_closedBall_zero_iff.mpr ζ.norm_coe.le⟩ =
      (algebraMap ℂ C(Circle, ℂ) c) ζ
    simp

/-- Definitional formula for `Complex.diskAlgebraToCircle`. -/
lemma diskAlgebraToCircle_def (f : DiskAlgebra) (ζ : Circle) :
    diskAlgebraToCircle f ζ = f.val (circleToClosedDisk ζ) := by rfl

@[simp, grind =]
lemma coe_diskAlgebraToCircle_apply (f : DiskAlgebra) (ζ : Circle) :
    diskAlgebraToCircle f ζ = f.val (circleToClosedDisk ζ) := by rfl

/-- `Complex.diskAlgebraToCircle` preserves the supremum norm. -/
theorem norm_diskAlgebraToCircle (f : DiskAlgebra) : ‖diskAlgebraToCircle f‖ = ‖f‖ := by
  refine le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun ζ ↦
      norm_diskAlgebra_apply_le f (circleToClosedDisk ζ)) ?_
  refine norm_le_of_forall_sphere_norm_le_diskAlgebra (norm_nonneg (diskAlgebraToCircle f))
    fun z hz ↦ ?_
  let ζ : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
  have hcoe : (diskAlgebraToCircle f) ζ = f.val z := rfl
  rw [← hcoe]; exact ContinuousMap.norm_coe_le_norm (diskAlgebraToCircle f) ζ

/-- `Complex.diskAlgebraToCircle` is an isometry. -/
theorem isometry_diskAlgebraToCircle : Isometry diskAlgebraToCircle :=
  AddMonoidHomClass.isometry_of_norm diskAlgebraToCircle.toAddMonoidHom norm_diskAlgebraToCircle

/-- `Complex.diskAlgebraToCircle` is injective. -/
theorem diskAlgebraToCircle_injective : Function.Injective diskAlgebraToCircle :=
  isometry_diskAlgebraToCircle.injective

/-- Compatibility between `Complex.diskRadialToCircleLp` and `Complex.diskAlgebraToCircle`. -/
lemma diskRadialToCircleLp_diskAlgebraToDiskRadial (f : DiskAlgebra) :
    ⇑(diskRadialToCircleLp (diskAlgebraToDiskRadial f)) = ⇑(diskAlgebraToCircle f) := by rfl

/-- The image of `Complex.DiskAlgebra` inside `C(Circle, ℂ)` is norm-closed. -/
theorem isClosed_range_diskAlgebraToCircle : IsClosed (Set.range diskAlgebraToCircle) :=
  isometry_diskAlgebraToCircle.isClosedEmbedding.isClosed_range

/-- Uniform boundary traces of `Complex.DiskAlgebra` form a closed subspace of `C(Circle, ℂ)`. -/
theorem isClosed_range_restrict_diskAlgebra :
    IsClosed {g : C(Circle, ℂ) |
      ∃ f : DiskAlgebra, ∀ ζ : Circle, f.val (circleToClosedDisk ζ) = g ζ} := by
  have heq :
      {g : C(Circle, ℂ) | ∃ f : DiskAlgebra, ∀ ζ : Circle, f.val (circleToClosedDisk ζ) = g ζ} =
        Set.range diskAlgebraToCircle := by
    ext g; simp [Set.mem_range, ContinuousMap.ext_iff, coe_diskAlgebraToCircle_apply]
  rw [heq]; exact isClosed_range_diskAlgebraToCircle

end BoundaryEmbeddingsAndClosedness

section Witnesses

/-- The coordinate generator $z \mapsto z$ in `Complex.DiskRadialAlg`. -/
noncomputable def diskRadialCoord : DiskRadialAlg :=
  diskAlgebraToDiskRadial diskCoord

@[simp, grind =]
lemma coe_diskRadialCoord_apply (z : closedUnitDisk) : diskRadialCoord.val z = z.val := by rfl

/-- `Complex.diskRadialCoord` has supremum norm `1`. -/
theorem norm_diskRadialCoord : ‖diskRadialCoord‖ = 1 := by
  rw [diskRadialCoord, norm_diskAlgebraToDiskRadial, norm_diskCoord]

lemma diskAlgebraToDiskRadial_diskCoord :
    diskAlgebraToDiskRadial diskCoord = diskRadialCoord := by rfl

/-- Negative witness: $z \mapsto \bar{z}$ is bounded and has radial limits on `Circle`, yet fails
`Complex.MemDiskRadial` because it is not complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem not_memDiskRadial_conj :
    ¬ MemDiskRadial (fun z : closedUnitDisk ↦ star z.val) := by
  intro hf
  have hdiff : DifferentiableAt ℂ (closedDiskZeroExtend (fun z : closedUnitDisk ↦ star z.val)) 0 :=
    hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hev : closedDiskZeroExtend (fun z : closedUnitDisk ↦ star z.val) =ᶠ[𝓝 0] star := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
  have hstar : DifferentiableAt ℂ (star : ℂ → ℂ) 0 := hdiff.congr_of_eventuallyEq hev.symm
  have hsl : Tendsto (fun z : ℂ ↦ (z - 0)⁻¹ • (star z - star 0)) (𝓝[≠] 0)
      (𝓝 (deriv (star : ℂ → ℂ) 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hstar.hasDerivAt
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hne : ∀ n : ℕ, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (hpos n).ne')
  have hu : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0, Eventually.of_forall hne⟩
  have hv : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I,
      Eventually.of_forall fun n ↦ mul_ne_zero (hne n) Complex.I_ne_zero⟩
  have h1 : deriv (star : ℂ → ℂ) 0 = 1 := by
    refine tendsto_nhds_unique ((hsl.comp hu).congr fun n ↦ ?_) tendsto_const_nhds
    change (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) - 0)⁻¹ *
      (star (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) - star (0 : ℂ)) = 1
    rw [sub_zero, star_zero, sub_zero, Complex.star_def, Complex.conj_ofReal,
      inv_mul_cancel₀ (hne n)]
  have h2 : deriv (star : ℂ → ℂ) 0 = -1 := by
    refine tendsto_nhds_unique ((hsl.comp hv).congr fun n ↦ ?_) tendsto_const_nhds
    change ((((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) - 0)⁻¹ *
      (star (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) - star (0 : ℂ)) = -1
    rw [sub_zero, star_zero, sub_zero, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    have hneR := hne n
    field_simp [hneR]
  have hcontra : (1 : ℂ) = -1 := h1.symm.trans h2
  norm_num at hcontra

/-- Negative witness: the indicator of `Metric.ball (0 : ℂ) 1` on `Complex.closedUnitDisk` is
bounded and holomorphic on `Metric.ball (0 : ℂ) 1`, yet fails the radial-limit requirement of
`Complex.MemDiskRadial`. -/
theorem not_memDiskRadial_ballIndicator :
    ¬ MemDiskRadial (fun z : closedUnitDisk ↦
      by classical exact if z.val ∈ Metric.ball (0 : ℂ) 1 then (1 : ℂ) else 0) := by
  classical
  intro hf
  have hlim := hf.tendsto_radial (1 : Circle)
  have hconst : (fun r : ℝ ↦
      if (radialClosedDiskPoint r (1 : Circle) : ℂ) ∈ Metric.ball (0 : ℂ) 1 then (1 : ℂ) else 0) =ᶠ[
      𝓝[<] (1 : ℝ)] fun _ ↦ 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hcoe : (radialClosedDiskPoint r (1 : Circle) : ℂ) = (r : ℂ) := by
      rw [radialClosedDiskPoint_of_mem_Icc ⟨hr.1.le, hr.2.le⟩, Circle.coe_one, mul_one]
    have hmem : (radialClosedDiskPoint r (1 : Circle) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [hcoe, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    exact ite_eq_left hmem
  have hnot : (circleToClosedDisk (1 : Circle) : ℂ) ∉ Metric.ball (0 : ℂ) 1 := by simp
  rw [ite_eq_right hnot] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hlim)

/-- Negative witness: $z \mapsto (1 - z)^{-1}$ extended by $0$ on the circle fails the boundedness
condition of `Complex.MemDiskRadial`. -/
theorem not_memDiskRadial_invOneSub :
    ¬ MemDiskRadial (fun z : closedUnitDisk ↦
      by classical exact if z.val ∈ Metric.ball (0 : ℂ) 1 then (1 - z.val)⁻¹ else 0) := by
  classical
  intro hf
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_memDiskRadial hf
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
  have hr_mem : (radialSeq n : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (radialSeq_pos n).le]
    exact radialSeq_lt_one n
  have hbd := hM ⟨(radialSeq n : ℂ), ball_subset_closedBall hr_mem⟩
  simp only [hr_mem, ↓reduceIte, norm_inv] at hbd
  have hsub : (1 : ℂ) - (radialSeq n : ℂ) = (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) := by
    dsimp [radialSeq]; push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_inv] at hbd
  linarith [le_max_left M 0]

/-- The singular inner function $\exp\bigl(-(1 + z)/(1 - z)\bigr)$ extended by $0$ at $z = 1$,
separating $H^\infty_{\mathrm{r}}(\mathbb{D})$ from $A(\mathbb{D})$. -/
noncomputable def cayleyExpSingular (z : closedUnitDisk) : ℂ :=
  by classical exact if z.val = 1 then 0 else Complex.exp (-((1 + z.val) / (1 - z.val)))

@[simp]
private lemma cayleyExpSingular_one : cayleyExpSingular (circleToClosedDisk 1) = 0 := by
  classical simp [cayleyExpSingular]

private lemma cayleyExpSingular_of_ne {z : closedUnitDisk} (hz : z.val ≠ 1) :
    cayleyExpSingular z = Complex.exp (-((1 + z.val) / (1 - z.val))) := by
  classical simp [cayleyExpSingular, hz]

private lemma cayley_re_nonneg_of_mem_closedBall {z : ℂ} (hz : z ∈ closedUnitDisk) (hz1 : z ≠ 1) :
    0 ≤ ((1 + z) / (1 - z)).re := by
  have hden : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)
  rw [Complex.div_re, ← add_div]
  have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  rw [hnum]
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  exact div_nonneg (by nlinarith [norm_nonneg z]) hden.le

private lemma cayley_re_eq_zero_of_circle (ζ : Circle) :
    ((1 + (ζ : ℂ)) / (1 - (ζ : ℂ))).re = 0 := by
  rw [Complex.div_re, ← add_div]
  have hnum : (1 + (ζ : ℂ)).re * (1 - (ζ : ℂ)).re + (1 + (ζ : ℂ)).im * (1 - (ζ : ℂ)).im = 0 := by
    have hnsq := Circle.normSq_coe ζ
    rw [Complex.normSq_apply] at hnsq
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]; linarith
  rw [hnum, zero_div]

private lemma norm_cayleyExpSingular_le_one (z : closedUnitDisk) :
    ‖cayleyExpSingular z‖ ≤ 1 := by
  by_cases hz1 : z.val = 1
  · classical simp [cayleyExpSingular, hz1]
  · rw [cayleyExpSingular_of_ne hz1, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (cayley_re_nonneg_of_mem_closedBall z.property hz1)

/-- `Complex.cayleyExpSingular` belongs to `Complex.MemDiskRadial`. -/
theorem memDiskRadial_cayleyExpSingular : MemDiskRadial cayleyExpSingular := by
  refine ⟨⟨1, by rintro _ ⟨z, rfl⟩; exact norm_cayleyExpSingular_le_one z⟩, ?_, fun ζ ↦ ?_⟩
  · have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-((1 + z) / (1 - z))))
        (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.cexp (DifferentiableOn.neg ?_)
      refine DifferentiableOn.div ((differentiableOn_const 1).add differentiableOn_id)
        ((differentiableOn_const 1).sub differentiableOn_id) fun z hz h0 ↦ ?_
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [← sub_eq_zero.mp h0, norm_one] at hz1; exact lt_irrefl 1 hz1
    refine hdiff.congr fun z hz ↦ ?_
    have hz1 : z ≠ 1 := fun h ↦ by
      have hz' := mem_ball_zero_iff.mp hz; rw [h, norm_one] at hz'; exact lt_irrefl 1 hz'
    rw [closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz), cayleyExpSingular_of_ne hz1]
  · by_cases hζ1 : ζ = 1
    · subst hζ1; rw [cayleyExpSingular_one]
      have hexp : Tendsto (fun r : ℝ ↦ Complex.exp (-(((1 + r) / (1 - r) : ℝ) : ℂ)))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
          have h1 : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝 (1 : ℝ)) (𝓝 (1 + 1)) :=
            continuousAt_const.add continuousAt_id
          rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr
            ⟨?_, eventually_nhdsWithin_of_forall fun r (hr : r < 1) ↦ sub_pos.mpr hr⟩
          have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
            continuousAt_const.sub continuousAt_id
          rw [sub_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
        have hlim_real : Tendsto (fun r : ℝ ↦ -((1 + r) / (1 - r))) (𝓝[<] (1 : ℝ)) atBot :=
          tendsto_neg_atTop_atBot.comp
            (hnum.pos_mul_atTop zero_lt_two (tendsto_inv_nhdsGT_zero.comp hden))
        have hnorm : Tendsto (fun r : ℝ ↦ ‖Complex.exp (-(((1 + r) / (1 - r) : ℝ) : ℂ))‖)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hre : ∀ r : ℝ, ‖Complex.exp (-(((1 + r) / (1 - r) : ℝ) : ℂ))‖ =
              Real.exp (-((1 + r) / (1 - r))) := fun r ↦ by
            rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
          simp_rw [hre]; exact Real.tendsto_exp_atBot.comp hlim_real
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      refine hexp.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hcoe : (radialClosedDiskPoint r (1 : Circle) : ℂ) = (r : ℂ) := by
        rw [radialClosedDiskPoint_of_mem_Icc ⟨hr.1.le, hr.2.le⟩, Circle.coe_one, mul_one]
      have hr1 : (radialClosedDiskPoint r (1 : Circle) : ℂ) ≠ 1 := by
        rw [hcoe]; exact fun h ↦ hr.2.ne (Complex.ofReal_injective h)
      rw [cayleyExpSingular_of_ne hr1, hcoe]; push_cast; rfl
    · have hζ_ne : (ζ : ℂ) ≠ 1 := fun h ↦ hζ1 (Circle.ext h)
      have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (-((1 + z) / (1 - z)))) (ζ : ℂ) :=
        (ContinuousAt.div (continuousAt_const.add continuousAt_id)
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hζ_ne.symm)).neg.cexp
      have hpath : Tendsto (fun r : ℝ ↦ (radialClosedDiskPoint r ζ : ℂ)) (𝓝[<] (1 : ℝ))
          (𝓝 (ζ : ℂ)) := by
        have ht := (continuous_subtypeVal.comp (continuous_radialClosedDiskPoint ζ)).tendsto 1
        rw [Function.comp_apply, radialClosedDiskPoint_one, coe_circleToClosedDisk] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      rw [cayleyExpSingular_of_ne hζ_ne]
      refine (hcont.tendsto.comp hpath).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hr_ne : (radialClosedDiskPoint r ζ : ℂ) ≠ 1 := by
        intro heq; have hn := congrArg (‖·‖) heq
        rw [radialClosedDiskPoint_of_mem_Icc ⟨hr.1.le, hr.2.le⟩, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one, norm_one] at hn
        linarith [hr.2]
      exact (cayleyExpSingular_of_ne hr_ne).symm

/-- `Complex.cayleyExpSingular` has supremum norm `1` in `Complex.DiskRadialAlg`. -/
theorem norm_toDiskRadialAlg_cayleyExpSingular :
    ‖toDiskRadialAlg memDiskRadial_cayleyExpSingular‖ = 1 := by
  refine le_antisymm
    (lp.norm_le_of_forall_le zero_le_one fun z ↦ norm_cayleyExpSingular_le_one z) ?_
  have hne : ((-1 : Circle) : ℂ) ≠ 1 := by norm_num
  have hn :
      ‖(toDiskRadialAlg memDiskRadial_cayleyExpSingular).val (circleToClosedDisk (-1))‖ = 1 := by
    rw [coe_toDiskRadialAlg_apply, cayleyExpSingular_of_ne hne, Complex.norm_exp, Complex.neg_re,
      coe_circleToClosedDisk, cayley_re_eq_zero_of_circle (-1), neg_zero, Real.exp_zero]
  rw [← hn]; exact norm_diskRadialAlg_apply_le _ _

/-- Separation witness: `Complex.cayleyExpSingular` lies in `Complex.DiskRadialAlg` but not in the
range of `Complex.diskAlgebraToDiskRadial`, proving
$A(\mathbb{D}) \subsetneq H^\infty_{\mathrm{r}}(\mathbb{D})$. -/
theorem not_mem_range_diskAlgebraToDiskRadial_cayleyExpSingular :
    toDiskRadialAlg memDiskRadial_cayleyExpSingular ∉ Set.range diskAlgebraToDiskRadial := by
  rintro ⟨f, hf⟩
  have hcont : Continuous (fun ζ : Circle ↦ cayleyExpSingular (circleToClosedDisk ζ)) := by
    have heq : (fun ζ : Circle ↦ cayleyExpSingular (circleToClosedDisk ζ)) =
        fun ζ : Circle ↦ f.val (circleToClosedDisk ζ) := by
      funext ζ; exact (congrArg (fun g : DiskRadialAlg ↦ g.val (circleToClosedDisk ζ)) hf).symm
    rw [heq]; exact f.val.continuous.comp continuous_circleToClosedDisk
  have hseq_lim : Tendsto (fun n : ℕ ↦ Circle.exp (1 / ((n : ℝ) + 2))) atTop (𝓝 (1 : Circle)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [Circle.exp_zero, Function.comp_def] using (Circle.exp.continuous.tendsto 0).comp h0
  have hval_lim : Tendsto
      (fun n : ℕ ↦ ‖cayleyExpSingular (circleToClosedDisk (Circle.exp (1 / ((n : ℝ) + 2))))‖)
      atTop (𝓝 ‖cayleyExpSingular (circleToClosedDisk 1)‖) :=
    (hcont.norm.tendsto 1).comp hseq_lim
  have h0 : ‖cayleyExpSingular (circleToClosedDisk 1)‖ = 0 := by simp
  have h1 : ∀ n : ℕ,
      ‖cayleyExpSingular (circleToClosedDisk (Circle.exp (1 / ((n : ℝ) + 2))))‖ = 1 := by
    intro n
    have hne : (Circle.exp (1 / ((n : ℝ) + 2)) : ℂ) ≠ 1 := by
      intro heq; have harg := congrArg Complex.arg heq
      have hlo : -Real.pi < 1 / ((n : ℝ) + 2) := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith [Real.pi_pos]
      have hhi : 1 / ((n : ℝ) + 2) ≤ -Real.pi + 2 * Real.pi := by
        have hhalf : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [Real.two_le_pi]
      rw [Circle.coe_exp, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hlo, hhi⟩, Complex.arg_one] at harg
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)).ne' harg
    rw [cayleyExpSingular_of_ne hne, Complex.norm_exp, Complex.neg_re, coe_circleToClosedDisk,
      cayley_re_eq_zero_of_circle _, neg_zero, Real.exp_zero]
  simp only [h0, h1] at hval_lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hval_lim)

/-- Positive witness for `Complex.MemDiskRadial` on scaled monomials
$z \mapsto 2^{-(n+1)} z^n$. -/
theorem memDiskRadial_halfPowMulPow (n : ℕ) :
    MemDiskRadial (fun z : closedUnitDisk ↦ ((1 / 2 : ℂ) ^ (n + 1)) * z.val ^ n) := by
  refine memDiskRadial_of_continuous (continuous_const.mul (continuous_subtypeVal.pow n)) ?_
  exact ((differentiableOn_const _).mul (differentiableOn_id.pow n)).congr fun z hz ↦
    closedDiskZeroExtend_of_mem _ (ball_subset_closedBall hz)

/-- Non-vacuous infinite $\ell^2$ witness for
`Complex.tsum_norm_sq_le_of_forall_circle_diskRadial`. -/
theorem tsum_norm_sq_halfPowMulPow_le (z : closedUnitDisk) :
    Summable (fun n : ℕ ↦ ‖((1 / 2 : ℂ) ^ (n + 1)) * z.val ^ n‖ ^ 2) ∧
      ∑' n : ℕ, ‖((1 / 2 : ℂ) ^ (n + 1)) * z.val ^ n‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
  refine tsum_norm_sq_le_of_forall_circle_diskRadial memDiskRadial_halfPowMulPow (M := 1)
    (fun ζ ↦ ?_) z
  have hterm : ∀ n : ℕ, ‖((1 / 2 : ℂ) ^ (n + 1)) * (circleToClosedDisk ζ : ℂ) ^ n‖ ^ 2 =
      (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := fun n ↦ by
    rw [coe_circleToClosedDisk, norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, mul_one]
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hnorm_half]
    calc (((1 / 2 : ℝ) ^ (n + 1)) ^ 2)
        = (((1 / 2 : ℝ) ^ 2) ^ (n + 1)) := by rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
      _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by rw [pow_succ']; norm_num
  simp_rw [hterm]
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) ((1 / 4 : ℝ) * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨hgeom.summable, ?_⟩; rw [hgeom.tsum_eq]; norm_num

end Witnesses

end Complex
