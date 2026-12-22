/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Measure-Weighted Harmonic Bergman Spaces on the Open Unit Disc

Develops the weighted planar measure `Complex.diskWeightMeasure w`, the admissibility class
`Complex.IsAdmissibleDiskWeight w`, and the measure-weighted harmonic Bergman spaces
`Complex.DiskMeasureHarmonicBergmanSpace p w` on the open unit disc `Metric.ball (0 : ℂ) 1` under
standard Lean axioms.

At exponent `p = 2` under `[Complex.IsAdmissibleDiskWeight w]`,
`DiskMeasureHarmonicBergmanSpace 2 w` is a complete complex Hilbert space with bounded interior
point-evaluation functionals `evalCLM w z hz`, unique Riesz reproducing kernels
`reproducingKernel w z` spanning a dense subspace, and isometric complex conjugation `conj`.

## Main declarations

* `Complex.diskWeightMeasure`, `Complex.diskWeightMeasure_def`, `Complex.diskWeightMeasure_one`,
  `Complex.ae_mem_ball_diskWeightMeasure`,
  `Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn`:
  weighted disc measure $\mu_w = w\,\mathrm{d}A$ concentrated on `Metric.ball (0 : ℂ) 1`.
* `Complex.IsAdmissibleDiskWeight`,
  `Complex.IsAdmissibleDiskWeight.of_lintegral_inv_lt_top`,
  `Complex.IsAdmissibleDiskWeight.of_forall_compact_bddBelow`,
  `Complex.instIsAdmissibleDiskWeightConstOne`,
  `Complex.not_isAdmissibleDiskWeight_zero`:
  admissible disc weights with locally integrable reciprocal on compact subsets of the disc,
  sufficient criteria, unit-weight instance, and zero-weight non-admissibility witness.
* `Complex.DiskMeasureHarmonicBergmanSpace`,
  `Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd`,
  `Complex.DiskMeasureHarmonicBergmanSpace.conj`,
  `Complex.DiskMeasureHarmonicBergmanSpace.toLpLinearMap`,
  `Complex.DiskMeasureHarmonicBergmanSpace.toLp`:
  measure-weighted harmonic Bergman spaces, pointwise conjugation, and `L^2(\mu_w)` isometry.
* `Complex.DiskMeasureHarmonicBergmanSpace.exists_norm_eval_le_on_compact`,
  `Complex.DiskMeasureHarmonicBergmanSpace.instCompleteSpace`,
  `Complex.DiskMeasureHarmonicBergmanSpace.evalCLM`,
  `Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel`,
  `Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel_symm`,
  `Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel_diag_eq_norm_sq`,
  `Complex.DiskMeasureHarmonicBergmanSpace.dense_span_reproducingKernel`,
  `Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel_one_zero_apply`:
  compact point-evaluation bounds, Hilbert completeness, Riesz reproducing kernels, and origin
  kernel check for the constant unit weight.

## References

* Zipeng Wang, Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces*,
  arXiv:1603.06085 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### 1. Weighted Disc Area Measure and Admissible Weights -/

/-- Weighted planar measure $\mu_w = w\,\mathrm{d}A$ on the open unit disc. -/
def diskWeightMeasure (w : ℂ → ℝ≥0∞) : Measure ℂ :=
  diskAreaMeasure.withDensity w

/-- Definitional expansion of `Complex.diskWeightMeasure`. -/
theorem diskWeightMeasure_def (w : ℂ → ℝ≥0∞) :
    diskWeightMeasure w = diskAreaMeasure.withDensity w := by rfl

/-- At constant unit weight `1`, `diskWeightMeasure` recovers `diskAreaMeasure`. -/
@[simp]
theorem diskWeightMeasure_one : diskWeightMeasure (fun _ ↦ 1) = diskAreaMeasure := by
  rw [diskWeightMeasure_def, show (fun _ : ℂ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]

/-- `diskWeightMeasure w` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_diskWeightMeasure (w : ℂ → ℝ≥0∞) :
    ∀ᵐ z ∂diskWeightMeasure w, z ∈ ball (0 : ℂ) 1 :=
  withDensity_absolutelyContinuous diskAreaMeasure w ae_mem_ball_diskAreaMeasure

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` into a normed group is `AEStronglyMeasurable`
with respect to `Complex.diskWeightMeasure w`. -/
theorem aestronglyMeasurable_diskWeightMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    (w : ℂ → ℝ≥0∞) {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g (diskWeightMeasure w) :=
  (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg).mono_ac
    (withDensity_absolutelyContinuous diskAreaMeasure w)

/-- An admissible weight on the open unit disc: `diskAreaMeasure`-a.e. measurable, strictly
positive and finite a.e., with locally integrable reciprocal on compact subsets of the disc. -/
class IsAdmissibleDiskWeight (w : ℂ → ℝ≥0∞) : Prop where
  /-- Almost-everywhere measurability with respect to `diskAreaMeasure`. -/
  aemeasurable : AEMeasurable w diskAreaMeasure
  /-- Strict positivity almost everywhere with respect to `diskAreaMeasure`. -/
  ae_pos : ∀ᵐ z ∂diskAreaMeasure, 0 < w z
  /-- Finiteness almost everywhere with respect to `diskAreaMeasure`. -/
  ae_lt_top : ∀ᵐ z ∂diskAreaMeasure, w z < ∞
  /-- Local integrability of `w⁻¹` on every compact subset of `Metric.ball (0 : ℂ) 1`. -/
  lintegral_inv_compact_lt_top : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ ball (0 : ℂ) 1 →
    ∫⁻ z in K, (w z)⁻¹ ∂diskAreaMeasure < ∞

/-- Global integrability of `w⁻¹` on the unit disc implies `IsAdmissibleDiskWeight w`. -/
theorem IsAdmissibleDiskWeight.of_lintegral_inv_lt_top {w : ℂ → ℝ≥0∞}
    (hm : AEMeasurable w diskAreaMeasure) (htop : ∀ᵐ z ∂diskAreaMeasure, w z < ∞)
    (hinv : ∫⁻ z, (w z)⁻¹ ∂diskAreaMeasure < ∞) :
    IsAdmissibleDiskWeight w where
  aemeasurable := hm
  ae_pos := (ae_lt_top' hm.inv hinv.ne).mono fun _ hz ↦ ENNReal.inv_lt_top.mp hz
  ae_lt_top := htop
  lintegral_inv_compact_lt_top _ _ _ := (setLIntegral_le_lintegral _ _).trans_lt hinv

/-- Uniform positive lower bounds on compact subsets of the disc imply `IsAdmissibleDiskWeight`. -/
theorem IsAdmissibleDiskWeight.of_forall_compact_bddBelow {w : ℂ → ℝ≥0∞}
    (hm : AEMeasurable w diskAreaMeasure) (htop : ∀ᵐ z ∂diskAreaMeasure, w z < ∞)
    (hbdd : ∀ K : Set ℂ, IsCompact K → K ⊆ ball (0 : ℂ) 1 →
      ∃ c : ℝ≥0∞, 0 < c ∧ ∀ z ∈ K, c ≤ w z) :
    IsAdmissibleDiskWeight w where
  aemeasurable := hm
  ae_pos := by
    have hexh : ∀ z ∈ ball (0 : ℂ) 1, 0 < w z := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1 - ‖z‖))
      set r : ℝ := 1 - ((n : ℝ) + 2)⁻¹
      have hr1 : r < 1 := sub_lt_self 1 (inv_pos.mpr (by positivity))
      have hKsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
      obtain ⟨c, hc0, hc⟩ := hbdd (closedBall 0 r) (isCompact_closedBall 0 r) hKsub
      have hzr : z ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff]
        have hlt : ((n : ℝ) + 2)⁻¹ < 1 - ‖z‖ :=
          one_div ((n : ℝ) + 2) ▸ (one_div_lt (sub_pos.mpr hz1) (by positivity)).mp (by linarith)
        linarith
      exact hc0.trans_le (hc z hzr)
    exact ae_mem_ball_diskAreaMeasure.mono hexh
  ae_lt_top := htop
  lintegral_inv_compact_lt_top K hK hKsub := by
    obtain ⟨c, hc0, hc⟩ := hbdd K hK hKsub
    have hle : ∫⁻ z in K, (w z)⁻¹ ∂diskAreaMeasure ≤ ∫⁻ _ in K, c⁻¹ ∂diskAreaMeasure :=
      setLIntegral_mono' hK.measurableSet fun z hz ↦ ENNReal.inv_le_inv.mpr (hc z hz)
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hc0) (measure_lt_top _ _)

/-- Constant unit weight `1` is an admissible disc weight. -/
instance instIsAdmissibleDiskWeightConstOne : IsAdmissibleDiskWeight (fun _ ↦ 1) :=
  IsAdmissibleDiskWeight.of_lintegral_inv_lt_top measurable_const.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.one_lt_top)
    (by simp [measure_univ])

/-- The identically zero weight is not an admissible disc weight. -/
theorem not_isAdmissibleDiskWeight_zero : ¬ IsAdmissibleDiskWeight (fun _ ↦ 0) := fun h ↦ by
  have hae : ∀ᵐ _ : ℂ ∂diskAreaMeasure, False := h.ae_pos.mono fun _ hz ↦ lt_irrefl 0 hz
  have h0 : diskAreaMeasure {z : ℂ | ¬ False} = 0 := ae_iff.mp hae
  simp [measure_univ] at h0

private lemma ae_diskAreaMeasure_of_ae_diskWeightMeasure {w : ℂ → ℝ≥0∞} [IsAdmissibleDiskWeight w]
    {P : ℂ → Prop} (h : ∀ᵐ z ∂diskWeightMeasure w, P z) :
    ∀ᵐ z ∂diskAreaMeasure, P z := by
  obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [diskWeightMeasure_def, withDensity_apply _ hSm] at hS0
  have hw0 : ∀ᵐ z ∂diskAreaMeasure.restrict S, w z = 0 :=
    (lintegral_eq_zero_iff' IsAdmissibleDiskWeight.aemeasurable.restrict).mp hS0
  have hfalse : ∀ᵐ _ : ℂ ∂diskAreaMeasure.restrict S, False := by
    filter_upwards [hw0, ae_restrict_of_ae (IsAdmissibleDiskWeight.ae_pos (w := w))] with z hz0 hzp
    exact hzp.ne' hz0
  have hS_area : diskAreaMeasure S = 0 := by
    have hu : (diskAreaMeasure.restrict S) {z : ℂ | ¬ False} = 0 := ae_iff.mp hfalse
    simpa [Measure.restrict_apply MeasurableSet.univ] using hu
  exact ae_iff.mpr (measure_mono_null hsub hS_area)

private lemma ofReal_pi_inv_ne_zero_mhb : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'

private lemma harmonicOnNhd_of_re_im_mhb {u : ℂ → ℂ} {s : Set ℂ}
    (hre : HarmonicOnNhd (Complex.reCLM ∘ u) s) (him : HarmonicOnNhd (Complex.imCLM ∘ u) s) :
    HarmonicOnNhd u s := by
  have heq : u = (Complex.ofRealCLM ∘ (Complex.reCLM ∘ u)) +
      (((Complex.I • Complex.ofRealCLM) : ℝ →L[ℝ] ℂ) ∘ (Complex.imCLM ∘ u)) := by
    ext z; simp [Complex.ext_iff]
  rw [heq]
  exact (hre.comp_CLM Complex.ofRealCLM).add (him.comp_CLM (Complex.I • Complex.ofRealCLM))

/-! ### 2. Measure-Weighted Harmonic Bergman Spaces -/

/-- The measure-weighted harmonic Bergman space $b^p(w)$ on the open unit disc. -/
structure DiskMeasureHarmonicBergmanSpace (p : ℝ) (w : ℂ → ℝ≥0∞) where
  /-- Underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Harmonicity on `Metric.ball (0 : ℂ) 1`. -/
  harmonicOnNhd' : HarmonicOnNhd toFun (ball (0 : ℂ) 1)
  /-- Weighted $L^p$ integrability with respect to `Complex.diskWeightMeasure w`. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) (diskWeightMeasure w)
  /-- Canonical zero extension outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace DiskMeasureHarmonicBergmanSpace

section BasicAPI

variable {p : ℝ} {w : ℂ → ℝ≥0∞}

/-- Coercion of `DiskMeasureHarmonicBergmanSpace p w` to functions `ℂ → ℂ`. -/
instance instFunLike : FunLike (DiskMeasureHarmonicBergmanSpace p w) ℂ ℂ where
  coe u := u.toFun
  coe_injective u v h := by cases u; cases v; cases h; rfl

@[simp]
theorem coe_mk (u : ℂ → ℂ) (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) (diskWeightMeasure w))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → u z = 0) (z : ℂ) :
    (⟨u, hu, hm, h0⟩ : DiskMeasureHarmonicBergmanSpace p w) z = u z := by rfl

/-- Every `u : DiskMeasureHarmonicBergmanSpace p w` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd (u : DiskMeasureHarmonicBergmanSpace p w) :
    HarmonicOnNhd (u : ℂ → ℂ) (ball (0 : ℂ) 1) := u.harmonicOnNhd'

/-- Every `u : DiskMeasureHarmonicBergmanSpace p w` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (u : DiskMeasureHarmonicBergmanSpace p w) :
    ContinuousOn (u : ℂ → ℂ) (ball (0 : ℂ) 1) := u.harmonicOnNhd.continuousOn

/-- Every `u : DiskMeasureHarmonicBergmanSpace p w` is $C^2$ on `Metric.ball (0 : ℂ) 1`. -/
theorem contDiffOn (u : DiskMeasureHarmonicBergmanSpace p w) :
    ContDiffOn ℝ 2 (u : ℂ → ℂ) (ball (0 : ℂ) 1) := u.harmonicOnNhd.contDiffOn

/-- Every `u : DiskMeasureHarmonicBergmanSpace p w` is real-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (u : DiskMeasureHarmonicBergmanSpace p w) :
    AnalyticOnNhd ℝ (u : ℂ → ℂ) (ball (0 : ℂ) 1) := u.harmonicOnNhd.analyticOnNhd

/-- Every `u : DiskMeasureHarmonicBergmanSpace p w` belongs to `MemLp`. -/
theorem memLp (u : DiskMeasureHarmonicBergmanSpace p w) :
    MemLp (u : ℂ → ℂ) (ENNReal.ofReal p) (diskWeightMeasure w) := u.memLp'

/-- Outside `Metric.ball (0 : ℂ) 1`, `u : DiskMeasureHarmonicBergmanSpace p w` vanishes. -/
theorem eq_zero_of_notMem (u : DiskMeasureHarmonicBergmanSpace p w) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : u z = 0 := u.eq_zero_of_notMem' hz

@[ext]
theorem ext {u v : DiskMeasureHarmonicBergmanSpace p w}
    (h : ∀ z ∈ ball (0 : ℂ) 1, u z = v z) : u = v := by
  apply DFunLike.ext; intro z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]

/-- Construct an element of `DiskMeasureHarmonicBergmanSpace p w` by zero-extending outside the
open unit disc. -/
def mkOfHarmonicOnNhd (p : ℝ) (w : ℂ → ℝ≥0∞) (u : ℂ → ℂ)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) (diskWeightMeasure w)) :
    DiskMeasureHarmonicBergmanSpace p w where
  toFun := (ball (0 : ℂ) 1).indicator u
  harmonicOnNhd' z hz := by
    have heq : (ball (0 : ℂ) 1).indicator u =ᶠ[𝓝 z] u :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ indicator_of_mem hw u⟩
    exact (harmonicAt_congr_nhds heq).mpr (hu z hz)
  memLp' := hm.ae_eq <| (ae_mem_ball_diskWeightMeasure w).mono fun _ hz ↦
    (indicator_of_mem hz u).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz u

/-- Definitional expansion of `DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd`. -/
theorem mkOfHarmonicOnNhd_def (p : ℝ) (w : ℂ → ℝ≥0∞) (u : ℂ → ℂ)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) (diskWeightMeasure w)) (z : ℂ) :
    mkOfHarmonicOnNhd p w u hu hm z = (ball (0 : ℂ) 1).indicator u z := by rfl

@[simp, grind =]
theorem mkOfHarmonicOnNhd_apply_of_mem (p : ℝ) (w : ℂ → ℝ≥0∞) (u : ℂ → ℂ)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) (diskWeightMeasure w)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd p w u hu hm z = u z := indicator_of_mem hz u

@[grind =]
theorem mkOfHarmonicOnNhd_apply_of_notMem (p : ℝ) (w : ℂ → ℝ≥0∞) (u : ℂ → ℂ)
    (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hm : MemLp u (ENNReal.ofReal p) (diskWeightMeasure w)) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfHarmonicOnNhd p w u hu hm z = 0 := indicator_of_notMem hz u

/-- Zero element of `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instZero : Zero (DiskMeasureHarmonicBergmanSpace p w) where
  zero := ⟨0, harmonicOnNhd_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

/-- Addition on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instAdd : Add (DiskMeasureHarmonicBergmanSpace p w) where
  add u v := ⟨u + v, u.harmonicOnNhd.add v.harmonicOnNhd, u.memLp.add v.memLp,
    fun _ hz ↦ by simp [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]⟩

/-- Negation on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instNeg : Neg (DiskMeasureHarmonicBergmanSpace p w) where
  neg u := ⟨-u, u.harmonicOnNhd.neg, u.memLp.neg, fun _ hz ↦ by simp [u.eq_zero_of_notMem hz]⟩

/-- Subtraction on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instSub : Sub (DiskMeasureHarmonicBergmanSpace p w) where
  sub u v := ⟨u - v, u.harmonicOnNhd.sub v.harmonicOnNhd, u.memLp.sub v.memLp,
    fun _ hz ↦ by simp [u.eq_zero_of_notMem hz, v.eq_zero_of_notMem hz]⟩

/-- Complex scalar multiplication on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instSMulComplex : SMul ℂ (DiskMeasureHarmonicBergmanSpace p w) where
  smul c u := ⟨fun z ↦ c * u z,
    by
      rw [show (fun z ↦ c * u z) = ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ∘ u
        from funext fun _ ↦ by simp]
      exact u.harmonicOnNhd.comp_CLM ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ),
    u.memLp.const_mul c, fun _ hz ↦ by simp [u.eq_zero_of_notMem hz]⟩

/-- Real scalar multiplication on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instSMulReal : SMul ℝ (DiskMeasureHarmonicBergmanSpace p w) where
  smul c u := (c : ℂ) • u

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskMeasureHarmonicBergmanSpace p w) z = 0 := by
  rfl

@[simp, grind =] theorem add_apply (u v : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    (u + v) z = u z + v z := by rfl

@[simp, grind =] theorem neg_apply (u : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    (-u) z = -u z := by rfl

@[simp, grind =] theorem sub_apply (u v : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    (u - v) z = u z - v z := by rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (u : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    (c • u) z = c * u z := by rfl

@[simp, grind =]
theorem real_smul_apply (c : ℝ) (u : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    (c • u) z = (c : ℂ) * u z := by rfl

/-- Additive group structure on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instAddCommGroup : AddCommGroup (DiskMeasureHarmonicBergmanSpace p w) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex vector space structure on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instModuleComplex : Module ℂ (DiskMeasureHarmonicBergmanSpace p w) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real vector space structure on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instModuleReal : Module ℝ (DiskMeasureHarmonicBergmanSpace p w) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower compatibility on `DiskMeasureHarmonicBergmanSpace p w`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (DiskMeasureHarmonicBergmanSpace p w) where
  smul_assoc _ _ _ := by ext z _; simp [mul_assoc]

/-- Pointwise complex conjugation on `DiskMeasureHarmonicBergmanSpace p w`. -/
def «conj» (u : DiskMeasureHarmonicBergmanSpace p w) : DiskMeasureHarmonicBergmanSpace p w where
  toFun z := star (u z)
  harmonicOnNhd' := u.harmonicOnNhd.comp_CLM Complex.conjCLE.toContinuousLinearMap
  memLp' := u.memLp.of_le_mul (c := 1)
    (continuous_star.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)
  eq_zero_of_notMem' _ hz := by simp [u.eq_zero_of_notMem hz]

/-- Definitional expansion of `DiskMeasureHarmonicBergmanSpace.conj`. -/
theorem conj_def (u : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    u.«conj» z = star (u z) := by rfl

@[simp, grind =]
theorem conj_apply (u : DiskMeasureHarmonicBergmanSpace p w) (z : ℂ) :
    u.«conj» z = star (u z) := by rfl

@[simp] theorem conj_zero : (0 : DiskMeasureHarmonicBergmanSpace p w).«conj» = 0 := by
  ext z _; simp

@[simp] theorem conj_conj (u : DiskMeasureHarmonicBergmanSpace p w) : u.«conj».«conj» = u := by
  ext z _; simp

@[simp] theorem conj_add (u v : DiskMeasureHarmonicBergmanSpace p w) :
    (u + v).«conj» = u.«conj» + v.«conj» := by ext z _; simp

@[simp] theorem conj_sub (u v : DiskMeasureHarmonicBergmanSpace p w) :
    (u - v).«conj» = u.«conj» - v.«conj» := by ext z _; simp

@[simp] theorem conj_smul (c : ℂ) (u : DiskMeasureHarmonicBergmanSpace p w) :
    (c • u).«conj» = star c • u.«conj» := by ext z _; simp

end BasicAPI

/-! ### 3. Hilbert Structure and Reproducing Kernel on `DiskMeasureHarmonicBergmanSpace 2 w` -/

section Hilbert

variable {w : ℂ → ℝ≥0∞}

/-- Every `u : DiskMeasureHarmonicBergmanSpace 2 w` belongs to `MemLp _ 2 (diskWeightMeasure w)`. -/
theorem memLp_two (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    MemLp (u : ℂ → ℂ) 2 (diskWeightMeasure w) := by
  simpa using u.memLp

/-- Integrability of `z ↦ ‖u z‖ ^ 2` for `u : DiskMeasureHarmonicBergmanSpace 2 w`. -/
theorem integrable_norm_sq (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    Integrable (fun z ↦ ‖u z‖ ^ 2) (diskWeightMeasure w) :=
  u.memLp_two.norm.integrable_sq

/-- Canonical `ℂ`-linear map into `Lp ℂ 2 (diskWeightMeasure w)`. -/
def toLpLinearMap (w : ℂ → ℝ≥0∞) :
    DiskMeasureHarmonicBergmanSpace 2 w →ₗ[ℂ] Lp ℂ 2 (diskWeightMeasure w) where
  toFun u := u.memLp_two.toLp u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (u + v).memLp_two,
      Lp.coeFn_add (u.memLp_two.toLp u) (v.memLp_two.toLp v),
      MemLp.coeFn_toLp u.memLp_two, MemLp.coeFn_toLp v.memLp_two] with z huv hadd hu hv
    rw [huv, hadd, Pi.add_apply, hu, hv]; rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • u).memLp_two,
      Lp.coeFn_smul c (u.memLp_two.toLp u), MemLp.coeFn_toLp u.memLp_two] with z hcu hsmul hu
    rw [hcu, RingHom.id_apply, hsmul, Pi.smul_apply, hu]; rfl

/-- Definitional expansion of `DiskMeasureHarmonicBergmanSpace.toLpLinearMap`. -/
theorem toLpLinearMap_def (w : ℂ → ℝ≥0∞) (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    toLpLinearMap w u = u.memLp_two.toLp u := by rfl

/-- Under `[IsAdmissibleDiskWeight w]`, `toLpLinearMap w` is injective. -/
theorem toLpLinearMap_injective (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    Function.Injective (toLpLinearMap w) := fun u v huv ↦ by
  have hae_w : (u : ℂ → ℂ) =ᵐ[diskWeightMeasure w] (v : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp u.memLp_two, MemLp.coeFn_toLp v.memLp_two] with z hu hv
    have hcoe : (toLpLinearMap w u : ℂ → ℂ) z = (toLpLinearMap w v : ℂ → ℂ) z := by rw [huv]
    exact hu.symm.trans (hcoe.trans hv)
  have hae := ae_diskAreaMeasure_of_ae_diskWeightMeasure hae_w
  rw [diskAreaMeasure_def] at hae
  exact ext (Measure.eqOn_open_of_ae_eq
    (Measure.absolutelyContinuous_smul ofReal_pi_inv_ne_zero_mhb hae)
    isOpen_ball u.continuousOn v.continuousOn)

/-- Normed group structure on `DiskMeasureHarmonicBergmanSpace 2 w` induced from `L^2`. -/
instance instNormedAddCommGroup [IsAdmissibleDiskWeight w] :
    NormedAddCommGroup (DiskMeasureHarmonicBergmanSpace 2 w) :=
  NormedAddCommGroup.induced (DiskMeasureHarmonicBergmanSpace 2 w) (Lp ℂ 2 (diskWeightMeasure w))
    (toLpLinearMap w).toAddMonoidHom (toLpLinearMap_injective w)

/-- Complex inner product space structure on `DiskMeasureHarmonicBergmanSpace 2 w`. -/
instance instInnerProductSpace [IsAdmissibleDiskWeight w] :
    InnerProductSpace ℂ (DiskMeasureHarmonicBergmanSpace 2 w) where
  toNormedSpace := NormedSpace.induced ℂ (DiskMeasureHarmonicBergmanSpace 2 w)
    (Lp ℂ 2 (diskWeightMeasure w)) (toLpLinearMap w)
  inner u v := ⟪toLpLinearMap w u, toLpLinearMap w v⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (toLpLinearMap w u)
  conj_inner_symm u v := inner_conj_symm (toLpLinearMap w u) (toLpLinearMap w v)
  add_left u v h := by rw [map_add, inner_add_left]
  smul_left u v c := by rw [map_smul, inner_smul_left]

/-- Real `NormedSpace` structure on `DiskMeasureHarmonicBergmanSpace 2 w`. -/
instance instNormedSpaceReal [IsAdmissibleDiskWeight w] :
    NormedSpace ℝ (DiskMeasureHarmonicBergmanSpace 2 w) :=
  NormedSpace.restrictScalars ℝ ℂ (DiskMeasureHarmonicBergmanSpace 2 w)

/-- Norm identity `‖u‖ = ‖toLpLinearMap w u‖`. -/
theorem norm_eq_norm_toLpLinearMap [IsAdmissibleDiskWeight w]
    (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    ‖u‖ = ‖toLpLinearMap w u‖ := by rfl

/-- Inner product identity `⟪u, v⟫_ℂ = ⟪toLpLinearMap w u, toLpLinearMap w v⟫_ℂ`. -/
theorem inner_eq_inner_toLpLinearMap [IsAdmissibleDiskWeight w]
    (u v : DiskMeasureHarmonicBergmanSpace 2 w) :
    ⟪u, v⟫_ℂ = ⟪toLpLinearMap w u, toLpLinearMap w v⟫_ℂ := by rfl

/-- Canonical `ℂ`-linear isometric embedding into `Lp ℂ 2 (diskWeightMeasure w)`. -/
def toLp (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    DiskMeasureHarmonicBergmanSpace 2 w →ₗᵢ[ℂ] Lp ℂ 2 (diskWeightMeasure w) where
  toLinearMap := toLpLinearMap w
  norm_map' _ := rfl

/-- Definitional expansion of `DiskMeasureHarmonicBergmanSpace.toLp`. -/
theorem toLp_def [IsAdmissibleDiskWeight w] (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    toLp w u = u.memLp_two.toLp u := by rfl

/-- `toLp w u` agrees almost everywhere with `u` under `diskWeightMeasure w`. -/
theorem toLp_coeFn_ae [IsAdmissibleDiskWeight w] (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    (toLp w u : ℂ → ℂ) =ᵐ[diskWeightMeasure w] u :=
  u.memLp_two.coeFn_toLp

/-- Integrability of `z ↦ star (u z) * v z` under `diskWeightMeasure w`. -/
theorem integrable_star_mul [IsAdmissibleDiskWeight w]
    (u v : DiskMeasureHarmonicBergmanSpace 2 w) :
    Integrable (fun z ↦ star (u z) * v z) (diskWeightMeasure w) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (toLp w u) (toLp w v)
  refine hi.congr ?_
  filter_upwards [u.toLp_coeFn_ae, v.toLp_coeFn_ae] with z hu hv
  simp [hu, hv, mul_comm]

/-- Integral formula for the inner product on `DiskMeasureHarmonicBergmanSpace 2 w`. -/
theorem inner_def [IsAdmissibleDiskWeight w] (u v : DiskMeasureHarmonicBergmanSpace 2 w) :
    ⟪u, v⟫_ℂ = ∫ z, star (u z) * v z ∂diskWeightMeasure w := by
  rw [inner_eq_inner_toLpLinearMap, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [u.toLp_coeFn_ae, v.toLp_coeFn_ae] with z hu hv
  rw [toLp_def, ← toLpLinearMap_def] at hu hv
  simp [hu, hv, mul_comm]

/-- Integral formula for the squared norm on `DiskMeasureHarmonicBergmanSpace 2 w`. -/
theorem norm_sq_eq_integral [IsAdmissibleDiskWeight w]
    (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂diskWeightMeasure w := by
  have hre : ‖u‖ ^ 2 = Complex.reCLM ⟪u, u⟫_ℂ := by
    simpa [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) u)
  rw [hre, inner_def, ← Complex.reCLM.integral_comp_comm (integrable_star_mul u u)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

@[simp]
theorem inner_conj_conj [IsAdmissibleDiskWeight w] (u v : DiskMeasureHarmonicBergmanSpace 2 w) :
    ⟪u.«conj», v.«conj»⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [inner_def, inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])

@[simp]
theorem norm_conj [IsAdmissibleDiskWeight w] (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    ‖u.«conj»‖ = ‖u‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)

private def evalBoundConst (w : ℂ → ℝ≥0∞) (z : ℂ) : ℝ :=
  (((1 - ‖z‖) / 2) ^ 2)⁻¹ *
    (∫⁻ ζ in closedBall z ((1 - ‖z‖) / 2), (w ζ)⁻¹ ∂diskAreaMeasure).toReal ^ (1 / 2 : ℝ)

private lemma evalBoundConst_nonneg (w : ℂ → ℝ≥0∞) (z : ℂ) : 0 ≤ evalBoundConst w z := by
  dsimp [evalBoundConst]; positivity

private lemma norm_eval_le_evalBoundConst [IsAdmissibleDiskWeight w]
    (u : DiskMeasureHarmonicBergmanSpace 2 w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖u z‖ ≤ evalBoundConst w z * ‖u‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set ρ : ℝ := (1 - ‖z‖) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hsub : closedBall z ρ ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff]
    have hd := mem_closedBall.mp hζ
    rw [dist_eq_norm] at hd
    calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
      _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ + ‖z‖ := by linarith
      _ < 1 := by dsimp [ρ]; linarith
  have hvol_real : volume.real (ball z ρ) = Real.pi * ρ ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ0.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hball_mvp := (u.harmonicOnNhd.mono hsub).setIntegral_ball_eq (μ := (volume : Measure ℂ))
  have hmvp : u z = (Real.pi * ρ ^ 2)⁻¹ • ∫ ζ in ball z ρ, u ζ := by
    rw [hball_mvp, hvol_real, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hinter : ball z ρ ∩ ball (0 : ℂ) 1 = ball z ρ :=
    inter_eq_left.mpr (ball_subset_closedBall.trans hsub)
  have hnorm_uz : ‖u z‖ ≤ (ρ ^ 2)⁻¹ * ∫ ζ in ball z ρ, ‖u ζ‖ ∂diskAreaMeasure := by
    have h1 : ‖u z‖ = (Real.pi * ρ ^ 2)⁻¹ * ‖∫ ζ in ball z ρ, u ζ‖ := by
      rw [hmvp, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [h1, setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet, hinter, smul_eq_mul,
      ← mul_assoc]
    calc (Real.pi * ρ ^ 2)⁻¹ * ‖∫ ζ in ball z ρ, u ζ‖
        ≤ (Real.pi * ρ ^ 2)⁻¹ * ∫ ζ in ball z ρ, ‖u ζ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = (ρ ^ 2)⁻¹ * Real.pi⁻¹ * ∫ ζ in ball z ρ, ‖u ζ‖ := by
          rw [mul_inv, mul_comm Real.pi⁻¹, mul_assoc]
  have hu_cont : ContinuousOn (fun ζ ↦ ‖u ζ‖) (closedBall z ρ) :=
    (u.continuousOn.mono hsub).norm
  have hu_int_area : IntegrableOn (fun ζ ↦ ‖u ζ‖) (ball z ρ) diskAreaMeasure := by
    rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet, hinter]
    exact ((hu_cont.integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top
  have hsplit : ∀ᵐ ζ ∂diskAreaMeasure.restrict (ball z ρ),
      ENNReal.ofReal ‖u ζ‖ =
        (ENNReal.ofReal ‖u ζ‖ * w ζ ^ (1 / 2 : ℝ)) * (w ζ)⁻¹ ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (IsAdmissibleDiskWeight.ae_pos (w := w)),
      ae_restrict_of_ae (IsAdmissibleDiskWeight.ae_lt_top (w := w))] with ζ hpos htop
    have h1 : w ζ ^ (1 / 2 : ℝ) * (w ζ)⁻¹ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_inv_cancel hpos.ne' htop.ne, ENNReal.one_rpow]
    calc ENNReal.ofReal ‖u ζ‖ =
          ENNReal.ofReal ‖u ζ‖ * (w ζ ^ (1 / 2 : ℝ) * (w ζ)⁻¹ ^ (1 / 2 : ℝ)) := by
            rw [h1, mul_one]
      _ = _ := by ring
  have hmeas_u : AEMeasurable (fun ζ ↦ ENNReal.ofReal ‖u ζ‖)
      (diskAreaMeasure.restrict (ball z ρ)) :=
    hu_int_area.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmeas_w : AEMeasurable w (diskAreaMeasure.restrict (ball z ρ)) :=
    IsAdmissibleDiskWeight.aemeasurable.restrict
  have hsq : ∀ x y : ℝ≥0∞, (x * y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (2 : ℝ) * y := fun x y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hholder : ∫⁻ ζ in ball z ρ, ENNReal.ofReal ‖u ζ‖ ∂diskAreaMeasure ≤
      (∫⁻ ζ, ENNReal.ofReal (‖u ζ‖ ^ 2) ∂diskWeightMeasure w) ^ (1 / 2 : ℝ) *
        (∫⁻ ζ in closedBall z ρ, (w ζ)⁻¹ ∂diskAreaMeasure) ^ (1 / 2 : ℝ) := by
    rw [lintegral_congr_ae hsplit]
    have hh : ∫⁻ ζ in ball z ρ,
        (ENNReal.ofReal ‖u ζ‖ * w ζ ^ (1 / 2 : ℝ)) * (w ζ)⁻¹ ^ (1 / 2 : ℝ) ∂diskAreaMeasure ≤
        (∫⁻ ζ in ball z ρ, ENNReal.ofReal ‖u ζ‖ ^ (2 : ℝ) * w ζ ∂diskAreaMeasure) ^ (1 / 2 : ℝ) *
          (∫⁻ ζ in ball z ρ, (w ζ)⁻¹ ∂diskAreaMeasure) ^ (1 / 2 : ℝ) := by
      have hh0 := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskAreaMeasure.restrict (ball z ρ))
        Real.HolderConjugate.two_two (hmeas_u.mul (hmeas_w.pow_const (1 / 2 : ℝ)))
        (hmeas_w.inv.pow_const (1 / 2 : ℝ))
      have h2inv : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x ↦ by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      simpa only [Pi.mul_apply, Pi.inv_apply, hsq, h2inv] using hh0
    refine hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by positivity))
      (ENNReal.rpow_le_rpow (lintegral_mono_set ball_subset_closedBall) (by positivity)))
    calc ∫⁻ ζ in ball z ρ, ENNReal.ofReal ‖u ζ‖ ^ (2 : ℝ) * w ζ ∂diskAreaMeasure
        ≤ ∫⁻ ζ, ENNReal.ofReal (‖u ζ‖ ^ 2) * w ζ ∂diskAreaMeasure := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun ζ ↦ ?_)
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ∫⁻ ζ, ENNReal.ofReal (‖u ζ‖ ^ 2) ∂diskWeightMeasure w := by
          rw [diskWeightMeasure_def,
            lintegral_withDensity_eq_lintegral_mul₀' IsAdmissibleDiskWeight.aemeasurable]
          · exact lintegral_congr fun _ ↦ mul_comm _ _
          · exact diskWeightMeasure_def w ▸
              u.integrable_norm_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h1_lt : ∫⁻ ζ, ENNReal.ofReal (‖u ζ‖ ^ 2) ∂diskWeightMeasure w < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
      u.integrable_norm_sq.hasFiniteIntegral
  have h2_lt : ∫⁻ ζ in closedBall z ρ, (w ζ)⁻¹ ∂diskAreaMeasure < ∞ :=
    IsAdmissibleDiskWeight.lintegral_inv_compact_lt_top (isCompact_closedBall z ρ) hsub
  have hrhs_ne : ((∫⁻ ζ, ENNReal.ofReal (‖u ζ‖ ^ 2) ∂diskWeightMeasure w) ^ (1 / 2 : ℝ) *
      (∫⁻ ζ in closedBall z ρ, (w ζ)⁻¹ ∂diskAreaMeasure) ^ (1 / 2 : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) h1_lt.ne).ne
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) h2_lt.ne).ne
  have hint_eq : ∫ ζ in ball z ρ, ‖u ζ‖ ∂diskAreaMeasure =
      (∫⁻ ζ in ball z ρ, ENNReal.ofReal ‖u ζ‖ ∂diskAreaMeasure).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hu_int_area.aestronglyMeasurable
  have hu_sq_eq : (∫⁻ ζ, ENNReal.ofReal (‖u ζ‖ ^ 2) ∂diskWeightMeasure w).toReal = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) u.integrable_norm_sq.aestronglyMeasurable]
  have htoReal := ENNReal.toReal_mono hrhs_ne hholder
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hu_sq_eq,
    ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at htoReal
  calc ‖u z‖ ≤ (ρ ^ 2)⁻¹ * ∫ ζ in ball z ρ, ‖u ζ‖ ∂diskAreaMeasure := hnorm_uz
    _ ≤ (ρ ^ 2)⁻¹ * (‖u‖ *
          (∫⁻ ζ in closedBall z ρ, (w ζ)⁻¹ ∂diskAreaMeasure).toReal ^ (1 / 2 : ℝ)) := by
        rw [hint_eq]; exact mul_le_mul_of_nonneg_left htoReal (by positivity)
    _ = evalBoundConst w z * ‖u‖ := by dsimp [evalBoundConst, ρ]; ring

/-- Uniform interior point-evaluation bound on compact subsets of `Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_on_compact [IsAdmissibleDiskWeight w] {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : DiskMeasureHarmonicBergmanSpace 2 w, ∀ z ∈ K, ‖u z‖ ≤ C * ‖u‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hr₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
    set ρ₀ : ℝ := (1 - ‖z₀‖) / 2
    set R : ℝ := (1 + ‖z₀‖) / 2
    have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hKR_lt : ∫⁻ ζ in closedBall (0 : ℂ) R, (w ζ)⁻¹ ∂diskAreaMeasure < ∞ :=
      IsAdmissibleDiskWeight.lintegral_inv_compact_lt_top (isCompact_closedBall 0 R)
        (closedBall_subset_ball hR1)
    refine ⟨(ρ₀ ^ 2)⁻¹ *
      (∫⁻ ζ in closedBall (0 : ℂ) R, (w ζ)⁻¹ ∂diskAreaMeasure).toReal ^ (1 / 2 : ℝ),
      by positivity, fun u z hz ↦ (norm_eval_le_evalBoundConst u (hKsub hz)).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
    have hzl : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have hρ_le : ρ₀ ≤ (1 - ‖z‖) / 2 := by dsimp [ρ₀]; linarith
    have hinv_le : (((1 - ‖z‖) / 2) ^ 2)⁻¹ ≤ (ρ₀ ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hρ₀ 2) (pow_le_pow_left₀ hρ₀.le hρ_le 2)
    have hcb_sub : closedBall z ((1 - ‖z‖) / 2) ⊆ closedBall (0 : ℂ) R := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      have hd := mem_closedBall.mp hζ
      rw [dist_eq_norm] at hd
      calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
        _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ (1 - ‖z‖) / 2 + ‖z‖ := by linarith
        _ ≤ R := by dsimp [R]; linarith
    have hlint_le : (∫⁻ ζ in closedBall z ((1 - ‖z‖) / 2), (w ζ)⁻¹ ∂diskAreaMeasure).toReal ≤
        (∫⁻ ζ in closedBall (0 : ℂ) R, (w ζ)⁻¹ ∂diskAreaMeasure).toReal :=
      ENNReal.toReal_mono hKR_lt.ne (lintegral_mono_set hcb_sub)
    dsimp [evalBoundConst]
    exact mul_le_mul hinv_le (Real.rpow_le_rpow ENNReal.toReal_nonneg hlint_le (by positivity))
      (by positivity) (by positivity)
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- `DiskMeasureHarmonicBergmanSpace 2 w` is a complete Hilbert space under
`[IsAdmissibleDiskWeight w]`. -/
instance instCompleteSpace [IsAdmissibleDiskWeight w] :
    CompleteSpace (DiskMeasureHarmonicBergmanSpace 2 w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((toLp w).isometry.uniformContinuous.comp_cauchySeq hu)
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ u n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (w := w) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbd := hC (u m - u n) z hz
    rw [sub_apply, ← dist_eq_norm] at hbd
    calc dist (u m z) (u n z) ≤ C * ‖u m - u n‖ := hbd
      _ ≤ (C + 1) * dist (u m) (u n) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ u n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  have hloc_clm : ∀ L : ℂ →L[ℝ] ℝ,
      TendstoLocallyUniformlyOn (fun n ↦ L ∘ u n) (L ∘ g) atTop (ball (0 : ℂ) 1) := fun L ↦
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      L.uniformContinuous.comp_tendstoUniformlyOn
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc K hKsub hK)
  have hg_re : HarmonicOnNhd (Complex.reCLM ∘ g) (ball (0 : ℂ) 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ (u n).harmonicOnNhd.comp_CLM Complex.reCLM)
      (hloc_clm Complex.reCLM)
  have hg_im : HarmonicOnNhd (Complex.imCLM ∘ g) (ball (0 : ℂ) 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ (u n).harmonicOnNhd.comp_CLM Complex.imCLM)
      (hloc_clm Complex.imCLM)
  have hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1) := harmonicOnNhd_of_re_im_mhb hg_re hg_im
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hv_ae : (v : ℂ → ℂ) =ᵐ[diskWeightMeasure w] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (u n).toLp_coeFn_ae,
      ae_mem_ball_diskWeightMeasure w] with z hz hzu hzB
    exact tendsto_nhds_unique hz
      (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)
  have hg_mem : MemLp g (ENNReal.ofReal 2) (diskWeightMeasure w) := by
    simpa using (Lp.memLp v).ae_eq hv_ae
  let U : DiskMeasureHarmonicBergmanSpace 2 w := mkOfHarmonicOnNhd 2 w g hg_harm hg_mem
  have hU_toLp : toLp w U = v := by
    apply Lp.ext
    filter_upwards [U.toLp_coeFn_ae, hv_ae, ae_mem_ball_diskWeightMeasure w] with z h1 h2 hzB
    rw [h1, mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hzB, ← h2]
  refine ⟨U, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
  rwa [← (toLp w).isometry.dist_eq, hU_toLp]

/-- Bounded interior point-evaluation functional `u ↦ u z` on
`DiskMeasureHarmonicBergmanSpace 2 w`. -/
def evalCLM (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    DiskMeasureHarmonicBergmanSpace 2 w →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u z
      map_add' := fun u v ↦ add_apply u v z
      map_smul' := fun c u ↦ smul_apply c u z }
    (evalBoundConst w z) (fun u ↦ norm_eval_le_evalBoundConst u hz)

@[simp, grind =]
theorem evalCLM_apply (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    evalCLM w z hz u = u z := by rfl

/-- The harmonic Riesz reproducing kernel at `z` (extended by `0` outside `Metric.ball 0 1`). -/
def reproducingKernel (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] (z : ℂ) :
    DiskMeasureHarmonicBergmanSpace 2 w := by
  classical
  exact if hz : z ∈ ball (0 : ℂ) 1 then
    (InnerProductSpace.toDual ℂ (DiskMeasureHarmonicBergmanSpace 2 w)).symm (evalCLM w z hz)
  else 0

@[simp]
theorem reproducingKernel_of_notMem (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : reproducingKernel w z = 0 := by
  classical
  unfold reproducingKernel
  split_ifs with h
  · exact absurd h hz
  · rfl

/-- Reproducing property `⟪reproducingKernel w z, u⟫_ℂ = u z`. -/
@[simp]
theorem inner_reproducingKernel_left [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    ⟪reproducingKernel w z, u⟫_ℂ = u z := by
  classical
  unfold reproducingKernel
  split_ifs with h
  · rw [InnerProductSpace.toDual_symm_apply, evalCLM_apply]
  · exact absurd hz h

@[simp]
theorem inner_reproducingKernel_right [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (u : DiskMeasureHarmonicBergmanSpace 2 w) :
    ⟪u, reproducingKernel w z⟫_ℂ = star (u z) := by
  rw [← inner_conj_symm, inner_reproducingKernel_left hz, Complex.star_def]

/-- Uniqueness of the harmonic reproducing kernel via the reproducing property. -/
theorem eq_reproducingKernel_of_forall_inner_eq [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {R : DiskMeasureHarmonicBergmanSpace 2 w}
    (hR : ∀ u : DiskMeasureHarmonicBergmanSpace 2 w, ⟪R, u⟫_ℂ = u z) :
    R = reproducingKernel w z :=
  ext_inner_right ℂ fun u ↦ by rw [hR u, inner_reproducingKernel_left hz]

/-- Hermitian symmetry of the harmonic reproducing kernel on `Metric.ball (0 : ℂ) 1` (moreover,
since `DiskMeasureHarmonicBergmanSpace 2 w` is closed under conjugation, `reproducingKernel` is
real-valued on the disc). -/
theorem reproducingKernel_symm [IsAdmissibleDiskWeight w] {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    reproducingKernel w z ζ = reproducingKernel w ζ z := by
  have hreal : (reproducingKernel w z).«conj» = reproducingKernel w z :=
    eq_reproducingKernel_of_forall_inner_eq hz fun u ↦ by
      have h1 := inner_conj_conj (reproducingKernel w z) u.«conj»
      rw [conj_conj] at h1
      rw [h1, inner_reproducingKernel_right hz u.«conj», conj_apply, star_star]
  have hconj : star (reproducingKernel w z ζ) = reproducingKernel w z ζ := by
    rw [← conj_apply, hreal]
  rw [← hconj, ← inner_reproducingKernel_right hζ (reproducingKernel w z),
    inner_reproducingKernel_left hz]

/-- Diagonal identity `reproducingKernel w z z = (‖reproducingKernel w z‖ ^ 2 : ℂ)`. -/
theorem reproducingKernel_diag_eq_norm_sq [IsAdmissibleDiskWeight w] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel w z z = ((‖reproducingKernel w z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_reproducingKernel_left hz (reproducingKernel w z), inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- The linear span of `{reproducingKernel w z | z ∈ ball 0 1}` is dense in
`DiskMeasureHarmonicBergmanSpace 2 w`. -/
theorem dense_span_reproducingKernel (w : ℂ → ℝ≥0∞) [IsAdmissibleDiskWeight w] :
    Dense (Submodule.span ℂ (reproducingKernel w '' ball (0 : ℂ) 1) :
      Set (DiskMeasureHarmonicBergmanSpace 2 w)) := by
  set S := Submodule.span ℂ (reproducingKernel w '' ball (0 : ℂ) 1)
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    exact ext fun z hz ↦ by
      rw [← inner_reproducingKernel_left hz u]
      exact (Submodule.mem_orthogonal S u).mp hu _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    horth, Submodule.bot_orthogonal_eq_top]

/-- For the constant unit weight `1`, the harmonic reproducing kernel at the origin `0` is
identically `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_one_zero_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel (fun _ ↦ 1) 0 z = 1 := by
  have h1_area : MemLp (fun _ : ℂ ↦ (1 : ℂ)) (ENNReal.ofReal 2) diskAreaMeasure :=
    memLp_const (1 : ℂ)
  have h1_mem :
      MemLp (fun _ : ℂ ↦ (1 : ℂ)) (ENNReal.ofReal 2) (diskWeightMeasure (fun _ ↦ 1)) :=
    diskWeightMeasure_one.symm ▸ h1_area
  let C1 : DiskMeasureHarmonicBergmanSpace 2 (fun _ ↦ 1) :=
    mkOfHarmonicOnNhd 2 (fun _ ↦ 1) (fun _ ↦ 1) (harmonicOnNhd_const 1) h1_mem
  have hC1 : C1 = reproducingKernel (fun _ ↦ 1) 0 := by
    refine eq_reproducingKernel_of_forall_inner_eq (mem_ball_self zero_lt_one) fun u ↦ ?_
    rw [inner_def, diskWeightMeasure_one]
    have heq : ∫ w, star (C1 w) * u w ∂diskAreaMeasure = ∫ w, u w ∂diskAreaMeasure :=
      integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
        simp [C1, mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hw])
    rw [heq, integral_diskAreaMeasure_eq]
    have hu2 : MemLp (u : ℂ → ℂ) 2 diskAreaMeasure :=
      diskWeightMeasure_one ▸ u.memLp_two
    have hu_int : IntegrableOn (u : ℂ → ℂ) (ball (0 : ℂ) 1) volume :=
      integrable_diskAreaMeasure_iff.mp (hu2.integrable one_le_two)
    set rseq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hr_pos : ∀ n, 0 < rseq n := fun n ↦ by
      dsimp [rseq]
      linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)]
    have hr_lt : ∀ n, rseq n < 1 := fun n ↦
      sub_lt_self 1 (inv_pos.mpr (by positivity))
    have hr_mono : Monotone fun n ↦ ball (0 : ℂ) (rseq n) := fun m n hmn ↦
      ball_subset_ball (by
        dsimp [rseq]
        have hle : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
        linarith)
    have hUnion : (⋃ n, ball (0 : ℂ) (rseq n)) = ball (0 : ℂ) 1 := by
      ext ζ; simp only [mem_iUnion, mem_ball_zero_iff]
      refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (hr_lt n), fun hζ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖ζ‖))
      refine ⟨n, ?_⟩; dsimp [rseq]
      have hlt : ((n : ℝ) + 2)⁻¹ < 1 - ‖ζ‖ :=
        one_div ((n : ℝ) + 2) ▸ (one_div_lt (sub_pos.mpr hζ) (by positivity)).mp (by linarith)
      linarith
    have ht1 : Tendsto (fun n ↦ ∫ w in ball (0 : ℂ) (rseq n), u w) atTop
        (𝓝 (∫ w in ball (0 : ℂ) 1, u w)) := by
      have ht0 := MeasureTheory.tendsto_setIntegral_of_monotone
        (fun _ ↦ isOpen_ball.measurableSet) hr_mono (hUnion.symm ▸ hu_int)
      rwa [hUnion] at ht0
    have hval : ∀ n, ∫ w in ball (0 : ℂ) (rseq n), u w =
        (Real.pi * rseq n ^ 2) • u 0 := fun n ↦ by
      have hball := (u.harmonicOnNhd.mono (closedBall_subset_ball (hr_lt n))).setIntegral_ball_eq
        (x₀ := (0 : ℂ)) (R := rseq n) (μ := volume)
      have hvol : volume.real (ball (0 : ℂ) (rseq n)) = Real.pi * rseq n ^ 2 := by
        rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (hr_pos n).le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
      rwa [hvol] at hball
    simp_rw [hval] at ht1
    have hr_lim : Tendsto rseq atTop (𝓝 (1 : ℝ)) := by
      have h0' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rseq] using tendsto_const_nhds.sub h0'
    have ht2 : Tendsto (fun n ↦ (Real.pi * rseq n ^ 2) • u 0) atTop (𝓝 (Real.pi • u 0)) := by
      simpa using ((tendsto_const_nhds.mul (hr_lim.pow 2)).smul_const (u 0))
    rw [tendsto_nhds_unique ht1 ht2, smul_smul, inv_mul_cancel₀ Real.pi_pos.ne', one_smul]
  rw [← hC1, mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hz]

end Hilbert

end DiskMeasureHarmonicBergmanSpace

end Complex
