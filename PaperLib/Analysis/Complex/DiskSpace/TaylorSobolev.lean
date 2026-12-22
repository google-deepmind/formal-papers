/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import PaperLib.Analysis.Complex.DiskSpace.LittlewoodPaley
import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
import PaperLib.Analysis.Complex.DiskSpace.WeightedHardyStein
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Hardy Quasinorms ($0 < p < \infty$) and Weighted $\ell^2$ Taylor--Sobolev Inequalities

Extends the canonical Hardy space carrier `Complex.DiskHardySpace p` to the full quasinorm regime
$0 < p < \infty$ (without global `Fact (0 < p)` instances), bridges `Complex.MemDiskHardySpace`
into `Complex.DiskHardySpace p` via `Complex.DiskHardySpace.ofMemDiskHardySpace`, proves
interior pointwise and Cauchy Taylor-coefficient bounds, and establishes the
Hardy--Littlewood / Hedlund weighted $\ell^2$ Taylor inequality for $H^p$ ($0 < p \le 2$)
together with sharpness of the Sobolev exponent $s = 1/p - 1/2$ under standard Lean axioms.

## Main declarations

* `Complex.DiskHardySpace.norm_nonneg_of_pos`, `Complex.DiskHardySpace.norm_rpow_eq_iSup_of_pos`,
  `Complex.DiskHardySpace.radialMean_le_norm_rpow_of_pos`,
  `Complex.DiskHardySpace.norm_le_of_forall_radialMean_le_of_pos`,
  `Complex.DiskHardySpace.norm_apply_le_of_pos`, `Complex.DiskHardySpace.norm_smul_of_pos`.
* `Complex.DiskHardySpace.ofMemDiskHardySpace`,
  `Complex.DiskHardySpace.ofMemDiskHardySpace_apply_of_mem`,
  `Complex.DiskHardySpace.ofMemDiskHardySpace_congr`,
  `Complex.DiskHardySpace.diskIntegralMeanLp_le_norm_ofMemDiskHardySpace`,
  `Complex.DiskHardySpace.norm_ofMemDiskHardySpace_le_of_forall_le`,
  `Complex.DiskHardySpace.norm_ofMemDiskHardySpace_eq_sSup`,
  `Complex.DiskHardySpace.norm_ofMemDiskHardySpace_const`,
  `Complex.DiskHardySpace.norm_ofMemDiskHardySpace_smul`,
  `Complex.DiskHardySpace.norm_ofMemDiskHardySpace_radDil_le`,
  `Complex.DiskHardySpace.norm_ofMemDiskHardySpace_diskFunction`.
* `Complex.diskIntegralMeanLp_mono`, `Complex.memDiskHardySpace_radDil`,
  `Complex.memDiskHardySpace_diskFunction`, `Complex.norm_apply_le_diskHardySpace`,
  `Complex.norm_diskTaylorCoeff_le`, `Complex.exists_norm_diskTaylorCoeff_le`.
* `Complex.parseval_diskTaylorCoeff_two`, `Complex.exists_hardy_taylor_sobolev_bound`,
  `Complex.summable_hardy_taylor_sobolev`,
  `Complex.exists_not_summable_hardy_taylor_sobolev_of_lt`.

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Full $0 < p < \infty$ Norm API and `MemDiskHardySpace` Bridge on `DiskHardySpace` -/

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma diskIntegralMeanLp_eq_radialMean_rpow (p r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMeanLp p r f = DiskHardySpace.radialMean p f r ^ (1 / p) := by
  rw [diskIntegralMeanLp_def, DiskHardySpace.radialMean_eq_intervalIntegral,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 3; ext θ; rw [mul_comm (θ : ℂ) Complex.I]

private lemma diskIntegralMeanLp_rpow_eq_radialMean {p : ℝ} (hp : 0 < p) (r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMeanLp p r f ^ p = DiskHardySpace.radialMean p f r := by
  rw [diskIntegralMeanLp_eq_radialMean_rpow,
    ← Real.rpow_mul (DiskHardySpace.radialMean_nonneg p f r), one_div_mul_cancel hp.ne',
    Real.rpow_one]

private lemma circleAverage_norm_rpow_eq_radialMean (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = DiskHardySpace.radialMean p f r := by
  rw [DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp [circleMap, mul_comm (θ : ℂ) Complex.I]

private lemma polydiscRadialMean_one_eq_radialMean (p : ℝ) (f : (Fin 1 → ℂ) → ℂ)
    (r : Fin 1 → ℝ) :
    polydiscRadialMean p f r = DiskHardySpace.radialMean p (fun z ↦ f (fun _ ↦ z)) (r 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  rw [polydiscRadialMean_def, DiskHardySpace.radialMean_def, ← hmp.symm.integral_comp']
  congr 1; funext θ₀
  have hpt : polydiscRadialPoint r
      ((MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ₀) =
      fun _ : Fin 1 ↦ (r 0 : ℂ) * PolydiscHardyCore.circleChar θ₀ := by
    ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  rw [hpt]

namespace DiskHardySpace

/-- Nonnegativity of `‖f‖` on `DiskHardySpace p` for arbitrary `p : ℝ`. -/
theorem norm_nonneg_of_pos {p : ℝ} (f : DiskHardySpace p) : 0 ≤ ‖f‖ :=
  PolydiscHardy.norm_nonneg f.toPolydisc

/-- For `0 < p`, the `p`-th power of `‖f‖` on `DiskHardySpace p` equals the supremum of
`radialMean p f r` over `r ∈ [0, 1)`. -/
theorem norm_rpow_eq_iSup_of_pos {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p) :
    ‖f‖ ^ p = ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, radialMean p f r.val := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [norm_eq_toPolydisc, PolydiscHardy.norm_rpow_eq_iSup]
  let e : {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} ≃
      {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
    { toFun := fun r ↦ ⟨r.val 0, r.property 0⟩, invFun :=
        fun r ↦ ⟨fun _ ↦ r.val, fun _ ↦ r.property⟩
      left_inv := fun r ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }
  rw [← e.iSup_comp]; congr 1; funext r
  exact polydiscRadialMean_one_eq_radialMean p f.toPolydisc r.val

/-- For `0 < p`, every radial mean `radialMean p f r` on `[0, 1)` is bounded by `‖f‖ ^ p`. -/
theorem radialMean_le_norm_rpow_of_pos {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : radialMean p f r ≤ ‖f‖ ^ p := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact (polydiscRadialMean_one_eq_radialMean p f.toPolydisc (fun _ ↦ r)).symm.trans_le
    (PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc (r := fun _ ↦ r) (fun _ ↦ hr))

/-- For `0 < p`, if `radialMean p f r ≤ M ^ p` for all `r ∈ [0, 1)` with `0 ≤ M`, then
`‖f‖ ≤ M`. -/
theorem norm_le_of_forall_radialMean_le_of_pos {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → radialMean p f r ≤ M ^ p) :
    ‖f‖ ≤ M := by
  have hrpow : ‖f‖ ^ p ≤ M ^ p :=
      norm_rpow_eq_iSup_of_pos hp f ▸ ciSup_le fun r ↦ h r.val r.property
  calc ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg_of_pos f), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg_of_pos f) p) hrpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Pointwise interior growth bound on `DiskHardySpace p` for all `0 < p`. -/
theorem norm_apply_le_of_pos {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  simpa only [Fin.prod_univ_one, apply_eq_toPolydisc, norm_eq_toPolydisc] using
    PolydiscHardy.norm_apply_le f.toPolydisc (z := fun _ ↦ z) (mem_unitPolydisc_one_iff.mpr hz)

/-- Homogeneity of `‖·‖` on `DiskHardySpace p` under complex scalar multiplication for `0 < p`. -/
theorem norm_smul_of_pos {p : ℝ} (hp : 0 < p) (c : ℂ) (f : DiskHardySpace p) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact PolydiscHardy.norm_smul c f.toPolydisc

/-- Canonical embedding of `hf : MemDiskHardySpace f p` into `Complex.DiskHardySpace p`. -/
noncomputable def ofMemDiskHardySpace {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p) :
    DiskHardySpace p :=
  mkOfDifferentiableOn f hf.differentiableOn ((satisfiesHardyBound_iff p f).mpr <| by
    rcases hf.2.2 with ⟨M, hM0, hM⟩
    refine ⟨M ^ p, fun r hr ↦ ?_⟩
    rw [← diskIntegralMeanLp_rpow_eq_radialMean hf.pos r f]
    exact Real.rpow_le_rpow (diskIntegralMeanLp_nonneg p r f) (hM r hr) hf.pos.le)

@[simp]
theorem ofMemDiskHardySpace_apply_of_mem {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofMemDiskHardySpace hf z = f z :=
  mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem ofMemDiskHardySpace_apply_of_notMem {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofMemDiskHardySpace hf z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Two `MemDiskHardySpace` witnesses for functions agreeing on `Metric.ball 0 1` yield the same
element of `DiskHardySpace p`. -/
theorem ofMemDiskHardySpace_congr {p : ℝ} {f g : ℂ → ℂ} (hf : MemDiskHardySpace f p)
    (hg : MemDiskHardySpace g p) (hfg : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) :
    ofMemDiskHardySpace hf = ofMemDiskHardySpace hg :=
  ext fun z hz ↦ by
    rw [ofMemDiskHardySpace_apply_of_mem hf hz, ofMemDiskHardySpace_apply_of_mem hg hz, hfg z hz]

private lemma radialMean_ofMemDiskHardySpace {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialMean p (ofMemDiskHardySpace hf) r = radialMean p f r := by
  rw [radialMean_def, radialMean_def]
  congr 1; funext θ
  rw [ofMemDiskHardySpace_apply_of_mem hf (mul_circleChar_mem_ball hr.1 hr.2 θ)]

/-- Every circular $L^p$ mean on `[0, 1)` is bounded above by `‖ofMemDiskHardySpace hf‖`. -/
theorem diskIntegralMeanLp_le_norm_ofMemDiskHardySpace {p : ℝ} {f : ℂ → ℂ}
    (hf : MemDiskHardySpace f p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMeanLp p r f ≤ ‖ofMemDiskHardySpace hf‖ := by
  have hp : 0 < p := hf.pos
  have h1 : radialMean p (ofMemDiskHardySpace hf) r ≤ ‖ofMemDiskHardySpace hf‖ ^ p :=
    radialMean_le_norm_rpow_of_pos hp (ofMemDiskHardySpace hf) hr
  rw [radialMean_ofMemDiskHardySpace hf hr, ← diskIntegralMeanLp_rpow_eq_radialMean hp r f] at h1
  calc diskIntegralMeanLp p r f
      = (diskIntegralMeanLp p r f ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (diskIntegralMeanLp_nonneg p r f), mul_one_div_cancel hp.ne',
          Real.rpow_one]
    _ ≤ (‖ofMemDiskHardySpace hf‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (diskIntegralMeanLp_nonneg p r f) p) h1 (by positivity)
    _ = ‖ofMemDiskHardySpace hf‖ := by
        rw [← Real.rpow_mul (norm_nonneg_of_pos _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Uniform upper bound on `‖ofMemDiskHardySpace hf‖` from a bound on `diskIntegralMeanLp`. -/
theorem norm_ofMemDiskHardySpace_le_of_forall_le {p : ℝ} {f : ℂ → ℂ}
    (hf : MemDiskHardySpace f p) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r ∈ Set.Ico (0 : ℝ) 1, diskIntegralMeanLp p r f ≤ M) :
    ‖ofMemDiskHardySpace hf‖ ≤ M := by
  have hp : 0 < p := hf.pos
  refine norm_le_of_forall_radialMean_le_of_pos hp (ofMemDiskHardySpace hf) hM fun r hr ↦ ?_
  rw [radialMean_ofMemDiskHardySpace hf hr, ← diskIntegralMeanLp_rpow_eq_radialMean hp r f]
  exact Real.rpow_le_rpow (diskIntegralMeanLp_nonneg p r f) (h r hr) hp.le

/-- `‖ofMemDiskHardySpace hf‖` coincides with the classical supremum circular $L^p$ mean
`sSup ((fun r ↦ diskIntegralMeanLp p r f) '' Set.Ico 0 1)`. -/
theorem norm_ofMemDiskHardySpace_eq_sSup {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p) :
    ‖ofMemDiskHardySpace hf‖ = sSup ((fun r ↦ diskIntegralMeanLp p r f) '' Set.Ico 0 1) := by
  refine le_antisymm ?_ ?_
  · have hne : ((fun r ↦ diskIntegralMeanLp p r f) '' Set.Ico 0 1).Nonempty :=
      (Set.nonempty_Ico.mpr zero_lt_one).image _
    obtain ⟨M, _, hM⟩ := hf.2.2
    have hbdd : BddAbove ((fun r ↦ diskIntegralMeanLp p r f) '' Set.Ico 0 1) :=
      ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact hM r hr⟩
    refine norm_ofMemDiskHardySpace_le_of_forall_le hf ?_ fun r hr ↦ le_csSup hbdd ⟨r, hr, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨r, _, rfl⟩; exact diskIntegralMeanLp_nonneg p r f)
  · exact csSup_le ((Set.nonempty_Ico.mpr zero_lt_one).image _)
      (by rintro _ ⟨r, hr, rfl⟩; exact diskIntegralMeanLp_le_norm_ofMemDiskHardySpace hf hr)

/-- The `DiskHardySpace p` norm of a constant function $z \mapsto c$ is `‖c‖` for `0 < p`. -/
@[simp]
theorem norm_ofMemDiskHardySpace_const {p : ℝ} (hp : 0 < p) (c : ℂ)
    (hc : MemDiskHardySpace (fun _ ↦ c) p) :
    ‖ofMemDiskHardySpace hc‖ = ‖c‖ := by
  refine le_antisymm
    (norm_ofMemDiskHardySpace_le_of_forall_le hc (norm_nonneg c) fun r _ ↦
      (diskIntegralMeanLp_const hp r c).le) ?_
  exact (diskIntegralMeanLp_const hp 0 c).symm.trans_le
    (diskIntegralMeanLp_le_norm_ofMemDiskHardySpace hc ⟨le_rfl, zero_lt_one⟩)

/-- Scaling homogeneity of `‖ofMemDiskHardySpace ·‖` under complex multiplication for `0 < p`. -/
theorem norm_ofMemDiskHardySpace_smul {p : ℝ} (hp : 0 < p) (c : ℂ) {f : ℂ → ℂ}
    (hf : MemDiskHardySpace f p) (hcf : MemDiskHardySpace (fun z ↦ c * f z) p) :
    ‖ofMemDiskHardySpace hcf‖ = ‖c‖ * ‖ofMemDiskHardySpace hf‖ := by
  have heq : ofMemDiskHardySpace hcf = c • ofMemDiskHardySpace hf :=
    ext fun z hz ↦ by
      rw [ofMemDiskHardySpace_apply_of_mem hcf hz, smul_apply,
        ofMemDiskHardySpace_apply_of_mem hf hz]
  rw [heq, norm_smul_of_pos hp]

/-- `ofMemDiskHardySpace` recovers any `f : DiskHardySpace p` up to equality. -/
@[simp]
theorem ofMemDiskHardySpace_of_diskHardySpace {p : ℝ} (f : DiskHardySpace p)
    (hf : MemDiskHardySpace f p) :
    ofMemDiskHardySpace hf = f :=
  ext fun _ hz ↦ ofMemDiskHardySpace_apply_of_mem hf hz

end DiskHardySpace

/-- Monotonicity of `diskIntegralMeanLp p r f` in $r \in [0, 1)$ for holomorphic $f$ and $p > 0$. -/
theorem diskIntegralMeanLp_mono {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    diskIntegralMeanLp p r₁ f ≤ diskIntegralMeanLp p r₂ f := by
  rw [diskIntegralMeanLp_eq_radialMean_rpow, diskIntegralMeanLp_eq_radialMean_rpow]
  exact Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg p f r₁)
    (DiskHardySpace.radialMean_mono hp hf hr₁ hr₁₂ hr₂) (one_div_pos.mpr hp).le

private lemma diskIntegralMeanLp_radDil (p ρ r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMeanLp p r (fun z ↦ f ((ρ : ℂ) * z)) = diskIntegralMeanLp p (ρ * r) f := by
  rw [diskIntegralMeanLp_def, diskIntegralMeanLp_def]
  congr 3; ext θ; rw [Complex.ofReal_mul, mul_assoc]

/-- Radial dilations $z \mapsto f(\rho z)$ ($\rho \in [0, 1)$) preserve `MemDiskHardySpace · p`. -/
theorem memDiskHardySpace_radDil {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    MemDiskHardySpace (fun z ↦ f ((ρ : ℂ) * z)) p := by
  refine ⟨hf.differentiableOn.comp ((differentiable_const _).mul differentiable_id).differentiableOn
    fun z hz ↦ ?_, hf.pos, ‖DiskHardySpace.ofMemDiskHardySpace hf‖,
    DiskHardySpace.norm_nonneg_of_pos _, fun r hr ↦ ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1]
    exact (mul_le_of_le_one_right hρ.1 (mem_ball_zero_iff.mp hz).le).trans_lt hρ.2
  · rw [diskIntegralMeanLp_radDil]
    exact DiskHardySpace.diskIntegralMeanLp_le_norm_ofMemDiskHardySpace hf
      ⟨mul_nonneg hρ.1 hr.1, by nlinarith [hρ.1, hρ.2, hr.1, hr.2]⟩

/-- Radial dilation contractivity on `DiskHardySpace.ofMemDiskHardySpace` for $\rho \in [0, 1)$. -/
theorem DiskHardySpace.norm_ofMemDiskHardySpace_radDil_le {p : ℝ} {f : ℂ → ℂ}
    (hf : MemDiskHardySpace f p) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hfr : MemDiskHardySpace (fun z ↦ f ((ρ : ℂ) * z)) p) :
    ‖ofMemDiskHardySpace hfr‖ ≤ ‖ofMemDiskHardySpace hf‖ :=
  norm_ofMemDiskHardySpace_le_of_forall_le hfr (norm_nonneg_of_pos _) fun r hr ↦
    (diskIntegralMeanLp_radDil p ρ r f).trans_le
      (diskIntegralMeanLp_le_norm_ofMemDiskHardySpace hf
        ⟨mul_nonneg hρ.1 hr.1, by nlinarith [hρ.1, hρ.2, hr.1, hr.2]⟩)

private lemma diskIntegralMeanLp_two_diskFunction_le (x : TauCeti.HardySpace)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    diskIntegralMeanLp 2 r x.diskFunction ≤ ‖x‖ := by
  have hlim : Tendsto (fun t : ℝ ↦ DiskHardySpace.radialMean 2 x.diskFunction t)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖x‖ ^ 2)) :=
    x.tendsto_circleAverage_norm_sq_diskFunction.congr fun t ↦
      (Real.circleAverage_congr_sphere fun _ _ ↦ (Real.rpow_two _).symm).trans
        (circleAverage_norm_rpow_eq_radialMean 2 x.diskFunction t)
  have hle := Real.sqrt_le_sqrt (ge_of_tendsto hlim
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr.2) fun t ht ↦
      DiskHardySpace.radialMean_mono (by norm_num) x.differentiableOn_diskFunction
        hr.1 ht.1.le ht.2))
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, ← diskIntegralMeanLp_eq_radialMean_rpow]
    at hle

/-- The Poisson--Taylor extension `x.diskFunction` of `x : TauCeti.HardySpace` lies in $H^2$. -/
theorem memDiskHardySpace_diskFunction (x : TauCeti.HardySpace) :
    MemDiskHardySpace x.diskFunction 2 :=
  ⟨x.differentiableOn_diskFunction, by norm_num, ‖x‖, by positivity,
    fun _ hr ↦ diskIntegralMeanLp_two_diskFunction_le x hr⟩

/-- For every `x : TauCeti.HardySpace`, `‖ofMemDiskHardySpace (memDiskHardySpace_diskFunction x)‖`
equals `‖x‖`. -/
@[simp]
theorem DiskHardySpace.norm_ofMemDiskHardySpace_diskFunction (x : TauCeti.HardySpace) :
    ‖ofMemDiskHardySpace (memDiskHardySpace_diskFunction x)‖ = ‖x‖ := by
  refine le_antisymm (norm_ofMemDiskHardySpace_le_of_forall_le _ (norm_nonneg x) fun _ hr ↦
    diskIntegralMeanLp_two_diskFunction_le x hr) ?_
  have h1 := (Real.continuous_sqrt.tendsto (‖x‖ ^ 2)).comp
    x.tendsto_circleAverage_norm_sq_diskFunction
  rw [Real.sqrt_sq (by positivity)] at h1
  have hlim : Tendsto (fun r : ℝ ↦ diskIntegralMeanLp 2 r x.diskFunction) (𝓝[<] 1) (𝓝 ‖x‖) :=
    h1.congr fun r ↦ by
      dsimp only [Function.comp_def]
      rw [Real.sqrt_eq_rpow, diskIntegralMeanLp_eq_radialMean_rpow,
        ← circleAverage_norm_rpow_eq_radialMean,
        Real.circleAverage_congr_sphere fun _ _ ↦ (Real.rpow_two _).symm]
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
    diskIntegralMeanLp_le_norm_ofMemDiskHardySpace (memDiskHardySpace_diskFunction x)
      ⟨hr.1.le, hr.2⟩)

/-! ### 2. Pointwise Interior Growth and Polynomial Taylor-Coefficient Bounds -/

/-- **Pointwise interior growth bound for $H^p(\mathbb{D})$ ($0 < p < \infty$):**
`‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖DiskHardySpace.ofMemDiskHardySpace hf‖` for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_diskHardySpace {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖DiskHardySpace.ofMemDiskHardySpace hf‖ := by
  simpa only [DiskHardySpace.ofMemDiskHardySpace_apply_of_mem hf hz] using
    DiskHardySpace.norm_apply_le_of_pos hf.pos (DiskHardySpace.ofMemDiskHardySpace hf) hz

/-- Cauchy-integral Taylor-coefficient bound on `DiskHardySpace p` for `0 < p`. -/
theorem DiskHardySpace.norm_diskTaylorCoeff_le_of_radius {p : ℝ} (hp : 0 < p)
    (f : DiskHardySpace p) (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖diskTaylorCoeff f n‖ ≤ ((1 + r) / (1 - r)) ^ (1 / p) * r⁻¹ ^ n * ‖f‖ := by
  have hci := (f.differentiableOn.mono (closedBall_subset_ball hr1)
    ).circleIntegral_one_div_sub_pow_smul n (mem_ball_self hr0)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const hr0.le
    (f := fun z : ℂ ↦ (1 / (z - 0) ^ (n + 1)) • f z)
    (C := r⁻¹ ^ (n + 1) * (((1 + r) / (1 - r)) ^ (1 / p) * ‖f‖)) fun z hz ↦ by
      have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hzr, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (hzr ▸ norm_apply_le_of_pos hp f (by rw [mem_ball_zero_iff, hzr]; exact hr1))
        (pow_nonneg (inv_nonneg.mpr hr0.le) _)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : diskTaylorCoeff f n =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [diskTaylorCoeff_def, show ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z =
      ((2 * (Real.pi : ℂ) * Complex.I) / (n.factorial : ℂ)) * iteratedDeriv n f 0 by
      simpa [smul_eq_mul] using hci]; field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
    (by rw [pow_succ]; field_simp [Real.two_pi_pos.ne', hr0.ne'])

/-- Quantitative polynomial Taylor-coefficient bound for `f : DiskHardySpace p` (`0 < p`). -/
theorem DiskHardySpace.norm_diskTaylorCoeff_le {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p)
    (n : ℕ) :
    ‖diskTaylorCoeff f n‖ ≤
      ((4 : ℝ) ^ (1 / p) * Real.exp 1) * ((n : ℝ) + 1) ^ (1 / p) * ‖f‖ := by
  set m : ℝ := (n : ℝ) + 1
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  set r : ℝ := m / (m + 1)
  have hr0 : 0 < r := div_pos hm_pos (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hquot : (1 + r) / (1 - r) ≤ 4 * m := by
    rw [div_le_iff₀ (sub_pos.mpr hr1)]; dsimp [r]
    field_simp [show m + 1 ≠ 0 by linarith]; nlinarith
  have hr_inv : r⁻¹ ^ n ≤ Real.exp 1 := by
    rw [show r⁻¹ = 1 + 1 / m by dsimp [r]; field_simp]
    have hexp : 1 + 1 / m ≤ Real.exp (1 / m) := by linarith [Real.add_one_le_exp (1 / m)]
    refine (pow_le_pow_left₀ (by positivity) hexp n).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr ((by ring : (n : ℝ) * (1 / m) = (n : ℝ) / m).trans_le
      ((div_le_one hm_pos).mpr (by dsimp [m]; linarith)))
  refine (norm_diskTaylorCoeff_le_of_radius hp f n hr0 hr1).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow (div_nonneg (by linarith)
    (sub_pos.mpr hr1).le) hquot (one_div_pos.mpr hp).le) hr_inv (by positivity) (by positivity))
    (norm_nonneg_of_pos f)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hm_pos.le]; ring

/-- **Quantitative polynomial Taylor-coefficient bound for $H^p(\mathbb{D})$ ($0 < p < \infty$):**
`‖diskTaylorCoeff f n‖ ≤ (4 ^ (1 / p) * Real.exp 1) * (n + 1) ^ (1 / p) *
‖DiskHardySpace.ofMemDiskHardySpace hf‖`. -/
theorem norm_diskTaylorCoeff_le {p : ℝ} {f : ℂ → ℂ} (hf : MemDiskHardySpace f p) (n : ℕ) :
    ‖diskTaylorCoeff f n‖ ≤
      ((4 : ℝ) ^ (1 / p) * Real.exp 1) * ((n : ℝ) + 1) ^ (1 / p) *
        ‖DiskHardySpace.ofMemDiskHardySpace hf‖ := by
  have heq : diskTaylorCoeff f n = diskTaylorCoeff (DiskHardySpace.ofMemDiskHardySpace hf) n := by
    rw [diskTaylorCoeff_def, diskTaylorCoeff_def]
    congr 1
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦
        (DiskHardySpace.ofMemDiskHardySpace_apply_of_mem hf hz).symm)
  rw [heq]
  exact DiskHardySpace.norm_diskTaylorCoeff_le hf.pos (DiskHardySpace.ofMemDiskHardySpace hf) n

/-- **Uniform polynomial Taylor-coefficient bound for $H^p(\mathbb{D})$:**
there exists $C > 0$ depending only on $p$ such that every $f \in H^p(\mathbb{D})$ satisfies
`‖diskTaylorCoeff f n‖ ≤ C * (n + 1) ^ (1 / p) * ‖DiskHardySpace.ofMemDiskHardySpace hf‖`
for all $n \in \mathbb{N}$. -/
theorem exists_norm_diskTaylorCoeff_le (p : ℝ) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) (hf : MemDiskHardySpace f p) (n : ℕ),
      ‖diskTaylorCoeff f n‖ ≤
        C * ((n : ℝ) + 1) ^ (1 / p) * ‖DiskHardySpace.ofMemDiskHardySpace hf‖ :=
  ⟨(4 : ℝ) ^ (1 / p) * Real.exp 1, by positivity, fun _ hf n ↦ norm_diskTaylorCoeff_le hf n⟩

/-! ### 3. Hardy--Littlewood / Hedlund Weighted $\ell^2$ Taylor Inequality ($0 < p \le 2$) -/

private lemma taylorCoeffCLM_ofMemDiskHardySpace_two {φ : ℂ → ℂ} (hφ : MemDiskHardySpace φ 2)
    (n : ℕ) :
    DiskHardySpace.taylorCoeffCLM 2 n (DiskHardySpace.ofMemDiskHardySpace hφ) =
      diskTaylorCoeff φ n := by
  rw [DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, diskTaylorCoeff_def, div_eq_inv_mul]
  congr 1; exact Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun _ hz ↦
      DiskHardySpace.ofMemDiskHardySpace_apply_of_mem hφ hz)

/-- **Parseval's identity for `MemDiskHardySpace φ 2`:**
the squared moduli of `diskTaylorCoeff φ n` sum to `‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2`. -/
theorem parseval_diskTaylorCoeff_two {φ : ℂ → ℂ} (hφ : MemDiskHardySpace φ 2) :
    HasSum (fun n : ℕ ↦ ‖diskTaylorCoeff φ n‖ ^ 2)
      (‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2) := by
  simpa only [taylorCoeffCLM_ofMemDiskHardySpace_two hφ] using
    DiskHardySpace.parseval_diskHardySpace_two (DiskHardySpace.ofMemDiskHardySpace hφ)

private lemma ae_pos_lt_one_diskAreaMeasure :
    ∀ᵐ z : ℂ ∂diskAreaMeasure, 0 < ‖z‖ ∧ ‖z‖ < 1 := by
  have hne : ∀ᵐ z : ℂ ∂diskAreaMeasure, z ≠ 0 := by
    rw [ae_iff, diskAreaMeasure_def, smul_apply, smul_eq_mul,
      show {z : ℂ | ¬ z ≠ 0} = ({0} : Set ℂ) by ext z; simp,
      Measure.restrict_apply (measurableSet_singleton 0),
      Set.singleton_inter_of_mem (mem_ball_self zero_lt_one), measure_singleton, mul_zero]
  filter_upwards [hne, ae_norm_lt_one_diskAreaMeasure] with z hz0 hz1
  exact ⟨norm_pos_iff.mpr hz0, hz1⟩

private lemma hardySteinKernel_le_inv_mul_log {α ρ : ℝ} (hα : -1 < α)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    hardySteinKernel α ρ ≤ (α + 1)⁻¹ * Real.log (1 / ρ) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [hardySteinKernel_eq_div_integral hα hρ0 hρ1]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα1.le)
  have hint_lhs : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) / r) (Ioo ρ 1) volume :=
    (ContinuousOn.div (s := Icc ρ 1) ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
      fun _ _ ↦ Or.inr hα1.le) continuousOn_id fun r hr ↦
        (hρ0.trans_le hr.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo ρ 1) volume :=
    (ContinuousOn.inv₀ (s := Icc ρ 1) continuousOn_id fun r hr ↦
      (hρ0.trans_le hr.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← show ∫ r in Ioo ρ 1, r⁻¹ = Real.log (1 / ρ) by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hρ1.le, integral_inv_of_pos hρ0 zero_lt_one]]
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := hρ0.trans hr.1
  simpa only [one_div] using div_le_div_of_nonneg_right
    (Real.rpow_le_one (by nlinarith [hr.1, hr.2]) (by nlinarith [hr_pos]) hα1.le) hr_pos.le

private lemma stepA_hardyTwo_to_weightedBergman {q : ℝ} (hq : 2 < q) :
    let α : ℝ := q / 2 - 2
    ∃ C_A > 0, ∀ g : DiskHardySpace 2,
      Integrable (fun z ↦ ‖g z‖ ^ q * (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure ∧
      ∫ z, ‖g z‖ ^ q * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure ≤ C_A * ‖g‖ ^ q := by
  intro α
  have hα : -1 < α := by dsimp [α]; linarith
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  set K₁ : ℝ := ((8 / 9 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (q - 2) * (α + 1)⁻¹
  set c_α2 : ℝ := (3 * (2 : ℝ) ^ (α + 1)) / ((α + 1) * (α + 2))
  set K₂ : ℝ := c_α2 * (3 : ℝ) ^ ((q - 2) / 2)
  set K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le (by dsimp [K₁]; positivity) (le_max_left _ _)
  set C_A : ℝ := 1 / (α + 1) + (q ^ 2 / 4) * K
  refine ⟨C_A, by dsimp [C_A]; positivity, fun g ↦ ?_⟩
  have hlp_int : Integrable (fun z ↦ ‖deriv g z‖ ^ 2 * Real.log (1 / ‖z‖)) diskAreaMeasure := by
    simpa [sub_self, Real.rpow_zero, one_mul] using DiskHardySpace.integrable_littlewoodPaley g
  have hlp_le : ∫ z, ‖deriv g z‖ ^ 2 * Real.log (1 / ‖z‖) ∂diskAreaMeasure ≤ (1 / 2) * ‖g‖ ^ 2 := by
    have hid := DiskHardySpace.norm_rpow_eq_littlewoodPaley g
    simp only [Real.rpow_two, sub_self, Real.rpow_zero, one_mul,
      show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] at hid
    linarith [sq_nonneg ‖g 0‖]
  have hpt_ae : ∀ᵐ z : ℂ ∂diskAreaMeasure,
      ‖g z‖ ^ (q - 2) * ‖deriv g z‖ ^ 2 * hardySteinKernel α ‖z‖ ≤
        K * ‖g‖ ^ (q - 2) * (‖deriv g z‖ ^ 2 * Real.log (1 / ‖z‖)) := by
    filter_upwards [ae_pos_lt_one_diskAreaMeasure] with z ⟨hz0, hz1⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := Real.log_nonneg ((one_le_div hz0).mpr hz1.le)
    have hker_bd : ‖g z‖ ^ (q - 2) * hardySteinKernel α ‖z‖ ≤
        K * ‖g‖ ^ (q - 2) * Real.log (1 / ‖z‖) := by
      rcases lt_or_ge ‖z‖ (1 / 3) with hz_lo | hz_hi
      · have hgz : ‖g z‖ ≤ (8 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖g‖ :=
          (DiskHardySpace.norm_apply_le_two g hz_ball).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (by norm_num))
            (by positivity))
        have hgz_p :
            ‖g z‖ ^ (q - 2) ≤ ((8 / 9 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (q - 2) * ‖g‖ ^ (q - 2) :=
          (Real.rpow_le_rpow (norm_nonneg _) hgz hq2.le).trans_eq
            (Real.mul_rpow (by positivity) (by positivity))
        exact ((mul_le_mul hgz_p (hardySteinKernel_le_inv_mul_log hα hz0 hz1)
          (hardySteinKernel_nonneg hz0) (by positivity)).trans_eq (by dsimp [K₁]; ring)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity)) hlog_nn)
      · have h1mz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
        have hlog_le : Real.log (1 / ‖z‖) ≤ 3 * (1 - ‖z‖ ^ 2) := by
          have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz0)
          have h2 : 1 / ‖z‖ - 1 ≤ 3 * (1 - ‖z‖) := by
            rw [div_sub_one hz0.ne', div_le_iff₀ hz0]; nlinarith
          linarith [show 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 by nlinarith]
        have hker := hardySteinKernel_le hα hz_hi hz1
        rw [show Real.log (1 / ‖z‖) ^ (α + 2) =
          Real.log (1 / ‖z‖) ^ ((q - 2) / 2) * Real.log (1 / ‖z‖) by
            rw [show α + 2 = (q - 2) / 2 + 1 by dsimp [α]; ring,
              Real.rpow_add_one (Real.log_pos ((one_lt_div hz0).mpr hz1)).ne']] at hker
        have hgz_p : ‖g z‖ ^ (q - 2) ≤ (1 - ‖z‖ ^ 2) ^ (-(q - 2) / 2) * ‖g‖ ^ (q - 2) :=
          (Real.rpow_le_rpow (norm_nonneg _) (DiskHardySpace.norm_apply_le_two g hz_ball)
            hq2.le).trans_eq (by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1mz.le]
              congr 2; ring)
        have hlog_p : Real.log (1 / ‖z‖) ^ ((q - 2) / 2) ≤
            (3 : ℝ) ^ ((q - 2) / 2) * (1 - ‖z‖ ^ 2) ^ ((q - 2) / 2) :=
          (Real.rpow_le_rpow hlog_nn hlog_le (by positivity)).trans_eq
            (Real.mul_rpow (by norm_num) h1mz.le)
        have hprod : ‖g z‖ ^ (q - 2) * Real.log (1 / ‖z‖) ^ ((q - 2) / 2) ≤
            (3 : ℝ) ^ ((q - 2) / 2) * ‖g‖ ^ (q - 2) :=
          (mul_le_mul hgz_p hlog_p (by positivity) (by positivity)).trans_eq (by
            have hc : (1 - ‖z‖ ^ 2) ^ (-(q - 2) / 2) * (1 - ‖z‖ ^ 2) ^ ((q - 2) / 2) = 1 := by
              rw [← Real.rpow_add h1mz, neg_div, neg_add_cancel, Real.rpow_zero]
            linear_combination (3 : ℝ) ^ ((q - 2) / 2) * ‖g‖ ^ (q - 2) * hc)
        calc ‖g z‖ ^ (q - 2) * hardySteinKernel α ‖z‖
            ≤ c_α2 * (‖g z‖ ^ (q - 2) * Real.log (1 / ‖z‖) ^ ((q - 2) / 2)) *
                Real.log (1 / ‖z‖) := by
              refine (mul_le_mul_of_nonneg_left hker (by positivity)).trans_eq
                (by dsimp [c_α2]; ring)
          _ ≤ K₂ * ‖g‖ ^ (q - 2) * Real.log (1 / ‖z‖) := by
              refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod
                (by dsimp [c_α2]; positivity)) hlog_nn).trans_eq (by dsimp [K₂]; ring)
          _ ≤ K * ‖g‖ ^ (q - 2) * Real.log (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (by positivity)) hlog_nn
    exact (by ring : ‖g z‖ ^ (q - 2) * ‖deriv g z‖ ^ 2 * hardySteinKernel α ‖z‖ =
      ‖deriv g z‖ ^ 2 * (‖g z‖ ^ (q - 2) * hardySteinKernel α ‖z‖)).trans_le
      ((mul_le_mul_of_nonneg_left hker_bd (sq_nonneg _)).trans_eq (by ring))
  have hlint_rhs : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ (q - 2) * ‖deriv g z‖ ^ 2 *
      hardySteinKernel α ‖z‖) ∂diskAreaMeasure ≤ ENNReal.ofReal ((K / 2) * ‖g‖ ^ q) := by
    refine (lintegral_mono_ae (hpt_ae.mono fun _ hz ↦ ENNReal.ofReal_le_ofReal hz)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hlp_int.const_mul _)
      (ae_pos_lt_one_diskAreaMeasure.mono fun z ⟨hz0, hz1⟩ ↦ mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (Real.log_nonneg ((one_le_div hz0).mpr hz1.le)))),
      integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hlp_le (by positivity)).trans_eq ?_)
    have hpow : ‖g‖ ^ (q - 2) * ‖g‖ ^ (2 : ℝ) = ‖g‖ ^ q := by
      rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ ‖g‖) with hg0 | hg_pos
      · rw [← hg0, Real.zero_rpow hq2.ne', zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add hg_pos]; congr 1; ring
    rw [← Real.rpow_two]; linear_combination (K / 2) * hpow
  have hg0_le : ‖g 0‖ₑ ^ q ≤ ENNReal.ofReal (‖g‖ ^ q) := by
    have h0 : ‖g 0‖ ≤ ‖g‖ := by
      simpa using DiskHardySpace.norm_apply_le_two g (mem_ball_self zero_lt_one)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h0 (by positivity))
  have hlint_tot : ∫⁻ z, ‖g z‖ₑ ^ q ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal (C_A * ‖g‖ ^ q) := by
    rw [lintegral_weightedDiskAreaMeasure_eq_hardySteinKernel g.differentiableOn (by linarith) hα]
    refine (by gcongr : _ ≤ ENNReal.ofReal (1 / (α + 1)) * ENNReal.ofReal (‖g‖ ^ q) +
      ENNReal.ofReal (q ^ 2 / 2) * ENNReal.ofReal ((K / 2) * ‖g‖ ^ q)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp [C_A]; ring
  have heq_lint : ∀ z, ‖‖g z‖ ^ q‖ₑ = ‖g z‖ₑ ^ q := fun z ↦ by
    rw [← ofReal_norm (‖g z‖ ^ q), Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
  have hint_wt : Integrable (fun z ↦ ‖g z‖ ^ q) (weightedDiskAreaMeasure α) :=
    ⟨aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (g.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by positivity)),
      by rw [HasFiniteIntegral, lintegral_congr heq_lint]
         exact hlint_tot.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨((integrable_weightedDiskAreaMeasure_iff (α := α)).mp hint_wt).congr
    (Eventually.of_forall fun _ ↦ by dsimp; rw [mul_comm]), ?_⟩
  rw [(integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; rw [mul_comm])).trans
    (integral_weightedDiskAreaMeasure_eq α (fun z ↦ ‖g z‖ ^ q)).symm]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_wt (Eventually.of_forall fun _ ↦ by positivity),
    lintegral_congr fun z ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]]
  exact hlint_tot

private lemma tendsto_one_sub_div_add_two_local {a : ℝ} (ha : a < 1) :
    (∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1) ∧
      Tendsto (fun k : ℕ ↦ 1 - (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hmem : ∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1 := fun k ↦ by
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ha) hgt1],
      by linarith [div_pos (sub_pos.mpr ha) (zero_lt_one.trans hgt1)]⟩
  refine ⟨hmem, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hmem k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - a))

private lemma stepB_uniform {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    let α : ℝ := 2 / p - 2
    ∃ C_A > 0, ∀ φ : ℂ → ℂ, ∀ hφ : MemDiskHardySpace φ p, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure ∧
      ∫ z, ‖φ ((ρ : ℂ) * z)‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure ≤
        C_A * ‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2 := by
  intro α
  set q : ℝ := 4 / p
  have hq : 2 < q := by dsimp [q]; rw [lt_div_iff₀ hp₀]; linarith
  have hα : -1 < α := by have := (one_lt_div hp₀).mpr hp₂; dsimp [α]; linarith
  let _ : Fact (-1 < α) := ⟨hα⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨C_A, hCA_pos, hCA⟩ := stepA_hardyTwo_to_weightedBergman hq
  rw [show q / 2 - 2 = α by dsimp [q, α]; ring] at hCA
  refine ⟨C_A, hCA_pos, fun φ hφ ρ ⟨hρ0, hρ1⟩ ↦ ?_⟩
  set φ_ρ : ℂ → ℂ := fun z ↦ φ ((ρ : ℂ) * z)
  have hmul_cb : ∀ z ∈ ball (0 : ℂ) 1, (ρ : ℂ) * z ∈ closedBall (0 : ℂ) ρ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le (mem_ball_zero_iff.mp hz).le
  have hφρ_diff : DifferentiableOn ℂ φ_ρ (ball (0 : ℂ) 1) :=
    hφ.differentiableOn.comp ((differentiable_const _).mul differentiable_id).differentiableOn
      fun z hz ↦ closedBall_subset_ball hρ1 (hmul_cb z hz)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hφ.differentiableOn.continuousOn.mono (closedBall_subset_ball hρ1))
  set M_ρ : ℝ := max M₀ 0
  have hφρ_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ_ρ z‖ ≤ M_ρ := fun z hz ↦
    (hM₀ _ (hmul_cb z hz)).trans (le_max_left _ _)
  have hint_φρ : Integrable (fun z ↦ ‖φ_ρ z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ α) diskAreaMeasure := by
    refine ((integrable_one_sub_norm_sq_rpow_diskAreaMeasure α).const_mul (M_ρ ^ 2)).mono'
      (aestronglyMeasurable_diskAreaMeasure_of_continuousOn ((hφρ_diff.continuousOn.norm.pow 2).mul
        ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).rpow_const fun z hz ↦ Or.inl
          (by dsimp; exact (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z] :
            0 < 1 - ‖z‖ ^ 2).ne')))) ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    have h1mz : 0 ≤ (1 - ‖z‖ ^ 2) ^ α :=
      Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) α
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h1mz)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hφρ_le z hz) 2) h1mz
  refine ⟨hint_φρ, ?_⟩
  by_cases hall : ∀ z ∈ ball (0 : ℂ) 1, φ_ρ z = 0
  · rw [integral_eq_zero_of_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      change ‖φ_ρ z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ α = 0
      rw [hall z hz, norm_zero, zero_pow two_ne_zero, zero_mul])]
    positivity
  · push Not at hall; rcases hall with ⟨z₀, hz₀, hφz₀⟩
    have hFn_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) φ_ρ :=
      isBoundedHolomorphicOn_iff.mpr ⟨hφρ_diff, M_ρ, le_max_right _ _, hφρ_le⟩
    let Fn : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hFn_bh
    have hFn_ne : Fn ≠ 0 := fun h0 ↦ hφz₀ (by
      have hev : Fn.val ⟨z₀, hz₀⟩ = 0 := by rw [h0]; rfl
      rwa [coe_toHInftyBanachAlg_apply] at hev)
    obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ := exists_blaschke_mul_nonvanishing hFn_ne
    set ψ : ℂ → ℂ := bcfZeroExtend Gn.val
    have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_bcfZeroExtend Gn).1
    have hψ_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        DiskHardySpace.radialMean p ψ r ≤ ‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ p :=
      fun r hr ↦ by
        set μ := PolydiscHardyCore.unitCircleMeasure
        have hvol_eq : (volume : Measure UnitAddCircle) = μ := by
          dsimp [μ]; rw [PolydiscHardyCore.unitCircleMeasure_def]
          simp [AddCircle.volume_eq_smul_haarAddCircle]
        have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
        have hae_G := fatouRadialLimitProperty Gn
        rw [hvol_eq] at hae_B hae_G
        obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two_local hr.2
        set sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
        have hchar_eq : ∀ t : AddCircle (1 : ℝ),
            PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) := fun t ↦ by
          rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_apply, one_zsmul]
        have hae_lim : ∀ᵐ t ∂μ, Tendsto (fun k ↦
            ‖ψ ((sSeq k : ℂ) * PolydiscHardyCore.circleChar t)‖ ^ p) atTop
            (𝓝 (‖φ ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖ ^ p)) := by
          filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
          have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
          have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
          have hFn_cont : ContinuousAt φ_ρ (AddCircle.toCircle t : ℂ) :=
            (hφ.differentiableOn.analyticAt (isOpen_ball.mem_nhds
              (hchar_eq t ▸ mul_circleChar_mem_ball hρ0.le hρ1 t))).continuousAt.comp
              (continuous_const.mul continuous_id).continuousAt
          have htF := (continuous_norm.tendsto _).comp
            ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh hFn_cont).comp
              hs_tend)
          have hprod' : Tendsto (fun k ↦
              ‖bcfZeroExtend Fn.val ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
              atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
            have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 :=
              hchar_eq t ▸ mul_circleChar_mem_ball (hr.1.trans (hs_mem k).1.le) (hs_mem k).2 t
            dsimp only [Function.comp_def]
            rw [← norm_mul, bcfZeroExtend_of_mem Bn.val hm, bcfZeroExtend_of_mem Gn.val hm,
              bcfZeroExtend_of_mem Fn.val hm, hFn_eq]; rfl
          have hLG_eq : ‖LG‖ = ‖φ ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖ := by
            rw [hchar_eq]; exact tendsto_nhds_unique hprod' htF
          simpa [Function.comp_def, ← hchar_eq, hLG_eq, ψ] using
            ((Real.continuous_rpow_const hp₀.le).tendsto ‖LG‖).comp htG'
        have hdct : Tendsto (fun k ↦ DiskHardySpace.radialMean p ψ (sSeq k)) atTop
            (𝓝 (DiskHardySpace.radialMean p φ ρ)) := by
          simp only [DiskHardySpace.radialMean_def]
          exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p)
            (fun k ↦ ((hψ_diff.continuousOn.comp_continuous
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
              (mul_circleChar_mem_ball (hr.1.trans (hs_mem k).1.le)
                (hs_mem k).2)).norm.rpow_const
              fun _ ↦ Or.inr hp₀.le).aestronglyMeasurable) (integrable_const _)
            (fun _ ↦ Eventually.of_forall fun _ ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
              exact Real.rpow_le_rpow (norm_nonneg _) (norm_bcfZeroExtend_le_norm Gn _) hp₀.le)
            hae_lim
        exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
          DiskHardySpace.radialMean_mono hp₀ hψ_diff hr.1 (hs_mem k).1.le (hs_mem k).2)).trans
          ((diskIntegralMeanLp_rpow_eq_radialMean hp₀ ρ φ).symm.trans_le
            (Real.rpow_le_rpow (diskIntegralMeanLp_nonneg p ρ φ)
              (DiskHardySpace.diskIntegralMeanLp_le_norm_ofMemDiskHardySpace hφ ⟨hρ0.le, hρ1⟩)
              hp₀.le))
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
      hψ_diff (by
        rintro ⟨z, hz, hz0⟩; dsimp only [ψ] at hz0
        rw [bcfZeroExtend_of_mem Gn.val hz] at hz0; exact hGn_nz ⟨z, hz⟩ hz0)
    set g₀ : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * L z)
    have hg₀_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖g₀ z‖ = ‖ψ z‖ ^ (p / 2) := fun z hz ↦ by
      have hψ_norm : ‖ψ z‖ = Real.exp (L z).re := by
        rw [← show Complex.exp (L z) = ψ z from hL_exp hz, Complex.norm_exp]
      dsimp [g₀]; rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hψ_norm, ← Real.exp_mul, mul_comm]
    have hg₀_mean_eq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        DiskHardySpace.radialMean 2 g₀ r = DiskHardySpace.radialMean p ψ r := fun r hr ↦ by
      rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]; congr 1; ext t
      rw [hg₀_norm _ (mul_circleChar_mem_ball hr.1 hr.2 t), ← Real.rpow_mul (norm_nonneg _),
        div_mul_cancel₀ p two_ne_zero]
    let g : DiskHardySpace 2 := DiskHardySpace.mkOfDifferentiableOn g₀
      ((hL_diff.const_mul _).cexp) ((DiskHardySpace.satisfiesHardyBound_iff 2 g₀).mpr
        ⟨‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ p,
          fun r hr ↦ (hg₀_mean_eq r hr).trans_le (hψ_mean r hr)⟩)
    have hg_norm_le : ‖g‖ ^ q ≤ ‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2 := by
      have h1 : ‖g‖ ≤ (‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ p) ^ (1 / 2 : ℝ) := by
        refine DiskHardySpace.norm_le_of_forall_radialMean_le g
          (Real.rpow_nonneg (Real.rpow_nonneg (DiskHardySpace.norm_nonneg_of_pos _) p) _)
          fun r hr ↦ ?_
        have hm_eq : DiskHardySpace.radialMean 2 g r = DiskHardySpace.radialMean 2 g₀ r := by
          rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]; congr 1; ext t
          rw [show g ((r : ℂ) * PolydiscHardyCore.circleChar t) =
            g₀ ((r : ℂ) * PolydiscHardyCore.circleChar t) from
              DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
                (mul_circleChar_mem_ball hr.1 hr.2 t)]
        rw [hm_eq, hg₀_mean_eq r hr,
          ← Real.rpow_mul (Real.rpow_nonneg (DiskHardySpace.norm_nonneg_of_pos _) p),
          one_div_mul_cancel two_ne_zero, Real.rpow_one]
        exact hψ_mean r hr
      refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul (Real.rpow_nonneg (DiskHardySpace.norm_nonneg_of_pos _) p),
        ← Real.rpow_mul (DiskHardySpace.norm_nonneg_of_pos _),
        show p * (1 / 2 * q) = 2 by dsimp [q]; field_simp [hp₀.ne']; ring, Real.rpow_two]
    have hpt_le : ∀ z ∈ ball (0 : ℂ) 1, ‖φ_ρ z‖ ^ 2 ≤ ‖g z‖ ^ q := fun z hz ↦ by
      have hφ_eq : φ_ρ z = Bn.val ⟨z, hz⟩ * Gn.val ⟨z, hz⟩ := by
        have h1 : Fn.val ⟨z, hz⟩ = Bn.val ⟨z, hz⟩ * Gn.val ⟨z, hz⟩ := by rw [hFn_eq]; rfl
        rwa [coe_toHInftyBanachAlg_apply] at h1
      have hB_le : ‖Bn.val ⟨z, hz⟩‖ ≤ 1 := by
        simpa only [bcfZeroExtend_of_mem Bn.val hz] using
          (norm_bcfZeroExtend_le_norm Bn z).trans hBn_bl.isInnerElement.norm_le_one
      have hφ_ψ : ‖φ_ρ z‖ ≤ ‖ψ z‖ := by
        rw [hφ_eq, norm_mul, show ψ z = Gn.val ⟨z, hz⟩ from bcfZeroExtend_of_mem Gn.val hz]
        exact mul_le_of_le_one_left (norm_nonneg _) hB_le
      rw [show ‖g z‖ ^ q = ‖ψ z‖ ^ 2 by
        rw [show g z = g₀ z from DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
          hg₀_norm z hz, ← Real.rpow_mul (norm_nonneg _),
          show p / 2 * q = 2 by dsimp [q]; field_simp [hp₀.ne']; ring, Real.rpow_two]]
      exact pow_le_pow_left₀ (norm_nonneg _) hφ_ψ 2
    obtain ⟨hint_g, hbd_g⟩ := hCA g
    exact ((integral_mono_ae hint_φρ hint_g (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
      mul_le_mul_of_nonneg_right (hpt_le z hz)
        (Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) α))).trans
      hbd_g).trans (mul_le_mul_of_nonneg_left hg_norm_le hCA_pos.le)

private lemma iteratedDeriv_comp_const_mul_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ φ ((t : ℂ) * z)) 0 = (t : ℂ) ^ n * iteratedDeriv n φ 0 := by
  have h1t : (1 : ℝ) < 1 / t := (one_lt_div ht0).mpr ht1
  have hall : ∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) (1 / t),
      iteratedDeriv k (fun w : ℂ ↦ φ ((t : ℂ) * w)) z =
        (t : ℂ) ^ k * iteratedDeriv k φ ((t : ℂ) * z) := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
        intro z hz; rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : (iteratedDeriv k fun w : ℂ ↦ φ ((t : ℂ) * w)) =ᶠ[𝓝 z]
            fun w : ℂ ↦ (t : ℂ) ^ k * iteratedDeriv k φ ((t : ℂ) * w) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
        have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact (lt_div_iff₀' ht0).mp (mem_ball_zero_iff.mp hz)
        have han : AnalyticAt ℂ (iteratedDeriv k φ) ((t : ℂ) * z) := by
          have ha : AnalyticAt ℂ φ ((t : ℂ) * z) := hφ.analyticAt (isOpen_ball.mem_nhds htz)
          clear hφ hz htz hev ht0 ht1 h1t ih
          induction k generalizing φ with
          | zero => simpa using ha
          | succ m ihm =>
            rw [iteratedDeriv_succ']
            exact ihm ha.deriv
        have hg : HasDerivAt (fun w : ℂ ↦ iteratedDeriv k φ ((t : ℂ) * w))
            (deriv (iteratedDeriv k φ) ((t : ℂ) * z) * (t : ℂ)) z :=
          han.differentiableAt.hasDerivAt.comp z
            (((hasDerivAt_id z).const_mul (t : ℂ)).congr_deriv (mul_one _))
        rw [hev.deriv_eq, (hg.const_mul ((t : ℂ) ^ k)).deriv, pow_succ]; ring
  simpa using hall n 0 (mem_ball_self (zero_lt_one.trans h1t))

private lemma circleAverage_radDil_parseval_ge {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {ρ r : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) * r ^ (2 * n) ≤
      Real.circleAverage (fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ 2) 0 r := by
  set t : ℝ := ρ * r
  have ht0 : 0 < t := mul_pos hρ0 hr0
  have ht1 : t < 1 := by dsimp [t]; nlinarith
  set G : ℂ → ℂ := fun z ↦ φ ((t : ℂ) * z)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    hφ.comp ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact (mul_le_of_le_one_right ht0.le (mem_ball_zero_iff.mp hz).le).trans_lt ht1
  have hG_mean : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      DiskHardySpace.radialMean 2 G u ≤ DiskHardySpace.radialMean 2 φ t := fun u hu ↦ by
    have heq : DiskHardySpace.radialMean 2 G u = DiskHardySpace.radialMean 2 φ (t * u) := by
      rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
      congr 1; ext θ; dsimp [G, t]; simp only [Complex.ofReal_mul, mul_assoc]
    exact heq.trans_le (DiskHardySpace.radialMean_mono (by norm_num) hφ (mul_nonneg ht0.le hu.1)
      (mul_le_of_le_one_right ht0.le hu.2.le) ht1)
  let h_t : DiskHardySpace 2 := DiskHardySpace.mkOfDifferentiableOn G hG_diff
    ((DiskHardySpace.satisfiesHardyBound_iff 2 G).mpr ⟨DiskHardySpace.radialMean 2 φ t, hG_mean⟩)
  have hnorm_sq : ‖h_t‖ ^ 2 ≤ Real.circleAverage (fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ 2) 0 r := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ (2 : ℝ))
        (fun _ _ ↦ (Real.rpow_two _).symm), circleAverage_norm_rpow_eq_radialMean,
      show DiskHardySpace.radialMean 2 (fun z ↦ φ ((ρ : ℂ) * z)) r =
        DiskHardySpace.radialMean 2 φ t by
          rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
          congr 1; ext θ; dsimp [t]; simp only [Complex.ofReal_mul, mul_assoc]]
    have hle : ‖h_t‖ ≤ Real.sqrt (DiskHardySpace.radialMean 2 φ t) := by
      refine DiskHardySpace.norm_le_of_forall_radialMean_le h_t (Real.sqrt_nonneg _) fun u hu ↦ ?_
      rw [Real.rpow_two, Real.sq_sqrt (DiskHardySpace.radialMean_nonneg 2 φ t)]
      refine (show DiskHardySpace.radialMean 2 h_t u = DiskHardySpace.radialMean 2 G u by
        rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]; congr 1; ext θ
        rw [show h_t ((u : ℂ) * PolydiscHardyCore.circleChar θ) =
          G ((u : ℂ) * PolydiscHardyCore.circleChar θ) from
            DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
              (mul_circleChar_mem_ball hu.1 hu.2 θ)]).trans_le (hG_mean u hu)
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq
      (Real.sq_sqrt (DiskHardySpace.radialMean_nonneg 2 φ t))
  have hcoeff : ∀ n : ℕ, ‖DiskHardySpace.taylorCoeffCLM 2 n h_t‖ ^ 2 =
      ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) * r ^ (2 * n) := fun n ↦ by
    have heq : DiskHardySpace.taylorCoeffCLM 2 n h_t = (t : ℂ) ^ n * diskTaylorCoeff φ n := by
      rw [DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, diskTaylorCoeff_def,
        Filter.EventuallyEq.iteratedDeriv_eq n
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun _ hz ↦
            DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz),
        iteratedDeriv_comp_const_mul_zero hφ ht0 ht1 n]; ring
    rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]; dsimp [t]; ring
  have hparseval := DiskHardySpace.parseval_diskHardySpace_two h_t
  exact ((Finset.sum_congr rfl fun n _ ↦ (hcoeff n).symm).trans_le
    (hparseval.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)).trans
    (hparseval.tsum_eq.trans_le hnorm_sq)

private lemma integrableOn_radial_monomial_weight {α : ℝ} (hα : -1 < α) (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hbase : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume := by
    simpa only [Real.circleAverage_const, mul_one] using
      integrableOn_radial_circleAverage_weighted
        (integrable_const (1 : ℝ) (μ := weightedDiskAreaMeasure α))
  refine hbase.mono' (((continuousOn_const.mul (continuousOn_id.pow _)).mul
    ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun r hr ↦
      Or.inl (by dsimp at *; nlinarith [hr.1, hr.2]))).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, hr1⟩
  have h1mr : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h1mr)]
  refine mul_le_mul_of_nonneg_right ?_ h1mr
  have hrpow : r ^ (2 * n + 1) ≤ r := by
    rw [pow_succ]; exact mul_le_of_le_one_left hr0.le (pow_le_one₀ hr0.le hr1.le)
  linarith

private lemma radial_beta_lower_bound {α : ℝ} (hα : -1 < α) :
    let s : ℝ := (α + 1) / 2
    ∃ c_B > 0, ∀ n : ℕ, c_B * (1 + (n : ℝ) ^ 2) ^ (-s) ≤
      ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α := by
  intro s
  have hs_pos : 0 < s := by dsimp [s]; linarith
  set c_α : ℝ := min ((8 : ℝ) ^ (-α)) ((2 : ℝ) ^ (-α))
  have hcα_pos : 0 < c_α := lt_min (by positivity) (by positivity)
  set c_B : ℝ := (3 / 32) * c_α * (2 : ℝ) ^ (-s)
  refine ⟨c_B, by dsimp [c_B]; positivity, fun n ↦ ?_⟩
  set m : ℝ := (n : ℝ) + 1
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  set a : ℝ := 1 - 1 / (4 * m)
  set b : ℝ := 1 - 1 / (8 * m)
  have hinv4 : 1 / (4 * m) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv8 : 1 / (8 * m) ≤ 1 / (4 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have ha_ge : 3 / 4 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb_lt1 : b < 1 := by dsimp [b]; linarith [show 0 < 1 / (8 * m) by positivity]
  have hsub_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hb_lt1⟩
  have hpt_Icc : ∀ r ∈ Icc a b,
      (3 / 4) * c_α * m ^ (-α) ≤ 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α := fun r ⟨hra, hrb⟩ ↦ by
    have hr_pos : 0 < r := by linarith
    have hr1 : r < 1 := hrb.trans_lt hb_lt1
    have hbern : 1 / 2 ≤ a ^ (2 * n) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (4 * m))) (2 * n)
      have h2 : (1 / 2 : ℝ) ≤ 1 + ((2 * n : ℕ) : ℝ) * -(1 / (4 * m)) := by
        push_cast; rw [mul_neg, ← sub_eq_add_neg, mul_one_div]
        have hq : 2 * (n : ℝ) / (4 * m) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp [m]; linarith
        linarith
      simpa only [a, sub_eq_add_neg] using h2.trans h1
    have hrpow_ge : 3 / 4 ≤ 2 * r ^ (2 * n + 1) := by
      have hmul : (1 / 2) * (3 / 4 : ℝ) ≤ r ^ (2 * n) * r :=
        mul_le_mul (hbern.trans (pow_le_pow_left₀ (by linarith) hra _)) (ha_ge.trans hra)
          (by norm_num) (pow_nonneg hr_pos.le _)
      rw [pow_succ]; linarith
    have h1mr_lo : 1 / (8 * m) ≤ 1 - r ^ 2 := by dsimp [b] at hrb; nlinarith
    have h1mr_hi : 1 - r ^ 2 ≤ 1 / (2 * m) := by
      have hp : (1 - r) * (1 + r) ≤ (1 / (4 * m)) * 2 :=
        mul_le_mul (by dsimp [a] at hra; linarith) (by linarith) (by linarith) (by positivity)
      have hsub : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      have hdiv2 : (1 / (4 * m)) * 2 = 1 / (2 * m) := by
        rw [div_mul_eq_mul_div, one_mul]; field_simp; ring
      linarith
    have hrpow_inv : ∀ k : ℝ, 0 < k → k ^ (-α) * m ^ (-α) = (1 / (k * m)) ^ α := fun k hk ↦ by
      rw [one_div, mul_inv, Real.mul_rpow (inv_nonneg.mpr hk.le) (inv_nonneg.mpr hm_pos.le),
        Real.inv_rpow hk.le, Real.inv_rpow hm_pos.le, Real.rpow_neg hk.le, Real.rpow_neg hm_pos.le]
    have hwt_ge : c_α * m ^ (-α) ≤ (1 - r ^ 2) ^ α := by
      rcases le_or_gt 0 α with hα0 | hα0
      · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
          (hrpow_inv 8 (by norm_num))).trans (Real.rpow_le_rpow (by positivity) h1mr_lo hα0)
      · exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (hrpow_inv 2 zero_lt_two)).trans (Real.rpow_le_rpow_of_nonpos
          (by linarith [h1mr_lo, show 0 < 1 / (8 * m) by positivity]) h1mr_hi hα0.le)
    have hmul_eq : (3 / 4) * c_α * m ^ (-α) = (3 / 4) * (c_α * m ^ (-α)) := by ring
    exact hmul_eq.trans_le (mul_le_mul hrpow_ge hwt_ge (by positivity) (by positivity))
  have hint_Ioo := integrableOn_radial_monomial_weight hα n
  have hconst_int := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (hint_Ioo.mono_set hsub_Ioo) measurableSet_Icc hpt_Icc
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] at hconst_int
  have hset_ge := hconst_int.trans (setIntegral_mono_set hint_Ioo
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) α)) hsub_Ioo.eventuallySubset)
  have hm_pow : (b - a) * ((3 / 4) * c_α * m ^ (-α)) = (3 / 32) * c_α * (m ^ 2) ^ (-s) := by
    have hba : b - a = 1 / (8 * m) := by dsimp [a, b]; field_simp; ring
    have hmp : m⁻¹ * m ^ (-α) = (m ^ 2) ^ (-s) := by
      rw [← Real.rpow_neg_one m, ← Real.rpow_add hm_pos, ← Real.rpow_natCast m 2,
        Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le]; congr 1; dsimp [s]; ring
    rw [hba, show (1 / (8 * m)) * ((3 / 4) * c_α * m ^ (-α)) =
      (3 / 32) * c_α * (m⁻¹ * m ^ (-α)) by field_simp; ring, hmp]
  rw [hm_pow] at hset_ge; refine le_trans ?_ hset_ge
  have hm_sq : m ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by dsimp [m]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hpow_ge : (2 : ℝ) ^ (-s) * (1 + (n : ℝ) ^ 2) ^ (-s) ≤ (m ^ 2) ^ (-s) := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hm_sq (neg_nonpos.mpr hs_pos.le)
  exact ((by dsimp [c_B]; ring : c_B * (1 + (n : ℝ) ^ 2) ^ (-s) =
    (3 / 32) * c_α * ((2 : ℝ) ^ (-s) * (1 + (n : ℝ) ^ 2) ^ (-s))).trans_le
    (mul_le_mul_of_nonneg_left hpow_ge (by positivity)))

private lemma setIntegral_sum_range {μ : Measure ℝ} {S : Set ℝ} {N : ℕ} {F : ℕ → ℝ → ℝ}
    (hF : ∀ n < N, IntegrableOn (F n) S μ) :
    IntegrableOn (fun r ↦ ∑ n ∈ Finset.range N, F n r) S μ ∧
      (∫ r in S, ∑ n ∈ Finset.range N, F n r ∂μ) =
        ∑ n ∈ Finset.range N, ∫ r in S, F n r ∂μ := by
  induction N with
  | zero => simp
  | succ k ih =>
      obtain ⟨hint_k, heq_k⟩ := ih fun n hn ↦ hF n (Nat.lt_succ_of_lt hn)
      have hk := hF k (Nat.lt_succ_self k)
      simp_rw [Finset.sum_range_succ]
      exact ⟨hint_k.add hk, (integral_add hint_k hk).trans (by rw [heq_k])⟩

/-- **Hardy--Littlewood / Hedlund Weighted $\ell^2$ Taylor--Sobolev Inequality ($0 < p \le 2$):**
for $0 < p \le 2$ and $s = 1/p - 1/2$, there exists $C > 0$ depending only on $p$ such that every
$\varphi \in H^p(\mathbb{D})$ has summable $(1 + n^2)^{-s} |\hat{\varphi}(n)|^2$ with square root
bounded by `C * ‖DiskHardySpace.ofMemDiskHardySpace hφ‖`. -/
theorem exists_hardy_taylor_sobolev_bound {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℂ) (hφ : MemDiskHardySpace φ p),
      Summable (fun n : ℕ ↦
        (1 + (n : ℝ) ^ 2) ^ (-(1 / p - 1 / 2)) * ‖diskTaylorCoeff φ n‖ ^ 2) ∧
      Real.sqrt (∑' n : ℕ,
        (1 + (n : ℝ) ^ 2) ^ (-(1 / p - 1 / 2)) * ‖diskTaylorCoeff φ n‖ ^ 2) ≤
        C * ‖DiskHardySpace.ofMemDiskHardySpace hφ‖ := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp_lt
  · refine ⟨1, zero_lt_one, fun φ hφ ↦ ?_⟩
    simp only [show -((1 : ℝ) / 2 - 1 / 2) = 0 by norm_num, Real.rpow_zero, one_mul]
    have hparseval := parseval_diskTaylorCoeff_two hφ
    exact ⟨hparseval.summable, by
      rw [hparseval.tsum_eq, Real.sqrt_sq (DiskHardySpace.norm_nonneg_of_pos _)]⟩
  · set α : ℝ := 2 / p - 2
    set s : ℝ := 1 / p - 1 / 2
    have hα : -1 < α := by have := (one_lt_div hp₀).mpr hp_lt; dsimp [α]; linarith
    obtain ⟨C_A, hCA_pos, hB_unif⟩ := stepB_uniform hp₀ hp_lt
    obtain ⟨c_B, hcB_pos, hbeta⟩ := radial_beta_lower_bound hα
    rw [show (α + 1) / 2 = s by dsimp [α, s]; ring] at hbeta
    set K : ℝ := C_A / c_B
    have hK_pos : 0 < K := div_pos hCA_pos hcB_pos
    refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK_pos, fun φ hφ ↦ ?_⟩
    have hfin_le : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (1 + (n : ℝ) ^ 2) ^ (-s) * ‖diskTaylorCoeff φ n‖ ^ 2 ≤
          K * ‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2 := fun N ↦ by
      have hρ_le : ∀ ρ ∈ Ioo (0 : ℝ) 1,
          c_B * ∑ n ∈ Finset.range N,
              (1 + (n : ℝ) ^ 2) ^ (-s) * ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) ≤
            C_A * ‖DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2 := fun ρ hρ ↦ by
        obtain ⟨hint_disk, harea_le⟩ := hB_unif φ hφ ρ hρ
        have hint_wt : Integrable (fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ 2) (weightedDiskAreaMeasure α) :=
          (integrable_weightedDiskAreaMeasure_iff (α := α)).mpr
            (hint_disk.congr (Eventually.of_forall fun _ ↦ by dsimp [α]; rw [mul_comm]))
        have harea_eq : ∫ z, ‖φ ((ρ : ℂ) * z)‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ α ∂diskAreaMeasure =
            ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α *
              Real.circleAverage (fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ 2) 0 r := by
          rw [← integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hint_wt,
            integral_weightedDiskAreaMeasure_eq]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; rw [mul_comm])
        obtain ⟨hint_sum, heq_sum⟩ := setIntegral_sum_range (μ := volume) (S := Ioo (0 : ℝ) 1)
          (N := N) (F := fun n r ↦ ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) *
            (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α))
          fun n _ ↦ (integrableOn_radial_monomial_weight hα n).const_mul _
        have hsum_int : ∑ n ∈ Finset.range N, ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) *
              ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α ≤
            ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α *
              Real.circleAverage (fun z ↦ ‖φ ((ρ : ℂ) * z)‖ ^ 2) 0 r := by
          rw [(Finset.sum_congr rfl fun n _ ↦ (integral_const_mul _ _).symm).trans heq_sum.symm]
          refine setIntegral_mono_on hint_sum (integrableOn_radial_circleAverage_weighted hint_wt)
            measurableSet_Ioo fun r ⟨hr0, hr1⟩ ↦ ?_
          have hpv := circleAverage_radDil_parseval_ge hφ.differentiableOn hρ.1 hρ.2 hr0 hr1 N
          refine (by rw [Finset.mul_sum]
                     exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ]; ring :
            ∑ n ∈ Finset.range N, ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) *
                (2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α) =
              (2 * r * (1 - r ^ 2) ^ α) *
                ∑ n ∈ Finset.range N, ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) * r ^ (2 * n)
            ).trans_le (mul_le_mul_of_nonneg_left hpv
              (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith) α)))
        have hsum_beta : c_B * ∑ n ∈ Finset.range N,
              (1 + (n : ℝ) ^ 2) ^ (-s) * ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) ≤
            ∑ n ∈ Finset.range N, ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) *
              ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * n + 1) * (1 - r ^ 2) ^ α := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ ↦ (by ring :
            c_B * ((1 + (n : ℝ) ^ 2) ^ (-s) * ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n)) =
              ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n) *
                (c_B * (1 + (n : ℝ) ^ 2) ^ (-s))).trans_le ?_
          exact mul_le_mul_of_nonneg_left (hbeta n)
            (mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _))
        linarith [hsum_beta, hsum_int, harea_eq, harea_le]
      refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
        have hcont : Continuous (fun ρ : ℝ ↦ ∑ n ∈ Finset.range N,
            (1 + (n : ℝ) ^ 2) ^ (-s) * ‖diskTaylorCoeff φ n‖ ^ 2 * ρ ^ (2 * n)) := by fun_prop
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
      dsimp [K]; rw [div_mul_eq_mul_div, le_div_iff₀ hcB_pos, mul_comm]; exact hρ_le ρ hρ
    have hsumm : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-s) * ‖diskTaylorCoeff φ n‖ ^ 2) :=
      summable_of_sum_range_le (fun _ ↦ by positivity) hfin_le
    refine ⟨hsumm, (Real.sqrt_le_sqrt (hsumm.tsum_le_of_sum_range_le hfin_le)).trans_eq ?_⟩
    rw [Real.sqrt_mul hK_pos.le, Real.sqrt_sq (DiskHardySpace.norm_nonneg_of_pos _)]

/-- Direct summability corollary of `exists_hardy_taylor_sobolev_bound` for $0 < p \le 2$. -/
theorem summable_hardy_taylor_sobolev {p : ℝ} {φ : ℂ → ℂ} (hφ : MemDiskHardySpace φ p)
    (hp₂ : p ≤ 2) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-(1 / p - 1 / 2)) * ‖diskTaylorCoeff φ n‖ ^ 2) :=
  let ⟨_, _, hC⟩ := exists_hardy_taylor_sobolev_bound hφ.pos hp₂
  (hC φ hφ).1

/-! ### 4. Sharpness of the Exponent $s = 1/p - 1/2$ -/

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by
    simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z,
      mem_ball_zero_iff.mp hz]))

private lemma memDiskHardySpace_one_sub_cpow {p γ : ℝ} (hp : 0 < p) (hγ : γ < 1 / p) :
    MemDiskHardySpace (fun z : ℂ ↦ (1 - z) ^ (-((γ : ℝ) : ℂ))) p := by
  set k : ℕ := ⌊1 / p⌋₊ + 1
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hk_real : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set q : ℝ := p * (k : ℝ)
  have hq1 : 1 ≤ q := by
    dsimp [q, k]; have := (div_lt_iff₀' hp).mp (Nat.lt_floor_add_one (1 / p))
    push_cast; linarith
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hγk : (((γ / (k : ℝ) : ℝ) : ℂ)).re < 1 / q := by
    rw [Complex.ofReal_re]; dsimp [q]
    rwa [div_lt_iff₀ hk_real, ← div_div, div_mul_cancel₀ _ hk_real.ne']
  let g := DiskHardySpace.powerSubOne q ((γ / (k : ℝ) : ℝ) : ℂ) hγk
  have hpow_eq : ∀ z ∈ ball (0 : ℂ) 1, g z ^ k = (1 - z) ^ (-((γ : ℝ) : ℂ)) := fun z hz ↦ by
    have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz)
    rw [DiskHardySpace.powerSubOne_apply_of_mem _ _ hz, Complex.cpow_def_of_ne_zero h1z_ne,
      Complex.cpow_def_of_ne_zero h1z_ne, ← exp_natCast_mul]
    congr 1; push_cast; field_simp [hk_ne]
  refine ⟨(g.differentiableOn.pow k).congr fun z hz ↦ (hpow_eq z hz).symm, hp,
    ‖g‖ ^ (k : ℝ), by positivity, fun r hr ↦ ?_⟩
  have hmean_eq : DiskHardySpace.radialMean p (fun z : ℂ ↦ (1 - z) ^ (-((γ : ℝ) : ℂ))) r =
      DiskHardySpace.radialMean q g r := by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]; congr 1; ext θ
    rw [← hpow_eq _ (mul_circleChar_mem_ball hr.1 hr.2 θ), norm_pow, ← Real.rpow_natCast _ k,
      ← Real.rpow_mul (norm_nonneg _), mul_comm (k : ℝ) p]
  rw [diskIntegralMeanLp_eq_radialMean_rpow, hmean_eq]
  exact (Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg q g r)
    (DiskHardySpace.radialMean_le_norm_rpow g hr) (one_div_pos.mpr hp).le).trans_eq
    (by rw [← Real.rpow_mul (by positivity)]; congr 1; dsimp [q]; field_simp [hp.ne'])

private lemma iteratedDeriv_one_sub_cpow (γ : ℝ) (n : ℕ) :
    ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv n (fun w : ℂ ↦ (1 - w) ^ (-((γ : ℝ) : ℂ))) z =
      (∏ j ∈ Finset.range n, ((γ + (j : ℝ) : ℝ) : ℂ)) *
        (1 - z) ^ (-((γ + (n : ℝ) : ℝ) : ℂ)) := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
      intro z hz; rw [iteratedDeriv_succ]
      have hev : (iteratedDeriv n fun w : ℂ ↦ (1 - w) ^ (-((γ : ℝ) : ℂ))) =ᶠ[𝓝 z]
          fun w : ℂ ↦ (∏ j ∈ Finset.range n, ((γ + (j : ℝ) : ℝ) : ℂ)) *
            (1 - w) ^ (-((γ + (n : ℝ) : ℝ) : ℂ)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
      have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      have hd : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (-((γ + (n : ℝ) : ℝ) : ℂ)))
          (((γ + (n : ℝ) : ℝ) : ℂ) * (1 - z) ^ (-((γ + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))) z :=
        (hsub.cpow_const (c := -((γ + (n : ℝ) : ℝ) : ℂ)) (one_sub_mem_slitPlane hz)).congr_deriv
          (by rw [show -((γ + (n : ℝ) : ℝ) : ℂ) - 1 = -((γ + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
                push_cast; ring]; ring)
      rw [hev.deriv_eq, (hd.const_mul _).deriv, Finset.prod_range_succ]; ring

private lemma norm_diskTaylorCoeff_one_sub_cpow {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ‖diskTaylorCoeff (fun w : ℂ ↦ (1 - w) ^ (-((γ : ℝ) : ℂ))) n‖ =
      ∏ j ∈ Finset.range n, ((γ + (j : ℝ)) / ((j : ℝ) + 1)) := by
  rw [diskTaylorCoeff_def, iteratedDeriv_one_sub_cpow γ n 0 (mem_ball_self zero_lt_one)]
  simp only [sub_zero, Complex.one_cpow, mul_one]
  have hfact : (n.factorial : ℂ) = ∏ j ∈ Finset.range n, (((j : ℝ) + 1 : ℝ) : ℂ) := by
    norm_cast; induction n with
    | zero => simp
    | succ k ihk => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ihk]; ring
  rw [hfact, ← Finset.prod_div_distrib, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma exp_sub_log_prod {β a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∏ m ∈ Finset.range M,
      Real.exp (β * (Real.log ((m : ℝ) + a + 1) - Real.log ((m : ℝ) + a))) =
    (((M : ℝ) + a) / a) ^ β := by
  have hsum : ∑ m ∈ Finset.range M,
        β * (Real.log ((m : ℝ) + a + 1) - Real.log ((m : ℝ) + a)) =
      ∑ m ∈ Finset.range M,
        (β * Real.log (((m + 1 : ℕ) : ℝ) + a) - β * Real.log ((m : ℝ) + a)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [show ((m + 1 : ℕ) : ℝ) + a = (m : ℝ) + a + 1 by push_cast; ring]; ring
  rw [← Real.exp_sum, hsum, Finset.sum_range_sub (fun m : ℕ ↦ β * Real.log ((m : ℝ) + a)) M]
  simp only [Nat.cast_zero, zero_add]
  rw [← mul_sub, ← Real.log_div (by positivity) ha.ne',
    Real.rpow_def_of_pos (div_pos (by positivity) ha), mul_comm]

private lemma rising_ratio_lower_bound {γ : ℝ} (hγ : 0 < γ) :
    ∃ c > 0, ∀ n : ℕ,
      c * ((n : ℝ) + 1) ^ (γ - 1) ≤ ∏ j ∈ Finset.range n, ((γ + (j : ℝ)) / ((j : ℝ) + 1)) := by
  have hlog_lb : ∀ j : ℕ, (γ - 1) / (γ + (j : ℝ)) ≤ Real.log ((γ + (j : ℝ)) / ((j : ℝ) + 1)) :=
    fun j ↦ by
      have hj1 : 0 < (j : ℝ) + 1 := by positivity
      have hgj : 0 < γ + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have h := Real.log_le_sub_one_of_pos (div_pos hj1 hgj)
      rw [Real.log_div hj1.ne' hgj.ne', show ((j : ℝ) + 1) / (γ + (j : ℝ)) - 1 =
        -((γ - 1) / (γ + (j : ℝ))) by field_simp [hgj.ne']; ring] at h
      rw [Real.log_div hgj.ne' hj1.ne']; linarith
  rcases lt_or_ge γ 1 with hγ1 | hγ1
  · set c : ℝ := (γ * (γ + 1) / 2) * (3 : ℝ) ^ (γ - 1)
    refine ⟨c, by dsimp [c]; positivity, fun n ↦ ?_⟩
    have hc1 : (3 : ℝ) ^ (γ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    rcases n with _ | _ | k
    · simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_add, Real.one_rpow,
        mul_one]; dsimp [c]
      exact (mul_le_of_le_one_right (by positivity) hc1).trans (by nlinarith)
    · simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero, zero_add,
        div_one, Nat.cast_one]; dsimp [c]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))).trans
        ((mul_le_of_le_one_right (by positivity) hc1).trans (by nlinarith))
    · have htail : ((k : ℝ) + 1) ^ (γ - 1) ≤
          ∏ m ∈ Finset.range k, ((γ + ((m + 2 : ℕ) : ℝ)) / (((m + 2 : ℕ) : ℝ) + 1)) := by
        rw [← show (((k : ℝ) + 1) / 1) ^ (γ - 1) = ((k : ℝ) + 1) ^ (γ - 1) by rw [div_one],
          ← exp_sub_log_prod zero_lt_one k]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun m _ ↦ ?_
        have hm1 : 0 < (m : ℝ) + 1 := by positivity
        have hm2 : 0 < (m : ℝ) + 2 := by positivity
        have hgm2 : 0 < γ + ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
        have hlog_m :
            1 / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
          rw [Real.log_div hm1.ne' hm2.ne', show ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 =
            -(1 / ((m : ℝ) + 2)) by field_simp [hm2.ne']; ring] at h
          rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; linarith
        have hle : (γ - 1) * (Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1)) ≤
            Real.log ((γ + ((m + 2 : ℕ) : ℝ)) / (((m + 2 : ℕ) : ℝ) + 1)) := by
          have h1 := mul_le_mul_of_nonpos_left hlog_m (by linarith : γ - 1 ≤ 0)
          have h2 : (γ - 1) / ((m : ℝ) + 2) ≤ (γ - 1) / (γ + ((m + 2 : ℕ) : ℝ)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left
              (inv_anti₀ hm2 (by push_cast; linarith)) (by linarith)
          exact (h1.trans_eq (mul_one_div _ _)).trans (h2.trans (hlog_lb (m + 2)))
        exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (div_pos hgm2 (by positivity)))
      rw [Finset.prod_range_succ' _ (k + 1), Finset.prod_range_succ' _ k]
      simp only [Nat.cast_zero, add_zero, zero_add, div_one]
      have hsplit : (∏ x ∈ Finset.range k, ((γ + ((x + 1 + 1 : ℕ) : ℝ)) /
          (((x + 1 + 1 : ℕ) : ℝ) + 1))) * ((γ + (1 : ℕ)) / ((1 : ℕ) + 1)) * γ =
          (γ * (γ + 1) / 2) * ∏ m ∈ Finset.range k,
            ((γ + ((m + 2 : ℕ) : ℝ)) / (((m + 2 : ℕ) : ℝ) + 1)) := by
        have hprod : (∏ x ∈ Finset.range k, ((γ + ((x + 1 + 1 : ℕ) : ℝ)) /
              (((x + 1 + 1 : ℕ) : ℝ) + 1))) =
            ∏ m ∈ Finset.range k, ((γ + ((m + 2 : ℕ) : ℝ)) / (((m + 2 : ℕ) : ℝ) + 1)) :=
          Finset.prod_congr rfl fun m _ ↦ rfl
        rw [hprod]; push_cast; ring
      rw [hsplit]
      have hk_le : (3 : ℝ) ^ (γ - 1) * (((k + 2 : ℕ) : ℝ) + 1) ^ (γ - 1) ≤
          ((k : ℝ) + 1) ^ (γ - 1) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfactor : c * (((k + 2 : ℕ) : ℝ) + 1) ^ (γ - 1) =
          (γ * (γ + 1) / 2) * ((3 : ℝ) ^ (γ - 1) * (((k + 2 : ℕ) : ℝ) + 1) ^ (γ - 1)) := by
        dsimp [c]; ring
      exact hfactor.trans_le
        (mul_le_mul_of_nonneg_left (hk_le.trans htail) (by positivity))
  · set K : ℕ := ⌈γ⌉₊ + 1
    have hK_pos : 0 < (K : ℝ) := by dsimp [K]; positivity
    set c : ℝ := (K : ℝ) ^ (1 - γ)
    refine ⟨c, by dsimp [c]; positivity, fun n ↦ ?_⟩
    have hprod_ge : (((n : ℝ) + (K : ℝ)) / (K : ℝ)) ^ (γ - 1) ≤
        ∏ j ∈ Finset.range n, ((γ + (j : ℝ)) / ((j : ℝ) + 1)) := by
      rw [← exp_sub_log_prod hK_pos n]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
      have hgj : 0 < γ + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hjK : 0 < (j : ℝ) + (K : ℝ) := by positivity
      have hlog_j : Real.log ((j : ℝ) + (K : ℝ) + 1) - Real.log ((j : ℝ) + (K : ℝ)) ≤
          1 / ((j : ℝ) + (K : ℝ)) := by
        have hpos1 : 0 < (j : ℝ) + (K : ℝ) + 1 := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hjK)
        rw [Real.log_div hpos1.ne' hjK.ne', show ((j : ℝ) + (K : ℝ) + 1) /
          ((j : ℝ) + (K : ℝ)) - 1 = 1 / ((j : ℝ) + (K : ℝ)) by field_simp [hjK.ne']; ring] at h
        exact h
      have hle : (γ - 1) * (Real.log ((j : ℝ) + (K : ℝ) + 1) - Real.log ((j : ℝ) + (K : ℝ))) ≤
          Real.log ((γ + (j : ℝ)) / ((j : ℝ) + 1)) :=
        ((mul_le_mul_of_nonneg_left hlog_j (by linarith)).trans_eq (mul_one_div _ _)).trans
          ((div_le_div_of_nonneg_left (by linarith) hgj
            (by dsimp [K]; push_cast; linarith [Nat.le_ceil γ])).trans (hlog_lb j))
      exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (div_pos hgj (by positivity)))
    refine le_trans ?_ hprod_ge
    rw [show c * ((n : ℝ) + 1) ^ (γ - 1) = (((n : ℝ) + 1) / (K : ℝ)) ^ (γ - 1) by
      dsimp [c]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hK_pos.le),
        Real.inv_rpow hK_pos.le, ← Real.rpow_neg hK_pos.le,
        show -(γ - 1) = 1 - γ by ring, mul_comm]]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (by dsimp [K]; push_cast; linarith [Nat.zero_le ⌈γ⌉₊]) hK_pos.le) (sub_nonneg.mpr hγ1)

/-- **Sharpness of the Sobolev weight exponent $s = 1/p - 1/2$:**
for every $0 < p < \infty$ and every $t < 1/p - 1/2$, there exists $\varphi \in H^p(\mathbb{D})$
such that $\sum_{n=0}^\infty (1 + n^2)^{-t} |\hat{\varphi}(n)|^2$ diverges. -/
theorem exists_not_summable_hardy_taylor_sobolev_of_lt {p t : ℝ}
    (hp₀ : 0 < p) (ht : t < 1 / p - 1 / 2) :
    ∃ φ : ℂ → ℂ, MemDiskHardySpace φ p ∧
      ¬ Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-t) * ‖diskTaylorCoeff φ n‖ ^ 2) := by
  set γ : ℝ := max (1 / (2 * p)) ((1 / p + t + 1 / 2) / 2)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hγ_lt : γ < 1 / p := max_lt (by
    have : 0 < 1 / p := one_div_pos.mpr hp₀
    rw [show 1 / (2 * p) = (1 / p) / 2 by ring]; linarith) (by linarith)
  have hγ_exp : -1 ≤ 2 * (γ - 1) - 2 * t := by
    have : (1 / p + t + 1 / 2) / 2 ≤ γ := le_max_right _ _; linarith
  set φ : ℂ → ℂ := fun z ↦ (1 - z) ^ (-((γ : ℝ) : ℂ))
  refine ⟨φ, memDiskHardySpace_one_sub_cpow hp₀ hγ_lt, ?_⟩
  obtain ⟨c, hc_pos, hc_bd⟩ := rising_ratio_lower_bound hγ_pos
  set w_lo : ℝ := min 1 ((2 : ℝ) ^ t)
  have hw_pos : 0 < w_lo := lt_min zero_lt_one (by positivity)
  intro hsumm
  have hharm : Summable (fun n : ℕ ↦ (w_lo * c ^ 2) * (((n : ℝ) + 1)⁻¹)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsumm
    set m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm_pos : 0 < m := zero_lt_one.trans_le hm1
    have hmsq : m ^ (-2 * t) = (m ^ 2) ^ (-t) := by
      rw [← Real.rpow_natCast m 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le]; congr 1; ring
    have hwt : w_lo * m ^ (-2 * t) ≤ (1 + (n : ℝ) ^ 2) ^ (-t) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hle : 1 + (n : ℝ) ^ 2 ≤ m ^ 2 := by dsimp [m]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc w_lo * m ^ (-2 * t) ≤ 1 * (m ^ 2) ^ (-t) := by
              rw [hmsq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ (1 + (n : ℝ) ^ 2) ^ (-t) := by
              rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      · have hge : (1 / 2 : ℝ) * m ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by
          dsimp [m]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
        calc w_lo * m ^ (-2 * t) ≤ (2 : ℝ) ^ t * (m ^ 2) ^ (-t) := by
              rw [hmsq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = ((1 / 2 : ℝ) * m ^ 2) ^ (-t) := by
              rw [Real.mul_rpow (by norm_num) (sq_nonneg m), one_div,
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
          _ ≤ (1 + (n : ℝ) ^ 2) ^ (-t) :=
              Real.rpow_le_rpow (by positivity) hge (neg_nonneg.mpr ht0.le)
    have hcoeff_sq : c ^ 2 * m ^ (2 * (γ - 1)) ≤ ‖diskTaylorCoeff φ n‖ ^ 2 := by
      have h1 : c * m ^ (γ - 1) ≤ ‖diskTaylorCoeff φ n‖ := by
        dsimp [φ]; rw [norm_diskTaylorCoeff_one_sub_cpow hγ_pos n]; exact hc_bd n
      exact (by rw [mul_pow, ← Real.rpow_natCast (m ^ (γ - 1)) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hm_pos.le, mul_comm (γ - 1) 2] :
        c ^ 2 * m ^ (2 * (γ - 1)) = (c * m ^ (γ - 1)) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) h1 2)
    have hexp_ge : m⁻¹ ≤ m ^ (-2 * t) * m ^ (2 * (γ - 1)) := by
      rw [← Real.rpow_neg_one m, ← Real.rpow_add hm_pos]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    exact ((mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul hwt hcoeff_sq (by positivity) (by positivity))
  have hharm1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) :=
    (hharm.mul_left (w_lo * c ^ 2)⁻¹).congr fun _ ↦
      inv_mul_cancel_left₀ (mul_pos hw_pos (sq_pos_of_pos hc_pos)).ne' _
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm1))

end Complex
