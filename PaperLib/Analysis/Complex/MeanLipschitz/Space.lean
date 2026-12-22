/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskBanach.Inclusion
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bloch

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Analytic Mean Lipschitz Spaces $\Lambda^p_\alpha(\mathbb{D})$
Constructs the analytic mean Lipschitz Banach spaces `PaperLib.Complex.DiskMeanLipschitzSpace p α`
($1 \le p < \infty$, $\alpha \in \mathbb{R}$) of holomorphic functions on `Metric.ball (0 : ℂ) 1`
(vanishing outside the disc) with $\sup_{0 < r < 1} (1 - r)^{1 - \alpha} M_p(r, f') < \infty$.

## Main declarations

* `PaperLib.Complex.SatisfiesMeanLipschitzBound` and `PaperLib.Complex.DiskMeanLipschitzSpace`:
  membership predicate, Banach space carrier (`FunLike`, `@[ext]`, `mkOfDifferentiableOn`,
  `seminorm`, `‖f‖ = ‖f 0‖ + f.seminorm` via `norm_eq`, interior bounds, `evalCLM`, `derivEvalCLM`,
  `monomial`, `instNontrivial`, and `instIsDiskAnalyticBanachSpace`).
* `PaperLib.Complex.satisfiesBlochBound_of_satisfiesMeanLipschitzBound` and
  `PaperLib.Complex.DiskMeanLipschitzSpace.toDiskBlochSpace`: continuous linear embedding
  $\Lambda^s_{1/s}(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$ for $1 < s$.
* `PaperLib.Complex.DiskMeanLipschitzSpace.embedOfLe`: continuous linear embedding
  $\Lambda^{p_1}_{1/p_1}(\mathbb{D}) \hookrightarrow \Lambda^{p_2}_{1/p_2}(\mathbb{D})$ for
  $1 < p_1 \le p_2$.
* `PaperLib.Complex.satisfiesMeanLipschitzBound_log_one_sub` and
  `PaperLib.Complex.DiskMeanLipschitzSpace.logOneSub`: membership of $z \mapsto \log(1 - z)$ in
  $\Lambda^s_{1/s}(\mathbb{D})$ for $1 < s$.

Verified under standard Lean axioms.

## References

* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (CC BY 4.0). -/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Mean Lipschitz Boundedness Predicate and Carrier -/

section Predicate

/-- `f : ℂ → ℂ` satisfies a mean Lipschitz bound of order `(p, α)` on `Metric.ball (0 : ℂ) 1`
if `(1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p)` is uniformly bounded
for `r ∈ Set.Ioo (0 : ℝ) 1`. -/
@[expose]
def SatisfiesMeanLipschitzBound (p α : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) ≤ C

/-- Characterization of `PaperLib.Complex.SatisfiesMeanLipschitzBound`. -/
@[grind =]
theorem satisfiesMeanLipschitzBound_iff (p α : ℝ) (f : ℂ → ℂ) :
    SatisfiesMeanLipschitzBound p α f ↔
      ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) ≤ C :=
  Iff.rfl

private lemma deriv_eqOn_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1)) :
    EqOn (deriv f) (deriv g) (ball (0 : ℂ) 1) := fun _ hz ↦
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ heq hw⟩)

/-- Congruence of `DiskHardySpace.radialMean` on `Metric.ball (0 : ℂ) 1`. -/
theorem radialMean_congr_ball (p : ℝ) {g₁ g₂ : ℂ → ℂ}
    (heq : EqOn g₁ g₂ (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    DiskHardySpace.radialMean p g₁ r = DiskHardySpace.radialMean p g₂ r := by
  simp only [DiskHardySpace.radialMean_def]
  congr 1; funext θ
  have hmem : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
  rw [heq hmem]

/-- Congruence of `SatisfiesMeanLipschitzBound` on `Metric.ball (0 : ℂ) 1`. -/
theorem SatisfiesMeanLipschitzBound.congr {p α : ℝ} {f g : ℂ → ℂ}
    (hf : SatisfiesMeanLipschitzBound p α f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    SatisfiesMeanLipschitzBound p α g := by
  rcases hf with ⟨C, hC⟩; refine ⟨C, fun r hr ↦ ?_⟩
  rw [radialMean_congr_ball p (deriv_eqOn_ball heq.symm) hr]; exact hC r hr

private lemma radialWeight_zero {p : ℝ} (hp : 0 < p) (α r : ℝ) :
    (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv (0 : ℂ → ℂ)) r) ^ (1 / p) = 0 := by
  have h0 : DiskHardySpace.radialMean p (deriv (0 : ℂ → ℂ)) r = 0 := by
    simp only [DiskHardySpace.radialMean_def,
      show deriv (0 : ℂ → ℂ) = 0 from funext fun _ ↦ deriv_const _ 0, Pi.zero_apply, norm_zero,
      Real.zero_rpow hp.ne', integral_zero]
  rw [h0, Real.zero_rpow (one_div_pos.mpr hp).ne', mul_zero]

private lemma radialWeight_add_le {p : ℝ} (hp : 1 ≤ p) (α : ℝ) {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv fun z ↦ f z + g z) r) ^ (1 / p) ≤
      (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) +
        (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv g) r) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_eq : EqOn (deriv fun z ↦ f z + g z) (fun z ↦ deriv f z + deriv g z) (ball (0 : ℂ) 1) :=
    fun z hz ↦ deriv_fun_add
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz))
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz))
  rw [radialMean_congr_ball p hd_eq hr]
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have htri := radialSliceELpNorm_add_le hq1 (deriv f) (deriv g) r
  have hc1 : ContinuousOn (deriv f) (ball (0 : ℂ) 1) := (hf_diff.deriv isOpen_ball).continuousOn
  have hc2 : ContinuousOn (deriv g) (ball (0 : ℂ) 1) := (hg_diff.deriv isOpen_ball).continuousOn
  have hc12 : ContinuousOn (fun z ↦ deriv f z + deriv g z) (ball (0 : ℂ) 1) := hc1.add hc2
  rw [radialSliceELpNorm_eq_ofReal_radialMean hq0 hq_top hc12 hr.1.le hr.2,
    radialSliceELpNorm_eq_ofReal_radialMean hq0 hq_top hc1 hr.1.le hr.2,
    radialSliceELpNorm_eq_ofReal_radialMean hq0 hq_top hc2 hr.1.le hr.2,
    hq_toReal, ← ENNReal.ofReal_add
      (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p _ r) _)
      (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p _ r) _)] at htri
  have hmink := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p _ r) _)
    (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p _ r) _))).mp htri
  have h1r : 0 ≤ (1 - r) ^ (1 - α) := Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _
  calc (1 - r) ^ (1 - α) *
        (DiskHardySpace.radialMean p (fun z ↦ deriv f z + deriv g z) r) ^ (1 / p)
      ≤ (1 - r) ^ (1 - α) *
          ((DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) +
            (DiskHardySpace.radialMean p (deriv g) r) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hmink h1r
    _ = (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) +
          (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv g) r) ^ (1 / p) := by ring

private lemma radialWeight_smul_eq {p : ℝ} (hp : 0 < p) (α : ℝ) (c : ℂ) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv fun z ↦ c * f z) r) ^ (1 / p) =
      ‖c‖ * ((1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p)) := by
  have hd_eq : EqOn (deriv fun z ↦ c * f z) (fun z ↦ c * deriv f z) (ball (0 : ℂ) 1) :=
    fun z hz ↦ deriv_const_mul c (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz))
  rw [radialMean_congr_ball p hd_eq hr]
  have hmean : DiskHardySpace.radialMean p (fun z ↦ c * deriv f z) r =
      ‖c‖ ^ p * DiskHardySpace.radialMean p (deriv f) r := by
    simp only [DiskHardySpace.radialMean_def, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), integral_const_mul]
  rw [hmean, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (DiskHardySpace.radialMean_nonneg p _ r),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]; ring

/-- The zero function satisfies `SatisfiesMeanLipschitzBound p α 0` for `0 < p`. -/
theorem SatisfiesMeanLipschitzBound.zero {p : ℝ} (hp : 0 < p) (α : ℝ) :
    SatisfiesMeanLipschitzBound p α 0 := ⟨0, fun r _ ↦ (radialWeight_zero hp α r).le⟩

/-- Closure of `SatisfiesMeanLipschitzBound` under addition for `1 ≤ p`. -/
theorem SatisfiesMeanLipschitzBound.add {p α : ℝ} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf : SatisfiesMeanLipschitzBound p α f) (hg : SatisfiesMeanLipschitzBound p α g) :
    SatisfiesMeanLipschitzBound p α (fun z ↦ f z + g z) := by
  rcases hf with ⟨C₁, hC₁⟩; rcases hg with ⟨C₂, hC₂⟩
  exact ⟨C₁ + C₂, fun r hr ↦
    (radialWeight_add_le hp α hf_diff hg_diff hr).trans (add_le_add (hC₁ r hr) (hC₂ r hr))⟩

/-- Closure of `SatisfiesMeanLipschitzBound` under complex scalar multiplication for `1 ≤ p`. -/
theorem SatisfiesMeanLipschitzBound.smul {p α : ℝ} (hp : 1 ≤ p) (c : ℂ) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : SatisfiesMeanLipschitzBound p α f) :
    SatisfiesMeanLipschitzBound p α (fun z ↦ c * f z) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨‖c‖ * max C 0, fun r hr ↦ ?_⟩
  rw [radialWeight_smul_eq (zero_lt_one.trans_le hp) α c hf_diff hr]
  exact mul_le_mul_of_nonneg_left ((hC r hr).trans (le_max_left C 0)) (norm_nonneg c)

end Predicate

/-- The analytic mean Lipschitz Banach space $\Lambda^p_\alpha(\mathbb{D})$ of holomorphic functions
on `Metric.ball (0 : ℂ) 1` satisfying `SatisfiesMeanLipschitzBound p α`, normalized to vanish
outside the open unit disc. -/
structure DiskMeanLipschitzSpace (p α : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Existence of a finite mean Lipschitz bound on `Metric.ball (0 : ℂ) 1`. -/
  satisfiesMeanLipschitzBound' : SatisfiesMeanLipschitzBound p α toFun

namespace DiskMeanLipschitzSpace

section Core

variable {p α : ℝ}

/-- Function-like coercion evaluating `f : DiskMeanLipschitzSpace p α` on `ℂ`. -/
instance instFunLike : FunLike (DiskMeanLipschitzSpace p α) ℂ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem toFun_eq_coe (f : DiskMeanLipschitzSpace p α) : f.toFun = (f : ℂ → ℂ) := rfl

@[simp, grind =]
theorem apply_eq_zero_of_notMem (f : DiskMeanLipschitzSpace p α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Extensionality for `DiskMeanLipschitzSpace p α` on `ℂ`. -/
@[ext]
theorem ext {f g : DiskMeanLipschitzSpace p α} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Extensionality for `DiskMeanLipschitzSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem ext_on_ball {f g : DiskMeanLipschitzSpace p α} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    f = g := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

/-- Holomorphicity of `f : DiskMeanLipschitzSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskMeanLipschitzSpace p α) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Analyticity of `f : DiskMeanLipschitzSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskMeanLipschitzSpace p α) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Analyticity of `f : DiskMeanLipschitzSpace p α` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskMeanLipschitzSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.analyticOnNhd z hz

/-- Continuity of `f : DiskMeanLipschitzSpace p α` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskMeanLipschitzSpace p α) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every `f : DiskMeanLipschitzSpace p α` satisfies `SatisfiesMeanLipschitzBound p α`. -/
theorem satisfiesMeanLipschitzBound (f : DiskMeanLipschitzSpace p α) :
    SatisfiesMeanLipschitzBound p α f :=
  f.satisfiesMeanLipschitzBound'

/-- Construct an element of `DiskMeanLipschitzSpace p α` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesMeanLipschitzBound p α`, normalizing it to `0`
outside the disc. -/
@[expose]
def mkOfDifferentiableOn (g : ℂ → ℂ) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesMeanLipschitzBound p α g) : DiskMeanLipschitzSpace p α where
  toFun z := by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0
  differentiableOn' := by refine hg_diff.congr fun _ hz ↦ ?_; classical simp [hz]
  eq_zero_of_notMem' _ hz := by classical simp [hz]
  satisfiesMeanLipschitzBound' := by refine hg_bound.congr fun _ hz ↦ ?_; classical simp [hz]

@[simp, grind =]
theorem mkOfDifferentiableOn_of_mem (g : ℂ → ℂ) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesMeanLipschitzBound p α g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn g hg_diff hg_bound z = g z := by
  classical
  rw [← toFun_eq_coe]
  dsimp only [mkOfDifferentiableOn]
  rw [ite_eq_left_iff]
  exact fun h ↦ absurd hz h

@[grind =]
theorem mkOfDifferentiableOn_of_notMem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesMeanLipschitzBound p α g) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn g hg_diff hg_bound z = 0 := by
  classical simp [hz]

@[simp]
theorem deriv_mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesMeanLipschitzBound p α g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (mkOfDifferentiableOn g hg_diff hg_bound) z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
      fun _ hw ↦ mkOfDifferentiableOn_of_mem g hg_diff hg_bound hw⟩)

/-- The mean Lipschitz seminorm
$\sup_{0 < r < 1} (1 - r)^{1 - \alpha} M_p(r, f')$ on `DiskMeanLipschitzSpace p α`. -/
@[expose]
def seminorm (p α : ℝ) (f : DiskMeanLipschitzSpace p α) : ℝ :=
  ⨆ r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1},
    (1 - r.val) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r.val) ^ (1 / p)

/-- Upper boundedness of the radial mean-Lipschitz weights on `(0, 1)`. -/
theorem bddAbove_radialWeight (f : DiskMeanLipschitzSpace p α) :
    BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} ↦
      (1 - r.val) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r.val) ^ (1 / p)) := by
  rcases f.satisfiesMeanLipschitzBound with ⟨C, hC⟩
  exact ⟨C, by rintro _ ⟨r, rfl⟩; exact hC r.val r.property⟩

/-- Nonnegativity of `DiskMeanLipschitzSpace.seminorm`. -/
theorem seminorm_nonneg (f : DiskMeanLipschitzSpace p α) : 0 ≤ f.seminorm :=
  (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p (deriv f) (1 / 2)) _)).trans
    (le_ciSup f.bddAbove_radialWeight ⟨1 / 2, by norm_num⟩)

/-- Pointwise radial bound by `f.seminorm` for `r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem one_sub_rpow_mul_radialMean_rpow_le_seminorm (f : DiskMeanLipschitzSpace p α)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) ≤ f.seminorm :=
  le_ciSup f.bddAbove_radialWeight ⟨r, hr⟩

/-- Equivalence between `f.seminorm ≤ C` and the uniform radial bound by `C`. -/
theorem seminorm_le_iff (f : DiskMeanLipschitzSpace p α) {C : ℝ} :
    f.seminorm ≤ C ↔
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) ≤ C :=
  ⟨fun h r hr ↦ (f.one_sub_rpow_mul_radialMean_rpow_le_seminorm hr).trans h, fun h ↦ by
    have : Nonempty {r : ℝ // r ∈ Set.Ioo (0 : ℝ) 1} := ⟨⟨1 / 2, by norm_num⟩⟩
    exact ciSup_le fun r ↦ h r.val r.property⟩

end Core

/-! ### Banach Space Structure and Interior Bounds -/

section BanachSpace

variable {p α : ℝ}

/-- Zero element of `DiskMeanLipschitzSpace p α`. -/
instance instZero [Fact (1 ≤ p)] : Zero (DiskMeanLipschitzSpace p α) where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl,
    SatisfiesMeanLipschitzBound.zero (zero_lt_one.trans_le Fact.out) α⟩

/-- Pointwise addition on `DiskMeanLipschitzSpace p α`. -/
instance instAdd [Fact (1 ≤ p)] : Add (DiskMeanLipschitzSpace p α) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    f.satisfiesMeanLipschitzBound.add Fact.out f.differentiableOn g.differentiableOn
      g.satisfiesMeanLipschitzBound⟩

/-- Pointwise negation on `DiskMeanLipschitzSpace p α`. -/
instance instNeg [Fact (1 ≤ p)] : Neg (DiskMeanLipschitzSpace p α) where
  neg f := ⟨fun z ↦ -f z, f.differentiableOn.neg, fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    (f.satisfiesMeanLipschitzBound.smul Fact.out (-1 : ℂ) f.differentiableOn).congr
      fun _ _ ↦ by simp⟩

/-- Pointwise subtraction on `DiskMeanLipschitzSpace p α`. -/
instance instSub [Fact (1 ≤ p)] : Sub (DiskMeanLipschitzSpace p α) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    (f.satisfiesMeanLipschitzBound.add Fact.out f.differentiableOn g.differentiableOn.neg
      ((g.satisfiesMeanLipschitzBound.smul Fact.out (-1 : ℂ) g.differentiableOn).congr
        fun _ _ ↦ by simp)).congr fun _ _ ↦ by simp [sub_eq_add_neg]⟩

/-- Pointwise `ℂ`-scalar multiplication on `DiskMeanLipschitzSpace p α`. -/
instance instSMulComplex [Fact (1 ≤ p)] : SMul ℂ (DiskMeanLipschitzSpace p α) where
  smul c f := ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    f.satisfiesMeanLipschitzBound.smul Fact.out c f.differentiableOn⟩

/-- Pointwise `ℝ`-scalar multiplication on `DiskMeanLipschitzSpace p α`. -/
instance instSMulReal [Fact (1 ≤ p)] : SMul ℝ (DiskMeanLipschitzSpace p α) :=
  ⟨fun r f ↦ (r : ℂ) • f⟩

@[simp, grind =] theorem zero_apply [Fact (1 ≤ p)] (z : ℂ) :
    (0 : DiskMeanLipschitzSpace p α) z = 0 := rfl
@[simp, grind =] theorem add_apply [Fact (1 ≤ p)] (f g : DiskMeanLipschitzSpace p α) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply [Fact (1 ≤ p)] (f : DiskMeanLipschitzSpace p α) (z : ℂ) :
    (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply [Fact (1 ≤ p)] (f g : DiskMeanLipschitzSpace p α) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply [Fact (1 ≤ p)] (c : ℂ) (f : DiskMeanLipschitzSpace p α)
    (z : ℂ) : (c • f) z = c * f z := rfl
@[simp, grind =] theorem real_smul_apply [Fact (1 ≤ p)] (r : ℝ) (f : DiskMeanLipschitzSpace p α)
    (z : ℂ) : (r • f) z = (r : ℂ) * f z := rfl

variable [Fact (1 ≤ p)]

/-- Additive commutative group structure on `DiskMeanLipschitzSpace p α`. -/
instance instAddCommGroup : AddCommGroup (DiskMeanLipschitzSpace p α) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

private lemma seminorm_zero : (0 : DiskMeanLipschitzSpace p α).seminorm = 0 :=
  le_antisymm ((seminorm_le_iff _).mpr fun _ _ ↦
    (radialWeight_zero (zero_lt_one.trans_le Fact.out) α _).le) (seminorm_nonneg _)

private lemma seminorm_neg (f : DiskMeanLipschitzSpace p α) : (-f).seminorm = f.seminorm := by
  dsimp only [seminorm]; congr 1; ext; congr 1; congr 1
  simp only [DiskHardySpace.radialMean_def]; congr 1; funext θ
  change ‖deriv (fun w ↦ -f w) _‖ ^ p = ‖deriv f _‖ ^ p; rw [deriv.fun_neg, norm_neg]

private lemma seminorm_add_le (f g : DiskMeanLipschitzSpace p α) :
    (f + g).seminorm ≤ f.seminorm + g.seminorm :=
  (seminorm_le_iff _).mpr fun _ hr ↦
    (radialWeight_add_le Fact.out α f.differentiableOn g.differentiableOn hr).trans
      (add_le_add (f.one_sub_rpow_mul_radialMean_rpow_le_seminorm hr)
        (g.one_sub_rpow_mul_radialMean_rpow_le_seminorm hr))

/-- Homogeneity `(c • f).seminorm = ‖c‖ * f.seminorm`. -/
theorem seminorm_smul (c : ℂ) (f : DiskMeanLipschitzSpace p α) :
    (c • f).seminorm = ‖c‖ * f.seminorm := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  refine le_antisymm ((seminorm_le_iff _).mpr fun r hr ↦ by
    rw [show (⇑(c • f) : ℂ → ℂ) = fun z ↦ c * f z from rfl,
      radialWeight_smul_eq hp0 α c f.differentiableOn hr]
    exact mul_le_mul_of_nonneg_left (f.one_sub_rpow_mul_radialMean_rpow_le_seminorm hr)
      (norm_nonneg c)) ?_
  by_cases hc : c = 0
  · rw [hc, norm_zero, zero_mul]; exact seminorm_nonneg _
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← le_div_iff₀' hcpos, seminorm_le_iff]; intro r hr; rw [le_div_iff₀' hcpos]
  have h1 := (c • f).one_sub_rpow_mul_radialMean_rpow_le_seminorm hr
  rwa [show (⇑(c • f) : ℂ → ℂ) = fun z ↦ c * f z from rfl,
    radialWeight_smul_eq hp0 α c f.differentiableOn hr] at h1

/-- Constant bounding `‖deriv f z‖ / f.seminorm` on `Metric.closedBall (0 : ℂ) R`. -/
@[expose]
def derivBoundConst (α R : ℝ) : ℝ :=
  (2 / (1 - R)) * max (((1 - R) / 2) ^ (α - 1)) ((1 / 2 : ℝ) ^ (α - 1))

/-- Nonnegativity of `derivBoundConst α R` for `R < 1`. -/
theorem derivBoundConst_nonneg (α : ℝ) {R : ℝ} (hR1 : R < 1) : 0 ≤ derivBoundConst α R :=
  mul_nonneg (div_nonneg zero_le_two (sub_nonneg.mpr hR1.le))
    ((Real.rpow_nonneg (by linarith) _).trans (le_max_left _ _))

private lemma norm_deriv_le_radialMean_one {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv g z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) *
      DiskHardySpace.radialMean 1 (deriv g) ((1 + ‖z‖) / 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (1 + ‖z‖) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hdiff_cl : DiffContOnCl ℂ (deriv g) (ball (0 : ℂ) r) :=
    ((hg.deriv isOpen_ball).mono (closedBall_subset_ball hr1)).diffContOnCl_ball subset_rfl
  have hcauchy := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hzr)
  have hd_cont : Continuous (fun θ : ℝ ↦ ‖deriv g (circleMap 0 r θ)‖) :=
    ((hg.deriv isOpen_ball).continuousOn.comp_continuous (continuous_circleMap 0 r)
      fun θ ↦ mem_ball_zero_iff.mpr (by simpa [abs_of_pos hr0] using hr1)).norm
  have hrhs_cont : Continuous (fun θ : ℝ ↦ (r - ‖z‖)⁻¹ * ‖deriv g (circleMap 0 r θ)‖ * r) :=
    (continuous_const.mul hd_cont).mul continuous_const
  have hnorm_ci : ‖deriv g z‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - ‖z‖)⁻¹ * ‖deriv g (circleMap 0 r θ)‖ * r := by
    rw [← hcauchy, circleIntegral, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul,
      _root_.Complex.norm_ofNat, _root_.Complex.norm_of_nonneg Real.pi_pos.le,
      _root_.Complex.norm_I, mul_one]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
      Real.two_pi_pos.le).trans (intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_
      (hrhs_cont.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_)) (by positivity)
    · have hlhs_cont : Continuous (fun θ : ℝ ↦
          ‖deriv (circleMap 0 r) θ • ((circleMap 0 r θ - z)⁻¹ • deriv g (circleMap 0 r θ))‖) := by
        have hrew : (fun θ : ℝ ↦
            ‖deriv (circleMap 0 r) θ • ((circleMap 0 r θ - z)⁻¹ • deriv g (circleMap 0 r θ))‖) =
            fun θ : ℝ ↦ ‖(circleMap 0 r θ * _root_.Complex.I) *
              ((circleMap 0 r θ - z)⁻¹ * deriv g (circleMap 0 r θ))‖ :=
          funext fun θ ↦ by rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
        rw [hrew]
        refine (((continuous_circleMap 0 r).mul continuous_const).mul
          ((Continuous.inv₀ ((continuous_circleMap 0 r).sub continuous_const) fun θ heq ↦ by
            have hnorm := congrArg norm (sub_eq_zero.mp heq)
            rw [norm_circleMap_zero, abs_of_pos hr0] at hnorm; linarith).mul
            ((hg.deriv isOpen_ball).continuousOn.comp_continuous (continuous_circleMap 0 r)
              fun θ ↦ mem_ball_zero_iff.mpr (by simpa [abs_of_pos hr0] using hr1)))).norm
      exact hlhs_cont.intervalIntegrable 0 (2 * Real.pi)
    · simp only [smul_eq_mul, deriv_circleMap, norm_mul, norm_inv, norm_circleMap_zero,
        abs_of_pos hr0, _root_.Complex.norm_I, mul_one]
      have hsub_le : r - ‖z‖ ≤ ‖circleMap 0 r θ - z‖ := by
        simpa [norm_circleMap_zero, abs_of_pos hr0] using norm_sub_norm_le (circleMap 0 r θ) z
      calc r * (‖circleMap 0 r θ - z‖⁻¹ * ‖deriv g (circleMap 0 r θ)‖)
          ≤ r * ((r - ‖z‖)⁻¹ * ‖deriv g (circleMap 0 r θ)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (inv_anti₀ (sub_pos.mpr hzr) hsub_le) (norm_nonneg _)) hr0.le
        _ = (r - ‖z‖)⁻¹ * ‖deriv g (circleMap 0 r θ)‖ * r := by ring
  have hmean : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - ‖z‖)⁻¹ * ‖deriv g (circleMap 0 r θ)‖ * r =
      ((1 + ‖z‖) / (1 - ‖z‖)) * DiskHardySpace.radialMean 1 (deriv g) r := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      DiskHardySpace.radialMean_eq_intervalIntegral]
    simp only [Real.rpow_one, circleMap, zero_add]
    have hexp_comm : ∀ θ : ℝ,
        ‖deriv g ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I))‖ =
        ‖deriv g ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))‖ := fun θ ↦ by
      rw [mul_comm (θ : ℂ) _root_.Complex.I]
    simp_rw [hexp_comm]
    have h1z_ne : 1 - ‖z‖ ≠ 0 := (sub_pos.mpr hz1).ne'
    have hr_div : r / (r - ‖z‖) = (1 + ‖z‖) / (1 - ‖z‖) := by
      have hr_sub : r - ‖z‖ = (1 - ‖z‖) / 2 := by dsimp [r]; ring
      rw [hr_sub]; dsimp [r]; field_simp [h1z_ne]
    calc (2 * Real.pi)⁻¹ * (((r - ‖z‖)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv g ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))‖) * r)
        = (r / (r - ‖z‖)) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv g ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))‖) := by ring
      _ = ((1 + ‖z‖) / (1 - ‖z‖)) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv g ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))‖) := by
          rw [hr_div]
  exact hmean ▸ hnorm_ci

/-- Interior derivative bound `‖deriv f z‖ ≤ derivBoundConst α R * f.seminorm` on
`Metric.closedBall (0 : ℂ) R` (`R < 1`). -/
theorem norm_deriv_le_of_mem_closedBall (f : DiskMeanLipschitzSpace p α) {R : ℝ} (hR1 : R < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖deriv f z‖ ≤ derivBoundConst α R * f.seminorm := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
  let r : ℝ := (1 + ‖z‖) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hm1_le_mp : DiskHardySpace.radialMean 1 (deriv f) r ≤
      (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) := by
    set q : ℝ≥0∞ := ENNReal.ofReal p
    have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal Fact.out
    have hle := radialSliceELpNorm_le_of_le hq1 (deriv f) r
    rw [radialSliceELpNorm_eq_ofReal_radialMean one_ne_zero ENNReal.one_ne_top
        f.analyticOnNhd.deriv.continuousOn hr0.le hr1,
      radialSliceELpNorm_eq_ofReal_radialMean (zero_lt_one.trans_le hq1).ne' ENNReal.ofReal_ne_top
        f.analyticOnNhd.deriv.continuousOn hr0.le hr1,
      ENNReal.toReal_one, one_div_one, Real.rpow_one, ENNReal.toReal_ofReal hp0.le] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p _ r) _)).mp hle
  have hm1_bd : DiskHardySpace.radialMean 1 (deriv f) r ≤ (1 - r) ^ (α - 1) * f.seminorm := by
    calc DiskHardySpace.radialMean 1 (deriv f) r
        ≤ (1 - r) ^ (α - 1) *
            ((1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p)) := by
          rw [← mul_assoc, ← Real.rpow_add h1r_pos,
            show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, one_mul]
          exact hm1_le_mp
      _ ≤ (1 - r) ^ (α - 1) * f.seminorm :=
          mul_le_mul_of_nonneg_left (f.one_sub_rpow_mul_radialMean_rpow_le_seminorm ⟨hr0, hr1⟩)
            (Real.rpow_nonneg h1r_pos.le _)
  have h1r_eq : 1 - r = (1 - ‖z‖) / 2 := by dsimp [r]; ring
  have hrat : (1 + ‖z‖) / (1 - ‖z‖) ≤ 2 / (1 - R) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hz1) (sub_pos.mpr hR1)]; nlinarith [norm_nonneg z]
  have hpow_bd : (1 - r) ^ (α - 1) ≤
      max (((1 - R) / 2) ^ (α - 1)) ((1 / 2 : ℝ) ^ (α - 1)) := by
    rw [h1r_eq]; rcases le_total 0 (α - 1) with hα | hα
    · exact (Real.rpow_le_rpow (by linarith) (by linarith [norm_nonneg z]) hα).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hα).trans
        (le_max_left _ _)
  calc ‖deriv f z‖
      ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * DiskHardySpace.radialMean 1 (deriv f) r :=
        norm_deriv_le_radialMean_one f.differentiableOn (mem_ball_zero_iff.mpr hz1)
    _ ≤ (2 / (1 - R)) * ((1 - r) ^ (α - 1) * f.seminorm) :=
        mul_le_mul hrat hm1_bd (DiskHardySpace.radialMean_nonneg 1 _ r) (by positivity)
    _ ≤ derivBoundConst α R * f.seminorm := by
        dsimp [derivBoundConst]; rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_bd (by positivity)) f.seminorm_nonneg

/-- Normed additive commutative group structure on `DiskMeanLipschitzSpace p α` with
`‖f‖ = ‖f 0‖ + f.seminorm`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskMeanLipschitzSpace p α) where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f 0‖ + f.seminorm
  dist f g := ‖(-f + g) 0‖ + (-f + g).seminorm
  dist_self f := by simp [seminorm_zero]
  dist_comm f g := by rw [show -f + g = -(-g + f) by abel, neg_apply, norm_neg, seminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, add_apply]
    linarith [norm_add_le ((-f + g) 0) ((-g + h) 0), seminorm_add_le (-f + g) (-g + h)]
  eq_of_dist_eq_zero {f g} h := by
    have h0 : (-f + g) 0 = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg])
    have hsem : (-f + g).seminorm = 0 :=
      by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg]
    exact neg_add_eq_zero.mp <| ext_on_ball fun z hz ↦
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (-f + g).differentiableOn (fun w hw ↦ norm_eq_zero.mp (le_antisymm
          (((-f + g).norm_deriv_le_of_mem_closedBall (mem_ball_zero_iff.mp hw)
            (mem_closedBall_zero_iff.mpr le_rfl)).trans_eq (by rw [hsem, mul_zero]))
          (norm_nonneg _))) hz (mem_ball_self one_pos)).trans h0
  dist_eq _ _ := rfl

/-- Complex normed vector space structure on `DiskMeanLipschitzSpace p α`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (DiskMeanLipschitzSpace p α) where
  one_smul _ := by ext; simp [smul_apply]
  mul_smul _ _ _ := by ext; simp [smul_apply, mul_assoc]
  smul_zero _ := by ext; simp [smul_apply]
  smul_add _ _ _ := by ext; simp [smul_apply, mul_add]
  add_smul _ _ _ := by ext; simp [smul_apply, add_mul]
  zero_smul _ := by ext; simp [smul_apply]
  norm_smul_le c f := by
    change ‖(c • f) 0‖ + (c • f).seminorm ≤ ‖c‖ * (‖f 0‖ + f.seminorm)
    rw [smul_apply, norm_mul, seminorm_smul, mul_add]

/-- Real normed vector space structure on `DiskMeanLipschitzSpace p α`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskMeanLipschitzSpace p α) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [real_smul_apply, mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [real_smul_apply]
  add_smul _ _ _ := by ext; simp [real_smul_apply, add_mul]
  zero_smul _ := by ext; simp
  norm_smul_le r f := by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖
    simpa only [_root_.Complex.norm_real] using norm_smul_le (r : ℂ) f

/-- Compatibility of real and complex scalar multiplication on `DiskMeanLipschitzSpace p α`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskMeanLipschitzSpace p α) where
  smul_assoc _ _ _ := by
    ext
    simp only [real_smul_apply, smul_apply, Algebra.smul_def, _root_.Complex.coe_algebraMap,
      mul_assoc]

/-- Exact mean Lipschitz norm formula `‖f‖ = ‖f 0‖ + f.seminorm`. -/
theorem norm_eq (f : DiskMeanLipschitzSpace p α) : ‖f‖ = ‖f 0‖ + f.seminorm := rfl

/-- Evaluation at `0` is bounded by `‖f‖`. -/
theorem norm_apply_zero_le (f : DiskMeanLipschitzSpace p α) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_eq]; linarith [f.seminorm_nonneg]

/-- `f.seminorm ≤ ‖f‖` for every `f : DiskMeanLipschitzSpace p α`. -/
theorem seminorm_le_norm (f : DiskMeanLipschitzSpace p α) : f.seminorm ≤ ‖f‖ := by
  rw [norm_eq]; linarith [norm_nonneg (f 0)]

/-- Characterization of `‖f‖ ≤ C` via radial derivative means on `Set.Ioo (0 : ℝ) 1`. -/
theorem norm_le_iff (f : DiskMeanLipschitzSpace p α) {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv f) r) ^ (1 / p) ≤ C - ‖f 0‖ := by
  rw [norm_eq, ← le_sub_iff_add_le', f.seminorm_le_iff]

/-- Uniform interior pointwise bound on `Metric.closedBall (0 : ℂ) R` (`R < 1`). -/
theorem norm_apply_le_of_mem_closedBall (f : DiskMeanLipschitzSpace p α) {R : ℝ} (hR1 : R < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : ‖f z‖ ≤ (1 + derivBoundConst α R) * ‖f‖ := by
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
  have hsub : ‖f z - f 0‖ ≤ derivBoundConst α R * f.seminorm := by
    by_cases hz0 : z = 0
    · simp [hz0, mul_nonneg (derivBoundConst_nonneg α hR1) f.seminorm_nonneg]
    have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by rw [norm_div, _root_.Complex.norm_of_nonneg hzr.le, div_self hzr.ne']
    have hpath : ∀ t ∈ uIcc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ closedBall (0 : ℂ) R := fun t ht ↦ by
      rw [uIcc_of_le hzr.le] at ht
      rw [mem_closedBall_zero_iff, norm_mul, hu, mul_one, _root_.Complex.norm_of_nonneg ht.1]
      exact ht.2.trans hzR
    let γ' : ℝ → ℂ := fun t ↦ deriv f ((t : ℂ) * u) * u
    have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) ‖z‖) :=
      (f.analyticOnNhd.deriv.continuousOn.comp
        (_root_.Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ closedBall_subset_ball hR1 (hpath t ht)).mul continuousOn_const
    have hftc : ∫ t in (0 : ℝ)..‖z‖, γ' t = f z - f 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
        (show HasDerivAt (fun s : ℂ ↦ f (s * u)) (γ' t) (t : ℂ) by
          simpa [Function.comp_def, γ'] using
            (f.differentiableOn.differentiableAt
              (isOpen_ball.mem_nhds (closedBall_subset_ball hR1 (hpath t ht)))).hasDerivAt.comp
              (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal)
        hγ'_cont.intervalIntegrable]
      simp [mul_div_cancel₀ z (_root_.Complex.ofReal_ne_zero.mpr hzr.ne'), u]
    calc ‖f z - f 0‖ = ‖∫ t in (0 : ℝ)..‖z‖, γ' t‖ := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..‖z‖, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm hzr.le
      _ ≤ ∫ _ in (0 : ℝ)..‖z‖, derivBoundConst α R * f.seminorm :=
          intervalIntegral.integral_mono_on hzr.le hγ'_cont.norm.intervalIntegrable
            intervalIntegrable_const fun t ht ↦ by
              simpa [γ', hu] using f.norm_deriv_le_of_mem_closedBall hR1
                (hpath t (by rw [uIcc_of_le hzr.le]; exact ht))
      _ = ‖z‖ * (derivBoundConst α R * f.seminorm) := by simp [mul_left_comm]
      _ ≤ 1 * (derivBoundConst α R * f.seminorm) :=
          mul_le_mul_of_nonneg_right hz1.le
            (mul_nonneg (derivBoundConst_nonneg α hR1) f.seminorm_nonneg)
      _ = derivBoundConst α R * f.seminorm := one_mul _
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
  have hdbc := derivBoundConst_nonneg α hR1
  have h0_le := f.norm_apply_zero_le; have hs_le := f.seminorm_le_norm; nlinarith

/-- Continuous point evaluation functional $f \mapsto f(z)$ on `DiskMeanLipschitzSpace p α`. -/
@[expose]
def evalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DiskMeanLipschitzSpace p α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun f g ↦ add_apply f g z,
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + derivBoundConst α ‖z‖) fun f ↦
      f.norm_apply_le_of_mem_closedBall (mem_ball_zero_iff.mp hz)
        (mem_closedBall_zero_iff.mpr le_rfl)

@[simp, grind =] theorem evalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : DiskMeanLipschitzSpace p α) : evalCLM hz f = f z := rfl

/-- Continuous derivative evaluation functional $f \mapsto f'(z)$ on
`DiskMeanLipschitzSpace p α`. -/
@[expose]
def derivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DiskMeanLipschitzSpace p α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : DiskMeanLipschitzSpace p α ↦ deriv f z,
      map_add' := fun f g ↦ deriv_fun_add
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
        (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)),
      map_smul' := fun c f ↦ deriv_const_mul c
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) }
    (derivBoundConst α ‖z‖) fun f ↦
      (f.norm_deriv_le_of_mem_closedBall (mem_ball_zero_iff.mp hz)
        (mem_closedBall_zero_iff.mpr le_rfl)).trans
        (mul_le_mul_of_nonneg_left f.seminorm_le_norm
          (derivBoundConst_nonneg α (mem_ball_zero_iff.mp hz)))

@[simp, grind =] theorem derivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : DiskMeanLipschitzSpace p α) : derivEvalCLM hz f = deriv f z := rfl

/-- `PaperLib.Complex.DiskMeanLipschitzSpace p α` is a complete metric space (hence a complex
Banach space) for every `1 ≤ p` and `α : ℝ`. -/
instance instCompleteSpace : CompleteSpace (DiskMeanLipschitzSpace p α) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ u n z) := fun z ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε; by_cases hz : z ∈ ball (0 : ℂ) 1
    · set C : ℝ := 1 + derivBoundConst α ‖z‖
      have hC : 0 < C := by dsimp [C]; linarith [derivBoundConst_nonneg α (mem_ball_zero_iff.mp hz)]
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← sub_apply]
      exact ((u m - u n).norm_apply_le_of_mem_closedBall (mem_ball_zero_iff.mp hz)
        (mem_closedBall_zero_iff.mpr le_rfl)).trans_lt <|
        (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hC).trans_eq
          (mul_div_cancel₀ ε hC.ne')
    · exact ⟨0, fun m _ n _ ↦ by
        simp [(u m).apply_eq_zero_of_notMem hz, (u n).apply_eq_zero_of_notMem hz, hε]⟩
  choose g hg using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hg_zero : ∀ z, z ∉ ball (0 : ℂ) 1 → g z = 0 := fun z hz ↦ by
    have hlim := hg z
    rw [show (fun n ↦ u n z) = fun _ ↦ (0 : ℂ) from
      funext fun n ↦ (u n).apply_eq_zero_of_notMem hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne; · simp [TendstoUniformlyOn]
    obtain ⟨z₀, hz₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hR1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
    set C : ℝ := 1 + derivBoundConst α ‖z₀‖
    have hC : 0 < C := by dsimp [C]; linarith [derivBoundConst_nonneg α hR1]
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / (2 * C)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hle : ∀ m ≥ N, dist (u m z) (u n z) ≤ C * (ε / (2 * C)) := fun m hm ↦ by
      rw [dist_eq_norm, ← sub_apply]
      exact ((u m - u n).norm_apply_le_of_mem_closedBall hR1
        (mem_closedBall_zero_iff.mpr (hmax hz))).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN m hm n hn).le) hC.le)
    exact ((le_of_tendsto ((hg z).dist tendsto_const_nhds) (Filter.eventually_atTop.mpr ⟨N, hle⟩))
      |>.trans_eq (by field_simp [hC.ne'])).trans_lt (half_lt_self hε)
  have hu_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1) :=
    Eventually.of_forall fun n ↦ (u n).differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hloc.differentiableOn hu_diff isOpen_ball
  have hrm_tend : ∀ (v : ℕ → ℂ → ℂ) (h : ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (v n) (ball (0 : ℂ) 1)) →
      TendstoLocallyUniformlyOn v h atTop (ball (0 : ℂ) 1) →
      ∀ r ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ (1 - r) ^ (1 - α) *
          (DiskHardySpace.radialMean p (deriv (v n)) r) ^ (1 / p)) atTop
          (𝓝 ((1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv h) r) ^ (1 / p))) := by
    intro v h hv_diff hv_loc r hr
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      hv_loc.differentiableOn (Eventually.of_forall hv_diff) isOpen_ball
    have hunif_d : TendstoUniformlyOn (fun n ↦ deriv (v n)) (deriv h) atTop
        (closedBall (0 : ℂ) r) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
        (hv_loc.deriv (Eventually.of_forall hv_diff) isOpen_ball)
        (closedBall (0 : ℂ) r) (closedBall_subset_ball hr.2) (isCompact_closedBall 0 r)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      ((hh_diff.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hr.2))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif_d) 1 one_pos)
    let B : ℝ := max M 0 + 1
    have hcirc_mem : ∀ θ : AddCircle (1 : ℝ),
        (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) r := fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
    have hint_tend : Tendsto (fun n ↦ DiskHardySpace.radialMean p (deriv (v (n + N₀))) r) atTop
        (𝓝 (DiskHardySpace.radialMean p (deriv h) r)) := by
      simp only [DiskHardySpace.radialMean_def]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ p)
        (fun n ↦ (((hv_diff (n + N₀)).deriv isOpen_ball).continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
          fun θ ↦ closedBall_subset_ball hr.2 (hcirc_mem θ)).norm.rpow_const
            (fun _ ↦ Or.inr hp0.le) |>.aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
        (Eventually.of_forall fun θ ↦
          ((hunif_d.tendsto_at (hcirc_mem θ)).comp (tendsto_add_atTop_nat N₀)).norm.rpow_const
            (Or.inr hp0.le))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      have hd1 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n) _ (hcirc_mem θ)).le
      rw [dist_eq_norm, norm_sub_rev] at hd1
      have hd2 := (hM _ (hcirc_mem θ)).trans (le_max_left M 0)
      have htri := norm_add_le
        (deriv (v (n + N₀)) ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          deriv h ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        (deriv h ((r : ℂ) * PolydiscHardyCore.circleChar θ))
      rw [sub_add_cancel] at htri
      dsimp [B]; linarith
    exact tendsto_const_nhds.mul
      (((tendsto_add_atTop_iff_nat N₀).mp hint_tend).rpow_const
        (Or.inr (one_div_nonneg.mpr hp0.le)))
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      ‖g 0 - u m 0‖ +
        (⨆ r : {r : ℝ // r ∈ Ioo (0 : ℝ) 1},
          (1 - r.val) ^ (1 - α) *
            (DiskHardySpace.radialMean p (deriv fun z ↦ g z - u m z) r.val) ^ (1 / p)) ≤ ε ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        (1 - r) ^ (1 - α) *
          (DiskHardySpace.radialMean p (deriv fun z ↦ g z - u m z) r) ^ (1 / p) ≤
            ε - ‖g 0 - u m 0‖ := by
    intro ε hε; obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hpt_b : ∀ r ∈ Ioo (0 : ℝ) 1,
        ‖g 0 - u m 0‖ + (1 - r) ^ (1 - α) *
          (DiskHardySpace.radialMean p (deriv fun z ↦ g z - u m z) r) ^ (1 / p) ≤ ε / 2 :=
      fun r hr ↦ by
        have hloc_sub : TendstoLocallyUniformlyOn (fun n z ↦ u n z - u m z)
            (fun z ↦ g z - u m z) atTop (ball (0 : ℂ) 1) := by
          rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hloc ⊢
          intro K hK_sub hK_comp
          exact (hloc K hK_sub hK_comp).sub
            (fun _ hv ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hv)
        refine le_of_tendsto (((hg 0).sub tendsto_const_nhds).norm.add
          (hrm_tend (fun n z ↦ u n z - u m z) (fun z ↦ g z - u m z)
            (fun n ↦ (u n).differentiableOn.sub (u m).differentiableOn) hloc_sub r hr))
          (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have h1 := (u n - u m).one_sub_rpow_mul_radialMean_rpow_le_seminorm hr
        have hdeq_nm : (⇑(u n - u m) : ℂ → ℂ) = fun z ↦ u n z - u m z := rfl
        rw [hdeq_nm, radialMean_congr_ball p (deriv_eqOn_ball fun _ _ ↦ rfl) hr] at h1
        have hlt : ‖u n - u m‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn m hm
        rw [norm_eq, sub_apply] at hlt
        linarith
    have : Nonempty {r : ℝ // r ∈ Ioo (0 : ℝ) 1} := ⟨⟨1 / 2, by norm_num⟩⟩
    have hsup := ciSup_le fun r : {r : ℝ // r ∈ Ioo (0 : ℝ) 1} ↦
      show (1 - r.val) ^ (1 - α) *
        (DiskHardySpace.radialMean p (deriv fun z ↦ g z - u m z) r.val) ^ (1 / p) ≤
          ε / 2 - ‖g 0 - u m 0‖ by linarith [hpt_b r.val r.property]
    exact ⟨by linarith, fun r hr ↦ by linarith [hpt_b r hr]⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 one_pos
  let f : DiskMeanLipschitzSpace p α := ⟨g, hg_diff, hg_zero, ⟨1 + (u N₀).seminorm, fun r hr ↦ by
    rw [radialMean_congr_ball p (deriv_eqOn_ball (f := g)
      (g := fun w ↦ (g w - u N₀ w) + u N₀ w) fun _ _ ↦ by ring) hr]
    calc (1 - r) ^ (1 - α) *
          (DiskHardySpace.radialMean p (deriv fun w ↦ (g w - u N₀ w) + u N₀ w) r) ^ (1 / p)
        ≤ (1 - r) ^ (1 - α) *
            (DiskHardySpace.radialMean p (deriv fun w ↦ g w - u N₀ w) r) ^ (1 / p) +
          (1 - r) ^ (1 - α) * (DiskHardySpace.radialMean p (deriv (u N₀)) r) ^ (1 / p) :=
          radialWeight_add_le Fact.out α
            (hg_diff.sub (u N₀).differentiableOn) (u N₀).differentiableOn hr
      _ ≤ (1 - ‖g 0 - u N₀ 0‖) + (u N₀).seminorm :=
          add_le_add ((hN₀ N₀ le_rfl).2 r hr)
            ((u N₀).one_sub_rpow_mul_radialMean_rpow_le_seminorm hr)
      _ ≤ 1 + (u N₀).seminorm := by linarith [norm_nonneg (g 0 - u N₀ 0)]⟩⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_eq, sub_apply,
    show (f - u n).seminorm =
        ⨆ r : {r : ℝ // r ∈ Ioo (0 : ℝ) 1},
          (1 - r.val) ^ (1 - α) *
            (DiskHardySpace.radialMean p (deriv fun z ↦ g z - u n z) r.val) ^ (1 / p) by
      dsimp only [seminorm]; congr 1]
  exact (hN n hn).1.trans_lt (half_lt_self hε)

end BanachSpace
section Examples
variable {p α : ℝ}

/-- The monomial $z \mapsto z^n$ (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) in
`DiskMeanLipschitzSpace p α` for `1 ≤ p` and `α ≤ 1`. -/
def monomial (p α : ℝ) [Fact (1 ≤ p)] (hα : α ≤ 1) (n : ℕ) : DiskMeanLipschitzSpace p α :=
  mkOfDifferentiableOn (fun z : ℂ ↦ z ^ n) (differentiable_pow n).differentiableOn <| by
    have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
    refine ⟨n, fun r hr ↦ ?_⟩
    have h1r : (1 - r) ^ (1 - α) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hr.2.le) (by linarith [hr.1]) (sub_nonneg.mpr hα)
    have hd_pow : ∀ w : ℂ, deriv (fun z : ℂ ↦ z ^ n) w = (n : ℂ) * w ^ (n - 1) := fun w ↦ by simp
    have hmean : DiskHardySpace.radialMean p (deriv fun z : ℂ ↦ z ^ n) r ≤ (n : ℝ) ^ p := by
      simp only [DiskHardySpace.radialMean_def]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) p) (integrable_const _) (Eventually.of_forall fun θ ↦ ?_)
        ).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      have hz_norm : ‖(r : ℂ) * PolydiscHardyCore.circleChar θ‖ = r := by
        rw [norm_mul, _root_.Complex.norm_of_nonneg hr.1.le, PolydiscHardyCore.norm_circleChar,
          mul_one]
      rw [hd_pow, norm_mul, _root_.Complex.norm_natCast, norm_pow, hz_norm]
      exact mul_le_of_le_one_right (Nat.cast_nonneg n) (pow_le_one₀ hr.1.le hr.2.le)
    have hmean_rpow : (DiskHardySpace.radialMean p (deriv fun z : ℂ ↦ z ^ n) r) ^ (1 / p) ≤ n := by
      calc (DiskHardySpace.radialMean p (deriv fun z : ℂ ↦ z ^ n) r) ^ (1 / p)
          ≤ ((n : ℝ) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg p _ r) hmean (by positivity)
        _ = n := by
            rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact (mul_le_mul h1r hmean_rpow
      (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p _ r) _) zero_le_one).trans_eq
      (one_mul _)

@[simp, grind =] theorem monomial_apply_of_mem [Fact (1 ≤ p)] (hα : α ≤ 1) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : monomial p α hα n z = z ^ n := mkOfDifferentiableOn_of_mem _ _ _ hz
@[grind =] theorem monomial_apply_of_notMem [Fact (1 ≤ p)] (hα : α ≤ 1) (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : monomial p α hα n z = 0 := mkOfDifferentiableOn_of_notMem _ _ _ hz

/-- Nontriviality instance for `DiskMeanLipschitzSpace p α` (`1 ≤ p`, `α : ℝ`). -/
instance instNontrivial (p α : ℝ) [Fact (1 ≤ p)] : Nontrivial (DiskMeanLipschitzSpace p α) where
  exists_pair_ne := by
    let g1 : ℂ → ℂ := fun _ ↦ 1
    have hd_one : deriv g1 = 0 := funext fun _ ↦ deriv_const _ (1 : ℂ)
    have hd_zero : deriv (0 : ℂ → ℂ) = 0 := funext fun _ ↦ deriv_const _ (0 : ℂ)
    have hb1 : SatisfiesMeanLipschitzBound p α g1 := ⟨0, fun r _ ↦ by
      rw [hd_one, ← hd_zero, radialWeight_zero (zero_lt_one.trans_le Fact.out) α r]⟩
    refine ⟨mkOfDifferentiableOn g1 (differentiableOn_const 1) hb1, 0, fun h ↦ ?_⟩
    have h0 := DFunLike.congr_fun h 0
    rw [mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), zero_apply] at h0
    exact one_ne_zero h0

/-- `PaperLib.Complex.DiskMeanLipschitzSpace p α` ($1 \le p < \infty$, $\alpha \in \mathbb{R}$)
is an analytic Banach space on the open unit disc. -/
instance instIsDiskAnalyticBanachSpace (p α : ℝ) [Fact (1 ≤ p)] :
    IsDiskAnalyticBanachSpace (DiskMeanLipschitzSpace p α) where
  differentiableOn' := differentiableOn
  eq_zero_of_notMem' f {_} hz := f.apply_eq_zero_of_notMem hz
  continuous_eval' _ hz := (evalCLM hz).continuous
  add_apply' := add_apply
  smul_apply' := smul_apply
end Examples
end DiskMeanLipschitzSpace

/-! ### Embedding into the Bloch Space $\mathscr{B}(\mathbb{D})$ -/

section BlochEmbedding
local instance instFactOneLeOfOneLt (p : ℝ) [Fact (1 < p)] : Fact (1 ≤ p) :=
  ⟨(Fact.out : 1 < p).le⟩

private lemma intervalIntegral_mul_le_rpow_holder {s : ℝ} (hs : 1 < s) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hu_nn : ∀ θ, 0 ≤ u θ) (hv_nn : ∀ θ, 0 ≤ v θ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * v θ ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ s) ^ (1 / s) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ s.conjExponent) ^ (1 / s.conjExponent) := by
  have hpq : s.HolderConjugate s.conjExponent := Real.HolderConjugate.conjExponent hs
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hfin : ∀ (w : ℝ → ℝ) (q : ℝ), Continuous w → (∀ θ, 0 ≤ w θ) → 0 ≤ q →
      MeasureTheory.lintegral μ (fun θ ↦ ENNReal.ofReal (w θ) ^ q) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ ^ q) := fun w q hw hw_nn hq ↦ by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal ((hw.rpow_const fun _ ↦ Or.inr hq).integrableOn_Ioc)
        (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (hw_nn θ) q)]
    exact lintegral_congr fun θ ↦ ENNReal.ofReal_rpow_of_nonneg (hw_nn θ) hq
  have huv_int : IntegrableOn (fun θ ↦ u θ * v θ) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (hu.mul hv).integrableOn_Ioc
  have hprod : MeasureTheory.lintegral μ (fun θ ↦ ENNReal.ofReal (u θ) * ENNReal.ofReal (v θ)) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * v θ) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal huv_int
        (Eventually.of_forall fun θ ↦ mul_nonneg (hu_nn θ) (hv_nn θ))]
    exact lintegral_congr fun θ ↦ (ENNReal.ofReal_mul (hu_nn θ)).symm
  have hu_int_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ s :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ Real.rpow_nonneg (hu_nn θ) s
  have hv_int_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ s.conjExponent :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
      Real.rpow_nonneg (hv_nn θ) s.conjExponent
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun θ ↦ ENNReal.ofReal (u θ)) (g := fun θ ↦ ENNReal.ofReal (v θ))
    (hu.measurable.ennreal_ofReal.aemeasurable) (hv.measurable.ennreal_ofReal.aemeasurable)
  simp only [Pi.mul_apply] at hhold
  rw [hprod, hfin u s hu hu_nn hpq.nonneg, hfin v s.conjExponent hv hv_nn hpq.symm.nonneg,
    ENNReal.ofReal_rpow_of_nonneg hu_int_nn (one_div_nonneg.mpr hpq.nonneg),
    ENNReal.ofReal_rpow_of_nonneg hv_int_nn (one_div_nonneg.mpr hpq.symm.nonneg),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hu_int_nn _)] at hhold
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hu_int_nn _)
    (Real.rpow_nonneg hv_int_nn _))).mp hhold

/-- Existence of an explicit Bloch embedding constant for `1 < s`. -/
theorem exists_blochConst_of_gt_one {s : ℝ} (hs : 1 < s) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      ∀ {C : ℝ}, 0 ≤ C →
        (∀ r ∈ Ioo (0 : ℝ) 1,
          (1 - r) ^ (1 - 1 / s) * (DiskHardySpace.radialMean s (deriv f) r) ^ (1 / s) ≤ C) →
        ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ K * C := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hpq : s.HolderConjugate s.conjExponent := Real.HolderConjugate.conjExponent hs
  have hs'1 : 1 < s.conjExponent := hpq.symm.lt
  have hs'0 : 0 < s.conjExponent := hpq.symm.pos
  obtain ⟨C_FR, hC_FR_pos, hFR⟩ := forelliRudin_circle_integral_le hs'1
  let K : ℝ := max 1 ((2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / s) * C_FR ^ (1 / s.conjExponent) * 4)
  refine ⟨K, le_max_left _ _, fun {f} hf_diff {C} hC hbound z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let ρ : ℝ := (1 + ‖z‖) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  let r₀ : ℝ := ‖z‖ / ρ
  have hr₀0 : 0 ≤ r₀ := div_nonneg (norm_nonneg z) hρ0.le
  have hr₀1 : r₀ < 1 := (div_lt_one hρ0).mpr hzρ
  let φ : ℝ := _root_.Complex.arg z
  have hdiff_cl : DiffContOnCl ℂ (deriv f) (ball (0 : ℂ) ρ) :=
    ((hf_diff.deriv isOpen_ball).mono (closedBall_subset_ball hρ1)).diffContOnCl_ball subset_rfl
  have hcauchy := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hzρ)
  have hdenom : ∀ θ : ℝ, ‖circleMap 0 ρ θ - z‖ =
      ρ * ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖ :=
    fun θ ↦ by
      have hz_polar : (‖z‖ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ)) = z := by
        rw [mul_comm _root_.Complex.I (φ : ℂ)]
        exact _root_.Complex.norm_mul_exp_arg_mul_I z
      have hcirc_eq : circleMap 0 ρ θ =
          ((ρ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ))) *
            _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ)) := by
        simp only [circleMap, zero_add]
        rw [mul_comm (θ : ℂ) _root_.Complex.I, mul_assoc, ← _root_.Complex.exp_add]
        congr 2; push_cast; ring
      have hz_eq :
          z = ((ρ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ))) * (r₀ : ℂ) := by
        calc z = ((‖z‖ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ))) *
              ((ρ : ℂ) / (ρ : ℂ)) := by
              rw [hz_polar, div_self (_root_.Complex.ofReal_ne_zero.mpr hρ0.ne'), mul_one]
          _ = ((ρ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ))) * (r₀ : ℂ) := by
              rw [show (r₀ : ℂ) = (‖z‖ : ℂ) / (ρ : ℂ) from _root_.Complex.ofReal_div ‖z‖ ρ]
              ring
      have hunit : ‖_root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm _root_.Complex.I, _root_.Complex.norm_exp_ofReal_mul_I]
      have hconj_eq :
          ‖_root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ)) - (r₀ : ℂ)‖ =
          ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖ := by
        calc ‖_root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ)) - (r₀ : ℂ)‖
            = ‖_root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ)) *
                (1 - (r₀ : ℂ) * _root_.Complex.exp
                  (-(_root_.Complex.I * ((θ - φ : ℝ) : ℂ))))‖ := by
              rw [mul_sub, mul_one, mul_left_comm, ← _root_.Complex.exp_add, add_neg_cancel,
                _root_.Complex.exp_zero, mul_one]
          _ = ‖1 - (r₀ : ℂ) * _root_.Complex.exp
                (-(_root_.Complex.I * ((θ - φ : ℝ) : ℂ)))‖ := by
              rw [norm_mul, hunit, one_mul]
          _ = ‖star (1 - (r₀ : ℂ) * _root_.Complex.exp
                (-(_root_.Complex.I * ((θ - φ : ℝ) : ℂ))))‖ :=
              (norm_star _).symm
          _ = ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖ := by
              simp [← _root_.Complex.exp_conj, _root_.Complex.conj_ofReal]
      rw [hcirc_eq, hz_eq, ← mul_sub, norm_mul, norm_mul, _root_.Complex.norm_of_nonneg hρ0.le,
        show _root_.Complex.I * (φ : ℂ) = (φ : ℂ) * _root_.Complex.I by ring,
        _root_.Complex.norm_exp_ofReal_mul_I, mul_one, hconj_eq]
  have hdenom_pos : ∀ θ : ℝ,
      0 < ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖ :=
    fun θ ↦ lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
      have heq := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0.symm))
      rw [norm_one, norm_mul, _root_.Complex.norm_of_nonneg hr₀0,
        show _root_.Complex.I * ((θ - φ : ℝ) : ℂ) =
          ((θ - φ : ℝ) : ℂ) * _root_.Complex.I by ring,
        _root_.Complex.norm_exp_ofReal_mul_I, mul_one] at heq
      linarith
  let u : ℝ → ℝ :=
    fun θ ↦ ‖deriv f ((ρ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))‖
  let v : ℝ → ℝ :=
    fun θ ↦ ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖⁻¹
  have hu_cont : Continuous u :=
    ((hf_diff.deriv isOpen_ball).continuousOn.comp_continuous
      (continuous_const.mul (_root_.Complex.continuous_exp.comp
        (continuous_const.mul _root_.Complex.continuous_ofReal)))
      fun θ ↦ mem_ball_zero_iff.mpr (by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [norm_mul, _root_.Complex.norm_of_nonneg hρ0.le,
          show _root_.Complex.I * (θ : ℂ) = (θ : ℂ) * _root_.Complex.I by ring,
          _root_.Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ1)).norm
  have hv_cont : Continuous v :=
    Continuous.inv₀ (Continuous.norm (continuous_const.sub (continuous_const.mul
      (_root_.Complex.continuous_exp.comp (continuous_const.mul
        (_root_.Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))))))
      fun θ ↦ (hdenom_pos θ).ne'
  have hnorm_ci : ‖deriv f z‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * v θ := by
    rw [← hcauchy, circleIntegral, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul,
      _root_.Complex.norm_ofNat, _root_.Complex.norm_of_nonneg Real.pi_pos.le,
      _root_.Complex.norm_I, mul_one]
    refine mul_le_mul_of_nonneg_left
      ((intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
        (intervalIntegral.integral_congr fun θ _ ↦ ?_)) (by positivity)
    simp only [smul_eq_mul, deriv_circleMap, norm_mul, norm_inv, norm_circleMap_zero,
      abs_of_pos hρ0, _root_.Complex.norm_I, mul_one, hdenom θ]
    rw [mul_inv, show ρ * ((ρ⁻¹ * ‖1 - (r₀ : ℂ) *
          _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖⁻¹) *
        ‖deriv f (circleMap 0 ρ θ)‖) =
        (ρ * ρ⁻¹) * (‖deriv f (circleMap 0 ρ θ)‖ *
          ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * ((θ - φ : ℝ) : ℂ))‖⁻¹) by ring,
      mul_inv_cancel₀ hρ0.ne', one_mul]
    simp only [u, v, circleMap, zero_add, mul_comm (θ : ℂ) _root_.Complex.I]
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hu_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ s) ^ (1 / s) ≤
      (2 * Real.pi) ^ (1 / s) * (C * (1 - ρ) ^ (-(1 - 1 / s))) := by
    have hmean_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ s =
        (2 * Real.pi) * DiskHardySpace.radialMean s (deriv f) ρ := by
      rw [DiskHardySpace.radialMean_eq_intervalIntegral, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [hmean_eq, Real.mul_rpow Real.two_pi_pos.le (DiskHardySpace.radialMean_nonneg s _ ρ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Real.two_pi_pos.le _)
    calc (DiskHardySpace.radialMean s (deriv f) ρ) ^ (1 / s)
        = ((1 - ρ) ^ (1 - 1 / s) * (DiskHardySpace.radialMean s (deriv f) ρ) ^ (1 / s)) *
            (1 - ρ) ^ (-(1 - 1 / s)) := by
          rw [mul_comm ((1 - ρ) ^ (1 - 1 / s)), mul_assoc, ← Real.rpow_add h1ρ_pos,
            add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C * (1 - ρ) ^ (-(1 - 1 / s)) :=
          mul_le_mul_of_nonneg_right (hbound ρ ⟨hρ0, hρ1⟩) (Real.rpow_nonneg h1ρ_pos.le _)
  have hv_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ s.conjExponent) ^ (1 / s.conjExponent) ≤
      C_FR ^ (1 / s.conjExponent) * ((1 - ‖z‖) / 2) ^ (-(1 / s)) := by
    let g_per : ℝ → ℝ := fun t ↦
      ‖1 - (r₀ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (t : ℂ))‖ ^ (-s.conjExponent)
    have hper : Function.Periodic g_per (2 * Real.pi) := fun t ↦ by
      dsimp [g_per]
      rw [show _root_.Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        _root_.Complex.I * (t : ℂ) + 2 * Real.pi * _root_.Complex.I by push_cast; ring,
        _root_.Complex.exp_add, _root_.Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ s.conjExponent =
        ∫ t in (0 : ℝ)..(2 * Real.pi), g_per t := by
      simp_rw [show ∀ θ : ℝ, v θ ^ s.conjExponent = g_per (θ - φ) from fun θ ↦ by
        dsimp [v, g_per]; rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]]
      rw [intervalIntegral.integral_comp_sub_right g_per φ, zero_sub,
        show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring]
      simpa using hper.intervalIntegral_add_eq (-φ) 0
    have h1r₀_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀1
    have h1r₀_ge : (1 - ‖z‖) / 2 ≤ 1 - r₀ := by
      have h1r₀_eq : 1 - r₀ = (1 - ‖z‖) / (2 * ρ) := by
        dsimp [r₀, ρ]; field_simp [hρ0.ne']; ring
      rw [h1r₀_eq]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hz1.le) (by positivity) (by linarith)
    have hexp_eq : (1 - s.conjExponent) * (1 / s.conjExponent) = -(1 / s) := by
      have hinv := hpq.inv_add_inv_eq_one
      field_simp [hs0.ne', hs'0.ne'] at hinv ⊢; linarith
    calc (∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ s.conjExponent) ^ (1 / s.conjExponent)
        ≤ (C_FR * (1 - r₀) ^ (1 - s.conjExponent)) ^ (1 / s.conjExponent) :=
          Real.rpow_le_rpow (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
            Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
            (hshift ▸ hFR r₀ ⟨hr₀0, hr₀1⟩) (by positivity)
      _ = C_FR ^ (1 / s.conjExponent) * (1 - r₀) ^ (-(1 / s)) := by
          rw [Real.mul_rpow hC_FR_pos.le (Real.rpow_nonneg h1r₀_pos.le _),
            ← Real.rpow_mul h1r₀_pos.le, hexp_eq]
      _ ≤ C_FR ^ (1 / s.conjExponent) * ((1 - ‖z‖) / 2) ^ (-(1 / s)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) h1r₀_ge
              (neg_nonpos.mpr (one_div_nonneg.mpr hs0.le)))
            (Real.rpow_nonneg hC_FR_pos.le _)
  have h1ρ_eq : 1 - ρ = (1 - ‖z‖) / 2 := by dsimp [ρ]; ring
  have hhalf_pos : 0 < (1 - ‖z‖) / 2 := by linarith
  have hhold := intervalIntegral_mul_le_rpow_holder hs hu_cont hv_cont
    (fun _ ↦ norm_nonneg _) (fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
  have hc0 : 0 ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / s) * C_FR ^ (1 / s.conjExponent) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (Real.rpow_nonneg Real.two_pi_pos.le _)) (Real.rpow_nonneg hC_FR_pos.le _)
  calc (1 - ‖z‖ ^ 2) * ‖deriv f z‖
      ≤ (1 - ‖z‖ ^ 2) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * v θ) :=
        mul_le_mul_of_nonneg_left hnorm_ci (by nlinarith [norm_nonneg z])
    _ ≤ (1 - ‖z‖ ^ 2) * ((2 * Real.pi)⁻¹ *
          (((2 * Real.pi) ^ (1 / s) * (C * (1 - ρ) ^ (-(1 - 1 / s)))) *
            (C_FR ^ (1 / s.conjExponent) * ((1 - ‖z‖) / 2) ^ (-(1 / s))))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul hu_int hv_int
            (Real.rpow_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
              Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _) _)
            (mul_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _)
              (mul_nonneg hC (Real.rpow_nonneg h1ρ_pos.le _))))) (by positivity))
          (by nlinarith [norm_nonneg z])
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / s) * C_FR ^ (1 / s.conjExponent)) *
          (2 * (1 + ‖z‖)) * C := by
        rw [h1ρ_eq, show ((2 * Real.pi)⁻¹ * (((2 * Real.pi) ^ (1 / s) *
              (C * ((1 - ‖z‖) / 2) ^ (-(1 - 1 / s)))) *
              (C_FR ^ (1 / s.conjExponent) * ((1 - ‖z‖) / 2) ^ (-(1 / s))))) =
            ((2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / s) * C_FR ^ (1 / s.conjExponent)) *
              (((1 - ‖z‖) / 2) ^ (-(1 - 1 / s)) * ((1 - ‖z‖) / 2) ^ (-(1 / s))) * C by ring,
          ← Real.rpow_add hhalf_pos, show -(1 - 1 / s) + -(1 / s) = -1 by ring,
          Real.rpow_neg_one, inv_div]
        have h1z_ne : 1 - ‖z‖ ≠ 0 := (sub_pos.mpr hz1).ne'
        rw [show 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) by ring]
        field_simp [h1z_ne]
    _ ≤ ((2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / s) * C_FR ^ (1 / s.conjExponent) * 4) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hz1]) hc0) hC
    _ ≤ K * C := mul_le_mul_of_nonneg_right (le_max_right _ _) hC

/-- For `1 < s`, any holomorphic function on `Metric.ball (0 : ℂ) 1` belonging to the mean
Lipschitz class $\Lambda^s_{1/s}(\mathbb{D})$ satisfies `SatisfiesBlochBound`. -/
theorem satisfiesBlochBound_of_satisfiesMeanLipschitzBound {s : ℝ} (hs : 1 < s) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : SatisfiesMeanLipschitzBound s (1 / s) f) :
    SatisfiesBlochBound f := by
  obtain ⟨K, _, hK⟩ := exists_blochConst_of_gt_one hs
  rcases hf with ⟨C, hC⟩
  exact ⟨K * max C 0, fun z hz ↦
    hK hf_diff (le_max_right C 0) (fun r hr ↦ (hC r hr).trans (le_max_left C 0)) z hz⟩

namespace DiskMeanLipschitzSpace

/-- Continuous linear embedding
$\Lambda^s_{1/s}(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$ for `1 < s`. -/
def toDiskBlochSpace (s : ℝ) [Fact (1 < s)] :
    DiskMeanLipschitzSpace s (1 / s) →L[ℂ] DiskBlochSpace :=
  let K : ℝ := Classical.choose (exists_blochConst_of_gt_one (Fact.out : 1 < s))
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn
        (satisfiesBlochBound_of_satisfiesMeanLipschitzBound Fact.out f.differentiableOn
          f.satisfiesMeanLipschitzBound)
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          DiskBlochSpace.add_apply, add_apply]
      map_smul' := fun c f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz, RingHom.id_apply,
          DiskBlochSpace.smul_apply, smul_apply] }
    K fun f ↦ by
      obtain ⟨hK1, hK⟩ := Classical.choose_spec (exists_blochConst_of_gt_one (Fact.out : 1 < s))
      rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm, LinearMap.coe_mk, AddHom.coe_mk,
        DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), norm_eq]
      have hsem : (DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn
          (satisfiesBlochBound_of_satisfiesMeanLipschitzBound Fact.out f.differentiableOn
            f.satisfiesMeanLipschitzBound)).seminorm ≤ K * f.seminorm :=
        (DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ by
          rw [DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
          exact hK f.differentiableOn f.seminorm_nonneg
            (fun _ hr ↦ f.one_sub_rpow_mul_radialMean_rpow_le_seminorm hr) z hz
      nlinarith [norm_nonneg (f 0)]

@[simp, grind =]
theorem toDiskBlochSpace_apply (s : ℝ) [Fact (1 < s)] (f : DiskMeanLipschitzSpace s (1 / s))
    (z : ℂ) : toDiskBlochSpace s f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [toDiskBlochSpace]; exact DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz
  · rw [DiskBlochSpace.apply_eq_zero_of_notMem _ hz, f.apply_eq_zero_of_notMem hz]

/-! ### Monotone Exponent Embedding -/

/-- Radial weight comparison for `1 < p₁ ≤ p₂` using the Bloch bound on `DiskMeanLipschitzSpace`. -/
theorem radialWeight_le_of_le {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    (f : DiskMeanLipschitzSpace p₁ (1 / p₁)) [Fact (1 < p₁)] [Fact (1 < p₂)]
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) ^ (1 - 1 / p₂) * (DiskHardySpace.radialMean p₂ (deriv f) r) ^ (1 / p₂) ≤
      ‖toDiskBlochSpace p₁ f‖ ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂) := by
  have hp₁0 : 0 < p₁ := zero_lt_one.trans Fact.out
  have hp₂0 : 0 < p₂ := zero_lt_one.trans Fact.out
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  set B : ℝ := ‖toDiskBlochSpace p₁ f‖
  have hB : 0 ≤ B := norm_nonneg _
  have hd_pt : ∀ θ : AddCircle (1 : ℝ),
      ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤ B / (1 - r) := fun θ ↦ by
    have hmem : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
    have hbl := (toDiskBlochSpace p₁ f).one_sub_sq_mul_norm_deriv_le hmem
    have hdeq : deriv (toDiskBlochSpace p₁ f) ((r : ℂ) * PolydiscHardyCore.circleChar θ) =
        deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hmem, fun w _ ↦ toDiskBlochSpace_apply p₁ f w⟩)
    rw [hdeq, norm_mul, _root_.Complex.norm_of_nonneg hr.1.le,
      PolydiscHardyCore.norm_circleChar, mul_one] at hbl
    rw [le_div_iff₀ h1r_pos, mul_comm]
    calc (1 - r) * ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖
        ≤ (1 + r) * ((1 - r) * ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖) :=
          le_mul_of_one_le_left (mul_nonneg h1r_pos.le (norm_nonneg _)) (by linarith [hr.1])
      _ = (1 - r ^ 2) * ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ := by ring
      _ ≤ B := hbl
  have hmean_le : DiskHardySpace.radialMean p₂ (deriv f) r ≤
      (B / (1 - r)) ^ (p₂ - p₁) * DiskHardySpace.radialMean p₁ (deriv f) r := by
    simp only [DiskHardySpace.radialMean_def]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) p₂)
      (((((f.analyticOnNhd.deriv.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
          dsimp only [Pi.mul_apply]
          rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg hr.1.le,
            PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2).norm).rpow_const
        fun _ ↦ Or.inr hp₁0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _)
      (Eventually.of_forall fun θ ↦ ?_)
    have hsplit : ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p₂ =
        ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (p₂ - p₁) *
          ‖deriv f ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p₁ := by
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith [hp₂0] : p₂ - p₁ + p₁ ≠ 0)]; congr 1; ring
    dsimp only; rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hd_pt θ) (sub_nonneg.mpr hp))
      (Real.rpow_nonneg (norm_nonneg _) p₁)
  have hrpow1 : (DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₁) ≤
      f.seminorm * (1 - r) ^ (-(1 - 1 / p₁)) := by
    calc (DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₁)
        = ((1 - r) ^ (1 - 1 / p₁) * (DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₁)) *
            (1 - r) ^ (-(1 - 1 / p₁)) := by
          rw [mul_comm ((1 - r) ^ (1 - 1 / p₁)), mul_assoc, ← Real.rpow_add h1r_pos,
            add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ f.seminorm * (1 - r) ^ (-(1 - 1 / p₁)) :=
          mul_le_mul_of_nonneg_right (f.one_sub_rpow_mul_radialMean_rpow_le_seminorm hr)
            (Real.rpow_nonneg h1r_pos.le _)
  have hmean_rpow : (DiskHardySpace.radialMean p₂ (deriv f) r) ^ (1 / p₂) ≤
      (B ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂)) *
        (1 - r) ^ (-((p₂ - p₁) / p₂) + -(1 - 1 / p₁) * (p₁ / p₂)) := by
    have hsplit_p₂ : (DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₂) =
        ((DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₁)) ^ (p₁ / p₂) := by
      rw [← Real.rpow_mul (DiskHardySpace.radialMean_nonneg p₁ _ r)]
      congr 1; field_simp [hp₁0.ne', hp₂0.ne']
    calc (DiskHardySpace.radialMean p₂ (deriv f) r) ^ (1 / p₂)
        ≤ ((B / (1 - r)) ^ (p₂ - p₁) * DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₂) :=
          Real.rpow_le_rpow (DiskHardySpace.radialMean_nonneg p₂ _ r) hmean_le (by positivity)
      _ = ((B / (1 - r)) ^ (p₂ - p₁)) ^ (1 / p₂) *
            ((DiskHardySpace.radialMean p₁ (deriv f) r) ^ (1 / p₁)) ^ (p₁ / p₂) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hB h1r_pos.le) _)
            (DiskHardySpace.radialMean_nonneg p₁ _ r), hsplit_p₂]
      _ ≤ (B / (1 - r)) ^ ((p₂ - p₁) / p₂) *
            (f.seminorm * (1 - r) ^ (-(1 - 1 / p₁))) ^ (p₁ / p₂) := by
          rw [← Real.rpow_mul (div_nonneg hB h1r_pos.le), mul_one_div]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg p₁ _ r) _)
              hrpow1 (by positivity))
            (Real.rpow_nonneg (div_nonneg hB h1r_pos.le) _)
      _ = (B ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂)) *
            (1 - r) ^ (-((p₂ - p₁) / p₂) + -(1 - 1 / p₁) * (p₁ / p₂)) := by
          rw [Real.div_rpow hB h1r_pos.le,
            Real.mul_rpow f.seminorm_nonneg (Real.rpow_nonneg h1r_pos.le _),
            ← Real.rpow_mul h1r_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg h1r_pos.le, Real.rpow_add h1r_pos]
          ring
  have hexp_total : (1 - 1 / p₂) + (-((p₂ - p₁) / p₂) + -(1 - 1 / p₁) * (p₁ / p₂)) = 0 := by
    field_simp [hp₁0.ne', hp₂0.ne']; ring
  calc (1 - r) ^ (1 - 1 / p₂) * (DiskHardySpace.radialMean p₂ (deriv f) r) ^ (1 / p₂)
      ≤ (1 - r) ^ (1 - 1 / p₂) * ((B ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂)) *
          (1 - r) ^ (-((p₂ - p₁) / p₂) + -(1 - 1 / p₁) * (p₁ / p₂))) :=
        mul_le_mul_of_nonneg_left hmean_rpow (Real.rpow_nonneg h1r_pos.le _)
    _ = (B ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂)) *
          ((1 - r) ^ (1 - 1 / p₂) *
            (1 - r) ^ (-((p₂ - p₁) / p₂) + -(1 - 1 / p₁) * (p₁ / p₂))) := by ring
    _ = B ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂) := by
        rw [← Real.rpow_add h1r_pos, hexp_total, Real.rpow_zero, mul_one]

/-- Canonical inclusion of `DiskMeanLipschitzSpace p₁ (1 / p₁)` into
`DiskMeanLipschitzSpace p₂ (1 / p₂)` for `1 < p₁ ≤ p₂`. -/
@[expose]
def toHigherExponent {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) [Fact (1 < p₁)] [Fact (1 < p₂)]
    (f : DiskMeanLipschitzSpace p₁ (1 / p₁)) : DiskMeanLipschitzSpace p₂ (1 / p₂) :=
  mkOfDifferentiableOn (p := p₂) (α := 1 / p₂) f f.differentiableOn
    ⟨‖toDiskBlochSpace p₁ f‖ ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂),
      fun _ hr ↦ radialWeight_le_of_le hp f hr⟩

/-- Pointwise evaluation of `toHigherExponent` on `Metric.ball (0 : ℂ) 1`. -/
private lemma toHigherExponent_apply_of_mem {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    [Fact (1 < p₁)] [Fact (1 < p₂)] (f : DiskMeanLipschitzSpace p₁ (1 / p₁)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : toHigherExponent hp f z = f z :=
  mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Continuous linear embedding
$\Lambda^{p_1}_{1/p_1}(\mathbb{D}) \hookrightarrow \Lambda^{p_2}_{1/p_2}(\mathbb{D})$
for `1 < p₁` and `p₁ ≤ p₂`. -/
def embedOfLe {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) [Fact (1 < p₁)] [Fact (1 < p₂)] :
    DiskMeanLipschitzSpace p₁ (1 / p₁) →L[ℂ] DiskMeanLipschitzSpace p₂ (1 / p₂) :=
  have hp₁0 : 0 < p₁ := zero_lt_one.trans Fact.out
  have hp₂0 : 0 < p₂ := zero_lt_one.trans Fact.out
  let C_op : ℝ := ‖toDiskBlochSpace p₁‖ ^ ((p₂ - p₁) / p₂)
  LinearMap.mkContinuous
    { toFun := toHigherExponent hp
      map_add' := fun f g ↦ ext_on_ball fun z hz ↦ by
        simp only [toHigherExponent_apply_of_mem _ _ hz, add_apply]
      map_smul' := fun c f ↦ ext_on_ball fun z hz ↦ by
        simp only [toHigherExponent_apply_of_mem _ _ hz, RingHom.id_apply, smul_apply] }
    (1 + C_op) fun f ↦ by
      rw [norm_eq, LinearMap.coe_mk, AddHom.coe_mk,
        toHigherExponent_apply_of_mem hp f (mem_ball_self one_pos), norm_eq]
      have hsem : (toHigherExponent hp f).seminorm ≤ C_op * ‖f‖ :=
        (seminorm_le_iff _).mpr fun r hr ↦ by
          rw [radialMean_congr_ball p₂
            (deriv_eqOn_ball fun _ hz ↦ toHigherExponent_apply_of_mem hp f hz) hr]
          calc (1 - r) ^ (1 - 1 / p₂) * (DiskHardySpace.radialMean p₂ (deriv f) r) ^ (1 / p₂)
              ≤ ‖toDiskBlochSpace p₁ f‖ ^ ((p₂ - p₁) / p₂) * f.seminorm ^ (p₁ / p₂) :=
                radialWeight_le_of_le hp f hr
            _ ≤ (‖toDiskBlochSpace p₁‖ * ‖f‖) ^ ((p₂ - p₁) / p₂) * ‖f‖ ^ (p₁ / p₂) :=
                mul_le_mul
                  (Real.rpow_le_rpow (norm_nonneg _)
                    ((toDiskBlochSpace p₁).le_opNorm f) (div_nonneg (sub_nonneg.mpr hp) hp₂0.le))
                  (Real.rpow_le_rpow f.seminorm_nonneg f.seminorm_le_norm
                    (div_nonneg hp₁0.le hp₂0.le))
                  (Real.rpow_nonneg f.seminorm_nonneg _)
                  (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
            _ = C_op * ‖f‖ := by
                have hexp1 : (p₂ - p₁) / p₂ + p₁ / p₂ = 1 := by field_simp [hp₂0.ne']; ring
                rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg f), mul_assoc,
                  ← Real.rpow_add' (norm_nonneg f) (by rw [hexp1]; exact one_ne_zero),
                  hexp1, Real.rpow_one]
      have h0_le := f.norm_apply_zero_le
      rw [← norm_eq]; nlinarith [norm_nonneg (f 0), f.seminorm_nonneg, norm_nonneg C_op]

@[simp, grind =]
theorem embedOfLe_apply {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) [Fact (1 < p₁)] [Fact (1 < p₂)]
    (f : DiskMeanLipschitzSpace p₁ (1 / p₁)) (z : ℂ) : embedOfLe hp f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact toHigherExponent_apply_of_mem hp f hz
  · rw [apply_eq_zero_of_notMem _ hz, f.apply_eq_zero_of_notMem hz]
end DiskMeanLipschitzSpace

end BlochEmbedding

/-! ### Membership of $\log(1 - z)$ in $\Lambda^s_{1/s}(\mathbb{D})$ -/

section LogOneSub

/-- Holomorphicity of `z ↦ Complex.log (1 - z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_log_one_sub :
    DifferentiableOn ℂ (fun z : ℂ ↦ _root_.Complex.log (1 - z)) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hslit : 1 - z ∈ slitPlane := Or.inl (by
    simp only [sub_re, one_re]; linarith [mem_ball_zero_iff.mp hz, _root_.Complex.re_le_norm z])
  exact ((_root_.Complex.hasDerivAt_log hslit).comp z
    ((hasDerivAt_id z).const_sub 1)).differentiableAt.differentiableWithinAt

/-- For `1 < s`, `z ↦ Complex.log (1 - z)` satisfies `SatisfiesMeanLipschitzBound s (1 / s)`. -/
theorem satisfiesMeanLipschitzBound_log_one_sub {s : ℝ} (hs : 1 < s) :
    SatisfiesMeanLipschitzBound s (1 / s) (fun z : ℂ ↦ _root_.Complex.log (1 - z)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨C_FR, hC_FR_pos, hFR⟩ := forelliRudin_circle_integral_le hs
  refine ⟨((2 * Real.pi)⁻¹ * C_FR) ^ (1 / s), fun r hr ↦ ?_⟩
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have hmean : DiskHardySpace.radialMean s (deriv fun z : ℂ ↦ _root_.Complex.log (1 - z)) r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))‖ ^ (-s) := by
    rw [DiskHardySpace.radialMean_eq_intervalIntegral]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz_mem : (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_of_nonneg hr.1.le,
        show _root_.Complex.I * (θ : ℂ) = (θ : ℂ) * _root_.Complex.I by ring,
        _root_.Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    have hslit :
        1 - (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) ∈ slitPlane := Or.inl (by
      simp only [sub_re, one_re]
      linarith [mem_ball_zero_iff.mp hz_mem,
        _root_.Complex.re_le_norm ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))])
    have hd : deriv (fun z : ℂ ↦ _root_.Complex.log (1 - z))
        ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))) =
        -((1 - (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))⁻¹) := by
      simpa [Function.comp_def] using
        ((_root_.Complex.hasDerivAt_log hslit).comp
          ((r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)))
          ((hasDerivAt_id _).const_sub 1)).deriv
    rw [hd, norm_neg, norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  have hmean_le :
      (DiskHardySpace.radialMean s (deriv fun z : ℂ ↦ _root_.Complex.log (1 - z)) r) ^ (1 / s) ≤
        ((2 * Real.pi)⁻¹ * C_FR) ^ (1 / s) * (1 - r) ^ (-(1 - 1 / s)) := by
    rw [hmean]
    calc ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖1 - (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))‖ ^ (-s)) ^ (1 / s)
        ≤ ((2 * Real.pi)⁻¹ * (C_FR * (1 - r) ^ (1 - s))) ^ (1 / s) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
              Real.rpow_nonneg (norm_nonneg _) _))
            (mul_le_mul_of_nonneg_left (hFR r ⟨hr.1.le, hr.2⟩) (by positivity)) (by positivity)
      _ = ((2 * Real.pi)⁻¹ * C_FR) ^ (1 / s) * (1 - r) ^ (-(1 - 1 / s)) := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg h1r_pos.le _),
            ← Real.rpow_mul h1r_pos.le]; congr 2; field_simp [hs0.ne']; ring
  calc (1 - r) ^ (1 - 1 / s) *
        (DiskHardySpace.radialMean s (deriv fun z : ℂ ↦ _root_.Complex.log (1 - z)) r) ^ (1 / s)
      ≤ (1 - r) ^ (1 - 1 / s) *
          (((2 * Real.pi)⁻¹ * C_FR) ^ (1 / s) * (1 - r) ^ (-(1 - 1 / s))) :=
        mul_le_mul_of_nonneg_left hmean_le (Real.rpow_nonneg h1r_pos.le _)
    _ = ((2 * Real.pi)⁻¹ * C_FR) ^ (1 / s) *
          ((1 - r) ^ (1 - 1 / s) * (1 - r) ^ (-(1 - 1 / s))) := by ring
    _ = ((2 * Real.pi)⁻¹ * C_FR) ^ (1 / s) := by
        rw [← Real.rpow_add h1r_pos, add_neg_cancel, Real.rpow_zero, mul_one]

namespace DiskMeanLipschitzSpace

/-- The logarithmic function $z \mapsto \log(1 - z)$ (normalized to `0` outside
`Metric.ball (0 : ℂ) 1`) as an element of $\Lambda^s_{1/s}(\mathbb{D})$ for `1 < s`. -/
def logOneSub (s : ℝ) [Fact (1 < s)] : DiskMeanLipschitzSpace s (1 / s) :=
  mkOfDifferentiableOn (fun z : ℂ ↦ _root_.Complex.log (1 - z)) differentiableOn_log_one_sub
    (satisfiesMeanLipschitzBound_log_one_sub Fact.out)

@[simp, grind =]
theorem logOneSub_apply_of_mem (s : ℝ) [Fact (1 < s)] {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    logOneSub s z = _root_.Complex.log (1 - z) := mkOfDifferentiableOn_of_mem _ _ _ hz

@[grind =]
theorem logOneSub_apply_of_notMem (s : ℝ) [Fact (1 < s)] {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    logOneSub s z = 0 := mkOfDifferentiableOn_of_notMem _ _ _ hz

/-- `logOneSub s` is nonzero at `1 / 2` in $\Lambda^s_{1/s}(\mathbb{D})$ for `1 < s`. -/
theorem logOneSub_apply_half_ne_zero (s : ℝ) [Fact (1 < s)] :
    logOneSub s ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, _root_.Complex.norm_of_nonneg (by norm_num)]; norm_num
  rw [logOneSub_apply_of_mem s hhalf,
    show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    ← _root_.Complex.ofReal_log (by norm_num)]
  intro h0; exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    (_root_.Complex.ofReal_eq_zero.mp h0)

end DiskMeanLipschitzSpace
end LogOneSub
end PaperLib.Complex
