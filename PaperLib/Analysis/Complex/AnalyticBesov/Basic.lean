/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.BasicAux

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Zero-Smoothness Analytic Besov Spaces $\mathcal{B}^0_{p,q}(\mathbb{D})$

Constructs the zero-smoothness analytic Besov Banach spaces `Complex.DiskAnalyticBesovSpace p q`
($1 \le p, q \le \infty$) on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside), building on the
radial slice and seminorm core in `PaperLib.Analysis.Complex.AnalyticBesov.BasicAux`.

## Main declarations

* `Complex.DiskAnalyticBesovSpace`: Banach space carrier (`FunLike`, `@[ext]`,
  `mkOfDifferentiableOn`, `seminorm`, `‖f‖ = ‖f 0‖ + f.seminorm`, `NormedAddCommGroup`,
  `NormedSpace ℂ`, `NormedSpace ℝ`, `CompleteSpace`).
* Interior growth estimates (`one_sub_sq_mul_norm_deriv_le`, `norm_sub_zero_le_mul_seminorm`,
  `norm_apply_le`, and the sharper `p = ⊤` bound `one_sub_mul_norm_deriv_le_of_top` and
  logarithmic bound `norm_sub_zero_le_log_mul_seminorm_of_top`), continuous functionals
  (`evalCLM`, `derivEvalCLM`, `taylorCoeffCLM`, `hasSum_taylorCoeffCLM_mul_pow`), and
  `monomial` (`instNontrivial`).
* Radial dilations `radDil` (`radDilCLM`, `seminorm_radDil_le`, `norm_radDil_le`), the Fatou
  property `analyticBesovESeminorm_le_liminf_of_tendstoLocallyUniformlyOn` and
  `exists_mem_of_tendstoLocallyUniformlyOn`, and completeness `instCompleteSpace`.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Section 3: The Banach Space `DiskAnalyticBesovSpace p q` -/

/-- The zero-smoothness analytic Besov space $\mathcal{B}^0_{p,q}(\mathbb{D})$ of holomorphic
functions on `Metric.ball (0 : ℂ) 1` with finite `analyticBesovESeminorm p q`, normalized to vanish
outside the open unit disc. -/
structure DiskAnalyticBesovSpace (p q : ℝ≥0∞) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Finiteness of `analyticBesovESeminorm p q toFun`. -/
  satisfiesAnalyticBesovBound' : SatisfiesAnalyticBesovBound p q toFun

namespace DiskAnalyticBesovSpace

section Core

variable {p q : ℝ≥0∞}

/-- Function-like coercion evaluating `f : DiskAnalyticBesovSpace p q` on `ℂ`. -/
instance instFunLike : FunLike (DiskAnalyticBesovSpace p q) ℂ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem toFun_eq_coe (f : DiskAnalyticBesovSpace p q) : f.toFun = (f : ℂ → ℂ) := rfl

@[simp, grind =]
theorem apply_eq_zero_of_notMem (f : DiskAnalyticBesovSpace p q) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Extensionality for `DiskAnalyticBesovSpace p q` on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : DiskAnalyticBesovSpace p q} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

/-- Holomorphicity of `f : DiskAnalyticBesovSpace p q` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : DiskAnalyticBesovSpace p q) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Analyticity of `f : DiskAnalyticBesovSpace p q` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : DiskAnalyticBesovSpace p q) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Analyticity at a point `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : DiskAnalyticBesovSpace p q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  f.analyticOnNhd z hz

/-- Continuity of `f : DiskAnalyticBesovSpace p q` on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : DiskAnalyticBesovSpace p q) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every `f : DiskAnalyticBesovSpace p q` satisfies `SatisfiesAnalyticBesovBound p q`. -/
theorem satisfiesAnalyticBesovBound (f : DiskAnalyticBesovSpace p q) :
    SatisfiesAnalyticBesovBound p q f :=
  f.satisfiesAnalyticBesovBound'

/-- Construct an element of `DiskAnalyticBesovSpace p q` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` satisfying `SatisfiesAnalyticBesovBound p q`, normalizing it to `0`
outside the disc. -/
def mkOfDifferentiableOn (g : ℂ → ℂ) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesAnalyticBesovBound p q g) : DiskAnalyticBesovSpace p q where
  toFun z := by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0
  differentiableOn' := by
    refine hg_diff.congr fun _ hz ↦ ?_
    classical simp [hz]
  eq_zero_of_notMem' _ hz := by classical simp [hz]
  satisfiesAnalyticBesovBound' := by
    refine hg_bound.congr fun _ hz ↦ ?_
    classical simp [hz]

/-- Definitional unfolding of `mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (g : ℂ → ℂ) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesAnalyticBesovBound p q g) (z : ℂ) :
    mkOfDifferentiableOn g hg_diff hg_bound z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0 :=
  rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesAnalyticBesovBound p q g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn g hg_diff hg_bound z = g z := by
  classical simp [mkOfDifferentiableOn_def, hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes identically. -/
theorem mkOfDifferentiableOn_of_notMem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesAnalyticBesovBound p q g) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn g hg_diff hg_bound z = 0 := by
  classical simp [hz]

@[simp]
theorem deriv_mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bound : SatisfiesAnalyticBesovBound p q g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (mkOfDifferentiableOn g hg_diff hg_bound) z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
      fun _ hw ↦ mkOfDifferentiableOn_of_mem g hg_diff hg_bound hw⟩)

/-- The real-valued $\mathcal{B}^0_{p,q}$ seminorm of `f : DiskAnalyticBesovSpace p q`. -/
def seminorm (f : DiskAnalyticBesovSpace p q) : ℝ :=
  (analyticBesovESeminorm p q f).toReal

/-- Definitional unfolding of `DiskAnalyticBesovSpace.seminorm`. -/
theorem seminorm_def (f : DiskAnalyticBesovSpace p q) :
    f.seminorm = (analyticBesovESeminorm p q f).toReal :=
  rfl

/-- Nonnegativity of `DiskAnalyticBesovSpace.seminorm`. -/
theorem seminorm_nonneg (f : DiskAnalyticBesovSpace p q) : 0 ≤ f.seminorm :=
  ENNReal.toReal_nonneg

/-- `ENNReal.ofReal` of `f.seminorm` recovers `analyticBesovESeminorm p q f`. -/
theorem ofReal_seminorm (f : DiskAnalyticBesovSpace p q) :
    ENNReal.ofReal f.seminorm = analyticBesovESeminorm p q f :=
  ENNReal.ofReal_toReal (satisfiesAnalyticBesovBound_def p q f |>.mp
    f.satisfiesAnalyticBesovBound).ne

/-- Characterization of `f.seminorm ≤ C` for nonnegative `C : ℝ`. -/
theorem seminorm_le_iff (f : DiskAnalyticBesovSpace p q) {C : ℝ} (hC : 0 ≤ C) :
    f.seminorm ≤ C ↔ analyticBesovESeminorm p q f ≤ ENNReal.ofReal C := by
  rw [← f.ofReal_seminorm, ENNReal.ofReal_le_ofReal_iff hC]

end Core

section NormedSpace

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Zero element of `DiskAnalyticBesovSpace p q`. -/
instance instZero : Zero (DiskAnalyticBesovSpace p q) where
  zero := ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ rfl, by
    rw [satisfiesAnalyticBesovBound_def]
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
    exact (analyticBesovESeminorm_zero_fun p hq0).trans_lt ENNReal.zero_lt_top⟩

/-- Pointwise addition on `DiskAnalyticBesovSpace p q`. -/
instance instAdd : Add (DiskAnalyticBesovSpace p q) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz], by
      rw [satisfiesAnalyticBesovBound_def]
      refine (analyticBesovESeminorm_add_le Fact.out Fact.out f.differentiableOn
        g.differentiableOn).trans_lt ?_
      exact ENNReal.add_lt_top.mpr
        ⟨f.satisfiesAnalyticBesovBound, g.satisfiesAnalyticBesovBound⟩⟩

/-- Pointwise negation on `DiskAnalyticBesovSpace p q`. -/
instance instNeg : Neg (DiskAnalyticBesovSpace p q) where
  neg f := ⟨fun z ↦ -f z, f.differentiableOn.neg,
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz], by
      rw [satisfiesAnalyticBesovBound_def]
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
      have hneg : (fun z : ℂ ↦ -f z) = fun z ↦ (-1 : ℂ) * f z := funext fun z ↦ by simp
      rw [hneg, analyticBesovESeminorm_const_mul p hq0 (-1 : ℂ) f.differentiableOn,
        eNorm_neg, eNorm_one, one_mul]
      exact f.satisfiesAnalyticBesovBound⟩

/-- Pointwise subtraction on `DiskAnalyticBesovSpace p q`. -/
instance instSub : Sub (DiskAnalyticBesovSpace p q) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz], by
      rw [satisfiesAnalyticBesovBound_def]
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
      have hsub : (fun z : ℂ ↦ f z - g z) = fun z ↦ f z + (-1 : ℂ) * g z :=
        funext fun z ↦ by ring
      rw [hsub]
      refine (analyticBesovESeminorm_add_le Fact.out Fact.out f.differentiableOn
        ((differentiableOn_const (-1 : ℂ)).mul g.differentiableOn)).trans_lt ?_
      change analyticBesovESeminorm p q f +
          analyticBesovESeminorm p q (fun z ↦ (-1 : ℂ) * g z) < ⊤
      rw [analyticBesovESeminorm_const_mul p hq0 (-1 : ℂ) g.differentiableOn,
        eNorm_neg, eNorm_one, one_mul]
      exact ENNReal.add_lt_top.mpr
        ⟨f.satisfiesAnalyticBesovBound, g.satisfiesAnalyticBesovBound⟩⟩

/-- Pointwise `ℂ`-scalar multiplication on `DiskAnalyticBesovSpace p q`. -/
instance instSMulComplex : SMul ℂ (DiskAnalyticBesovSpace p q) where
  smul c f := ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn,
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz], by
      rw [satisfiesAnalyticBesovBound_def]
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
      rw [analyticBesovESeminorm_const_mul p hq0 c f.differentiableOn]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top f.satisfiesAnalyticBesovBound⟩

/-- Pointwise `ℝ`-scalar multiplication on `DiskAnalyticBesovSpace p q`. -/
instance instSMulReal : SMul ℝ (DiskAnalyticBesovSpace p q) where
  smul r f := (r : ℂ) • f

omit [Fact (1 ≤ p)] in
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : DiskAnalyticBesovSpace p q) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : DiskAnalyticBesovSpace p q) (z : ℂ) :
    (f + g) z = f z + g z := rfl

omit [Fact (1 ≤ p)] in
@[simp, grind =] theorem neg_apply (f : DiskAnalyticBesovSpace p q) (z : ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : DiskAnalyticBesovSpace p q) (z : ℂ) :
    (f - g) z = f z - g z := rfl

omit [Fact (1 ≤ p)] in
@[simp, grind =] theorem smul_apply (c : ℂ) (f : DiskAnalyticBesovSpace p q) (z : ℂ) :
    (c • f) z = c * f z := rfl

omit [Fact (1 ≤ p)] in
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : DiskAnalyticBesovSpace p q) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl

/-- Additive commutative group structure on `DiskAnalyticBesovSpace p q`. -/
instance instAddCommGroup : AddCommGroup (DiskAnalyticBesovSpace p q) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

omit [Fact (1 ≤ p)] in
@[simp]
theorem seminorm_zero : (0 : DiskAnalyticBesovSpace p q).seminorm = 0 := by
  rw [seminorm_def]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  have h0 : (⇑(0 : DiskAnalyticBesovSpace p q) : ℂ → ℂ) = fun _ ↦ 0 :=
    funext fun z ↦ zero_apply z
  rw [h0, analyticBesovESeminorm_zero_fun p hq0, ENNReal.toReal_zero]

omit [Fact (1 ≤ p)] in
@[simp]
theorem seminorm_neg (f : DiskAnalyticBesovSpace p q) : (-f).seminorm = f.seminorm := by
  rw [seminorm_def, seminorm_def]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  have hneg : ⇑(-f) = fun z ↦ (-1 : ℂ) * f z := funext fun z ↦ by simp
  rw [hneg, analyticBesovESeminorm_const_mul p hq0 (-1 : ℂ) f.differentiableOn,
    eNorm_neg, eNorm_one, one_mul]

/-- Subadditivity of `DiskAnalyticBesovSpace.seminorm`. -/
theorem seminorm_add_le (f g : DiskAnalyticBesovSpace p q) :
    (f + g).seminorm ≤ f.seminorm + g.seminorm := by
  rw [seminorm_le_iff _ (add_nonneg f.seminorm_nonneg g.seminorm_nonneg)]
  refine (analyticBesovESeminorm_add_le Fact.out Fact.out f.differentiableOn
    g.differentiableOn).trans ?_
  rw [ENNReal.ofReal_add f.seminorm_nonneg g.seminorm_nonneg, f.ofReal_seminorm,
    g.ofReal_seminorm]

omit [Fact (1 ≤ p)] in
/-- Positive homogeneity `(c • f).seminorm = ‖c‖ * f.seminorm`. -/
theorem seminorm_smul (c : ℂ) (f : DiskAnalyticBesovSpace p q) :
    (c • f).seminorm = ‖c‖ * f.seminorm := by
  rw [seminorm_def, seminorm_def]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  have hsmul : ⇑(c • f) = fun z ↦ c * f z := rfl
  rw [hsmul, analyticBesovESeminorm_const_mul p hq0 c f.differentiableOn,
    ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (_root_.norm_nonneg c)]

/-- Normed additive commutative group structure on `DiskAnalyticBesovSpace p q` with
`‖f‖ = ‖f 0‖ + f.seminorm`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiskAnalyticBesovSpace p q) where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f 0‖ + f.seminorm
  dist f g := ‖(-f + g) 0‖ + (-f + g).seminorm
  dist_self f := by simp [neg_add_cancel, zero_apply, seminorm_zero]
  dist_comm f g := by
    rw [show -f + g = -(-g + f) by abel, neg_apply, norm_neg, seminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, add_apply]
    linarith [norm_add_le ((-f + g) 0) ((-g + h) 0), seminorm_add_le (-f + g) (-g + h)]
  eq_of_dist_eq_zero {f g} h := by
    have h0 : (-f + g) 0 = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg])
    have hsem : (-f + g).seminorm = 0 :=
      by linarith [norm_nonneg ((-f + g) 0), (-f + g).seminorm_nonneg]
    have hesem : analyticBesovESeminorm p q ⇑(-f + g) = 0 := by
      rw [← (-f + g).ofReal_seminorm, hsem, ENNReal.ofReal_zero]
    have hd0 : ∀ z ∈ ball (0 : ℂ) 1, deriv (-f + g) z = 0 := fun z hz ↦
      deriv_eq_zero_of_analyticBesovESeminorm_eq_zero Fact.out Fact.out
        (-f + g).differentiableOn hesem hz
    exact neg_add_eq_zero.mp <| ext fun z hz ↦
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (-f + g).differentiableOn hd0 hz (mem_ball_self one_pos)).trans h0
  dist_eq _ _ := rfl

/-- Complex normed vector space structure on `DiskAnalyticBesovSpace p q`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (DiskAnalyticBesovSpace p q) where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; simp [zero_apply]
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; simp [zero_apply]
  norm_smul_le c f := by
    change ‖(c • f) 0‖ + (c • f).seminorm ≤ ‖c‖ * (‖f 0‖ + f.seminorm)
    rw [smul_apply, norm_mul, seminorm_smul, mul_add]

/-- Real normed vector space structure on `DiskAnalyticBesovSpace p q`. -/
instance instNormedSpaceReal : NormedSpace ℝ (DiskAnalyticBesovSpace p q) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp [zero_apply]
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp [zero_apply]
  norm_smul_le r f := by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖
    simpa only [Complex.norm_real] using norm_smul_le (r : ℂ) f

/-- Compatibility of real and complex scalar multiplication on `DiskAnalyticBesovSpace p q`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (DiskAnalyticBesovSpace p q) where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_assoc]

/-- Definitional unfolding of `‖f‖` on `DiskAnalyticBesovSpace p q`. -/
theorem norm_def (f : DiskAnalyticBesovSpace p q) : ‖f‖ = ‖f 0‖ + f.seminorm := rfl

/-- Evaluation at `0` is bounded by `‖f‖`. -/
theorem norm_apply_zero_le (f : DiskAnalyticBesovSpace p q) : ‖f 0‖ ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.seminorm_nonneg]

/-- `f.seminorm ≤ ‖f‖` for every `f : DiskAnalyticBesovSpace p q`. -/
theorem seminorm_le_norm (f : DiskAnalyticBesovSpace p q) : f.seminorm ≤ ‖f‖ := by
  rw [norm_def]; linarith [norm_nonneg (f 0)]

/-! #### Universal interior growth estimates and continuous linear functionals -/

private lemma one_sub_mul_radialMean_one_le (f : DiskAnalyticBesovSpace p q)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r) * DiskHardySpace.radialMean 1 (deriv f) r ≤ Real.exp 1 * f.seminorm := by
  have h1top : analyticBesovESeminorm 1 ⊤ f ≤
      ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm p q f := by
    calc analyticBesovESeminorm 1 ⊤ f
        ≤ ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm 1 q f :=
          analyticBesovESeminorm_le_of_le_right 1 Fact.out le_top f.differentiableOn
      _ ≤ ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm p q f :=
          mul_le_mul_of_nonneg_left (analyticBesovESeminorm_le_of_le_left Fact.out q f) zero_le
  have hslice_le : ENNReal.ofReal (1 - r) * radialSliceELpNorm 1 (deriv f) r ≤
      ENNReal.ofReal (Real.exp 1 * f.seminorm) := by
    refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
      ENNReal.ofReal (1 - s.val) * radialSliceELpNorm 1 (deriv f) s.val)
      ⟨r, ⟨hr0, hr1⟩⟩).trans ?_
    rw [← analyticBesovESeminorm_top]
    refine h1top.trans_eq ?_
    rw [← f.ofReal_seminorm, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
  rw [radialSliceELpNorm_eq_ofReal_radialMean one_ne_zero ENNReal.one_ne_top
    (f.differentiableOn.deriv isOpen_ball).continuousOn hr0.le hr1,
    ENNReal.toReal_one, one_div_one, Real.rpow_one,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hr1.le)] at hslice_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos 1).le f.seminorm_nonneg)).mp
    hslice_le

/-- Universal interior derivative estimate on `Metric.ball (0 : ℂ) 1` valid for all
`1 ≤ p, q ≤ ∞`: `(1 - ‖z‖) ^ 2 * ‖deriv f z‖ ≤ 12 * f.seminorm`. -/
theorem one_sub_sq_mul_norm_deriv_le (f : DiskAnalyticBesovSpace p q) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) ^ 2 * ‖deriv f z‖ ≤ 12 * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (1 + ‖z‖) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hdiff_cl : DiffContOnCl ℂ (deriv f) (ball (0 : ℂ) r) :=
    ((f.analyticOnNhd.deriv.differentiableOn.mono
      (closedBall_subset_ball hr1))).diffContOnCl_ball subset_rfl
  have hcauchy := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hzr)
  have hnorm_ci : ‖deriv f z‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - ‖z‖)⁻¹ * ‖deriv f (circleMap 0 r θ)‖ * r := by
    rw [← hcauchy, circleIntegral, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      have hc : Continuous (fun θ : ℝ ↦
          deriv (circleMap 0 r) θ • ((circleMap 0 r θ - z)⁻¹ • deriv f (circleMap 0 r θ))) := by
        simp_rw [deriv_circleMap, smul_eq_mul]
        refine ((continuous_circleMap 0 r).mul continuous_const).mul
          (Continuous.mul ?_ ?_)
        · refine Continuous.inv₀ ((continuous_circleMap 0 r).sub continuous_const) fun θ ↦
            sub_ne_zero.mpr ?_
          intro heq
          have hnorm := congrArg norm heq
          simp only [norm_circleMap_zero, abs_of_pos hr0] at hnorm
          linarith
        · exact f.analyticOnNhd.deriv.continuousOn.comp_continuous (continuous_circleMap 0 r)
            fun θ ↦ mem_ball_zero_iff.mpr (by simpa [abs_of_pos hr0] using hr1)
      exact hc.norm.continuousOn
    · refine ContinuousOn.intervalIntegrable ?_
      have hc : Continuous (fun θ : ℝ ↦ ‖deriv f (circleMap 0 r θ)‖) :=
        (f.analyticOnNhd.deriv.continuousOn.comp_continuous (continuous_circleMap 0 r)
          fun θ ↦ mem_ball_zero_iff.mpr (by simpa [abs_of_pos hr0] using hr1)).norm
      exact ((continuous_const.mul hc).mul continuous_const).continuousOn
    · simp only [smul_eq_mul, deriv_circleMap, norm_mul, norm_inv, norm_circleMap_zero,
        abs_of_pos hr0, Complex.norm_I, mul_one]
      have hsub_le : r - ‖z‖ ≤ ‖circleMap 0 r θ - z‖ := by
        have h1 := norm_sub_norm_le (circleMap 0 r θ) z
        simpa [norm_circleMap_zero, abs_of_pos hr0] using h1
      have hinv : ‖circleMap 0 r θ - z‖⁻¹ ≤ (r - ‖z‖)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hzr) hsub_le
      calc r * (‖circleMap 0 r θ - z‖⁻¹ * ‖deriv f (circleMap 0 r θ)‖)
          ≤ r * ((r - ‖z‖)⁻¹ * ‖deriv f (circleMap 0 r θ)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) hr0.le
        _ = (r - ‖z‖)⁻¹ * ‖deriv f (circleMap 0 r θ)‖ * r := by ring
  have hmean : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r - ‖z‖)⁻¹ * ‖deriv f (circleMap 0 r θ)‖ * r =
      (r / (r - ‖z‖)) * DiskHardySpace.radialMean 1 (deriv f) r := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      DiskHardySpace.radialMean_eq_intervalIntegral]
    simp only [Real.rpow_one, circleMap, zero_add]
    have hexp_comm : ∀ θ : ℝ,
        ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ‖deriv f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun θ ↦ by
      rw [mul_comm (θ : ℂ) Complex.I]
    simp_rw [hexp_comm]
    ring
  rw [hmean] at hnorm_ci
  have h1r_mean := f.one_sub_mul_radialMean_one_le hr0 hr1
  have h1r_eq : 1 - r = (1 - ‖z‖) / 2 := by dsimp [r]; ring
  have hrz_eq : r - ‖z‖ = (1 - ‖z‖) / 2 := by dsimp [r]; ring
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 - ‖z‖) ^ 2 * ‖deriv f z‖
      ≤ (1 - ‖z‖) ^ 2 * ((r / (r - ‖z‖)) * DiskHardySpace.radialMean 1 (deriv f) r) :=
        mul_le_mul_of_nonneg_left hnorm_ci (sq_nonneg _)
    _ = 4 * r * ((1 - r) * DiskHardySpace.radialMean 1 (deriv f) r) := by
        rw [h1r_eq, hrz_eq]; field_simp [sub_ne_zero.mpr hz1.ne']; ring
    _ ≤ 4 * 1 * (Real.exp 1 * f.seminorm) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hr1.le (by norm_num)) h1r_mean
          (mul_nonneg (sub_nonneg.mpr hr1.le) (DiskHardySpace.radialMean_nonneg _ _ _))
          (by norm_num)
    _ ≤ 12 * f.seminorm := by
        nlinarith [f.seminorm_nonneg]

private lemma integral_one_sub_inv_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..r, ((1 - t) ^ 2)⁻¹ = r / (1 - r) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) ((1 - t) ^ 2)⁻¹ t := fun t ht ↦ by
    rw [uIcc_of_le hr0] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hr1]
    refine (((hasDerivAt_id t).const_sub 1).inv h1t).congr_deriv ?_
    simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hr0]
    exact ContinuousOn.inv₀ ((continuous_const.sub continuous_id).pow 2).continuousOn
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.2.trans_lt hr1])))]
  simp only [sub_zero, inv_one]
  field_simp [sub_ne_zero.mpr hr1.ne']
  ring

/-- Universal interior growth estimate `‖f z - f 0‖ ≤ (12 * ‖z‖ / (1 - ‖z‖)) * f.seminorm`
on `Metric.ball (0 : ℂ) 1` valid for all `1 ≤ p, q ≤ ∞`. -/
theorem norm_sub_zero_le_mul_seminorm (f : DiskAnalyticBesovSpace p q) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (12 * ‖z‖ / (1 - ‖z‖)) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by rw [norm_div, Complex.norm_of_nonneg hzr.le, div_self hzr.ne']
  have hpath : ∀ t ∈ uIcc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le hzr.le] at ht
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hz1
  let γ' : ℝ → ℂ := fun t ↦ deriv f ((t : ℂ) * u) * u
  have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) ‖z‖) :=
    (f.analyticOnNhd.deriv.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hpath).mul continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..‖z‖, γ' t = f z - f 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      (show HasDerivAt (fun s : ℂ ↦ f (s * u)) (γ' t) (t : ℂ) by
        simpa [Function.comp_def, γ'] using
          (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hpath t ht))).hasDerivAt.comp
            (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal) hγ'_cont.intervalIntegrable]
    simp [mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hzr.ne'), u]
  calc ‖f z - f 0‖ = ‖∫ t in (0 : ℝ)..‖z‖, γ' t‖ := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm hzr.le
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, (12 * f.seminorm) * ((1 - t) ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hzr.le hγ'_cont.norm.intervalIntegrable
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hzr.le]
            exact continuousOn_const.mul (ContinuousOn.inv₀
              ((continuous_const.sub continuous_id).pow 2).continuousOn
              fun t ht ↦ pow_ne_zero 2 (by linarith [ht.2.trans_lt hz1])))) fun t ht ↦ ?_
        have hle := f.one_sub_sq_mul_norm_deriv_le (hpath t (by rw [uIcc_of_le hzr.le]; exact ht))
        rw [norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1] at hle
        rw [show ‖γ' t‖ = ‖deriv f ((t : ℂ) * u)‖ by simp [γ', hu], ← div_eq_mul_inv,
          le_div_iff₀ (sq_pos_of_pos (by linarith [ht.2.trans_lt hz1]))]
        linarith
    _ = (12 * ‖z‖ / (1 - ‖z‖)) * f.seminorm := by
        rw [intervalIntegral.integral_const_mul, integral_one_sub_inv_sq hzr.le hz1]
        ring

/-- Universal interior pointwise bound `‖f z‖ ≤ (12 / (1 - ‖z‖)) * ‖f‖` on
`Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le (f : DiskAnalyticBesovSpace p q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (12 / (1 - ‖z‖)) * ‖f‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
  have hsub := f.norm_sub_zero_le_mul_seminorm hz
  have hc1 : 1 ≤ 12 / (1 - ‖z‖) := by
    rw [le_div_iff₀ h1z]; linarith [norm_nonneg z]
  have hc2 : 12 * ‖z‖ / (1 - ‖z‖) ≤ 12 / (1 - ‖z‖) := by
    refine div_le_div_of_nonneg_right ?_ h1z.le
    nlinarith
  calc ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := htri
    _ ≤ (12 / (1 - ‖z‖)) * ‖f 0‖ + (12 / (1 - ‖z‖)) * f.seminorm := by
        refine add_le_add ?_ ?_
        · exact le_mul_of_one_le_left (norm_nonneg _) hc1
        · exact hsub.trans (mul_le_mul_of_nonneg_right hc2 f.seminorm_nonneg)
    _ = (12 / (1 - ‖z‖)) * ‖f‖ := by rw [norm_def, mul_add]

/-- Uniform interior bound on any compact disc `Metric.closedBall (0 : ℂ) R` (`R < 1`). -/
theorem norm_apply_le_of_mem_closedBall (f : DiskAnalyticBesovSpace p q) {R : ℝ} (hR1 : R < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖f z‖ ≤ (12 / (1 - R)) * ‖f‖ := by
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hle : 12 / (1 - ‖z‖) ≤ 12 / (1 - R) :=
    div_le_div_of_nonneg_left (by norm_num) h1R (by linarith)
  exact (f.norm_apply_le (mem_ball_zero_iff.mpr (hzR.trans_lt hR1))).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg f))

/-- Sharper interior derivative estimate for `p = ⊤`: `(1 - ‖z‖) * ‖deriv f z‖ ≤ 3 * f.seminorm`
on `Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_mul_norm_deriv_le_of_top (f : DiskAnalyticBesovSpace ⊤ q) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) * ‖deriv f z‖ ≤ 3 * f.seminorm := by
  have htop : analyticBesovESeminorm ⊤ ⊤ f ≤
      ENNReal.ofReal (Real.exp 1) * analyticBesovESeminorm ⊤ q f :=
    analyticBesovESeminorm_le_of_le_right ⊤ Fact.out le_top f.differentiableOn
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · subst hz0
    have hbd : ENNReal.ofReal (1 - (1 / 12 : ℝ)) * radialSliceELpNorm ⊤ (deriv f) (1 / 12) ≤
        ENNReal.ofReal (Real.exp 1 * f.seminorm) := by
      refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.val) * radialSliceELpNorm ⊤ (deriv f) s.val)
        ⟨1 / 12, by norm_num⟩).trans ?_
      rw [← analyticBesovESeminorm_top]
      refine htop.trans_eq ?_
      rw [← f.ofReal_seminorm, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
    have h0_le : ‖deriv f 0‖ₑ ≤ radialSliceELpNorm ⊤ (deriv f) (1 / 12) :=
      enorm_le_radialSliceELpNorm_top_of_mem_closedBall (f.differentiableOn.deriv isOpen_ball)
        (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr (by norm_num))
    have hmul : ENNReal.ofReal (11 / 12 : ℝ) * ‖deriv f 0‖ₑ ≤
        ENNReal.ofReal (Real.exp 1 * f.seminorm) := by
      refine (mul_le_mul_of_nonneg_left h0_le zero_le).trans ?_
      rwa [show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num] at hbd
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)] at hmul
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos 1).le f.seminorm_nonneg)).mp hmul
    simp only [norm_zero, sub_zero, one_mul]
    nlinarith [f.seminorm_nonneg, Real.exp_one_lt_d9]
  · have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨θ, hθ⟩ := exists_circleChar_eq_of_norm_eq_one (u := z / (‖z‖ : ℂ)) <| by
      rw [norm_div, Complex.norm_of_nonneg hr0.le, div_self hr0.ne']
    have hz_eq : (‖z‖ : ℂ) * PolydiscHardyCore.circleChar θ = z := by
      rw [hθ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
    have hpt : ‖deriv f z‖ₑ ≤ radialSliceELpNorm ⊤ (deriv f) ‖z‖ := by
      conv_lhs => rw [← hz_eq]
      exact enorm_le_radialSliceELpNorm_top (f.differentiableOn.deriv isOpen_ball).continuousOn
        hr0.le hz1 θ
    have hbd : ENNReal.ofReal (1 - ‖z‖) * radialSliceELpNorm ⊤ (deriv f) ‖z‖ ≤
        ENNReal.ofReal (Real.exp 1 * f.seminorm) := by
      refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.val) * radialSliceELpNorm ⊤ (deriv f) s.val)
        ⟨‖z‖, ⟨hr0, hz1⟩⟩).trans ?_
      rw [← analyticBesovESeminorm_top]
      refine htop.trans_eq ?_
      rw [← f.ofReal_seminorm, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
    have hmul : ENNReal.ofReal (1 - ‖z‖) * ‖deriv f z‖ₑ ≤
        ENNReal.ofReal (Real.exp 1 * f.seminorm) :=
      (mul_le_mul_of_nonneg_left hpt zero_le).trans hbd
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hz1.le)] at hmul
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos 1).le f.seminorm_nonneg)).mp hmul
    exact hreal.trans (mul_le_mul_of_nonneg_right hexp3 f.seminorm_nonneg)

private lemma integral_one_sub_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..r, (1 - t)⁻¹ = -Real.log (1 - r) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - t)⁻¹ t := fun t ht ↦ by
    rw [uIcc_of_le hr0] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hr1]
    refine ((((hasDerivAt_id t).const_sub 1).log h1t).neg).congr_deriv ?_
    simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hr0]
    exact ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ by linarith [ht.2.trans_lt hr1]))]
  simp

/-- Logarithmic interior growth bound for `p = ⊤`:
`‖f z - f 0‖ ≤ (-3 * Real.log (1 - ‖z‖)) * f.seminorm` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_sub_zero_le_log_mul_seminorm_of_top (f : DiskAnalyticBesovSpace ⊤ q) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (-3 * Real.log (1 - ‖z‖)) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by rw [norm_div, Complex.norm_of_nonneg hzr.le, div_self hzr.ne']
  have hpath : ∀ t ∈ uIcc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le hzr.le] at ht
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hz1
  let γ' : ℝ → ℂ := fun t ↦ deriv f ((t : ℂ) * u) * u
  have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) ‖z‖) :=
    (f.analyticOnNhd.deriv.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hpath).mul continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..‖z‖, γ' t = f z - f 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      (show HasDerivAt (fun s : ℂ ↦ f (s * u)) (γ' t) (t : ℂ) by
        simpa [Function.comp_def, γ'] using
          (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hpath t ht))).hasDerivAt.comp
            (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal) hγ'_cont.intervalIntegrable]
    simp [mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hzr.ne'), u]
  calc ‖f z - f 0‖ = ‖∫ t in (0 : ℝ)..‖z‖, γ' t‖ := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm hzr.le
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, (3 * f.seminorm) * (1 - t)⁻¹ := by
        refine intervalIntegral.integral_mono_on hzr.le hγ'_cont.norm.intervalIntegrable
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hzr.le]
            exact continuousOn_const.mul (ContinuousOn.inv₀
              (continuous_const.sub continuous_id).continuousOn
              fun t ht ↦ by linarith [ht.2.trans_lt hz1]))) fun t ht ↦ ?_
        have hle := f.one_sub_mul_norm_deriv_le_of_top
          (hpath t (by rw [uIcc_of_le hzr.le]; exact ht))
        rw [norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.1] at hle
        rw [show ‖γ' t‖ = ‖deriv f ((t : ℂ) * u)‖ by simp [γ', hu], ← div_eq_mul_inv,
          le_div_iff₀ (by linarith [ht.2.trans_lt hz1])]
        linarith
    _ = (-3 * Real.log (1 - ‖z‖)) * f.seminorm := by
        rw [intervalIntegral.integral_const_mul, integral_one_sub_inv hzr.le hz1]
        ring

/-- Continuous point evaluation functional `f ↦ f z` on `DiskAnalyticBesovSpace p q`. -/
def evalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DiskAnalyticBesovSpace p q →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (12 / (1 - ‖z‖)) (fun f ↦ f.norm_apply_le hz)

/-- Definitional unfolding of `DiskAnalyticBesovSpace.evalCLM`. -/
theorem evalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskAnalyticBesovSpace p q) :
    evalCLM hz f = f z :=
  rfl

@[simp, grind =]
theorem evalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskAnalyticBesovSpace p q) :
    evalCLM hz f = f z :=
  rfl

/-- Continuous derivative evaluation functional `f ↦ deriv f z` on `DiskAnalyticBesovSpace p q`.
-/
def derivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DiskAnalyticBesovSpace p q →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : DiskAnalyticBesovSpace p q ↦ deriv f z
      map_add' := fun f g ↦ deriv_fun_add
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
        (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      map_smul' := fun c f ↦ deriv_const_mul c
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) }
    (12 / (1 - ‖z‖) ^ 2) fun f ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hsq : 0 < (1 - ‖z‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hz1)
      change ‖deriv f z‖ ≤ 12 / (1 - ‖z‖) ^ 2 * ‖f‖
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq, mul_comm ‖deriv f z‖]
      calc (1 - ‖z‖) ^ 2 * ‖deriv f z‖
          ≤ 12 * f.seminorm := f.one_sub_sq_mul_norm_deriv_le hz
        _ ≤ 12 * ‖f‖ := mul_le_mul_of_nonneg_left f.seminorm_le_norm (by norm_num)

/-- Definitional unfolding of `DiskAnalyticBesovSpace.derivEvalCLM`. -/
theorem derivEvalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskAnalyticBesovSpace p q) :
    derivEvalCLM hz f = deriv f z :=
  rfl

@[simp, grind =]
theorem derivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskAnalyticBesovSpace p q) :
    derivEvalCLM hz f = deriv f z :=
  rfl

/-- Continuous `n`-th Taylor coefficient functional `f ↦ iteratedDeriv n f 0 / n!` on
`DiskAnalyticBesovSpace p q`. -/
def taylorCoeffCLM (n : ℕ) : DiskAnalyticBesovSpace p q →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : DiskAnalyticBesovSpace p q ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
      map_add' := fun f g ↦ by
        change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w ↦ f w + g w) 0 = _
        rw [iteratedDeriv_fun_add ((f.differentiableOn.contDiffOn isOpen_ball).contDiffAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
          ((g.differentiableOn.contDiffOn isOpen_ball).contDiffAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))), mul_add]
      map_smul' := fun c f ↦ by
        have h : iteratedDeriv n (c • f) 0 = c * iteratedDeriv n f 0 := by
          change iteratedDeriv n (fun w ↦ c * f w) 0 = _
          simp
        simp only [RingHom.id_apply, smul_eq_mul, h]
        ring }
    (24 * 2 ^ n) fun f ↦ by
      change ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ ≤ (24 * 2 ^ n) * ‖f‖
      have hR : (0 : ℝ) < 1 / 2 := by norm_num
      have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) (1 / 2)) :=
        (f.differentiableOn.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball
          subset_rfl
      have hci : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (n + 1))⁻¹ * f z =
          (2 * π * I : ℂ) * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) := by
        rw [show ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (n + 1))⁻¹ * f z =
            (2 * π * I / n.factorial) * iteratedDeriv n f 0 by
          simpa only [sub_zero, one_div, smul_eq_mul] using
            hdiff.circleIntegral_one_div_sub_pow_smul n (mem_ball_self hR)]
        ring
      have hbound : ∀ z ∈ sphere (0 : ℂ) (1 / 2),
          ‖(z ^ (n + 1))⁻¹ * f z‖ ≤ (24 * 2 ^ (n + 1)) * ‖f‖ := fun z hz ↦ by
        have hfz := f.norm_apply_le_of_mem_closedBall (by norm_num : (1 / 2 : ℝ) < 1)
          (sphere_subset_closedBall hz)
        rw [show (12 : ℝ) / (1 - (1 / 2 : ℝ)) = 24 by norm_num] at hfz
        have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
        rw [norm_mul, norm_inv, norm_pow, hz_norm,
          show ((1 / 2 : ℝ) ^ (n + 1))⁻¹ = 2 ^ (n + 1) by rw [one_div, inv_pow, inv_inv]]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]
      rw [show (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
          (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (n + 1))⁻¹ * f z by
            rw [hci, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])],
        norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      exact (mul_le_mul_of_nonneg_left
        (circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound)
        (by positivity)).trans_eq (by rw [pow_succ]; field_simp [Real.pi_pos.ne'])

/-- Definitional unfolding of `DiskAnalyticBesovSpace.taylorCoeffCLM`. -/
theorem taylorCoeffCLM_def (n : ℕ) (f : DiskAnalyticBesovSpace p q) :
    taylorCoeffCLM n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

/-- Application formula for `taylorCoeffCLM`. -/
@[grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : DiskAnalyticBesovSpace p q) :
    taylorCoeffCLM n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  rfl

@[simp]
theorem taylorCoeffCLM_zero (f : DiskAnalyticBesovSpace p q) : taylorCoeffCLM 0 f = f 0 := by
  simp [taylorCoeffCLM_apply]

@[simp]
theorem taylorCoeffCLM_one (f : DiskAnalyticBesovSpace p q) :
    taylorCoeffCLM 1 f = deriv f 0 := by
  simp [taylorCoeffCLM_apply]

/-- Taylor series expansion of `f : DiskAnalyticBesovSpace p q` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffCLM_mul_pow (f : DiskAnalyticBesovSpace p q) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM n f * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun _ ↦ by
    simp only [taylorCoeffCLM_apply, sub_zero, smul_eq_mul]; ring

/-- Uniqueness of Taylor coefficients on `DiskAnalyticBesovSpace p q`. -/
theorem ext_of_taylorCoeffCLM_eq {f g : DiskAnalyticBesovSpace p q}
    (h : ∀ n : ℕ, taylorCoeffCLM n f = taylorCoeffCLM n g) : f = g :=
  ext fun z hz ↦ ((f.hasSum_taylorCoeffCLM_mul_pow hz).congr_fun fun n ↦ by rw [h n]).unique
    (g.hasSum_taylorCoeffCLM_mul_pow hz)

end NormedSpace

/-- The monomial `z ↦ z ^ n` (truncated to `0` outside `ball 0 1`) in
`DiskAnalyticBesovSpace p q`. -/
def monomial (p q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) : DiskAnalyticBesovSpace p q :=
  mkOfDifferentiableOn (fun z : ℂ ↦ z ^ n) (differentiable_pow n).differentiableOn
    (satisfiesAnalyticBesovBound_of_differentiableOn_ball p (zero_lt_one.trans_le Fact.out)
      (by norm_num : (1 : ℝ) < 2) (differentiable_pow n).differentiableOn)

section RadDil

variable {p q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Definitional unfolding of `DiskAnalyticBesovSpace.monomial`. -/
theorem monomial_def (n : ℕ) (z : ℂ) :
    monomial p q n z = by classical exact if z ∈ ball (0 : ℂ) 1 then z ^ n else 0 :=
  rfl

@[simp, grind =]
theorem monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p q n z = z ^ n :=
  mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `monomial p q n` vanishes identically. -/
theorem monomial_apply_of_notMem (n : ℕ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p q n z = 0 :=
  mkOfDifferentiableOn_of_notMem _ _ _ hz

variable [Fact (1 ≤ p)]

@[simp]
theorem taylorCoeffCLM_monomial (n k : ℕ) :
    taylorCoeffCLM n (monomial p q k) = if n = k then 1 else 0 := by
  rw [taylorCoeffCLM_apply, (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos),
        fun _ hz ↦ monomial_apply_of_mem k hz⟩).iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp

/-- Nontriviality instance for `DiskAnalyticBesovSpace p q` (`1 ≤ p, q ≤ ∞`). -/
instance instNontrivial : Nontrivial (DiskAnalyticBesovSpace p q) where
  exists_pair_ne := ⟨monomial p q 0, 0, fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    rw [monomial_apply_of_mem 0 (mem_ball_self one_pos), pow_zero, zero_apply] at h0
    exact one_ne_zero h0⟩

/-! ### Section 4: Radial Dilations, Fatou Property, and Completeness -/

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private lemma radialSliceELpNorm_deriv_radDil {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    radialSliceELpNorm p (deriv fun w ↦ g ((r : ℂ) * w)) ρ =
      ENNReal.ofReal r * radialSliceELpNorm p (deriv g) (r * ρ) := by
  have hdeq : ∀ w ∈ ball (0 : ℂ) 1,
      deriv (fun u ↦ g ((r : ℂ) * u)) w = (r : ℂ) * deriv g ((r : ℂ) * w) := fun w hw ↦ by
    have hw_mem : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
      nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    have hdg := (hg.differentiableAt (isOpen_ball.mem_nhds hw_mem)).hasDerivAt
    have hcomp := hdg.comp w ((hasDerivAt_id w).const_mul (r : ℂ))
    simpa [Function.comp_def, mul_comm] using hcomp.deriv
  rw [radialSliceELpNorm_congr_ball p hdeq hρ0 hρ1,
    radialSliceELpNorm_const_mul p (r : ℂ) (fun w ↦ deriv g ((r : ℂ) * w)) ρ,
    ← ofReal_norm, Complex.norm_of_nonneg hr0]
  simp only [radialSliceELpNorm_def, Complex.ofReal_mul, mul_assoc]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private lemma lintegral_comp_mul_Ioo (f : ℝ → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r) :
    ENNReal.ofReal r * ∫⁻ ρ in Ioo (0 : ℝ) 1, f (r * ρ) = ∫⁻ s in Ioo (0 : ℝ) r, f s := by
  have hmap : Measure.map (fun ρ : ℝ ↦ r * ρ) (ENNReal.ofReal r • volume) = volume := by
    have hsm : (fun ρ : ℝ ↦ r * ρ) = (r • ·) := funext fun ρ ↦ rfl
    rw [hsm, Measure.map_smul, Measure.map_addHaar_smul volume hr0.ne', smul_smul]
    · have heq : ENNReal.ofReal r * ENNReal.ofReal |((r ^ Module.finrank ℝ ℝ)⁻¹)| = 1 := by
        rw [Module.finrank_self ℝ, pow_one, abs_inv, abs_of_pos hr0,
          ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
      rw [heq, one_smul]
    · exact (continuous_const_smul r).measurable.aemeasurable
  have hemb : MeasurableEmbedding (fun ρ : ℝ ↦ r * ρ) :=
    (Homeomorph.mulLeft₀ r hr0.ne').measurableEmbedding
  have him : (fun ρ : ℝ ↦ r * ρ) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) r := by
    ext s; constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨mul_pos hr0 hρ.1, by nlinarith [hρ.2]⟩
    · intro hs
      refine ⟨s / r, ⟨div_pos hs.1 hr0, (div_lt_one hr0).mpr hs.2⟩, ?_⟩
      field_simp [hr0.ne']
  have hmp : MeasurePreserving (fun ρ : ℝ ↦ r * ρ) (ENNReal.ofReal r • volume) volume :=
    ⟨hemb.measurable, hmap⟩
  have hcomp := hmp.setLIntegral_comp_emb hemb f (Ioo (0 : ℝ) 1)
  rw [him] at hcomp
  rw [← hcomp, Measure.restrict_smul, lintegral_smul_measure]
  rfl

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- Contractive radial-dilation bound for `analyticBesovESeminorm p q` (`1 ≤ q ≤ ∞`, `0 ≤ r < 1`).
-/
theorem analyticBesovESeminorm_radDil_le (p : ℝ≥0∞) {q : ℝ≥0∞} (hq1 : 1 ≤ q) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q (fun w ↦ g ((r : ℂ) * w)) ≤ analyticBesovESeminorm p q g := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  by_cases hr_zero : r = 0
  · subst hr_zero
    have hconst : EqOn (fun w ↦ g (((0 : ℝ) : ℂ) * w)) (fun _ ↦ g 0) (ball (0 : ℂ) 1) := by
      intro w _; simp
    rw [analyticBesovESeminorm_congr p q hconst]
    have h0 : ∀ s : ℝ, radialSliceELpNorm p (deriv (fun _ : ℂ ↦ g 0)) s = 0 := fun s ↦ by
      rw [show deriv (fun _ : ℂ ↦ g 0) = 0 from funext fun _ ↦ deriv_const _ _,
        radialSliceELpNorm_def]
      simp
    by_cases hq : q = ⊤
    · subst hq; rw [analyticBesovESeminorm_top]
      exact (iSup_le fun ρ ↦ by rw [h0 ρ.val, mul_zero]).trans zero_le
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
      rw [analyticBesovESeminorm_of_ne_top p hq]
      have hz : ∀ ρ ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv (fun _ : ℂ ↦ g 0)) ρ) ^ q.toReal = 0 := fun ρ _ ↦ by
        rw [h0 ρ, ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hz, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)]
      exact zero_le
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  by_cases hq : q = ⊤
  · subst hq
    rw [analyticBesovESeminorm_top, analyticBesovESeminorm_top]
    refine iSup_le fun ρ ↦ ?_
    rw [radialSliceELpNorm_deriv_radDil hg hr0 hr1 ρ.property.1.le ρ.property.2]
    have hmul_mem : r * ρ.val ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hr_pos ρ.property.1, by nlinarith [ρ.property.2]⟩
    have hwt : ENNReal.ofReal (1 - ρ.val) * ENNReal.ofReal r ≤ ENNReal.ofReal (1 - r * ρ.val) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ρ.property.2.le)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [ρ.property.1, ρ.property.2])
    calc ENNReal.ofReal (1 -
        ρ.val) * (ENNReal.ofReal r * radialSliceELpNorm p (deriv g) (r * ρ.val))
        = (ENNReal.ofReal (1 - ρ.val) * ENNReal.ofReal r) *
            radialSliceELpNorm p (deriv g) (r * ρ.val) := by ring
      _ ≤ ENNReal.ofReal (1 - r * ρ.val) * radialSliceELpNorm p (deriv g) (r * ρ.val) :=
          mul_le_mul_of_nonneg_right hwt zero_le
      _ ≤ ⨆ s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1},
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv g) s.val :=
          le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
            ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv g) s.val) ⟨r * ρ.val, hmul_mem⟩
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hq1
    rw [analyticBesovESeminorm_of_ne_top p hq, analyticBesovESeminorm_of_ne_top p hq]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hrewrite : ∀ ρ ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv fun w ↦ g ((r : ℂ) * w)) ρ) ^ q.toReal =
          ENNReal.ofReal r * (ENNReal.ofReal ((r - r * ρ) ^ (q.toReal - 1)) *
            (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal) := fun ρ hρ ↦ by
      rw [radialSliceELpNorm_deriv_radDil hg hr0 hr1 hρ.1.le hρ.2,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hr0 hq_pos.le]
      have hr_pow : ENNReal.ofReal (r ^ q.toReal) =
          ENNReal.ofReal r * ENNReal.ofReal (r ^ (q.toReal - 1)) := by
        rw [← ENNReal.ofReal_mul hr0,
          ← Real.rpow_one_add' hr0 (by linarith : 1 + (q.toReal - 1) ≠ 0)]
        congr 2; ring
      have h1_pow : ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
          ENNReal.ofReal (r ^ (q.toReal - 1)) = ENNReal.ofReal ((r - r * ρ) ^ (q.toReal - 1)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _),
          ← Real.mul_rpow (sub_nonneg.mpr hρ.2.le) hr0]
        congr 2; ring
      calc ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
            (ENNReal.ofReal (r ^ q.toReal) * (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal)
          = ENNReal.ofReal r * ((ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) *
              ENNReal.ofReal (r ^ (q.toReal - 1))) *
              (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal) := by
            rw [hr_pow]; ring
        _ = ENNReal.ofReal r * (ENNReal.ofReal ((r - r * ρ) ^ (q.toReal - 1)) *
              (radialSliceELpNorm p (deriv g) (r * ρ)) ^ q.toReal) := by rw [h1_pow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hrewrite,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_mul_Ioo
        (fun s : ℝ ↦ ENNReal.ofReal ((r - s) ^ (q.toReal - 1)) *
          (radialSliceELpNorm p (deriv g) s) ^ q.toReal) hr_pos]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right hr1.le))
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith) (sub_nonneg.mpr hq_ge)

end RadDil

/-- Radial dilation operator `f ↦ (z ↦ f (r * z))` on `DiskAnalyticBesovSpace p q`
(`0 ≤ r < 1`), normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
def radDil (p q : ℝ≥0∞) [Fact (1 ≤ q)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskAnalyticBesovSpace p q) : DiskAnalyticBesovSpace p q :=
  mkOfDifferentiableOn (fun w : ℂ ↦ f ((r : ℂ) * w))
    (f.differentiableOn.comp ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn
      fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
        nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w])
    ((satisfiesAnalyticBesovBound_def _ _ _).mpr
      ((analyticBesovESeminorm_radDil_le p Fact.out hr0 hr1 f.differentiableOn).trans_lt
        f.satisfiesAnalyticBesovBound))

section RadDilAPI

variable {p q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Definitional unfolding of `DiskAnalyticBesovSpace.radDil`. -/
theorem radDil_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : DiskAnalyticBesovSpace p q)
    (z : ℂ) :
    radDil p q r hr0 hr1 f z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f ((r : ℂ) * z) else 0 :=
  rfl

@[simp, grind =]
theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskAnalyticBesovSpace p q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radDil p q r hr0 hr1 f z = f ((r : ℂ) * z) :=
  mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `radDil p q r hr0 hr1 f` vanishes identically. -/
theorem radDil_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskAnalyticBesovSpace p q) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    radDil p q r hr0 hr1 f z = 0 :=
  mkOfDifferentiableOn_of_notMem _ _ _ hz

/-- Contraction property `(radDil p q r hr0 hr1 f).seminorm ≤ f.seminorm`. -/
theorem seminorm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskAnalyticBesovSpace p q) :
    (radDil p q r hr0 hr1 f).seminorm ≤ f.seminorm := by
  rw [seminorm_le_iff _ f.seminorm_nonneg, f.ofReal_seminorm]
  have hcongr : EqOn (radDil p q r hr0 hr1 f) (fun w ↦ f ((r : ℂ) * w)) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ radDil_apply_of_mem r hr0 hr1 f hz
  rw [analyticBesovESeminorm_congr p q hcongr]
  exact analyticBesovESeminorm_radDil_le p Fact.out hr0 hr1 f.differentiableOn

variable [Fact (1 ≤ p)]

/-- Contraction property `‖radDil p q r hr0 hr1 f‖ ≤ ‖f‖`. -/
theorem norm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : DiskAnalyticBesovSpace p q) :
    ‖radDil p q r hr0 hr1 f‖ ≤ ‖f‖ := by
  rw [norm_def, norm_def, radDil_apply_of_mem r hr0 hr1 f (mem_ball_self one_pos), mul_zero]
  exact add_le_add_right (seminorm_radDil_le r hr0 hr1 f) _

end RadDilAPI

/-- Continuous linear contraction operator `radDilCLM` on `DiskAnalyticBesovSpace p q`. -/
def radDilCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiskAnalyticBesovSpace p q →L[ℂ] DiskAnalyticBesovSpace p q :=
  LinearMap.mkContinuous
    { toFun := radDil p q r hr0 hr1
      map_add' := fun f g ↦ ext fun z hz ↦ by simp [hz]
      map_smul' := fun c f ↦ ext fun z hz ↦ by simp [hz] }
    1 fun f ↦ by
      change ‖radDil p q r hr0 hr1 f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_radDil_le r hr0 hr1 f

section Completeness

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

@[simp, grind =]
theorem radDilCLM_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : DiskAnalyticBesovSpace p q) :
    radDilCLM p q r hr0 hr1 f = radDil p q r hr0 hr1 f :=
  rfl

private lemma tendsto_radialSliceELpNorm_of_tendstoLocallyUniformlyOn
    {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_diff : ∀ n, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1))
    (hloc : TendstoLocallyUniformlyOn u g atTop (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n ↦ radialSliceELpNorm p (deriv (u n)) r) atTop
      (𝓝 (radialSliceELpNorm p (deriv g) r)) := by
  have hloc_d : TendstoLocallyUniformlyOn (fun n ↦ deriv (u n)) (deriv g) atTop
      (ball (0 : ℂ) 1) :=
    hloc.deriv (Eventually.of_forall hu_diff) isOpen_ball
  have hunif : TendstoUniformlyOn (fun n ↦ deriv (u n)) (deriv g) atTop
      (closedBall (0 : ℂ) r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc_d
      (closedBall (0 : ℂ) r) (closedBall_subset_ball hr1) (isCompact_closedBall 0 r)
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      radialSliceELpNorm p (deriv g) r ≤
        radialSliceELpNorm p (deriv (u n)) r + ENNReal.ofReal ε ∧
      radialSliceELpNorm p (deriv (u n)) r ≤
        radialSliceELpNorm p (deriv g) r + ENNReal.ofReal ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff_cont : ContinuousOn (fun w ↦ deriv g w - deriv (u n) w) (ball (0 : ℂ) 1) :=
      (hg_diff.deriv isOpen_ball).continuousOn.sub
        ((hu_diff n).deriv isOpen_ball).continuousOn
    have hdiff_cont' : ContinuousOn (fun w ↦ deriv (u n) w - deriv g w) (ball (0 : ℂ) 1) :=
      ((hu_diff n).deriv isOpen_ball).continuousOn.sub
        (hg_diff.deriv isOpen_ball).continuousOn
    have hdiff_le : radialSliceELpNorm p (fun w ↦ deriv g w - deriv (u n) w) r ≤
        ENNReal.ofReal ε := by
      refine (radialSliceELpNorm_le_of_le le_top _ r).trans ?_
      refine radialSliceELpNorm_top_le_of_forall hdiff_cont hr0 hr1 fun θ ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmem : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
          PolydiscHardyCore.norm_circleChar, mul_one]
      simpa only [dist_eq_norm] using (hN n hn _ hmem).le
    have h1 : radialSliceELpNorm p (deriv g) r ≤
        radialSliceELpNorm p (deriv (u n)) r + ENNReal.ofReal ε := by
      have htri := radialSliceELpNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ p) (deriv (u n))
        (fun w ↦ deriv g w - deriv (u n) w) r
      simp only [add_sub_cancel] at htri
      exact htri.trans (by gcongr)
    have h2 : radialSliceELpNorm p (deriv (u n)) r ≤
        radialSliceELpNorm p (deriv g) r + ENNReal.ofReal ε := by
      have hdiff_le' : radialSliceELpNorm p (fun w ↦ deriv (u n) w - deriv g w) r ≤
          ENNReal.ofReal ε := by
        refine (radialSliceELpNorm_le_of_le le_top _ r).trans ?_
        refine radialSliceELpNorm_top_le_of_forall hdiff_cont' hr0 hr1 fun θ ↦ ?_
        rw [← ofReal_norm, norm_sub_rev]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmem : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) r := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
            PolydiscHardyCore.norm_circleChar, mul_one]
        simpa only [dist_eq_norm] using (hN n hn _ hmem).le
      have htri := radialSliceELpNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ p) (deriv g)
        (fun w ↦ deriv (u n) w - deriv g w) r
      simp only [add_sub_cancel] at htri
      exact htri.trans (by gcongr)
    exact ⟨h1, h2⟩
  have hlt : radialSliceELpNorm p (deriv g) r < ⊤ :=
    radialSliceELpNorm_lt_top p (hg_diff.deriv isOpen_ball).continuousOn hr0 hr1
  rw [ENNReal.tendsto_nhds hlt.ne]
  intro ε hε
  let ε₀ : ℝ := if ε = ⊤ then 1 else ε.toReal
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hε.ne' htop
  have hε₀_le : ENNReal.ofReal ε₀ ≤ ε := by
    dsimp [ε₀]
    split_ifs with htop
    · subst htop; exact le_top
    · rw [ENNReal.ofReal_toReal htop]
  obtain ⟨N, hN⟩ := hbound ε₀ hε₀_pos
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
  · exact tsub_le_iff_right.mpr ((hN n hn).1.trans (by gcongr))
  · exact (hN n hn).2.trans (by gcongr)

private lemma analyticBesovESeminorm_le_of_tendstoLocallyUniformlyOn_le
    {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_diff : ∀ n, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1))
    (hloc : TendstoLocallyUniformlyOn u g atTop (ball (0 : ℂ) 1))
    {B : ℝ≥0∞} (hB : ∀ n, analyticBesovESeminorm p q (u n) ≤ B) :
    analyticBesovESeminorm p q g ≤ B := by
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall hu_diff) isOpen_ball
  by_cases hq : q = ⊤
  · subst hq
    rw [analyticBesovESeminorm_top]
    refine iSup_le fun r ↦ ?_
    have htend : Tendsto (fun n ↦ ENNReal.ofReal (1 - r.val) *
          radialSliceELpNorm p (deriv (u n)) r.val) atTop
        (𝓝 (ENNReal.ofReal (1 - r.val) * radialSliceELpNorm p (deriv g) r.val)) :=
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (tendsto_radialSliceELpNorm_of_tendstoLocallyUniformlyOn hu_diff hloc hg_diff
          r.property.1.le r.property.2)
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
      ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv (u n)) s.val) r).trans ?_
    simpa only [analyticBesovESeminorm_top] using hB n
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    rw [analyticBesovESeminorm_of_ne_top p hq]
    let F : ℕ → ℝ → ℝ≥0∞ := fun n ρ ↦
      ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) * (radialSliceELpNorm p (deriv (u n)) ρ) ^ q.toReal
    let G : ℝ → ℝ≥0∞ := fun ρ ↦
      ENNReal.ofReal ((1 - ρ) ^ (q.toReal - 1)) * (radialSliceELpNorm p (deriv g) ρ) ^ q.toReal
    have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
      (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable).mul
        ((aemeasurable_radialSliceELpNorm p ((hu_diff n).deriv isOpen_ball)).pow_const _)
    have hlim : ∀ ρ ∈ Ioo (0 : ℝ) 1, G ρ ≤ liminf (fun n ↦ F n ρ) atTop := fun ρ hρ ↦ by
      have ht_slice := tendsto_radialSliceELpNorm_of_tendstoLocallyUniformlyOn (p := p)
        hu_diff hloc hg_diff hρ.1.le hρ.2
      have ht_F : Tendsto (fun n ↦ F n ρ) atTop (𝓝 (G ρ)) :=
        (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
          ((ENNReal.continuous_rpow_const.tendsto _).comp ht_slice)
      refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨c, hbc, hcg⟩ := exists_between hb
      exact hbc.trans_le (le_liminf_of_le (by isBoundedDefault)
        ((ht_F.eventually (Ioi_mem_nhds hcg)).mono fun _ hn ↦ hn.le))
    have hfatou : (∫⁻ ρ in Ioo (0 : ℝ) 1, liminf (fun n ↦ F n ρ) atTop) ≤
        liminf (fun n ↦ ∫⁻ ρ in Ioo (0 : ℝ) 1, F n ρ) atTop :=
      lintegral_liminf_le' hF_meas
    have hmono_G : ∫⁻ ρ in Ioo (0 : ℝ) 1, G ρ ≤
        ∫⁻ ρ in Ioo (0 : ℝ) 1, liminf (fun n ↦ F n ρ) atTop :=
      setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hlim)
    have hlim_le : liminf (fun n ↦ ∫⁻ ρ in Ioo (0 : ℝ) 1, F n ρ) atTop ≤ B ^ q.toReal := by
      refine (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) (by isBoundedDefault)
        (by isBoundedDefault)).trans_eq (liminf_const (B ^ q.toReal))
      have hBn := hB n
      rw [analyticBesovESeminorm_of_ne_top p hq] at hBn
      have hpow := ENNReal.rpow_le_rpow hBn hq_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
    have hint_le := hmono_G.trans (hfatou.trans hlim_le)
    refine (ENNReal.rpow_le_rpow hint_le (by positivity)).trans ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- **Fatou property** for `analyticBesovESeminorm`: if a sequence of holomorphic functions
`u : ℕ → ℂ → ℂ` converges locally uniformly on `Metric.ball (0 : ℂ) 1` to `g`, then
`analyticBesovESeminorm p q g ≤ liminf (fun n ↦ analyticBesovESeminorm p q (u n)) atTop`. -/
theorem analyticBesovESeminorm_le_liminf_of_tendstoLocallyUniformlyOn
    {u : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hu_diff : ∀ n, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1))
    (hloc : TendstoLocallyUniformlyOn u g atTop (ball (0 : ℂ) 1)) :
    analyticBesovESeminorm p q g ≤ liminf (fun n ↦ analyticBesovESeminorm p q (u n)) atTop := by
  by_contra hlt
  obtain ⟨B, h1, h2⟩ := exists_between (not_le.mp hlt)
  have hfreq : ∃ᶠ n in atTop, analyticBesovESeminorm p q (u n) < B :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) h1
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hloc' : TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) g atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hloc ⊢
    intro K hK_sub hK_comp v hv
    exact hφ_mono.tendsto_atTop.eventually (hloc K hK_sub hK_comp v hv)
  exact h2.not_ge (analyticBesovESeminorm_le_of_tendstoLocallyUniformlyOn_le
    (fun k ↦ hu_diff (φ k)) hloc' (fun k ↦ (hφ_lt k).le))

/-- **Fatou property** for `DiskAnalyticBesovSpace p q`: if `u : ℕ → DiskAnalyticBesovSpace p q`
converges locally uniformly on `Metric.ball (0 : ℂ) 1` to `g` with `(u n).seminorm ≤ C` and
`‖u n‖ ≤ M` for all `n`, then `g` is holomorphic on `ball 0 1`, satisfies
`SatisfiesAnalyticBesovBound p q g`, and the normalized element `f := mkOfDifferentiableOn g ...`
obeys `f.seminorm ≤ C` and `‖f‖ ≤ M`. -/
theorem exists_mem_of_tendstoLocallyUniformlyOn
    {u : ℕ → DiskAnalyticBesovSpace p q} {g : ℂ → ℂ}
    (hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1))
    {C M : ℝ} (hC : ∀ n, (u n).seminorm ≤ C) (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
      (hg_bound : SatisfiesAnalyticBesovBound p q g),
      let f : DiskAnalyticBesovSpace p q := mkOfDifferentiableOn g hg_diff hg_bound
      f.seminorm ≤ C ∧ ‖f‖ ≤ M := by
  have hu_diff : ∀ n, DifferentiableOn ℂ (u n) (ball (0 : ℂ) 1) :=
    fun n ↦ (u n).differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall hu_diff) isOpen_ball
  have hC0 : 0 ≤ C := (u 0).seminorm_nonneg.trans (hC 0)
  have hfatou : analyticBesovESeminorm p q g ≤
      liminf (fun n ↦ analyticBesovESeminorm p q (u n)) atTop :=
    analyticBesovESeminorm_le_liminf_of_tendstoLocallyUniformlyOn hu_diff hloc
  have hC_lim : liminf (fun n ↦ analyticBesovESeminorm p q (u n)) atTop ≤ ENNReal.ofReal C := by
    refine (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq (liminf_const (ENNReal.ofReal C))
    rw [← (u n).ofReal_seminorm]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hg_bound : SatisfiesAnalyticBesovBound p q g :=
    (satisfiesAnalyticBesovBound_def p q g).mpr
      ((hfatou.trans hC_lim).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hg_diff, hg_bound, ?_⟩
  let f : DiskAnalyticBesovSpace p q := mkOfDifferentiableOn g hg_diff hg_bound
  have heq_f : EqOn f g (ball (0 : ℂ) 1) := fun _ hz ↦ mkOfDifferentiableOn_of_mem _ _ _ hz
  have hf_esem : analyticBesovESeminorm p q f = analyticBesovESeminorm p q g :=
    analyticBesovESeminorm_congr p q heq_f
  have hf_C : f.seminorm ≤ C := by
    rw [seminorm_le_iff _ hC0, hf_esem]
    exact hfatou.trans hC_lim
  have hf0_tend : Tendsto (fun n ↦ ‖u n 0‖) atTop (𝓝 ‖f 0‖) := by
    rw [mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos)]
    exact (hloc.tendsto_at (mem_ball_self one_pos)).norm
  have hf_M : ‖f‖ ≤ M := by
    rw [norm_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, ‖f 0‖ - ε ≤ ‖u n 0‖ := by
      filter_upwards [hf0_tend.eventually (Ioi_mem_nhds (by linarith : ‖f 0‖ - ε < ‖f 0‖))]
        with n hn
      exact hn.le
    have hM_lim : liminf (fun n ↦ analyticBesovESeminorm p q (u n)) atTop ≤
        ENNReal.ofReal (max 0 (M - ‖f 0‖ + ε)) := by
      refine (liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)).trans_eq
        (liminf_const (ENNReal.ofReal (max 0 (M - ‖f 0‖ + ε))))
      filter_upwards [hev] with n hn
      rw [← (u n).ofReal_seminorm]
      refine ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans' ?_)
      linarith [show ‖u n 0‖ + (u n).seminorm ≤ M from hM n]
    have hf_sub : f.seminorm ≤ max 0 (M - ‖f 0‖ + ε) := by
      rw [seminorm_le_iff _ (le_max_left _ _), hf_esem]
      exact hfatou.trans hM_lim
    have h0_le : ‖f 0‖ ≤ M :=
      le_of_tendsto hf0_tend (Eventually.of_forall fun n ↦
        (norm_apply_zero_le (u n)).trans (hM n))
    rw [max_eq_right (by linarith)] at hf_sub
    linarith
  exact ⟨hf_C, hf_M⟩

/-- `Complex.DiskAnalyticBesovSpace p q` is a complete metric space (hence a complex Banach
space) for `1 ≤ p, q ≤ ∞`. -/
instance instCompleteSpace : CompleteSpace (DiskAnalyticBesovSpace p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ u n z) := fun z ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · let C : ℝ := 12 / (1 - ‖z‖)
      have hC : 0 < C := by
        dsimp [C]; exact div_pos (by norm_num) (sub_pos.mpr (mem_ball_zero_iff.mp hz))
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      exact ((u m - u n).norm_apply_le hz).trans_lt <|
        (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hC).trans_eq
          (mul_div_cancel₀ ε hC.ne')
    · exact ⟨0, fun m _ n _ ↦ by
        simp [(u m).apply_eq_zero_of_notMem hz, (u n).apply_eq_zero_of_notMem hz, hε]⟩
  choose g hg using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    obtain ⟨z₀, hz₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hR1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
    let C : ℝ := 12 / (1 - ‖z₀‖)
    have hC : 0 < C := by dsimp [C]; exact div_pos (by norm_num) (sub_pos.mpr hR1)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / (2 * C)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hle : ∀ m ≥ N, dist (u m z) (u n z) ≤ C * (ε / (2 * C)) := fun m hm ↦ by
      rw [dist_eq_norm, ← sub_apply]
      exact ((u m - u n).norm_apply_le_of_mem_closedBall hR1
        (mem_closedBall_zero_iff.mpr (hmax hz))).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN m hm n hn).le) hC.le)
    exact ((le_of_tendsto ((hg z).dist tendsto_const_nhds) (Filter.eventually_atTop.mpr ⟨N, hle⟩))
      |>.trans_eq (by field_simp [hC.ne'])).trans_lt (half_lt_self hε)
  have h_bdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) 1 one_pos
    have hfin : ∃ M₀ : ℝ, ∀ n < N, ‖u n‖ ≤ M₀ := by
      rcases eq_or_ne N 0 with rfl | hN0
      · exact ⟨0, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
      · obtain ⟨M₀, hM₀⟩ := (Finset.range N).exists_max_image (fun n ↦ ‖u n‖)
          ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩
        exact ⟨‖u M₀‖, fun n hn ↦ hM₀.2 n (Finset.mem_range.mpr hn)⟩
    obtain ⟨M₀, hM₀⟩ := hfin
    refine ⟨max M₀ (‖u N‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (hM₀ n hn).trans (le_max_left _ _)
    · have hnN := not_lt.mp hn
      have hd : ‖u n - u N‖ < 1 := by simpa [dist_eq_norm] using hN n hnN N le_rfl
      calc ‖u n‖ = ‖(u n - u N) + u N‖ := by simp
        _ ≤ ‖u n - u N‖ + ‖u N‖ := norm_add_le _ _
        _ ≤ ‖u N‖ + 1 := by linarith
        _ ≤ max M₀ (‖u N‖ + 1) := le_max_right _ _
  obtain ⟨M, hM⟩ := h_bdd
  obtain ⟨hg_diff, hg_bound, _, _⟩ :=
    exists_mem_of_tendstoLocallyUniformlyOn hloc (fun n ↦ (u n).seminorm_le_norm.trans (hM n)) hM
  let f : DiskAnalyticBesovSpace p q := mkOfDifferentiableOn g hg_diff hg_bound
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hloc_sub : TendstoLocallyUniformlyOn (fun k z ↦ (u (k + N) - u m) z) (fun z ↦ g z - u m z)
      atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hloc ⊢
    intro K hK_sub hK_comp
    have hshift : TendstoUniformlyOn (fun k z ↦ u (k + N) z) g atTop K :=
      fun v hv ↦ (tendsto_add_atTop_nat N).eventually (hloc K hK_sub hK_comp v hv)
    have hconst : TendstoUniformlyOn (fun (_ : ℕ) z ↦ u m z) (fun z ↦ u m z) atTop K :=
      fun _ hv ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hv
    exact hshift.sub hconst
  have hsub_le : ∀ k, ‖u (k + N) - u m‖ ≤ ε / 2 := fun k ↦ by
    simpa [dist_eq_norm] using (hN (k + N) (Nat.le_add_left N k) m hm).le
  obtain ⟨hdiff_sub, hbound_sub, _, hnorm_sub⟩ := exists_mem_of_tendstoLocallyUniformlyOn
    hloc_sub (fun k ↦ (u (k + N) - u m).seminorm_le_norm.trans (hsub_le k)) hsub_le
  have hf_eq : f - u m = mkOfDifferentiableOn (fun z ↦ g z - u m z) hdiff_sub hbound_sub :=
    ext fun z hz ↦ by simp [f, hz]
  rw [dist_comm, dist_eq_norm, hf_eq]
  exact hnorm_sub.trans_lt (half_lt_self hε)

end Completeness

end DiskAnalyticBesovSpace

end Complex
