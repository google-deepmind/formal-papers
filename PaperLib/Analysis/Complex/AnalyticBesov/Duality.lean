/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import PaperLib.Analysis.Complex.AnalyticBesov.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Besov–Bloch Equivalence, Cauchy–Bergman Duality, and Forelli–Rudin Circle Bounds

Establishes the Besov–Bloch equivalence, Besov inclusions, Cauchy–Bergman duality pairing,
and Forelli–Rudin circle bounds on `Complex.DiskAnalyticBesovSpace`.

## Main declarations

* `Complex.DiskAnalyticBesovSpace.toDiskBlochSpace`, `ofDiskBlochSpace`,
  `embedOfLeLeft`, `embedOfLeRight`: Bloch isomorphism and Besov inclusions.
* `Complex.cauchyPairing`, `bergmanPairing`, `backwardShift`,
  `cauchyPairing_eq_bergmanPairing_deriv_backwardShift`,
  `bergmanPairing_backwardShift_deriv_eq_weighted`, `norm_cauchyPairing_le_besov`:
  Green's formula and Besov duality pairing bound.
* `Complex.integral_inv_norm_one_sub_mul_exp_sq`, `forelliRudin_circle_integral_le`:
  Forelli–Rudin circle integral estimates.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Bloch Equivalence and Continuous Besov Embeddings -/

namespace DiskAnalyticBesovSpace

section BlochEquivalence

/-- Interior Bloch derivative bound for `f : DiskAnalyticBesovSpace ⊤ ⊤`. -/
theorem one_sub_sq_mul_norm_deriv_le_of_top_top (f : DiskAnalyticBesovSpace ⊤ ⊤)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 2 * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · subst hz0
    have hbd : ENNReal.ofReal (1 - (1 / 2 : ℝ)) * radialSliceELpNorm ⊤ (deriv f) (1 / 2) ≤
        ENNReal.ofReal f.seminorm := by
      refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.val) * radialSliceELpNorm ⊤ (deriv f) s.val)
        ⟨1 / 2, by norm_num⟩).trans ?_
      rw [← analyticBesovESeminorm_top, f.ofReal_seminorm]
    have h0_le : ‖deriv f 0‖ₑ ≤ radialSliceELpNorm ⊤ (deriv f) (1 / 2) :=
      enorm_le_radialSliceELpNorm_top_of_mem_closedBall (f.differentiableOn.deriv isOpen_ball)
        (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr (by norm_num))
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * ‖deriv f 0‖ₑ ≤ ENNReal.ofReal f.seminorm :=
      calc ENNReal.ofReal (1 / 2 : ℝ) * ‖deriv f 0‖ₑ
          ≤ ENNReal.ofReal (1 - (1 / 2 : ℝ)) * radialSliceELpNorm ⊤ (deriv f) (1 / 2) :=
            mul_le_mul (by norm_num) h0_le zero_le zero_le
        _ ≤ ENNReal.ofReal f.seminorm := hbd
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)] at hmul
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, one_mul]
    linarith [(ENNReal.ofReal_le_ofReal_iff f.seminorm_nonneg).mp hmul]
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
        ENNReal.ofReal f.seminorm := by
      refine (le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
        ENNReal.ofReal (1 - s.val) * radialSliceELpNorm ⊤ (deriv f) s.val)
        ⟨‖z‖, ⟨hr0, hz1⟩⟩).trans ?_
      rw [← analyticBesovESeminorm_top, f.ofReal_seminorm]
    have hmul : ENNReal.ofReal (1 - ‖z‖) * ‖deriv f z‖ₑ ≤ ENNReal.ofReal f.seminorm :=
      (mul_le_mul_of_nonneg_left hpt zero_le).trans hbd
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hz1.le)] at hmul
    have hreal := (ENNReal.ofReal_le_ofReal_iff f.seminorm_nonneg).mp hmul
    calc (1 - ‖z‖ ^ 2) * ‖deriv f z‖
        = (1 + ‖z‖) * ((1 - ‖z‖) * ‖deriv f z‖) := by ring
      _ ≤ 2 * f.seminorm :=
          mul_le_mul (by linarith) hreal (mul_nonneg (sub_nonneg.mpr hz1.le) (norm_nonneg _))
            (by norm_num)

/-- The `(⊤, ⊤)`-Besov seminorm of a Bloch function is bounded by its Bloch seminorm. -/
theorem analyticBesovESeminorm_top_top_le_bloch (g : DiskBlochSpace) :
    analyticBesovESeminorm ⊤ ⊤ g ≤ ENNReal.ofReal g.seminorm := by
  rw [analyticBesovESeminorm_top]
  refine iSup_le fun r ↦ ?_
  have h1r : 0 ≤ 1 - r.val := sub_nonneg.mpr r.property.2.le
  have hslice : radialSliceELpNorm ⊤ (deriv g) r.val ≤
      ENNReal.ofReal (g.seminorm / (1 - r.val)) := by
    refine radialSliceELpNorm_top_le_of_forall (g.differentiableOn.deriv isOpen_ball).continuousOn
      r.property.1.le r.property.2 fun θ ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz : (r.val : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg r.property.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact r.property.2
    have hbl := g.one_sub_sq_mul_norm_deriv_le_seminorm hz
    rw [norm_mul, Complex.norm_of_nonneg r.property.1.le, PolydiscHardyCore.norm_circleChar,
      mul_one] at hbl
    rw [le_div_iff₀ (sub_pos.mpr r.property.2), mul_comm]
    calc (1 - r.val) * ‖deriv g ((r.val : ℂ) * PolydiscHardyCore.circleChar θ)‖
        ≤ (1 + r.val) *
            ((1 - r.val) * ‖deriv g ((r.val : ℂ) * PolydiscHardyCore.circleChar θ)‖) :=
          le_mul_of_one_le_left (mul_nonneg h1r (norm_nonneg _)) (by linarith [r.property.1])
      _ = (1 - r.val ^ 2) * ‖deriv g ((r.val : ℂ) * PolydiscHardyCore.circleChar θ)‖ := by ring
      _ ≤ g.seminorm := hbl
  calc ENNReal.ofReal (1 - r.val) * radialSliceELpNorm ⊤ (deriv g) r.val
      ≤ ENNReal.ofReal (1 - r.val) * ENNReal.ofReal (g.seminorm / (1 - r.val)) :=
        mul_le_mul_of_nonneg_left hslice zero_le
    _ = ENNReal.ofReal ((1 - r.val) * (g.seminorm / (1 - r.val))) := (ENNReal.ofReal_mul h1r).symm
    _ = ENNReal.ofReal g.seminorm := by rw [mul_div_cancel₀ _ (sub_pos.mpr r.property.2).ne']

/-- Continuous linear embedding `DiskAnalyticBesovSpace ⊤ ⊤ →L[ℂ] DiskBlochSpace`. -/
def toDiskBlochSpace : DiskAnalyticBesovSpace ⊤ ⊤ →L[ℂ] DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn
        (satisfiesBlochBound_iff.mpr
          ⟨2 * f.seminorm, fun _ hz ↦ one_sub_sq_mul_norm_deriv_le_of_top_top f hz⟩)
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          DiskBlochSpace.add_apply, add_apply]
      map_smul' := fun c f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz, RingHom.id_apply,
          DiskBlochSpace.smul_apply, smul_apply] }
    2 fun f ↦ by
      rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm, LinearMap.coe_mk, AddHom.coe_mk]
      rw [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), norm_def]
      have hsem : (DiskBlochSpace.mkOfDifferentiableOn f f.differentiableOn
          (satisfiesBlochBound_iff.mpr
            ⟨2 * f.seminorm, fun _ hz ↦ one_sub_sq_mul_norm_deriv_le_of_top_top f hz⟩)).seminorm ≤
          2 * f.seminorm :=
        (DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ by
          rw [DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
          exact one_sub_sq_mul_norm_deriv_le_of_top_top f hz
      linarith [norm_nonneg (f 0)]

/-- Continuous linear embedding `DiskBlochSpace →L[ℂ] DiskAnalyticBesovSpace ⊤ ⊤`. -/
def ofDiskBlochSpace : DiskBlochSpace →L[ℂ] DiskAnalyticBesovSpace ⊤ ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ mkOfDifferentiableOn g g.differentiableOn
        ((satisfiesAnalyticBesovBound_def ⊤ ⊤ g).mpr
          ((analyticBesovESeminorm_top_top_le_bloch g).trans_lt ENNReal.ofReal_lt_top))
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_of_mem _ _ _ hz, add_apply, DiskBlochSpace.add_apply]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_of_mem _ _ _ hz, RingHom.id_apply, smul_apply,
          DiskBlochSpace.smul_apply] }
    1 fun g ↦ by
      rw [norm_def, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos),
        DiskBlochSpace.norm_eq_norm_zero_add_seminorm, one_mul]
      have hsem : (mkOfDifferentiableOn g g.differentiableOn
          ((satisfiesAnalyticBesovBound_def ⊤ ⊤ g).mpr
            ((analyticBesovESeminorm_top_top_le_bloch g).trans_lt ENNReal.ofReal_lt_top))).seminorm
          ≤ g.seminorm := by
        rw [seminorm_le_iff _ g.seminorm_nonneg,
          analyticBesovESeminorm_congr ⊤ ⊤ fun _ hz ↦ mkOfDifferentiableOn_of_mem _ _ _ hz]
        exact analyticBesovESeminorm_top_top_le_bloch g
      linarith

@[simp, grind =]
theorem toDiskBlochSpace_apply (f : DiskAnalyticBesovSpace ⊤ ⊤) (z : ℂ) :
    toDiskBlochSpace f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [toDiskBlochSpace]; exact DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz
  · rw [DiskBlochSpace.apply_eq_zero_of_notMem _ hz, f.apply_eq_zero_of_notMem hz]

@[simp, grind =]
theorem ofDiskBlochSpace_apply (g : DiskBlochSpace) (z : ℂ) :
    ofDiskBlochSpace g z = g z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [ofDiskBlochSpace]; exact mkOfDifferentiableOn_of_mem _ _ _ hz
  · rw [apply_eq_zero_of_notMem _ hz, g.apply_eq_zero_of_notMem hz]

/-- Seminorm comparison `(toDiskBlochSpace f).seminorm ≤ 2 * f.seminorm`. -/
theorem seminorm_toDiskBlochSpace_le (f : DiskAnalyticBesovSpace ⊤ ⊤) :
    (toDiskBlochSpace f).seminorm ≤ 2 * f.seminorm :=
  (DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ _ ↦ toDiskBlochSpace_apply f _⟩)]
    exact one_sub_sq_mul_norm_deriv_le_of_top_top f hz

/-- Norm comparison `‖toDiskBlochSpace f‖ ≤ 2 * ‖f‖`. -/
theorem norm_toDiskBlochSpace_le (f : DiskAnalyticBesovSpace ⊤ ⊤) :
    ‖toDiskBlochSpace f‖ ≤ 2 * ‖f‖ := by
  rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm, toDiskBlochSpace_apply, norm_def]
  linarith [seminorm_toDiskBlochSpace_le f, norm_nonneg (f 0)]

/-- Seminorm comparison `(ofDiskBlochSpace g).seminorm ≤ g.seminorm`. -/
theorem seminorm_ofDiskBlochSpace_le (g : DiskBlochSpace) :
    (ofDiskBlochSpace g).seminorm ≤ g.seminorm := by
  rw [seminorm_le_iff _ g.seminorm_nonneg,
    analyticBesovESeminorm_congr ⊤ ⊤ fun _ _ ↦ ofDiskBlochSpace_apply g _]
  exact analyticBesovESeminorm_top_top_le_bloch g

/-- Norm comparison `‖ofDiskBlochSpace g‖ ≤ ‖g‖`. -/
theorem norm_ofDiskBlochSpace_le (g : DiskBlochSpace) : ‖ofDiskBlochSpace g‖ ≤ ‖g‖ := by
  rw [norm_def, ofDiskBlochSpace_apply, DiskBlochSpace.norm_eq_norm_zero_add_seminorm]
  linarith [seminorm_ofDiskBlochSpace_le g]

@[simp]
theorem toDiskBlochSpace_ofDiskBlochSpace (g : DiskBlochSpace) :
    toDiskBlochSpace (ofDiskBlochSpace g) = g := DiskBlochSpace.ext fun _ ↦ by simp

@[simp]
theorem ofDiskBlochSpace_toDiskBlochSpace (f : DiskAnalyticBesovSpace ⊤ ⊤) :
    ofDiskBlochSpace (toDiskBlochSpace f) = f := ext fun _ _ ↦ by simp

end BlochEquivalence

section Embeddings

/-- Continuous linear inclusion `DiskAnalyticBesovSpace p₂ q →L[ℂ] DiskAnalyticBesovSpace p₁ q`
for `p₁ ≤ p₂` (with operator norm at most `1`). -/
def embedOfLeLeft {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (q : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] :
    DiskAnalyticBesovSpace p₂ q →L[ℂ] DiskAnalyticBesovSpace p₁ q :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn f f.differentiableOn
        ((satisfiesAnalyticBesovBound_def p₁ q f).mpr
          ((analyticBesovESeminorm_le_of_le_left hp q f).trans_lt f.satisfiesAnalyticBesovBound))
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_of_mem _ _ _ hz, add_apply]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_of_mem _ _ _ hz, RingHom.id_apply, smul_apply] }
    1 fun f ↦ by
      rw [norm_def, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), norm_def, one_mul]
      have hsem : (mkOfDifferentiableOn f f.differentiableOn
          ((satisfiesAnalyticBesovBound_def p₁ q f).mpr
            ((analyticBesovESeminorm_le_of_le_left hp q f).trans_lt
              f.satisfiesAnalyticBesovBound))).seminorm ≤ f.seminorm := by
        rw [seminorm_le_iff _ f.seminorm_nonneg,
          analyticBesovESeminorm_congr p₁ q fun _ hz ↦ mkOfDifferentiableOn_of_mem _ _ _ hz,
          f.ofReal_seminorm]
        exact analyticBesovESeminorm_le_of_le_left hp q f
      linarith

@[simp, grind =]
theorem embedOfLeLeft_apply {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (q : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)]
    (f : DiskAnalyticBesovSpace p₂ q) (z : ℂ) :
    embedOfLeLeft hp q f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [embedOfLeLeft]; exact mkOfDifferentiableOn_of_mem _ _ _ hz
  · rw [apply_eq_zero_of_notMem _ hz, f.apply_eq_zero_of_notMem hz]

/-- Norm bound `‖embedOfLeLeft hp q f‖ ≤ ‖f‖`. -/
theorem norm_embedOfLeLeft_le {p₁ p₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (q : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)] (f : DiskAnalyticBesovSpace p₂ q) :
    ‖embedOfLeLeft hp q f‖ ≤ ‖f‖ :=
  ((embedOfLeLeft hp q).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Continuous linear inclusion `DiskAnalyticBesovSpace p q₁ →L[ℂ] DiskAnalyticBesovSpace p q₂`
for `1 ≤ q₁ ≤ q₂` (with operator norm at most `Real.exp 1`). -/
def embedOfLeRight (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] :
    DiskAnalyticBesovSpace p q₁ →L[ℂ] DiskAnalyticBesovSpace p q₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn f f.differentiableOn
        ((satisfiesAnalyticBesovBound_def p q₂ f).mpr
          ((analyticBesovESeminorm_le_of_le_right p Fact.out hq f.differentiableOn).trans_lt
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.satisfiesAnalyticBesovBound)))
      map_add' := fun f g ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_of_mem _ _ _ hz, add_apply]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        simp only [mkOfDifferentiableOn_of_mem _ _ _ hz, RingHom.id_apply, smul_apply] }
    (Real.exp 1) fun f ↦ by
      rw [norm_def, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), norm_def, mul_add]
      have hsem : (mkOfDifferentiableOn f f.differentiableOn
          ((satisfiesAnalyticBesovBound_def p q₂ f).mpr
            ((analyticBesovESeminorm_le_of_le_right p Fact.out hq f.differentiableOn).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.satisfiesAnalyticBesovBound)))).seminorm ≤
          Real.exp 1 * f.seminorm := by
        rw [seminorm_le_iff _ (mul_nonneg (Real.exp_pos 1).le f.seminorm_nonneg),
          analyticBesovESeminorm_congr p q₂ fun _ hz ↦ mkOfDifferentiableOn_of_mem _ _ _ hz,
          ENNReal.ofReal_mul (Real.exp_pos 1).le, f.ofReal_seminorm]
        exact analyticBesovESeminorm_le_of_le_right p Fact.out hq f.differentiableOn
      exact add_le_add (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [Real.add_one_le_exp (1 : ℝ)])) hsem

@[simp, grind =]
theorem embedOfLeRight_apply (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (f : DiskAnalyticBesovSpace p q₁) (z : ℂ) :
    embedOfLeRight p hq f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · dsimp [embedOfLeRight]; exact mkOfDifferentiableOn_of_mem _ _ _ hz
  · rw [apply_eq_zero_of_notMem _ hz, f.apply_eq_zero_of_notMem hz]

/-- Norm bound `‖embedOfLeRight p hq f‖ ≤ Real.exp 1 * ‖f‖`. -/
theorem norm_embedOfLeRight_le (p : ℝ≥0∞) {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (f : DiskAnalyticBesovSpace p q₁) :
    ‖embedOfLeRight p hq f‖ ≤ Real.exp 1 * ‖f‖ :=
  ((embedOfLeRight p hq).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Real.exp_pos 1).le _) (norm_nonneg f))

end Embeddings

end DiskAnalyticBesovSpace

/-! ### Section 2: Cauchy Pairing, Bergman Pairing, Backward Shift, and Green's Formula -/

section PairingsAndBackwardShift

/-- The normalized Cauchy sesquilinear pairing
`⟨f, g⟩ = ∫ θ, f (circleChar θ) * star (g (circleChar θ)) ∂unitCircleMeasure`. -/
def cauchyPairing (f g : ℂ → ℂ) : ℂ :=
  ∫ θ : AddCircle (1 : ℝ),
    f (PolydiscHardyCore.circleChar θ) * star (g (PolydiscHardyCore.circleChar θ))
      ∂PolydiscHardyCore.unitCircleMeasure

/-- Definitional unfolding of `cauchyPairing`. -/
theorem cauchyPairing_def (f g : ℂ → ℂ) :
    cauchyPairing f g = ∫ θ : AddCircle (1 : ℝ),
      f (PolydiscHardyCore.circleChar θ) * star (g (PolydiscHardyCore.circleChar θ))
        ∂PolydiscHardyCore.unitCircleMeasure := rfl

/-- Conjugate symmetry of `cauchyPairing`. -/
theorem cauchyPairing_conj_symm (f g : ℂ → ℂ) :
    star (cauchyPairing f g) = cauchyPairing g f := by
  rw [cauchyPairing_def, cauchyPairing_def, Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [mul_comm])

/-- Left `ℂ`-linearity of `cauchyPairing`. -/
theorem cauchyPairing_smul_left (c : ℂ) (f g : ℂ → ℂ) :
    cauchyPairing (fun z ↦ c * f z) g = c * cauchyPairing f g := by
  simp only [cauchyPairing_def, mul_assoc, integral_const_mul]

/-- Right conjugate-linearity of `cauchyPairing`. -/
theorem cauchyPairing_smul_right (c : ℂ) (f g : ℂ → ℂ) :
    cauchyPairing f (fun z ↦ c * g z) = star c * cauchyPairing f g := by
  simp only [cauchyPairing_def, star_mul']; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by ring)

/-- Orthogonality of monomials under `cauchyPairing`. -/
theorem cauchyPairing_monomial (m n : ℕ) :
    cauchyPairing (fun z ↦ z ^ m) (fun z ↦ z ^ n) = if m = n then 1 else 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [cauchyPairing_def, PolydiscHardyCore.unitCircleMeasure_def]
  have heq : (fun θ : AddCircle (1 : ℝ) ↦
        PolydiscHardyCore.circleChar θ ^ m * star (PolydiscHardyCore.circleChar θ ^ n)) =
      fun θ ↦ (AddCircle.fourier (T := 1) ((m : ℤ) - (n : ℤ)) θ : ℂ) := funext fun θ ↦ by
    rw [PolydiscHardyCore.circleChar_pow, PolydiscHardyCore.circleChar_pow, Complex.star_def,
      ← AddCircle.fourier_neg, sub_eq_add_neg, AddCircle.fourier_add]
  rw [heq]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((m : ℤ) - (n : ℤ)))
    rw [Pi.single_eq_of_ne (by omega)] at hc
    have h0 : ∫ θ : AddCircle (1 : ℝ), (AddCircle.fourier (T := 1) ((m : ℤ) - (n : ℤ)) θ : ℂ)
        ∂AddCircle.haarAddCircle = 0 := by
      simpa [AddCircle.fourierCoeff, AddCircle.fourier_neg, smul_eq_mul] using hc
    simpa [hmn] using h0

/-- The normalized Bergman inner product
`(h, g) = ∫ u in Metric.ball (0 : ℂ) 1, h u * star (g u) ∂diskAreaMeasure`. -/
def bergmanPairing (h g : ℂ → ℂ) : ℂ :=
  ∫ u in ball (0 : ℂ) 1, h u * star (g u) ∂diskAreaMeasure

/-- Definitional unfolding of `bergmanPairing`. -/
theorem bergmanPairing_def (h g : ℂ → ℂ) :
    bergmanPairing h g = ∫ u in ball (0 : ℂ) 1, h u * star (g u) ∂diskAreaMeasure := rfl

/-- Full-space integral form of `bergmanPairing` with respect to `diskAreaMeasure`. -/
theorem bergmanPairing_eq_integral (h g : ℂ → ℂ) :
    bergmanPairing h g = ∫ u, h u * star (g u) ∂diskAreaMeasure := by
  rw [bergmanPairing_def]
  conv_rhs => rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure]

/-- Conjugate symmetry of `bergmanPairing`. -/
theorem bergmanPairing_conj_symm (h g : ℂ → ℂ) :
    star (bergmanPairing h g) = bergmanPairing g h := by
  rw [bergmanPairing_def, bergmanPairing_def, Complex.star_def, ← integral_conj]
  exact setIntegral_congr_fun isOpen_ball.measurableSet fun u _ ↦ by simp [mul_comm]

/-- Orthogonality of monomials under `bergmanPairing`. -/
theorem bergmanPairing_monomial (m n : ℕ) :
    bergmanPairing (fun z ↦ z ^ m) (fun z ↦ z ^ n) = if m = n then ((m + 1 : ℂ))⁻¹ else 0 := by
  rw [bergmanPairing_def]
  have hcomm : ∫ u in ball (0 : ℂ) 1, u ^ m * star (u ^ n) ∂diskAreaMeasure =
      ∫ u in ball (0 : ℂ) 1, star (u ^ n) * u ^ m ∂diskAreaMeasure :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun u _ ↦ mul_comm _ _
  rw [hcomm, setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl n m]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Ne.symm hmn]

/-- The holomorphic backward shift operator
`(S^* g)(z) = (g z - g 0) / z` for `z ≠ 0` and `deriv g 0` at `z = 0`. -/
def backwardShift (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv g 0 else (g z - g 0) / z

/-- Definitional unfolding of `backwardShift`. -/
theorem backwardShift_def (g : ℂ → ℂ) (z : ℂ) :
    backwardShift g z = if z = 0 then deriv g 0 else (g z - g 0) / z := rfl

@[simp]
theorem backwardShift_zero (g : ℂ → ℂ) : backwardShift g 0 = deriv g 0 := by
  simp [backwardShift_def]

@[simp]
theorem backwardShift_of_ne_zero (g : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    backwardShift g z = (g z - g 0) / z := by simp [backwardShift_def, hz]

/-- Identification of `backwardShift g` with Mathlib's `dslope g 0`. -/
theorem backwardShift_eq_dslope (g : ℂ → ℂ) : backwardShift g = dslope g 0 := by
  ext z; by_cases hz : z = 0
  · subst hz; simp
  · rw [backwardShift_of_ne_zero _ hz, dslope_of_ne _ hz, slope_def_field, sub_zero]

/-- If `g` is holomorphic on `Metric.ball (0 : ℂ) R` (`0 < R`), then `backwardShift g` is also
holomorphic on `Metric.ball (0 : ℂ) R`. -/
theorem differentiableOn_backwardShift {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    DifferentiableOn ℂ (backwardShift g) (ball (0 : ℂ) R) := by
  rw [backwardShift_eq_dslope]
  exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hR))).mpr hg

/-- Power-series expansion of `backwardShift g` on `Metric.ball (0 : ℂ) R` (`0 < R`). -/
theorem hasSum_taylorCoeff_backwardShift {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ (((n + 1 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) g 0) * z ^ n)
      (backwardShift g z) := by
  have hg_series := Complex.hasSum_taylorSeries_on_ball hg hz
  have hshift : HasSum (fun n : ℕ ↦
      ((((n + 1 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) g 0) * z ^ n) * z) (g z - g 0) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hg_series
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, sub_zero, pow_zero, smul_eq_mul, one_mul] at hs
    exact hs.congr_fun fun n ↦ by rw [pow_succ]; ring
  by_cases hz0 : z = 0
  · subst hz0; rw [backwardShift_zero]
    refine (hasSum_ite_eq 0 (deriv g 0)).congr_fun fun n ↦ ?_
    rcases n with _ | k <;> simp [pow_succ]
  · rw [backwardShift_of_ne_zero g hz0]
    exact (hshift.div_const z).congr_fun fun n ↦ by rw [mul_div_cancel_right₀ _ hz0]

/-- Integral representation `(S^* g)(z) = ∫ t in (0 : ℝ)..1, deriv g (t * z)` for `g`
holomorphic on `Metric.ball (0 : ℂ) R` (`0 < R`) and `z ∈ Metric.ball (0 : ℂ) R`. -/
theorem backwardShift_eq_integral {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    backwardShift g z = ∫ t in (0 : ℝ)..1, deriv g ((t : ℂ) * z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hpath : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) R := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv g ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) :=
    (hg.deriv isOpen_ball).continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) hpath
  have hftc : ∫ t in (0 : ℝ)..1, deriv g ((t : ℂ) * z) * z = g z - g 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      (show HasDerivAt (fun s : ℂ ↦ g (s * z)) (deriv g ((t : ℂ) * z) * z) (t : ℂ) by
        simpa [Function.comp_def] using
          (hg.differentiableAt (isOpen_ball.mem_nhds (hpath t ht))).hasDerivAt.comp (t : ℂ)
            ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal)
      (hcont.mul continuousOn_const).intervalIntegrable]
    simp
  rw [backwardShift_of_ne_zero g hz0, ← hftc, intervalIntegral.integral_mul_const,
    mul_div_cancel_right₀ _ hz0]

end PairingsAndBackwardShift

/-! ### Section 3: Green's Formula, HKZ $\alpha = 1$, and Besov Duality Lemma -/

section DualityProofs

private lemma summable_taylor_coeffs_of_ball {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) :
    Summable fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)‖ := by
  let r₀ : ℝ := (1 + R) / 2
  have hr₀_gt : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < R := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hmem : (r₀ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt
  have hhas : HasSum (fun n : ℕ ↦
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * (r₀ : ℂ) ^ n) (f (r₀ : ℂ)) :=
    (Complex.hasSum_taylorSeries_on_ball hf hmem).congr_fun fun _ ↦ by
      simp only [sub_zero, smul_eq_mul]; ring
  have hlim := hhas.summable.tendsto_atTop_zero.norm; rw [norm_zero] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun n ↦ ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * (r₀ : ℂ) ^ n‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hr₀_pos.le)
      (inv_lt_one_of_one_lt₀ hr₀_gt)).mul_left C)
  have hcn : ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r₀ ^ n ≤ C := by
    rw [← Complex.norm_of_nonneg hr₀_pos.le, ← norm_pow, ← norm_mul]
    by_cases h : n < N + 1
    · exact (Finset.le_sup' (fun k ↦
        ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * (r₀ : ℂ) ^ k‖)
        (Finset.mem_range.mpr h)).trans (le_max_right _ _)
    · have hlt := hN n (by omega); rw [Real.dist_eq, sub_zero] at hlt
      exact ((le_abs_self _).trans hlt.le).trans (le_max_left _ _)
  calc ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖
      = (‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r₀ ^ n) * (r₀⁻¹) ^ n := by
        rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_pos hr₀_pos n).ne', mul_one]
    _ ≤ C * (r₀⁻¹) ^ n := mul_le_mul_of_nonneg_right hcn (by positivity)

private lemma summable_deriv_taylor_coeffs_of_ball {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) :
    Summable fun n : ℕ ↦
      ‖(((n : ℂ) + 1) * (((n + 1 : ℕ).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) f 0))‖ := by
  refine (summable_taylor_coeffs_of_ball hR (hf.deriv isOpen_ball)).congr fun n ↦ ?_
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]; congr 1; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma hasSum_deriv_taylor_on_ball {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ (((n : ℂ) + 1) * (((n + 1 : ℕ).factorial : ℂ)⁻¹ *
        iteratedDeriv (n + 1) f 0)) * z ^ n) (deriv f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball (hf.deriv isOpen_ball) hz).congr_fun fun n ↦ ?_
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, sub_zero, smul_eq_mul]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]; ring

private lemma integral_tsum_tsum_of_orthog {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℂ} (hu_meas : Measurable u)
    (hu_le : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ 1) {c : ℕ → ℂ}
    (h_orthog : ∀ m n : ℕ, ∫ ω, u ω ^ m * star (u ω ^ n) ∂μ = if m = n then c m else 0)
    {a b : ℕ → ℂ} (ha : Summable fun m ↦ ‖a m‖) (hb : Summable fun n ↦ ‖b n‖) :
    ∫ ω, (∑' m : ℕ, a m * u ω ^ m) * star (∑' n : ℕ, b n * u ω ^ n) ∂μ =
      ∑' n : ℕ, a n * star (b n) * c n := by
  have hu_pow : ∀ᵐ ω ∂μ, ∀ n : ℕ, ‖u ω ^ n‖ ≤ 1 := by
    filter_upwards [hu_le] with ω hω n; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hω
  have hB_bound : ∀ᵐ ω ∂μ, ‖∑' n : ℕ, b n * u ω ^ n‖ ≤ ∑' n : ℕ, ‖b n‖ := by
    filter_upwards [hu_pow] with ω hω
    have hs : Summable fun n ↦ ‖b n * u ω ^ n‖ := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hω n)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
      (fun n ↦ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hω n)) hb)
  have hB_meas : AEStronglyMeasurable (fun ω ↦ ∑' n : ℕ, b n * u ω ^ n) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N ω ↦ ∑ n ∈ Finset.range N, b n * u ω ^ n)
      (fun N ↦ (Finset.measurable_sum (Finset.range N) fun n _ ↦
        measurable_const.mul (hu_meas.pow_const n)).aestronglyMeasurable) ?_
    filter_upwards [hu_pow] with ω hω
    exact (Summable.of_norm_bounded hb fun n ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hω n)).hasSum.tendsto_sum_nat
  let F : ℕ → Ω → ℂ := fun m ω ↦ a m * (u ω ^ m * star (∑' n : ℕ, b n * u ω ^ n))
  have hF_bd : ∀ m, ∀ᵐ ω ∂μ, ‖F m ω‖ ≤ ‖a m‖ * ∑' n : ℕ, ‖b n‖ := fun m ↦ by
    filter_upwards [hu_pow, hB_bound] with ω hω hB
    simp only [F, norm_mul, Complex.star_def, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hω m)).trans hB)
      (norm_nonneg _)
  have hF_int : ∀ m, Integrable (F m) μ := fun m ↦
    Integrable.mono' (integrable_const _) (measurable_const.aestronglyMeasurable.mul
      ((hu_meas.pow_const m).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hB_meas))) (hF_bd m)
  have hsum_F : ∀ᵐ ω ∂μ,
      (∑' m : ℕ, a m * u ω ^ m) * star (∑' n : ℕ, b n * u ω ^ n) = ∑' m : ℕ, F m ω := by
    filter_upwards [hu_pow] with ω hω
    have hs : Summable fun m ↦ a m * u ω ^ m := Summable.of_norm_bounded ha fun m ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hω m)
    rw [← (hs.hasSum.mul_right _).tsum_eq]
    exact tsum_congr fun m ↦ by dsimp [F]; ring
  rw [integral_congr_ae hsum_F, (integral_tsum_of_summable_integral_norm hF_int (by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (ha.mul_right (∑' n : ℕ, ‖b n‖))
    calc ∫ ω, ‖F m ω‖ ∂μ ≤ ∫ _ : Ω, ‖a m‖ * ∑' n : ℕ, ‖b n‖ ∂μ :=
          integral_mono_ae (hF_int m).norm (integrable_const _) (hF_bd m)
      _ = ‖a m‖ * ∑' n : ℕ, ‖b n‖ := by rw [integral_const, probReal_univ, one_smul])).symm]
  refine tsum_congr fun m ↦ ?_
  let G : ℕ → Ω → ℂ := fun n ω ↦ a m * star (b n) * (u ω ^ m * star (u ω ^ n))
  have hG_bd : ∀ n, ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ ‖a m‖ * ‖b n‖ := fun n ↦ by
    filter_upwards [hu_pow] with ω hω
    have hnorm : ‖G n ω‖ = ‖a m‖ * ‖b n‖ * (‖u ω ^ m‖ * ‖u ω ^ n‖) := by
      simp only [G, norm_mul, Complex.star_def, Complex.norm_conj]
    rw [hnorm]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((mul_le_of_le_one_left (norm_nonneg _) (hω m)).trans (hω n))
  have hG_int : ∀ n, Integrable (G n) μ := fun n ↦
    Integrable.mono' (integrable_const _) (Measurable.aestronglyMeasurable (measurable_const.mul
      ((hu_meas.pow_const m).mul (continuous_star.measurable.comp (hu_meas.pow_const n)))))
      (hG_bd n)
  have hsum_G : ∀ᵐ ω ∂μ, F m ω = ∑' n : ℕ, G n ω := by
    filter_upwards [hu_pow] with ω hω
    have hs : Summable fun n ↦ b n * u ω ^ n := Summable.of_norm_bounded hb fun n ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hω n)
    have hconj := hs.hasSum.map (starRingEnd ℂ) continuous_conj
    dsimp [F]; rw [← ((hconj.mul_left (u ω ^ m)).mul_left (a m)).tsum_eq]
    exact tsum_congr fun n ↦ by simp only [G, Complex.star_def, Function.comp_apply, map_mul]; ring
  have hG_sum : Summable fun n ↦ ∫ ω, ‖G n ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hb.mul_left ‖a m‖)
    calc ∫ ω, ‖G n ω‖ ∂μ ≤ ∫ _ : Ω, (‖a m‖ * ‖b n‖ : ℝ) ∂μ :=
          integral_mono_ae (hG_int n).norm (integrable_const _) (hG_bd n)
      _ = ‖a m‖ * ‖b n‖ := by rw [integral_const, probReal_univ, one_smul]
  rw [integral_congr_ae hsum_G, (integral_tsum_of_summable_integral_norm hG_int hG_sum).symm]
  have hterm : ∀ n, ∫ ω, G n ω ∂μ = if n = m then a m * star (b m) * c m else 0 := fun n ↦ by
    have ho := h_orthog m n; simp only [Complex.star_def] at ho ⊢
    dsimp [G]; rw [integral_const_mul, ho]
    by_cases hnm : n = m <;> simp [hnm, Ne.symm]
  simp_rw [hterm]; exact tsum_ite_eq m _

private lemma integral_tsum_tsum_circle {a b : ℕ → ℂ} (ha : Summable fun m ↦ ‖a m‖)
    (hb : Summable fun n ↦ ‖b n‖) :
    ∫ θ : AddCircle (1 : ℝ),
        (∑' m : ℕ, a m * PolydiscHardyCore.circleChar θ ^ m) *
          star (∑' n : ℕ, b n * PolydiscHardyCore.circleChar θ ^ n)
        ∂PolydiscHardyCore.unitCircleMeasure = ∑' n : ℕ, a n * star (b n) :=
  (integral_tsum_tsum_of_orthog PolydiscHardyCore.continuous_circleChar.measurable
    (Eventually.of_forall fun θ ↦ (PolydiscHardyCore.norm_circleChar θ).le)
    (fun m n ↦ by simpa [cauchyPairing_def] using cauchyPairing_monomial m n) ha hb).trans
    (tsum_congr fun _ ↦ mul_one _)

private lemma integral_tsum_tsum_diskArea {a b : ℕ → ℂ} (ha : Summable fun m ↦ ‖a m‖)
    (hb : Summable fun n ↦ ‖b n‖) :
    ∫ u in ball (0 : ℂ) 1,
        (∑' m : ℕ, a m * u ^ m) * star (∑' n : ℕ, b n * u ^ n) ∂diskAreaMeasure =
      ∑' n : ℕ, a n * star (b n) / (n + 1 : ℂ) := by
  simpa [div_eq_mul_inv, Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure] using
    integral_tsum_tsum_of_orthog (u := id) measurable_id
      (ae_mem_ball_diskAreaMeasure.mono fun _ hu ↦ (mem_ball_zero_iff.mp hu).le)
      (fun m n ↦ by simpa [bergmanPairing_eq_integral] using bergmanPairing_monomial m n) ha hb

/-- **Green's formula** on the unit disc: for `f, g` holomorphic on `Metric.ball (0 : ℂ) R`
(`1 < R`), `cauchyPairing f g = bergmanPairing (deriv f) (backwardShift g) + f 0 * star (g 0)`. -/
theorem cauchyPairing_eq_bergmanPairing_deriv_backwardShift {R : ℝ} (hR : 1 < R)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    cauchyPairing f g = bergmanPairing (deriv f) (backwardShift g) + f 0 * star (g 0) := by
  let a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  let b : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  have ha_sum : Summable fun n ↦ ‖a n‖ := summable_taylor_coeffs_of_ball hR hf
  have hb_sum : Summable fun n ↦ ‖b n‖ := summable_taylor_coeffs_of_ball hR hg
  have hda_sum : Summable fun n : ℕ ↦ ‖((n : ℂ) + 1) * a (n + 1)‖ :=
    summable_deriv_taylor_coeffs_of_ball hR hf
  have hsb_sum : Summable fun n : ℕ ↦ ‖b (n + 1)‖ := (summable_nat_add_iff 1).mpr hb_sum
  have hcauchy : cauchyPairing f g = ∑' n : ℕ, a n * star (b n) := by
    rw [cauchyPairing_def, ← integral_tsum_tsum_circle ha_sum hb_sum]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hmem : PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, PolydiscHardyCore.norm_circleChar]; exact hR
    have hfθ := ((Complex.hasSum_taylorSeries_on_ball hf hmem).congr_fun fun n ↦ by
      simp only [sub_zero, smul_eq_mul]; exact mul_comm _ _).tsum_eq
    have hgθ := ((Complex.hasSum_taylorSeries_on_ball hg hmem).congr_fun fun n ↦ by
      simp only [sub_zero, smul_eq_mul]; exact mul_comm _ _).tsum_eq
    dsimp only [a, b]; rw [← hfθ, ← hgθ]
    refine congrArg₂ (· * star ·) (tsum_congr fun n ↦ ?_) (tsum_congr fun n ↦ ?_) <;> ring
  have hberg : bergmanPairing (deriv f) (backwardShift g) =
      ∑' n : ℕ, a (n + 1) * star (b (n + 1)) := by
    rw [bergmanPairing_def]
    have heq : EqOn (fun u ↦ deriv f u * star (backwardShift g u))
        (fun u ↦ (∑' m : ℕ, (((m : ℂ) + 1) * a (m + 1)) * u ^ m) *
          star (∑' n : ℕ, b (n + 1) * u ^ n)) (ball (0 : ℂ) 1) := fun u hu ↦ by
      have huR : u ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hu
      dsimp only [a, b]
      rw [(hasSum_deriv_taylor_on_ball hf huR).tsum_eq,
        (hasSum_taylorCoeff_backwardShift hg huR).tsum_eq]
    rw [setIntegral_congr_fun isOpen_ball.measurableSet heq,
      integral_tsum_tsum_diskArea hda_sum hsb_sum]
    refine tsum_congr fun n ↦ ?_
    have hnz : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hnz]
  have hab_sum : Summable fun n ↦ a n * star (b n) :=
    Summable.of_norm_bounded (hb_sum.mul_left (∑' m, ‖a m‖)) fun n ↦ by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (ha_sum.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  rw [hcauchy, hab_sum.tsum_eq_zero_add, hberg, add_comm]; congr 1; simp [a, b]

/-- **Weighted Bergman derivative pairing identity ($\alpha = 1$)**: for `f, g` holomorphic on
`Metric.ball (0 : ℂ) R` (`1 < R`),
`bergmanPairing (backwardShift g) (deriv f) = 2 * ∫ u in ball 0 1,
((1 / 2) * (backwardShift g u + deriv g u)) * star (deriv f u) * (1 - ‖u‖ ^ 2) ∂diskAreaMeasure`.
-/
theorem bergmanPairing_backwardShift_deriv_eq_weighted {R : ℝ} (hR : 1 < R)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    bergmanPairing (backwardShift g) (deriv f) =
      2 * ∫ u in ball (0 : ℂ) 1,
        ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) * star (deriv f u) *
          ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ∂diskAreaMeasure := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  let b : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  have hb_sum : Summable fun n ↦ ‖b n‖ := summable_taylor_coeffs_of_ball hR hg
  have hda_sum : Summable fun n : ℕ ↦ ‖((n : ℂ) + 1) * a (n + 1)‖ :=
    summable_deriv_taylor_coeffs_of_ball hR hf
  have hdb_sum : Summable fun n : ℕ ↦ ‖((n : ℂ) + 1) * b (n + 1)‖ :=
    summable_deriv_taylor_coeffs_of_ball hR hg
  have hsb_sum : Summable fun n : ℕ ↦ ‖b (n + 1)‖ := (summable_nat_add_iff 1).mpr hb_sum
  have hlhs : bergmanPairing (backwardShift g) (deriv f) =
      ∑' n : ℕ, b (n + 1) * star (a (n + 1)) := by
    rw [bergmanPairing_def]
    have heq : EqOn (fun u ↦ backwardShift g u * star (deriv f u))
        (fun u ↦ (∑' m : ℕ, b (m + 1) * u ^ m) *
          star (∑' n : ℕ, (((n : ℂ) + 1) * a (n + 1)) * u ^ n)) (ball (0 : ℂ) 1) :=
      fun u hu ↦ by
        have huR : u ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hu
        dsimp only [a, b]
        rw [(hasSum_taylorCoeff_backwardShift hg huR).tsum_eq,
          (hasSum_deriv_taylor_on_ball hf huR).tsum_eq]
    rw [setIntegral_congr_fun isOpen_ball.measurableSet heq,
      integral_tsum_tsum_diskArea hsb_sum hda_sum]
    refine tsum_congr fun n ↦ ?_
    have hnz : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [star_mul', Complex.star_def, map_add, map_natCast, map_one]; field_simp [hnz]
  let c : ℕ → ℂ := fun m ↦ ((m + 2 : ℂ) / 2) * b (m + 1)
  have hc_sum : Summable fun m ↦ ‖c m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((hsb_sum.add hdb_sum).mul_left (1 / 2))
    rw [show c m = (1 / 2 : ℂ) * (b (m + 1) + ((m : ℂ) + 1) * b (m + 1)) by dsimp [c]; ring,
      norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  let c' : ℕ → ℂ := fun m ↦ match m with | 0 => 0 | k + 1 => c k
  have hc'_sum : Summable fun m ↦ ‖c' m‖ := (summable_nat_add_iff 1).mp (hc_sum.congr fun _ ↦ rfl)
  let d' : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | k + 1 => ((k : ℂ) + 1) * a (k + 1)
  have hd'_sum : Summable fun n ↦ ‖d' n‖ := (summable_nat_add_iff 1).mp (hda_sum.congr fun _ ↦ rfl)
  have hcont1 : ContinuousOn (fun u : ℂ ↦
      ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) * star (deriv f u)) (closedBall 0 1) :=
    ((continuousOn_const.mul ((differentiableOn_backwardShift hR0 hg).continuousOn.add
      (hg.deriv isOpen_ball).continuousOn)).mul ((hf.deriv isOpen_ball).continuousOn).star).mono
      (closedBall_subset_ball hR)
  have h1_int : IntegrableOn (fun u : ℂ ↦
      ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) * star (deriv f u))
      (ball (0 : ℂ) 1) diskAreaMeasure :=
    (integrable_diskAreaMeasure_iff.mpr ((hcont1.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)).integrableOn
  have h2_int : IntegrableOn (fun u : ℂ ↦
      (u * ((1 / 2 : ℂ) * (backwardShift g u + deriv g u))) * star (u * deriv f u))
      (ball (0 : ℂ) 1) diskAreaMeasure := by
    have hcont2 : ContinuousOn (fun u : ℂ ↦
        (u * ((1 / 2 : ℂ) * (backwardShift g u + deriv g u))) * star (u * deriv f u))
        (closedBall (0 : ℂ) 1) :=
      ((continuousOn_id.mul continuousOn_id.star).mul hcont1).congr fun u _ ↦ by
        simp only [Pi.mul_apply, Pi.star_apply, id_eq, star_mul']; ring
    exact (integrable_diskAreaMeasure_iff.mpr ((hcont2.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)).integrableOn
  have hsplit : ∫ u in ball (0 : ℂ) 1,
        ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) * star (deriv f u) *
          ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ∂diskAreaMeasure =
      (∫ u in ball (0 : ℂ) 1,
        ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) * star (deriv f u) ∂diskAreaMeasure) -
      (∫ u in ball (0 : ℂ) 1,
        (u * ((1 / 2 : ℂ) * (backwardShift g u + deriv g u))) * star (u * deriv f u)
        ∂diskAreaMeasure) := by
    rw [← integral_sub h1_int h2_int]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun u _ ↦ ?_
    have hnormsq : ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) = 1 - u * star u := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.star_def,
        Complex.mul_conj', Complex.ofReal_pow]
    rw [hnormsq]; simp only [star_mul']; ring
  have hD_sum : ∀ u ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ c m * u ^ m) ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) :=
    fun u hu ↦ by
      have huR : u ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hu
      refine (((hasSum_taylorCoeff_backwardShift hg huR).add
        (hasSum_deriv_taylor_on_ball hg huR)).mul_left (1 / 2 : ℂ)).congr_fun fun m ↦ ?_
      dsimp [c, b]; ring
  have hI1 : ∫ u in ball (0 : ℂ) 1,
        ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) * star (deriv f u) ∂diskAreaMeasure =
      ∑' n : ℕ, c n * star (((n : ℂ) + 1) * a (n + 1)) / (n + 1 : ℂ) := by
    rw [← integral_tsum_tsum_diskArea hc_sum hda_sum]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ ?_
    rw [(hD_sum u hu).tsum_eq, (hasSum_deriv_taylor_on_ball hf (ball_subset_ball hR.le hu)).tsum_eq]
  have hI2 : ∫ u in ball (0 : ℂ) 1,
        (u * ((1 / 2 : ℂ) * (backwardShift g u + deriv g u))) * star (u * deriv f u)
        ∂diskAreaMeasure =
      ∑' n : ℕ, c n * star (((n : ℂ) + 1) * a (n + 1)) / (n + 2 : ℂ) := by
    have h1 : ∀ u ∈ ball (0 : ℂ) 1,
        u * ((1 / 2 : ℂ) * (backwardShift g u + deriv g u)) = ∑' m : ℕ, c' m * u ^ m :=
      fun u hu ↦ by
        have hs : HasSum (fun m : ℕ ↦ c' m * u ^ m)
            (u * ((1 / 2 : ℂ) * (backwardShift g u + deriv g u))) := by
          rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
          simp only [c', zero_mul, sub_zero]
          exact ((hD_sum u hu).mul_left u).congr_fun fun m ↦ by rw [pow_succ]; ring
        exact hs.tsum_eq.symm
    have h2 : ∀ u ∈ ball (0 : ℂ) 1, u * deriv f u = ∑' n : ℕ, d' n * u ^ n := fun u hu ↦ by
      have hs : HasSum (fun n : ℕ ↦ d' n * u ^ n) (u * deriv f u) := by
        rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
        simp only [d', zero_mul, sub_zero]
        exact ((hasSum_deriv_taylor_on_ball hf (ball_subset_ball hR.le hu)).mul_left u).congr_fun
          fun n ↦ by dsimp [a]; rw [pow_succ]; ring
      exact hs.tsum_eq.symm
    have hcd'_sum : Summable fun n : ℕ ↦ c' n * star (d' n) / (n + 1 : ℂ) := by
      refine Summable.of_norm_bounded (hd'_sum.mul_left (∑' m, ‖c' m‖)) fun n ↦ ?_
      rw [norm_div, norm_mul, norm_star, show ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 by
        exact_mod_cast Complex.norm_natCast (n + 1)]
      exact (div_le_self (by positivity) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (hc'_sum.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
    rw [setIntegral_congr_fun isOpen_ball.measurableSet fun u hu ↦ by rw [h1 u hu, h2 u hu],
      integral_tsum_tsum_diskArea hc'_sum hd'_sum, hcd'_sum.tsum_eq_zero_add]
    simp only [c', d', zero_mul, zero_div, zero_add]
    exact tsum_congr fun n ↦ by push_cast; ring
  have hsum_div : ∀ k : ℕ, Summable fun n : ℕ ↦
      c n * star (((n : ℂ) + 1) * a (n + 1)) / ((n : ℂ) + (k : ℂ) + 1) := fun k ↦ by
    refine Summable.of_norm_bounded (hda_sum.mul_left (∑' m, ‖c m‖)) fun n ↦ ?_
    rw [norm_div, norm_mul, norm_star,
      show ‖(n : ℂ) + (k : ℂ) + 1‖ = (n : ℝ) + (k : ℝ) + 1 by
        exact_mod_cast Complex.norm_natCast (n + k + 1)]
    exact (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
      (mul_le_mul_of_nonneg_right (hc_sum.le_tsum n fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  have hS1_sum := hsum_div 0; simp only [Nat.cast_zero, add_zero] at hS1_sum
  have hS2_sum := hsum_div 1; simp only [Nat.cast_one, add_assoc, one_add_one_eq_two] at hS2_sum
  rw [hlhs, hsplit, hI1, hI2, ← hS1_sum.tsum_sub hS2_sum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  simp only [c, star_mul', Complex.star_def, map_add, map_natCast, map_one]
  field_simp [hn1, hn2]; ring

private lemma radialSliceELpNorm_backwardShift_le_finite {p' : ℝ≥0∞} (hp' : 1 ≤ p')
    (hp'_top : p' ≠ ⊤) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrep : ∀ θ : AddCircle (1 : ℝ),
      backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ) =
        ∫ t in (0 : ℝ)..1, deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ))
    (hmem_Icc : ∀ p : ℝ × AddCircle (1 : ℝ), p.1 ∈ Icc (0 : ℝ) 1 →
      ((p.1 * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar p.2 ∈ ball (0 : ℂ) 1)
    (hF_cont : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      deriv g (((p.1 * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar p.2))
      (Icc (0 : ℝ) 1 ×ˢ univ)) :
    radialSliceELpNorm p' (backwardShift g) ρ ≤ radialSliceELpNorm p' (deriv g) ρ := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hd_cont : ContinuousOn (deriv g) (ball (0 : ℂ) 1) := (hg.deriv isOpen_ball).continuousOn
  have hsb_cont : ContinuousOn (backwardShift g) (ball (0 : ℂ) 1) :=
    (differentiableOn_backwardShift one_pos hg).continuousOn
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp').ne'
  have hq_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  have hq_ge : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono hp'_top hp'
  let q : ℝ := p'.toReal
  have hmeas_F : AEMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ‖deriv g (((p.1 * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar p.2)‖ₑ)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
    have hs : (volume.restrict (Ioc (0 : ℝ) 1)).prod μ =
        (volume.prod μ).restrict (Ioc (0 : ℝ) 1 ×ˢ univ) := by
      rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.restrict_univ]
    rw [hs]
    exact ((continuous_eNorm.comp_continuousOn hF_cont).mono
      (prod_mono Ioc_subset_Icc_self le_rfl)).aemeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hpt_θ : ∀ θ : AddCircle (1 : ℝ),
      ‖backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q ≤
        ∫⁻ t in Ioc (0 : ℝ) 1,
          ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q := fun θ ↦ by
    have hint_t : ContinuousOn (fun t : ℝ ↦
        deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)) (Icc 0 1) :=
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ θ⟩
    have hle1 : ‖backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ≤
        ∫⁻ t in Ioc (0 : ℝ) 1,
          ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ := by
      rw [hrep θ, ← ofReal_norm]
      have hnr : ‖∫ t in (0 : ℝ)..1,
            deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤
          ∫ t in Ioc (0 : ℝ) 1,
            ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ := by
        simpa only [intervalIntegral.integral_of_le zero_le_one] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun t ↦ deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ))
            zero_le_one
      have hint_on : IntegrableOn (fun t : ℝ ↦
          ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖) (Ioc 0 1) volume :=
        hint_t.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hlin := ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      calc ENNReal.ofReal ‖∫ t in (0 : ℝ)..1,
            deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖
          ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1,
              ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖) :=
            ENNReal.ofReal_le_ofReal hnr
        _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal
              ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ := hlin
        _ = ∫⁻ t in Ioc (0 : ℝ) 1,
              ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ :=
            setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ofReal_norm _
    have hpow1 := ENNReal.rpow_le_rpow hle1 hq_pos.le
    rcases eq_or_lt_of_le hq_ge with hq1 | hq1
    · simpa [q, ← hq1] using hpow1
    · have hconj : q.HolderConjugate (Real.conjExponent q) := .conjExponent hq1
      have hm_t : AEMeasurable (fun t : ℝ ↦
          ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ)
          (volume.restrict (Ioc 0 1)) :=
        ((continuous_eNorm.comp_continuousOn hint_t).mono Ioc_subset_Icc_self).aemeasurable
          measurableSet_Ioc
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1)) hconj
        hm_t aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
      have hones : (∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ^ Real.conjExponent q) ^
          (1 / Real.conjExponent q) = 1 := by simp [Real.volume_Ioc]
      simp only [mul_one, hones] at hhold
      have hhold_q := ENNReal.rpow_le_rpow hhold hq_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hhold_q
      exact hpow1.trans (by simpa only [Pi.mul_apply, mul_one] using hhold_q)
  have hsb_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)) :=
    hsb_cont.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hρ1
  rw [radialSliceELpNorm_def, eLpNorm_eq_eLpNorm' hp'0 hp'_top hsb_c.aestronglyMeasurable, eLpNorm']
  have hmono_t : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫⁻ θ, ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q ∂μ) ≤
        radialSliceELpNorm p' (deriv g) ρ ^ q := fun t ht ↦ by
    have hd_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)) :=
      hd_cont.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        fun θ ↦ hmem_Icc (t, θ) ⟨ht.1.le, ht.2⟩
    have heq_l : ∫⁻ θ, ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q ∂μ =
        radialSliceELpNorm p' (deriv g) (t * ρ) ^ q := by
      rw [radialSliceELpNorm_def, eLpNorm_eq_eLpNorm' hp'0 hp'_top hd_c.aestronglyMeasurable,
        eLpNorm', ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [heq_l]
    exact ENNReal.rpow_le_rpow (radialSliceELpNorm_mono p' (hg.deriv isOpen_ball)
      (mul_nonneg ht.1.le hρ0) (mul_le_of_le_one_left hρ0 ht.2) hρ1) hq_pos.le
  have hlint_le : (∫⁻ θ, ‖backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q ∂μ) ≤
      radialSliceELpNorm p' (deriv g) ρ ^ q :=
    calc ∫⁻ θ, ‖backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q ∂μ
        ≤ ∫⁻ θ, (∫⁻ t in Ioc (0 : ℝ) 1,
            ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q) ∂μ :=
          lintegral_mono hpt_θ
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ θ,
            ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ ^ q ∂μ :=
          (lintegral_lintegral_swap (hmeas_F.pow_const q)).symm
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, radialSliceELpNorm p' (deriv g) ρ ^ q :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hmono_t)
      _ = radialSliceELpNorm p' (deriv g) ρ ^ q := by simp [Real.volume_Ioc]
  refine (ENNReal.rpow_le_rpow hlint_le (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

private lemma radialSliceELpNorm_backwardShift_le {p' : ℝ≥0∞} (hp' : 1 ≤ p')
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    radialSliceELpNorm p' (backwardShift g) ρ ≤ radialSliceELpNorm p' (deriv g) ρ := by
  have hd_cont : ContinuousOn (deriv g) (ball (0 : ℂ) 1) := (hg.deriv isOpen_ball).continuousOn
  have hsb_cont : ContinuousOn (backwardShift g) (ball (0 : ℂ) 1) :=
    (differentiableOn_backwardShift one_pos hg).continuousOn
  have hrep : ∀ θ : AddCircle (1 : ℝ),
      backwardShift g ((ρ : ℂ) * PolydiscHardyCore.circleChar θ) =
        ∫ t in (0 : ℝ)..1, deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ) := by
    intro θ
    have hz : (ρ : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hρ1
    rw [backwardShift_eq_integral hg hz]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Complex.ofReal_mul, mul_assoc]
  have hmem_Icc : ∀ p : ℝ × AddCircle (1 : ℝ), p.1 ∈ Icc (0 : ℝ) 1 →
      ((p.1 * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar p.2 ∈ ball (0 : ℂ) 1 := fun p hp ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (mul_nonneg hp.1 hρ0),
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact (mul_le_of_le_one_left hρ0 hp.2).trans_lt hρ1
  have hF_cont : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
      deriv g (((p.1 * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar p.2))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hd_cont.comp ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)).mul
      (PolydiscHardyCore.continuous_circleChar.comp continuous_snd)).continuousOn
      fun p hp ↦ hmem_Icc p hp.1
  rcases eq_or_ne p' ⊤ with rfl | hp'_top
  · refine radialSliceELpNorm_top_le_of_forall hsb_cont hρ0 hρ1 fun θ ↦ ?_
    rw [hrep θ, ← ofReal_norm]
    have hfin : radialSliceELpNorm ⊤ (deriv g) ρ < ⊤ :=
      radialSliceELpNorm_lt_top ⊤ hd_cont hρ0 hρ1
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤
          (radialSliceELpNorm ⊤ (deriv g) ρ).toReal := fun t ht ↦ by
      have hmem : ((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) ρ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (mul_nonneg ht.1 hρ0),
          PolydiscHardyCore.norm_circleChar, mul_one]; exact mul_le_of_le_one_left hρ0 ht.2
      have he := enorm_le_radialSliceELpNorm_top_of_mem_closedBall (hg.deriv isOpen_ball) hρ0 hρ1
        hmem
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ofReal_norm] at he
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
    have hint_t : ContinuousOn (fun t : ℝ ↦
        deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, mem_univ θ⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
    calc ‖∫ t in (0 : ℝ)..1, deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖deriv g (((t * ρ : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (radialSliceELpNorm ⊤ (deriv g) ρ).toReal :=
          intervalIntegral.integral_mono_on zero_le_one hint_t.norm.intervalIntegrable
            intervalIntegrable_const hpt
      _ = (radialSliceELpNorm ⊤ (deriv g) ρ).toReal := by simp
  · exact radialSliceELpNorm_backwardShift_le_finite hp' hp'_top hg hρ0 hρ1 hrep hmem_Icc hF_cont

/-- **Minkowski radial bound** for `(1 / 2) * (backwardShift g + deriv g)`: for `1 ≤ p' ≤ ∞`,
`0 ≤ ρ < 1`, and `g` holomorphic on `Metric.ball (0 : ℂ) 1`,
`radialSliceELpNorm p' (fun z ↦ (1 / 2 : ℂ) * (backwardShift g z + deriv g z)) ρ ≤`
`radialSliceELpNorm p' (deriv g) ρ`. -/
theorem radialSliceELpNorm_half_backwardShift_add_deriv_le {p' : ℝ≥0∞} (hp' : 1 ≤ p')
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    radialSliceELpNorm p' (fun z ↦ (1 / 2 : ℂ) * (backwardShift g z + deriv g z)) ρ ≤
      radialSliceELpNorm p' (deriv g) ρ := by
  rw [radialSliceELpNorm_const_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ₑ = 2⁻¹ := by
    rw [← ofReal_norm, show ‖(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hhalf]
  calc (2 : ℝ≥0∞)⁻¹ * radialSliceELpNorm p' (fun z ↦ backwardShift g z + deriv g z) ρ
      ≤ (2 : ℝ≥0∞)⁻¹ * (radialSliceELpNorm p' (backwardShift g) ρ +
          radialSliceELpNorm p' (deriv g) ρ) :=
        mul_le_mul_of_nonneg_left (radialSliceELpNorm_add_le hp' _ _ ρ) zero_le
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (radialSliceELpNorm p' (deriv g) ρ +
          radialSliceELpNorm p' (deriv g) ρ) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (radialSliceELpNorm_backwardShift_le hp' hg hρ0 hρ1) _) zero_le
    _ = radialSliceELpNorm p' (deriv g) ρ := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

private lemma lintegral_one_sub_mul_radialSlice_le
    {p p' q q' : ℝ≥0∞} [hq : q.HolderConjugate q']
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - ρ) * radialSliceELpNorm p (deriv f) ρ *
          radialSliceELpNorm p' (deriv g) ρ ≤
      analyticBesovESeminorm p q f * analyticBesovESeminorm p' q' g := by
  by_cases hq1 : q = 1
  · subst hq1
    have hq'_top : q' = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q' 1).mpr rfl
    subst hq'_top
    refine (setLIntegral_mono_ae' (g := fun ρ ↦
        radialSliceELpNorm p (deriv f) ρ * analyticBesovESeminorm p' ⊤ g)
      measurableSet_Ioo (Eventually.of_forall fun ρ hρ ↦ by
        rw [mul_comm (ENNReal.ofReal (1 - ρ)) _, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [analyticBesovESeminorm_top]
        exact le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
          ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p' (deriv g) s.val) ⟨ρ, hρ⟩)).trans ?_
    rw [lintegral_mul_const'' _ (aemeasurable_radialSliceELpNorm p (hf.deriv isOpen_ball))]
    gcongr; rw [analyticBesovESeminorm_of_ne_top p ENNReal.one_ne_top, ENNReal.toReal_one, sub_self,
      div_one, ENNReal.rpow_one]
    exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp)
  by_cases hq_top : q = ⊤
  · subst hq_top
    have hq'1 : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q').mp rfl
    subst hq'1
    refine (setLIntegral_mono_ae' (g := fun ρ ↦
        analyticBesovESeminorm p ⊤ f * radialSliceELpNorm p' (deriv g) ρ)
      measurableSet_Ioo (Eventually.of_forall fun ρ hρ ↦ by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [analyticBesovESeminorm_top]
        exact le_iSup (fun s : {s : ℝ // s ∈ Ioo (0 : ℝ) 1} ↦
          ENNReal.ofReal (1 - s.val) * radialSliceELpNorm p (deriv f) s.val) ⟨ρ, hρ⟩)).trans ?_
    rw [lintegral_const_mul'' _ (aemeasurable_radialSliceELpNorm p' (hg.deriv isOpen_ball))]
    gcongr; rw [analyticBesovESeminorm_of_ne_top p' ENNReal.one_ne_top, ENNReal.toReal_one,
      sub_self, div_one, ENNReal.rpow_one]
    exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp)
  have hq'_top : q' ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).mpr hq1
  have hqq'_real : q.toReal.HolderConjugate q'.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_top hq'_top
  have hq_pos : 0 < q.toReal := hqq'_real.left_pos
  have hq'_pos : 0 < q'.toReal := hqq'_real.right_pos
  let F : ℝ → ℝ≥0∞ := fun ρ ↦
    ENNReal.ofReal ((1 - ρ) ^ ((q.toReal - 1) / q.toReal)) * radialSliceELpNorm p (deriv f) ρ
  let G : ℝ → ℝ≥0∞ := fun ρ ↦
    ENNReal.ofReal ((1 - ρ) ^ ((q'.toReal - 1) / q'.toReal)) * radialSliceELpNorm p' (deriv g) ρ
  have hF_meas : AEMeasurable F (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable).mul
      (aemeasurable_radialSliceELpNorm p (hf.deriv isOpen_ball))
  have hG_meas : AEMeasurable G (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal.aemeasurable).mul
      (aemeasurable_radialSliceELpNorm p' (hg.deriv isOpen_ball))
  have hsplit : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 - ρ) * radialSliceELpNorm p (deriv f) ρ *
          radialSliceELpNorm p' (deriv g) ρ = F ρ * G ρ := fun ρ hρ ↦ by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hexp : (q.toReal - 1) / q.toReal + (q'.toReal - 1) / q'.toReal = 1 := by
      have h1 := hqq'_real.inv_add_inv_eq_inv
      have hqne : q.toReal ≠ 0 := hq_pos.ne'; have hq'ne : q'.toReal ≠ 0 := hq'_pos.ne'
      field_simp at h1 ⊢; linarith
    have hof : ENNReal.ofReal (1 - ρ) = ENNReal.ofReal ((1 - ρ) ^ ((q.toReal - 1) / q.toReal)) *
        ENNReal.ofReal ((1 - ρ) ^ ((q'.toReal - 1) / q'.toReal)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ.le _), ← Real.rpow_add h1ρ, hexp,
        Real.rpow_one]
    dsimp [F, G]; rw [hof]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hsplit]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) 1))
    hqq'_real hF_meas hG_meas).trans_eq ?_
  have hF_eq : (∫⁻ ρ in Ioo (0 : ℝ) 1, F ρ ^ q.toReal) ^ (1 / q.toReal) =
      analyticBesovESeminorm p q f := by
    rw [analyticBesovESeminorm_of_ne_top p hq_top]; congr 1
    exact setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
      dsimp [F]; rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _) hq_pos.le,
        ← Real.rpow_mul (sub_nonneg.mpr hρ.2.le), div_mul_cancel₀ _ hq_pos.ne']
  have hG_eq : (∫⁻ ρ in Ioo (0 : ℝ) 1, G ρ ^ q'.toReal) ^ (1 / q'.toReal) =
      analyticBesovESeminorm p' q' g := by
    rw [analyticBesovESeminorm_of_ne_top p' hq'_top]; congr 1
    exact setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
      dsimp [G]; rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _) hq'_pos.le,
        ← Real.rpow_mul (sub_nonneg.mpr hρ.2.le), div_mul_cancel₀ _ hq'_pos.ne']
  rw [hF_eq, hG_eq]

private lemma norm_bergmanPairing_backwardShift_deriv_le_radial {R : ℝ} (hR : 1 < R)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    let Dg : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) * (backwardShift g u + deriv g u)
    let θ_int : ℝ → ℝ := fun ρ ↦ ∫ θ : AddCircle (1 : ℝ),
      ‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
        ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂PolydiscHardyCore.unitCircleMeasure
    IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) * θ_int ρ) (Ioo (0 : ℝ) 1) volume ∧
      ‖bergmanPairing (backwardShift g) (deriv f)‖ ≤
        8 * ∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * θ_int ρ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let Dg : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) * (backwardShift g u + deriv g u)
  have hDg_cont : ContinuousOn Dg (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul ((differentiableOn_backwardShift hR0 hg).continuousOn.add
      (hg.deriv isOpen_ball).continuousOn)).mono (closedBall_subset_ball hR)
  have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) 1) :=
    (hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)
  have hG_int : Integrable (fun u : ℂ ↦ ‖Dg u * star (deriv f u)‖ * (1 - ‖u‖ ^ 2))
      diskAreaMeasure :=
    integrable_diskAreaMeasure_iff.mpr (((((hDg_cont.mul hdf_cont.star).norm.mul
      (continuousOn_const.sub (continuous_norm.pow 2).continuousOn)).integrableOn_compact
        (isCompact_closedBall 0 1))).mono_set ball_subset_closedBall)
  let θ_int : ℝ → ℝ := fun ρ ↦ ∫ θ : AddCircle (1 : ℝ),
    ‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
      ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂PolydiscHardyCore.unitCircleMeasure
  have hθ_int_nn : ∀ ρ : ℝ, 0 ≤ θ_int ρ := fun _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcircle_avg : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun u : ℂ ↦ ‖Dg u * star (deriv f u)‖ * (1 - ‖u‖ ^ 2)) 0 ρ =
        (1 - ρ ^ 2) * θ_int ρ := fun ρ hρ ↦ by
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1),
      ← PolydiscHardyCore.unitCircleMeasure_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have hc : (ρ : ℂ) * (AddCircle.toCircle θ : ℂ) + 0 =
        (ρ : ℂ) * PolydiscHardyCore.circleChar θ := by
      rw [add_zero, PolydiscHardyCore.circleChar_def, AddCircle.fourier_apply, one_zsmul]
    dsimp only; rw [hc]
    simp only [norm_mul, norm_star, Complex.norm_of_nonneg hρ.1.le,
      PolydiscHardyCore.norm_circleChar, mul_one]; ring
  have hmem : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ θ : AddCircle (1 : ℝ),
      (ρ : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) 1 := fun ρ hρ θ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1.le,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hρ.2.le
  have hθ_slice_cont : ∀ ρ ∈ Ioo (0 : ℝ) 1, Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
        ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖) := fun ρ hρ ↦
    (hDg_cont.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      (hmem ρ hρ)).norm.mul ((hdf_cont.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) (hmem ρ hρ)).norm)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hDg_cont
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hdf_cont
  have hθ_bd : ∀ ρ ∈ Ioo (0 : ℝ) 1, θ_int ρ ≤ max M₁ 0 * max M₂ 0 := fun ρ hρ ↦
    (integral_mono ((hθ_slice_cont ρ hρ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun θ ↦
      mul_le_mul ((hM₁ _ (hmem ρ hρ θ)).trans (le_max_left M₁ 0))
        ((hM₂ _ (hmem ρ hρ θ)).trans (le_max_left M₂ 0)) (norm_nonneg _)
        (le_max_right M₁ 0)).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hint_rad : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) * θ_int ρ) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_radial_circleAverage hG_int).congr_fun
      (fun ρ hρ ↦ by dsimp only; rw [hcircle_avg ρ hρ]; ring) measurableSet_Ioo
  have hint_on : IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) * θ_int ρ) (Ioo (0 : ℝ) 1) volume := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := max M₁ 0 * max M₂ 0)).mono' ?_ ?_
    · have hcongr : (fun ρ : ℝ ↦ (1 - ρ) * θ_int ρ) =ᵐ[volume.restrict (Ioo 0 1)]
          fun ρ ↦ (2 * ρ * (1 + ρ))⁻¹ * (2 * ρ * (1 - ρ ^ 2) * θ_int ρ) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_
        dsimp only; rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
        field_simp [hρ.1.ne', (by linarith [hρ.1] : 1 + ρ ≠ 0)]
      exact ((((measurable_const.mul measurable_id).mul
        (measurable_const.add measurable_id)).inv.aestronglyMeasurable).mul
        hint_rad.aestronglyMeasurable).congr hcongr.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2.le) (hθ_int_nn ρ))]
      nlinarith [hρ.1, hρ.2, hθ_int_nn ρ, hθ_bd ρ hρ]
  refine ⟨hint_on, ?_⟩
  rw [bergmanPairing_backwardShift_deriv_eq_weighted hR hf hg, norm_mul, Complex.norm_two]
  have hnorm_le : ‖∫ u in ball (0 : ℂ) 1,
        Dg u * star (deriv f u) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) ∂diskAreaMeasure‖ ≤
      ∫ u, ‖Dg u * star (deriv f u)‖ * (1 - ‖u‖ ^ 2) ∂diskAreaMeasure := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure]
    exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun u hu ↦ by
      dsimp only
      rw [norm_mul, Complex.norm_of_nonneg (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u])])
  refine (mul_le_mul_of_nonneg_left hnorm_le zero_le_two).trans ?_
  rw [integral_diskAreaMeasure_eq_integral_circleAverage_real hG_int,
    setIntegral_congr_fun measurableSet_Ioo (g := fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) * θ_int ρ)
      fun ρ hρ ↦ by rw [hcircle_avg ρ hρ]; ring]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_rad (hint_on.const_mul 4)
    measurableSet_Ioo fun ρ hρ ↦ by
      rw [show 2 * ρ * (1 - ρ ^ 2) * θ_int ρ = (2 * ρ * (1 + ρ)) * ((1 - ρ) * θ_int ρ) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hρ.1, hρ.2])
        (mul_nonneg (sub_nonneg.mpr hρ.2.le) (hθ_int_nn ρ))) zero_le_two).trans_eq ?_
  rw [integral_const_mul]; ring

/-- **Besov duality lemma (`lem:duality`)**: for all conjugate pairs `(p, p')` and `(q, q')` in
`[1, ∞]` and all `f, g` holomorphic on `Metric.ball (0 : ℂ) R` (`1 < R`),
`‖cauchyPairing f g‖ ≤ ‖f 0‖ * ‖g 0‖ + 8 * (analyticBesovESeminorm p q f).toReal *`
`(analyticBesovESeminorm p' q' g).toReal`. -/
theorem norm_cauchyPairing_le_besov {p p' q q' : ℝ≥0∞}
    [hp : p.HolderConjugate p'] [hq : q.HolderConjugate q']
    {R : ℝ} (hR : 1 < R) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    ‖cauchyPairing f g‖ ≤ ‖f 0‖ * ‖g 0‖ +
        8 * (analyticBesovESeminorm p q f).toReal * (analyticBesovESeminorm p' q' g).toReal := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hf1 : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.mono (ball_subset_ball hR.le)
  have hg1 : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hg.mono (ball_subset_ball hR.le)
  let Dg : ℂ → ℂ := fun u ↦ (1 / 2 : ℂ) * (backwardShift g u + deriv g u)
  have hDg_cont : ContinuousOn Dg (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul ((differentiableOn_backwardShift hR0 hg).continuousOn.add
      (hg.deriv isOpen_ball).continuousOn)).mono (closedBall_subset_ball hR)
  have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) 1) :=
    (hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)
  let θ_int : ℝ → ℝ := fun ρ ↦ ∫ θ : AddCircle (1 : ℝ),
    ‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
      ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ∂PolydiscHardyCore.unitCircleMeasure
  have hθ_int_nn : ∀ ρ : ℝ, 0 ≤ θ_int ρ := fun _ ↦
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hint_on, hI_le⟩ := norm_bergmanPairing_backwardShift_deriv_le_radial hR hf hg
  have hofReal_le : ENNReal.ofReal (∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * θ_int ρ) ≤
      analyticBesovESeminorm p q f * analyticBesovESeminorm p' q' g := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem measurableSet_Ioo
      fun ρ hρ ↦ mul_nonneg (sub_nonneg.mpr hρ.2.le) (hθ_int_nn ρ))]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun ρ hρ ↦ ?_)).trans
      (lintegral_one_sub_mul_radialSlice_le hf1 hg1)
    have hmem : ∀ θ : AddCircle (1 : ℝ),
        (ρ : ℂ) * PolydiscHardyCore.circleChar θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hρ.2.le
    have hslice_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
          ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖) :=
      (hDg_cont.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        hmem).norm.mul ((hdf_cont.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem).norm)
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr hρ.2.le),
      ofReal_integral_eq_lintegral_ofReal
        (hslice_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hcirc : ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal
          (‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
            ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖)
          ∂PolydiscHardyCore.unitCircleMeasure ≤
        radialSliceELpNorm p (deriv f) ρ * radialSliceELpNorm p' (deriv g) ρ := by
      let U : AddCircle (1 : ℝ) → ℝ≥0∞ :=
        fun θ ↦ ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ
      let V : AddCircle (1 : ℝ) → ℝ≥0∞ :=
        fun θ ↦ ‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ₑ
      have heq_l : ∫⁻ θ : AddCircle (1 : ℝ), ENNReal.ofReal
            (‖Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ *
              ‖deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖)
            ∂PolydiscHardyCore.unitCircleMeasure =
          ∫⁻ θ : AddCircle (1 : ℝ), U θ * V θ ∂PolydiscHardyCore.unitCircleMeasure :=
        lintegral_congr fun θ ↦ by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]
      have hhold : ∫⁻ θ, U θ * V θ ∂PolydiscHardyCore.unitCircleMeasure ≤
          radialSliceELpNorm p (deriv f) ρ * radialSliceELpNorm p' Dg ρ := by
        calc ∫⁻ θ, U θ * V θ ∂PolydiscHardyCore.unitCircleMeasure
            ≤ eLpNorm (U * V) 1 PolydiscHardyCore.unitCircleMeasure := by
              simpa only [Pi.mul_apply, eNorm_eq_self] using
                lintegral_eNorm_le_eLpNorm_one (f := U * V)
                  (μ := PolydiscHardyCore.unitCircleMeasure)
          _ ≤ eLpNorm U p PolydiscHardyCore.unitCircleMeasure *
                eLpNorm V p' PolydiscHardyCore.unitCircleMeasure :=
              eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
          _ = radialSliceELpNorm p (deriv f) ρ * radialSliceELpNorm p' Dg ρ := by
              dsimp only [U, V]; rw [radialSliceELpNorm_def, radialSliceELpNorm_def,
                eLpNorm_eNorm (fun θ ↦ deriv f ((ρ : ℂ) * PolydiscHardyCore.circleChar θ))
                  (hdf_cont.comp_continuous (continuous_const.mul
                    PolydiscHardyCore.continuous_circleChar) hmem).aestronglyMeasurable,
                eLpNorm_eNorm (fun θ ↦ Dg ((ρ : ℂ) * PolydiscHardyCore.circleChar θ))
                  (hDg_cont.comp_continuous (continuous_const.mul
                    PolydiscHardyCore.continuous_circleChar) hmem).aestronglyMeasurable]
      exact (heq_l ▸ hhold).trans (mul_le_mul_of_nonneg_left
        (radialSliceELpNorm_half_backwardShift_add_deriv_le hp.symm.one_le hg1 hρ.1.le hρ.2)
        zero_le)
    rw [mul_assoc]; gcongr
  have hf_lt : analyticBesovESeminorm p q f < ⊤ := (satisfiesAnalyticBesovBound_def p q f).mp
    (satisfiesAnalyticBesovBound_of_differentiableOn_ball p (zero_lt_one.trans_le hq.one_le) hR hf)
  have hg_lt : analyticBesovESeminorm p' q' g < ⊤ := (satisfiesAnalyticBesovBound_def p' q' g).mp
    (satisfiesAnalyticBesovBound_of_differentiableOn_ball p'
      (zero_lt_one.trans_le hq.symm.one_le) hR hg)
  have hreal_le : (∫ ρ in Ioo (0 : ℝ) 1, (1 - ρ) * θ_int ρ) ≤
      (analyticBesovESeminorm p q f).toReal * (analyticBesovESeminorm p' q' g).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf_lt.ne hg_lt.ne) hofReal_le
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (sub_nonneg.mpr hρ.2.le) (hθ_int_nn ρ)), ENNReal.toReal_mul] at h1
  calc ‖cauchyPairing f g‖
      = ‖bergmanPairing (deriv f) (backwardShift g) + f 0 * star (g 0)‖ :=
        congrArg norm (cauchyPairing_eq_bergmanPairing_deriv_backwardShift hR hf hg)
    _ ≤ ‖bergmanPairing (deriv f) (backwardShift g)‖ + ‖f 0 * star (g 0)‖ := norm_add_le _ _
    _ = ‖f 0‖ * ‖g 0‖ + ‖bergmanPairing (backwardShift g) (deriv f)‖ := by
        rw [← bergmanPairing_conj_symm (backwardShift g) (deriv f), norm_star, norm_mul, norm_star,
          add_comm]
    _ ≤ ‖f 0‖ * ‖g 0‖ +
          8 * (analyticBesovESeminorm p q f).toReal * (analyticBesovESeminorm p' q' g).toReal := by
        linarith [hI_le, hreal_le]

end DualityProofs

/-! ### Section 4: Forelli–Rudin Circle Bounds -/

section ForelliRudin

/-- Exact $p = 2$ Forelli–Rudin circle integral identity:
`∫ θ in 0..2π, (‖1 - r * exp (I * θ)‖ ^ 2)⁻¹ = 2 * π / (1 - r ^ 2)` for `0 ≤ r < 1`. -/
theorem integral_inv_norm_one_sub_mul_exp_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2)⁻¹ = 2 * Real.pi / (1 - r ^ 2) := by
  have hmean := radialMean_one_inv_one_sub_sq hr0 hr1
  rw [DiskHardySpace.radialMean_eq_intervalIntegral] at hmean
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2)⁻¹‖ ^ (1 : ℝ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2)⁻¹
    from intervalIntegral.integral_congr fun _ _ ↦ by
      rw [Real.rpow_one, norm_inv, norm_pow]] at hmean
  have hmul := congrArg (fun x ↦ (2 * Real.pi) * x) hmean
  change (2 * Real.pi) * ((2 * Real.pi)⁻¹ * _) = (2 * Real.pi) * _ at hmul
  rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, ← div_eq_mul_inv] at hmul

private lemma forelliRudin_ptwise_pi {p r : ℝ} (hp : 0 ≤ p) (hr1 : r < 1) (hr_half : 1 / 2 < r)
    (hpos : ∀ θ : ℝ, 0 < ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖)
    {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) ≤
      (2 : ℝ) ^ (p / 2) * (1 - r + |θ| / Real.pi) ^ (-p) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hjordan : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have h1 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by have := abs_le.mpr hθ; linarith)
    rw [show (2 / Real.pi) * (|θ| / 2) = |θ| / Real.pi by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg h0] at h1 ⊢; rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (θ / 2))]
  have hnorm_sq : ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hlb : (1 / 2 : ℝ) * (1 - r + |θ| / Real.pi) ^ 2 ≤
      ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    rw [hnorm_sq]
    have hsin2 : (|θ| / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2))]; exact pow_le_pow_left₀ (by positivity) hjordan 2
    nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (|θ| / Real.pi),
      sq_nonneg ((1 - r) - |θ| / Real.pi)]
  have h12 : (0 : ℝ) < 1 - r + |θ| / Real.pi := by positivity
  calc ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)
      = (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) ^ (-(p / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos θ).le]; congr 1; push_cast; ring
    _ ≤ ((1 / 2 : ℝ) * (1 - r + |θ| / Real.pi) ^ 2) ^ (-(p / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlb (by linarith)
    _ = (2 : ℝ) ^ (p / 2) * (1 - r + |θ| / Real.pi) ^ (-p) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
          show (1 / 2 : ℝ) ^ (-(p / 2)) = (2 : ℝ) ^ (p / 2) by
            rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv],
          ← Real.rpow_natCast, ← Real.rpow_mul h12.le]; congr 2; push_cast; ring

/-- **Forelli–Rudin circle bound**: for every `1 < p`, there exists `C > 0`
such that `∫ θ in 0..2π, ‖1 - r * exp (I * θ)‖ ^ (-p) ≤ C * (1 - r) ^ (1 - p)` for all
`r ∈ [0, 1)`. -/
theorem forelliRudin_circle_integral_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) ≤
        C * (1 - r) ^ (1 - p) := by
  let C₁ : ℝ := 2 * Real.pi * (2 : ℝ) ^ p
  let C₂ : ℝ := (2 : ℝ) ^ (p / 2) * (2 * Real.pi / (p - 1))
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun r ⟨hr0, hr1⟩ ↦ ?_⟩
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hpos_norm : ∀ θ : ℝ, 0 < ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := fun θ ↦
    lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
      have heq := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0.symm))
      rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0,
        show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at heq; linarith
  have hcont_int : Continuous (fun θ : ℝ ↦
      ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)) :=
    Continuous.rpow_const (Continuous.norm (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))))
      fun θ ↦ Or.inl (hpos_norm θ).ne'
  by_cases hr_half : r ≤ 1 / 2
  · have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) ≤ (2 : ℝ) ^ p := fun θ _ ↦ by
      have hge : (1 / 2 : ℝ) ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]; linarith
      exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith)).trans_eq (by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv])
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) ≤ C₁ := by
      simpa [C₁, smul_eq_mul] using intervalIntegral.integral_mono_on (μ := volume)
        Real.two_pi_pos.le (hcont_int.intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const hpt
    have hpow_ge : 1 ≤ (1 - r) ^ (1 - p) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1r_pos (by linarith) (by linarith)
    exact ((hint.trans (le_mul_of_one_le_right (by positivity) hpow_ge)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1r_pos.le _)))
  · push Not at hr_half
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) =
        ∫ θ in (-Real.pi)..Real.pi,
          ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) := by
      have hper : Function.Periodic (fun θ : ℝ ↦
          ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)) (2 * Real.pi) := fun θ ↦ by
        dsimp only
        rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * θ + 2 * Real.pi * Complex.I
          by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
    have hcont_rhs : Continuous (fun θ : ℝ ↦ (1 - r + |θ| / Real.pi) ^ (-p)) :=
      Continuous.rpow_const (continuous_const.add (continuous_abs.div_const _))
        fun θ ↦ Or.inl (by positivity : 0 < 1 - r + |θ| / Real.pi).ne'
    have hsym_int : ∫ θ in (-Real.pi)..Real.pi, (1 - r + |θ| / Real.pi) ^ (-p) =
        2 * ∫ θ in (0 : ℝ)..Real.pi, (1 - r + θ / Real.pi) ^ (-p) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun θ : ℝ ↦ (1 - r + |θ| / Real.pi) ^ (-p)) (a := 0) (b := Real.pi)
      have hright : ∫ θ in (0 : ℝ)..Real.pi, (1 - r + |θ| / Real.pi) ^ (-p) =
          ∫ θ in (0 : ℝ)..Real.pi, (1 - r + θ / Real.pi) ^ (-p) :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le Real.pi_pos.le] at hθ; rw [abs_of_nonneg hθ.1]
      simp only [neg_zero, abs_neg] at hcomp
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_rhs.intervalIntegrable (-Real.pi) 0) (hcont_rhs.intervalIntegrable 0 Real.pi),
        ← hcomp, hright, two_mul]
    have hftc_pi : ∫ θ in (0 : ℝ)..Real.pi, (1 - r + θ / Real.pi) ^ (-p) ≤
        (Real.pi / (p - 1)) * (1 - r) ^ (1 - p) := by
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x : ℝ ↦ (Real.pi / (1 - p)) * (1 - r + x / Real.pi) ^ (1 - p))
            ((1 - r + θ / Real.pi) ^ (-p)) θ := fun θ hθ ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        have hpos_x : 0 < 1 - r + θ / Real.pi := by linarith [div_nonneg hθ.1 Real.pi_pos.le]
        refine ((((hasDerivAt_id θ).div_const Real.pi).const_add (1 - r) |>.rpow_const
          (Or.inl hpos_x.ne')).const_mul (Real.pi / (1 - p))).congr_deriv ?_
        simp only [id_eq]; rw [show 1 - p - 1 = -p by ring]
        field_simp [Real.pi_ne_zero, (by linarith : 1 - p ≠ 0)]
      have hint_r : ContinuousOn (fun θ : ℝ ↦ (1 - r + θ / Real.pi) ^ (-p)) (uIcc 0 Real.pi) :=
        (continuousOn_const.add (continuousOn_id.div_const _)).rpow_const fun θ hθ ↦ by
          rw [uIcc_of_le Real.pi_pos.le] at hθ
          exact Or.inl (by linarith [div_nonneg hθ.1 Real.pi_pos.le] : 0 < 1 - r + θ / Real.pi).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r.intervalIntegrable]
      simp only [zero_div, add_zero, div_self Real.pi_ne_zero]
      rw [show (Real.pi / (1 - p)) * (1 - r + 1) ^ (1 - p) - (Real.pi / (1 - p)) * (1 - r) ^ (1 - p)
          = (Real.pi / (p - 1)) * (1 - r) ^ (1 - p) - (Real.pi / (p - 1)) * (1 - r + 1) ^ (1 - p)
        by field_simp [(by linarith : 1 - p ≠ 0), (by linarith : p - 1 ≠ 0)]; ring]
      linarith [mul_nonneg (div_nonneg Real.pi_pos.le (by linarith : 0 ≤ p - 1))
        (Real.rpow_nonneg (by linarith : 0 ≤ 1 - r + 1) (1 - p))]
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p)
        = ∫ θ in (-Real.pi)..Real.pi, ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) :=
          hshift
      _ ≤ ∫ θ in (-Real.pi)..Real.pi, (2 : ℝ) ^ (p / 2) * (1 - r + |θ| / Real.pi) ^ (-p) :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            (hcont_int.intervalIntegrable (-Real.pi) Real.pi)
            ((continuous_const.mul hcont_rhs).intervalIntegrable (-Real.pi) Real.pi)
            (fun _ hθ ↦ forelliRudin_ptwise_pi (by linarith) hr1 hr_half hpos_norm hθ)
      _ ≤ C₂ * (1 - r) ^ (1 - p) := by
          rw [intervalIntegral.integral_const_mul, hsym_int]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hftc_pi zero_le_two)
            (by positivity)).trans_eq (by dsimp [C₂]; ring)
      _ ≤ max C₁ C₂ * (1 - r) ^ (1 - p) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1r_pos.le _)

end ForelliRudin
end Complex
