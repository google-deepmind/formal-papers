/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Gaussian.AbstractWiener
public import PaperLib.Probability.Gaussian.ZeroPath
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.Integration

/-!
# The Classical Cameron–Martin Space on `[0, 1]`

This module constructs the classical Cameron–Martin Hilbert space
`ProbabilityTheory.CameronMartinSpace` (`H¹₀([0, 1])`) together with its continuous injective
embedding `ProbabilityTheory.cameronMartinEmb` into `ProbabilityTheory.ZeroPathUnitInterval`,
establishes piecewise-linear approximation and density, computes the dual characteristic function of
`ProbabilityTheory.stdWienerZeroMeasure`, and proves that
`(CameronMartinSpace, ZeroPathUnitInterval, stdWienerZeroMeasure)` is an Abstract Wiener Space.

## Main declarations

* `ProbabilityTheory.CameronMartinSpace`, `ProbabilityTheory.cameronMartinDerivEquiv`: the
  Hilbert space `H¹₀([0, 1])` isometrically isomorphic to `L²([0, 1], ℝ)` via weak derivatives.
* `ProbabilityTheory.cameronMartinEmb`, `ProbabilityTheory.cameronMartinEmb_injective`,
  `ProbabilityTheory.denseRange_cameronMartinEmb`: canonical continuous injective dense embedding
  `H¹₀([0, 1]) →L[ℝ] C₀([0, 1], ℝ)`.
* `ProbabilityTheory.cameronMartinHat`,
  `ProbabilityTheory.zeroPathPiecewiseLinear`: Schauder hat basis and uniform piecewise-linear
  path interpolation.
* `ProbabilityTheory.charFunDual_stdWienerZeroMeasure`,
  `ProbabilityTheory.isAbstractWienerSpace_stdWienerZeroMeasure`,
  `ProbabilityTheory.rieszDual_cameronMartinEmb_evalCLM_one`,
  `ProbabilityTheory.stdWienerZeroMeasure_paleyWienerIso_witness`: Abstract Wiener Space theorem for
  classical Wiener measure on `C₀([0, 1], ℝ)` and concrete Paley–Wiener / Cameron–Martin witness.

## References

* Rémi Lassalle, *Contraction criteria for Brownian filtrations samplings*, arXiv:2103.12093
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Real Complex
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal RealInnerProductSpace Topology
open scoped unitInterval

namespace ProbabilityTheory

/-! ### Classical Cameron–Martin Hilbert Space `H¹₀([0, 1])` -/

section CameronMartinSpace

/-- The classical Cameron–Martin Hilbert space `H¹₀([0, 1])`, represented by square-integrable
weak derivatives `deriv ∈ L²([0, 1], ℝ)`. -/
@[ext]
structure CameronMartinSpace where
  /-- The square-integrable weak derivative on `[0, 1]`. -/
  deriv : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))

namespace CameronMartinSpace

/-- The weak-derivative projection `CameronMartinSpace.deriv` is injective. -/
theorem deriv_injective : Function.Injective CameronMartinSpace.deriv :=
  fun _ _ h ↦ CameronMartinSpace.ext h

noncomputable instance : Zero CameronMartinSpace := ⟨⟨0⟩⟩

noncomputable instance : Add CameronMartinSpace := ⟨fun x y ↦ ⟨x.deriv + y.deriv⟩⟩

noncomputable instance : Neg CameronMartinSpace := ⟨fun x ↦ ⟨-x.deriv⟩⟩

noncomputable instance : Sub CameronMartinSpace := ⟨fun x y ↦ ⟨x.deriv - y.deriv⟩⟩

noncomputable instance : SMul ℕ CameronMartinSpace := ⟨fun n x ↦ ⟨n • x.deriv⟩⟩

noncomputable instance : SMul ℤ CameronMartinSpace := ⟨fun n x ↦ ⟨n • x.deriv⟩⟩

noncomputable instance : SMul ℝ CameronMartinSpace := ⟨fun c x ↦ ⟨c • x.deriv⟩⟩

/-- The derivative of `0` is `0`. -/
@[simp, grind =]
theorem zero_deriv : (0 : CameronMartinSpace).deriv = 0 := by rfl

/-- The derivative of a sum is the sum of derivatives. -/
@[simp, grind =]
theorem add_deriv (h₁ h₂ : CameronMartinSpace) : (h₁ + h₂).deriv = h₁.deriv + h₂.deriv := by rfl

/-- The derivative of a negation is the negation of the derivative. -/
@[simp, grind =]
theorem neg_deriv (h : CameronMartinSpace) : (-h).deriv = -h.deriv := by rfl

/-- The derivative of a difference is the difference of derivatives. -/
@[simp, grind =]
theorem sub_deriv (h₁ h₂ : CameronMartinSpace) : (h₁ - h₂).deriv = h₁.deriv - h₂.deriv := by rfl

/-- The derivative of a scalar multiple is the scalar multiple of the derivative. -/
@[simp, grind =]
theorem smul_deriv (c : ℝ) (h : CameronMartinSpace) : (c • h).deriv = c • h.deriv := by rfl

noncomputable instance : AddCommGroup CameronMartinSpace :=
  deriv_injective.addCommGroup deriv zero_deriv add_deriv neg_deriv sub_deriv
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

noncomputable instance : NormedAddCommGroup CameronMartinSpace :=
  NormedAddCommGroup.induced CameronMartinSpace
    (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (AddMonoidHom.mk' deriv add_deriv) deriv_injective

/-- The norm on `CameronMartinSpace` is the `L²([0, 1])` norm of the derivative. -/
theorem norm_def (h : CameronMartinSpace) : ‖h‖ = ‖h.deriv‖ := by rfl

noncomputable instance : Module ℝ CameronMartinSpace :=
  deriv_injective.module ℝ (AddMonoidHom.mk' deriv add_deriv) smul_deriv

noncomputable instance : NormedSpace ℝ CameronMartinSpace where
  norm_smul_le c h := by
    rw [norm_def, norm_def, smul_deriv]
    exact norm_smul_le c h.deriv

noncomputable instance : Inner ℝ CameronMartinSpace := ⟨fun x y ↦ ⟪x.deriv, y.deriv⟫⟩

/-- The inner product on `CameronMartinSpace` is the `L²([0, 1])` inner product of derivatives. -/
theorem inner_def (h₁ h₂ : CameronMartinSpace) : ⟪h₁, h₂⟫ = ⟪h₁.deriv, h₂.deriv⟫ := by rfl

noncomputable instance : InnerProductSpace ℝ CameronMartinSpace where
  norm_sq_eq_re_inner x := by
    rw [norm_def, inner_def]
    exact InnerProductSpace.norm_sq_eq_re_inner x.deriv
  conj_inner_symm x y := by
    rw [inner_def, inner_def]
    exact InnerProductSpace.conj_inner_symm x.deriv y.deriv
  add_left x y z := by
    rw [inner_def, inner_def, inner_def, add_deriv]
    exact InnerProductSpace.add_left x.deriv y.deriv z.deriv
  smul_left x y r := by
    rw [inner_def, inner_def, smul_deriv]
    exact InnerProductSpace.smul_left x.deriv y.deriv r

end CameronMartinSpace

/-- The canonical isometric isomorphism `CameronMartinSpace ≃ₗᵢ[ℝ] L²([0, 1], ℝ)` sending each
Cameron–Martin element to its weak derivative. -/
noncomputable def cameronMartinDerivEquiv :
    CameronMartinSpace ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  toFun := CameronMartinSpace.deriv
  invFun := CameronMartinSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := CameronMartinSpace.add_deriv
  map_smul' := CameronMartinSpace.smul_deriv
  norm_map' h := (CameronMartinSpace.norm_def h).symm

/-- Application formula for `cameronMartinDerivEquiv`. -/
@[simp, grind =]
theorem cameronMartinDerivEquiv_apply (h : CameronMartinSpace) :
    cameronMartinDerivEquiv h = h.deriv := by
  rfl

/-- Inverse application formula for `cameronMartinDerivEquiv`. -/
@[simp, grind =]
theorem cameronMartinDerivEquiv_symm_apply
    (g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    cameronMartinDerivEquiv.symm g = ⟨g⟩ := by
  rfl

instance instCompleteSpaceCameronMartinSpace : CompleteSpace CameronMartinSpace :=
  cameronMartinDerivEquiv.toIsometryEquiv.completeSpace_iff.2 inferInstance

instance instSecondCountableTopologyCameronMartinSpace :
    SecondCountableTopology CameronMartinSpace := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact cameronMartinDerivEquiv.toHomeomorph.isInducing.secondCountableTopology

/-- The inner product on `CameronMartinSpace` equals the integral of the product of weak
derivatives on `[0, 1]`. -/
theorem inner_cameronMartin (h₁ h₂ : CameronMartinSpace) :
    ⟪h₁, h₂⟫ = ∫ s in Set.Icc (0 : ℝ) 1, h₁.deriv s * h₂.deriv s := by
  rw [CameronMartinSpace.inner_def, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp [mul_comm]

/-- The squared norm on `CameronMartinSpace` equals the `L²` integral of the weak derivative
on `[0, 1]`. -/
theorem norm_sq_cameronMartin (h : CameronMartinSpace) :
    ‖h‖ ^ 2 = ∫ s in Set.Icc (0 : ℝ) 1, (h.deriv s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cameronMartin]
  simp_rw [sq]

/-! ### Canonical Embedding `CameronMartinSpace →L[ℝ] ZeroPathUnitInterval` -/

private noncomputable def unitIntervalIndLp (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)

private lemma unitIntervalIndLp_coeFn (a b : ℝ) :
    (unitIntervalIndLp a b : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (s := Set.Ioc a b) (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))

private lemma inner_unitIntervalIndLp {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⟪unitIntervalIndLp a b, g⟫ = ∫ s in Set.Ioc a b, g s := by
  rw [L2.inner_def]
  have h_ae :
      (fun s ↦ ⟪(unitIntervalIndLp a b : ℝ → ℝ) s, g s⟫) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        Set.indicator (Set.Ioc a b) (fun s ↦ g s) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (s := Set.Ioc a b) (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
      with s hs
    change ⟪(indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _)
      (1 : ℝ) : ℝ → ℝ) s, g s⟫ = (Set.Ioc a b).indicator (fun s ↦ g s) s
    rw [hs]
    by_cases hmem : s ∈ Set.Ioc a b
    · simp [hmem]
    · simp [hmem]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioc]
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨ha.trans hs.1.le, hs.2.trans hb⟩
  rw [Set.inter_eq_left.2 hsub]

private lemma norm_unitIntervalIndLp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖unitIntervalIndLp a b‖ = Real.sqrt (b - a) := by
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ ⟨ha.trans hs.1.le, hs.2.trans hb⟩
  have hsq : ‖unitIntervalIndLp a b‖ ^ 2 = b - a := by
    rw [← real_inner_self_eq_norm_sq, inner_unitIntervalIndLp ha hb]
    have h_ae : (unitIntervalIndLp a b : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
        fun _ ↦ (1 : ℝ) := by
      have h1 := indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
        (s := Set.Ioc a b) (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub h1
      filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with s hs hmem
      change (indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _)
        (1 : ℝ) : ℝ → ℝ) s = 1
      simp [hs, hmem]
    rw [integral_congr_ae h_ae]
    simp [sub_nonneg.2 hab]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma abs_setIntegral_Ioc_deriv_le (h : CameronMartinSpace) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ s in Set.Ioc a b, h.deriv s| ≤ Real.sqrt (b - a) * ‖h‖ := by
  rw [← inner_unitIntervalIndLp ha hb h.deriv, ← norm_unitIntervalIndLp ha hab hb,
    CameronMartinSpace.norm_def]
  exact abs_real_inner_le_norm (unitIntervalIndLp a b) h.deriv

private lemma integrableOn_deriv_Icc (h : CameronMartinSpace) :
    IntegrableOn (h.deriv : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) volume :=
  ((Lp.memLp h.deriv).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable (by norm_num)

private lemma setIntegral_Ioc_sub (h : CameronMartinSpace) {s t : unitInterval} (hst : s ≤ t) :
    (∫ u in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv u) - (∫ u in Set.Ioc (0 : ℝ) (s : ℝ), h.deriv u) =
      ∫ u in Set.Ioc (s : ℝ) (t : ℝ), h.deriv u := by
  have hint := integrableOn_deriv_Icc h
  have h1 : IntegrableOn (h.deriv : ℝ → ℝ) (Set.Ioc (0 : ℝ) (s : ℝ)) volume :=
    hint.mono_set fun u hu ↦ ⟨hu.1.le, hu.2.trans s.property.2⟩
  have h2 : IntegrableOn (h.deriv : ℝ → ℝ) (Set.Ioc (s : ℝ) (t : ℝ)) volume :=
    hint.mono_set fun u hu ↦ ⟨s.property.1.trans hu.1.le, hu.2.trans t.property.2⟩
  have hunion : Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ) (s : ℝ) ∪ Set.Ioc (s : ℝ) (t : ℝ) :=
    (Set.Ioc_union_Ioc_eq_Ioc s.property.1 (Subtype.coe_le_coe.2 hst)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (s : ℝ)) (Set.Ioc (s : ℝ) (t : ℝ)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc h1 h2, add_sub_cancel_left]

private lemma abs_setIntegral_Ioc_sub_le (h : CameronMartinSpace) (s t : unitInterval) :
    |(∫ u in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv u) - (∫ u in Set.Ioc (0 : ℝ) (s : ℝ), h.deriv u)| ≤
      Real.sqrt |(t : ℝ) - (s : ℝ)| * ‖h‖ := by
  rcases le_total s t with hst | hts
  · rw [setIntegral_Ioc_sub h hst, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))]
    exact abs_setIntegral_Ioc_deriv_le h s.property.1 (Subtype.coe_le_coe.2 hst) t.property.2
  · rw [abs_sub_comm, setIntegral_Ioc_sub h hts, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hts))]
    exact abs_setIntegral_Ioc_deriv_le h t.property.1 (Subtype.coe_le_coe.2 hts) s.property.2

private lemma continuous_setIntegral_Ioc_deriv (h : CameronMartinSpace) :
    Continuous (fun t : unitInterval ↦ ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv u) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨(ε / (‖h‖ + 1)) ^ 2, by positivity, fun t hts ↦ ?_⟩
  rw [Real.dist_eq]
  have hdist : |(t : ℝ) - (s : ℝ)| < (ε / (‖h‖ + 1)) ^ 2 := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hts
  calc
    |(∫ u in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv u) - (∫ u in Set.Ioc (0 : ℝ) (s : ℝ), h.deriv u)|
      ≤ Real.sqrt |(t : ℝ) - (s : ℝ)| * ‖h‖ := abs_setIntegral_Ioc_sub_le h s t
    _ ≤ Real.sqrt ((ε / (‖h‖ + 1)) ^ 2) * ‖h‖ := by
        gcongr
    _ = (ε / (‖h‖ + 1)) * ‖h‖ := by rw [Real.sqrt_sq (by positivity)]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg h]

/-- The canonical continuous linear embedding `CameronMartinSpace →L[ℝ] ZeroPathUnitInterval`
sending `h` to `t ↦ ∫ s in Set.Ioc 0 t, h.deriv s`. -/
noncomputable def cameronMartinEmb : CameronMartinSpace →L[ℝ] ZeroPathUnitInterval :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦
        ⟨⟨fun t ↦ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s, continuous_setIntegral_Ioc_deriv h⟩,
          by simp [mem_zeroPathSubmodule_iff]⟩
       map_add' := fun h₁ h₂ ↦ by
        ext t
        change (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (h₁ + h₂).deriv s) =
          (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h₁.deriv s) +
            (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h₂.deriv s)
        rw [← inner_unitIntervalIndLp le_rfl t.property.2,
          ← inner_unitIntervalIndLp le_rfl t.property.2,
          ← inner_unitIntervalIndLp le_rfl t.property.2,
          CameronMartinSpace.add_deriv, inner_add_right]
       map_smul' := fun c h ↦ by
        ext t
        change (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), (c • h).deriv s) =
          c * (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s)
        rw [← inner_unitIntervalIndLp le_rfl t.property.2,
          ← inner_unitIntervalIndLp le_rfl t.property.2,
          CameronMartinSpace.smul_deriv, inner_smul_right] } :
      CameronMartinSpace →ₗ[ℝ] ZeroPathUnitInterval)
    1
    (fun h ↦ by
      rw [one_mul, ZeroPath.norm_def]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
      change |∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s| ≤ ‖h‖
      calc
        |∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s|
          ≤ Real.sqrt ((t : ℝ) - 0) * ‖h‖ :=
              abs_setIntegral_Ioc_deriv_le h le_rfl t.property.1 t.property.2
        _ ≤ Real.sqrt 1 * ‖h‖ := by
            gcongr
            linarith [t.property.2]
        _ = ‖h‖ := by simp)

/-- Pointwise evaluation formula for `cameronMartinEmb`. -/
@[simp, grind =]
theorem cameronMartinEmb_apply (h : CameronMartinSpace) (t : unitInterval) :
    (cameronMartinEmb h : C(unitInterval, ℝ)) t = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s := by
  rfl

/-- Increment integral formula for `cameronMartinEmb`. -/
theorem cameronMartinEmb_sub_apply (h : CameronMartinSpace) {s t : unitInterval} (hst : s ≤ t) :
    (cameronMartinEmb h : C(unitInterval, ℝ)) t - (cameronMartinEmb h : C(unitInterval, ℝ)) s =
      ∫ u in Set.Ioc (s : ℝ) (t : ℝ), h.deriv u := by
  rw [cameronMartinEmb_apply, cameronMartinEmb_apply]
  exact setIntegral_Ioc_sub h hst

/-- `1/2`-Hölder continuity bound for Cameron–Martin paths via Cauchy–Schwarz. -/
theorem abs_cameronMartinEmb_sub_le (h : CameronMartinSpace) (s t : unitInterval) :
    |(cameronMartinEmb h : C(unitInterval, ℝ)) t - (cameronMartinEmb h : C(unitInterval, ℝ)) s| ≤
      Real.sqrt |(t : ℝ) - (s : ℝ)| * ‖h‖ := by
  rw [cameronMartinEmb_apply, cameronMartinEmb_apply]
  exact abs_setIntegral_Ioc_sub_le h s t

/-- Uniform norm bound `‖cameronMartinEmb h‖ ≤ ‖h‖`. -/
theorem norm_cameronMartinEmb_le (h : CameronMartinSpace) : ‖cameronMartinEmb h‖ ≤ ‖h‖ := by
  rw [ZeroPath.norm_def]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
  rw [Real.norm_eq_abs, cameronMartinEmb_apply]
  calc
    |∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s|
      ≤ Real.sqrt ((t : ℝ) - 0) * ‖h‖ :=
          abs_setIntegral_Ioc_deriv_le h le_rfl t.property.1 t.property.2
    _ ≤ Real.sqrt 1 * ‖h‖ := by gcongr; linarith [t.property.2]
    _ = ‖h‖ := by simp

private lemma restrict_Icc_eq_restrict_Ioc :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- The canonical embedding `cameronMartinEmb : CameronMartinSpace →L[ℝ] ZeroPathUnitInterval`
is injective. -/
theorem cameronMartinEmb_injective : Function.Injective cameronMartinEmb := by
  refine (injective_iff_map_eq_zero cameronMartinEmb).2 fun h hh ↦ ?_
  have hzero : ∀ t : unitInterval, ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), h.deriv s = 0 := fun t ↦ by
    simpa [cameronMartinEmb_apply] using
      congrArg (fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) t) hh
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hint : Integrable (h.deriv : ℝ → ℝ) μ₀ := integrableOn_deriv_Icc h
  have hIoc : ∀ a b : ℝ, a < b → ∫ s in Set.Ioc a b, h.deriv s ∂μ₀ = 0 := by
    intro a b hab
    let a' : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one a
    let b' : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one b
    have hab' : a' ≤ b' := Set.monotone_projIcc zero_le_one hab.le
    have hinter : Set.Ioc a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (a' : ℝ) (b' : ℝ) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, a', b', Set.coe_projIcc, max_lt_iff, le_max_iff,
        min_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨h3, Or.inr h1⟩, Or.inr ⟨h4, h2⟩⟩
      · rintro ⟨⟨h3, h1 | h1⟩, h2 | ⟨h4, h2⟩⟩
        · linarith
        · linarith
        · linarith
        · exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hmeas : μ₀.restrict (Set.Ioc a b) = volume.restrict (Set.Ioc (a' : ℝ) (b' : ℝ)) := by
      dsimp only [μ₀]
      rw [restrict_Icc_eq_restrict_Ioc, Measure.restrict_restrict measurableSet_Ioc, hinter]
    rw [hmeas, ← setIntegral_Ioc_sub h hab', hzero b', hzero a', sub_self]
  let gPos : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (h.deriv s) 0)
  let gNeg : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (-h.deriv s) 0)
  have hgPos_int : Integrable (fun s ↦ max (h.deriv s) 0) μ₀ := hint.pos_part
  have hgNeg_int : Integrable (fun s ↦ max (-h.deriv s) 0) μ₀ := hint.neg.pos_part
  have hgPos_fin : ∫⁻ s, gPos s ∂μ₀ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgPos_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top.ne
  have hμPos_fin : IsFiniteMeasure (μ₀.withDensity gPos) := isFiniteMeasure_withDensity hgPos_fin
  have hμ_eq : μ₀.withDensity gPos = μ₀.withDensity gNeg := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hgPos_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgNeg_int.integrableOn
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
    congr 1
    have hsplit : ∫ s in Set.Ioc a b, h.deriv s ∂μ₀ =
        (∫ s in Set.Ioc a b, max (h.deriv s) 0 ∂μ₀) -
          (∫ s in Set.Ioc a b, max (-h.deriv s) 0 ∂μ₀) := by
      rw [← integral_sub hgPos_int.integrableOn hgNeg_int.integrableOn]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      rcases le_total (h.deriv s) 0 with hs | hs
      · simp [max_eq_right hs, max_eq_left (neg_nonneg.2 hs)]
      · simp [max_eq_left hs, max_eq_right (neg_nonpos.2 hs)]
    linarith [hIoc a b hab]
  have hae_g : gPos =ᵐ[μ₀] gNeg :=
    (withDensity_eq_iff hgPos_int.aemeasurable.ennreal_ofReal
      hgNeg_int.aemeasurable.ennreal_ofReal hgPos_fin).1 hμ_eq
  ext1
  refine Lp.ext ?_
  filter_upwards [hae_g, Lp.coeFn_zero ℝ 2 μ₀] with s hs h0
  have hmax : max (h.deriv s) 0 = max (-h.deriv s) 0 :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).1 hs
  rw [CameronMartinSpace.zero_deriv, h0, Pi.zero_apply]
  rcases le_total (h.deriv s) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.2 hle)] at hmax; linarith
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.2 hge)] at hmax; linarith

/-- Characterization of the image of `cameronMartinEmb`: a pointed path lies in
`Set.range cameronMartinEmb` if and only if it is the indefinite integral of an `L²([0, 1])`
function. -/
theorem mem_range_cameronMartinEmb_iff (γ : ZeroPathUnitInterval) :
    γ ∈ Set.range cameronMartinEmb ↔
      ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        ∀ t : unitInterval, (γ : C(unitInterval, ℝ)) t = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g s := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.deriv, Lp.memLp h.deriv, fun t ↦ cameronMartinEmb_apply h t⟩
  · rintro ⟨g, hg, hγ⟩
    refine ⟨⟨hg.toLp g⟩, ?_⟩
    ext t
    rw [cameronMartinEmb_apply, hγ t]
    have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun s hs ↦ ⟨hs.1.le, hs.2.trans t.property.2⟩
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg.coeFn_toLp)

end CameronMartinSpace

/-! ### Piecewise-Linear Approximation, Density, and Abstract Wiener Space Structure -/

section PiecewiseLinearAndAWS

private noncomputable def gridPoint (n k : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n)

private lemma gridPoint_coe {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (gridPoint n k : ℝ) = (k : ℝ) / n := by
  have h1 : (k : ℝ) / n ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast hk
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, h1⟩)

private lemma gridPoint_zero (n : ℕ) : gridPoint n 0 = 0 := by
  ext
  simp [gridPoint]

private lemma gridPoint_mono (n : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    gridPoint n k₁ ≤ gridPoint n k₂ :=
  Set.monotone_projIcc zero_le_one (by gcongr)

private lemma gridPoint_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (gridPoint n (k + 1) : ℝ) - (gridPoint n k : ℝ) = 1 / n := by
  rw [gridPoint_coe hn hk, gridPoint_coe hn hk.le]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn']
  ring

/-- The piecewise-linear hat basis element in `CameronMartinSpace` supported on the `k`-th
uniform subinterval `(k / n, (k + 1) / n]` of `[0, 1]`, with weak derivative
`n · 1_{(k / n, (k + 1) / n]}`. -/
noncomputable def cameronMartinHat (n k : ℕ) : CameronMartinSpace :=
  ⟨(n : ℝ) • unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)⟩

/-- Explicit piecewise-linear evaluation formula for `cameronMartinEmb (cameronMartinHat n k)`. -/
theorem cameronMartinEmb_cameronMartinHat (n k : ℕ) (t : unitInterval) :
    (cameronMartinEmb (cameronMartinHat n k) : C(unitInterval, ℝ)) t =
      max 0 (min 1 ((n : ℝ) * (t : ℝ) - k)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cameronMartinHat 0 k = 0 := by
      ext1
      change ((0 : ℕ) : ℝ) • unitIntervalIndLp _ _ = 0
      simp
    rw [h0, map_zero]
    change (0 : ℝ) = max 0 (min 1 ((0 : ℕ) * (t : ℝ) - k))
    have hmin : min (1 : ℝ) ((0 : ℕ) * (t : ℝ) - k) ≤ 0 :=
      (min_le_right _ _).trans (by simp)
    rw [max_eq_left hmin]
  · set a : ℝ := (k : ℝ) / n
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hna : (n : ℝ) * a = (k : ℝ) := by dsimp only [a]; field_simp [hn_pos.ne']
    have hnb : (n : ℝ) * b = (k : ℝ) + 1 := by
      dsimp only [b]; push_cast; field_simp [hn_pos.ne']
    rw [cameronMartinEmb_apply, ← inner_unitIntervalIndLp le_rfl t.property.2]
    change ⟪unitIntervalIndLp 0 (t : ℝ), (n : ℝ) • unitIntervalIndLp a b⟫ = _
    rw [inner_smul_right, inner_unitIntervalIndLp le_rfl t.property.2]
    have hsub_t : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun s hs ↦ ⟨hs.1.le, hs.2.trans t.property.2⟩
    have h_ae :
        (unitIntervalIndLp a b : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))]
          (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) :=
      ae_restrict_of_ae_restrict_of_subset hsub_t
        (indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
          (s := Set.Ioc a b) (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)))
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc,
      max_eq_left (by positivity : (0 : ℝ) ≤ a), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc]
    by_cases hle : a ≤ min b (t : ℝ)
    · rw [ENNReal.toReal_ofReal (sub_nonneg.2 hle)]
      have hcalc : (n : ℝ) * (min b (t : ℝ) - a) = min 1 ((n : ℝ) * (t : ℝ) - k) := by
        rw [mul_sub, mul_min_of_nonneg _ _ hn_pos.le, hnb, hna, ← min_sub_sub_right]
        congr 1
        ring
      rw [hcalc, max_eq_right (hcalc ▸ mul_nonneg hn_pos.le (sub_nonneg.2 hle))]
    · push Not at hle
      rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero, mul_zero]
      have hab : a ≤ b := by dsimp only [a, b]; gcongr; exact Nat.le_succ k
      have hlt : (t : ℝ) < a := by
        rcases le_total b (t : ℝ) with hbt | htb
        · rw [min_eq_left hbt] at hle; linarith
        · rwa [min_eq_right htb] at hle
      have hnt : (n : ℝ) * (t : ℝ) - k ≤ 0 := by
        have := mul_lt_mul_of_pos_left hlt hn_pos
        linarith
      rw [max_eq_left ((min_le_right _ _).trans hnt)]

/-- Inner product of any `h : CameronMartinSpace` with `cameronMartinHat n k` equals `n` times
the integral of `h.deriv` over `(k / n, (k + 1) / n]`. -/
theorem inner_cameronMartinHat_eq (h : CameronMartinSpace) {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ⟪h, cameronMartinHat n k⟫ =
      (n : ℝ) * ∫ s in Set.Ioc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n), h.deriv s := by
  have hb : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast hk
  rw [CameronMartinSpace.inner_def]
  change ⟪h.deriv, (n : ℝ) • unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)⟫ = _
  rw [inner_smul_right, real_inner_comm, inner_unitIntervalIndLp (by positivity) hb]

/-- Self inner product of `cameronMartinHat n k` equals `n` for `k < n`. -/
theorem inner_cameronMartinHat_self {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ⟪cameronMartinHat n k, cameronMartinHat n k⟫ = (n : ℝ) := by
  have hab : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; exact Nat.le_succ k
  have hb : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast hk
  rw [real_inner_self_eq_norm_sq, CameronMartinSpace.norm_def]
  change ‖(n : ℝ) • unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)‖ ^ 2 = (n : ℝ)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
    norm_unitIntervalIndLp (by positivity) hab hb, mul_pow, Real.sq_sqrt (sub_nonneg.2 hab)]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn']
  ring

/-- The norm of `cameronMartinHat n k` equals `√n` for `k < n`. -/
theorem norm_cameronMartinHat {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ‖cameronMartinHat n k‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_cameronMartinHat_self hn hk]

/-- Distinct hat basis elements `cameronMartinHat n k₁` and `cameronMartinHat n k₂` are
orthogonal in `CameronMartinSpace`. -/
theorem inner_cameronMartinHat_of_ne {n k₁ k₂ : ℕ} (hn : 1 ≤ n) (h₂ : k₂ < n)
    (hne : k₁ ≠ k₂) :
    ⟪cameronMartinHat n k₁, cameronMartinHat n k₂⟫ = 0 := by
  rw [inner_cameronMartinHat_eq _ hn h₂]
  set a₁ : ℝ := (k₁ : ℝ) / n
  set b₁ : ℝ := ((k₁ + 1 : ℕ) : ℝ) / n
  set a₂ : ℝ := (k₂ : ℝ) / n
  set b₂ : ℝ := ((k₂ + 1 : ℕ) : ℝ) / n
  have hsub₂ : Set.Ioc a₂ b₂ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨(by positivity : (0 : ℝ) ≤ a₂).trans hs.1.le,
      hs.2.trans ((div_le_one (by positivity : (0 : ℝ) < n)).2 (by exact_mod_cast h₂))⟩
  have hdisj : Disjoint (Set.Ioc a₁ b₁) (Set.Ioc a₂ b₂) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.Ioc_disjoint_Ioc_of_le (by dsimp only [b₁, a₂]; gcongr; exact_mod_cast hlt)
    · exact (Set.Ioc_disjoint_Ioc_of_le (by dsimp only [b₂, a₁]; gcongr; exact_mod_cast hgt)).symm
  have h_ae :
      ((cameronMartinHat n k₁).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a₂ b₂)] fun _ ↦ 0 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub₂
      (Lp.coeFn_smul (n : ℝ) (unitIntervalIndLp a₁ b₁))
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub₂ (unitIntervalIndLp_coeFn a₁ b₁)
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hmem2
    rw [show (cameronMartinHat n k₁).deriv = (n : ℝ) • unitIntervalIndLp a₁ b₁ from rfl]
    rw [hs1, Pi.smul_apply, smul_eq_mul, hs2,
      Set.indicator_of_notMem (Set.disjoint_right.1 hdisj hmem2), mul_zero]
  rw [integral_congr_ae h_ae, integral_zero, mul_zero]

/-- Piecewise-linear interpolation operator on `ZeroPathUnitInterval` along the uniform
`n`-partition `{0, 1 / n, …, 1}`. -/
noncomputable def zeroPathPiecewiseLinear (n : ℕ) :
    ZeroPathUnitInterval →L[ℝ] ZeroPathUnitInterval :=
  ∑ k ∈ Finset.range n,
    (ZeroPath.evalCLM unitInterval 0 (gridPoint n (k + 1)) -
      ZeroPath.evalCLM unitInterval 0 (gridPoint n k)).smulRight
      (cameronMartinEmb (cameronMartinHat n k))

/-- Explicit finite-sum formula for `zeroPathPiecewiseLinear n ω`. -/
theorem zeroPathPiecewiseLinear_apply (n : ℕ) (ω : ZeroPathUnitInterval) :
    zeroPathPiecewiseLinear n ω =
      ∑ k ∈ Finset.range n,
        ((ω : C(unitInterval, ℝ)) (Set.projIcc (0 : ℝ) 1 zero_le_one (((k + 1 : ℕ) : ℝ) / n)) -
          (ω : C(unitInterval, ℝ)) (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n))) •
            cameronMartinEmb (cameronMartinHat n k) := by
  simp [zeroPathPiecewiseLinear, gridPoint]

/-- Every piecewise-linear interpolant lies in `Set.range cameronMartinEmb`. -/
theorem zeroPathPiecewiseLinear_mem_range (n : ℕ) (ω : ZeroPathUnitInterval) :
    zeroPathPiecewiseLinear n ω ∈ Set.range cameronMartinEmb := by
  refine ⟨∑ k ∈ Finset.range n,
      ((ω : C(unitInterval, ℝ)) (gridPoint n (k + 1)) -
        (ω : C(unitInterval, ℝ)) (gridPoint n k)) • cameronMartinHat n k, ?_⟩
  rw [map_sum]
  simp_rw [map_smul]
  rw [zeroPathPiecewiseLinear_apply]
  rfl

private lemma zeroPathPiecewiseLinear_eval_eq (n : ℕ) (hn : 1 ≤ n) (ω : ZeroPathUnitInterval)
    (t : unitInterval) :
    let m := min (Nat.floor ((n : ℝ) * (t : ℝ))) (n - 1)
    let α := (n : ℝ) * (t : ℝ) - (m : ℝ)
    m < n ∧ 0 ≤ α ∧ α ≤ 1 ∧
      (gridPoint n m : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (gridPoint n (m + 1) : ℝ) ∧
      (zeroPathPiecewiseLinear n ω : C(unitInterval, ℝ)) t =
        (1 - α) * (ω : C(unitInterval, ℝ)) (gridPoint n m) +
          α * (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) := by
  intro m α
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm_lt : m < n := by have : m ≤ n - 1 := min_le_right _ _; omega
  have hmt_le : (m : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    (Nat.cast_le.2 (min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.property.1))
  have ht_le_m1 : (n : ℝ) * (t : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    by_cases hlt : Nat.floor ((n : ℝ) * (t : ℝ)) ≤ n - 1
    · rw [show m = Nat.floor ((n : ℝ) * (t : ℝ)) from min_eq_left hlt]
      exact (Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))).le.trans (by push_cast; rfl)
    · push Not at hlt
      have hm1 : m + 1 = n := by have : m = n - 1 := min_eq_right hlt.le; omega
      rw [hm1]
      nlinarith [t.property.2]
  have hα0 : 0 ≤ α := sub_nonneg.2 hmt_le
  have hα1 : α ≤ 1 := by
    have : (n : ℝ) * (t : ℝ) ≤ (m : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using ht_le_m1
    linarith
  have hgm_le : (gridPoint n m : ℝ) ≤ (t : ℝ) := by
    rw [gridPoint_coe hn hm_lt.le, div_le_iff₀ hn_pos]; linarith
  have ht_le_gm1 : (t : ℝ) ≤ (gridPoint n (m + 1) : ℝ) := by
    rw [gridPoint_coe hn hm_lt, le_div_iff₀ hn_pos]; linarith
  refine ⟨hm_lt, hα0, hα1, hgm_le, ht_le_gm1, ?_⟩
  have heval : (zeroPathPiecewiseLinear n ω : C(unitInterval, ℝ)) t =
      ∑ k ∈ Finset.range n,
        ((ω : C(unitInterval, ℝ)) (gridPoint n (k + 1)) -
          (ω : C(unitInterval, ℝ)) (gridPoint n k)) *
          max 0 (min 1 ((n : ℝ) * (t : ℝ) - k)) := by
    rw [← ZeroPath.coeCLM_apply, zeroPathPiecewiseLinear_apply, map_sum, FunLike.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ZeroPath.coeCLM_apply,
      cameronMartinEmb_cameronMartinHat]
    rfl
  rw [heval]
  have hsplit : Finset.range n = Finset.range ((m + 1) + (n - (m + 1))) :=
    congrArg Finset.range (by omega)
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (n - (m + 1)),
      ((ω : C(unitInterval, ℝ)) (gridPoint n (m + 1 + j + 1)) -
        (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1 + j))) *
        max 0 (min 1 ((n : ℝ) * (t : ℝ) - ((m + 1 + j : ℕ) : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hle0 : (n : ℝ) * (t : ℝ) - ((m + 1 + j : ℕ) : ℝ) ≤ 0 := by
      have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
      linarith
    rw [max_eq_left ((min_le_right _ _).trans hle0), mul_zero]
  rw [htail, add_zero, Finset.sum_range_succ]
  have hhead : ∑ k ∈ Finset.range m,
      ((ω : C(unitInterval, ℝ)) (gridPoint n (k + 1)) -
        (ω : C(unitInterval, ℝ)) (gridPoint n k)) *
        max 0 (min 1 ((n : ℝ) * (t : ℝ) - (k : ℝ))) =
      (ω : C(unitInterval, ℝ)) (gridPoint n m) := by
    have h1 : ∀ k ∈ Finset.range m,
        ((ω : C(unitInterval, ℝ)) (gridPoint n (k + 1)) -
          (ω : C(unitInterval, ℝ)) (gridPoint n k)) *
          max 0 (min 1 ((n : ℝ) * (t : ℝ) - (k : ℝ))) =
        (ω : C(unitInterval, ℝ)) (gridPoint n (k + 1)) -
          (ω : C(unitInterval, ℝ)) (gridPoint n k) := fun k hk ↦ by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) * (t : ℝ) - (k : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.1 hk
        push_cast at this; linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one, mul_one]
    rw [Finset.sum_congr rfl h1,
      Finset.sum_range_sub (fun k ↦ (ω : C(unitInterval, ℝ)) (gridPoint n k)) m,
      gridPoint_zero, ω.coe_apply_base, sub_zero]
  rw [hhead, min_eq_right hα1, max_eq_right hα0]
  ring

/-- The piecewise-linear interpolation operator is a contraction:
`‖zeroPathPiecewiseLinear n ω‖ ≤ ‖ω‖`. -/
theorem norm_zeroPathPiecewiseLinear_le (n : ℕ) (ω : ZeroPathUnitInterval) :
    ‖zeroPathPiecewiseLinear n ω‖ ≤ ‖ω‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zeroPathPiecewiseLinear]
  · rw [ZeroPath.norm_def]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
    obtain ⟨_, hα0, hα1, _, _, hval⟩ := zeroPathPiecewiseLinear_eval_eq n hn ω t
    set m : ℕ := min (Nat.floor ((n : ℝ) * (t : ℝ))) (n - 1)
    set α : ℝ := (n : ℝ) * (t : ℝ) - (m : ℝ)
    rw [Real.norm_eq_abs, hval]
    have h1 : |(ω : C(unitInterval, ℝ)) (gridPoint n m)| ≤ ‖ω‖ := by
      simpa [ZeroPath.norm_def, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (ω : C(unitInterval, ℝ)) (gridPoint n m)
    have h2 : |(ω : C(unitInterval, ℝ)) (gridPoint n (m + 1))| ≤ ‖ω‖ := by
      simpa [ZeroPath.norm_def, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1))
    calc
      |(1 - α) * (ω : C(unitInterval, ℝ)) (gridPoint n m) +
          α * (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1))|
        ≤ |(1 - α) * (ω : C(unitInterval, ℝ)) (gridPoint n m)| +
          |α * (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1))| := abs_add_le _ _
      _ = (1 - α) * |(ω : C(unitInterval, ℝ)) (gridPoint n m)| +
          α * |(ω : C(unitInterval, ℝ)) (gridPoint n (m + 1))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hα1), abs_of_nonneg hα0]
      _ ≤ (1 - α) * ‖ω‖ + α * ‖ω‖ := by gcongr
      _ = ‖ω‖ := by ring

/-- For every pointed continuous path `ω : ZeroPathUnitInterval`, its piecewise-linear
interpolants `zeroPathPiecewiseLinear n ω` converge uniformly to `ω` as `n → ∞`. -/
theorem tendsto_zeroPathPiecewiseLinear (ω : ZeroPathUnitInterval) :
    Tendsto (fun n ↦ zeroPathPiecewiseLinear n ω) atTop (𝓝 ω) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuous (ω : C(unitInterval, ℝ)) :=
    CompactSpace.uniformContinuous_of_continuous (ω : C(unitInterval, ℝ)).continuous
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hinv_lt : (1 : ℝ) / n < δ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.2 (le_trans (le_max_left N 1) hn))
    rw [div_lt_iff₀ hn_pos]
    rwa [div_lt_iff₀ hδ, mul_comm] at this
  rw [dist_eq_norm]
  have hle : ‖zeroPathPiecewiseLinear n ω - ω‖ ≤ ε / 2 := by
    rw [ZeroPath.norm_def]
    refine (ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_
    obtain ⟨hm_lt, hα0, hα1, hgm_le, ht_le_gm1, hval⟩ := zeroPathPiecewiseLinear_eval_eq n hn1 ω t
    set m : ℕ := min (Nat.floor ((n : ℝ) * (t : ℝ))) (n - 1)
    set α : ℝ := (n : ℝ) * (t : ℝ) - (m : ℝ)
    change |(zeroPathPiecewiseLinear n ω : C(unitInterval, ℝ)) t - (ω : C(unitInterval, ℝ)) t| ≤
      ε / 2
    rw [hval]
    have hstep : (gridPoint n (m + 1) : ℝ) - (gridPoint n m : ℝ) = 1 / n :=
      gridPoint_sub hn1 hm_lt
    have hb1 : |(ω : C(unitInterval, ℝ)) (gridPoint n m) - (ω : C(unitInterval, ℝ)) t| < ε / 2 := by
      refine hδ_bound ?_
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hgm_le)]
      linarith
    have hb2 : |(ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) - (ω : C(unitInterval, ℝ)) t| <
        ε / 2 := by
      refine hδ_bound ?_
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht_le_gm1)]
      linarith
    have hrew : (1 - α) * (ω : C(unitInterval, ℝ)) (gridPoint n m) +
          α * (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) - (ω : C(unitInterval, ℝ)) t =
        (1 - α) * ((ω : C(unitInterval, ℝ)) (gridPoint n m) - (ω : C(unitInterval, ℝ)) t) +
          α * ((ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) - (ω : C(unitInterval, ℝ)) t) := by
      ring
    rw [hrew]
    calc
      |(1 - α) * ((ω : C(unitInterval, ℝ)) (gridPoint n m) - (ω : C(unitInterval, ℝ)) t) +
          α * ((ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) - (ω : C(unitInterval, ℝ)) t)|
        ≤ |(1 - α) * ((ω : C(unitInterval, ℝ)) (gridPoint n m) - (ω : C(unitInterval, ℝ)) t)| +
          |α * ((ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) - (ω : C(unitInterval, ℝ)) t)| :=
            abs_add_le _ _
      _ = (1 - α) * |(ω : C(unitInterval, ℝ)) (gridPoint n m) - (ω : C(unitInterval, ℝ)) t| +
          α * |(ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) - (ω : C(unitInterval, ℝ)) t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hα1), abs_of_nonneg hα0]
      _ ≤ (1 - α) * (ε / 2) + α * (ε / 2) := by gcongr
      _ = ε / 2 := by ring
  linarith

/-- The Cameron–Martin embedding `cameronMartinEmb` has dense range in `ZeroPathUnitInterval`. -/
theorem denseRange_cameronMartinEmb : DenseRange cameronMartinEmb := fun ω ↦
  mem_closure_of_tendsto (tendsto_zeroPathPiecewiseLinear ω)
    (Eventually.of_forall fun n ↦ zeroPathPiecewiseLinear_mem_range n ω)

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_cexp_zeroPathPiecewiseLinear (l : StrongDual ℝ ZeroPathUnitInterval)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, Complex.exp ((l (zeroPathPiecewiseLinear n ω) : ℂ) * Complex.I) ∂stdWienerZeroMeasure =
      Complex.exp (-((∑ k ∈ Finset.range n,
        (l (cameronMartinEmb (cameronMartinHat n k))) ^ 2 / (n : ℝ) : ℝ) : ℂ) / 2) := by
  let c : ℕ → ℝ := fun k ↦ l (cameronMartinEmb (cameronMartinHat n k))
  let Δ : ℕ → ZeroPathUnitInterval → ℝ := fun k ω ↦
    ZeroPath.evalCLM unitInterval 0 (gridPoint n (k + 1)) ω -
      ZeroPath.evalCLM unitInterval 0 (gridPoint n k) ω
  have hlin : ∀ ω : ZeroPathUnitInterval,
      l (zeroPathPiecewiseLinear n ω) = ∑ k ∈ Finset.range n, c k * Δ k ω := fun ω ↦ by
    rw [zeroPathPiecewiseLinear_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [c, Δ, ZeroPath.evalCLM_apply, gridPoint]
  suffices hmain : ∀ m ≤ n,
      ∫ ω, Complex.exp (((∑ k ∈ Finset.range m, c k * Δ k ω : ℝ) : ℂ) * Complex.I)
          ∂stdWienerZeroMeasure =
        Complex.exp (-((∑ k ∈ Finset.range m, (c k) ^ 2 / (n : ℝ) : ℝ) : ℂ) / 2) by
    simpa [hlin] using hmain n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < n := hm
    have hsplit : ∀ ω : ZeroPathUnitInterval,
        Complex.exp (((∑ k ∈ Finset.range (m + 1), c k * Δ k ω : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((∑ k ∈ Finset.range m, c k * Δ k ω : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((c m * Δ m ω : ℝ) : ℂ) * Complex.I) := fun ω ↦ by
      rw [Finset.sum_range_succ, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp_rw [hsplit]
    let J : Finset unitInterval := (Finset.range (m + 1)).image (gridPoint n)
    have hJs : ∀ u ∈ J, u ≤ gridPoint n m := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨k, hk, rfl⟩
      exact gridPoint_mono n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have hind0 :=
      indepFun_sub_eval_evalFinset_stdWienerZeroMeasure (gridPoint_mono n (Nat.le_succ m)) J hJs
    let g₁ : ℝ → ℂ := fun x ↦ Complex.exp (((c m * x : ℝ) : ℂ) * Complex.I)
    let g₂ : (J → ℝ) → ℂ := fun v ↦
      Complex.exp (((∑ k ∈ (Finset.range m).attach,
        c k.val * (v ⟨gridPoint n (k.val + 1),
          Finset.mem_image.2 ⟨k.val + 1,
            Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 k.property)), rfl⟩⟩ -
        v ⟨gridPoint n k.val,
          Finset.mem_image.2 ⟨k.val,
            Finset.mem_range.2 ((Finset.mem_range.1 k.property).trans
                (Nat.lt_succ_self m)), rfl⟩⟩) :
          ℝ) : ℂ) * Complex.I)
    have hg₁ : Measurable g₁ :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable
    have hg₂ : Measurable g₂ := by
      refine (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_sum_finset _ _ fun k _ ↦ ?_)).mul
          continuous_const)).measurable
      exact continuous_const.mul ((continuous_apply _).sub (continuous_apply _))
    have hcomp2 : (fun ω : ZeroPathUnitInterval ↦
          Complex.exp (((∑ k ∈ Finset.range m, c k * Δ k ω : ℝ) : ℂ) * Complex.I)) =
        g₂ ∘ (fun ω : ZeroPathUnitInterval ↦
          ContinuousMap.evalFinset J (ω : C(unitInterval, ℝ))) := by
      ext ω
      dsimp only [Function.comp_apply, g₂]
      congr 3
      rw [← Finset.sum_attach (Finset.range m) (fun k ↦ c k * Δ k ω)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousMap.evalFinset_apply, ContinuousMap.evalFinset_apply]
      simp [Δ, ZeroPath.evalCLM_apply]
    have hΔ_cont : ∀ k, Continuous (Δ k) := fun k ↦
      (ZeroPath.evalCLM unitInterval 0 (gridPoint n (k + 1))).continuous.sub
        (ZeroPath.evalCLM unitInterval 0 (gridPoint n k)).continuous
    have hcomp1 : (fun ω : ZeroPathUnitInterval ↦
          Complex.exp (((c m * Δ m ω : ℝ) : ℂ) * Complex.I)) =
        g₁ ∘ (fun ω : ZeroPathUnitInterval ↦
          (ω : C(unitInterval, ℝ)) (gridPoint n (m + 1)) -
            (ω : C(unitInterval, ℝ)) (gridPoint n m)) := by
      ext ω
      simp [g₁, Δ, ZeroPath.evalCLM_apply]
    have hind : IndepFun
        (fun ω : ZeroPathUnitInterval ↦
          Complex.exp (((∑ k ∈ Finset.range m, c k * Δ k ω : ℝ) : ℂ) * Complex.I))
        (fun ω : ZeroPathUnitInterval ↦ Complex.exp (((c m * Δ m ω : ℝ) : ℂ) * Complex.I))
        stdWienerZeroMeasure := by
      rw [hcomp2, hcomp1]
      exact (hind0.comp hg₁ hg₂).symm
    have hmeasA : AEStronglyMeasurable
        (fun ω : ZeroPathUnitInterval ↦
          Complex.exp (((∑ k ∈ Finset.range m, c k * Δ k ω : ℝ) : ℂ) * Complex.I))
        stdWienerZeroMeasure :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_sum_finset _ _ fun k _ ↦ continuous_const.mul (hΔ_cont k))).mul
          continuous_const)).aestronglyMeasurable
    have hmeasB : AEStronglyMeasurable
        (fun ω : ZeroPathUnitInterval ↦ Complex.exp (((c m * Δ m ω : ℝ) : ℂ) * Complex.I))
        stdWienerZeroMeasure :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (hΔ_cont m))).mul continuous_const)).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hmeasA hmeasB, ih (Nat.le_of_succ_le hm)]
    let v : ℝ≥0 := (1 : ℝ≥0) / n
    have hvar : (⟨(gridPoint n (m + 1) : ℝ) - (gridPoint n m : ℝ),
        sub_nonneg.mpr (Subtype.coe_le_coe.mpr (gridPoint_mono n (Nat.le_succ m)))⟩ : ℝ≥0) =
        v := by
      ext
      simpa [v] using gridPoint_sub hn hm_lt
    have hgauss : ∫ ω, Complex.exp (((c m * Δ m ω : ℝ) : ℂ) * Complex.I) ∂stdWienerZeroMeasure =
        Complex.exp (-(((c m) ^ 2 / (n : ℝ) : ℝ) : ℂ) / 2) := by
      have hmap : stdWienerZeroMeasure.map (Δ m) = gaussianReal 0 v := by
        rw [← hvar]
        simpa only [Δ, ZeroPath.evalCLM_apply] using
          (hasLaw_sub_eval_stdWienerZeroMeasure (gridPoint_mono n (Nat.le_succ m))).map_eq
      have hg' : AEStronglyMeasurable
          (fun x : ℝ ↦ Complex.exp ((c m : ℂ) * (x : ℂ) * Complex.I))
          (stdWienerZeroMeasure.map (Δ m)) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).aestronglyMeasurable
      have hcf2 : ∫ ω, Complex.exp (((c m * Δ m ω : ℝ) : ℂ) * Complex.I) ∂stdWienerZeroMeasure =
          charFun (gaussianReal 0 v) (c m) := by
        rw [← hmap, charFun_apply_real,
          integral_map (hΔ_cont m).measurable.aemeasurable hg']
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp [Complex.ofReal_mul]
      rw [hcf2, charFun_gaussianReal]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, v, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_natCast, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_one]
      ring
    rw [hgauss, ← Complex.exp_add, Finset.sum_range_succ, Complex.ofReal_add]
    congr 1
    ring

private noncomputable def hatAvgProj (n : ℕ) (h : CameronMartinSpace) : CameronMartinSpace :=
  ∑ k ∈ Finset.range n, (⟪h, cameronMartinHat n k⟫ / (n : ℝ)) • cameronMartinHat n k

private lemma norm_sq_hatAvgProj (n : ℕ) (hn : 1 ≤ n) (h : CameronMartinSpace) :
    ‖hatAvgProj n h‖ ^ 2 = ∑ k ∈ Finset.range n, ⟪h, cameronMartinHat n k⟫ ^ 2 / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← real_inner_self_eq_norm_sq, hatAvgProj, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [real_inner_smul_left, inner_sum]
  have hk_lt : k < n := Finset.mem_range.1 hk
  have hinner : ∑ j ∈ Finset.range n,
      ⟪cameronMartinHat n k, (⟪h, cameronMartinHat n j⟫ / (n : ℝ)) • cameronMartinHat n j⟫ =
      ⟪h, cameronMartinHat n k⟫ := by
    rw [Finset.sum_eq_single k]
    · rw [real_inner_smul_right, inner_cameronMartinHat_self hn hk_lt]
      field_simp [hn']
    · intro j hj hjk
      rw [real_inner_smul_right,
        inner_cameronMartinHat_of_ne hn (Finset.mem_range.1 hj) hjk.symm, mul_zero]
    · intro hk_abs; exact absurd hk hk_abs
  rw [hinner]
  ring

private lemma norm_sq_eq_sub_add_hatAvgProj (n : ℕ) (hn : 1 ≤ n) (h : CameronMartinSpace) :
    ‖h‖ ^ 2 = ‖h - hatAvgProj n h‖ ^ 2 +
      ∑ k ∈ Finset.range n, ⟪h, cameronMartinHat n k⟫ ^ 2 / (n : ℝ) := by
  have hdecomp : h = (h - hatAvgProj n h) + hatAvgProj n h := by abel
  have horth : ⟪h - hatAvgProj n h, hatAvgProj n h⟫ = 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sq_hatAvgProj n hn h]
    have h1 : ⟪h, hatAvgProj n h⟫ =
        ∑ k ∈ Finset.range n, ⟪h, cameronMartinHat n k⟫ ^ 2 / (n : ℝ) := by
      rw [hatAvgProj, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right]; ring
    rw [h1, sub_self]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_sq_hatAvgProj n hn h]

private lemma norm_hatAvgProj_le (n : ℕ) (hn : 1 ≤ n) (h : CameronMartinSpace) :
    ‖hatAvgProj n h‖ ≤ ‖h‖ := by
  have hsq : ‖hatAvgProj n h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_sq_eq_sub_add_hatAvgProj n hn h, norm_sq_hatAvgProj n hn h]
    linarith [sq_nonneg ‖h - hatAvgProj n h‖]
  nlinarith [norm_nonneg (hatAvgProj n h), norm_nonneg h]

private lemma coeFn_sum_Lp {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hs]

private lemma tendsto_sub_hatAvgProj_of_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (h₀ : CameronMartinSpace)
    (hh₀ : (h₀.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f) :
    Tendsto (fun n ↦ ‖h₀ - hatAvgProj n h₀‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hf.continuousOn)
      (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hinv_lt : (1 : ℝ) / n < δ := by
    have : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.2 (le_trans (le_max_left N 1) hn))
    rw [div_lt_iff₀ hn_pos]
    rwa [div_lt_iff₀ hδ, mul_comm] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsq : ‖h₀ - hatAvgProj n h₀‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [norm_sq_cameronMartin]
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hderiv_proj : (hatAvgProj n h₀).deriv =
        ∑ k ∈ Finset.range n,
          ⟪h₀, cameronMartinHat n k⟫ •
            unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := by
      change cameronMartinDerivEquiv (hatAvgProj n h₀) = _
      rw [hatAvgProj, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, cameronMartinDerivEquiv_apply]
      change (⟪h₀, cameronMartinHat n k⟫ / (n : ℝ)) •
          ((n : ℝ) • unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)) = _
      rw [smul_smul, div_mul_cancel₀ _ hn_pos.ne']
    have hsum_ae :
        ((hatAvgProj n h₀).deriv : ℝ → ℝ) =ᵐ[μ₀]
          fun s ↦ ∑ k ∈ Finset.range n,
            ⟪h₀, cameronMartinHat n k⟫ *
              (Set.Ioc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)).indicator (fun _ ↦ (1 : ℝ)) s := by
      rw [hderiv_proj]
      have hall : ∀ᵐ s ∂μ₀, ∀ k ∈ Finset.range n,
          ((⟪h₀, cameronMartinHat n k⟫ •
            unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) :
              Lp ℝ 2 μ₀) : ℝ → ℝ) s =
            ⟪h₀, cameronMartinHat n k⟫ *
              (Set.Ioc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)).indicator (fun _ ↦ (1 : ℝ)) s := by
        simp only [← Finset.mem_coe]
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro k _
        filter_upwards [Lp.coeFn_smul ⟪h₀, cameronMartinHat n k⟫
            (unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)),
          unitIntervalIndLp_coeFn ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)] with s hs1 hs2
        rw [hs1, Pi.smul_apply, smul_eq_mul, hs2]
      filter_upwards [coeFn_sum_Lp (Finset.range n) (fun k ↦
          ⟪h₀, cameronMartinHat n k⟫ • unitIntervalIndLp ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)),
        hall] with s hs_sum hs_all
      rw [hs_sum]
      exact Finset.sum_congr rfl hs_all
    have hsub_ae : ((h₀ - hatAvgProj n h₀).deriv : ℝ → ℝ) =ᵐ[μ₀]
        fun s ↦ h₀.deriv s - (hatAvgProj n h₀).deriv s := by
      rw [CameronMartinSpace.sub_deriv]
      exact Lp.coeFn_sub h₀.deriv (hatAvgProj n h₀).deriv
    have hpt_ae : ∀ᵐ s ∂μ₀, ((h₀ - hatAvgProj n h₀).deriv s) ^ 2 ≤ (ε / 2) ^ 2 := by
      have hmem_Ioc : ∀ᵐ s ∂μ₀, s ∈ Set.Ioc (0 : ℝ) 1 := by
        change ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ∈ Set.Ioc (0 : ℝ) 1
        rw [restrict_Icc_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [hsub_ae, hh₀, hsum_ae, hmem_Ioc] with s hs_sub hs_f hs_proj hs_Ioc
      rw [hs_sub, hs_f, hs_proj]
      have hns_pos : 0 < (n : ℝ) * s := mul_pos hn_pos hs_Ioc.1
      let k : ℕ := Nat.ceil ((n : ℝ) * s) - 1
      have hk_pos : 1 ≤ Nat.ceil ((n : ℝ) * s) :=
        Nat.one_le_iff_ne_zero.2 fun h0 ↦ by linarith [Nat.ceil_eq_zero.1 h0]
      have hk_lt : k < n := by
        have hceil_le : Nat.ceil ((n : ℝ) * s) ≤ n := Nat.ceil_le.2 (by nlinarith [hs_Ioc.2])
        omega
      have hk_mem : s ∈ Set.Ioc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := by
        have hk1 : k + 1 = Nat.ceil ((n : ℝ) * s) := by omega
        refine ⟨(div_lt_iff₀ hn_pos).2 ?_, (le_div_iff₀ hn_pos).2 ?_⟩
        · linarith [(Nat.lt_ceil).1 (show k < Nat.ceil ((n : ℝ) * s) by omega)]
        · rw [hk1]; linarith [Nat.le_ceil ((n : ℝ) * s)]
      have hsum_single : ∑ j ∈ Finset.range n,
          ⟪h₀, cameronMartinHat n j⟫ *
            (Set.Ioc ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)).indicator (fun _ ↦ (1 : ℝ)) s =
          ⟪h₀, cameronMartinHat n k⟫ := by
        rw [Finset.sum_eq_single k]
        · rw [Set.indicator_of_mem hk_mem, mul_one]
        · intro j _ hjk
          have hnot : s ∉ Set.Ioc ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n) := fun hsj ↦ by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have : ((j + 1 : ℕ) : ℝ) / n ≤ (k : ℝ) / n := by gcongr; exact_mod_cast hlt
              linarith [hsj.2, hk_mem.1]
            · have : ((k + 1 : ℕ) : ℝ) / n ≤ (j : ℝ) / n := by gcongr; exact_mod_cast hgt
              linarith [hk_mem.2, hsj.1]
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hk_abs; exact absurd (Finset.mem_range.2 hk_lt) hk_abs
      rw [hsum_single, inner_cameronMartinHat_eq h₀ hn1 hk_lt]
      set I_k : Set ℝ := Set.Ioc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)
      have hIk_sub : I_k ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦
        ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) / n).trans hu.1.le,
          hu.2.trans ((div_le_one hn_pos).2 (by exact_mod_cast hk_lt))⟩
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hIk_sub hh₀)]
      have hlen : ((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n = 1 / n := by
        push_cast; field_simp [hn_pos.ne']; ring
      have hvol : (volume I_k).toReal = (1 : ℝ) / n := by
        dsimp only [I_k]
        rw [Real.volume_Ioc, hlen, ENNReal.toReal_ofReal (by positivity)]
      have hfin_Ik : volume I_k ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hIk_sub) (by simp)).ne
      have hconst : (n : ℝ) * ∫ _ in I_k, f s = f s := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]; field_simp [hn_pos.ne']
      have hf_int : IntegrableOn f I_k volume :=
        (hf.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set hIk_sub
      have hdiff : f s - (n : ℝ) * ∫ u in I_k, f u = (n : ℝ) * ∫ u in I_k, (f s - f u) := by
        conv_lhs => rw [← hconst]
        rw [← mul_sub, ← integral_sub (integrableOn_const hfin_Ik) hf_int]
      have habs_le : |f s - (n : ℝ) * ∫ u in I_k, f u| ≤ ε / 2 := by
        rw [hdiff, abs_mul, abs_of_nonneg hn_pos.le]
        have hbound_int : |∫ u in I_k, (f s - f u)| ≤ ∫ _ in I_k, (ε / 2) :=
          (abs_integral_le_integral_abs).trans
            (integral_mono_ae ((integrableOn_const hfin_Ik).sub hf_int).abs
              (integrableOn_const hfin_Ik) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                have hdu : dist s u < δ := by
                  rw [Real.dist_eq]
                  have habs : |s - u| ≤ 1 / n :=
                    abs_sub_le_iff.2 ⟨by linarith [hk_mem.2, hu.1, hlen],
                      by linarith [hu.2, hk_mem.1, hlen]⟩
                  exact lt_of_le_of_lt habs hinv_lt
                exact (hδ_bound s ⟨hs_Ioc.1.le, hs_Ioc.2⟩ u (hIk_sub hu) hdu).le))
        calc
          (n : ℝ) * |∫ u in I_k, (f s - f u)| ≤ (n : ℝ) * ∫ _ in I_k, (ε / 2) :=
            mul_le_mul_of_nonneg_left hbound_int hn_pos.le
          _ = ε / 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]; field_simp [hn_pos.ne']
      rw [← sq_abs]
      nlinarith [habs_le, abs_nonneg (f s - (n : ℝ) * ∫ u in I_k, f u), half_pos hε]
    have hint_sq : Integrable (fun s ↦ ((h₀ - hatAvgProj n h₀).deriv s) ^ 2) μ₀ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h₀ - hatAvgProj n h₀).deriv).integrable_sq
    calc
      ∫ s in Set.Icc (0 : ℝ) 1, ((h₀ - hatAvgProj n h₀).deriv s) ^ 2
        ≤ ∫ _ in Set.Icc (0 : ℝ) 1, (ε / 2) ^ 2 :=
          integral_mono_ae hint_sq (integrableOn_const (by simp)) hpt_ae
      _ = (ε / 2) ^ 2 := by simp
  nlinarith [norm_nonneg (h₀ - hatAvgProj n h₀), half_pos hε]

private lemma tendsto_sum_sq_inner_cameronMartinHat (h : CameronMartinSpace) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ⟪h, cameronMartinHat n k⟫ ^ 2 / (n : ℝ))
      atTop (𝓝 (‖h‖ ^ 2)) := by
  have hsub_zero : Tendsto (fun n ↦ ‖h - hatAvgProj n h‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hdense : Dense (Lp.boundedContinuousFunction ℝ 2 μ₀ : Set (Lp ℝ 2 μ₀)) :=
      Lp.boundedContinuousFunction_dense (E := ℝ) (p := 2) μ₀ (by norm_num)
    obtain ⟨g, hg_dist, hg_mem⟩ := Metric.dense_iff.1 hdense h.deriv (ε / 3) (by positivity)
    rw [SetLike.mem_coe, Lp.mem_boundedContinuousFunction_iff] at hg_mem
    obtain ⟨f₀, hf₀⟩ := hg_mem
    let h₀ : CameronMartinSpace := ⟨g⟩
    have hh_dist : ‖h - h₀‖ < ε / 3 := by
      have : dist h.deriv g < ε / 3 := by simpa [dist_comm] using hg_dist
      simpa [dist_eq_norm, CameronMartinSpace.norm_def, CameronMartinSpace.sub_deriv] using this
    have hh₀_ae : (h₀.deriv : ℝ → ℝ) =ᵐ[μ₀] f₀ := by
      have h1 : (g : ℝ →ₘ[μ₀] ℝ) = f₀.toContinuousMap.toAEEqFun μ₀ := hf₀.symm
      filter_upwards [AEEqFun.coeFn_mk f₀.toContinuousMap
          f₀.toContinuousMap.continuous.aestronglyMeasurable] with s hs
      exact (congrArg (fun (q : ℝ →ₘ[μ₀] ℝ) ↦ (q : ℝ → ℝ) s) h1).trans hs
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.1 (tendsto_sub_hatAvgProj_of_continuous f₀ f₀.continuous h₀ hh₀_ae)
        (ε / 3) (by positivity)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h0_lt : ‖h₀ - hatAvgProj n h₀‖ < ε / 3 := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
        hN n (le_trans (le_max_left N 1) hn)
    have hproj_sub : hatAvgProj n (h - h₀) = hatAvgProj n h - hatAvgProj n h₀ := by
      simp only [hatAvgProj, inner_sub_left, sub_div, sub_smul, Finset.sum_sub_distrib]
    have hdecomp : h - hatAvgProj n h =
        (h - h₀) + (h₀ - hatAvgProj n h₀) - hatAvgProj n (h - h₀) := by
      rw [hproj_sub]; abel
    calc
      ‖h - hatAvgProj n h‖
        ≤ ‖(h - h₀) + (h₀ - hatAvgProj n h₀)‖ + ‖hatAvgProj n (h - h₀)‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
      _ ≤ ‖h - h₀‖ + ‖h₀ - hatAvgProj n h₀‖ + ‖h - h₀‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact norm_hatAvgProj_le n hn1 (h - h₀)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hsq_zero : Tendsto (fun n ↦ ‖h‖ ^ 2 - ‖h - hatAvgProj n h‖ ^ 2) atTop (𝓝 (‖h‖ ^ 2)) := by
    simpa using (tendsto_const_nhds (x := ‖h‖ ^ 2)).sub (hsub_zero.pow 2)
  refine hsq_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  linarith [norm_sq_eq_sub_add_hatAvgProj n hn h]

/-- The dual characteristic function of `stdWienerZeroMeasure` on `ZeroPathUnitInterval` is
`l ↦ exp(-‖rieszDual cameronMartinEmb l‖² / 2)`. -/
theorem charFunDual_stdWienerZeroMeasure (l : StrongDual ℝ ZeroPathUnitInterval) :
    charFunDual stdWienerZeroMeasure l =
      Complex.exp (-(‖rieszDual cameronMartinEmb l‖ ^ 2 : ℂ) / 2) := by
  rw [charFunDual_apply]
  have hdom : Tendsto
      (fun n : ℕ ↦
        ∫ ω, Complex.exp ((l (zeroPathPiecewiseLinear n ω) : ℂ) * Complex.I) ∂stdWienerZeroMeasure)
      atTop
      (𝓝 (∫ ω, Complex.exp ((l ω : ℂ) * Complex.I) ∂stdWienerZeroMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro n
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (l.continuous.comp (zeroPathPiecewiseLinear n).continuous)).mul
            continuous_const)).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun ω ↦ ?_
      rw [Complex.norm_exp_ofReal_mul_I]
    · refine ae_of_all _ fun ω ↦ ?_
      have h1 : Tendsto (fun n ↦ l (zeroPathPiecewiseLinear n ω)) atTop (𝓝 (l ω)) :=
        (l.continuous.tendsto ω).comp (tendsto_zeroPathPiecewiseLinear ω)
      exact (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).tendsto.comp h1
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦
        ∫ ω, Complex.exp ((l (zeroPathPiecewiseLinear n ω) : ℂ) * Complex.I) ∂stdWienerZeroMeasure)
      atTop
      (𝓝 (Complex.exp (-(‖rieszDual cameronMartinEmb l‖ ^ 2 : ℂ) / 2))) := by
    have hnorm : Tendsto
        (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
          (l (cameronMartinEmb (cameronMartinHat n k))) ^ 2 / (n : ℝ))
        atTop (𝓝 (‖rieszDual cameronMartinEmb l‖ ^ 2)) := by
      simpa [inner_rieszDual_left] using
        tendsto_sum_sq_inner_cameronMartinHat (rieszDual cameronMartinEmb l)
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (-(r : ℂ) / 2)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).div_const 2)
    have hexp : Tendsto
        (fun n : ℕ ↦ Complex.exp (-((∑ k ∈ Finset.range n,
          (l (cameronMartinEmb (cameronMartinHat n k))) ^ 2 / (n : ℝ) : ℝ) : ℂ) / 2))
        atTop (𝓝 (Complex.exp (-(‖rieszDual cameronMartinEmb l‖ ^ 2 : ℂ) / 2))) := by
      have h1 := (hcont.tendsto _).comp hnorm
      rwa [Complex.ofReal_pow] at h1
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (integral_cexp_zeroPathPiecewiseLinear l hn).symm
  exact tendsto_nhds_unique hdom hlim_rhs

/-- The classical Wiener space `(CameronMartinSpace, ZeroPathUnitInterval, stdWienerZeroMeasure)`
with canonical embedding `cameronMartinEmb` is an Abstract Wiener Space. -/
theorem isAbstractWienerSpace_stdWienerZeroMeasure :
    IsAbstractWienerSpace cameronMartinEmb stdWienerZeroMeasure :=
  ⟨cameronMartinEmb_injective, denseRange_cameronMartinEmb,
    inferInstance, charFunDual_stdWienerZeroMeasure⟩

/-- The Riesz dual image of endpoint evaluation `ω ↦ ω 1` is `cameronMartinHat 1 0` (the identity
path `t ↦ t` with constant weak derivative `1`). -/
theorem rieszDual_cameronMartinEmb_evalCLM_one :
    rieszDual cameronMartinEmb (ZeroPath.evalCLM unitInterval 0 1) = cameronMartinHat 1 0 := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_rieszDual_left, ZeroPath.evalCLM_apply, cameronMartinEmb_apply, real_inner_comm,
    inner_cameronMartinHat_eq h le_rfl Nat.zero_lt_one]
  simp

/-- Concrete Paley–Wiener and Cameron–Martin witness on classical Wiener space: for
`h₁ = cameronMartinHat 1 0` (whose image is the identity path `t ↦ t`), `‖h₁‖ = 1`, the
Paley–Wiener integral `I(h₁)` agrees almost everywhere with endpoint evaluation `ω ↦ ω 1`, has
standard normal law `N(0, 1)`, and translation by `t ↦ t` has the exact Cameron–Martin density. -/
theorem stdWienerZeroMeasure_paleyWienerIso_witness :
    let h₁ : CameronMartinSpace := cameronMartinHat 1 0
    ‖h₁‖ = 1 ∧
      (isAbstractWienerSpace_stdWienerZeroMeasure.paleyWienerIso h₁ =ᵐ[stdWienerZeroMeasure]
        fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) 1) ∧
      HasLaw (isAbstractWienerSpace_stdWienerZeroMeasure.paleyWienerIso h₁)
        (gaussianReal 0 1) stdWienerZeroMeasure ∧
      stdWienerZeroMeasure.map (fun ω ↦ ω + cameronMartinEmb h₁) =
        stdWienerZeroMeasure.withDensity
          (isAbstractWienerSpace_stdWienerZeroMeasure.cameronMartinDensity h₁) := by
  intro h₁
  have hnorm : ‖h₁‖ = 1 := by
    simpa [h₁] using norm_cameronMartinHat (n := 1) (k := 0) le_rfl Nat.zero_lt_one
  have hae : isAbstractWienerSpace_stdWienerZeroMeasure.paleyWienerIso h₁ =ᵐ[stdWienerZeroMeasure]
      fun ω : ZeroPathUnitInterval ↦ (ω : C(unitInterval, ℝ)) 1 := by
    have h := isAbstractWienerSpace_stdWienerZeroMeasure.paleyWienerIso_rieszDual
      (ZeroPath.evalCLM unitInterval 0 1)
    rw [rieszDual_cameronMartinEmb_evalCLM_one] at h
    filter_upwards [h] with ω hω
    simpa [h₁, ZeroPath.evalCLM_apply] using hω
  have hlaw : HasLaw (isAbstractWienerSpace_stdWienerZeroMeasure.paleyWienerIso h₁)
      (gaussianReal 0 1) stdWienerZeroMeasure := by
    have h := isAbstractWienerSpace_stdWienerZeroMeasure.hasLaw_paleyWienerIso h₁
    have hnn : ‖h₁‖₊ ^ 2 = (1 : ℝ≥0) := by ext; simp [hnorm]
    rwa [hnn] at h
  exact ⟨hnorm, hae, hlaw,
    isAbstractWienerSpace_stdWienerZeroMeasure.map_add_cameronMartin_eq_withDensity h₁⟩

end PiecewiseLinearAndAWS

end ProbabilityTheory
