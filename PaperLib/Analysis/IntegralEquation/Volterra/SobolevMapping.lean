/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev $W^{2,2}$ Mapping Properties of Triangular Volterra Operators

This module establishes $W^{2,2}(a, b)$ regularity preservation for the scalar triangular
Volterra operators `MeasureTheory.volterraUpperIntegral` and `MeasureTheory.volterraLowerIntegral`
when the kernel belongs to `C²(triangleIcc a b)` (`a < b`), giving exact almost-everywhere formulas
for the value, weak first derivative, and weak second derivative on `(a, b)`, together with a
non-degenerate quadratic witness on `(0, 1)`.

## Main declarations

* `MeasureTheory.exists_wkp_two_volterraUpperIntegral`,
  `MeasureTheory.exists_wkp_two_add_volterraUpperIntegral`,
  `MeasureTheory.exists_wkp_two_volterraLowerIntegral`,
  `MeasureTheory.exists_wkp_two_add_volterraLowerIntegral`.
* `MeasureTheory.exists_wkp_two_volterraUpperIntegral_witness`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace MeasureTheory

/-! ### 1. $W^{2,2}(a, b)$ Preservation by Triangular Volterra Operators -/

section SobolevMapping

private lemma hasDerivWithinAt_diag_of_contDiffOn {a b : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t ↦ k t t)
      (fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (1, 0) +
        fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (0, 1)) (Icc a b) x := by
  have hxx : (x, x) ∈ triangleIcc a b := mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩
  have hd := (hk.differentiableOn one_ne_zero _ hxx).hasFDerivWithinAt
  have hdiag : HasDerivWithinAt (fun t : ℝ ↦ (t, t)) (1, 1) (Icc a b) x :=
    (hasDerivWithinAt_id x (Icc a b)).prodMk (hasDerivWithinAt_id x (Icc a b))
  have hcomp := hd.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, t)) x hdiag
    fun (t : ℝ) (ht : t ∈ Icc a b) ↦
      show (t, t) ∈ triangleIcc a b from mem_triangleIcc.2 ⟨ht.1, le_rfl, ht.2⟩
  have hlin : fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (1, 1) =
      fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (1, 0) +
        fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (0, 1) := by
    rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add]
  exact hlin ▸ hcomp

private lemma hasDerivWithinAt_uRep {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt
      (fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t))
      (Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)) (Icc a b) x := by
  let uRep : ℝ → ℝ :=
    fun t ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le t)
  let duRep : ℝ → ℝ := fun t ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le t)
  have hdu_cont : Continuous duRep :=
    (Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hprim : HasDerivWithinAt (fun t ↦ uRep a + ∫ s in a..t, duRep s) (duRep x) (Icc a b) x :=
    ((intervalIntegral.integral_hasDerivAt_right (hdu_cont.intervalIntegrable a x)
      (hdu_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hdu_cont.continuousAt).const_add (uRep a)).hasDerivWithinAt
  have heq : ∀ t ∈ Icc a b, uRep t = uRep a + ∫ s in a..t, duRep s := fun t ht ↦ by
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 u)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    have hint : ∫ s in a..t, (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) s =
        ∫ s in a..t, duRep s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1
        (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u)
      filter_upwards [hae, volume.ae_ne t] with s hs hne hsI
      rw [uIoc_of_le ht.1] at hsI
      exact hs ⟨hsI.1, (lt_of_le_of_ne hsI.2 hne).trans_le ht.2⟩
    have hFa : uRep a = W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)
        ⟨a, left_mem_Icc.2 hab.le⟩ := by
      simp only [uRep, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
    have hFt : uRep t = W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨t, ht⟩ := by
      simp only [uRep, projIcc_of_mem hab.le ht]
    linarith [hftc, hint, hFa, hFt]
  exact hprim.congr heq (heq x hx)

private lemma memLp_two_Ioo_of_continuousOn {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ hx ↦
      hC _ (Ioo_subset_Icc_self hx)))

private lemma hasWeakLineDerivOn_Ioo_of_hasDerivWithinAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1 :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    ((hf'.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt
          (Icc_mem_nhds hx.1 hx.2)).hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma continuousOn_fderivWithin_eval' {a b : ℝ} (hab : a < b) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (triangleIcc a b)) (v : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderivWithin ℝ F (triangleIcc a b) p v) (triangleIcc a b) :=
  (hF.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc hab) le_rfl).clm_apply continuousOn_const

private lemma continuousOn_diag_of_triangle {a b : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (triangleIcc a b)) :
    ContinuousOn (fun x ↦ g (x, x)) (Icc a b) :=
  hg.comp (continuous_id.prodMk continuous_id).continuousOn
    fun (x : ℝ) (hx : x ∈ Icc a b) ↦ mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩

private lemma continuousOn_uRep {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ContinuousOn
      (fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x))
      (Icc a b) :=
  ((W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)).continuous.comp
    continuous_projIcc).continuousOn

private lemma continuousOn_duRep {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ContinuousOn (fun x ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x))
      (Icc a b) :=
  ((Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc).continuousOn

private abbrev HasWkpTwoPair {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (f f' f'' : ℝ → ℝ) : Prop :=
  let uRep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
  let duRep : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
  (∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
    Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] f ∧
    (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f' ∧
    (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)] f'') ∧
  (∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
    Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ uRep x + f x) ∧
    (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ duRep x + f' x) ∧
    (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ Wkp.iteratedGradient 1 u x 1 + f'' x))

private lemma exists_wkp_two_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hf'' : ContinuousOn f'' (Icc a b))
    (hd1 : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x) :
    HasWkpTwoPair hab u f f' f'' := by
  let uRep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
  let duRep : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
  let ddu : ℝ → ℝ := fun x ↦ Wkp.iteratedGradient 1 u x 1
  have huRep_cont := continuousOn_uRep hab u
  have hduRep_cont := continuousOn_duRep hab u
  have hL1 := hasWeakLineDerivOn_Ioo_of_hasDerivWithinAt hf hf' hd1
  have hL2 := hasWeakLineDerivOn_Ioo_of_hasDerivWithinAt hf' hf'' hd2
  have hv1 := Wkp.exists_two_of_hasWeakLineDerivOn (p := (2 : ℝ≥0∞))
    (memLp_two_Ioo_of_continuousOn hf) (memLp_two_Ioo_of_continuousOn hf')
    (memLp_two_Ioo_of_continuousOn hf'') hL1 hL2
  have hu1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ uRep duRep 1 := by
    have hw := (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn (1 : ℝ)
    refine (hw.congr_ae
      (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 u))).congr_ae_deriv ?_
    filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u] with x hx
    simpa [innerSL_apply_apply, real_inner_eq_re_inner] using hx
  have hu2 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ duRep ddu 1 := by
    have hw := (W1p.hasWeakFDerivOn (Wkp.derivW1pL a b 2 u)).hasWeakLineDerivOn (1 : ℝ)
    have hval := W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u)
    rw [← Wkp.derivIntervalRepresentativeL_def hab u] at hval
    refine (hw.congr_ae hval).congr_ae_deriv ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae u] with x hx
    simpa [innerSL_apply_apply, real_inner_eq_re_inner] using hx
  have hddu_mem : MemLp ddu 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient (Wkp.derivW1pL a b 2 u))).ae_eq (Wkp.gradient_derivW1pL_ae u)
  have hv2 := Wkp.exists_two_of_hasWeakLineDerivOn (p := (2 : ℝ≥0∞))
    ((memLp_two_Ioo_of_continuousOn huRep_cont).add (memLp_two_Ioo_of_continuousOn hf))
    ((memLp_two_Ioo_of_continuousOn hduRep_cont).add (memLp_two_Ioo_of_continuousOn hf'))
    (hddu_mem.add (memLp_two_Ioo_of_continuousOn hf''))
    (hu1.add hL1) (hu2.add hL2)
  exact ⟨hv1, hv2⟩

private lemma continuousOn_upperTail_integral {a b : ℝ} {g : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContinuousOn g (triangleIcc a b)) (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in x..b, g (y, x) * u y) (Icc a b) := by
  have heq : (fun x ↦ ∫ y in x..b, g (y, x) * u y) =
      volterraUpperIntegral (Function.curry g) b u := by
    ext x; exact (volterraUpperIntegral_apply (Function.curry g) b u x).symm
  rw [heq]
  exact continuousOn_volterraUpperIntegral (by simpa [Function.uncurry] using hg) hu

private lemma continuousOn_lowerTail_integral {a b : ℝ} {g : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContinuousOn g (triangleIcc a b)) (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..x, g (x, y) * u y) (Icc a b) := by
  have heq : (fun x ↦ ∫ y in a..x, g (x, y) * u y) =
      volterraLowerIntegral (Function.curry g) a u := by
    ext x; exact (volterraLowerIntegral_apply (Function.curry g) a u x).symm
  rw [heq]
  exact continuousOn_volterraLowerIntegral (by simpa [Function.uncurry] using hg) hu

private lemma volterraUpperIntegral_wkp_data {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    let uRep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
    let duRep : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
    let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1)
    HasWkpTwoPair hab u (volterraUpperIntegral k b uRep)
      (fun x ↦ -(k x x * uRep x) + ∫ y in x..b, ky (y, x) * uRep y)
      (fun x ↦
        -((fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (1, 0) + 2 * ky (x, x)) * uRep x +
            k x x * duRep x) +
          ∫ y in x..b, fderivWithin ℝ ky (triangleIcc a b) (y, x) (0, 1) * uRep y) := by
  have hk1 : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b) := hk.of_le one_le_two
  have hk_fd : ContDiffOn ℝ 1 (fderivWithin ℝ k.uncurry (triangleIcc a b)) (triangleIcc a b) :=
    hk.fderivWithin (uniqueDiffOn_triangleIcc hab) (by norm_num)
  have hu_cont := continuousOn_uRep hab u
  have hdu_cont := continuousOn_duRep hab u
  let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1)
  let kx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0)
  let kyy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ ky (triangleIcc a b) p (0, 1)
  let duRep : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
  let uRep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
  have hky_c1 : ContDiffOn ℝ 1 ky (triangleIcc a b) := hk_fd.clm_apply contDiffOn_const
  have hkx_c0 := continuousOn_fderivWithin_eval' hab hk1 (1, 0)
  have hkyy_c0 := continuousOn_fderivWithin_eval' hab hky_c1 (0, 1)
  have hf_cont := continuousOn_volterraUpperIntegral hk1.continuousOn hu_cont
  have hf'_cont : ContinuousOn
      (fun x ↦ -(k x x * uRep x) + ∫ y in x..b, ky (y, x) * uRep y) (Icc a b) :=
    ((continuousOn_diag_of_triangle hk1.continuousOn).mul hu_cont).neg.add
      (continuousOn_upperTail_integral hky_c1.continuousOn hu_cont)
  have hf''_cont : ContinuousOn (fun x ↦
      -((kx (x, x) + 2 * ky (x, x)) * uRep x + k x x * duRep x) +
        ∫ y in x..b, kyy (y, x) * uRep y) (Icc a b) :=
    (((((continuousOn_diag_of_triangle hkx_c0).add
      ((continuousOn_diag_of_triangle hky_c1.continuousOn).const_mul 2)).mul hu_cont).add
      ((continuousOn_diag_of_triangle hk1.continuousOn).mul hdu_cont)).neg).add
      (continuousOn_upperTail_integral hkyy_c0 hu_cont)
  have hd1 : ∀ x ∈ Icc a b, HasDerivWithinAt (volterraUpperIntegral k b uRep)
      (-(k x x * uRep x) + ∫ y in x..b, ky (y, x) * uRep y) (Icc a b) x := fun _ hx ↦
    hasDerivWithinAt_volterraUpperIntegral hab hk1 hu_cont hx
  have hd2 : ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun t ↦ -(k t t * uRep t) + ∫ y in t..b, ky (y, t) * uRep y)
      (-((kx (x, x) + 2 * ky (x, x)) * uRep x + k x x * duRep x) +
        ∫ y in x..b, kyy (y, x) * uRep y) (Icc a b) x := fun x hx ↦ by
    have hprod :=
      ((hasDerivWithinAt_diag_of_contDiffOn hk1 hx).mul (hasDerivWithinAt_uRep hab u hx)).neg
    have hint :=
      hasDerivWithinAt_volterraUpperIntegral (l := Function.curry ky) hab hky_c1 hu_cont hx
    have hsum := hprod.add hint
    have heq : (-((fun t ↦ k t t) * uRep) + volterraUpperIntegral (Function.curry ky) b uRep) =
        fun t ↦ -(k t t * uRep t) + ∫ y in t..b, ky (y, t) * uRep y := by
      ext t; simp [volterraUpperIntegral_apply, Function.curry]
    rw [heq] at hsum
    exact hsum.congr_deriv
      (by dsimp only [uRep, duRep, kx, ky, kyy, Function.curry]; rw [Function.uncurry_curry]; ring)
  exact exists_wkp_two_of_hasDerivWithinAt_Icc hab u hf_cont hf'_cont hf''_cont hd1 hd2

/-- `W^{2,2}(a, b)` preservation for `volterraUpperIntegral` when `k ∈ C²(triangleIcc a b)`
(`a < b`). -/
theorem exists_wkp_two_volterraUpperIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    let uRep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
    let duRep : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
    let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1)
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] volterraUpperIntegral k b uRep ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -(k x x * uRep x) + ∫ y in x..b, ky (y, x) * uRep y) ∧
      (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ -((fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (1, 0) + 2 * ky (x, x)) *
            uRep x + k x x * duRep x) +
          ∫ y in x..b, fderivWithin ℝ ky (triangleIcc a b) (y, x) (0, 1) * uRep y) :=
  (volterraUpperIntegral_wkp_data hab hk u).1

/-- `W^{2,2}(a, b)` preservation for `u + volterraUpperIntegral k b u` when
`k ∈ C²(triangleIcc a b)` (`a < b`), giving the exact value and weak first and second derivatives
on `(a, b)`. -/
theorem exists_wkp_two_add_volterraUpperIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    let uRep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
    let duRep : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
    let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1)
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ uRep x + volterraUpperIntegral k b uRep x) ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ duRep x + (-(k x x * uRep x) + ∫ y in x..b, ky (y, x) * uRep y)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Wkp.iteratedGradient 1 u x 1 +
          (-((fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (1, 0) + 2 * ky (x, x)) *
              uRep x + k x x * duRep x) +
            ∫ y in x..b, fderivWithin ℝ ky (triangleIcc a b) (y, x) (0, 1) * uRep y)) :=
  (volterraUpperIntegral_wkp_data hab hk u).2

private lemma volterraLowerIntegral_wkp_data {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    let uRep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
    let duRep : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
    let kx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0)
    HasWkpTwoPair hab u (volterraLowerIntegral k a uRep)
      (fun x ↦ k x x * uRep x + ∫ y in a..x, kx (x, y) * uRep y)
      (fun x ↦
        (2 * kx (x, x) + fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (0, 1)) * uRep x +
          k x x * duRep x +
          ∫ y in a..x, fderivWithin ℝ kx (triangleIcc a b) (x, y) (1, 0) * uRep y) := by
  have hk1 : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b) := hk.of_le one_le_two
  have hk_fd : ContDiffOn ℝ 1 (fderivWithin ℝ k.uncurry (triangleIcc a b)) (triangleIcc a b) :=
    hk.fderivWithin (uniqueDiffOn_triangleIcc hab) (by norm_num)
  have hu_cont := continuousOn_uRep hab u
  have hdu_cont := continuousOn_duRep hab u
  let kx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0)
  let ky : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1)
  let kxx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ kx (triangleIcc a b) p (1, 0)
  let duRep : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
  let uRep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
  have hkx_c1 : ContDiffOn ℝ 1 kx (triangleIcc a b) := hk_fd.clm_apply contDiffOn_const
  have hky_c0 := continuousOn_fderivWithin_eval' hab hk1 (0, 1)
  have hkxx_c0 := continuousOn_fderivWithin_eval' hab hkx_c1 (1, 0)
  have hf_cont := continuousOn_volterraLowerIntegral hk1.continuousOn hu_cont
  have hf'_cont : ContinuousOn
      (fun x ↦ k x x * uRep x + ∫ y in a..x, kx (x, y) * uRep y) (Icc a b) :=
    ((continuousOn_diag_of_triangle hk1.continuousOn).mul hu_cont).add
      (continuousOn_lowerTail_integral hkx_c1.continuousOn hu_cont)
  have hf''_cont : ContinuousOn (fun x ↦
      (2 * kx (x, x) + ky (x, x)) * uRep x + k x x * duRep x +
        ∫ y in a..x, kxx (x, y) * uRep y) (Icc a b) :=
    ((((((continuousOn_diag_of_triangle hkx_c1.continuousOn).const_mul 2).add
      (continuousOn_diag_of_triangle hky_c0)).mul hu_cont).add
      ((continuousOn_diag_of_triangle hk1.continuousOn).mul hdu_cont))).add
      (continuousOn_lowerTail_integral hkxx_c0 hu_cont)
  have hd1 : ∀ x ∈ Icc a b, HasDerivWithinAt (volterraLowerIntegral k a uRep)
      (k x x * uRep x + ∫ y in a..x, kx (x, y) * uRep y) (Icc a b) x := fun _ hx ↦
    hasDerivWithinAt_volterraLowerIntegral hab hk1 hu_cont hx
  have hd2 : ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun t ↦ k t t * uRep t + ∫ y in a..t, kx (t, y) * uRep y)
      ((2 * kx (x, x) + ky (x, x)) * uRep x + k x x * duRep x +
        ∫ y in a..x, kxx (x, y) * uRep y) (Icc a b) x := fun x hx ↦ by
    have hprod := (hasDerivWithinAt_diag_of_contDiffOn hk1 hx).mul (hasDerivWithinAt_uRep hab u hx)
    have hint :=
      hasDerivWithinAt_volterraLowerIntegral (k := Function.curry kx) hab hkx_c1 hu_cont hx
    have hsum := hprod.add hint
    have heq : (((fun t ↦ k t t) * uRep) + volterraLowerIntegral (Function.curry kx) a uRep) =
        fun t ↦ k t t * uRep t + ∫ y in a..t, kx (t, y) * uRep y := by
      ext t; simp [volterraLowerIntegral_apply, Function.curry]
    rw [heq] at hsum
    exact hsum.congr_deriv
      (by dsimp only [uRep, duRep, kx, ky, kxx, Function.curry]; rw [Function.uncurry_curry]; ring)
  exact exists_wkp_two_of_hasDerivWithinAt_Icc hab u hf_cont hf'_cont hf''_cont hd1 hd2

/-- `W^{2,2}(a, b)` preservation for `volterraLowerIntegral` when `k ∈ C²(triangleIcc a b)`
(`a < b`). -/
theorem exists_wkp_two_volterraLowerIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    let uRep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
    let duRep : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
    let kx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0)
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)] volterraLowerIntegral k a uRep ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ k x x * uRep x + ∫ y in a..x, kx (x, y) * uRep y) ∧
      (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ (2 * kx (x, x) + fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (0, 1)) *
            uRep x + k x x * duRep x +
          ∫ y in a..x, fderivWithin ℝ kx (triangleIcc a b) (x, y) (1, 0) * uRep y) :=
  (volterraLowerIntegral_wkp_data hab hk u).1

/-- `W^{2,2}(a, b)` preservation for `u + volterraLowerIntegral k a u` when
`k ∈ C²(triangleIcc a b)` (`a < b`), giving the exact value and weak first and second derivatives
on `(a, b)`. -/
theorem exists_wkp_two_add_volterraLowerIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b))
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    let uRep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
    let duRep : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
    let kx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0)
    ∃ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ uRep x + volterraLowerIntegral k a uRep x) ∧
      (W1p.gradient (Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ duRep x + (k x x * uRep x + ∫ y in a..x, kx (x, y) * uRep y)) ∧
      (fun x ↦ Wkp.iteratedGradient 1 v x 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ Wkp.iteratedGradient 1 u x 1 +
          ((2 * kx (x, x) + fderivWithin ℝ k.uncurry (triangleIcc a b) (x, x) (0, 1)) *
              uRep x + k x x * duRep x +
            ∫ y in a..x, fderivWithin ℝ kx (triangleIcc a b) (x, y) (1, 0) * uRep y)) :=
  (volterraLowerIntegral_wkp_data hab hk u).2

end SobolevMapping

/-! ### 2. Non-Degenerate $W^{2,2}$ Witness -/

section Witnesses

/-- Non-degenerate $W^{2,2}(0, 1)$ witness for `exists_wkp_two_volterraUpperIntegral` with
constant kernel `k ≡ 1` and quadratic input `u(x) = x^2`. -/
theorem exists_wkp_two_volterraUpperIntegral_witness :
    ∃ (u v : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2),
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ x ^ 2) ∧
      Wkp.value 2 v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        volterraUpperIntegral (fun _ _ ↦ 1) 1
          (fun x ↦ W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 u)
            (projIcc 0 1 zero_le_one x)) := by
  have hu_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2) (Ioo 0 1) := (contDiff_id.pow 2).contDiffOn
  have hd : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
    ext x; simp
  have hdd : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 2 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd]; simp
  obtain ⟨u, hu0, _, _⟩ := Wkp.exists_two_of_contDiffOn hu_cd
    (memLp_two_Ioo_of_continuousOn (continuous_id.pow 2).continuousOn)
    (hd ▸ memLp_two_Ioo_of_continuousOn (continuous_const.mul continuous_id).continuousOn)
    (hdd ▸ memLp_two_Ioo_of_continuousOn continuous_const.continuousOn)
  obtain ⟨v, hv0, _, _⟩ :=
    exists_wkp_two_volterraUpperIntegral (k := fun _ _ ↦ 1) zero_lt_one contDiffOn_const u
  exact ⟨u, v, hu0, hv0⟩

end Witnesses

end MeasureTheory

end
