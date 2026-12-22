/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import PaperLib.Geometry.Lorentzian.MorseSpacetime.Causality
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Morse Lorentzian Arc Length and Geodesicity of Normalized Gradient Flow

This module establishes the Lorentzian arc-length upper bound and the geodesicity of the
normalized gradient flow on a Morse spacetime:

* **Lorentzian arc length**: `Lorentzian.morseArcLength` integrates
  `√(-g_{f,ζ}(γ'(t), γ'(t)))` over `[a, b]`, with nonnegativity, congruence, and affine
  reparametrization invariance.
* **Sharp Lorentzian length upper bound**: `morseArcLength_le_of_isMorseFutureTimelikePieceOn`
  proves that every piecewise Morse future-timelike curve `γ` on `[a, b]` satisfies
  `L_{f,ζ}(γ) ≤ √(ζ - 1) * (f(γ b) - f(γ a))`, with equality (`morseArcLength_eq_of_*`)
  whenever `γ'` is a nonnegative multiple of `∇ f` almost everywhere on `(a, b]`.
* **Normalized gradient vector field and geodesicity**:
  `morseUnitGradField I f x := ‖∇ f(x)‖⁻² • ∇ f(x)` satisfies `df(X) = 1` and
  `g_{f,ζ}(X, ·) = (1 - ζ) df(·)` on the regular locus `MorseRegularLocus I f hf`. Via the Koszul
  formula (`leviCivitaConnection_morseUnitGradField_self`), every `C²` / smooth integral curve of
  `X` is a timelike pseudo-Riemannian geodesic of `morseRegLorentzMetric I f ζ hζ` with constant
  metric pairing `1 - ζ`.

## Main declarations

* `Lorentzian.morseArcLength`
* `Lorentzian.morseArcLength_le_of_isMorseFutureArcOn`,
  `Lorentzian.morseArcLength_le_of_isMorseFutureTimelikePieceOn`
* `Lorentzian.morseArcLength_eq_of_isMorseFutureTimelikePieceOn`,
  `Lorentzian.morseArcLength_eq_of_curveVelocity_eq_smul_mgradient`
* `Lorentzian.morseUnitGradField`
* `Lorentzian.leviCivitaConnection_morseUnitGradField_self`
* `Lorentzian.isPseudoGeodesicCurveOn_of_morseUnitGradField`,
  `Lorentzian.isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_morseUnitGradField`

## References

* Lucas Dahinden, Liang Jin, *On the causal discontinuity of Morse spacetimes*, arXiv:2402.16571
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff Manifold Topology

namespace Lorentzian

open TauCeti TauCeti.Manifold

/-! ### 1. Lorentzian Arc Length on Morse Spacetimes -/

section ArcLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **Lorentzian arc length** `∫ t in a..b, √(-g_{f,ζ}(γ'(t), γ'(t)))` of a curve `γ` on
`[a, b]`. -/
def morseArcLength (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt
    (-morseLorentzianBilin I f ζ (γ t) (curveVelocity I γ t) (curveVelocity I γ t))

variable {I}

theorem morseArcLength_def (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    morseArcLength I f ζ γ a b = ∫ t in a..b, Real.sqrt
      (-morseLorentzianBilin I f ζ (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
  rw [morseArcLength]

theorem morseArcLength_nonneg {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) :
    0 ≤ morseArcLength I f ζ γ a b := by
  rw [morseArcLength_def]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _

theorem morseArcLength_congr {f : M → ℝ} {ζ : ℝ} {γ δ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hEq : EqOn δ γ (Ioo a b)) :
    morseArcLength I f ζ δ a b = morseArcLength I f ζ γ a b := by
  have hae : Ioo a b =ᵐ[volume] Ioc a b := Ioo_ae_eq_Ioc
  rw [morseArcLength_def, morseArcLength_def, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, setIntegral_congr_set hae.symm,
    setIntegral_congr_set hae.symm]
  refine setIntegral_congr_fun (E := ℝ) measurableSet_Ioo fun t ht ↦ ?_
  have hev : δ =ᶠ[𝓝 t] γ := Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hEq
  have hl : curveVelocityLift I δ t = curveVelocityLift I γ t := by
    simpa only [curveVelocityLiftWithin_univ] using
      Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I) (s := univ)
        (by simpa only [nhdsWithin_univ] using hev) (hEq ht)
  have hp := congrArg (fun p : TangentBundle I M ↦
    Real.sqrt (-morseLorentzianBilin I f ζ p.proj p.snd p.snd)) hl
  have hp' : Real.sqrt (-morseLorentzianBilin I f ζ (curveVelocityLift I δ t).proj
        (curveVelocity I δ t) (curveVelocity I δ t)) =
      Real.sqrt (-morseLorentzianBilin I f ζ (curveVelocityLift I γ t).proj
        (curveVelocity I γ t) (curveVelocity I γ t)) := by
    simpa only [curveVelocityLift_snd] using hp
  rwa [curveVelocityLift_proj, curveVelocityLift_proj] at hp'

theorem morseArcLength_comp_affine {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b c d : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Ioo a b)) :
    morseArcLength I f ζ (fun t ↦ γ (c * t + d)) ((a - d) / c) ((b - d) / c) =
      morseArcLength I f ζ γ a b := by
  set a' := (a - d) / c; set b' := (b - d) / c
  have hab' : a' ≤ b' := div_le_div_of_nonneg_right (sub_le_sub_right hab d) hc.le
  set φ : ℝ → ℝ := fun t ↦ c * t + d
  have hφ_d (t : ℝ) : HasDerivAt φ c t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).add_const d
  have hcongr : EqOn
      (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ (c * t + d))
        (curveVelocity I (fun t ↦ γ (c * t + d)) t)
        (curveVelocity I (fun t ↦ γ (c * t + d)) t)))
      (fun t ↦ c * Real.sqrt (-morseLorentzianBilin I f ζ (γ (c * t + d))
        (curveVelocity I γ (c * t + d)) (curveVelocity I γ (c * t + d))))
      (Ioo a' b') := by
    intro t ht
    have hca : c * a' = a - d := by dsimp only [a']; field_simp [hc.ne']
    have hcb : c * b' = b - d := by dsimp only [b']; field_simp [hc.ne']
    have hφt : φ t ∈ Ioo a b := ⟨by dsimp only [φ]; linarith [hca, mul_lt_mul_of_pos_left ht.1 hc],
      by dsimp only [φ]; linarith [hcb, mul_lt_mul_of_pos_left ht.2 hc]⟩
    have hmd := (hγ (φ t) hφt).mdifferentiableAt (isOpen_Ioo.mem_nhds hφt)
    dsimp only
    change Real.sqrt (-morseLorentzianBilin I f ζ ((γ ∘ φ) t)
        (curveVelocity I (γ ∘ φ) t) (curveVelocity I (γ ∘ φ) t)) = _
    rw [curveVelocity_comp (hφ_d t) hmd]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show -(c * (c * morseLorentzianBilin I f ζ ((γ ∘ φ) t)
        (curveVelocity I γ (φ t)) (curveVelocity I γ (φ t)))) =
        c ^ 2 * (-morseLorentzianBilin I f ζ (γ (c * t + d))
          (curveVelocity I γ (c * t + d)) (curveVelocity I γ (c * t + d))) by
            dsimp only [Function.comp_apply, φ]; ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [morseArcLength_def, morseArcLength_def]
  have hae' : Ioo a' b' =ᵐ[volume] Ioc a' b' := Ioo_ae_eq_Ioc
  have hInt1 : ∫ t in a'..b', Real.sqrt (-morseLorentzianBilin I f ζ (γ (c * t + d))
        (curveVelocity I (fun t ↦ γ (c * t + d)) t)
        (curveVelocity I (fun t ↦ γ (c * t + d)) t)) =
      ∫ t in a'..b', c * Real.sqrt (-morseLorentzianBilin I f ζ (γ (c * t + d))
        (curveVelocity I γ (c * t + d)) (curveVelocity I γ (c * t + d))) := by
    rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hab',
      setIntegral_congr_set hae'.symm, setIntegral_congr_set hae'.symm]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr
  have hsm := intervalIntegral.smul_integral_comp_mul_add
    (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t))) c d (a := a') (b := b')
  have ha_eq : c * a' + d = a := by dsimp only [a']; field_simp [hc.ne']; ring
  have hb_eq : c * b' + d = b := by dsimp only [b']; field_simp [hc.ne']; ring
  rw [hInt1, intervalIntegral.integral_const_mul, ← smul_eq_mul, hsm, ha_eq, hb_eq]

end ArcLength

/-! ### 2. Sharp Upper Bound on Morse Lorentzian Arc Length -/

section LengthUpperBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise Cauchy--Schwarz upper bound for the Morse Lorentzian arc-length integrand: for any
future-pointing vector `v` (`0 ≤ df_x(v)`), `√(-g_{f,ζ}(v, v)) ≤ √(ζ - 1) df_x(v)`, with
equality whenever `v = c • ∇ f(x)` (`0 ≤ c`). -/
theorem sqrt_neg_morseLorentzianBilin_le {f : M → ℝ} {ζ : ℝ} (hζ : 1 < ζ) {x : M}
    {v : TangentSpace I x} (hv : 0 ≤ mvfderiv I f x v) :
    Real.sqrt (-morseLorentzianBilin I f ζ x v v) ≤ Real.sqrt (ζ - 1) * mvfderiv I f x v := by
  have hcs : (mvfderiv I f x v) ^ 2 ≤ ‖mgradient I f x‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← inner_mgradient, ← mul_pow]
    have habs := abs_real_inner_le_norm (mgradient I f x) v
    exact sq_le_sq' (by linarith [abs_le.1 habs]) (by linarith [abs_le.1 habs])
  have hbound : -morseLorentzianBilin I f ζ x v v ≤ (ζ - 1) * (mvfderiv I f x v) ^ 2 := by
    rw [morseLorentzianBilin_apply, real_inner_self_eq_norm_sq]
    nlinarith
  calc Real.sqrt (-morseLorentzianBilin I f ζ x v v)
      ≤ Real.sqrt ((ζ - 1) * (mvfderiv I f x v) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (ζ - 1) * Real.sqrt ((mvfderiv I f x v) ^ 2) :=
        Real.sqrt_mul (sub_pos.mpr hζ).le _
    _ = Real.sqrt (ζ - 1) * mvfderiv I f x v := by rw [Real.sqrt_sq hv]

theorem sqrt_neg_morseLorentzianBilin_eq_of_eq_smul_mgradient {f : M → ℝ} {ζ : ℝ} (hζ : 1 < ζ)
    {x : M} {v : TangentSpace I x} {c : ℝ} (hc : 0 ≤ c) (hv : v = c • mgradient I f x) :
    Real.sqrt (-morseLorentzianBilin I f ζ x v v) = Real.sqrt (ζ - 1) * mvfderiv I f x v := by
  subst hv
  simp only [map_smul, smul_apply, smul_eq_mul, morseLorentzianBilin_apply_mgradient_self,
    ← inner_mgradient, real_inner_self_eq_norm_sq]
  have hneg : -(c * (c * ((1 - ζ) * ‖mgradient I f x‖ ^ 4))) =
      (ζ - 1) * (c * ‖mgradient I f x‖ ^ 2) ^ 2 := by ring
  rw [hneg, Real.sqrt_mul (sub_pos.mpr hζ).le, Real.sqrt_sq (mul_nonneg hc (sq_nonneg _))]

section IntegralBounds

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem intervalIntegrable_and_le_of_isMorseFutureArcOn {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ}
    (harc : IsMorseFutureArcOn I f ζ γ a b) :
    IntervalIntegrable (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t))) volume a b ∧
    morseArcLength I f ζ γ a b ≤ Real.sqrt (ζ - 1) * (f (γ b) - f (γ a)) := by
  let g' : ℝ → ℝ := fun t ↦ mvfderiv I f (γ t) (curveVelocity I γ t)
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
    (curveVelocity I γ t) (curveVelocity I γ t))
  have hcont_fg : ContinuousOn (f ∘ γ) (Icc a b) :=
    hf.continuous.comp_continuousOn harc.continuousOn
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (f ∘ γ) (g' t) t := fun t ht ↦ by
    have hγ_md := (harc.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
      (by simp)
    exact hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity hγ_md)
  have hg'_nonneg : ∀ t ∈ Ioo a b, 0 ≤ g' t := fun t ht ↦
    ((isMorseFutureTimelikeVector_iff f ζ (γ t) (curveVelocity I γ t)).1 (harc.vel_Ioo ht)).2.le
  have hg'_int_Ioc : IntegrableOn g' (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont_fg hderiv hg'_nonneg
  have hg'_int_Ioo : IntegrableOn g' (Ioo a b) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).1 hg'_int_Ioc
  have hvel_lift_cont : ContinuousOn (curveVelocityLift I γ) (Ioo a b) :=
    ContMDiffOn.continuousOn_curveVelocityLift (harc.contMDiffOn.of_le (by simp)) isOpen_Ioo
  have hφ_cont : ContinuousOn φ (Ioo a b) := by
    intro t ht
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
      (harc.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp)
    have hvel_cont : ContinuousAt
        (fun r ↦ (⟨γ r, curveVelocity I γ r⟩ : TangentBundle I M)) t :=
      (hvel_lift_cont.continuousAt (isOpen_Ioo.mem_nhds ht)).congr
        (Filter.Eventually.of_forall fun r ↦ TotalSpace.ext
          (curveVelocityLift_proj γ r) (heq_of_eq (curveVelocityLift_snd γ r)))
    have hγ_cont : ContinuousAt γ t := hγ_at.continuousAt
    let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    have hgrad_cont : ContinuousAt
        (fun r ↦ (⟨γ r, mgradient I f (γ r)⟩ : TangentBundle I M)) t :=
      (contMDiff_mgradient (I := I) (n := 0) (by simpa only [zero_add] using hf)).continuous
        |>.continuousAt.comp hγ_cont
    have hnorm_sq : ContinuousAt (fun r ↦ ‖mgradient I f (γ r)‖ ^ 2) t :=
      (continuous_norm_sq_mgradient (I := I) hf).continuousAt.comp hγ_cont
    have hinner_vv : ContinuousAt
        (fun r ↦ inner ℝ (curveVelocity I γ r) (curveVelocity I γ r)) t :=
      ContinuousAt.inner_bundle (E := fun y : M ↦ TangentSpace I y) (b := γ) hvel_cont hvel_cont
    have hinner_gv : ContinuousAt
        (fun r ↦ inner ℝ (mgradient I f (γ r)) (curveVelocity I γ r)) t :=
      ContinuousAt.inner_bundle (E := fun y : M ↦ TangentSpace I y) (b := γ) hgrad_cont hvel_cont
    have hbil_cont : ContinuousAt (fun r ↦ -morseLorentzianBilin I f ζ (γ r)
        (curveVelocity I γ r) (curveVelocity I γ r)) t := by
      have hfn : (fun r ↦ -morseLorentzianBilin I f ζ (γ r)
            (curveVelocity I γ r) (curveVelocity I γ r)) =
          fun r ↦ -(‖mgradient I f (γ r)‖ ^ 2 *
              inner ℝ (curveVelocity I γ r) (curveVelocity I γ r) -
            ζ * (inner ℝ (mgradient I f (γ r)) (curveVelocity I γ r)) ^ 2) := by
        ext r
        rw [morseLorentzianBilin_apply_eq_inner, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
      rw [hfn]
      exact ((hnorm_sq.mul hinner_vv).sub (continuousAt_const.mul (hinner_gv.pow 2))).neg
    exact hbil_cont.sqrt.continuousWithinAt
  have hφ_int_Ioo : IntegrableOn φ (Ioo a b) := by
    refine (hg'_int_Ioo.const_mul (Real.sqrt (ζ - 1))).mono'
      (hφ_cont.aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_neg_morseLorentzianBilin_le hζ (hg'_nonneg t ht)
  have hφ_int_Ioc : IntegrableOn φ (Ioc a b) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2 hφ_int_Ioo
  have hφ_int : IntervalIntegrable φ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le harc.lt.le).2 hφ_int_Ioc
  have hg'_int : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le harc.lt.le).2 hg'_int_Ioc
  refine ⟨hφ_int, ?_⟩
  rw [morseArcLength_def]
  have hmono : ∫ t in a..b, φ t ≤ ∫ t in a..b, Real.sqrt (ζ - 1) * g' t := by
    refine intervalIntegral.integral_mono_ae_restrict harc.lt.le hφ_int (hg'_int.const_mul _) ?_
    have hae_cc : Ioo a b =ᵐ[volume] Icc a b := Ioo_ae_eq_Icc
    change ∀ᵐ t ∂volume.restrict (Icc a b), φ t ≤ Real.sqrt (ζ - 1) * g' t
    rw [← ae_restrict_congr_set hae_cc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      sqrt_neg_morseLorentzianBilin_le hζ (hg'_nonneg t ht)
  have hftc : ∫ t in a..b, g' t = f (γ b) - f (γ a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le harc.lt.le hcont_fg hderiv hg'_int
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  exact hmono

theorem intervalIntegrable_morseArcLength_of_isMorseFutureArcOn {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ}
    (harc : IsMorseFutureArcOn I f ζ γ a b) :
    IntervalIntegrable (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t))) volume a b :=
  (intervalIntegrable_and_le_of_isMorseFutureArcOn hf hζ harc).1

/-- **Sharp upper bound on Morse Lorentzian arc length** along a single Morse future arc. -/
theorem morseArcLength_le_of_isMorseFutureArcOn {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ} (harc : IsMorseFutureArcOn I f ζ γ a b) :
    morseArcLength I f ζ γ a b ≤ Real.sqrt (ζ - 1) * (f (γ b) - f (γ a)) :=
  (intervalIntegrable_and_le_of_isMorseFutureArcOn hf hζ harc).2

theorem intervalIntegrable_morseArcLength_of_isMorseFutureTimelikePieceOn {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ}
    (hpiece : IsMorseFutureTimelikePieceOn I f ζ γ a b) :
    IntervalIntegrable (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
      (curveVelocity I γ t) (curveVelocity I γ t))) volume a b :=
  hpiece.induction_on
    (fun _ _ harc ↦ intervalIntegrable_morseArcLength_of_isMorseFutureArcOn hf hζ harc)
    fun _ _ _ _ _ h1 h2 ↦ h1.trans h2

/-- **Sharp upper bound on Morse Lorentzian arc length** along any piecewise Morse future-timelike
curve: `L_{f,ζ}(γ) ≤ √(ζ - 1) * (f(γ b) - f(γ a))`. -/
theorem morseArcLength_le_of_isMorseFutureTimelikePieceOn {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ}
    (hpiece : IsMorseFutureTimelikePieceOn I f ζ γ a b) :
    morseArcLength I f ζ γ a b ≤ Real.sqrt (ζ - 1) * (f (γ b) - f (γ a)) := by
  have key : ∀ u v, IsMorseFutureTimelikePieceOn I f ζ γ u v →
      IntervalIntegrable (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t))) volume u v ∧
      morseArcLength I f ζ γ u v ≤ Real.sqrt (ζ - 1) * (f (γ v) - f (γ u)) := by
    intro u v hp
    refine hp.induction_on
      (fun _ _ harc ↦ intervalIntegrable_and_le_of_isMorseFutureArcOn hf hζ harc)
      fun u v w _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, ?_⟩
    rw [morseArcLength_def, ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
      ← morseArcLength_def, ← morseArcLength_def]
    linarith [h1.2, h2.2]
  exact (key a b hpiece).2

/-- **Equality in the Morse arc-length bound** along any piecewise future-timelike curve whose
velocity is a nonnegative multiple of `∇ f` almost everywhere on `(a, b]`. -/
theorem morseArcLength_eq_of_isMorseFutureTimelikePieceOn {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ}
    (hpiece : IsMorseFutureTimelikePieceOn I f ζ γ a b)
    (hgrad : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ∃ c : ℝ, 0 ≤ c ∧ curveVelocity I γ t = c • mgradient I f (γ t)) :
    morseArcLength I f ζ γ a b = Real.sqrt (ζ - 1) * (f (γ b) - f (γ a)) := by
  have harc_eq : ∀ u v, IsMorseFutureArcOn I f ζ γ u v →
      IntervalIntegrable (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t))) volume u v ∧
      ((∀ᵐ t ∂(volume.restrict (Ioc u v)),
        ∃ c : ℝ, 0 ≤ c ∧ curveVelocity I γ t = c • mgradient I f (γ t)) →
        morseArcLength I f ζ γ u v = Real.sqrt (ζ - 1) * (f (γ v) - f (γ u))) := by
    intro u v harc
    refine ⟨intervalIntegrable_morseArcLength_of_isMorseFutureArcOn hf hζ harc, fun hgrad_uv ↦ ?_⟩
    let g' : ℝ → ℝ := fun t ↦ mvfderiv I f (γ t) (curveVelocity I γ t)
    have hcont_fg : ContinuousOn (f ∘ γ) (Icc u v) :=
      hf.continuous.comp_continuousOn harc.continuousOn
    have hderiv : ∀ t ∈ Ioo u v, HasDerivAt (f ∘ γ) (g' t) t := fun t ht ↦ by
      have hγ_md := (harc.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
        (by simp)
      exact hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt (by simp))
        (hasMFDerivAt_curveVelocity hγ_md)
    have hg'_nonneg : ∀ t ∈ Ioo u v, 0 ≤ g' t := fun t ht ↦
      ((isMorseFutureTimelikeVector_iff f ζ (γ t) (curveVelocity I γ t)).1 (harc.vel_Ioo ht)).2.le
    have hg'_int : IntervalIntegrable g' volume u v :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le harc.lt.le).2
        (intervalIntegral.integrableOn_deriv_of_nonneg hcont_fg hderiv hg'_nonneg)
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc u v)),
        Real.sqrt (-morseLorentzianBilin I f ζ (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) =
          Real.sqrt (ζ - 1) * g' t := by
      filter_upwards [hgrad_uv] with t ⟨c, hc, hvel⟩
      exact sqrt_neg_morseLorentzianBilin_eq_of_eq_smul_mgradient hζ hc hvel
    rw [morseArcLength_def, intervalIntegral.integral_of_le harc.lt.le,
      setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).1 hae),
      ← intervalIntegral.integral_of_le harc.lt.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le harc.lt.le hcont_fg hderiv hg'_int]; rfl
  have key : ∀ u v, IsMorseFutureTimelikePieceOn I f ζ γ u v →
      IntervalIntegrable (fun t ↦ Real.sqrt (-morseLorentzianBilin I f ζ (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t))) volume u v ∧
      ((∀ᵐ t ∂(volume.restrict (Ioc u v)),
        ∃ c : ℝ, 0 ≤ c ∧ curveVelocity I γ t = c • mgradient I f (γ t)) →
        morseArcLength I f ζ γ u v = Real.sqrt (ζ - 1) * (f (γ v) - f (γ u))) := by
    intro u v hp
    refine hp.induction_on harc_eq fun u v w huv hvw ih1 ih2 ↦
      ⟨ih1.1.trans ih2.1, fun hgrad_uw ↦ ?_⟩
    have h1 := ih1.2 (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hvw.le) hgrad_uw)
    have h2 := ih2.2 (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left huv.le) hgrad_uw)
    rw [morseArcLength_def, ← intervalIntegral.integral_add_adjacent_intervals ih1.1 ih2.1,
      ← morseArcLength_def, ← morseArcLength_def, h1, h2]
    ring
  exact (key a b hpiece).2 hgrad

theorem morseArcLength_eq_of_curveVelocity_eq_smul_mgradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → M} {a b : ℝ}
    (harc : IsMorseFutureArcOn I f ζ γ a b)
    (hgrad : ∀ t ∈ Ioo a b, ∃ c : ℝ, 0 ≤ c ∧ curveVelocity I γ t = c • mgradient I f (γ t)) :
    morseArcLength I f ζ γ a b = Real.sqrt (ζ - 1) * (f (γ b) - f (γ a)) := by
  refine morseArcLength_eq_of_isMorseFutureTimelikePieceOn hf hζ (.of_arc harc) ?_
  rw [← ae_restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hgrad

end IntegralBounds

end LengthUpperBound

/-! ### 3. The Normalized Gradient Field and Geodesicity -/

section GeodesicFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **normalized gradient vector field** `X(x) = ‖∇ f(x)‖⁻² • ∇ f(x)`, which satisfies
`df_x(X(x)) = 1` at every regular point of `f`. -/
def morseUnitGradField (f : M → ℝ) (x : M) : TangentSpace I x :=
  (‖mgradient I f x‖ ^ 2)⁻¹ • mgradient I f x

variable {I}

theorem morseUnitGradField_def (f : M → ℝ) (x : M) :
    morseUnitGradField I f x = (‖mgradient I f x‖ ^ 2)⁻¹ • mgradient I f x := by
  rw [morseUnitGradField]

@[simp]
theorem morseUnitGradField_apply (f : M → ℝ) (x : M) :
    morseUnitGradField I f x = (‖mgradient I f x‖ ^ 2)⁻¹ • mgradient I f x :=
  morseUnitGradField_def f x

theorem mvfderiv_morseUnitGradField {f : M → ℝ} {x : M} (hx : mvfderiv I f x ≠ 0) :
    mvfderiv I f x (morseUnitGradField I f x) = 1 := by
  have hgnz : ‖mgradient I f x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt mgradient_eq_zero_iff.1 hx)
  rw [morseUnitGradField_apply, map_smul, smul_eq_mul, ← inner_mgradient,
    real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 hgnz)]

theorem contMDiffAt_morseUnitGradField
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} (hx : mvfderiv I f x ≠ 0) :
    ContMDiffAt I I.tangent ∞ (T% (morseUnitGradField I f)) x := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgnz : ‖mgradient I f x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (mt mgradient_eq_zero_iff.1 hx))
  have hns : ContMDiffAt I 𝓘(ℝ) ∞ (fun y : M ↦ (‖mgradient I f y‖ ^ 2)⁻¹) x :=
    ((contMDiff_norm_sq_mgradient (I := I) (n := ∞) (by simpa using hf) x)).inv₀ hgnz
  exact hns.smul_section (contMDiff_mgradient (I := I) (n := ∞) hf x)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_morseRegPot_apply {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    (x : MorseRegularLocus I f hf) (v : TangentSpace I x) :
    mvfderiv I (f ∘ Subtype.val) x v =
      mvfderiv I f (x : M) (tangentSpaceOpenEquiv (I := I) x v) := by
  have hd_sub : MDifferentiableAt I I (Subtype.val : MorseRegularLocus I f hf → M) x :=
    contMDiff_subtypeVal.mdifferentiableAt one_ne_zero
  have hd_f : MDifferentiableAt I 𝓘(ℝ) f (x : M) := (hf (x : M)).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_apply x hd_f hd_sub, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_morseRegPot_ne_zero {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    (x : MorseRegularLocus I f hf) : mvfderiv I (f ∘ Subtype.val) x ≠ 0 := by
  have hx : mvfderiv I f (x : M) ≠ 0 := (mem_morseRegularLocus_iff.1 x.property).2
  intro h0
  apply hx
  ext w
  have hv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦
    L ((tangentSpaceOpenEquiv (I := I) x).symm w)) h0
  rwa [mvfderiv_morseRegPot_apply, ContinuousLinearEquiv.apply_symm_apply, zero_apply] at hv

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem tangentSpaceOpenEquiv_mgradient_morseRegPot {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    (x : MorseRegularLocus I f hf) :
    tangentSpaceOpenEquiv (I := I) x (mgradient I (f ∘ Subtype.val) x) = mgradient I f (x : M) := by
  apply ext_inner_right ℝ; intro v
  have hinner_eq : ∀ a b : TangentSpace I x,
      inner ℝ (tangentSpaceOpenEquiv (I := I) x a) (tangentSpaceOpenEquiv (I := I) x b) =
        inner ℝ a b := fun a b ↦
    (inner_tangentSpace_open (I := I) (MorseRegularLocus I f hf) x a b).symm
  rw [← ContinuousLinearEquiv.apply_symm_apply (tangentSpaceOpenEquiv (I := I) x) v,
    hinner_eq, inner_mgradient, mvfderiv_morseRegPot_apply,
    ContinuousLinearEquiv.apply_symm_apply, inner_mgradient]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem tangentSpaceOpenEquiv_morseUnitGradField {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    (x : MorseRegularLocus I f hf) :
    tangentSpaceOpenEquiv (I := I) x (morseUnitGradField I (f ∘ Subtype.val) x) =
      morseUnitGradField I f (x : M) := by
  have hnorm : ‖mgradient I (f ∘ Subtype.val) x‖ = ‖mgradient I f (x : M)‖ := by
    rw [← tangentSpaceOpenEquiv_mgradient_morseRegPot x, norm_tangentSpace_open]
  rw [morseUnitGradField_apply, morseUnitGradField_apply, map_smul, hnorm,
    tangentSpaceOpenEquiv_mgradient_morseRegPot]

theorem contMDiff_morseUnitGradField_regularLocus {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I I.tangent ∞
      (T% (morseUnitGradField (M := MorseRegularLocus I f hf) I (f ∘ Subtype.val))) := by
  intro x
  let _ := instIsContMDiffRiemannianBundleOpen (I := I) (n := ∞) (MorseRegularLocus I f hf)
  exact contMDiffAt_morseUnitGradField (hf.comp contMDiff_subtypeVal)
    (mvfderiv_morseRegPot_ne_zero x)

theorem morseRegLorentzMetric_morseUnitGradField_left {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    {ζ : ℝ} (hζ : 1 < ζ) (y : MorseRegularLocus I f hf) (v : TangentSpace I y) :
    morseRegLorentzMetric I f (hf := hf) ζ hζ y
        (morseUnitGradField I (f ∘ Subtype.val) y) v =
      (1 - ζ) * mvfderiv I (f ∘ Subtype.val) y v := by
  have hy : mvfderiv I f (y : M) ≠ 0 := (mem_morseRegularLocus_iff.1 y.property).2
  have hgnz : ‖mgradient I f (y : M)‖ ≠ 0 := norm_ne_zero_iff.mpr (mt mgradient_eq_zero_iff.1 hy)
  rw [morseRegLorentzMetric_apply, tangentSpaceOpenEquiv_morseUnitGradField,
    morseUnitGradField_apply, map_smul, smul_apply, smul_eq_mul,
    morseLorentzianBilin_apply_mgradient_left, mvfderiv_morseRegPot_apply]
  field_simp [hgnz]

theorem morseRegLorentzMetric_morseUnitGradField_self {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    {ζ : ℝ} (hζ : 1 < ζ) (y : MorseRegularLocus I f hf) :
    morseRegLorentzMetric I f (hf := hf) ζ hζ y
        (morseUnitGradField I (f ∘ Subtype.val) y) (morseUnitGradField I (f ∘ Subtype.val) y) =
      1 - ζ := by
  rw [morseRegLorentzMetric_morseUnitGradField_left hζ,
    mvfderiv_morseUnitGradField (mvfderiv_morseRegPot_ne_zero y), mul_one]

/-- **Vanishing of self-covariant derivative `∇_X X = 0`.** For the Morse Lorentzian metric
`g_{f,ζ}` (`ζ > 1`) on `MorseRegularLocus I f hf`, the normalized gradient field
`X = ‖∇ f‖⁻² • ∇ f` is self-parallel: `(∇_X X)(x) = 0` at every regular point `x`. -/
theorem leviCivitaConnection_morseUnitGradField_self {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    {ζ : ℝ} (hζ : 1 < ζ) (x : MorseRegularLocus I f hf) :
    (morseRegLorentzMetric I f (hf := hf) ζ hζ).leviCivitaConnection
        (morseUnitGradField I (f ∘ Subtype.val)) x
        (morseUnitGradField I (f ∘ Subtype.val) x) = 0 := by
  let g := morseRegLorentzMetric I f (hf := hf) ζ hζ
  let f₀ : MorseRegularLocus I f hf → ℝ := f ∘ Subtype.val
  let X : Π y : MorseRegularLocus I f hf, TangentSpace I y := morseUnitGradField I f₀
  have hX_sm : ContMDiff I I.tangent ∞ (T% X) := contMDiff_morseUnitGradField_regularLocus hf
  have hX : MDiffAt (T% X) x := (hX_sm x).mdifferentiableAt (by simp)
  apply g.injective_apply_mdifferentiableAt_vectorField x
  ext Z hZ
  change g x (g.leviCivitaConnection X x (X x)) (Z x) = g x 0 (Z x)
  rw [map_zero, zero_apply]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [mul_zero, g.two_apply_leviCivitaConnection_eq_koszul hX hX hZ, g.koszul_apply]
  have hf₀_sm : ContMDiff I 𝓘(ℝ) ∞ f₀ := hf.comp contMDiff_subtypeVal
  have hconst_XX : (fun y ↦ g y (X y) (X y)) = fun _ ↦ 1 - ζ :=
    funext (morseRegLorentzMetric_morseUnitGradField_self hζ)
  have hderiv_XX : mvfderiv I (fun y ↦ g y (X y) (X y)) x (Z x) = 0 := by
    rw [hconst_XX, mvfderiv_const, zero_apply]
  have hconst_fX : (fun y ↦ mvfderiv I f₀ y (X y)) = fun _ ↦ 1 :=
    funext fun y ↦ mvfderiv_morseUnitGradField (mvfderiv_morseRegPot_ne_zero y)
  have hderiv_fX : mvfderiv I (fun y ↦ mvfderiv I f₀ y (X y)) x (Z x) = 0 := by
    rw [hconst_fX, mvfderiv_const, zero_apply]
  have hbracket : mvfderiv I f₀ x (VectorField.mlieBracket I X Z x) =
      mvfderiv I (fun y ↦ mvfderiv I f₀ y (Z y)) x (X x) := by
    let df₀ : RoughForm I (MorseRegularLocus I f hf) ℝ 1 := mextDeriv (RoughForm.ofFunction I f₀)
    have hdf₀_sm : IsSmoothForm I (∞ : ℕ∞ω) df₀ :=
      isSmoothForm_mextDeriv ((isSmoothForm_ofFunction_iff (n := ∞)).2 hf₀_sm) (by simp)
    have hdf₀_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (df₀ y)) x :=
      (hdf₀_sm.contMDiff x).mdifferentiableAt (by simp)
    have hdd : mextDeriv df₀ = 0 := mextDeriv_mextDeriv_ofFunction (hf₀_sm.of_le (by simp))
    have hcartan := mextDeriv_apply_one hdf₀_md hX hZ
    rw [hdd] at hcartan
    have h0 : (0 : RoughForm I (MorseRegularLocus I f hf) ℝ 2) x ![X x, Z x] = 0 := rfl
    have hev1 : (fun y ↦ df₀ y ![Z y]) = fun y ↦ mvfderiv I f₀ y (Z y) := by
      funext y
      simp only [df₀, mextDeriv_ofFunction_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply]; rfl
    have hev2 : (fun y ↦ df₀ y ![X y]) = fun y ↦ mvfderiv I f₀ y (X y) := by
      funext y
      simp only [df₀, mextDeriv_ofFunction_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply]; rfl
    have h3 : df₀ x ![VectorField.mlieBracket I X Z x] =
        mvfderiv I f₀ x (VectorField.mlieBracket I X Z x) := by
      simp only [df₀, mextDeriv_ofFunction_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply]; rfl
    rw [h0, hev1, hev2, h3, hderiv_fX, sub_zero] at hcartan
    linarith
  have h1 : (fun y ↦ g y (X y) (Z y)) = fun y ↦ (1 - ζ) * mvfderiv I f₀ y (Z y) :=
    funext fun y ↦ morseRegLorentzMetric_morseUnitGradField_left hζ y (Z y)
  have h2 : (fun y ↦ g y (Z y) (X y)) = fun y ↦ (1 - ζ) * mvfderiv I f₀ y (Z y) :=
    funext fun y ↦ by rw [g.apply_comm, morseRegLorentzMetric_morseUnitGradField_left hζ]
  have hderiv_12 : mvfderiv I (fun y ↦ (1 - ζ) * mvfderiv I f₀ y (Z y)) x (X x) =
      (1 - ζ) * mvfderiv I (fun y ↦ mvfderiv I f₀ y (Z y)) x (X x) := by
    rw [show (fun y ↦ (1 - ζ) * mvfderiv I f₀ y (Z y)) = (1 - ζ) • fun y ↦ mvfderiv I f₀ y (Z y)
        from rfl, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  have h5 : g x (VectorField.mlieBracket I X Z x) (X x) =
      (1 - ζ) * mvfderiv I f₀ x (VectorField.mlieBracket I X Z x) := by
    rw [g.apply_comm, morseRegLorentzMetric_morseUnitGradField_left hζ]
  rw [h1, h2, hderiv_12, hderiv_XX, VectorField.mlieBracket_self, Pi.zero_apply,
    map_zero, zero_apply, h5, hbracket]
  ring

/-- **Geodesicity of normalized gradient curves (from `C²` velocity).** Any `C²` curve `γ` in
`MorseRegularLocus I f hf` on a `UniqueDiffOn` set `s` whose velocity satisfies
`γ'(t) = ‖∇ f(γ t)‖⁻² • ∇ f(γ t)` on `s` is a timelike pseudo-Riemannian geodesic of
`morseRegLorentzMetric I f ζ hζ` with constant metric pairing `1 - ζ`. -/
theorem isPseudoGeodesicCurveOn_of_morseUnitGradField {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    {ζ : ℝ} (hζ : 1 < ζ) {γ : ℝ → MorseRegularLocus I f hf} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hvel : ∀ t ∈ s, curveVelocityWithin I γ s t =
      morseUnitGradField (M := MorseRegularLocus I f hf) I (f ∘ Subtype.val) (γ t)) :
    (morseRegLorentzMetric I f (hf := hf) ζ hζ).leviCivitaConnection.IsGeodesicOn γ s ∧
      ∀ t ∈ s, morseRegLorentzMetric I f (hf := hf) ζ hζ (γ t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 1 - ζ := by
  let g := morseRegLorentzMetric I f (hf := hf) ζ hζ
  let X := morseUnitGradField (M := MorseRegularLocus I f hf) I (f ∘ Subtype.val)
  have hX_sm : ContMDiff I I.tangent ∞ (T% X) := contMDiff_morseUnitGradField_regularLocus hf
  refine ⟨⟨hs, hγ, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hcongr : curveVelocityWithin I γ s =ᶠ[𝓝[s] t] fun r ↦ X (γ r) :=
      eventually_nhdsWithin_of_forall fun r hr ↦ hvel r hr
    rw [accelerationWithin_def,
      alongCurveWithin_congr g.leviCivitaConnection γ _ hcongr (hvel t ht),
      alongCurveWithin_pullback_curveVelocityWithin g.leviCivitaConnection γ X
        (hs t ht) ((hγ t ht).mdifferentiableWithinAt (by norm_num))
        ((hX_sm (γ t)).mdifferentiableAt (by simp)),
      hvel t ht]
    exact leviCivitaConnection_morseUnitGradField_self hζ (γ t)
  · rw [hvel t ht]
    exact morseRegLorentzMetric_morseUnitGradField_self hζ (γ t)

/-- **Geodesicity of integral curves of `morseUnitGradField`.** Every integral curve `γ` of
`morseUnitGradField` on an open set `s ⊆ ℝ` is automatically smooth (`C^∞`, hence `C²`), and is a
timelike pseudo-Riemannian geodesic of `morseRegLorentzMetric I f ζ hζ` with constant metric
pairing `1 - ζ`. -/
theorem isPseudoGeodesicCurveOn_of_isMIntegralCurveOn_morseUnitGradField
    {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f} {ζ : ℝ} (hζ : 1 < ζ)
    {γ : ℝ → MorseRegularLocus I f hf} {s : Set ℝ} (hs : IsOpen s)
    (hint : IsMIntegralCurveOn γ
      (morseUnitGradField (M := MorseRegularLocus I f hf) I (f ∘ Subtype.val)) s) :
    (morseRegLorentzMetric I f (hf := hf) ζ hζ).leviCivitaConnection.IsGeodesicOn γ s ∧
      ∀ t ∈ s, morseRegLorentzMetric I f (hf := hf) ζ hζ (γ t)
        (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 1 - ζ := by
  let X := morseUnitGradField (M := MorseRegularLocus I f hf) I (f ∘ Subtype.val)
  have hX_sm : ContMDiff I I.tangent ∞ (T% X) := contMDiff_morseUnitGradField_regularLocus hf
  have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := by
    let _ : IsManifold I ((2 : ℕ) + 1 : ℕ) (MorseRegularLocus I f hf) :=
      IsManifold.of_le (n := ∞) (by simp)
    exact (contMDiffOn_succ_of_isMIntegralCurveOn 2 hint
      (fun t _ ↦ I.isInteriorPoint_iff_isInteriorPoint_val.2
        (mem_morseRegularLocus_iff.1 (γ t).property).1)
      (fun _ _ ↦ (hX_sm.of_le (by simp)).contMDiffAt)).of_le (by norm_cast)
  refine isPseudoGeodesicCurveOn_of_morseUnitGradField hζ hs.uniqueDiffOn hγ2 fun t ht ↦ ?_
  exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
    ((hint t ht).hasMFDerivAt (hs.mem_nhds ht)).hasMFDerivWithinAt (hs.uniqueDiffOn t ht)

end GeodesicFlow

end Lorentzian

end
