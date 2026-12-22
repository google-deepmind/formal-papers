/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Real Periodic Sobolev Spaces on `AddCircle L`

This module builds the one-dimensional real periodic `L²` and integer-order Sobolev spaces
`H^m_per([0, L])` on the circle `AddCircle L` of period `L > 0`, bridged to the complex
Fourier-coefficient Sobolev hierarchy `TauCeti.CircleSobolev` via conjugate-symmetric Fourier
coefficients.

## Main declarations

* **Real periodic `L²` infrastructure**:
  `AddCircle.liftContinuous`, `AddCircle.liftRealL2`, `AddCircle.inner_liftRealL2`,
  `AddCircle.norm_sq_liftRealL2`, `AddCircle.mulContL2`, `AddCircle.translateRealL2`,
  `AddCircle.reflectRealL2`, `AddCircle.realL2ToCircleSobolev0`,
  `AddCircle.circleSobolev0ToRealL2`, `AddCircle.not_finiteDimensional_realL2`.
* **Real periodic Sobolev spaces `H^m_per([0, L])`**:
  `AddCircle.MemPeriodicH`, `AddCircle.periodicIterDeriv`, `AddCircle.PeriodicH`,
  `AddCircle.PeriodicH.deriv`, `AddCircle.periodicHZeroEquiv`, `AddCircle.PeriodicH.toL2`,
  `AddCircle.PeriodicH.toLower`, `AddCircle.PeriodicH.derivCLM`,
  `AddCircle.PeriodicH.toCircleSobolev`, `AddCircle.periodicH2Submodule`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real Topology

namespace AddCircle

/-! ### 1. Real periodic `L²` helpers and Fourier bridge -/

section RealL2

/-- Lift a continuous `L`-periodic real function `f : ℝ → ℝ` to a continuous map on
`AddCircle L`. -/
def liftContinuous (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L) :
    C(AddCircle L, ℝ) :=
  ⟨hper.lift, continuous_coinduced_dom.2 hf⟩

@[simp, grind =]
theorem liftContinuous_coe (L : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) (x : ℝ) :
    liftContinuous L hf hper (x : AddCircle L) = f x :=
  hper.lift_coe x

variable (L : ℝ) [hL : Fact (0 < L)]

/-- Lift a continuous `L`-periodic real function `f : ℝ → ℝ` to the real `L²` space
`Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def liftRealL2 {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  ContinuousMap.toLp 2 volume ℝ (liftContinuous L hf hper)

theorem coeFn_liftRealL2 {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L) :
    (liftRealL2 L hf hper : AddCircle L → ℝ) =ᵐ[volume] liftContinuous L hf hper :=
  ContinuousMap.coeFn_toLp volume (liftContinuous L hf hper)

/-- The `L²` inner product of two lifted continuous `L`-periodic real functions equals their
interval integral over `[0, L]`. -/
theorem inner_liftRealL2 {f g : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L)
    (hg : Continuous g) (hper_g : Function.Periodic g L) :
    ⟪liftRealL2 L hf hper, liftRealL2 L hg hper_g⟫_ℝ = ∫ x in (0 : ℝ)..L, f x * g x := by
  rw [L2.inner_def]
  have hae :
      (fun x : AddCircle L ↦ ⟪liftRealL2 L hf hper x, liftRealL2 L hg hper_g x⟫_ℝ) =ᵐ[volume]
        fun x : AddCircle L ↦ liftContinuous L hf hper x * liftContinuous L hg hper_g x := by
    filter_upwards [coeFn_liftRealL2 L hf hper, coeFn_liftRealL2 L hg hper_g] with x hfx hgx
    rw [hfx, hgx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm]
  rw [integral_congr_ae hae, ← AddCircle.intervalIntegral_preimage L 0, zero_add]
  simp only [liftContinuous_coe]

/-- The squared `L²` norm of a lifted continuous `L`-periodic real function equals
`∫₀ᴸ f(x)² dx`. -/
theorem norm_sq_liftRealL2 {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L) :
    ‖liftRealL2 L hf hper‖ ^ 2 = ∫ x in (0 : ℝ)..L, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_liftRealL2]
  simp_rw [sq]

/-- Pointwise multiplication on `Lp ℝ 2 (volume : Measure (AddCircle L))` by a continuous function
`Q : C(AddCircle L, ℝ)`. -/
def mulContL2 (Q : C(AddCircle L, ℝ)) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL volume ∞ 2 2
    (ContinuousMap.toLp ∞ volume ℝ Q)

theorem coeFn_mulContL2 (Q : C(AddCircle L, ℝ))
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    mulContL2 L Q u =ᵐ[volume] fun x ↦ Q x * u x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ volume ℝ Q) u,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) volume Q] with x hx hQ
  have hx' : ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL volume ∞ 2 2
      (ContinuousMap.toLp ∞ volume ℝ Q) u) x =
      (ContinuousMap.toLp ∞ volume ℝ Q : AddCircle L → ℝ) x * u x := hx
  exact hx'.trans (by rw [hQ])

/-- On continuous `L`-periodic lifts, `mulContL2` acts by pointwise multiplication. -/
@[simp, grind =]
theorem mulContL2_liftRealL2 (Q : C(AddCircle L, ℝ)) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) :
    mulContL2 L Q (liftRealL2 L hf hper) =
      liftRealL2 L ((Q.continuous.comp (AddCircle.continuous_mk' L)).mul hf)
        (fun x ↦ by simp [hper x]) := by
  apply Lp.ext
  filter_upwards [coeFn_mulContL2 L Q (liftRealL2 L hf hper), coeFn_liftRealL2 L hf hper,
    coeFn_liftRealL2 L ((Q.continuous.comp (AddCircle.continuous_mk' L)).mul hf)
      (fun x ↦ by simp [hper x])] with x hmul h₁ h₂
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [hmul, h₁, h₂, liftContinuous_coe]
  exact (liftContinuous_coe L ((Q.continuous.comp (AddCircle.continuous_mk' L)).mul hf)
    (fun x ↦ by simp [hper x]) y).symm

@[simp]
theorem mulContL2_toLp (Q f : C(AddCircle L, ℝ)) :
    mulContL2 L Q (ContinuousMap.toLp 2 volume ℝ f) = ContinuousMap.toLp 2 volume ℝ (Q * f) := by
  apply Lp.ext
  filter_upwards [coeFn_mulContL2 L Q (ContinuousMap.toLp 2 volume ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (Q * f)] with x hmul hf hQf
  rw [hmul, hf, hQf, mul_apply]

/-- Pointwise multiplication by a real continuous function `Q` is symmetric on real `L²`. -/
theorem inner_mulContL2_left (Q : C(AddCircle L, ℝ))
    (u v : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ⟪mulContL2 L Q u, v⟫_ℝ = ⟪u, mulContL2 L Q v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulContL2 L Q u, coeFn_mulContL2 L Q v] with x hu hv
  simp only [hu, hv, RCLike.inner_apply, conj_trivial]
  ring

/-- Pointwise multiplication by `Q` has `L²` operator norm at most `‖Q‖`. -/
theorem norm_mulContL2_apply_le (Q : C(AddCircle L, ℝ))
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ‖mulContL2 L Q u‖ ≤ ‖Q‖ * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ((coeFn_mulContL2 L Q u).mono fun x hx ↦ ?_)
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (Q.norm_coe_le_norm x) (norm_nonneg _)

/-- The operator norm of `mulContL2 L Q` is bounded by the uniform norm `‖Q‖`. -/
theorem norm_mulContL2_le (Q : C(AddCircle L, ℝ)) : ‖mulContL2 L Q‖ ≤ ‖Q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) (norm_mulContL2_apply_le L Q)

/-- Right translation by `r : AddCircle L` preserves Lebesgue volume on `AddCircle L`. -/
theorem measurePreserving_add_right_circle (r : AddCircle L) :
    MeasurePreserving (fun x : AddCircle L ↦ x + r) volume volume := by
  have h1 : MeasurePreserving (fun x : AddCircle L ↦ x + r)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    measurePreserving_add_right AddCircle.haarAddCircle r
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact ⟨h1.measurable, by rw [Measure.map_smul _ h1.measurable.aemeasurable, h1.map_eq]⟩

/-- Right subtraction by `r : AddCircle L` preserves Lebesgue volume on `AddCircle L`. -/
theorem measurePreserving_sub_right_circle (r : AddCircle L) :
    MeasurePreserving (fun x : AddCircle L ↦ x - r) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right_circle L (-r)

private theorem measurePreserving_neg_circle :
    MeasurePreserving (Neg.neg : AddCircle L → AddCircle L) volume volume := by
  have h1 : MeasurePreserving (Neg.neg : AddCircle L → AddCircle L)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    Measure.measurePreserving_neg AddCircle.haarAddCircle
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact ⟨h1.measurable, by rw [Measure.map_smul _ h1.measurable.aemeasurable, h1.map_eq]⟩

/-- Unitary translation `u ↦ u(· - r)` on `Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def translateRealL2 (r : ℝ) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ (fun x : AddCircle L ↦ x - (r : AddCircle L))
    (measurePreserving_sub_right_circle L (r : AddCircle L))
  invFun := Lp.compMeasurePreserving (fun x : AddCircle L ↦ x + (r : AddCircle L))
    (measurePreserving_add_right_circle L (r : AddCircle L))
  left_inv u := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = u
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply u
    ext x
    exact add_sub_cancel_right x _
  right_inv u := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = u
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply u
    ext x
    exact sub_add_cancel x _
  norm_map' u := Lp.norm_compMeasurePreserving u _

theorem coeFn_translateRealL2 (r : ℝ) (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    translateRealL2 L r u =ᵐ[volume] fun x ↦ u (x - (r : AddCircle L)) :=
  Lp.coeFn_compMeasurePreserving u _

/-- Translation on `liftRealL2` shifts the underlying periodic function by `-r`. -/
@[simp, grind =]
theorem translateRealL2_liftRealL2 (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) :
    translateRealL2 L r (liftRealL2 L hf hper) =
      liftRealL2 L (hf.comp (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ r)))
        (fun x ↦ by
          change f (x + L - r) = f (x - r)
          rw [add_sub_right_comm]
          exact hper (x - r)) := by
  have hper' : Function.Periodic (f ∘ fun x : ℝ ↦ x - r) L := fun x ↦ by
    change f (x + L - r) = f (x - r)
    rw [add_sub_right_comm]
    exact hper (x - r)
  have hf' : Continuous (f ∘ fun x : ℝ ↦ x - r) :=
    hf.comp (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ r))
  change translateRealL2 L r (liftRealL2 L hf hper) = liftRealL2 L hf' hper'
  apply Lp.ext
  have hmp := measurePreserving_sub_right_circle L (r : AddCircle L)
  filter_upwards [coeFn_translateRealL2 L r (liftRealL2 L hf hper),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_liftRealL2 L hf hper),
    coeFn_liftRealL2 L hf' hper'] with x h₁ h₂ h₃
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [h₁]
  have h₂' : (liftRealL2 L hf hper) ((y : AddCircle L) - (r : AddCircle L)) =
      liftContinuous L hf hper ((y : AddCircle L) - (r : AddCircle L)) := h₂
  rw [h₂', h₃, ← AddCircle.coe_sub]
  simp only [liftContinuous_coe, Function.comp_apply]

/-- Unitary reflection `u ↦ u(- ·)` on `Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def reflectRealL2 :
    Lp ℝ 2 (volume : Measure (AddCircle L)) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) where
  toLinearMap := Lp.compMeasurePreservingₗ ℝ Neg.neg (measurePreserving_neg_circle L)
  invFun := Lp.compMeasurePreserving Neg.neg (measurePreserving_neg_circle L)
  left_inv u := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = u
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply u
    ext x
    exact neg_neg x
  right_inv u := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = u
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply u
    ext x
    exact neg_neg x
  norm_map' u := Lp.norm_compMeasurePreserving u _

theorem coeFn_reflectRealL2 (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    reflectRealL2 L u =ᵐ[volume] fun x ↦ u (-x) :=
  Lp.coeFn_compMeasurePreserving u _

/-- Reflection on `liftRealL2` negates the argument of the periodic function. -/
@[simp, grind =]
theorem reflectRealL2_liftRealL2 {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f L) :
    reflectRealL2 L (liftRealL2 L hf hper) =
      liftRealL2 L (hf.comp continuous_neg)
        (fun x ↦ by simpa [neg_add_eq_sub] using (hper (-x - L)).symm) := by
  apply Lp.ext
  have hmp := measurePreserving_neg_circle L
  filter_upwards [coeFn_reflectRealL2 L (liftRealL2 L hf hper),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_liftRealL2 L hf hper),
    coeFn_liftRealL2 L (hf.comp continuous_neg)
      (fun x ↦ by simpa [neg_add_eq_sub] using (hper (-x - L)).symm)] with x h₁ h₂ h₃
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [h₁]
  have h₂' : (liftRealL2 L hf hper) (-(y : AddCircle L)) =
      liftContinuous L hf hper (-(y : AddCircle L)) := h₂
  rw [h₂', h₃, ← AddCircle.coe_neg, liftContinuous_coe]
  exact (liftContinuous_coe L (hf.comp continuous_neg)
    (fun x ↦ by simpa [neg_add_eq_sub] using (hper (-x - L)).symm) y).symm

/-- Reflection on `Lp ℝ 2 (volume : Measure (AddCircle L))` is an involution. -/
@[simp, grind =]
theorem reflectRealL2_reflectRealL2 (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    reflectRealL2 L (reflectRealL2 L u) = u :=
  (reflectRealL2 L).left_inv u

theorem reflectRealL2_symm : (reflectRealL2 L).symm = reflectRealL2 L :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Rescaling between `volume` and normalized Haar measure on `Lp ℝ 2 (AddCircle L)`. -/
def volumeToHaarL2 :
    Lp ℝ 2 (volume : Measure (AddCircle L)) ≃L[ℝ]
      Lp ℝ 2 (AddCircle.haarAddCircle (T := L)) :=
  Lp.compEquivOfMapLeSmul ℝ
    aemeasurable_id
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hL.out).ne')
    (by
      rw [Measure.map_id]
      exact (AddCircle.haarAddCircle_eq_smul_volume (T := L)).le)
    aemeasurable_id
    ENNReal.ofReal_ne_top
    (by
      rw [Measure.map_id]
      exact (AddCircle.volume_eq_smul_haarAddCircle (T := L)).le)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem coeFn_volumeToHaarL2 (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (volumeToHaarL2 L u : AddCircle L → ℝ) =ᵐ[AddCircle.haarAddCircle] u := by
  have h := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (E := ℝ) (p := 2) (f := id)
    (μ := AddCircle.haarAddCircle (T := L)) (ν := (volume : Measure (AddCircle L)))
    aemeasurable_id (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hL.out).ne')
    (by rw [Measure.map_id]; exact (AddCircle.haarAddCircle_eq_smul_volume (T := L)).le) u
  simpa only [volumeToHaarL2, Lp.compEquivOfMapLeSmul_apply, Function.comp_id] using h

private theorem coeFn_volumeToHaarL2_symm
    (v : Lp ℝ 2 (AddCircle.haarAddCircle (T := L))) :
    ((volumeToHaarL2 L).symm v : AddCircle L → ℝ) =ᵐ[volume] v := by
  have h := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (E := ℝ) (p := 2) (f := id)
    (μ := (volume : Measure (AddCircle L))) (ν := AddCircle.haarAddCircle (T := L))
    aemeasurable_id ENNReal.ofReal_ne_top
    (by rw [Measure.map_id]; exact (AddCircle.volume_eq_smul_haarAddCircle (T := L)).le) v
  simpa only [volumeToHaarL2, Lp.compEquivOfMapLeSmul_symm_apply, Function.comp_id] using h

/-- Real-linear embedding of `Lp ℝ 2 (volume : Measure (AddCircle L))` into the complex
Fourier-coefficient space `TauCeti.CircleSobolev 0 ℂ`. -/
def realL2ToCircleSobolev0 :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] TauCeti.CircleSobolev 0 ℂ :=
  ((TauCeti.CircleSobolev.toLpₗᵢ L).symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
    ∘L (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle) ∘L (volumeToHaarL2 L : _ →L[ℝ] _)

private theorem coeFn_toLpₗᵢ_realL2ToCircleSobolev0
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    (TauCeti.CircleSobolev.toLpₗᵢ L (realL2ToCircleSobolev0 L u) : AddCircle L → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun x ↦ (u x : ℂ) := by
  have h1 : TauCeti.CircleSobolev.toLpₗᵢ L (realL2ToCircleSobolev0 L u) =
      Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle (volumeToHaarL2 L u) :=
    (TauCeti.CircleSobolev.toLpₗᵢ L).apply_symm_apply _
  rw [h1]
  have hclm : (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle (volumeToHaarL2 L u) :
      AddCircle L → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ Complex.ofRealCLM ((volumeToHaarL2 L u) x) :=
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := AddCircle.haarAddCircle (T := L))
      (volumeToHaarL2 L u)
  filter_upwards [hclm, coeFn_volumeToHaarL2 L u] with x hx₁ hx₂
  exact hx₁.trans (by rw [Complex.ofRealCLM_apply, hx₂])

/-- The `n`-th coefficient of `realL2ToCircleSobolev0 L u` is the normalized complex Fourier
coefficient of `u`. -/
theorem coeff_realL2ToCircleSobolev0 (u : Lp ℝ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    (realL2ToCircleSobolev0 L u).coeff n = fourierCoeff (fun x : AddCircle L ↦ (u x : ℂ)) n := by
  rw [← TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ L]
  exact congrFun (fourierCoeff_congr_ae (coeFn_toLpₗᵢ_realL2ToCircleSobolev0 L u)) n

@[simp]
theorem coeff_realL2ToCircleSobolev0_toLp (f : C(AddCircle L, ℝ)) (n : ℤ) :
    (realL2ToCircleSobolev0 L (ContinuousMap.toLp 2 volume ℝ f)).coeff n =
      fourierCoeff (fun x : AddCircle L ↦ (f x : ℂ)) n := by
  rw [coeff_realL2ToCircleSobolev0]
  refine congrFun (fourierCoeff_congr_ae ?_) n
  have hae : (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ f : AddCircle L → ℝ)
      =ᵐ[AddCircle.haarAddCircle] f := by
    have h0 : (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ f : AddCircle L → ℝ)
        =ᵐ[ENNReal.ofReal L • AddCircle.haarAddCircle] f := by
      rw [← AddCircle.volume_eq_smul_haarAddCircle]
      exact ContinuousMap.coeFn_toLp volume f
    exact (Measure.ae_ennreal_smul_measure_iff
      (p := fun x ↦ (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ f :
        AddCircle L → ℝ) x = f x)
      (ENNReal.ofReal_pos.2 hL.out).ne').1 h0
  exact hae.mono fun x hx ↦ congrArg Complex.ofReal hx

/-- **Parseval's identity** for real periodic `L²([0, L])`:
`‖u‖² = L * ‖realL2ToCircleSobolev0 L u‖²`. -/
theorem norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ‖u‖ ^ 2 = L * ‖realL2ToCircleSobolev0 L u‖ ^ 2 := by
  have h1 : ‖realL2ToCircleSobolev0 L u‖ ^ 2 =
      ∫ x : AddCircle L, ‖(u x : ℂ)‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← (TauCeti.CircleSobolev.toLpₗᵢ L).norm_map]
    set f := TauCeti.CircleSobolev.toLpₗᵢ L (realL2ToCircleSobolev0 L u)
    have hre : ‖f‖ ^ 2 = (∫ x : AddCircle L, ⟪f x, f x⟫_ℂ ∂AddCircle.haarAddCircle).re := by
      rw [← L2.inner_def, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre]
    have hae : (fun x : AddCircle L ↦ ⟪f x, f x⟫_ℂ)
        =ᵐ[AddCircle.haarAddCircle] fun x : AddCircle L ↦ ((‖(u x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [coeFn_toLpₗᵢ_realL2ToCircleSobolev0 L u] with x hx
      rw [show f x = (u x : ℂ) from hx, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]
  have h2 : ‖u‖ ^ 2 = ∫ x : AddCircle L, (u x) ^ 2 ∂volume := by
    have hinner := L2.inner_def (𝕜 := ℝ) u u
    rw [real_inner_self_eq_norm_sq] at hinner
    rw [hinner]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ⟪u x, u x⟫_ℝ = u x ^ 2
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hv : ∫ x : AddCircle L, (u x) ^ 2 ∂volume =
      L * ∫ x : AddCircle L, (u x) ^ 2 ∂AddCircle.haarAddCircle := by
    calc ∫ x : AddCircle L, (u x) ^ 2 ∂volume
        = ∫ x : AddCircle L, (u x) ^ 2 ∂(ENNReal.ofReal L • AddCircle.haarAddCircle) := by
            rw [← AddCircle.volume_eq_smul_haarAddCircle]
      _ = L * ∫ x : AddCircle L, (u x) ^ 2 ∂AddCircle.haarAddCircle := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal hL.out.le, smul_eq_mul]
  rw [h2, hv, h1]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Polarized Parseval identity between the real `L²` inner product and the real part of the
complex `CircleSobolev 0` inner product. -/
theorem inner_eq_mul_re_inner_realL2ToCircleSobolev0
    (u v : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ⟪u, v⟫_ℝ = L * (⟪realL2ToCircleSobolev0 L u, realL2ToCircleSobolev0 L v⟫_ℂ).re := by
  have hsum := norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0 L (u + v)
  have hu := norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0 L u
  have hv := norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0 L v
  rw [map_add, norm_add_sq_real, norm_add_sq (𝕜 := ℂ)] at hsum
  simp only [RCLike.re_to_complex] at hsum
  linarith

/-- **Conjugate symmetry** of the Fourier coefficients of a real `L²` function. -/
@[simp, grind =]
theorem coeff_realL2ToCircleSobolev0_neg
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    (realL2ToCircleSobolev0 L u).coeff (-n) =
      starRingEnd ℂ ((realL2ToCircleSobolev0 L u).coeff n) := by
  set f := TauCeti.CircleSobolev.toLpₗᵢ L (realL2ToCircleSobolev0 L u)
  have hstar : star f = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star f, coeFn_toLpₗᵢ_realL2ToCircleSobolev0 L u] with x hx₁ hx₂
    rw [hx₁, Pi.star_apply, hx₂, RCLike.star_def, Complex.conj_ofReal]
  have h := Lp.fourierCoeff_star f (-n)
  rw [hstar, neg_neg, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ L,
    TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ L] at h
  exact h

/-- Real-part retraction `TauCeti.CircleSobolev 0 ℂ →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L))`,
inverting `realL2ToCircleSobolev0 L` on conjugate-symmetric Fourier sequences. -/
def circleSobolev0ToRealL2 :
    TauCeti.CircleSobolev 0 ℂ →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  ((volumeToHaarL2 L).symm : _ →L[ℝ] _) ∘L
    (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle) ∘L
    ((TauCeti.CircleSobolev.toLpₗᵢ L).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

private theorem coeFn_circleSobolev0ToRealL2 (a : TauCeti.CircleSobolev 0 ℂ) :
    (circleSobolev0ToRealL2 L a : AddCircle L → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (TauCeti.CircleSobolev.toLpₗᵢ L a x).re := by
  have hae : (circleSobolev0ToRealL2 L a : AddCircle L → ℝ) =ᵐ[AddCircle.haarAddCircle]
      (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (TauCeti.CircleSobolev.toLpₗᵢ L a) :
        AddCircle L → ℝ) := by
    have h0 : ((volumeToHaarL2 L).symm
        (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (TauCeti.CircleSobolev.toLpₗᵢ L a)) :
        AddCircle L → ℝ) =ᵐ[ENNReal.ofReal L • AddCircle.haarAddCircle]
        (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (TauCeti.CircleSobolev.toLpₗᵢ L a) :
          AddCircle L → ℝ) := by
      rw [← AddCircle.volume_eq_smul_haarAddCircle (T := L)]
      exact coeFn_volumeToHaarL2_symm L _
    exact (Measure.ae_ennreal_smul_measure_iff
      (p := fun x ↦ ((volumeToHaarL2 L).symm
        (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (TauCeti.CircleSobolev.toLpₗᵢ L a)) :
        AddCircle L → ℝ) x =
        (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (TauCeti.CircleSobolev.toLpₗᵢ L a) :
          AddCircle L → ℝ) x)
      (ENNReal.ofReal_pos.2 hL.out).ne').1 h0
  have hcomp : (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (TauCeti.CircleSobolev.toLpₗᵢ L a) :
      AddCircle L → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ Complex.reCLM ((TauCeti.CircleSobolev.toLpₗᵢ L a) x) :=
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := AddCircle.haarAddCircle (T := L))
      (TauCeti.CircleSobolev.toLpₗᵢ L a)
  filter_upwards [hae, hcomp] with x hx₁ hx₂
  exact hx₁.trans hx₂

/-- `circleSobolev0ToRealL2 L` is a left inverse to `realL2ToCircleSobolev0 L`. -/
@[simp, grind =]
theorem circleSobolev0ToRealL2_realL2ToCircleSobolev0
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    circleSobolev0ToRealL2 L (realL2ToCircleSobolev0 L u) = u := by
  apply Lp.ext
  have hae : (circleSobolev0ToRealL2 L (realL2ToCircleSobolev0 L u) : AddCircle L → ℝ)
      =ᵐ[AddCircle.haarAddCircle] u := by
    filter_upwards [coeFn_circleSobolev0ToRealL2 L (realL2ToCircleSobolev0 L u),
      coeFn_toLpₗᵢ_realL2ToCircleSobolev0 L u] with x hx₁ hx₂
    rw [hx₁, hx₂, Complex.ofReal_re]
  have hae' : (circleSobolev0ToRealL2 L (realL2ToCircleSobolev0 L u) : AddCircle L → ℝ)
      =ᵐ[ENNReal.ofReal L • AddCircle.haarAddCircle] u :=
    (Measure.ae_ennreal_smul_measure_iff
      (p := fun x ↦ (circleSobolev0ToRealL2 L (realL2ToCircleSobolev0 L u) :
        AddCircle L → ℝ) x = u x)
      (ENNReal.ofReal_pos.2 hL.out).ne').2 hae
  rwa [← AddCircle.volume_eq_smul_haarAddCircle (T := L)] at hae'

theorem realL2ToCircleSobolev0_injective :
    Function.Injective (realL2ToCircleSobolev0 L) :=
  Function.LeftInverse.injective (circleSobolev0ToRealL2_realL2ToCircleSobolev0 L)

/-- Every conjugate-symmetric `a : TauCeti.CircleSobolev 0 ℂ` is mapped back to itself by
`realL2ToCircleSobolev0 L ∘ circleSobolev0ToRealL2 L`. -/
theorem realL2ToCircleSobolev0_circleSobolev0ToRealL2 {a : TauCeti.CircleSobolev 0 ℂ}
    (ha : ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n)) :
    realL2ToCircleSobolev0 L (circleSobolev0ToRealL2 L a) = a := by
  set f := TauCeti.CircleSobolev.toLpₗᵢ L a
  have hstar : star f = f := by
    refine fourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
    rw [fourierBasis_repr, fourierBasis_repr, Lp.fourierCoeff_star,
      TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ L,
      TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ L, ha n, RCLike.star_def, starRingEnd_self_apply]
  apply (TauCeti.CircleSobolev.toLpₗᵢ L).injective
  apply Lp.ext
  filter_upwards [coeFn_toLpₗᵢ_realL2ToCircleSobolev0 L (circleSobolev0ToRealL2 L a),
    coeFn_circleSobolev0ToRealL2 L a, Lp.coeFn_star f] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂]
  have hconj : starRingEnd ℂ (f x) = f x := by
    have hx₃' : (star f : Lp ℂ 2 AddCircle.haarAddCircle) x = star (f x) := hx₃
    rw [hstar] at hx₃'
    simpa [RCLike.star_def] using hx₃'.symm
  exact Complex.ext rfl (Complex.conj_eq_iff_im.1 hconj).symm

/-- **Characterization of real `L²` via conjugate-symmetric Fourier coefficients**: every
`a : TauCeti.CircleSobolev 0 ℂ` satisfying `a.coeff (-n) = conj (a.coeff n)` is the image of a
unique `u : Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
theorem existsUnique_realL2ToCircleSobolev0_eq {a : TauCeti.CircleSobolev 0 ℂ}
    (ha : ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n)) :
    ∃! u : Lp ℝ 2 (volume : Measure (AddCircle L)), realL2ToCircleSobolev0 L u = a :=
  ⟨circleSobolev0ToRealL2 L a, realL2ToCircleSobolev0_circleSobolev0ToRealL2 L ha,
    fun u hu ↦ by rw [← hu, circleSobolev0ToRealL2_realL2ToCircleSobolev0]⟩

/-- The real periodic `L²` space `Lp ℝ 2 (volume : Measure (AddCircle L))` is
infinite-dimensional. -/
theorem not_finiteDimensional_realL2 :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) := by
  let b : ℕ → TauCeti.CircleSobolev 0 ℂ := fun k ↦
    TauCeti.CircleSobolev.single ((k : ℤ) + 1) (1 : ℂ) +
      TauCeti.CircleSobolev.single (-((k : ℤ) + 1)) (1 : ℂ)
  have hb_symm (k : ℕ) (n : ℤ) : (b k).coeff (-n) = starRingEnd ℂ ((b k).coeff n) := by
    simp only [b, TauCeti.CircleSobolev.coeff_add, Pi.add_apply,
      TauCeti.CircleSobolev.coeff_single, Pi.single_apply]
    have hneg : ∀ m : ℤ, (-n = m ↔ n = -m) := fun m ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have e1 : (-n = (k : ℤ) + 1) ↔ (n = -((k : ℤ) + 1)) := hneg _
    have e2 : (-n = -((k : ℤ) + 1)) ↔ (n = (k : ℤ) + 1) := hneg _
    rw [add_comm (if -n = (k : ℤ) + 1 then (1 : ℂ) else 0)]
    simp only [e1, e2, map_add, apply_ite (starRingEnd ℂ), map_one, map_zero]
  let e : ℕ → Lp ℝ 2 (volume : Measure (AddCircle L)) := fun k ↦ circleSobolev0ToRealL2 L (b k)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hc m hm
    have hcoeff := congrArg (fun x : TauCeti.CircleSobolev 0 ℂ ↦ x.coeff ((m : ℤ) + 1))
      (by
        simpa [map_sum, map_smul, e, realL2ToCircleSobolev0_circleSobolev0ToRealL2 L (hb_symm _)]
          using congrArg (realL2ToCircleSobolev0 L) hc)
    simp only [TauCeti.CircleSobolev.coeff_zero, Pi.zero_apply,
      TauCeti.CircleSobolev.coeff_sum, Finset.sum_apply, TauCeti.CircleSobolev.coeff_real_smul,
      Pi.smul_apply, b, TauCeti.CircleSobolev.coeff_add, Pi.add_apply,
      TauCeti.CircleSobolev.coeff_single] at hcoeff
    have hsum : (∑ k ∈ s, c k • ((Pi.single ((k : ℤ) + 1) (1 : ℂ) : ℤ → ℂ) ((m : ℤ) + 1) +
        (Pi.single (-((k : ℤ) + 1)) (1 : ℂ) : ℤ → ℂ) ((m : ℤ) + 1))) = (c m : ℂ) := by
      rw [Finset.sum_eq_single m]
      · have hne : -((m : ℤ) + 1) ≠ (m : ℤ) + 1 := by omega
        have hsing1 : (Pi.single ((m : ℤ) + 1) (1 : ℂ) : ℤ → ℂ) ((m : ℤ) + 1) = 1 :=
          Pi.single_eq_same _ _
        have hsing2 : (Pi.single (-((m : ℤ) + 1)) (1 : ℂ) : ℤ → ℂ) ((m : ℤ) + 1) = 0 :=
          Pi.single_eq_of_ne hne.symm _
        rw [hsing1, hsing2, add_zero, Complex.real_smul, mul_one]
      · intro k _ hkm
        have h1 : (k : ℤ) + 1 ≠ (m : ℤ) + 1 := by omega
        have h2 : -((k : ℤ) + 1) ≠ (m : ℤ) + 1 := by omega
        have hsing1 : (Pi.single ((k : ℤ) + 1) (1 : ℂ) : ℤ → ℂ) ((m : ℤ) + 1) = 0 :=
          Pi.single_eq_of_ne h1.symm _
        have hsing2 : (Pi.single (-((k : ℤ) + 1)) (1 : ℂ) : ℤ → ℂ) ((m : ℤ) + 1) = 0 :=
          Pi.single_eq_of_ne h2.symm _
        rw [hsing1, hsing2, add_zero, smul_zero]
      · intro hm'; exact absurd hm hm'
    exact Complex.ofReal_eq_zero.1 (hsum ▸ hcoeff)
  exact fun hfd ↦ hli.finite.not_infinite (inferInstance : Infinite ℕ)

end RealL2

/-! ### 2. Real periodic Sobolev spaces `H^m_per([0, L])` -/

section PeriodicH

variable (L : ℝ) [hL : Fact (0 < L)]

/-- Membership of `u : Lp ℝ 2 (volume : Measure (AddCircle L))` in the real periodic Sobolev
space `H^m_per([0, L])` of integer order `m`, defined by square-summability of the Fourier
derivatives. -/
def MemPeriodicH (m : ℕ) (u : Lp ℝ 2 (volume : Measure (AddCircle L))) : Prop :=
  Summable fun n : ℤ ↦
    ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m * ‖(realL2ToCircleSobolev0 L u).coeff n‖ ^ 2

theorem memPeriodicH_def (m : ℕ) (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    MemPeriodicH L m u =
      Summable fun n : ℤ ↦
        ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m * ‖(realL2ToCircleSobolev0 L u).coeff n‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem memPeriodicH_iff (m : ℕ) (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    MemPeriodicH L m u ↔
      Summable fun n : ℤ ↦
        ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m * ‖(realL2ToCircleSobolev0 L u).coeff n‖ ^ 2 :=
  Iff.rfl

theorem memPeriodicH_zero (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    MemPeriodicH L 0 u := by
  rw [memPeriodicH_iff]
  simpa using (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L u)).summable

omit hL in
private theorem two_pi_abs_sq_pow_eq (m : ℕ) (n : ℤ) :
    ((2 * Real.pi * |(n : ℝ)| / L) ^ m) ^ 2 = ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m := by
  rw [← pow_mul, ← pow_mul, mul_comm m 2]
  simp only [pow_mul, div_pow, mul_pow, sq_abs]

/-- Equivalence between `MemPeriodicH L m u` and the existence of a lift in
`TauCeti.CircleSobolev (m : ℝ) ℂ`. -/
theorem memPeriodicH_iff_exists_circleSobolev (m : ℕ)
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    MemPeriodicH L m u ↔
      ∃ a : TauCeti.CircleSobolev (m : ℝ) ℂ,
        TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) a = realL2ToCircleSobolev0 L u := by
  set c := (realL2ToCircleSobolev0 L u).coeff
  have hc0 : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 := by
    simpa using (TauCeti.CircleSobolev.hasSum_norm_sq (realL2ToCircleSobolev0 L u)).summable
  have hL0 := hL.out
  constructor
  · intro hu
    rw [memPeriodicH_iff] at hu
    have hsum : Summable fun n : ℤ ↦ (TauCeti.CircleSobolev.weight (m : ℝ) n * ‖c n‖) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (hc0.add (hu.mul_left ((L / Real.pi) ^ (2 * m))))
      rw [TauCeti.CircleSobolev.weight_def, Real.rpow_natCast]
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [Int.cast_zero, abs_zero, add_zero, one_pow, one_mul, mul_zero, zero_div,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact le_add_of_nonneg_right
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (sq_nonneg _)))
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have hbase : 1 + |(n : ℝ)| ≤ (L / Real.pi) * (2 * Real.pi * |(n : ℝ)| / L) := by
          have hL0' := hL0.ne'
          have hpi0 := Real.pi_ne_zero
          calc 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by linarith
            _ = (L / Real.pi) * (2 * Real.pi * |(n : ℝ)| / L) := by field_simp
        have hpow : (1 + |(n : ℝ)|) ^ m ≤
            (L / Real.pi) ^ m * (2 * Real.pi * |(n : ℝ)| / L) ^ m := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase m
        have hsq : ((1 + |(n : ℝ)|) ^ m * ‖c n‖) ^ 2 ≤
            (L / Real.pi) ^ (2 * m) * (((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m * ‖c n‖ ^ 2) := by
          calc ((1 + |(n : ℝ)|) ^ m * ‖c n‖) ^ 2
              ≤ ((L / Real.pi) ^ m * (2 * Real.pi * |(n : ℝ)| / L) ^ m * ‖c n‖) ^ 2 :=
                pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) 2
            _ = (L / Real.pi) ^ (2 * m) *
                  (((2 * Real.pi * |(n : ℝ)| / L) ^ m) ^ 2 * ‖c n‖ ^ 2) := by
                simp only [mul_pow, ← pow_mul]
                ring
            _ = (L / Real.pi) ^ (2 * m) *
                  (((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m * ‖c n‖ ^ 2) := by
                rw [two_pi_abs_sq_pow_eq L m n]
        exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
    refine ⟨⟨c, (TauCeti.CircleSobolev.memℓp_weight_smul_iff _).2 hsum⟩, ?_⟩
    exact TauCeti.CircleSobolev.ext (by ext n; simp [c])
  · rintro ⟨a, ha⟩
    have hcoeff : a.coeff = c := by
      have h := congrArg TauCeti.CircleSobolev.coeff ha
      simpa [TauCeti.CircleSobolev.coeff_inclusion] using h
    rw [memPeriodicH_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.mul_left
        ((2 * Real.pi / L) ^ (2 * m)))
    rw [hcoeff, TauCeti.CircleSobolev.weight_def, Real.rpow_natCast]
    have hbase : 2 * Real.pi * |(n : ℝ)| / L ≤ (2 * Real.pi / L) * (1 + |(n : ℝ)|) := by
      calc 2 * Real.pi * |(n : ℝ)| / L = (2 * Real.pi / L) * |(n : ℝ)| := by ring
        _ ≤ (2 * Real.pi / L) * (1 + |(n : ℝ)|) := by gcongr; linarith
    calc ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m * ‖c n‖ ^ 2
        = ((2 * Real.pi * |(n : ℝ)| / L) ^ m * ‖c n‖) ^ 2 := by
          rw [← two_pi_abs_sq_pow_eq L m n, mul_pow]
      _ ≤ (((2 * Real.pi / L) * (1 + |(n : ℝ)|)) ^ m * ‖c n‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase m)
              (norm_nonneg _)) 2
      _ = (2 * Real.pi / L) ^ (2 * m) * ((1 + |(n : ℝ)|) ^ m * ‖c n‖) ^ 2 := by
          simp only [mul_pow, ← pow_mul]
          ring

section AlgebraMem

variable {L}

theorem MemPeriodicH.zero (m : ℕ) :
    MemPeriodicH L m (0 : Lp ℝ 2 (volume : Measure (AddCircle L))) :=
  (memPeriodicH_iff_exists_circleSobolev L m 0).2 ⟨0, by simp⟩

theorem MemPeriodicH.add {m : ℕ} {u v : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hu : MemPeriodicH L m u) (hv : MemPeriodicH L m v) :
    MemPeriodicH L m (u + v) := by
  obtain ⟨a, ha⟩ := (memPeriodicH_iff_exists_circleSobolev L m u).1 hu
  obtain ⟨b, hb⟩ := (memPeriodicH_iff_exists_circleSobolev L m v).1 hv
  exact (memPeriodicH_iff_exists_circleSobolev L m (u + v)).2 ⟨a + b, by simp [ha, hb]⟩

theorem MemPeriodicH.neg {m : ℕ} {u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hu : MemPeriodicH L m u) :
    MemPeriodicH L m (-u) := by
  obtain ⟨a, ha⟩ := (memPeriodicH_iff_exists_circleSobolev L m u).1 hu
  exact (memPeriodicH_iff_exists_circleSobolev L m (-u)).2 ⟨-a, by simp [ha]⟩

theorem MemPeriodicH.sub {m : ℕ} {u v : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hu : MemPeriodicH L m u) (hv : MemPeriodicH L m v) :
    MemPeriodicH L m (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem MemPeriodicH.smul {m : ℕ} (c : ℝ) {u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hu : MemPeriodicH L m u) :
    MemPeriodicH L m (c • u) := by
  obtain ⟨a, ha⟩ := (memPeriodicH_iff_exists_circleSobolev L m u).1 hu
  refine (memPeriodicH_iff_exists_circleSobolev L m (c • u)).2 ⟨(c : ℂ) • a, ?_⟩
  rw [map_smul, ha, Complex.coe_smul, map_smul]

theorem MemPeriodicH.mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    {u : Lp ℝ 2 (volume : Measure (AddCircle L))} (hu : MemPeriodicH L m₂ u) :
    MemPeriodicH L m₁ u := by
  obtain ⟨a, ha⟩ := (memPeriodicH_iff_exists_circleSobolev L m₂ u).1 hu
  refine (memPeriodicH_iff_exists_circleSobolev L m₁ u).2
    ⟨TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h) a, ?_⟩
  simpa using ha

end AlgebraMem

omit hL in
private theorem two_pi_div_mul_abs_sq_pow_eq (m : ℕ) (n : ℤ) :
    ((2 * Real.pi / L * |(n : ℝ)|) ^ m) ^ 2 = ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ m := by
  have h1 : 2 * Real.pi / L * |(n : ℝ)| = 2 * Real.pi * |(n : ℝ)| / L := by ring
  rw [h1, two_pi_abs_sq_pow_eq]

/-- The `j`-th distributional derivative of `u ∈ H^m_per([0, L])` (`j ≤ m`), represented in
`TauCeti.CircleSobolev 0 ℂ` via Fourier multiplication by `(2π i n / L)^j`. -/
def iterDerivSobolev0 (j : ℕ) {u : Lp ℝ 2 (volume : Measure (AddCircle L))} {m : ℕ}
    (hu : MemPeriodicH L m u) (hj : j ≤ m) : TauCeti.CircleSobolev 0 ℂ where
  coeff n := (2 * Real.pi * I * n / L) ^ j * (realL2ToCircleSobolev0 L u).coeff n
  memℓp_weight_smul_coeff := by
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    simp only [TauCeti.CircleSobolev.weight_zero_left, one_mul]
    have hmem : MemPeriodicH L j u := hu.mono hj
    rw [memPeriodicH_iff] at hmem
    convert hmem using 1
    ext n
    rw [norm_mul, norm_pow, TauCeti.norm_two_pi_I_mul_intCast_div hL.out, mul_pow,
      two_pi_div_mul_abs_sq_pow_eq L j n]

private theorem iterDerivSobolev0_conj {j : ℕ} {u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    {m : ℕ} (hu : MemPeriodicH L m u) (hj : j ≤ m) (n : ℤ) :
    (iterDerivSobolev0 L j hu hj).coeff (-n) =
      starRingEnd ℂ ((iterDerivSobolev0 L j hu hj).coeff n) := by
  simp only [iterDerivSobolev0, map_mul, map_pow, coeff_realL2ToCircleSobolev0_neg]
  congr 2
  have h2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
  have hpi : starRingEnd ℂ (Real.pi : ℂ) = (Real.pi : ℂ) := Complex.conj_ofReal _
  have hL' : starRingEnd ℂ (L : ℂ) = (L : ℂ) := Complex.conj_ofReal _
  have hn : starRingEnd ℂ (n : ℂ) = (n : ℂ) := map_intCast _ n
  simp only [map_div₀, map_mul, h2, hpi, hL', hn, Complex.conj_I, Int.cast_neg]
  ring

/-- The `j`-th periodic distributional derivative of `u ∈ H^m_per([0, L])` (`j ≤ m`), as an
element of `Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def periodicIterDeriv (j : ℕ) {u : Lp ℝ 2 (volume : Measure (AddCircle L))} {m : ℕ}
    (hu : MemPeriodicH L m u) (hj : j ≤ m) : Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  circleSobolev0ToRealL2 L (iterDerivSobolev0 L j hu hj)

theorem periodicIterDeriv_def (j : ℕ) {u : Lp ℝ 2 (volume : Measure (AddCircle L))} {m : ℕ}
    (hu : MemPeriodicH L m u) (hj : j ≤ m) :
    periodicIterDeriv L j hu hj = circleSobolev0ToRealL2 L (iterDerivSobolev0 L j hu hj) := by
  rfl

/-- The `n`-th complex Fourier coefficient of `periodicIterDeriv L j hu hj` is
`(2π i n / L)^j` times the `n`-th coefficient of `u`. -/
@[simp, grind =]
theorem coeff_realL2ToCircleSobolev0_periodicIterDeriv (j : ℕ)
    {u : Lp ℝ 2 (volume : Measure (AddCircle L))} {m : ℕ} (hu : MemPeriodicH L m u) (hj : j ≤ m)
    (n : ℤ) :
    (realL2ToCircleSobolev0 L (periodicIterDeriv L j hu hj)).coeff n =
      (2 * Real.pi * I * n / L) ^ j * (realL2ToCircleSobolev0 L u).coeff n := by
  have h1 : realL2ToCircleSobolev0 L (periodicIterDeriv L j hu hj) = iterDerivSobolev0 L j hu hj :=
    realL2ToCircleSobolev0_circleSobolev0ToRealL2 L (iterDerivSobolev0_conj L hu hj)
  rw [h1]
  rfl

theorem periodicIterDeriv_irrel (j : ℕ) {u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    {m₁ m₂ : ℕ} (hu₁ : MemPeriodicH L m₁ u) (hj₁ : j ≤ m₁)
    (hu₂ : MemPeriodicH L m₂ u) (hj₂ : j ≤ m₂) :
    periodicIterDeriv L j hu₁ hj₁ = periodicIterDeriv L j hu₂ hj₂ := by
  apply realL2ToCircleSobolev0_injective L
  ext n
  simp

@[simp, grind =]
theorem periodicIterDeriv_zero_order {u : Lp ℝ 2 (volume : Measure (AddCircle L))} {m : ℕ}
    (hu : MemPeriodicH L m u) :
    periodicIterDeriv L 0 hu (Nat.zero_le m) = u := by
  apply realL2ToCircleSobolev0_injective L
  ext n
  simp

theorem norm_sq_periodicIterDeriv (j : ℕ) {u : Lp ℝ 2 (volume : Measure (AddCircle L))}
    {m : ℕ} (hu : MemPeriodicH L m u) (hj : j ≤ m) :
    ‖periodicIterDeriv L j hu hj‖ ^ 2 =
      L * ∑' n : ℤ, ((2 * Real.pi * (n : ℝ) / L) ^ 2) ^ j *
        ‖(realL2ToCircleSobolev0 L u).coeff n‖ ^ 2 := by
  rw [norm_sq_eq_mul_norm_sq_realL2ToCircleSobolev0 L,
    TauCeti.CircleSobolev.norm_sq_eq_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul,
    coeff_realL2ToCircleSobolev0_periodicIterDeriv, norm_mul, norm_pow,
    TauCeti.norm_two_pi_I_mul_intCast_div hL.out, mul_pow,
    two_pi_div_mul_abs_sq_pow_eq L j n]

theorem memPeriodicH_periodicIterDeriv {j k m : ℕ}
    {u : Lp ℝ 2 (volume : Measure (AddCircle L))} (hu : MemPeriodicH L m u) (hjk : k + j ≤ m) :
    MemPeriodicH L k (periodicIterDeriv L j hu (le_trans (Nat.le_add_left j k) hjk)) := by
  rw [memPeriodicH_iff]
  have hmem : MemPeriodicH L (k + j) u := hu.mono hjk
  rw [memPeriodicH_iff] at hmem
  convert hmem using 1
  ext n
  rw [coeff_realL2ToCircleSobolev0_periodicIterDeriv, norm_mul, norm_pow,
    TauCeti.norm_two_pi_I_mul_intCast_div hL.out, mul_pow, pow_add,
    two_pi_div_mul_abs_sq_pow_eq L j n]
  ring

theorem periodicIterDeriv_periodicIterDeriv {j k m : ℕ}
    {u : Lp ℝ 2 (volume : Measure (AddCircle L))} (hu : MemPeriodicH L m u) (hjk : k + j ≤ m) :
    periodicIterDeriv L k (memPeriodicH_periodicIterDeriv L hu hjk) le_rfl =
      periodicIterDeriv L (k + j) hu hjk := by
  apply realL2ToCircleSobolev0_injective L
  ext n
  simp [pow_add, mul_assoc]

/-- Integration by parts in `L²` for periodic Sobolev functions:
`⟪-u'', v⟫_ℝ = ⟪u', v'⟫_ℝ` for `u ∈ H²_per` and `v ∈ H¹_per`. -/
theorem inner_neg_periodicIterDeriv_two_left {u v : Lp ℝ 2 (volume : Measure (AddCircle L))}
    (hu : MemPeriodicH L 2 u) (hv : MemPeriodicH L 1 v) :
    ⟪-periodicIterDeriv L 2 hu le_rfl, v⟫_ℝ =
      ⟪periodicIterDeriv L 1 hu (by omega), periodicIterDeriv L 1 hv le_rfl⟫_ℝ := by
  rw [inner_neg_left, inner_eq_mul_re_inner_realL2ToCircleSobolev0 L,
    inner_eq_mul_re_inner_realL2ToCircleSobolev0 L, TauCeti.CircleSobolev.inner_eq_tsum,
    TauCeti.CircleSobolev.inner_eq_tsum]
  have heq : (∑' n : ℤ, (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n : ℂ) *
        ⟪(realL2ToCircleSobolev0 L (periodicIterDeriv L 1 hu (by omega))).coeff n,
          (realL2ToCircleSobolev0 L (periodicIterDeriv L 1 hv le_rfl)).coeff n⟫_ℂ) =
      -(∑' n : ℤ, (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n : ℂ) *
        ⟪(realL2ToCircleSobolev0 L (periodicIterDeriv L 2 hu le_rfl)).coeff n,
          (realL2ToCircleSobolev0 L v).coeff n⟫_ℂ) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
      coeff_realL2ToCircleSobolev0_periodicIterDeriv, RCLike.inner_apply]
    have h2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
    have hpi : starRingEnd ℂ (Real.pi : ℂ) = (Real.pi : ℂ) := Complex.conj_ofReal _
    have hL' : starRingEnd ℂ (L : ℂ) = (L : ℂ) := Complex.conj_ofReal _
    have hn : starRingEnd ℂ (n : ℂ) = (n : ℂ) := map_intCast _ n
    simp only [map_pow, map_div₀, map_mul, h2, hpi, hL', hn, Complex.conj_I, pow_one]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.out.ne'
    field_simp
  rw [heq, Complex.neg_re, mul_neg]

/-- The bundled real periodic Sobolev space `H^m_per([0, L])` on `AddCircle L`. -/
@[ext]
structure PeriodicH (m : ℕ) where
  /-- The underlying periodic real `L²` function. -/
  val : Lp ℝ 2 (volume : Measure (AddCircle L))
  /-- Membership witness in `MemPeriodicH L m`. -/
  mem : MemPeriodicH L m val

namespace PeriodicH

section Algebraic

variable {L} {m : ℕ}

theorem val_injective : Function.Injective (PeriodicH.val : PeriodicH L m → _) :=
  fun _ _ ↦ PeriodicH.ext

instance : Zero (PeriodicH L m) := ⟨⟨0, MemPeriodicH.zero m⟩⟩

instance : Add (PeriodicH L m) := ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add v.mem⟩⟩

instance : Neg (PeriodicH L m) := ⟨fun u ↦ ⟨-u.val, u.mem.neg⟩⟩

instance : Sub (PeriodicH L m) := ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub v.mem⟩⟩

instance : SMul ℝ (PeriodicH L m) := ⟨fun c u ↦ ⟨c • u.val, u.mem.smul c⟩⟩

instance : SMul ℕ (PeriodicH L m) := ⟨fun k u ↦ (k : ℝ) • u⟩

instance : SMul ℤ (PeriodicH L m) := ⟨fun k u ↦ (k : ℝ) • u⟩

@[simp, grind =] theorem val_zero : (0 : PeriodicH L m).val = 0 := rfl

@[simp, grind =] theorem val_add (u v : PeriodicH L m) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg (u : PeriodicH L m) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub (u v : PeriodicH L m) : (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_smul (c : ℝ) (u : PeriodicH L m) : (c • u).val = c • u.val := rfl

instance : AddCommGroup (PeriodicH L m) where
  add_assoc a b c := by apply PeriodicH.ext; exact add_assoc a.val b.val c.val
  zero_add a := by apply PeriodicH.ext; exact zero_add a.val
  add_zero a := by apply PeriodicH.ext; exact add_zero a.val
  nsmul := (· • ·)
  nsmul_zero a := by
    apply PeriodicH.ext
    change ((0 : ℕ) : ℝ) • a.val = 0
    rw [Nat.cast_zero, zero_smul]
  nsmul_succ n a := by
    apply PeriodicH.ext
    change ((n + 1 : ℕ) : ℝ) • a.val = ((n : ℕ) : ℝ) • a.val + a.val
    push_cast
    rw [add_smul, one_smul]
  sub_eq_add_neg a b := by apply PeriodicH.ext; exact sub_eq_add_neg a.val b.val
  zsmul := (· • ·)
  zsmul_zero' a := by
    apply PeriodicH.ext
    change ((0 : ℤ) : ℝ) • a.val = 0
    rw [Int.cast_zero, zero_smul]
  zsmul_succ' n a := by
    apply PeriodicH.ext
    change ((n.succ : ℤ) : ℝ) • a.val = ((n : ℤ) : ℝ) • a.val + a.val
    push_cast
    rw [add_smul, one_smul]
  zsmul_neg' n a := by
    apply PeriodicH.ext
    change ((Int.negSucc n : ℤ) : ℝ) • a.val = -(((n + 1 : ℕ) : ℝ) • a.val)
    rw [Int.negSucc_eq, Int.cast_neg, neg_smul]
    rfl
  neg_add_cancel a := by apply PeriodicH.ext; exact neg_add_cancel a.val
  add_comm a b := by apply PeriodicH.ext; exact add_comm a.val b.val

instance : Module ℝ (PeriodicH L m) where
  one_smul a := by apply PeriodicH.ext; exact one_smul ℝ a.val
  mul_smul r s a := by apply PeriodicH.ext; exact mul_smul r s a.val
  smul_zero r := by apply PeriodicH.ext; exact smul_zero r
  smul_add r a b := by apply PeriodicH.ext; exact smul_add r a.val b.val
  add_smul r s a := by apply PeriodicH.ext; exact add_smul r s a.val
  zero_smul a := by apply PeriodicH.ext; exact zero_smul ℝ a.val

/-- The `j`-th periodic distributional derivative of `u : PeriodicH L m`, equal to
`periodicIterDeriv L j u.mem hj` for `j ≤ m` and `0` for `m < j`. -/
def deriv (j : ℕ) (u : PeriodicH L m) : Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  if hj : j ≤ m then periodicIterDeriv L j u.mem hj else 0

theorem deriv_def (j : ℕ) (u : PeriodicH L m) :
    u.deriv j = if hj : j ≤ m then periodicIterDeriv L j u.mem hj else 0 := by
  rfl

theorem deriv_of_le {j : ℕ} (hj : j ≤ m) (u : PeriodicH L m) :
    u.deriv j = periodicIterDeriv L j u.mem hj := by
  rw [deriv_def]
  exact dite_eq_left_of_eq_true (eq_true hj)

theorem deriv_of_lt {j : ℕ} (hj : m < j) (u : PeriodicH L m) :
    u.deriv j = 0 := by
  rw [deriv_def]
  exact dite_eq_right_of_eq_false (eq_false (not_le.2 hj))

@[simp, grind =]
theorem deriv_zero (u : PeriodicH L m) : u.deriv 0 = u.val := by
  rw [deriv_of_le (Nat.zero_le m), periodicIterDeriv_zero_order]

@[simp, grind =]
theorem deriv_zero_elem (j : ℕ) : (0 : PeriodicH L m).deriv j = 0 := by
  by_cases hj : j ≤ m
  · rw [deriv_of_le hj]
    apply realL2ToCircleSobolev0_injective L
    ext n
    simp
  · exact deriv_of_lt (not_le.1 hj) 0

@[simp, grind =]
theorem deriv_add (j : ℕ) (u v : PeriodicH L m) :
    (u + v).deriv j = u.deriv j + v.deriv j := by
  by_cases hj : j ≤ m
  · simp only [deriv_of_le hj]
    apply realL2ToCircleSobolev0_injective L
    ext n
    simp [mul_add]
  · simp [deriv_of_lt (not_le.1 hj)]

@[simp, grind =]
theorem deriv_smul (j : ℕ) (c : ℝ) (u : PeriodicH L m) :
    (c • u).deriv j = c • u.deriv j := by
  by_cases hj : j ≤ m
  · simp only [deriv_of_le hj]
    apply realL2ToCircleSobolev0_injective L
    ext n
    simp only [val_smul, map_smul, TauCeti.CircleSobolev.coeff_real_smul, Pi.smul_apply,
      coeff_realL2ToCircleSobolev0_periodicIterDeriv, Complex.real_smul]
    ring
  · simp [deriv_of_lt (not_le.1 hj)]

@[simp, grind =]
theorem deriv_neg (j : ℕ) (u : PeriodicH L m) : (-u).deriv j = -u.deriv j := by
  have h := deriv_smul j (-1 : ℝ) u
  simpa only [neg_one_smul] using h

@[simp, grind =]
theorem deriv_sub (j : ℕ) (u v : PeriodicH L m) :
    (u - v).deriv j = u.deriv j - v.deriv j := by
  rw [sub_eq_add_neg, deriv_add j u (-v), deriv_neg, sub_eq_add_neg]

/-! ### Hilbert space structure on `PeriodicH L m` -/

/-- Auxiliary `ℓ²`-jet embedding `u ↦ (u, u', ..., u^{(m)})` into `PiLp 2`. -/
private def toJetₗ :
    PeriodicH L m →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) where
  toFun u := WithLp.toLp 2 fun i : Fin (m + 1) ↦ u.deriv i.val
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact deriv_add i.val u v
  map_smul' c u := by
    apply PiLp.ext
    intro i
    exact deriv_smul i.val c u

private theorem toJetₗ_injective : Function.Injective (toJetₗ (L := L) (m := m)) := by
  intro u v huv
  apply PeriodicH.ext
  have h0 : (toJetₗ (L := L) (m := m) u) 0 = (toJetₗ (L := L) (m := m) v) 0 :=
    congrArg (fun w : PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 volume) ↦ w 0) huv
  simpa [toJetₗ] using h0

instance : Inner ℝ (PeriodicH L m) where
  inner u v := ⟪u.val, v.val⟫_ℝ + ∑ j ∈ Finset.Icc 1 m, ⟪u.deriv j, v.deriv j⟫_ℝ

theorem inner_def (u v : PeriodicH L m) :
    ⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ + ∑ j ∈ Finset.Icc 1 m, ⟪u.deriv j, v.deriv j⟫_ℝ :=
  rfl

private theorem sum_Icc_eq_sum_fin {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i : Fin m, f (i.val + 1) := by
  refine Finset.sum_bij' (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun i _ ↦ i.val + 1) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro i _; rw [Finset.mem_Icc]; omega
  · intro j hj; exact Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1
  · intro i _; exact Fin.ext (Nat.add_sub_cancel i.val 1)
  · intro j hj; exact congrArg f (Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1).symm

private theorem inner_eq_inner_toJetₗ (u v : PeriodicH L m) :
    ⟪u, v⟫_ℝ = ⟪toJetₗ (L := L) (m := m) u, toJetₗ (L := L) (m := m) v⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, inner_def, sum_Icc_eq_sum_fin]
  simp [toJetₗ]

/-- Inner product space core on `AddCircle.PeriodicH L m`, transferred from the isometric jet
embedding `toJetₗ`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (PeriodicH L m) where
  inner := inner ℝ
  conj_inner_symm u v := by
    rw [inner_eq_inner_toJetₗ, inner_eq_inner_toJetₗ]
    exact InnerProductSpace.conj_inner_symm (𝕜 := ℝ) (toJetₗ u) (toJetₗ v)
  re_inner_nonneg u := by
    rw [inner_eq_inner_toJetₗ]
    exact inner_self_nonneg
  add_left x y z := by
    rw [inner_eq_inner_toJetₗ, inner_eq_inner_toJetₗ, inner_eq_inner_toJetₗ, map_add]
    exact InnerProductSpace.add_left (𝕜 := ℝ) (toJetₗ x) (toJetₗ y) (toJetₗ z)
  smul_left x y r := by
    rw [inner_eq_inner_toJetₗ, inner_eq_inner_toJetₗ, map_smul]
    exact InnerProductSpace.smul_left (𝕜 := ℝ) (toJetₗ x) (toJetₗ y) r
  definite x hx := by
    rw [inner_eq_inner_toJetₗ] at hx
    have hz : toJetₗ (L := L) (m := m) x = 0 :=
      (InnerProductSpace.toCore (𝕜 := ℝ)).definite _ hx
    exact toJetₗ_injective (hz.trans (map_zero (toJetₗ (L := L) (m := m))).symm)

instance : NormedAddCommGroup (PeriodicH L m) :=
  (innerCore (L := L) (m := m)).toNormedAddCommGroup

instance : InnerProductSpace ℝ (PeriodicH L m) :=
  let _ : InnerProductSpace.Core ℝ (PeriodicH L m) := innerCore (L := L) (m := m)
  InnerProductSpace.ofCore (innerCore (L := L) (m := m)).toCore

/-- The squared Sobolev norm on `PeriodicH L m` equals `‖u‖_{L²}² + ∑_{j=1}^m ‖u^{(j)}‖_{L²}²`. -/
theorem norm_sq_eq (u : PeriodicH L m) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ∑ j ∈ Finset.Icc 1 m, ‖u.deriv j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_val_le (u : PeriodicH L m) : ‖u.val‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_deriv_le (j : ℕ) (u : PeriodicH L m) : ‖u.deriv j‖ ≤ ‖u‖ := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa using norm_val_le u
  · by_cases hjm : j ≤ m
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sq_eq]
      have hmem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hjm⟩
      have h1 : ‖u.deriv j‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 m, ‖u.deriv k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ ‖u.deriv k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
      exact h1.trans (le_add_of_nonneg_left (sq_nonneg _))
    · simp [deriv_of_lt (not_le.1 hjm), norm_nonneg u]

private def toJetₗᵢ :
    PeriodicH L m →ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) where
  toLinearMap := toJetₗ
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← inner_eq_inner_toJetₗ]

private theorem isClosed_range_toJetₗᵢ :
    IsClosed (Set.range (toJetₗᵢ (L := L) (m := m))) := by
  let S : Set (PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L)))) :=
    ⋂ (i : Fin (m + 1)) (n : ℤ),
      {w | (realL2ToCircleSobolev0 L (w i)).coeff n =
        (2 * Real.pi * I * n / L) ^ i.val * (realL2ToCircleSobolev0 L (w 0)).coeff n}
  have hrange : Set.range (toJetₗᵢ (L := L) (m := m)) = S := by
    ext w
    simp only [S, mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩ i n
      have hi : i.val ≤ m := Nat.lt_succ_iff.1 i.isLt
      have h0 : (toJetₗᵢ u : PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 volume)) 0 = u.deriv 0 := rfl
      have hi' : (toJetₗᵢ u : PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 volume)) i = u.deriv i.val := rfl
      rw [hi', h0, deriv_zero, deriv_of_le hi, coeff_realL2ToCircleSobolev0_periodicIterDeriv]
    · intro hw
      have hu : MemPeriodicH L m (w 0) := by
        rw [memPeriodicH_iff]
        have hlast := fun n ↦ hw (Fin.last m) n
        have hsum := (TauCeti.CircleSobolev.hasSum_norm_sq
          (realL2ToCircleSobolev0 L (w (Fin.last m)))).summable
        convert hsum using 1
        ext n
        rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, hlast n, Fin.val_last,
          norm_mul, norm_pow, TauCeti.norm_two_pi_I_mul_intCast_div hL.out, mul_pow,
          two_pi_div_mul_abs_sq_pow_eq L m n]
      refine ⟨⟨w 0, hu⟩, ?_⟩
      apply PiLp.ext
      intro i
      apply realL2ToCircleSobolev0_injective L
      ext n
      have hi : i.val ≤ m := Nat.lt_succ_iff.1 i.isLt
      have hi' : (toJetₗᵢ (⟨w 0, hu⟩ : PeriodicH L m) :
          PiLp 2 (fun _ : Fin (m + 1) ↦ Lp ℝ 2 volume)) i =
          (⟨w 0, hu⟩ : PeriodicH L m).deriv i.val := rfl
      rw [hi', deriv_of_le hi, coeff_realL2ToCircleSobolev0_periodicIterDeriv, hw i n]
  rw [hrange]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun n ↦ isClosed_eq ?_ ?_
  · have hpi := PiLp.continuous_apply 2
      (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) i
    have hc : Continuous (fun w : PiLp 2
        (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) ↦
        ((TauCeti.CircleSobolev.coeffCLM n) ((realL2ToCircleSobolev0 L) (w i)))) :=
      (TauCeti.CircleSobolev.coeffCLM n).continuous.comp
        ((realL2ToCircleSobolev0 L).continuous.comp hpi)
    simpa only [TauCeti.CircleSobolev.coeffCLM_apply] using hc
  · have hp0 := PiLp.continuous_apply 2
      (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) 0
    have hc0 : Continuous (fun w : PiLp 2
        (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) ↦
        ((TauCeti.CircleSobolev.coeffCLM n) ((realL2ToCircleSobolev0 L) (w 0)))) :=
      (TauCeti.CircleSobolev.coeffCLM n).continuous.comp
        ((realL2ToCircleSobolev0 L).continuous.comp hp0)
    have hc0' : Continuous (fun w : PiLp 2
        (fun _ : Fin (m + 1) ↦ Lp ℝ 2 (volume : Measure (AddCircle L))) ↦
        ((realL2ToCircleSobolev0 L) (w 0)).coeff n) := by
      simpa only [TauCeti.CircleSobolev.coeffCLM_apply] using hc0
    exact continuous_const.mul hc0'

instance : CompleteSpace (PeriodicH L m) :=
  completeSpace_iff_isComplete_range (toJetₗᵢ (L := L) (m := m)).isometry.isUniformInducing |>.2
    isClosed_range_toJetₗᵢ.isComplete

end Algebraic

/-- Continuous linear inclusion `PeriodicH L m →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def toL2 (m : ℕ) :
    PeriodicH L m →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  LinearMap.mkContinuous
    ({ toFun := PeriodicH.val
       map_add' := val_add
       map_smul' := val_smul } : PeriodicH L m →ₗ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)))
    1 fun u ↦ by simpa using norm_val_le u

@[simp, grind =]
theorem toL2_apply {m : ℕ} (u : PeriodicH L m) : toL2 L m u = u.val := by
  rfl

/-- Continuous linear inclusion `PeriodicH L m₂ →L[ℝ] PeriodicH L m₁` for `m₁ ≤ m₂`. -/
def toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    PeriodicH L m₂ →L[ℝ] PeriodicH L m₁ :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨u.val, u.mem.mono h⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : PeriodicH L m₂ →ₗ[ℝ] PeriodicH L m₁)
    1 fun u ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sq_eq, norm_sq_eq]
      refine add_le_add le_rfl
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
          (fun _ _ _ ↦ sq_nonneg _)).trans_eq' (Finset.sum_congr rfl fun j hj ↦ ?_))
      rw [Finset.mem_Icc] at hj
      have hderiv : (⟨u.val, u.mem.mono h⟩ : PeriodicH L m₁).deriv j = u.deriv j := by
        rw [deriv_of_le hj.2, deriv_of_le (hj.2.trans h)]
        exact periodicIterDeriv_irrel L j _ _ _ _
      exact congrArg (‖·‖ ^ 2) hderiv.symm

@[simp, grind =]
theorem val_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicH L m₂) :
    (toLower L h u).val = u.val := by
  rfl

/-- The `j`-th periodic distributional derivative as a continuous linear map
`PeriodicH L m →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def derivCLM (m j : ℕ) :
    PeriodicH L m →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  LinearMap.mkContinuous
    ({ toFun := deriv j
       map_add' := deriv_add j
       map_smul' := deriv_smul j } : PeriodicH L m →ₗ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)))
    1 fun u ↦ by simpa using norm_deriv_le j u

@[simp, grind =]
theorem derivCLM_apply {m : ℕ} (j : ℕ) (u : PeriodicH L m) :
    derivCLM L m j u = u.deriv j := by
  rfl

private def toCircleSobolevLinear (m : ℕ) :
    PeriodicH L m →ₗ[ℝ] TauCeti.CircleSobolev (m : ℝ) ℂ where
  toFun u := (memPeriodicH_iff_exists_circleSobolev L m u.val).1 u.mem |>.choose
  map_add' u v := TauCeti.CircleSobolev.inclusion_injective (Nat.cast_nonneg m) <| by
    have h1 :=
      (memPeriodicH_iff_exists_circleSobolev L m (u + v).val).1 (u + v).mem |>.choose_spec
    have h2 := (memPeriodicH_iff_exists_circleSobolev L m u.val).1 u.mem |>.choose_spec
    have h3 := (memPeriodicH_iff_exists_circleSobolev L m v.val).1 v.mem |>.choose_spec
    rw [h1, map_add, h2, h3, val_add, map_add]
  map_smul' c u := TauCeti.CircleSobolev.inclusion_injective (Nat.cast_nonneg m) <| by
    have h1 :=
      (memPeriodicH_iff_exists_circleSobolev L m (c • u).val).1 (c • u).mem |>.choose_spec
    have h2 := (memPeriodicH_iff_exists_circleSobolev L m u.val).1 u.mem |>.choose_spec
    rw [RingHom.id_apply, h1, val_smul, map_smul]
    let a := (memPeriodicH_iff_exists_circleSobolev L m u.val).1 u.mem |>.choose
    change c • (realL2ToCircleSobolev0 L) u.val =
      TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) (c • a)
    rw [← h2]
    exact (((TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m)).restrictScalars ℝ).map_smul
      c a).symm

private theorem isClosed_graph_toCircleSobolevLinear (m : ℕ) :
    IsClosed ((toCircleSobolevLinear L m).graph :
      Set (PeriodicH L m × TauCeti.CircleSobolev (m : ℝ) ℂ)) := by
  have hgr : ((toCircleSobolevLinear L m).graph :
      Set (PeriodicH L m × TauCeti.CircleSobolev (m : ℝ) ℂ)) =
      {p | TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) p.2 =
        realL2ToCircleSobolev0 L p.1.val} := by
    ext ⟨u, a⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq]
    have hspec : TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m)
        (toCircleSobolevLinear L m u) = realL2ToCircleSobolev0 L u.val :=
      (memPeriodicH_iff_exists_circleSobolev L m u.val).1 u.mem |>.choose_spec
    exact ⟨fun ha ↦ ha ▸ hspec,
      fun ha ↦ TauCeti.CircleSobolev.inclusion_injective (Nat.cast_nonneg m)
        (ha.trans hspec.symm)⟩
  rw [hgr]
  have hfst : Continuous (fun p : PeriodicH L m × TauCeti.CircleSobolev (m : ℝ) ℂ ↦ p.1.val) :=
    (toL2 L m).continuous.comp continuous_fst
  exact isClosed_eq ((TauCeti.CircleSobolev.inclusion _).continuous.comp continuous_snd)
    ((realL2ToCircleSobolev0 L).continuous.comp hfst)

/-- Continuous real-linear embedding `PeriodicH L m →L[ℝ] TauCeti.CircleSobolev (m : ℝ) ℂ`. -/
def toCircleSobolev (m : ℕ) : PeriodicH L m →L[ℝ] TauCeti.CircleSobolev (m : ℝ) ℂ :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_toCircleSobolevLinear L m)

@[simp]
theorem inclusion_toCircleSobolev (m : ℕ) (u : PeriodicH L m) :
    TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) (toCircleSobolev L m u) =
      realL2ToCircleSobolev0 L u.val := by
  change TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) (toCircleSobolevLinear L m u) =
    realL2ToCircleSobolev0 L u.val
  exact (memPeriodicH_iff_exists_circleSobolev L m u.val).1 u.mem |>.choose_spec

@[simp]
theorem coeff_toCircleSobolev (m : ℕ) (u : PeriodicH L m) (n : ℤ) :
    (toCircleSobolev L m u).coeff n = (realL2ToCircleSobolev0 L u.val).coeff n := by
  have h := congrArg (fun a : TauCeti.CircleSobolev 0 ℂ ↦ a.coeff n)
    (inclusion_toCircleSobolev L m u)
  simpa only [TauCeti.CircleSobolev.coeff_inclusion] using h

end PeriodicH

/-- Isometric isomorphism `PeriodicH L 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def periodicHZeroEquiv :
    PeriodicH L 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) where
  toFun u := u.val
  invFun v := ⟨v, memPeriodicH_zero L v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    simpa using (PeriodicH.norm_sq_eq u).symm

@[simp, grind =]
theorem periodicHZeroEquiv_apply (u : PeriodicH L 0) : periodicHZeroEquiv L u = u.val := by
  rfl

@[simp, grind =]
theorem val_periodicHZeroEquiv_symm (v : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ((periodicHZeroEquiv L).symm v).val = v := by
  rfl

/-- The periodic Sobolev domain `H²_per([0, L])` as an `ℝ`-submodule of
`Lp ℝ 2 (volume : Measure (AddCircle L))`. -/
def periodicH2Submodule : Submodule ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) where
  carrier := {u | MemPeriodicH L 2 u}
  zero_mem' := MemPeriodicH.zero 2
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

@[simp, grind =]
theorem mem_periodicH2Submodule (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    u ∈ periodicH2Submodule L ↔ MemPeriodicH L 2 u :=
  Iff.rfl

end PeriodicH

end AddCircle

