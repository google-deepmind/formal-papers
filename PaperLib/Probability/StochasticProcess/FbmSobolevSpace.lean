module

public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Fractional Brownian Fractional Sobolev Hilbert Space (`0 < H < 1 / 2`)

For Hurst parameter `0 < H < 1 / 2`, the reproducing kernel Hilbert space associated with
fractional Brownian motion on `[0, 1]` admits a canonical fractional Sobolev realization as the
closed subspace of `PaperLib.RealFracSobolev ℝ (1 / 2 - H)` consisting of real `L²(ℝ)` functions
supported almost everywhere in `[0, 1]`, equipped with the homogeneous Gagliardo inner product
normalized so that indicator functions `1_{[0, t]}` (`0 ≤ t ≤ 1`) satisfy
`⟪1_{[0, s]}, 1_{[0, t]}⟫_ℝ = fbmCov H s t` (following Bardina–Jolis 2015 and Nualart 2006).

In this module we:
1. Define `fbmFourierConst H` and the carrier `FbmSobolevSpace H hH0 hH1`, with its real vector
   space structure inherited from `PaperLib.RealFracSobolev ℝ (1 / 2 - H)`.
2. Express `TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H) v` as the double `lintegral`
   `∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((v p.1 - v p.2)² / |p.1 - p.2|^{2 - 2H})` and deduce the
   fractional Poincaré inequality
   `‖u.toFrac.toLp‖² ≤ (1 / (2 H)) * (fbmFourierConst H * fracSeminormSq u.toFrac)`.
3. Equip `FbmSobolevSpace H hH0 hH1` with its complete real Hilbert space structure, establish
   Bochner integrability and the exact double-integral norm identity, and provide the constructors
   `ofGagliardoFinite` and `ofFunction`.
4. Construct the weighted Fourier real-linear isometry `weightedFourierMap` into `Lp ℂ 2 volume`.
5. Compute the exact Gagliardo seminorm of interval indicators `1_{(a, b]}` (`0 ≤ a ≤ b ≤ 1`),
   embed `1_{[0, t]}` (`t ∈ [0, 1]`) as `FbmSobolevSpace.indicator`, prove
   `⟪indicator s, indicator t⟫_ℝ = fbmCov H s t` and the explicit Fourier transform formula
   `fourierLp_indicator_ae`, and witness `Nontrivial (FbmSobolevSpace H hH0 hH1)`.

## Main declarations

* `ProbabilityTheory.fbmFourierConst`, `ProbabilityTheory.fbmFourierConst_def`,
  `ProbabilityTheory.fbmFourierConst_pos`:
  exact Fourier-to-fBM normalization constant `(H (1 - 2H) / 2) * C(ℝ, 1/2 - H)`.
* `ProbabilityTheory.FbmSobolevSpace`, `ProbabilityTheory.FbmSobolevSpace.toLp`,
  `ProbabilityTheory.FbmSobolevSpace.toLp_injective`:
  carrier of the fractional Brownian Sobolev space on `[0, 1]` and its `L²` embedding.
* `ProbabilityTheory.gagliardoLIntegral_eq_double_lintegral`,
  `ProbabilityTheory.FbmSobolevSpace.norm_toLp_sq_le`:
  exact double-integral Gagliardo identity and fractional Poincaré inequality on `[0, 1]`.
* `ProbabilityTheory.FbmSobolevSpace.instInnerProductSpace`,
  `ProbabilityTheory.FbmSobolevSpace.instCompleteSpace`,
  `ProbabilityTheory.FbmSobolevSpace.integrable_gagliardo_kernel`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_eq_double_integral`,
  `ProbabilityTheory.FbmSobolevSpace.ofGagliardoFinite`,
  `ProbabilityTheory.FbmSobolevSpace.ofFunction`:
  complete real Hilbert space structure, Bochner Gagliardo norm identity, and constructors.
* `ProbabilityTheory.FbmSobolevSpace.weightedFourierMap`,
  `ProbabilityTheory.FbmSobolevSpace.inner_eq_re_inner_weightedFourierMap`,
  `ProbabilityTheory.FbmSobolevSpace.norm_weightedFourierMap`,
  `ProbabilityTheory.FbmSobolevSpace.weightedFourierMap_ae`:
  weighted Fourier linear isometry into `Lp ℂ 2 volume`.
* `ProbabilityTheory.gagliardoLIntegral_indicatorConstLp_Ioc`,
  `ProbabilityTheory.FbmSobolevSpace.indicator`,
  `ProbabilityTheory.FbmSobolevSpace.indicator_zero`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_indicator`,
  `ProbabilityTheory.FbmSobolevSpace.norm_sq_indicator_sub`,
  `ProbabilityTheory.FbmSobolevSpace.inner_indicator_indicator`,
  `ProbabilityTheory.FbmSobolevSpace.fourierLp_indicator_ae`,
  `ProbabilityTheory.FbmSobolevSpace.instNontrivial`:
  interval indicators, exact `fbmCov H` Gram inner product, explicit Fourier transform, and
  nontriviality witness.

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

/-! ### Private measure-theoretic helpers -/

section PrivateHelpers

private theorem ae_volume_prod_of_ae_fst {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ ∂volume, p x) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.1 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae hp

private theorem ae_volume_prod_of_ae_snd {p : ℝ → Prop} (hp : ∀ᵐ y : ℝ ∂volume, p y) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.2 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae hp

private theorem measurePreserving_sub_left_real (x : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ x - y) (volume : Measure ℝ) volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)

private theorem aestronglyMeasurable_gagliardo_kernel (H : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (v p.1 - v p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
      (volume : Measure (ℝ × ℝ)) := by
  set v₀ : ℝ → ℝ := (Lp.aestronglyMeasurable v).aemeasurable.mk v
  have hv₀_m : Measurable v₀ := (Lp.aestronglyMeasurable v).aemeasurable.measurable_mk
  have hv₀_ae : (v : ℝ → ℝ) =ᵐ[volume] v₀ := (Lp.aestronglyMeasurable v).aemeasurable.ae_eq_mk
  have hmeas : Measurable fun p : ℝ × ℝ ↦
      (v₀ p.1 - v₀ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H) :=
    (((hv₀_m.comp measurable_fst).sub (hv₀_m.comp measurable_snd)).pow_const 2).div (by fun_prop)
  refine hmeas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_volume_prod_of_ae_fst hv₀_ae, ae_volume_prod_of_ae_snd hv₀_ae]
    with p hp1 hp2
  rw [hp1, hp2]

private theorem lintegral_sq_toLp_eq_ofReal_norm_sq (v : Lp ℝ 2 (volume : Measure ℝ)) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((v x) ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hsq : eLpNorm v 2 volume ^ 2 = ∫⁻ x : ℝ, ‖v x‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable v)]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hnorm : ENNReal.ofReal (‖v‖ ^ 2) = eLpNorm v 2 volume ^ 2 := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]
  rw [hnorm, hsq]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

end PrivateHelpers

/-! ### Constants and carrier structure -/

section ConstantsAndCarrier

/-- Exact normalization constant converting `PaperLib.RealFracSobolev.fracSeminormSq` of order
`1 / 2 - H` into the fractional Brownian Sobolev squared norm for `0 < H < 1 / 2`. -/
def fbmFourierConst (H : ℝ) : ℝ :=
  (H * (1 - 2 * H) / 2) * (TauCeti.RealFracSobolev.gagliardoConst ℝ (1 / 2 - H)).toReal

/-- Definitional formula for `fbmFourierConst`. -/
theorem fbmFourierConst_def (H : ℝ) :
    fbmFourierConst H =
      (H * (1 - 2 * H) / 2) * (TauCeti.RealFracSobolev.gagliardoConst ℝ (1 / 2 - H)).toReal := by
  rfl

/-- Positivity of `fbmFourierConst H` for every Hurst parameter `0 < H < 1 / 2`. -/
theorem fbmFourierConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    0 < fbmFourierConst H := by
  rw [fbmFourierConst_def]
  have hconst_pos : 0 < (TauCeti.RealFracSobolev.gagliardoConst ℝ (1 / 2 - H)).toReal :=
    ENNReal.toReal_pos
      (TauCeti.RealFracSobolev.gagliardoConst_pos (E := ℝ) (1 / 2 - H)).ne'
      (TauCeti.RealFracSobolev.gagliardoConst_ne_top (E := ℝ) (by linarith) (by linarith))
  exact mul_pos (by nlinarith) hconst_pos

/-- The fractional Brownian fractional Sobolev Hilbert space on `[0, 1]` for Hurst parameter
`0 < H < 1 / 2`, realized as real `H^{1/2 - H}(ℝ)` functions vanishing almost everywhere outside
`[0, 1]`. -/
@[ext]
structure FbmSobolevSpace (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1 / 2) where
  /-- The underlying element of `PaperLib.RealFracSobolev ℝ (1 / 2 - H)`. -/
  toFrac : PaperLib.RealFracSobolev ℝ (1 / 2 - H)
  /-- Almost-everywhere vanishing outside the unit interval `[0, 1]`. -/
  ae_zero_compl : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Icc (0 : ℝ) 1 → toFrac.toLp x = 0

namespace FbmSobolevSpace

section Algebraic

variable {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}

/-- The underlying real `L²(ℝ)` element of `u : FbmSobolevSpace H hH0 hH1`. -/
def toLp (u : FbmSobolevSpace H hH0 hH1) : Lp ℝ 2 (volume : Measure ℝ) := u.toFrac.toLp

/-- Definitional formula for `FbmSobolevSpace.toLp`. -/
theorem toLp_def (u : FbmSobolevSpace H hH0 hH1) : u.toLp = u.toFrac.toLp := by rfl

/-- Coercion to a pointwise representative `ℝ → ℝ` via the underlying `L²` function. -/
instance instCoeFun : CoeFun (FbmSobolevSpace H hH0 hH1) (fun _ ↦ ℝ → ℝ) where coe u := u.toLp

@[simp] theorem coe_apply (u : FbmSobolevSpace H hH0 hH1) (x : ℝ) : u x = u.toLp x := by rfl

/-- `FbmSobolevSpace.toFrac` is injective. -/
theorem toFrac_injective : Function.Injective (toFrac (H := H) (hH0 := hH0) (hH1 := hH1)) :=
  fun _ _ h ↦ FbmSobolevSpace.ext h

/-- `FbmSobolevSpace.toLp` is injective. -/
theorem toLp_injective : Function.Injective (toLp (H := H) (hH0 := hH0) (hH1 := hH1)) :=
  fun _ _ h ↦ FbmSobolevSpace.ext (PaperLib.RealFracSobolev.toLp_injective h)

/-- Extensionality via equality of underlying `L²(ℝ)` functions. -/
theorem ext_toLp {u v : FbmSobolevSpace H hH0 hH1} (h : u.toLp = v.toLp) : u = v :=
  toLp_injective h

/-- Zero element of `FbmSobolevSpace H hH0 hH1`. -/
instance instZero : Zero (FbmSobolevSpace H hH0 hH1) where
  zero := ⟨0, by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
    rw [PaperLib.RealFracSobolev.toLp_zero, hx, Pi.zero_apply]⟩

/-- Addition on `FbmSobolevSpace H hH0 hH1`. -/
instance instAdd : Add (FbmSobolevSpace H hH0 hH1) where
  add u v := ⟨u.toFrac + v.toFrac, by
    filter_upwards [Lp.coeFn_add u.toFrac.toLp v.toFrac.toLp, u.ae_zero_compl,
      v.ae_zero_compl] with x hadd hu hv hx
    rw [PaperLib.RealFracSobolev.toLp_add, hadd, Pi.add_apply, hu hx, hv hx, add_zero]⟩

/-- Negation on `FbmSobolevSpace H hH0 hH1`. -/
instance instNeg : Neg (FbmSobolevSpace H hH0 hH1) where
  neg u := ⟨-u.toFrac, by
    filter_upwards [Lp.coeFn_neg u.toFrac.toLp, u.ae_zero_compl] with x hneg hu hx
    rw [PaperLib.RealFracSobolev.toLp_neg, hneg, Pi.neg_apply, hu hx, neg_zero]⟩

/-- Subtraction on `FbmSobolevSpace H hH0 hH1`. -/
instance instSub : Sub (FbmSobolevSpace H hH0 hH1) where
  sub u v := ⟨u.toFrac - v.toFrac, by
    filter_upwards [Lp.coeFn_sub u.toFrac.toLp v.toFrac.toLp, u.ae_zero_compl,
      v.ae_zero_compl] with x hsub hu hv hx
    rw [PaperLib.RealFracSobolev.toLp_sub, hsub, Pi.sub_apply, hu hx, hv hx, sub_self]⟩

/-- Real scalar multiplication on `FbmSobolevSpace H hH0 hH1`. -/
instance instSMulReal : SMul ℝ (FbmSobolevSpace H hH0 hH1) where
  smul c u := ⟨c • u.toFrac, by
    filter_upwards [Lp.coeFn_smul c u.toFrac.toLp, u.ae_zero_compl] with x hsmul hu hx
    rw [PaperLib.RealFracSobolev.toLp_smul, hsmul, Pi.smul_apply, hu hx, smul_zero]⟩

/-- Natural scalar multiplication on `FbmSobolevSpace H hH0 hH1`. -/
instance instSMulNat : SMul ℕ (FbmSobolevSpace H hH0 hH1) where
  smul n u := ⟨n • u.toFrac, by
    have hEq : (n • u.toFrac).toLp = (n : ℝ) • u.toFrac.toLp := by
      rw [← Nat.cast_smul_eq_nsmul ℝ n u.toFrac, PaperLib.RealFracSobolev.toLp_smul]
    filter_upwards [Lp.coeFn_smul (n : ℝ) u.toFrac.toLp, u.ae_zero_compl] with x hsmul hu hx
    rw [hEq, hsmul, Pi.smul_apply, hu hx, smul_zero]⟩

/-- Integer scalar multiplication on `FbmSobolevSpace H hH0 hH1`. -/
instance instSMulInt : SMul ℤ (FbmSobolevSpace H hH0 hH1) where
  smul n u := ⟨n • u.toFrac, by
    have hEq : (n • u.toFrac).toLp = (n : ℝ) • u.toFrac.toLp := by
      rw [← Int.cast_smul_eq_zsmul ℝ n u.toFrac, PaperLib.RealFracSobolev.toLp_smul]
    filter_upwards [Lp.coeFn_smul (n : ℝ) u.toFrac.toLp, u.ae_zero_compl] with x hsmul hu hx
    rw [hEq, hsmul, Pi.smul_apply, hu hx, smul_zero]⟩

@[simp] theorem toFrac_zero : (0 : FbmSobolevSpace H hH0 hH1).toFrac = 0 := by rfl

@[simp] theorem toFrac_add (u v : FbmSobolevSpace H hH0 hH1) :
    (u + v).toFrac = u.toFrac + v.toFrac := by rfl

@[simp] theorem toFrac_neg (u : FbmSobolevSpace H hH0 hH1) : (-u).toFrac = -u.toFrac := by rfl

@[simp] theorem toFrac_sub (u v : FbmSobolevSpace H hH0 hH1) :
    (u - v).toFrac = u.toFrac - v.toFrac := by rfl

@[simp] theorem toFrac_smul (c : ℝ) (u : FbmSobolevSpace H hH0 hH1) :
    (c • u).toFrac = c • u.toFrac := by rfl

@[simp] theorem toLp_zero : (0 : FbmSobolevSpace H hH0 hH1).toLp = 0 := by rfl

@[simp] theorem toLp_add (u v : FbmSobolevSpace H hH0 hH1) :
    (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp] theorem toLp_neg (u : FbmSobolevSpace H hH0 hH1) : (-u).toLp = -u.toLp := by rfl

@[simp] theorem toLp_sub (u v : FbmSobolevSpace H hH0 hH1) :
    (u - v).toLp = u.toLp - v.toLp := by rfl

@[simp] theorem toLp_smul (c : ℝ) (u : FbmSobolevSpace H hH0 hH1) :
    (c • u).toLp = c • u.toLp := by rfl

/-- Additive commutative group structure on `FbmSobolevSpace H hH0 hH1`. -/
instance instAddCommGroup : AddCommGroup (FbmSobolevSpace H hH0 hH1) :=
  fast_instance% toFrac_injective.addCommGroup _ toFrac_zero toFrac_add toFrac_neg toFrac_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `FbmSobolevSpace H hH0 hH1`. -/
instance instModuleReal : Module ℝ (FbmSobolevSpace H hH0 hH1) :=
  fast_instance% toFrac_injective.module ℝ
    { toFun := toFrac, map_zero' := toFrac_zero, map_add' := toFrac_add } toFrac_smul

end Algebraic

end FbmSobolevSpace

end ConstantsAndCarrier

/-! ### Exact Gagliardo double-integral identity and fractional Poincaré inequality -/

section GagliardoAndPoincare

/-- Exact double-integral representation of `TauCeti.RealFracSobolev.gagliardoLIntegral` in
dimension `1` at fractional order `s = 1 / 2 - H`:
`gagliardoLIntegral (1 / 2 - H) v = ∫⁻ p : ℝ × ℝ, ofReal ((v p.1 - v p.2)² / |p.1 - p.2|^{2 - 2H})`.
-/
theorem gagliardoLIntegral_eq_double_lintegral (H : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H) v =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) := by
  set v₀ : ℝ → ℝ := (Lp.aestronglyMeasurable v).aemeasurable.mk v
  have hv₀_meas : Measurable v₀ := (Lp.aestronglyMeasurable v).aemeasurable.measurable_mk
  have hv₀_ae : (v : ℝ → ℝ) =ᵐ[volume] v₀ := (Lp.aestronglyMeasurable v).aemeasurable.ae_eq_mk
  have hdim : (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 - H) = 2 - 2 * H := by
    simp only [Module.finrank_self, Nat.cast_one]; ring
  have hzero_ae : ∀ᵐ h : ℝ ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  have hlhs_v₀ :
      TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H) v =
        ∫⁻ h : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2 / |h| ^ (2 - 2 * H)) := by
    rw [TauCeti.RealFracSobolev.gagliardoLIntegral_def]
    refine lintegral_congr_ae (hzero_ae.mono fun h hh ↦ ?_)
    dsimp only
    have hrpow_eq : ‖h‖ₑ ^ (-((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 - H))) =
        ENNReal.ofReal ((|h| ^ (2 - 2 * H))⁻¹) := by
      rw [hdim, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hh),
        Real.rpow_neg (abs_nonneg h)]
    rw [hrpow_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hv₀_ae,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hv₀_ae]
      with x hx hxh
    simp only [Function.comp_apply] at hxh
    rw [hxh, hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg h) _)),
      div_eq_mul_inv, mul_comm]
  have hmeas_hx : Measurable (Function.uncurry fun h x : ℝ ↦
      ENNReal.ofReal ((v₀ (x + h) - v₀ x) ^ 2 / |h| ^ (2 - 2 * H))) :=
    ((((hv₀_meas.comp (by fun_prop)).sub (hv₀_meas.comp measurable_snd)).pow_const 2).div
      (by fun_prop)).ennreal_ofReal
  have hmeas_xy : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((v₀ p.1 - v₀ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) :=
    ((((hv₀_meas.comp measurable_fst).sub (hv₀_meas.comp measurable_snd)).pow_const 2).div
      (by fun_prop)).ennreal_ofReal
  have hrhs_v₀ :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((v₀ p.1 - v₀ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_volume_prod_of_ae_fst hv₀_ae, ae_volume_prod_of_ae_snd hv₀_ae]
      with p hp1 hp2
    rw [hp1, hp2]
  rw [hlhs_v₀, hrhs_v₀, lintegral_lintegral_swap hmeas_hx.aemeasurable,
    Measure.volume_eq_prod, lintegral_prod _ hmeas_xy.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hshift := (measurePreserving_add_left (volume : Measure ℝ) x).lintegral_comp_emb
    (Homeomorph.addLeft x).measurableEmbedding
    (fun y : ℝ ↦ ENNReal.ofReal ((v₀ x - v₀ y) ^ 2 / |x - y| ^ (2 - 2 * H)))
  rw [← hshift]
  refine lintegral_congr fun h ↦ ?_
  rw [show (v₀ (x + h) - v₀ x) ^ 2 = (v₀ x - v₀ (x + h)) ^ 2 by ring,
    show |x - (x + h)| = |h| by rw [sub_add_cancel_left, abs_neg]]

private theorem setLIntegral_Ioi_rpow_neg {H c : ℝ} (hH1 : H < 1 / 2) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ (-(2 - 2 * H))) =
      ENNReal.ofReal (c ^ (2 * H - 1) / (1 - 2 * H)) := by
  have hlt : -(2 - 2 * H) < -1 := by linarith
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi c)), 0 ≤ t ^ (-(2 - 2 * H)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ Real.rpow_nonneg (hc.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt hc) hnn,
    integral_Ioi_rpow_of_lt hlt hc]
  congr 1
  rw [show -(2 - 2 * H) + 1 = 2 * H - 1 by ring]
  have h12 : 1 - 2 * H ≠ 0 := by linarith
  have h21 : 2 * H - 1 ≠ 0 := by linarith
  field_simp [h12, h21]; ring

private theorem setLIntegral_compl_Icc_sub_rpow_neg {H a b x : ℝ} (hH1 : H < 1 / 2)
    (hax : a < x) (hxb : x < b) :
    ∫⁻ y in (Iio a ∪ Ioi b), ENNReal.ofReal (1 / |x - y| ^ (2 - 2 * H)) =
      ENNReal.ofReal (((x - a) ^ (2 * H - 1) + (b - x) ^ (2 * H - 1)) / (1 - 2 * H)) := by
  have hdisj : Disjoint (Iio a) (Ioi b) := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    have : a < b := hax.trans hxb
    linarith [mem_Iio.mp hy1, mem_Ioi.mp hy2]
  have hleft : ∫⁻ y in Iio a, ENNReal.ofReal (1 / |x - y| ^ (2 - 2 * H)) =
      ENNReal.ofReal ((x - a) ^ (2 * H - 1) / (1 - 2 * H)) := by
    have hpre : (fun y : ℝ ↦ x - y) ⁻¹' Ioi (x - a) = Iio a := by ext y; simp
    have hchg := (measurePreserving_sub_left_real x).setLIntegral_comp_preimage_emb
      (Homeomorph.subLeft x).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(2 - 2 * H)))) (Ioi (x - a))
    rw [hpre] at hchg
    rw [← setLIntegral_Ioi_rpow_neg hH1 (sub_pos.mpr hax), ← hchg]
    refine setLIntegral_congr_fun measurableSet_Iio fun y hy ↦ ?_
    rw [one_div, ← Real.rpow_neg (abs_nonneg _), abs_of_pos (sub_pos.mpr (hy.trans hax))]
  have hright : ∫⁻ y in Ioi b, ENNReal.ofReal (1 / |x - y| ^ (2 - 2 * H)) =
      ENNReal.ofReal ((b - x) ^ (2 * H - 1) / (1 - 2 * H)) := by
    have hpre : (fun y : ℝ ↦ y - x) ⁻¹' Ioi (b - x) = Ioi b := by ext y; simp
    have hchg := (measurePreserving_sub_right volume x).setLIntegral_comp_preimage_emb
      (Homeomorph.subRight x).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(2 - 2 * H)))) (Ioi (b - x))
    rw [hpre] at hchg
    rw [← setLIntegral_Ioi_rpow_neg hH1 (sub_pos.mpr hxb), ← hchg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [one_div, ← Real.rpow_neg (abs_nonneg _), abs_sub_comm,
      abs_of_pos (sub_pos.mpr (hxb.trans hy))]
  rw [lintegral_union measurableSet_Ioi hdisj, hleft, hright,
    ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hax.le) _) (by linarith))
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hxb.le) _) (by linarith)), ← add_div]

namespace FbmSobolevSpace

/-- **Fractional Poincaré inequality on `[0, 1]`**: for every `0 < H < 1 / 2` and
`u : FbmSobolevSpace H hH0 hH1`,
`‖u.toFrac.toLp‖² ≤ (1 / (2 H)) * (fbmFourierConst H * fracSeminormSq u.toFrac)`. -/
theorem norm_toLp_sq_le {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}
    (u : FbmSobolevSpace H hH0 hH1) :
    ‖u.toFrac.toLp‖ ^ 2 ≤
      (1 / (2 * H)) * (fbmFourierConst H * PaperLib.RealFracSobolev.fracSeminormSq u.toFrac) := by
  set F : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal ((u.toFrac.toLp p.1 - u.toFrac.toLp p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
  have hF_prod : AEMeasurable F ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (aestronglyMeasurable_gagliardo_kernel H u.toFrac.toLp).aemeasurable.ennreal_ofReal
  set S : Set ℝ := Iio (0 : ℝ) ∪ Ioi (1 : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Iio.union measurableSet_Ioi
  have hS_eq : S = (Icc (0 : ℝ) 1)ᶜ := by
    ext y; simp only [S, mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_Icc, not_and_or, not_le]
  have hdisj : Disjoint (Ioo (0 : ℝ) 1 ×ˢ S) (S ×ˢ Ioo (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have hx1 : 0 < p.1 ∧ p.1 < 1 := hp1.1
      have hx2 : p.1 < 0 ∨ 1 < p.1 := hp2.1
      rcases hx2 with hlt | hgt <;> linarith
  have hswap : (∫⁻ p in S ×ˢ Ioo (0 : ℝ) 1, F p) = ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ S, F p := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      lintegral_prod _ (hF_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self)),
      lintegral_prod_symm _ (hF_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self))]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    dsimp only [F]
    rw [show (u.toFrac.toLp x - u.toFrac.toLp y) ^ 2 =
      (u.toFrac.toLp y - u.toFrac.toLp x) ^ 2 by ring, abs_sub_comm]
  have hinner_ge : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 / (1 - 2 * H)) * ENNReal.ofReal ((u.toFrac.toLp x) ^ 2) ≤
        ∫⁻ y in S, F (x, y) := fun x hx ↦ by
    have hae_y : ∀ᵐ y ∂(volume.restrict S),
        F (x, y) = ENNReal.ofReal ((u.toFrac.toLp x) ^ 2) *
          ENNReal.ofReal (1 / |x - y| ^ (2 - 2 * H)) := by
      filter_upwards [(ae_restrict_iff' hS_meas).mpr (u.ae_zero_compl.mono fun y hy hyS ↦ by
        rw [hS_eq] at hyS; exact hy hyS)] with y hy0
      dsimp only [F]; rw [hy0, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
    rw [lintegral_congr_ae hae_y, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_compl_Icc_sub_rpow_neg hH1 hx.1 hx.2, mul_comm]
    have h1 : (1 : ℝ) ≤ x ^ (2 * H - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le (by linarith)
    have h2 : (1 : ℝ) ≤ (1 - x) ^ (2 * H - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hx.2]) (by linarith [hx.1])
        (by linarith)
    have hnum :
        2 / (1 - 2 * H) ≤ ((x - 0) ^ (2 * H - 1) + (1 - x) ^ (2 * H - 1)) / (1 - 2 * H) := by
      rw [sub_zero, div_le_div_iff_of_pos_right (by linarith : 0 < 1 - 2 * H)]; linarith
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hnum) zero_le
  have hIoo_norm : (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((u.toFrac.toLp x) ^ 2)) =
      ENNReal.ofReal (‖u.toFrac.toLp‖ ^ 2) := by
    rw [← lintegral_sq_toLp_eq_ofReal_norm_sq u.toFrac.toLp,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae ?_
    have hbd : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ x ≠ 1 :=
      (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ 0).and (by rw [ae_iff]; simp)
    filter_upwards [u.ae_zero_compl, hbd] with x hx ⟨hx0, hx1⟩
    by_cases hmem : x ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem,
        hx fun hc ↦ hmem ⟨lt_of_le_of_ne hc.1 hx0.symm, lt_of_le_of_ne hc.2 hx1⟩,
        zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hlow : ENNReal.ofReal (4 / (1 - 2 * H)) * ENNReal.ofReal (‖u.toFrac.toLp‖ ^ 2) ≤
      TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H) u.toFrac.toLp := by
    rw [gagliardoLIntegral_eq_double_lintegral H u.toFrac.toLp]
    refine le_trans ?_ (by
      rw [← lintegral_union (hS_meas.prod measurableSet_Ioo) hdisj]
      exact setLIntegral_le_lintegral _ _ :
        (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ S, F p) + (∫⁻ p in S ×ˢ Ioo (0 : ℝ) 1, F p) ≤ ∫⁻ p, F p)
    rw [hswap, ← two_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (hF_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self)),
      show ENNReal.ofReal (4 / (1 - 2 * H)) = 2 * ENNReal.ofReal (2 / (1 - 2 * H)) by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring,
      mul_assoc]
    gcongr
    rw [← hIoo_norm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hinner_ge)
  rw [TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq (by linarith) (by linarith)]
    at hlow
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (TauCeti.RealFracSobolev.gagliardoConst_ne_top (by linarith) (by linarith))
      ENNReal.ofReal_ne_top) hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (by norm_num) (by linarith)),
    ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (PaperLib.RealFracSobolev.fracSeminormSq_nonneg u.toFrac)] at hreal
  rw [fbmFourierConst_def]
  have hmul := mul_le_mul_of_nonneg_left hreal (by nlinarith : 0 ≤ H * (1 - 2 * H) / 2)
  have hsimp : H * (1 - 2 * H) / 2 * (4 / (1 - 2 * H) * ‖u.toFrac.toLp‖ ^ 2) =
      2 * H * ‖u.toFrac.toLp‖ ^ 2 := by
    have h12 : 1 - 2 * H ≠ 0 := by linarith
    calc H * (1 - 2 * H) / 2 * (4 / (1 - 2 * H) * ‖u.toFrac.toLp‖ ^ 2)
        = (2 * H * ‖u.toFrac.toLp‖ ^ 2) * ((1 - 2 * H) / (1 - 2 * H)) := by ring
      _ = 2 * H * ‖u.toFrac.toLp‖ ^ 2 := by rw [div_self h12, mul_one]
  rw [hsimp] at hmul
  calc ‖u.toFrac.toLp‖ ^ 2
      = (1 / (2 * H)) * (2 * H * ‖u.toFrac.toLp‖ ^ 2) := by field_simp [hH0.ne']
    _ ≤ (1 / (2 * H)) * (H * (1 - 2 * H) / 2 *
          ((TauCeti.RealFracSobolev.gagliardoConst ℝ (1 / 2 - H)).toReal *
            PaperLib.RealFracSobolev.fracSeminormSq u.toFrac)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / (2 * H)) * (H * (1 - 2 * H) / 2 *
          (TauCeti.RealFracSobolev.gagliardoConst ℝ (1 / 2 - H)).toReal *
          PaperLib.RealFracSobolev.fracSeminormSq u.toFrac) := by ring

end FbmSobolevSpace

end GagliardoAndPoincare

/-! ### Hilbert space structure, completeness, Bochner identity, and constructors -/

namespace FbmSobolevSpace

section HilbertSpace

variable {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}

/-- Inner product core on `FbmSobolevSpace H hH0 hH1`:
`⟪u, v⟫_ℝ = fbmFourierConst H * fracDirichletForm u.toFrac v.toFrac`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (FbmSobolevSpace H hH0 hH1) where
  inner u v := fbmFourierConst H * PaperLib.RealFracSobolev.fracDirichletForm u.toFrac v.toFrac
  conj_inner_symm u v := by
    simp only [conj_trivial, PaperLib.RealFracSobolev.fracDirichletForm_symm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact mul_nonneg (fbmFourierConst_pos hH0 hH1).le
      (PaperLib.RealFracSobolev.fracSeminormSq_def u.toFrac ▸
        PaperLib.RealFracSobolev.fracSeminormSq_nonneg u.toFrac)
  definite u hu := by
    have hpoinc := norm_toLp_sq_le u
    rw [PaperLib.RealFracSobolev.fracSeminormSq_def, hu, mul_zero] at hpoinc
    have hnorm0 : ‖u.toFrac.toLp‖ = 0 := by nlinarith [norm_nonneg u.toFrac.toLp]
    exact toLp_injective ((norm_eq_zero.mp hnorm0).trans toLp_zero.symm)
  add_left u v w := by
    simp only [toFrac_add, PaperLib.RealFracSobolev.fracDirichletForm_add_left]; ring
  smul_left u v r := by
    simp only [toFrac_smul, PaperLib.RealFracSobolev.fracDirichletForm_smul_left, conj_trivial]
    ring

/-- Normed additive commutative group structure on `FbmSobolevSpace H hH0 hH1`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FbmSobolevSpace H hH0 hH1) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `FbmSobolevSpace H hH0 hH1`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (FbmSobolevSpace H hH0 hH1) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `FbmSobolevSpace H hH0 hH1`. -/
theorem inner_def (u v : FbmSobolevSpace H hH0 hH1) :
    ⟪u, v⟫_ℝ =
      fbmFourierConst H * PaperLib.RealFracSobolev.fracDirichletForm u.toFrac v.toFrac := by
  rfl

/-- Squared norm identity: `‖u‖² = fbmFourierConst H * fracSeminormSq u.toFrac`. -/
theorem norm_sq_eq (u : FbmSobolevSpace H hH0 hH1) :
    ‖u‖ ^ 2 = fbmFourierConst H * PaperLib.RealFracSobolev.fracSeminormSq u.toFrac := by
  rw [← real_inner_self_eq_norm_sq, inner_def, PaperLib.RealFracSobolev.fracSeminormSq_def]

/-- Poincaré `L²` norm bound in terms of `‖u‖²`. -/
theorem norm_toLp_sq_le_norm_sq (u : FbmSobolevSpace H hH0 hH1) :
    ‖u.toLp‖ ^ 2 ≤ (1 / (2 * H)) * ‖u‖ ^ 2 := by
  rw [toLp_def, norm_sq_eq]; exact norm_toLp_sq_le u

/-- Upper bound on the full `RealFracSobolev` norm in terms of `‖u‖`. -/
theorem norm_toFrac_le (u : FbmSobolevSpace H hH0 hH1) :
    ‖u.toFrac‖ ≤ Real.sqrt ((fbmFourierConst H)⁻¹ + 1 / (2 * H)) * ‖u‖ := by
  have hc : 0 < fbmFourierConst H := fbmFourierConst_pos hH0 hH1
  have hsq : ‖u.toFrac‖ ^ 2 ≤ ((fbmFourierConst H)⁻¹ + 1 / (2 * H)) * ‖u‖ ^ 2 := by
    rw [PaperLib.RealFracSobolev.norm_sq_eq]
    have hsemi : PaperLib.RealFracSobolev.fracSeminormSq u.toFrac =
        (fbmFourierConst H)⁻¹ * ‖u‖ ^ 2 := by
      rw [norm_sq_eq, inv_mul_cancel_left₀ hc.ne']
    have hlp : ‖u.toFrac.toLp‖ ^ 2 ≤ (1 / (2 * H)) * ‖u‖ ^ 2 := by
      rw [← toLp_def]; exact norm_toLp_sq_le_norm_sq u
    linarith
  have hsq' : ‖u.toFrac‖ ^ 2 ≤
      (Real.sqrt ((fbmFourierConst H)⁻¹ + 1 / (2 * H)) * ‖u‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))

/-- Upper bound on `‖u‖` in terms of the full `RealFracSobolev` norm `‖u.toFrac‖`. -/
theorem norm_le_norm_toFrac (u : FbmSobolevSpace H hH0 hH1) :
    ‖u‖ ≤ Real.sqrt (fbmFourierConst H) * ‖u.toFrac‖ := by
  have hc : 0 < fbmFourierConst H := fbmFourierConst_pos hH0 hH1
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (fbmFourierConst H) * ‖u.toFrac‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, norm_sq_eq]
    exact mul_le_mul_of_nonneg_left (PaperLib.RealFracSobolev.fracSeminormSq_le_norm_sq u.toFrac)
      hc.le
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u.toFrac))

/-- Continuous real-linear embedding into `PaperLib.RealFracSobolev ℝ (1 / 2 - H)`. -/
def toFracCLM : FbmSobolevSpace H hH0 hH1 →L[ℝ] PaperLib.RealFracSobolev ℝ (1 / 2 - H) :=
  LinearMap.mkContinuous
    { toFun := toFrac, map_add' := toFrac_add, map_smul' := toFrac_smul }
    (Real.sqrt ((fbmFourierConst H)⁻¹ + 1 / (2 * H))) norm_toFrac_le

@[simp]
theorem toFracCLM_apply (u : FbmSobolevSpace H hH0 hH1) : toFracCLM u = u.toFrac := by rfl

/-- Continuous real-linear embedding `FbmSobolevSpace H hH0 hH1 →L[ℝ] Lp ℝ 2 volume`. -/
def toLpCLM : FbmSobolevSpace H hH0 hH1 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  PaperLib.RealFracSobolev.toLpCLM.comp toFracCLM

@[simp]
theorem toLpCLM_apply (u : FbmSobolevSpace H hH0 hH1) : toLpCLM u = u.toLp := by
  rw [toLpCLM, ContinuousLinearMap.comp_apply, toFracCLM_apply,
    PaperLib.RealFracSobolev.toLpCLM_apply, toLp_def]

/-- `FbmSobolevSpace H hH0 hH1` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (FbmSobolevSpace H hH0 hH1) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete
    ((toFracCLM (hH0 := hH0) (hH1 := hH1)).uniformContinuous.comp_cauchySeq hu)
  have hlp_lim : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 w₀.toLp) := by
    simpa only [Function.comp_def, toFracCLM_apply, PaperLib.RealFracSobolev.toLpCLM_apply,
      toLp_def] using (PaperLib.RealFracSobolev.toLpCLM.continuous.tendsto w₀).comp hw₀
  have hzero_compl : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Icc (0 : ℝ) 1 → w₀.toLp x = 0 := by
    have hlint0 : ∫⁻ x in (Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal ((w₀.toLp x) ^ 2) = 0 := by
      refine le_antisymm ?_ zero_le
      have htend : Tendsto (fun n ↦ ENNReal.ofReal (‖w₀.toLp - (u n).toLp‖ ^ 2)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n ↦ ‖w₀.toLp - (u n).toLp‖ ^ 2) atTop (𝓝 0) := by
          simp_rw [norm_sub_rev w₀.toLp]
          simpa only [zero_pow two_ne_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp hlp_lim).pow 2
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      refine ge_of_tendsto htend (.of_forall fun n ↦ ?_)
      have hcongr : ∫⁻ x in (Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal ((w₀.toLp x) ^ 2) =
          ∫⁻ x in (Icc (0 : ℝ) 1)ᶜ, ENNReal.ofReal (((w₀.toLp - (u n).toLp) x) ^ 2) := by
        refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Icc.compl).mpr ?_)
        filter_upwards [(u n).ae_zero_compl, Lp.coeFn_sub w₀.toLp (u n).toLp] with x hux hsub hx
        rw [hsub, Pi.sub_apply, toLp_def, hux hx, sub_zero]
      rw [hcongr, ← lintegral_sq_toLp_eq_ofReal_norm_sq (w₀.toLp - (u n).toLp)]
      exact setLIntegral_le_lintegral _ _
    have hmeas_sq : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal ((w₀.toLp x) ^ 2))
        (volume.restrict (Icc (0 : ℝ) 1)ᶜ) :=
      (((Lp.aestronglyMeasurable w₀.toLp).mono_measure Measure.restrict_le_self).pow 2)
        |>.aemeasurable.ennreal_ofReal
    refine ((ae_restrict_iff' measurableSet_Icc.compl).mp
      ((lintegral_eq_zero_iff' hmeas_sq).mp hlint0)).mono fun x hx hxnot ↦ ?_
    nlinarith [sq_nonneg (w₀.toLp x), ENNReal.ofReal_eq_zero.mp (hx hxnot)]
  let u₀ : FbmSobolevSpace H hH0 hH1 := ⟨w₀, hzero_compl⟩
  refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [u₀, toFrac_sub] using norm_le_norm_toFrac (u n - u₀)) ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw₀).const_mul (Real.sqrt (fbmFourierConst H))

/-- Integrability of the Gagliardo difference-quotient kernel on `ℝ × ℝ` for every
`u : FbmSobolevSpace H hH0 hH1`. -/
theorem integrable_gagliardo_kernel (u : FbmSobolevSpace H hH0 hH1) :
    Integrable
      (fun p : ℝ × ℝ ↦ (u.toLp p.1 - u.toLp p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
      (volume : Measure (ℝ × ℝ)) := by
  refine ⟨aestronglyMeasurable_gagliardo_kernel H u.toLp, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity),
    ← gagliardoLIntegral_eq_double_lintegral H u.toLp, toLp_def,
    TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq (by linarith) (by linarith)]
  exact ENNReal.mul_lt_top
    (TauCeti.RealFracSobolev.gagliardoConst_ne_top (by linarith) (by linarith)).lt_top
    ENNReal.ofReal_lt_top

/-- **Exact Gagliardo double-integral norm identity**: for every `u : FbmSobolevSpace H hH0 hH1`,
`‖u‖² = (H (1 - 2H) / 2) * ∫ p : ℝ × ℝ, (u.toLp p.1 - u.toLp p.2)² / |p.1 - p.2|^{2 - 2H}`. -/
theorem norm_sq_eq_double_integral (u : FbmSobolevSpace H hH0 hH1) :
    ‖u‖ ^ 2 = (H * (1 - 2 * H) / 2) *
      ∫ p : ℝ × ℝ, (u.toLp p.1 - u.toLp p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H) := by
  have hof : ENNReal.ofReal
      (∫ p : ℝ × ℝ, (u.toLp p.1 - u.toLp p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) =
      TauCeti.RealFracSobolev.gagliardoConst ℝ (1 / 2 - H) *
        ENNReal.ofReal (PaperLib.RealFracSobolev.fracSeminormSq u.toFrac) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_gagliardo_kernel u)
        (.of_forall fun _ ↦ by positivity),
      ← gagliardoLIntegral_eq_double_lintegral H u.toLp, toLp_def,
      TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq (by linarith) (by linarith)]
  have htoReal := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (PaperLib.RealFracSobolev.fracSeminormSq_nonneg u.toFrac)] at htoReal
  rw [norm_sq_eq, fbmFourierConst_def, htoReal, mul_assoc]

end HilbertSpace

section Constructors

variable {H : ℝ}

/-- Construct an element of `FbmSobolevSpace H hH0 hH1` from any `v : Lp ℝ 2 volume` supported
almost everywhere in `[0, 1]` with finite Gagliardo `lintegral`. -/
def ofGagliardoFinite (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (v : Lp ℝ 2 (volume : Measure ℝ))
    (hv_supp : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Icc (0 : ℝ) 1 → v x = 0)
    (hv_fin : TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H) v ≠ ⊤) :
    FbmSobolevSpace H hH0 hH1 where
  toFrac :=
    { toLp := v
      mem_sobolev := by
        have hs0 : (0 : ℝ) < 1 / 2 - H := by linarith
        have hs1 : (1 / 2 - H : ℝ) < 1 := by linarith
        rw [PaperLib.RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier hs0.le]
        set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (Complex.ofRealCLM.compLp v)
        have hmeas : AEStronglyMeasurable
            (fun ξ : ℝ ↦ ((2 * π * ‖ξ‖) ^ (1 / 2 - H) : ℝ) • F ξ) volume :=
          ((continuous_const.mul continuous_norm).rpow_const
            (fun _ ↦ Or.inr hs0.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
        rw [TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs0 hs1 v] at hv_fin
        have hfour_ne_top :
            (∫⁻ ξ : ℝ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * (1 / 2 - H))) * ‖F ξ‖ₑ ^ 2) ≠ ⊤ :=
          fun htop ↦ hv_fin <| by
            rw [htop, ENNReal.mul_top (TauCeti.RealFracSobolev.gagliardoConst_pos (E := ℝ) _).ne']
        rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
        have hpt : ∀ ξ : ℝ, ‖((2 * π * ‖ξ‖) ^ (1 / 2 - H) : ℝ) • F ξ‖ₑ ^ 2 =
            ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * (1 / 2 - H))) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
          rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _),
            ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm _ 2]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          ((lintegral_congr hpt).trans_ne hfour_ne_top) }
  ae_zero_compl := hv_supp

@[simp]
theorem ofGagliardoFinite_toLp (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (v : Lp ℝ 2 (volume : Measure ℝ))
    (hv_supp : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Icc (0 : ℝ) 1 → v x = 0)
    (hv_fin : TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H) v ≠ ⊤) :
    (ofGagliardoFinite hH0 hH1 v hv_supp hv_fin).toLp = v := by rfl

/-- Construct an element of `FbmSobolevSpace H hH0 hH1` from a real function `f : ℝ → ℝ` whose
truncation `Set.indicator (Set.Icc 0 1) f` lies in `L²(ℝ)` and has finite Gagliardo double
`lintegral`. -/
def ofFunction (hH0 : 0 < H) (hH1 : H < 1 / 2) {f : ℝ → ℝ}
    (hf_lp : MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) f) 2 (volume : Measure ℝ))
    (hf_fin :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        ((Set.indicator (Set.Icc (0 : ℝ) 1) f p.1 - Set.indicator (Set.Icc (0 : ℝ) 1) f p.2) ^ 2 /
          |p.1 - p.2| ^ (2 - 2 * H))) ≠ ⊤) :
    FbmSobolevSpace H hH0 hH1 :=
  ofGagliardoFinite hH0 hH1 (hf_lp.toLp _)
    (by filter_upwards [hf_lp.coeFn_toLp] with x hx hnot; rw [hx, Set.indicator_of_notMem hnot])
    (by
      rw [gagliardoLIntegral_eq_double_lintegral]
      have hcongr :
          (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
            (((hf_lp.toLp _) p.1 - (hf_lp.toLp _) p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) =
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
              ((Set.indicator (Set.Icc (0 : ℝ) 1) f p.1 -
                Set.indicator (Set.Icc (0 : ℝ) 1) f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_volume_prod_of_ae_fst hf_lp.coeFn_toLp,
          ae_volume_prod_of_ae_snd hf_lp.coeFn_toLp] with p hp1 hp2
        rw [hp1, hp2]
      rwa [hcongr])

/-- The `L²` representative of `ofFunction` agrees almost everywhere with
`Set.indicator (Set.Icc 0 1) f`. -/
theorem ofFunction_toLp_ae (hH0 : 0 < H) (hH1 : H < 1 / 2) {f : ℝ → ℝ}
    (hf_lp : MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) f) 2 (volume : Measure ℝ))
    (hf_fin :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        ((Set.indicator (Set.Icc (0 : ℝ) 1) f p.1 - Set.indicator (Set.Icc (0 : ℝ) 1) f p.2) ^ 2 /
          |p.1 - p.2| ^ (2 - 2 * H))) ≠ ⊤) :
    (ofFunction hH0 hH1 hf_lp hf_fin).toLp =ᵐ[volume] Set.indicator (Set.Icc (0 : ℝ) 1) f := by
  exact hf_lp.coeFn_toLp

/-- Exact Gagliardo double-integral squared norm formula for `ofFunction`. -/
theorem norm_sq_ofFunction (hH0 : 0 < H) (hH1 : H < 1 / 2) {f : ℝ → ℝ}
    (hf_lp : MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) f) 2 (volume : Measure ℝ))
    (hf_fin :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        ((Set.indicator (Set.Icc (0 : ℝ) 1) f p.1 - Set.indicator (Set.Icc (0 : ℝ) 1) f p.2) ^ 2 /
          |p.1 - p.2| ^ (2 - 2 * H))) ≠ ⊤) :
    ‖ofFunction hH0 hH1 hf_lp hf_fin‖ ^ 2 = (H * (1 - 2 * H) / 2) *
      ∫ p : ℝ × ℝ,
        (Set.indicator (Set.Icc (0 : ℝ) 1) f p.1 - Set.indicator (Set.Icc (0 : ℝ) 1) f p.2) ^ 2 /
          |p.1 - p.2| ^ (2 - 2 * H) := by
  rw [norm_sq_eq_double_integral]
  congr 1
  refine integral_congr_ae ?_
  have hae := ofFunction_toLp_ae hH0 hH1 hf_lp hf_fin
  filter_upwards [ae_volume_prod_of_ae_fst hae, ae_volume_prod_of_ae_snd hae] with p hp1 hp2
  rw [hp1, hp2]

end Constructors

/-! ### Weighted Fourier linear isometry -/

section WeightedFourier

variable {H : ℝ} {hH0 : 0 < H} {hH1 : H < 1 / 2}

/-- The weighted Fourier real-linear isometry `FbmSobolevSpace H hH0 hH1 →ₗ[ℝ] Lp ℂ 2 volume`
sending `u ↦ √(fbmFourierConst H) • u.toFrac.weightedFourier`. -/
def weightedFourierMap : FbmSobolevSpace H hH0 hH1 →ₗ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := (Real.sqrt (fbmFourierConst H) : ℝ) • u.toFrac.weightedFourier
  map_add' u v := by rw [toFrac_add, PaperLib.RealFracSobolev.weightedFourier_add, smul_add]
  map_smul' c u := by
    simp only [RingHom.id_apply, toFrac_smul, PaperLib.RealFracSobolev.weightedFourier_smul,
      Complex.coe_smul]
    exact smul_comm (Real.sqrt (fbmFourierConst H)) c u.toFrac.weightedFourier

/-- Pointwise evaluation formula for `weightedFourierMap`. -/
theorem weightedFourierMap_apply (u : FbmSobolevSpace H hH0 hH1) :
    weightedFourierMap u = (Real.sqrt (fbmFourierConst H) : ℝ) • u.toFrac.weightedFourier := by
  rfl

/-- `weightedFourierMap` preserves the real inner product:
`⟪u, v⟫_ℝ = Re ⟪weightedFourierMap u, weightedFourierMap v⟫_ℂ`. -/
theorem inner_eq_re_inner_weightedFourierMap (u v : FbmSobolevSpace H hH0 hH1) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪weightedFourierMap u, weightedFourierMap v⟫_ℂ := by
  have hsmul : ∀ (r : ℝ) (w : Lp ℂ 2 (volume : Measure ℝ)), r • w = (r : ℂ) • w := fun r w ↦
    (Complex.coe_smul r w).symm
  rw [weightedFourierMap_apply, weightedFourierMap_apply, hsmul, hsmul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (fbmFourierConst_pos hH0 hH1).le,
    RCLike.re_to_complex, Complex.re_ofReal_mul, inner_def,
    PaperLib.RealFracSobolev.fracDirichletForm_def, RCLike.re_to_complex]

/-- `weightedFourierMap` is a linear isometry: `‖weightedFourierMap u‖ = ‖u‖`. -/
theorem norm_weightedFourierMap (u : FbmSobolevSpace H hH0 hH1) :
    ‖weightedFourierMap u‖ = ‖u‖ := by
  have hsq : ‖weightedFourierMap u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← inner_eq_re_inner_weightedFourierMap,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (weightedFourierMap u), norm_nonneg u]

/-- Almost-everywhere formula for `weightedFourierMap u` in terms of the `L²` Fourier transform
`𝓕 (Complex.ofRealCLM.compLp u.toLp)`. -/
theorem weightedFourierMap_ae (u : FbmSobolevSpace H hH0 hH1) :
    weightedFourierMap u =ᵐ[volume]
      fun ξ : ℝ ↦
        (Real.sqrt (fbmFourierConst H) * (2 * Real.pi * |ξ|) ^ (1 / 2 - H) : ℝ) •
          (𝓕 (Complex.ofRealCLM.compLp u.toLp) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  rw [weightedFourierMap_apply]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (fbmFourierConst H)) u.toFrac.weightedFourier,
    u.toFrac.weightedFourier_ae (by linarith : (0 : ℝ) ≤ 1 / 2 - H)] with ξ hsmul hw
  rw [hsmul, Pi.smul_apply, hw, smul_smul, Real.norm_eq_abs,
    PaperLib.RealFracSobolev.fourierLp_def, toLp_def]

end WeightedFourier

end FbmSobolevSpace

/-! ### Interval indicators, exact `fbmCov H` inner product, and Fourier transform -/

section IndicatorsAndCovariance

/-- Exact evaluation of the Gagliardo double `lintegral` on an interval indicator `1_{(a, b]}`
for `0 < H < 1 / 2` and `a ≤ b`:
`gagliardoLIntegral (1 / 2 - H) 1_{(a, b]} = ENNReal.ofReal (2 * (b - a)^(2H) / (H * (1 - 2H)))`. -/
theorem gagliardoLIntegral_indicatorConstLp_Ioc {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {a b : ℝ} (hab : a ≤ b) :
    TauCeti.RealFracSobolev.gagliardoLIntegral (1 / 2 - H)
      (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne (1 : ℝ)) =
      ENNReal.ofReal (2 * (b - a) ^ (2 * H) / (H * (1 - 2 * H))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hzero : indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := a))
        (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := a)).ne (1 : ℝ) = 0 := by
      refine Lp.ext ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := a) (b := a))
        (hμs := (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := a)).ne)
        (c := (1 : ℝ)), Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2
      rw [h1, Set.Ioc_self, Set.indicator_empty, h2, Pi.zero_apply]
    rw [hzero, gagliardoLIntegral_eq_double_lintegral]
    have h0 : (∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (((0 : Lp ℝ 2 (volume : Measure ℝ)) p.1 -
          (0 : Lp ℝ 2 (volume : Measure ℝ)) p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_volume_prod_of_ae_fst (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)),
        ae_volume_prod_of_ae_snd (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))] with p hp1 hp2
      rw [hp1, hp2]
      simp
    rw [h0, sub_self, Real.zero_rpow (by positivity), mul_zero, zero_div, ENNReal.ofReal_zero]
  · set v : Lp ℝ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne (1 : ℝ)
    set ind : ℝ → ℝ := Set.indicator (Ioo a b) (fun _ ↦ (1 : ℝ))
    have hv_ae : (v : ℝ → ℝ) =ᵐ[volume] ind := by
      have hae_b : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := a) (b := b))
        (hμs := (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne)
        (c := (1 : ℝ)), hae_b] with x hx hxb
      rw [hx]; dsimp only [ind]
      by_cases hmem : x ∈ Ioo a b
      · rw [Set.indicator_of_mem (Ioo_subset_Ioc_self hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (s := Ioc a b) fun h ↦ hmem ⟨h.1, lt_of_le_of_ne h.2 hxb⟩,
          Set.indicator_of_notMem hmem]
    set F : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal ((ind p.1 - ind p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
    have hF_meas : Measurable F := by
      have hm : Measurable ind := measurable_const.indicator measurableSet_Ioo
      exact ((((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const 2).div
        (by fun_prop)).ennreal_ofReal
    rw [gagliardoLIntegral_eq_double_lintegral]
    have hcongr : (∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((v p.1 - v p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) = ∫⁻ p : ℝ × ℝ, F p := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_volume_prod_of_ae_fst hv_ae, ae_volume_prod_of_ae_snd hv_ae]
        with p hp1 hp2
      dsimp only [F]; rw [hp1, hp2]
    rw [hcongr]
    set A : Set (ℝ × ℝ) := Ioo a b ×ˢ (Ioo a b)ᶜ
    set B : Set (ℝ × ℝ) := (Ioo a b)ᶜ ×ˢ Ioo a b
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun p hp1 hp2 ↦ hp2.1 hp1.1
    have hpt_ind : ∀ p : ℝ × ℝ, F p = Set.indicator (A ∪ B) F p := fun p ↦ by
      by_cases h1 : p.1 ∈ Ioo a b <;> by_cases h2 : p.2 ∈ Ioo a b
      · rw [Set.indicator_of_notMem (by simp [A, B, h1, h2])]
        simp [F, ind, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_mem (Or.inl ⟨h1, h2⟩)]
      · rw [Set.indicator_of_mem (Or.inr ⟨h1, h2⟩)]
      · rw [Set.indicator_of_notMem (by simp [A, B, h1, h2])]
        simp [F, ind, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hA_eq_B : (∫⁻ p in B, F p) = ∫⁻ p in A, F p := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        lintegral_prod _ hF_meas.aemeasurable, lintegral_prod_symm _ hF_meas.aemeasurable]
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      dsimp only [F]; rw [show (ind x - ind y) ^ 2 = (ind y - ind x) ^ 2 by ring, abs_sub_comm]
    have hsplit : (∫⁻ p : ℝ × ℝ, F p) = 2 * ∫⁻ x in Ioo a b, ∫⁻ y in (Ioo a b)ᶜ, F (x, y) := by
      rw [lintegral_congr hpt_ind, lintegral_indicator
        ((measurableSet_Ioo.prod measurableSet_Ioo.compl).union
          (measurableSet_Ioo.compl.prod measurableSet_Ioo)),
        lintegral_union (measurableSet_Ioo.compl.prod measurableSet_Ioo) hdisj,
        hA_eq_B, ← two_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ hF_meas.aemeasurable]
    have hcompl_ae : ((Ioo a b)ᶜ : Set ℝ) =ᵐ[volume] (Iio a ∪ Ioi b : Set ℝ) := by
      have hset : (Ioo a b)ᶜ = Iic a ∪ Ici b := by
        ext y; simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]
      rw [hset]
      exact Iio_ae_eq_Iic.symm.union Ioi_ae_eq_Ici.symm
    have hinner_eval : ∀ x ∈ Ioo a b, ∫⁻ y in (Ioo a b)ᶜ, F (x, y) =
        ENNReal.ofReal (((x - a) ^ (2 * H - 1) + (b - x) ^ (2 * H - 1)) / (1 - 2 * H)) := by
      intro x hx
      rw [setLIntegral_congr hcompl_ae, ← setLIntegral_compl_Icc_sub_rpow_neg hH1 hx.1 hx.2]
      refine setLIntegral_congr_fun (measurableSet_Iio.union measurableSet_Ioi) fun y hy ↦ ?_
      have hnoty : y ∉ Ioo a b := fun h ↦ by
        rcases hy with h1 | h2
        · linarith [h.1, mem_Iio.mp h1]
        · linarith [h.2, mem_Ioi.mp h2]
      simp [F, ind, Set.indicator_of_mem hx, Set.indicator_of_notMem hnoty]
    rw [hsplit, setLIntegral_congr_fun measurableSet_Ioo hinner_eval]
    have h0 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * H - 1)) (Ioo 0 (b - a)) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hlt)).mpr (by linarith)
    have hint1 : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (2 * H - 1)) (Ioo a b) volume := by
      have h1 := ((measurePreserving_sub_right (volume : Measure ℝ) a).integrableOn_comp_preimage
        (Homeomorph.subRight a).measurableEmbedding).mpr h0
      rwa [show (fun x : ℝ ↦ x - a) ⁻¹' Ioo 0 (b - a) = Ioo a b by ext x; simp] at h1
    have hint2 : IntegrableOn (fun x : ℝ ↦ (b - x) ^ (2 * H - 1)) (Ioo a b) volume := by
      have h1 := ((measurePreserving_sub_left_real b).integrableOn_comp_preimage
        (Homeomorph.subLeft b).measurableEmbedding).mpr h0
      rwa [show (fun x : ℝ ↦ b - x) ⁻¹' Ioo 0 (b - a) = Ioo a b by ext x; simp] at h1
    have hint_sum : IntegrableOn
        (fun x : ℝ ↦ ((x - a) ^ (2 * H - 1) + (b - x) ^ (2 * H - 1)) / (1 - 2 * H))
        (Ioo a b) volume := (hint1.add hint2).div_const (1 - 2 * H)
    have hnn_sum : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        0 ≤ ((x - a) ^ (2 * H - 1) + (b - x) ^ (2 * H - 1)) / (1 - 2 * H) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        div_nonneg (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)) (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum hnn_sum,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    have hI1 : ∫ x in Ioo a b, (x - a) ^ (2 * H - 1) = (b - a) ^ (2 * H) / (2 * H) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
        intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (2 * H - 1)) a, sub_self,
        integral_rpow (Or.inl (by linarith : -1 < 2 * H - 1)),
        show (2 * H - 1) + 1 = 2 * H by ring, Real.zero_rpow (by positivity), sub_zero]
    have hI2 : ∫ x in Ioo a b, (b - x) ^ (2 * H - 1) = (b - a) ^ (2 * H) / (2 * H) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (2 * H - 1)) b, sub_self,
        integral_rpow (Or.inl (by linarith : -1 < 2 * H - 1)),
        show (2 * H - 1) + 1 = 2 * H by ring, Real.zero_rpow (by positivity), sub_zero]
    rw [integral_div, integral_add hint1 hint2, hI1, hI2]
    have hHne : H ≠ 0 := hH0.ne'
    have h12 : 1 - 2 * H ≠ 0 := by linarith
    field_simp [hHne, h12]; ring

namespace FbmSobolevSpace

/-- Interval indicator element `1_{(a, b]}` in `FbmSobolevSpace H hH0 hH1` for `0 ≤ a ≤ b ≤ 1`. -/
def indicatorIoc {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : FbmSobolevSpace H hH0 hH1 :=
  ofGagliardoFinite hH0 hH1
    (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne (1 : ℝ))
    (by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := a) (b := b))
        (hμs := (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne)
        (c := (1 : ℝ))] with x hx hnot
      rw [hx, Set.indicator_of_notMem (s := Ioc a b)
        fun hmem ↦ hnot ⟨ha.trans hmem.1.le, hmem.2.trans hb⟩])
    (by rw [gagliardoLIntegral_indicatorConstLp_Ioc hH0 hH1 hab]; exact ENNReal.ofReal_ne_top)

/-- The `L²` representative of `indicatorIoc` is `indicatorConstLp 2 ... 1`. -/
@[simp]
theorem indicatorIoc_toLp {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (indicatorIoc hH0 hH1 ha hab hb).toLp =
      indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
        (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne (1 : ℝ) := by
  rfl

/-- Exact squared norm of an interval indicator: `‖1_{(a, b]}‖² = (b - a) ^ (2 * H)`. -/
theorem norm_sq_indicatorIoc {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖indicatorIoc hH0 hH1 ha hab hb‖ ^ 2 = (b - a) ^ (2 * H) := by
  have hgag := gagliardoLIntegral_indicatorConstLp_Ioc hH0 hH1 hab
  rw [← indicatorIoc_toLp hH0 hH1 ha hab hb, toLp_def,
    TauCeti.RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq (by linarith) (by linarith)]
    at hgag
  have hreal := congrArg ENNReal.toReal hgag
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (PaperLib.RealFracSobolev.fracSeminormSq_nonneg _),
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _)) (by nlinarith))] at hreal
  rw [norm_sq_eq, fbmFourierConst_def, mul_assoc, hreal]
  have hden : H * (1 - 2 * H) ≠ 0 := mul_ne_zero hH0.ne' (by linarith)
  calc H * (1 - 2 * H) / 2 * (2 * (b - a) ^ (2 * H) / (H * (1 - 2 * H)))
      = (b - a) ^ (2 * H) * (H * (1 - 2 * H) / (H * (1 - 2 * H))) := by ring
    _ = (b - a) ^ (2 * H) := by rw [div_self hden, mul_one]

/-- Indicator element `1_{[0, t]}` (a.e. equal to `1_{(0, t]}`) in `FbmSobolevSpace H hH0 hH1`
for `t : ℝ≥0` with `t ≤ 1`. -/
def indicator {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ≥0) (ht : t ≤ 1) :
    FbmSobolevSpace H hH0 hH1 :=
  indicatorIoc hH0 hH1 le_rfl t.coe_nonneg (NNReal.coe_le_one.mpr ht)

/-- Definitional formula for `FbmSobolevSpace.indicator`. -/
theorem indicator_def {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ≥0) (ht : t ≤ 1) :
    indicator hH0 hH1 t ht =
      indicatorIoc hH0 hH1 le_rfl t.coe_nonneg (NNReal.coe_le_one.mpr ht) := by rfl

/-- The `L²` representative of `indicator hH0 hH1 t ht` agrees almost everywhere with
`Set.indicator (Set.Ioc 0 t) 1`. -/
theorem indicator_toLp_ae {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ≥0) (ht : t ≤ 1) :
    (indicator hH0 hH1 t ht).toLp =ᵐ[volume]
      Set.indicator (Set.Ioc (0 : ℝ) (t : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  rw [indicator_def, indicatorIoc_toLp]
  exact indicatorConstLp_coeFn

/-- At `t = 0`, `indicator hH0 hH1 0 zero_le_one = 0`. -/
@[simp]
theorem indicator_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    indicator hH0 hH1 0 zero_le_one = 0 := by
  refine ext_toLp (Lp.ext ?_)
  filter_upwards [indicator_toLp_ae hH0 hH1 0 zero_le_one,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2
  rw [h1, NNReal.coe_zero, Set.Ioc_self, Set.indicator_empty, toLp_zero, h2, Pi.zero_apply]

/-- Exact squared norm of `indicator hH0 hH1 t ht`: `‖1_{[0, t]}‖² = t ^ (2 * H)`. -/
theorem norm_sq_indicator {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (t : ℝ≥0) (ht : t ≤ 1) :
    ‖indicator hH0 hH1 t ht‖ ^ 2 = (t : ℝ) ^ (2 * H) := by
  rw [indicator_def, norm_sq_indicatorIoc, sub_zero]

/-- For `s ≤ t ≤ 1`, the difference `indicator t - indicator s` equals `indicatorIoc s t`. -/
theorem indicator_sub_eq_indicatorIoc {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {s t : ℝ≥0} (hs : s ≤ 1) (ht : t ≤ 1) (hst : s ≤ t) :
    indicator hH0 hH1 t ht - indicator hH0 hH1 s hs =
      indicatorIoc hH0 hH1 s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
        (NNReal.coe_le_one.mpr ht) := by
  refine ext_toLp (Lp.ext ?_)
  filter_upwards [Lp.coeFn_sub (indicator hH0 hH1 t ht).toLp (indicator hH0 hH1 s hs).toLp,
    indicator_toLp_ae hH0 hH1 t ht, indicator_toLp_ae hH0 hH1 s hs,
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := (s : ℝ)) (b := (t : ℝ)))
      (hμs := (measure_Ioc_lt_top (μ := (volume : Measure ℝ))
        (a := (s : ℝ)) (b := (t : ℝ))).ne) (c := (1 : ℝ))]
    with x hsub ht_ae hs_ae hst_ae
  rw [toLp_sub, hsub, Pi.sub_apply, ht_ae, hs_ae, indicatorIoc_toLp, hst_ae]
  have hdisj : Disjoint (Ioc (0 : ℝ) (s : ℝ)) (Ioc (s : ℝ) (t : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hunion : Ioc (0 : ℝ) (s : ℝ) ∪ Ioc (s : ℝ) (t : ℝ) = Ioc (0 : ℝ) (t : ℝ) :=
    Set.Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  rw [← hunion, Set.indicator_union_of_disjoint hdisj]
  dsimp only
  rw [add_sub_cancel_left]

/-- Exact increment squared norm:
`‖indicator hH0 hH1 t ht - indicator hH0 hH1 s hs‖² = |t - s| ^ (2 * H)`. -/
theorem norm_sq_indicator_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (s t : ℝ≥0) (hs : s ≤ 1) (ht : t ≤ 1) :
    ‖indicator hH0 hH1 t ht - indicator hH0 hH1 s hs‖ ^ 2 = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
  rcases le_total s t with hst | hts
  · rw [indicator_sub_eq_indicatorIoc hH0 hH1 hs ht hst, norm_sq_indicatorIoc,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  · rw [norm_sub_rev, indicator_sub_eq_indicatorIoc hH0 hH1 ht hs hts, norm_sq_indicatorIoc,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]

/-- **Exact fractional Brownian covariance Gram identity**: for every `0 < H < 1 / 2` and
`s, t ∈ [0, 1]`, `⟪indicator hH0 hH1 s hs, indicator hH0 hH1 t ht⟫_ℝ = fbmCov H s t`. -/
theorem inner_indicator_indicator {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (s t : ℝ≥0) (hs : s ≤ 1) (ht : t ≤ 1) :
    ⟪indicator hH0 hH1 s hs, indicator hH0 hH1 t ht⟫_ℝ = fbmCov H s t := by
  have hpol := norm_sub_sq_real (indicator hH0 hH1 t ht) (indicator hH0 hH1 s hs)
  rw [norm_sq_indicator_sub, norm_sq_indicator, norm_sq_indicator, real_inner_comm] at hpol
  rw [fbmCov_apply]; linarith

/-- Explicit almost-everywhere Fourier transform of `indicator hH0 hH1 t ht`:
`𝓕 1_{(0, t]}(ξ) = t` for `ξ = 0` and `(1 - exp(-2π i ξ t)) / (2π i ξ)` for `ξ ≠ 0`. -/
theorem fourierLp_indicator_ae {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (t : ℝ≥0) (ht : t ≤ 1) :
    (indicator hH0 hH1 t ht).toFrac.fourierLp =ᵐ[volume]
      fun ξ : ℝ ↦
        if ξ = 0 then ((t : ℝ) : ℂ)
        else (1 - Complex.exp (-2 * Real.pi * ξ * (t : ℝ) * Complex.I)) /
          (2 * Real.pi * ξ * Complex.I) := by
  set sIoc : Set ℝ := Set.Ioc (0 : ℝ) (t : ℝ)
  set f : ℝ → ℂ := Set.indicator sIoc (fun _ ↦ (1 : ℂ))
  have hsIoc_meas : MeasurableSet sIoc := measurableSet_Ioc
  have hsIoc_fin : volume sIoc ≠ ⊤ :=
    (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := (t : ℝ))).ne
  have hf1 : Integrable f volume :=
    (integrable_indicator_iff hsIoc_meas).mpr (integrableOn_const hsIoc_fin)
  have hf2 : MemLp f 2 volume :=
    memLp_indicator_const 2 hsIoc_meas.nullMeasurableSet (1 : ℂ) (Or.inr hsIoc_fin)
  have hcomp_eq : Complex.ofRealCLM.compLp (indicator hH0 hH1 t ht).toLp = hf2.toLp f := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (indicator hH0 hH1 t ht).toLp,
      indicator_toLp_ae hH0 hH1 t ht, hf2.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    by_cases hmem : x ∈ sIoc
    · simp [f, sIoc, Set.indicator_of_mem hmem]
    · simp [f, sIoc, Set.indicator_of_notMem hmem]
  have hfour_ae : (indicator hH0 hH1 t ht).toFrac.fourierLp =ᵐ[volume] 𝓕 f := by
    rw [PaperLib.RealFracSobolev.fourierLp_def, ← toLp_def, hcomp_eq]
    exact hf1.coeFn_fourier_toLp hf2
  refine hfour_ae.mono fun ξ hξ ↦ hξ.trans ?_
  rw [Real.fourier_eq']
  have hpt : (fun x : ℝ ↦ Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) • f x) =
      Set.indicator sIoc (fun x : ℝ ↦ Complex.exp ((-2 * π * ξ * Complex.I) * (x : ℂ))) := by
    ext x
    by_cases hmem : x ∈ sIoc
    · simp only [f, Set.indicator_of_mem hmem, smul_eq_mul, mul_one,
        RCLike.inner_apply, conj_trivial]
      congr 1; push_cast; ring
    · simp only [f, Set.indicator_of_notMem hmem, smul_zero]
  rw [hpt, integral_indicator hsIoc_meas]
  dsimp only [sIoc]
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  split_ifs with hξ0
  · subst hξ0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · set c : ℂ := -2 * π * ξ * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hξ0))
      Complex.I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have hexp := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
        (by simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c)
      simpa [mul_div_cancel_right₀ _ hc] using hexp.div_const c
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 (t : ℝ) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, ← sub_div,
      show c * (t : ℝ) = -2 * π * ξ * (t : ℝ) * Complex.I by dsimp only [c]; ring,
      show c = -(2 * π * ξ * Complex.I) by dsimp only [c]; ring, div_neg, ← neg_div, neg_sub]

/-- `FbmSobolevSpace H hH0 hH1` is nontrivial for every `0 < H < 1 / 2`, witnessed by the unit
interval indicator `indicator hH0 hH1 1 le_rfl ≠ 0` with squared norm `1`. -/
instance instNontrivial {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    Nontrivial (FbmSobolevSpace H hH0 hH1) := by
  refine ⟨⟨indicator hH0 hH1 1 le_rfl, 0, fun h ↦ ?_⟩⟩
  have hnorm := norm_sq_indicator hH0 hH1 1 le_rfl
  rw [h, norm_zero, zero_pow two_ne_zero, NNReal.coe_one, Real.one_rpow] at hnorm
  exact zero_ne_one hnorm

end FbmSobolevSpace

end IndicatorsAndCovariance

end ProbabilityTheory
