module

public import PaperLib.Analysis.Sobolev.CircleReal.Operators
public import TauCeti.Analysis.Sobolev.Circle.Slobodeckij

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Lifting, Continuous Multipliers, and Lipschitz Estimates on Real Circle Sobolev Spaces

This module provides the foundational analytical tools used to construct and differentiate real
Nemytskii composition operators on `Sobolev.CircleRealSobolev s`:

1. Classical-to-Sobolev lifting of `C¹` periodic loops whose derivatives belong to `H^s`
   (`0 ≤ s`) into `H^(s + 1)`, with explicit Sobolev norm bounds.
2. Bounded bilinear `L∞ × H⁰ → H⁰` multiplication `mulContinuous` by continuous `2π`-periodic
   real functions.
3. Gagliardo–Slobodeckij invariance of `H^θ` (`0 < θ < 1`) under multiplication by Lipschitz
   continuous periodic functions.
4. Frequency truncation approximation `truncate` and compact-interval uniform continuity helpers.

## Main definitions

* `Sobolev.CircleRealSobolev.mulContinuous`: bounded bilinear multiplication
  `C(AddCircle (2 * π), ℝ) →L[ℝ] CircleRealSobolev 0 →L[ℝ] CircleRealSobolev 0`.

## Main statements

* `Sobolev.CircleRealSobolev.exists_toRealContinuousMap_eq_and_derivative_eq_of_mem`,
  `Sobolev.CircleRealSobolev.exists_toRealContinuousMap_eq_and_derivative_eq`:
  lifting of classically `C¹` periodic loops whose derivatives lie in `H^s` (`0 ≤ s`) into
  `H^(s + 1)`.
* `Sobolev.CircleRealSobolev.exists_inclusion_eq_mulContinuous_of_lipschitzWith`:
  pointwise multiplication by a Lipschitz periodic function preserves `H^θ` for `0 < θ < 1`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, Section 3.
* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real TauCeti Topology
open scoped ENNReal NNReal Sobolev.CircleRealSobolev

namespace Sobolev.CircleRealSobolev

variable {s θ : ℝ}

/-! ### Classical-to-Sobolev lifting -/

/-- Lift a classically `C¹` `2π`-periodic function `F` whose derivative `g` lies in `H^s`
(`0 ≤ s`) into `H^(s + 1)`, with explicit norm control `‖w‖² ≤ ‖F‖² + 4 ‖v‖²`. -/
theorem exists_toRealContinuousMap_eq_and_derivative_eq_of_mem (hs : 0 ≤ s)
    (F g : C(AddCircle (2 * π), ℝ))
    (hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y) (g x) x)
    (v : CircleRealSobolev s) (hgv : ofRealContinuousMap g = inclusion hs v) :
    ∃ w : CircleRealSobolev (s + 1),
      toRealContinuousMap (by linarith) w = F ∧
      derivative le_rfl w = v ∧
      ‖w‖ ^ 2 ≤ ‖F‖ ^ 2 + 4 * ‖v‖ ^ 2 := by
  let Fℂ : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x ↦ (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  let gℂ : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hFℂ : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Fℂ y) (gℂ x) x := fun x ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hF x)
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  have hvcoeff (n : ℤ) : v.coeff n = (I * n : ℂ) * (ofRealContinuousMap F).coeff n := by
    have h1 := congrArg (fun u : CircleRealSobolev 0 ↦ u.coeff n) hgv
    simp only [coeff_inclusion, coeff_ofRealContinuousMap] at h1
    rw [← h1, coeff_ofRealContinuousMap]
    change AddCircle.fourierCoeff (⇑gℂ) n = (I * n : ℂ) * AddCircle.fourierCoeff (⇑Fℂ) n
    rw [TauCeti.fourierCoeff_of_hasDerivAt hFℂ gℂ.continuous n, smul_eq_mul]
    congr 1
    push_cast
    field_simp [h2pi]
  let c : ℤ → ℂ := (ofRealContinuousMap F).coeff
  have hc_neg (n : ℤ) : c (-n) = star (c n) := (ofRealContinuousMap F).coeff_neg n
  have hc_bound (n : ℤ) :
      (CircleSobolev.weight (s + 1) n * ‖c n‖) ^ 2 ≤
        (if n = 0 then ‖F‖ ^ 2 else 0) +
          4 * (CircleSobolev.weight s n * ‖v.coeff n‖) ^ 2 := by
    by_cases hn : n = 0
    · subst hn
      have hc0 : ‖c 0‖ ≤ ‖F‖ := by
        have h0 := norm_coeff_le (ofRealContinuousMap F) 0
        simp only [neg_zero, CircleSobolev.weight_def, Int.cast_zero, abs_zero, add_zero,
          Real.one_rpow] at h0
        rw [_root_.one_mul] at h0
        exact h0.trans (norm_ofRealContinuousMap_le F)
      have hc0_sq : (CircleSobolev.weight (s + 1) 0 * ‖c 0‖) ^ 2 ≤ ‖F‖ ^ 2 := by
        simpa [CircleSobolev.weight_def] using pow_le_pow_left₀ (norm_nonneg (c 0)) hc0 2
      have hnonneg : 0 ≤ 4 * (CircleSobolev.weight s 0 * ‖v.coeff 0‖) ^ 2 := by positivity
      simpa only [ite_true] using hc0_sq.trans (le_add_of_nonneg_right hnonneg)
    · have hn1 : 1 ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn
      have hvn : ‖v.coeff n‖ = |(n : ℝ)| * ‖c n‖ := by
        simp [hvcoeff, c]
      have hw : CircleSobolev.weight (s + 1) n * ‖c n‖ ≤
          2 * (CircleSobolev.weight s n * ‖v.coeff n‖) := by
        rw [CircleSobolev.weight_add, CircleSobolev.weight_def 1, Real.rpow_one, hvn]
        have hws := CircleSobolev.weight_nonneg s n
        calc
          CircleSobolev.weight s n * (1 + |(n : ℝ)|) * ‖c n‖
            ≤ CircleSobolev.weight s n * (2 * |(n : ℝ)|) * ‖c n‖ := by
              gcongr
              linarith
          _ = 2 * (CircleSobolev.weight s n * (|(n : ℝ)| * ‖c n‖)) := by ring
      have hsq : (CircleSobolev.weight (s + 1) n * ‖c n‖) ^ 2 ≤
          4 * (CircleSobolev.weight s n * ‖v.coeff n‖) ^ 2 := by
        have hpow := pow_le_pow_left₀
          (mul_nonneg (CircleSobolev.weight_nonneg _ n) (norm_nonneg _)) hw 2
        linarith [hpow]
      simpa only [hn, ite_false, zero_add] using hsq
  have hsum_ite : Summable fun n : ℤ ↦ (if n = 0 then ‖F‖ ^ 2 else 0 : ℝ) := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  have hsum_v : Summable fun n : ℤ ↦ 4 * (CircleSobolev.weight s n * ‖v.coeff n‖) ^ 2 :=
    (hasSum_sq_weight_mul_norm_coeff v).summable.mul_left 4
  have hsum : Summable fun n : ℤ ↦ (CircleSobolev.weight (s + 1) n * ‖c n‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hc_bound (hsum_ite.add hsum_v)
  let w : CircleRealSobolev (s + 1) := ofRealCoeffOfSummable c hc_neg hsum
  refine ⟨w, ?_, ?_, ?_⟩
  · have hs1 : 1 / 2 < s + 1 := by linarith
    have hcont : CircleSobolev.toContinuousMap (2 * π) hs1 w.toComplex = Fℂ := by
      refine (CircleSobolev.toContinuousMap_eq_iff (2 * π) hs1 w.toComplex Fℂ).2 fun n ↦ ?_
      simp [w, c, Fℂ]
    ext x
    have hx := congrArg Complex.re (congrArg (fun φ : C(AddCircle (2 * π), ℂ) ↦ φ x) hcont)
    simpa [toRealContinuousMap_apply, Fℂ] using hx
  · refine ext_coeff fun n ↦ ?_
    rw [coeff_derivative, hvcoeff]
    rfl
  · have hwsum := hasSum_sq_weight_mul_norm_coeff w
    have hite : HasSum (fun n : ℤ ↦ (if n = 0 then ‖F‖ ^ 2 else 0 : ℝ)) (‖F‖ ^ 2) :=
      hasSum_ite_eq (0 : ℤ) (‖F‖ ^ 2)
    have hvs := (hasSum_sq_weight_mul_norm_coeff v).mul_left 4
    have hbound := hite.add hvs
    rw [← hwsum.tsum_eq, ← hbound.tsum_eq]
    exact hsum.tsum_le_tsum (fun n ↦ hc_bound n) hbound.summable

/-- If a Sobolev element `w` (`1 / 2 < s`) embeds in `H⁰` as `ofRealContinuousMap F`, then its
continuous representative equals `F`. -/
theorem toRealContinuousMap_eq_of_inclusion_eq_ofRealContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    {w : CircleRealSobolev s} {F : C(AddCircle (2 * π), ℝ)}
    (h : inclusion (by linarith : 0 ≤ s) w = ofRealContinuousMap F) :
    toRealContinuousMap hs w = F := by
  let Fℂ : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x ↦ (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  have hcont : CircleSobolev.toContinuousMap (2 * π) hs w.toComplex = Fℂ := by
    refine (CircleSobolev.toContinuousMap_eq_iff (2 * π) hs w.toComplex Fℂ).2 fun n ↦ ?_
    have hn := congrArg (fun a : CircleRealSobolev 0 ↦ a.coeff n) h
    simpa [coeff_inclusion, coeff_ofRealContinuousMap, Fℂ] using hn.symm
  ext x
  have hx := congrArg Complex.re (congrArg (fun φ : C(AddCircle (2 * π), ℂ) ↦ φ x) hcont)
  simpa [toRealContinuousMap_apply, Fℂ] using hx

/-- Lift a classically `C¹` `2π`-periodic function `F` with continuous derivative `g` into
`CircleRealSobolev 1`, with `‖w‖² ≤ 2 ‖F‖² + 2 ‖g‖²`. -/
theorem exists_toRealContinuousMap_eq_and_derivative_eq
    (F g : C(AddCircle (2 * π), ℝ))
    (hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y) (g x) x) :
    ∃ w : CircleRealSobolev 1,
      toRealContinuousMap (by norm_num) w = F ∧
      derivative (show (0 : ℝ) + 1 ≤ 1 by norm_num) w = ofRealContinuousMap g ∧
      ‖w‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
  obtain ⟨w₀, hFw₀, hdw₀, _⟩ := exists_toRealContinuousMap_eq_and_derivative_eq_of_mem le_rfl F g hF
    (ofRealContinuousMap g) (inclusion_refl _).symm
  let w : CircleRealSobolev 1 := ofRealCoeffOfSummable w₀.coeff w₀.coeff_neg_eq
    (by simpa only [zero_add] using (hasSum_sq_weight_mul_norm_coeff w₀).summable)
  have hw_coeff (n : ℤ) : w.coeff n = w₀.coeff n := by simp [w]
  have hw0 : inclusion (show (0 : ℝ) ≤ 1 by norm_num) w = ofRealContinuousMap F := by
    have hw₀_inc : inclusion (show (0 : ℝ) ≤ 0 + 1 by norm_num) w₀ = ofRealContinuousMap F := by
      rw [← hFw₀, ofRealContinuousMap_toRealContinuousMap]
    refine ext_coeff fun n ↦ ?_
    have h1 := congrArg (fun a : CircleRealSobolev 0 ↦ a.coeff n) hw₀_inc
    simpa [hw_coeff] using h1
  have hFw : toRealContinuousMap (by norm_num) w = F :=
    toRealContinuousMap_eq_of_inclusion_eq_ofRealContinuousMap (by norm_num) hw0
  have hdw : derivative (show (0 : ℝ) + 1 ≤ 1 by norm_num) w = ofRealContinuousMap g := by
    refine ext_coeff fun n ↦ ?_
    have h1 := congrArg (fun a : CircleRealSobolev 0 ↦ a.coeff n) hdw₀
    simpa [hw_coeff] using h1
  have hnorm : ‖w‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
    have hsq := norm_sq_le_of_derivative (by norm_num : (0 : ℝ) + 1 = 1) w
    rw [hw0, hdw] at hsq
    have h1 := norm_ofRealContinuousMap_le F
    have h2 := norm_ofRealContinuousMap_le g
    nlinarith [norm_nonneg F, norm_nonneg g, norm_nonneg (ofRealContinuousMap F),
      norm_nonneg (ofRealContinuousMap g)]
  exact ⟨w, hFw, hdw, hnorm⟩

/-! ### Bounded `L∞ × H⁰ → H⁰` multiplication by continuous functions -/

private def mulContinuousFun (f : C(AddCircle (2 * π), ℝ)) (v : CircleRealSobolev 0) :
    CircleRealSobolev 0 :=
  toLpₗᵢ.symm
    ((ContinuousLinearMap.mul ℝ ℝ).holderL
      (AddCircle.haarAddCircle (T := 2 * π)) ⊤ 2 2
      (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℝ f) (toLpₗᵢ v))

private theorem norm_mulContinuousFun_le (f : C(AddCircle (2 * π), ℝ)) (v : CircleRealSobolev 0) :
    ‖mulContinuousFun f v‖ ≤ ‖f‖ * ‖v‖ := by
  rw [mulContinuousFun, LinearIsometryEquiv.norm_map]
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hhold := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2)
    (ContinuousMap.toLp (E := ℝ) ⊤ (AddCircle.haarAddCircle (T := 2 * π)) ℝ f)
    (toLpₗᵢ v)
  have htop : ‖ContinuousMap.toLp (E := ℝ) ⊤
      (AddCircle.haarAddCircle (T := 2 * π)) ℝ f‖ ≤ ‖f‖ := by
    have hop := ContinuousMap.toLp_norm_le (E := ℝ) (p := (⊤ : ℝ≥0∞)) (𝕜 := ℝ)
      (AddCircle.haarAddCircle (T := 2 * π))
    simp only [ENNReal.toReal_top, inv_zero] at hop
    exact ((ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℝ).le_opNorm f).trans
      (by simpa using mul_le_mul_of_nonneg_right hop (norm_nonneg f))
  calc
    ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (AddCircle.haarAddCircle (T := 2 * π)) ⊤ 2 2
        (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℝ f) (toLpₗᵢ v)‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          ‖ContinuousMap.toLp ⊤ (AddCircle.haarAddCircle (T := 2 * π)) ℝ f‖ *
          ‖toLpₗᵢ v‖ := hhold
    _ ≤ 1 * ‖f‖ * ‖v‖ := by
          rw [toLpₗᵢ.norm_map]
          gcongr
    _ = ‖f‖ * ‖v‖ := by rw [_root_.one_mul]

/-- Continuous bilinear multiplication of an `H⁰` function by a continuous `2π`-periodic real
function, satisfying `‖mulContinuous f v‖ ≤ ‖f‖ * ‖v‖`. -/
def mulContinuous :
    C(AddCircle (2 * π), ℝ) →L[ℝ] CircleRealSobolev 0 →L[ℝ] CircleRealSobolev 0 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ mulContinuousFun
      (fun f₁ f₂ v ↦ by
        dsimp only [mulContinuousFun]
        rw [map_add, map_add, FunLike.coe_add, Pi.add_apply, map_add])
      (fun c f v ↦ by
        dsimp only [mulContinuousFun]
        rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, map_smul])
      (fun f v₁ v₂ ↦ by
        dsimp only [mulContinuousFun]
        rw [map_add, map_add, map_add])
      (fun c f v ↦ by
        dsimp only [mulContinuousFun]
        rw [map_smul, map_smul, map_smul]))
    1 fun f v ↦ by
      rw [LinearMap.mk₂_apply, _root_.one_mul]
      exact norm_mulContinuousFun_le f v

/-- The `L²` function of `mulContinuous f v` is `x ↦ f x * toLpₗᵢ v x` almost everywhere. -/
theorem toLpₗᵢ_mulContinuous_ae (f : C(AddCircle (2 * π), ℝ)) (v : CircleRealSobolev 0) :
    toLpₗᵢ (mulContinuous f v) =ᵐ[AddCircle.haarAddCircle] fun x ↦ f x * toLpₗᵢ v x := by
  have happ : mulContinuous f v = mulContinuousFun f v := rfl
  rw [happ, mulContinuousFun, toLpₗᵢ.apply_symm_apply]
  have h1 := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (μ := AddCircle.haarAddCircle (T := 2 * π))
    (p := ⊤) (q := 2) (r := 2) (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℝ f) (toLpₗᵢ v)
  have h2 := ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℝ)
    (AddCircle.haarAddCircle (T := 2 * π)) f
  filter_upwards [h1, h2] with x hx1 hx2
  rw [ContinuousLinearMap.holderL_apply_apply, hx1, ContinuousLinearMap.mul_apply']
  change (ContinuousMap.toLp (E := ℝ) ⊤ (AddCircle.haarAddCircle (T := 2 * π)) ℝ f x) *
      toLpₗᵢ v x = f x * toLpₗᵢ v x
  rw [hx2]

/-- Norm bound `‖mulContinuous f v‖ ≤ ‖f‖ * ‖v‖`. -/
theorem norm_mulContinuous_le (f : C(AddCircle (2 * π), ℝ)) (v : CircleRealSobolev 0) :
    ‖mulContinuous f v‖ ≤ ‖f‖ * ‖v‖ :=
  norm_mulContinuousFun_le f v

/-- Operator-norm bound `‖mulContinuous‖ ≤ 1`. -/
theorem opNorm_mulContinuous_le : ‖mulContinuous‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- On continuous maps, `mulContinuous` recovers `ofRealContinuousMap (f * g)`. -/
@[simp]
theorem mulContinuous_ofRealContinuousMap (f g : C(AddCircle (2 * π), ℝ)) :
    mulContinuous f (ofRealContinuousMap g) = ofRealContinuousMap (f * g) := by
  refine toLpₗᵢ.injective (Lp.ext ?_)
  rw [toLpₗᵢ_ofRealContinuousMap]
  filter_upwards [toLpₗᵢ_mulContinuous_ae f (ofRealContinuousMap g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (AddCircle.haarAddCircle (T := 2 * π)) g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (AddCircle.haarAddCircle (T := 2 * π)) (f * g)]
    with x hx1 hx2 hx3
  rw [hx1, toLpₗᵢ_ofRealContinuousMap, hx2, hx3, mul_apply]

/-- For `1 / 2 < s`, `mulContinuous` agrees with `mul hs` after inclusion into `H⁰`. -/
theorem mulContinuous_toRealContinuousMap_inclusion (hs : 1 / 2 < s) (u v : CircleRealSobolev s) :
    mulContinuous (toRealContinuousMap hs u) (inclusion (by linarith) v) =
      inclusion (by linarith) (mul hs u v) := by
  rw [← ofRealContinuousMap_toRealContinuousMap hs v, mulContinuous_ofRealContinuousMap,
    ← toRealContinuousMap_mul hs u v, ofRealContinuousMap_toRealContinuousMap]

/-! ### Lipschitz multipliers on fractional spaces `H^θ` (`0 < θ < 1`) -/

/-- A continuous `2π`-periodic function whose lift has bounded derivative `|f' x| ≤ K` is
`K`-Lipschitz on `AddCircle (2 * π)`. -/
private theorem lipschitzWith_of_hasDerivAt_addCircle {f : C(AddCircle (2 * π), ℝ)} {f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f y) (f' x) x) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, |f' x| ≤ K) : LipschitzWith K.toNNReal f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  set k := round ((2 * π)⁻¹ * (x - y))
  have hk : ((k * (2 * π) : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hy : ((y : ℝ) : AddCircle (2 * π)) = ((y + k * (2 * π) : ℝ) : AddCircle (2 * π)) := by
    rw [AddCircle.coe_add, hk, add_zero]
  have hdist : dist (x : AddCircle (2 * π)) y = |x - (y + k * (2 * π))| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq, sub_add_eq_sub_sub]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ f z) (f' := f') (s := Set.univ)
    (fun z _ ↦ (hf z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hK z)
    (Set.mem_univ (y + k * (2 * π))) (Set.mem_univ x)
  simp only [Real.norm_eq_abs] at hmvt
  rw [← hy] at hmvt
  rw [Real.dist_eq, Real.coe_toNNReal K hK0, hdist]
  exact hmvt

/-- Radial integral bound on `AddCircle (2 * π)`: for `0 < θ < 1`,
`∫⁻ h, ‖h‖ ^ (1 - 2 * θ) dh ≤ 2 * π ^ (2 - 2 * θ) / (2 - 2 * θ)`. -/
private theorem lintegral_norm_rpow_one_sub_two_mul_le (hθ1 : θ < 1) :
    ∫⁻ h : AddCircle (2 * π), ENNReal.ofReal (‖h‖ ^ (1 - 2 * θ)) ≤
      ENNReal.ofReal (2 * π ^ (2 - 2 * θ) / (2 - 2 * θ)) := by
  let g : ℝ → ℝ≥0∞ := (Set.Icc 0 π).indicator fun t ↦ ENNReal.ofReal (t ^ (1 - 2 * θ))
  have hg : Measurable g :=
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Icc
  have hle_pt (h : AddCircle (2 * π)) : ENNReal.ofReal (‖h‖ ^ (1 - 2 * θ)) = g ‖h‖ := by
    have hnorm : ‖h‖ ≤ π := by
      have h1 := AddCircle.norm_le_half_period (2 * π) Real.two_pi_pos.ne' (x := h)
      rw [abs_of_pos Real.two_pi_pos] at h1
      linarith
    have hmem : ‖h‖ ∈ Set.Icc (0 : ℝ) π := ⟨norm_nonneg h, hnorm⟩
    simp [g, Set.indicator_of_mem hmem]
  simp_rw [hle_pt]
  have h1 := AddCircle.lintegral_comp_norm_le (T := 2 * π) hg
  have h2 : ∫⁻ t in Set.Ioi (0 : ℝ), g t =
      ∫⁻ t in Set.Ioo (0 : ℝ) π, ENNReal.ofReal (t ^ (1 - 2 * θ)) := by
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Icc 0 π = Set.Ioc 0 π := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨ht0, _, htp⟩ ↦ ⟨ht0, htp⟩, fun ⟨ht0, htp⟩ ↦ ⟨ht0, ht0.le, htp⟩⟩
    calc
      ∫⁻ t in Set.Ioi (0 : ℝ), g t
        = ∫⁻ t in Set.Ioi (0 : ℝ) ∩ Set.Icc 0 π, ENNReal.ofReal (t ^ (1 - 2 * θ)) := by
            simp [g, lintegral_indicator measurableSet_Icc, Measure.restrict_restrict,
              Set.inter_comm]
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) π, ENNReal.ofReal (t ^ (1 - 2 * θ)) := by
            rw [hset]
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) π, ENNReal.ofReal (t ^ (1 - 2 * θ)) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [h2, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) Real.pi_pos.le] at h1
  have hpos : 0 < 2 - 2 * θ := by linarith
  refine h1.trans (le_of_eq ?_)
  rw [show (1 - 2 * θ) + 1 = 2 - 2 * θ by ring, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- For `0 < θ < 1`, multiplying an element `b ∈ H^θ` by a `K`-Lipschitz continuous periodic
function `f` preserves `H^θ`, with uniform bound `‖w‖ ≤ C(θ) * (‖f‖ + K) * ‖b‖`. -/
theorem exists_inclusion_eq_mulContinuous_of_lipschitzWith (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : C(AddCircle (2 * π), ℝ)) {K : ℝ≥0}, LipschitzWith K f →
        ∀ b : CircleRealSobolev θ, ∃ w : CircleRealSobolev θ,
          inclusion hθ0.le w = mulContinuous f (inclusion hθ0.le b) ∧
          ‖w‖ ≤ C * (‖f‖ + K) * ‖b‖ := by
  obtain ⟨C₀, hC₀_top, hC₀⟩ :=
    CircleSobolev.exists_norm_sq_le_slobodeckijEnergy (E := ℂ) (2 * π) hθ0.le
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    CircleSobolev.exists_slobodeckijEnergy_le (E := ℂ) (2 * π) hθ0 hθ1
  set Iθ : ℝ := 2 * π ^ (2 - 2 * θ) / (2 - 2 * θ)
  have hIθ_nonneg : 0 ≤ Iθ := by
    have : 0 < 2 - 2 * θ := by linarith
    positivity
  set C : ℝ := √(1 + C₀.toReal * (2 * C₁ + 2 * Iθ))
  refine ⟨C, Real.sqrt_nonneg _, fun f K hf b ↦ ?_⟩
  let b₀ : CircleRealSobolev 0 := inclusion hθ0.le b
  let w₀ : CircleRealSobolev 0 := mulContinuous f b₀
  have hrot_bound (h : AddCircle (2 * π)) :
      ‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ ≤
        ‖f‖ * ‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ + K * ‖h‖ * ‖b‖ := by
    have hae_w : CircleSobolev.toLpₗᵢ (2 * π)
        (CircleSobolev.rotate h w₀.toComplex - w₀.toComplex) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ ((f (x + h) * toLpₗᵢ b₀ (x + h) - f x * toLpₗᵢ b₀ x : ℝ) : ℂ) := by
      have hw_tr : (fun x ↦ ((toLpₗᵢ w₀ (x + h) : ℝ) : ℂ)) =ᵐ[AddCircle.haarAddCircle]
          fun x ↦ ((f (x + h) * toLpₗᵢ b₀ (x + h) : ℝ) : ℂ) := by
        have hcomp :=
          (measurePreserving_add_right AddCircle.haarAddCircle h).quasiMeasurePreserving.ae_eq_comp
            (toLpₗᵢ_mulContinuous_ae f b₀)
        filter_upwards [hcomp] with x hx
        exact congrArg Complex.ofReal hx
      have hof_tr :=
        (measurePreserving_add_right AddCircle.haarAddCircle h).quasiMeasurePreserving.ae_eq_comp
          (ofReal_toLpₗᵢ_ae w₀)
      filter_upwards
        [Lp.coeFn_sub (CircleSobolev.toLpₗᵢ (2 * π) (CircleSobolev.rotate h w₀.toComplex))
          (CircleSobolev.toLpₗᵢ (2 * π) w₀.toComplex),
        CircleSobolev.toLpₗᵢ_rotate h w₀.toComplex, hof_tr, hw_tr,
        ofReal_toLpₗᵢ_ae w₀, toLpₗᵢ_mulContinuous_ae f b₀] with x hsub hrot hof1 htr hof2 hm
      have hof1' : CircleSobolev.toLpₗᵢ (2 * π) w₀.toComplex (x + h) =
          ((toLpₗᵢ w₀ (x + h) : ℝ) : ℂ) := hof1.symm
      rw [map_sub, hsub, Pi.sub_apply, hrot, Function.comp_apply, hof1', htr, ← hof2, hm,
        ← Complex.ofReal_sub]
    have hae_b : CircleSobolev.toLpₗᵢ (2 * π)
        (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ ((toLpₗᵢ b₀ (x + h) - toLpₗᵢ b₀ x : ℝ) : ℂ) := by
      have hof_tr :=
        (measurePreserving_add_right AddCircle.haarAddCircle h).quasiMeasurePreserving.ae_eq_comp
          (ofReal_toLpₗᵢ_ae b₀)
      filter_upwards
        [Lp.coeFn_sub (CircleSobolev.toLpₗᵢ (2 * π) (CircleSobolev.rotate h b₀.toComplex))
          (CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex),
        CircleSobolev.toLpₗᵢ_rotate h b₀.toComplex, hof_tr,
        ofReal_toLpₗᵢ_ae b₀] with x hsub hrot h1 h2
      have h1' : CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex (x + h) =
          ((toLpₗᵢ b₀ (x + h) : ℝ) : ℂ) := h1.symm
      rw [map_sub, hsub, Pi.sub_apply, hrot, Function.comp_apply, h1', ← h2, ← Complex.ofReal_sub]
    let φ₁ : AddCircle (2 * π) → ℝ := fun x ↦
      ‖f‖ * ‖CircleSobolev.toLpₗᵢ (2 * π) (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex) x‖
    let φ₂ : AddCircle (2 * π) → ℝ := fun x ↦
      ((K : ℝ) * ‖h‖) * ‖CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex x‖
    have hle_ae : ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 2 * π)),
        ‖CircleSobolev.toLpₗᵢ (2 * π) (CircleSobolev.rotate h w₀.toComplex - w₀.toComplex) x‖ ≤
          ‖φ₁ x + φ₂ x‖ := by
      filter_upwards [hae_w, hae_b, ofReal_toLpₗᵢ_ae b₀] with x hwx hbx hbx0
      rw [hwx, Complex.norm_real, Real.norm_eq_abs]
      have hbx' : |toLpₗᵢ b₀ (x + h) - toLpₗᵢ b₀ x| =
          ‖CircleSobolev.toLpₗᵢ (2 * π)
            (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex) x‖ := by
        rw [hbx, Complex.norm_real, Real.norm_eq_abs]
      have hbx0' : |toLpₗᵢ b₀ x| = ‖CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex x‖ := by
        rw [← hbx0, Complex.norm_real, Real.norm_eq_abs]
      have hdecomp : f (x + h) * toLpₗᵢ b₀ (x + h) - f x * toLpₗᵢ b₀ x =
          f (x + h) * (toLpₗᵢ b₀ (x + h) - toLpₗᵢ b₀ x) + (f (x + h) - f x) * toLpₗᵢ b₀ x := by
        ring
      have hf1 : |f (x + h)| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x + h)
      have hf2 : |f (x + h) - f x| ≤ K * ‖h‖ := by
        simpa [dist_eq_norm, Real.dist_eq, add_sub_cancel_left] using hf.dist_le_mul (x + h) x
      rw [hdecomp]
      calc
        |f (x + h) * (toLpₗᵢ b₀ (x + h) - toLpₗᵢ b₀ x) + (f (x + h) - f x) * toLpₗᵢ b₀ x|
          ≤ |f (x + h)| * |toLpₗᵢ b₀ (x + h) - toLpₗᵢ b₀ x| +
              |f (x + h) - f x| * |toLpₗᵢ b₀ x| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ ‖f‖ * ‖CircleSobolev.toLpₗᵢ (2 * π)
              (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex) x‖ +
              ((K : ℝ) * ‖h‖) * ‖CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex x‖ := by
            rw [← hbx', ← hbx0']
            gcongr
        _ ≤ ‖φ₁ x + φ₂ x‖ := le_abs_self _
    have help := eLpNorm_mono_ae (μ := AddCircle.haarAddCircle (T := 2 * π)) (p := 2)
      (Lp.aestronglyMeasurable _) hle_ae
    have hsmul1 : eLpNorm φ₁ 2 AddCircle.haarAddCircle =
        ENNReal.ofReal ‖f‖ * eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
          (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex)) 2 AddCircle.haarAddCircle := by
      have hs1 := eLpNorm_const_smul (‖f‖) (fun x ↦ ‖CircleSobolev.toLpₗᵢ (2 * π)
        (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex) x‖) 2 AddCircle.haarAddCircle
      rw [Real.eNorm_of_nonneg (norm_nonneg f),
        eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at hs1
      exact hs1
    have hsmul2 : eLpNorm φ₂ 2 AddCircle.haarAddCircle =
        ENNReal.ofReal ((K : ℝ) * ‖h‖) * eLpNorm (CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex) 2
          AddCircle.haarAddCircle := by
      have hs2 := eLpNorm_const_smul ((K : ℝ) * ‖h‖) (fun x ↦ ‖CircleSobolev.toLpₗᵢ (2 * π)
        b₀.toComplex x‖) 2 AddCircle.haarAddCircle
      rw [Real.eNorm_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg h)),
        eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at hs2
      exact hs2
    have help_add : eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
        (CircleSobolev.rotate h w₀.toComplex - w₀.toComplex)) 2 AddCircle.haarAddCircle ≤
        ENNReal.ofReal ‖f‖ * eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
          (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex)) 2 AddCircle.haarAddCircle +
        ENNReal.ofReal ((K : ℝ) * ‖h‖) * eLpNorm (CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex) 2
          AddCircle.haarAddCircle := by
      calc
        eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
            (CircleSobolev.rotate h w₀.toComplex - w₀.toComplex)) 2 AddCircle.haarAddCircle
          ≤ eLpNorm (φ₁ + φ₂) 2 AddCircle.haarAddCircle := help
        _ ≤ eLpNorm φ₁ 2 AddCircle.haarAddCircle + eLpNorm φ₂ 2 AddCircle.haarAddCircle :=
            eLpNorm_add_le (by norm_num)
        _ = _ := by rw [hsmul1, hsmul2]
    have hwL2 : ‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ =
        (eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
          (CircleSobolev.rotate h w₀.toComplex - w₀.toComplex)) 2
          AddCircle.haarAddCircle).toReal := by
      rw [← (CircleSobolev.toLpₗᵢ (2 * π)).norm_map, Lp.norm_def]
    have hbL2 : ‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ =
        (eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
          (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex)) 2
          AddCircle.haarAddCircle).toReal := by
      rw [← (CircleSobolev.toLpₗᵢ (2 * π)).norm_map, Lp.norm_def]
    have hb0L2 : ‖b₀.toComplex‖ =
        (eLpNorm (CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex) 2
          AddCircle.haarAddCircle).toReal := by
      rw [← (CircleSobolev.toLpₗᵢ (2 * π)).norm_map, Lp.norm_def]
    have hne1 : eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
        (CircleSobolev.rotate h b₀.toComplex - b₀.toComplex)) 2
        AddCircle.haarAddCircle ≠ ⊤ := Lp.eLpNorm_ne_top _
    have hne2 : eLpNorm (CircleSobolev.toLpₗᵢ (2 * π) b₀.toComplex) 2
        AddCircle.haarAddCircle ≠ ⊤ := Lp.eLpNorm_ne_top _
    have hr : (eLpNorm (CircleSobolev.toLpₗᵢ (2 * π)
          (CircleSobolev.rotate h w₀.toComplex - w₀.toComplex)) 2
          AddCircle.haarAddCircle).toReal ≤
        ‖f‖ * ‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ +
          (K : ℝ) * ‖h‖ * ‖b₀.toComplex‖ := by
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne1,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne2⟩) help_add
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne1)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne2),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (norm_nonneg f),
        ENNReal.toReal_ofReal (by positivity)] at hto
      rwa [← hbL2, ← hb0L2] at hto
    rw [← hwL2] at hr
    exact hr.trans (by gcongr; exact norm_inclusion_le hθ0.le b)
  have hE_pt (h : AddCircle (2 * π)) :
      ENNReal.ofReal (‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ ^ 2 /
          ‖h‖ ^ (1 + 2 * θ)) ≤
        ENNReal.ofReal (2 * ‖f‖ ^ 2) *
          ENNReal.ofReal (‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 /
            ‖h‖ ^ (1 + 2 * θ)) +
        ENNReal.ofReal (2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2) * ENNReal.ofReal (‖h‖ ^ (1 - 2 * θ)) := by
    by_cases hh : h = 0
    · subst hh
      simp
    have hhp : 0 < ‖h‖ := norm_pos_iff.2 hh
    have hsq : ‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ ^ 2 ≤
        2 * ‖f‖ ^ 2 * ‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 +
          2 * (K : ℝ) ^ 2 * ‖h‖ ^ 2 * ‖b‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hrot_bound h) 2
      nlinarith [sq_nonneg (‖f‖ * ‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ -
        (K : ℝ) * ‖h‖ * ‖b‖), h1]
    have hrpow : ‖h‖ ^ 2 / ‖h‖ ^ (1 + 2 * θ) = ‖h‖ ^ (1 - 2 * θ) := by
      rw [show (1 - 2 * θ) = 2 - (1 + 2 * θ) by ring, Real.rpow_sub hhp, Real.rpow_two]
    have hdiv : ‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ ^ 2 / ‖h‖ ^ (1 + 2 * θ) ≤
        2 * ‖f‖ ^ 2 * (‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 /
          ‖h‖ ^ (1 + 2 * θ)) +
        2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2 * ‖h‖ ^ (1 - 2 * θ) := by
      calc
        ‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ ^ 2 / ‖h‖ ^ (1 + 2 * θ)
          ≤ (2 * ‖f‖ ^ 2 * ‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 +
              2 * (K : ℝ) ^ 2 * ‖h‖ ^ 2 * ‖b‖ ^ 2) / ‖h‖ ^ (1 + 2 * θ) :=
            div_le_div_of_nonneg_right hsq (Real.rpow_nonneg hhp.le _)
        _ = 2 * ‖f‖ ^ 2 * (‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 /
              ‖h‖ ^ (1 + 2 * θ)) +
            2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2 * (‖h‖ ^ 2 / ‖h‖ ^ (1 + 2 * θ)) := by ring
        _ = _ := by rw [hrpow]
    refine (ENNReal.ofReal_le_ofReal hdiv).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_mul (by positivity)]
  have hE : CircleSobolev.slobodeckijEnergy (2 * π) θ w₀.toComplex ≤
      ENNReal.ofReal ((2 * C₁ + 2 * Iθ) * (‖f‖ + K) ^ 2 * ‖b‖ ^ 2) := by
    have hm1 : AEMeasurable (fun h : AddCircle (2 * π) ↦
        ENNReal.ofReal (2 * ‖f‖ ^ 2) *
          ENNReal.ofReal (‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 /
            ‖h‖ ^ (1 + 2 * θ))) volume :=
      ((((((CircleSobolev.continuous_rotate_apply b₀.toComplex).sub
        continuous_const).norm.pow 2).measurable).div
        (continuous_norm.measurable.pow_const _)).ennreal_ofReal.const_mul _).aemeasurable
    rw [CircleSobolev.slobodeckijEnergy_def]
    calc
      ∫⁻ h : AddCircle (2 * π), ENNReal.ofReal
          (‖CircleSobolev.rotate h w₀.toComplex - w₀.toComplex‖ ^ 2 / ‖h‖ ^ (1 + 2 * θ))
        ≤ ∫⁻ h : AddCircle (2 * π), (ENNReal.ofReal (2 * ‖f‖ ^ 2) *
              ENNReal.ofReal (‖CircleSobolev.rotate h b₀.toComplex - b₀.toComplex‖ ^ 2 /
                ‖h‖ ^ (1 + 2 * θ)) +
            ENNReal.ofReal (2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2) *
              ENNReal.ofReal (‖h‖ ^ (1 - 2 * θ))) :=
          lintegral_mono hE_pt
      _ = ENNReal.ofReal (2 * ‖f‖ ^ 2) *
            CircleSobolev.slobodeckijEnergy (2 * π) θ b₀.toComplex +
          ENNReal.ofReal (2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2) *
            ∫⁻ h : AddCircle (2 * π), ENNReal.ofReal (‖h‖ ^ (1 - 2 * θ)) := by
          rw [lintegral_add_left' hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            CircleSobolev.slobodeckijEnergy_def]
      _ ≤ ENNReal.ofReal (2 * ‖f‖ ^ 2) * ENNReal.ofReal (C₁ * ‖b‖ ^ 2) +
          ENNReal.ofReal (2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2) * ENNReal.ofReal Iθ := by
          gcongr
          · exact hC₁ b.toComplex
          · exact lintegral_norm_rpow_one_sub_two_mul_le hθ1
      _ = ENNReal.ofReal (2 * ‖f‖ ^ 2 * (C₁ * ‖b‖ ^ 2) + 2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2 * Iθ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * C₁ + 2 * Iθ) * (‖f‖ + K) ^ 2 * ‖b‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
          have h1 : ‖f‖ ^ 2 ≤ (‖f‖ + K) ^ 2 := by gcongr; linarith
          have h2 : (K : ℝ) ^ 2 ≤ (‖f‖ + K) ^ 2 := by gcongr; linarith [norm_nonneg f]
          calc
            2 * ‖f‖ ^ 2 * (C₁ * ‖b‖ ^ 2) + 2 * (K : ℝ) ^ 2 * ‖b‖ ^ 2 * Iθ
              ≤ 2 * (‖f‖ + K) ^ 2 * (C₁ * ‖b‖ ^ 2) + 2 * (‖f‖ + K) ^ 2 * ‖b‖ ^ 2 * Iθ := by
                gcongr
            _ = (2 * C₁ + 2 * Iθ) * (‖f‖ + K) ^ 2 * ‖b‖ ^ 2 := by ring
  obtain ⟨wℂ, hwℂ⟩ :=
    (CircleSobolev.exists_inclusion_eq_iff_slobodeckijEnergy_ne_top (E := ℂ) (2 * π) hθ0 hθ1
      w₀.toComplex).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  have hw_neg (n : ℤ) : wℂ.coeff (-n) = star (wℂ.coeff n) := by
    have h1 := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff (-n)) hwℂ
    have h2 := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) hwℂ
    simp only [CircleSobolev.coeff_inclusion, toComplex_coeff] at h1 h2
    rw [h1, h2, w₀.coeff_neg_eq]
  let w : CircleRealSobolev θ := ⟨wℂ, hw_neg⟩
  refine ⟨w, toComplex_injective hwℂ, ?_⟩
  have hw_sq : ENNReal.ofReal (‖w‖ ^ 2) ≤
      ENNReal.ofReal (C ^ 2 * ((‖f‖ + K) * ‖b‖) ^ 2) := by
    have h0 := hC₀ w.toComplex
    rw [show w.toComplex = wℂ from rfl, hwℂ] at h0
    have hw0_norm : ‖w₀.toComplex‖ ^ 2 ≤ (‖f‖ + K) ^ 2 * ‖b‖ ^ 2 := by
      have hn1 : ‖w₀‖ ≤ ‖f‖ * ‖b‖ :=
        (norm_mulContinuous_le f b₀).trans (mul_le_mul_of_nonneg_left
          (norm_inclusion_le hθ0.le b) (norm_nonneg f))
      have hn2 : ‖f‖ * ‖b‖ ≤ (‖f‖ + K) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right K.coe_nonneg) (norm_nonneg b)
      have hp := pow_le_pow_left₀ (norm_nonneg w₀) (hn1.trans hn2) 2
      rwa [mul_pow] at hp
    have hC₀_eq : C₀ = ENNReal.ofReal C₀.toReal := (ENNReal.ofReal_toReal hC₀_top).symm
    calc
      ENNReal.ofReal (‖w‖ ^ 2)
        ≤ ENNReal.ofReal (‖w₀.toComplex‖ ^ 2) +
            C₀ * CircleSobolev.slobodeckijEnergy (2 * π) θ w₀.toComplex := h0
      _ ≤ ENNReal.ofReal ((‖f‖ + K) ^ 2 * ‖b‖ ^ 2) +
            ENNReal.ofReal C₀.toReal *
              ENNReal.ofReal ((2 * C₁ + 2 * Iθ) * (‖f‖ + K) ^ 2 * ‖b‖ ^ 2) := by
          rw [← hC₀_eq]
          gcongr
      _ = ENNReal.ofReal ((1 + C₀.toReal * (2 * C₁ + 2 * Iθ)) *
            ((‖f‖ + K) * ‖b‖) ^ 2) := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ = ENNReal.ofReal (C ^ 2 * ((‖f‖ + K) * ‖b‖) ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hw_sq
  rw [← mul_pow, ← _root_.mul_assoc] at hreal
  exact (pow_le_pow_iff_left₀ (norm_nonneg w) (by positivity) two_ne_zero).1 hreal

/-! ### Shared helpers for frequency truncation -/

/-- Sharp frequency truncation of `u : CircleRealSobolev s` to modes `|n| ≤ N`, embedded into
`CircleRealSobolev t`. -/
def truncate (N : ℕ) (t : ℝ) (u : CircleRealSobolev s) : CircleRealSobolev t :=
  ofRealCoeffOfSummable
    (fun n ↦ if |n| ≤ (N : ℤ) then u.coeff n else 0)
    (fun n ↦ by
      simp only [abs_neg]
      split_ifs <;> simp [u.coeff_neg_eq])
    (summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ by
      have hnot : ¬ |n| ≤ (N : ℤ) := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn
        intro h
        have := abs_le.1 h
        omega
      simp [hnot])

@[simp]
theorem coeff_truncate (N : ℕ) (t : ℝ) (u : CircleRealSobolev s) (n : ℤ) :
    (truncate N t u).coeff n = if |n| ≤ (N : ℤ) then u.coeff n else 0 := by
  simp [truncate]

/-- Frequency truncations `truncate N s u` converge to `u` in `CircleRealSobolev s`. -/
theorem tendsto_truncate (s : ℝ) (u : CircleRealSobolev s) :
    Tendsto (fun N : ℕ ↦ truncate N s u) atTop (𝓝 u) := by
  refine tendsto_of_tendsto_coeff (hasSum_sq_weight_mul_norm_coeff u).summable (fun n ↦ ?_) ?_
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n.natAbs, fun N hN ↦ ?_⟩)
    have hn : |n| ≤ (N : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    simp [hn]
  · refine Eventually.of_forall fun N n ↦ ?_
    simp only [coeff_truncate]
    split_ifs <;> simp [sq_nonneg]

/-! ### Order casting and compact-interval continuity bounds -/

/-- Reindex a `CircleRealSobolev s` element along an equality `h : s = t`. -/
def castOrder {s t : ℝ} (h : s = t) (u : CircleRealSobolev s) : CircleRealSobolev t :=
  ofRealCoeffOfSummable u.coeff u.coeff_neg_eq
    (by simpa only [h] using (hasSum_sq_weight_mul_norm_coeff u).summable)

@[simp]
theorem coeff_castOrder {s t : ℝ} (h : s = t) (u : CircleRealSobolev s) (n : ℤ) :
    (castOrder h u).coeff n = u.coeff n := by
  simp [castOrder]

@[simp]
theorem norm_castOrder {s t : ℝ} (h : s = t) (u : CircleRealSobolev s) :
    ‖castOrder h u‖ = ‖u‖ := by
  subst h
  rw [show castOrder rfl u = u from ext_coeff fun n ↦ coeff_castOrder rfl u n]

@[simp]
theorem toRealContinuousMap_castOrder {s t : ℝ} (h : s = t) (ht : 1 / 2 < t)
    (u : CircleRealSobolev s) :
    toRealContinuousMap ht (castOrder h u) = toRealContinuousMap (h ▸ ht) u := by
  subst h
  congr 1

@[simp]
theorem castOrder_sub {s t : ℝ} (h : s = t) (u v : CircleRealSobolev s) :
    castOrder h (u - v) = castOrder h u - castOrder h v :=
  ext_coeff fun n ↦ by simp

theorem continuous_castOrder {s t : ℝ} (h : s = t) : Continuous (castOrder h) := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  rwa [← castOrder_sub, norm_castOrder]

/-- Uniform bound on `|h y|` for `|y| ≤ M` and continuous `h : ℝ → ℝ`. -/
private theorem exists_bound_abs_on_Icc {h : ℝ → ℝ} (hh : Continuous h) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ M → |h y| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn : ContinuousOn h (Set.Icc (-M) M))
  refine ⟨max B 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hyI : y ∈ Set.Icc (-M) M := abs_le.1 hy
  exact (by simpa [Real.norm_eq_abs] using hB y hyI : |h y| ≤ B).trans (le_max_left _ _)

/-- Uniform continuity modulus for a continuous function `h : ℝ → ℝ` on `[-M, M]`. -/
private theorem exists_delta_on_Icc {h : ℝ → ℝ} (hh : Continuous h) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, |x| ≤ M → |y| ≤ M → |x - y| ≤ δ → |h x - h y| ≤ ε := by
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    (hh.continuousOn : ContinuousOn h (Set.Icc (-M) M))
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  refine ⟨δ / 2, half_pos hδ, fun x y hx hy hxy ↦ ?_⟩
  have hlt : dist x y < δ := by
    rw [Real.dist_eq]
    linarith
  exact (hδ_spec x (abs_le.1 hx) y (abs_le.1 hy) hlt).le

/-- Uniform sup-norm bound on `x ↦ h (toRealContinuousMap hs u x)` over closed balls of
`CircleRealSobolev s` (`1 / 2 < s`). -/
theorem norm_toRealContinuousMap_comp_le {s : ℝ} (hs : 1 / 2 < s)
    {h : ℝ → ℝ} (hh : Continuous h) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : CircleRealSobolev s, ‖u‖ ≤ R →
      ‖(⟨fun x ↦ h (toRealContinuousMap hs u x),
        hh.comp (toRealContinuousMap hs u).continuous⟩ :
        C(AddCircle (2 * π), ℝ))‖ ≤ C := by
  set K : ℝ := √(∑' n, CircleSobolev.weight (-(2 * s)) n)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  obtain ⟨C, hC0, hC⟩ := exists_bound_abs_on_Icc hh (K * max R 0)
  refine ⟨C, hC0, fun u hu ↦ ?_⟩
  rw [ContinuousMap.norm_le _ hC0]
  intro x
  have h1 := ((toRealContinuousMap hs u).norm_coe_le_norm x).trans
    (norm_toRealContinuousMap_le hs u)
  rw [Real.norm_eq_abs] at h1 ⊢
  exact hC _ (h1.trans (mul_le_mul_of_nonneg_left (hu.trans (le_max_left R 0)) hK0))

/-- Local uniform convergence of `x ↦ h (toRealContinuousMap hs v x)` to
`x ↦ h (toRealContinuousMap hs u x)` in `C(AddCircle (2 * π), ℝ)` as `v → u` in `H^s`. -/
theorem norm_toRealContinuousMap_sub_comp_tendsto_zero {s : ℝ} (hs : 1 / 2 < s)
    {h : ℝ → ℝ} (hh : Continuous h) (u : CircleRealSobolev s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : CircleRealSobolev s, ‖v - u‖ ≤ δ →
      ‖(⟨fun x ↦ h (toRealContinuousMap hs v x) - h (toRealContinuousMap hs u x),
        (hh.comp (toRealContinuousMap hs v).continuous).sub
          (hh.comp (toRealContinuousMap hs u).continuous)⟩ :
        C(AddCircle (2 * π), ℝ))‖ ≤ ε := by
  set K : ℝ := √(∑' n, CircleSobolev.weight (-(2 * s)) n)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  set M : ℝ := K * (‖u‖ + 1)
  obtain ⟨η, hη, hη_spec⟩ := exists_delta_on_Icc hh M hε
  refine ⟨min 1 (η / (K + 1)), lt_min zero_lt_one (div_pos hη (by positivity)), fun v hv ↦ ?_⟩
  have hvu1 : ‖v - u‖ ≤ 1 := hv.trans (min_le_left _ _)
  have hvu2 : ‖v - u‖ ≤ η / (K + 1) := hv.trans (min_le_right _ _)
  have hvnorm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := by linarith
      _ = ‖u‖ + 1 := add_comm _ _
  rw [ContinuousMap.norm_le _ hε.le]
  intro x
  have hux : |toRealContinuousMap hs u x| ≤ M := by
    have h1 := ((toRealContinuousMap hs u).norm_coe_le_norm x).trans
      (norm_toRealContinuousMap_le hs u)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
  have hvx : |toRealContinuousMap hs v x| ≤ M := by
    have h1 := ((toRealContinuousMap hs v).norm_coe_le_norm x).trans
      (norm_toRealContinuousMap_le hs v)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hvnorm hK0)
  have hdiff : |toRealContinuousMap hs v x - toRealContinuousMap hs u x| ≤ η := by
    have h1 := ((toRealContinuousMap hs (v - u)).norm_coe_le_norm x).trans
      (norm_toRealContinuousMap_le hs (v - u))
    rw [map_sub, sub_apply, Real.norm_eq_abs] at h1
    calc
      |toRealContinuousMap hs v x - toRealContinuousMap hs u x|
        ≤ K * ‖v - u‖ := h1
      _ ≤ (K + 1) * (η / (K + 1)) := by
          gcongr
          linarith
      _ = η := by
          field_simp [show K + 1 ≠ 0 by positivity]
  simpa [Real.norm_eq_abs] using hη_spec _ _ hvx hux hdiff

end Sobolev.CircleRealSobolev
