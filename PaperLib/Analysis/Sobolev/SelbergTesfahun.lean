/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# Selberg–Tesfahun Trilinear Sobolev Product Estimates in One Dimension

This module formalizes the sharp one-dimensional Selberg–Tesfahun trilinear and bilinear Sobolev
product estimates on the fractional Bessel-potential Hilbert spaces
`H^{s}(ℝ) = BesselPotentialSpace ℝ ℂ s 2`, covering negative and fractional regularities in the
optimal regularity cone
`a + b + c > 1 / 2`, `a + b ≥ 0`, `a + c ≥ 0`, `b + c ≥ 0`.

## Main declarations

* `BesselPotentialSpace.japaneseBracket_inv_mul_le_of_le_abs`,
  `BesselPotentialSpace.japaneseBracket_inv_mul_le`: zero-sum three-frequency bracket bounds.
* `BesselPotentialSpace.selbergTesfahunConst`, `norm_integral_schwartz_mul_mul_le`: explicit
  constant and Schwartz trilinear integral Selberg–Tesfahun estimate.
* `BesselPotentialSpace.selbergTesfahunTrilinear`: unique continuous `ℂ`-trilinear pairing
  `H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{c}(ℝ) →L[ℂ] ℂ` extending `(φ, ψ, χ) ↦ ∫ φ ψ χ`.
* `BesselPotentialSpace.selbergTesfahunMul`: unique continuous `ℂ`-bilinear Sobolev
  multiplication `H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{r}(ℝ)` via `BesselPotentialSpace.dualEquiv (-r)`.
* `BesselPotentialSpace.besselShiftₗᵢ`, `BesselPotentialSpace.besselShiftₗᵢ_zero`,
  `BesselPotentialSpace.norm_besselShift_selbergTesfahunMul_le`: isometric Bessel shift
  `J^r : H^{s}(ℝ) ≃ₗᵢ[ℂ] H^{s - r}(ℝ)` and conjugated multiplication bound for `s ≥ 1`.
* `BesselPotentialSpace.exists_norm_mul_mul_L1_le`: literal `L¹(ℝ)` trilinear estimate for
  `a, b, c ≥ 0`, `a + b + c > 1 / 2`, and agreement with `selbergTesfahunTrilinear`.
* `BesselPotentialSpace.not_exists_schwartz_L1_bound_one_one_neg_one`: failure of any uniform
  `L¹` trilinear bound at `(a, b, c) = (1, 1, -1)`.

## References

* Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*, arXiv:2011.09543 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Real

namespace BesselPotentialSpace

/-! ### 1. Three-frequency Japanese-bracket weight inequalities -/

/-- **Symmetric zero-sum three-frequency Japanese-bracket bound (ordered case).**
If `0 ≤ b + c`, `ξ + η + ζ = 0`, `|ξ| ≤ |η|`, and `|ξ| ≤ |ζ|`, then
`(1 / 2) √(1 + η²) ≤ √(1 + ζ²) ≤ 2 √(1 + η²)` and
`(1 + ξ²) ^ (-a / 2) * (1 + η²) ^ (-b / 2) * (1 + ζ²) ^ (-c / 2) ≤`
`2 ^ |c| * (1 + ξ²) ^ (-(a + b + c) / 2)`. -/
theorem japaneseBracket_inv_mul_le_of_le_abs {a b c ξ η ζ : ℝ}
    (hbc : 0 ≤ b + c) (hsum : ξ + η + ζ = 0) (hξη : |ξ| ≤ |η|) (hξζ : |ξ| ≤ |ζ|) :
    ((1 / 2 : ℝ) * √(1 + η ^ 2) ≤ √(1 + ζ ^ 2) ∧ √(1 + ζ ^ 2) ≤ 2 * √(1 + η ^ 2)) ∧
      (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2) ≤
        2 ^ |c| * (1 + ξ ^ 2) ^ (-(a + b + c) / 2) := by
  have hsqrt_le (u v : ℝ) (h : |u| ≤ 2 * |v|) : √(1 + u ^ 2) ≤ 2 * √(1 + v ^ 2) := by
    have h2 : |u| ≤ |2 * v| := by rwa [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hsq : 1 + u ^ 2 ≤ 4 * (1 + v ^ 2) := by nlinarith [sq_le_sq.mpr h2]
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    calc √(1 + u ^ 2) ≤ √(4 * (1 + v ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = 2 * √(1 + v ^ 2) := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hupper : √(1 + ζ ^ 2) ≤ 2 * √(1 + η ^ 2) := hsqrt_le ζ η <| by
    have hζ : ζ = -(ξ + η) := by linarith
    calc |ζ| = |ξ + η| := by rw [hζ, abs_neg]
      _ ≤ |ξ| + |η| := abs_add_le ξ η
      _ ≤ 2 * |η| := by linarith
  have hlower : (1 / 2 : ℝ) * √(1 + η ^ 2) ≤ √(1 + ζ ^ 2) := by
    have h2 : √(1 + η ^ 2) ≤ 2 * √(1 + ζ ^ 2) := hsqrt_le η ζ <| by
      have hη : η = -(ξ + ζ) := by linarith
      calc |η| = |ξ + ζ| := by rw [hη, abs_neg]
        _ ≤ |ξ| + |ζ| := abs_add_le ξ ζ
        _ ≤ 2 * |ζ| := by linarith
    linarith
  refine ⟨⟨hlower, hupper⟩, ?_⟩
  have hposξ : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hposη : (0 : ℝ) < 1 + η ^ 2 := by positivity
  have hc_step : (1 + ζ ^ 2) ^ (-c / 2) ≤ 2 ^ |c| * (1 + η ^ 2) ^ (-c / 2) := by
    have hrew (x : ℝ) : (1 + x ^ 2) ^ (-c / 2) = √(1 + x ^ 2) ^ (-c) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [hrew ζ, hrew η]
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc, show 2 ^ c * √(1 + η ^ 2) ^ (-c) = (√(1 + η ^ 2) / 2) ^ (-c) by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    · push Not at hc
      rw [abs_of_neg hc, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hupper (by linarith)
  have hbc_step : (1 + η ^ 2) ^ (-(b + c) / 2) ≤ (1 + ξ ^ 2) ^ (-(b + c) / 2) :=
    Real.rpow_le_rpow_of_nonpos hposξ (by linarith [sq_le_sq.mpr hξη]) (by linarith)
  calc (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2)
      ≤ (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (2 ^ |c| * (1 + η ^ 2) ^ (-c / 2)) := by
        gcongr
    _ = 2 ^ |c| * ((1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-(b + c) / 2)) := by
        rw [← (show (1 + η ^ 2) ^ (-b / 2) * (1 + η ^ 2) ^ (-c / 2) =
          (1 + η ^ 2) ^ (-(b + c) / 2) by rw [← Real.rpow_add hposη]; congr 1; ring)]; ring
    _ ≤ 2 ^ |c| * ((1 + ξ ^ 2) ^ (-a / 2) * (1 + ξ ^ 2) ^ (-(b + c) / 2)) := by gcongr
    _ = 2 ^ |c| * (1 + ξ ^ 2) ^ (-(a + b + c) / 2) := by
        rw [← Real.rpow_add hposξ]; congr 2; ring

/-- **Global symmetric zero-sum three-frequency Japanese-bracket bound.**
For `a, b, c ∈ ℝ` with `0 ≤ a + b`, `0 ≤ a + c`, `0 ≤ b + c` and `ξ + η + ζ = 0`,
`(1 + ξ²) ^ (-a / 2) * (1 + η²) ^ (-b / 2) * (1 + ζ²) ^ (-c / 2)` is bounded by
`2 ^ |c| * (1 + ξ²) ^ (-(a + b + c) / 2) + 2 ^ |a| * (1 + η²) ^ (-(a + b + c) / 2) +`
`2 ^ |b| * (1 + ζ²) ^ (-(a + b + c) / 2)`. -/
theorem japaneseBracket_inv_mul_le {a b c ξ η ζ : ℝ}
    (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c) (hsum : ξ + η + ζ = 0) :
    (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2) ≤
      2 ^ |c| * (1 + ξ ^ 2) ^ (-(a + b + c) / 2) +
      2 ^ |a| * (1 + η ^ 2) ^ (-(a + b + c) / 2) +
      2 ^ |b| * (1 + ζ ^ 2) ^ (-(a + b + c) / 2) := by
  have ht1 : 0 ≤ 2 ^ |c| * (1 + ξ ^ 2) ^ (-(a + b + c) / 2) := by positivity
  have ht2 : 0 ≤ 2 ^ |a| * (1 + η ^ 2) ^ (-(a + b + c) / 2) := by positivity
  have ht3 : 0 ≤ 2 ^ |b| * (1 + ζ ^ 2) ^ (-(a + b + c) / 2) := by positivity
  have hcase3 (hζξ : |ζ| ≤ |ξ|) (hζη : |ζ| ≤ |η|) :
      (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2) ≤
        2 ^ |b| * (1 + ζ ^ 2) ^ (-(a + b + c) / 2) := by
    have h := (japaneseBracket_inv_mul_le_of_le_abs (a := c) (b := a) (c := b)
      hab (by linarith) hζξ hζη).2
    rwa [show (1 + ζ ^ 2) ^ (-c / 2) * (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) =
        (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2) by ring,
      show c + a + b = a + b + c by ring] at h
  rcases le_total |ξ| |η| with hξη | hηξ
  · rcases le_total |ξ| |ζ| with hξζ | hζξ
    · linarith [(japaneseBracket_inv_mul_le_of_le_abs (a := a) hbc hsum hξη hξζ).2]
    · linarith [hcase3 hζξ (hζξ.trans hξη)]
  · rcases le_total |η| |ζ| with hηζ | hζη
    · have h := (japaneseBracket_inv_mul_le_of_le_abs (a := b) (b := c) (c := a)
        (by linarith) (by linarith) hηζ hηξ).2
      rw [show (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2) * (1 + ξ ^ 2) ^ (-a / 2) =
          (1 + ξ ^ 2) ^ (-a / 2) * (1 + η ^ 2) ^ (-b / 2) * (1 + ζ ^ 2) ^ (-c / 2) by ring,
        show b + c + a = a + b + c by ring] at h
      linarith
    · linarith [hcase3 (hζη.trans hηξ) hζη]

/-! ### 2. The Selberg–Tesfahun constant and trilinear Fourier convolution kernel -/

/-- The explicit constant
`K_{a,b,c} = (2 ^ |a| + 2 ^ |b| + 2 ^ |c|) * ‖⟨·⟩ ^ (-(a + b + c))‖_{L²(ℝ)}`
in the one-dimensional Selberg–Tesfahun trilinear Sobolev estimate. -/
def selbergTesfahunConst (a b c : ℝ) : ℝ :=
  (2 ^ |a| + 2 ^ |b| + 2 ^ |c|) *
    (eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-(a + b + c) / 2)) 2 volume).toReal

theorem selbergTesfahunConst_def (a b c : ℝ) :
    selbergTesfahunConst a b c =
      (2 ^ |a| + 2 ^ |b| + 2 ^ |c|) *
        (eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-(a + b + c) / 2)) 2 volume).toReal := by rfl

theorem selbergTesfahunConst_nonneg (a b c : ℝ) : 0 ≤ selbergTesfahunConst a b c :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

private theorem continuous_selbergWeight (s : ℝ) :
    Continuous (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-s / 2)) :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
    Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'

private theorem memLp_selbergWeight {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    MemLp (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-s / 2)) 2 volume :=
  (TauCeti.memLp_rpow_neg_one_add_norm_sq (V := ℝ) volume (s := s) (by
    rw [Module.finrank_self]; push_cast; linarith)).congr_norm
    (continuous_selbergWeight s).aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private theorem eLpNorm_selbergWeight_ne_zero (s : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-s / 2)) r volume ≠ 0 := by
  intro h0
  have hae := (eLpNorm_eq_zero_iff hr).mp h0
  have hzero : volume (Set.univ : Set ℝ) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae; convert hae using 2
    ext ξ; simp [(by positivity : (0 : ℝ) < (1 + ξ ^ 2) ^ (-s / 2)).ne']
  simp at hzero

/-- `selbergTesfahunConst a b c` is strictly positive whenever `1 / 2 < a + b + c`. -/
theorem selbergTesfahunConst_pos {a b c : ℝ} (habc : (1 / 2 : ℝ) < a + b + c) :
    0 < selbergTesfahunConst a b c :=
  mul_pos (by positivity) (ENNReal.toReal_pos (eLpNorm_selbergWeight_ne_zero _ two_ne_zero)
    (memLp_selbergWeight habc).eLpNorm_ne_top)

/-- Symmetry of `selbergTesfahunConst` under swapping the first two arguments. -/
theorem selbergTesfahunConst_swap_left (a b c : ℝ) :
    selbergTesfahunConst b a c = selbergTesfahunConst a b c := by
  simp only [selbergTesfahunConst]; congr 1; · ring
  · congr 2; ext ξ; congr 2; ring

/-- Cyclic symmetry of `selbergTesfahunConst`. -/
theorem selbergTesfahunConst_cycle (a b c : ℝ) :
    selbergTesfahunConst b c a = selbergTesfahunConst a b c := by
  simp only [selbergTesfahunConst]; congr 1; · ring
  · congr 2; ext ξ; congr 2; ring

/-! #### Private L² trilinear Fourier-kernel helpers -/

private theorem qmp_neg_add :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ -p.1 - p.2) (volume.prod volume) volume := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (-p.1, -p.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hcomp := (MeasureTheory.quasiMeasurePreserving_add (volume : Measure ℝ) volume).comp
    hmp.quasiMeasurePreserving
  convert hcomp using 1
  ext p; simp [sub_eq_add_neg]

private theorem lintegral_mul_enorm_le_eLpNorm_two {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : ℝ → E₁} {g : ℝ → E₂}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂volume ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf.eNorm hg.eNorm
  have heq₁ : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) = eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]; simp
  have heq₂ : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) = eLpNorm g 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]; simp
  rwa [heq₁, heq₂] at h

private theorem lintegral_prod_weight_fst_le {w : ℝ → ℝ} {F G H : ℝ → ℂ}
    (hw : AEStronglyMeasurable w volume) (hF : AEStronglyMeasurable F volume)
    (hG : AEStronglyMeasurable G volume) (hH : AEStronglyMeasurable H volume)
    (hGfin : eLpNorm G 2 volume ≠ ∞) (hHfin : eLpNorm H 2 volume ≠ ∞) :
    ∫⁻ p : ℝ × ℝ, ‖w p.1‖ₑ * ‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ ∂(volume.prod volume) ≤
      eLpNorm w 2 volume * eLpNorm F 2 volume * eLpNorm G 2 volume * eLpNorm H 2 volume := by
  have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦
      ‖w p.1‖ₑ * ‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ) (volume.prod volume) :=
    (((hw.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hF.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      (hG.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      (hH.comp_quasiMeasurePreserving qmp_neg_add).eNorm
  rw [lintegral_prod _ hm1]
  have hinner (ξ : ℝ) :
      ∫⁻ η, ‖w ξ‖ₑ * ‖F ξ‖ₑ * ‖G η‖ₑ * ‖H (-ξ - η)‖ₑ ∂volume ≤
        ‖w ξ‖ₑ * ‖F ξ‖ₑ * (eLpNorm G 2 volume * eLpNorm H 2 volume) := by
    calc ∫⁻ η, ‖w ξ‖ₑ * ‖F ξ‖ₑ * ‖G η‖ₑ * ‖H (-ξ - η)‖ₑ ∂volume
        = ∫⁻ η, (‖w ξ‖ₑ * ‖F ξ‖ₑ) * (‖G η‖ₑ * ‖H (-ξ - η)‖ₑ) ∂volume :=
          lintegral_congr fun _ ↦ by ring
      _ = (‖w ξ‖ₑ * ‖F ξ‖ₑ) * ∫⁻ η, ‖G η‖ₑ * ‖H (-ξ - η)‖ₑ ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
      _ ≤ (‖w ξ‖ₑ * ‖F ξ‖ₑ) * (eLpNorm G 2 volume * eLpNorm H 2 volume) := by
          gcongr
          have hmpξ := Measure.measurePreserving_sub_left (volume : Measure ℝ) (-ξ)
          refine (lintegral_mul_enorm_le_eLpNorm_two hG
            (hH.comp_measurePreserving hmpξ)).trans_eq ?_
          rw [eLpNorm_comp_measurePreserving hH hmpξ]
  calc ∫⁻ ξ, ∫⁻ η, ‖w ξ‖ₑ * ‖F ξ‖ₑ * ‖G η‖ₑ * ‖H (-ξ - η)‖ₑ ∂volume ∂volume
      ≤ ∫⁻ ξ, ‖w ξ‖ₑ * ‖F ξ‖ₑ * (eLpNorm G 2 volume * eLpNorm H 2 volume) ∂volume :=
        lintegral_mono hinner
    _ = (∫⁻ ξ, ‖w ξ‖ₑ * ‖F ξ‖ₑ ∂volume) * (eLpNorm G 2 volume * eLpNorm H 2 volume) :=
        lintegral_mul_const' _ _ (ENNReal.mul_ne_top hGfin hHfin)
    _ ≤ (eLpNorm w 2 volume * eLpNorm F 2 volume) * (eLpNorm G 2 volume * eLpNorm H 2 volume) := by
        gcongr
        exact lintegral_mul_enorm_le_eLpNorm_two hw hF
    _ = eLpNorm w 2 volume * eLpNorm F 2 volume * eLpNorm G 2 volume * eLpNorm H 2 volume := by ring

private def selbergIntegrand (a b c : ℝ) (F G H : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((((1 + p.1 ^ 2) ^ (-a / 2) * (1 + p.2 ^ 2) ^ (-b / 2) *
    (1 + (-p.1 - p.2) ^ 2) ^ (-c / 2) : ℝ) : ℂ)) * (F p.1 * G p.2 * H (-p.1 - p.2))

private theorem integrable_selbergIntegrand {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (F G H : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (selbergIntegrand a b c F G H) (volume.prod volume) ∧
      ‖∫ p : ℝ × ℝ, selbergIntegrand a b c F G H p ∂(volume.prod volume)‖ ≤
        selbergTesfahunConst a b c * ‖F‖ * ‖G‖ * ‖H‖ := by
  have hFm := Lp.aestronglyMeasurable F
  have hGm := Lp.aestronglyMeasurable G
  have hHm := Lp.aestronglyMeasurable H
  have hFprod := hFm.comp_quasiMeasurePreserving
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) Measure.quasiMeasurePreserving_fst
  have hGprod := hGm.comp_quasiMeasurePreserving
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) Measure.quasiMeasurePreserving_snd
  have hHprod := hHm.comp_quasiMeasurePreserving qmp_neg_add
  have hwcont : Continuous (fun p : ℝ × ℝ ↦
      ((((1 + p.1 ^ 2) ^ (-a / 2) * (1 + p.2 ^ 2) ^ (-b / 2) *
        (1 + (-p.1 - p.2) ^ 2) ^ (-c / 2) : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp <|
      (((continuous_selbergWeight a).comp continuous_fst).mul
        ((continuous_selbergWeight b).comp continuous_snd)).mul
        ((continuous_selbergWeight c).comp (continuous_fst.neg.sub continuous_snd))
  have hmeas : AEStronglyMeasurable (selbergIntegrand a b c F G H) (volume.prod volume) :=
    hwcont.aestronglyMeasurable.mul ((hFprod.mul hGprod).mul hHprod)
  set w : ℝ → ℝ := fun ξ ↦ (1 + ξ ^ 2) ^ (-(a + b + c) / 2)
  have hwm : AEStronglyMeasurable w volume :=
    (continuous_selbergWeight (a + b + c)).aestronglyMeasurable
  have hwfin := (memLp_selbergWeight habc).eLpNorm_ne_top
  have hFfin := (Lp.memLp F).eLpNorm_ne_top
  have hGfin := (Lp.memLp G).eLpNorm_ne_top
  have hHfin := (Lp.memLp H).eLpNorm_ne_top
  set t1 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖w p.1‖ₑ * ‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ
  set t2 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖w p.2‖ₑ * ‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ
  set t3 : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖w (-p.1 - p.2)‖ₑ * ‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ
  set M : ℝ≥0∞ := eLpNorm w 2 volume * eLpNorm (F : ℝ → ℂ) 2 volume *
    eLpNorm (G : ℝ → ℂ) 2 volume * eLpNorm (H : ℝ → ℂ) 2 volume
  have hterm1 : ∫⁻ p, t1 p ∂(volume.prod volume) ≤ M :=
    lintegral_prod_weight_fst_le hwm hFm hGm hHm hGfin hHfin
  have hterm2 : ∫⁻ p, t2 p ∂(volume.prod volume) ≤ M := by
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ‖w p.1‖ₑ * ‖G p.1‖ₑ * ‖F p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ)
    have hrew : ∫⁻ p, t2 p ∂(volume.prod volume) =
        ∫⁻ a : ℝ × ℝ, ‖w a.swap.1‖ₑ * ‖G a.swap.1‖ₑ * ‖F a.swap.2‖ₑ * ‖H (-a.swap.1 - a.swap.2)‖ₑ
          ∂(volume.prod volume) := lintegral_congr fun ⟨ξ, η⟩ ↦ by
      simp only [t2, Prod.swap_prod_mk, show -η - ξ = -ξ - η by ring]; ring
    rw [hrew, hswap]
    refine (lintegral_prod_weight_fst_le hwm hGm hFm hHm hFfin hHfin).trans_eq ?_
    simp only [M]; ring
  have hterm3 : ∫⁻ p, t3 p ∂(volume.prod volume) ≤ M := by
    set e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p ↦ (-p.1 - p.2, p.2), invFun := fun p ↦ (-p.1 - p.2, p.2)
        left_inv := fun ⟨ξ, η⟩ ↦ by ext <;> simp, right_inv := fun ⟨ξ, η⟩ ↦ by ext <;> simp
        measurable_toFun := (measurable_fst.neg.sub measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.neg.sub measurable_snd).prodMk measurable_snd }
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (MeasurePreserving.id (volume : Measure ℝ))
      have h2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) := by
        simpa [Function.comp_def, Prod.swap] using (Measure.measurePreserving_swap.comp
          ((measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ)).comp
            Measure.measurePreserving_swap))
      convert h2.comp h1 using 1; ext p <;> simp [e]
    have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ‖w p.1‖ₑ * ‖H p.1‖ₑ * ‖G p.2‖ₑ * ‖F (-p.1 - p.2)‖ₑ)
    have hrew : ∫⁻ p, t3 p ∂(volume.prod volume) =
        ∫⁻ a : ℝ × ℝ, ‖w (e a).1‖ₑ * ‖H (e a).1‖ₑ * ‖G (e a).2‖ₑ * ‖F (-(e a).1 - (e a).2)‖ₑ
          ∂(volume.prod volume) := lintegral_congr fun ⟨ξ, η⟩ ↦ by
      simp only [t3, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, show -(-ξ - η) - η = ξ by ring]
      ring
    rw [hrew, hcomp]
    refine (lintegral_prod_weight_fst_le hwm hHm hGm hFm hGfin hFfin).trans_eq ?_
    simp only [M]; ring
  set c1 : ℝ≥0∞ := ENNReal.ofReal (2 ^ |c|)
  set c2 : ℝ≥0∞ := ENNReal.ofReal (2 ^ |a|)
  set c3 : ℝ≥0∞ := ENNReal.ofReal (2 ^ |b|)
  have hpt (p : ℝ × ℝ) : ‖selbergIntegrand a b c F G H p‖ₑ ≤
      c1 * t1 p + c2 * t2 p + c3 * t3 p := by
    have hwr (x : ℝ) : ENNReal.ofReal (w x) = ‖w x‖ₑ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    have hle : ‖((((1 + p.1 ^ 2) ^ (-a / 2) * (1 + p.2 ^ 2) ^ (-b / 2) *
        (1 + (-p.1 - p.2) ^ 2) ^ (-c / 2) : ℝ) : ℂ))‖ₑ ≤
        c1 * ‖w p.1‖ₑ + c2 * ‖w p.2‖ₑ + c3 * ‖w (-p.1 - p.2)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (ENNReal.ofReal_le_ofReal (japaneseBracket_inv_mul_le hab hac hbc
        (show p.1 + p.2 + (-p.1 - p.2) = 0 by ring))).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), hwr, hwr, hwr]
    calc ‖selbergIntegrand a b c F G H p‖ₑ
        = ‖((((1 + p.1 ^ 2) ^ (-a / 2) * (1 + p.2 ^ 2) ^ (-b / 2) *
            (1 + (-p.1 - p.2) ^ 2) ^ (-c / 2) : ℝ) : ℂ))‖ₑ *
            (‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ) := by simp only [selbergIntegrand, eNorm_mul]
      _ ≤ (c1 * ‖w p.1‖ₑ + c2 * ‖w p.2‖ₑ + c3 * ‖w (-p.1 - p.2)‖ₑ) *
            (‖F p.1‖ₑ * ‖G p.2‖ₑ * ‖H (-p.1 - p.2)‖ₑ) := by gcongr
      _ = c1 * t1 p + c2 * t2 p + c3 * t3 p := by simp only [t1, t2, t3]; ring
  have hm_c1 : AEMeasurable (fun p ↦ c1 * t1 p) (volume.prod volume) :=
    aemeasurable_const.mul ((((hwm.eNorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hFprod.eNorm).mul hGprod.eNorm).mul hHprod.eNorm)
  have hm_c2 : AEMeasurable (fun p ↦ c2 * t2 p) (volume.prod volume) :=
    aemeasurable_const.mul ((((hwm.eNorm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul hFprod.eNorm).mul hGprod.eNorm).mul hHprod.eNorm)
  have hlint_le : ∫⁻ p, ‖selbergIntegrand a b c F G H p‖ₑ ∂(volume.prod volume) ≤
      ENNReal.ofReal (selbergTesfahunConst a b c * ‖F‖ * ‖G‖ * ‖H‖) := by
    have hM : M = ENNReal.ofReal ((eLpNorm w 2 volume).toReal * ‖F‖ * ‖G‖ * ‖H‖) := by
      simp only [M]; rw [← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def,
        ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm,
        ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hwfin]
    have hconst : c1 + c2 + c3 = ENNReal.ofReal (2 ^ |a| + 2 ^ |b| + 2 ^ |c|) := by
      simp only [c1, c2, c3]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    calc ∫⁻ p, ‖selbergIntegrand a b c F G H p‖ₑ ∂(volume.prod volume)
        ≤ ∫⁻ p, (c1 * t1 p + c2 * t2 p + c3 * t3 p) ∂(volume.prod volume) := lintegral_mono hpt
      _ = c1 * (∫⁻ p, t1 p ∂(volume.prod volume)) + c2 * (∫⁻ p, t2 p ∂(volume.prod volume)) +
          c3 * (∫⁻ p, t3 p ∂(volume.prod volume)) := by
          rw [lintegral_add_left' (f := fun p ↦ c1 * t1 p + c2 * t2 p) (hm_c1.add hm_c2),
            lintegral_add_left' hm_c1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ c1 * M + c2 * M + c3 * M := by gcongr
      _ = (c1 + c2 + c3) * M := by ring
      _ = ENNReal.ofReal (selbergTesfahunConst a b c * ‖F‖ * ‖G‖ * ‖H‖) := by
          rw [hconst, hM, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [selbergTesfahunConst, w]; ring
  refine ⟨⟨hmeas, lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg
    (selbergTesfahunConst_nonneg a b c) (norm_nonneg F)) (norm_nonneg G)) (norm_nonneg H)),
    ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans hlint_le

/-! ### 3. Continuous trilinear pairing and Schwartz integral estimate -/

/-- Build a continuous `ℂ`-trilinear map `E₁ →L[ℂ] E₂ →L[ℂ] E₃ →L[ℂ] ℂ` from a trilinear
function `f` satisfying `‖f x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖`. -/
private def mkTrilinearCLM {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (f : E₁ → E₂ → E₃ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hadd₁ : ∀ x₁ x₂ y z, f (x₁ + x₂) y z = f x₁ y z + f x₂ y z)
    (hsmul₁ : ∀ μ x y z, f (μ • x) y z = μ * f x y z)
    (hadd₂ : ∀ x y₁ y₂ z, f x (y₁ + y₂) z = f x y₁ z + f x y₂ z)
    (hsmul₂ : ∀ μ x y z, f x (μ • y) z = μ * f x y z)
    (hadd₃ : ∀ x y z₁ z₂, f x y (z₁ + z₂) = f x y z₁ + f x y z₂)
    (hsmul₃ : ∀ μ x y z, f x y (μ • z) = μ * f x y z)
    (hbd : ∀ x y z, ‖f x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖) :
    E₁ →L[ℂ] E₂ →L[ℂ] E₃ →L[ℂ] ℂ :=
  let g₁ x y : E₃ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := f x y, map_add' := hadd₃ x y, map_smul' := fun μ z ↦ hsmul₃ μ x y z }
    (C * ‖x‖ * ‖y‖) (hbd x y)
  let g₂ x : E₂ →L[ℂ] E₃ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := g₁ x, map_add' := fun y₁ y₂ ↦ ContinuousLinearMap.ext (hadd₂ x y₁ y₂),
      map_smul' := fun μ y ↦ ContinuousLinearMap.ext (hsmul₂ μ x y) }
    (C * ‖x‖) fun y ↦ LinearMap.mkContinuous_norm_le _
      (mul_nonneg (mul_nonneg hC (norm_nonneg x)) (norm_nonneg y)) (hbd x y)
  LinearMap.mkContinuous
    { toFun := g₂
      map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦
        ContinuousLinearMap.ext (hadd₁ x₁ x₂ y)
      map_smul' := fun μ x ↦ ContinuousLinearMap.ext fun y ↦
        ContinuousLinearMap.ext (hsmul₁ μ x y) }
    C fun x ↦ LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg x))
      fun y ↦ LinearMap.mkContinuous_norm_le _
        (mul_nonneg (mul_nonneg hC (norm_nonneg x)) (norm_nonneg y)) (hbd x y)

/-- **Continuous Selberg–Tesfahun trilinear pairing on `H^{a}(ℝ) × H^{b}(ℝ) × H^{c}(ℝ)`.**
For exponents `a, b, c ∈ ℝ` in the optimal regularity cone
`1 / 2 < a + b + c`, `0 ≤ a + b`, `0 ≤ a + c`, `0 ≤ b + c`, this is the unique continuous
`ℂ`-trilinear form extending `(φ, ψ, χ) ↦ ∫ x, φ x * ψ x * χ x` on Schwartz functions. -/
def selbergTesfahunTrilinear {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c) :
    H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{c}(ℝ) →L[ℂ] ℂ :=
  mkTrilinearCLM
    (fun u v w ↦ ∫ p : ℝ × ℝ,
      selbergIntegrand a b c (𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ))
        (𝓕 v.toLp : Lp ℂ 2 (volume : Measure ℝ))
        (𝓕 w.toLp : Lp ℂ 2 (volume : Measure ℝ)) p ∂(volume.prod volume))
    (selbergTesfahunConst a b c) (selbergTesfahunConst_nonneg a b c)
    (fun u₁ u₂ v w ↦ by
      simp only [toLp_add, FourierTransform.fourier_add]
      rw [← integral_add (integrable_selbergIntegrand habc hab hac hbc _ _ _).1
        (integrable_selbergIntegrand habc hab hac hbc _ _ _).1]; refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (Lp.coeFn_add (𝓕 u₁.toLp) (𝓕 u₂.toLp))] with p hp
      simp only [selbergIntegrand, hp, Pi.add_apply]; ring)
    (fun μ u v w ↦ by
      simp only [toLp_smul, FourierTransform.fourier_smul]; rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (Lp.coeFn_smul μ (𝓕 u.toLp))] with p hp
      simp only [selbergIntegrand, hp, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ w ↦ by
      simp only [toLp_add, FourierTransform.fourier_add]
      rw [← integral_add (integrable_selbergIntegrand habc hab hac hbc _ _ _).1
        (integrable_selbergIntegrand habc hab hac hbc _ _ _).1]; refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (Lp.coeFn_add (𝓕 v₁.toLp) (𝓕 v₂.toLp))] with p hp
      simp only [selbergIntegrand, hp, Pi.add_apply]; ring)
    (fun μ u v w ↦ by
      simp only [toLp_smul, FourierTransform.fourier_smul]; rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (Lp.coeFn_smul μ (𝓕 v.toLp))] with p hp
      simp only [selbergIntegrand, hp, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v w₁ w₂ ↦ by
      simp only [toLp_add, FourierTransform.fourier_add]
      rw [← integral_add (integrable_selbergIntegrand habc hab hac hbc _ _ _).1
        (integrable_selbergIntegrand habc hab hac hbc _ _ _).1]; refine integral_congr_ae ?_
      filter_upwards [qmp_neg_add.ae (Lp.coeFn_add (𝓕 w₁.toLp) (𝓕 w₂.toLp))] with p hp
      simp only [selbergIntegrand, hp, Pi.add_apply]; ring)
    (fun μ u v w ↦ by
      simp only [toLp_smul, FourierTransform.fourier_smul]; rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [qmp_neg_add.ae (Lp.coeFn_smul μ (𝓕 w.toLp))] with p hp
      simp only [selbergIntegrand, hp, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v w ↦ by
      simpa only [norm_fourier_toLp_eq] using
        (integrable_selbergIntegrand habc hab hac hbc (𝓕 u.toLp) (𝓕 v.toLp) (𝓕 w.toLp)).2)

/-- Integral representation of `selbergTesfahunTrilinear` in weighted Fourier coordinates. -/
theorem selbergTesfahunTrilinear_apply {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)) :
    selbergTesfahunTrilinear habc hab hac hbc u v w =
      ∫ p : ℝ × ℝ,
        ((((1 + p.1 ^ 2) ^ (-a / 2) * (1 + p.2 ^ 2) ^ (-b / 2) *
          (1 + (-p.1 - p.2) ^ 2) ^ (-c / 2) : ℝ) : ℂ)) *
          ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure ℝ)) p.1 *
            (𝓕 v.toLp : Lp ℂ 2 (volume : Measure ℝ)) p.2 *
            (𝓕 w.toLp : Lp ℂ 2 (volume : Measure ℝ)) (-p.1 - p.2))
        ∂(volume.prod volume) := by
  simp only [selbergTesfahunTrilinear, mkTrilinearCLM, selbergIntegrand,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Operator norm bound for `selbergTesfahunTrilinear`. -/
theorem opNorm_selbergTesfahunTrilinear_le {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c) :
    ‖selbergTesfahunTrilinear habc hab hac hbc‖ ≤ selbergTesfahunConst a b c :=
  ContinuousLinearMap.opNorm_le_bound _ (selbergTesfahunConst_nonneg a b c) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (selbergTesfahunConst_nonneg a b c) (norm_nonneg u)) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (selbergTesfahunConst_nonneg a b c) (norm_nonneg u))
          (norm_nonneg v)) fun w ↦ by
        have h := (integrable_selbergIntegrand habc hab hac hbc (𝓕 u.toLp) (𝓕 v.toLp) (𝓕 w.toLp)).2
        simpa only [selbergTesfahunTrilinear_apply, selbergIntegrand, norm_fourier_toLp_eq] using h

/-- **Trilinear norm bound for `selbergTesfahunTrilinear`.**
`‖selbergTesfahunTrilinear habc hab hac hbc u v w‖ ≤`
`selbergTesfahunConst a b c * ‖u‖ * ‖v‖ * ‖w‖`. -/
theorem norm_selbergTesfahunTrilinear_le {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)) :
    ‖selbergTesfahunTrilinear habc hab hac hbc u v w‖ ≤
      selbergTesfahunConst a b c * ‖u‖ * ‖v‖ * ‖w‖ := by
  have h := (integrable_selbergIntegrand habc hab hac hbc (𝓕 u.toLp) (𝓕 v.toLp) (𝓕 w.toLp)).2
  simpa only [selbergTesfahunTrilinear_apply, selbergIntegrand, norm_fourier_toLp_eq] using h

private theorem coeFn_fourier_toLp_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    ((𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp : Lp ℂ 2 (volume : Measure ℝ)) :
        ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 φ ξ := by
  have hw : (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  set g : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ)
  have h1 : (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp : Lp ℂ 2 (volume : Measure ℝ)) =
      g.toLp 2 volume := by
    rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  rw [h1]
  filter_upwards [SchwartzMap.coeFn_toLp g (p := 2) two_ne_zero volume] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw]
  simp [Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- **Compatibility with the Schwartz trilinear integral.**
On Schwartz functions `φ, ψ, χ ∈ 𝓢(ℝ, ℂ)`, `selbergTesfahunTrilinear` evaluates to
`∫ x, φ x * ψ x * χ x`. -/
@[simp]
theorem selbergTesfahunTrilinear_schwartz {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (φ ψ χ : 𝓢(ℝ, ℂ)) :
    selbergTesfahunTrilinear habc hab hac hbc
        (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ)
        (SchwartzMap.toBesselPotentialSpaceCLM c 2 χ) =
      ∫ x, φ x * ψ x * χ x := by
  have hae1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ).toLp : Lp ℂ 2 (volume : Measure ℝ)) p.1 =
        (((1 + p.1 ^ 2) ^ (a / 2) : ℝ) : ℂ) * 𝓕 φ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (coeFn_fourier_toLp_toBesselPotentialSpaceCLM a φ)
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ).toLp : Lp ℂ 2 (volume : Measure ℝ)) p.2 =
        (((1 + p.2 ^ 2) ^ (b / 2) : ℝ) : ℂ) * 𝓕 ψ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (coeFn_fourier_toLp_toBesselPotentialSpaceCLM b ψ)
  have hae3 := qmp_neg_add.ae (coeFn_fourier_toLp_toBesselPotentialSpaceCLM c χ)
  have hcancel (t x : ℝ) :
      (((1 + x ^ 2) ^ (-t / 2) : ℝ) : ℂ) * (((1 + x ^ 2) ^ (t / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + x ^ 2),
      show -t / 2 + t / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  have hstep1 : selbergTesfahunTrilinear habc hab hac hbc
        (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ)
        (SchwartzMap.toBesselPotentialSpaceCLM c 2 χ) =
      ∫ p : ℝ × ℝ, 𝓕 φ p.1 * 𝓕 ψ p.2 * 𝓕 χ (-p.1 - p.2) ∂(volume.prod volume) := by
    rw [selbergTesfahunTrilinear_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae1, hae2, hae3] with p h1 h2 h3
    rw [h1, h2, h3]; push_cast
    calc _ = ((((1 + p.1 ^ 2) ^ (-a / 2) : ℝ) : ℂ) * (((1 + p.1 ^ 2) ^ (a / 2) : ℝ) : ℂ)) *
          ((((1 + p.2 ^ 2) ^ (-b / 2) : ℝ) : ℂ) * (((1 + p.2 ^ 2) ^ (b / 2) : ℝ) : ℂ)) *
          ((((1 + (-p.1 - p.2) ^ 2) ^ (-c / 2) : ℝ) : ℂ) *
            (((1 + (-p.1 - p.2) ^ 2) ^ (c / 2) : ℝ) : ℂ)) *
          (𝓕 φ p.1 * 𝓕 ψ p.2 * 𝓕 χ (-p.1 - p.2)) := by ring
      _ = 𝓕 φ p.1 * 𝓕 ψ p.2 * 𝓕 χ (-p.1 - p.2) := by
          rw [hcancel, hcancel, hcancel, one_mul, one_mul, one_mul]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ 𝓕 φ p.1 * 𝓕 ψ p.2 * 𝓕 χ (-p.1 - p.2))
      (volume.prod volume) := by
    obtain ⟨C, hC⟩ := (𝓕 χ).decay' 0 0
    refine (((𝓕 φ).integrable.norm.mul_prod (𝓕 ψ).integrable.norm).const_mul C).mono'
      ((((𝓕 φ).continuous.comp continuous_fst).mul
        ((𝓕 ψ).continuous.comp continuous_snd)).mul
        ((𝓕 χ).continuous.comp (continuous_fst.neg.sub continuous_snd))).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have h0 : ‖(𝓕 χ) (-p.1 - p.2)‖ ≤ C := by
      have h' := hC (-p.1 - p.2)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h'
      exact h'
    rw [norm_mul, norm_mul]
    calc ‖𝓕 φ p.1‖ * ‖𝓕 ψ p.2‖ * ‖𝓕 χ (-p.1 - p.2)‖
        ≤ ‖𝓕 φ p.1‖ * ‖𝓕 ψ p.2‖ * C := by gcongr
      _ = C * (‖𝓕 φ p.1‖ * ‖𝓕 ψ p.2‖) := by ring
  rw [hstep1, MeasureTheory.integral_prod _ hint_prod]
  have hinner (ξ : ℝ) :
      ∫ η, 𝓕 φ ξ * 𝓕 ψ η * 𝓕 χ (-ξ - η) =
        𝓕 φ ξ * 𝓕 (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) χ) (-ξ) := by
    rw [SchwartzMap.fourier_smulLeftCLM_apply]; simp_rw [smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
  simp_rw [hinner]
  have hstep := SchwartzMap.integral_fourier_mul_eq φ
    (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) χ))
  rw [FourierTransform.fourier_fourierInv_eq] at hstep
  rw [show ∫ ξ, 𝓕 φ ξ * 𝓕 (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) χ) (-ξ) =
      ∫ x, φ x * (SchwartzMap.smulLeftCLM ℂ (ψ : ℝ → ℂ) χ) x from by
    rw [← hstep]; refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [SchwartzMap.fourierInv_apply_eq_fourier_neg]]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul, mul_assoc]

/-- **Schwartz trilinear integral Selberg–Tesfahun estimate.**
For `1 / 2 < a + b + c`, `0 ≤ a + b`, `0 ≤ a + c`, `0 ≤ b + c` and `φ, ψ, χ ∈ 𝓢(ℝ, ℂ)`:
`‖∫ x, φ x * ψ x * χ x‖ ≤ selbergTesfahunConst a b c * ‖φ‖_{H^a} * ‖ψ‖_{H^b} * ‖χ‖_{H^c}`. -/
theorem norm_integral_schwartz_mul_mul_le {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (φ ψ χ : 𝓢(ℝ, ℂ)) :
    ‖∫ x, φ x * ψ x * χ x‖ ≤
      selbergTesfahunConst a b c *
        ‖SchwartzMap.toBesselPotentialSpaceCLM a 2 φ‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM c 2 χ‖ := by
  rw [← selbergTesfahunTrilinear_schwartz habc hab hac hbc φ ψ χ]
  exact norm_selbergTesfahunTrilinear_le habc hab hac hbc _ _ _

/-- **Uniqueness of `selbergTesfahunTrilinear`.**
Any continuous `ℂ`-trilinear map `H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{c}(ℝ) →L[ℂ] ℂ` that agrees with
`(φ, ψ, χ) ↦ ∫ x, φ x * ψ x * χ x` on Schwartz functions equals `selbergTesfahunTrilinear`. -/
theorem eq_selbergTesfahunTrilinear_of_schwartz {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    {T : H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{c}(ℝ) →L[ℂ] ℂ}
    (hT : ∀ φ ψ χ : 𝓢(ℝ, ℂ),
      T (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ)
        (SchwartzMap.toBesselPotentialSpaceCLM c 2 χ) = ∫ x, φ x * ψ x * χ x) :
    T = selbergTesfahunTrilinear habc hab hac hbc :=
  continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦
    continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦
      continuousLinearMap_ext ENNReal.ofNat_ne_top fun χ ↦ by
        rw [hT, selbergTesfahunTrilinear_schwartz]

/-- Symmetry of `selbergTesfahunTrilinear` in its first two arguments. -/
theorem selbergTesfahunTrilinear_swap_left {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)) :
    selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < b + a + c) (by linarith) hbc hac v u w =
      selbergTesfahunTrilinear habc hab hac hbc u v w := by
  have hEq := eq_selbergTesfahunTrilinear_of_schwartz habc hab hac hbc
    (T := (selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < b + a + c)
      (by linarith) hbc hac).flip) fun φ ψ χ ↦ by
    simp only [ContinuousLinearMap.flip_apply, selbergTesfahunTrilinear_schwartz]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  exact congrArg (fun S ↦ S u v w) hEq

/-- Symmetry of `selbergTesfahunTrilinear` in its last two arguments. -/
theorem selbergTesfahunTrilinear_swap_right {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)) :
    selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < a + c + b) hac hab (by linarith) u w v =
      selbergTesfahunTrilinear habc hab hac hbc u v w := by
  let L₁ : H^{a}(ℝ) →L[ℂ] ℂ := (ContinuousLinearMap.apply ℂ ℂ v).comp
    ((ContinuousLinearMap.apply ℂ (H^{b}(ℝ) →L[ℂ] ℂ) w).comp
      (selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < a + c + b) hac hab (by linarith)))
  let L₂ : H^{a}(ℝ) →L[ℂ] ℂ := (ContinuousLinearMap.apply ℂ ℂ w).comp
    ((ContinuousLinearMap.apply ℂ (H^{c}(ℝ) →L[ℂ] ℂ) v).comp
      (selbergTesfahunTrilinear habc hab hac hbc))
  have hL : L₁ = L₂ := continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦
    congrArg (fun S ↦ S v w) (continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦
      continuousLinearMap_ext ENNReal.ofNat_ne_top fun χ ↦ by
        simp only [ContinuousLinearMap.flip_apply, selbergTesfahunTrilinear_schwartz]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring) :
      (selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < a + c + b) hac hab (by linarith)
        (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ)).flip =
        selbergTesfahunTrilinear habc hab hac hbc (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ))
  exact congrArg (fun L ↦ L u) hL

/-- Cyclic symmetry of `selbergTesfahunTrilinear`. -/
theorem selbergTesfahunTrilinear_cycle {a b c : ℝ}
    (habc : (1 / 2 : ℝ) < a + b + c) (hab : 0 ≤ a + b) (hac : 0 ≤ a + c) (hbc : 0 ≤ b + c)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)) :
    selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < b + c + a) hbc (by linarith)
        (by linarith) v w u =
      selbergTesfahunTrilinear habc hab hac hbc u v w := by
  rw [selbergTesfahunTrilinear_swap_right (by linarith : (1 / 2 : ℝ) < b + a + c) (by linarith)
    hbc hac v u w]
  exact selbergTesfahunTrilinear_swap_left habc hab hac hbc u v w

/-! ### 4. Bilinear Selberg–Tesfahun Sobolev multiplication -/

private def strongDualComplexEquiv : StrongDual ℂ ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun f := f 1
  invFun z := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext; simp
  right_inv z := by simp
  norm_map' f := le_antisymm (by simpa using f.le_opNorm (1 : ℂ))
    (ContinuousLinearMap.opNorm_le_bound f (norm_nonneg (f 1)) fun z ↦ by
      have hfz : f z = z * f 1 := by simpa [smul_eq_mul] using f.map_smul z (1 : ℂ)
      rw [hfz, norm_mul, mul_comm]; exact le_rfl)

private def lpStrongDualEquiv :
    Lp (StrongDual ℂ ℂ) 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) := by
  let L : StrongDual ℂ ℂ →L[ℂ] ℂ :=
    strongDualComplexEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let L' : ℂ →L[ℂ] StrongDual ℂ ℂ :=
    strongDualComplexEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact
    { toFun := fun f ↦ L.compLp f, invFun := fun g ↦ L'.compLp g
      map_add' := fun f₁ f₂ ↦ Lp.ext <| by
        filter_upwards [L.coeFn_compLp (f₁ + f₂), Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add (L.compLp f₁) (L.compLp f₂), L.coeFn_compLp f₁, L.coeFn_compLp f₂]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, map_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [L.coeFn_compLp (c • f), Lp.coeFn_smul c f,
          Lp.coeFn_smul c (L.compLp f), L.coeFn_compLp f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, map_smul]
      left_inv := fun f ↦ Lp.ext <| by
        filter_upwards [L'.coeFn_compLp (L.compLp f), L.coeFn_compLp f] with x h1 h2
        rw [h1, h2]; exact strongDualComplexEquiv.symm_apply_apply (f x)
      right_inv := fun g ↦ Lp.ext <| by
        filter_upwards [L.coeFn_compLp (L'.compLp g), L'.coeFn_compLp g] with x h1 h2
        rw [h1, h2]; exact strongDualComplexEquiv.apply_symm_apply (g x)
      norm_map' := fun f ↦ by
        change ‖L.compLp f‖ = ‖f‖; rw [Lp.norm_def, Lp.norm_def]; congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [L.coeFn_compLp f] with x hx
        rw [hx]; exact strongDualComplexEquiv.norm_map _ }

private def scalarDualEquivSymm (r : ℝ) : StrongDual ℂ H^{-r}(ℝ) ≃ₗᵢ[ℂ] H^{r}(ℝ) :=
  ((dualEquiv (E := ℝ) (F := ℂ) (-r) 2 2 ENNReal.ofNat_ne_top).symm.trans
    ((toLpₗᵢ ℝ (StrongDual ℂ ℂ) (- -r) 2).trans lpStrongDualEquiv)).trans (toLpₗᵢ ℝ ℂ r 2).symm

private theorem besselPotentialPairing_scalarDualEquivSymm (r : ℝ)
    (Λ : StrongDual ℂ H^{-r}(ℝ)) (w : H^{-r}(ℝ)) :
    (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing r 2 2
      (scalarDualEquivSymm r Λ) w = Λ w := by
  rw [ContinuousLinearMap.besselPotentialPairing_apply]
  set u0 : H^{- -r}(ℝ, StrongDual ℂ ℂ) :=
    (dualEquiv (E := ℝ) (F := ℂ) (-r) 2 2 ENNReal.ofNat_ne_top).symm Λ
  have h2 : Λ w = ∫ x, u0.toLp x (w.toLp x) := by
    rw [← dualEquiv_apply_eq_integral ENNReal.ofNat_ne_top u0 w,
      LinearIsometryEquiv.apply_symm_apply]
  rw [h2]; refine integral_congr_ae ?_
  let L : StrongDual ℂ ℂ →L[ℂ] ℂ :=
    strongDualComplexEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have h3 : (scalarDualEquivSymm r Λ).toLp = L.compLp u0.toLp := by
    rw [← toLpₗᵢ_apply]
    simp only [scalarDualEquivSymm, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, toLpₗᵢ_apply]; rfl
  rw [h3]
  filter_upwards [L.coeFn_compLp u0.toLp] with x hx
  rw [hx]; change (u0.toLp x 1) * w.toLp x = u0.toLp x (w.toLp x)
  simpa [smul_eq_mul, mul_comm] using ((u0.toLp x).map_smul (w.toLp x) (1 : ℂ)).symm

/-- **Bilinear Selberg–Tesfahun Sobolev multiplication `H^{a}(ℝ) × H^{b}(ℝ) → H^{r}(ℝ)`.**
For exponents `a, b, r ∈ ℝ` with `r ≤ a`, `r ≤ b`, `0 ≤ a + b`, and `1 / 2 < a + b - r`,
this is the unique continuous `ℂ`-bilinear multiplication operator extending the pointwise product
of Schwartz functions, constructed via duality from `selbergTesfahunTrilinear` at `(a, b, -r)`. -/
def selbergTesfahunMul {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r) :
    H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{r}(ℝ) :=
  (ContinuousLinearMap.compL ℂ H^{b}(ℝ) (StrongDual ℂ H^{-r}(ℝ)) H^{r}(ℝ)
    (scalarDualEquivSymm r).toLinearIsometry.toContinuousLinearMap).comp
      (selbergTesfahunTrilinear
        (by linarith : (1 / 2 : ℝ) < a + b + (-r)) hab
        (by linarith : 0 ≤ a + (-r)) (by linarith : 0 ≤ b + (-r)))

/-- **Duality characterization of `selbergTesfahunMul`.**
Pairing `selbergTesfahunMul ... u v ∈ H^{r}(ℝ)` against any `w ∈ H^{-r}(ℝ)` via the canonical
density pairing equals `selbergTesfahunTrilinear ... u v w`. -/
theorem besselPotentialPairing_selbergTesfahunMul {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{-r}(ℝ)) :
    (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing r 2 2
        (selbergTesfahunMul hra hrb hab habr u v) w =
      selbergTesfahunTrilinear
        (by linarith : (1 / 2 : ℝ) < a + b + (-r)) hab
        (by linarith : 0 ≤ a + (-r)) (by linarith : 0 ≤ b + (-r)) u v w :=
  besselPotentialPairing_scalarDualEquivSymm r _ w

/-- **Bilinear norm bound for `selbergTesfahunMul`.**
`‖selbergTesfahunMul hra hrb hab habr u v‖ ≤ selbergTesfahunConst a b (-r) * ‖u‖ * ‖v‖`. -/
theorem norm_selbergTesfahunMul_le {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) :
    ‖selbergTesfahunMul hra hrb hab habr u v‖ ≤
      selbergTesfahunConst a b (-r) * ‖u‖ * ‖v‖ := by
  change ‖(scalarDualEquivSymm r)
    (selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < a + b + (-r)) hab
      (by linarith) (by linarith) u v)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (selbergTesfahunConst_nonneg a b (-r)) (norm_nonneg u))
      (norm_nonneg v)) fun w ↦ norm_selbergTesfahunTrilinear_le _ _ _ _ u v w

private theorem eq_of_besselPotentialPairing_schwartz {r : ℝ} {f g : H^{r}(ℝ)}
    (h : ∀ χ : 𝓢(ℝ, ℂ),
      (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing r 2 2 f
        (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 χ) =
      (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing r 2 2 g
        (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 χ)) :
    f = g := by
  apply ext; ext χ
  rw [toDistr_apply_eq_besselPotentialPairing 2 f χ,
    toDistr_apply_eq_besselPotentialPairing 2 g χ]
  have h1 (y : H^{r}(ℝ)) :
      (ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing r 2 2 y
        (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 χ) =
      (ContinuousLinearMap.mul ℂ ℂ).besselPotentialPairing r 2 2 y
        (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 χ) := by
    rw [ContinuousLinearMap.besselPotentialPairing_apply,
      ContinuousLinearMap.besselPotentialPairing_apply]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
  rw [h1 f, h1 g, h χ]

/-- **Compatibility of `selbergTesfahunMul` with pointwise multiplication of Schwartz
functions.** -/
@[simp]
theorem selbergTesfahunMul_schwartz {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (φ ψ : 𝓢(ℝ, ℂ)) :
    selbergTesfahunMul hra hrb hab habr
        (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.smulLeftCLM ℂ (φ : ℝ → ℂ) ψ) := by
  refine eq_of_besselPotentialPairing_schwartz fun χ ↦ ?_
  rw [besselPotentialPairing_selbergTesfahunMul, selbergTesfahunTrilinear_schwartz,
    ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth])

/-- **Uniqueness of `selbergTesfahunMul`.**
Any continuous `ℂ`-bilinear map `H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{r}(ℝ)` that agrees with
pointwise multiplication on Schwartz functions equals `selbergTesfahunMul`. -/
theorem eq_selbergTesfahunMul_of_schwartz {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    {M : H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{r}(ℝ)}
    (hM : ∀ φ ψ : 𝓢(ℝ, ℂ),
      M (SchwartzMap.toBesselPotentialSpaceCLM a 2 φ)
        (SchwartzMap.toBesselPotentialSpaceCLM b 2 ψ) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.smulLeftCLM ℂ (φ : ℝ → ℂ) ψ)) :
    M = selbergTesfahunMul hra hrb hab habr :=
  continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦
    continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by rw [hM, selbergTesfahunMul_schwartz]

/-- **Commutativity of `selbergTesfahunMul`.** -/
theorem selbergTesfahunMul_comm {a b r : ℝ}
    (hra : r ≤ a) (hrb : r ≤ b) (hab : 0 ≤ a + b) (habr : (1 / 2 : ℝ) < a + b - r)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) :
    selbergTesfahunMul hrb hra (by linarith) (by linarith) v u =
      selbergTesfahunMul hra hrb hab habr u v := by
  refine eq_of_besselPotentialPairing_schwartz fun χ ↦ ?_
  rw [besselPotentialPairing_selbergTesfahunMul, besselPotentialPairing_selbergTesfahunMul]
  exact selbergTesfahunTrilinear_swap_left _ _ _ _ u v _

/-! ### 5. Isometric Bessel shift operator and conjugated multiplication bound -/

/-- **Isometric Bessel shift operator `J^r : H^{s}(ℝ) ≃ₗᵢ[ℂ] H^{s - r}(ℝ)`.**
Applies `besselPotential ℝ ℂ r` with Fourier symbol `⟨ξ⟩ ^ r = (1 + ξ²) ^ (r / 2)` to the
underlying tempered distribution while preserving `u.toLp`. -/
def besselShiftₗᵢ (s r : ℝ) : H^{s}(ℝ) ≃ₗᵢ[ℂ] H^{s - r}(ℝ) :=
  (toLpₗᵢ ℝ ℂ s 2).trans (toLpₗᵢ ℝ ℂ (s - r) 2).symm

@[simp] theorem toLp_besselShiftₗᵢ (s r : ℝ) (u : H^{s}(ℝ)) :
    (besselShiftₗᵢ s r u).toLp = u.toLp := by
  rw [← toLpₗᵢ_apply, besselShiftₗᵢ, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, toLpₗᵢ_apply]

@[simp] theorem toDistr_besselShiftₗᵢ (s r : ℝ) (u : H^{s}(ℝ)) :
    (besselShiftₗᵢ s r u).toDistr = besselPotential ℝ ℂ r u.toDistr := by
  simp only [besselShiftₗᵢ, LinearIsometryEquiv.trans_apply, toLpₗᵢ_apply, toLpₗᵢ_symm_apply]
  rw [← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply]; congr 2; ring

@[simp] theorem toLp_besselShiftₗᵢ_symm (s r : ℝ) (u : H^{s - r}(ℝ)) :
    ((besselShiftₗᵢ s r).symm u).toLp = u.toLp := by
  have h := toLp_besselShiftₗᵢ s r ((besselShiftₗᵢ s r).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h; exact h.symm

@[simp] theorem toDistr_besselShiftₗᵢ_symm (s r : ℝ) (u : H^{s - r}(ℝ)) :
    ((besselShiftₗᵢ s r).symm u).toDistr = besselPotential ℝ ℂ (-r) u.toDistr := by
  have h := toDistr_besselShiftₗᵢ s r ((besselShiftₗᵢ s r).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  calc ((besselShiftₗᵢ s r).symm u).toDistr
      = besselPotential ℝ ℂ (-r) (besselPotential ℝ ℂ r ((besselShiftₗᵢ s r).symm u).toDistr) := by
        rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
          ContinuousLinearMap.id_apply]
    _ = besselPotential ℝ ℂ (-r) u.toDistr := by rw [← h]

theorem besselShiftₗᵢ_zero (s : ℝ) (u : H^{s}(ℝ)) :
    (besselShiftₗᵢ s 0 u).toDistr = u.toDistr := by
  rw [toDistr_besselShiftₗᵢ, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- Composition law for `besselShiftₗᵢ`: shifting by `r₁` then `r₂` shifts by `r₁ + r₂`. -/
theorem toDistr_besselShiftₗᵢ_comp (s r₁ r₂ : ℝ) (u : H^{s}(ℝ)) :
    (besselShiftₗᵢ (s - r₁) r₂ (besselShiftₗᵢ s r₁ u)).toDistr =
      (besselShiftₗᵢ s (r₁ + r₂) u).toDistr := by
  rw [toDistr_besselShiftₗᵢ, toDistr_besselShiftₗᵢ, toDistr_besselShiftₗᵢ,
    besselPotential_besselPotential_apply, add_comm]

/-- **Bessel-conjugated multiplication bound.**
For `1 ≤ s` and `f, u ∈ H^{s}(ℝ)`, the Bessel-conjugated product
`J^{-2} M_{s, s - 2, s - 2}(f, J^2 u)` lies in `H^{s}(ℝ)` with
`‖J^{-2} M_{s, s - 2, s - 2}(f, J^2 u)‖_{H^s} ≤`
`selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ * ‖u‖`. -/
theorem norm_besselShift_selbergTesfahunMul_le {s : ℝ} (hs : 1 ≤ s) (f u : H^{s}(ℝ)) :
    ‖besselShiftₗᵢ (s - 2) (-2)
        (selbergTesfahunMul (by linarith : s - 2 ≤ s) le_rfl
          (by linarith : 0 ≤ s + (s - 2)) (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2))
          f (besselShiftₗᵢ s 2 u))‖ ≤
      selbergTesfahunConst s (s - 2) (2 - s) * ‖f‖ * ‖u‖ := by
  rw [LinearIsometryEquiv.norm_map]
  have h := norm_selbergTesfahunMul_le (by linarith : s - 2 ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - 2)) (by linarith : (1 / 2 : ℝ) < s + (s - 2) - (s - 2))
    f (besselShiftₗᵢ s 2 u)
  rw [LinearIsometryEquiv.norm_map] at h
  rwa [show -(s - 2) = 2 - s by ring] at h

/-! ### 6. Literal `L¹` trilinear estimate for nonnegative exponents -/

private theorem exists_eLpNorm_inclusion_le_of_pos {s s' : ℝ}
    (hs : 0 ≤ s) (hs'pos : 0 < s') (hs'half : s' < 1 / 2) (hs'lt : s' < s) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      ∀ u : H^{s}(ℝ),
        eLpNorm (inclusion hs u).toLp (ENNReal.ofReal ((1 / 2 - s')⁻¹)) volume ≤ C * ‖u‖ₑ := by
  set p : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 - s')⁻¹)
  set p' : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 + s')⁻¹)
  set r : ℝ≥0∞ := ENNReal.ofReal (s'⁻¹)
  have h12sub : 0 < 1 / 2 - s' := by linarith
  have h12add : 0 < 1 / 2 + s' := by linarith
  have hp'_ge1 : 1 ≤ p' := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [one_le_inv₀ h12add]; linarith)
  have hp'_le2 : p' ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [inv_le_comm₀ h12add two_pos]; linarith)
  have hp'_conj : p'.conjExponent = p :=
    (show p'.HolderConjugate p from ⟨by
      rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h12add),
        ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h12sub),
        inv_inv, inv_inv, ← ENNReal.ofReal_add h12add.le h12sub.le]; norm_num⟩).conjExponent_eq
  have hht : ENNReal.HolderTriple r 2 p' := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hs'pos), inv_inv,
      ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h12add), inv_inv,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_inv_of_pos two_pos]; norm_num,
      ← ENNReal.ofReal_add hs'pos.le (by norm_num)]
    congr 1; ring⟩
  have hr_ne0 : r ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs'pos)).ne'
  set w : ℝ → ℝ := fun ξ ↦ (1 + ξ ^ 2) ^ (-s / 2)
  have hw_mem : MemLp w r volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hr_ne0 ENNReal.ofReal_ne_top
      (continuous_selbergWeight s).aestronglyMeasurable]
    have hgt : (Module.finrank ℝ ℝ : ℝ) < s * s'⁻¹ := by
      rw [Module.finrank_self]; push_cast; rwa [lt_mul_inv_iff₀ hs'pos, one_mul]
    convert (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hgt).lintegral_lt_top
      using 2
    funext ξ
    rw [ENNReal.toReal_ofReal (inv_pos.mpr hs'pos).le, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_pos.mpr hs'pos).le,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ξ ^ 2), Real.norm_eq_abs, sq_abs]
    congr 2; ring
  set C : ℝ≥0∞ := eLpNorm w r volume
  have hC_ne_top : C ≠ ∞ := hw_mem.eLpNorm_ne_top
  refine ⟨C, eLpNorm_selbergWeight_ne_zero s hr_ne0, hC_ne_top, fun u ↦ ?_⟩
  have hschwartz (φ : 𝓢(ℝ, ℂ)) :
      eLpNorm (φ : ℝ → ℂ) p volume ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 φ‖ₑ := by
    have hhy := (𝓕 φ).integrable.eLpNorm_fourier_le hp'_ge1 hp'_le2
    rw [hp'_conj] at hhy
    have hneg : eLpNorm (φ : ℝ → ℂ) p volume = eLpNorm (𝓕 (⇑(𝓕 φ : 𝓢(ℝ, ℂ)))) p volume := by
      rw [show (𝓕 (⇑(𝓕 φ : 𝓢(ℝ, ℂ)))) = fun x ↦ φ (-x) from funext fun x ↦ by
        rw [← SchwartzMap.fourier_coe, ← neg_neg x, ← SchwartzMap.fourierInv_apply_eq_fourier_neg,
          FourierTransform.fourierInv_fourier_eq, neg_neg]]
      exact (eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable
        (Measure.measurePreserving_neg volume)).symm
    rw [hneg]; refine hhy.trans ?_
    have hfac : (⇑(𝓕 φ : 𝓢(ℝ, ℂ))) =
        w • fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 φ ξ := funext fun ξ ↦ by
      simp only [Pi.smul_apply', w, Complex.real_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
        show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
    conv_lhs => rw [hfac]
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := r) (q := 2) (r := p')
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr h12add))).trans_eq ?_
    congr 1
    rw [← ofReal_norm, SchwartzMap.norm_toBesselPotentialSpaceCLM s φ,
      ENNReal.ofReal_toReal
        (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s φ 2 two_ne_zero).eLpNorm_ne_top]
    exact eLpNorm_congr_ae (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  obtain ⟨φ, hφ_lim⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) (p := 2) s
      ENNReal.ofNat_ne_top u)
  choose ψ hψ using hφ_lim.1
  have hlim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (ψ n)) atTop (𝓝 u) := by
    simpa only [hψ] using hφ_lim.2
  have hlim0 :
      Tendsto (fun n ↦ (inclusion hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (ψ n))).toLp)
        atTop (𝓝 (inclusion hs u).toLp) :=
    ((show Continuous fun v : H^{s}(ℝ) ↦ (inclusion hs v).toLp by
      simpa [Function.comp_def] using (toLpₗᵢ ℝ ℂ 0 2).continuous.comp (inclusion hs).continuous
    ).tendsto u).comp hlim
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim0).exists_seq_tendsto_ae
  have hlim_ae :
      ∀ᵐ x ∂volume, Tendsto (fun k ↦ ψ (ns k) x) atTop (𝓝 ((inclusion hs u).toLp x)) := by
    have hpsi_ae : ∀ᵐ x ∂volume, ∀ k,
        (inclusion hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (ψ (ns k)))).toLp x =
          ψ (ns k) x := ae_all_iff.mpr fun k ↦ by
      rw [inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      exact SchwartzMap.coeFn_toLp (ψ (ns k)) two_ne_zero volume
    filter_upwards [hns, hpsi_ae] with x hx hrep; exact hx.congr hrep
  calc eLpNorm (inclusion hs u).toLp p volume
      ≤ atTop.liminf (fun k ↦ eLpNorm (ψ (ns k) : ℝ → ℂ) p volume) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (ψ (ns k)).continuous.aestronglyMeasurable)
          _ (Lp.aestronglyMeasurable _) hlim_ae
    _ ≤ atTop.liminf (fun k ↦ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (ψ (ns k))‖ₑ) :=
        liminf_le_liminf (.of_forall fun k ↦ hschwartz (ψ (ns k)))
    _ = C * ‖u‖ₑ := (ENNReal.Tendsto.const_mul
        ((continuous_eNorm.tendsto u).comp (hlim.comp hmono.tendsto_atTop))
        (Or.inr hC_ne_top)).liminf_eq

private theorem exists_eLpNorm_inclusion_le {s s' : ℝ}
    (hs : 0 ≤ s) (hs'0 : 0 ≤ s') (hs'half : s' < 1 / 2) (hstrict : s' = 0 ∨ s' < s) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      ∀ u : H^{s}(ℝ),
        eLpNorm (inclusion hs u).toLp (ENNReal.ofReal ((1 / 2 - s')⁻¹)) volume ≤ C * ‖u‖ₑ := by
  rcases eq_or_lt_of_le hs'0 with rfl | hs'pos
  · refine ⟨1, one_ne_zero, ENNReal.one_ne_top, fun u ↦ ?_⟩
    have h2 : ENNReal.ofReal ((1 / 2 - (0 : ℝ))⁻¹) = 2 := by norm_num
    rw [h2, one_mul, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, norm_toLp_eq]
    exact ENNReal.ofReal_le_ofReal (norm_inclusion_apply_le hs u)
  · rcases hstrict with rfl | hs'lt
    · exact absurd rfl hs'pos.ne'
    · exact exists_eLpNorm_inclusion_le_of_pos hs hs'pos hs'half hs'lt

private theorem exists_ae_norm_inclusion_le {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : H^{s}(ℝ),
      ∀ᵐ x ∂volume, ‖(inclusion (by linarith : (0 : ℝ) ≤ s) u).toLp x‖ ≤ K * ‖u‖ := by
  have hsdim : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  obtain ⟨K, _, hK⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := ℝ) (F := ℂ) hsdim
  refine ⟨K + 1, by linarith, fun u ↦ ?_⟩
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have h0 : ((inclusion hs0 u).toLp : 𝓢'(ℝ, ℂ)) = u.toDistr := by
    rw [← toDistr_inclusion hs0 u]
    simp
  have hmem : ((inclusion hs0 u).toLp : 𝓢'(ℝ, ℂ)).MemSobolev s 2 := h0 ▸ u.memSobolev_toDistr
  have heq : hmem.toBesselPotentialSpace = u :=
    ext (by rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr, h0])
  filter_upwards [hK hmem] with x hx; rw [heq] at hx; nlinarith [norm_nonneg u]

private theorem exists_L1_bound_supercritical {s₁ s₂ s₃ : ℝ}
    (hs₁ : (1 / 2 : ℝ) < s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : H^{s₁}(ℝ)) (v : H^{s₂}(ℝ)) (w : H^{s₃}(ℝ)),
      Integrable (fun x ↦ (inclusion (by linarith : (0 : ℝ) ≤ s₁) u).toLp x *
        (inclusion hs₂ v).toLp x * (inclusion hs₃ w).toLp x) volume ∧
      (∫ x, ‖(inclusion (by linarith : (0 : ℝ) ≤ s₁) u).toLp x *
        (inclusion hs₂ v).toLp x * (inclusion hs₃ w).toLp x‖) ≤ K * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨K, hKpos, hK⟩ := exists_ae_norm_inclusion_le hs₁
  refine ⟨K, hKpos, fun u v w ↦ ?_⟩
  have hdom : Integrable (fun x ↦ (K * ‖u‖) *
      (‖(inclusion hs₂ v).toLp x‖ * ‖(inclusion hs₃ w).toLp x‖)) volume :=
    (memLp_one_iff_integrable.mp ((Lp.memLp (inclusion hs₂ v).toLp).norm.mul
      (Lp.memLp (inclusion hs₃ w).toLp).norm)).const_mul (K * ‖u‖)
  have hle_ae : ∀ᵐ x ∂volume,
      ‖(inclusion (by linarith : (0 : ℝ) ≤ s₁) u).toLp x * (inclusion hs₂ v).toLp x *
        (inclusion hs₃ w).toLp x‖ ≤
      (K * ‖u‖) * (‖(inclusion hs₂ v).toLp x‖ * ‖(inclusion hs₃ w).toLp x‖) := by
    filter_upwards [hK u] with x hx
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hint := hdom.mono' (((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).mul
    (Lp.aestronglyMeasurable _)) hle_ae
  refine ⟨hint, ?_⟩
  have hcs : ∫ x, ‖(inclusion hs₂ v).toLp x‖ * ‖(inclusion hs₃ w).toLp x‖ ≤
      ‖(inclusion hs₂ v).toLp‖ * ‖(inclusion hs₃ w).toLp‖ := by
    have h := lintegral_mul_enorm_le_eLpNorm_two
      (Lp.aestronglyMeasurable (inclusion hs₂ v).toLp)
      (Lp.aestronglyMeasurable (inclusion hs₃ w).toLp)
    rw [← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)] at h
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((Lp.aestronglyMeasurable _).norm.mul (Lp.aestronglyMeasurable _).norm)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((lintegral_congr fun _ ↦ by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]).trans_le h)
  calc ∫ x, ‖(inclusion (by linarith : (0 : ℝ) ≤ s₁) u).toLp x * (inclusion hs₂ v).toLp x *
          (inclusion hs₃ w).toLp x‖
      ≤ (K * ‖u‖) * ∫ x, ‖(inclusion hs₂ v).toLp x‖ * ‖(inclusion hs₃ w).toLp x‖ := by
        rw [← integral_const_mul]; exact integral_mono_ae hint.norm hdom hle_ae
    _ ≤ (K * ‖u‖) * (‖(inclusion hs₂ v).toLp‖ * ‖(inclusion hs₃ w).toLp‖) := by gcongr
    _ ≤ (K * ‖u‖) * (‖v‖ * ‖w‖) := by
        rw [norm_toLp_eq, norm_toLp_eq]; gcongr
        · exact norm_inclusion_apply_le hs₂ v
        · exact norm_inclusion_apply_le hs₃ w
    _ = K * ‖u‖ * ‖v‖ * ‖w‖ := by ring

private theorem selbergTesfahunTrilinear_eq_integral_of_L1_bound {a b c C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : (1 / 2 : ℝ) < a + b + c) (hC : 0 ≤ C)
    (hbound : ∀ (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)),
      Integrable (fun x ↦ (inclusion ha u).toLp x * (inclusion hb v).toLp x *
        (inclusion hc w).toLp x) volume ∧
      (∫ x, ‖(inclusion ha u).toLp x * (inclusion hb v).toLp x * (inclusion hc w).toLp x‖) ≤
        C * ‖u‖ * ‖v‖ * ‖w‖)
    (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)) :
    selbergTesfahunTrilinear habc (by linarith) (by linarith) (by linarith) u v w =
      ∫ x, (inclusion ha u).toLp x * (inclusion hb v).toLp x * (inclusion hc w).toLp x := by
  let I3 : H^{a}(ℝ) →L[ℂ] H^{b}(ℝ) →L[ℂ] H^{c}(ℝ) →L[ℂ] ℂ :=
    mkTrilinearCLM
      (fun u' v' w' ↦ ∫ x, (inclusion ha u').toLp x * (inclusion hb v').toLp x *
        (inclusion hc w').toLp x) C hC
      (fun u₁ u₂ v' w' ↦ by
        rw [← integral_add (hbound u₁ v' w').1 (hbound u₂ v' w').1]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (inclusion ha u₁).toLp (inclusion ha u₂).toLp] with x hx
        rw [map_add, toLp_add, hx, Pi.add_apply]; ring)
      (fun μ u' v' w' ↦ by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul μ (inclusion ha u').toLp] with x hx
        rw [map_smul, toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring)
      (fun u' v₁ v₂ w' ↦ by
        rw [← integral_add (hbound u' v₁ w').1 (hbound u' v₂ w').1]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (inclusion hb v₁).toLp (inclusion hb v₂).toLp] with x hx
        rw [map_add, toLp_add, hx, Pi.add_apply]; ring)
      (fun μ u' v' w' ↦ by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul μ (inclusion hb v').toLp] with x hx
        rw [map_smul, toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring)
      (fun u' v' w₁ w₂ ↦ by
        rw [← integral_add (hbound u' v' w₁).1 (hbound u' v' w₂).1]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (inclusion hc w₁).toLp (inclusion hc w₂).toLp] with x hx
        rw [map_add, toLp_add, hx, Pi.add_apply]; ring)
      (fun μ u' v' w' ↦ by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul μ (inclusion hc w').toLp] with x hx
        rw [map_smul, toLp_smul, hx, Pi.smul_apply, smul_eq_mul]; ring)
      (fun u' v' w' ↦ (norm_integral_le_integral_norm _).trans (hbound u' v' w').2)
  have hI3 (u' : H^{a}(ℝ)) (v' : H^{b}(ℝ)) (w' : H^{c}(ℝ)) :
      I3 u' v' w' = ∫ x, (inclusion ha u').toLp x * (inclusion hb v').toLp x *
        (inclusion hc w').toLp x := by
    simp only [I3, mkTrilinearCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hEq : I3 = selbergTesfahunTrilinear habc (by linarith) (by linarith) (by linarith) :=
    eq_selbergTesfahunTrilinear_of_schwartz habc (by linarith) (by linarith) (by linarith)
      fun φ ψ χ ↦ by
        rw [hI3]
        have hsch {s : ℝ} (hs : 0 ≤ s) (η : 𝓢(ℝ, ℂ)) :
            ((inclusion hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 η)).toLp : ℝ → ℂ) =ᵐ[volume]
              η := by
          rw [inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
          exact SchwartzMap.coeFn_toLp η two_ne_zero volume
        refine integral_congr_ae ?_
        filter_upwards [hsch ha φ, hsch hb ψ, hsch hc χ] with x h1 h2 h3; rw [h1, h2, h3]
  exact (congrArg (fun S ↦ S u v w) hEq).symm

/-- **Literal `L¹` trilinear estimate for nonnegative exponents.**
For `0 ≤ a`, `0 ≤ b`, `0 ≤ c` with `1 / 2 < a + b + c`, there exists a constant `C > 0` such that
for all `u ∈ H^{a}(ℝ)`, `v ∈ H^{b}(ℝ)`, `w ∈ H^{c}(ℝ)`, their `L²` representatives
`u₀ = (inclusion ha u).toLp`, `v₀ = (inclusion hb v).toLp`, `w₀ = (inclusion hc w).toLp` satisfy:
1. `Integrable (fun x ↦ u₀ x * v₀ x * w₀ x) volume`,
2. `∫ x, ‖u₀ x * v₀ x * w₀ x‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖`, and
3. `selbergTesfahunTrilinear ... u v w = ∫ x, u₀ x * v₀ x * w₀ x`. -/
theorem exists_norm_mul_mul_L1_le {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : (1 / 2 : ℝ) < a + b + c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)),
      Integrable (fun x ↦ (inclusion ha u).toLp x * (inclusion hb v).toLp x *
        (inclusion hc w).toLp x) volume ∧
      (∫ x, ‖(inclusion ha u).toLp x * (inclusion hb v).toLp x * (inclusion hc w).toLp x‖) ≤
        C * ‖u‖ * ‖v‖ * ‖w‖ ∧
      selbergTesfahunTrilinear habc (by linarith) (by linarith) (by linarith) u v w =
        ∫ x, (inclusion ha u).toLp x * (inclusion hb v).toLp x * (inclusion hc w).toLp x := by
  suffices hL1 : ∃ C : ℝ, 0 < C ∧ ∀ (u : H^{a}(ℝ)) (v : H^{b}(ℝ)) (w : H^{c}(ℝ)),
      Integrable (fun x ↦ (inclusion ha u).toLp x * (inclusion hb v).toLp x *
        (inclusion hc w).toLp x) volume ∧
      (∫ x, ‖(inclusion ha u).toLp x * (inclusion hb v).toLp x * (inclusion hc w).toLp x‖) ≤
        C * ‖u‖ * ‖v‖ * ‖w‖ by
    obtain ⟨C, hCpos, hbound⟩ := hL1
    exact ⟨C, hCpos, fun u v w ↦ ⟨(hbound u v w).1, (hbound u v w).2,
      selbergTesfahunTrilinear_eq_integral_of_L1_bound ha hb hc habc hCpos.le hbound u v w⟩⟩
  by_cases ha' : (1 / 2 : ℝ) < a
  · exact exists_L1_bound_supercritical ha' hb hc
  · by_cases hb' : (1 / 2 : ℝ) < b
    · obtain ⟨K, hKpos, hK⟩ := exists_L1_bound_supercritical hb' ha hc
      refine ⟨K, hKpos, fun u v w ↦ ?_⟩
      have hcomm (x : ℝ) : (inclusion ha u).toLp x * (inclusion hb v).toLp x *
            (inclusion hc w).toLp x =
          (inclusion hb v).toLp x * (inclusion ha u).toLp x * (inclusion hc w).toLp x := by ring
      simp_rw [hcomm]; exact ⟨(hK v u w).1, (hK v u w).2.trans_eq (by ring)⟩
    · by_cases hc' : (1 / 2 : ℝ) < c
      · obtain ⟨K, hKpos, hK⟩ := exists_L1_bound_supercritical hc' ha hb
        refine ⟨K, hKpos, fun u v w ↦ ?_⟩
        have hcomm (x : ℝ) : (inclusion ha u).toLp x * (inclusion hb v).toLp x *
              (inclusion hc w).toLp x =
            (inclusion hc w).toLp x * (inclusion ha u).toLp x * (inclusion hb v).toLp x := by ring
        simp_rw [hcomm]; exact ⟨(hK w u v).1, (hK w u v).2.trans_eq (by ring)⟩
      · push Not at ha' hb' hc'
        set θ : ℝ := 1 / (2 * (a + b + c))
        have hθ_pos : 0 < θ := by positivity
        have hθ_lt1 : θ < 1 := by
          rw [div_lt_one (by linarith : (0 : ℝ) < 2 * (a + b + c))]; linarith
        set a' : ℝ := θ * a; set b' : ℝ := θ * b; set c' : ℝ := θ * c
        have hsum' : a' + b' + c' = 1 / 2 := by
          simp only [a', b', c', θ]; field_simp [(by linarith : a + b + c ≠ 0)]
        have ha'half : a' < 1 / 2 := by nlinarith
        have hb'half : b' < 1 / 2 := by nlinarith
        have hc'half : c' < 1 / 2 := by nlinarith
        have hstr (t : ℝ) (ht : 0 ≤ t) : θ * t = 0 ∨ θ * t < t :=
          (eq_or_lt_of_le ht).elim (fun h0 ↦ Or.inl (by rw [← h0, mul_zero]))
            (fun hp ↦ Or.inr (by nlinarith))
        obtain ⟨C₁, hC₁0, hC₁top, h1⟩ := exists_eLpNorm_inclusion_le ha
          (mul_nonneg hθ_pos.le ha) ha'half (hstr a ha)
        obtain ⟨C₂, hC₂0, hC₂top, h2⟩ := exists_eLpNorm_inclusion_le hb
          (mul_nonneg hθ_pos.le hb) hb'half (hstr b hb)
        obtain ⟨C₃, hC₃0, hC₃top, h3⟩ := exists_eLpNorm_inclusion_le hc
          (mul_nonneg hθ_pos.le hc) hc'half (hstr c hc)
        set p : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 - a')⁻¹)
        set q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 - b')⁻¹)
        set r : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 - c')⁻¹)
        set s12 : ℝ≥0∞ := ENNReal.ofReal ((1 - a' - b')⁻¹)
        have h1ab : 0 < 1 - a' - b' := by linarith
        have hht12 : ENNReal.HolderTriple p q s12 := ⟨by
          rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by linarith : 0 < 1 / 2 - a')),
            ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by linarith : 0 < 1 / 2 - b')),
            ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h1ab), inv_inv, inv_inv, inv_inv,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring⟩
        have hht123 : ENNReal.HolderTriple s12 r 1 := ⟨by
          rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h1ab),
            ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by linarith : 0 < 1 / 2 - c')),
            inv_inv, inv_inv, ← ENNReal.ofReal_add h1ab.le (by linarith), inv_one,
            show (1 - a' - b') + (1 / 2 - c') = 1 by linarith, ENNReal.ofReal_one]⟩
        set K : ℝ≥0∞ := C₁ * C₂ * C₃
        have hKtop : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₁top hC₂top) hC₃top
        refine ⟨K.toReal, ENNReal.toReal_pos (mul_ne_zero (mul_ne_zero hC₁0 hC₂0) hC₃0) hKtop,
          fun u v w ↦ ?_⟩
        set u₀ : ℝ → ℂ := ⇑((inclusion ha u).toLp)
        set v₀ : ℝ → ℂ := ⇑((inclusion hb v).toLp)
        set w₀ : ℝ → ℂ := ⇑((inclusion hc w).toLp)
        have h12 : eLpNorm (u₀ • v₀) s12 volume ≤ eLpNorm u₀ p volume * eLpNorm v₀ q volume :=
          eLpNorm_smul_le_mul_eLpNorm_of_pos (p := p) (q := q) (r := s12)
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr h1ab))
        have h123 : eLpNorm ((u₀ • v₀) • w₀) 1 volume ≤
            eLpNorm (u₀ • v₀) s12 volume * eLpNorm w₀ r volume :=
          eLpNorm_smul_le_mul_eLpNorm_of_pos (p := s12) (q := r) (r := 1) zero_lt_one
        have hprod_bound : eLpNorm (fun x ↦ u₀ x * v₀ x * w₀ x) 1 volume ≤
            K * ‖u‖ₑ * ‖v‖ₑ * ‖w‖ₑ := by
          calc eLpNorm ((u₀ • v₀) • w₀) 1 volume
              ≤ eLpNorm (u₀ • v₀) s12 volume * eLpNorm w₀ r volume := h123
            _ ≤ (eLpNorm u₀ p volume * eLpNorm v₀ q volume) * eLpNorm w₀ r volume :=
                mul_le_mul_left h12 _
            _ ≤ (C₁ * ‖u‖ₑ * (C₂ * ‖v‖ₑ)) * (C₃ * ‖w‖ₑ) :=
                mul_le_mul (mul_le_mul (h1 u) (h2 v) zero_le zero_le) (h3 w) zero_le zero_le
            _ = K * ‖u‖ₑ * ‖v‖ₑ * ‖w‖ₑ := by simp only [K]; ring
        have hmeas : AEStronglyMeasurable (fun x ↦ u₀ x * v₀ x * w₀ x) volume :=
          ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).mul
            (Lp.aestronglyMeasurable _)
        have hrhs_lt : K * ‖u‖ₑ * ‖v‖ₑ * ‖w‖ₑ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top hKtop.lt_top eNorm_lt_top) eNorm_lt_top) eNorm_lt_top
        refine ⟨memLp_one_iff_integrable.mp
          ((memLp_iff_eLpNorm_of_pos zero_lt_one).mpr (lt_of_le_of_lt hprod_bound hrhs_lt)), ?_⟩
        rw [integral_norm_eq_lintegral_eNorm hmeas, ← eLpNorm_one_eq_lintegral_eNorm hmeas]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hprod_bound.trans_eq ?_)
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKtop]

/-- **Compatibility of `selbergTesfahunMul` with pointwise multiplication in `H^s(ℝ)` for
`s > 1 / 2`.** When `1 / 2 < s`, the `L²` representative of `selbergTesfahunMul` of `u, v ∈ H^s`
agrees almost everywhere with the pointwise product of the `L²` representatives of `u` and `v`. -/
theorem selbergTesfahunMul_toLp_zero_ae_eq_mul {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    (u v : H^{s}(ℝ)) :
    (inclusion (by linarith : (0 : ℝ) ≤ s)
        (selbergTesfahunMul le_rfl le_rfl (by linarith) (by linarith) u v)).toLp =ᵐ[volume]
      fun x ↦ (inclusion (by linarith : (0 : ℝ) ≤ s) u).toLp x *
        (inclusion (by linarith : (0 : ℝ) ≤ s) v).toLp x := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hloc : LocallyIntegrable
      (fun x ↦ (inclusion hs0 u).toLp x * (inclusion hs0 v).toLp x) volume :=
    ((Lp.memLp (inclusion hs0 u).toLp).mul (Lp.memLp (inclusion hs0 v).toLp)).locallyIntegrable
      le_rfl
  refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun χ ↦ ?_
  have h0 : ((inclusion hs0
        (selbergTesfahunMul le_rfl le_rfl (by linarith) (by linarith) u v)).toLp : 𝓢'(ℝ, ℂ)) =
      (selbergTesfahunMul le_rfl le_rfl (by linarith) (by linarith) u v).toDistr := by
    rw [← toDistr_inclusion hs0]
    simp
  rw [h0, toDistr_apply_eq_besselPotentialPairing 2 _ χ]
  have hpair :
      (ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing s 2 2
          (selbergTesfahunMul le_rfl le_rfl (by linarith) (by linarith) u v)
          (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 χ) =
        selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < s + s + (-s)) (by linarith)
          (by linarith) (by linarith) u v (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 χ) := by
    rw [← besselPotentialPairing_selbergTesfahunMul le_rfl le_rfl (by linarith) (by linarith),
      ContinuousLinearMap.besselPotentialPairing_apply,
      ContinuousLinearMap.besselPotentialPairing_apply]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
  have htril :
      selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < s + s + (-s)) (by linarith)
          (by linarith) (by linarith) u v (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 χ) =
        selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < s + s + 0) (by linarith)
          (by linarith) (by linarith) u v (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ) := by
    let T₁ : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.compL ℂ H^{s}(ℝ) (H^{-s}(ℝ) →L[ℂ] ℂ) ℂ
        (ContinuousLinearMap.apply ℂ ℂ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 χ))).comp
        (selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < s + s + (-s)) (by linarith)
          (by linarith) (by linarith))
    let T₂ : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.compL ℂ H^{s}(ℝ) (H^{0}(ℝ) →L[ℂ] ℂ) ℂ
        (ContinuousLinearMap.apply ℂ ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ))).comp
        (selbergTesfahunTrilinear (by linarith : (1 / 2 : ℝ) < s + s + 0) (by linarith)
          (by linarith) (by linarith))
    have hT : T₁ = T₂ := continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦
      continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by
        simp only [T₁, T₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.apply_apply, selbergTesfahunTrilinear_schwartz]
    exact congrArg (fun S ↦ S u v) hT
  rw [hpair, htril]
  obtain ⟨_, _, hL1⟩ :=
    exists_norm_mul_mul_L1_le hs0 hs0 le_rfl (by linarith : (1 / 2 : ℝ) < s + s + 0)
  rw [(hL1 u v (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ)).2.2]
  have hχae :
      ((inclusion le_rfl (SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ)).toLp : ℝ → ℂ) =ᵐ[volume]
        χ := by
    rw [inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    exact SchwartzMap.coeFn_toLp χ two_ne_zero volume
  exact integral_congr_ae (hχae.mono fun _ hx ↦ by dsimp only; rw [hx, smul_eq_mul]; ring)

/-! ### 7. Negative-regularity counterexample to the literal `L¹` trilinear bound -/

/-- **Failure of the literal `L¹` trilinear bound at `(a, b, c) = (1, 1, -1)`.**
Even though `(a, b, c) = (1, 1, -1)` lies in the Selberg–Tesfahun regularity cone
(`1 + 1 - 1 = 1 > 1 / 2`, `1 + 1 ≥ 0`, `1 - 1 ≥ 0`), no constant `C` satisfies
`∫ x, ‖φ x * ψ x * χ x‖ ≤ C * ‖φ‖_{H^1} * ‖ψ‖_{H^1} * ‖χ‖_{H^{-1}}`
for all Schwartz functions `φ, ψ, χ ∈ 𝓢(ℝ, ℂ)`. -/
theorem not_exists_schwartz_L1_bound_one_one_neg_one :
    ¬ ∃ C : ℝ, ∀ φ ψ χ : 𝓢(ℝ, ℂ),
      (∫ x, ‖φ x * ψ x * χ x‖) ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 χ‖ := by
  rintro ⟨C, hC⟩
  have hpi_re : 0 < ((π : ℝ) : ℂ).re := by simp [Real.pi_pos]
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) hpi_re
  have hg_apply (x : ℝ) : g x = Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2) := by
    simp only [g, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  have hfg (ξ : ℝ) : 𝓕 g ξ = Complex.exp (-(π : ℂ) * (ξ : ℂ) ^ 2) := by
    have hinv := SchwartzMap.fourierInv_gaussian (V := ℝ) hpi_re (-ξ)
    rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, Module.finrank_self] at hinv
    rw [hinv, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow, one_mul]
    congr 1
    have hnsq : ((‖-ξ‖ : ℂ) ^ 2) = (ξ : ℂ) ^ 2 := by
      rw [norm_neg, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [hnsq]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  let χ (n : ℕ) : 𝓢(ℝ, ℂ) := g.cutoffExponential 1 (2 * π * (n : ℝ)) (1 : ℂ)
  have hχ_apply (n : ℕ) (x : ℝ) :
      χ n x = Complex.exp (((x * (2 * π * (n : ℝ)) : ℝ) : ℂ) * Complex.I) * g x := by
    have h1 := SchwartzMap.cutoffExponential_apply g one_ne_zero (2 * π * (n : ℝ)) (1 : ℂ) x
    simp only [χ, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial] at h1 ⊢
    rw [h1, one_mul, mul_comm (2 * π * (n : ℝ)) x]
  have hfχ (n : ℕ) (ξ : ℝ) :
      𝓕 (χ n) ξ = Complex.exp (-(π : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ) ^ 2) := by
    have h1 := SchwartzMap.fourier_cutoffExponential g one_ne_zero (2 * π * (n : ℝ)) (1 : ℂ) ξ
    simp only [χ, one_pow, abs_one, inv_one, one_smul, smul_eq_mul, mul_one] at h1 ⊢
    rw [h1, hfg]; congr 2
    rw [one_mul, show (2 * π)⁻¹ * (2 * π * (n : ℝ)) = (n : ℝ) by field_simp [Real.pi_ne_zero]]
  have hLHS (n : ℕ) : ∫ x, ‖g x * g x * χ n x‖ = √(1 / 3 : ℝ) := by
    have hnorm (x : ℝ) : ‖g x * g x * χ n x‖ = Real.exp (-(3 * π) * x ^ 2) := by
      rw [hχ_apply, norm_mul, norm_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, hg_apply, Complex.norm_exp]
      have hre : (-(π : ℂ) * (x : ℂ) ^ 2).re = -π * x ^ 2 := by simp [sq, Complex.mul_re]
      rw [hre, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [hnorm]; rw [integral_gaussian (3 * π)]; congr 1; field_simp [Real.pi_ne_zero]
  have hχ_norm_sq (n : ℕ) :
      ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χ n)‖ ^ 2 =
        ∫ ξ : ℝ, (1 + ξ ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * (ξ - (n : ℝ)) ^ 2) := by
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM]
    set f : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 (χ n) ξ
    have hf_mem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-1) (χ n) 2 two_ne_zero
    have hf_sq : (eLpNorm f 2 volume).toReal ^ 2 = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 := by
      rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf_mem,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_two,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      simp only [show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, Real.rpow_one]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [f]
    rw [hf_sq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [f, hfχ, norm_smul, Complex.norm_real, Complex.norm_exp, mul_pow]
    have hre : (-(π : ℂ) * ((ξ - (n : ℝ) : ℝ) : ℂ) ^ 2).re = -π * (ξ - (n : ℝ)) ^ 2 := by
      simp [sq, Complex.mul_re]
    rw [hre, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.norm_eq_abs, sq_abs, ← Real.exp_natCast_mul]
    congr 1; · congr 1; norm_num
    · congr 1; ring
  have hχ_sq_tendsto :
      Tendsto (fun n : ℕ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χ n)‖ ^ 2)
        atTop (𝓝 0) := by
    simp_rw [hχ_norm_sq]
    have hshift (n : ℕ) :
        (∫ ξ : ℝ, (1 + ξ ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * (ξ - (n : ℝ)) ^ 2)) =
          ∫ η : ℝ, (1 + (η + (n : ℝ)) ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * η ^ 2) := by
      have h := (integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-1 : ℝ) * Real.exp (-(2 * π) * (ξ - (n : ℝ)) ^ 2))
        (n : ℝ)).symm
      simpa only [add_sub_cancel_right] using h
    simp_rw [hshift]; rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun η : ℝ ↦ Real.exp (-(2 * π) * η ^ 2))
      (fun n ↦ (((continuous_const.add ((continuous_id.add continuous_const).pow 2)).rpow_const
        fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
        (by fun_prop)).aestronglyMeasurable)
      (integrable_exp_neg_mul_sq (by positivity))
      (fun n ↦ .of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (η + (n : ℝ))])
            (by norm_num)))
      (.of_forall fun η ↦ by
        have hsq : Tendsto (fun n : ℕ ↦ 1 + (η + (n : ℝ)) ^ 2) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop η tendsto_natCast_atTop_atTop))
        have hinv : Tendsto (fun n : ℕ ↦ (1 + (η + (n : ℝ)) ^ 2) ^ (-1 : ℝ)) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp hsq :
            Tendsto (fun n : ℕ ↦ (1 + (η + (n : ℝ)) ^ 2)⁻¹) atTop (𝓝 0)).congr
            fun _ ↦ (Real.rpow_neg_one _).symm
        have hmul := hinv.mul_const (Real.exp (-(2 * π) * η ^ 2))
        rwa [zero_mul] at hmul)
  have hχ_tendsto :
      Tendsto (fun n : ℕ ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χ n)‖) atTop (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto 0).comp hχ_sq_tendsto).congr
      (fun n ↦ Real.sqrt_sq (norm_nonneg _)) |>.trans (by rw [Real.sqrt_zero])
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ C * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 g‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 g‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (-1) 2 (χ n)‖) atTop (𝓝 0) := by
    simpa [mul_zero] using hχ_tendsto.const_mul
      (C * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 g‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 g‖)
  have hle0 : √(1 / 3 : ℝ) ≤ 0 :=
    ge_of_tendsto hrhs_tendsto (.of_forall fun n ↦ by have h := hC g g (χ n); rwa [hLHS n] at h)
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]

/-- Non-vacuity witness on the nontrivial Hilbert space `H^{1}(ℝ)`: the Selberg–Tesfahun trilinear
form takes a strictly positive real value on the standard Gaussian `(g, g, g)`. -/
theorem exists_selbergTesfahunTrilinear_ne_zero :
    ∃ u : H^{1}(ℝ),
      selbergTesfahunTrilinear (a := 1) (b := 1) (c := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) u u u ≠ 0 := by
  have hpi : 0 < ((π : ℝ) : ℂ).re := by simp [Real.pi_pos]
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) hpi
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM 1 2 g, ?_⟩
  rw [selbergTesfahunTrilinear_schwartz]
  have hrew (x : ℝ) : g x * g x * g x = ((Real.exp (-(3 * π) * x ^ 2) : ℝ) : ℂ) := by
    simp only [g, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
      ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp_rw [hrew]; rw [integral_complex_ofReal, integral_gaussian (3 * π)]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

end BesselPotentialSpace
