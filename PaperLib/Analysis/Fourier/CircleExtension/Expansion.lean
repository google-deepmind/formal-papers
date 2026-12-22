module

public import PaperLib.Analysis.Fourier.CircleExtension.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Trigonometric Polynomials and the Sextic Bessel Expansion on the Unit Circle

For finite trigonometric polynomials on `AddCircle (2 * Real.pi)` equipped with arc-length Lebesgue
measure `volume`, this module establishes exact $L^2(\mathbb{S}^1)$ Plancherel identities and radial
Bessel sextic expansions of the circle Fourier extension in $L^6(\mathbb{R}^2)$ under standard Lean
axioms:

1. **Finite circle trigonometric polynomials**: `circleTrigPoly`, continuity, integrability,
   $L^2$ membership, exact Fourier coefficients `fourierCoeff_circleTrigPoly`, the $L^2$ Plancherel
   identity `integral_norm_sq_circleTrigPoly`, and its cubed form fibered over the threefold sumset
   `S + S + S` (`integral_norm_sq_circleTrigPoly_cube`).
2. **Polar Bessel mode expansion and $L^6(\mathbb{R}^2)$ sextic formulas**: polar evaluation
   `circleFourierExt_circleTrigPoly_polar`, global $L^6(\mathbb{R}^2)$ integrability
   `integrable_norm_pow_six_circleFourierExt_circleTrigPoly`, the squared-sum Bessel identity
   `integral_norm_pow_six_circleFourierExt_circleTrigPoly`, and the expanded real sixfold-sum
   formula `integral_norm_pow_six_circleFourierExt_circleTrigPoly_eq_re_sum`.

## Main declarations

* `MeasureTheory.circleTrigPoly`, `MeasureTheory.circleTrigPoly_def`,
  `MeasureTheory.circleTrigPoly_apply`, `MeasureTheory.fourierCoeff_circleTrigPoly`,
  `MeasureTheory.integral_norm_sq_circleTrigPoly`,
  `MeasureTheory.integral_norm_sq_circleTrigPoly_cube`.
* `MeasureTheory.circleFourierExt_circleTrigPoly_polar`,
  `MeasureTheory.integrable_norm_pow_six_circleFourierExt_circleTrigPoly`,
  `MeasureTheory.integral_norm_pow_six_circleFourierExt_circleTrigPoly`,
  `MeasureTheory.integral_norm_pow_six_circleFourierExt_circleTrigPoly_eq_re_sum`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace ComplexConjugate Pointwise

namespace MeasureTheory

local instance instFactTwoPiPosCircleExtExpansion : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma two_pi_ne_zero_complex : (2 * (π : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma norm_exp_I_int_mul_real (n : ℤ) (φ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * (φ : ℂ) = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma fourier_two_pi_coe (n : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := 2 * π) n (θ : AddCircle (2 * π)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; field_simp [two_pi_ne_zero_complex]

private lemma integral_volume_eq_two_pi_mul_haar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (2 * π) → E) :
    (∫ w : AddCircle (2 * π), f w) =
      (2 * π : ℝ) • ∫ w : AddCircle (2 * π), f w ∂AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]

private lemma abs_pow_six_eq (a : ℝ) : |a| ^ 6 = a ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]

private lemma integrableOn_polar_radial {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
  change Integrable (fun p : ℝ × ℝ ↦ g p.1 * (1 : ℝ)) _
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π)) by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]]
  exact hg.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))

/-! ### Section 1: Finite trigonometric polynomials and cubed Plancherel identity -/

/-- Finite trigonometric polynomial on `AddCircle (2 * π)` with frequency support in `S` and
Fourier coefficients `c`. -/
def circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) (w : AddCircle (2 * π)) : ℂ :=
  ∑ k ∈ S, c k * AddCircle.fourier (T := 2 * π) k w

/-- Unapplied unfolding identity for `circleTrigPoly`. -/
theorem circleTrigPoly_def (S : Finset ℤ) (c : ℤ → ℂ) :
    circleTrigPoly S c = fun w ↦ ∑ k ∈ S, c k * AddCircle.fourier (T := 2 * π) k w := by rfl

@[simp, grind =] theorem circleTrigPoly_apply (S : Finset ℤ) (c : ℤ → ℂ) (w : AddCircle (2 * π)) :
    circleTrigPoly S c w = ∑ k ∈ S, c k * AddCircle.fourier (T := 2 * π) k w := by rfl

/-- Continuity of `circleTrigPoly S c`. -/
@[fun_prop] theorem continuous_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (circleTrigPoly S c) := by
  rw [circleTrigPoly_def]
  exact continuous_finsetSum S fun k _ ↦ continuous_const.mul (map_continuous (AddCircle.fourier k))

/-- Integrability of `circleTrigPoly S c` on `AddCircle (2 * π)`. -/
theorem integrable_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (circleTrigPoly S c) volume :=
  (continuous_circleTrigPoly S c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `L²` membership of `circleTrigPoly S c` on `AddCircle (2 * π)`. -/
theorem memLp_two_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    MemLp (circleTrigPoly S c) 2 volume :=
  Continuous.memLp_of_hasCompactSupport (continuous_circleTrigPoly S c)
    (HasCompactSupport.of_compactSpace _)

/-- Exact Fourier coefficients of `circleTrigPoly S c`. -/
theorem fourierCoeff_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (circleTrigPoly S c) k = if k ∈ S then c k else 0 := by
  classical
  rw [show circleTrigPoly S c = ∑ m ∈ S, fun w ↦ c m * AddCircle.fourier (T := 2 * π) m w by
    ext w; simp]
  have hint : ∀ m ∈ S, Integrable (fun w : AddCircle (2 * π) ↦ c m * AddCircle.fourier (T :=
      2 * π) m w)
      AddCircle.haarAddCircle := fun m _ ↦
    (continuous_const.mul (map_continuous (AddCircle.fourier m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [congrFun (AddCircle.fourierCoeff_sum S (fun m w ↦ c m * AddCircle.fourier (T :=
      2 * π) m w) hint) k,
    Finset.sum_apply, Finset.sum_congr rfl fun m _ ↦ (by
      rw [AddCircle.fourierCoeff_const_mul,
        congrFun (AddCircle.fourierCoeff_fourier (T := 2 * π) m) k, Pi.single_apply]
      by_cases hmk : k = m
      · subst hmk; simp
      · simp [hmk, Ne.symm hmk] :
        AddCircle.fourierCoeff
            (fun w : AddCircle (2 * π) ↦ c m * AddCircle.fourier (T := 2 * π) m w) k =
          if m = k then c m else 0)]
  simp [Finset.sum_ite_eq']

/-- Exact $L^2(\mathbb{S}^1)$ Plancherel identity for `circleTrigPoly S c`:
`∫ w, ‖circleTrigPoly S c w‖ ^ 2 = 2 * π * ∑ k ∈ S, ‖c k‖ ^ 2`. -/
theorem integral_norm_sq_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ w : AddCircle (2 * π), ‖circleTrigPoly S c w‖ ^ 2 = 2 * π * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  classical
  have hL2 : MemLp (circleTrigPoly S c) 2 AddCircle.haarAddCircle :=
    (memLp_two_circleTrigPoly S c).haarAddCircle
  have hcoeff : ∀ k : ℤ, ‖AddCircle.fourierCoeff (hL2.toLp : AddCircle (2 * π) → ℂ) k‖ ^ 2 =
      if k ∈ S then ‖c k‖ ^ 2 else 0 := fun k ↦ by
    rw [AddCircle.fourierCoeff_congr_ae hL2.coeFn_toLp, fourierCoeff_circleTrigPoly]; split_ifs
        <;> simp
  have hsum_fin : HasSum (fun k : ℤ ↦ ‖AddCircle.fourierCoeff (hL2.toLp : AddCircle (2 * π) →
      ℂ) k‖ ^ 2)
      (∑ k ∈ S, ‖c k‖ ^ 2) := by
    have h0 : ∀ k ∉ S, ‖AddCircle.fourierCoeff (hL2.toLp : AddCircle (2 * π) → ℂ) k‖ ^ 2 = 0 :=
      fun k hk ↦ by rw [hcoeff k, ite_eq_right hk]
    have hS : (∑ k ∈ S, ‖AddCircle.fourierCoeff (hL2.toLp : AddCircle (2 * π) → ℂ) k‖ ^ 2) =
        ∑ k ∈ S, ‖c k‖ ^ 2 := Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k, ite_eq_left hk]
    simpa only [hS] using hasSum_sum_of_ne_finset_zero h0
  rw [integral_volume_eq_two_pi_mul_haar, smul_eq_mul,
    (integral_congr_ae (by filter_upwards [hL2.coeFn_toLp] with w hw; rw [hw])).symm.trans
      ((AddCircle.hasSum_sq_fourierCoeff hL2.toLp).unique hsum_fin)]

private lemma sum_cube_eq_sum_triple {R : Type*} [CommRing R] (S : Finset ℤ) (g : ℤ → R) :
    (∑ k ∈ S, g k) ^ 3 = ∑ t ∈ S ×ˢ S ×ˢ S, g t.1 * g t.2.1 * g t.2.2 := by
  rw [pow_three, Finset.sum_product]; simp_rw [Finset.sum_product]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma triple_sum_mem_add3 (S : Finset ℤ) {t : ℤ × ℤ × ℤ} (ht : t ∈ S ×ˢ S ×ˢ S) :
    t.1 + t.2.1 + t.2.2 ∈ S + S + S := by
  rcases Finset.mem_product.mp ht with ⟨h1, h23⟩
  rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
  exact Finset.add_mem_add (Finset.add_mem_add h1 h2) h3

/-- Cubed $L^2(\mathbb{S}^1)$ Plancherel identity grouped by the triple sum `D ∈ S + S + S`. -/
theorem integral_norm_sq_circleTrigPoly_cube (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ w : AddCircle (2 * π), ‖circleTrigPoly S c w‖ ^ 2) ^ 3 = (2 * π) ^ 3 *
      ∑ D ∈ S + S + S, ∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
        ‖c t.1‖ ^ 2 * ‖c t.2.1‖ ^ 2 * ‖c t.2.2‖ ^ 2 := by
  classical
  rw [integral_norm_sq_circleTrigPoly, mul_pow, sum_cube_eq_sum_triple]
  exact congrArg _ (Finset.sum_fiberwise_of_maps_to (fun _ ht ↦ triple_sum_mem_add3 S ht) _).symm

/-! ### Section 2: Polar Bessel expansion and $L^6(\mathbb{R}^2)$ sextic formulas -/

/-- Exact polar evaluation of `circleFourierExt (circleTrigPoly S c)` as a sum of Bessel modes. -/
theorem circleFourierExt_circleTrigPoly_polar (S : Finset ℤ) (c : ℤ → ℂ) (r φ : ℝ) :
    circleFourierExt (circleTrigPoly S c) (polarVec2D r φ) = 2 * (π : ℂ) *
      ∑ k ∈ S, c k * (-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) *
        (Real.besselJ (k : ℝ) r : ℂ) := by
  rw [show circleTrigPoly S c =
      fun w ↦ ∑ k ∈ S, (c k • (AddCircle.fourier (T := 2 * π) k : AddCircle (2 * π) → ℂ)) w by
    ext w; simp,
    circleFourierExt_sum S (fun k ↦ c k • (AddCircle.fourier (T :=
        2 * π) k : AddCircle (2 * π) → ℂ))
      (fun k _ ↦ Continuous.integrable_of_hasCompactSupport
        (continuous_const.smul (map_continuous (AddCircle.fourier k))) (.of_compactSpace _))
      (polarVec2D r φ), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [circleFourierExt_smul, circleFourierExt_fourier]; ring

private lemma cube_sum_grouped_by_sumset (S : Finset ℤ) (a : ℤ → ℂ) (φ : ℝ) :
    (∑ k ∈ S, a k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) ^ 3 =
      ∑ D ∈ S + S + S, (∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
          a t.1 * a t.2.1 * a t.2.2) * Complex.exp (Complex.I * (D : ℂ) * (φ : ℂ)) := by
  classical
  rw [sum_cube_eq_sum_triple, Finset.sum_congr rfl fun t _ ↦ (by
    have hexp : Complex.exp (Complex.I * (t.1 : ℂ) * (φ : ℂ)) *
        Complex.exp (Complex.I * (t.2.1 : ℂ) * (φ : ℂ)) *
        Complex.exp (Complex.I * (t.2.2 : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((t.1 + t.2.1 + t.2.2 : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring :
      (a t.1 * Complex.exp (Complex.I * (t.1 : ℂ) * (φ : ℂ))) *
        (a t.2.1 * Complex.exp (Complex.I * (t.2.1 : ℂ) * (φ : ℂ))) *
        (a t.2.2 * Complex.exp (Complex.I * (t.2.2 : ℂ) * (φ : ℂ))) =
      (a t.1 * a t.2.1 * a t.2.2) *
        Complex.exp (Complex.I * ((t.1 + t.2.1 + t.2.2 : ℤ) : ℂ) * (φ : ℂ))),
    ← Finset.sum_fiberwise_of_maps_to (fun _ ht ↦ triple_sum_mem_add3 S ht)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]

private lemma intervalIntegral_norm_sq_exp_sum (T : Finset ℤ) (b : ℤ → ℂ) :
    (∫ φ in (0 : ℝ)..(2 * π),
        ‖∑ D ∈ T, b D * Complex.exp (Complex.I * (D : ℂ) * (φ : ℂ))‖ ^ 2) =
      2 * π * ∑ D ∈ T, ‖b D‖ ^ 2 := by
  have hpre := AddCircle.intervalIntegral_preimage (2 * π) 0
    (fun w : AddCircle (2 * π) ↦ ‖circleTrigPoly T b w‖ ^ 2)
  rw [zero_add] at hpre; rw [← integral_norm_sq_circleTrigPoly T b, ← hpre]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  congr 2; rw [circleTrigPoly_apply]
  exact Finset.sum_congr rfl fun D _ ↦ by rw [fourier_two_pi_coe]

private lemma norm_sum_triple_bessel_sq_eq (S : Finset ℤ) (c : ℤ → ℂ) (D : ℤ) (r : ℝ) :
    ‖∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
        (c t.1 * (-Complex.I) ^ t.1 * (Real.besselJ (t.1 : ℝ) r : ℂ)) *
          (c t.2.1 * (-Complex.I) ^ t.2.1 * (Real.besselJ (t.2.1 : ℝ) r : ℂ)) *
          (c t.2.2 * (-Complex.I) ^ t.2.2 * (Real.besselJ (t.2.2 : ℝ) r : ℂ))‖ ^ 2 =
      ‖∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
        c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
          Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ)‖ ^ 2 := by
  have hfactor :
      (∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
        (c t.1 * (-Complex.I) ^ t.1 * (Real.besselJ (t.1 : ℝ) r : ℂ)) *
          (c t.2.1 * (-Complex.I) ^ t.2.1 * (Real.besselJ (t.2.1 : ℝ) r : ℂ)) *
          (c t.2.2 * (-Complex.I) ^ t.2.2 * (Real.besselJ (t.2.2 : ℝ) r : ℂ))) =
      (-Complex.I : ℂ) ^ D * ∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
        c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
          Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hI : (-Complex.I : ℂ) ^ t.1 * (-Complex.I : ℂ) ^ t.2.1 * (-Complex.I : ℂ) ^ t.2.2 =
        (-Complex.I : ℂ) ^ D := by
      have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      rw [← zpow_add₀ hne, ← zpow_add₀ hne, (Finset.mem_filter.mp ht).2]
    push_cast; rw [← hI]; ring
  rw [hfactor, norm_mul, norm_zpow, norm_neg, Complex.norm_I, one_zpow, one_mul]

private lemma norm_sq_triple_bessel_mul_eq_sum (S : Finset ℤ) (c : ℤ → ℂ) (D : ℤ) (r : ℝ) :
    let F := (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D)
    ‖∑ t ∈ F, c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r *
        Real.besselJ (t.2.1 : ℝ) r * Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ)‖ ^ 2 * r =
    ∑ t ∈ F, ∑ u ∈ F, (c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) *
        conj (c u.2.2)).re * (Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
        Real.besselJ (t.2.2 : ℝ) r * Real.besselJ (u.1 : ℝ) r * Real.besselJ (u.2.1 : ℝ) r *
        Real.besselJ (u.2.2 : ℝ) r * r) := by
  intro F
  rw [show ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re from fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq],
    map_sum, Finset.sum_mul_sum, Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Complex.re_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal]
  rw [show c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
        Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ) * (conj (c u.1) * conj (c u.2.1) * conj (c u.2.2) *
        ((Real.besselJ (u.1 : ℝ) r * Real.besselJ (u.2.1 : ℝ) r *
          Real.besselJ (u.2.2 : ℝ) r : ℝ) : ℂ)) =
      (c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) * conj (c u.2.2)) *
        ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r * Real.besselJ (t.2.2 : ℝ) r *
          Real.besselJ (u.1 : ℝ) r * Real.besselJ (u.2.1 : ℝ) r *
          Real.besselJ (u.2.2 : ℝ) r : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]; ring

private lemma integrableOn_norm_sq_triple_bessel_mul (S : Finset ℤ) (c : ℤ → ℂ) (D : ℤ) :
    IntegrableOn (fun r : ℝ ↦ ‖∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
          c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
            Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ)‖ ^ 2 * r) (Ioi (0 : ℝ)) volume := by
  let F := (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D)
  rw [show (fun r : ℝ ↦ ‖∑ t ∈ F, c t.1 * c t.2.1 * c t.2.2 *
        ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
          Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ)‖ ^ 2 * r) = _ from
    funext fun r ↦ norm_sq_triple_bessel_mul_eq_sum S c D r]
  exact integrable_finsetSum F fun t _ ↦ integrable_finsetSum F fun u _ ↦
    (integrableOn_besselJ_sextic_mul t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2).const_mul _

private lemma sum_pow_six_le_card_pow_six_mul {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ k ∈ S, 0 ≤ f k) : (∑ k ∈ S, f k) ^ 6 ≤ (S.card : ℝ) ^ 6 * ∑ k ∈ S, f k ^ 6 := by
  by_cases hS : S.Nonempty
  · obtain ⟨m, hm, hmax⟩ := S.exists_max_image f hS
    have h1 : (∑ k ∈ S, f k) ^ 6 ≤ (S.card : ℝ) ^ 6 * f m ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg hf)
        ((Finset.sum_le_sum fun k hk ↦ hmax k hk).trans (by simp)) 6
    have hsingle : f m ^ 6 ≤ ∑ k ∈ S, f k ^ 6 :=
      Finset.single_le_sum (f := fun k ↦ f k ^ 6) (fun k hk ↦ pow_nonneg (hf k hk) 6) hm
    exact h1.trans (by gcongr)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Integrability of `x ↦ ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6` on `ℝ²`. -/
theorem integrable_norm_pow_six_circleFourierExt_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      p.1 • ‖circleFourierExt (circleTrigPoly S c) (polarVec2D p.1 p.2)‖ ^ 6) :=
    continuous_fst.smul ((((continuous_circleFourierExt (integrable_circleTrigPoly S c)).comp
      continuous_polarVec2D).norm).pow 6)
  let M : ℝ := (2 * π) ^ 6 * (S.card : ℝ) ^ 6
  have hdom_radial : IntegrableOn
      (fun r : ℝ ↦ M * ∑ k ∈ S, ‖c k‖ ^ 6 * (Real.besselJ (k : ℝ) r ^ 6 * r))
      (Ioi (0 : ℝ)) volume :=
    Integrable.const_mul (integrable_finsetSum S fun k _ ↦
      ((integrableOn_besselJ_sextic_mul k k k k k k).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioi).const_mul _) M
  refine Integrable.mono' (integrableOn_polar_radial hdom_radial) hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  rw [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (mul_nonneg hr.le (by positivity)), mul_one,
    circleFourierExt_circleTrigPoly_polar, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow]
  have hsum_le :
      ‖∑ k ∈ S, c k * (-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (p.2 : ℂ)) *
          (Real.besselJ (k : ℝ) p.1 : ℂ)‖ ≤ ∑ k ∈ S, ‖c k‖ * |Real.besselJ (k : ℝ) p.1| :=
    (norm_sum_le S _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [norm_mul, norm_zpow, norm_neg, Complex.norm_I, one_zpow, norm_exp_I_int_mul_real,
        Complex.norm_real, Real.norm_eq_abs, mul_one])
  have hnorm6 :
      ‖∑ k ∈ S, c k * (-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (p.2 : ℂ)) *
          (Real.besselJ (k : ℝ) p.1 : ℂ)‖ ^ 6 ≤
        (S.card : ℝ) ^ 6 * ∑ k ∈ S, ‖c k‖ ^ 6 * Real.besselJ (k : ℝ) p.1 ^ 6 :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum_le 6).trans <|
      (sum_pow_six_le_card_pow_six_mul S _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _))
        |>.trans_eq (congrArg _ <| Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, abs_pow_six_eq])
  calc p.1 * ((2 * π) ^ 6 * ‖∑ k ∈ S, c k * (-Complex.I) ^ k *
          Complex.exp (Complex.I * (k : ℂ) * (p.2 : ℂ)) * (Real.besselJ (k : ℝ) p.1 : ℂ)‖ ^ 6)
      ≤ p.1 * ((2 * π) ^ 6 *
        ((S.card : ℝ) ^ 6 * ∑ k ∈ S, ‖c k‖ ^ 6 * Real.besselJ (k : ℝ) p.1 ^ 6)) := by gcongr
    _ = M * ∑ k ∈ S, ‖c k‖ ^ 6 * (Real.besselJ (k : ℝ) p.1 ^ 6 * p.1) := by
        dsimp only [M]
        rw [show p.1 * ((2 * π) ^ 6 *
              ((S.card : ℝ) ^ 6 * ∑ k ∈ S, ‖c k‖ ^ 6 * Real.besselJ (k : ℝ) p.1 ^ 6)) =
            ((2 * π) ^ 6 * (S.card : ℝ) ^ 6) *
              ((∑ k ∈ S, ‖c k‖ ^ 6 * Real.besselJ (k : ℝ) p.1 ^ 6) * p.1) by ring,
          Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Exact $L^6(\mathbb{R}^2)$ Bessel sextic expansion** (squared-sum form) for any finite
trigonometric polynomial `circleTrigPoly S c` on `AddCircle (2 * π)`. -/
theorem integral_norm_pow_six_circleFourierExt_circleTrigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6 = (2 * π) ^ 7 *
      ∑ D ∈ S + S + S, ∫ r in Ioi (0 : ℝ),
        ‖∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
          c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
            Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ)‖ ^ 2 * r := by
  classical
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi
    (integrable_norm_pow_six_circleFourierExt_circleTrigPoly S c)]
  have hang : ∀ r : ℝ, r • ∫ φ in (0 : ℝ)..(2 * π),
        ‖circleFourierExt (circleTrigPoly S c) (polarVec2D r φ)‖ ^ 6 =
      (2 * π) ^ 7 * ∑ D ∈ S + S + S,
        ‖∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
          c t.1 * c t.2.1 * c t.2.2 * ((Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
            Real.besselJ (t.2.2 : ℝ) r : ℝ) : ℂ)‖ ^ 2 * r := fun r ↦ by
    let a : ℤ → ℂ := fun k ↦ c k * (-Complex.I) ^ k * (Real.besselJ (k : ℝ) r : ℂ)
    have hinner : ∀ φ : ℝ, ‖circleFourierExt (circleTrigPoly S c) (polarVec2D r φ)‖ ^ 6 =
        (2 * π) ^ 6 * ‖∑ D ∈ S + S + S,
          (∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
            a t.1 * a t.2.1 * a t.2.2) * Complex.exp (Complex.I * (D : ℂ) * (φ : ℂ))‖ ^ 2 :=
      fun φ ↦ by
        rw [circleFourierExt_circleTrigPoly_polar, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow]
        congr 1
        rw [Finset.sum_congr rfl fun k _ ↦ (by dsimp only [a]; ring :
              c k * (-Complex.I) ^ k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) *
                (Real.besselJ (k : ℝ) r : ℂ) = a k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))),
          show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, ← norm_pow, cube_sum_grouped_by_sumset]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_norm_sq_exp_sum, smul_eq_mul,
      Finset.sum_congr rfl fun D _ ↦ norm_sum_triple_bessel_sq_eq S c D r, ← Finset.sum_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ hang r, integral_const_mul,
    integral_finsetSum (S + S + S) fun D _ ↦ integrableOn_norm_sq_triple_bessel_mul S c D]

/-- **Expanded sixfold-sum $L^6(\mathbb{R}^2)$ Bessel sextic formula** for any finite trigonometric
polynomial `circleTrigPoly S c`, fibered over common triple sums `D ∈ S + S + S`. -/
theorem integral_norm_pow_six_circleFourierExt_circleTrigPoly_eq_re_sum
    (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6 = (2 * π) ^ 7 *
      ∑ D ∈ S + S + S, ∑ t ∈ (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D),
        ∑ u ∈ (S ×ˢ S ×ˢ S).filter (fun u ↦ u.1 + u.2.1 + u.2.2 = D),
          (c t.1 * c t.2.1 * c t.2.2 * conj (c u.1) * conj (c u.2.1) * conj (c u.2.2)).re *
            ∫ r in Ioi (0 : ℝ), Real.besselJ (t.1 : ℝ) r * Real.besselJ (t.2.1 : ℝ) r *
              Real.besselJ (t.2.2 : ℝ) r * Real.besselJ (u.1 : ℝ) r * Real.besselJ (u.2.1 : ℝ) r *
              Real.besselJ (u.2.2 : ℝ) r * r := by
  classical
  rw [integral_norm_pow_six_circleFourierExt_circleTrigPoly]
  refine congrArg _ (Finset.sum_congr rfl fun D _ ↦ ?_)
  let F := (S ×ˢ S ×ˢ S).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = D)
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ norm_sq_triple_bessel_mul_eq_sum S c D r,
    integral_finsetSum F fun t _ ↦ integrable_finsetSum F fun u _ ↦
      (integrableOn_besselJ_sextic_mul t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2).const_mul _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum F fun u _ ↦
    (integrableOn_besselJ_sextic_mul t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2).const_mul _]
  exact Finset.sum_congr rfl fun u _ ↦ integral_const_mul _ _

end MeasureTheory
