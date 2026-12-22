module

public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.MeasureTheory.Integral.SphereSlice

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion

/-!
# One-Dimensional Spherical Integrals, Radial Bessel Lifts, and Pointwise Hankel Inversion

This module completes the Euclidean radial harmonic analysis infrastructure from
`PaperLib.Analysis.Fourier.RadialBessel` to include dimension `n = 1`, introduces the
unweighted Hankel transform and smooth radial Bessel lift, proves Schwartz-class decay and
uniform-in-family Hankel bounds, and establishes pointwise Hankel inversion for all dimensions
`n ≥ 1`:

1. **Zero-sphere (`S^0 ⊂ ℝ¹`) surface measure and unified `n ≥ 1` radial Fourier formulas**:
   Identifies the unit zero-sphere points `finOneSpherePos = e₀` and `finOneSphereNeg = -e₀`,
   proves `(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere = dirac e₀ + dirac (-e₀)`,
   evaluates the `S^0` exponential integrals in Bessel form, and unifies `fourierPhys_radial_all`,
   `fourierPhys_pos_radial_all`, `fourier_radial_all`, and `fourierInv_radial_all` for all
   `1 ≤ n`.
2. **Unweighted Hankel transform and radial Bessel lift**:
   Defines `unweightedHankel ν g ξ = ∫ y in Ioi 0, J_ν(y ξ) g(y) y dy` and
   `radialBesselLift n ν h x = ‖x‖ ^ (-ν) • h ‖x‖` (`0` at `x = 0`), proving algebraic properties
   and `C^∞` smoothness and compact support when `h ∈ C_c^∞((0, ∞))`.
3. **Fourier–Hankel bridge, uniform decay, and pointwise Hankel inversion (`1 ≤ n`)**:
   For `ν = (n - 2) / 2`, proves `𝓕 (radialBesselLift n ν h) η = 2π ‖η‖^(-ν) H_ν h (2π ‖η‖)`,
   angular-frequency physics bridge, rapid decay `(1 + λ)^N λ^(-ν) ‖H_ν h λ‖ ≤ C`, an explicit
   uniform-in-family bound on `{h : tsupport h ⊆ Ioc 0 R}` with `‖D^m (Λ h)‖ ≤ B`, `L¹(0, ∞)`
   integrability of the inversion integrand, and pointwise Hankel inversion
   `∫_{λ > 0} H_ν h(λ) J_ν(λ y) λ dλ = h(y)` for all `y > 0`.
4. **Base specializations and sharpness witnesses**:
   Specializes `unweightedHankel` at `ν = -1 / 2` (`n = 1`, cosine transform) and `ν = 1 / 2`
   (`n = 3`, sine transform), constructs a concrete smooth bump witness on `(0, ∞)` with
   nonvanishing transform and inversion at `y = 2`, and gives a sharpness witness showing that
   without `tsupport h ⊆ Ioi 0` (`n = 3`, `ν = 1 / 2`, `h 0 = 1`), `radialBesselLift` is
   unbounded near `0` and discontinuous at `0`.

## Main declarations

* `MeasureTheory.finOneSpherePos`, `MeasureTheory.finOneSphereNeg`,
  `MeasureTheory.finOneSpherePos_apply`, `MeasureTheory.finOneSphereNeg_apply`,
  `MeasureTheory.toSphere_fin_one_eq_dirac_add_dirac`.
* `MeasureTheory.integral_toSphere_cexp_neg_inner_fin_one`,
  `MeasureTheory.integral_toSphere_cexp_pos_inner_fin_one`,
  `MeasureTheory.integral_toSphere_cexp_neg_inner_all`,
  `MeasureTheory.integral_toSphere_cexp_pos_inner_all`.
* `MeasureTheory.fourierPhys_radial_fin_one`, `MeasureTheory.fourierPhys_pos_radial_fin_one`,
  `MeasureTheory.fourierPhys_radial_all`, `MeasureTheory.fourierPhys_pos_radial_all`,
  `MeasureTheory.fourier_radial_all`, `MeasureTheory.fourierInv_radial_all`.
* `MeasureTheory.unweightedHankel`, `MeasureTheory.unweightedHankel_def`,
  `MeasureTheory.unweightedHankel_zero`, `MeasureTheory.unweightedHankel_const_mul`,
  `MeasureTheory.unweightedHankel_smul`, `MeasureTheory.unweightedHankel_add`.
* `MeasureTheory.radialBesselLift`, `MeasureTheory.radialBesselLift_def`,
  `MeasureTheory.radialBesselLift_zero`, `MeasureTheory.radialBesselLift_of_ne_zero`,
  `MeasureTheory.contDiff_radialBesselLift`, `MeasureTheory.hasCompactSupport_radialBesselLift`,
  `MeasureTheory.tsupport_radialBesselLift_subset_closedBall`.
* `MeasureTheory.fourier_radialBesselLift`, `MeasureTheory.fourierPhys_radialBesselLift`,
  `MeasureTheory.exists_one_add_mul_rpow_neg_norm_unweightedHankel_le`,
  `MeasureTheory.one_add_mul_rpow_neg_norm_unweightedHankel_le_of_tsupport_subset`,
  `MeasureTheory.integrableOn_unweightedHankel_mul_besselJ`,
  `MeasureTheory.integral_Ioi_unweightedHankel_mul_besselJ`.
* `MeasureTheory.unweightedHankel_fin_one_eq_cos`,
  `MeasureTheory.unweightedHankel_fin_three_eq_sin`,
  `MeasureTheory.exists_unweightedHankel_ne_zero`,
  `MeasureTheory.radialBesselLift_not_continuousAt_zero`.

## References

* Markus Haltmeier, *Exact reconstruction formulas for a Radon transform over cones*,
  arXiv:1310.0239 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Nat Real RealInnerProductSpace FourierTransform

namespace MeasureTheory

/-! ### Part 1: `n = 1` Spherical Exponential Integrals and Unified Radial Fourier Transforms -/

section FinOneSphere

/-- The positive unit vector `+1` on the zero-sphere `S^0 ⊂ ℝ¹`. -/
def finOneSpherePos : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The negative unit vector `-1` on the zero-sphere `S^0 ⊂ ℝ¹`. -/
def finOneSphereNeg : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨-EuclideanSpace.single 0 1, by simp⟩

@[simp]
theorem finOneSpherePos_apply (i : Fin 1) :
    (finOneSpherePos : EuclideanSpace ℝ (Fin 1)) i = 1 := by
  rw [Fin.fin_one_eq_zero i]
  simp [finOneSpherePos]

@[simp]
theorem finOneSphereNeg_apply (i : Fin 1) :
    (finOneSphereNeg : EuclideanSpace ℝ (Fin 1)) i = -1 := by
  rw [Fin.fin_one_eq_zero i]
  simp [finOneSphereNeg]

private lemma finOneSpherePos_ne_neg : finOneSpherePos ≠ finOneSphereNeg := by
  intro h
  have h0 := congrArg
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (u : EuclideanSpace ℝ (Fin 1)) 0) h
  simp only [finOneSpherePos_apply, finOneSphereNeg_apply] at h0
  norm_num at h0

private lemma eq_finOneSpherePos_or_neg (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    u = finOneSpherePos ∨ u = finOneSphereNeg := by
  have hnorm : |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
    have h := norm_eq_of_mem_sphere u
    rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs] at h
  rcases abs_eq zero_le_one |>.mp hnorm with h1 | hm1
  · left
    ext i
    rw [Fin.fin_one_eq_zero i, finOneSpherePos_apply, h1]
  · right
    ext i
    rw [Fin.fin_one_eq_zero i, finOneSphereNeg_apply, hm1]

/-- **Zero-sphere surface measure**: `(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere` is
the sum of Dirac point masses at `finOneSpherePos` and `finOneSphereNeg`. -/
theorem toSphere_fin_one_eq_dirac_add_dirac :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      Measure.dirac finOneSpherePos + Measure.dirac finOneSphereNeg := by
  set μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere
  let g : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) fun u hu ↦ by simpa using hu
  have hg_meas : Measurable g :=
    (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
  have hmap : μ.map g = μ := by
    have h1 := (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)).map_toSphere volume
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map
        (LinearIsometryEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) = volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq
    simpa only [μ, g, hvol] using h1
  have hpre : g ⁻¹' ({finOneSpherePos} : Set _) = {finOneSphereNeg} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrArg
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ (v : EuclideanSpace ℝ (Fin 1)) 0) h
      simp only [g, Subtype.map, LinearIsometryEquiv.coe_neg, PiLp.neg_apply,
        finOneSpherePos_apply] at h0
      ext i
      rw [Fin.fin_one_eq_zero i, finOneSphereNeg_apply]
      linarith
    · rintro rfl
      ext i
      rw [Fin.fin_one_eq_zero i]
      change -((finOneSphereNeg : EuclideanSpace ℝ (Fin 1)) 0) =
        (finOneSpherePos : EuclideanSpace ℝ (Fin 1)) 0
      simp
  have hsing : μ {finOneSpherePos} = μ {finOneSphereNeg} := by
    conv_lhs => rw [← hmap, Measure.map_apply hg_meas (measurableSet_singleton _), hpre]
  have huniv_eq : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) =
      {finOneSpherePos} ∪ {finOneSphereNeg} := by
    ext u
    rcases eq_finOneSpherePos_or_neg u with rfl | rfl <;> simp
  have hdisj : Disjoint ({finOneSpherePos} : Set _) {finOneSphereNeg} :=
    disjoint_singleton.mpr finOneSpherePos_ne_neg
  have huniv_meas : μ univ = μ {finOneSpherePos} + μ {finOneSphereNeg} := by
    rw [huniv_eq, measure_union hdisj (measurableSet_singleton _)]
  have hne_top : μ univ ≠ ⊤ := measure_ne_top μ univ
  have huniv_two : μ univ = 2 := by
    have hreal : μ.real univ = 2 := toSphere_real_univ_fin_one
    rw [Measure.real] at hreal
    rw [← ENNReal.ofReal_toReal hne_top, hreal]
    norm_num
  have hpos_ne_top : μ {finOneSpherePos} ≠ ⊤ := measure_ne_top μ _
  have hpos_real : (μ {finOneSpherePos}).toReal = 1 := by
    have h2 : (μ univ).toReal = (μ {finOneSpherePos}).toReal + (μ {finOneSphereNeg}).toReal := by
      rw [huniv_meas, ENNReal.toReal_add hpos_ne_top (measure_ne_top μ _)]
    rw [huniv_two, ← hsing] at h2
    norm_num at h2
    linarith
  have hpos_one : μ {finOneSpherePos} = 1 := by
    rw [← ENNReal.ofReal_toReal hpos_ne_top, hpos_real, ENNReal.ofReal_one]
  have hneg_one : μ {finOneSphereNeg} = 1 := hsing.symm.trans hpos_one
  ext S hS
  have hS_eq : S = (S ∩ {finOneSpherePos}) ∪ (S ∩ {finOneSphereNeg}) := by
    ext u
    rcases eq_finOneSpherePos_or_neg u with rfl | rfl <;> simp <;> tauto
  have hS_disj : Disjoint (S ∩ {finOneSpherePos}) (S ∩ {finOneSphereNeg}) :=
    hdisj.mono inter_subset_right inter_subset_right
  have hm2 : MeasurableSet (S ∩ {finOneSphereNeg}) := hS.inter (measurableSet_singleton _)
  rw [add_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  conv_lhs => rw [hS_eq, measure_union hS_disj hm2]
  have hp : μ (S ∩ {finOneSpherePos}) = S.indicator 1 finOneSpherePos := by
    by_cases hp' : finOneSpherePos ∈ S
    · simp [hp', hpos_one]
    · simp [hp']
  have hn : μ (S ∩ {finOneSphereNeg}) = S.indicator 1 finOneSphereNeg := by
    by_cases hn' : finOneSphereNeg ∈ S
    · simp [hn', hneg_one]
    · simp [hn']
  rw [hp, hn]

private lemma real_bessel_fin_one_rhs {r : ℝ} (hr : 0 < r) :
    (2 * π) ^ ((1 : ℝ) / 2) * r ^ (-(((1 : ℝ) - 2) / 2)) *
        Real.besselJ (((1 : ℝ) - 2) / 2) r =
      2 * Real.cos r := by
  have hexp1 : ((1 : ℝ) - 2) / 2 = -1 / 2 := by norm_num
  have hexp2 : -(((1 : ℝ) - 2) / 2) = 1 / 2 := by norm_num
  rw [hexp2, hexp1, Real.besselJ_neg_one_half hr, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * π), ← mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * π * r),
    show 2 * π * r * (2 / (π * r)) = 2 ^ 2 by field_simp [Real.pi_ne_zero, hr.ne'],
    Real.sqrt_sq zero_le_two]

/-- **One-dimensional (`S^0 ⊂ ℝ¹`) spherical exponential integral (`-i` sign)**: for nonzero
`x : EuclideanSpace ℝ (Fin 1)`,
`∫_{S^0} exp (-i ⟪x, ω⟫) dσ(ω) = (2π)^(1/2) ‖x‖^(1/2) J_{-1/2}(‖x‖)`. -/
theorem integral_toSphere_cexp_neg_inner_fin_one {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Complex.exp (-Complex.I * (⟪x, (u : EuclideanSpace ℝ (Fin 1))⟫ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      (((2 * π) ^ ((1 : ℝ) / 2) * ‖x‖ ^ (-(((1 : ℝ) - 2) / 2)) *
        Real.besselJ (((1 : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [real_bessel_fin_one_rhs hnorm_pos, toSphere_fin_one_eq_dirac_add_dirac,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  have hip : ⟪x, (finOneSpherePos : EuclideanSpace ℝ (Fin 1))⟫ = x 0 := by
    simp [PiLp.inner_apply]
  have hin : ⟪x, (finOneSphereNeg : EuclideanSpace ℝ (Fin 1))⟫ = -x 0 := by
    simp [PiLp.inner_apply]
  rw [hip, hin, Complex.ofReal_neg,
    show -Complex.I * (x 0 : ℂ) = ((-x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -Complex.I * -(x 0 : ℂ) = (x 0 : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have hcos : Real.cos ‖x‖ = Real.cos (x 0) := by
    have hn : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
        abs_abs]
    rw [hn, Real.cos_abs]
  rw [hcos, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

/-- **One-dimensional (`S^0 ⊂ ℝ¹`) spherical exponential integral (`+i` sign)**: for nonzero
`x : EuclideanSpace ℝ (Fin 1)`,
`∫_{S^0} exp (i ⟪x, ω⟫) dσ(ω) = (2π)^(1/2) ‖x‖^(1/2) J_{-1/2}(‖x‖)`. -/
theorem integral_toSphere_cexp_pos_inner_fin_one {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Complex.exp (Complex.I * (⟪x, (u : EuclideanSpace ℝ (Fin 1))⟫ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      (((2 * π) ^ ((1 : ℝ) / 2) * ‖x‖ ^ (-(((1 : ℝ) - 2) / 2)) *
        Real.besselJ (((1 : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  have hneg := integral_toSphere_cexp_neg_inner_fin_one (neg_ne_zero.mpr hx)
  rw [norm_neg] at hneg
  refine Eq.trans ?_ hneg
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [inner_neg_left, Complex.ofReal_neg]
  congr 1
  ring

/-- **Unified spherical Bessel integral (`-i` sign)** for all `1 ≤ n` and nonzero
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem integral_toSphere_cexp_neg_inner_all {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (-Complex.I * (⟪x, (u : EuclideanSpace ℝ (Fin n))⟫ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖x‖ ^ (-(((n : ℝ) - 2) / 2)) *
        Real.besselJ (((n : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using integral_toSphere_cexp_neg_inner_fin_one hx
  · exact integral_toSphere_cexp_neg_inner hn2 hx

/-- **Unified spherical Bessel integral (`+i` sign)** for all `1 ≤ n` and nonzero
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem integral_toSphere_cexp_pos_inner_all {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (Complex.I * (⟪x, (u : EuclideanSpace ℝ (Fin n))⟫ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖x‖ ^ (-(((n : ℝ) - 2) / 2)) *
        Real.besselJ (((n : ℝ) - 2) / 2) ‖x‖ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using integral_toSphere_cexp_pos_inner_fin_one hx
  · exact integral_toSphere_cexp_pos_inner hn2 hx

/-- **One-dimensional Bochner–Hankel radial Fourier transform (`-i` physics sign)**. -/
theorem fourierPhys_radial_fin_one {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      (((2 * π) ^ ((1 : ℝ) / 2) * ‖ξ‖ ^ (-(((1 : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((1 : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨ξ, 0, hξ⟩⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖)
      volume := by
    refine Integrable.bdd_mul (c := 1) hg (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [show -Complex.I * (⟪x, ξ⟫ : ℂ) = ((-⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrξ : r • ξ ≠ 0 := smul_ne_zero hr.ne' hξ
  have hnorm_rξ : ‖r • ξ‖ = r * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hsphere : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Complex.exp (-Complex.I * (⟪r • (u : EuclideanSpace ℝ (Fin 1)), ξ⟫ : ℂ)) *
          g ‖r • (u : EuclideanSpace ℝ (Fin 1))‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      (((2 * π) ^ ((1 : ℝ) / 2) * (r * ‖ξ‖) ^ (-(((1 : ℝ) - 2) / 2)) *
        Real.besselJ (((1 : ℝ) - 2) / 2) (r * ‖ξ‖) : ℝ) : ℂ) * g r := by
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          Complex.exp (-Complex.I * (⟪r • (u : EuclideanSpace ℝ (Fin 1)), ξ⟫ : ℂ)) *
            g ‖r • (u : EuclideanSpace ℝ (Fin 1))‖) =
        fun u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          Complex.exp (-Complex.I * (⟪r • ξ, (u : EuclideanSpace ℝ (Fin 1))⟫ : ℂ)) * g r := by
      ext u
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one,
        inner_smul_left, inner_smul_left, real_inner_comm]
    rw [hfun, integral_mul_const, integral_toSphere_cexp_neg_inner_fin_one hrξ, hnorm_rξ]
  rw [hsphere, Complex.real_smul, Nat.sub_self, pow_zero, Complex.ofReal_one, one_mul]
  have hr_pow : (r * ‖ξ‖) ^ (-(((1 : ℝ) - 2) / 2)) =
      ‖ξ‖ ^ (-(((1 : ℝ) - 2) / 2)) * r ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow hr.le hξ_pos.le, show -(((1 : ℝ) - 2) / 2) = 1 / 2 by norm_num, mul_comm]
  push_cast
  calc (((2 * π) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((r * ‖ξ‖) ^ (-(((1 : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        (Real.besselJ (((1 : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) * g r
      = (((2 * π) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          (((‖ξ‖ ^ (-(((1 : ℝ) - 2) / 2)) * r ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
          (Real.besselJ (((1 : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) * g r := by
        rw [hr_pow]
    _ = (((2 * π) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(((1 : ℝ) - 2) / 2)) : ℝ) : ℂ) *
          (g r * (Real.besselJ (((1 : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) := by
        push_cast; ring

/-- **One-dimensional Bochner–Hankel radial Fourier transform (`+i` physics sign)**. -/
theorem fourierPhys_pos_radial_fin_one {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 1),
        Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      (((2 * π) ^ ((1 : ℝ) / 2) * ‖ξ‖ ^ (-(((1 : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((1 : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  have hneg := fourierPhys_radial_fin_one hg (neg_ne_zero.mpr hξ)
  rw [norm_neg] at hneg
  refine Eq.trans ?_ hneg
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2
  ring

/-- **Unified Bochner–Hankel radial Fourier transform (`-i` physics sign)** for all `1 ≤ n`. -/
theorem fourierPhys_radial_all {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using fourierPhys_radial_fin_one hg hξ
  · exact fourierPhys_radial hn2 hg hξ

/-- **Unified Bochner–Hankel radial Fourier transform (`+i` physics sign)** for all `1 ≤ n`. -/
theorem fourierPhys_pos_radial_all {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * g ‖x‖ =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using fourierPhys_pos_radial_fin_one hg hξ
  · exact fourierPhys_pos_radial hn2 hg hξ

/-- **Unified Bochner–Hankel radial formula for Mathlib's Fourier transform `𝓕`** for all
`1 ≤ n`. -/
theorem fourier_radial_all {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) ξ =
      ((2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h2piξ : (2 * π) • ξ ≠ 0 := smul_ne_zero h2pi.ne' hξ
  have hnorm : ‖(2 * π) • ξ‖ = 2 * π * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg h2pi.le]
  have hbridge : 𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) ξ =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, (2 * π) • ξ⟫ : ℂ)) * g ‖x‖ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hbridge, fourierPhys_radial_all hn hg h2piξ, hnorm]
  have hpref : (2 * π) ^ ((n : ℝ) / 2) * (2 * π * ‖ξ‖) ^ (-(((n : ℝ) - 2) / 2)) =
      2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) := by
    rw [Real.mul_rpow h2pi.le hξ_pos.le, ← mul_assoc, ← Real.rpow_add h2pi,
      show (n : ℝ) / 2 + -(((n : ℝ) - 2) / 2) = 1 by ring, Real.rpow_one]
  rw [hpref]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [show r * (2 * π * ‖ξ‖) = 2 * π * r * ‖ξ‖ by ring]

/-- **Unified Bochner–Hankel radial formula for Mathlib's inverse Fourier transform `𝓕⁻`** for all
`1 ≤ n`. -/
theorem fourierInv_radial_all {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕⁻ (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) ξ =
      ((2 * π * ‖ξ‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_radial_all hn hg (neg_ne_zero.mpr hξ), norm_neg]

end FinOneSphere

/-! ### Part 2: Unweighted Hankel Transform and Radial Bessel Lift -/

section UnweightedHankelAndLift

/-- The **unweighted Hankel transform** of order `ν` of `g : ℝ → ℂ` at `ξ : ℝ`:
`∫ y in Ioi 0, J_ν(y * ξ) * g y * y`. -/
def unweightedHankel (ν : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (Real.besselJ ν (y * ξ) : ℂ) * g y * (y : ℂ)

/-- Unfolding identity for `MeasureTheory.unweightedHankel`. -/
theorem unweightedHankel_def (ν : ℝ) (g : ℝ → ℂ) (ξ : ℝ) :
    unweightedHankel ν g ξ =
      ∫ y in Ioi (0 : ℝ), (Real.besselJ ν (y * ξ) : ℂ) * g y * (y : ℂ) :=
  rfl

@[simp]
theorem unweightedHankel_zero (ν : ℝ) (ξ : ℝ) : unweightedHankel ν 0 ξ = 0 := by
  simp [unweightedHankel_def]

/-- Homogeneity of `unweightedHankel` under complex constant multiplication. -/
theorem unweightedHankel_const_mul (ν : ℝ) (c : ℂ) (g : ℝ → ℂ) (ξ : ℝ) :
    unweightedHankel ν (fun y ↦ c * g y) ξ = c * unweightedHankel ν g ξ := by
  rw [unweightedHankel_def, unweightedHankel_def, ← integral_const_mul]
  congr 1 with y
  ring

/-- Complex scalar homogeneity of `unweightedHankel`. -/
theorem unweightedHankel_smul (ν : ℝ) (c : ℂ) (g : ℝ → ℂ) (ξ : ℝ) :
    unweightedHankel ν (c • g) ξ = c • unweightedHankel ν g ξ := by
  rw [show (c • g) = fun y ↦ c * g y from rfl, unweightedHankel_const_mul, smul_eq_mul]

/-- Additivity of `unweightedHankel` for Hankel-integrable profiles. -/
theorem unweightedHankel_add (ν : ℝ) {g₁ g₂ : ℝ → ℂ} (ξ : ℝ)
    (hg₁ : IntegrableOn (fun y : ℝ ↦ (Real.besselJ ν (y * ξ) : ℂ) * g₁ y * (y : ℂ)) (Ioi 0))
    (hg₂ : IntegrableOn (fun y : ℝ ↦ (Real.besselJ ν (y * ξ) : ℂ) * g₂ y * (y : ℂ)) (Ioi 0)) :
    unweightedHankel ν (g₁ + g₂) ξ = unweightedHankel ν g₁ ξ + unweightedHankel ν g₂ ξ := by
  rw [unweightedHankel_def, unweightedHankel_def, unweightedHankel_def, ← integral_add hg₁ hg₂]
  congr 1 with y
  simp only [Pi.add_apply]
  ring

/-- The **radial Bessel lift** of `h : ℝ → ℂ` of order `ν` to `EuclideanSpace ℝ (Fin n)`:
`x ↦ ‖x‖ ^ (-ν) • h ‖x‖` for `x ≠ 0` and `0` at `x = 0`. -/
def radialBesselLift (n : ℕ) (ν : ℝ) (h : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if x = 0 then 0 else ((‖x‖ ^ (-ν) : ℝ) : ℂ) • h ‖x‖

/-- Unfolding identity for `MeasureTheory.radialBesselLift`. -/
theorem radialBesselLift_def (n : ℕ) (ν : ℝ) (h : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    radialBesselLift n ν h x = if x = 0 then 0 else ((‖x‖ ^ (-ν) : ℝ) : ℂ) • h ‖x‖ :=
  rfl

@[simp]
theorem radialBesselLift_zero (n : ℕ) (ν : ℝ) (h : ℝ → ℂ) :
    radialBesselLift n ν h 0 = 0 := by
  simp [radialBesselLift_def]

/-- Evaluation of `radialBesselLift` away from the origin. -/
theorem radialBesselLift_of_ne_zero (n : ℕ) (ν : ℝ) (h : ℝ → ℂ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    radialBesselLift n ν h x = ((‖x‖ ^ (-ν) : ℝ) : ℂ) • h ‖x‖ := by
  simp [radialBesselLift_def, hx]

/-- If `h : ℝ → ℂ` is `C^∞` and `tsupport h ⊆ (0, ∞)`, then its radial Bessel lift
`radialBesselLift n ν h` is `C^∞` on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_radialBesselLift {n : ℕ} {ν : ℝ} {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hIoi : tsupport h ⊆ Ioi 0) :
    ContDiff ℝ ∞ (radialBesselLift n ν h) := by
  have h0 : (0 : ℝ) ∉ tsupport h := fun hmem ↦ (mem_Ioi.mp (hIoi hmem)).ne' rfl
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport h).isOpen_compl 0 h0
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r
  · have hev : radialBesselLift n ν h =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
      have hy_r : ‖y‖ ∈ ball (0 : ℝ) r := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hy0 : h ‖y‖ = 0 := image_eq_zero_of_notMem_tsupport (hball hy_r)
      by_cases hyz : y = 0
      · simp [hyz]
      · simp [radialBesselLift_of_ne_zero n ν h hyz, hy0]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro hxz
      exact hxr (hxz ▸ mem_ball_self hr_pos)
    have hnorm_pos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hnorm_smooth : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      contDiffAt_norm ℝ hx0
    have hrpow_smooth : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ (-ν)) ‖x‖ :=
      Real.contDiffAt_rpow_const_of_ne hnorm_pos
    have hprod_smooth : ContDiffAt ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ (-ν) : ℝ) : ℂ) • h ‖y‖) x := by
      have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ (-ν) : ℝ) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x (hrpow_smooth.comp x hnorm_smooth)
      have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ h ‖y‖) x :=
        hh.contDiffAt.comp x hnorm_smooth
      exact h1.smul h2
    have hev : radialBesselLift n ν h =ᶠ[𝓝 x]
        fun y : EuclideanSpace ℝ (Fin n) ↦ ((‖y‖ ^ (-ν) : ℝ) : ℂ) • h ‖y‖ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
      exact radialBesselLift_of_ne_zero n ν h hy
    exact hprod_smooth.congr_of_eventuallyEq hev

/-- Compact support of `h : ℝ → ℂ` transfers to compact support of `radialBesselLift n ν h`. -/
theorem hasCompactSupport_radialBesselLift {n : ℕ} {ν : ℝ} {h : ℝ → ℂ}
    (hsupp : HasCompactSupport h) :
    HasCompactSupport (radialBesselLift n ν h) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hsub : Function.support (radialBesselLift n ν h) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R' := by
    intro x hx
    rw [Function.mem_support] at hx
    have hx0 : x ≠ 0 := by
      intro h0
      exact hx (by simp [h0])
    have hhx : h ‖x‖ ≠ 0 := by
      intro hh0
      exact hx (by simp [radialBesselLift_of_ne_zero n ν h hx0, hh0])
    have hmem : ‖x‖ ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h (Function.mem_support.mpr hhx))
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg x)] at hmem
    rw [mem_closedBall_zero_iff]
    exact hmem.trans (le_max_left R 0)
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') hsub

/-- If `tsupport h ⊆ (-∞, R]`, then `tsupport (radialBesselLift n ν h)` is contained in the closed
Euclidean ball `closedBall 0 R`. -/
theorem tsupport_radialBesselLift_subset_closedBall {n : ℕ} {ν : ℝ} {h : ℝ → ℂ}
    {R : ℝ} (hR : tsupport h ⊆ Iic R) :
    tsupport (radialBesselLift n ν h) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx
  have hx0 : x ≠ 0 := by
    intro h0
    exact hx (by simp [h0])
  have hhx : h ‖x‖ ≠ 0 := by
    intro hh0
    exact hx (by simp [radialBesselLift_of_ne_zero n ν h hx0, hh0])
  have hle : ‖x‖ ≤ R := hR (subset_tsupport h (Function.mem_support.mpr hhx))
  rwa [mem_closedBall_zero_iff]

end UnweightedHankelAndLift

/-! ### Part 3: Fourier–Hankel Bridge, Uniform Decay, and Pointwise Hankel Inversion -/

section FourierHankelInversion

private lemma radialBesselLift_eq_radial {n : ℕ} (ν : ℝ) {h : ℝ → ℂ}
    (hIoi : tsupport h ⊆ Ioi 0) :
    radialBesselLift n ν h =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ (-ν) : ℝ) : ℂ) * h ‖x‖ := by
  ext x
  by_cases hx : x = 0
  · subst hx
    have h0 : h 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (mem_Ioi.mp (hIoi hm)).ne' rfl
    simp [h0]
  · simp [radialBesselLift_of_ne_zero n ν h hx, smul_eq_mul]

/-- **Fourier–Hankel bridge for Mathlib's `𝓕`**: for `1 ≤ n`, `ν = (n - 2) / 2`,
`h ∈ C_c^∞((0, ∞))`, and `η ≠ 0`,
`𝓕 (radialBesselLift n ν h) η = 2π ‖η‖^(-ν) unweightedHankel ν h (2π ‖η‖)`. -/
theorem fourier_radialBesselLift {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) (hIoi : tsupport h ⊆ Ioi 0)
    {η : EuclideanSpace ℝ (Fin n)} (hη : η ≠ 0) :
    𝓕 (radialBesselLift n (((n : ℝ) - 2) / 2) h) η =
      ((2 * π * ‖η‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        unweightedHankel (((n : ℝ) - 2) / 2) h (2 * π * ‖η‖) := by
  let g : ℝ → ℂ := fun r ↦ ((r ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) * h r
  have hint : Integrable (radialBesselLift n (((n : ℝ) - 2) / 2) h) volume :=
    (contDiff_radialBesselLift hh hIoi).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBesselLift hsupp)
  have hrew := radialBesselLift_eq_radial (((n : ℝ) - 2) / 2) hIoi (n := n)
  rw [hrew] at hint ⊢
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume at hint
  change 𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) η = _
  rw [fourier_radial_all hn hint hη]
  congr 1
  rw [unweightedHankel_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hr_pow : r ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) = r := by
    rw [← Real.rpow_add hr, show -(((n : ℝ) - 2) / 2) + (n : ℝ) / 2 = 1 by ring, Real.rpow_one]
  dsimp only [g]
  calc ((r ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) * h r *
        (Real.besselJ (((n : ℝ) - 2) / 2) (2 * π * r * ‖η‖) : ℂ) *
        ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ)
      = (Real.besselJ (((n : ℝ) - 2) / 2) (r * (2 * π * ‖η‖)) : ℂ) * h r *
          (((r ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) : ℝ) : ℂ)) := by
        rw [show 2 * π * r * ‖η‖ = r * (2 * π * ‖η‖) by ring]
        push_cast
        ring
    _ = (Real.besselJ (((n : ℝ) - 2) / 2) (r * (2 * π * ‖η‖)) : ℂ) * h r * (r : ℂ) := by
        rw [hr_pow]

/-- **Angular-frequency Fourier–Hankel bridge**: for `1 ≤ n`, `ν = (n - 2) / 2`,
`h ∈ C_c^∞((0, ∞))`, and `k ≠ 0`,
`∫ x, exp (-i ⟪x, k⟫) * radialBesselLift n ν h x = (2π)^(n/2) ‖k‖^(-ν) unweightedHankel ν h ‖k‖`.
-/
theorem fourierPhys_radialBesselLift {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) (hIoi : tsupport h ⊆ Ioi 0)
    {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
          radialBesselLift n (((n : ℝ) - 2) / 2) h x =
      (((2 * π) ^ ((n : ℝ) / 2) * ‖k‖ ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        unweightedHankel (((n : ℝ) - 2) / 2) h ‖k‖ := by
  let g : ℝ → ℂ := fun r ↦ ((r ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) * h r
  have hint : Integrable (radialBesselLift n (((n : ℝ) - 2) / 2) h) volume :=
    (contDiff_radialBesselLift hh hIoi).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBesselLift hsupp)
  have hrew := radialBesselLift_eq_radial (((n : ℝ) - 2) / 2) hIoi (n := n)
  rw [hrew] at hint ⊢
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) volume at hint
  change ∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * g ‖x‖ = _
  rw [fourierPhys_radial_all hn hint hk]
  congr 1
  rw [unweightedHankel_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hr_pow : r ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) = r := by
    rw [← Real.rpow_add hr, show -(((n : ℝ) - 2) / 2) + (n : ℝ) / 2 = 1 by ring, Real.rpow_one]
  dsimp only [g]
  calc ((r ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) * h r *
        (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖k‖) : ℂ) *
        ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ)
      = (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖k‖) : ℂ) * h r *
          (((r ^ (-(((n : ℝ) - 2) / 2)) * r ^ ((n : ℝ) / 2) : ℝ) : ℂ)) := by
        push_cast
        ring
    _ = (Real.besselJ (((n : ℝ) - 2) / 2) (r * ‖k‖) : ℂ) * h r * (r : ℂ) := by
        rw [hr_pow]

private lemma norm_fourier_single_div_two_pi {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) (hIoi : tsupport h ⊆ Ioi 0)
    {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(((n : ℝ) - 2) / 2)) * ‖unweightedHankel (((n : ℝ) - 2) / 2) h lam‖ =
      (2 * π) ^ (-((n : ℝ) / 2)) *
        ‖𝓕 (radialBesselLift n (((n : ℝ) - 2) / 2) h)
          (EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π)))‖ := by
  let η : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π))
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hη_norm : ‖η‖ = lam / (2 * π) := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam h2pi)]
  have hη_ne : η ≠ 0 := by
    intro h0
    have h0' := hη_norm
    rw [h0, norm_zero] at h0'
    linarith [div_pos hlam h2pi]
  have hF := fourier_radialBesselLift hn hh hsupp hIoi hη_ne
  rw [hη_norm, show 2 * π * (lam / (2 * π)) = lam by field_simp [h2pi.ne']] at hF
  have hpref : 2 * π * (lam / (2 * π)) ^ (-(((n : ℝ) - 2) / 2)) =
      (2 * π) ^ ((n : ℝ) / 2) * lam ^ (-(((n : ℝ) - 2) / 2)) := by
    rw [Real.div_rpow hlam.le h2pi.le, div_eq_mul_inv, ← Real.rpow_neg h2pi.le, neg_neg]
    calc 2 * π * (lam ^ (-(((n : ℝ) - 2) / 2)) * (2 * π) ^ (((n : ℝ) - 2) / 2))
        = ((2 * π) ^ (1 : ℝ) * (2 * π) ^ (((n : ℝ) - 2) / 2)) *
            lam ^ (-(((n : ℝ) - 2) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = (2 * π) ^ ((n : ℝ) / 2) * lam ^ (-(((n : ℝ) - 2) / 2)) := by
          rw [← Real.rpow_add h2pi]
          congr 2
          ring
  have hnorm_F : ‖𝓕 (radialBesselLift n (((n : ℝ) - 2) / 2) h) η‖ =
      (2 * π) ^ ((n : ℝ) / 2) *
        (lam ^ (-(((n : ℝ) - 2) / 2)) * ‖unweightedHankel (((n : ℝ) - 2) / 2) h lam‖) := by
    rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hpref, mul_assoc]
  rw [hnorm_F, ← mul_assoc, ← Real.rpow_add h2pi, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Rapid polynomial decay of the weighted unweighted Hankel transform**: for `1 ≤ n`, `N : ℕ`,
and `h ∈ C_c^∞((0, ∞))`, there exists `C > 0` such that
`(1 + lam) ^ N * (lam ^ (-((n - 2) / 2)) * ‖unweightedHankel ((n - 2) / 2) h lam‖) ≤ C`
for all `lam > 0`. -/
theorem exists_one_add_mul_rpow_neg_norm_unweightedHankel_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h)
    (hIoi : tsupport h ⊆ Ioi 0) :
    ∃ C > (0 : ℝ), ∀ lam > (0 : ℝ),
      (1 + lam) ^ N *
        (lam ^ (-(((n : ℝ) - 2) / 2)) * ‖unweightedHankel (((n : ℝ) - 2) / 2) h lam‖) ≤ C := by
  let f := radialBesselLift n (((n : ℝ) - 2) / 2) h
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le
    (contDiff_radialBesselLift hh hIoi) (hasCompactSupport_radialBesselLift hsupp) N
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  let C : ℝ := (2 * π) ^ (-((n : ℝ) / 2)) * (2 * π) ^ N * max C₀ 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun lam hlam ↦ ?_⟩
  let η : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π))
  have hη_norm : ‖η‖ = lam / (2 * π) := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam h2pi)]
  have h1lam : 1 + lam ≤ 2 * π * (1 + ‖η‖) := by
    rw [hη_norm]
    have hmul : 2 * π * (1 + lam / (2 * π)) = 2 * π + lam := by field_simp [h2pi.ne']
    linarith
  have hpow : (1 + lam) ^ N ≤ (2 * π) ^ N * (1 + ‖η‖) ^ N := by
    calc (1 + lam) ^ N
        ≤ (2 * π * (1 + ‖η‖)) ^ N := pow_le_pow_left₀ (by linarith) h1lam N
      _ = (2 * π) ^ N * (1 + ‖η‖) ^ N := by rw [mul_pow]
  have hF_bd : (1 + ‖η‖) ^ N * ‖𝓕 f η‖ ≤ max C₀ 1 := (hC₀ η).trans (le_max_left C₀ 1)
  rw [norm_fourier_single_div_two_pi hn hh hsupp hIoi hlam]
  change (1 + lam) ^ N * ((2 * π) ^ (-((n : ℝ) / 2)) * ‖𝓕 f η‖) ≤ C
  calc (1 + lam) ^ N * ((2 * π) ^ (-((n : ℝ) / 2)) * ‖𝓕 f η‖)
      = (2 * π) ^ (-((n : ℝ) / 2)) * ((1 + lam) ^ N * ‖𝓕 f η‖) := by ring
    _ ≤ (2 * π) ^ (-((n : ℝ) / 2)) * (((2 * π) ^ N * (1 + ‖η‖) ^ N) * ‖𝓕 f η‖) := by
        gcongr
    _ = (2 * π) ^ (-((n : ℝ) / 2)) * (2 * π) ^ N * ((1 + ‖η‖) ^ N * ‖𝓕 f η‖) := by ring
    _ ≤ (2 * π) ^ (-((n : ℝ) / 2)) * (2 * π) ^ N * max C₀ 1 := by gcongr

/-- **Uniform-in-family Hankel decay bound**: for `1 ≤ n`, `N : ℕ`, and `R, B : ℝ`, if
`h ∈ C_c^∞((0, ∞))` satisfies `tsupport h ⊆ (-∞, R]` and
`‖D^m (radialBesselLift n ((n - 2) / 2) h) x‖ ≤ B` for all `m ≤ N` and all `x`, then for every
`lam > 0`,
`(1 + lam) ^ N * (lam ^ (-((n - 2) / 2)) * ‖unweightedHankel ((n - 2) / 2) h lam‖)` is at most
`(2π) ^ (-(n / 2)) * (2 ^ N * (B * volume.real (closedBall 0 R)))`. -/
theorem one_add_mul_rpow_neg_norm_unweightedHankel_le_of_tsupport_subset
    {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {R B : ℝ}
    {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h)
    (hIoi : tsupport h ⊆ Ioi 0) (hR : tsupport h ⊆ Iic R)
    (hB : ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m (radialBesselLift n (((n : ℝ) - 2) / 2) h) x‖ ≤ B)
    {lam : ℝ} (hlam : 0 < lam) :
    (1 + lam) ^ N *
        (lam ^ (-(((n : ℝ) - 2) / 2)) * ‖unweightedHankel (((n : ℝ) - 2) / 2) h lam‖) ≤
      (2 * π) ^ (-((n : ℝ) / 2)) *
        (2 ^ N * (B * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) R))) := by
  let f := radialBesselLift n (((n : ℝ) - 2) / 2) h
  let S : Set (EuclideanSpace ℝ (Fin n)) := closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_radialBesselLift hh hIoi
  have hf_S : tsupport f ⊆ S := tsupport_radialBesselLift_subset_closedBall hR
  have hS : MeasurableSet S := measurableSet_closedBall
  have hS_ne : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hbound (p : ℕ) (hp : p ≤ N) (x : EuclideanSpace ℝ (Fin n)) :
      ‖iteratedFDeriv ℝ p f x‖ ≤ S.indicator (fun _ ↦ B) x := by
    by_cases hx : x ∈ S
    · simpa [hx] using hB p hp x
    · rw [Set.indicator_of_notMem hx, Function.notMem_support.1
        fun h0 ↦ hx (hf_S (support_iteratedFDeriv_subset p h0)), norm_zero]
  have hind : Integrable (S.indicator fun _ ↦ B) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hS_ne)
  have hfN : ContDiff ℝ N f := hf_smooth.of_le (by simp)
  have hint : ∀ p ≤ N, Integrable (iteratedFDeriv ℝ p f) := fun p hp ↦
    hind.mono' (hfN.continuous_iteratedFDeriv (by exact_mod_cast hp)).aestronglyMeasurable
      (ae_of_all _ (hbound p hp))
  have hle : ∀ p ≤ N, ∫ x, ‖iteratedFDeriv ℝ p f x‖ ≤ B * volume.real S := fun p hp ↦ by
    refine (integral_mono (hint p hp).norm hind (hbound p hp)).trans_eq ?_
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  let η : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π))
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hη_norm : ‖η‖ = lam / (2 * π) := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam h2pi)]
  have h2pi_η : 2 * π * ‖η‖ = lam := by
    rw [hη_norm]
    field_simp [h2pi.ne']
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le N) 0)
  have hF_bd : (1 + lam) ^ N * ‖𝓕 f η‖ ≤ 2 ^ N * (B * volume.real S) := by
    have h0 : ‖𝓕 f η‖ ≤ B * volume.real S :=
      (Real.norm_fourier_le_integral_norm f η).trans (by simpa using hle 0 (Nat.zero_le _))
    rcases le_total lam 1 with hl | hl
    · have h2 : (1 + lam) ^ N ≤ 2 ^ N := by gcongr; linarith
      exact mul_le_mul h2 h0 (norm_nonneg _) (by positivity)
    · have hN := (TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
        (fun k hk ↦ hfN.differentiable_iteratedFDeriv (by exact_mod_cast hk))
        hint η).trans (hle N le_rfl)
      rw [h2pi_η] at hN
      calc (1 + lam) ^ N * ‖𝓕 f η‖ ≤ (2 * lam) ^ N * ‖𝓕 f η‖ := by
            gcongr; linarith
        _ = 2 ^ N * (lam ^ N * ‖𝓕 f η‖) := by ring
        _ ≤ 2 ^ N * (B * volume.real S) := by gcongr
  rw [norm_fourier_single_div_two_pi hn hh hsupp hIoi hlam]
  change (1 + lam) ^ N * ((2 * π) ^ (-((n : ℝ) / 2)) * ‖𝓕 f η‖) ≤
    (2 * π) ^ (-((n : ℝ) / 2)) * (2 ^ N * (B * volume.real S))
  rw [show (1 + lam) ^ N * ((2 * π) ^ (-((n : ℝ) / 2)) * ‖𝓕 f η‖) =
    (2 * π) ^ (-((n : ℝ) / 2)) * ((1 + lam) ^ N * ‖𝓕 f η‖) by ring]
  gcongr

/-- **Integrability of the Hankel inversion integrand**: for `1 ≤ n`, `ν = (n - 2) / 2`,
`h ∈ C_c^∞((0, ∞))`, and `y > 0`, the function
`lam ↦ unweightedHankel ν h lam * J_ν(lam * y) * lam` is integrable on `(0, ∞)`. -/
theorem integrableOn_unweightedHankel_mul_besselJ {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) (hIoi : tsupport h ⊆ Ioi 0)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn
      (fun lam : ℝ ↦
        unweightedHankel (((n : ℝ) - 2) / 2) h lam *
          (Real.besselJ (((n : ℝ) - 2) / 2) (lam * y) : ℂ) * (lam : ℂ))
      (Ioi (0 : ℝ)) := by
  let ν : ℝ := ((n : ℝ) - 2) / 2
  let f := radialBesselLift n ν h
  have hf_int : Integrable f volume :=
    (contDiff_radialBesselLift hh hIoi).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBesselLift hsupp)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  have hU_cont : ContinuousOn (unweightedHankel ν h) (Ioi 0) := by
    have hcont_rhs : ContinuousOn
        (fun lam : ℝ ↦
          ((2 * π * (lam / (2 * π)) ^ (-ν) : ℝ) : ℂ)⁻¹ *
            𝓕 f (EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π)))) (Ioi 0) := by
      have hpow : ContinuousOn (fun lam : ℝ ↦ (lam / (2 * π)) ^ (-ν)) (Ioi 0) :=
        (continuousOn_id.div_const (2 * π)).rpow_const fun lam hlam ↦
          Or.inl (div_pos (mem_Ioi.mp hlam) h2pi).ne'
      have hpref : ContinuousOn
          (fun lam : ℝ ↦ ((2 * π * (lam / (2 * π)) ^ (-ν) : ℝ) : ℂ)⁻¹) (Ioi 0) := by
        refine (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul hpow)).inv₀ fun lam hlam ↦ ?_
        exact Complex.ofReal_ne_zero.mpr (mul_pos h2pi (Real.rpow_pos_of_pos
          (div_pos (mem_Ioi.mp hlam) h2pi) _)).ne'
      have hF_comp : Continuous (fun lam : ℝ ↦
          𝓕 f (EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π)))) := by
        have hsing (lam : ℝ) :
            EuclideanSpace.single (⟨0, hn⟩ : Fin n) (lam / (2 * π)) =
            (lam / (2 * π)) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
          ext j
          by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
        simp_rw [hsing]
        exact hFf_cont.comp ((continuous_id.div_const _).smul continuous_const)
      exact hpref.mul hF_comp.continuousOn
    refine hcont_rhs.congr fun lam hlam ↦ ?_
    have hlam0 : 0 < lam := mem_Ioi.mp hlam
    let η : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (lam / (2 * π))
    have hη_norm : ‖η‖ = lam / (2 * π) := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (div_pos hlam0 h2pi)]
    have hη_ne : η ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hη_norm
      linarith [div_pos hlam0 h2pi]
    have hF := fourier_radialBesselLift hn hh hsupp hIoi hη_ne
    rw [hη_norm, show 2 * π * (lam / (2 * π)) = lam by field_simp [h2pi.ne']] at hF
    have hne : ((2 * π * (lam / (2 * π)) ^ (-ν) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos h2pi (Real.rpow_pos_of_pos
        (div_pos hlam0 h2pi) _)).ne'
    dsimp only [ν]
    rw [hF, inv_mul_cancel_left₀ hne]
  have hJ_cont : ContinuousOn (fun lam : ℝ ↦ (Real.besselJ ν (lam * y) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn fun lam hlam ↦
      ((Real.hasDerivAt_besselJ ν (mul_pos (mem_Ioi.mp hlam) hy)).continuousAt.comp
        (f := fun t : ℝ ↦ t * y) (x := lam)
        (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun lam : ℝ ↦ unweightedHankel ν h lam * (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((hU_cont.mul hJ_cont).mul Complex.continuous_ofReal.continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  have hν : (-1 : ℝ) < ν := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [ν]
    linarith
  obtain ⟨C₁, hC₁, hU_bd⟩ :=
    exists_one_add_mul_rpow_neg_norm_unweightedHankel_le hn (n + 1) hh hsupp hIoi
  obtain ⟨C₂, hC₂, hJ_bd⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le hν
  let C : ℝ := C₁ * C₂ * y ^ ν
  have hdom : IntegrableOn (fun lam : ℝ ↦ C * (1 + lam) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
    have hIoi1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have hshift : IntegrableOn (fun lam : ℝ ↦ (1 + lam) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
      have hmp : MeasurePreserving (fun lam : ℝ ↦ 1 + lam) volume volume := by
        simpa only [add_comm] using measurePreserving_add_left volume (1 : ℝ)
      have hpre : (fun lam : ℝ ↦ 1 + lam) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
        ext lam
        simp [mem_Ioi]
      have h := (hmp.integrableOn_comp_preimage
        (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding).mpr hIoi1
      rwa [hpre] at h
    exact hshift.const_mul C
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  have hlam0 : 0 < lam := mem_Ioi.mp hlam
  have h1lam : 0 < 1 + lam := by linarith
  have hU := hU_bd lam hlam0
  have hU' : lam ^ (-ν) * ‖unweightedHankel ν h lam‖ ≤ C₁ * (1 + lam) ^ (-((n + 1 : ℕ) : ℝ)) := by
    have hpos : 0 < (1 + lam) ^ (n + 1) := pow_pos h1lam _
    have hneg : (1 + lam) ^ (-((n + 1 : ℕ) : ℝ)) = ((1 + lam) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg h1lam.le, Real.rpow_natCast]
    rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hpos]
    linarith
  have hJ := hJ_bd (lam * y) (mul_pos hlam0 hy)
  have hJ_fac : |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)| ≤ C₂ := by
    have hle1 : (1 + lam * y) ^ (-ν - 1 / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos hlam0 hy]) ?_
      dsimp [ν]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)|
        ≤ C₂ * (1 + lam * y) ^ (-ν - 1 / 2) := hJ
      _ ≤ C₂ * 1 := by gcongr
      _ = C₂ := mul_one C₂
  have hpow_lam : lam ^ (2 * ν + 1) ≤ (1 + lam) ^ ((n : ℝ) - 1) := by
    have hexp : 2 * ν + 1 = (n : ℝ) - 1 := by dsimp [ν]; ring
    rw [hexp]
    refine Real.rpow_le_rpow hlam0.le (by linarith) ?_
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcomb_pow : (1 + lam) ^ (-((n + 1 : ℕ) : ℝ)) * (1 + lam) ^ ((n : ℝ) - 1) =
      (1 + lam) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add h1lam]
    congr 1
    push_cast
    ring
  have hnorm_eq : ‖unweightedHankel ν h lam * (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ)‖ =
      (lam ^ (-ν) * ‖unweightedHankel ν h lam‖) *
        (y ^ ν * |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)|) * lam ^ (2 * ν + 1) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hlam0.le, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hlam0 hy) _),
      Real.mul_rpow hlam0.le hy.le]
    have hpow2 : lam ^ (-ν) * lam ^ (-ν) * lam ^ (2 * ν + 1) = lam := by
      rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0,
        show -ν + -ν + (2 * ν + 1) = 1 by ring, Real.rpow_one]
    have hy_id : lam ^ (-ν) * |Real.besselJ ν (lam * y)| =
        y ^ ν * (lam ^ (-ν) * y ^ (-ν) * |Real.besselJ ν (lam * y)|) := by
      calc lam ^ (-ν) * |Real.besselJ ν (lam * y)|
          = lam ^ (-ν) * (y ^ ν * y ^ (-ν) * |Real.besselJ ν (lam * y)|) := by
            rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = y ^ ν * (lam ^ (-ν) * y ^ (-ν) * |Real.besselJ ν (lam * y)|) := by ring
    calc ‖unweightedHankel ν h lam‖ * |Real.besselJ ν (lam * y)| * lam
        = ‖unweightedHankel ν h lam‖ * |Real.besselJ ν (lam * y)| *
            (lam ^ (-ν) * lam ^ (-ν) * lam ^ (2 * ν + 1)) := by rw [hpow2]
      _ = (lam ^ (-ν) * ‖unweightedHankel ν h lam‖) *
            (lam ^ (-ν) * |Real.besselJ ν (lam * y)|) * lam ^ (2 * ν + 1) := by ring
      _ = (lam ^ (-ν) * ‖unweightedHankel ν h lam‖) *
            (y ^ ν * (lam ^ (-ν) * y ^ (-ν) * |Real.besselJ ν (lam * y)|)) *
            lam ^ (2 * ν + 1) := by rw [hy_id]
  rw [hnorm_eq]
  calc (lam ^ (-ν) * ‖unweightedHankel ν h lam‖) *
        (y ^ ν * |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)|) * lam ^ (2 * ν + 1)
      ≤ (C₁ * (1 + lam) ^ (-((n + 1 : ℕ) : ℝ))) * (y ^ ν * C₂) *
          (1 + lam) ^ ((n : ℝ) - 1) := by
        gcongr
    _ = C * ((1 + lam) ^ (-((n + 1 : ℕ) : ℝ)) * (1 + lam) ^ ((n : ℝ) - 1)) := by
        dsimp [C]; ring
    _ = C * (1 + lam) ^ (-2 : ℝ) := by rw [hcomb_pow]

/-- **Pointwise Hankel inversion** for all dimensions `1 ≤ n`: for `ν = (n - 2) / 2`,
`h ∈ C_c^∞((0, ∞))`, and `0 < y`,
`∫ lam in Ioi 0, unweightedHankel ν h lam * J_ν(lam * y) * lam = h y`. -/
theorem integral_Ioi_unweightedHankel_mul_besselJ {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) (hIoi : tsupport h ⊆ Ioi 0)
    {y : ℝ} (hy : 0 < y) :
    ∫ lam in Ioi (0 : ℝ),
        unweightedHankel (((n : ℝ) - 2) / 2) h lam *
          (Real.besselJ (((n : ℝ) - 2) / 2) (lam * y) : ℂ) * (lam : ℂ) = h y := by
  let ν : ℝ := ((n : ℝ) - 2) / 2
  let f := radialBesselLift n ν h
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_radialBesselLift hh hIoi
  have hf_supp : HasCompactSupport f := hasCompactSupport_radialBesselLift hsupp
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hFf_int : Integrable (𝓕 f) volume := by
    let gS : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := hf_supp.toSchwartzMap hf_smooth
    have hcoe : ⇑(𝓕 gS : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) = 𝓕 f := by
      ext η
      rw [SchwartzMap.fourier_coe]
      rfl
    rw [← hcoe]
    exact (𝓕 gS : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ).integrable
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hFf_int
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ y
  have hx₀_norm : ‖x₀‖ = y := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hy]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₀_norm
    linarith
  have hfx₀ : f x₀ = ((y ^ (-ν) : ℝ) : ℂ) * h y := by
    simp [f, radialBesselLift_of_ne_zero n ν h hx₀_ne, hx₀_norm, smul_eq_mul]
  let G : ℝ → ℂ := fun r ↦
    if r = 0 then 𝓕 f 0 else ((2 * π * r ^ (-ν) : ℝ) : ℂ) * unweightedHankel ν h (2 * π * r)
  have hFG : 𝓕 f = fun η ↦ G ‖η‖ := by
    ext η
    by_cases hη : η = 0
    · simp [G, hη]
    · have hn0 : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
      simpa [G, hn0, ν] using fourier_radialBesselLift hn hh hsupp hIoi hη
  have hG_int : Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦ G ‖η‖) volume := by
    rwa [← hFG]
  have hinv_x₀ : f x₀ = 𝓕⁻ (fun η : EuclideanSpace ℝ (Fin n) ↦ G ‖η‖) x₀ := by
    rw [← hFG]
    exact (congrFun hinv x₀).symm
  rw [fourierInv_radial_all hn hG_int hx₀_ne, hx₀_norm] at hinv_x₀
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hint_congr :
      ∫ r in Ioi (0 : ℝ),
          G r * (Real.besselJ ν (2 * π * r * y) : ℂ) * ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        ∫ r in Ioi (0 : ℝ),
          unweightedHankel ν h (2 * π * r) *
            (Real.besselJ ν ((2 * π * r) * y) : ℂ) * ((2 * π * r : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hr_pow : r ^ (-ν) * r ^ ((n : ℝ) / 2) = r := by
      rw [← Real.rpow_add hr, show -ν + (n : ℝ) / 2 = 1 by dsimp [ν]; ring, Real.rpow_one]
    have hGr : G r = ((2 * π * r ^ (-ν) : ℝ) : ℂ) * unweightedHankel ν h (2 * π * r) := by
      dsimp [G]
      split_ifs with h0
      · exact absurd h0 hr.ne'
      · rfl
    rw [hGr]
    calc ((2 * π * r ^ (-ν) : ℝ) : ℂ) * unweightedHankel ν h (2 * π * r) *
          (Real.besselJ ν (2 * π * r * y) : ℂ) * ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ)
        = unweightedHankel ν h (2 * π * r) * (Real.besselJ ν ((2 * π * r) * y) : ℂ) *
            ((2 * π * (r ^ (-ν) * r ^ ((n : ℝ) / 2)) : ℝ) : ℂ) := by
          push_cast
          ring
      _ = unweightedHankel ν h (2 * π * r) * (Real.besselJ ν ((2 * π * r) * y) : ℂ) *
            ((2 * π * r : ℝ) : ℂ) := by
          rw [hr_pow]
  set I : ℂ := ∫ lam in Ioi (0 : ℝ),
    unweightedHankel ν h lam * (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ)
  have hsub :
      ∫ r in Ioi (0 : ℝ),
          unweightedHankel ν h (2 * π * r) *
            (Real.besselJ ν ((2 * π * r) * y) : ℂ) * ((2 * π * r : ℝ) : ℂ) =
        (((2 * π)⁻¹ : ℝ) : ℂ) * I := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun lam : ℝ ↦ unweightedHankel ν h lam * (Real.besselJ ν (lam * y) : ℂ) * (lam : ℂ))
      0 h2pi
    simpa only [mul_zero, Complex.real_smul] using hcomp
  rw [hfx₀, hint_congr, hsub] at hinv_x₀
  have hy_ne : ((y ^ (-ν) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy _).ne'
  have hrhs : ((2 * π * y ^ (-ν) : ℝ) : ℂ) * ((((2 * π)⁻¹ : ℝ) : ℂ) * I) =
      ((y ^ (-ν) : ℝ) : ℂ) * I := by
    rw [Complex.ofReal_mul, mul_assoc, mul_left_comm ((y ^ (-ν) : ℝ) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ h2pi.ne', Complex.ofReal_one, one_mul]
  rw [show (((2 * π * y ^ (-(((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
      ((((2 * π)⁻¹ : ℝ) : ℂ) * I)) = ((y ^ (-ν) : ℝ) : ℂ) * I from hrhs] at hinv_x₀
  exact mul_left_cancel₀ hy_ne hinv_x₀.symm

end FourierHankelInversion

/-! ### Part 4: Unconditional Base Specializations and Sharpness Witnesses -/

section Witnesses

/-- **One-dimensional (`ν = -1 / 2`) cosine specialization** of `unweightedHankel`: for `lam > 0`,
`unweightedHankel (-1 / 2) h lam = √(2 / (π * lam)) * ∫ y in Ioi 0, cos(y * lam) * h y * √y`. -/
theorem unweightedHankel_fin_one_eq_cos (h : ℝ → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    unweightedHankel (-1 / 2) h lam =
      (√(2 / (π * lam)) : ℂ) *
        ∫ y in Ioi (0 : ℝ), (Real.cos (y * lam) : ℂ) * h y * (√y : ℂ) := by
  rw [unweightedHankel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [Real.besselJ_neg_one_half (mul_pos hy hlam)]
  have hsqrt : √(2 / (π * (y * lam))) * y = √(2 / (π * lam)) * √y := by
    rw [show 2 / (π * (y * lam)) = (2 / (π * lam)) * y⁻¹ by
        field_simp [Real.pi_ne_zero, hy.ne', hlam.ne'],
      Real.sqrt_mul (by positivity), mul_assoc, Real.sqrt_inv]
    have hsy : √y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hinv : (√y)⁻¹ * y = √y := by
      calc (√y)⁻¹ * y = (√y)⁻¹ * (√y * √y) := by rw [Real.mul_self_sqrt hy.le]
        _ = √y := by field_simp [hsy]
    rw [hinv]
  calc ((√(2 / (π * (y * lam))) * Real.cos (y * lam) : ℝ) : ℂ) * h y * (y : ℂ)
      = ((√(2 / (π * (y * lam))) * y : ℝ) : ℂ) * (Real.cos (y * lam) : ℂ) * h y := by
        push_cast; ring
    _ = ((√(2 / (π * lam)) * √y : ℝ) : ℂ) * (Real.cos (y * lam) : ℂ) * h y := by rw [hsqrt]
    _ = (√(2 / (π * lam)) : ℂ) * ((Real.cos (y * lam) : ℂ) * h y * (√y : ℂ)) := by
        push_cast; ring

/-- **Three-dimensional (`ν = 1 / 2`) sine specialization** of `unweightedHankel`: for `lam > 0`,
`unweightedHankel (1 / 2) h lam = √(2 / (π * lam)) * ∫ y in Ioi 0, sin(y * lam) * h y * √y`. -/
theorem unweightedHankel_fin_three_eq_sin (h : ℝ → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    unweightedHankel (1 / 2) h lam =
      (√(2 / (π * lam)) : ℂ) *
        ∫ y in Ioi (0 : ℝ), (Real.sin (y * lam) : ℂ) * h y * (√y : ℂ) := by
  rw [unweightedHankel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [Real.besselJ_one_half (mul_pos hy hlam)]
  have hsqrt : √(2 / (π * (y * lam))) * y = √(2 / (π * lam)) * √y := by
    rw [show 2 / (π * (y * lam)) = (2 / (π * lam)) * y⁻¹ by
        field_simp [Real.pi_ne_zero, hy.ne', hlam.ne'],
      Real.sqrt_mul (by positivity), mul_assoc, Real.sqrt_inv]
    have hsy : √y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hinv : (√y)⁻¹ * y = √y := by
      calc (√y)⁻¹ * y = (√y)⁻¹ * (√y * √y) := by rw [Real.mul_self_sqrt hy.le]
        _ = √y := by field_simp [hsy]
    rw [hinv]
  calc ((√(2 / (π * (y * lam))) * Real.sin (y * lam) : ℝ) : ℂ) * h y * (y : ℂ)
      = ((√(2 / (π * (y * lam))) * y : ℝ) : ℂ) * (Real.sin (y * lam) : ℂ) * h y := by
        push_cast; ring
    _ = ((√(2 / (π * lam)) * √y : ℝ) : ℂ) * (Real.sin (y * lam) : ℂ) * h y := by rw [hsqrt]
    _ = (√(2 / (π * lam)) : ℂ) * ((Real.sin (y * lam) : ℂ) * h y * (√y : ℂ)) := by
        push_cast; ring

/-- **Non-vacuity and inversion witness**: for every `1 ≤ n`, there exists a concrete
`C_c^∞((0, ∞))` bump function `h` with `h 2 = 1` whose unweighted Hankel inversion recovers
`h 2 = 1` and whose unweighted Hankel transform is not identically zero on `(0, ∞)`. -/
theorem exists_unweightedHankel_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioi 0 ∧
      h 2 = 1 ∧
      (∫ lam in Ioi (0 : ℝ),
        unweightedHankel (((n : ℝ) - 2) / 2) h lam *
          (Real.besselJ (((n : ℝ) - 2) / 2) (lam * 2) : ℂ) * (lam : ℂ) = 1) ∧
      ∃ lam : ℝ, 0 < lam ∧ unweightedHankel (((n : ℝ) - 2) / 2) h lam ≠ 0 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let h : ℝ → ℂ := fun y ↦ (b y : ℂ)
  have hh : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : HasCompactSupport h := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hIoi : tsupport h ⊆ Ioi 0 := by
    intro y hy
    have hyb : y ∈ closedBall (2 : ℝ) 1 := by
      rw [← b.tsupport_eq]
      exact tsupport_comp_subset Complex.ofReal_zero b hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hyb
    exact mem_Ioi.mpr (by linarith)
  have h2 : h 2 = 1 := by
    have hb2 : b 2 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp [h, hb2]
  have hinv : ∫ lam in Ioi (0 : ℝ),
      unweightedHankel (((n : ℝ) - 2) / 2) h lam *
        (Real.besselJ (((n : ℝ) - 2) / 2) (lam * 2) : ℂ) * (lam : ℂ) = 1 := by
    rw [← h2]
    exact integral_Ioi_unweightedHankel_mul_besselJ hn hh hsupp hIoi (by norm_num)
  have hne : ∃ lam : ℝ, 0 < lam ∧ unweightedHankel (((n : ℝ) - 2) / 2) h lam ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hzero : ∫ lam in Ioi (0 : ℝ),
        unweightedHankel (((n : ℝ) - 2) / 2) h lam *
          (Real.besselJ (((n : ℝ) - 2) / 2) (lam * 2) : ℂ) * (lam : ℂ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun lam hlam ↦ ?_
      rw [hcon lam (mem_Ioi.mp hlam), zero_mul, zero_mul]
    rw [hzero] at hinv
    exact zero_ne_one hinv
  exact ⟨h, hh, hsupp, hIoi, h2, hinv, hne⟩

/-- **Sharpness witness for `tsupport h ⊆ Ioi 0`**: there exists `h : ℝ → ℂ` with
`ContDiff ℝ ∞ h`, `HasCompactSupport h`, and `h 0 = 1` such that `radialBesselLift 3 (1 / 2) h`
is unbounded on every neighborhood of `0` and fails to be continuous at `0`. -/
theorem radialBesselLift_not_continuousAt_zero :
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ h 0 = 1 ∧
      (∀ δ > (0 : ℝ), ∀ M : ℝ, ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        M < ‖radialBesselLift 3 (1 / 2) h x‖) ∧
      ¬ ContinuousAt (radialBesselLift 3 (1 / 2) h) 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let h : ℝ → ℂ := fun y ↦ (b y : ℂ)
  have hh : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : HasCompactSupport h := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have h0 : h 0 = 1 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    simp [h, hb0]
  have hunb : ∀ δ > (0 : ℝ), ∀ M : ℝ, ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
      M < ‖radialBesselLift 3 (1 / 2) h x‖ := by
    intro δ hδ M
    let K : ℝ := max M 1 + 1
    have hK_gt1 : 1 < K := by dsimp [K]; linarith [le_max_right M 1]
    have hK_pos : 0 < K := by linarith
    let r : ℝ := min (δ / 2) (1 / (2 * K ^ 2))
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (by linarith)
    have hr_le_one : r ≤ 1 := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_one (by positivity)]
      nlinarith
    have hr_lt_inv : r < 1 / K ^ 2 := by
      refine (min_le_right _ _).trans_lt ?_
      have hdiv : 1 / (2 * K ^ 2) < 1 / K ^ 2 := by
        gcongr
        nlinarith
      exact hdiv
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 r
    have hx_norm : ‖x‖ = r := by simp [x, PiLp.norm_single, abs_of_pos hr_pos]
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hx_norm
      linarith
    have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
      rw [mem_ball_zero_iff, hx_norm]
      exact hr_lt_δ
    have hbr : b r = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hr_pos.le]
      exact hr_le_one)
    have hval : ‖radialBesselLift 3 (1 / 2) h x‖ = (√r)⁻¹ := by
      rw [radialBesselLift_of_ne_zero 3 (1 / 2) h hx_ne, hx_norm]
      simp only [h, hbr, Complex.ofReal_one, smul_eq_mul, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      rw [Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow]
    have hsqrt_lt : √r < 1 / K := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / K), div_pow, one_pow]
      exact Real.sqrt_lt_sqrt hr_pos.le hr_lt_inv
    have hK_lt : K < (√r)⁻¹ := by
      rw [← lt_inv_comm₀ (Real.sqrt_pos.mpr hr_pos) hK_pos]
      simpa only [one_div] using hsqrt_lt
    refine ⟨x, hx_ball, ?_⟩
    rw [hval]
    have hMK : M < K := by dsimp [K]; linarith [le_max_left M 1]
    exact hMK.trans hK_lt
  have hnc : ¬ ContinuousAt (radialBesselLift 3 (1 / 2) h) 0 := by
    intro hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
    obtain ⟨x, hx, hxM⟩ := hunb δ hδ 1
    have hlt := hball (by simpa [dist_zero_right] using hx)
    rw [radialBesselLift_zero, dist_zero_right] at hlt
    linarith
  exact ⟨h, hh, hsupp, h0, hunb, hnc⟩

end Witnesses

end MeasureTheory

end
