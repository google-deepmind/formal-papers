module

public import PaperLib.NumberTheory.ModularForms.BergmanKernel

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Complex
import TauCeti.NumberTheory.Modular
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Reproducing Property, Basis Expansion, and Compact Supremum Bound for the Bergman Kernel

This module establishes the reproducing-kernel formula and orthonormal-basis expansions for the
level-one weight-$k$ Bergman kernel (`PaperLib/NumberTheory/ModularForms/BergmanKernel.lean`):

1. **Cayley transform integral pullback**: biholomorphic Cayley mapping between the open unit
   disk `Metric.ball (0 : ℂ) 1` and `ℍ`, transporting Lebesgue and hyperbolic integrals cleanly
   to the unit disk and polar coordinates.
2. **Reproducing property (`PaperLib.CuspForm.peterssonInnerFd_bergmanCuspForm`)**: for $k \ge 4$,
   $w \in \mathbb{H}$, and every $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$,
   `CuspForm.peterssonInnerFd (PaperLib.CuspForm.bergmanCuspForm hk w) f =`
   `(8π / (k - 1)) * f w`.
3. **Orthonormal-basis expansions and positivity (`PaperLib.CuspForm.bergmanKernel_eq_sum`,
   `PaperLib.CuspForm.normBergmanKernel_eq_sum`,
   `PaperLib.CuspForm.normBergmanKernel_diag_nonneg`)**:
   expressing $B_k(z, -\overline{w})$ and $R_k(z, w)$ over any Petersson-orthonormal basis, and
   deducing nonnegativity on the diagonal $R_k(z, z) \ge 0$.
4. **Compact supremum bound
   (`PaperLib.CuspForm.norm_weighted_le_sqrt_normBergmanKernel_mul_peterssonNorm`,
   `PaperLib.CuspForm.norm_weighted_le_of_mem_truncatedFundamentalDomain`)**: Cauchy–Schwarz
   pointwise bound and Rudnick's $O_Y(k^{1/2}) \|f\|_2$ bound on truncated fundamental domains
   `ModularGroup.truncatedFundamentalDomain Y`.

## Main definitions

This module works with `PaperLib.CuspForm.bergmanKernel`,
`PaperLib.CuspForm.normBergmanKernel`, and `PaperLib.CuspForm.bergmanCuspForm` from
`PaperLib.NumberTheory.ModularForms.BergmanKernel` and the Petersson inner product
`CuspForm.peterssonInnerFd` on `CuspForm 𝒮ℒ (k : ℤ)`.

## Main results

* `PaperLib.CuspForm.peterssonInnerFd_bergmanCuspForm`: reproducing-kernel identity
  `peterssonInnerFd (bergmanCuspForm hk w) f = (8π / (k - 1)) * f w` for `k ≥ 4`.
* `PaperLib.CuspForm.bergmanKernel_eq_sum`, `PaperLib.CuspForm.normBergmanKernel_eq_sum`:
  expansions of `B_k(z, J • w)` and `R_k(z, w)` in any Petersson-orthonormal basis.
* `PaperLib.CuspForm.normBergmanKernel_diag_nonneg`: diagonal nonnegativity
  `0 ≤ (normBergmanKernel k z z).re`.
* `PaperLib.CuspForm.norm_weighted_le_sqrt_normBergmanKernel_mul_peterssonNorm`,
  `PaperLib.CuspForm.norm_weighted_le_of_mem_truncatedFundamentalDomain`: pointwise weighted
  Cauchy–Schwarz bound and compact supremum bound on `ModularGroup.truncatedFundamentalDomain Y`.

## References

* T. Miyake, *Modular Forms*, Springer (1989).
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Grad. Stud. Math. **17**, Amer. Math.
  Soc. (1997).
* P. Duren and A. Schuster, *Bergman Spaces*, Math. Surveys Monogr. **100**, Amer. Math. Soc.
  (2004).
* X. Ma and G. Marinescu, *Holomorphic Morse Inequalities and Bergman Kernels*, Progr. Math.
  **254**, Birkhäuser (2007).
* Bingrong Huang, Stephen Lester, Igor Wigman, Nadav Yesha, *On the supremum of random cusp
  forms*, arXiv:2508.16813 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Real Set UpperHalfPlane ModularGroup
open scoped ComplexConjugate ENNReal Manifold MatrixGroups ModularForm NNReal Topology

namespace PaperLib.CuspForm

open _root_.CuspForm

/-! ### 1. Cayley Transform and Hyperbolic Integral Pullback -/

section CayleyPullback

private def cayley (w : ℍ) (t : ℂ) : ℂ :=
  ((w : ℂ) - star (w : ℂ) * t) / (1 - t)

private def invCayley (w : ℍ) (ζ : ℂ) : ℂ :=
  (ζ - (w : ℂ)) / (ζ - star (w : ℂ))

private lemma one_sub_ne_zero_of_mem_ball {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    (1 - t : ℂ) ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at ht
  intro h
  have h1 : t = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at ht
  linarith

private lemma coe_sub_conj_ne_zero' (z w : ℍ) : (z : ℂ) - star (w : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, UpperHalfPlane.coe_im,
    Complex.zero_im, sub_neg_eq_add] at him
  linarith [z.im_pos, w.im_pos]

private lemma sub_conj_eq_two_I_mul_im (z : ℂ) :
    z - star z = 2 * Complex.I * (z.im : ℂ) := by
  rw [Complex.star_def, Complex.sub_conj]
  push_cast
  ring

private lemma cayley_eq_conj_add (w : ℍ) {t : ℂ} (ht : (1 - t : ℂ) ≠ 0) :
    cayley w t = star (w : ℂ) + ((w : ℂ) - star (w : ℂ)) * (1 - t)⁻¹ := by
  rw [cayley, div_eq_mul_inv]
  have hnum : (w : ℂ) - star (w : ℂ) * t =
      star (w : ℂ) * (1 - t) + ((w : ℂ) - star (w : ℂ)) := by ring
  rw [hnum, add_mul, mul_assoc, mul_inv_cancel₀ ht, mul_one]

private lemma sub_conj_cayley (w : ℍ) {t : ℂ} (ht : (1 - t : ℂ) ≠ 0) :
    (w : ℂ) - star (cayley w t) = (2 * Complex.I * (w.im : ℂ)) / (1 - star t) := by
  have hst : (1 - star t : ℂ) ≠ 0 := by
    simpa [map_sub, map_one] using star_ne_zero.mpr ht
  have hconj : star (cayley w t) = (star (w : ℂ) - (w : ℂ) * star t) / (1 - star t) := by
    simp only [cayley, Complex.star_def, map_div₀, map_sub, map_mul, map_one, conj_conj]
  have hwconj : (w : ℂ) - star (w : ℂ) = 2 * Complex.I * (w.im : ℂ) :=
    sub_conj_eq_two_I_mul_im (w : ℂ)
  rw [hconj, sub_div' hst, ← hwconj]
  congr 1; ring

private lemma cayley_im_eq (w : ℍ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    (cayley w t).im = w.im * (1 - ‖t‖ ^ 2) / ‖1 - t‖ ^ 2 := by
  have ht1 : (1 - t : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball ht
  have hst : (1 - star t : ℂ) ≠ 0 := by
    simpa [map_sub, map_one] using star_ne_zero.mpr ht1
  have hconj : star (cayley w t) = (star (w : ℂ) - (w : ℂ) * star t) / (1 - star t) := by
    simp only [cayley, Complex.star_def, map_div₀, map_sub, map_mul, map_one, conj_conj]
  have hwconj : (w : ℂ) - star (w : ℂ) = 2 * Complex.I * (w.im : ℂ) :=
    sub_conj_eq_two_I_mul_im (w : ℂ)
  have ht_norm : (1 : ℂ) - t * star t = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hden_norm : (1 - t) * (1 - star t) = ((‖1 - t‖ ^ 2 : ℝ) : ℂ) := by
    have hs : star (1 - t) = 1 - star t := by simp
    rw [← hs, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hdiff : cayley w t - star (cayley w t) =
      (2 * Complex.I * (w.im : ℂ) * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ)) / ((‖1 - t‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj]
    conv_lhs => rw [cayley]
    rw [div_sub_div _ _ ht1 hst, ← hden_norm]
    congr 1
    calc
      ((w : ℂ) - star (w : ℂ) * t) * (1 - star t) - (1 - t) * (star (w : ℂ) - (w : ℂ) * star t)
          = ((w : ℂ) - star (w : ℂ)) * (1 - t * star t) := by ring
      _ = 2 * Complex.I * (w.im : ℂ) * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) := by
          rw [hwconj, ht_norm]
  have h2I : cayley w t - star (cayley w t) = 2 * Complex.I * ((cayley w t).im : ℂ) :=
    sub_conj_eq_two_I_mul_im (cayley w t)
  rw [hdiff] at h2I
  have him_c : ((cayley w t).im : ℂ) =
      (((w.im * (1 - ‖t‖ ^ 2) / ‖1 - t‖ ^ 2 : ℝ) : ℂ)) := by
    have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    apply mul_left_cancel₀ hc
    rw [← h2I]
    push_cast; ring
  exact Complex.ofReal_injective him_c

private lemma cayley_mem_upperHalfPlaneSet (w : ℍ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    cayley w t ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (cayley w t).im
  rw [cayley_im_eq w ht]
  have ht1 : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have h1 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  have h2 : 0 < ‖1 - t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball ht))
  exact div_pos (mul_pos w.im_pos h1) h2

private lemma invCayley_mem_ball (w : ℍ) {ζ : ℂ} (hζ : ζ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    invCayley w ζ ∈ Metric.ball (0 : ℂ) 1 := by
  let z : ℍ := ⟨ζ, hζ⟩
  have hne : ζ - star (w : ℂ) ≠ 0 := coe_sub_conj_ne_zero' z w
  have hsq_lt : ‖ζ - (w : ℂ)‖ ^ 2 < ‖ζ - star (w : ℂ)‖ ^ 2 := by
    have heq : ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 = ‖(z : ℂ) - w‖ ^ 2 + 4 * z.im * w.im := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      ring
    have h4 : 0 < 4 * z.im * w.im := by positivity [z.im_pos, w.im_pos]
    change ‖(z : ℂ) - w‖ ^ 2 < ‖(z : ℂ) - star (w : ℂ)‖ ^ 2
    linarith
  have hlt : ‖ζ - (w : ℂ)‖ < ‖ζ - star (w : ℂ)‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt
  rw [Metric.mem_ball, dist_zero_right, invCayley, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hne)).mpr hlt

private lemma invCayley_cayley (w : ℍ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    invCayley w (cayley w t) = t := by
  have ht1 : (1 - t : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball ht
  have hwc : (w : ℂ) - star (w : ℂ) ≠ 0 := coe_sub_conj_ne_zero' w w
  rw [invCayley, cayley]
  have hnum : ((w : ℂ) - star (w : ℂ) * t) / (1 - t) - (w : ℂ) =
      t * ((w : ℂ) - star (w : ℂ)) / (1 - t) := by
    field_simp [ht1]; ring
  have hden : ((w : ℂ) - star (w : ℂ) * t) / (1 - t) - star (w : ℂ) =
      ((w : ℂ) - star (w : ℂ)) / (1 - t) := by
    field_simp [ht1]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ ht1, mul_div_cancel_right₀ _ hwc]

private lemma cayley_invCayley (w : ℍ) {ζ : ℂ} (hζ : ζ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cayley w (invCayley w ζ) = ζ := by
  let z : ℍ := ⟨ζ, hζ⟩
  have hne : ζ - star (w : ℂ) ≠ 0 := coe_sub_conj_ne_zero' z w
  have hwc : (w : ℂ) - star (w : ℂ) ≠ 0 := coe_sub_conj_ne_zero' w w
  rw [cayley, invCayley]
  have hnum : (w : ℂ) - star (w : ℂ) * ((ζ - (w : ℂ)) / (ζ - star (w : ℂ))) =
      ζ * ((w : ℂ) - star (w : ℂ)) / (ζ - star (w : ℂ)) := by
    field_simp [hne]; ring
  have hden : 1 - (ζ - (w : ℂ)) / (ζ - star (w : ℂ)) =
      ((w : ℂ) - star (w : ℂ)) / (ζ - star (w : ℂ)) := by
    field_simp [hne]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hne, mul_div_cancel_right₀ _ hwc]

private lemma image_cayley_ball (w : ℍ) :
    cayley w '' Metric.ball (0 : ℂ) 1 = UpperHalfPlane.upperHalfPlaneSet := by
  ext ζ
  refine ⟨?_, fun hζ ↦ ⟨invCayley w ζ, invCayley_mem_ball w hζ, cayley_invCayley w hζ⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact cayley_mem_upperHalfPlaneSet w ht

private lemma injOn_cayley_ball (w : ℍ) : Set.InjOn (cayley w) (Metric.ball (0 : ℂ) 1) :=
  fun _ ht₁ _ ht₂ h ↦ by
    have h1 := congrArg (invCayley w) h
    rwa [invCayley_cayley w ht₁, invCayley_cayley w ht₂] at h1

private def cayleyDeriv (w : ℍ) (t : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    ((2 * Complex.I * (w.im : ℂ)) / (1 - t) ^ 2)).restrictScalars ℝ

private lemma hasDerivAt_cayley (w : ℍ) {t : ℂ} (ht : (1 - t : ℂ) ≠ 0) :
    HasDerivAt (cayley w) ((2 * Complex.I * (w.im : ℂ)) / (1 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun ξ : ℂ ↦ 1 - ξ) (-1) t :=
    ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun ξ : ℂ ↦ (1 - ξ)⁻¹) (-(-1) / (1 - t) ^ 2) t := h1.inv ht
  have h3 : HasDerivAt (fun ξ : ℂ ↦ star (w : ℂ) + ((w : ℂ) - star (w : ℂ)) * (1 - ξ)⁻¹)
      (((w : ℂ) - star (w : ℂ)) * (-(-1) / (1 - t) ^ 2)) t :=
    (h2.const_mul _).const_add _
  have hderiv : ((w : ℂ) - star (w : ℂ)) * (-(-1) / (1 - t) ^ 2) =
      (2 * Complex.I * (w.im : ℂ)) / (1 - t) ^ 2 := by
    rw [sub_conj_eq_two_I_mul_im (w : ℂ), UpperHalfPlane.coe_im w]; ring
  rw [hderiv] at h3
  have hev : cayley w =ᶠ[𝓝 t]
      fun ξ : ℂ ↦ star (w : ℂ) + ((w : ℂ) - star (w : ℂ)) * (1 - ξ)⁻¹ := by
    have hne : ∀ᶠ ξ in 𝓝 t, (1 - ξ : ℂ) ≠ 0 :=
      (continuousAt_const.sub continuousAt_id).eventually_ne ht
    filter_upwards [hne] with ξ hξ
    exact cayley_eq_conj_add w hξ
  exact h3.congr_of_eventuallyEq hev

private lemma hasFDerivWithinAt_cayley (w : ℍ) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivWithinAt (cayley w) (cayleyDeriv w t) (Metric.ball (0 : ℂ) 1) t :=
  ((hasDerivAt_cayley w (one_sub_ne_zero_of_mem_ball ht)).hasFDerivAt.restrictScalars
    ℝ).hasFDerivWithinAt

private lemma abs_det_cayleyDeriv (w : ℍ) (t : ℂ) :
    |(cayleyDeriv w t).det| = 4 * w.im ^ 2 / ‖1 - t‖ ^ 4 := by
  have hdet : (cayleyDeriv w t).det =
      Complex.normSq ((2 * Complex.I * (w.im : ℂ)) / (1 - t) ^ 2) := by
    change LinearMap.det (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      ((2 * Complex.I * (w.im : ℂ)) / (1 - t) ^ 2)).toLinearMap).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars]
    simp [Algebra.norm_complex_apply]
  rw [hdet, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, Complex.normSq_ofNat,
    map_pow, Complex.normSq_eq_norm_sq]
  ring

private lemma differentiableOn_cayley (w : ℍ) :
    DifferentiableOn ℂ (cayley w) (Metric.ball (0 : ℂ) 1) := fun _ ht ↦
  (hasDerivAt_cayley w (one_sub_ne_zero_of_mem_ball ht)).differentiableAt.differentiableWithinAt

private lemma range_upperHalfPlane_coe :
    Set.range (UpperHalfPlane.coe : ℍ → ℂ) = UpperHalfPlane.upperHalfPlaneSet := by
  ext ζ
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.im_pos, fun hζ ↦ ⟨⟨ζ, hζ⟩, rfl⟩⟩

private def upperHalfPlaneDensity (z : ℍ) : ℝ≥0 :=
  (1 / NNReal.mk z.im z.im_pos.le) ^ 2

private lemma measurable_upperHalfPlaneDensity : Measurable upperHalfPlaneDensity := by
  refine Measurable.pow_const (.div measurable_const ?_) 2
  have h : (fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le) = fun z : ℍ ↦ Real.toNNReal z.im :=
    funext fun z ↦ NNReal.coe_inj.mp (Real.coe_toNNReal z.im z.im_pos.le).symm
  rw [h]
  exact UpperHalfPlane.continuous_im.measurable.real_toNNReal

private lemma upperHalfPlaneDensity_coe (z : ℍ) :
    (upperHalfPlaneDensity z : ℝ) = z.im ^ (-2 : ℝ) := by
  have him : 0 < z.im := z.im_pos
  simp [upperHalfPlaneDensity, Real.rpow_neg him.le, div_eq_mul_inv]

private lemma measurePreserving_upperHalfPlane_coe :
    MeasurePreserving UpperHalfPlane.coe (Measure.comap UpperHalfPlane.coe (volume : Measure ℂ))
      ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet) := by
  refine ⟨UpperHalfPlane.measurable_coe, ?_⟩
  rw [UpperHalfPlane.measurableEmbedding_coe.map_comap, range_upperHalfPlane_coe]

private lemma integrable_upperHalfPlane_iff_ball {G : ℍ → ℂ} (w : ℍ) :
    Integrable G (volume : Measure ℍ) ↔
      IntegrableOn
        (fun t : ℂ ↦ (4 * w.im ^ 2 / ‖1 - t‖ ^ 4) •
          (((cayley w t).im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex (cayley w t))))
        (Metric.ball (0 : ℂ) 1) (volume : Measure ℂ) := by
  rw [UpperHalfPlane.volume_def]
  change Integrable G ((Measure.comap UpperHalfPlane.coe volume).withDensity
      (fun z ↦ (upperHalfPlaneDensity z : ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul measurable_upperHalfPlaneDensity]
  have h1 : Integrable (fun z : ℍ ↦ upperHalfPlaneDensity z • G z)
      (Measure.comap UpperHalfPlane.coe volume) ↔
      IntegrableOn (fun ζ : ℂ ↦ (ζ.im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex ζ))
        UpperHalfPlane.upperHalfPlaneSet (volume : Measure ℂ) := by
    have h2 := measurePreserving_upperHalfPlane_coe.integrableOn_comp_preimage
      UpperHalfPlane.measurableEmbedding_coe
      (f := fun ζ : ℂ ↦ (ζ.im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex ζ)) (s := Set.univ)
    rw [Set.preimage_univ, integrableOn_univ, integrableOn_univ] at h2
    have hcongr : Integrable (fun z : ℍ ↦ upperHalfPlaneDensity z • G z)
        (Measure.comap UpperHalfPlane.coe volume) ↔
        Integrable ((fun ζ : ℂ ↦ (ζ.im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex ζ)) ∘
          UpperHalfPlane.coe) (Measure.comap UpperHalfPlane.coe volume) := by
      refine integrable_congr (ae_of_all _ fun z ↦ ?_)
      have hof : UpperHalfPlane.ofComplex (z : ℂ) = z := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
      dsimp only
      rw [Function.comp_apply, hof, UpperHalfPlane.coe_im, ← upperHalfPlaneDensity_coe,
        NNReal.smul_def]
    exact hcongr.trans h2
  rw [h1, ← image_cayley_ball w, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume measurableSet_ball (fun t ht ↦ hasFDerivWithinAt_cayley w ht) (injOn_cayley_ball w)]
  refine integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_ball
  rw [abs_det_cayleyDeriv w t]

private lemma integral_upperHalfPlane_eq_integral_ball {G : ℍ → ℂ} (w : ℍ) :
    ∫ z : ℍ, G z ∂(volume : Measure ℍ) =
      ∫ t in Metric.ball (0 : ℂ) 1,
        (4 * w.im ^ 2 / ‖1 - t‖ ^ 4) •
          (((cayley w t).im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex (cayley w t)))
        ∂(volume : Measure ℂ) := by
  rw [UpperHalfPlane.volume_def]
  change ∫ z : ℍ, G z ∂((Measure.comap UpperHalfPlane.coe volume).withDensity
      (fun z ↦ (upperHalfPlaneDensity z : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul measurable_upperHalfPlaneDensity]
  have h1 : ∫ z : ℍ, upperHalfPlaneDensity z • G z
      ∂(Measure.comap UpperHalfPlane.coe volume) =
      ∫ ζ in UpperHalfPlane.upperHalfPlaneSet,
        (ζ.im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex ζ) ∂(volume : Measure ℂ) := by
    have h2 := measurePreserving_upperHalfPlane_coe.setIntegral_preimage_emb
      UpperHalfPlane.measurableEmbedding_coe
      (fun ζ : ℂ ↦ (ζ.im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex ζ)) Set.univ
    rw [Set.preimage_univ, setIntegral_univ, setIntegral_univ] at h2
    change _ = ∫ ζ : ℂ, (ζ.im ^ (-2 : ℝ)) • G (UpperHalfPlane.ofComplex ζ)
        ∂((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet)
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hof : UpperHalfPlane.ofComplex (z : ℂ) = z := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
    dsimp only
    rw [hof, UpperHalfPlane.coe_im, ← upperHalfPlaneDensity_coe, NNReal.smul_def]
  rw [h1, ← image_cayley_ball w, integral_image_eq_integral_abs_det_fderiv_smul
    volume measurableSet_ball (fun t ht ↦ hasFDerivWithinAt_cayley w ht) (injOn_cayley_ball w)]
  refine setIntegral_congr_fun measurableSet_ball fun t _ ↦ ?_
  rw [abs_det_cayleyDeriv w t]

end CayleyPullback

/-! ### 2. Reproducing Kernel Identity `peterssonInnerFd_bergmanCuspForm` -/

section ReproducingProperty

private def bergmanIntegrand (k : ℕ) (w : ℍ) (f : ℍ → ℂ) (ζ : ℍ) : ℂ :=
  (2 * Complex.I / ((w : ℂ) - star (ζ : ℂ))) ^ k * f ζ * ((ζ.im : ℝ) : ℂ) ^ k

private lemma petersson_bergman_integrand_eq {k : ℕ} (hk : 4 ≤ k) (w z : ℍ)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    UpperHalfPlane.petersson (k : ℤ) (bergmanCuspForm hk w) f z =
      ∑' γ : SL(2, ℤ), bergmanIntegrand k w f (γ • z) := by
  have hk3 : 3 ≤ k := by omega
  have hsum := summable_bergmanFactor_pow hk3 z (UpperHalfPlane.J • w)
  rw [UpperHalfPlane.petersson, bergmanCuspForm_apply, bergmanKernel_def]
  have hts : star (∑' γ : SL(2, ℤ), bergmanFactor γ z (UpperHalfPlane.J • w) ^ k) *
      f z * ((z.im : ℝ) : ℂ) ^ (k : ℤ) =
      ∑' γ : SL(2, ℤ),
        star (bergmanFactor γ z (UpperHalfPlane.J • w) ^ k) *
          (f z * ((z.im : ℝ) : ℂ) ^ (k : ℤ)) := by
    have hs := hsum.hasSum.star.mul_right (f z * ((z.im : ℝ) : ℂ) ^ (k : ℤ))
    simpa [mul_assoc] using hs.tsum_eq.symm
  change star (∑' γ : SL(2, ℤ), bergmanFactor γ z (UpperHalfPlane.J • w) ^ k) *
      f z * ((z.im : ℝ) : ℂ) ^ (k : ℤ) = _
  rw [hts]
  refine tsum_congr fun γ ↦ ?_
  have hden0 : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have hden_star0 : star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ≠ 0 :=
    star_ne_zero.mpr hden0
  have hslash : (⇑f : ℍ → ℂ) ∣[(k : ℤ)] γ = ⇑f :=
    SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩
  have hf_smul : f z * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (k : ℤ) = f (γ • z) := by
    have hs := congrFun hslash z
    rw [ModularForm.SL_slash_apply] at hs
    have hinv : (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) *
        (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (k : ℤ) = 1 := by
      rw [← zpow_add₀ hden0, neg_add_cancel, zpow_zero]
    calc
      f z * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (k : ℤ)
          = (f (γ • z) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ))) *
              (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (k : ℤ) := by rw [hs]
      _ = f (γ • z) := by rw [mul_assoc, hinv, mul_one]
  have him_rel : (z.im : ℂ) =
      ((γ • z).im : ℂ) *
        (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z *
          star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)) := by
    have him := ModularGroup.im_smul_eq_div_normSq γ z
    have hns : (Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) : ℂ) =
        UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z *
          star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) := by
      rw [Complex.star_def, Complex.normSq_eq_conj_mul_self, mul_comm]
    have hns_ne : Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ≠ 0 :=
      (Complex.normSq_pos.mpr hden0).ne'
    have hz : z.im = (γ • z).im * Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) := by
      rw [him, div_mul_cancel₀ _ hns_ne]
    calc
      (z.im : ℂ) = ((γ • z).im : ℂ) *
          (Complex.normSq (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) : ℂ) := by
          exact_mod_cast hz
      _ = ((γ • z).im : ℂ) *
            (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z *
              star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)) := by rw [hns]
  have hstar_fac : star (bergmanFactor γ z (UpperHalfPlane.J • w)) =
      (2 * Complex.I / ((w : ℂ) - star ((γ • z : ℍ) : ℂ))) *
        (star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z))⁻¹ := by
    rw [bergmanFactor_def, UpperHalfPlane.coe_J_smul, star_mul, star_div₀, star_inv₀]
    have h2I : star (2 * Complex.I : ℂ) = -(2 * Complex.I) := by
      simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_I]; ring
    have hden_sub : star (-(conj (w : ℂ)) + ((γ • z : ℍ) : ℂ)) =
        star ((γ • z : ℍ) : ℂ) - (w : ℂ) := by
      simp only [Complex.star_def, map_add, map_neg, Complex.conj_conj]; ring
    have hneg : -(2 * Complex.I) / (star ((γ • z : ℍ) : ℂ) - (w : ℂ)) =
        2 * Complex.I / ((w : ℂ) - star ((γ • z : ℍ) : ℂ)) := by
      rw [← neg_sub (w : ℂ) (star ((γ • z : ℍ) : ℂ)), neg_div_neg_eq]
    rw [h2I, hden_sub, hneg, mul_comm]
  rw [star_pow, hstar_fac, mul_pow, zpow_natCast, him_rel, mul_pow, mul_pow]
  have hcancel : (star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z))⁻¹ ^ k *
      star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hden_star0, one_pow]
  have hf_smul' : f z * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ k = f (γ • z) := by
    simpa [zpow_natCast] using hf_smul
  calc
    ((2 * Complex.I / ((w : ℂ) - star ((γ • z : ℍ) : ℂ))) ^ k *
        (star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z))⁻¹ ^ k) *
        (f z * (((γ • z).im : ℂ) ^ k *
          (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ^ k *
            star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ k)))
        = (2 * Complex.I / ((w : ℂ) - star ((γ • z : ℍ) : ℂ))) ^ k *
            (f z * UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ^ k) *
            ((γ • z).im : ℂ) ^ k *
            ((star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z))⁻¹ ^ k *
              star (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ k) := by ring
    _ = bergmanIntegrand k w f (γ • z) := by rw [hf_smul', hcancel, mul_one]; rfl

private lemma ball_integrand_eq {k : ℕ} (hk : 4 ≤ k) (w : ℍ) (f : ℍ → ℂ) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    (4 * w.im ^ 2 / ‖1 - t‖ ^ 4) •
        (((cayley w t).im ^ (-2 : ℝ)) •
          bergmanIntegrand k w f (UpperHalfPlane.ofComplex (cayley w t))) =
      4 * (((1 - ‖t‖ ^ 2) ^ (k - 2) : ℝ) : ℂ) *
        ((1 - t)⁻¹ ^ k * f (UpperHalfPlane.ofComplex (cayley w t))) := by
  have ht1 : (1 - t : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball ht
  have hst : (1 - star t : ℂ) ≠ 0 := by
    simpa [map_sub, map_one] using star_ne_zero.mpr ht1
  have hv0 : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_ne_zero
  have hζ_uhp : cayley w t ∈ UpperHalfPlane.upperHalfPlaneSet :=
    cayley_mem_upperHalfPlaneSet w ht
  have hζ_coe : ((UpperHalfPlane.ofComplex (cayley w t) : ℍ) : ℂ) = cayley w t :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hζ_uhp)
  have hζ_im : (UpperHalfPlane.ofComplex (cayley w t)).im = (cayley w t).im := by
    rw [← UpperHalfPlane.coe_im, hζ_coe]
  have him_eq := cayley_im_eq w ht
  have him_pos : 0 < (cayley w t).im := hζ_uhp
  have hden_norm : (‖1 - t‖ ^ 2 : ℂ) = (1 - t) * (1 - star t) := by
    have hs : star (1 - t) = 1 - star t := by simp
    rw [← hs, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsub_conj := sub_conj_cayley w ht1
  have hfac : 2 * Complex.I / ((w : ℂ) - star (cayley w t)) = (1 - star t) / (w.im : ℂ) := by
    rw [hsub_conj, div_div_eq_mul_div]
    have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hc, hv0]
  have hrpow : (cayley w t).im ^ (-2 : ℝ) * (cayley w t).im ^ k =
      (cayley w t).im ^ (k - 2) := by
    have hkm2 : ((-2 : ℝ) + (k : ℝ)) = ((k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring
    rw [← Real.rpow_natCast (cayley w t).im k, ← Real.rpow_add him_pos, hkm2, Real.rpow_natCast]
  have him_pow : (cayley w t).im ^ (k - 2) =
      w.im ^ (k - 2) * (1 - ‖t‖ ^ 2) ^ (k - 2) / (‖1 - t‖ ^ 2) ^ (k - 2) := by
    rw [him_eq, div_pow, mul_pow]
  have hreal_part : (4 * w.im ^ 2 / ‖1 - t‖ ^ 4) * ((cayley w t).im ^ (k - 2)) =
      4 * (w.im ^ k * (1 - ‖t‖ ^ 2) ^ (k - 2)) / (‖1 - t‖ ^ 2) ^ k := by
    rw [him_pow]
    have hwk : w.im ^ 2 * w.im ^ (k - 2) = w.im ^ k := by
      rw [← pow_add]; congr 1; omega
    have hdk : ‖1 - t‖ ^ 4 * (‖1 - t‖ ^ 2) ^ (k - 2) = (‖1 - t‖ ^ 2) ^ k := by
      rw [show ‖1 - t‖ ^ 4 = (‖1 - t‖ ^ 2) ^ 2 by ring, ← pow_add]
      congr 1; omega
    calc
      (4 * w.im ^ 2 / ‖1 - t‖ ^ 4) *
          (w.im ^ (k - 2) * (1 - ‖t‖ ^ 2) ^ (k - 2) / (‖1 - t‖ ^ 2) ^ (k - 2))
          = 4 * ((w.im ^ 2 * w.im ^ (k - 2)) * (1 - ‖t‖ ^ 2) ^ (k - 2)) /
              (‖1 - t‖ ^ 4 * (‖1 - t‖ ^ 2) ^ (k - 2)) := by ring
      _ = 4 * (w.im ^ k * (1 - ‖t‖ ^ 2) ^ (k - 2)) / (‖1 - t‖ ^ 2) ^ k := by rw [hwk, hdk]
  rw [Complex.real_smul, Complex.real_smul, bergmanIntegrand, hζ_coe, hζ_im]
  have hre_c : ((4 * w.im ^ 2 / ‖1 - t‖ ^ 4 : ℝ) : ℂ) *
      ((((cayley w t).im ^ (-2 : ℝ) : ℝ) : ℂ) *
        ((2 * Complex.I / ((w : ℂ) - star (cayley w t))) ^ k *
          f (UpperHalfPlane.ofComplex (cayley w t)) * (((cayley w t).im : ℝ) : ℂ) ^ k)) =
      (((4 * w.im ^ 2 / ‖1 - t‖ ^ 4) *
        ((cayley w t).im ^ (-2 : ℝ) * (cayley w t).im ^ k) : ℝ) : ℂ) *
        ((2 * Complex.I / ((w : ℂ) - star (cayley w t))) ^ k *
          f (UpperHalfPlane.ofComplex (cayley w t))) := by
    push_cast; ring
  rw [hre_c, hrpow, hreal_part, hfac]
  push_cast
  rw [hden_norm, mul_pow, div_pow]
  simp only [inv_pow]
  field_simp [ht1, hst, hv0]

private lemma differentiableOn_cayley_cuspForm {k : ℕ} (w : ℍ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    DifferentiableOn ℂ (fun t : ℂ ↦ (1 - t)⁻¹ ^ k * f (UpperHalfPlane.ofComplex (cayley w t)))
      (Metric.ball (0 : ℂ) 1) := by
  have hf_diff : DifferentiableOn ℂ (fun ζ ↦ f (UpperHalfPlane.ofComplex ζ))
      UpperHalfPlane.upperHalfPlaneSet := by
    change DifferentiableOn ℂ (⇑f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
    rw [← UpperHalfPlane.mdifferentiable_iff]
    exact CuspFormClass.holo f
  have hf_comp : DifferentiableOn ℂ (fun t : ℂ ↦ f (UpperHalfPlane.ofComplex (cayley w t)))
      (Metric.ball (0 : ℂ) 1) :=
    hf_diff.comp (differentiableOn_cayley w) fun _ ht ↦ cayley_mem_upperHalfPlaneSet w ht
  have hinv_diff : DifferentiableOn ℂ (fun t : ℂ ↦ (1 - t)⁻¹ ^ k) (Metric.ball (0 : ℂ) 1) :=
    fun t ht ↦
      (((differentiableAt_const _).sub differentiableAt_id).inv
        (one_sub_ne_zero_of_mem_ball ht) |>.pow k).differentiableWithinAt
  exact hinv_diff.mul hf_comp

private lemma integrable_bergmanIntegrand {k : ℕ} (hk : 4 ≤ k) (w : ℍ)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    Integrable (bergmanIntegrand k w f) (volume : Measure ℍ) := by
  rw [integrable_upperHalfPlane_iff_ball w]
  obtain ⟨C₀, hC₀⟩ := CuspFormClass.exists_bound f
  set M : ℝ := 4 * max C₀ 0 * w.im ^ (-(k : ℝ) / 2)
  let G : ℂ → ℂ := fun t ↦
    4 * (((1 - ‖t‖ ^ 2) ^ (k - 2) : ℝ) : ℂ) *
      ((1 - t)⁻¹ ^ k * f (UpperHalfPlane.ofComplex (cayley w t)))
  have hG_cont : ContinuousOn G (Metric.ball (0 : ℂ) 1) := by
    have h1 : Continuous (fun t : ℂ ↦ ((4 : ℂ) * (((1 - ‖t‖ ^ 2) ^ (k - 2) : ℝ) : ℂ))) := by
      fun_prop
    exact h1.continuousOn.mul (differentiableOn_cayley_cuspForm w f).continuousOn
  have hG_int : IntegrableOn G (Metric.ball (0 : ℂ) 1) (volume : Measure ℂ) := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hG_cont.aestronglyMeasurable measurableSet_ball) M ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine ae_of_all _ fun t ht ↦ ?_
    have ht1 : (1 - t : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball ht
    have ht_lt : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have h1mt_pos : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
    have h1mt_le : 1 - ‖t‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖t‖]
    have hζ_uhp : cayley w t ∈ UpperHalfPlane.upperHalfPlaneSet :=
      cayley_mem_upperHalfPlaneSet w ht
    have hζ_im : (UpperHalfPlane.ofComplex (cayley w t)).im = (cayley w t).im := by
      rw [← UpperHalfPlane.coe_im,
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hζ_uhp)]
    have hf_bd : ‖f (UpperHalfPlane.ofComplex (cayley w t))‖ ≤
        max C₀ 0 * (cayley w t).im ^ (-(k : ℝ) / 2) := by
      have hz := hC₀ (UpperHalfPlane.ofComplex (cayley w t))
      have hpow_pos : 0 < (cayley w t).im ^ (-(k : ℝ) / 2) :=
        Real.rpow_pos_of_pos hζ_uhp _
      calc
        ‖f (UpperHalfPlane.ofComplex (cayley w t))‖
            ≤ C₀ / (UpperHalfPlane.ofComplex (cayley w t)).im ^ (((k : ℤ) : ℝ) / 2) := hz
        _ = C₀ * (cayley w t).im ^ (-(k : ℝ) / 2) := by
            rw [hζ_im, div_eq_mul_inv, ← Real.rpow_neg hζ_uhp.le, neg_div]
            simp
        _ ≤ max C₀ 0 * (cayley w t).im ^ (-(k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos.le
    have him_rpow : (cayley w t).im ^ (-(k : ℝ) / 2) =
        w.im ^ (-(k : ℝ) / 2) * (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2) * ‖1 - t‖ ^ k := by
      have hnorm_pos : 0 < ‖1 - t‖ := norm_pos_iff.mpr ht1
      rw [cayley_im_eq w ht, Real.div_rpow (mul_pos w.im_pos h1mt_pos).le (sq_nonneg _),
        Real.mul_rpow w.im_pos.le h1mt_pos.le, ← Real.rpow_natCast ‖1 - t‖ 2,
        ← Real.rpow_mul hnorm_pos.le,
        show (2 : ℕ) * (-(k : ℝ) / 2) = -(k : ℝ) by norm_num; ring,
        Real.rpow_neg hnorm_pos.le, div_inv_eq_mul, Real.rpow_natCast]
    have hpow_le : (1 - ‖t‖ ^ 2) ^ (k - 2) * (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ 1 := by
      have hexp_nn : 0 ≤ (k : ℝ) / 2 - 2 := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hadd : ((k - 2 : ℕ) : ℝ) + (-(k : ℝ) / 2) = (k : ℝ) / 2 - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring
      rw [← Real.rpow_natCast (1 - ‖t‖ ^ 2) (k - 2), ← Real.rpow_add h1mt_pos, hadd]
      exact Real.rpow_le_one h1mt_pos.le h1mt_le hexp_nn
    have hinv_cancel : ‖1 - t‖⁻¹ ^ k * ‖1 - t‖ ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht1), one_pow]
    calc
      ‖G t‖ = 4 * (1 - ‖t‖ ^ 2) ^ (k - 2) *
          (‖1 - t‖⁻¹ ^ k * ‖f (UpperHalfPlane.ofComplex (cayley w t))‖) := by
          simp only [G, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg (pow_nonneg h1mt_pos.le _)]
      _ ≤ 4 * (1 - ‖t‖ ^ 2) ^ (k - 2) *
          (‖1 - t‖⁻¹ ^ k * (max C₀ 0 * (w.im ^ (-(k : ℝ) / 2) *
            (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2) * ‖1 - t‖ ^ k))) := by
          gcongr
          exact hf_bd.trans_eq (congrArg (max C₀ 0 * ·) him_rpow)
      _ = 4 * max C₀ 0 * w.im ^ (-(k : ℝ) / 2) *
          ((1 - ‖t‖ ^ 2) ^ (k - 2) * (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2)) *
          (‖1 - t‖⁻¹ ^ k * ‖1 - t‖ ^ k) := by ring
      _ ≤ M := by
          rw [hinv_cancel, mul_one]
          exact mul_le_of_le_one_right (by positivity [w.im_pos]) hpow_le
  exact hG_int.congr_fun (fun t ht ↦ (ball_integrand_eq hk w f ht).symm) measurableSet_ball

private lemma polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
  norm_cast

private lemma radial_integral_one_sub_sq_pow {k : ℕ} (hk : 2 ≤ k) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r * (1 - r ^ 2) ^ (k - 2) = 1 / (2 * ((k : ℝ) - 1)) := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkm1 : (k - 2 + 1 : ℕ) = k - 1 := by omega
  have hcont : Continuous (fun r : ℝ ↦ r * (1 - r ^ 2) ^ (k - 2)) := by fun_prop
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2) ^ (k - 1) / (2 * ((k : ℝ) - 1)))
        (r * (1 - r ^ 2) ^ (k - 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (k - 1))
        (((k - 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ (k - 1 - 1) * (-(2 * r))) r :=
      h1.pow (k - 1)
    have h3 := (h2.neg.div_const (2 * ((k : ℝ) - 1)))
    refine h3.congr_deriv ?_
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hcast, hsub]
    field_simp [hk1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hpow0 : (1 : ℝ) ^ (k - 1) = 1 := one_pow _
  have hpow1 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega : k - 1 ≠ 0)
  norm_num [hpow0, hpow1]
  field_simp [hk1]

private lemma integral_bergmanIntegrand {k : ℕ} (hk : 4 ≤ k) (w : ℍ)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    ∫ ζ : ℍ, bergmanIntegrand k w f ζ ∂(volume : Measure ℍ) =
      ((4 * Real.pi / ((k : ℝ) - 1) : ℝ) : ℂ) * f w := by
  let F : ℂ → ℂ := fun t ↦ (1 - t)⁻¹ ^ k * f (UpperHalfPlane.ofComplex (cayley w t))
  let G : ℂ → ℂ := fun t ↦ 4 * (((1 - ‖t‖ ^ 2) ^ (k - 2) : ℝ) : ℂ) * F t
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_cayley_cuspForm w f
  have hF_zero : F 0 = f w := by
    have h0 : cayley w 0 = (w : ℂ) := by simp [cayley]
    have hof : UpperHalfPlane.ofComplex (w : ℂ) = w := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos w.im_pos]
    simp [F, h0, hof]
  have h_eq1 : ∫ ζ : ℍ, bergmanIntegrand k w f ζ ∂(volume : Measure ℍ) =
      ∫ t in Metric.ball (0 : ℂ) 1, G t ∂(volume : Measure ℂ) := by
    rw [integral_upperHalfPlane_eq_integral_ball w]
    exact setIntegral_congr_fun measurableSet_ball fun t ht ↦ ball_integrand_eq hk w f ht
  have h_polar : ∫ t in Metric.ball (0 : ℂ) 1, G t ∂(volume : Measure ℂ) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • G (Complex.polarCoord.symm p) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
      rw [Complex.polarCoord_target]
      exact Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
    have hm1 : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    change ∫ p in Complex.polarCoord.target,
        p.1 • (Metric.ball (0 : ℂ) 1).indicator G (Complex.polarCoord.symm p) = _
    rw [← integral_indicator Complex.polarCoord.open_target.measurableSet, ← integral_indicator hm1]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hp_tgt : p ∈ Complex.polarCoord.target := hsub hp
      have hball_mem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
      rw [Set.indicator_of_mem hp_tgt, Set.indicator_of_mem hball_mem, Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      by_cases hp_tgt : p ∈ Complex.polarCoord.target
      · have hr_ge : 1 ≤ p.1 := by
          have := hp_tgt.2
          by_contra hlt
          push Not at hlt
          exact hp ⟨⟨hp_tgt.1, hlt⟩, this⟩
        have hnot_ball : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp_tgt.1]
          linarith
        rw [Set.indicator_of_mem hp_tgt, Set.indicator_of_notMem hnot_ball, smul_zero]
      · rw [Set.indicator_of_notMem hp_tgt]
  have hprod_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • G (Complex.polarCoord.symm p))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume : Measure (ℝ × ℝ)) := by
    obtain ⟨C₀, hC₀⟩ := CuspFormClass.exists_bound f
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • G (Complex.polarCoord.symm p))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have hG_cont : ContinuousOn G (Metric.ball (0 : ℂ) 1) := by
        have h1 : Continuous (fun t : ℂ ↦
            ((4 : ℂ) * (((1 - ‖t‖ ^ 2) ^ (k - 2) : ℝ) : ℂ))) := by fun_prop
        exact h1.continuousOn.mul hF_diff.continuousOn
      have hc_symm : Continuous Complex.polarCoord.symm := by
        have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
            fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
          funext Complex.polarCoord_symm_apply
        rw [heq]
        fun_prop
      refine continuous_fst.continuousOn.smul
        (hG_cont.comp hc_symm.continuousOn fun p hp ↦ ?_)
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    have hmeas_dom : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hvol_lt : (volume : Measure (ℝ × ℝ))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hvol_lt (hcont_on.aestronglyMeasurable hmeas_dom)
      (4 * max C₀ 0 * w.im ^ (-(k : ℝ) / 2)) ?_
    rw [ae_restrict_iff' hmeas_dom]
    refine ae_of_all _ fun p hp ↦ ?_
    have hball_mem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    have hbd_G : ‖G (Complex.polarCoord.symm p)‖ ≤ 4 * max C₀ 0 * w.im ^ (-(k : ℝ) / 2) := by
      set t := Complex.polarCoord.symm p
      have ht1 : (1 - t : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball hball_mem
      have h1mt_pos : 0 < 1 - ‖t‖ ^ 2 := by
        have hlt : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball_mem
        nlinarith [norm_nonneg t]
      have h1mt_le : 1 - ‖t‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖t‖]
      have hζ_uhp : cayley w t ∈ UpperHalfPlane.upperHalfPlaneSet :=
        cayley_mem_upperHalfPlaneSet w hball_mem
      have hζ_im : (UpperHalfPlane.ofComplex (cayley w t)).im = (cayley w t).im := by
        rw [← UpperHalfPlane.coe_im,
          congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hζ_uhp)]
      have hf_bd : ‖f (UpperHalfPlane.ofComplex (cayley w t))‖ ≤
          max C₀ 0 * (cayley w t).im ^ (-(k : ℝ) / 2) := by
        have hz := hC₀ (UpperHalfPlane.ofComplex (cayley w t))
        have hpow_pos : 0 < (cayley w t).im ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos hζ_uhp _
        calc
          ‖f (UpperHalfPlane.ofComplex (cayley w t))‖
              ≤ C₀ / (UpperHalfPlane.ofComplex (cayley w t)).im ^ (((k : ℤ) : ℝ) / 2) := hz
          _ = C₀ * (cayley w t).im ^ (-(k : ℝ) / 2) := by
              rw [hζ_im, div_eq_mul_inv, ← Real.rpow_neg hζ_uhp.le, neg_div]
              simp
          _ ≤ max C₀ 0 * (cayley w t).im ^ (-(k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos.le
      have him_rpow : (cayley w t).im ^ (-(k : ℝ) / 2) =
          w.im ^ (-(k : ℝ) / 2) * (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2) * ‖1 - t‖ ^ k := by
        have hnorm_pos : 0 < ‖1 - t‖ := norm_pos_iff.mpr ht1
        rw [cayley_im_eq w hball_mem,
          Real.div_rpow (mul_pos w.im_pos h1mt_pos).le (sq_nonneg _),
          Real.mul_rpow w.im_pos.le h1mt_pos.le, ← Real.rpow_natCast ‖1 - t‖ 2,
          ← Real.rpow_mul hnorm_pos.le,
          show (2 : ℕ) * (-(k : ℝ) / 2) = -(k : ℝ) by norm_num; ring,
          Real.rpow_neg hnorm_pos.le, div_inv_eq_mul, Real.rpow_natCast]
      have hpow_le : (1 - ‖t‖ ^ 2) ^ (k - 2) * (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ 1 := by
        have hexp_nn : 0 ≤ (k : ℝ) / 2 - 2 := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hadd : ((k - 2 : ℕ) : ℝ) + (-(k : ℝ) / 2) = (k : ℝ) / 2 - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring
        rw [← Real.rpow_natCast (1 - ‖t‖ ^ 2) (k - 2), ← Real.rpow_add h1mt_pos, hadd]
        exact Real.rpow_le_one h1mt_pos.le h1mt_le hexp_nn
      have hinv_cancel : ‖1 - t‖⁻¹ ^ k * ‖1 - t‖ ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht1), one_pow]
      calc
        ‖G t‖ = 4 * (1 - ‖t‖ ^ 2) ^ (k - 2) *
            (‖1 - t‖⁻¹ ^ k * ‖f (UpperHalfPlane.ofComplex (cayley w t))‖) := by
            simp only [G, F, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (pow_nonneg h1mt_pos.le _)]
        _ ≤ 4 * (1 - ‖t‖ ^ 2) ^ (k - 2) *
            (‖1 - t‖⁻¹ ^ k * (max C₀ 0 * (w.im ^ (-(k : ℝ) / 2) *
              (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2) * ‖1 - t‖ ^ k))) := by
            gcongr
            exact hf_bd.trans_eq (congrArg (max C₀ 0 * ·) him_rpow)
        _ = 4 * max C₀ 0 * w.im ^ (-(k : ℝ) / 2) *
            ((1 - ‖t‖ ^ 2) ^ (k - 2) * (1 - ‖t‖ ^ 2) ^ (-(k : ℝ) / 2)) *
            (‖1 - t‖⁻¹ ^ k * ‖1 - t‖ ^ k) := by ring
        _ ≤ 4 * max C₀ 0 * w.im ^ (-(k : ℝ) / 2) := by
            rw [hinv_cancel, mul_one]
            exact mul_le_of_le_one_right (by positivity [w.im_pos]) hpow_le
    rw [norm_smul, Real.norm_of_nonneg hp.1.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.1.2.le).trans hbd_G
  have h_fubini : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • G (Complex.polarCoord.symm p) ∂(volume : Measure (ℝ × ℝ)) =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          r • G (Complex.polarCoord.symm (r, θ)) ∂(volume : Measure ℝ) ∂(volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod] at hprod_int ⊢
    exact MeasureTheory.setIntegral_prod _ hprod_int
  have h_inner (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • G (Complex.polarCoord.symm (r, θ)) =
        (8 * Real.pi : ℂ) * (r * (1 - r ^ 2) ^ (k - 2) : ℝ) * f w := by
    have hcongr : ∀ θ, r • G (Complex.polarCoord.symm (r, θ)) =
        (r * (4 * (1 - r ^ 2) ^ (k - 2)) : ℝ) • F (circleMap 0 r θ) := fun θ ↦ by
      simp only [G, polarCoord_symm_eq_circleMap, norm_circleMap_zero, abs_of_pos hr.1]
      rw [Complex.real_smul, Complex.real_smul]
      push_cast; ring
    simp_rw [hcongr]
    rw [integral_smul]
    have hcirc_eq : ∫ θ in Set.Ioo (-Real.pi) Real.pi, F (circleMap 0 r θ) =
        ((2 * Real.pi : ℝ) : ℂ) * Real.circleAverage F 0 r := by
      have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi,
        Real.circleAverage_eq_integral_add (-Real.pi)]
      have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap 0 r (θ + -Real.pi)) =
          ∫ θ in -Real.pi..Real.pi, F (circleMap 0 r θ) := by
        have h := intervalIntegral.integral_comp_add_right
          (fun θ ↦ F (circleMap 0 r θ)) (-Real.pi) (a := 0) (b := 2 * Real.pi)
        rw [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring] at h
        exact h
      rw [Complex.real_smul, Complex.ofReal_inv, hshift]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    have havg : Real.circleAverage F 0 r = f w := by
      have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hr.1] at hz
        rw [Metric.mem_ball, dist_zero_right]
        exact hz.trans_lt hr.2
      have hdiff_cl : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) |r|) :=
        ⟨(hF_diff.mono (Metric.ball_subset_closedBall.trans hsub)),
          (hF_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub))⟩
      simpa [hF_zero] using hdiff_cl.circleAverage
    rw [hcirc_eq, havg, Complex.real_smul]
    push_cast; ring
  rw [h_eq1, h_polar, h_fubini]
  calc
    ∫ r in Set.Ioo (0 : ℝ) 1,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • G (Complex.polarCoord.symm (r, θ))
        = ∫ r in Set.Ioo (0 : ℝ) 1,
            ((8 * Real.pi : ℂ) * f w) * ((r * (1 - r ^ 2) ^ (k - 2) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          rw [h_inner r hr]; ring
    _ = ((8 * Real.pi : ℂ) * f w) *
          (((∫ r in Set.Ioo (0 : ℝ) 1, r * (1 - r ^ 2) ^ (k - 2)) : ℝ) : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal]
    _ = ((4 * Real.pi / ((k : ℝ) - 1) : ℝ) : ℂ) * f w := by
        have hk1 : ((k : ℝ) - 1) ≠ 0 := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        rw [radial_integral_one_sub_sq_pow (by omega : 2 ≤ k)]
        push_cast
        field_simp [hk1]
        ring

private lemma sl2z_neg_one_ne_one : (-1 : SL(2, ℤ)) ≠ (1 : SL(2, ℤ)) := by
  intro h
  have h00 := congrArg (fun γ : SL(2, ℤ) ↦ γ 0 0) h
  norm_num at h00

private lemma eq_out_or_neg_out (γ : SL(2, ℤ)) :
    γ = ((γ : PSL(2, ℤ)).out) ∨ γ = -((γ : PSL(2, ℤ)).out) := by
  have hmk : QuotientGroup.mk γ = QuotientGroup.mk ((γ : PSL(2, ℤ)).out) :=
    (QuotientGroup.out_eq' (γ : PSL(2, ℤ))).symm
  have hmem : γ⁻¹ * ((γ : PSL(2, ℤ)).out) ∈ Subgroup.center SL(2, ℤ) :=
    QuotientGroup.eq.mp hmk
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | h1
  · left
    have h2 : (γ : PSL(2, ℤ)).out = γ := by
      calc
        (γ : PSL(2, ℤ)).out = γ * (γ⁻¹ * (γ : PSL(2, ℤ)).out) := by
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = γ * 1 := by rw [h1]
        _ = γ := mul_one γ
    exact h2.symm
  · right
    have h2 : (γ : PSL(2, ℤ)).out = -γ := by
      calc
        (γ : PSL(2, ℤ)).out = γ * (γ⁻¹ * (γ : PSL(2, ℤ)).out) := by
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = γ * (-1) := by rw [h1]
        _ = -γ := by simp
    rw [h2, neg_neg]

private lemma psl2z_out_neg_eq_out (g : PSL(2, ℤ)) :
    ((-g.out : SL(2, ℤ)) : PSL(2, ℤ)) = g := by
  have hm : (-g.out : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * g.out := by simp
  have hc : (-1 : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) :=
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)
  have hm1 : ((-1 : SL(2, ℤ)) : PSL(2, ℤ)) = 1 :=
    (QuotientGroup.eq_one_iff (-1 : SL(2, ℤ))).mpr hc
  change QuotientGroup.mk (-g.out) = g
  rw [hm, QuotientGroup.mk_mul, show QuotientGroup.mk (-1 : SL(2, ℤ)) = 1 from hm1,
    one_mul, QuotientGroup.out_eq']

private noncomputable def psl2zSumEquivSL2Z : PSL(2, ℤ) ⊕ PSL(2, ℤ) ≃ SL(2, ℤ) where
  toFun := Sum.elim Quotient.out (fun g ↦ -g.out)
  invFun γ := if γ = (γ : PSL(2, ℤ)).out then Sum.inl (γ : PSL(2, ℤ))
    else Sum.inr (γ : PSL(2, ℤ))
  left_inv x := by
    rcases x with g | g
    · simp only [Sum.elim_inl, QuotientGroup.out_eq', ↓reduceIte]
    · have hneq : (-g.out : SL(2, ℤ)) ≠ g.out := fun h ↦ by
        have hmul := congrArg (g.out⁻¹ * ·) h
        simp only [mul_neg, inv_mul_cancel] at hmul
        exact sl2z_neg_one_ne_one hmul
      simp only [Sum.elim_inr, psl2z_out_neg_eq_out, hneq, ↓reduceIte]
  right_inv γ := by
    dsimp only
    split_ifs with heq
    · rw [Sum.elim_inl, ← heq]
    · rcases eq_out_or_neg_out γ with h | h
      · exact absurd h heq
      · rw [Sum.elim_inr, ← h]

private lemma psl2zSumEquivSL2Z_smul (s : PSL(2, ℤ) ⊕ PSL(2, ℤ)) (z : ℍ) :
    (psl2zSumEquivSL2Z s) • z = (Sum.elim id id s) • z := by
  have h1 (g : PSL(2, ℤ)) : g.out • z = g • z := by
    rw [← UpperHalfPlane.pslMk_smul g.out z]
    exact congrArg (· • z) (QuotientGroup.out_eq' g)
  rcases s with g | g
  · change Quotient.out g • z = id g • z
    rw [id_eq, h1 g]
  · change (-Quotient.out g) • z = id g • z
    rw [id_eq, ModularGroup.SL_neg_smul, h1 g]

/-- **Reproducing kernel property of the weight-`k` Bergman cusp form**: for every `k ≥ 4`,
`w : ℍ`, and `f : CuspForm 𝒮ℒ (k : ℤ)`,
`CuspForm.peterssonInnerFd (PaperLib.CuspForm.bergmanCuspForm hk w) f =`
`(8π / (k - 1)) * f w`. -/
theorem peterssonInnerFd_bergmanCuspForm {k : ℕ} (hk : 4 ≤ k) (w : ℍ)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    peterssonInnerFd (bergmanCuspForm hk w) f =
      ((8 * Real.pi / ((k : ℝ) - 1) : ℝ) : ℂ) * f w := by
  rcases Nat.even_or_odd k with _hk_even | hk_odd
  · rw [peterssonInnerFd_def, UpperHalfPlane.peterssonInner_fd_eq_fdo,
      UpperHalfPlane.peterssonInner_def]
    simp_rw [petersson_bergman_integrand_eq hk w _ f]
    have hΦ_int : Integrable (bergmanIntegrand k w f) (volume : Measure ℍ) :=
      integrable_bergmanIntegrand hk w f
    have hΦ_meas (γ : SL(2, ℤ)) :
        AEStronglyMeasurable (fun z : ℍ ↦ bergmanIntegrand k w f (γ • z))
          ((volume : Measure ℍ).restrict ModularGroup.fdo) := by
      have hcont : Continuous (bergmanIntegrand k w f) := by
        have hden : ∀ ζ : ℍ, (w : ℂ) - star (ζ : ℂ) ≠ 0 := fun ζ ↦ coe_sub_conj_ne_zero' w ζ
        have hc1 : Continuous (fun ζ : ℍ ↦
            (2 * Complex.I / ((w : ℂ) - star (ζ : ℂ))) ^ k) := by
          refine Continuous.pow (continuous_const.div ?_ hden) k
          exact continuous_const.sub (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe)
        have hc2 : Continuous (fun ζ : ℍ ↦ f ζ) := ModularFormClass.continuous f
        have hc3 : Continuous (fun ζ : ℍ ↦ ((ζ.im : ℝ) : ℂ) ^ k) :=
          (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow k
        exact (hc1.mul hc2).mul hc3
      exact (hcont.comp (continuous_const_smul (γ : GL (Fin 2) ℝ))).aestronglyMeasurable.restrict
    have hPSL := ModularGroup.isFundamentalDomain_fdo
    have hlt_top : ∫⁻ ζ : ℍ, ‖bergmanIntegrand k w f ζ‖ₑ ∂(volume : Measure ℍ) < ⊤ :=
      hΦ_int.hasFiniteIntegral
    have hlint_PSL :
        ∑' g : PSL(2, ℤ), ∫⁻ z in ModularGroup.fdo, ‖bergmanIntegrand k w f (g • z)‖ₑ ∂volume =
          ∫⁻ ζ : ℍ, ‖bergmanIntegrand k w f ζ‖ₑ ∂volume :=
      (hPSL.lintegral_eq_tsum'' fun ζ ↦ ‖bergmanIntegrand k w f ζ‖ₑ).symm
    have htsum_ne_top :
        (∑' γ : SL(2, ℤ), ∫⁻ z in ModularGroup.fdo,
          ‖bergmanIntegrand k w f (γ • z)‖ₑ ∂volume) ≠ ⊤ := by
      have hrew :
          (∑' γ : SL(2, ℤ), ∫⁻ z in ModularGroup.fdo,
            ‖bergmanIntegrand k w f (γ • z)‖ₑ ∂volume) =
          ∑' s : PSL(2, ℤ) ⊕ PSL(2, ℤ),
            ∫⁻ z in ModularGroup.fdo,
              ‖bergmanIntegrand k w f ((Sum.elim id id s) • z)‖ₑ ∂volume := by
        rw [← psl2zSumEquivSL2Z.tsum_eq]
        refine tsum_congr fun s ↦ ?_
        simp_rw [psl2zSumEquivSL2Z_smul]
      rw [hrew, (CompleteLattice.summable).tsum_sum (CompleteLattice.summable)]
      dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id_eq]
      rw [hlint_PSL, ← two_mul]
      exact ENNReal.mul_ne_top (by norm_num) hlt_top.ne
    rw [integral_tsum hΦ_meas htsum_ne_top]
    have hsum_PSL_norm :
        Summable fun g : PSL(2, ℤ) ↦
          ∫ z in ModularGroup.fdo, ‖bergmanIntegrand k w f (g • z)‖ ∂volume := by
      have hlint_eq :
          (∑' g : PSL(2, ℤ), ∫⁻ z in ModularGroup.fdo,
            ‖bergmanIntegrand k w f (g • z)‖ₑ ∂volume) ≠ ⊤ := by
        rw [hlint_PSL]; exact hlt_top.ne
      have hint_g (g : PSL(2, ℤ)) :
          IntegrableOn (fun z ↦ ‖bergmanIntegrand k w f (g • z)‖) ModularGroup.fdo volume := by
        have hcomp : IntegrableOn (bergmanIntegrand k w f)
            ((fun z : ℍ ↦ g • z) '' ModularGroup.fdo) volume :=
          hΦ_int.integrableOn
        exact (((measurePreserving_smul g volume).integrableOn_image
          (measurableEmbedding_const_smul g)).mp hcomp).norm
      let a : PSL(2, ℤ) → ℝ≥0 := fun g ↦
        ⟨∫ z in ModularGroup.fdo, ‖bergmanIntegrand k w f (g • z)‖ ∂volume,
          integral_nonneg fun _ ↦ norm_nonneg _⟩
      have hconv (g : PSL(2, ℤ)) :
          (a g : ℝ≥0∞) =
            ∫⁻ z in ModularGroup.fdo, ‖bergmanIntegrand k w f (g • z)‖ₑ ∂volume := by
        rw [← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal
          (∫ z in ModularGroup.fdo, ‖bergmanIntegrand k w f (g • z)‖ ∂volume) = _
        rw [ofReal_integral_eq_lintegral_ofReal (hint_g g)
          (ae_of_all _ fun z ↦ norm_nonneg _)]
        refine setLIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
        exact ofReal_norm (bergmanIntegrand k w f (g • z))
      have ha : Summable a :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [hconv] using hlint_eq)
      exact NNReal.summable_coe.mpr ha
    have hsum_PSL :
        Summable fun g : PSL(2, ℤ) ↦
          ∫ z in ModularGroup.fdo, bergmanIntegrand k w f (g • z) ∂volume :=
      hsum_PSL_norm.of_norm_bounded fun g ↦ norm_integral_le_integral_norm _
    have hrew_int :
        (∑' γ : SL(2, ℤ), ∫ z in ModularGroup.fdo, bergmanIntegrand k w f (γ • z) ∂volume) =
          ∑' s : PSL(2, ℤ) ⊕ PSL(2, ℤ),
            ∫ z in ModularGroup.fdo,
              bergmanIntegrand k w f ((Sum.elim id id s) • z) ∂volume := by
      rw [← psl2zSumEquivSL2Z.tsum_eq]
      refine tsum_congr fun s ↦ ?_
      simp_rw [psl2zSumEquivSL2Z_smul]
    rw [hrew_int, Summable.tsum_sum hsum_PSL hsum_PSL]
    dsimp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [← two_mul, ← hPSL.integral_eq_tsum'' (bergmanIntegrand k w f) hΦ_int,
      integral_bergmanIntegrand hk w f]
    push_cast; ring
  · have hk_odd_z : Odd (k : ℤ) := by exact_mod_cast hk_odd
    have hf0 : f = 0 := _root_.CuspForm.levelOne_odd_weight_eq_zero hk_odd_z f
    have hb0 : bergmanCuspForm hk w = 0 := by
      ext z
      rw [bergmanCuspForm_apply, bergmanKernel_eq_zero_of_odd hk_odd]
      simp
    rw [hf0, hb0, peterssonInnerFd_zero_left]
    simp

end ReproducingProperty

/-! ### 3. Orthonormal-Basis Expansions and Diagonal Positivity -/

section BasisExpansion

/-- Local Petersson norm structure on `CuspForm 𝒮ℒ k`. -/
local instance instBergmanCuspFormNormedAddCommGroup (k : ℤ) :
    NormedAddCommGroup (CuspForm 𝒮ℒ k) :=
  _root_.CuspForm.peterssonInnerCore.toNormedAddCommGroup

/-- Local Petersson inner-product space structure on `CuspForm 𝒮ℒ k`. -/
local instance instBergmanCuspFormInnerProductSpace (k : ℤ) :
    InnerProductSpace ℂ (CuspForm 𝒮ℒ k) :=
  InnerProductSpace.ofCore _root_.CuspForm.peterssonInnerCore.toCore

/-- Local finite-dimensionality instance on `CuspForm 𝒮ℒ k`. -/
local instance instBergmanCuspFormFiniteDimensional (k : ℤ) :
    FiniteDimensional ℂ (CuspForm 𝒮ℒ k) :=
  .of_injective _ _root_.CuspForm.toModularFormₗ_injective

private lemma inner_eq_peterssonInnerFd' {k : ℤ} (f g : CuspForm 𝒮ℒ k) :
    inner ℂ f g = _root_.CuspForm.peterssonInnerFd f g :=
  _root_.CuspForm.peterssonInnerCore_inner f g

/-- Orthonormal-basis expansion of the Bergman kernel `B_k(z, J • w)` for `k ≥ 4`:
`bergmanKernel k z (J • w) = (8π / (k - 1)) * ∑ i, B i z * star (B i w)`. -/
theorem bergmanKernel_eq_sum {k : ℕ} (hk : 4 ≤ k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → CuspForm 𝒮ℒ (k : ℤ))
    (hB : ∀ i j, peterssonInnerFd (B i) (B j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ))) (z w : ℍ) :
    bergmanKernel k z (UpperHalfPlane.J • w) =
      ((8 * Real.pi / ((k : ℝ) - 1) : ℝ) : ℂ) * ∑ i, B i z * star (B i w) := by
  let hon : Orthonormal ℂ B := orthonormal_iff_ite.mpr fun i j ↦ by
    simpa [inner_eq_peterssonInnerFd'] using hB i j
  let b :=
    (basisOfLinearIndependentOfCardEqFinrank' B hon.linearIndependent hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact hon)
  have hb : ⇑b = B := by
    dsimp only [b]
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hrepr : bergmanCuspForm hk w = ∑ i, peterssonInnerFd (B i) (bergmanCuspForm hk w) • B i := by
    simpa [hb, inner_eq_peterssonInnerFd'] using (b.sum_repr' (bergmanCuspForm hk w)).symm
  have heval := congrArg (fun g : CuspForm 𝒮ℒ (k : ℤ) ↦ g z) hrepr
  rw [bergmanCuspForm_apply] at heval
  have hsum_eval : (∑ i, peterssonInnerFd (B i) (bergmanCuspForm hk w) • B i) z =
      ∑ i, peterssonInnerFd (B i) (bergmanCuspForm hk w) * B i z := by
    simp
  rw [heval, hsum_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : peterssonInnerFd (B i) (bergmanCuspForm hk w) =
      ((8 * Real.pi / ((k : ℝ) - 1) : ℝ) : ℂ) * star (B i w) := by
    rw [← peterssonInnerFd_conj_symm, peterssonInnerFd_bergmanCuspForm hk w (B i),
      Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [hcoeff]; ring

/-- Orthonormal-basis expansion of the Petersson-normalized Bergman kernel `R_k(z, w)` for `k ≥ 4`.
-/
theorem normBergmanKernel_eq_sum {k : ℕ} (hk : 4 ≤ k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → CuspForm 𝒮ℒ (k : ℤ))
    (hB : ∀ i j, peterssonInnerFd (B i) (B j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ))) (z w : ℍ) :
    normBergmanKernel k z w =
      ((8 * Real.pi / ((k : ℝ) - 1) : ℝ) : ℂ) *
        ∑ i, ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * B i z *
          star (((w.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * B i w) := by
  have hz_rpow : (Real.sqrt z.im : ℝ) ^ k = z.im ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul z.im_pos.le]; congr 1; ring
  have hw_rpow : (Real.sqrt w.im : ℝ) ^ k = w.im ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul w.im_pos.le]; congr 1; ring
  have hsqrt : ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) ^ k =
      ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((w.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul z.im_pos.le, ← Complex.ofReal_pow, mul_pow, ← hz_rpow, ← hw_rpow]
    push_cast; ring
  rw [normBergmanKernel_def, bergmanKernel_eq_sum hk B hB hcard z w, hsqrt, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  ring

/-- Nonnegativity of the diagonal normalized Bergman kernel `(normBergmanKernel k z z).re ≥ 0`
for `k ≥ 4`. -/
theorem normBergmanKernel_diag_nonneg {k : ℕ} (hk : 4 ≤ k) (z : ℍ) :
    0 ≤ (normBergmanKernel k z z).re := by
  let b := stdOrthonormalBasis ℂ (CuspForm 𝒮ℒ (k : ℤ))
  have hB : ∀ i j, peterssonInnerFd (b i) (b j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [inner_eq_peterssonInnerFd'] using orthonormal_iff_ite.mp b.orthonormal i j
  have hcard : Fintype.card (Fin (Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)))) =
      Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) := Fintype.card_fin _
  have heq := normBergmanKernel_eq_sum hk b hB hcard z z
  rw [heq]
  have hsum_eq : ∑ i, ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * b i z *
        star (((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * b i z) =
      ((∑ i, ‖((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * b i z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hsum_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-! ### 4. Pointwise and Compact Supremum Bounds -/

/-- Pointwise weighted Cauchy–Schwarz bound for any level-one weight-`k` cusp form (`k ≥ 4`):
`z.im ^ (k / 2) * ‖f z‖ ≤ √(((k - 1) / (8π)) * R_k(z, z).re) * √(peterssonInnerFd f f).re`. -/
theorem norm_weighted_le_sqrt_normBergmanKernel_mul_peterssonNorm {k : ℕ} (hk : 4 ≤ k)
    (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    z.im ^ ((k : ℝ) / 2) * ‖f z‖ ≤
      Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re) *
        Real.sqrt (peterssonInnerFd f f).re := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set c : ℝ := 8 * Real.pi / ((k : ℝ) - 1)
  have hc_pos : 0 < c := by positivity
  have hcs : ‖inner ℂ (bergmanCuspForm hk z) f‖ ≤ ‖bergmanCuspForm hk z‖ * ‖f‖ :=
    norm_inner_le_norm _ _
  have hinner_f : inner ℂ (bergmanCuspForm hk z) f = (c : ℂ) * f z := by
    rw [inner_eq_peterssonInnerFd', peterssonInnerFd_bergmanCuspForm hk z f]
  have hinner_self : ‖bergmanCuspForm hk z‖ =
      Real.sqrt (c * (normBergmanKernel k z z).re / z.im ^ k) := by
    have hre : (peterssonInnerFd (bergmanCuspForm hk z) (bergmanCuspForm hk z)).re =
        c * (normBergmanKernel k z z).re / z.im ^ k := by
      have hself := peterssonInnerFd_bergmanCuspForm hk z (bergmanCuspForm hk z)
      rw [bergmanCuspForm_apply] at hself
      have hnormB : normBergmanKernel k z z =
          ((z.im ^ k : ℝ) : ℂ) * bergmanKernel k z (UpperHalfPlane.J • z) := by
        rw [normBergmanKernel_def, Real.sqrt_mul_self z.im_pos.le, Complex.ofReal_pow]
      have hz0 : (z.im ^ k : ℝ) ≠ 0 := (pow_pos z.im_pos k).ne'
      have hcre : ((c : ℂ) * bergmanKernel k z (UpperHalfPlane.J • z)).re =
          c * (normBergmanKernel k z z).re / z.im ^ k := by
        rw [hnormB]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
        field_simp [hz0]
      exact (congrArg Complex.re hself).trans hcre
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_eq_peterssonInnerFd', hre]
  have hnorm_f : ‖f‖ = Real.sqrt (peterssonInnerFd f f).re := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_eq_peterssonInnerFd']
  rw [hinner_f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hinner_self, hnorm_f]
    at hcs
  have hz_rpow : z.im ^ ((k : ℝ) / 2) = Real.sqrt (z.im ^ k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul z.im_pos.le]; congr 1; ring
  have hmul_eq :
      z.im ^ ((k : ℝ) / 2) * (Real.sqrt (c * (normBergmanKernel k z z).re / z.im ^ k) / c) =
      Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re) := by
    have hnn : 0 ≤ (normBergmanKernel k z z).re := normBergmanKernel_diag_nonneg hk z
    have hzk : Real.sqrt (z.im ^ k) ≠ 0 := Real.sqrt_ne_zero'.mpr (pow_pos z.im_pos k)
    have hsc : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
    rw [hz_rpow, Real.sqrt_div (mul_nonneg hc_pos.le hnn)]
    have h1 : Real.sqrt (c * (normBergmanKernel k z z).re) =
        Real.sqrt c * Real.sqrt (normBergmanKernel k z z).re := Real.sqrt_mul hc_pos.le _
    have h2 : Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re) =
        Real.sqrt (normBergmanKernel k z z).re / Real.sqrt c := by
      have hinv : ((k : ℝ) - 1) / (8 * Real.pi) = c⁻¹ := by simp [c]
      rw [hinv, inv_mul_eq_div, Real.sqrt_div hnn]
    rw [h1, h2]
    field_simp [hzk, hsc, hc_pos.ne']
    calc
      Real.sqrt c ^ 2 * Real.sqrt (normBergmanKernel k z z).re
          = c * Real.sqrt (normBergmanKernel k z z).re := by rw [Real.sq_sqrt hc_pos.le]
      _ = Real.sqrt (normBergmanKernel k z z).re * c := mul_comm _ _
  have hdiv : ‖f z‖ ≤ Real.sqrt (c * (normBergmanKernel k z z).re / z.im ^ k) / c *
      Real.sqrt (peterssonInnerFd f f).re := by
    have h1 := div_le_div_of_nonneg_right hcs hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne', mul_div_right_comm] at h1
    exact h1
  calc
    z.im ^ ((k : ℝ) / 2) * ‖f z‖
        ≤ z.im ^ ((k : ℝ) / 2) *
            (Real.sqrt (c * (normBergmanKernel k z z).re / z.im ^ k) / c *
              Real.sqrt (peterssonInnerFd f f).re) :=
          mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg z.im_pos.le _)
    _ = (z.im ^ ((k : ℝ) / 2) * (Real.sqrt (c * (normBergmanKernel k z z).re / z.im ^ k) / c)) *
          Real.sqrt (peterssonInnerFd f f).re := by ring
    _ = Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re) *
          Real.sqrt (peterssonInnerFd f f).re := by rw [hmul_eq]

/-- Rudnick's compact supremum bound on `ModularGroup.truncatedFundamentalDomain Y` for `k ≥ 4`:
`z.im ^ (k / 2) * ‖f z‖ ≤ 8 * √Y * √k * √(peterssonInnerFd f f).re`. -/
theorem norm_weighted_le_of_mem_truncatedFundamentalDomain {k : ℕ} (hk : 4 ≤ k) {Y : ℝ}
    (f : CuspForm 𝒮ℒ (k : ℤ)) {z : ℍ} (hz : z ∈ ModularGroup.truncatedFundamentalDomain Y) :
    z.im ^ ((k : ℝ) / 2) * ‖f z‖ ≤
      8 * Real.sqrt Y * Real.sqrt k * Real.sqrt (peterssonInnerFd f f).re := by
  have hY : 0 ≤ Y := z.im_pos.le.trans hz.2
  have hR_re : (normBergmanKernel k z z).re ≤ 1600 * Y := by
    have h1 : (normBergmanKernel k z z).re ≤ ‖normBergmanKernel k z z‖ := Complex.re_le_norm _
    have h2 := norm_normBergmanKernel_diag_le_of_mem_fd hk hz.1
    linarith [hz.2]
  have hpi : (200 : ℝ) / Real.pi ≤ 64 := by
    have hgt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hrad : ((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re ≤ 64 * Y * k := by
    have hk1 : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hR_nn : 0 ≤ (normBergmanKernel k z z).re := normBergmanKernel_diag_nonneg hk z
    calc
      ((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re
          ≤ (k : ℝ) / (8 * Real.pi) * (1600 * Y) :=
            mul_le_mul (div_le_div_of_nonneg_right hk1 (by positivity)) hR_re hR_nn (by positivity)
      _ = (200 / Real.pi) * Y * k := by ring
      _ ≤ 64 * Y * k := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hY)
            (Nat.cast_nonneg k)
          exact this
  have hsqrt_le : Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re) ≤
      8 * Real.sqrt Y * Real.sqrt k := by
    calc
      Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re)
          ≤ Real.sqrt (64 * Y * k) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt 64 * Real.sqrt Y * Real.sqrt k := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 8 * Real.sqrt Y * Real.sqrt k := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    z.im ^ ((k : ℝ) / 2) * ‖f z‖
        ≤ Real.sqrt (((k : ℝ) - 1) / (8 * Real.pi) * (normBergmanKernel k z z).re) *
            Real.sqrt (peterssonInnerFd f f).re :=
          norm_weighted_le_sqrt_normBergmanKernel_mul_peterssonNorm hk f z
    _ ≤ 8 * Real.sqrt Y * Real.sqrt k * Real.sqrt (peterssonInnerFd f f).re :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)

end BasisExpansion

end PaperLib.CuspForm

