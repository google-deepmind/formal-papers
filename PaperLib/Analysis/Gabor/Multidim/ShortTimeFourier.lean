module

public import PaperLib.Analysis.Gabor.Multidim.Basic
public import PaperLib.Analysis.Gabor.ShortTimeFourier

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Multidimensional Short-Time Fourier Transform, Moyal Orthogonality, and Weyl Irreducibility

This module develops the continuous short-time Fourier transform (STFT) on
$L^2(\mathbb{R}^d, \mathbb{C})$ (`EuclideanSpace ℝ (Fin d)`), reflection and conjugation operators
together with their Fourier and time-frequency intertwining laws, uniform continuity and phase-space
covariance of the STFT, Moyal's Plancherel and polarized orthogonality identities, the isometric
$L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d \times \mathbb{R}^d)$ STFT operator, Schur's lemma
(irreducibility of the Schrödinger representation via Weyl time-frequency shifts), a bridge at
$d = 1$ to `Gabor.stft`, and concrete $d = 2$ witnesses. All results are proved under standard Lean
axioms.

## Main declarations

- Reflection, conjugation, and intertwining (`Gabor`): `euclidReflectFun`, `euclidReflectLp`,
  `euclidConjLp`, `fourierTransform_euclidReflectLp`, `fourierTransformInv_euclidReflectLp`,
  `euclidConjLp_fourierTransform`, `fourierTransform_euclidTranslateLp`,
  `fourierTransform_euclidModulateLp`, `euclidReflectLp_euclidTranslateLp`,
  `euclidReflectLp_euclidModulateLp`, `euclidConjLp_euclidTranslateLp`,
  `euclidConjLp_euclidModulateLp`, `continuous_euclidTranslateLp`, `continuous_euclidModulateLp`,
  `tendsto_euclidModulateLp`, `continuous_euclidTimeFreqShiftLp`.
- Multidimensional STFT, uniform continuity, and covariance (`Gabor`): `euclidStftFun`,
  `euclidStft`, `euclidStft_eq_integral`, `euclidStft_toLp_eq_euclidStftFun`,
  `euclidStft_eq_fourier_mul`, linearity/conjugate-linearity, `norm_euclidStft_le`,
  `norm_euclidStft_of_lpPhaseEquiv`, `euclidStftCLM`, `hasSum_euclidStft_right`,
  `norm_euclidStft_sub_le`, `uniformContinuous_euclidStft`, `continuous_euclidStft`,
  `euclidStft_translate_modulate`, `euclidStft_modulate_translate`, `star_euclidStft`,
  `euclidStft_conj_eq`, `euclidStft_euclidConjLp`.
- Moyal's identity and $L^2$ STFT operator (`Gabor`): `memLp_euclidStft`,
  `integrable_norm_euclidStft_sq`, `integral_norm_euclidStft_sq`, `euclidStftLp`,
  `coeFn_euclidStftLp`, `norm_euclidStftLp_apply`, `integrable_euclidStft_mul_star`,
  `integral_euclidStft_mul_star`.
- Weyl irreducibility, 1D bridge, and $d = 2$ witnesses (`Gabor`):
  `exists_eq_smul_of_comm_euclidTimeFreqShiftLp`,
  `exists_unit_smul_of_unitary_comm_euclidTimeFreqShiftLp`,
  `euclidStft_lpRealEquivEuclideanFinOne`, `stft_lpRealEquivEuclideanFinOne_symm`,
  `planarUnitSquareWindowLp`, `euclidStft_planarUnitSquareWindowLp_zero_zero`,
  `integral_norm_euclidStft_planarUnitSquareWindowLp_sq`,
  `not_exists_eq_smul_euclidReflectLp_finTwo`.

References: K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001, §§1.2,
3.1–3.2; G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989, §1.3.

- `euclidReflectFun`, `euclidReflectLp`, `euclidConjLp`.
- `fourierTransform_euclidReflectLp`,
  `fourierTransformInv_euclidReflectLp`, `euclidConjLp_fourierTransform`,
  `fourierTransform_euclidTranslateLp`, `fourierTransform_euclidModulateLp`,
  `euclidReflectLp_euclidTranslateLp`, `euclidReflectLp_euclidModulateLp`,
  `euclidConjLp_euclidTranslateLp`, `euclidConjLp_euclidModulateLp`,
  `continuous_euclidTranslateLp`, `continuous_euclidModulateLp`, `tendsto_euclidModulateLp`,
  `continuous_euclidTimeFreqShiftLp`.
- `euclidStftFun`, `euclidStft`, `euclidStft_eq_integral`,
  `euclidStft_toLp_eq_euclidStftFun`, `euclidStft_eq_fourier_mul`, `euclidStftCLM`,
  `hasSum_euclidStft_right`, `norm_euclidStft_le`, `norm_euclidStft_of_lpPhaseEquiv`.
- `norm_euclidStft_sub_le`,
  `uniformContinuous_euclidStft`, `continuous_euclidStft`, `euclidStft_translate_modulate`,
  `euclidStft_modulate_translate`, `star_euclidStft`, `euclidStft_conj_eq`,
  `euclidStft_euclidConjLp`.
- `memLp_euclidStft`, `integrable_norm_euclidStft_sq`,
  `integral_norm_euclidStft_sq`, `euclidStftLp`, `coeFn_euclidStftLp`, `norm_euclidStftLp_apply`,
  `integrable_euclidStft_mul_star`, `integral_euclidStft_mul_star`.
- `exists_eq_smul_of_comm_euclidTimeFreqShiftLp`,
  `exists_unit_smul_of_unitary_comm_euclidTimeFreqShiftLp`,
  `euclidStft_lpRealEquivEuclideanFinOne`, `stft_lpRealEquivEuclideanFinOne_symm`.
- `planarUnitSquareWindowLp`,
  `euclidStft_planarUnitSquareWindowLp_zero_zero`,
  `integral_norm_euclidStft_planarUnitSquareWindowLp_sq`,
  `not_exists_eq_smul_euclidReflectLp_finTwo`.

## References

* Philipp Grohs, Lukas Liehr, *Non-uniqueness theory in sampled STFT phase retrieval*,
  arXiv:2207.05628 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace ComplexConjugate
  SchwartzMap

namespace Gabor

/-! ### 1. Reflection, Conjugation, and Fourier/Shift Intertwining -/

section ReflectionAndConjugation

variable {d : ℕ}

private lemma star_exp_inner (s x : EuclideanSpace ℝ (Fin d)) :
    star (Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Pointwise coordinate reflection `(R g)(x) = g (-x)` on `EuclideanSpace ℝ (Fin d) → ℂ`. -/
def euclidReflectFun (g : EuclideanSpace ℝ (Fin d) → ℂ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x ↦ g (-x)

theorem euclidReflectFun_def (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidReflectFun g = fun x ↦ g (-x) := by rfl

@[simp, grind =]
theorem euclidReflectFun_apply (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidReflectFun g x = g (-x) := by rfl

/-- Coordinate reflection `euclidReflectFun` is an involution. -/
@[simp, grind =]
theorem euclidReflectFun_euclidReflectFun (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    euclidReflectFun (euclidReflectFun g) = g := by
  funext x
  simp [euclidReflectFun_apply]

/-- Unitary coordinate reflection `R : L²(ℝᵈ, ℂ) ≃ₗᵢ[ℂ] L²(ℝᵈ, ℂ)` acting a.e. by `f ↦ f (-·)`. -/
def euclidReflectLp :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (.of_eq (funext fun x ↦ neg_neg x))

/-- Almost-everywhere evaluation formula for `Gabor.euclidReflectLp`. -/
theorem coeFn_euclidReflectLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidReflectLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] euclidReflectFun f := by
  simpa only [euclidReflectLp, euclidReflectFun_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (.of_eq (funext fun x ↦ neg_neg x)) f

/-- Almost-everywhere evaluation of `euclidReflectLp` on `hg.toLp g`. -/
theorem coeFn_euclidReflectLp_toLp {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume) :
    (⇑(euclidReflectLp (hg.toLp g)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclidReflectFun g :=
  (coeFn_euclidReflectLp (hg.toLp g)).trans
    ((Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp)

/-- `euclidReflectLp` is an involution on `L²(ℝᵈ, ℂ)`. -/
@[simp, grind =]
theorem euclidReflectLp_apply_apply (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidReflectLp (euclidReflectLp f) = f := Lp.ext (by
  filter_upwards [coeFn_euclidReflectLp (euclidReflectLp f),
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
      (coeFn_euclidReflectLp f)] with x h1 h2
  simp only [Function.comp_apply, euclidReflectFun_apply] at h1 h2
  rw [h1, h2, neg_neg])

/-- `euclidReflectLp` equals its own inverse unitary equivalence. -/
@[simp, grind =]
theorem euclidReflectLp_symm : (euclidReflectLp (d := d)).symm = euclidReflectLp :=
  LinearIsometryEquiv.ext fun f ↦ euclidReflectLp.injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, euclidReflectLp_apply_apply])

/-- Pointwise complex conjugation `f ↦ star f` on `L²(ℝᵈ, ℂ)`. -/
def euclidConjLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  star f

theorem euclidConjLp_def (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp f = star f := by rfl

/-- Almost-everywhere evaluation formula for `Gabor.euclidConjLp`. -/
theorem coeFn_euclidConjLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidConjLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ star (f x) :=
  Lp.coeFn_star f

/-- Almost-everywhere evaluation of `euclidConjLp` on `hg.toLp g`. -/
theorem coeFn_euclidConjLp_toLp {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : MemLp g 2 volume) :
    (⇑(euclidConjLp (hg.toLp g)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ star (g x) := by
  filter_upwards [coeFn_euclidConjLp (hg.toLp g), hg.coeFn_toLp] with x hx hg'
  rw [hx, hg']

/-- `euclidConjLp` is an involution on `L²(ℝᵈ, ℂ)`. -/
@[simp, grind =]
theorem euclidConjLp_euclidConjLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (euclidConjLp f) = f :=
  star_star f

@[simp, grind =]
theorem euclidConjLp_zero :
    euclidConjLp (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 :=
  star_zero _

/-- Additivity of `euclidConjLp`. -/
theorem euclidConjLp_add (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (f + g) = euclidConjLp f + euclidConjLp g :=
  star_add f g

/-- Subtraction preservation of `euclidConjLp`. -/
theorem euclidConjLp_sub (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (f - g) = euclidConjLp f - euclidConjLp g :=
  star_sub f g

/-- Conjugate-linearity of `euclidConjLp` with respect to complex scalars. -/
theorem euclidConjLp_smul (c : ℂ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (c • f) = star c • euclidConjLp f :=
  star_smul c f

/-- `euclidConjLp` preserves the `L²` norm. -/
@[simp, grind =]
theorem norm_euclidConjLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖euclidConjLp f‖ = ‖f‖ :=
  norm_star f

/-- Continuity of `euclidConjLp` on `L²(ℝᵈ, ℂ)`. -/
theorem continuous_euclidConjLp :
    Continuous (euclidConjLp (d := d)) :=
  continuous_star

/-- Inner-product anti-unitarity of `euclidConjLp`:
`⟪euclidConjLp f, euclidConjLp g⟫_ℂ = ⟪g, f⟫_ℂ`. -/
theorem inner_euclidConjLp_euclidConjLp
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪euclidConjLp f, euclidConjLp g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_euclidConjLp f, coeFn_euclidConjLp g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
    star_star, mul_comm]

/-- Complex conjugation and coordinate reflection commute on `L²(ℝᵈ, ℂ)`. -/
theorem euclidConjLp_euclidReflectLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (euclidReflectLp f) = euclidReflectLp (euclidConjLp f) := Lp.ext (by
  filter_upwards [coeFn_euclidConjLp (euclidReflectLp f), coeFn_euclidReflectLp f,
    coeFn_euclidReflectLp (euclidConjLp f),
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
      (coeFn_euclidConjLp f)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, euclidReflectFun_apply] at h2 h3 h4
  rw [h1, h2, h3, h4])

/-- The `L²` Fourier transform commutes with coordinate reflection `euclidReflectLp`. -/
theorem fourierTransform_euclidReflectLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidReflectLp f) =
      euclidReflectLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidReflectLp g) =
        euclidReflectLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) f (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : EuclideanSpace ℝ (Fin d) → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have href1 : Integrable (euclidReflectFun φ) volume := hφ1.comp_neg
  have href2 : MemLp (euclidReflectFun φ) 2 volume :=
    hφ2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero two_ne_zero,
    Lp.ext ((coeFn_euclidReflectLp_toLp hφ2).trans href2.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)]
  filter_upwards [href1.coeFn_fourier_toLp href2,
    coeFn_euclidReflectLp_toLp (hφ1.memLp_fourier_two hφ2)] with ξ hξ1 hξ2
  change ⇑(𝓕 (href2.toLp (euclidReflectFun φ)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ = _
  rw [hξ1, hξ2]
  simp only [Real.fourier_eq', euclidReflectFun_apply, smul_eq_mul]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [inner_neg_left, inner_neg_right, neg_neg]

/-- The inverse `L²` Fourier transform commutes with coordinate reflection `euclidReflectLp`. -/
theorem fourierTransformInv_euclidReflectLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (euclidReflectLp f) =
      euclidReflectLp ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm f) := by
  apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, fourierTransform_euclidReflectLp,
    LinearIsometryEquiv.apply_symm_apply]

/-- Conjugation–Fourier intertwining on `L²(ℝᵈ, ℂ)`:
`conj (𝓕 f) = R (𝓕 (conj f))`. -/
theorem euclidConjLp_fourierTransform
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) =
      euclidReflectLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidConjLp f)) := by
  have hcont_l : Continuous fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      euclidConjLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g) :=
    continuous_euclidConjLp.comp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).continuous
  have hcont_r : Continuous fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      euclidReflectLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidConjLp g)) :=
    euclidReflectLp.continuous.comp
      ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).continuous.comp
        continuous_euclidConjLp)
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      euclidConjLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g) =
        euclidReflectLp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidConjLp g)))
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) f (isClosed_eq hcont_l hcont_r) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : EuclideanSpace ℝ (Fin d) → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  let cφ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ star (φ x)
  have hcφ1 : Integrable cφ volume :=
    hφ1.norm.mono' (continuous_star.comp φ.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [cφ])
  have hcφ2 : MemLp cφ 2 volume :=
    hφ2.norm.mono' (continuous_star.comp φ.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [cφ])
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero two_ne_zero,
    show Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm),
    Lp.ext ((coeFn_euclidConjLp_toLp hφ2).trans hcφ2.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hcφ2.toLp cφ) =
      (hcφ1.memLp_fourier_two hcφ2).toLp (𝓕 cφ) from
      Lp.ext ((hcφ1.coeFn_fourier_toLp hcφ2).trans (hcφ1.memLp_fourier_two hcφ2).coeFn_toLp.symm)]
  filter_upwards [coeFn_euclidConjLp_toLp (hφ1.memLp_fourier_two hφ2),
    coeFn_euclidReflectLp_toLp (hcφ1.memLp_fourier_two hcφ2)] with ξ hξ1 hξ2
  rw [hξ1, hξ2]
  simp only [Real.fourier_eq', euclidReflectFun_apply, smul_eq_mul, Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [cφ]
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right,
    Complex.star_def]
  congr 2
  push_cast
  ring

/-- Fourier transform of a translation on `L²(ℝᵈ, ℂ)`: `𝓕 (T_τ f) = M_{-τ} (𝓕 f)`. -/
theorem fourierTransform_euclidTranslateLp (τ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidTranslateLp τ f) =
      euclidModulateLp (-τ) (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  simpa [euclidTimeFreqShiftLp_apply] using fourierTransform_euclidTimeFreqShiftLp τ 0 f

/-- Fourier transform of a modulation on `L²(ℝᵈ, ℂ)`: `𝓕 (M_ν f) = T_ν (𝓕 f)`. -/
theorem fourierTransform_euclidModulateLp (ν : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (euclidModulateLp ν f) =
      euclidTranslateLp ν (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  simpa [euclidTimeFreqShiftLp_apply] using fourierTransform_euclidTimeFreqShiftLp 0 ν f

/-- Intertwining of coordinate reflection with translation: `R (T_τ f) = T_{-τ} (R f)`. -/
theorem euclidReflectLp_euclidTranslateLp (τ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidReflectLp (euclidTranslateLp τ f) = euclidTranslateLp (-τ) (euclidReflectLp f) :=
  Lp.ext (by
    filter_upwards [coeFn_euclidReflectLp (euclidTranslateLp τ f),
      (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
        (coeFn_euclidTranslateLp τ f),
      coeFn_euclidTranslateLp (-τ) (euclidReflectLp f),
      (measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (-τ)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_euclidReflectLp f)] with x h1 h2 h3 h4
    simp only [Function.comp_apply, euclidReflectFun_apply, euclidTranslateFun_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, sub_neg_eq_add, neg_add_rev, add_comm, sub_eq_add_neg])

/-- Intertwining of coordinate reflection with modulation: `R (M_ν f) = M_{-ν} (R f)`. -/
theorem euclidReflectLp_euclidModulateLp (ν : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidReflectLp (euclidModulateLp ν f) = euclidModulateLp (-ν) (euclidReflectLp f) :=
  Lp.ext (by
    filter_upwards [coeFn_euclidReflectLp (euclidModulateLp ν f),
      (Measure.measurePreserving_neg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).quasiMeasurePreserving.ae_eq_comp
        (coeFn_euclidModulateLp ν f),
      coeFn_euclidModulateLp (-ν) (euclidReflectLp f),
      coeFn_euclidReflectLp f] with x h1 h2 h3 h4
    simp only [Function.comp_apply, euclidReflectFun_apply, euclidModulateFun_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, inner_neg_right, inner_neg_left])

/-- Complex conjugation commutes with translation: `conj (T_τ f) = T_τ (conj f)`. -/
theorem euclidConjLp_euclidTranslateLp (τ : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (euclidTranslateLp τ f) = euclidTranslateLp τ (euclidConjLp f) :=
  Lp.ext (by
    filter_upwards [coeFn_euclidConjLp (euclidTranslateLp τ f),
      coeFn_euclidTranslateLp τ f,
      coeFn_euclidTranslateLp τ (euclidConjLp f),
      (measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) τ).quasiMeasurePreserving.ae_eq_comp
        (coeFn_euclidConjLp f)] with x h1 h2 h3 h4
    simp only [Function.comp_apply, euclidTranslateFun_apply] at h2 h3 h4
    rw [h1, h2, h3, h4])

/-- Intertwining of complex conjugation with modulation: `conj (M_ν f) = M_{-ν} (conj f)`. -/
theorem euclidConjLp_euclidModulateLp (ν : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    euclidConjLp (euclidModulateLp ν f) = euclidModulateLp (-ν) (euclidConjLp f) :=
  Lp.ext (by
    filter_upwards [coeFn_euclidConjLp (euclidModulateLp ν f),
      coeFn_euclidModulateLp ν f,
      coeFn_euclidModulateLp (-ν) (euclidConjLp f),
      coeFn_euclidConjLp f] with x h1 h2 h3 h4
    simp only [euclidModulateFun_apply] at h2 h3
    rw [h1, h2, h3, h4, star_mul', star_exp_inner, inner_neg_left, Complex.ofReal_neg]
    congr 1; congr 1; ring)

/-- Strong continuity of `τ ↦ euclidTranslateLp τ f` on `L²(ℝᵈ, ℂ)`. -/
theorem continuous_euclidTranslateLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (fun τ : EuclideanSpace ℝ (Fin d) ↦ euclidTranslateLp τ f) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_euclidTranslateLp f) ε hε
  refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
  have hdiff : euclidTranslateLp τ f - euclidTranslateLp τ₀ f =
      euclidTranslateLp τ₀ (euclidTranslateLp (τ - τ₀) f - f) := by
    rw [map_sub, ← euclidTranslateLp_add, add_sub_cancel]
  rw [dist_eq_norm, hdiff, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
  exact hball (by simpa [dist_eq_norm] using hτ)

/-- Strong continuity of `ν ↦ euclidModulateLp ν f` on `L²(ℝᵈ, ℂ)`. -/
theorem continuous_euclidModulateLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (fun ν : EuclideanSpace ℝ (Fin d) ↦ euclidModulateLp ν f) := by
  have heq : (fun ν : EuclideanSpace ℝ (Fin d) ↦ euclidModulateLp ν f) =
      fun ν ↦ (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (euclidTranslateLp ν (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)) := by
    funext ν
    rw [← fourierTransform_euclidModulateLp, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm.continuous.comp
    (continuous_euclidTranslateLp _)

/-- Strong continuity of modulations at `0` on `L²(ℝᵈ, ℂ)`: `M_ν f → f` as `ν → 0`. -/
theorem tendsto_euclidModulateLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun ν : EuclideanSpace ℝ (Fin d) ↦ euclidModulateLp ν f) (𝓝 0) (𝓝 f) := by
  simpa using ((continuous_euclidModulateLp f).continuousAt (x := 0)).tendsto

/-- Joint strong continuity of `(x, ω) ↦ euclidTimeFreqShiftLp x ω f` on `ℝᵈ × ℝᵈ`. -/
theorem continuous_euclidTimeFreqShiftLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      euclidTimeFreqShiftLp p.1 p.2 f) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.continuousAt_iff.mp (continuous_euclidTranslateLp f).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
    Metric.continuousAt_iff.mp
      (continuous_euclidModulateLp (euclidTranslateLp p₀.1 f)).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
  have hp1 : dist p.1 p₀.1 < δ₁ := ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
  have hp2 : dist p.2 p₀.2 < δ₂ := ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
  simp only [euclidTimeFreqShiftLp_apply]
  calc dist (euclidModulateLp p.2 (euclidTranslateLp p.1 f))
        (euclidModulateLp p₀.2 (euclidTranslateLp p₀.1 f))
      = ‖euclidModulateLp p.2 (euclidTranslateLp p.1 f) -
          euclidModulateLp p₀.2 (euclidTranslateLp p₀.1 f)‖ := dist_eq_norm _ _
    _ ≤ ‖euclidModulateLp p.2 (euclidTranslateLp p.1 f) -
          euclidModulateLp p.2 (euclidTranslateLp p₀.1 f)‖ +
        ‖euclidModulateLp p.2 (euclidTranslateLp p₀.1 f) -
          euclidModulateLp p₀.2 (euclidTranslateLp p₀.1 f)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = dist (euclidTranslateLp p.1 f) (euclidTranslateLp p₀.1 f) +
        dist (euclidModulateLp p.2 (euclidTranslateLp p₀.1 f))
          (euclidModulateLp p₀.2 (euclidTranslateLp p₀.1 f)) := by
        rw [← map_sub, (euclidModulateLp p.2).norm_map, dist_eq_norm, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add (hδ₁_spec hp1) (hδ₂_spec hp2)
    _ = ε := add_halves ε

end ReflectionAndConjugation

/-! ### 2. Multidimensional Short-Time Fourier Transform, Continuity, and Covariance -/

section MultidimSTFT

variable {d : ℕ}

/-- Pointwise multidimensional short-time Fourier transform
`V_g f (x, ω) = ∫ t, f t * star (g (t - x)) * exp (-(2πi ⟪ω, t⟫_ℝ))`. -/
def euclidStftFun (g f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t : EuclideanSpace ℝ (Fin d), f t * star (g (t - x)) *
    Complex.exp (-(2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)))

theorem euclidStftFun_def (g f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStftFun g f x ω = ∫ t : EuclideanSpace ℝ (Fin d), f t * star (g (t - x)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) := by rfl

@[simp, grind =]
theorem euclidStftFun_apply (g f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStftFun g f x ω = ∫ t : EuclideanSpace ℝ (Fin d), f t * star (g (t - x)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) := by rfl

/-- Hilbert-space multidimensional short-time Fourier transform
`V_g f (x, ω) = ⟪euclidTimeFreqShiftLp x ω g, f⟫_ℂ` on `L²(ℝᵈ, ℂ)`. -/
def euclidStft (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ⟪euclidTimeFreqShiftLp x ω g, f⟫_ℂ

theorem euclidStft_def (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g f x ω = ⟪euclidTimeFreqShiftLp x ω g, f⟫_ℂ := by rfl

@[simp, grind =]
theorem euclidStft_apply (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g f x ω = ⟪euclidTimeFreqShiftLp x ω g, f⟫_ℂ := by rfl

/-- Integral representation of `Gabor.euclidStft` on `L²(ℝᵈ, ℂ)`. -/
theorem euclidStft_eq_integral (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g f x ω =
      ∫ t : EuclideanSpace ℝ (Fin d),
        (f : EuclideanSpace ℝ (Fin d) → ℂ) t *
          star ((g : EuclideanSpace ℝ (Fin d) → ℂ) (t - x)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) := by
  rw [euclidStft_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_euclidTimeFreqShiftLp x ω g] with t ht
  rw [ht, euclidTimeFreqShiftFun_apply, RCLike.inner_apply, starRingEnd_apply, star_mul',
    star_exp_inner]
  ring

/-- Bridge between `Gabor.euclidStft` on `toLp` representatives and `Gabor.euclidStftFun`. -/
theorem euclidStft_toLp_eq_euclidStftFun {g f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g 2 volume) (hf : MemLp f 2 volume) (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft (hg.toLp g) (hf.toLp f) x ω = euclidStftFun g f x ω := by
  rw [euclidStft_eq_integral, euclidStftFun_apply]
  refine integral_congr_ae ?_
  have hg_sub : (fun t : EuclideanSpace ℝ (Fin d) ↦
      (hg.toLp g : EuclideanSpace ℝ (Fin d) → ℂ) (t - x)) =ᵐ[volume] fun t ↦ g (t - x) :=
    (measurePreserving_sub_right
      (volume : Measure (EuclideanSpace ℝ (Fin d))) x).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp
  filter_upwards [hf.coeFn_toLp, hg_sub] with t hft hgt
  rw [hft, hgt]

/-- Fourier-product representation of the STFT:
`V_g f (x, ω) = 𝓕 (f · conj (T_x g)) (ω)`. -/
theorem euclidStft_eq_fourier_mul (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g f x ω =
      𝓕 (fun t : EuclideanSpace ℝ (Fin d) ↦
        (f : EuclideanSpace ℝ (Fin d) → ℂ) t *
          star ((euclidTranslateLp x g : EuclideanSpace ℝ (Fin d) → ℂ) t)) ω := by
  rw [euclidStft_apply, euclidTimeFreqShiftLp_apply, L2.inner_def, Real.fourier_eq']
  refine integral_congr_ae ?_
  filter_upwards [coeFn_euclidModulateLp ω (euclidTranslateLp x g)] with t ht
  rw [ht, euclidModulateFun_apply, RCLike.inner_apply, starRingEnd_apply, star_mul',
    star_exp_inner, smul_eq_mul, real_inner_comm t ω,
    show ↑(-2 * Real.pi * ⟪t, ω⟫_ℝ) * Complex.I =
      -(2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) by push_cast; ring]
  ring

/-- Additivity of `euclidStft` in the signal `f`. -/
theorem euclidStft_add_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g (f₁ + f₂) x ω = euclidStft g f₁ x ω + euclidStft g f₂ x ω := by
  simp only [euclidStft_apply, inner_add_right]

/-- Homogeneity of `euclidStft` in the signal `f`. -/
theorem euclidStft_smul_right (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g (c • f) x ω = c * euclidStft g f x ω := by
  simp only [euclidStft_apply, inner_smul_right]

/-- Evaluation of `euclidStft` at the zero signal. -/
@[grind =]
theorem euclidStft_zero_right (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g 0 x ω = 0 := by
  simp only [euclidStft_apply, inner_zero_right]

/-- Subtraction linearity of `euclidStft` in the signal `f`. -/
theorem euclidStft_sub_right (g f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g (f₁ - f₂) x ω = euclidStft g f₁ x ω - euclidStft g f₂ x ω := by
  simp only [euclidStft_apply, inner_sub_right]

/-- Finite-sum linearity of `euclidStft` in the signal `f`. -/
theorem euclidStft_sum_right {ι : Type*} (s : Finset ι)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (F : ι → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g (∑ i ∈ s, F i) x ω = ∑ i ∈ s, euclidStft g (F i) x ω := by
  simp only [euclidStft_apply, inner_sum]

/-- Additivity of `euclidStft` in the window `g`. -/
theorem euclidStft_add_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft (g₁ + g₂) f x ω = euclidStft g₁ f x ω + euclidStft g₂ f x ω := by
  simp only [euclidStft_apply, map_add, inner_add_left]

/-- Conjugate-homogeneity of `euclidStft` in the window `g`. -/
theorem euclidStft_smul_left (c : ℂ)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft (c • g) f x ω = star c * euclidStft g f x ω := by
  simp only [euclidStft_apply, map_smul, inner_smul_left, starRingEnd_apply]

/-- Evaluation of `euclidStft` at the zero window. -/
@[grind =]
theorem euclidStft_zero_left (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft 0 f x ω = 0 := by
  simp only [euclidStft_apply, map_zero, inner_zero_left]

/-- Subtraction linearity of `euclidStft` in the window `g`. -/
theorem euclidStft_sub_left (g₁ g₂ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft (g₁ - g₂) f x ω = euclidStft g₁ f x ω - euclidStft g₂ f x ω := by
  simp only [euclidStft_apply, map_sub, inner_sub_left]

/-- Pointwise Cauchy--Schwarz bound `‖euclidStft g f x ω‖ ≤ ‖g‖ * ‖f‖`. -/
theorem norm_euclidStft_le (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    ‖euclidStft g f x ω‖ ≤ ‖g‖ * ‖f‖ := by
  rw [euclidStft_apply]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [(euclidTimeFreqShiftLp x ω).norm_map]

/-- Global phase equivalence preserves the modulus of `euclidStft`. -/
theorem norm_euclidStft_of_lpPhaseEquiv
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hfh : LpPhaseEquiv f h)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    ‖euclidStft g f x ω‖ = ‖euclidStft g h x ω‖ := by
  rw [lpPhaseEquiv_iff] at hfh
  obtain ⟨θ, rfl⟩ := hfh
  rw [euclidStft_smul_right, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Continuous linear functional `f ↦ euclidStft g f x ω` on `L²(ℝᵈ, ℂ)`. -/
def euclidStftCLM (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] ℂ :=
  innerSL ℂ (euclidTimeFreqShiftLp x ω g)

theorem euclidStftCLM_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStftCLM g x ω = innerSL ℂ (euclidTimeFreqShiftLp x ω g) := by rfl

@[simp, grind =]
theorem euclidStftCLM_apply (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStftCLM g x ω f = euclidStft g f x ω := by rfl

/-- Unconditional series evaluation of `euclidStft` in the signal argument via `euclidStftCLM`. -/
theorem hasSum_euclidStft_right {ι : Type*}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {F : ι → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasSum F f)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun i ↦ euclidStft g (F i) x ω) (euclidStft g f x ω) := by
  simpa only [euclidStftCLM_apply] using hf.mapL (euclidStftCLM g x ω)

private lemma inner_right_linearIsometryEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ⟪x, U y⟫_ℂ = ⟪U.symm x, y⟫_ℂ := by
  rw [← U.symm.inner_map_map x (U y), U.symm_apply_apply]

/-- Translation-invariant modulus-of-continuity bound for `euclidStft` across phase space. -/
theorem norm_euclidStft_sub_le (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ‖euclidStft g f x₁ ω₁ - euclidStft g f x₂ ω₂‖ ≤
      ‖euclidTranslateLp (x₁ - x₂) g - g‖ * ‖f‖ +
        ‖g‖ * ‖euclidModulateLp (ω₂ - ω₁) f - f‖ := by
  have hsplit : euclidStft g f x₁ ω₁ - euclidStft g f x₂ ω₂ =
      ⟪euclidModulateLp ω₁ (euclidTranslateLp x₁ g - euclidTranslateLp x₂ g), f⟫_ℂ +
        ⟪euclidTranslateLp x₂ g, euclidModulateLp (-ω₁) f - euclidModulateLp (-ω₂) f⟫_ℂ := by
    simp only [euclidStft_apply, euclidTimeFreqShiftLp_apply, map_sub, inner_sub_left,
      inner_sub_right]
    have h1 := (euclidModulateLp ω₁).inner_map_eq_flip (euclidTranslateLp x₂ g) f
    have h2 := (euclidModulateLp ω₂).inner_map_eq_flip (euclidTranslateLp x₂ g) f
    rw [euclidModulateLp_symm] at h1 h2
    rw [← h1, ← h2]
    ring
  have htr : ‖euclidTranslateLp x₁ g - euclidTranslateLp x₂ g‖ =
      ‖euclidTranslateLp (x₁ - x₂) g - g‖ := by
    have heq : euclidTranslateLp x₁ g - euclidTranslateLp x₂ g =
        euclidTranslateLp x₂ (euclidTranslateLp (x₁ - x₂) g - g) := by
      rw [map_sub, ← euclidTranslateLp_add, add_sub_cancel]
    rw [heq, (euclidTranslateLp x₂).norm_map]
  have hmod : ‖euclidModulateLp (-ω₁) f - euclidModulateLp (-ω₂) f‖ =
      ‖euclidModulateLp (ω₂ - ω₁) f - f‖ := by
    have h_add : -ω₂ + (ω₂ - ω₁) = -ω₁ := by abel
    have heq : euclidModulateLp (-ω₁) f - euclidModulateLp (-ω₂) f =
        euclidModulateLp (-ω₂) (euclidModulateLp (ω₂ - ω₁) f - f) := by
      rw [map_sub, ← euclidModulateLp_add, h_add]
    rw [heq, (euclidModulateLp (-ω₂)).norm_map]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [(euclidModulateLp ω₁).norm_map, htr]
  · refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [(euclidTranslateLp x₂).norm_map, hmod]

/-- **Uniform continuity** of `(x, ω) ↦ euclidStft g f x ω` on `ℝᵈ × ℝᵈ`. -/
theorem uniformContinuous_euclidStft
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    UniformContinuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      euclidStft g f p.1 p.2) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_euclidTranslateLp g)
    (ε / (2 * (‖f‖ + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_euclidModulateLp f)
    (ε / (2 * (‖g‖ + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p₁ p₂ hp ↦ ?_⟩
  have hp1 : dist (p₁.1 - p₂.1) 0 < δ₁ := by
    simpa only [dist_zero_right, ← dist_eq_norm] using
      ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
  have hp2 : dist (p₂.2 - p₁.2) 0 < δ₂ := by
    simpa only [dist_zero_right, ← dist_eq_norm, dist_comm p₂.2 p₁.2] using
      ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
  have ht1 : ‖euclidTranslateLp (p₁.1 - p₂.1) g - g‖ < ε / (2 * (‖f‖ + 1)) := by
    simpa only [dist_eq_norm] using hb₁ hp1
  have ht2 : ‖euclidModulateLp (p₂.2 - p₁.2) f - f‖ < ε / (2 * (‖g‖ + 1)) := by
    simpa only [dist_eq_norm] using hb₂ hp2
  rw [dist_eq_norm]
  refine (norm_euclidStft_sub_le g f p₁.1 p₁.2 p₂.1 p₂.2).trans_lt ?_
  have h1 : ‖euclidTranslateLp (p₁.1 - p₂.1) g - g‖ * ‖f‖ < ε / 2 := by
    calc ‖euclidTranslateLp (p₁.1 - p₂.1) g - g‖ * ‖f‖
        ≤ ‖euclidTranslateLp (p₁.1 - p₂.1) g - g‖ * (‖f‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖f‖ + 1))) * (‖f‖ + 1) := mul_lt_mul_of_pos_right ht1 (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : ‖g‖ * ‖euclidModulateLp (p₂.2 - p₁.2) f - f‖ < ε / 2 := by
    calc ‖g‖ * ‖euclidModulateLp (p₂.2 - p₁.2) f - f‖
        ≤ (‖g‖ + 1) * ‖euclidModulateLp (p₂.2 - p₁.2) f - f‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖g‖ + 1) * (ε / (2 * (‖g‖ + 1))) := mul_lt_mul_of_pos_left ht2 (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-- Joint continuity of `(x, ω) ↦ euclidStft g f x ω` on `ℝᵈ × ℝᵈ`. -/
theorem continuous_euclidStft (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      euclidStft g f p.1 p.2) :=
  (uniformContinuous_euclidStft g f).continuous

/-- Covariance of `euclidStft` under `T_τ M_ν` on the signal:
`V_g (T_τ M_ν f) (x, ω) = exp (-(2πi ⟪τ, ω⟫_ℝ)) * V_g f (x - τ, ω - ν)`. -/
theorem euclidStft_translate_modulate
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (τ ν x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g (euclidTranslateLp τ (euclidModulateLp ν f)) x ω =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪τ, ω⟫_ℝ : ℂ))) *
        euclidStft g f (x - τ) (ω - ν) := by
  rw [euclidStft_apply, euclidTimeFreqShiftLp_apply,
    inner_right_linearIsometryEquiv (euclidTranslateLp τ), euclidTranslateLp_symm,
    inner_right_linearIsometryEquiv (euclidModulateLp ν), euclidModulateLp_symm]
  rw [euclidTranslateLp_euclidModulateLp_comm (-τ) ω (euclidTranslateLp x g),
    euclidTimeFreqShiftLp_apply, ← euclidTranslateLp_add, neg_add_eq_sub, map_smul,
    ← euclidModulateLp_add, neg_add_eq_sub, inner_smul_left, starRingEnd_apply]
  rw [inner_neg_right, Complex.ofReal_neg, mul_neg, neg_neg, star_exp_inner, real_inner_comm τ ω,
    euclidStft_apply, euclidTimeFreqShiftLp_apply]

/-- Covariance of `euclidStft` under `M_ν T_τ` on the signal:
`V_g (M_ν T_τ f) (x, ω) = exp (-(2πi ⟪τ, ω - ν⟫_ℝ)) * V_g f (x - τ, ω - ν)`. -/
theorem euclidStft_modulate_translate
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (τ ν x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft g (euclidModulateLp ν (euclidTranslateLp τ f)) x ω =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪τ, ω - ν⟫_ℝ : ℂ))) *
        euclidStft g f (x - τ) (ω - ν) := by
  have hcomm : euclidModulateLp ν (euclidTranslateLp τ f) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪ν, τ⟫_ℝ : ℂ)) •
        euclidTranslateLp τ (euclidModulateLp ν f) := by
    rw [euclidTranslateLp_euclidModulateLp_comm τ ν f, euclidTimeFreqShiftLp_apply, smul_smul,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  rw [hcomm, euclidStft_smul_right, euclidStft_translate_modulate, ← mul_assoc, ← Complex.exp_add]
  congr 1; congr 1
  rw [real_inner_comm τ ν, inner_sub_right, Complex.ofReal_sub]
  ring

/-- Window-signal swap conjugation relation:
`star (V_g f (x, ω)) = exp (2πi ⟪ω, x⟫_ℝ) * V_f g (-x, -ω)`. -/
theorem star_euclidStft (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    star (euclidStft g f x ω) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ)) * euclidStft f g (-x) (-ω) := by
  rw [euclidStft_apply, Complex.star_def, inner_conj_symm, euclidTimeFreqShiftLp_apply,
    inner_right_linearIsometryEquiv (euclidModulateLp ω), euclidModulateLp_symm,
    inner_right_linearIsometryEquiv (euclidTranslateLp x), euclidTranslateLp_symm]
  rw [euclidTranslateLp_euclidModulateLp_comm (-x) (-ω) f, inner_smul_left, starRingEnd_apply]
  have hexp : star (Complex.exp (-(2 * Real.pi * Complex.I * (⟪-ω, -x⟫_ℝ : ℂ)))) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪ω, x⟫_ℝ : ℂ)) := by
    rw [inner_neg_left, inner_neg_right, neg_neg, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hexp, euclidStft_apply]

/-- Spectrogram conjugation identity via `euclidConjLp`:
`star (V_g f (x, ω)) = V_{conj g} (conj f) (x, -ω)`. -/
theorem euclidStft_conj_eq (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    star (euclidStft g f x ω) = euclidStft (euclidConjLp g) (euclidConjLp f) x (-ω) := by
  rw [euclidStft_apply, euclidStft_apply, euclidTimeFreqShiftLp_apply, euclidTimeFreqShiftLp_apply,
    ← euclidConjLp_euclidTranslateLp, ← euclidConjLp_euclidModulateLp,
    inner_euclidConjLp_euclidConjLp, Complex.star_def, inner_conj_symm]

/-- Evaluation of `euclidStft` on conjugated window and signal. -/
theorem euclidStft_euclidConjLp (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    euclidStft (euclidConjLp g) (euclidConjLp f) x ω = star (euclidStft g f x (-ω)) := by
  rw [euclidStft_conj_eq, neg_neg]

end MultidimSTFT

/-! ### 3. Moyal's Identity, Polarized Orthogonality, and the `L²` STFT Operator -/

section MoyalAndOperator

variable {d : ℕ}

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  have h2 : eLpNorm f 2 μ = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
  have heq : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  rw [← heq, h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ := by
  have hu : MemLp (u : α → ℂ) 2 μ := Lp.memLp u
  have hint : Integrable (fun a : α ↦ ‖(u : α → ℂ) a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp hu
  have h_eq : ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq hu
    rw [show hu.toLp (u : α → ℂ) = u from Lp.ext hu.coeFn_toLp] at h1
    rw [← h1]
    refine lintegral_congr fun a ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h_eq

section PrivateMoyalHelpers

local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma integrable_norm_euclidStft_sq_schwartz (φ ψ : 𝓢(Euc, ℂ)) :
    Integrable (fun p : Euc × Euc ↦ ‖euclidStft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ ^ 2)
      (volume : Measure (Euc × Euc)) ∧
    (∫ p : Euc × Euc, ‖euclidStft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ ^ 2) =
      ‖ψ.toLp 2 volume‖ ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := by
  let gLp := φ.toLp 2 (volume : Measure Euc)
  let fLp := ψ.toLp 2 (volume : Measure Euc)
  have hg2 : MemLp (φ : Euc → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have hf2 : MemLp (ψ : Euc → ℂ) 2 volume := ψ.memLp 2 two_ne_zero volume
  have hcont : Continuous fun p : Euc × Euc ↦ ‖euclidStft gLp fLp p.1 p.2‖ ^ 2 :=
    (continuous_euclidStft gLp fLp).norm.pow 2
  have hstft_ft : ∀ x ω : Euc, euclidStft gLp fLp x ω =
      𝓕 (fun t : Euc ↦ (ψ : Euc → ℂ) t * star ((φ : Euc → ℂ) (t - x))) ω := fun x ω ↦ by
    rw [show gLp = hg2.toLp φ from φ.toLp_of_ne_zero two_ne_zero,
      show fLp = hf2.toLp ψ from ψ.toLp_of_ne_zero two_ne_zero,
      euclidStft_toLp_eq_euclidStftFun hg2 hf2, euclidStftFun_apply, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm ω t,
      show ↑(-2 * Real.pi * ⟪ω, t⟫_ℝ) * Complex.I =
        -(2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)) by push_cast; ring]
    ring
  have hslice_eq : ∀ x : Euc, ∫⁻ ω : Euc, ‖euclidStft gLp fLp x ω‖ₑ ^ (2 : ℝ) =
      ∫⁻ t : Euc, ‖(ψ : Euc → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : Euc → ℂ) (t - x)‖ₑ ^ (2 : ℝ) := fun x ↦ by
    let Φx : Euc → ℂ := fun t ↦ (ψ : Euc → ℂ) t * star ((φ : Euc → ℂ) (t - x))
    have hΦ1 : Integrable Φx volume := by
      have hφ_sub : MemLp (fun t : Euc ↦ star ((φ : Euc → ℂ) (t - x))) 2 volume :=
        (hg2.comp_measurePreserving (measurePreserving_sub_right volume x)).norm.mono'
          (continuous_star.comp
            (φ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
          (.of_forall fun t ↦ by simp)
      exact hf2.integrable_mul hφ_sub
    have hΦ2 : MemLp Φx 2 volume := by
      refine (hf2.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
        (ψ.continuous.mul (continuous_star.comp
          (φ.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      have hbd : ‖(φ : Euc → ℂ) (t - x)‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
        simpa [pow_zero, one_mul] using SchwartzMap.norm_le_seminorm ℝ φ (t - x)
      dsimp only [Φx]; rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    have hl1 : ∫⁻ ω : Euc, ‖euclidStft gLp fLp x ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ ω : Euc, ‖(Lp.fourierTransformₗᵢ Euc ℂ (hΦ2.toLp Φx) : Euc → ℂ) ω‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae ((hΦ1.coeFn_fourier_toLp hΦ2).mono fun ω hω ↦ ?_)
      dsimp only; rw [hstft_ft x ω]; exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℝ)) hω.symm
    have hl2 : ∫⁻ ω : Euc, ‖(Lp.fourierTransformₗᵢ Euc ℂ (hΦ2.toLp Φx) : Euc → ℂ) ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : Euc, ‖(hΦ2.toLp Φx : Euc → ℂ) t‖ₑ ^ (2 : ℝ) := by
      have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq
        (Lp.memLp (Lp.fourierTransformₗᵢ Euc ℂ (hΦ2.toLp Φx)))
      have h2 := lintegral_enorm_sq_eq_ofReal_norm_sq (Lp.memLp (hΦ2.toLp Φx))
      rw [show (Lp.memLp _).toLp _ = Lp.fourierTransformₗᵢ Euc ℂ (hΦ2.toLp Φx) from
        Lp.ext (Lp.memLp _).coeFn_toLp] at h1
      rw [show (Lp.memLp _).toLp _ = hΦ2.toLp Φx from Lp.ext (Lp.memLp _).coeFn_toLp] at h2
      rw [(Lp.fourierTransformₗᵢ Euc ℂ).norm_map] at h1; exact h1.trans h2.symm
    have hl3 : ∫⁻ t : Euc, ‖(hΦ2.toLp Φx : Euc → ℂ) t‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : Euc, ‖(ψ : Euc → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : Euc → ℂ) (t - x)‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae (hΦ2.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; simp
    rw [hl1, hl2, hl3]
  have hprod_lint : ∫⁻ p : Euc × Euc, ‖euclidStft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖fLp‖ ^ 2 * ‖gLp‖ ^ 2) := by
    have hmeas1 : Measurable fun p : Euc × Euc ↦ ‖euclidStft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) :=
      ((continuous_euclidStft gLp fLp).measurable.eNorm).pow_const (2 : ℝ)
    have hmeas2 : Measurable fun p : Euc × Euc ↦
        ‖(ψ : Euc → ℂ) p.2‖ₑ ^ (2 : ℝ) * ‖(φ : Euc → ℂ) (p.2 - p.1)‖ₑ ^ (2 : ℝ) :=
      ((ψ.continuous.measurable.comp measurable_snd).eNorm.pow_const 2).mul
        ((φ.continuous.measurable.comp (measurable_snd.sub measurable_fst)).eNorm.pow_const 2)
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas1.aemeasurable]; simp_rw [hslice_eq]
    rw [← lintegral_prod _ hmeas2.aemeasurable, lintegral_prod_symm _ hmeas2.aemeasurable]
    have hinner : ∀ t : Euc,
        ∫⁻ x : Euc, ‖(ψ : Euc → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : Euc → ℂ) (t - x)‖ₑ ^ (2 : ℝ) =
          ‖(ψ : Euc → ℂ) t‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖gLp‖ ^ 2) := fun t ↦ by
      have hm_sub : Measurable fun x : Euc ↦ ‖(φ : Euc → ℂ) (t - x)‖ₑ ^ (2 : ℝ) :=
        ((φ.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm).pow_const 2
      rw [lintegral_const_mul _ hm_sub]; congr 1
      have hmp := (volume : Measure Euc).measurePreserving_sub_left t
      have hcomp := hmp.lintegral_comp_emb (measurableEmbedding_subLeft t)
        (fun y : Euc ↦ ‖(φ : Euc → ℂ) y‖ₑ ^ (2 : ℝ))
      rw [hcomp, lintegral_enorm_sq_eq_ofReal_norm_sq hg2]
      rw [show hg2.toLp (φ : Euc → ℂ) = gLp from (φ.toLp_of_ne_zero two_ne_zero).symm]
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((ψ.continuous.measurable.eNorm).pow_const 2),
      lintegral_enorm_sq_eq_ofReal_norm_sq hf2, ← ENNReal.ofReal_mul (sq_nonneg _),
      show hf2.toLp (ψ : Euc → ℂ) = fLp from (ψ.toLp_of_ne_zero two_ne_zero).symm]
  have hint : Integrable (fun p : Euc × Euc ↦ ‖euclidStft gLp fLp p.1 p.2‖ ^ 2)
      (volume : Measure (Euc × Euc)) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    change ∫⁻ p : Euc × Euc, ‖‖euclidStft gLp fLp p.1 p.2‖ ^ 2‖ₑ < ⊤
    have hpt : (fun p : Euc × Euc ↦ ‖‖euclidStft gLp fLp p.1 p.2‖ ^ 2‖ₑ) =
        fun p ↦ ‖euclidStft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) := by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [hpt, hprod_lint]; exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ p : Euc × Euc, ‖euclidStft gLp fLp p.1 p.2‖ ^ 2) =
      ENNReal.ofReal (‖fLp‖ ^ 2 * ‖gLp‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), ← hprod_lint]
    refine lintegral_congr fun p ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (by positivity)).mp hofReal

private lemma memLp_euclidStft_limit
    (T : Lp ℂ 2 (volume : Measure Euc) → Euc × Euc → ℂ)
    (hsub : ∀ u v p, T (u - v) p = T u p - T v p)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ u p, ‖T u p‖ ≤ C * ‖u‖)
    (hsch : ∀ φ : 𝓢(Euc, ℂ),
      MemLp (T (φ.toLp 2 volume)) 2 (volume : Measure (Euc × Euc)) ∧
      (∫ p : Euc × Euc, ‖T (φ.toLp 2 volume) p‖ ^ 2) = C ^ 2 * ‖φ.toLp 2 volume‖ ^ 2)
    (x : Lp ℂ 2 (volume : Measure Euc)) :
    MemLp (T x) 2 (volume : Measure (Euc × Euc)) ∧
    (∫ p : Euc × Euc, ‖T x p‖ ^ 2) = C ^ 2 * ‖x‖ ^ 2 := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := Euc) (F := ℂ) (p := 2)
    (μ := (volume : Measure Euc)) ENNReal.ofNat_ne_top x
  have hex : ∀ n : ℕ, ∃ φ : 𝓢(Euc, ℂ),
      dist (φ.toLp 2 (volume : Measure Euc)) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hdense (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm]⟩
  choose φ hφ_dist using hex
  have hφ_lim : Tendsto (fun n ↦ (φ n).toLp 2 (volume : Measure Euc)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hφ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let u : ℕ → Lp ℂ 2 (volume : Measure (Euc × Euc)) :=
    fun n ↦ (hsch (φ n)).1.toLp (T ((φ n).toLp 2 volume))
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub_lp : (φ m - φ n).toLp 2 (volume : Measure Euc) =
        (φ m).toLp 2 volume - (φ n).toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_sub]; rfl
    have hm_lp : MemLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume := by
      simpa only [hsub_lp] using (hsch (φ m - φ n)).1
    have hsub_u : u m - u n = hm_lp.toLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (u m) (u n), (hsch (φ m)).1.coeFn_toLp,
        (hsch (φ n)).1.coeFn_toLp, hm_lp.coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, hsub]
    rw [dist_eq_norm, hsub_u, Lp.norm_toLp]
    have hsq_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal ^ 2 =
        C ^ 2 * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ ^ 2 := by
      rw [← Lp.norm_toLp _ hm_lp, lp_norm_sq_eq_integral_sq]
      have h_ae : (fun p ↦ ‖(hm_lp.toLp _ : Euc × Euc → ℂ) p‖ ^ 2) =ᵐ[volume]
          fun p ↦ ‖T ((φ m).toLp 2 volume - (φ n).toLp 2 volume) p‖ ^ 2 :=
        hm_lp.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]
      rw [integral_congr_ae h_ae]; simpa only [hsub_lp] using (hsch (φ m - φ n)).2
    have hnorm_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal =
        C * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ := by
      refine (sq_eq_sq₀ ENNReal.toReal_nonneg (mul_nonneg hC (norm_nonneg _))).mp ?_
      rw [hsq_eq, mul_pow]
    rw [hnorm_eq]
    calc C * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖
        ≤ (C + 1) * dist ((φ m).toLp 2 volume) ((φ n).toLp 2 volume) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_lim).exists_seq_tendsto_ae
  have hpt : ∀ p : Euc × Euc, Tendsto (fun n ↦ T ((φ n).toLp 2 volume) p) atTop (𝓝 (T x p)) :=
    fun p ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / (C + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, ← hsub]
      calc ‖T ((φ n).toLp 2 volume - x) p‖
          ≤ C * ‖(φ n).toLp 2 volume - x‖ := hbd _ _
        _ ≤ (C + 1) * dist ((φ n).toLp 2 volume) x := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hU_ae : (⇑U : Euc × Euc → ℂ) =ᵐ[volume] T x := by
    have hu_ae : ∀ k : ℕ, (⇑(u (ns k)) : Euc × Euc → ℂ) =ᵐ[volume]
        T ((φ (ns k)).toLp 2 volume) := fun k ↦ (hsch (φ (ns k))).1.coeFn_toLp
    filter_upwards [hns_ae, ae_all_iff.mpr hu_ae] with p hp hpk
    exact tendsto_nhds_unique hp (((hpt p).comp hns_mono.tendsto_atTop).congr fun k ↦ (hpk k).symm)
  refine ⟨(Lp.memLp U).ae_eq hU_ae, ?_⟩
  have heq_n : ∀ n : ℕ, ‖u n‖ ^ 2 = C ^ 2 * ‖(φ n).toLp 2 volume‖ ^ 2 := fun n ↦ by
    rw [lp_norm_sq_eq_integral_sq,
      integral_congr_ae ((hsch (φ n)).1.coeFn_toLp.mono fun p hp ↦
        congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp), (hsch (φ n)).2]
  have hnorm_U : ‖U‖ ^ 2 = C ^ 2 * ‖x‖ ^ 2 :=
    tendsto_nhds_unique (((hU_lim.norm).pow 2).congr fun n ↦ heq_n n)
      (tendsto_const_nhds.mul ((hφ_lim.norm).pow 2))
  rwa [lp_norm_sq_eq_integral_sq U,
    integral_congr_ae (hU_ae.mono fun p hp ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp)] at hnorm_U

private lemma memLp_euclidStft_and_integral (g f : Lp ℂ 2 (volume : Measure Euc)) :
    MemLp (fun p : Euc × Euc ↦ euclidStft g f p.1 p.2) 2 (volume : Measure (Euc × Euc)) ∧
    (∫ p : Euc × Euc, ‖euclidStft g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have hleft : ∀ φ : 𝓢(Euc, ℂ),
      MemLp (fun p : Euc × Euc ↦ euclidStft (φ.toLp 2 volume) f p.1 p.2) 2 volume ∧
      (∫ p : Euc × Euc, ‖euclidStft (φ.toLp 2 volume) f p.1 p.2‖ ^ 2) =
        ‖f‖ ^ 2 * ‖φ.toLp 2 volume‖ ^ 2 := fun φ ↦ by
    have := memLp_euclidStft_limit (fun u p ↦ euclidStft (φ.toLp 2 volume) u p.1 p.2)
      (fun u v p ↦ euclidStft_sub_right _ u v p.1 p.2)
      ‖φ.toLp 2 volume‖ (norm_nonneg _) (fun u p ↦ norm_euclidStft_le _ u p.1 p.2)
      (fun ψ ↦ ⟨(memLp_two_iff_integrable_sq_norm
        (continuous_euclidStft _ _).aestronglyMeasurable).mpr
        (integrable_norm_euclidStft_sq_schwartz φ ψ).1,
        by rw [(integrable_norm_euclidStft_sq_schwartz φ ψ).2, mul_comm]⟩) f
    rwa [mul_comm (‖φ.toLp 2 volume‖ ^ 2)] at this
  exact memLp_euclidStft_limit (fun u p ↦ euclidStft u f p.1 p.2)
    (fun u v p ↦ euclidStft_sub_left u v f p.1 p.2)
    ‖f‖ (norm_nonneg _) (fun u p ↦ by rw [mul_comm]; exact norm_euclidStft_le u f p.1 p.2)
    hleft g

end PrivateMoyalHelpers

/-- Square-integrability of `p ↦ euclidStft g f p.1 p.2` on `ℝᵈ × ℝᵈ`. -/
theorem memLp_euclidStft (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ euclidStft g f p.1 p.2) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  (memLp_euclidStft_and_integral g f).1

/-- Moyal integrability: `p ↦ ‖euclidStft g f p.1 p.2‖ ^ 2` is integrable on `ℝᵈ × ℝᵈ`. -/
theorem integrable_norm_euclidStft_sq
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖euclidStft g f p.1 p.2‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  (memLp_two_iff_integrable_sq_norm (continuous_euclidStft g f).aestronglyMeasurable).mp
    (memLp_euclidStft g f)

/-- **Moyal's Plancherel identity** on `ℝᵈ × ℝᵈ`:
`∫ p, ‖euclidStft g f p.1 p.2‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2`. -/
theorem integral_norm_euclidStft_sq
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖euclidStft g f p.1 p.2‖ ^ 2) =
      ‖f‖ ^ 2 * ‖g‖ ^ 2 :=
  (memLp_euclidStft_and_integral g f).2

private def euclidStftToLp (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  (memLp_euclidStft g f).toLp
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ euclidStft g f p.1 p.2)

private lemma coeFn_euclidStftToLp
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidStftToLp g f) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ euclidStft g f p.1 p.2 :=
  (memLp_euclidStft g f).coeFn_toLp

private lemma norm_euclidStftToLp
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖euclidStftToLp g f‖ = ‖f‖ * ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [lp_norm_sq_eq_integral_sq (euclidStftToLp g f),
    integral_congr_ae ((coeFn_euclidStftToLp g f).mono fun p hp ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp),
    integral_norm_euclidStft_sq, mul_pow]

/-- Bounded linear STFT operator `V_g : L²(ℝᵈ, ℂ) →L[ℂ] L²(ℝᵈ × ℝᵈ, ℂ)`. -/
def euclidStftLp (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := euclidStftToLp g
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [coeFn_euclidStftToLp g (u + v),
          Lp.coeFn_add (euclidStftToLp g u) (euclidStftToLp g v),
          coeFn_euclidStftToLp g u, coeFn_euclidStftToLp g v] with p h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, euclidStft_add_right])
      map_smul' := fun c u ↦ Lp.ext (by
        simp only [RingHom.id_apply]
        filter_upwards [coeFn_euclidStftToLp g (c • u),
          Lp.coeFn_smul c (euclidStftToLp g u),
          coeFn_euclidStftToLp g u] with p h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, euclidStft_smul_right]) }
    ‖g‖ (fun f ↦ (norm_euclidStftToLp g f).trans_le (mul_comm ‖f‖ ‖g‖).le)

/-- Almost-everywhere evaluation formula for `Gabor.euclidStftLp`. -/
theorem coeFn_euclidStftLp (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(euclidStftLp g f) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ euclidStft g f p.1 p.2 :=
  coeFn_euclidStftToLp g f

/-- Exact `L²` norm formula `‖euclidStftLp g f‖ = ‖f‖ * ‖g‖`. -/
theorem norm_euclidStftLp_apply (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖euclidStftLp g f‖ = ‖f‖ * ‖g‖ :=
  norm_euclidStftToLp g f

/-- Integrability of the polarized Moyal integrand on `ℝᵈ × ℝᵈ`. -/
theorem integrable_euclidStft_mul_star
    (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        euclidStft g₁ f₁ p.1 p.2 * star (euclidStft g₂ f₂ p.1 p.2))
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := by
  have h1 := memLp_euclidStft g₁ f₁
  have h2 : MemLp
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        star (euclidStft g₂ f₂ p.1 p.2)) 2 volume :=
    (memLp_euclidStft g₂ f₂).norm.mono'
      (continuous_star.comp (continuous_euclidStft g₂ f₂)).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [norm_star])
  exact h1.integrable_mul h2

private lemma complex_polarization {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B₁ B₂ : E → E → ℂ)
    (h₁_add_l : ∀ x y z, B₁ (x + y) z = B₁ x z + B₁ y z)
    (h₁_add_r : ∀ x y z, B₁ x (y + z) = B₁ x y + B₁ x z)
    (h₁_smul_l : ∀ (c : ℂ) x y, B₁ (c • x) y = star c * B₁ x y)
    (h₁_smul_r : ∀ (c : ℂ) x y, B₁ x (c • y) = c * B₁ x y)
    (h₂_add_l : ∀ x y z, B₂ (x + y) z = B₂ x z + B₂ y z)
    (h₂_add_r : ∀ x y z, B₂ x (y + z) = B₂ x y + B₂ x z)
    (h₂_smul_l : ∀ (c : ℂ) x y, B₂ (c • x) y = star c * B₂ x y)
    (h₂_smul_r : ∀ (c : ℂ) x y, B₂ x (c • y) = c * B₂ x y)
    (hdiag : ∀ x, B₁ x x = B₂ x x) (x y : E) : B₁ x y = B₂ x y := by
  have expand : ∀ (B : E → E → ℂ)
      (ha_l : ∀ a b c, B (a + b) c = B a c + B b c)
      (ha_r : ∀ a b c, B a (b + c) = B a b + B a c)
      (hs_l : ∀ (c : ℂ) a b, B (c • a) b = star c * B a b)
      (hs_r : ∀ (c : ℂ) a b, B a (c • b) = c * B a b),
      4 * B x y = B (x + y) (x + y) - B (x - y) (x - y) +
        (-Complex.I) * B (x + Complex.I • y) (x + Complex.I • y) -
        (-Complex.I) * B (x - Complex.I • y) (x - Complex.I • y) := by
    intro B ha_l ha_r hs_l hs_r
    have hsub_l : ∀ a b c, B (a - b) c = B a c - B b c := fun a b c ↦ by
      rw [sub_eq_add_neg, ha_l, ← neg_one_smul ℂ b, hs_l]; simp [sub_eq_add_neg]
    have hsub_r : ∀ a b c, B a (b - c) = B a b - B a c := fun a b c ↦ by
      rw [sub_eq_add_neg, ha_r, ← neg_one_smul ℂ c, hs_r]; simp [sub_eq_add_neg]
    simp only [ha_l, ha_r, hsub_l, hsub_r, hs_l, hs_r, Complex.star_def, Complex.conj_I]
    linear_combination (2 * B x y - 2 * B y x) * Complex.I_sq
  have h1 := expand B₁ h₁_add_l h₁_add_r h₁_smul_l h₁_smul_r
  have h2 := expand B₂ h₂_add_l h₂_add_r h₂_smul_l h₂_smul_r
  rw [hdiag, hdiag, hdiag, hdiag] at h1
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (h1.trans h2.symm)

/-- **Polarized Moyal orthogonality identity** on `ℝᵈ × ℝᵈ`:
`∫ p, euclidStft g₁ f₁ p.1 p.2 * star (euclidStft g₂ f₂ p.1 p.2) = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ`. -/
theorem integral_euclidStft_mul_star
    (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      euclidStft g₁ f₁ p.1 p.2 * star (euclidStft g₂ f₂ p.1 p.2)) =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  have hS_add_l : ∀ u v f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      euclidStftLp (u + v) f = euclidStftLp u f + euclidStftLp v f :=
    fun u v f ↦ Lp.ext (by
      filter_upwards [coeFn_euclidStftLp (u + v) f,
        Lp.coeFn_add (euclidStftLp u f) (euclidStftLp v f),
        coeFn_euclidStftLp u f, coeFn_euclidStftLp v f] with p h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, euclidStft_add_left])
  have hS_smul_l : ∀ (c : ℂ) (u f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      euclidStftLp (c • u) f = star c • euclidStftLp u f :=
    fun c u f ↦ Lp.ext (by
      filter_upwards [coeFn_euclidStftLp (c • u) f, Lp.coeFn_smul (star c) (euclidStftLp u f),
        coeFn_euclidStftLp u f] with p h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, euclidStft_smul_left])
  have hinner_eq : ∀ a₁ b₁ a₂ b₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ⟪euclidStftLp a₂ b₂, euclidStftLp a₁ b₁⟫_ℂ =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          euclidStft a₁ b₁ p.1 p.2 * star (euclidStft a₂ b₂ p.1 p.2) := fun a₁ b₁ a₂ b₂ ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_euclidStftLp a₂ b₂, coeFn_euclidStftLp a₁ b₁] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [← hinner_eq g₁ f₁ g₂ f₂]
  have hdiag_f : ∀ g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ⟪euclidStftLp g f, euclidStftLp g f⟫_ℂ = ⟪f, f⟫_ℂ * ⟪g, g⟫_ℂ := fun g f ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
    rw [norm_euclidStftLp_apply, mul_pow]
  have hfixed_g : ∀ g u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ⟪euclidStftLp g u, euclidStftLp g v⟫_ℂ = ⟪u, v⟫_ℂ * ⟪g, g⟫_ℂ := fun g u v ↦
    complex_polarization (fun x y ↦ ⟪euclidStftLp g x, euclidStftLp g y⟫_ℂ)
      (fun x y ↦ ⟪x, y⟫_ℂ * ⟪g, g⟫_ℂ)
      (fun x y z ↦ by rw [map_add, inner_add_left])
      (fun x y z ↦ by rw [map_add, inner_add_right])
      (fun c x y ↦ by rw [map_smul, inner_smul_left, starRingEnd_apply])
      (fun c x y ↦ by rw [map_smul, inner_smul_right])
      (fun x y z ↦ by rw [inner_add_left, add_mul])
      (fun x y z ↦ by rw [inner_add_right, add_mul])
      (fun c x y ↦ by rw [inner_smul_left, starRingEnd_apply, mul_assoc])
      (fun c x y ↦ by rw [inner_smul_right, mul_assoc])
      (hdiag_f g) u v
  exact complex_polarization (fun x y ↦ ⟪euclidStftLp y f₂, euclidStftLp x f₁⟫_ℂ)
      (fun x y ↦ ⟪f₂, f₁⟫_ℂ * ⟪x, y⟫_ℂ)
      (fun x y z ↦ by rw [hS_add_l, inner_add_right])
      (fun x y z ↦ by rw [hS_add_l, inner_add_left])
      (fun c x y ↦ by rw [hS_smul_l, inner_smul_right])
      (fun c x y ↦ by rw [hS_smul_l, inner_smul_left, starRingEnd_apply, star_star])
      (fun x y z ↦ by rw [inner_add_left, mul_add])
      (fun x y z ↦ by rw [inner_add_right, mul_add])
      (fun c x y ↦ by rw [inner_smul_left, starRingEnd_apply, mul_left_comm])
      (fun c x y ↦ by rw [inner_smul_right, mul_left_comm])
      (fun g ↦ hfixed_g g f₂ f₁) g₁ g₂

end MoyalAndOperator

/-! ### 4. Weyl Irreducibility (Schur's Lemma), 1D Bridge, and Planar Witnesses -/

section IrreducibilityAndWitnesses

variable {d : ℕ}

private def unitCubeWindowLp (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  indicatorConstLp 2 (measurableSet_unitCubeIco d) (by simp) (1 : ℂ)

private lemma norm_unitCubeWindowLp (d : ℕ) : ‖unitCubeWindowLp d‖ = 1 := by
  rw [unitCubeWindowLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real]

private lemma coeFn_unitCubeWindowLp (d : ℕ) :
    (unitCubeWindowLp d : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (unitCubeIco d).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [unitCubeWindowLp]
  exact indicatorConstLp_coeFn

/-- **Schur's lemma / Weyl irreducibility** on `L²(ℝᵈ, ℂ)`: every bounded linear operator `T`
commuting with all Weyl time-frequency shifts `euclidTimeFreqShiftLp x ω` is a scalar multiple of
the identity. -/
theorem exists_eq_smul_of_comm_euclidTimeFreqShiftLp
    (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hcomm : ∀ (x ω : EuclideanSpace ℝ (Fin d))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      T (euclidTimeFreqShiftLp x ω f) = euclidTimeFreqShiftLp x ω (T f)) :
    ∃ c : ℂ, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))), T f = c • f := by
  let g₀ := unitCubeWindowLp d
  let Tadj : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := ContinuousLinearMap.adjoint T
  have hg₀ : ⟪g₀, g₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unitCubeWindowLp]; simp
  have hadj_comm : ∀ (x ω : EuclideanSpace ℝ (Fin d))
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      Tadj (euclidTimeFreqShiftLp x ω g) = euclidTimeFreqShiftLp x ω (Tadj g) :=
    fun x ω g ↦ ext_inner_right ℂ fun h ↦ by
      have hsymm : T ((euclidTimeFreqShiftLp x ω).symm h) =
          (euclidTimeFreqShiftLp x ω).symm (T h) :=
        (euclidTimeFreqShiftLp x ω).injective (by
          rw [LinearIsometryEquiv.apply_symm_apply, ← hcomm,
            LinearIsometryEquiv.apply_symm_apply])
      calc ⟪Tadj (euclidTimeFreqShiftLp x ω g), h⟫_ℂ
          = ⟪euclidTimeFreqShiftLp x ω g, T h⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left T h (euclidTimeFreqShiftLp x ω g)
        _ = ⟪g, (euclidTimeFreqShiftLp x ω).symm (T h)⟫_ℂ :=
            (euclidTimeFreqShiftLp x ω).inner_map_eq_flip g (T h)
        _ = ⟪g, T ((euclidTimeFreqShiftLp x ω).symm h)⟫_ℂ := by rw [hsymm]
        _ = ⟪Tadj g, (euclidTimeFreqShiftLp x ω).symm h⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left T ((euclidTimeFreqShiftLp x ω).symm h) g).symm
        _ = ⟪euclidTimeFreqShiftLp x ω (Tadj g), h⟫_ℂ :=
            ((euclidTimeFreqShiftLp x ω).inner_map_eq_flip (Tadj g) h).symm
  refine ⟨⟪Tadj g₀, g₀⟫_ℂ, fun f ↦ ext_inner_left ℂ fun k ↦ ?_⟩
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      euclidStft g₀ (T f) p.1 p.2 = euclidStft (Tadj g₀) f p.1 p.2 := fun p ↦ by
    rw [euclidStft_apply,
      ← ContinuousLinearMap.adjoint_inner_left T f (euclidTimeFreqShiftLp p.1 p.2 g₀),
      hadj_comm p.1 p.2 g₀, euclidStft_apply]
  have hint : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        euclidStft g₀ (T f) p.1 p.2 * star (euclidStft g₀ k p.1 p.2)) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        euclidStft (Tadj g₀) f p.1 p.2 * star (euclidStft g₀ k p.1 p.2) := by
    simp_rw [hpt]
  rw [integral_euclidStft_mul_star, integral_euclidStft_mul_star, hg₀, mul_one, mul_comm,
    ← inner_smul_right] at hint
  exact hint

/-- **Unitary Schur's lemma** on `L²(ℝᵈ, ℂ)`: every unitary operator `U` commuting with all
`euclidTimeFreqShiftLp x ω` is multiplication by a unimodular complex scalar `‖c‖ = 1`. -/
theorem exists_unit_smul_of_unitary_comm_euclidTimeFreqShiftLp
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hcomm : ∀ (x ω : EuclideanSpace ℝ (Fin d))
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      U (euclidTimeFreqShiftLp x ω f) = euclidTimeFreqShiftLp x ω (U f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))), U f = c • f := by
  obtain ⟨c, hc⟩ :=
    exists_eq_smul_of_comm_euclidTimeFreqShiftLp U.toLinearIsometry.toContinuousLinearMap hcomm
  refine ⟨c, ?_, hc⟩
  have h1 : ‖U (unitCubeWindowLp d)‖ = ‖c • unitCubeWindowLp d‖ := congrArg norm (hc _)
  simpa only [U.norm_map, norm_smul, norm_unitCubeWindowLp, mul_one] using h1.symm

/-- Bridge at `d = 1` from `Gabor.euclidStft` on `EuclideanSpace ℝ (Fin 1)` to `Gabor.stft`. -/
theorem euclidStft_lpRealEquivEuclideanFinOne
    (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    euclidStft (lpRealEquivEuclideanFinOne g) (lpRealEquivEuclideanFinOne f)
      (realEquivEuclideanFinOne x) (realEquivEuclideanFinOne ω) = stft g f x ω := by
  rw [euclidStft_apply, ← lpRealEquivEuclideanFinOne_timeFreqShiftLp,
    lpRealEquivEuclideanFinOne.inner_map_map, stft_apply]

/-- Inverse bridge at `d = 1` from `Gabor.stft` to `Gabor.euclidStft`. -/
theorem stft_lpRealEquivEuclideanFinOne_symm
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (x ω : EuclideanSpace ℝ (Fin 1)) :
    stft (lpRealEquivEuclideanFinOne.symm g) (lpRealEquivEuclideanFinOne.symm f)
      (realEquivEuclideanFinOne.symm x) (realEquivEuclideanFinOne.symm ω) =
      euclidStft g f x ω := by
  rw [← euclidStft_lpRealEquivEuclideanFinOne]
  simp only [LinearIsometryEquiv.apply_symm_apply]

/-- Concrete planar window `1_{[0, 1)²} ∈ L²(ℝ², ℂ)` for intended-domain `d = 2` witnesses. -/
def planarUnitSquareWindowLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  unitCubeWindowLp 2

theorem planarUnitSquareWindowLp_def :
    planarUnitSquareWindowLp =
      indicatorConstLp 2 (measurableSet_unitCubeIco 2) (by simp) (1 : ℂ) := by rfl

/-- The planar unit-square window `planarUnitSquareWindowLp` has unit `L²` norm. -/
@[simp, grind =]
theorem norm_planarUnitSquareWindowLp : ‖planarUnitSquareWindowLp‖ = 1 :=
  norm_unitCubeWindowLp 2

/-- Evaluating `euclidStft` of `planarUnitSquareWindowLp` at `(0, 0)` gives `1`. -/
theorem euclidStft_planarUnitSquareWindowLp_zero_zero :
    euclidStft planarUnitSquareWindowLp planarUnitSquareWindowLp 0 0 = 1 := by
  rw [euclidStft_apply, euclidTimeFreqShiftLp_zero_zero, inner_self_eq_norm_sq_to_K,
    norm_planarUnitSquareWindowLp]
  simp

/-- Moyal energy of `planarUnitSquareWindowLp` on `ℝ² × ℝ²` equals `1`. -/
theorem integral_norm_euclidStft_planarUnitSquareWindowLp_sq :
    (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖euclidStft planarUnitSquareWindowLp planarUnitSquareWindowLp p.1 p.2‖ ^ 2) = 1 := by
  rw [integral_norm_euclidStft_sq, norm_planarUnitSquareWindowLp]
  norm_num

/-- Sharpness witness in dimension `d = 2`: the unitary reflection `euclidReflectLp` on `L²(ℝ², ℂ)`
is not a scalar multiple of the identity (and hence does not commute with all Weyl shifts). -/
theorem not_exists_eq_smul_euclidReflectLp_finTwo :
    ¬ ∃ c : ℂ, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      euclidReflectLp f = c • f := by
  rintro ⟨c, hc⟩
  have hnorm : ‖c‖ = 1 := by
    have h1 := congrArg norm (hc planarUnitSquareWindowLp)
    simpa only [euclidReflectLp.norm_map, norm_smul, norm_planarUnitSquareWindowLp, mul_one]
      using h1.symm
  have horth : ⟪euclidReflectLp planarUnitSquareWindowLp, planarUnitSquareWindowLp⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪(euclidReflectLp planarUnitSquareWindowLp : EuclideanSpace ℝ (Fin 2) → ℂ) x,
          (planarUnitSquareWindowLp : EuclideanSpace ℝ (Fin 2) → ℂ) x⟫_ℂ) =ᵐ[volume]
        ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℂ)) := by
      have hcoe : (planarUnitSquareWindowLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
          (unitCubeIco 2).indicator (fun _ ↦ (1 : ℂ)) := coeFn_unitCubeWindowLp 2
      filter_upwards [coeFn_euclidReflectLp planarUnitSquareWindowLp,
        (Measure.measurePreserving_neg
          (volume : Measure (EuclideanSpace ℝ (Fin 2)))).quasiMeasurePreserving.ae_eq_comp hcoe,
        hcoe] with x hr hneg hpos
      simp only [Function.comp_apply, euclidReflectFun_apply] at hr hneg
      rw [hr, hneg, hpos]
      by_cases hx0 : x = 0
      · subst hx0
        have hm : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitCubeIco 2 := by
          rw [mem_unitCubeIco_iff]; intro i; simp
        simp [hm]
      · have hnot : ¬ (-x ∈ unitCubeIco 2 ∧ x ∈ unitCubeIco 2) := by
          rintro ⟨h1, h2⟩
          apply hx0
          ext i
          have hi1 := Set.mem_Ico.mp (mem_unitCubeIco_iff.mp h1 i)
          have hi2 := Set.mem_Ico.mp (mem_unitCubeIco_iff.mp h2 i)
          simp only [PiLp.neg_apply, PiLp.zero_apply] at hi1 ⊢
          linarith [hi1.1, hi2.1]
        by_cases h1 : -x ∈ unitCubeIco 2 <;> by_cases h2 : x ∈ unitCubeIco 2
        · exact False.elim (hnot ⟨h1, h2⟩)
        · simp [h1, h2, hx0]
        · simp [h1, h2, hx0]
        · simp [h1, h2, hx0]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_singleton 0)]
    simp
  rw [hc planarUnitSquareWindowLp, inner_smul_left, starRingEnd_apply,
    inner_self_eq_norm_sq_to_K, norm_planarUnitSquareWindowLp] at horth
  have hc0 : c = 0 := by simpa using horth
  rw [hc0, norm_zero] at hnorm
  exact zero_ne_one hnorm

end IrreducibilityAndWitnesses

end Gabor
