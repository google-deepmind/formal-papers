/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.Distribution.TestFunction

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Momentum Extension Theory and Euclidean Unitary Representations

Foundational theory for the functional-analytic approach to Fuglede's spectral-set problem on
`EuclideanSpace ℝ (Fin d)` via strongly commuting self-adjoint extensions of directional momentum
operators $\frac{1}{2\pi i}\frac{\partial}{\partial x_j}$ on $L^2(\Omega)$:

1. **Positive exponential characters and Lebesgue spectra**: sign bridge `isSpectralPair_neg`,
   positive-frequency characters `posExpChar`
   ($e_\lambda(x) = e^{2\pi i \langle \lambda, x \rangle}$) and $L^2(\Omega)$ classes
   `posExpCharLp`, orthogonal exponential basis predicate `HasLebesgueSpectrum`, equivalence with
   normalized `IsSpectralPair`, and dilation invariance.
2. **Core momentum operators (`coreMomentumOp`)**: partial linear operators
   $\frac{1}{2\pi i}\frac{\partial}{\partial x_j}$ on $C_c^\infty(\Omega) \subseteq L^2(\Omega)$
   with open-domain characterization, dense domain, and integration-by-parts symmetry.
3. **Commuting momentum extensions and Euclidean unitary representations**:
   `IsCommutingMomentumExtension`, `HasMomentumExtensionProperty`, `IsEuclideanUnitaryRep`,
   `unitaryRepOfMomentumExtension`, bijective Stone–PVM correspondence between commuting momentum
   extensions and strongly continuous unitary representations of $\mathbb{R}^d$, and the three-way
   equivalence `hasMomentumExtensionProperty_tfae`.

## Main declarations

* `MeasureTheory.spectralSum_neg`, `MeasureTheory.isSpectralPair_neg`,
  `MeasureTheory.posExpChar`, `MeasureTheory.posExpCharLp`, `MeasureTheory.HasLebesgueSpectrum`,
  `MeasureTheory.hasLebesgueSpectrum_iff_isSpectralPair`,
  `MeasureTheory.exists_hasLebesgueSpectrum_iff_isSpectralSet`,
  `MeasureTheory.hasLebesgueSpectrum_iff_orthogonal`, `MeasureTheory.IsSpectralSet.smul`
* `MeasureTheory.coreMomentumOp`, `MeasureTheory.mem_coreMomentumOp_domain_iff`,
  `MeasureTheory.coreMomentumOp_apply_ae`, `MeasureTheory.dense_coreMomentumOp_domain`,
  `MeasureTheory.coreMomentumOp_isFormalAdjoint`
* `MeasureTheory.IsCommutingMomentumExtension`, `MeasureTheory.HasMomentumExtensionProperty`,
  `MeasureTheory.IsEuclideanUnitaryRep`, `MeasureTheory.unitaryRepOfMomentumExtension`,
  `MeasureTheory.existsUnique_unitaryRep_of_isCommutingMomentumExtension`,
  `MeasureTheory.isCommutingMomentumExtension_coordMomentumGenerator`,
  `MeasureTheory.hasMomentumExtensionProperty_tfae`

## References

* Dorin Ervin Dutkay, Palle E. T. Jorgensen, *The momentum operator on a union of intervals and
  the Fuglede conjecture*, arXiv:2301.11377 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LinearPMap
  Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Positive exponential characters, sign bridge, and Lebesgue spectra -/

section PositiveExpChar

variable {d : ℕ}

/-- Negating the candidate spectrum reflects the argument of `spectralSum`. -/
@[simp] theorem spectralSum_neg (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ (-Λ) ξ = spectralSum μ Λ (-ξ) := by
  rw [spectralSum_def, spectralSum_def]
  let e : Λ ≃ (-Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun l ↦ ⟨-l.val, Set.neg_mem_neg.mpr l.property⟩
      invFun := fun l ↦ ⟨-l.val, Set.mem_neg.mp l.property⟩
      left_inv := fun l ↦ by ext; simp
      right_inv := fun l ↦ by ext; simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  rw [show ξ + (e l).val = -(-ξ + l.val) by change ξ + -l.val = -(-ξ + l.val); abel,
    fourierMeasure_neg, norm_star]

/-- Spectral pairs are invariant under negating the spectrum: `(μ, -Λ)` is a spectral pair if and
only if `(μ, Λ)` is a spectral pair. -/
@[simp] theorem isSpectralPair_neg (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ (-Λ) ↔ IsSpectralPair μ Λ := by
  rw [isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one,
    isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun h ξ ↦ by simpa using h (-ξ),
    fun h ξ ↦ by rw [spectralSum_neg]; exact h (-ξ)⟩

/-- The positive-frequency exponential character
$e_\lambda(x) = e^{2\pi i \langle \lambda, x \rangle}$, defined as `expChar (-lam) x` so that
$\frac{1}{2\pi i}\partial_j e_\lambda = \lambda_j e_\lambda$. -/
def posExpChar (lam x : EuclideanSpace ℝ (Fin d)) : ℂ := expChar (-lam) x

theorem posExpChar_def (lam x : EuclideanSpace ℝ (Fin d)) :
    posExpChar lam x = expChar (-lam) x := (rfl)

theorem posExpChar_eq_exp (lam x : EuclideanSpace ℝ (Fin d)) :
    posExpChar lam x = Complex.exp ((2 * Real.pi * Complex.I) * (⟪lam, x⟫_ℝ : ℂ)) := by
  rw [posExpChar_def, expChar_def, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

@[simp] theorem norm_posExpChar (lam x : EuclideanSpace ℝ (Fin d)) :
    ‖posExpChar lam x‖ = 1 := norm_expChar (-lam) x

@[simp] theorem posExpChar_ne_zero (lam x : EuclideanSpace ℝ (Fin d)) :
    posExpChar lam x ≠ 0 := expChar_ne_zero (-lam) x

@[simp] theorem posExpChar_zero_left (x : EuclideanSpace ℝ (Fin d)) :
    posExpChar 0 x = 1 := by simp [posExpChar_def]

@[simp] theorem posExpChar_zero_right (lam : EuclideanSpace ℝ (Fin d)) :
    posExpChar lam 0 = 1 := by simp [posExpChar_def]

@[simp] theorem star_posExpChar (lam x : EuclideanSpace ℝ (Fin d)) :
    star (posExpChar lam x) = expChar lam x := by rw [posExpChar_def, star_expChar, neg_neg]

@[simp] theorem posExpChar_neg_left (lam x : EuclideanSpace ℝ (Fin d)) :
    posExpChar (-lam) x = expChar lam x := by rw [posExpChar_def, neg_neg]

theorem posExpChar_add_left (lam₁ lam₂ x : EuclideanSpace ℝ (Fin d)) :
    posExpChar (lam₁ + lam₂) x = posExpChar lam₁ x * posExpChar lam₂ x := by
  rw [posExpChar_def, neg_add_rev, add_comm, expChar_add_left]; rfl

theorem posExpChar_add_right (lam x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    posExpChar lam (x₁ + x₂) = posExpChar lam x₁ * posExpChar lam x₂ :=
  expChar_add_right (-lam) x₁ x₂

@[fun_prop] theorem continuous_posExpChar (lam : EuclideanSpace ℝ (Fin d)) :
    Continuous (posExpChar lam) := continuous_expChar (-lam)

@[fun_prop] theorem measurable_posExpChar (lam : EuclideanSpace ℝ (Fin d)) :
    Measurable (posExpChar lam) := measurable_expChar (-lam)

/-- Every positive-frequency exponential character is smooth on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_posExpChar (lam : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (posExpChar lam) := by
  rw [show posExpChar lam = fun x ↦
      Complex.exp ((2 * Real.pi * Complex.I) * (Complex.ofRealCLM ((innerSL ℝ lam) x))) from
    funext (posExpChar_eq_exp lam)]
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ lam).contDiff))

/-- Directional derivative of `posExpChar lam` along the `j`-th standard basis vector. -/
theorem lineDeriv_posExpChar_single (lam x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    lineDeriv ℝ (posExpChar lam) x (EuclideanSpace.single j 1) =
      (2 * Real.pi * Complex.I) * (lam j : ℂ) * posExpChar lam x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (lam j : ℂ)) (1 * (lam j : ℂ)) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (lam j : ℂ)
  have hlin : HasDerivAt
      (fun t : ℝ ↦ (2 * Real.pi * Complex.I) * (⟪lam, x⟫_ℝ + (t : ℂ) * (lam j : ℂ)))
      ((2 * Real.pi * Complex.I) * (lam j : ℂ)) 0 := by
    simpa [mul_one] using (h1.const_add (⟪lam, x⟫_ℝ : ℂ)).const_mul (2 * Real.pi * Complex.I)
  have hexp := hlin.cexp
  simp only [Complex.ofReal_zero, zero_mul, add_zero, ← posExpChar_eq_exp] at hexp
  refine HasLineDerivAt.lineDeriv ?_
  rw [show (2 * Real.pi * Complex.I) * (lam j : ℂ) * posExpChar lam x =
    posExpChar lam x * (2 * Real.pi * Complex.I * (lam j : ℂ)) by ring]
  refine hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [posExpChar_eq_exp, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
  simp [Complex.ofReal_add, Complex.ofReal_mul]

/-- The $L^2(\Omega)$ equivalence class of `posExpChar lam` when `volume Ω < ⊤`
(and `0` when `volume Ω = ⊤`). All theorems using `posExpCharLp` assume `volume Ω < ⊤`. -/
def posExpCharLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 (volume.restrict Ω) := by
  classical
  exact if hfin : volume Ω < ⊤ then
    @expCharLp d (volume.restrict Ω) ⟨by simpa using hfin⟩ (-lam)
  else 0

theorem posExpCharLp_eq_expCharLp_neg {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) :
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
    posExpCharLp Ω lam = expCharLp (volume.restrict Ω) (-lam) := by simp [posExpCharLp, hfin]

theorem posExpCharLp_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) :
    (posExpCharLp Ω lam : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] posExpChar lam := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  rw [posExpCharLp_eq_expCharLp_neg hfin]; exact expCharLp_ae_eq (volume.restrict Ω) (-lam)

theorem inner_posExpCharLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) (lam₁ lam₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪posExpCharLp Ω lam₁, posExpCharLp Ω lam₂⟫_ℂ =
      fourierMeasure (volume.restrict Ω) (lam₁ - lam₂) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  rw [posExpCharLp_eq_expCharLp_neg hfin, posExpCharLp_eq_expCharLp_neg hfin,
    inner_expCharLp, show -lam₂ - -lam₁ = lam₁ - lam₂ by abel]

theorem norm_posExpCharLp_sq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) :
    ‖posExpCharLp Ω lam‖ ^ 2 = volume.real Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  rw [posExpCharLp_eq_expCharLp_neg hfin, norm_expCharLp_sq,
    Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]

theorem norm_posExpCharLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) :
    ‖posExpCharLp Ω lam‖ = (volume.real Ω).sqrt := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_posExpCharLp_sq hfin]

theorem posExpCharLp_ne_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) :
    posExpCharLp Ω lam ≠ 0 := fun h0 ↦ by
  have hn := norm_posExpCharLp_sq hfin lam
  rw [h0, norm_zero, zero_pow two_ne_zero, Measure.real_def] at hn
  exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne hn

private lemma ae_smul_measure_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {P : α → Prop} (hP : ∀ᵐ x ∂ν, P x) (a : ℝ≥0∞) : ∀ᵐ x ∂(a • ν), P x :=
  ae_iff.mpr (by rw [smul_apply, ae_iff.mp hP, smul_zero])

private lemma memLp_scale_fwd {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (f : Lp ℂ 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ ((volume.real Ω).sqrt : ℂ) * (f : _ → ℂ) x) 2
      ((volume Ω)⁻¹ • volume.restrict Ω) :=
  ((Lp.memLp f).const_mul ((volume.real Ω).sqrt : ℂ)).smul_measure
    (ENNReal.inv_ne_top.mpr hpos.ne')

private lemma memLp_scale_inv {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (g : Lp ℂ 2 ((volume Ω)⁻¹ • volume.restrict Ω)) :
    MemLp (fun x ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ * (g : _ → ℂ) x) 2 (volume.restrict Ω) := by
  let gf : EuclideanSpace ℝ (Fin d) → ℂ := g
  have hν_eq : volume.restrict Ω = volume Ω • ((volume Ω)⁻¹ • volume.restrict Ω) := by
    rw [smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]
  change MemLp (fun x ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ * gf x) 2 (volume.restrict Ω)
  rw [hν_eq]
  exact ((Lp.memLp g).const_mul (((volume.real Ω).sqrt : ℂ)⁻¹)).smul_measure hfin.ne

private def restrictScaleLinearEquiv {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    Lp ℂ 2 (volume.restrict Ω) ≃ₗ[ℂ] Lp ℂ 2 ((volume Ω)⁻¹ • volume.restrict Ω) := by
  let c : ℝ := (volume.real Ω).sqrt
  have hc_ne : (c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne)).ne'
  have hν_eq : volume.restrict Ω = volume Ω • ((volume Ω)⁻¹ • volume.restrict Ω) := by
    rw [smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]
  exact
    { toFun := fun f ↦ (memLp_scale_fwd hpos f).toLp _
      map_add' := fun f₁ f₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_scale_fwd hpos (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_scale_fwd hpos f₁).toLp _) ((memLp_scale_fwd hpos f₂).toLp _),
          (memLp_scale_fwd hpos f₁).coeFn_toLp, (memLp_scale_fwd hpos f₂).coeFn_toLp,
          ae_smul_measure_of_ae (Lp.coeFn_add f₁ f₂) (volume Ω)⁻¹] with x h12 hadd h1 h2 hcoe
        simp only [Pi.add_apply] at hadd hcoe ⊢; rw [h12, hadd, h1, h2, hcoe, mul_add]
      map_smul' := fun z f ↦ Lp.ext <| by
        filter_upwards [(memLp_scale_fwd hpos (z • f)).coeFn_toLp,
          Lp.coeFn_smul z ((memLp_scale_fwd hpos f).toLp _), (memLp_scale_fwd hpos f).coeFn_toLp,
          ae_smul_measure_of_ae (Lp.coeFn_smul z f) (volume Ω)⁻¹] with x hzf hsmul hf hcoe
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsmul hcoe ⊢
        rw [hzf, hsmul, hf, hcoe]; ring
      invFun := fun g ↦ (memLp_scale_inv hpos hfin g).toLp _
      left_inv := fun f ↦ Lp.ext <| by
        let ff : EuclideanSpace ℝ (Fin d) → ℂ := f
        let tf : EuclideanSpace ℝ (Fin d) → ℂ := (memLp_scale_fwd hpos f).toLp _
        have hae : ∀ᵐ x ∂volume.restrict Ω, tf x = (c : ℂ) * ff x := by
          rw [hν_eq]; exact ae_smul_measure_of_ae (memLp_scale_fwd hpos f).coeFn_toLp (volume Ω)
        filter_upwards [(memLp_scale_inv hpos hfin ((memLp_scale_fwd hpos f).toLp _)).coeFn_toLp,
          hae] with x h1 h2
        rw [h1]; change (c : ℂ)⁻¹ * tf x = ff x; rw [h2, inv_mul_cancel_left₀ hc_ne]
      right_inv := fun g ↦ Lp.ext <| by
        filter_upwards [(memLp_scale_fwd hpos ((memLp_scale_inv hpos hfin g).toLp _)).coeFn_toLp,
          ae_smul_measure_of_ae (memLp_scale_inv hpos hfin g).coeFn_toLp (volume Ω)⁻¹]
          with x h1 h2
        rw [h1]; change (c : ℂ) * (((memLp_scale_inv hpos hfin g).toLp _ : _ → ℂ) x) = g x
        rw [h2, mul_inv_cancel_left₀ hc_ne] }

private def restrictScaleEquiv {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume Ω)⁻¹ • volume.restrict Ω) := by
  let L := restrictScaleLinearEquiv hpos hfin
  have hvr : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  let c : ℝ := (volume.real Ω).sqrt
  refine L.isometryOfInner fun f₁ f₂ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  have hcongr : ∫ x, ⟪(L f₁ : _ → ℂ) x, (L f₂ : _ → ℂ) x⟫_ℂ
      ∂((volume Ω)⁻¹ • volume.restrict Ω) =
      ∫ x, ((c ^ 2 : ℝ) : ℂ) * ⟪(f₁ : _ → ℂ) x, (f₂ : _ → ℂ) x⟫_ℂ
        ∂((volume Ω)⁻¹ • volume.restrict Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_scale_fwd hpos f₁).coeFn_toLp,
      (memLp_scale_fwd hpos f₂).coeFn_toLp] with x h1 h2
    change ⟪((memLp_scale_fwd hpos f₁).toLp _ : _ → ℂ) x,
      ((memLp_scale_fwd hpos f₂).toLp _ : _ → ℂ) x⟫_ℂ = _
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hcongr, integral_smul_measure, integral_const_mul, Complex.real_smul,
    ENNReal.toReal_inv, ← Measure.real_def, Real.sq_sqrt hvr.le]
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hvr.ne'), one_mul]

private lemma restrictScaleEquiv_posExpCharLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) (lam : EuclideanSpace ℝ (Fin d)) :
    have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
      isProbabilityMeasure_normalized_restrict hpos hfin
    restrictScaleEquiv hpos hfin (((volume.real Ω).sqrt : ℂ)⁻¹ • posExpCharLp Ω lam) =
      expCharLp ((volume Ω)⁻¹ • volume.restrict Ω) (-lam) := by
  have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hfin
  let c : ℝ := (volume.real Ω).sqrt
  have hc_ne : (c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne)).ne'
  apply Lp.ext
  filter_upwards [(memLp_scale_fwd hpos (((c : ℂ)⁻¹) • posExpCharLp Ω lam)).coeFn_toLp,
    ae_smul_measure_of_ae (Lp.coeFn_smul (c : ℂ)⁻¹ (posExpCharLp Ω lam)) (volume Ω)⁻¹,
    ae_smul_measure_of_ae (posExpCharLp_ae_eq hfin lam) (volume Ω)⁻¹,
    expCharLp_ae_eq ((volume Ω)⁻¹ • volume.restrict Ω) (-lam)] with x h1 h2 h3 h4
  change ((memLp_scale_fwd hpos (((c : ℂ)⁻¹) • posExpCharLp Ω lam)).toLp _ : _ → ℂ) x = _
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, mul_inv_cancel_left₀ hc_ne, h4, posExpChar_def]

/-- A Borel set $\Omega \subseteq \mathbb{R}^d$ of positive finite Lebesgue measure has
**Lebesgue spectrum** $\Lambda \subseteq \mathbb{R}^d$ if the normalized positive-frequency
exponentials $\{|\Omega|^{-1/2} e^{2\pi i \langle \lambda, \cdot \rangle} : \lambda \in \Lambda\}$
form a Hilbert basis of $L^2(\Omega)$. -/
def HasLebesgueSpectrum (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)),
      ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • posExpCharLp Ω l.val

theorem hasLebesgueSpectrum_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasLebesgueSpectrum Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)),
        ∀ l : Λ, b l = ((volume.real Ω).sqrt : ℂ)⁻¹ • posExpCharLp Ω l.val := Iff.rfl

theorem HasLebesgueSpectrum.measurableSet {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasLebesgueSpectrum Ω Λ) : MeasurableSet Ω := h.1

theorem HasLebesgueSpectrum.volume_pos {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasLebesgueSpectrum Ω Λ) : 0 < volume Ω := h.2.1

theorem HasLebesgueSpectrum.volume_lt_top {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasLebesgueSpectrum Ω Λ) : volume Ω < ⊤ := h.2.2.1

/-- Equivalence between `HasLebesgueSpectrum Ω Λ` and
`IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ`. -/
theorem hasLebesgueSpectrum_iff_isSpectralPair {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasLebesgueSpectrum Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ := by
  rw [hasLebesgueSpectrum_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ and_congr_right fun hfin ↦ ?_
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict hpos hfin
  rw [← isSpectralPair_neg μ Λ, isSpectralPair_iff_exists_hilbertBasis μ (-Λ)]
  let eNeg : (-Λ : Set (EuclideanSpace ℝ (Fin d))) ≃ Λ :=
    { toFun := fun m ↦ ⟨-m.val, Set.mem_neg.mp m.property⟩
      invFun := fun l ↦ ⟨-l.val, Set.neg_mem_neg.mpr l.property⟩
      left_inv := fun m ↦ by ext; simp
      right_inv := fun l ↦ by ext; simp }
  let S := restrictScaleEquiv hpos hfin
  constructor
  · rintro ⟨b, hb⟩
    let v : (-Λ : Set (EuclideanSpace ℝ (Fin d))) → Lp ℂ 2 μ := fun m ↦ S (b (eNeg m))
    have hv_eq : ∀ m : (-Λ : Set _), v m = expCharLp μ m.val := fun m ↦ by
      dsimp only [v]; rw [hb (eNeg m)]
      simpa [eNeg, S, μ] using restrictScaleEquiv_posExpCharLp hpos hfin (-m.val)
    have horth : Orthonormal ℂ v :=
      (S.toLinearIsometry.orthonormal_comp_iff).mpr (b.orthonormal.comp eNeg eNeg.injective)
    have hcl : (⊤ : Submodule ℂ (Lp ℂ 2 μ)) ≤
        (Submodule.span ℂ (Set.range v)).topologicalClosure := by
      rw [Submodule.topologicalClosure_eq_top_iff.mpr]
      rw [Submodule.eq_bot_iff]; intro g hg
      have hsymm0 : S.symm g = 0 := by
        apply b.repr.injective; ext l; rw [HilbertBasis.repr_apply_apply]
        have hm := (Submodule.mem_orthogonal _ _).mp hg (v (eNeg.symm l))
          (Submodule.subset_span ⟨eNeg.symm l, rfl⟩)
        simpa [v, eNeg.apply_symm_apply, S.inner_map_eq_flip] using hm
      exact S.symm.injective (by simpa using hsymm0)
    exact ⟨HilbertBasis.mk horth hcl, fun m ↦
      (congrFun (HilbertBasis.coe_mk horth hcl) m).trans (hv_eq m)⟩
  · rintro ⟨b, hb⟩
    let w : Λ → Lp ℂ 2 (volume.restrict Ω) := fun l ↦ S.symm (b (eNeg.symm l))
    have hw_eq : ∀ l : Λ, w l = ((volume.real Ω).sqrt : ℂ)⁻¹ • posExpCharLp Ω l.val := fun l ↦ by
      apply S.injective; dsimp only [w]; rw [S.apply_symm_apply, hb (eNeg.symm l)]
      exact (restrictScaleEquiv_posExpCharLp hpos hfin l.val).symm
    have horth : Orthonormal ℂ w :=
      (S.symm.toLinearIsometry.orthonormal_comp_iff).mpr
        (b.orthonormal.comp eNeg.symm eNeg.symm.injective)
    have hcl : (⊤ : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω))) ≤
        (Submodule.span ℂ (Set.range w)).topologicalClosure := by
      rw [Submodule.topologicalClosure_eq_top_iff.mpr]
      rw [Submodule.eq_bot_iff]; intro f hf
      have hSf0 : S f = 0 := by
        apply b.repr.injective; ext m; rw [HilbertBasis.repr_apply_apply]
        have hl := (Submodule.mem_orthogonal _ _).mp hf (w (eNeg m))
          (Submodule.subset_span ⟨eNeg m, rfl⟩)
        simpa [w, eNeg.symm_apply_apply, S.symm.inner_map_eq_flip] using hl
      exact S.injective (by simpa using hSf0)
    exact ⟨HilbertBasis.mk horth hcl, fun l ↦
      (congrFun (HilbertBasis.coe_mk horth hcl) l).trans (hw_eq l)⟩

/-- A subset $\Omega \subseteq \mathbb{R}^d$ admits a Lebesgue spectrum $\Lambda$ if and only if
$\Omega$ is a spectral set. -/
theorem exists_hasLebesgueSpectrum_iff_isSpectralSet {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    (∃ Λ, HasLebesgueSpectrum Ω Λ) ↔ IsSpectralSet Ω := by
  simp_rw [hasLebesgueSpectrum_iff_isSpectralPair, isSpectralSet_iff, isSpectralMeasure_iff,
    exists_and_left]

theorem HasLebesgueSpectrum.countable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasLebesgueSpectrum Ω Λ) : Λ.Countable :=
  ((hasLebesgueSpectrum_iff_isSpectralPair.mp h).2.2.2).countable

theorem HasLebesgueSpectrum.isSpectralSet {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasLebesgueSpectrum Ω Λ) : IsSpectralSet Ω :=
  exists_hasLebesgueSpectrum_iff_isSpectralSet.mp ⟨Λ, h⟩

/-- Unbundled orthogonal-basis characterization of `HasLebesgueSpectrum Ω Λ`: the positive
exponentials $\{e_\lambda : \lambda \in \Lambda\}$ are pairwise orthogonal and span a dense
subspace of $L^2(\Omega)$. -/
theorem hasLebesgueSpectrum_iff_orthogonal {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasLebesgueSpectrum Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        Pairwise (fun l₁ l₂ : Λ ↦ ⟪posExpCharLp Ω l₁.val, posExpCharLp Ω l₂.val⟫_ℂ = 0) ∧
        (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpCharLp Ω l.val)).topologicalClosure = ⊤ := by
  rw [hasLebesgueSpectrum_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ and_congr_right fun hfin ↦ ?_
  let c : ℝ := (volume.real Ω).sqrt
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hspan_eq : Submodule.span ℂ (Set.range fun l : Λ ↦ (c : ℂ)⁻¹ • posExpCharLp Ω l.val) =
      Submodule.span ℂ (Set.range fun l : Λ ↦ posExpCharLp Ω l.val) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨l, rfl⟩; dsimp only
      rw [show posExpCharLp Ω l.val = (c : ℂ) • ((c : ℂ)⁻¹ • posExpCharLp Ω l.val) by
        rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  constructor
  · rintro ⟨b, hb⟩
    have hfun : (fun l : Λ ↦ (c : ℂ)⁻¹ • posExpCharLp Ω l.val) = b := funext fun l ↦ (hb l).symm
    have horth : Orthonormal ℂ (fun l : Λ ↦ (c : ℂ)⁻¹ • posExpCharLp Ω l.val) :=
        hfun ▸ b.orthonormal
    refine ⟨fun l₁ l₂ hne ↦ ?_, by rw [← hspan_eq, hfun]; exact b.dense_span⟩
    have h0 := horth.2 hne; dsimp only at h0 ⊢
    rw [inner_smul_left, inner_smul_right, map_inv₀] at h0
    exact ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero (star_ne_zero.mpr hc_ne)) |>
      mul_eq_zero.mp).resolve_left (inv_ne_zero hc_ne)
  · rintro ⟨hpair, hdense⟩
    have horth : Orthonormal ℂ (fun l : Λ ↦ (c : ℂ)⁻¹ • posExpCharLp Ω l.val) :=
      ⟨fun l ↦ by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        norm_posExpCharLp hfin, inv_mul_cancel₀ hc_pos.ne'],
       fun _ _ hne ↦ by
        have hp := hpair hne; dsimp only at hp ⊢
        rw [inner_smul_left, inner_smul_right, hp, mul_zero, mul_zero]⟩
    have hcl : (⊤ : Submodule ℂ _) ≤
        (Submodule.span ℂ
          (Set.range fun l : Λ ↦ (c : ℂ)⁻¹ • posExpCharLp Ω l.val)).topologicalClosure := by
      rw [hspan_eq, hdense]
    exact ⟨HilbertBasis.mk horth hcl, fun l ↦ congrFun (HilbertBasis.coe_mk horth hcl) l⟩

/-- Scaling a spectral set $\Omega$ by a nonzero real factor $r$ produces a spectral set
$r \cdot \Omega$ (with spectrum $r^{-1} \cdot \Lambda$). -/
theorem IsSpectralSet.smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSpectralSet Ω) {r : ℝ} (hr : r ≠ 0) : IsSpectralSet (r • Ω) := by
  obtain ⟨hmeas, hpos, hfin, Λ, hΛ⟩ := isSpectralSet_iff.mp h
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  have : IsProbabilityMeasure μ := hΛ.isProbabilityMeasure
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := r • ContinuousLinearMap.id ℝ _
  have hT_adj : T.adjoint = r • ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]; simp [T, inner_smul_left, inner_smul_right]
  have hmeas' : MeasurableSet (r • Ω) := by
    rw [show r • Ω = (fun x : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • x) ⁻¹' Ω by
      ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hr]]
    exact hmeas.preimage (by fun_prop)
  let m := Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hvol_smul (s : Set (EuclideanSpace ℝ (Fin d))) :
      volume (r • s) = ENNReal.ofReal (|r| ^ m) * volume s := by
    rw [Measure.addHaar_smul volume r s, abs_pow]
  have habs_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (|r| ^ m) :=
    ENNReal.ofReal_pos.mpr (pow_pos (abs_pos.mpr hr) _)
  have hpos' : 0 < volume (r • Ω) := by rw [hvol_smul]; exact ENNReal.mul_pos habs_pos.ne' hpos.ne'
  have hfin' : volume (r • Ω) < ⊤ := by
    rw [hvol_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  let μ' := (volume (r • Ω))⁻¹ • volume.restrict (r • Ω)
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_normalized_restrict hpos' hfin'
  have hmap : μ.map T = μ' := by
    ext s hs
    have hpre : T ⁻¹' s = r⁻¹ • s := by
      ext x; change r • x ∈ s ↔ x ∈ r⁻¹ • s
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr), inv_inv]
    have hpre_meas : MeasurableSet (r⁻¹ • s) := hpre ▸ hs.preimage T.measurable
    rw [Measure.map_apply T.measurable hs, hpre]; dsimp only [μ, μ']
    rw [smul_apply, smul_apply, Measure.restrict_apply hpre_meas, Measure.restrict_apply hs,
      show r⁻¹ • s ∩ Ω = r⁻¹ • (s ∩ r • Ω) by
        ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr),
          Set.mem_smul_set_iff_inv_smul_mem₀ hr, smul_smul, inv_mul_cancel₀ hr],
      Measure.addHaar_smul volume r⁻¹, abs_pow, abs_inv, inv_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr hr) _), hvol_smul Ω, smul_eq_mul,
      smul_eq_mul, ENNReal.mul_inv (Or.inl habs_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
    ring
  refine isSpectralSet_iff.mpr ⟨hmeas', hpos', hfin', r⁻¹ • Λ, ?_⟩
  rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ; rw [spectralSum_def]
  let eScale : Λ ≃ (r⁻¹ • Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun l ↦ ⟨r⁻¹ • l.val, Set.smul_mem_smul_set l.property⟩
      invFun := fun l ↦ ⟨r • l.val, by
        simpa [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr)] using l.property⟩
      left_inv := fun l ↦ Subtype.ext (by
        change r • (r⁻¹ • l.val) = l.val; rw [smul_smul, mul_inv_cancel₀ hr, one_smul])
      right_inv := fun l ↦ Subtype.ext (by
        change r⁻¹ • (r • l.val) = l.val; rw [smul_smul, inv_mul_cancel₀ hr, one_smul]) }
  rw [← eScale.tsum_eq]
  have hQ := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp hΛ (r • ξ)
  rw [spectralSum_def] at hQ
  refine (tsum_congr fun l ↦ ?_).trans hQ
  change ‖fourierMeasure μ' (ξ + (eScale l).val)‖ ^ 2 = ‖fourierMeasure μ (r • ξ + l.val)‖ ^ 2
  rw [← hmap, fourierMeasure_map_continuousLinearMap, hT_adj]
  change ‖fourierMeasure μ (r • (ξ + r⁻¹ • l.val))‖ ^ 2 = ‖fourierMeasure μ (r • ξ + l.val)‖ ^ 2
  rw [smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul]

end PositiveExpChar

/-! ### 2. Directional core momentum operators on $L^2(\Omega)$ -/

section CoreMomentum

variable {d : ℕ}

private def openInterior (Ω : Set (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨interior Ω, isOpen_interior⟩

private lemma memLp_testFunction_restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓓(openInterior Ω, ℂ)) :
    MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 (volume.restrict Ω) :=
  (φ.continuous.memLp_of_hasCompactSupport (μ := volume) φ.hasCompactSupport).mono_measure
    Measure.restrict_le_self

private def testFunctionToLpΩ (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    𝓓(openInterior Ω, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict Ω) where
  toFun φ := (memLp_testFunction_restrict Ω φ).toLp φ
  map_add' φ ψ := Lp.ext <| by
    filter_upwards [(memLp_testFunction_restrict Ω (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((memLp_testFunction_restrict Ω φ).toLp φ)
        ((memLp_testFunction_restrict Ω ψ).toLp ψ),
      (memLp_testFunction_restrict Ω φ).coeFn_toLp,
      (memLp_testFunction_restrict Ω ψ).coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c φ := Lp.ext <| by
    filter_upwards [(memLp_testFunction_restrict Ω (c • φ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_testFunction_restrict Ω φ).toLp φ),
      (memLp_testFunction_restrict Ω φ).coeFn_toLp] with x hc hsmul h1
    dsimp only [RingHom.id_apply]; rw [hc, hsmul, Pi.smul_apply, h1]; rfl

private lemma testFunctionToLpΩ_ae_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓓(openInterior Ω, ℂ)) :
    (testFunctionToLpΩ Ω φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] φ :=
  (memLp_testFunction_restrict Ω φ).coeFn_toLp

private lemma testFunctionToLpΩ_injective (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (testFunctionToLpΩ Ω) := by
  intro φ ψ hLp
  have haeInt : (φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (interior Ω)] ψ :=
    ae_mono (Measure.restrict_mono interior_subset le_rfl)
      ((testFunctionToLpΩ_ae_eq Ω φ).symm.trans
        ((Lp.ext_iff.mp hLp).trans (testFunctionToLpΩ_ae_eq Ω ψ)))
  have hsub : {x | (φ : EuclideanSpace ℝ (Fin d) → ℂ) x ≠ ψ x} ⊆ interior Ω := fun x hx ↦ by
    by_contra hxO
    exact hx (by rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxO (φ.tsupport_subset hc),
      image_eq_zero_of_notMem_tsupport fun hc ↦ hxO (ψ.tsupport_subset hc)])
  have hzero : volume {x | (φ : EuclideanSpace ℝ (Fin d) → ℂ) x ≠ ψ x} = 0 := by
    have h0 := ae_iff.mp haeInt
    rwa [Measure.restrict_apply' isOpen_interior.measurableSet,
      Set.inter_eq_self_of_subset_left hsub] at h0
  have hemp := (isOpen_ne_fun φ.continuous ψ.continuous).measure_eq_zero_iff volume |>.mp hzero
  exact TestFunction.ext fun x ↦ not_not.mp fun hx ↦ Set.eq_empty_iff_forall_notMem.mp hemp x hx

/-- The core directional momentum operator $\frac{1}{2\pi i}\frac{\partial}{\partial x_j}$ on
$L^2(\Omega)$, whose domain consists of the $L^2(\Omega)$ classes of smooth compactly supported
test functions supported in $\mathrm{int}(\Omega)$ (equal to $\Omega$ whenever `IsOpen Ω`). -/
def coreMomentumOp (Ω : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) where
  domain := LinearMap.range (testFunctionToLpΩ Ω)
  toFun := ((2 * Real.pi * Complex.I)⁻¹ •
      ((testFunctionToLpΩ Ω).comp
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℂ
          (EuclideanSpace.single j (1 : ℝ))).toLinearMap)).comp
    (LinearEquiv.ofInjective (testFunctionToLpΩ Ω) (testFunctionToLpΩ_injective Ω)).symm.toLinearMap

/-- All coordinate core momentum operators on $\Omega$ share the same test-function domain. -/
theorem coreMomentumOp_domain_eq (Ω : Set (EuclideanSpace ℝ (Fin d))) (j k : Fin d) :
    (coreMomentumOp Ω j).domain = (coreMomentumOp Ω k).domain := (rfl)

private lemma coreMomentumOp_apply_testFunctionToLpΩ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (j : Fin d) (φ : 𝓓(openInterior Ω, ℂ)) :
    coreMomentumOp Ω j ⟨testFunctionToLpΩ Ω φ, ⟨φ, rfl⟩⟩ =
      (2 * Real.pi * Complex.I)⁻¹ •
        testFunctionToLpΩ Ω
          (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℂ (EuclideanSpace.single j (1 : ℝ)) φ) := by
  change (2 * Real.pi * Complex.I)⁻¹ • testFunctionToLpΩ Ω
    (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℂ (EuclideanSpace.single j (1 : ℝ))
      ((LinearEquiv.ofInjective (testFunctionToLpΩ Ω) (testFunctionToLpΩ_injective Ω)).symm
        ⟨testFunctionToLpΩ Ω φ, ⟨φ, rfl⟩⟩)) = _
  have hsymm : (LinearEquiv.ofInjective (testFunctionToLpΩ Ω) (testFunctionToLpΩ_injective Ω)).symm
      ⟨testFunctionToLpΩ Ω φ, ⟨φ, rfl⟩⟩ = φ := by
    apply (LinearEquiv.ofInjective (testFunctionToLpΩ Ω) (testFunctionToLpΩ_injective Ω)).injective
    rw [LinearEquiv.apply_symm_apply]; rfl
  rw [hsymm]

/-- On an open set $\Omega \subseteq \mathbb{R}^d$, $f \in L^2(\Omega)$ belongs to the domain of
`coreMomentumOp Ω j` if and only if $f$ agrees almost everywhere on $\Omega$ with a smooth
compactly supported function $\varphi : \mathbb{R}^d \to \mathbb{C}$ satisfying
$\mathrm{tsupport}(\varphi) \subseteq \Omega$. -/
theorem mem_coreMomentumOp_domain_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    (j : Fin d) (f : Lp ℂ 2 (volume.restrict Ω)) :
    f ∈ (coreMomentumOp Ω j).domain ↔
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Ω ∧ (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] φ := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, φ.contDiff, φ.hasCompactSupport,
      φ.tsupport_subset.trans (by simp [openInterior, hopen.interior_eq]),
      testFunctionToLpΩ_ae_eq Ω φ⟩
  · rintro ⟨φ, hsmooth, hcomp, hsupp, hae⟩
    let ψ : 𝓓(openInterior Ω, ℂ) :=
      ⟨φ, hsmooth, hcomp, by simpa [openInterior, hopen.interior_eq] using hsupp⟩
    exact ⟨ψ, Lp.ext ((testFunctionToLpΩ_ae_eq Ω ψ).trans hae.symm)⟩

/-- Pointwise almost-everywhere action of `coreMomentumOp Ω j` on a test-function representative
$\varphi \in C_c^\infty(\Omega)$. -/
theorem coreMomentumOp_apply_ae {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    (j : Fin d) {f : Lp ℂ 2 (volume.restrict Ω)} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hcomp : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω)
    (hae : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] φ) :
    ∃ hf : f ∈ (coreMomentumOp Ω j).domain,
      (coreMomentumOp Ω j ⟨f, hf⟩ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
        fun x ↦
          (2 * Real.pi * Complex.I)⁻¹ * lineDeriv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
  let ψ : 𝓓(openInterior Ω, ℂ) :=
    ⟨φ, hsmooth, hcomp, by simpa [openInterior, hopen.interior_eq] using hsupp⟩
  have hf_eq : f = testFunctionToLpΩ Ω ψ := Lp.ext (hae.trans (testFunctionToLpΩ_ae_eq Ω ψ).symm)
  refine ⟨⟨ψ, hf_eq.symm⟩, ?_⟩
  rw [show (⟨f, ⟨ψ, hf_eq.symm⟩⟩ : (coreMomentumOp Ω j).domain) = ⟨testFunctionToLpΩ Ω ψ, ⟨ψ, rfl⟩⟩
    from Subtype.ext hf_eq, coreMomentumOp_apply_testFunctionToLpΩ]
  let dψ := TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℂ (EuclideanSpace.single j (1 : ℝ)) ψ
  filter_upwards [Lp.coeFn_smul (2 * Real.pi * Complex.I)⁻¹ (testFunctionToLpΩ Ω dψ),
    testFunctionToLpΩ_ae_eq Ω dψ] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hd : dψ x = lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x (EuclideanSpace.single j 1) :=
    TestFunction.lineDerivCLM_apply_of_le le_top
  rw [hd]; rfl

/-- On any open subset $\Omega \subseteq \mathbb{R}^d$, the domain of `coreMomentumOp Ω j` is dense
in $L^2(\Omega)$. -/
theorem dense_coreMomentumOp_domain {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    (j : Fin d) : Dense ((coreMomentumOp Ω j).domain : Set (Lp ℂ 2 (volume.restrict Ω))) := by
  suffices htop : ((coreMomentumOp Ω j).domain).topologicalClosure = ⊤ by
    intro f; rw [← Submodule.topologicalClosure_coe, htop]; trivial
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hloc : LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin d) → ℂ) Ω volume :=
    MeasureTheory.Lp.locallyIntegrableOn f one_le_two
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → (f : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
    refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun g hg_diff hg_comp hg_supp ↦ ?_
    let φfn : EuclideanSpace ℝ (Fin d) → ℂ := Complex.ofReal ∘ g
    let φ : 𝓓(openInterior Ω, ℂ) :=
      ⟨φfn, Complex.ofRealCLM.contDiff.comp hg_diff, hg_comp.comp_left Complex.ofReal_zero,
        by
          change tsupport (Complex.ofReal ∘ g) ⊆ interior Ω
          rw [hopen.interior_eq]
          exact Set.Subset.trans (tsupport_comp_subset Complex.ofReal_zero g) hg_supp⟩
    have hinner0 : ⟪testFunctionToLpΩ Ω φ, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf (testFunctionToLpΩ Ω φ) ⟨φ, rfl⟩
    rw [L2.inner_def] at hinner0
    have hrestr : ∫ x in Ω, ⟪(testFunctionToLpΩ Ω φ : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ ∂volume =
        ∫ x in Ω, g x • (f : _ → ℂ) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [testFunctionToLpΩ_ae_eq Ω φ] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
      change starRingEnd ℂ (g x : ℂ) * (f : _ → ℂ) x = g x • (f : _ → ℂ) x
      rw [Complex.conj_ofReal, Complex.real_smul]
    rw [hrestr, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hg_supp hc), zero_smul]] at hinner0
    exact hinner0
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' hopen.measurableSet).mpr hae,
    Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx h0
  rw [hx, h0, Pi.zero_apply]

/-- Every directional core momentum operator `coreMomentumOp Ω j` is symmetric
(`IsFormalAdjoint`) via integration by parts against compactly supported test functions. -/
theorem coreMomentumOp_isFormalAdjoint (Ω : Set (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    (coreMomentumOp Ω j).IsFormalAdjoint (coreMomentumOp Ω j) := by
  rintro ⟨_, ⟨φ, rfl⟩⟩ ⟨_, ⟨ψ, rfl⟩⟩
  rw [coreMomentumOp_apply_testFunctionToLpΩ, coreMomentumOp_apply_testFunctionToLpΩ]
  let v := EuclideanSpace.single j (1 : ℝ)
  let dφ := TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℂ v φ
  let dψ := TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℂ v ψ
  let c : ℂ := (2 * Real.pi * Complex.I)⁻¹
  have hc_conj : starRingEnd ℂ c = -c := by
    simp only [c, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, inv_neg]
  change ⟪c • testFunctionToLpΩ Ω dφ, testFunctionToLpΩ Ω ψ⟫_ℂ =
    ⟪testFunctionToLpΩ Ω φ, c • testFunctionToLpΩ Ω dψ⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hc_conj, L2.inner_def, L2.inner_def]
  have hdφ_fn (x) : (dφ : EuclideanSpace ℝ (Fin d) → ℂ) x = fderiv ℝ (φ : _ → ℂ) x v := by
    rw [show dφ x = lineDeriv ℝ (φ : _ → ℂ) x v from TestFunction.lineDerivCLM_apply_of_le le_top,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hdψ_fn (x) : (dψ : EuclideanSpace ℝ (Fin d) → ℂ) x = fderiv ℝ (ψ : _ → ℂ) x v := by
    rw [show dψ x = lineDeriv ℝ (ψ : _ → ℂ) x v from TestFunction.lineDerivCLM_apply_of_le le_top,
      (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hL : ∫ x in Ω, ⟪(testFunctionToLpΩ Ω dφ : _ → ℂ) x, (testFunctionToLpΩ Ω ψ : _ → ℂ) x⟫_ℂ
      ∂volume = ∫ x, fderiv ℝ (fun y ↦ star (φ y)) x v * ψ x ∂volume := by
    trans ∫ x in Ω, fderiv ℝ (fun y ↦ star (φ y)) x v * ψ x ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [testFunctionToLpΩ_ae_eq Ω dφ, testFunctionToLpΩ_ae_eq Ω ψ] with x h1 h2
      rw [h1, h2, hdφ_fn, RCLike.inner_apply, mul_comm, ← Complex.star_def]; congr 1
      have hd_star := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
        ((φ.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv
      simpa [Function.comp_def] using (congrArg (fun L ↦ L v) hd_star).symm
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        have hxI : x ∉ interior Ω := fun hi ↦ hxΩ (interior_subset hi)
        rw [image_eq_zero_of_notMem_tsupport (f := (ψ : _ → ℂ)) fun hc ↦ hxI (ψ.tsupport_subset hc),
          mul_zero]
  have hR : ∫ x in Ω, ⟪(testFunctionToLpΩ Ω φ : _ → ℂ) x, (testFunctionToLpΩ Ω dψ : _ → ℂ) x⟫_ℂ
      ∂volume = ∫ x, star (φ x) * fderiv ℝ (ψ : _ → ℂ) x v ∂volume := by
    trans ∫ x in Ω, star (φ x) * fderiv ℝ (ψ : _ → ℂ) x v ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [testFunctionToLpΩ_ae_eq Ω φ, testFunctionToLpΩ_ae_eq Ω dψ] with x h1 h2
      rw [h1, h2, hdψ_fn, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        have hxI : x ∉ interior Ω := fun hi ↦ hxΩ (interior_subset hi)
        rw [← hdψ_fn x, image_eq_zero_of_notMem_tsupport fun hc ↦ hxI (dψ.tsupport_subset hc),
          mul_zero]
  rw [hL, hR]
  let sφ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ star (φ y)
  have hsφ_diff : ContDiff ℝ (⊤ : ℕ∞) sφ := Complex.conjCLE.contDiff.comp φ.contDiff
  have hsφ_comp : HasCompactSupport sφ := φ.hasCompactSupport.comp_left (star_zero (R := ℂ))
  have hdf_sφ : Continuous fun x ↦ fderiv ℝ sφ x v :=
    ((hsφ_diff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  have hdf_ψ : Continuous fun x ↦ fderiv ℝ (ψ : _ → ℂ) x v :=
    ((ψ.contDiff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := sφ) (g := (ψ : _ → ℂ)) (v := v)
    ((hdf_sφ.mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left)
    ((hsφ_diff.continuous.mul hdf_ψ).integrable_of_hasCompactSupport hsφ_comp.mul_right)
    ((hsφ_diff.continuous.mul ψ.continuous).integrable_of_hasCompactSupport hsφ_comp.mul_right)
    (fun x _ ↦ hsφ_diff.differentiable (by simp) x)
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  change -c * ∫ x, fderiv ℝ sφ x v * ψ x ∂volume = c * ∫ x, sφ x * fderiv ℝ (ψ : _ → ℂ) x v ∂volume
  rw [hibp]; ring

end CoreMomentum

/-! ### 3. Commuting momentum extensions and Euclidean unitary representations -/

section MomentumExtensionAndUnitaryRep

open TauCeti.ProjValMeasure (expISymbol pvmUnitaryGroup isUnitary_pvmUnitaryGroup)
open TauCeti.Semigroups (StronglyContinuousGroup)

variable {d : ℕ}

/-- A family `H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)` is a
**commuting momentum extension** on $\Omega$ if each `H j` is self-adjoint, extends
`coreMomentumOp Ω j`, and all pairs `H j`, `H k` strongly commute. -/
def IsCommutingMomentumExtension (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)) : Prop :=
  (∀ j, IsSelfAdjoint (H j)) ∧ (∀ j, coreMomentumOp Ω j ≤ H j) ∧
    ∀ j k, (H j).StronglyCommute (H k)

theorem isCommutingMomentumExtension_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)) :
    IsCommutingMomentumExtension Ω H ↔
      (∀ j, IsSelfAdjoint (H j)) ∧ (∀ j, coreMomentumOp Ω j ≤ H j) ∧
        ∀ j k, (H j).StronglyCommute (H k) := Iff.rfl

theorem IsCommutingMomentumExtension.isSelfAdjoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (h : IsCommutingMomentumExtension Ω H) (j : Fin d) : IsSelfAdjoint (H j) := h.1 j

theorem IsCommutingMomentumExtension.coreMomentumOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (h : IsCommutingMomentumExtension Ω H) (j : Fin d) : coreMomentumOp Ω j ≤ H j := h.2.1 j

theorem IsCommutingMomentumExtension.stronglyCommute {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (h : IsCommutingMomentumExtension Ω H) (j k : Fin d) : (H j).StronglyCommute (H k) := h.2.2 j k

/-- A subset $\Omega \subseteq \mathbb{R}^d$ has the **momentum extension property** if its
directional core momentum operators admit a family of strongly commuting self-adjoint extensions. -/
def HasMomentumExtensionProperty (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ H, IsCommutingMomentumExtension Ω H

theorem hasMomentumExtensionProperty_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasMomentumExtensionProperty Ω ↔ ∃ H, IsCommutingMomentumExtension Ω H := Iff.rfl

/-- A strongly continuous unitary representation of `EuclideanSpace ℝ (Fin d)` on a complex
inner-product space `E`. -/
def IsEuclideanUnitaryRep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)) : Prop :=
  U 0 = 1 ∧ (∀ t₁ t₂, U (t₁ + t₂) = U t₁ * U t₂) ∧
    (∀ f : E, Continuous fun t ↦ U t f) ∧
    ∀ t (f g : E), ⟪U t f, U t g⟫_ℂ = ⟪f, g⟫_ℂ

theorem isEuclideanUnitaryRep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)) :
    IsEuclideanUnitaryRep U ↔
      U 0 = 1 ∧ (∀ t₁ t₂, U (t₁ + t₂) = U t₁ * U t₂) ∧
        (∀ f : E, Continuous fun t ↦ U t f) ∧
        ∀ t (f g : E), ⟪U t f, U t g⟫_ℂ = ⟪f, g⟫_ℂ := Iff.rfl

namespace IsEuclideanUnitaryRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)} (hU : IsEuclideanUnitaryRep U)

include hU

theorem map_zero : U 0 = 1 := hU.1

theorem map_add (t₁ t₂ : EuclideanSpace ℝ (Fin d)) : U (t₁ + t₂) = U t₁ * U t₂ := hU.2.1 t₁ t₂

theorem continuous_apply (f : E) : Continuous fun t ↦ U t f := hU.2.2.1 f

theorem inner_map_map (t : EuclideanSpace ℝ (Fin d)) (f g : E) :
    ⟪U t f, U t g⟫_ℂ = ⟪f, g⟫_ℂ := hU.2.2.2 t f g

theorem commute (t₁ t₂ : EuclideanSpace ℝ (Fin d)) : Commute (U t₁) (U t₂) := by
  rw [Commute, SemiconjBy, ← hU.map_add, ← hU.map_add, add_comm]

theorem mul_neg (t : EuclideanSpace ℝ (Fin d)) : U t * U (-t) = 1 := by
  rw [← hU.map_add, add_neg_cancel, hU.map_zero]

theorem neg_mul (t : EuclideanSpace ℝ (Fin d)) : U (-t) * U t = 1 := by
  rw [← hU.map_add, neg_add_cancel, hU.map_zero]

@[simp] theorem norm_map (t : EuclideanSpace ℝ (Fin d)) (f : E) : ‖U t f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := hU.inner_map_map t f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h; exact_mod_cast h

theorem opNorm_le_one (t : EuclideanSpace ℝ (Fin d)) : ‖U t‖ ≤ 1 :=
  (U t).opNorm_le_bound zero_le_one fun f ↦ by rw [hU.norm_map, one_mul]

theorem star_eq_neg [CompleteSpace E] (t : EuclideanSpace ℝ (Fin d)) :
    star (U t) = U (-t) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hfg : U t (U (-t) g) = g := by
    have := congrArg (fun T : E →L[ℂ] E ↦ T g) (hU.mul_neg t)
    simpa [ContinuousLinearMap.mul_def] using this
  calc ⟪U t f, g⟫_ℂ = ⟪U t f, U t (U (-t) g)⟫_ℂ := by rw [hfg]
    _ = ⟪f, U (-t) g⟫_ℂ := hU.inner_map_map t f (U (-t) g)

theorem mem_unitary [CompleteSpace E] (t : EuclideanSpace ℝ (Fin d)) :
    U t ∈ unitary (E →L[ℂ] E) :=
  Unitary.mem_iff.mpr ⟨by rw [hU.star_eq_neg, hU.neg_mul], by rw [hU.star_eq_neg, hU.mul_neg]⟩

/-- The `j`-th coordinate one-parameter unitary group `s ↦ U (s • e_j)`. -/
def coordUnitaryGroup (j : Fin d) : StronglyContinuousGroup E where
  toFun s := (U (s • EuclideanSpace.single j (1 : ℝ))).restrictScalars ℝ
  map_zero' := by ext x; simp [hU.map_zero]
  map_add' s₁ s₂ := by ext x; simp [add_smul, hU.map_add]
  continuousAt_zero' x := by
    change ContinuousAt (fun s : ℝ ↦ U (s • EuclideanSpace.single j (1 : ℝ)) x) 0
    exact ((hU.continuous_apply x).comp (continuous_id.smul continuous_const)).continuousAt

theorem isUnitary_coordUnitaryGroup (j : Fin d) : (hU.coordUnitaryGroup j).IsUnitary :=
  StronglyContinuousGroup.IsUnitary.intro fun _s x y ↦ hU.inner_map_map _ x y

/-- The `2π`-normalized self-adjoint coordinate generator `(2π)⁻¹ • stoneGenerator` of
`s ↦ U (s • e_j)`, satisfying `U (s • e_j) = ∫ exp(2π i s λ) dP(λ)`. -/
def coordMomentumGenerator (j : Fin d) : E →ₗ.[ℂ] E :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) •
    (hU.coordUnitaryGroup j).stoneGenerator (hU.isUnitary_coordUnitaryGroup j)

theorem isSelfAdjoint_coordMomentumGenerator [CompleteSpace E] (j : Fin d) :
    IsSelfAdjoint (hU.coordMomentumGenerator j) :=
  LinearPMap.isSelfAdjoint_real_smul
    ((hU.coordUnitaryGroup j).isSelfAdjoint_stoneGenerator (hU.isUnitary_coordUnitaryGroup j))
    (inv_ne_zero (by positivity))

theorem integral_expISymbol_coordMomentumGenerator [CompleteSpace E] (j : Fin d) (s : ℝ) :
    ((hU.coordMomentumGenerator j).realSpectralPVM
      (hU.isSelfAdjoint_coordMomentumGenerator j)).integral (expISymbol (2 * Real.pi * s)) =
      U (s • EuclideanSpace.single j (1 : ℝ)) := by
  let A := hU.coordMomentumGenerator j
  have hA := hU.isSelfAdjoint_coordMomentumGenerator j
  let G := hU.coordUnitaryGroup j
  have hG := hU.isUnitary_coordUnitaryGroup j
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hgenG : G.complexGenerator hG = Complex.I • (((2 * Real.pi : ℝ) : ℂ) • A) := by
    rw [G.complexGenerator_eq_I_smul_stoneGenerator hG]; dsimp only [A, coordMomentumGenerator]
    rw [smul_smul, smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h2pi,
      Complex.ofReal_one, mul_one]
  let P₂ := (A.realSpectralPVM hA).map (fun x : ℝ ↦ (2 * Real.pi) * x)
    (continuous_const.mul continuous_id).measurable
  have hG_eq : G = pvmUnitaryGroup P₂ :=
    StronglyContinuousGroup.eq_of_complexGenerator_eq hG (isUnitary_pvmUnitaryGroup P₂)
      (hgenG.trans (LinearPMap.pvmUnitaryGroup_two_pi_complexGenerator hA).symm)
  ext x
  have hx : G s x = (pvmUnitaryGroup P₂) s x :=
    congrArg (fun M : StronglyContinuousGroup E ↦ M s x) hG_eq
  change ((A.realSpectralPVM hA).integral (expISymbol (2 * Real.pi * s))) x = G s x
  rw [hx, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, TauCeti.ProjValMeasure.integral_map]
  congr 2; ext u
  simp only [TauCeti.ProjValMeasure.expISymbol_apply,
    TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, Complex.ofReal_mul]
  congr 1; ring

theorem stronglyCommute_coordMomentumGenerator [CompleteSpace E] (j k : Fin d) :
    (hU.coordMomentumGenerator j).StronglyCommute (hU.coordMomentumGenerator k) := by
  refine ((LinearPMap.stronglyCommute_tfae (hU.isSelfAdjoint_coordMomentumGenerator j)
    (hU.isSelfAdjoint_coordMomentumGenerator k)).out 4 1).mp fun s r ↦ ?_
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show s = 2 * Real.pi * ((2 * Real.pi)⁻¹ * s) by field_simp [h2pi],
    show r = 2 * Real.pi * ((2 * Real.pi)⁻¹ * r) by field_simp [h2pi],
    hU.integral_expISymbol_coordMomentumGenerator, hU.integral_expISymbol_coordMomentumGenerator]
  exact hU.commute _ _

end IsEuclideanUnitaryRep

private lemma list_prod_one {ι M : Type*} [Monoid M] (l : List ι) :
    (l.map fun _ ↦ (1 : M)).prod = 1 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, one_mul, ih]

private lemma commute_list_prod_right {ι M : Type*} [Monoid M] {x : M} {f : ι → M}
    (l : List ι) (h : ∀ i, Commute x (f i)) : Commute x (l.map f).prod := by
  induction l with
  | nil => exact Commute.one_right x
  | cons i tl ih => rw [List.map_cons, List.prod_cons]; exact (h i).mul_right ih

private lemma list_prod_mul_of_comm {ι M : Type*} [Monoid M] {a b : ι → M}
    (l : List ι) (hab : ∀ i j, Commute (a i) (b j)) :
    (l.map fun i ↦ a i * b i).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, ih]
    calc (a i * b i) * ((tl.map a).prod * (tl.map b).prod)
        = a i * (b i * (tl.map a).prod) * (tl.map b).prod := by simp [mul_assoc]
      _ = a i * ((tl.map a).prod * b i) * (tl.map b).prod := by
          rw [(commute_list_prod_right tl fun j ↦ (hab j i).symm).eq]
      _ = (a i * (tl.map a).prod) * (b i * (tl.map b).prod) := by simp [mul_assoc]

private lemma list_prod_eq_single {ι M : Type*} [Monoid M] {a : ι → M}
    {l : List ι} (hnodup : l.Nodup) {j : ι} (hj : j ∈ l) (h1 : ∀ i, i ≠ j → a i = 1) :
    (l.map a).prod = a j := by
  induction l with
  | nil => cases hj
  | cons i tl ih =>
    rw [List.nodup_cons] at hnodup; rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hj with rfl | hj_tl
    · rw [List.map_congr_left (g := fun _ ↦ (1 : M))
        fun k hk ↦ h1 k (fun hkj ↦ hnodup.1 (hkj ▸ hk)), list_prod_one, mul_one]
    · rw [h1 i (fun hij ↦ hnodup.1 (hij ▸ hj_tl)), one_mul, ih hnodup.2 hj_tl]

private lemma continuous_list_prod_clm_apply {X E ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (W : ι → X → (E →L[ℂ] E))
    (hnorm : ∀ i x, ‖W i x‖ ≤ 1) (hcont : ∀ i (v : E), Continuous fun x ↦ W i x v)
    (l : List ι) (v : E) : Continuous fun x ↦ ((l.map fun i ↦ W i x).prod) v := by
  induction l generalizing v with
  | nil => simpa using continuous_const
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rw [continuous_iff_continuousAt]; intro x₀
    change Tendsto _ (𝓝 x₀) (𝓝 _)
    rw [Metric.tendsto_nhds]; intro ε hε
    have h₁ : ∀ᶠ x in 𝓝 x₀, dist (((tl.map fun j ↦ W j x).prod) v)
        (((tl.map fun j ↦ W j x₀).prod) v) < ε / 2 :=
      Metric.tendsto_nhds.mp (ih v).continuousAt (ε / 2) (half_pos hε)
    have h₂ : ∀ᶠ x in 𝓝 x₀, dist (W i x (((tl.map fun j ↦ W j x₀).prod) v))
        (W i x₀ (((tl.map fun j ↦ W j x₀).prod) v)) < ε / 2 :=
      Metric.tendsto_nhds.mp (hcont i (((tl.map fun j ↦ W j x₀).prod) v)).continuousAt
        (ε / 2) (half_pos hε)
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    set g := fun y ↦ ((tl.map fun j ↦ W j y).prod) v
    rw [dist_eq_norm] at hx₁ hx₂ ⊢
    calc ‖W i x (g x) - W i x₀ (g x₀)‖
        ≤ ‖W i x (g x - g x₀)‖ + ‖W i x (g x₀) - W i x₀ (g x₀)‖ := by
          simpa [map_sub, sub_add_sub_cancel] using
            norm_add_le (W i x (g x - g x₀)) (W i x (g x₀) - W i x₀ (g x₀))
      _ ≤ 1 * ‖g x - g x₀‖ + ‖W i x (g x₀) - W i x₀ (g x₀)‖ :=
          add_le_add (((W i x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hnorm i x) (norm_nonneg _))) le_rfl
      _ < ε / 2 + ε / 2 := by rw [one_mul]; exact add_lt_add hx₁ hx₂
      _ = ε := add_halves ε

private def coordUnitaryFactor {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) (s : ℝ) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  ((H j).realSpectralPVM (hH.isSelfAdjoint j)).integral (expISymbol (2 * Real.pi * s))

/-- The strongly continuous Euclidean unitary representation
$U(t) = \prod_{j=1}^d \int_{\mathbb{R}} e^{2\pi i t_j \lambda}\,\mathrm{d}P_{H_j}(\lambda)$
generated by a commuting momentum extension `H`. -/
def unitaryRepOfMomentumExtension {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (t : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  ((List.finRange d).map fun j ↦ coordUnitaryFactor hH j (t j)).prod

private lemma commute_coordUnitaryFactor {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j k : Fin d) (s r : ℝ) :
    Commute (coordUnitaryFactor hH j s) (coordUnitaryFactor hH k r) := by
  have hcomm : ∀ u v : ℝ,
      Commute (((H j).realSpectralPVM (hH.isSelfAdjoint j)).integral (expISymbol u))
        (((H k).realSpectralPVM (hH.isSelfAdjoint k)).integral (expISymbol v)) :=
    ((LinearPMap.stronglyCommute_tfae (hH.isSelfAdjoint j) (hH.isSelfAdjoint k)).out 1 4).mp
      (hH.stronglyCommute j k)
  exact hcomm (2 * Real.pi * s) (2 * Real.pi * r)

private lemma coordUnitaryFactor_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) :
    coordUnitaryFactor hH j 0 = 1 := by
  simp [coordUnitaryFactor]

private lemma coordUnitaryFactor_add {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) (s₁ s₂ : ℝ) :
    coordUnitaryFactor hH j (s₁ + s₂) =
      coordUnitaryFactor hH j s₁ * coordUnitaryFactor hH j s₂ := by
  simp only [coordUnitaryFactor, mul_add, TauCeti.ProjValMeasure.expISymbol_add, map_mul]

private lemma coordUnitaryFactor_inner {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) (s : ℝ)
    (f g : Lp ℂ 2 (volume.restrict Ω)) :
    ⟪coordUnitaryFactor hH j s f, coordUnitaryFactor hH j s g⟫_ℂ = ⟪f, g⟫_ℂ := by
  have happly (u : Lp ℂ 2 (volume.restrict Ω)) :
      coordUnitaryFactor hH j s u =
        pvmUnitaryGroup ((H j).realSpectralPVM (hH.isSelfAdjoint j)) (2 * Real.pi * s) u := by
    rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]; rfl
  rw [happly f, happly g]
  exact (isUnitary_pvmUnitaryGroup ((H j).realSpectralPVM (hH.isSelfAdjoint j))).inner_map_map
    (2 * Real.pi * s) f g

private lemma coordUnitaryFactor_opNorm_le_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) (s : ℝ) :
    ‖coordUnitaryFactor hH j s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    apply le_of_eq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := coordUnitaryFactor_inner hH j s f f
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h

private lemma coordUnitaryFactor_continuous_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) (f : Lp ℂ 2 (volume.restrict Ω)) :
    Continuous fun t : EuclideanSpace ℝ (Fin d) ↦ coordUnitaryFactor hH j (t j) f := by
  have hcont : Continuous fun t : EuclideanSpace ℝ (Fin d) ↦
      pvmUnitaryGroup ((H j).realSpectralPVM (hH.isSelfAdjoint j)) (2 * Real.pi * t j) f :=
    ((pvmUnitaryGroup ((H j).realSpectralPVM (hH.isSelfAdjoint j))).continuous_orbit f).comp
      (continuous_const.mul (EuclideanSpace.proj j).continuous)
  refine hcont.congr fun t ↦ ?_
  rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]; rfl

/-- `unitaryRepOfMomentumExtension hH` is a strongly continuous unitary representation of
`EuclideanSpace ℝ (Fin d)`. -/
theorem isEuclideanUnitaryRep_unitaryRepOfMomentumExtension
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) :
    IsEuclideanUnitaryRep (unitaryRepOfMomentumExtension hH) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [unitaryRepOfMomentumExtension, PiLp.zero_apply, coordUnitaryFactor_zero,
      list_prod_one]
  · intro t₁ t₂
    simp only [unitaryRepOfMomentumExtension, PiLp.add_apply, coordUnitaryFactor_add]
    exact list_prod_mul_of_comm _ fun j k ↦ commute_coordUnitaryFactor hH j k (t₁ j) (t₂ k)
  · intro f
    dsimp only [unitaryRepOfMomentumExtension]
    exact continuous_list_prod_clm_apply
      (fun j (t : EuclideanSpace ℝ (Fin d)) ↦ coordUnitaryFactor hH j (t j))
      (fun j t ↦ coordUnitaryFactor_opNorm_le_one hH j (t j))
      (fun j v ↦ coordUnitaryFactor_continuous_apply hH j v)
      (List.finRange d) f
  · intro t f g
    dsimp only [unitaryRepOfMomentumExtension]
    induction (List.finRange d) generalizing f g with
    | nil => simp
    | cons j tl ih =>
      simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
      rw [coordUnitaryFactor_inner, ih]

theorem unitaryRepOfMomentumExtension_single {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) (s : ℝ) :
    unitaryRepOfMomentumExtension hH (s • EuclideanSpace.single j (1 : ℝ)) =
      ((H j).realSpectralPVM (hH.isSelfAdjoint j)).integral (expISymbol (2 * Real.pi * s)) := by
  dsimp only [unitaryRepOfMomentumExtension]
  rw [list_prod_eq_single (List.nodup_finRange d) (List.mem_finRange j)]
  · simp [coordUnitaryFactor]
  · intro k hk; simp [coordUnitaryFactor, hk]

/-- The `j`-th coordinate generator of `unitaryRepOfMomentumExtension hH` recovers `H j`. -/
theorem coordMomentumGenerator_unitaryRepOfMomentumExtension
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) (j : Fin d) :
    (isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH).coordMomentumGenerator j = H j := by
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let P₂ := ((H j).realSpectralPVM (hH.isSelfAdjoint j)).map (fun x : ℝ ↦ (2 * Real.pi) * x)
    (continuous_const.mul continuous_id).measurable
  have hG_eq : hU.coordUnitaryGroup j = pvmUnitaryGroup P₂ := by
    refine StronglyContinuousGroup.ext fun s ↦ ContinuousLinearMap.ext fun f ↦ ?_
    rw [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
    change unitaryRepOfMomentumExtension hH (s • EuclideanSpace.single j 1) f =
      P₂.integral (expISymbol s) f
    rw [unitaryRepOfMomentumExtension_single, TauCeti.ProjValMeasure.integral_map]
    congr 2; ext u
    simp only [TauCeti.ProjValMeasure.expISymbol_apply,
      TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, Complex.ofReal_mul]
    congr 1; ring
  have hgen : (hU.coordUnitaryGroup j).complexGenerator (hU.isUnitary_coordUnitaryGroup j) =
      Complex.I • (((2 * Real.pi : ℝ) : ℂ) • H j) := by
    have h1 : ∀ (G₁ G₂ : StronglyContinuousGroup (Lp ℂ 2 (volume.restrict Ω)))
        (h₁ : G₁.IsUnitary) (h₂ : G₂.IsUnitary),
        G₁ = G₂ → G₁.complexGenerator h₁ = G₂.complexGenerator h₂ := by rintro G _ h₁ h₂ rfl; rfl
    exact (h1 _ _ _ (isUnitary_pvmUnitaryGroup P₂) hG_eq).trans
      (LinearPMap.pvmUnitaryGroup_two_pi_complexGenerator (hH.isSelfAdjoint j))
  dsimp only [IsEuclideanUnitaryRep.coordMomentumGenerator]
  rw [StronglyContinuousGroup.stoneGenerator_def, hgen, smul_smul, smul_smul, smul_smul]
  have h2piC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi
  rw [show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (-Complex.I) * Complex.I *
      ((2 * Real.pi : ℝ) : ℂ) = 1 by
    rw [Complex.ofReal_inv, mul_assoc (((2 * Real.pi : ℝ) : ℂ)⁻¹),
      neg_mul, Complex.I_mul_I, neg_neg, mul_one, inv_mul_cancel₀ h2piC], one_smul]

private lemma euclidean_eq_sum_single (t : EuclideanSpace ℝ (Fin d)) :
    t = ∑ j : Fin d, t j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [EuclideanSpace.single]

/-- Every commuting momentum extension `H` generates a unique strongly continuous Euclidean
unitary representation `U` whose coordinate momentum generators equal `H`. -/
theorem existsUnique_unitaryRep_of_isCommutingMomentumExtension
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) :
    ∃! U : EuclideanSpace ℝ (Fin d) →
        (Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)),
      ∃ hU : IsEuclideanUnitaryRep U, ∀ j, hU.coordMomentumGenerator j = H j := by
  refine ⟨unitaryRepOfMomentumExtension hH,
    ⟨isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH,
      coordMomentumGenerator_unitaryRepOfMomentumExtension hH⟩, ?_⟩
  rintro V ⟨hV, hVgen⟩
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  have hsingle (j : Fin d) (s : ℝ) :
      V (s • EuclideanSpace.single j (1 : ℝ)) =
        unitaryRepOfMomentumExtension hH (s • EuclideanSpace.single j (1 : ℝ)) := by
    rw [← hV.integral_expISymbol_coordMomentumGenerator j s, unitaryRepOfMomentumExtension_single]
    have hpvm : (hV.coordMomentumGenerator j).realSpectralPVM
        (hV.isSelfAdjoint_coordMomentumGenerator j) =
        (H j).realSpectralPVM (hH.isSelfAdjoint j) := by
      have heq : ∀ (A B : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
          (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B),
          A = B → A.realSpectralPVM hA = B.realSpectralPVM hB := by
        rintro A _ hA hB rfl; rfl
      exact heq _ _ _ _ (hVgen j)
    rw [hpvm]
  have hfinset (s : Finset (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
      V (∑ j ∈ s, t j • EuclideanSpace.single j (1 : ℝ)) =
        unitaryRepOfMomentumExtension hH (∑ j ∈ s, t j • EuclideanSpace.single j (1 : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, hV.map_zero, hU.map_zero]
    | @insert j s hj ih => rw [Finset.sum_insert hj, hV.map_add, hU.map_add, hsingle, ih]
  funext t; rw [euclidean_eq_sum_single t, hfinset Finset.univ t]

/-- Conversely, any strongly continuous Euclidean unitary representation whose coordinate
momentum generators extend `coreMomentumOp Ω` yields a commuting momentum extension. -/
theorem isCommutingMomentumExtension_coordMomentumGenerator
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) →
      (Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω))}
    (hU : IsEuclideanUnitaryRep U)
    (hext : ∀ j, coreMomentumOp Ω j ≤ hU.coordMomentumGenerator j) :
    IsCommutingMomentumExtension Ω hU.coordMomentumGenerator :=
  ⟨hU.isSelfAdjoint_coordMomentumGenerator, hext, hU.stronglyCommute_coordMomentumGenerator⟩

/-- Three-way characterization of `HasMomentumExtensionProperty Ω`: commuting self-adjoint
momentum extensions, self-adjoint momentum extensions with commuting Borel spectral projections,
and strongly continuous Euclidean unitary representations extending `coreMomentumOp Ω`. -/
theorem hasMomentumExtensionProperty_tfae (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    List.TFAE
      [HasMomentumExtensionProperty Ω,
       ∃ (H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω))
         (hSA : ∀ j, IsSelfAdjoint (H j)),
         (∀ j, coreMomentumOp Ω j ≤ H j) ∧
           ∀ (j k : Fin d) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t),
             Commute (((H j).realSpectralPVM (hSA j)).proj s hs)
               (((H k).realSpectralPVM (hSA k)).proj t ht),
       ∃ (U : EuclideanSpace ℝ (Fin d) →
           (Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)))
         (hU : IsEuclideanUnitaryRep U),
         ∀ j, coreMomentumOp Ω j ≤ hU.coordMomentumGenerator j] := by
  tfae_have 1 → 2 := fun ⟨H, hSA, hle, hcomm⟩ ↦
    ⟨H, hSA, hle, fun j k ↦
      ((LinearPMap.stronglyCommute_tfae (hSA j) (hSA k)).out 1 3).mp (hcomm j k)⟩
  tfae_have 2 → 1 := fun ⟨H, hSA, hle, hproj⟩ ↦
    ⟨H, hSA, hle, fun j k ↦
      ((LinearPMap.stronglyCommute_tfae (hSA j) (hSA k)).out 3 1).mp (hproj j k)⟩
  tfae_have 1 → 3 := fun ⟨H, hH⟩ ↦
    ⟨unitaryRepOfMomentumExtension hH, isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH,
      fun j ↦ (coordMomentumGenerator_unitaryRepOfMomentumExtension hH j).symm ▸
        hH.coreMomentumOp_le j⟩
  tfae_have 3 → 1 := fun ⟨_, hU, hext⟩ ↦
    ⟨hU.coordMomentumGenerator, isCommutingMomentumExtension_coordMomentumGenerator hU hext⟩
  tfae_finish

end MomentumExtensionAndUnitaryRep

end MeasureTheory
