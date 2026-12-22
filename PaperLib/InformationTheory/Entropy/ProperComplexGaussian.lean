module

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Proper Complex Gaussian Differential Entropy, Relative Entropy, and Mutual Information

This module develops Lebesgue differential entropy, Kullback–Leibler divergence, and mutual
information for proper (circularly symmetric) complex Gaussian measures
`TauCeti.Probability.properComplexGaussianMeasure` on finite-dimensional complex coordinate spaces
`ι → ℂ` and their scalar specialization `InformationTheory.complexGaussian1D` on `ℂ`:

1. **Measurable-equivalence invariance and complex Lebesgue differential entropy**: invariance of
   `relDiffEntropy` under measurable equivalences, `complexDiffEntropy` on `ι → ℂ` and
   `complexDiffEntropy1D` on `ℂ`, exact bridges to `multivariateDiffEntropy` via
   `TauCeti.complexToRealEuclidean` and `InformationTheory.complexToR2`, realified covariance
   determinant formula `det_complexGaussianRealCovariance`, and closed-form differential entropies
   for nondegenerate and degenerate proper complex Gaussians.
2. **Closed-form Kullback–Leibler divergence**: finiteness and exact real / extended-nonnegative
   formulas for `klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂)`
   with both general and equal-mean forms.
3. **Partitioned proper complex Gaussian pair laws and mutual information**: product-of-marginals
   identification with block-diagonal covariance `Matrix.fromBlocks C₁₁ 0 0 C₂₂`, finiteness,
   closed-form natural-base (`log`) and base-2 (`logb 2`) mutual information formulas, and the
   exact differential-entropy chain-rule identity `I(Z₁; Z₂) = h(Z₁) + h(Z₂) - h(Z₁, Z₂)`.
4. **Scalar-scalar and scalar-vector specializations**: `properComplexGaussianScalarPairLaw` on
   `ℂ × ℂ` and `properComplexGaussianScalarVecPairLaw` on `ℂ × (ι → ℂ)` with closed-form nats and
   bits mutual information, together with explicit correlated and identity `2 × 2` benchmark
   witnesses (`exists_properComplexGaussian_mutualInfo_pos_and_zero`).

All results are proved under standard Lean axioms.

## Main declarations

- `InformationTheory.relDiffEntropy_map_measurableEquiv`, `InformationTheory.complexDiffEntropy`,
  `InformationTheory.complexDiffEntropy_eq_multivariateDiffEntropy_map`,
  `InformationTheory.complexDiffEntropy_ne_top_of_memLp_two`,
  `InformationTheory.det_re_pos_of_posDef`, `InformationTheory.det_complexGaussianRealCovariance`,
  `InformationTheory.complexDiffEntropy_properComplexGaussianMeasure`,
  `InformationTheory.complexDiffEntropy_properComplexGaussianMeasure_eq_log`,
  `InformationTheory.complexDiffEntropy_properComplexGaussianMeasure_of_not_posDef`.
- `InformationTheory.complexDiffEntropy1D`, `InformationTheory.volume_preserving_complexToR2`,
  `InformationTheory.complexDiffEntropy1D_eq_multivariateDiffEntropy_map`,
  `InformationTheory.complexDiffEntropy1D_complexGaussian1D`,
  `InformationTheory.complexDiffEntropy1D_complexGaussian1D_of_nonpos`.
- `InformationTheory.klDiv_properComplexGaussianMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_properComplexGaussianMeasure`,
  `InformationTheory.klDiv_properComplexGaussianMeasure`,
  `InformationTheory.toReal_klDiv_properComplexGaussianMeasure_same_mean`,
  `InformationTheory.klDiv_properComplexGaussianMeasure_same_mean`.
- `InformationTheory.mutualInfo_map_prodMap_measurableEquiv`,
  `InformationTheory.properComplexGaussianPairLaw`,
  `InformationTheory.fst_properComplexGaussianPairLaw`,
  `InformationTheory.snd_properComplexGaussianPairLaw`,
  `InformationTheory.properComplexGaussianMeasure_prod_eq_pairLaw_fromBlocks`,
  `InformationTheory.mutualInfo_properComplexGaussianPairLaw_ne_top`,
  `InformationTheory.toReal_mutualInfo_properComplexGaussianPairLaw`,
  `InformationTheory.mutualInfo_properComplexGaussianPairLaw`,
  `InformationTheory.toReal_mutualInfo_properComplexGaussianPairLaw_div_log_two`,
  `InformationTheory.mutualInfo_properComplexGaussianPairLaw_eq_diffEntropy`.
- `InformationTheory.properComplexGaussianScalarPairLaw`,
  `InformationTheory.toReal_mutualInfo_properComplexGaussianScalarPairLaw`,
  `InformationTheory.mutualInfo_properComplexGaussianScalarPairLaw`,
  `InformationTheory.toReal_mutualInfo_properComplexGaussianScalarPairLaw_div_log_two`,
  `InformationTheory.properComplexGaussianScalarVecPairLaw`,
  `InformationTheory.toReal_mutualInfo_properComplexGaussianScalarVecPairLaw`,
  `InformationTheory.mutualInfo_properComplexGaussianScalarVecPairLaw`,
  `InformationTheory.toReal_mutualInfo_properComplexGaussianScalarVecPairLaw_div_log_two`,
  `InformationTheory.exists_properComplexGaussian_mutualInfo_pos_and_zero`.

## References

* Hibatallah Alwazani, Anas Chaaban, *Disruptive RIS for Enhancing Key Generation and Secret
  Transmission in Low-Entropy Environments*, arXiv:2409.15303 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder ComplexOrder RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Measurable-equivalence invariance and complex Lebesgue differential entropy -/

section MeasurableEquivInvariance

private lemma haveLebesgueDecomposition_map_of_equiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} (e : X ≃ᵐ Y) [h : μ.HaveLebesgueDecomposition m] :
    (μ.map e).HaveLebesgueDecomposition (m.map e) ∧
      (μ.singularPart m).map e = (μ.map e).singularPart (m.map e) ∧
      (SigmaFinite m →
        (fun y ↦ μ.rnDeriv m (e.symm y)) =ᵐ[m.map e] (μ.map e).rnDeriv (m.map e)) := by
  have hspec := Measure.haveLebesgueDecomposition_spec μ m
  have hf_meas : Measurable (fun y ↦ μ.rnDeriv m (e.symm y)) := hspec.1.comp e.symm.measurable
  have hsing : (μ.singularPart m).map e ⟂ₘ m.map e := by
    obtain ⟨t, ht_meas, ht_s, ht_m⟩ := hspec.2.1
    refine ⟨e.symm ⁻¹' t, e.symm.measurable ht_meas, ?_, ?_⟩
    · rw [Measure.map_apply e.measurable (e.symm.measurable ht_meas)]
      have hpre : e ⁻¹' (e.symm ⁻¹' t) = t := by
        ext x
        simp
      rwa [hpre]
    · rw [Measure.map_apply e.measurable (e.symm.measurable ht_meas).compl]
      have hpre : e ⁻¹' (e.symm ⁻¹' t)ᶜ = tᶜ := by
        ext x
        simp
      rwa [hpre]
  have hadd : μ.map e =
      (μ.singularPart m).map e + (m.map e).withDensity (fun y ↦ μ.rnDeriv m (e.symm y)) := by
    ext u hu
    rw [Measure.map_apply e.measurable hu, add_apply,
      Measure.map_apply e.measurable hu, withDensity_apply _ hu,
      setLIntegral_map hu hf_meas e.measurable]
    conv_lhs => rw [hspec.2.2]
    rw [add_apply, withDensity_apply _ (e.measurable hu)]
    simp
  have hld : (μ.map e).HaveLebesgueDecomposition (m.map e) :=
    ⟨⟨((μ.singularPart m).map e, fun y ↦ μ.rnDeriv m (e.symm y)), hf_meas, hsing, hadd⟩⟩
  refine ⟨hld, Measure.eq_singularPart hf_meas hsing hadd, fun _ ↦ ?_⟩
  have : SigmaFinite (m.map e) := e.measurableEmbedding.sigmaFinite_map
  exact Measure.eq_rnDeriv hf_meas hsing hadd

private lemma internalEnergy_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (U : ℝ → ℝ) (hU : U 0 = 0) (m μ : Measure X) [SigmaFinite m]
    (e : X ≃ᵐ Y) :
    TauCeti.internalEnergy U (m.map e) (μ.map e) = TauCeti.internalEnergy U m μ := by
  classical
  by_cases h : μ.HaveLebesgueDecomposition m
  · obtain ⟨_, hsing_eq, hrn_eq⟩ := haveLebesgueDecomposition_map_of_equiv e (h := h)
    have hrn := hrn_eq inferInstance
    have hsing_univ : (μ.map e).singularPart (m.map e) Set.univ = μ.singularPart m Set.univ := by
      rw [← hsing_eq, Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
    have hlint_pos :
        ∫⁻ y, ENNReal.ofReal (U (((μ.map e).rnDeriv (m.map e) y).toReal)) ∂(m.map e) =
          ∫⁻ x, ENNReal.ofReal (U ((μ.rnDeriv m x).toReal)) ∂m := by
      have hcongr :
          ∫⁻ y, ENNReal.ofReal (U (((μ.map e).rnDeriv (m.map e) y).toReal)) ∂(m.map e) =
            ∫⁻ y, ENNReal.ofReal (U ((μ.rnDeriv m (e.symm y)).toReal)) ∂(m.map e) :=
        lintegral_congr_ae (hrn.symm.mono fun y hy ↦ by simp [hy])
      rw [hcongr, e.measurableEmbedding.lintegral_map]
      simp
    have hlint_neg :
        ∫⁻ y, ENNReal.ofReal (-U (((μ.map e).rnDeriv (m.map e) y).toReal)) ∂(m.map e) =
          ∫⁻ x, ENNReal.ofReal (-U ((μ.rnDeriv m x).toReal)) ∂m := by
      have hcongr :
          ∫⁻ y, ENNReal.ofReal (-U (((μ.map e).rnDeriv (m.map e) y).toReal)) ∂(m.map e) =
            ∫⁻ y, ENNReal.ofReal (-U ((μ.rnDeriv m (e.symm y)).toReal)) ∂(m.map e) :=
        lintegral_congr_ae (hrn.symm.mono fun y hy ↦ by simp [hy])
      rw [hcongr, e.measurableEmbedding.lintegral_map]
      simp
    rw [TauCeti.internalEnergy_def, TauCeti.internalEnergy_def, hsing_univ, hlint_pos, hlint_neg]
  · have h' : ¬ (μ.map e).HaveLebesgueDecomposition (m.map e) := fun hmap ↦ by
      obtain ⟨hback, _, _⟩ := haveLebesgueDecomposition_map_of_equiv e.symm (h := hmap)
      rw [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hback
      exact h hback
    rw [TauCeti.internalEnergy_def, TauCeti.internalEnergy_def,
      Measure.rnDeriv_of_not_haveLebesgueDecomposition h,
      Measure.singularPart_of_not_haveLebesgueDecomposition h,
      Measure.rnDeriv_of_not_haveLebesgueDecomposition h',
      Measure.singularPart_of_not_haveLebesgueDecomposition h']
    simp [hU]

/-- **Measurable-equivalence invariance of relative differential entropy**: pushing both the
`σ`-finite reference measure `m` and any measure `μ` forward along a measurable equivalence
`e : X ≃ᵐ Y` preserves `relDiffEntropy`. -/
theorem relDiffEntropy_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m μ : Measure X) [SigmaFinite m] (e : X ≃ᵐ Y) :
    relDiffEntropy (m.map e) (μ.map e) = relDiffEntropy m μ := by
  rw [relDiffEntropy_def, relDiffEntropy_def, TauCeti.boltzmannEntropy_def,
    TauCeti.boltzmannEntropy_def, internalEnergy_map_measurableEquiv _ (by simp) m μ e]

end MeasurableEquivInvariance

section ComplexDiffEntropy

variable {ι : Type*} [Fintype ι]

/-- The *complex Lebesgue differential entropy* `h(μ) = relDiffEntropy volume μ ∈ [-∞, +∞]` on
`ι → ℂ`. -/
@[expose] noncomputable def complexDiffEntropy (μ : Measure (ι → ℂ)) : EReal :=
  relDiffEntropy volume μ

/-- Definitional unfolding of `complexDiffEntropy` as `relDiffEntropy volume μ`. -/
theorem complexDiffEntropy_def (μ : Measure (ι → ℂ)) :
    complexDiffEntropy μ = relDiffEntropy volume μ := by rfl

/-- Complex Lebesgue differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem complexDiffEntropy_zero :
    complexDiffEntropy (0 : Measure (ι → ℂ)) = 0 := by
  simp [complexDiffEntropy_def]

/-- **Bridge between complex and real Euclidean differential entropy**: pushing `μ` on `ι → ℂ`
forward along `TauCeti.complexToRealEuclidean ι` preserves Lebesgue differential entropy. -/
theorem complexDiffEntropy_eq_multivariateDiffEntropy_map (μ : Measure (ι → ℂ)) :
    complexDiffEntropy μ = multivariateDiffEntropy (μ.map (complexToRealEuclidean ι)) := by
  let e : (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) :=
    (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  have he : (e : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) = complexToRealEuclidean ι := rfl
  have hvol : (volume : Measure (ι → ℂ)).map e = volume :=
    (volume_preserving_complexToRealEuclidean (ι := ι)).map_eq
  rw [complexDiffEntropy_def, multivariateDiffEntropy_def, ← he, ← hvol,
    relDiffEntropy_map_measurableEquiv]

/-- Every Dirac point mass on a nonempty finite-dimensional complex coordinate space `ι → ℂ` has
Lebesgue differential entropy `⊥`. -/
@[simp, grind =]
theorem complexDiffEntropy_dirac [Nonempty ι] (z : ι → ℂ) :
    complexDiffEntropy (Measure.dirac z) = ⊥ := by
  rw [complexDiffEntropy_eq_multivariateDiffEntropy_map,
    Measure.map_dirac' (complexToRealEuclidean ι).continuous.measurable,
    multivariateDiffEntropy_dirac]

/-- Every square-integrable probability measure `P` on `ι → ℂ` satisfies
`complexDiffEntropy P ≠ ⊤`. -/
theorem complexDiffEntropy_ne_top_of_memLp_two {P : Measure (ι → ℂ)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    complexDiffEntropy P ≠ ⊤ := by
  let e := TauCeti.complexToRealEuclidean ι
  have hmem : MemLp id 2 (P.map e) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id e.continuous.measurable.aemeasurable]
    exact e.toContinuousLinearMap.comp_memLp' hP
  have : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr ‹_›
  rw [complexDiffEntropy_eq_multivariateDiffEntropy_map]
  exact multivariateDiffEntropy_ne_top_of_memLp_two hmem

variable [DecidableEq ι]

/-- The real part of the determinant of a positive-definite complex matrix is strictly positive. -/
theorem det_re_pos_of_posDef {C : Matrix ι ι ℂ} (hC : C.PosDef) : 0 < C.det.re :=
  (Complex.pos_iff.mp hC.det_pos).1

private lemma det_im_eq_zero_of_isHermitian {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    C.det.im = 0 := by
  have hconj : star C.det = C.det := by
    rw [← Matrix.det_conjTranspose, hC.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Determinant of the realified covariance matrix**: for any Hermitian positive-semidefinite
complex matrix `C : Matrix ι ι ℂ`,
`(complexGaussianRealCovariance C).det = (2⁻¹) ^ (2 * |ι|) * (C.det.re) ^ 2`. -/
theorem det_complexGaussianRealCovariance {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    (complexGaussianRealCovariance C).det =
      (2⁻¹ : ℝ) ^ (2 * Fintype.card ι) * C.det.re ^ 2 := by
  have him : C.det.im = 0 := det_im_eq_zero_of_isHermitian hC.isHermitian
  rw [complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify]
  simp only [Fintype.card_sum, RCLike.normSq_to_complex, Complex.normSq_apply, him, mul_zero,
    add_zero, two_mul, sq]

/-- **Closed-form proper complex Gaussian differential entropy**: for positive-definite Hermitian
covariance `C : Matrix ι ι ℂ`,
`complexDiffEntropy (properComplexGaussianMeasure m C) = |ι| * log (π e) + log (det C).re`. -/
theorem complexDiffEntropy_properComplexGaussianMeasure (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) :
    complexDiffEntropy (properComplexGaussianMeasure m C) =
      (((Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) +
        Real.log C.det.re : ℝ) : EReal) := by
  have hS : (complexGaussianRealCovariance C).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C).mpr hC
  have hdet_pos : 0 < C.det.re := det_re_pos_of_posDef hC
  rw [complexDiffEntropy_eq_multivariateDiffEntropy_map,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    multivariateDiffEntropy_multivariateGaussian _ hS,
    det_complexGaussianRealCovariance hC.posSemidef, EReal.coe_eq_coe_iff]
  have hlog_pi : Real.log (2 * Real.pi * Real.exp 1) =
      Real.log 2 + Real.log (Real.pi * Real.exp 1) := by
    rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hlog_det :
      Real.log ((2⁻¹ : ℝ) ^ (2 * Fintype.card ι) * C.det.re ^ 2) =
        -((2 * Fintype.card ι : ℕ) : ℝ) * Real.log 2 + 2 * Real.log C.det.re := by
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero 2 hdet_pos.ne'),
      Real.log_pow, Real.log_pow, Real.log_inv]
    ring
  rw [hlog_pi, hlog_det]
  simp only [Fintype.card_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Combined determinant form of proper complex Gaussian differential entropy**: for
positive-definite `C : Matrix ι ι ℂ`,
`complexDiffEntropy (properComplexGaussianMeasure m C) = log ((π e)^|ι| * (det C).re)`. -/
theorem complexDiffEntropy_properComplexGaussianMeasure_eq_log (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) :
    complexDiffEntropy (properComplexGaussianMeasure m C) =
      ((Real.log ((Real.pi * Real.exp 1) ^ Fintype.card ι * C.det.re) : ℝ) : EReal) := by
  have hdet_pos : 0 < C.det.re := det_re_pos_of_posDef hC
  rw [complexDiffEntropy_properComplexGaussianMeasure m hC,
    Real.log_mul (pow_ne_zero _ (by positivity)) hdet_pos.ne', Real.log_pow]

/-- **Degenerate proper complex Gaussian differential entropy**: whenever `C` is not positive
definite, `properComplexGaussianMeasure m C` has complex Lebesgue differential entropy `⊥`. -/
theorem complexDiffEntropy_properComplexGaussianMeasure_of_not_posDef (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : ¬ C.PosDef) :
    complexDiffEntropy (properComplexGaussianMeasure m C) = ⊥ := by
  have hS : ¬ (complexGaussianRealCovariance C).PosDef :=
    mt (posDef_complexGaussianRealCovariance_iff C).mp hC
  rw [complexDiffEntropy_eq_multivariateDiffEntropy_map,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    multivariateDiffEntropy_multivariateGaussian_of_not_posDef _ hS]

end ComplexDiffEntropy

section ComplexDiffEntropy1D

/-- The *one-dimensional complex Lebesgue differential entropy*
`h(μ) = relDiffEntropy volume μ ∈ [-∞, +∞]` on `ℂ`. -/
noncomputable def complexDiffEntropy1D (μ : Measure ℂ) : EReal :=
  relDiffEntropy volume μ

/-- Definitional unfolding of `complexDiffEntropy1D` as `relDiffEntropy volume μ`. -/
theorem complexDiffEntropy1D_def (μ : Measure ℂ) :
    complexDiffEntropy1D μ = relDiffEntropy volume μ := by rfl

/-- One-dimensional complex Lebesgue differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem complexDiffEntropy1D_zero : complexDiffEntropy1D 0 = 0 := by
  simp [complexDiffEntropy1D_def]

/-- The real-coordinate identification `complexToR2 : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2)` preserves
Lebesgue measure. -/
theorem volume_preserving_complexToR2 :
    MeasurePreserving complexToR2 (volume : Measure ℂ) volume := by
  have hcomp : (complexToR2 : ℂ → EuclideanSpace ℝ (Fin 2)) =
      (WithLp.toLp 2) ∘
        ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm ∘ Complex.measurableEquivRealProd) := by
    ext z i
    fin_cases i <;> simp [complexToR2_apply]
  rw [hcomp]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.comp
      Complex.volume_preserving_equiv_real_prod)

/-- **Bridge from `complexDiffEntropy1D` on `ℂ` to `multivariateDiffEntropy` on `ℝ²`**: pushing `μ`
forward along `complexToR2` preserves Lebesgue differential entropy. -/
theorem complexDiffEntropy1D_eq_multivariateDiffEntropy_map (μ : Measure ℂ) :
    complexDiffEntropy1D μ = multivariateDiffEntropy (μ.map complexToR2) := by
  rw [complexDiffEntropy1D_def, multivariateDiffEntropy_def,
    ← volume_preserving_complexToR2.map_eq, relDiffEntropy_map_measurableEquiv]

/-- Every Dirac point mass on `ℂ` has complex Lebesgue differential entropy `⊥`. -/
@[simp, grind =]
theorem complexDiffEntropy1D_dirac (z : ℂ) :
    complexDiffEntropy1D (Measure.dirac z) = ⊥ := by
  rw [complexDiffEntropy1D_eq_multivariateDiffEntropy_map,
    Measure.map_dirac' complexToR2.measurable, multivariateDiffEntropy_dirac]

/-- **Closed-form scalar proper complex Gaussian differential entropy**: for mean `m : ℂ` and
strictly positive total variance `v > 0`,
`complexDiffEntropy1D (complexGaussian1D m v) = log (π e v)`. -/
theorem complexDiffEntropy1D_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 < v) :
    complexDiffEntropy1D (complexGaussian1D m v) =
      ((Real.log (Real.pi * Real.exp 1 * v) : ℝ) : EReal) := by
  have hS : ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos hv (by norm_num))
  rw [complexDiffEntropy1D_eq_multivariateDiffEntropy_map,
    map_complexToR2_complexGaussian1D m hv.le,
    multivariateDiffEntropy_multivariateGaussian _ hS, EReal.coe_eq_coe_iff]
  have hdet : ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (v / 2) ^ 2 := by
    simp [Fintype.card_fin]
  have hv2 : 0 < v / 2 := div_pos hv (by norm_num)
  rw [hdet, Real.log_pow, Fintype.card_fin]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul, show (2⁻¹ : ℝ) * (2 * Real.log (v / 2)) =
      Real.log (v / 2) by ring,
    ← Real.log_mul (by positivity) hv2.ne']
  congr 1
  ring

/-- Every degenerate scalar proper complex Gaussian (`v ≤ 0`) has differential entropy `⊥`. -/
theorem complexDiffEntropy1D_complexGaussian1D_of_nonpos (m : ℂ) {v : ℝ} (hv : v ≤ 0) :
    complexDiffEntropy1D (complexGaussian1D m v) = ⊥ := by
  rw [complexGaussian1D_of_nonpos m hv, complexDiffEntropy1D_dirac]

end ComplexDiffEntropy1D

/-! ### 2. Kullback–Leibler divergence between proper complex Gaussians -/

section ProperComplexKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma inv_complexGaussianRealCovariance {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (complexGaussianRealCovariance C)⁻¹ = (2 : ℝ) • (C⁻¹).realify := by
  refine Matrix.inv_eq_left_inv ?_
  rw [complexGaussianRealCovariance_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Matrix.realify_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne')]
  norm_num

omit [DecidableEq ι] in
private lemma trace_realify (A : Matrix ι ι ℂ) : A.realify.trace = 2 * A.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
    Matrix.realify_apply_inr_inr, RCLike.re_to_complex, Complex.re_sum]
  ring

private lemma inner_inv_complexGaussianRealCovariance {C : Matrix ι ι ℂ} (hC : C.PosDef)
    (z : ι → ℂ) :
    ⟪complexToRealEuclidean ι z,
      (complexGaussianRealCovariance C)⁻¹.toEuclideanLin (complexToRealEuclidean ι z)⟫ =
        2 * (star z ⬝ᵥ C⁻¹ *ᵥ z).re := by
  have hz : (complexToRealEuclidean ι z).ofLp =
      Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) := by
    ext j
    simp
  rw [inv_complexGaussianRealCovariance hC, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial, hz]
  rw [dotProduct_comm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact congrArg (fun x : ℝ ↦ 2 * x) (Matrix.dotProduct_realify_mulVec C⁻¹ z)

/-- Kullback–Leibler divergence between two nondegenerate proper complex Gaussian measures is
finite. -/
theorem klDiv_properComplexGaussianMeasure_ne_top (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂) ≠ ∞ := by
  let e : (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) :=
    (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  rw [← klDiv_map_measurableEquiv _ _ e]
  change klDiv ((properComplexGaussianMeasure m₁ C₁).map (complexToRealEuclidean ι))
      ((properComplexGaussianMeasure m₂ C₂).map (complexToRealEuclidean ι)) ≠ ∞
  rw [map_complexToRealEuclidean_properComplexGaussianMeasure,
    map_complexToRealEuclidean_properComplexGaussianMeasure]
  exact klDiv_multivariateGaussian_ne_top
    ((posDef_complexGaussianRealCovariance_iff C₁).mpr hC₁)
    ((posDef_complexGaussianRealCovariance_iff C₂).mpr hC₂)

/-- **Closed-form real Kullback–Leibler divergence between proper complex Gaussians**: for
positive-definite Hermitian covariance matrices `C₁, C₂ : Matrix ι ι ℂ`,
`(klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂)).toReal =
  log (C₂.det.re / C₁.det.re) + ((C₂⁻¹ * C₁).trace).re - |ι| +
    (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re`. -/
theorem toReal_klDiv_properComplexGaussianMeasure (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    (klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂)).toReal =
      Real.log (C₂.det.re / C₁.det.re) + ((C₂⁻¹ * C₁).trace).re - (Fintype.card ι : ℝ) +
        (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re := by
  let e : (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) :=
    (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  have hS₁ : (complexGaussianRealCovariance C₁).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₁).mpr hC₁
  have hS₂ : (complexGaussianRealCovariance C₂).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₂).mpr hC₂
  have hdet₁ : 0 < C₁.det.re := det_re_pos_of_posDef hC₁
  have hdet₂ : 0 < C₂.det.re := det_re_pos_of_posDef hC₂
  have hdet_div :
      (complexGaussianRealCovariance C₂).det / (complexGaussianRealCovariance C₁).det =
        (C₂.det.re / C₁.det.re) ^ 2 := by
    rw [det_complexGaussianRealCovariance hC₂.posSemidef,
      det_complexGaussianRealCovariance hC₁.posSemidef]
    have hpow : ((2⁻¹ : ℝ) ^ (2 * Fintype.card ι)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow, hdet₁.ne']
  have htrace :
      ((complexGaussianRealCovariance C₂)⁻¹ * complexGaussianRealCovariance C₁).trace =
        2 * ((C₂⁻¹ * C₁).trace).re := by
    rw [inv_complexGaussianRealCovariance hC₂, complexGaussianRealCovariance_def, smul_mul_assoc,
      mul_smul_comm, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, ← Matrix.realify_mul]
    exact trace_realify (C₂⁻¹ * C₁)
  have hquad :
      ⟪complexToRealEuclidean ι m₂ - complexToRealEuclidean ι m₁,
        (complexGaussianRealCovariance C₂)⁻¹.toEuclideanLin
          (complexToRealEuclidean ι m₂ - complexToRealEuclidean ι m₁)⟫ =
        2 * (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re := by
    rw [← map_sub]
    exact inner_inv_complexGaussianRealCovariance hC₂ (m₂ - m₁)
  rw [← klDiv_map_measurableEquiv _ _ e]
  change (klDiv ((properComplexGaussianMeasure m₁ C₁).map (complexToRealEuclidean ι))
      ((properComplexGaussianMeasure m₂ C₂).map (complexToRealEuclidean ι))).toReal = _
  rw [map_complexToRealEuclidean_properComplexGaussianMeasure,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    toReal_klDiv_multivariateGaussian _ _ hS₁ hS₂,
    hdet_div, Real.log_pow, htrace, hquad]
  simp only [Fintype.card_sum, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- **Extended-nonnegative closed-form Kullback–Leibler divergence between proper complex
Gaussians**. -/
theorem klDiv_properComplexGaussianMeasure (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂) =
      ENNReal.ofReal (Real.log (C₂.det.re / C₁.det.re) + ((C₂⁻¹ * C₁).trace).re -
        (Fintype.card ι : ℝ) + (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re) := by
  rw [← ENNReal.ofReal_toReal (klDiv_properComplexGaussianMeasure_ne_top m₁ m₂ hC₁ hC₂),
    toReal_klDiv_properComplexGaussianMeasure m₁ m₂ hC₁ hC₂]

/-- **Equal-mean real Kullback–Leibler divergence between proper complex Gaussians**:
`(klDiv (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂)).toReal =
  log (C₂.det.re / C₁.det.re) + ((C₂⁻¹ * C₁).trace).re - |ι|`. -/
theorem toReal_klDiv_properComplexGaussianMeasure_same_mean (m : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    (klDiv (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂)).toReal =
      Real.log (C₂.det.re / C₁.det.re) + ((C₂⁻¹ * C₁).trace).re - (Fintype.card ι : ℝ) := by
  rw [toReal_klDiv_properComplexGaussianMeasure m m hC₁ hC₂]
  simp

/-- **Equal-mean extended-nonnegative Kullback–Leibler divergence between proper complex
Gaussians**. -/
theorem klDiv_properComplexGaussianMeasure_same_mean (m : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    klDiv (properComplexGaussianMeasure m C₁) (properComplexGaussianMeasure m C₂) =
      ENNReal.ofReal (Real.log (C₂.det.re / C₁.det.re) + ((C₂⁻¹ * C₁).trace).re -
        (Fintype.card ι : ℝ)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_properComplexGaussianMeasure_ne_top m m hC₁ hC₂),
    toReal_klDiv_properComplexGaussianMeasure_same_mean m hC₁ hC₂]

end ProperComplexKL

/-! ### 3. Partitioned proper complex Gaussian pair laws and mutual information -/

section PartitionedMutualInfo

/-- **Coordinatewise measurable-equivalence invariance of mutual information**: applying measurable
equivalences `e₁ : α ≃ᵐ γ` and `e₂ : β ≃ᵐ δ` to the two marginals of a probability law `ρ`
preserves `mutualInfo`. -/
theorem mutualInfo_map_prodMap_measurableEquiv {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ e₁.measurable e₂.measurable) ?_
  have h := mutualInfo_map_prodMap_le (ρ.map (Prod.map e₁ e₂)) e₁.symm.measurable e₂.symm.measurable
  have hcomp : Prod.map e₁.symm e₂.symm ∘ Prod.map e₁ e₂ = id := by
    ext ⟨a, b⟩ <;> simp
  rwa [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
      (e₁.measurable.prodMap e₂.measurable), hcomp, Measure.map_id] at h

private def sumArrowComplexEquiv (ι₁ ι₂ : Type*) :
    (ι₁ ⊕ ι₂ → ℂ) ≃ᵐ (ι₁ → ℂ) × (ι₂ → ℂ) where
  toEquiv := Equiv.sumArrowEquivProdArrow ι₁ ι₂ ℂ
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
  measurable_invFun :=
    measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_sumArrowPair {ι₁ ι₂ : Type*} :
    Measurable (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) :=
  (sumArrowComplexEquiv ι₁ ι₂).measurable

private lemma posSemidef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {C₁₁ : Matrix ι₁ ι₁ ℂ} {C₂₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁₁.PosSemidef) (hC₂ : C₂₂.PosSemidef) :
    (Matrix.fromBlocks C₁₁ 0 0 C₂₂).PosSemidef := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext (i | i) (j | j)
    · simpa [Matrix.conjTranspose_apply] using hC₁.isHermitian.apply i j
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply] using hC₂.isHermitian.apply i j
  · have hquad :
        star z ⬝ᵥ (Matrix.fromBlocks C₁₁ 0 0 C₂₂) *ᵥ z =
          star (z ∘ Sum.inl) ⬝ᵥ C₁₁ *ᵥ (z ∘ Sum.inl) +
            star (z ∘ Sum.inr) ⬝ᵥ C₂₂ *ᵥ (z ∘ Sum.inr) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Pi.star_apply, Function.comp_apply]
    rw [hquad]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₁).2 (z ∘ Sum.inl))
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₂).2 (z ∘ Sum.inr))

private lemma posDef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {C₁₁ : Matrix ι₁ ι₁ ℂ} {C₂₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁₁.PosDef) (hC₂ : C₂₂.PosDef) :
    (Matrix.fromBlocks C₁₁ 0 0 C₂₂).PosDef := by
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_fromBlocks_zero hC₁.posSemidef hC₂.posSemidef).isHermitian, fun z hz ↦ ?_⟩
  have hquad :
      star z ⬝ᵥ (Matrix.fromBlocks C₁₁ 0 0 C₂₂) *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ C₁₁ *ᵥ (z ∘ Sum.inl) +
          star (z ∘ Sum.inr) ⬝ᵥ C₂₂ *ᵥ (z ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Pi.star_apply, Function.comp_apply]
  rw [hquad]
  by_cases h1 : z ∘ Sum.inl = 0
  · have h2 : z ∘ Sum.inr ≠ 0 := fun h2 ↦ hz (funext fun k ↦ by
      cases k with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j)
    have hpos : 0 < star (z ∘ Sum.inr) ⬝ᵥ C₂₂ *ᵥ (z ∘ Sum.inr) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hC₂).2 h2
    have hzero : star (z ∘ Sum.inl) ⬝ᵥ C₁₁ *ᵥ (z ∘ Sum.inl) = 0 := by simp [h1]
    simpa [hzero] using hpos
  · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hC₁).2 h1)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hC₂.posSemidef).2 (z ∘ Sum.inr))

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- The joint law on `(ι₁ → ℂ) × (ι₂ → ℂ)` obtained by partitioning a proper complex Gaussian
vector on `ι₁ ⊕ ι₂` into its `ι₁` and `ι₂` coordinate blocks. -/
noncomputable def properComplexGaussianPairLaw (m : ι₁ ⊕ ι₂ → ℂ)
    (C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) : Measure ((ι₁ → ℂ) × (ι₂ → ℂ)) :=
  (properComplexGaussianMeasure m C).map (fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr))

/-- Definitional unfolding of `properComplexGaussianPairLaw`. -/
theorem properComplexGaussianPairLaw_def (m : ι₁ ⊕ ι₂ → ℂ)
    (C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) :
    properComplexGaussianPairLaw m C =
      (properComplexGaussianMeasure m C).map (fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) := by rfl

/-- The partitioned proper complex Gaussian pair law is a probability measure. -/
instance instIsProbabilityMeasureProperComplexGaussianPairLaw (m : ι₁ ⊕ ι₂ → ℂ)
    (C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) :
    IsProbabilityMeasure (properComplexGaussianPairLaw m C) := by
  rw [properComplexGaussianPairLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_sumArrowPair.aemeasurable).mpr
    inferInstance

/-- First marginal of a partitioned proper complex Gaussian pair law with positive-semidefinite
covariance `C`. -/
theorem fst_properComplexGaussianPairLaw (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianPairLaw m C).fst =
      properComplexGaussianMeasure (m ∘ Sum.inl) (C.submatrix Sum.inl Sum.inl) := by
  rw [Measure.fst, properComplexGaussianPairLaw_def,
    Measure.map_map measurable_fst measurable_sumArrowPair]
  exact map_comp_properComplexGaussianMeasure m hC Sum.inl

/-- Second marginal of a partitioned proper complex Gaussian pair law with positive-semidefinite
covariance `C`. -/
theorem snd_properComplexGaussianPairLaw (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianPairLaw m C).snd =
      properComplexGaussianMeasure (m ∘ Sum.inr) (C.submatrix Sum.inr Sum.inr) := by
  rw [Measure.snd, properComplexGaussianPairLaw_def,
    Measure.map_map measurable_snd measurable_sumArrowPair]
  exact map_comp_properComplexGaussianMeasure m hC Sum.inr

/-- **Product of independent proper complex Gaussian marginals**: the product measure of
`properComplexGaussianMeasure (m ∘ Sum.inl) C₁₁` and
`properComplexGaussianMeasure (m ∘ Sum.inr) C₂₂` equals the partitioned pair law with
block-diagonal covariance `Matrix.fromBlocks C₁₁ 0 0 C₂₂`. -/
theorem properComplexGaussianMeasure_prod_eq_pairLaw_fromBlocks (m : ι₁ ⊕ ι₂ → ℂ)
    {C₁₁ : Matrix ι₁ ι₁ ℂ} {C₂₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁₁.PosSemidef) (hC₂ : C₂₂.PosSemidef) :
    (properComplexGaussianMeasure (m ∘ Sum.inl) C₁₁).prod
        (properComplexGaussianMeasure (m ∘ Sum.inr) C₂₂) =
      properComplexGaussianPairLaw m (Matrix.fromBlocks C₁₁ 0 0 C₂₂) := by
  let D : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks C₁₁ 0 0 C₂₂
  have hD : D.PosSemidef := posSemidef_fromBlocks_zero hC₁ hC₂
  let e : (ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂) ≃ (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) := Equiv.sumSumSumComm ι₁ ι₁ ι₂ ι₂
  let φ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) →
      EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) :=
    fun x ↦ WithLp.toLp 2 fun k ↦ x (e k)
  let m' : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) := φ (complexToRealEuclidean (ι₁ ⊕ ι₂) m)
  let S' : Matrix ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ℝ :=
    (complexGaussianRealCovariance D).submatrix e e
  have hS' : S'.PosSemidef :=
    ((posSemidef_complexGaussianRealCovariance_iff D).mpr hD).submatrix e
  have hS'_zero : S'.submatrix Sum.inl Sum.inr = 0 := by
    ext (i | i) (j | j) <;>
      simp [S', e, D, Equiv.sumSumSumComm]
  have hind_real : IndepFun
      (fun y : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ↦ (EuclideanSpace.sumEquivProd y).1)
      (fun y : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ↦ (EuclideanSpace.sumEquivProd y).2)
      (multivariateGaussian m' S') :=
    (indepFun_sumEquivProd_multivariateGaussian_iff m' hS').mpr hS'_zero
  have hmeas_fst_euc : Measurable
      (fun y : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ↦ (EuclideanSpace.sumEquivProd y).1) :=
    measurable_fst.comp (EuclideanSpace.sumEquivProd.continuous.measurable)
  have hmeas_snd_euc : Measurable
      (fun y : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ↦ (EuclideanSpace.sumEquivProd y).2) :=
    measurable_snd.comp (EuclideanSpace.sumEquivProd.continuous.measurable)
  have hprod_real := (indepFun_iff_map_prod_eq_prod_map_map hmeas_fst_euc.aemeasurable
    hmeas_snd_euc.aemeasurable).mp hind_real
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.equiv ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply (e k)).comp
          (EuclideanSpace.equiv ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ).continuous.measurable)
  have hmap_real : (properComplexGaussianMeasure m D).map (φ ∘ complexToRealEuclidean (ι₁ ⊕ ι₂)) =
      multivariateGaussian m' S' := by
    rw [← Measure.map_map hφ_meas (complexToRealEuclidean (ι₁ ⊕ ι₂)).continuous.measurable,
      map_complexToRealEuclidean_properComplexGaussianMeasure]
    exact map_comp_multivariateGaussian (complexToRealEuclidean (ι₁ ⊕ ι₂) m)
      ((posSemidef_complexGaussianRealCovariance_iff D).mpr hD) e
  let ψ₁ : EuclideanSpace ℝ (ι₁ ⊕ ι₁) → (ι₁ → ℂ) := (complexToRealEuclidean ι₁).symm
  let ψ₂ : EuclideanSpace ℝ (ι₂ ⊕ ι₂) → (ι₂ → ℂ) := (complexToRealEuclidean ι₂).symm
  have hψ₁ : Measurable ψ₁ := (complexToRealEuclidean ι₁).symm.continuous.measurable
  have hψ₂ : Measurable ψ₂ := (complexToRealEuclidean ι₂).symm.continuous.measurable
  have hcomp_fst : ∀ z : ι₁ ⊕ ι₂ → ℂ,
      ψ₁ (EuclideanSpace.sumEquivProd (φ (complexToRealEuclidean (ι₁ ⊕ ι₂) z))).1 =
        z ∘ Sum.inl := fun z ↦ by
    ext i
    apply Complex.ext
    · rw [show (ψ₁ _ i).re = _ from complexToRealEuclidean_symm_apply_re ι₁ _ i]
      simp [φ, e, Equiv.sumSumSumComm, complexToRealEuclidean_apply]
    · rw [show (ψ₁ _ i).im = _ from complexToRealEuclidean_symm_apply_im ι₁ _ i]
      simp [φ, e, Equiv.sumSumSumComm, complexToRealEuclidean_apply]
  have hcomp_snd : ∀ z : ι₁ ⊕ ι₂ → ℂ,
      ψ₂ (EuclideanSpace.sumEquivProd (φ (complexToRealEuclidean (ι₁ ⊕ ι₂) z))).2 =
        z ∘ Sum.inr := fun z ↦ by
    ext j
    apply Complex.ext
    · rw [show (ψ₂ _ j).re = _ from complexToRealEuclidean_symm_apply_re ι₂ _ j]
      simp [φ, e, Equiv.sumSumSumComm, complexToRealEuclidean_apply]
    · rw [show (ψ₂ _ j).im = _ from complexToRealEuclidean_symm_apply_im ι₂ _ j]
      simp [φ, e, Equiv.sumSumSumComm, complexToRealEuclidean_apply]
  have hφc_meas : Measurable (φ ∘ complexToRealEuclidean (ι₁ ⊕ ι₂)) :=
    hφ_meas.comp (complexToRealEuclidean (ι₁ ⊕ ι₂)).continuous.measurable
  have hpush := congrArg (fun ν ↦ ν.map (Prod.map ψ₁ ψ₂)) hprod_real
  rw [Measure.map_map (hψ₁.prodMap hψ₂) (hmeas_fst_euc.prodMk hmeas_snd_euc),
    ← Measure.map_prod_map _ _ hψ₁ hψ₂,
    Measure.map_map hψ₁ hmeas_fst_euc, Measure.map_map hψ₂ hmeas_snd_euc,
    ← hmap_real,
    Measure.map_map ((hψ₁.prodMap hψ₂).comp (hmeas_fst_euc.prodMk hmeas_snd_euc)) hφc_meas,
    Measure.map_map (hψ₁.comp hmeas_fst_euc) hφc_meas,
    Measure.map_map (hψ₂.comp hmeas_snd_euc) hφc_meas] at hpush
  have hfun_pair :
      (Prod.map ψ₁ ψ₂ ∘ fun y ↦ ((EuclideanSpace.sumEquivProd y).1,
          (EuclideanSpace.sumEquivProd y).2)) ∘ (φ ∘ complexToRealEuclidean (ι₁ ⊕ ι₂)) =
        fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr) := funext fun z ↦
    Prod.ext (hcomp_fst z) (hcomp_snd z)
  have hfun_fst :
      (ψ₁ ∘ fun y ↦ (EuclideanSpace.sumEquivProd y).1) ∘ (φ ∘ complexToRealEuclidean (ι₁ ⊕ ι₂)) =
        fun z ↦ z ∘ Sum.inl := funext hcomp_fst
  have hfun_snd :
      (ψ₂ ∘ fun y ↦ (EuclideanSpace.sumEquivProd y).2) ∘ (φ ∘ complexToRealEuclidean (ι₁ ⊕ ι₂)) =
        fun z ↦ z ∘ Sum.inr := funext hcomp_snd
  rw [hfun_pair, hfun_fst, hfun_snd,
    map_comp_properComplexGaussianMeasure m hD Sum.inl,
    map_comp_properComplexGaussianMeasure m hD Sum.inr] at hpush
  have hD11 : D.submatrix Sum.inl Sum.inl = C₁₁ := by ext i j; rfl
  have hD22 : D.submatrix Sum.inr Sum.inr = C₂₂ := by ext i j; rfl
  rw [hD11, hD22] at hpush
  exact hpush.symm

private lemma mutualInfo_properComplexGaussianPairLaw_eq_klDiv (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosSemidef) :
    mutualInfo (properComplexGaussianPairLaw m C) =
      klDiv (properComplexGaussianMeasure m C)
        (properComplexGaussianMeasure m
          (Matrix.fromBlocks (C.submatrix Sum.inl Sum.inl) 0 0 (C.submatrix Sum.inr Sum.inr))) := by
  have hC₁ : (C.submatrix Sum.inl Sum.inl).PosSemidef := hC.submatrix Sum.inl
  have hC₂ : (C.submatrix Sum.inr Sum.inr).PosSemidef := hC.submatrix Sum.inr
  rw [mutualInfo_def, fst_properComplexGaussianPairLaw m hC, snd_properComplexGaussianPairLaw m hC,
    properComplexGaussianMeasure_prod_eq_pairLaw_fromBlocks m hC₁ hC₂,
    properComplexGaussianPairLaw_def, properComplexGaussianPairLaw_def]
  exact klDiv_map_measurableEquiv _ _ (sumArrowComplexEquiv ι₁ ι₂)

/-- Mutual information of a nondegenerate partitioned proper complex Gaussian pair law is finite. -/
theorem mutualInfo_properComplexGaussianPairLaw_ne_top (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosDef) :
    mutualInfo (properComplexGaussianPairLaw m C) ≠ ∞ := by
  have hD : (Matrix.fromBlocks (C.submatrix Sum.inl Sum.inl) 0 0
      (C.submatrix Sum.inr Sum.inr)).PosDef :=
    posDef_fromBlocks_zero (hC.submatrix Sum.inl_injective) (hC.submatrix Sum.inr_injective)
  rw [mutualInfo_properComplexGaussianPairLaw_eq_klDiv m hC.posSemidef]
  exact klDiv_properComplexGaussianMeasure_ne_top m m hC hD

/-- **Closed-form real mutual information of a partitioned proper complex Gaussian**: for
positive-definite `C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ` with diagonal blocks
`C₁₁ = C.submatrix Sum.inl Sum.inl` and `C₂₂ = C.submatrix Sum.inr Sum.inr`,
`(mutualInfo (properComplexGaussianPairLaw m C)).toReal =
  log (C₁₁.det.re * C₂₂.det.re / C.det.re)`. -/
theorem toReal_mutualInfo_properComplexGaussianPairLaw (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianPairLaw m C)).toReal =
      Real.log ((C.submatrix Sum.inl Sum.inl).det.re *
        (C.submatrix Sum.inr Sum.inr).det.re / C.det.re) := by
  set C₁₁ : Matrix ι₁ ι₁ ℂ := C.submatrix Sum.inl Sum.inl
  set C₂₂ : Matrix ι₂ ι₂ ℂ := C.submatrix Sum.inr Sum.inr
  set D : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks C₁₁ 0 0 C₂₂
  have hC₁ : C₁₁.PosDef := hC.submatrix Sum.inl_injective
  have hC₂ : C₂₂.PosDef := hC.submatrix Sum.inr_injective
  have hD : D.PosDef := posDef_fromBlocks_zero hC₁ hC₂
  have hD_inv : D⁻¹ = Matrix.fromBlocks C₁₁⁻¹ 0 0 C₂₂⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [D]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv C₁₁ (isUnit_iff_ne_zero.mpr hC₁.det_pos.ne'),
      Matrix.mul_nonsing_inv C₂₂ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
      Matrix.fromBlocks_one]
  have hD_det : D.det.re = C₁₁.det.re * C₂₂.det.re := by
    have him₁ : C₁₁.det.im = 0 := det_im_eq_zero_of_isHermitian hC₁.isHermitian
    have him₂ : C₂₂.det.im = 0 := det_im_eq_zero_of_isHermitian hC₂.isHermitian
    dsimp only [D]
    rw [Matrix.det_fromBlocks_zero₂₁, Complex.mul_re, him₁, him₂]
    ring
  have htrace : ((D⁻¹ * C).trace).re = (Fintype.card (ι₁ ⊕ ι₂) : ℝ) := by
    have htrC : (D⁻¹ * C).trace = (Fintype.card (ι₁ ⊕ ι₂) : ℂ) := by
      rw [hD_inv, Matrix.trace, Fintype.sum_sum_type]
      have h1 : ∀ i : ι₁,
          (Matrix.fromBlocks C₁₁⁻¹ (0 : Matrix ι₁ ι₂ ℂ) 0 C₂₂⁻¹ * C) (Sum.inl i) (Sum.inl i) =
            (C₁₁⁻¹ * C₁₁) i i := fun i ↦ by
        simp [Matrix.mul_apply, Fintype.sum_sum_type, C₁₁]
      have h2 : ∀ j : ι₂,
          (Matrix.fromBlocks C₁₁⁻¹ (0 : Matrix ι₁ ι₂ ℂ) 0 C₂₂⁻¹ * C) (Sum.inr j) (Sum.inr j) =
            (C₂₂⁻¹ * C₂₂) j j := fun j ↦ by
        simp [Matrix.mul_apply, Fintype.sum_sum_type, C₂₂]
      simp only [Matrix.diag_apply, h1, h2,
        Matrix.nonsing_inv_mul C₁₁ (isUnit_iff_ne_zero.mpr hC₁.det_pos.ne'),
        Matrix.nonsing_inv_mul C₂₂ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
        Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_sum, Nat.cast_add]
    rw [htrC]
    simp
  rw [mutualInfo_properComplexGaussianPairLaw_eq_klDiv m hC.posSemidef,
    toReal_klDiv_properComplexGaussianMeasure_same_mean m hC hD, hD_det, htrace]
  ring

/-- **Extended-nonnegative closed-form mutual information of a partitioned proper complex
Gaussian**. -/
theorem mutualInfo_properComplexGaussianPairLaw (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosDef) :
    mutualInfo (properComplexGaussianPairLaw m C) =
      ENNReal.ofReal (Real.log ((C.submatrix Sum.inl Sum.inl).det.re *
        (C.submatrix Sum.inr Sum.inr).det.re / C.det.re)) := by
  rw [← ENNReal.ofReal_toReal (mutualInfo_properComplexGaussianPairLaw_ne_top m hC),
    toReal_mutualInfo_properComplexGaussianPairLaw m hC]

/-- **Base-2 (bits) mutual information of a partitioned proper complex Gaussian**. -/
theorem toReal_mutualInfo_properComplexGaussianPairLaw_div_log_two (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianPairLaw m C)).toReal / Real.log 2 =
      Real.logb 2 ((C.submatrix Sum.inl Sum.inl).det.re *
        (C.submatrix Sum.inr Sum.inr).det.re / C.det.re) := by
  rw [toReal_mutualInfo_properComplexGaussianPairLaw m hC, Real.logb]

/-- **Differential-entropy chain-rule identity for partitioned proper complex Gaussians**:
`(mutualInfo (properComplexGaussianPairLaw m C) : EReal) = h(Z₁) + h(Z₂) - h(Z₁, Z₂)`. -/
theorem mutualInfo_properComplexGaussianPairLaw_eq_diffEntropy (m : ι₁ ⊕ ι₂ → ℂ)
    {C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianPairLaw m C) : EReal) =
      complexDiffEntropy (properComplexGaussianMeasure (m ∘ Sum.inl)
          (C.submatrix Sum.inl Sum.inl)) +
        complexDiffEntropy (properComplexGaussianMeasure (m ∘ Sum.inr)
          (C.submatrix Sum.inr Sum.inr)) -
        complexDiffEntropy (properComplexGaussianMeasure m C) := by
  have hC₁ : (C.submatrix Sum.inl Sum.inl).PosDef := hC.submatrix Sum.inl_injective
  have hC₂ : (C.submatrix Sum.inr Sum.inr).PosDef := hC.submatrix Sum.inr_injective
  have hd₁ : 0 < (C.submatrix Sum.inl Sum.inl).det.re := det_re_pos_of_posDef hC₁
  have hd₂ : 0 < (C.submatrix Sum.inr Sum.inr).det.re := det_re_pos_of_posDef hC₂
  have hd : 0 < C.det.re := det_re_pos_of_posDef hC
  rw [← EReal.coe_ennreal_toReal (mutualInfo_properComplexGaussianPairLaw_ne_top m hC),
    toReal_mutualInfo_properComplexGaussianPairLaw m hC,
    complexDiffEntropy_properComplexGaussianMeasure _ hC₁,
    complexDiffEntropy_properComplexGaussianMeasure _ hC₂,
    complexDiffEntropy_properComplexGaussianMeasure _ hC,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    Real.log_div (mul_pos hd₁ hd₂).ne' hd.ne', Real.log_mul hd₁.ne' hd₂.ne']
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

end PartitionedMutualInfo

/-! ### 4. Scalar-scalar and scalar-vector specializations -/

section Specializations

private def unitSumUnitEquivFinTwo : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun := Fin.cases (Sum.inl ()) (fun _ ↦ Sum.inr ())
  left_inv x := by cases x with | inl u => cases u; rfl | inr u => cases u; rfl
  right_inv i := by fin_cases i <;> rfl

/-- The joint law on `ℂ × ℂ` obtained from a bivariate proper complex Gaussian measure on
`Fin 2 → ℂ`. -/
noncomputable def properComplexGaussianScalarPairLaw (m₁ m₂ : ℂ)
    (C : Matrix (Fin 2) (Fin 2) ℂ) : Measure (ℂ × ℂ) :=
  (properComplexGaussianMeasure ![m₁, m₂] C).map (fun z ↦ (z 0, z 1))

/-- Definitional unfolding of `properComplexGaussianScalarPairLaw`. -/
theorem properComplexGaussianScalarPairLaw_def (m₁ m₂ : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    properComplexGaussianScalarPairLaw m₁ m₂ C =
      (properComplexGaussianMeasure ![m₁, m₂] C).map (fun z ↦ (z 0, z 1)) := by rfl

/-- The bivariate scalar proper complex Gaussian pair law is a probability measure. -/
instance instIsProbabilityMeasureProperComplexGaussianScalarPairLaw (m₁ m₂ : ℂ)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    IsProbabilityMeasure (properComplexGaussianScalarPairLaw m₁ m₂ C) := by
  rw [properComplexGaussianScalarPairLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))).aemeasurable).mpr
    inferInstance

private lemma properComplexGaussianScalarPairLaw_eq_map_pairLaw (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosSemidef) :
    properComplexGaussianScalarPairLaw m₁ m₂ C =
      (properComplexGaussianPairLaw (![m₁, m₂] ∘ unitSumUnitEquivFinTwo)
          (C.submatrix unitSumUnitEquivFinTwo unitSumUnitEquivFinTwo)).map
        (Prod.map (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv
          (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv) := by
  have hcomp :
      (Prod.map (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv
          (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv) ∘
        (fun z : Unit ⊕ Unit → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) ∘
        (fun z : Fin 2 → ℂ ↦ z ∘ unitSumUnitEquivFinTwo) =
        fun z : Fin 2 → ℂ ↦ (z 0, z 1) := by
    funext z
    rfl
  rw [properComplexGaussianPairLaw_def,
    ← map_comp_properComplexGaussianMeasure ![m₁, m₂] hC unitSumUnitEquivFinTwo,
    Measure.map_map ((Homeomorph.funUnique Unit ℂ).toMeasurableEquiv.measurable.prodMap
      (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv.measurable)
      measurable_sumArrowPair,
    Measure.map_map (((Homeomorph.funUnique Unit ℂ).toMeasurableEquiv.measurable.prodMap
      (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv.measurable).comp
      measurable_sumArrowPair)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (unitSumUnitEquivFinTwo k)),
    Function.comp_assoc, hcomp, properComplexGaussianScalarPairLaw_def]

/-- Mutual information of a nondegenerate bivariate scalar proper complex Gaussian pair is
finite. -/
theorem mutualInfo_properComplexGaussianScalarPairLaw_ne_top (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef) :
    mutualInfo (properComplexGaussianScalarPairLaw m₁ m₂ C) ≠ ∞ := by
  rw [properComplexGaussianScalarPairLaw_eq_map_pairLaw m₁ m₂ hC.posSemidef,
    mutualInfo_map_prodMap_measurableEquiv]
  exact mutualInfo_properComplexGaussianPairLaw_ne_top _
    (hC.submatrix unitSumUnitEquivFinTwo.injective)

/-- **Closed-form real mutual information of a bivariate scalar proper complex Gaussian**: for
positive-definite `C : Matrix (Fin 2) (Fin 2) ℂ`,
`(mutualInfo (properComplexGaussianScalarPairLaw m₁ m₂ C)).toReal =
  log ((C 0 0).re * (C 1 1).re / C.det.re)`. -/
theorem toReal_mutualInfo_properComplexGaussianScalarPairLaw (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianScalarPairLaw m₁ m₂ C)).toReal =
      Real.log ((C 0 0).re * (C 1 1).re / C.det.re) := by
  rw [properComplexGaussianScalarPairLaw_eq_map_pairLaw m₁ m₂ hC.posSemidef,
    mutualInfo_map_prodMap_measurableEquiv,
    toReal_mutualInfo_properComplexGaussianPairLaw _
      (hC.submatrix unitSumUnitEquivFinTwo.injective),
    Matrix.det_submatrix_equiv_self unitSumUnitEquivFinTwo C]
  simp [Matrix.det_unique, unitSumUnitEquivFinTwo]

/-- **Extended-nonnegative closed-form mutual information of a bivariate scalar proper complex
Gaussian**. -/
theorem mutualInfo_properComplexGaussianScalarPairLaw (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef) :
    mutualInfo (properComplexGaussianScalarPairLaw m₁ m₂ C) =
      ENNReal.ofReal (Real.log ((C 0 0).re * (C 1 1).re / C.det.re)) := by
  rw [← ENNReal.ofReal_toReal (mutualInfo_properComplexGaussianScalarPairLaw_ne_top m₁ m₂ hC),
    toReal_mutualInfo_properComplexGaussianScalarPairLaw m₁ m₂ hC]

/-- **Base-2 (bits) mutual information of a bivariate scalar proper complex Gaussian**. -/
theorem toReal_mutualInfo_properComplexGaussianScalarPairLaw_div_log_two (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianScalarPairLaw m₁ m₂ C)).toReal / Real.log 2 =
      Real.logb 2 ((C 0 0).re * (C 1 1).re / C.det.re) := by
  rw [toReal_mutualInfo_properComplexGaussianScalarPairLaw m₁ m₂ hC, Real.logb]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The joint law on `ℂ × (ι → ℂ)` obtained by pairing the scalar `Unit` coordinate with the
`ι`-indexed vector block of a proper complex Gaussian on `Unit ⊕ ι`. -/
noncomputable def properComplexGaussianScalarVecPairLaw (m : Unit ⊕ ι → ℂ)
    (C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) : Measure (ℂ × (ι → ℂ)) :=
  (properComplexGaussianMeasure m C).map (fun z ↦ (z (Sum.inl ()), z ∘ Sum.inr))

/-- Definitional unfolding of `properComplexGaussianScalarVecPairLaw`. -/
theorem properComplexGaussianScalarVecPairLaw_def (m : Unit ⊕ ι → ℂ)
    (C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    properComplexGaussianScalarVecPairLaw m C =
      (properComplexGaussianMeasure m C).map (fun z ↦ (z (Sum.inl ()), z ∘ Sum.inr)) := by rfl

/-- The scalar-vector proper complex Gaussian pair law is a probability measure. -/
instance instIsProbabilityMeasureProperComplexGaussianScalarVecPairLaw (m : Unit ⊕ ι → ℂ)
    (C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    IsProbabilityMeasure (properComplexGaussianScalarVecPairLaw m C) := by
  rw [properComplexGaussianScalarVecPairLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pi_apply (Sum.inl ())).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))).aemeasurable).mpr
    inferInstance

private lemma properComplexGaussianScalarVecPairLaw_eq_map_pairLaw (m : Unit ⊕ ι → ℂ)
    (C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :
    properComplexGaussianScalarVecPairLaw m C =
      (properComplexGaussianPairLaw m C).map
        (Prod.map (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv
          (MeasurableEquiv.refl (ι → ℂ))) := by
  rw [properComplexGaussianPairLaw_def,
    Measure.map_map ((Homeomorph.funUnique Unit ℂ).toMeasurableEquiv.measurable.prodMap
      (MeasurableEquiv.refl (ι → ℂ)).measurable) measurable_sumArrowPair,
    properComplexGaussianScalarVecPairLaw_def]
  rfl

/-- First (scalar) marginal of a scalar-vector proper complex Gaussian pair law with
positive-semidefinite covariance `C`. -/
theorem fst_properComplexGaussianScalarVecPairLaw (m : Unit ⊕ ι → ℂ)
    {C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianScalarVecPairLaw m C).fst =
      complexGaussian1D (m (Sum.inl ())) (C (Sum.inl ()) (Sum.inl ())).re := by
  have him : (C (Sum.inl ()) (Sum.inl ())).im = 0 := by
    have hconj : star (C (Sum.inl ()) (Sum.inl ())) = C (Sum.inl ()) (Sum.inl ()) :=
      hC.isHermitian.apply (Sum.inl ()) (Sum.inl ())
    exact Complex.conj_eq_iff_im.mp hconj
  have hmat : C.submatrix Sum.inl Sum.inl =
      Matrix.of fun _ _ : Unit ↦ ((C (Sum.inl ()) (Sum.inl ())).re : ℂ) := by
    ext ⟨⟩ ⟨⟩
    exact Complex.ext rfl (by simp [him])
  have hmean : m ∘ Sum.inl = fun _ : Unit ↦ m (Sum.inl ()) := by
    ext ⟨⟩
    rfl
  rw [Measure.fst, properComplexGaussianScalarVecPairLaw_eq_map_pairLaw,
    Measure.map_map measurable_fst
      ((Homeomorph.funUnique Unit ℂ).toMeasurableEquiv.measurable.prodMap
        (MeasurableEquiv.refl (ι → ℂ)).measurable)]
  change (properComplexGaussianPairLaw m C).map
      ((fun f : Unit → ℂ ↦ f ()) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply ()) measurable_fst, ← Measure.fst,
    fst_properComplexGaussianPairLaw m hC, hmean, hmat, complexGaussian1D_def]

/-- Second (vector) marginal of a scalar-vector proper complex Gaussian pair law with
positive-semidefinite covariance `C`. -/
theorem snd_properComplexGaussianScalarVecPairLaw (m : Unit ⊕ ι → ℂ)
    {C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianScalarVecPairLaw m C).snd =
      properComplexGaussianMeasure (m ∘ Sum.inr) (C.submatrix Sum.inr Sum.inr) := by
  have hmeas : Measurable (fun z : Unit ⊕ ι → ℂ ↦ (z (Sum.inl ()), z ∘ Sum.inr)) :=
    (measurable_pi_apply (Sum.inl ())).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
  rw [Measure.snd, properComplexGaussianScalarVecPairLaw_def,
    Measure.map_map measurable_snd hmeas]
  exact map_comp_properComplexGaussianMeasure m hC Sum.inr

/-- Mutual information of a nondegenerate scalar-vector proper complex Gaussian pair is finite. -/
theorem mutualInfo_properComplexGaussianScalarVecPairLaw_ne_top (m : Unit ⊕ ι → ℂ)
    {C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hC : C.PosDef) :
    mutualInfo (properComplexGaussianScalarVecPairLaw m C) ≠ ∞ := by
  rw [properComplexGaussianScalarVecPairLaw_eq_map_pairLaw,
    mutualInfo_map_prodMap_measurableEquiv]
  exact mutualInfo_properComplexGaussianPairLaw_ne_top m hC

/-- **Closed-form real mutual information of a scalar-vector proper complex Gaussian**: for
positive-definite `C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ`,
`(mutualInfo (properComplexGaussianScalarVecPairLaw m C)).toReal =
  log ((C (Sum.inl ()) (Sum.inl ())).re * (C.submatrix Sum.inr Sum.inr).det.re / C.det.re)`. -/
theorem toReal_mutualInfo_properComplexGaussianScalarVecPairLaw (m : Unit ⊕ ι → ℂ)
    {C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianScalarVecPairLaw m C)).toReal =
      Real.log ((C (Sum.inl ()) (Sum.inl ())).re *
        (C.submatrix Sum.inr Sum.inr).det.re / C.det.re) := by
  rw [properComplexGaussianScalarVecPairLaw_eq_map_pairLaw,
    mutualInfo_map_prodMap_measurableEquiv,
    toReal_mutualInfo_properComplexGaussianPairLaw m hC]
  simp [Matrix.det_unique]

/-- **Extended-nonnegative closed-form mutual information of a scalar-vector proper complex
Gaussian**. -/
theorem mutualInfo_properComplexGaussianScalarVecPairLaw (m : Unit ⊕ ι → ℂ)
    {C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hC : C.PosDef) :
    mutualInfo (properComplexGaussianScalarVecPairLaw m C) =
      ENNReal.ofReal (Real.log ((C (Sum.inl ()) (Sum.inl ())).re *
        (C.submatrix Sum.inr Sum.inr).det.re / C.det.re)) := by
  rw [← ENNReal.ofReal_toReal (mutualInfo_properComplexGaussianScalarVecPairLaw_ne_top m hC),
    toReal_mutualInfo_properComplexGaussianScalarVecPairLaw m hC]

/-- **Base-2 (bits) mutual information of a scalar-vector proper complex Gaussian**. -/
theorem toReal_mutualInfo_properComplexGaussianScalarVecPairLaw_div_log_two (m : Unit ⊕ ι → ℂ)
    {C : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hC : C.PosDef) :
    (mutualInfo (properComplexGaussianScalarVecPairLaw m C)).toReal / Real.log 2 =
      Real.logb 2 ((C (Sum.inl ()) (Sum.inl ())).re *
        (C.submatrix Sum.inr Sum.inr).det.re / C.det.re) := by
  rw [toReal_mutualInfo_properComplexGaussianScalarVecPairLaw m hC, Real.logb]

end Specializations

/-! ### 5. Non-vacuity benchmark witnesses -/

section BenchmarkWitnesses

/-- **Correlated and independent `2 × 2` proper complex Gaussian benchmark witnesses**: the
positive-definite correlated covariance `Matrix.of fun i j ↦ if i = j then 1 else 2⁻¹` achieves
finite strictly positive mutual information `ENNReal.ofReal (Real.log (4 / 3))`, while the
identity covariance achieves zero mutual information. -/
theorem exists_properComplexGaussian_mutualInfo_pos_and_zero :
    (∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.PosDef ∧
      mutualInfo (properComplexGaussianScalarPairLaw 0 0 C) =
        ENNReal.ofReal (Real.log (4 / 3)) ∧
      0 < mutualInfo (properComplexGaussianScalarPairLaw 0 0 C) ∧
      mutualInfo (properComplexGaussianScalarPairLaw 0 0 C) ≠ ∞) ∧
    (∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.PosDef ∧
      mutualInfo (properComplexGaussianScalarPairLaw 0 0 C) = 0) := by
  let C₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else (2⁻¹ : ℂ)
  have hC₀_herm : C₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C₀, Matrix.conjTranspose_apply]
  have hC₀_pd : C₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hC₀_herm, fun z hz ↦ ?_⟩
    have hre : (star z ⬝ᵥ C₀ *ᵥ z).re =
        ((z 0).re + (z 1).re / 2) ^ 2 + 3 / 4 * (z 1).re ^ 2 +
          ((z 0).im + (z 1).im / 2) ^ 2 + 3 / 4 * (z 1).im ^ 2 := by
      simp [C₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
      ring
    have him : (star z ⬝ᵥ C₀ *ᵥ z).im = 0 := by
      simp [C₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
      ring
    rw [Complex.pos_iff]
    refine ⟨?_, him.symm⟩
    rw [hre]
    by_contra hle
    push Not at hle
    have h1 : (z 1).re = 0 := by
      nlinarith [sq_nonneg ((z 0).re + (z 1).re / 2),
        sq_nonneg ((z 0).im + (z 1).im / 2), sq_nonneg (z 1).im]
    have h2 : (z 1).im = 0 := by
      nlinarith [sq_nonneg ((z 0).re + (z 1).re / 2),
        sq_nonneg ((z 0).im + (z 1).im / 2), sq_nonneg (z 1).re]
    have h3 : (z 0).re = 0 := by
      nlinarith [sq_nonneg ((z 0).im + (z 1).im / 2)]
    have h4 : (z 0).im = 0 := by
      nlinarith [sq_nonneg ((z 0).re + (z 1).re / 2)]
    apply hz
    ext i
    fin_cases i
    · exact Complex.ext h3 h4
    · exact Complex.ext h1 h2
  have hC₀_det : C₀.det.re = 3 / 4 := by
    rw [Matrix.det_fin_two]
    simp [C₀]
    norm_num
  have hmi₀ : mutualInfo (properComplexGaussianScalarPairLaw 0 0 C₀) =
      ENNReal.ofReal (Real.log (4 / 3)) := by
    rw [mutualInfo_properComplexGaussianScalarPairLaw 0 0 hC₀_pd, hC₀_det]
    have hdiag0 : (C₀ 0 0).re = 1 := by simp [C₀]
    have hdiag1 : (C₀ 1 1).re = 1 := by simp [C₀]
    rw [hdiag0, hdiag1]
    norm_num
  have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨⟨C₀, hC₀_pd, hmi₀, hmi₀ ▸ ENNReal.ofReal_pos.mpr hlog_pos,
      hmi₀ ▸ ENNReal.ofReal_ne_top⟩,
    ⟨1, Matrix.PosDef.one, ?_⟩⟩
  rw [mutualInfo_properComplexGaussianScalarPairLaw 0 0 Matrix.PosDef.one, Matrix.det_one]
  simp

end BenchmarkWitnesses

end InformationTheory
