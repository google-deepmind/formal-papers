module

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Complex Gaussian Additive Channel Mutual Information Bounds

This module equips the canonical scalar circularly symmetric (proper) complex Gaussian probability
measure `InformationTheory.complexGaussian1D` on `ℂ` with its explicit planar Lebesgue density and
real-imaginary product characterization, and establishes two fundamental mutual information results
for scalar complex additive channels $Y = a X + N$:

1. **Planar Lebesgue density and real-imaginary product law**: for $v > 0$, we prove that
   `InformationTheory.complexGaussian1D m v` has explicit planar Lebesgue density
   $\exp(-\|z - m\|^2 / v) / (\pi v)$ (`InformationTheory.complexGaussian1DPDFReal` /
   `InformationTheory.complexGaussian1DPDF`), and for every real variance parameter $v$, we prove
   its exact equivalence with the independent real-imaginary product of
   `ProbabilityTheory.gaussianReal` laws under `Complex.equivRealProdCLM.symm`.
2. **Worst-case uncorrelated additive noise lower bound** (Hassibi–Hochwald 2003, Theorem 1):
   when $X \sim \mathcal{CN}(0, \sigma_X^2)$ and $N \in L^2(P)$ satisfies
   $\mathbb{E}[\|N\|^2] \le \sigma_N^2$ and $\mathbb{E}[X \bar{N}] = 0$ (uncorrelatedness without
   independence or Gaussianity), the mutual information of $(X, aX + N)$ satisfies
   $\log(1 + \|a\|^2 \sigma_X^2 / \sigma_N^2) \le I_P(X; aX + N)$ in nats, together with the
   corresponding base-2 capacity bound in bits. The proof uses the Donsker–Varadhan variational
   inequality against an LMMSE Gaussian tilting potential without disintegrations.
3. **Exact complex Gaussian channel mutual information**: when $X \sim \mathcal{CN}(0, \sigma_X^2)$
   and $N \sim \mathcal{CN}(0, \sigma_N^2)$ are independent, $aX + N$ has law
   $\mathcal{CN}(0, \|a\|^2 \sigma_X^2 + \sigma_N^2)$ and
   $I_P(X; aX + N) = \log(1 + \|a\|^2 \sigma_X^2 / \sigma_N^2)$.
4. **Domain-authentic witnesses**: exact attainment at $a = 1, \sigma_X^2 = \sigma_N^2 = 2$ yielding
   $\log 2$ nats (1 bit), zero mutual information at $a = 0$, and a symmetric binary-amplitude
   ($\pm\sqrt{2}$) non-Gaussian additive noise witness with exact variance $2$ achieving strictly
   greater mutual information than $\log 2$.

All definitions and proofs use only standard Lean axioms.

## Main declarations

* `InformationTheory.complexGaussian1DPDFReal`,
  `InformationTheory.complexGaussian1DPDF`,
  `InformationTheory.complexGaussian1D_eq_withDensity_pdf`,
  `InformationTheory.lintegral_complexGaussian1DPDF_eq_one`,
  `InformationTheory.complexGaussian1D_eq_map_gaussianReal_prod`: planar Lebesgue density and
  real-imaginary product characterization of `InformationTheory.complexGaussian1D`.
* `InformationTheory.ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated`,
  `InformationTheory.logb_two_le_toReal_mutualInfoRV_complexGaussian1D_add_uncorrelated`: worst-case
  uncorrelated additive noise mutual information lower bounds in nats and bits.
* `InformationTheory.hasLaw_complexGaussian_add_indep`,
  `InformationTheory.mutualInfoRV_complexGaussian_add_indep`,
  `InformationTheory.toReal_mutualInfoRV_complexGaussian_add_indep`,
  `InformationTheory.toReal_mutualInfoRV_complexGaussian_add_indep_div_log_two`: output law and
  exact mutual information of an independent complex Gaussian additive channel.
* `InformationTheory.mutualInfoRV_complexGaussian_add_zero_gain`,
  `InformationTheory.exists_uncorrelated_nonGaussian_mutualInfoRV_strict_gt`: zero-gain and
  strict-inequality non-Gaussian noise witnesses.

## References

* B. Hassibi and B. M. Hochwald, *How much training is needed in multiple-antenna wireless
  links?*, IEEE Trans. Inform. Theory 49 (2003), no. 4, 951–963, Theorem 1.
* E. Björnson, J. Hoydis, and L. Sanguinetti, *Massive MIMO Networks: Spectral, Energy, and
  Hardware Efficiency*, Foundations and Trends in Signal Processing 11 (2017), no. 3–4, 154–655,
  Appendix C.3.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ComplexOrder Matrix

namespace InformationTheory

/-! ### Planar Lebesgue density and real-imaginary product law of `complexGaussian1D` -/

section ComplexGaussian1DDensity

/-- Real-valued planar Lebesgue density of `complexGaussian1D m v` on `ℂ`:
`exp (-‖z - m‖ ^ 2 / v) / (π * v)` for `0 < v`, and `0` for `v ≤ 0`. -/
noncomputable def complexGaussian1DPDFReal (m : ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  if 0 < v then Real.exp (-‖z - m‖ ^ 2 / v) / (Real.pi * v) else 0

/-- Extended nonnegative planar Lebesgue density of `complexGaussian1D m v` on `ℂ`. -/
noncomputable def complexGaussian1DPDF (m : ℂ) (v : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (complexGaussian1DPDFReal m v z)

/-- Formula for `complexGaussian1DPDFReal` when `0 < v`. -/
theorem complexGaussian1DPDFReal_of_pos (m : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    complexGaussian1DPDFReal m v z =
      Real.exp (-‖z - m‖ ^ 2 / v) / (Real.pi * v) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hv h

/-- `complexGaussian1DPDFReal` vanishes when `v ≤ 0`. -/
theorem complexGaussian1DPDFReal_of_nonpos (m : ℂ) {v : ℝ} (hv : v ≤ 0) (z : ℂ) :
    complexGaussian1DPDFReal m v z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)

/-- Definitional unfolding of `complexGaussian1DPDF`. -/
theorem complexGaussian1DPDF_def (m : ℂ) (v : ℝ) (z : ℂ) :
    complexGaussian1DPDF m v z =
      ENNReal.ofReal (complexGaussian1DPDFReal m v z) :=
  (rfl)

/-- The real scalar proper complex Gaussian density is strictly positive for `0 < v`. -/
theorem complexGaussian1DPDFReal_pos (m : ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    0 < complexGaussian1DPDFReal m v z := by
  rw [complexGaussian1DPDFReal_of_pos m hv]
  positivity

/-- The real scalar proper complex Gaussian density is nonnegative at every parameter. -/
theorem complexGaussian1DPDFReal_nonneg (m : ℂ) (v : ℝ) (z : ℂ) :
    0 ≤ complexGaussian1DPDFReal m v z := by
  by_cases hv : 0 < v
  · exact (complexGaussian1DPDFReal_pos m hv z).le
  · rw [complexGaussian1DPDFReal_of_nonpos m (not_lt.mp hv)]

/-- Taking `toReal` of `complexGaussian1DPDF` recovers the real density. -/
@[simp]
theorem toReal_complexGaussian1DPDF (m : ℂ) (v : ℝ) (z : ℂ) :
    (complexGaussian1DPDF m v z).toReal = complexGaussian1DPDFReal m v z :=
  ENNReal.toReal_ofReal (complexGaussian1DPDFReal_nonneg m v z)

/-- `complexGaussian1DPDF` is everywhere finite. -/
@[simp]
theorem complexGaussian1DPDF_ne_top (m : ℂ) (v : ℝ) (z : ℂ) :
    complexGaussian1DPDF m v z ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- Continuity of `complexGaussian1DPDFReal m v` in `z`. -/
@[fun_prop]
theorem continuous_complexGaussian1DPDFReal (m : ℂ) (v : ℝ) :
    Continuous (complexGaussian1DPDFReal m v) := by
  by_cases hv : 0 < v
  · have h : complexGaussian1DPDFReal m v =
        fun z ↦ Real.exp (-‖z - m‖ ^ 2 / v) / (Real.pi * v) :=
      funext fun z ↦ complexGaussian1DPDFReal_of_pos m hv z
    rw [h]
    fun_prop
  · have h : complexGaussian1DPDFReal m v = fun _ ↦ 0 :=
      funext fun z ↦ complexGaussian1DPDFReal_of_nonpos m (not_lt.mp hv) z
    rw [h]
    exact continuous_const

/-- Measurability of `complexGaussian1DPDFReal m v`. -/
@[fun_prop]
theorem measurable_complexGaussian1DPDFReal (m : ℂ) (v : ℝ) :
    Measurable (complexGaussian1DPDFReal m v) :=
  (continuous_complexGaussian1DPDFReal m v).measurable

/-- Measurability of `complexGaussian1DPDF m v`. -/
@[fun_prop]
theorem measurable_complexGaussian1DPDF (m : ℂ) (v : ℝ) :
    Measurable (complexGaussian1DPDF m v) :=
  (measurable_complexGaussian1DPDFReal m v).ennreal_ofReal

private lemma unitMatrix_eq_diagonal (v : ℝ) :
    Matrix.of (fun _ _ : Unit ↦ (v : ℂ)) = Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
  ext i j
  simp

private lemma unitMatrix_posDef_iff (v : ℝ) :
    (Matrix.of (fun _ _ : Unit ↦ (v : ℂ))).PosDef ↔ 0 < v := by
  rw [unitMatrix_eq_diagonal, Matrix.posDef_diagonal_iff]
  simp [Complex.lt_def]

/-- For `0 < v`, `complexGaussian1D m v` has density `complexGaussian1DPDF m v` with respect to
planar Lebesgue measure on `ℂ`. -/
theorem complexGaussian1D_eq_withDensity_pdf (m : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussian1D m v = volume.withDensity (complexGaussian1DPDF m v) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosDef := (unitMatrix_posDef_iff v).mpr hv
  rw [complexGaussian1D_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC]
  have hmap_vol : (volume : Measure (Unit → ℂ)).map (MeasurableEquiv.funUnique Unit ℂ) =
      (volume : Measure ℂ) := (volume_preserving_funUnique Unit ℂ).map_eq
  change (volume.withDensity (TauCeti.Probability.properComplexGaussianPDF _ C)).map
    (MeasurableEquiv.funUnique Unit ℂ) = _
  rw [MeasurableEquiv.map_withDensity, hmap_vol]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC,
    complexGaussian1DPDF_def, complexGaussian1DPDFReal_of_pos m hv]
  congr 1
  have hinv : C⁻¹ = Matrix.of fun _ _ : Unit ↦ ((v : ℂ)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    simp [C, Matrix.mul_apply, Complex.ofReal_ne_zero.mpr hv.ne']
  have hdet : C.det.re = v := by simp [C, Matrix.det_unique]
  have hquad :
      (star ((MeasurableEquiv.funUnique Unit ℂ).symm z - fun _ : Unit ↦ m) ⬝ᵥ
        C⁻¹ *ᵥ ((MeasurableEquiv.funUnique Unit ℂ).symm z - fun _ : Unit ↦ m)).re =
      ‖z - m‖ ^ 2 / v := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.star_apply, Pi.sub_apply,
      MeasurableEquiv.funUnique_symm_apply, uniqueElim_const, Matrix.of_apply, Complex.star_def]
    have hmul : (starRingEnd ℂ) (z - m) * ((v : ℂ)⁻¹ * (z - m)) =
        ((‖z - m‖ ^ 2 / v : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.conj_mul', div_eq_inv_mul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      norm_cast
    rw [hmul, Complex.ofReal_re]
  rw [hquad, hdet, Fintype.card_unique, pow_one, neg_div]

/-- The extended scalar proper complex Gaussian PDF integrates to `1` for `0 < v`. -/
theorem lintegral_complexGaussian1DPDF_eq_one (m : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫⁻ z, complexGaussian1DPDF m v z = 1 := by
  have h : complexGaussian1D m v Set.univ = 1 := measure_univ
  rwa [complexGaussian1D_eq_withDensity_pdf m hv,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- **Real-imaginary product equivalence**: for every mean `m : ℂ` and variance `v : ℝ`,
`complexGaussian1D m v` coincides with the pushforward along `Complex.equivRealProdCLM.symm` of
the product of two independent `gaussianReal` laws of variance `Real.toNNReal (v / 2)`. -/
theorem complexGaussian1D_eq_map_gaussianReal_prod (m : ℂ) (v : ℝ) :
    complexGaussian1D m v =
      ((gaussianReal m.re (Real.toNNReal (v / 2))).prod
        (gaussianReal m.im (Real.toNNReal (v / 2)))).map Complex.equivRealProdCLM.symm := by
  by_cases hv : 0 < v
  · have hv2 : Real.toNNReal (v / 2) ≠ 0 := (Real.toNNReal_pos.mpr (half_pos hv)).ne'
    have hv2_coe : (Real.toNNReal (v / 2) : ℝ) = v / 2 := Real.coe_toNNReal _ (half_pos hv).le
    rw [complexGaussian1D_eq_withDensity_pdf m hv,
      gaussianReal_of_var_ne_zero m.re hv2, gaussianReal_of_var_ne_zero m.im hv2,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    change volume.withDensity _ =
      ((volume.prod volume).withDensity _).map Complex.measurableEquivRealProd.symm
    rw [MeasurableEquiv.map_withDensity, ← Measure.volume_eq_prod,
      Complex.volume_preserving_equiv_real_prod.symm.map_eq]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [MeasurableEquiv.symm_symm, Complex.measurableEquivRealProd_apply,
      gaussianPDF, complexGaussian1DPDF_def, complexGaussian1DPDFReal_of_pos m hv]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal_def, hv2_coe]
    have h2pi : 2 * Real.pi * (v / 2) = Real.pi * v := by ring
    have hnorm : ‖z - m‖ ^ 2 = (z.re - m.re) ^ 2 + (z.im - m.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [h2pi, hnorm]
    have hsqrt : (√(Real.pi * v))⁻¹ * (√(Real.pi * v))⁻¹ = (Real.pi * v)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have h2v : 2 * (v / 2) = v := by ring
    calc
      Real.exp (-((z.re - m.re) ^ 2 + (z.im - m.im) ^ 2) / v) / (Real.pi * v)
          = (Real.pi * v)⁻¹ *
              Real.exp (-(z.re - m.re) ^ 2 / v + -(z.im - m.im) ^ 2 / v) := by
            rw [div_eq_inv_mul]; congr 2; ring
      _ = (√(Real.pi * v))⁻¹ * Real.exp (-(z.re - m.re) ^ 2 / (2 * (v / 2))) *
            ((√(Real.pi * v))⁻¹ * Real.exp (-(z.im - m.im) ^ 2 / (2 * (v / 2)))) := by
            rw [Real.exp_add, ← hsqrt, h2v]; ring
  · have hle : v ≤ 0 := not_lt.mp hv
    have hnn : Real.toNNReal (v / 2) = 0 := Real.toNNReal_of_nonpos (by linarith)
    rw [complexGaussian1D_of_nonpos m hle, hnn, gaussianReal_zero_var,
      gaussianReal_zero_var, Measure.dirac_prod_dirac,
      Measure.map_dirac' Complex.equivRealProdCLM.symm.continuous.measurable]
    simp [Complex.equivRealProdCLM_symm_apply]

end ComplexGaussian1DDensity

/-! ### LMMSE algebra and second-moment bound -/

section LMMSE

private lemma norm_sq_sub_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * star v).re + ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.star_def]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma lmmse_var_ratio (a : ℂ) {σXsq σNsq : ℝ} (hX : 0 < σXsq) (hN : 0 < σNsq) :
    let σYsq := ‖a‖ ^ 2 * σXsq + σNsq
    let σEsq := σXsq * σNsq / σYsq
    σXsq / σEsq = 1 + ‖a‖ ^ 2 * σXsq / σNsq := by
  have hY : 0 < ‖a‖ ^ 2 * σXsq + σNsq := by positivity
  field_simp [hX.ne', hN.ne', hY.ne']
  ring

private lemma lmmse_one_sub_alpha_mul (a : ℂ) {σXsq σNsq : ℝ} (hX : 0 < σXsq) (hN : 0 < σNsq) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    1 - α * a = ((σNsq / σYsq : ℝ) : ℂ) := by
  intro σYsq α
  have hY : (σYsq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hstar : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  simp only [α, Complex.ofReal_div]
  rw [div_mul_eq_mul_div, mul_right_comm, hstar, eq_div_iff hY, sub_mul, one_mul,
    div_mul_cancel₀ _ hY]
  have hY' : (σYsq : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) * (σXsq : ℂ) + (σNsq : ℂ) := by
    simp [σYsq]
  rw [hY']
  ring

private lemma memLp_of_hasLaw_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {m : ℂ} {v : ℝ}
    (hX : HasLaw X (complexGaussian1D m v) P) : MemLp X 2 P := by
  have h := memLp_id_complexGaussian1D m v 2 (by simp)
  rw [← hX.map_eq] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable hX.aemeasurable).mp h

private lemma integrable_norm_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 P) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integral_norm_sq_lmmse_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN_lp : MemLp N 2 P)
    (hcorr : ∫ ω, X ω * star (N ω) ∂P = 0) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    ∫ ω, ‖X ω - α * (a * X ω + N ω)‖ ^ 2 ∂P =
      (σNsq / σYsq) ^ 2 * σXsq + ‖α‖ ^ 2 * ∫ ω, ‖N ω‖ ^ 2 ∂P := by
  intro σYsq α
  have hY_pos : 0 < σYsq := by positivity
  have hX_lp : MemLp X 2 P := memLp_of_hasLaw_complexGaussian1D hX
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := integrable_norm_sq_of_memLp_two hX_lp
  have hN_sq : Integrable (fun ω ↦ ‖N ω‖ ^ 2) P := integrable_norm_sq_of_memLp_two hN_lp
  have hXN_int : Integrable (fun ω ↦ X ω * star (N ω)) P := hX_lp.integrable_mul hN_lp.star
  have hX_mom : ∫ ω, ‖X ω‖ ^ 2 ∂P = σXsq := by
    have h := integral_norm_sq_complexGaussian1D hσX.le
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)] at h
    exact h
  set c : ℝ := σNsq / σYsq
  have hlin : ∀ ω, X ω - α * (a * X ω + N ω) = (c : ℂ) * X ω - α * N ω := fun ω ↦ by
    have h1 := lmmse_one_sub_alpha_mul a hσX hσN
    calc
      X ω - α * (a * X ω + N ω) = (1 - α * a) * X ω - α * N ω := by ring
      _ = (c : ℂ) * X ω - α * N ω := by rw [h1]
  have hpt : ∀ ω, ‖X ω - α * (a * X ω + N ω)‖ ^ 2 =
      c ^ 2 * ‖X ω‖ ^ 2 - 2 * (((c : ℂ) * star α) * (X ω * star (N ω))).re +
        ‖α‖ ^ 2 * ‖N ω‖ ^ 2 := fun ω ↦ by
    rw [hlin ω, norm_sq_sub_complex]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, star_mul']
    congr 2; congr 2; ring
  simp_rw [hpt]
  have hcross_int : Integrable (fun ω ↦ (((c : ℂ) * star α) * (X ω * star (N ω))).re) P := by
    simpa only [RCLike.re_eq_complex_re] using (hXN_int.const_mul ((c : ℂ) * star α)).re
  have hcross_zero : ∫ ω, (((c : ℂ) * star α) * (X ω * star (N ω))).re ∂P = 0 := by
    have h1 := hXN_int.const_mul ((c : ℂ) * star α)
    rw [← RCLike.re_eq_complex_re, integral_re h1, integral_const_mul, hcorr, mul_zero,
      map_zero]
  have hsub_int : Integrable (fun ω ↦ c ^ 2 * ‖X ω‖ ^ 2 -
      2 * (((c : ℂ) * star α) * (X ω * star (N ω))).re) P :=
    (hX_sq.const_mul (c ^ 2)).sub (hcross_int.const_mul 2)
  rw [integral_add hsub_int (hN_sq.const_mul (‖α‖ ^ 2)),
    integral_sub (hX_sq.const_mul (c ^ 2)) (hcross_int.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, hX_mom, hcross_zero]
  ring

private lemma lmmse_var_algebra (a : ℂ) {σXsq σNsq : ℝ} (hσX : 0 < σXsq) (hσN : 0 < σNsq) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    (σNsq / σYsq) ^ 2 * σXsq + ‖α‖ ^ 2 * σNsq = σXsq * σNsq / σYsq := by
  intro σYsq α
  have hY_pos : 0 < σYsq := by positivity
  have hα_norm : ‖α‖ ^ 2 = ‖a‖ ^ 2 * σXsq ^ 2 / σYsq ^ 2 := by
    simp only [α, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσX, abs_of_pos hY_pos, div_pow, mul_pow]
  rw [hα_norm]
  field_simp [hY_pos.ne']
  dsimp only [σYsq]
  ring

private lemma integral_norm_sq_lmmse_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN_lp : MemLp N 2 P)
    (hN_var : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σNsq)
    (hcorr : ∫ ω, X ω * star (N ω) ∂P = 0) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    let σEsq : ℝ := σXsq * σNsq / σYsq
    ∫ ω, ‖X ω - α * (a * X ω + N ω)‖ ^ 2 ∂P ≤ σEsq := by
  intro σYsq α σEsq
  rw [integral_norm_sq_lmmse_eq hσX hσN hX hN_lp hcorr]
  dsimp only [σEsq, σYsq, α]
  rw [← lmmse_var_algebra a hσX hσN]
  gcongr

private lemma integral_norm_sq_lmmse_eq_σEsq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN_lp : MemLp N 2 P)
    (hN_var : ∫ ω, ‖N ω‖ ^ 2 ∂P = σNsq)
    (hcorr : ∫ ω, X ω * star (N ω) ∂P = 0) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    let σEsq : ℝ := σXsq * σNsq / σYsq
    ∫ ω, ‖X ω - α * (a * X ω + N ω)‖ ^ 2 ∂P = σEsq := by
  intro σYsq α σEsq
  rw [integral_norm_sq_lmmse_eq hσX hσN hX hN_lp hcorr, hN_var]
  exact lmmse_var_algebra a hσX hσN

end LMMSE

/-! ### Worst-case uncorrelated additive noise lower bound -/

section UncorrelatedLowerBound

/-- The LMMSE Gaussian tilting potential on `ℂ × ℂ`:
`g(x, y) = log (σXsq / σEsq) - ‖x - α * y‖ ^ 2 / σEsq + ‖x‖ ^ 2 / σXsq`. -/
private noncomputable def lmmseTiltPotential (α : ℂ) (σXsq σEsq : ℝ) (z : ℂ × ℂ) : ℝ :=
  Real.log (σXsq / σEsq) - ‖z.1 - α * z.2‖ ^ 2 / σEsq + ‖z.1‖ ^ 2 / σXsq

private lemma measurable_lmmseTiltPotential (α : ℂ) (σXsq σEsq : ℝ) :
    Measurable (lmmseTiltPotential α σXsq σEsq) := by
  unfold lmmseTiltPotential
  fun_prop

private lemma exp_lmmseTiltPotential_mul_pdf (α : ℂ) {σXsq σEsq : ℝ}
    (hσX : 0 < σXsq) (hσE : 0 < σEsq) (x y : ℂ) :
    ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq (x, y))) *
        complexGaussian1DPDF 0 σXsq x =
      complexGaussian1DPDF (α * y) σEsq x := by
  rw [complexGaussian1DPDF_def, complexGaussian1DPDF_def,
    complexGaussian1DPDFReal_of_pos 0 hσX,
    complexGaussian1DPDFReal_of_pos (α * y) hσE,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  simp only [lmmseTiltPotential, sub_zero]
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (div_pos hσX hσE), neg_div, neg_div,
    Real.exp_neg (‖x - α * y‖ ^ 2 / σEsq)]
  field_simp [hσX.ne', hσE.ne', Real.pi_pos.ne']
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma lintegral_exp_lmmseTiltPotential_x (α : ℂ) {σXsq σEsq : ℝ}
    (hσX : 0 < σXsq) (hσE : 0 < σEsq) (y : ℂ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq (x, y)))
      ∂complexGaussian1D 0 σXsq = 1 := by
  have hmy : Measurable fun x : ℂ ↦
      ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq (x, y))) :=
    ((measurable_lmmseTiltPotential α σXsq σEsq).comp
      (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal
  rw [complexGaussian1D_eq_withDensity_pdf 0 hσX,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_complexGaussian1DPDF 0 σXsq) hmy]
  calc
    ∫⁻ x, (complexGaussian1DPDF 0 σXsq *
        fun x ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq (x, y)))) x =
      ∫⁻ x, complexGaussian1DPDF (α * y) σEsq x := by
        refine lintegral_congr fun x ↦ ?_
        rw [Pi.mul_apply, mul_comm, exp_lmmseTiltPotential_mul_pdf α hσX hσE]
    _ = 1 := lintegral_complexGaussian1DPDF_eq_one (α * y) hσE

private lemma integrable_and_integral_exp_lmmseTiltPotential_prod {ν : Measure ℂ}
    [IsProbabilityMeasure ν] (α : ℂ) {σXsq σEsq : ℝ} (hσX : 0 < σXsq) (hσE : 0 < σEsq) :
    Integrable (fun z ↦ Real.exp (lmmseTiltPotential α σXsq σEsq z))
        ((complexGaussian1D 0 σXsq).prod ν) ∧
      ∫ z, Real.exp (lmmseTiltPotential α σXsq σEsq z)
        ∂((complexGaussian1D 0 σXsq).prod ν) = 1 := by
  set μ := (complexGaussian1D 0 σXsq).prod ν
  have hmeas : Measurable fun z ↦ Real.exp (lmmseTiltPotential α σXsq σEsq z) :=
    (measurable_lmmseTiltPotential α σXsq σEsq).exp
  have hlint : ∫⁻ z, ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z)) ∂μ = 1 := by
    rw [lintegral_prod_symm _ hmeas.ennreal_ofReal.aemeasurable]
    simp_rw [lintegral_exp_lmmseTiltPotential_x α hσX hσE, lintegral_const, measure_univ, one_mul]
  have hint : Integrable (fun z ↦ Real.exp (lmmseTiltPotential α σXsq σEsq z)) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ (Real.exp_pos _).le), hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ (Real.exp_pos _).le)
    hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

private lemma integrable_and_integral_lmmseTiltPotential_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P) (hN_lp : MemLp N 2 P) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    let σEsq : ℝ := σXsq * σNsq / σYsq
    let ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (X ω, a * X ω + N ω)
    Integrable (lmmseTiltPotential α σXsq σEsq) ρ ∧
      ∫ z, lmmseTiltPotential α σXsq σEsq z ∂ρ =
        Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq) -
          (∫ ω, ‖X ω - α * (a * X ω + N ω)‖ ^ 2 ∂P) / σEsq + 1 := by
  intro σYsq α σEsq ρ
  have hX_lp : MemLp X 2 P := memLp_of_hasLaw_complexGaussian1D hX
  have hY_meas : AEMeasurable (fun ω ↦ a * X ω + N ω) P :=
    (hX.aemeasurable.const_mul a).add hN_lp.aestronglyMeasurable.aemeasurable
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, a * X ω + N ω)) P :=
    hX.aemeasurable.prodMk hY_meas
  have hE_lp : MemLp (fun ω ↦ X ω - α * (a * X ω + N ω)) 2 P :=
    hX_lp.sub (((hX_lp.const_mul a).add hN_lp).const_mul α)
  have hE_sq : Integrable (fun ω ↦ ‖X ω - α * (a * X ω + N ω)‖ ^ 2) P :=
    integrable_norm_sq_of_memLp_two hE_lp
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := integrable_norm_sq_of_memLp_two hX_lp
  have hX_mom : ∫ ω, ‖X ω‖ ^ 2 ∂P = σXsq := by
    have h := integral_norm_sq_complexGaussian1D hσX.le
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)] at h
    exact h
  have hg_meas : Measurable (lmmseTiltPotential α σXsq σEsq) :=
    measurable_lmmseTiltPotential α σXsq σEsq
  have hsub_int : Integrable (fun ω ↦ Real.log (σXsq / σEsq) -
      ‖X ω - α * (a * X ω + N ω)‖ ^ 2 / σEsq) P :=
    (integrable_const _).sub (hE_sq.div_const σEsq)
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hg_meas.aestronglyMeasurable hpair_meas]
    exact hsub_int.add (hX_sq.div_const σXsq)
  · rw [integral_map hpair_meas hg_meas.aestronglyMeasurable]
    change ∫ ω, (Real.log (σXsq / σEsq) - ‖X ω - α * (a * X ω + N ω)‖ ^ 2 / σEsq +
      ‖X ω‖ ^ 2 / σXsq) ∂P = _
    rw [integral_add hsub_int (hX_sq.div_const σXsq),
      integral_sub (integrable_const _) (hE_sq.div_const σEsq),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div,
      hX_mom, div_self hσX.ne', lmmse_var_ratio a hσX hσN]

/-- **Worst-case uncorrelated additive noise mutual information lower bound**
(Hassibi–Hochwald 2003, Theorem 1; Björnson–Hoydis–Sanguinetti 2017, Appendix C.3):
for a scalar proper complex Gaussian input `X ~ CN(0, σXsq)` and any square-integrable additive
noise `N` with `∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σNsq` and `∫ ω, X ω * star (N ω) ∂P = 0`, the mutual
information between `X` and `Y = a * X + N` is at least
`ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq))`. -/
theorem ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ}
    {σXsq σNsq : ℝ} (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN_lp : MemLp N 2 P)
    (hN_var : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σNsq)
    (hcorr : ∫ ω, X ω * star (N ω) ∂P = 0) :
    ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq)) ≤
      mutualInfoRV X (fun ω ↦ a * X ω + N ω) P := by
  set Y : Ω → ℂ := fun ω ↦ a * X ω + N ω
  set ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (X ω, Y ω)
  set σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
  set α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
  set σEsq : ℝ := σXsq * σNsq / σYsq
  have hY_pos : 0 < σYsq := by positivity
  have hE_pos : 0 < σEsq := by positivity
  have hY_meas : AEMeasurable Y P :=
    (hX.aemeasurable.const_mul a).add hN_lp.aestronglyMeasurable.aemeasurable
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY_meas
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas).mpr inferInstance
  have hfst : ρ.fst = complexGaussian1D 0 σXsq := by
    rw [Measure.fst_map_prodMk₀ hX.aemeasurable hY_meas, hX.map_eq]
  obtain ⟨hint_g, hval_g⟩ :=
    integrable_and_integral_lmmseTiltPotential_map (a := a) hσX hσN hX hN_lp
  obtain ⟨hint_exp, hval_exp⟩ :=
    integrable_and_integral_exp_lmmseTiltPotential_prod (ν := ρ.snd) α hσX hE_pos
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := ρ) (ν := ρ.fst.prod ρ.snd) hint_g (hfst ▸ hint_exp)
  rw [hfst, hval_exp, Real.log_one, sub_zero] at hdv
  rw [mutualInfoRV_def, mutualInfo_def, hfst]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hdv
  rw [hval_g]
  have hE_le : ∫ ω, ‖X ω - α * Y ω‖ ^ 2 ∂P ≤ σEsq :=
    integral_norm_sq_lmmse_le hσX hσN hX hN_lp hN_var hcorr
  have hdiv : (∫ ω, ‖X ω - α * Y ω‖ ^ 2 ∂P) / σEsq ≤ 1 := (div_le_one hE_pos).mpr hE_le
  dsimp only [α, σEsq, σYsq, Y] at hdiv
  linarith

/-- Base-2 (bits) corollary of the worst-case uncorrelated additive noise mutual information lower
bound when `mutualInfoRV X (fun ω ↦ a * X ω + N ω) P ≠ ∞`. -/
theorem logb_two_le_toReal_mutualInfoRV_complexGaussian1D_add_uncorrelated {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ}
    {σXsq σNsq : ℝ} (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN_lp : MemLp N 2 P)
    (hN_var : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ σNsq)
    (hcorr : ∫ ω, X ω * star (N ω) ∂P = 0)
    (hfin : mutualInfoRV X (fun ω ↦ a * X ω + N ω) P ≠ ∞) :
    Real.logb 2 (1 + ‖a‖ ^ 2 * σXsq / σNsq) ≤
      (mutualInfoRV X (fun ω ↦ a * X ω + N ω) P).toReal / Real.log 2 := by
  have hle := ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated (a := a)
    hσX hσN hX hN_lp hN_var hcorr
  have hnn : 0 ≤ ‖a‖ ^ 2 * σXsq / σNsq := by positivity
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq) :=
    Real.log_nonneg (by linarith)
  have htoReal : Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq) ≤
      (mutualInfoRV X (fun ω ↦ a * X ω + N ω) P).toReal := by
    have h := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_ofReal hlog_nonneg] at h
  rw [Real.logb]
  exact div_le_div_of_nonneg_right htoReal (Real.log_pos (by norm_num)).le

end UncorrelatedLowerBound

/-! ### Exact complex Gaussian channel mutual information -/

section GaussianExact

private def complexShear (a : ℂ) : ℂ × ℂ ≃ᵐ ℂ × ℂ where
  toFun p := (p.1, a * p.1 + p.2)
  invFun p := (p.1, p.2 - a * p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma volume_preserving_complexShear (a : ℂ) :
    MeasurePreserving (complexShear a) (volume : Measure (ℂ × ℂ)) volume := by
  refine ⟨(complexShear a).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (complexShear a).measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply (hs.preimage (complexShear a).measurable), Measure.prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' ((complexShear a) ⁻¹' s) =
      (fun n ↦ a * x + n) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_add_left (volume : Measure ℂ) (a * x)).measure_preimage
    ((hs.preimage measurable_prodMk_left).nullMeasurableSet)

private lemma complexGaussian_joint_pdf_factor (a : ℂ) {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq) (x y : ℂ) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    let σEsq : ℝ := σXsq * σNsq / σYsq
    complexGaussian1DPDF 0 σXsq x *
        complexGaussian1DPDF 0 σNsq (y - a * x) =
      complexGaussian1DPDF (α * y) σEsq x *
        complexGaussian1DPDF 0 σYsq y := by
  intro σYsq α σEsq
  have hY_pos : 0 < σYsq := by positivity
  have hE_pos : 0 < σEsq := by positivity
  simp only [complexGaussian1DPDF_def,
    complexGaussian1DPDFReal_of_pos _ hσX,
    complexGaussian1DPDFReal_of_pos _ hσN,
    complexGaussian1DPDFReal_of_pos _ hE_pos,
    complexGaussian1DPDFReal_of_pos _ hY_pos, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hdenom : (Real.pi * σXsq) * (Real.pi * σNsq) = (Real.pi * σEsq) * (Real.pi * σYsq) := by
    dsimp only [σEsq]
    field_simp [hY_pos.ne']
  have hexp :
      -‖x‖ ^ 2 / σXsq + -‖y - a * x‖ ^ 2 / σNsq =
        -‖x - α * y‖ ^ 2 / σEsq + -‖y‖ ^ 2 / σYsq := by
    have hnorm1 : ‖y - a * x‖ ^ 2 =
        ‖y‖ ^ 2 - 2 * (y * star (a * x)).re + ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sq_sub_complex, norm_mul, mul_pow]
    have hnorm2 : ‖x - α * y‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * (x * star (α * y)).re + ‖α‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_sq_sub_complex, norm_mul, mul_pow]
    have hα_norm : ‖α‖ ^ 2 = ‖a‖ ^ 2 * σXsq ^ 2 / σYsq ^ 2 := by
      simp only [α, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hσX, abs_of_pos hY_pos, div_pow, mul_pow]
    have hcross : (x * star (α * y)).re = (σXsq / σYsq) * (y * star (a * x)).re := by
      have h1 : x * star (α * y) = ((σXsq / σYsq : ℝ) : ℂ) * star (y * star (a * x)) := by
        simp only [α, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_div, Complex.conj_conj]
        ring
      rw [h1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    rw [hnorm1, hnorm2, hα_norm, hcross]
    dsimp only [σEsq, σYsq]
    field_simp [hσX.ne', hσN.ne', hY_pos.ne']
    ring
  rw [div_mul_div_comm, div_mul_div_comm, hdenom, ← Real.exp_add, ← Real.exp_add, hexp]

private lemma map_complexShear_complexGaussian1D_prod (a : ℂ) {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq) :
    let σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
    let α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
    let σEsq : ℝ := σXsq * σNsq / σYsq
    ((complexGaussian1D 0 σXsq).prod (complexGaussian1D 0 σNsq)).map
        (complexShear a) =
      ((complexGaussian1D 0 σXsq).prod (complexGaussian1D 0 σYsq)).withDensity
        fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z)) := by
  intro σYsq α σEsq
  have hY_pos : 0 < σYsq := by positivity
  have hE_pos : 0 < σEsq := by positivity
  have hmg : Measurable fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z)) :=
    (measurable_lmmseTiltPotential α σXsq σEsq).exp.ennreal_ofReal
  have hmp : Measurable fun z : ℂ × ℂ ↦
      complexGaussian1DPDF 0 σXsq z.1 * complexGaussian1DPDF 0 σYsq z.2 :=
    ((measurable_complexGaussian1DPDF 0 σXsq).comp measurable_fst).mul
      ((measurable_complexGaussian1DPDF 0 σYsq).comp measurable_snd)
  rw [complexGaussian1D_eq_withDensity_pdf 0 hσX,
    complexGaussian1D_eq_withDensity_pdf 0 hσN,
    complexGaussian1D_eq_withDensity_pdf 0 hY_pos,
    prod_withDensity (measurable_complexGaussian1DPDF 0 σXsq)
      (measurable_complexGaussian1DPDF 0 σNsq),
    prod_withDensity (measurable_complexGaussian1DPDF 0 σXsq)
      (measurable_complexGaussian1DPDF 0 σYsq),
    ← Measure.volume_eq_prod, MeasurableEquiv.map_withDensity,
    (volume_preserving_complexShear a).map_eq, ← withDensity_mul _ hmp hmg]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  change complexGaussian1DPDF 0 σXsq z.1 *
      complexGaussian1DPDF 0 σNsq (z.2 - a * z.1) =
    complexGaussian1DPDF 0 σXsq z.1 *
      complexGaussian1DPDF 0 σYsq z.2 *
      ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z))
  rw [complexGaussian_joint_pdf_factor a hσX hσN z.1 z.2,
    ← exp_lmmseTiltPotential_mul_pdf α hσX hE_pos z.1 z.2]
  ring

private lemma map_pair_complexGaussian_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℂ} (a : ℂ) {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN : HasLaw N (complexGaussian1D 0 σNsq) P)
    (hind : X ⟂ᵢ[P] N) :
    P.map (fun ω ↦ (X ω, a * X ω + N ω)) =
      ((complexGaussian1D 0 σXsq).prod
        (complexGaussian1D 0 (‖a‖ ^ 2 * σXsq + σNsq))).withDensity
        fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential
          (star a * (σXsq : ℂ) / ((‖a‖ ^ 2 * σXsq + σNsq : ℝ) : ℂ))
          σXsq (σXsq * σNsq / (‖a‖ ^ 2 * σXsq + σNsq)) z)) := by
  have hjoint : P.map (fun ω ↦ (X ω, N ω)) =
      (complexGaussian1D 0 σXsq).prod (complexGaussian1D 0 σNsq) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable).mp hind,
      hX.map_eq, hN.map_eq]
  change P.map ((complexShear a) ∘ (fun ω ↦ (X ω, N ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (complexShear a).measurable.aemeasurable
    (hX.aemeasurable.prodMk hN.aemeasurable), hjoint]
  exact map_complexShear_complexGaussian1D_prod a hσX hσN

/-- The output `a * X + N` of a scalar complex Gaussian additive channel with independent centered
proper complex Gaussian input `X ~ CN(0, σXsq)` and noise `N ~ CN(0, σNsq)` has law
`CN(0, ‖a‖ ^ 2 * σXsq + σNsq)`. -/
theorem hasLaw_complexGaussian_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN : HasLaw N (complexGaussian1D 0 σNsq) P)
    (hind : X ⟂ᵢ[P] N) :
    HasLaw (fun ω ↦ a * X ω + N ω)
      (complexGaussian1D 0 (‖a‖ ^ 2 * σXsq + σNsq)) P := by
  have hY_meas : AEMeasurable (fun ω ↦ a * X ω + N ω) P :=
    (hX.aemeasurable.const_mul a).add hN.aemeasurable
  refine ⟨hY_meas, ?_⟩
  have hmap_pair := map_pair_complexGaussian_add_indep a hσX hσN hX hN hind
  have hsnd : P.map (fun ω ↦ a * X ω + N ω) =
      (P.map fun ω ↦ (X ω, a * X ω + N ω)).snd :=
    (Measure.snd_map_prodMk₀ hX.aemeasurable hY_meas).symm
  rw [hsnd, hmap_pair]
  set α : ℂ := star a * (σXsq : ℂ) / ((‖a‖ ^ 2 * σXsq + σNsq : ℝ) : ℂ)
  set σEsq : ℝ := σXsq * σNsq / (‖a‖ ^ 2 * σXsq + σNsq)
  have hE_pos : 0 < σEsq := by positivity
  ext s hs
  rw [Measure.snd_apply hs, withDensity_apply _ (hs.preimage measurable_snd)]
  have hmeas : Measurable fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z)) :=
    (measurable_lmmseTiltPotential α σXsq σEsq).exp.ennreal_ofReal
  rw [← lintegral_indicator (hs.preimage measurable_snd),
    lintegral_prod_symm _ (hmeas.indicator (hs.preimage measurable_snd)).aemeasurable]
  have hinner : ∀ y : ℂ,
      ∫⁻ x, (Prod.snd ⁻¹' s).indicator
        (fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z))) (x, y)
        ∂complexGaussian1D 0 σXsq = s.indicator (fun _ ↦ 1) y := fun y ↦ by
    by_cases hy : y ∈ s
    · have hpt : ∀ x : ℂ, (Prod.snd ⁻¹' s).indicator
          (fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z))) (x, y) =
          ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq (x, y))) :=
        fun x ↦ Set.indicator_of_mem (show (x, y) ∈ Prod.snd ⁻¹' s from hy) _
      simp_rw [hpt, Set.indicator_of_mem hy]
      exact lintegral_exp_lmmseTiltPotential_x α hσX hE_pos y
    · have hpt : ∀ x : ℂ, (Prod.snd ⁻¹' s).indicator
          (fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z))) (x, y) = 0 :=
        fun x ↦ Set.indicator_of_notMem (show (x, y) ∉ Prod.snd ⁻¹' s from hy) _
      simp_rw [hpt, Set.indicator_of_notMem hy, lintegral_zero]
  simp_rw [hinner, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- **Exact mutual information of a scalar complex Gaussian additive channel**:
for independent centered proper complex Gaussians `X ~ CN(0, σXsq)` and `N ~ CN(0, σNsq)`,
`mutualInfoRV X (fun ω ↦ a * X ω + N ω) P = ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq))`.
-/
theorem mutualInfoRV_complexGaussian_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN : HasLaw N (complexGaussian1D 0 σNsq) P)
    (hind : X ⟂ᵢ[P] N) :
    mutualInfoRV X (fun ω ↦ a * X ω + N ω) P =
      ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq)) := by
  set Y : Ω → ℂ := fun ω ↦ a * X ω + N ω
  set ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (X ω, Y ω)
  have hX_lp : MemLp X 2 P := memLp_of_hasLaw_complexGaussian1D hX
  have hN_lp : MemLp N 2 P := memLp_of_hasLaw_complexGaussian1D hN
  have hY_law : HasLaw Y (complexGaussian1D 0 (‖a‖ ^ 2 * σXsq + σNsq)) P :=
    hasLaw_complexGaussian_add_indep hσX hσN hX hN hind
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    hX.aemeasurable.prodMk hY_law.aemeasurable
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas).mpr inferInstance
  set σYsq : ℝ := ‖a‖ ^ 2 * σXsq + σNsq
  set α : ℂ := star a * (σXsq : ℂ) / (σYsq : ℂ)
  set σEsq : ℝ := σXsq * σNsq / σYsq
  have hE_pos : 0 < σEsq := by positivity
  set R : Measure (ℂ × ℂ) :=
    (complexGaussian1D 0 σXsq).prod (complexGaussian1D 0 σYsq)
  have hprod_eq : ρ.fst.prod ρ.snd = R := by
    rw [Measure.fst_map_prodMk₀ hX.aemeasurable hY_law.aemeasurable,
      Measure.snd_map_prodMk₀ hX.aemeasurable hY_law.aemeasurable, hX.map_eq, hY_law.map_eq]
  have hρ_eq : ρ = R.withDensity
      fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z)) :=
    map_pair_complexGaussian_add_indep a hσX hσN hX hN hind
  have hac : ρ ≪ R := by
    rw [hρ_eq]
    exact withDensity_absolutelyContinuous _ _
  have hllr_ae : llr ρ R =ᵐ[ρ] lmmseTiltPotential α σXsq σEsq := by
    have href : llr (R.withDensity
        fun z ↦ ENNReal.ofReal (Real.exp (lmmseTiltPotential α σXsq σEsq z))) R =ᵐ[R]
        lmmseTiltPotential α σXsq σEsq :=
      TauCeti.llr_withDensity_exp (measurable_lmmseTiltPotential α σXsq σEsq).aemeasurable
    rw [← hρ_eq] at href
    exact hac.ae_le href
  obtain ⟨hint_g, hval_g⟩ :=
    integrable_and_integral_lmmseTiltPotential_map (a := a) hσX hσN hX hN_lp
  have hint_llr : Integrable (llr ρ R) ρ := (integrable_congr hllr_ae).mpr hint_g
  rw [mutualInfoRV_def, mutualInfo_def, hprod_eq, klDiv_of_ac_of_integrable hac hint_llr,
    integral_congr_ae hllr_ae, hval_g]
  simp only [probReal_univ, add_sub_cancel_right]
  congr 1
  have hN_mom : ∫ ω, ‖N ω‖ ^ 2 ∂P = σNsq := by
    have h := integral_norm_sq_complexGaussian1D hσN.le
    rw [← hN.map_eq, integral_map hN.aemeasurable (by fun_prop)] at h
    exact h
  have hcorr : ∫ ω, X ω * star (N ω) ∂P = 0 := by
    have hind_star : X ⟂ᵢ[P] (fun ω ↦ star (N ω)) :=
      hind.comp measurable_id Complex.continuous_conj.measurable
    have hX_mean : ∫ ω, X ω ∂P = 0 := by
      have hm := integral_map (μ := P) (φ := X) (f := id)
        hX.aemeasurable aestronglyMeasurable_id
      rw [hX.map_eq] at hm
      simpa [integral_id_complexGaussian1D] using hm.symm
    rw [hind_star.integral_fun_mul_eq_mul_integral hX_lp.aestronglyMeasurable
      hN_lp.star.aestronglyMeasurable, hX_mean, zero_mul]
  have hE_eq : ∫ ω, ‖X ω - α * Y ω‖ ^ 2 ∂P = σEsq :=
    integral_norm_sq_lmmse_eq_σEsq hσX hσN hX hN_lp hN_mom hcorr
  dsimp only [α, σEsq, σYsq, Y] at hE_eq ⊢
  rw [hE_eq, div_self hE_pos.ne']
  ring

/-- Real-valued mutual information in nats of a scalar complex Gaussian additive channel. -/
theorem toReal_mutualInfoRV_complexGaussian_add_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN : HasLaw N (complexGaussian1D 0 σNsq) P)
    (hind : X ⟂ᵢ[P] N) :
    (mutualInfoRV X (fun ω ↦ a * X ω + N ω) P).toReal =
      Real.log (1 + ‖a‖ ^ 2 * σXsq / σNsq) := by
  have hnn : 0 ≤ ‖a‖ ^ 2 * σXsq / σNsq := by positivity
  rw [mutualInfoRV_complexGaussian_add_indep hσX hσN hX hN hind,
    ENNReal.toReal_ofReal (Real.log_nonneg (by linarith))]

/-- Base-2 (bits) mutual information of a scalar complex Gaussian additive channel. -/
theorem toReal_mutualInfoRV_complexGaussian_add_indep_div_log_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℂ} {a : ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN : HasLaw N (complexGaussian1D 0 σNsq) P)
    (hind : X ⟂ᵢ[P] N) :
    (mutualInfoRV X (fun ω ↦ a * X ω + N ω) P).toReal / Real.log 2 =
      Real.logb 2 (1 + ‖a‖ ^ 2 * σXsq / σNsq) := by
  rw [toReal_mutualInfoRV_complexGaussian_add_indep hσX hσN hX hN hind, Real.logb]

end GaussianExact

/-! ### Non-degenerate attainment, zero-gain, and strict-inequality witnesses -/

section Witnesses

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] Prod.snd :=
  (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr (by simp)

/- Attainment witness: at unit gain `a = 1` and equal variances `σXsq = 2`, `σNsq = 2`, the
independent proper complex Gaussian channel on `ℂ × ℂ` achieves mutual information exactly
`ENNReal.ofReal (Real.log 2)` (1 bit). -/
example :
    let P : Measure (ℂ × ℂ) :=
      (complexGaussian1D 0 2).prod (complexGaussian1D 0 2)
    mutualInfoRV Prod.fst (fun ω : ℂ × ℂ ↦ (1 : ℂ) * ω.1 + ω.2) P =
      ENNReal.ofReal (Real.log 2) := by
  intro P
  have hX : HasLaw (Prod.fst : ℂ × ℂ → ℂ) (complexGaussian1D 0 2) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hN : HasLaw (Prod.snd : ℂ × ℂ → ℂ) (complexGaussian1D 0 2) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hind : (Prod.fst : ℂ × ℂ → ℂ) ⟂ᵢ[P] Prod.snd := indepFun_fst_snd_prod _ _
  rw [mutualInfoRV_complexGaussian_add_indep (by norm_num) (by norm_num) hX hN hind]
  norm_num

/-- Zero-gain sharpness witness: at channel gain `a = 0`, independent complex Gaussian input and
noise give zero mutual information, matching `Real.log (1 + 0) = 0`. -/
theorem mutualInfoRV_complexGaussian_add_zero_gain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X N : Ω → ℂ} {σXsq σNsq : ℝ}
    (hσX : 0 < σXsq) (hσN : 0 < σNsq)
    (hX : HasLaw X (complexGaussian1D 0 σXsq) P)
    (hN : HasLaw N (complexGaussian1D 0 σNsq) P)
    (hind : X ⟂ᵢ[P] N) :
    mutualInfoRV X (fun ω ↦ (0 : ℂ) * X ω + N ω) P = 0 := by
  rw [mutualInfoRV_complexGaussian_add_indep hσX hσN hX hN hind]
  simp

private noncomputable def bpskComplexNoise : Measure ℂ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((√2 : ℝ) : ℂ) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-((√2 : ℝ) : ℂ))

private instance instIsProbabilityMeasureBpskComplexNoise :
    IsProbabilityMeasure bpskComplexNoise := by
  refine ⟨?_⟩
  simp only [bpskComplexNoise, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- **Strict-inequality non-Gaussian noise witness**: for symmetric binary-amplitude ($\pm\sqrt{2}$)
additive noise independent of $X \sim \mathcal{CN}(0, 2)$, the noise has exact variance $2$ and
vanishing cross-correlation $\mathbb{E}[X \bar{N}] = 0$, while the channel mutual information is
strictly greater than the Gaussian lower bound $\log 2$. -/
theorem exists_uncorrelated_nonGaussian_mutualInfoRV_strict_gt :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X N : Ω → ℂ),
      HasLaw X (complexGaussian1D 0 2) P ∧
      MemLp N 2 P ∧
      (∫ ω, ‖N ω‖ ^ 2 ∂P = 2) ∧
      (∫ ω, X ω * star (N ω) ∂P = 0) ∧
      ENNReal.ofReal (Real.log 2) < mutualInfoRV X (fun ω ↦ X ω + N ω) P := by
  set P : Measure (ℂ × ℂ) := (complexGaussian1D 0 2).prod bpskComplexNoise
  have h2_ne : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hX_law : HasLaw (Prod.fst : ℂ × ℂ → ℂ) (complexGaussian1D 0 2) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hN_lp : MemLp (Prod.snd : ℂ × ℂ → ℂ) 2 P := by
    have hdir : ∀ c : ℂ, MemLp (id : ℂ → ℂ) 2 (Measure.dirac c) := fun c ↦
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_dirac (by simp))
    have hbpsk : MemLp (id : ℂ → ℂ) 2 bpskComplexNoise :=
      ((hdir _).smul_measure h2_ne).add_measure ((hdir _).smul_measure h2_ne)
    have hmap : P.map Prod.snd = bpskComplexNoise := by simp [P]
    rw [← hmap] at hbpsk
    exact (memLp_map_measure_iff hbpsk.aestronglyMeasurable measurable_snd.aemeasurable).mp hbpsk
  have hN_var : ∫ ω : ℂ × ℂ, ‖ω.2‖ ^ 2 ∂P = 2 := by
    have hmap : P.map Prod.snd = bpskComplexNoise := by simp [P]
    have hm := integral_map (μ := P) (φ := Prod.snd) (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      measurable_snd.aemeasurable (by fun_prop)
    rw [hmap] at hm
    rw [← hm, bpskComplexNoise,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure h2_ne)
        ((integrable_dirac (by simp)).smul_measure h2_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hcorr : ∫ ω : ℂ × ℂ, ω.1 * star ω.2 ∂P = 0 := by
    have hind : (Prod.fst : ℂ × ℂ → ℂ) ⟂ᵢ[P] (fun ω : ℂ × ℂ ↦ star ω.2) :=
      (indepFun_fst_snd_prod _ _).comp measurable_id Complex.continuous_conj.measurable
    have hX_mean : ∫ ω : ℂ × ℂ, ω.1 ∂P = 0 := by
      have hm := integral_map (μ := P) (φ := Prod.fst) (f := id)
        measurable_fst.aemeasurable aestronglyMeasurable_id
      rw [show P.map Prod.fst = complexGaussian1D 0 2 by simp [P]] at hm
      simpa [integral_id_complexGaussian1D] using hm.symm
    rw [hind.integral_fun_mul_eq_mul_integral measurable_fst.aestronglyMeasurable
      (Complex.continuous_conj.measurable.comp measurable_snd).aestronglyMeasurable,
      hX_mean, zero_mul]
  refine ⟨ℂ × ℂ, inferInstance, P, inferInstance, Prod.fst, Prod.snd,
    hX_law, hN_lp, hN_var, hcorr, ?_⟩
  set ρ : Measure (ℂ × ℂ) := P.map fun ω : ℂ × ℂ ↦ (ω.1, ω.1 + ω.2)
  have hfst : ρ.fst = complexGaussian1D 0 2 := by
    rw [Measure.fst_map_prodMk₀ measurable_fst.aemeasurable (by fun_prop)]
    simp [P]
  set S : Set (ℂ × ℂ) := {z : ℂ × ℂ | z.2 - z.1 = ((√2 : ℝ) : ℂ) ∨ z.2 - z.1 = -((√2 : ℝ) : ℂ)}
  have hS : MeasurableSet S :=
    ((isClosed_eq (continuous_snd.sub continuous_fst) continuous_const).union
      (isClosed_eq (continuous_snd.sub continuous_fst) continuous_const)).measurableSet
  have hρS : ρ S = 1 := by
    rw [Measure.map_apply (by fun_prop) hS]
    set T : Set ℂ := {((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)}
    have hT : MeasurableSet T := (Set.toFinite T).measurableSet
    have hpre : (fun ω : ℂ × ℂ ↦ (ω.1, ω.1 + ω.2)) ⁻¹' S = Set.univ ×ˢ T := by
      ext ⟨x, n⟩
      simp [S, T]
    rw [hpre, show P = (complexGaussian1D 0 2).prod bpskComplexNoise from rfl,
      Measure.prod_prod, measure_univ, one_mul]
    simp only [bpskComplexNoise, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hT]
    have h1 : ((√2 : ℝ) : ℂ) ∈ T := Set.mem_insert _ _
    have h2 : -((√2 : ℝ) : ℂ) ∈ T := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hprodS : (ρ.fst.prod ρ.snd) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    have hslice : ∀ y : ℂ, ρ.fst ((fun x ↦ (x, y)) ⁻¹' S) = 0 := fun y ↦ by
      have hsub : (fun x ↦ (x, y)) ⁻¹' S = {y - ((√2 : ℝ) : ℂ), y + ((√2 : ℝ) : ℂ)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          S]
        constructor
        · rintro (h | h) <;> [left; right] <;> linear_combination -h
        · rintro (rfl | rfl) <;> [left; right] <;> ring
      rw [hsub, hfst, complexGaussian1D_eq_withDensity_pdf 0 (by norm_num)]
      have hvol : (volume : Measure ℂ) {y - ((√2 : ℝ) : ℂ), y + ((√2 : ℝ) : ℂ)} = 0 :=
        Set.toFinite _ |>.measure_zero volume
      exact withDensity_absolutelyContinuous _ _ hvol
    simp_rw [hslice, lintegral_zero]
  have hnot_ac : ¬ ρ ≪ ρ.fst.prod ρ.snd := fun hac ↦ by
    have h0 := hac hprodS
    rw [hρS] at h0
    exact one_ne_zero h0
  rw [mutualInfoRV_def, mutualInfo_def, klDiv_of_not_ac hnot_ac]
  exact ENNReal.ofReal_lt_top

end Witnesses

end InformationTheory
