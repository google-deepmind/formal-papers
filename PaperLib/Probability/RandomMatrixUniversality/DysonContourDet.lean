module

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
public import PaperLib.Probability.RandomMatrixUniversality.DysonContour
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Contour-Determinant and Hermite--Genocchi Representation for Dyson Heat Flow

Foundational infrastructure for the Dyson heat-flow proof of the perturbed GUE multiplicative
eigenvalue formula:

- `ProbabilityTheory.gueHBasis`: orthonormal real basis of `N × N` Hermitian matrices under the
  Frobenius inner product, with `gaussianEnsemble_eq_sum_hermBasis` and
  `sum_hermLaplacian_unitary_inv` (unitary invariance of the Hermitian Laplacian).
- `ProbabilityTheory.heatMoment`: holomorphic heat-flow moments `∫ x^k φ(x) p_{t/N}(x - z) dx`,
  with `heatMoment_ofReal`, `heatMoment_pde`, and `contDiffOn_heatMoment`.
- `ProbabilityTheory.hgDet` and `ProbabilityTheory.contourDet`: Hermite--Genocchi divided-difference
  determinant and Cauchy contour-integral determinant on `{‖X‖ < L}`, proved `C²`, unitarily
  invariant, and equal on all Hermitian matrices (`contourDet_eq_hgDet`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace ProbabilityTheory

/-! ### Parametric Interval Integral Smoothness and Hermitian Orthonormal Basis -/

private lemma isFiniteMeasure_comap_Icc (a b : ℝ) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume) := ⟨by
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ MeasurableSet.subtype_image measurableSet_Icc hs) _ MeasurableSet.univ,
    Subtype.coe_image_univ]
  exact measure_Icc_lt_top⟩

private lemma intervalIntegral_eq_comap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → G) :
    ∫ s in a..b, f s =
      ∫ y : Set.Icc a b, (1 : ℝ) • f (y : ℝ) ∂(Measure.comap Subtype.val volume) := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_subtype_comap measurableSet_Icc f]; simp

private lemma contDiffOn_intervalIntegral_of_contDiffOn {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a ≤ b) {n : ℕ∞} {W : Set (E × ℝ)} (hW : IsOpen W)
    {F : E × ℝ → G} (hF : ContDiffOn ℝ n F W) {U : Set E}
    (hUW : ∀ x ∈ U, ∀ s ∈ Set.Icc a b, (x, s) ∈ W) :
    ContDiffOn ℝ n (fun x ↦ ∫ s in a..b, F (x, s)) U := by
  have := isFiniteMeasure_comap_Icc a b
  simp_rw [intervalIntegral_eq_comap hab]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
    continuous_subtypeVal hW hF fun x hx y ↦ hUW x hx y.val y.property

private lemma hasFDerivAt_intervalIntegral_of_contDiffOn {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a ≤ b) {W : Set (E × ℝ)} (hW : IsOpen W)
    {F : E × ℝ → G} (hF : ContDiffOn ℝ 1 F W) {x₀ : E}
    (hx₀ : ∀ s ∈ Set.Icc a b, (x₀, s) ∈ W) :
    HasFDerivAt (fun x ↦ ∫ s in a..b, F (x, s))
      (∫ s in a..b, fderiv ℝ (fun x ↦ F (x, s)) x₀) x₀ := by
  have := isFiniteMeasure_comap_Icc a b
  simp_rw [intervalIntegral_eq_comap hab]
  exact TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
    continuous_subtypeVal hW hF fun y ↦ hx₀ y.val y.property

private lemma hasDerivAt_intervalIntegral_of_contDiffOn {a b : ℝ} (hab : a ≤ b)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F W)
    {x₀ : ℝ} (hx₀ : ∀ s ∈ Set.Icc a b, (x₀, s) ∈ W) :
    HasDerivAt (fun x ↦ ∫ s in a..b, F (x, s))
      (∫ s in a..b, deriv (fun x ↦ F (x, s)) x₀) x₀ := by
  have hfd := hasFDerivAt_intervalIntegral_of_contDiffOn hab hW hF hx₀
  refine hfd.hasDerivAt.congr_deriv ?_
  have hint : IntegrableOn (fun s ↦ fderiv ℝ (fun x ↦ F (x, s)) x₀) (Set.Ioc a b) volume := by
    have hcont : ContinuousOn (fun s ↦ fderiv ℝ (fun x ↦ F (x, s)) x₀) (Set.Icc a b) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ F p) W :=
        hF.continuousOn_fderiv_of_isOpen hW le_rfl
      have h2 : ContinuousOn (fun s : ℝ ↦ (fderiv ℝ F (x₀, s)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) (Set.Icc a b) :=
        (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous).comp_continuousOn
          (h1.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ hx₀ s hs)
      refine h2.congr fun s hs ↦ ?_
      have hdiff : DifferentiableAt ℝ F (x₀, s) :=
        (hF.contDiffAt (hW.mem_nhds (hx₀ s hs))).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt (fun x ↦ F (x, s))
          ((fderiv ℝ F (x₀, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x₀ :=
        (hdiff.hasFDerivAt.comp x₀
          ((hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) s x₀))).congr_fderiv
            (by ext; simp)
      exact hcomp.fderiv
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ContinuousLinearMap.integral_apply hint]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ ?_); rfl

/-- Orthonormal basis of `N × N` Hermitian matrices under the Frobenius inner product. -/
def gueHBasis (N : ℕ) (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if p.1 = p.2 then if i = p.1 ∧ j = p.1 then 1 else 0
    else if p.1 < p.2 then
      if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
    else
      if i = p.2 ∧ j = p.1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
      else if i = p.1 ∧ j = p.2 then -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)
      else 0

/-- Definitional expansion of `ProbabilityTheory.gueHBasis`. -/
theorem gueHBasis_def (N : ℕ) (p : Fin N × Fin N) :
    gueHBasis N p = Matrix.of fun i j ↦
      if p.1 = p.2 then if i = p.1 ∧ j = p.1 then 1 else 0
      else if p.1 < p.2 then
        if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
      else
        if i = p.2 ∧ j = p.1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
        else if i = p.1 ∧ j = p.2 then -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)
        else 0 := (rfl)

/-- Every basis matrix `gueHBasis N p` is Hermitian. -/
@[simp] theorem isHermitian_gueHBasis (N : ℕ) (p : Fin N × Fin N) :
    (gueHBasis N p).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, gueHBasis, Matrix.of_apply]
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp only [h.ne, h, ↓reduceIte]
    by_cases h1 : (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)
    · have h2 : (j = p.1 ∧ i = p.2) ∨ (j = p.2 ∧ i = p.1) := by tauto
      simp [h1, h2]
    · have h2 : ¬((j = p.1 ∧ i = p.2) ∨ (j = p.2 ∧ i = p.1)) := by tauto
      simp [h1, h2]
  · simp only [h, ↓reduceIte]
    by_cases h1 : i = p.2 ∧ j = p.2
    · simp [h1]
    · have h2 : ¬(j = p.2 ∧ i = p.2) := by tauto
      simp [h1, h2]
  · simp only [h.ne', not_lt.mpr h.le, ↓reduceIte]
    split_ifs <;> simp_all [h.ne, h.ne']

private lemma hermBasis_apply_eq_zero {N : ℕ} {p : Fin N × Fin N} {i j : Fin N}
    (h1 : p ≠ (i, j)) (h2 : p ≠ (j, i)) : gueHBasis N p i j = 0 := by
  have ha : ¬(i = p.1 ∧ j = p.2) := fun ⟨a, b⟩ ↦ h1 (Prod.ext a.symm b.symm)
  have hb : ¬(i = p.2 ∧ j = p.1) := fun ⟨a, b⟩ ↦ h2 (Prod.ext b.symm a.symm)
  simp only [gueHBasis, Matrix.of_apply]
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [h.ne, h, ha, hb]
  · have hc : ¬(i = p.2 ∧ j = p.2) := fun ⟨a, b⟩ ↦ ha ⟨a.trans h.symm, b⟩
    simp [h, hc]
  · simp [h.ne', not_lt.mpr h.le, ha, hb]

private lemma trace_mul_hermBasis {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) :
    Matrix.trace (X * gueHBasis N p) =
      if p.1 = p.2 then X p.1 p.1
      else if p.1 < p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (X p.2 p.1 + X p.1 p.2)
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I * (X p.1 p.2 - X p.2 p.1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single p.1 (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hermBasis_apply_eq_zero (fun h ↦ hi ((congr_arg Prod.snd h).symm.trans h1.symm))
        (fun h ↦ hi (congr_arg Prod.fst h).symm), mul_zero]) (by simp)]
    rw [Finset.sum_eq_single p.1 (fun j _ hj ↦ by
      rw [hermBasis_apply_eq_zero (fun h ↦ hj (congr_arg Prod.fst h).symm)
        (fun h ↦ hj ((congr_arg Prod.snd h).symm.trans h1.symm)), mul_zero]) (by simp)]
    simp [gueHBasis, h1]
  · rw [Finset.sum_eq_add p.1 p.2 h2.ne
      (fun i _ ⟨hi1, hi2⟩ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hermBasis_apply_eq_zero (fun h ↦ hi2 (congr_arg Prod.snd h).symm)
          (fun h ↦ hi1 (congr_arg Prod.fst h).symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single p.2 (fun j _ hj ↦ by
        rw [hermBasis_apply_eq_zero (fun h ↦ h2.ne (congr_arg Prod.snd h).symm)
          (fun h ↦ hj (congr_arg Prod.snd h).symm), mul_zero]) (by simp),
      Finset.sum_eq_single p.1 (fun j _ hj ↦ by
        rw [hermBasis_apply_eq_zero (fun h ↦ hj (congr_arg Prod.fst h).symm)
          (fun h ↦ h2.ne (congr_arg Prod.fst h)), mul_zero]) (by simp)]
    simp only [gueHBasis, Matrix.of_apply, h1, h2, ↓reduceIte, and_self, or_true, true_or]; ring
  · rw [Finset.sum_eq_add p.1 p.2 h1
      (fun i _ ⟨hi1, hi2⟩ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hermBasis_apply_eq_zero (fun h ↦ hi2 (congr_arg Prod.snd h).symm)
          (fun h ↦ hi1 (congr_arg Prod.fst h).symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single p.2 (fun j _ hj ↦ by
        rw [hermBasis_apply_eq_zero (fun h ↦ h1 (congr_arg Prod.snd h).symm)
          (fun h ↦ hj (congr_arg Prod.snd h).symm), mul_zero]) (by simp),
      Finset.sum_eq_single p.1 (fun j _ hj ↦ by
        rw [hermBasis_apply_eq_zero (fun h ↦ hj (congr_arg Prod.fst h).symm)
          (fun h ↦ h1 (congr_arg Prod.fst h)), mul_zero]) (by simp)]
    simp only [gueHBasis, Matrix.of_apply, h1, h2, ↓reduceIte, and_self, Ne.symm h1]; ring

private lemma trace_hermBasis_mul (N : ℕ) (p q : Fin N × Fin N) :
    Matrix.trace (gueHBasis N p * gueHBasis N q) = if p = q then 1 else 0 := by
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; norm_num
  rw [trace_mul_hermBasis]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, gueHBasis, Matrix.of_apply]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp only [h.ne, h, ↓reduceIte, and_self, or_true, true_or]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = 1 := by rw [hinv2]; norm_num
    · simp [h]
    · simp only [h.ne', not_lt.mpr h.le, ↓reduceIte, and_self, h.ne]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I *
              (-((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I) -
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)
          = -(2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              Complex.I ^ 2) := by ring
        _ = 1 := by rw [hinv2, Complex.I_sq]; norm_num
  · simp only [hpq, ↓reduceIte]
    split_ifs with hq1 hq2
    · exact hermBasis_apply_eq_zero (fun h ↦ hpq (h.trans (Prod.ext rfl hq1)))
        (fun h ↦ hpq (h.trans (Prod.ext rfl hq1)))
    · by_cases hsw : p = (q.2, q.1)
      · subst hsw; simp [gueHBasis, hq2.ne', not_lt.mpr hq2.le]
      · rw [hermBasis_apply_eq_zero hsw hpq, hermBasis_apply_eq_zero hpq hsw]; simp
    · by_cases hsw : p = (q.2, q.1)
      · subst hsw
        have hqgt : q.2 < q.1 := lt_of_le_of_ne (not_lt.mp hq2) (Ne.symm hq1)
        simp [gueHBasis, hqgt.ne, hqgt]
      · rw [hermBasis_apply_eq_zero hpq hsw, hermBasis_apply_eq_zero hsw hpq]; simp

private lemma herm_eq_sum_hermBasis {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) :
    X = ∑ p : Fin N × Fin N, ((Matrix.trace (X * gueHBasis N p)).re : ℂ) • gueHBasis N p := by
  have hXstar (i j : Fin N) : star (X j i) = X i j := by
    have := congr_fun (congr_fun hX.eq i) j; simpa [Matrix.conjTranspose_apply] using this
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; norm_num
  have hre (i j : Fin N) : (X j i).re = (X i j).re := by
    simpa using congr_arg Complex.re (hXstar i j)
  have him (i j : Fin N) : (X j i).im = -(X i j).im := by
    have := congr_arg Complex.im (hXstar i j); simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_add (i, j) (j, i) (by simp [hij.ne])
      (fun p _ ⟨h1, h2⟩ ↦ by rw [hermBasis_apply_eq_zero h1 h2, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [trace_mul_hermBasis X (i, j), trace_mul_hermBasis X (j, i)]
    simp only [gueHBasis, Matrix.of_apply, hij.ne, hij.ne', hij, not_lt.mpr hij.le, ↓reduceIte,
      and_self, true_or, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.sub_re, hre i j,
      him i j, zero_mul, sub_zero, mul_zero, mul_one, zero_sub, add_zero]
    symm; push_cast
    calc (((Real.sqrt 2)⁻¹ : ℂ) * ((X i j).re + (X i j).re)) * ((Real.sqrt 2)⁻¹ : ℂ) +
          (-(((Real.sqrt 2)⁻¹ : ℂ) * (-((X i j).im) - (X i j).im))) *
            (((Real.sqrt 2)⁻¹ : ℂ) * Complex.I)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (2 * ((X i j).re : ℂ) + 2 * ((X i j).im : ℂ) * Complex.I) := by push_cast; ring
      _ = X i j := by
        rw [hinv2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ two_ne_zero, one_mul, one_mul, Complex.re_add_im]
  · rw [Finset.sum_eq_single (i, i) (fun p _ hp ↦ by
      rw [hermBasis_apply_eq_zero hp hp, mul_zero]) (by simp), trace_mul_hermBasis X (i, i)]
    simp only [gueHBasis, Matrix.of_apply, ↓reduceIte, and_self, mul_one]
    exact Complex.ext (by simp) (by have := him i i; simp; linarith)
  · rw [Finset.sum_eq_add (j, i) (i, j) (by simp [hij.ne])
      (fun p _ ⟨h1, h2⟩ ↦ by rw [hermBasis_apply_eq_zero h2 h1, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [trace_mul_hermBasis X (j, i), trace_mul_hermBasis X (i, j)]
    simp only [gueHBasis, Matrix.of_apply, hij.ne, hij.ne', hij, not_lt.mpr hij.le, ↓reduceIte,
      and_self, or_true, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.sub_re, hre i j,
      him i j, zero_mul, sub_zero, mul_zero, mul_one, zero_sub, add_zero]
    symm; push_cast
    calc (((Real.sqrt 2)⁻¹ : ℂ) * ((X i j).re + (X i j).re)) * ((Real.sqrt 2)⁻¹ : ℂ) +
          (-(((Real.sqrt 2)⁻¹ : ℂ) * ((X i j).im - -((X i j).im)))) *
            -(((Real.sqrt 2)⁻¹ : ℂ) * Complex.I)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (2 * ((X i j).re : ℂ) + 2 * ((X i j).im : ℂ) * Complex.I) := by push_cast; ring
      _ = X i j := by
        rw [hinv2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ two_ne_zero, one_mul, one_mul, Complex.re_add_im]

/-- Expansion of the GUE matrix `gaussianEnsemble 2 N g` in the orthonormal Hermitian basis. -/
theorem gaussianEnsemble_eq_sum_hermBasis (N : ℕ) (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 2 N g =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • ∑ p : Fin N × Fin N, (g p : ℂ) • gueHBasis N p := by
  ext i j; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [gaussianEnsemble_apply_of_lt_of_ne_one g (by decide) hij,
      Finset.sum_eq_add (i, j) (j, i) (by simp [hij.ne])
        (fun p _ ⟨h1, h2⟩ ↦ by rw [hermBasis_apply_eq_zero h1 h2, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [gueHBasis, Matrix.of_apply, hij.ne, hij.ne', hij, not_lt.mpr hij.le, ↓reduceIte,
      and_self, true_or]; push_cast; ring
  · rw [gaussianEnsemble_apply_self_of_ne_one g (by decide) i,
      Finset.sum_eq_single (i, i) (fun p _ hp ↦ by
        rw [hermBasis_apply_eq_zero hp hp, mul_zero]) (by simp)]
    simp [gueHBasis]
  · rw [gaussianEnsemble_apply_of_gt_of_ne_one g (by decide) hij,
      Finset.sum_eq_add (j, i) (i, j) (by simp [hij.ne])
        (fun p _ ⟨h1, h2⟩ ↦ by rw [hermBasis_apply_eq_zero h2 h1, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [gueHBasis, Matrix.of_apply, hij.ne, hij.ne', hij, not_lt.mpr hij.le, ↓reduceIte,
      and_self, or_true]; push_cast; ring

/-- Unitary invariance of the Hermitian Laplacian along `gueHBasis`. -/
theorem sum_hermLaplacian_unitary_inv {N : ℕ}
    {f : Matrix (Fin N) (Fin N) ℂ → ℝ} {H : Matrix (Fin N) (Fin N) ℂ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (hf : ContDiffAt ℝ 2 f H)
    (hinv : ∀ X : Matrix (Fin N) (Fin N) ℂ, f ((U : Matrix (Fin N) (Fin N) ℂ) * X *
      (star (U : Matrix (Fin N) (Fin N) ℂ))) = f X) :
    ∑ p : Fin N × Fin N,
        iteratedDeriv 2 (fun ε : ℝ ↦ f ((star (U : Matrix (Fin N) (Fin N) ℂ)) * H *
          (U : Matrix (Fin N) (Fin N) ℂ) + (ε : ℂ) • gueHBasis N p)) 0 =
      ∑ p : Fin N × Fin N,
        iteratedDeriv 2 (fun ε : ℝ ↦ f (H + (ε : ℂ) • gueHBasis N p)) 0 := by
  let U_mat : Matrix (Fin N) (Fin N) ℂ := U
  let U_star : Matrix (Fin N) (Fin N) ℂ := star U_mat
  have hUU : U_mat * U_star = 1 := Unitary.coe_mul_star_self U
  have hU'U : U_star * U_mat = 1 := Unitary.coe_star_mul_self U
  have hline2 (V : Matrix (Fin N) (Fin N) ℂ) :
      iteratedDeriv 2 (fun ε : ℝ ↦ f (H + (ε : ℂ) • V)) 0 =
        ((fderiv ℝ (fderiv ℝ f) H) V) V := by
    have hsmul (ε : ℝ) : H + (ε : ℂ) • V = H + ε • V := by ext i j; simp [Complex.real_smul]
    simp_rw [hsmul]
    have hlin (ε : ℝ) : HasDerivAt (fun s : ℝ ↦ H + s • V) V ε :=
      (((hasDerivAt_id ε).smul_const V).const_add H).congr_deriv (one_smul ℝ V)
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ f (H + s • V)) ((fderiv ℝ f (H + ε • V)) V) ε := by
      have hd : {X : Matrix (Fin N) (Fin N) ℂ | DifferentiableAt ℝ f X} ∈ 𝓝 H :=
        (hf.eventually (by norm_num)).mono fun _ hX ↦ hX.differentiableAt (by norm_num)
      have hcont : Continuous fun s : ℝ ↦ H + s • V := by fun_prop
      have hpre := hcont.continuousAt (x := (0 : ℝ)) |>.preimage_mem_nhds
        (by simpa only [zero_smul, add_zero] using hd)
      filter_upwards [hpre] with ε hε
      exact hε.hasFDerivAt.comp_hasDerivAt ε (hlin ε)
    have hderiv1 : deriv (fun s : ℝ ↦ f (H + s • V)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ (fderiv ℝ f (H + ε • V)) V :=
      h1.mono fun _ h ↦ h.deriv
    have h2 : HasDerivAt (fun ε : ℝ ↦ (fderiv ℝ f (H + ε • V)) V)
        (((fderiv ℝ (fderiv ℝ f) H) V) V) 0 := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ f) H :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hEv := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) V H)
      exact (hEv.comp_hasDerivAt_of_eq (0 : ℝ) (hlin 0) (by simp)).congr_deriv
        (by
          change (fderiv ℝ f H) 0 + ((fderiv ℝ (fderiv ℝ f) H) V) V = _
          rw [map_zero, zero_add])
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1.deriv_eq, h2.deriv]
  let O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := Matrix.of fun p q ↦
    (Matrix.trace ((U_mat * gueHBasis N p * U_star) * gueHBasis N q)).re
  have hconj (p : Fin N × Fin N) :
      U_mat * gueHBasis N p * U_star = ∑ q : Fin N × Fin N, O p q • gueHBasis N q := by
    have hHconj : (U_mat * gueHBasis N p * U_star).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        show U_starᴴ = U_mat by simp [U_star, Matrix.star_eq_conjTranspose],
        (isHermitian_gueHBasis N p).eq, Matrix.mul_assoc,
        show U_matᴴ = U_star from rfl]
    conv_lhs => rw [herm_eq_sum_hermBasis hHconj]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; ext i j; simp [O, Complex.real_smul]
  have hO_orth : O * Oᵀ = 1 := by
    ext p q; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have htr : Matrix.trace ((U_mat * gueHBasis N p * U_star) *
        (U_mat * gueHBasis N q * U_star)) = if p = q then 1 else 0 := by
      have h1 : (U_mat * gueHBasis N p * U_star) * (U_mat * gueHBasis N q * U_star) =
          U_mat * (gueHBasis N p * gueHBasis N q) * U_star := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U_star U_mat, hU'U, Matrix.one_mul]
      rw [h1, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, trace_hermBasis_mul]
    have htr2 : Matrix.trace ((U_mat * gueHBasis N p * U_star) *
        (U_mat * gueHBasis N q * U_star)) = ∑ r : Fin N × Fin N, ((O p r * O q r : ℝ) : ℂ) := by
      conv_lhs => rw [hconj p, hconj q]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, trace_hermBasis_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs.symm]) (by simp)]
      simp [Complex.real_smul, mul_comm]
    have hre := congr_arg Complex.re (htr2.symm.trans htr)
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    simpa only [apply_ite Complex.re, Complex.one_re, Complex.zero_re] using hre
  have hO_orth' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO_orth
  have hstep (p : Fin N × Fin N) :
      iteratedDeriv 2 (fun ε : ℝ ↦ f (U_star * H * U_mat + (ε : ℂ) • gueHBasis N p)) 0 =
        ((fderiv ℝ (fderiv ℝ f) H) (U_mat * gueHBasis N p * U_star))
          (U_mat * gueHBasis N p * U_star) := by
    have hfn : (fun ε : ℝ ↦ f (U_star * H * U_mat + (ε : ℂ) • gueHBasis N p)) =
        fun ε : ℝ ↦ f (H + (ε : ℂ) • (U_mat * gueHBasis N p * U_star)) := by
      ext ε; rw [← hinv]; congr 1
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U_mat U_star, hUU, Matrix.one_mul, Matrix.mul_one]
    rw [hfn, hline2]
  change ∑ p : Fin N × Fin N,
      iteratedDeriv 2 (fun ε : ℝ ↦ f (U_star * H * U_mat + (ε : ℂ) • gueHBasis N p)) 0 = _
  simp_rw [hstep, hline2, hconj, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, smul_eq_mul]
  calc ∑ p : Fin N × Fin N, ∑ r : Fin N × Fin N, ∑ q : Fin N × Fin N,
          O p r * (O p q * ((fderiv ℝ (fderiv ℝ f) H) (gueHBasis N q)) (gueHBasis N r))
      = ∑ r : Fin N × Fin N, ∑ q : Fin N × Fin N, (∑ p : Fin N × Fin N, O p r * O p q) *
          ((fderiv ℝ (fderiv ℝ f) H) (gueHBasis N q)) (gueHBasis N r) := by
        simp_rw [← mul_assoc]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_mul]
    _ = ∑ r : Fin N × Fin N, ((fderiv ℝ (fderiv ℝ f) H) (gueHBasis N r)) (gueHBasis N r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdot (q : Fin N × Fin N) : ∑ p : Fin N × Fin N, O p r * O p q =
            if r = q then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
            congr_fun (congr_fun hO_orth' r) q
        simp_rw [hdot, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single r (fun q _ hq ↦ by simp [Ne.symm hq]) (by simp)]; simp

/-! ### Complexified Heat Moments `F_k(t, z)` and Their PDE -/

/-- Compactly supported real functions vanish outside a symmetric bounded interval `[-K, K]`. -/
theorem exists_bound_of_hasCompactSupport {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, K < |x| → φ x = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hsupp.isCompact.isBounded
  refine ⟨max R 0, le_max_right _ _, fun x hx ↦ ?_⟩
  by_contra hne
  have hle : |x| ≤ R := by
    simpa [Real.dist_eq] using hR (subset_tsupport φ (Function.mem_support.mpr hne))
  linarith [le_max_left R 0]

private def heatKernelC (N : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  (((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℝ) : ℂ) *
    Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * w ^ 2)

private lemma integral_eq_intervalIntegral_of_abs_gt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {K : ℝ} (hK : 0 ≤ K) {f : ℝ → G} (hf : ∀ x : ℝ, K < |x| → f x = 0) :
    ∫ x : ℝ, f x = ∫ x : ℝ in (-K)..K, f x := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ -K)] with x hxne
  by_cases hx : x ∈ Set.Ioc (-K) K
  · simp [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_cases hlt : K < |x|
    · exact hf x hlt
    · push Not at hlt; have hmem := abs_le.mp hlt
      exact absurd ⟨lt_of_le_of_ne hmem.1 (Ne.symm hxne), hmem.2⟩ hx

/-- Holomorphic `k`-th heat-flow moment `∫ x^k φ(x) p_{t/N}(x - z) dx`. -/
def heatMoment (φ : ℝ → ℝ) (N k : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x ^ k * φ x : ℝ) : ℂ) * heatKernelC N t ((x : ℂ) - z)

/-- Definitional expansion of `ProbabilityTheory.heatMoment`. -/
theorem heatMoment_def (φ : ℝ → ℝ) (N k : ℕ) (t : ℝ) (z : ℂ) :
    heatMoment φ N k t z =
      ∫ x : ℝ, ((x ^ k * φ x : ℝ) : ℂ) *
        ((((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((x : ℂ) - z) ^ 2)) := (rfl)

private lemma heatMoment_eq_intervalIntegral {φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hsupp : ∀ x : ℝ, K < |x| → φ x = 0) (N k : ℕ) (t : ℝ) (z : ℂ) :
    heatMoment φ N k t z =
      ∫ x : ℝ in (-K)..K, ((x ^ k * φ x : ℝ) : ℂ) * heatKernelC N t ((x : ℂ) - z) :=
  integral_eq_intervalIntegral_of_abs_gt hK fun x hlt ↦ by simp [hsupp x hlt]

/-- Real evaluation of `heatMoment` in terms of `gaussianHeatKernel`. -/
theorem heatMoment_ofReal (φ : ℝ → ℝ) (N k : ℕ) (t u : ℝ) :
    heatMoment φ N k t (u : ℂ) =
      ((∫ x : ℝ, x ^ k * φ x * gaussianHeatKernel t N (x - u) : ℝ) : ℂ) := by
  rw [heatMoment, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [heatKernelC, gaussianHeatKernel_def]
  have harg : -((N : ℂ) / (2 * (t : ℂ))) * ((x : ℂ) - (u : ℂ)) ^ 2 =
      ((-(N : ℝ) * (x - u) ^ 2 / (2 * t) : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_exp]; push_cast; ring

private lemma differentiable_heatMoment {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} {t : ℝ} (k : ℕ) :
    Differentiable ℂ (heatMoment φ N k t) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_of_hasCompactSupport hsupp
  intro z₀
  have hrew : heatMoment φ N k t = fun z : ℂ ↦ ∫ x : ℝ in (-K)..K,
      ((x ^ k * φ x : ℝ) : ℂ) * heatKernelC N t ((x : ℂ) - z) := by
    ext z; exact heatMoment_eq_intervalIntegral hK0 hK N k t z
  rw [hrew]
  let c : ℂ := -((N : ℂ) / (2 * (t : ℂ)))
  let G : ℂ → ℝ → ℂ := fun z x ↦ ((x ^ k * φ x : ℝ) : ℂ) * heatKernelC N t ((x : ℂ) - z)
  let G' : ℂ → ℝ → ℂ := fun z x ↦
    ((x ^ k * φ x : ℝ) : ℂ) * (heatKernelC N t ((x : ℂ) - z) * (-2 * c * ((x : ℂ) - z)))
  have hcontG : Continuous (fun p : ℂ × ℝ ↦ G p.1 p.2) := by
    have h1 : Continuous fun p : ℂ × ℝ ↦ ((p.2 ^ k * φ p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_snd.pow k).mul (hφ.comp continuous_snd))
    exact h1.mul (continuous_const.mul ((continuous_const.mul
      (((Complex.continuous_ofReal.comp continuous_snd).sub continuous_fst).pow 2)).cexp))
  have hcont' : Continuous (fun p : ℂ × ℝ ↦ G' p.1 p.2) := by
    have h2 : Continuous fun p : ℂ × ℝ ↦ -2 * c * ((p.2 : ℂ) - p.1) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_fst)
    exact (hcontG.mul h2).congr fun p ↦ by simp [G, G', mul_assoc]
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod
    (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn hcont'.continuousOn
  have hhd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z₀ 1) (F := G) (F' := G') (bound := fun _ ↦ M) (μ := volume)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦
      (hcontG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcontG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-K) K)
    ((hcont'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun x hx z hz ↦ hM (z, x) ⟨Metric.ball_subset_closedBall hz,
      Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by linarith)] at hx)⟩)
    intervalIntegrable_const
    (ae_of_all _ fun x _ z _ ↦ by
      have hsub : HasDerivAt (fun w : ℂ ↦ (x : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (x : ℂ)
      have hsq : HasDerivAt (fun w : ℂ ↦ c * ((x : ℂ) - w) ^ 2) (-2 * c * ((x : ℂ) - z)) z :=
        ((hsub.pow 2).const_mul c).congr_deriv (by ring)
      exact ((hsq.cexp.const_mul _).const_mul _).congr_deriv (by
        dsimp only [G', c]; rw [heatKernelC]; ring))
  exact hhd.2.differentiableAt

/-- Each real heat-flow moment satisfies the 1D heat equation `2 N ∂_t m_k = ∂_x^2 m_k`. -/
theorem heatMoment_pde {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N) (k : ℕ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    2 * (N : ℝ) * deriv (fun s : ℝ ↦ (heatMoment φ N k s (u : ℂ)).re) t =
      iteratedDeriv 2 (fun x : ℝ ↦ (heatMoment φ N k t (x : ℂ)).re) u := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_of_hasCompactSupport hsupp
  have hreal (s v : ℝ) : (heatMoment φ N k s (v : ℂ)).re =
      ∫ x : ℝ in (-K)..K, x ^ k * φ x * gaussianHeatKernel s N (x - v) := by
    rw [heatMoment_ofReal, Complex.ofReal_re]
    exact integral_eq_intervalIntegral_of_abs_gt hK0 fun x hlt ↦ by simp [hK x hlt]
  have hgk_t_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ gaussianHeatKernel q.1 N (q.2 - u))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hpos : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), 0 < 2 * Real.pi * q.1 / N :=
      fun q hq ↦ div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hq.1) (Nat.cast_pos.mpr hN)
    have hne : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), 2 * q.1 ≠ 0 :=
      fun q hq ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp hq.1).ne'
    simp_rw [gaussianHeatKernel_def]
    exact (((((contDiffOn_const.mul contDiffOn_fst).div_const (N : ℝ)).sqrt fun q hq ↦
      (hpos q hq).ne').inv fun q hq ↦ Real.sqrt_ne_zero'.mpr (hpos q hq)).mul
      (((contDiffOn_const.mul ((contDiffOn_snd.sub contDiffOn_const).pow 2)).div
        (contDiffOn_const.mul contDiffOn_fst) hne).exp))
  have hdt : HasDerivAt (fun s : ℝ ↦ (heatMoment φ N k s (u : ℂ)).re)
      (∫ x : ℝ in (-K)..K, x ^ k * φ x *
        ((-(2 * t)⁻¹ + (N : ℝ) * (x - u) ^ 2 / (2 * t ^ 2)) *
          gaussianHeatKernel t N (x - u))) t := by
    simp_rw [hreal]
    have hF : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        q.2 ^ k * φ q.2 * gaussianHeatKernel q.1 N (q.2 - u)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (((contDiff_snd.pow k).mul ((hφ.of_le (by simp)).comp contDiff_snd)).contDiffOn).mul hgk_t_cd
    refine (hasDerivAt_intervalIntegral_of_contDiffOn (by linarith) (isOpen_Ioi.prod isOpen_univ)
      hF (x₀ := t) fun _ _ ↦ ⟨ht, Set.mem_univ _⟩).congr_deriv ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsq : 0 < 2 * Real.pi * t / N := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi * s / N))⁻¹)
        (-(2 * t)⁻¹ * (Real.sqrt (2 * Real.pi * t / N))⁻¹) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s / N) (2 * Real.pi / N) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const (N : ℝ)
      refine ((ha.sqrt hsq.ne').inv (Real.sqrt_ne_zero'.mpr hsq)).congr_deriv ?_
      have hne := Real.sqrt_ne_zero'.mpr hsq
      have hsr : Real.sqrt (2 * Real.pi * t / N) ^ 2 = 2 * Real.pi * t / N := Real.sq_sqrt hsq.le
      field_simp [ht.ne', hN0, hne]; rw [hsr]; field_simp [ht.ne', hN0]
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(N : ℝ) * (x - u) ^ 2 / (2 * s)))
        (((N : ℝ) * (x - u) ^ 2 / (2 * t ^ 2)) *
          Real.exp (-(N : ℝ) * (x - u) ^ 2 / (2 * t))) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ -(N : ℝ) * (x - u) ^ 2 / (2 * s))
          ((N : ℝ) * (x - u) ^ 2 / (2 * t ^ 2)) t :=
        ((hasDerivAt_const t (-(N : ℝ) * (x - u) ^ 2)).div
          ((hasDerivAt_id t).const_mul (2 : ℝ)) (mul_ne_zero two_ne_zero ht.ne')).congr_deriv
          (by simp only [id_eq]; field_simp [ht.ne']; ring)
      exact hexp.exp.congr_deriv (by ring)
    have hp : HasDerivAt (fun s : ℝ ↦ gaussianHeatKernel s N (x - u))
        ((-(2 * t)⁻¹ + (N : ℝ) * (x - u) ^ 2 / (2 * t ^ 2)) *
          gaussianHeatKernel t N (x - u)) t := by
      simp_rw [gaussianHeatKernel_def]; exact (h1.mul h2).congr_deriv (by ring)
    exact (hp.const_mul (x ^ k * φ x)).deriv
  have hp_u1 (v x : ℝ) : HasDerivAt (fun y : ℝ ↦ gaussianHeatKernel t N (x - y))
      (((N : ℝ) * (x - v) / t) * gaussianHeatKernel t N (x - v)) v := by
    simp_rw [gaussianHeatKernel_def]
    have h1 : HasDerivAt (fun y : ℝ ↦ x - y) (-1) v := (hasDerivAt_id v).const_sub x
    have hsub : HasDerivAt (fun y : ℝ ↦ -(N : ℝ) * (x - y) ^ 2 / (2 * t))
        ((N : ℝ) * (x - v) / t) v :=
      (((h1.pow 2).const_mul (-(N : ℝ))).div_const (2 * t)).congr_deriv (by ring)
    exact ((hsub.exp).const_mul _).congr_deriv (by ring)
  have hp_u2 (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ ((N : ℝ) * (x - y) / t) * gaussianHeatKernel t N (x - y))
        (((-(N : ℝ) / t) + ((N : ℝ) * (x - u) / t) ^ 2) * gaussianHeatKernel t N (x - u)) u := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (N : ℝ) * (x - y) / t) (-(N : ℝ) / t) u :=
      ((((hasDerivAt_id u).const_sub x).const_mul (N : ℝ)).div_const t).congr_deriv (by ring)
    exact (hlin.mul (hp_u1 u x)).congr_deriv (by ring)
  have hgk_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ gaussianHeatKernel t N (q.2 - q.1)) := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) :=
      (contDiff_snd.sub contDiff_fst).pow 2
    have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ -(N : ℝ) * (q.2 - q.1) ^ 2 / (2 * t)) :=
      (contDiff_const.mul h1).div_const (2 * t)
    simpa only [gaussianHeatKernel_def] using contDiff_const.mul h2.exp
  have hdu1 (v : ℝ) : HasDerivAt (fun y : ℝ ↦ (heatMoment φ N k t (y : ℂ)).re)
      (∫ x : ℝ in (-K)..K,
        x ^ k * φ x * (((N : ℝ) * (x - v) / t) * gaussianHeatKernel t N (x - v))) v := by
    simp_rw [hreal]
    have hF : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ ↦ q.2 ^ k * φ q.2 * gaussianHeatKernel t N (q.2 - q.1)) Set.univ :=
      (((contDiff_snd.pow k).mul ((hφ.of_le (by simp)).comp contDiff_snd)).mul hgk_cd).contDiffOn
    refine (hasDerivAt_intervalIntegral_of_contDiffOn (by linarith) isOpen_univ hF (x₀ := v)
      fun _ _ ↦ Set.mem_univ _).congr_deriv ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact ((hp_u1 v x).const_mul (x ^ k * φ x)).deriv
  have hdu2 : HasDerivAt (fun y : ℝ ↦ deriv (fun w : ℝ ↦ (heatMoment φ N k t (w : ℂ)).re) y)
      (∫ x : ℝ in (-K)..K, x ^ k * φ x *
        (((-(N : ℝ) / t) + ((N : ℝ) * (x - u) / t) ^ 2) * gaussianHeatKernel t N (x - u))) u := by
    rw [show (fun y : ℝ ↦ deriv (fun w : ℝ ↦ (heatMoment φ N k t (w : ℂ)).re) y) =
      fun y : ℝ ↦ ∫ x : ℝ in (-K)..K,
        x ^ k * φ x * (((N : ℝ) * (x - y) / t) * gaussianHeatKernel t N (x - y))
      from funext fun y ↦ (hdu1 y).deriv]
    have hF : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        q.2 ^ k * φ q.2 * (((N : ℝ) * (q.2 - q.1) / t) * gaussianHeatKernel t N (q.2 - q.1)))
        Set.univ :=
      (((contDiff_snd.pow k).mul ((hφ.of_le (by simp)).comp contDiff_snd)).mul
        (((contDiff_const.mul (contDiff_snd.sub contDiff_fst)).div_const t).mul hgk_cd)).contDiffOn
    refine (hasDerivAt_intervalIntegral_of_contDiffOn (by linarith) isOpen_univ hF (x₀ := u)
      fun _ _ ↦ Set.mem_univ _).congr_deriv ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact ((hp_u2 x).const_mul (x ^ k * φ x)).deriv
  rw [hdt.deriv, iteratedDeriv_succ, iteratedDeriv_one, hdu2.deriv,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_; field_simp [ht.ne']

/-! ### Contour Determinant, Hermite--Genocchi Bridge, and Smoothness -/

/-- Joint `C²` regularity of `heatMoment` on `(0, ∞) × ℂ`. -/
theorem contDiffOn_heatMoment {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℂ ↦ heatMoment φ N k p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℂ)) := by
  obtain ⟨K, hKpos, hK⟩ := exists_bound_of_hasCompactSupport hsupp
  let U : Set (ℝ × ℂ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let F : (ℝ × ℂ) × ℝ → ℂ := fun q ↦
    ((q.2 ^ k * φ q.2 : ℝ) : ℂ) * heatKernelC N q.1.1 ((q.2 : ℂ) - q.1.2)
  have hF : ContDiffOn ℝ 2 F (U ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦ ((q.2 ^ k * φ q.2 : ℝ) : ℂ))
        (U ×ˢ Set.univ) :=
      (Complex.ofRealCLM.contDiff.comp
        ((contDiff_snd.pow k).mul ((hφ.of_le (by simp)).comp contDiff_snd))).contDiffOn
    have hpos : ∀ q ∈ U ×ˢ (Set.univ : Set ℝ), (0 : ℝ) < 2 * Real.pi * q.1.1 / N := fun q hq ↦ by
      have : 0 < q.1.1 := hq.1.1
      have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      positivity
    have hne : ∀ q ∈ U ×ˢ (Set.univ : Set ℝ), (q.1.1 : ℂ) ≠ 0 := fun q hq ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt hq.1.1)
    have h2 : ContDiffOn ℝ 2
        (fun q : (ℝ × ℂ) × ℝ ↦ (((Real.sqrt (2 * Real.pi * q.1.1 / N))⁻¹ : ℝ) : ℂ))
        (U ×ˢ Set.univ) := by
      have harg : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦ 2 * Real.pi * q.1.1 / N)
          (U ×ˢ Set.univ) :=
        ((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).div_const (N : ℝ)).contDiffOn
      have hsq : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦ Real.sqrt (2 * Real.pi * q.1.1 / N))
          (U ×ˢ Set.univ) :=
        fun q hq ↦ (ContDiffAt.sqrt (harg.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq))
          (hpos q hq).ne').contDiffWithinAt
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hsq.inv fun q hq ↦ (Real.sqrt_pos.mpr (hpos q hq)).ne')
    have h3 : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦
        Complex.exp (-((N : ℂ) / (2 * (q.1.1 : ℂ))) * ((q.2 : ℂ) - q.1.2) ^ 2))
        (U ×ˢ Set.univ) := by
      have ht : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦ (q.1.1 : ℂ)) (U ×ˢ Set.univ) :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
      have hdiv : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦ -((N : ℂ) / (2 * (q.1.1 : ℂ))))
          (U ×ˢ Set.univ) := by
        have hrew : (fun q : (ℝ × ℂ) × ℝ ↦ -((N : ℂ) / (2 * (q.1.1 : ℂ)))) =
            fun q ↦ (-(N : ℂ) / 2) * (q.1.1 : ℂ)⁻¹ := by ext q; ring
        rw [hrew]
        exact contDiffOn_const.mul (ht.inv hne)
      have hdiff : ContDiffOn ℝ 2 (fun q : (ℝ × ℂ) × ℝ ↦ ((q.2 : ℂ) - q.1.2) ^ 2)
          (U ×ˢ Set.univ) :=
        (((Complex.ofRealCLM.contDiff.comp contDiff_snd).sub
          (contDiff_snd.comp contDiff_fst)).pow 2).contDiffOn
      exact (Complex.contDiff_exp.restrict_scalars (𝕜' := ℂ) ℝ).comp_contDiffOn (hdiv.mul hdiff)
    exact h1.mul (h2.mul h3)
  have heq : Set.EqOn (fun p : ℝ × ℂ ↦ heatMoment φ N k p.1 p.2)
      (fun p : ℝ × ℂ ↦ ∫ x : ℝ in (-K)..K, F (p, x)) U := fun p _ ↦
    heatMoment_eq_intervalIntegral hKpos hK N k p.1 p.2
  exact (contDiffOn_intervalIntegral_of_contDiffOn (by linarith) (hU.prod isOpen_univ) hF
    (fun p hp s _ ↦ ⟨hp, Set.mem_univ s⟩)).congr heq

private lemma frobenius_norm_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖X‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  simp_rw [Real.rpow_two]

/-- Unitary conjugation preserves the Frobenius norm. -/
@[simp] theorem frobenius_norm_unitary_conj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖(U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ)‖ = ‖X‖ := by
  have htr (Y : Matrix (Fin N) (Fin N) ℂ) :
      ‖Y‖ ^ 2 = (Matrix.trace (Y * Yᴴ)).re := by
    rw [frobenius_norm_sq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.mul_conj']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq : ‖(U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ)‖ ^ 2 =
      ‖X‖ ^ 2 := by
    rw [htr, htr]
    have hU'U : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp U.property)
    have hprod : ((U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ)) *
        ((U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ))ᴴ =
        (U : Matrix (Fin N) (Fin N) ℂ) * (X * Xᴴ) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      calc ((U : Matrix (Fin N) (Fin N) ℂ) * X * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
            ((U : Matrix (Fin N) (Fin N) ℂ) * (Xᴴ * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))
          = (U : Matrix (Fin N) (Fin N) ℂ) * X *
              ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)) *
              Xᴴ * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by noncomm_ring
        _ = (U : Matrix (Fin N) (Fin N) ℂ) * (X * Xᴴ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
            rw [← Matrix.star_eq_conjTranspose, hU'U]; noncomm_ring
    rw [hprod, Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (X * Xᴴ),
      hU'U, one_mul]
  nlinarith [norm_nonneg ((U : Matrix (Fin N) (Fin N) ℂ) * X *
    star (U : Matrix (Fin N) (Fin N) ℂ)), norm_nonneg X]

private lemma det_sub_ne_zero_of_frobenius_norm_lt {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    {z : ℂ} (h : ‖X‖ < ‖z‖) : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - X).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hXv : X.mulVec v = z • v := by
    have : (z • (1 : Matrix (Fin N) (Fin N) ℂ)).mulVec v - X.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hmul
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using (sub_eq_zero.mp this).symm
  have hvnorm : 0 < ∑ j : Fin N, ‖v j‖ ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := Function.ne_iff.mp hv0
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀,
      sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
  have hle : ‖z‖ ^ 2 * ∑ j : Fin N, ‖v j‖ ^ 2 ≤ ‖X‖ ^ 2 * ∑ j : Fin N, ‖v j‖ ^ 2 := by
    calc ‖z‖ ^ 2 * ∑ j : Fin N, ‖v j‖ ^ 2
        = ∑ i : Fin N, ‖(z • v) i‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      _ = ∑ i : Fin N, ‖(X.mulVec v) i‖ ^ 2 := by rw [hXv]
      _ ≤ ∑ i : Fin N, (∑ j : Fin N, ‖X i j‖ ^ 2) * ∑ j : Fin N, ‖v j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖(X.mulVec v) i‖ ≤ ∑ j : Fin N, ‖X i j‖ * ‖v j‖ := by
            rw [Matrix.mulVec, dotProduct]
            exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
          have h2 : (∑ j : Fin N, ‖X i j‖ * ‖v j‖) ^ 2 ≤
              (∑ j : Fin N, ‖X i j‖ ^ 2) * ∑ j : Fin N, ‖v j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖X i j‖) (fun j ↦ ‖v j‖)
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      _ = ‖X‖ ^ 2 * ∑ j : Fin N, ‖v j‖ ^ 2 := by rw [← Finset.sum_mul, frobenius_norm_sq]
  have hsq : ‖z‖ ^ 2 ≤ ‖X‖ ^ 2 := le_of_mul_le_mul_right hle hvnorm
  nlinarith [norm_nonneg X, norm_nonneg z]

/-- Exact identity relating the Hermite--Genocchi determinant matrix to the quotient of the
evaluation determinant by the Vandermonde determinant at injective nodes. -/
theorem det_hermiteGenocchi_eq_det_div_vandermonde {N : ℕ}
    (f : Fin N → ℝ → ℝ) (hf : ∀ k : Fin N, ContDiff ℝ (⊤ : ℕ∞) (f k))
    {a : Fin N → ℝ} (ha : Function.Injective a) :
    (Matrix.of fun k m : Fin N ↦
      Lagrange.hermiteGenocchi m (f k)
        (fun i : Fin (m + 1) ↦ a (Fin.castLE (by omega) i))).det =
    (Matrix.of fun k j : Fin N ↦ f k (a j)).det / (Matrix.vandermonde a).det := by
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j m ↦
    if h : (j : ℕ) ≤ (m : ℕ) then
      (∏ l ∈ (Finset.univ : Finset (Fin (m + 1))).erase ⟨j, by omega⟩,
        (a j - a (Fin.castLE (by omega) l)))⁻¹
    else 0
  have hFU : (Matrix.of fun k j : Fin N ↦ f k (a j)) * U =
      Matrix.of fun k m : Fin N ↦
        Lagrange.hermiteGenocchi m (f k)
          (fun i : Fin (m + 1) ↦ a (Fin.castLE (by omega) i)) := by
    ext k m
    simp only [Matrix.mul_apply, Matrix.of_apply, U]
    have hinj : Function.Injective (fun i : Fin (m + 1) ↦ a (Fin.castLE (by omega) i)) :=
      fun i₁ i₂ h ↦ Fin.ext (by simpa using congr_arg Fin.val (ha h))
    rw [← Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff
      ((hf k).of_le (by simp)) hinj,
      ← Lagrange.dividedDiffVec_eq_dividedDiff, Lagrange.dividedDiffVec_apply]
    simp only [smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin N ↦ (j : ℕ) ≤ (m : ℕ))]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) ≤ (m : ℕ)),
        f k (a j) * U j m = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp only [U, Matrix.of_apply]
        rw [dite_eq_right (fun h ↦ False.elim ((Finset.mem_filter.mp hj).2 h)), mul_zero]
    change (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) ≤ (m : ℕ)), f k (a j) * U j m) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) ≤ (m : ℕ)), f k (a j) * U j m) = _
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (j : Fin N)
        (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) ≤ (m : ℕ))) ↦
      (⟨(j : ℕ), Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (m + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun i _ ↦ ⟨Fin.castLE (by omega) i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp; omega⟩, Fin.ext rfl⟩)
      (fun j hj ↦ by
        have hjm : (j : ℕ) ≤ (m : ℕ) := (Finset.mem_filter.mp hj).2
        simp only [U, Matrix.of_apply, hjm, ↓reduceDIte, Finset.prod_inv_distrib]
        rw [mul_comm]
        congr 1)
  have hUtri : U.BlockTriangular id := fun j m hmj ↦ by
    have hnot : ¬(j : ℕ) ≤ (m : ℕ) := Nat.not_le.mpr (Fin.lt_def.mp hmj)
    dsimp only [U, Matrix.of_apply]
    exact dite_eq_right (fun h ↦ False.elim (hnot h))
  have hUdet : U.det = ((Matrix.vandermonde a).det)⁻¹ := by
    have hswap : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (a j - a i) =
        ∏ m : Fin N, ∏ l ∈ Finset.Iio m, (a m - a l) := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr
          (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)⟩)
        (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp_all)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr
          (Finset.mem_Iio.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [Matrix.det_of_isUpperTriangular hUtri, Matrix.det_vandermonde, hswap,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp only [U, Matrix.of_apply, le_refl, ↓reduceDIte]
    congr 1
    refine Finset.prod_bij (fun l _ ↦ Fin.castLE (by omega) l)
      (fun l hl ↦ by
        rw [Finset.mem_Iio]
        have hne : l ≠ ⟨m, Nat.lt_succ_self _⟩ := (Finset.mem_erase.mp hl).1
        have hlt : (l : ℕ) < (m : ℕ) + 1 := l.isLt
        exact Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
          (fun h ↦ hne (Fin.ext h))))
      (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun l hl ↦ ⟨⟨(l : ℕ), by have := Fin.lt_def.mp (Finset.mem_Iio.mp hl); omega⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have hv := congr_arg Fin.val h
          have hlt := Fin.lt_def.mp (Finset.mem_Iio.mp hl)
          dsimp only at hv; omega,
          Finset.mem_univ _⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hFU, Matrix.det_mul, hUdet, div_eq_mul_inv]

/-- Hermite--Genocchi divided-difference determinant extending the Vandermonde quotient smoothly
across coincident eigenvalues. -/
def hgDet (φ : ℝ → ℝ) (N : ℕ) (t : ℝ) (a : Fin N → ℝ) : ℝ :=
  (Matrix.of fun k m : Fin N ↦
    Lagrange.hermiteGenocchi m (fun x : ℝ ↦ (heatMoment φ N k t (x : ℂ)).re)
      (fun i : Fin (m + 1) ↦ a (Fin.castLE (by omega) i))).det

/-- Definitional expansion of `ProbabilityTheory.hgDet`. -/
theorem hgDet_def (φ : ℝ → ℝ) (N : ℕ) (t : ℝ) (a : Fin N → ℝ) :
    hgDet φ N t a =
      (Matrix.of fun k m : Fin N ↦
        Lagrange.hermiteGenocchi (m : ℕ) (fun x : ℝ ↦ (heatMoment φ N k t (x : ℂ)).re)
          (fun i : Fin ((m : ℕ) + 1) ↦ a ⟨i.val, Nat.lt_of_lt_of_le i.isLt m.isLt⟩)).det := (rfl)

/-- Smoothness of the real heat-flow moment `x ↦ (heatMoment φ N k t x).re`. -/
theorem contDiff_heatMoment_re {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (N k : ℕ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (heatMoment φ N k t (x : ℂ)).re) := by
  have hhol : ContDiff ℂ (⊤ : ℕ∞) (heatMoment φ N k t) :=
    (differentiable_heatMoment hφ hsupp k).contDiff
  exact Complex.reCLM.contDiff.comp ((hhol.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

/-- On pairwise distinct coordinates, `hgDet` equals the moment determinant divided by the
Vandermonde determinant. -/
theorem hgDet_eq_det_div_vandermonde {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) {N : ℕ} (t : ℝ) {a : Fin N → ℝ} (ha : Function.Injective a) :
    hgDet φ N t a =
      (Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (a j : ℂ)).re).det /
        (Matrix.vandermonde a).det :=
  det_hermiteGenocchi_eq_det_div_vandermonde _ (fun k ↦ contDiff_heatMoment_re hφ hsupp N k t) ha

/-- Global continuity of `hgDet φ N t` on `ℝ^N`. -/
theorem continuous_hgDet {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (N : ℕ) (t : ℝ) :
    Continuous (hgDet φ N t) := by
  have hcd : ContDiff ℝ 0 (hgDet φ N t) := by
    unfold hgDet
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ ?_)
    have hhg := Lagrange.contDiff_hermiteGenocchi (m := (k : ℕ)) (k := (0 : ℕ∞))
      (f := fun x : ℝ ↦ (heatMoment φ N (σ k) t (x : ℂ)).re)
      ((contDiff_heatMoment_re hφ hsupp N (σ k) t).of_le (by simp))
    exact hhg.comp (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) _)
  exact hcd.continuous

/-- Permutation invariance of `hgDet φ N t`. -/
@[simp] theorem hgDet_comp_perm {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {N : ℕ} (t : ℝ) (σ : Equiv.Perm (Fin N)) (a : Fin N → ℝ) :
    hgDet φ N t (a ∘ σ) = hgDet φ N t a := by
  have heq_inj : ∀ x : Fin N → ℝ, Function.Injective x → hgDet φ N t (x ∘ σ) = hgDet φ N t x := by
    intro x hx
    rw [hgDet_eq_det_div_vandermonde hφ hsupp t (hx.comp σ.injective),
      hgDet_eq_det_div_vandermonde hφ hsupp t hx]
    have h1 : (Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t ((x ∘ σ) j : ℂ)).re) =
        (Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (x j : ℂ)).re).submatrix id σ := rfl
    have h2 : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [h1, h2, Matrix.det_permute', Matrix.det_permute]
    have hsign : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact mul_div_mul_left _ _ hsign
  exact Lagrange.eqOn_of_continuousOn_of_eq_on_injective isOpen_univ
    ((continuous_hgDet hφ hsupp N t).comp
      (continuous_pi fun i ↦ continuous_apply (σ i))).continuousOn
    (continuous_hgDet hφ hsupp N t).continuousOn
    (fun x _ hx ↦ heq_inj x hx) (fun _ ↦ Set.mem_univ _)

/-- Cauchy contour-integral determinant on `{X | ‖X‖ < L}` extending `hgDet` smoothly to all
Hermitian matrices. -/
def contourDet (L : ℝ) (φ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((-1 : ℝ) ^ (N * (N - 1) / 2)) *
    ((Matrix.of fun k m : Fin N ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        rectContourIntegral (-L) L L fun z ↦
          z ^ (m : ℕ) * heatMoment φ N k t z /
            (z • (1 : Matrix (Fin N) (Fin N) ℂ) - X).det).det).re

/-- Definitional expansion of `ProbabilityTheory.contourDet`. -/
theorem contourDet_def (L : ℝ) (φ : ℝ → ℝ) (N : ℕ) (t : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    contourDet L φ N t X =
      ((-1 : ℝ) ^ (N * (N - 1) / 2)) *
        ((Matrix.of fun k m : Fin N ↦
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            rectContourIntegral (-L) L L fun z ↦
              z ^ (m : ℕ) * heatMoment φ N k t z /
                (z • (1 : Matrix (Fin N) (Fin N) ℂ) - X).det).det).re := (rfl)

private def matrixEntryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun X ↦ by
      change ‖X i j‖ ≤ 1 * ‖X‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm X i j)

/-- Joint `C²` regularity of `contourDet` on `(0, ∞) × {X | ‖X‖ < L}`. -/
theorem contDiffOn_contourDet {L : ℝ} (hL : 0 < L) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N) :
    ContDiffOn ℝ 2 (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ contourDet L φ N p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L}) := by
  let U : Set (ℝ × Matrix (Fin N) (Fin N) ℂ) :=
    Set.Ioi (0 : ℝ) ×ˢ {X : Matrix (Fin N) (Fin N) ℂ | ‖X‖ < L}
  have hU : IsOpen U := isOpen_Ioi.prod (isOpen_lt continuous_norm continuous_const)
  have hedge (k m : Fin N) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 2 γ)
      (hγn : ∀ s : ℝ, L ≤ ‖γ s‖) :
      ContDiffOn ℝ 2 (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
        ∫ s : ℝ in (-L)..L, (γ s) ^ (m : ℕ) * heatMoment φ N k p.1 (γ s) /
          (γ s • (1 : Matrix (Fin N) (Fin N) ℂ) - p.2).det) U := by
    have hF : ContDiffOn ℝ 2 (fun q : (ℝ × Matrix (Fin N) (Fin N) ℂ) × ℝ ↦
        (γ q.2) ^ (m : ℕ) * heatMoment φ N k q.1.1 (γ q.2) /
          (γ q.2 • (1 : Matrix (Fin N) (Fin N) ℂ) - q.1.2).det) (U ×ˢ Set.univ) := by
      have hnum1 : ContDiffOn ℝ 2 (fun q : (ℝ × Matrix (Fin N) (Fin N) ℂ) × ℝ ↦ (γ q.2) ^ (m : ℕ))
          (U ×ˢ Set.univ) := ((hγ.comp contDiff_snd).pow (m : ℕ)).contDiffOn
      have hnum2 : ContDiffOn ℝ 2
          (fun q : (ℝ × Matrix (Fin N) (Fin N) ℂ) × ℝ ↦ heatMoment φ N k q.1.1 (γ q.2))
          (U ×ˢ Set.univ) :=
        (contDiffOn_heatMoment hφ hsupp hN k).comp
          (((contDiff_fst.comp contDiff_fst).prodMk (hγ.comp contDiff_snd)).contDiffOn)
          (fun q hq ↦ ⟨hq.1.1, Set.mem_univ _⟩)
      have hdet : ContDiffOn ℝ 2
          (fun q : (ℝ × Matrix (Fin N) (Fin N) ℂ) × ℝ ↦
            (γ q.2 • (1 : Matrix (Fin N) (Fin N) ℂ) - q.1.2).det)
          (U ×ˢ Set.univ) := by
        have hcd : ContDiff ℝ 2 (fun q : (ℝ × Matrix (Fin N) (Fin N) ℂ) × ℝ ↦
            (γ q.2 • (1 : Matrix (Fin N) (Fin N) ℂ) - q.1.2).det) := by
          simp_rw [Matrix.det_apply']
          refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
          have hM : ContDiff ℝ 2 (fun q : (ℝ × Matrix (Fin N) (Fin N) ℂ) × ℝ ↦
              γ q.2 * (1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i - q.1.2 (σ i) i) :=
            ((hγ.comp contDiff_snd).mul contDiff_const).sub
              ((matrixEntryCLM (σ i) i).contDiff.comp (contDiff_snd.comp contDiff_fst))
          simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hM
        exact hcd.contDiffOn
      simp_rw [div_eq_mul_inv]
      refine (hnum1.mul hnum2).mul (hdet.inv fun q hq ↦ ?_)
      exact det_sub_ne_zero_of_frobenius_norm_lt (hq.1.2.trans_le (hγn q.2))
    exact contDiffOn_intervalIntegral_of_contDiffOn (by linarith) (hU.prod isOpen_univ) hF
      (fun p hp s _ ↦ ⟨hp, Set.mem_univ s⟩)
  have hM (k m : Fin N) : ContDiffOn ℝ 2 (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        rectContourIntegral (-L) L L fun z ↦
          z ^ (m : ℕ) * heatMoment φ N k p.1 z /
            (z • (1 : Matrix (Fin N) (Fin N) ℂ) - p.2).det) U := by
    have hb := hedge k m (fun s ↦ (s : ℂ) + ((-L : ℝ) : ℂ) * Complex.I)
      ((Complex.ofRealCLM.contDiff).add contDiff_const) (fun s ↦ by
        calc L = |(-L : ℝ)| := by rw [abs_neg, abs_of_pos hL]
          _ = |((s : ℂ) + ((-L : ℝ) : ℂ) * Complex.I).im| := by simp
          _ ≤ ‖(s : ℂ) + ((-L : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _)
    have ht := hedge k m (fun s ↦ (s : ℂ) + (L : ℂ) * Complex.I)
      ((Complex.ofRealCLM.contDiff).add contDiff_const) (fun s ↦ by
        calc L = |L| := (abs_of_pos hL).symm
          _ = |((s : ℂ) + (L : ℂ) * Complex.I).im| := by simp
          _ ≤ ‖(s : ℂ) + (L : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _)
    have hr := hedge k m (fun s ↦ (L : ℂ) + (s : ℂ) * Complex.I)
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)) (fun s ↦ by
        calc L = |L| := (abs_of_pos hL).symm
          _ = |((L : ℂ) + (s : ℂ) * Complex.I).re| := by simp
          _ ≤ ‖(L : ℂ) + (s : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
    have hl := hedge k m (fun s ↦ ((-L : ℝ) : ℂ) + (s : ℂ) * Complex.I)
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)) (fun s ↦ by
        calc L = |(-L : ℝ)| := by rw [abs_neg, abs_of_pos hL]
          _ = |(((-L : ℝ) : ℂ) + (s : ℂ) * Complex.I).re| := by simp
          _ ≤ ‖((-L : ℝ) : ℂ) + (s : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _)
    simp_rw [rectContourIntegral_def]
    exact contDiffOn_const.mul (((hb.sub ht).add (contDiffOn_const.mul hr)).sub
      (contDiffOn_const.mul hl))
  unfold contourDet
  refine contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn ?_)
  have hdet_eq : (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦
      (Matrix.of fun k m : Fin N ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          rectContourIntegral (-L) L L fun z ↦
            z ^ (m : ℕ) * heatMoment φ N k p.1 z /
              (z • (1 : Matrix (Fin N) (Fin N) ℂ) - p.2).det).det) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin N,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          rectContourIntegral (-L) L L fun z ↦
            z ^ (k : ℕ) * heatMoment φ N (σ k) p.1 z /
              (z • (1 : Matrix (Fin N) (Fin N) ℂ) - p.2).det := by
    ext p; rw [Matrix.det_apply']; simp_rw [Matrix.of_apply]
  rw [hdet_eq]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun k _ ↦ hM (σ k) k)

/-- Unitary invariance of `contourDet`. -/
@[simp] theorem contourDet_unitary_conj (L : ℝ) (φ : ℝ → ℝ) (N : ℕ) (t : ℝ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    contourDet L φ N t ((U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      contourDet L φ N t X := by
  have hdet (z : ℂ) :
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ)).det =
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) - X).det := by
    have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.property
    have hrew : z • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (U : Matrix (Fin N) (Fin N) ℂ) * X * star (U : Matrix (Fin N) (Fin N) ℂ) =
        (U : Matrix (Fin N) (Fin N) ℂ) * (z • 1 - X) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hrew, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
      Matrix.det_one, one_mul]
  simp only [contourDet, hdet]

/-- Continuity of the real diagonal embedding into complex matrices. -/
theorem continuous_diagonal_ofReal (N : ℕ) :
    Continuous (fun x : Fin N → ℝ ↦ Matrix.diagonal fun j ↦ (x j : ℂ)) := by
  let L : (Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ Matrix.diagonal fun j ↦ (x j : ℂ)
        map_add' := fun x y ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
        map_smul' := fun c x ↦ by
          ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul] }
      (Real.sqrt N) fun x ↦ by
        have hsq : ‖Matrix.diagonal (fun j : Fin N ↦ (x j : ℂ))‖ ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by
          rw [frobenius_norm_sq]
          have hterm (i : Fin N) : ∑ j : Fin N,
              ‖(Matrix.diagonal (fun k ↦ (x k : ℂ))) i j‖ ^ 2 = ‖x i‖ ^ 2 := by
            rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
            simp [Complex.norm_real]
          simp_rw [hterm]
          calc ∑ i : Fin N, ‖x i‖ ^ 2
              ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
            _ = (N : ℝ) * ‖x‖ ^ 2 := by simp
        have hsqrt : Real.sqrt ((N : ℝ) * ‖x‖ ^ 2) = Real.sqrt N * ‖x‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg _)]
        rw [← hsqrt, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
  exact L.continuous

/-- On every real diagonal matrix `Matrix.diagonal (a · : ℂ)` with Frobenius norm `< L`,
`contourDet` agrees with `hgDet`. -/
theorem contourDet_diagonal_eq_hgDet {L : ℝ} (hL : 0 < L) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) {a : Fin N → ℝ} (haL : ‖Matrix.diagonal fun j ↦ (a j : ℂ)‖ < L) :
    contourDet L φ N t (Matrix.diagonal fun j ↦ (a j : ℂ)) = hgDet φ N t a := by
  have hdiag_inj : ∀ a : Fin N → ℝ, Function.Injective a → (∀ j, |a j| < L) →
      contourDet L φ N t (Matrix.diagonal fun j ↦ (a j : ℂ)) = hgDet φ N t a := by
    intro a ha haL
    let F : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k j ↦ heatMoment φ N k t (a j : ℂ)
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j ↦
      (∏ l ∈ Finset.univ.erase j, ((a j : ℂ) - (a l : ℂ)))⁻¹
    let V : Matrix (Fin N) (Fin N) ℂ := Matrix.vandermonde (fun j ↦ (a j : ℂ))
    have hmat : (Matrix.of fun k m : Fin N ↦
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          rectContourIntegral (-L) L L fun z ↦
            z ^ (m : ℕ) * heatMoment φ N k t z /
              (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
                Matrix.diagonal fun j ↦ (a j : ℂ)).det) = F * D * V := by
      ext k m
      have hdetz (z : ℂ) : (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
          Matrix.diagonal fun j ↦ (a j : ℂ)).det = ∏ j : Fin N, (z - (a j : ℂ)) := by
        have hrew : z • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal (fun j ↦ (a j : ℂ)) =
            Matrix.diagonal (fun j ↦ z - (a j : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hrew, Matrix.det_diagonal]
      simp_rw [Matrix.of_apply, hdetz]
      have hg : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (m : ℕ) * heatMoment φ N k t z)
          (Set.Icc (-L) L ×ℂ Set.Icc (-L) L) :=
        ((differentiable_id.pow (m : ℕ)).mul
          (differentiable_heatMoment hφ.continuous hsupp k)).differentiableOn
      rw [rectContourIntegral_div_prod_sub_ofReal hN hL ha
        (fun j ↦ (abs_lt.mp (haL j)).1) (fun j ↦ (abs_lt.mp (haL j)).2) hg]
      rw [Matrix.mul_apply]
      dsimp only [D]
      simp only [Matrix.mul_diagonal, F, V, Matrix.of_apply, Matrix.vandermonde_apply,
        div_eq_mul_inv]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hVprod : (∏ j : Fin N, ∏ l ∈ Finset.univ.erase j, ((a j : ℂ) - (a l : ℂ))) =
        ((-1 : ℂ) ^ (N * (N - 1) / 2)) * (V.det) ^ 2 := by
      have hsplit : (∏ j : Fin N, ∏ l ∈ Finset.univ.erase j, ((a j : ℂ) - (a l : ℂ))) =
          (∏ j : Fin N, ∏ l ∈ Finset.Iio j, ((a j : ℂ) - (a l : ℂ))) *
            (∏ j : Fin N, ∏ l ∈ Finset.Ioi j, ((a j : ℂ) - (a l : ℂ))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun l hl1 hl2 ↦
          lt_asymm (Finset.mem_Iio.mp hl1) (Finset.mem_Ioi.mp hl2))]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
      have h1 : (∏ j : Fin N, ∏ l ∈ Finset.Iio j, ((a j : ℂ) - (a l : ℂ))) = V.det := by
        rw [Matrix.det_vandermonde, Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr
            (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)⟩)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp_all)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr
            (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have h2 : (∏ j : Fin N, ∏ l ∈ Finset.Ioi j, ((a j : ℂ) - (a l : ℂ))) =
          ((-1 : ℂ) ^ (N * (N - 1) / 2)) * V.det := by
        have hcard : (∑ j : Fin N, (Finset.Ioi j).card) = N * (N - 1) / 2 := by
          have : ∀ j : Fin N, (Finset.Ioi j).card = N - 1 - (j : ℕ) := fun j ↦ Fin.card_Ioi j
          simp_rw [this]
          have hsum : ∑ j : Fin N, (N - 1 - (j : ℕ)) = ∑ j ∈ Finset.range N, j := by
            rw [Fin.sum_univ_eq_sum_range]; exact Finset.sum_range_reflect (fun k ↦ k) N
          rw [hsum, Finset.sum_range_id]
        rw [Matrix.det_vandermonde]
        calc ∏ j : Fin N, ∏ l ∈ Finset.Ioi j, ((a j : ℂ) - (a l : ℂ))
            = ∏ j : Fin N, ∏ l ∈ Finset.Ioi j, ((-1 : ℂ) * ((a l : ℂ) - (a j : ℂ))) := by
              refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun l _ ↦ by ring
          _ = (∏ j : Fin N, (-1 : ℂ) ^ (Finset.Ioi j).card) *
                ∏ j : Fin N, ∏ l ∈ Finset.Ioi j, ((a l : ℂ) - (a j : ℂ)) := by
              simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = (-1 : ℂ) ^ (N * (N - 1) / 2) *
                ∏ j : Fin N, ∏ l ∈ Finset.Ioi j, ((a l : ℂ) - (a j : ℂ)) := by
              rw [Finset.prod_pow_eq_pow_sum, hcard]
      rw [hsplit, h1, h2]; ring
    have hVne : V.det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp ha)
    have hFreal : F = Complex.ofRealHom.mapMatrix
        (Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (a j : ℂ)).re) := by
      ext k j; simp only [F, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, heatMoment_ofReal, Complex.ofReal_re]
    have hVreal : V = Complex.ofRealHom.mapMatrix (Matrix.vandermonde a) := by
      ext i j; simp [V, Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Complex.ofRealHom_eq_coe]
    unfold contourDet
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib,
      hVprod, hgDet_eq_det_div_vandermonde hφ.continuous hsupp t ha]
    have hsign_sq : ((-1 : ℂ) ^ (N * (N - 1) / 2)) * ((-1 : ℂ) ^ (N * (N - 1) / 2)) = 1 := by
      rw [← mul_pow]; norm_num
    have hCval : F.det * (((-1 : ℂ) ^ (N * (N - 1) / 2)) * V.det ^ 2)⁻¹ * V.det =
        ((-1 : ℂ) ^ (N * (N - 1) / 2)) * (F.det / V.det) := by
      have hsne : ((-1 : ℂ) ^ (N * (N - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hinv : ((-1 : ℂ) ^ (N * (N - 1) / 2))⁻¹ = (-1 : ℂ) ^ (N * (N - 1) / 2) :=
        inv_eq_of_mul_eq_one_right hsign_sq
      rw [mul_inv, hinv]
      field_simp [hVne, hsne]
    rw [hCval, hFreal, hVreal, ← RingHom.map_det Complex.ofRealHom,
      ← RingHom.map_det Complex.ofRealHom]
    simp only [Complex.ofRealHom_eq_coe]
    have hre : (((-1 : ℂ) ^ (N * (N - 1) / 2)) *
        (((Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (a j : ℂ)).re).det : ℂ) /
          ((Matrix.vandermonde a).det : ℂ))).re =
        ((-1 : ℝ) ^ (N * (N - 1) / 2)) *
          ((Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (a j : ℂ)).re).det /
            (Matrix.vandermonde a).det) := by
      have : (((-1 : ℝ) ^ (N * (N - 1) / 2) *
          ((Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (a j : ℂ)).re).det /
            (Matrix.vandermonde a).det) : ℝ) : ℂ) =
          ((-1 : ℂ) ^ (N * (N - 1) / 2)) *
            (((Matrix.of fun k j : Fin N ↦ (heatMoment φ N k t (a j : ℂ)).re).det : ℂ) /
              ((Matrix.vandermonde a).det : ℂ)) := by push_cast; rfl
      rw [← this, Complex.ofReal_re]
    rw [hre, ← mul_assoc, ← mul_pow]; norm_num
  have hcontD := continuous_diagonal_ofReal N
  have hVopen : IsOpen {x : Fin N → ℝ | ‖Matrix.diagonal fun j ↦ (x j : ℂ)‖ < L} :=
    isOpen_lt (continuous_norm.comp hcontD) continuous_const
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen a haL
  have hseq (n : ℕ) : ∃ y : Fin N → ℝ, Function.Injective y ∧
      dist y a < min δ (1 / ((n : ℝ) + 1)) := by
    obtain ⟨y, _, hyi, hyd⟩ := Lagrange.exists_injective_mem_and_dist_lt (x := a) isOpen_univ
      (fun _ ↦ Set.mem_univ _) (lt_min hδpos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨y, hyi, hyd⟩
  choose y hy_inj hy_dist using hseq
  have hytend : Tendsto y atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun n hn ↦ (hy_dist n).trans_le ((min_le_right _ _).trans_lt ?_).le⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / ε < (n : ℝ) + 1 := hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    have h2 := mul_lt_mul_of_pos_right h1 hε
    rwa [div_mul_cancel₀ _ hε.ne', mul_comm] at h2
  have hca_p : ContinuousAt (fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ contourDet L φ N p.1 p.2)
      (t, Matrix.diagonal fun j ↦ (a j : ℂ)) :=
    (contDiffOn_contourDet hL hφ hsupp hN).continuousOn.continuousAt
      ((isOpen_Ioi.prod (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨ht, haL⟩)
  have hLHS : Tendsto (fun n ↦ contourDet L φ N t (Matrix.diagonal fun j ↦ (y n j : ℂ)))
      atTop (𝓝 (contourDet L φ N t (Matrix.diagonal fun j ↦ (a j : ℂ)))) :=
    (ContinuousAt.comp (g := fun p : ℝ × Matrix (Fin N) (Fin N) ℂ ↦ contourDet L φ N p.1 p.2)
      (f := fun x : Fin N → ℝ ↦ (t, Matrix.diagonal fun j ↦ (x j : ℂ)))
      hca_p (continuousAt_const.prodMk hcontD.continuousAt)).tendsto.comp hytend
  have hRHS : Tendsto (fun n ↦ hgDet φ N t (y n)) atTop (𝓝 (hgDet φ N t a)) :=
    (continuous_hgDet hφ.continuous hsupp N t).continuousAt.tendsto.comp hytend
  refine tendsto_nhds_unique (hLHS.congr fun n ↦ ?_) hRHS
  have hynV : ‖Matrix.diagonal fun j ↦ (y n j : ℂ)‖ < L :=
    hball (lt_of_lt_of_le (hy_dist n) (min_le_left _ _))
  refine hdiag_inj (y n) (hy_inj n) fun j ↦ ?_
  have hnorm : ‖(y n j : ℂ)‖ ≤ ‖Matrix.diagonal fun i ↦ (y n i : ℂ)‖ := by
    simpa using Matrix.norm_apply_le_frobenius_norm (Matrix.diagonal fun i ↦ (y n i : ℂ)) j j
  exact (by simpa [Complex.norm_real] using hnorm : |y n j| ≤ _).trans_lt hynV

/-- On every Hermitian matrix `H` with `‖H‖ < L`, `contourDet` agrees with `hgDet` evaluated on
the eigenvalues of `H`. -/
theorem contourDet_eq_hgDet {L : ℝ} (hL : 0 < L) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (hHL : ‖H‖ < L) :
    contourDet L φ N t H = hgDet φ N t hH.eigenvalues := by
  have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) := by
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hst; exact hst
  have hDnorm : ‖Matrix.diagonal (fun j : Fin N ↦ (hH.eigenvalues j : ℂ))‖ < L := by
    rw [← frobenius_norm_unitary_conj hH.eigenvectorUnitary, ← hspec]; exact hHL
  conv_lhs => rw [hspec]
  rw [contourDet_unitary_conj, contourDet_diagonal_eq_hgDet hL hφ hsupp hN ht hDnorm]

end ProbabilityTheory
