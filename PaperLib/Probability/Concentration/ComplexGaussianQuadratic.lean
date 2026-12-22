module


public import TauCeti.Analysis.Matrix.Spectrum
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Quadratic-Plus-Linear Concentration for Proper Complex Gaussian Vectors

This module proves the Bechar–Ma–Hong–Song–Wang–Sun exponential tail inequality
(Bernstein-Type Inequality-I) for Hermitian quadratic-plus-linear forms of isotropic proper
complex Gaussian random vectors `X` with law `properComplexGaussianMeasure 0 1` on `ι → ℂ`:

$$\mathbb{P}\!\left[\mathrm{Re}\bigl(X^* C X + 2 X^* c\bigr) >
  \mathrm{Re}\,\mathrm{tr}(C) + \sqrt{2\varrho}\,\sqrt{\|C\|_F^2 + 2\|c\|_2^2}
  + \varrho\,\lambda^+(C)\right] \le e^{-\varrho}.$$

## Main declarations

* `Matrix.IsHermitian.maxEigenvaluePosPart`, `Matrix.IsHermitian.maxEigenvaluePosPart_def`,
  `Matrix.IsHermitian.maxEigenvaluePosPart_nonneg`,
  `Matrix.IsHermitian.eigenvalues_le_maxEigenvaluePosPart`,
  `Matrix.IsHermitian.maxEigenvaluePosPart_zero`: positive-part maximum eigenvalue $\lambda^+(C)$
  of a complex Hermitian matrix.
* `ProbabilityTheory.HasLaw.hasSubGammaMGF_quadForm_add_two_re_dotProduct_sub_trace`:
  sub-gamma moment-generating function bound with variance factor $\|C\|_F^2 + 2\|c\|_2^2$ and
  scale parameter $\lambda^+(C)$.
* `ProbabilityTheory.HasLaw.measureReal_quadForm_add_two_re_dotProduct_gt_le` and
  `ProbabilityTheory.HasLaw.measureReal_quadForm_add_two_re_dotProduct_ge_le`: strict and weak
  Bernstein-Type Inequality-I tail bounds for isotropic proper complex Gaussian vectors.
* `ProbabilityTheory.exists_complexGaussianQuadratic_witness_fin_two` and
  `ProbabilityTheory.exists_complexGaussianQuadratic_degenerate_sharpness_fin_two`:
  nontrivial `Fin 2` witnesses and boundary sharpness.

## References

* I. Bechar, *A Bernstein-type inequality for stochastic processes of quadratic forms of Gaussian
  variables*, arXiv:0909.3595 (2009).
* S. Ma, M. Hong, E. Song, X. Wang, and D. Sun, *Outage constrained robust secure transmission
  for MISO wiretap channels*, IEEE Trans. Wireless Commun. **13** (2014), no. 10, 5558–5570,
  Lemma 1.
* Jiale Bai, Hui-Ming Wang, Peng Liu, *Robust IRS-aided Secrecy Transmission with Location
  Optimization*, arXiv:2207.14575 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

namespace Matrix

/-! ### 1. Positive-Part Maximum Eigenvalue and Hermitian Spectral Identities -/

section PosEigenvalue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-part maximum eigenvalue $\lambda^+(C) = \max(\{0\} \cup \{\lambda_i(C)\})$
of a Hermitian matrix `C : Matrix ι ι ℂ`. -/
noncomputable def IsHermitian.maxEigenvaluePosPart {C : Matrix ι ι ℂ} (hC : C.IsHermitian) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ max (hC.eigenvalues i) 0)

/-- Definitional unfolding of `Matrix.IsHermitian.maxEigenvaluePosPart`. -/
theorem IsHermitian.maxEigenvaluePosPart_def {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    hC.maxEigenvaluePosPart = Finset.univ.fold max 0 (fun i ↦ max (hC.eigenvalues i) 0) := rfl

/-- `Matrix.IsHermitian.maxEigenvaluePosPart` is always nonnegative. -/
@[simp]
theorem IsHermitian.maxEigenvaluePosPart_nonneg {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    0 ≤ hC.maxEigenvaluePosPart := by
  rw [IsHermitian.maxEigenvaluePosPart_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi]
    exact le_max_of_le_right ih

/-- Every eigenvalue of a Hermitian matrix is bounded above by `hC.maxEigenvaluePosPart`. -/
theorem IsHermitian.eigenvalues_le_maxEigenvaluePosPart {C : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (i : ι) : hC.eigenvalues i ≤ hC.maxEigenvaluePosPart := by
  rw [IsHermitian.maxEigenvaluePosPart_def]
  have hmem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  generalize (Finset.univ : Finset ι) = s at hmem ⊢
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hmem)
  | insert j s hj ih =>
    rw [Finset.fold_insert hj]
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (ih hmem')

/-- The positive-part maximum eigenvalue of the zero matrix is `0`. -/
@[simp]
theorem IsHermitian.maxEigenvaluePosPart_zero :
    (isHermitian_zero (n := ι) (α := ℂ)).maxEigenvaluePosPart = 0 := by
  apply le_antisymm _ (isHermitian_zero.maxEigenvaluePosPart_nonneg)
  rw [IsHermitian.maxEigenvaluePosPart_def]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi]
    apply max_le _ ih
    have heig : (isHermitian_zero (n := ι) (α := ℂ)).eigenvalues i = 0 :=
      congrFun ((isHermitian_zero (n := ι) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl) i
    simp [heig]

/-- The sum of squared entry norms of a complex Hermitian matrix equals the sum of its squared
eigenvalues. -/
theorem IsHermitian.sum_norm_sq_eq_sum_eigenvalues_sq {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    (∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) = ∑ i : ι, hC.eigenvalues i ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hfn : ‖C‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  rw [← hfn]
  let U : Matrix ι ι ℂ := (hC.eigenvectorUnitary : Matrix ι ι ℂ)
  have hdiag : Uᴴ * C * U = Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hC.conjStarAlgAut_star_eigenvectorUnitary
  rw [← frobenius_norm_sq_conj_unitary U C hC.eigenvectorUnitary.property, hdiag,
    frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Complex.normSq_eq_norm_sq]
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end PosEigenvalue

end Matrix

namespace ProbabilityTheory

/-! ### 2. Scalar Log-Quadratic Bound and 1D Gaussian Quadratic-Plus-Linear Sub-Gamma MGF -/

section ScalarSubGamma

/-- Elementary cumulant bound `-log (1 - x) - x ≤ x ^ 2 / (2 * (1 - max x 0))` for all `x < 1`. -/
private lemma neg_log_one_sub_sub_le {x : ℝ} (hx : x < 1) :
    -Real.log (1 - x) - x ≤ x ^ 2 / (2 * (1 - max x 0)) := by
  by_cases hx0 : 0 ≤ x
  · rw [max_eq_left hx0]
    have hlog := PaperLib.Real.neg_half_log_one_sub_le (by linarith : 0 ≤ x) hx
    have h2 := mul_le_mul_of_nonneg_left hlog zero_le_two
    have heq : 2 * (x ^ 2 / (4 * (1 - x))) = x ^ 2 / (2 * (1 - x)) := by
      field_simp [show (1 - x) ≠ 0 by linarith]
      ring
    linarith
  · push Not at hx0
    rw [max_eq_right hx0.le, sub_zero, mul_one]
    set y : ℝ := -x
    have hy : 0 < y := by dsimp [y]; linarith
    have h1y : 1 - x = 1 + y := by dsimp [y]; ring
    rw [h1y]
    let g : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)
    have hg_der : ∀ s ∈ Icc (0 : ℝ) y, HasDerivAt g (s ^ 2 / (1 + s)) s := fun s hs ↦ by
      have hs1 : 0 < 1 + s := by linarith [hs.1]
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s :=
        (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s) |>.congr_deriv (by ring)
      have hd_log : HasDerivAt (fun r : ℝ ↦ Real.log (1 + r)) (1 / (1 + s)) s :=
        (hd1.log hs1.ne').congr_deriv (by ring)
      have hd_poly : HasDerivAt (fun r : ℝ ↦ r - r ^ 2 / 2) (1 - s) s := by
        have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s)
        exact ((hasDerivAt_id s).sub (hpow.div_const 2)).congr_deriv (by ring)
      refine (hd_log.sub hd_poly).congr_deriv ?_
      field_simp [hs1.ne']
      ring
    have hmono : MonotoneOn g (Icc 0 y) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
        (fun s hs ↦ (hg_der s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_der s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs ↦ div_nonneg (sq_nonneg s) (by linarith [(interior_subset hs).1]))
    have h0y : 0 ≤ g y := by
      have h0 : g 0 = 0 := by simp [g]
      simpa [h0] using hmono (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy.le
    have hyx : y ^ 2 = x ^ 2 := by dsimp [y]; ring
    dsimp only [g] at h0y
    linarith

/-- One-dimensional centered Gaussian quadratic-plus-linear variable `α * (Z ^ 2 - 1) + β * Z`
satisfies `HasSubGammaMGF` with variance `2 * α ^ 2 + β ^ 2` and scale `2 * max α 0`. -/
private lemma hasSubGammaMGF_quad_sub_one_add_linear_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (α β : ℝ) :
    HasSubGammaMGF (fun ω ↦ α * (Z ω ^ 2 - 1) + β * Z ω)
      (NNReal.mk (2 * α ^ 2 + β ^ 2) (by positivity))
      (NNReal.mk (2 * max α 0) (by positivity)) μ := by
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
  · have h2αt : 2 * α * t < 1 := by
      have hle : 2 * α * t ≤ 2 * max α 0 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left α 0) zero_le_two) ht
      exact lt_of_le_of_lt hle (by simpa using hct)
    have hint0 := PaperLib.ProbabilityTheory.integrable_exp_quad_add_linear_gaussianReal
      (α := α) (β := t * β) (lam := t) h2αt
    have hcont : Continuous fun z : ℝ ↦ Real.exp (t * α * z ^ 2 + (t * β) * z) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
    have hint1 : Integrable (fun ω ↦ Real.exp (t * α * Z ω ^ 2 + (t * β) * Z ω)) μ :=
      (integrable_map_measure hcont.aestronglyMeasurable hZ.aemeasurable).mp
        (by rwa [hZ.map_eq])
    refine (hint1.const_mul (Real.exp (-t * α))).congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  · have h2αt : 2 * α * t < 1 := by
      have hle : 2 * α * t ≤ 2 * max α 0 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left α 0) zero_le_two) ht
      exact lt_of_le_of_lt hle (by simpa using hct)
    have hden : 0 < 1 - 2 * α * t := by linarith
    have hden_max : 0 < 1 - 2 * max α 0 * t := by
      have : (NNReal.mk (2 * max α 0) (by positivity) : ℝ) * t < 1 := hct
      simpa using this
    have hmgf_base := PaperLib.ProbabilityTheory.integral_exp_quad_add_linear_gaussianReal
      hZ (α := α) (β := t * β) (lam := t) h2αt
    have hmgf_eq : mgf (fun ω ↦ α * (Z ω ^ 2 - 1) + β * Z ω) μ t =
        Real.exp (-t * α) *
          ((1 - 2 * α * t) ^ (-1 / 2 : ℝ) *
            Real.exp ((t * β) ^ 2 / (2 * (1 - 2 * α * t)))) := by
      rw [mgf, ← hmgf_base, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmgf_eq, ← Real.exp_log (Real.rpow_pos_of_pos hden _), ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_rpow hden]
    have hlog := neg_log_one_sub_sub_le (x := 2 * α * t) h2αt
    have hmax_eq : max (2 * α * t) 0 = 2 * max α 0 * t := by
      rcases le_total α 0 with hα | hα
      · rw [max_eq_right hα]
        have hnp : 2 * α * t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hα) ht
        rw [max_eq_right hnp]
        ring
      · rw [max_eq_left hα, max_eq_left]
        positivity
    rw [hmax_eq] at hlog
    have hquad_le : (t * β) ^ 2 / (2 * (1 - 2 * α * t)) ≤
        β ^ 2 * t ^ 2 / (2 * (1 - 2 * max α 0 * t)) := by
      have heq : (t * β) ^ 2 = β ^ 2 * t ^ 2 := by ring
      rw [heq]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : 2 * α * t ≤ 2 * max α 0 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left α 0) zero_le_two) ht
      linarith
    have hlin : -t * α + -1 / 2 * Real.log (1 - 2 * α * t) =
        (1 / 2 : ℝ) * (-Real.log (1 - 2 * α * t) - 2 * α * t) := by ring
    have hsq_rew : (1 / 2 : ℝ) * ((2 * α * t) ^ 2 / (2 * (1 - 2 * max α 0 * t))) +
        β ^ 2 * t ^ 2 / (2 * (1 - 2 * max α 0 * t)) =
        (NNReal.mk (2 * α ^ 2 + β ^ 2) (by positivity) : ℝ) * t ^ 2 /
          (2 * (1 - (NNReal.mk (2 * max α 0) (by positivity) : ℝ) * t)) := by
      simp only [NNReal.coe_mk]
      field_simp [hden_max.ne']
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / 2)]

end ScalarSubGamma

/-! ### 3. Complex Gaussian Quadratic-Plus-Linear Sub-Gamma and Tail Bounds -/

section ComplexGaussianQuadratic

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} {X : Ω → ι → ℂ} {C : Matrix ι ι ℂ}

/-- Splitting `Z ~ properComplexGaussianMeasure 0 1` by `√2` in real and imaginary coordinates
produces `2 * |ι|` mutually independent standard real Gaussian variables. -/
private lemma hasLaw_sqrt_two_smul_complexToRealPi
    {Z : Ω → ι → ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω (s : ι ⊕ ι) ↦ √2 * complexToRealPi ι (Z ω) s)
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) P := by
  have hreal := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hm0 : complexToRealEuclidean ι (0 : ι → ℂ) = 0 := by
    ext k; cases k <;> simp
  have hcov : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext a b
    cases a <;> cases b <;>
      simp only [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte] <;>
      split_ifs <;> simp
  rw [hm0, hcov] at hreal
  have hsmul : HasLaw (fun ω ↦ √2 • complexToRealEuclidean ι (Z ω))
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P := by
    have hmap := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)) (0 : EuclideanSpace ℝ (ι ⊕ ι)) √2
    have hcov2 : √2 ^ 2 • ((2⁻¹ : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) = 1 := by
      rw [Real.sq_sqrt zero_le_two, smul_smul]
      norm_num
    have hfn : (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ (0 : EuclideanSpace ℝ (ι ⊕ ι)) + √2 • z) =
        fun z ↦ √2 • z := funext fun z ↦ zero_add _
    rw [hfn, smul_zero, add_zero, hcov2] at hmap
    exact (HasLaw.mk (by fun_prop) hmap).comp hreal
  have hpi : HasLaw (fun ω ↦ (√2 • complexToRealEuclidean ι (Z ω)).ofLp)
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) P := by
    have h1 := multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (ι ⊕ ι))
    have h0 : (fun i : ι ⊕ ι ↦ gaussianReal ((0 : EuclideanSpace ℝ (ι ⊕ ι)) i) 1) =
        (fun _ : ι ⊕ ι ↦ gaussianReal 0 1) := by
      funext i; simp
    rw [h0] at h1
    have hcomp : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x.ofLp)
        (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1)
        (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
      refine ⟨by fun_prop, ?_⟩
      rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    exact hcomp.comp hsmul
  refine hpi.congr (.of_forall fun ω ↦ ?_)
  ext s
  simp

/-- Unitary diagonalization identity for `Re (X^* C X + 2 X^* c)`. -/
private lemma re_quadForm_add_two_re_dotProduct_eq_sum_eigenbasis (hC : C.IsHermitian)
    (c : ι → ℂ) (x : ι → ℂ) :
    let U : Matrix ι ι ℂ := (hC.eigenvectorUnitary : Matrix ι ι ℂ)
    let z : ι → ℂ := Uᴴ *ᵥ x
    let d : ι → ℂ := Uᴴ *ᵥ c
    (star x ⬝ᵥ (C *ᵥ x) + 2 * (star x ⬝ᵥ c)).re =
      ∑ k : ι, (hC.eigenvalues k * ((z k).re ^ 2 + (z k).im ^ 2) +
        2 * ((z k).re * (d k).re + (z k).im * (d k).im)) := by
  intro U z d
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hdiag : Uᴴ * C * U = Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hC.conjStarAlgAut_star_eigenvectorUnitary
  have hx : x = U *ᵥ z := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
  have hc : c = U *ᵥ d := by
    dsimp [d]
    rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
  have hquad : star x ⬝ᵥ (C *ᵥ x) =
      star z ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) *ᵥ z) := by
    conv_lhs => rw [hx]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hdiag]
  have hlin : star x ⬝ᵥ c = star z ⬝ᵥ d := by
    conv_lhs => rw [hx, hc]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_left,
      Matrix.one_mulVec]
  rw [hquad, hlin, Complex.add_re, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero, neg_mul,
    sub_neg_eq_add]
  ring

/-- **Sub-Gamma MGF Bound for Complex Gaussian Quadratic-Plus-Linear Forms**:
if `X` has law `properComplexGaussianMeasure 0 1` on `ι → ℂ`, `C : Matrix ι ι ℂ` is Hermitian,
and `c : ι → ℂ`, then the centered statistic
`ω ↦ (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re - C.trace.re`
satisfies `HasSubGammaMGF` under `P` with variance `∑ i, ∑ j, ‖C i j‖ ^ 2 + 2 * ∑ i, ‖c i‖ ^ 2`
and scale parameter `hC.maxEigenvaluePosPart`. -/
theorem HasLaw.hasSubGammaMGF_quadForm_add_two_re_dotProduct_sub_trace
    (hX : HasLaw X (properComplexGaussianMeasure 0 1) P)
    (hC : C.IsHermitian) (c : ι → ℂ) :
    HasSubGammaMGF
      (fun ω ↦ (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re - C.trace.re)
      (NNReal.mk ((∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) + 2 * ∑ i : ι, ‖c i‖ ^ 2) (by positivity))
      (NNReal.mk hC.maxEigenvaluePosPart hC.maxEigenvaluePosPart_nonneg) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let U : Matrix ι ι ℂ := (hC.eigenvectorUnitary : Matrix ι ι ℂ)
  let Z : Ω → ι → ℂ := fun ω ↦ Uᴴ *ᵥ X ω
  let d : ι → ℂ := Uᴴ *ᵥ c
  have hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P := by
    have h1 := hX.affine_properComplexGaussianMeasure Matrix.PosSemidef.one Uᴴ 0
    have hU : Uᴴ * 1 * Uᴴᴴ = 1 := by
      rw [Matrix.mul_one, Matrix.conjTranspose_conjTranspose]
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hC.eigenvectorUnitary
    rw [Matrix.mulVec_zero, add_zero, hU] at h1
    simpa only [add_zero] using h1
  let W : Ω → ι ⊕ ι → ℝ := fun ω s ↦ √2 * complexToRealPi ι (Z ω) s
  have hW : HasLaw W (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) P :=
    hasLaw_sqrt_two_smul_complexToRealPi hZ
  have hW_law : ∀ s : ι ⊕ ι, HasLaw (fun ω ↦ W ω s) (gaussianReal 0 1) P := fun s ↦ by
    have hcoord : HasLaw (fun y : ι ⊕ ι → ℝ ↦ y s) (gaussianReal 0 1)
        (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1) :=
      ⟨(measurable_pi_apply s).aemeasurable, (measurePreserving_eval _ s).map_eq⟩
    exact hcoord.comp hW
  have hW_indep : iIndepFun (fun s ω ↦ W ω s) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun s ↦ (hW_law s).aemeasurable)]
    rw [hW.map_eq]
    congr 1
    funext s
    exact (hW_law s).map_eq.symm
  let α : ι ⊕ ι → ℝ := Sum.elim (fun k ↦ hC.eigenvalues k / 2) (fun k ↦ hC.eigenvalues k / 2)
  let β : ι ⊕ ι → ℝ := Sum.elim (fun k ↦ √2 * (d k).re) (fun k ↦ √2 * (d k).im)
  let Y : ι ⊕ ι → Ω → ℝ := fun s ω ↦ α s * (W ω s ^ 2 - 1) + β s * W ω s
  let v_coord : ι ⊕ ι → ℝ≥0 := fun s ↦ NNReal.mk (2 * α s ^ 2 + β s ^ 2) (by positivity)
  let c_coord : ι ⊕ ι → ℝ≥0 := fun s ↦ NNReal.mk (2 * max (α s) 0) (by positivity)
  have hY_sg : ∀ s ∈ (Finset.univ : Finset (ι ⊕ ι)),
      HasSubGammaMGF (Y s) (v_coord s) (c_coord s) P :=
    fun s _ ↦ hasSubGammaMGF_quad_sub_one_add_linear_gaussianReal (hW_law s) (α s) (β s)
  have hY_indep : iIndepFun Y P :=
    hW_indep.comp (fun s y ↦ α s * (y ^ 2 - 1) + β s * y) (fun _ ↦ by fun_prop)
  have hsum_sg := HasSubGammaMGF.sum_of_iIndepFun hY_indep hY_sg
  have hv_eq : (∑ s : ι ⊕ ι, v_coord s) =
      NNReal.mk ((∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) + 2 * ∑ i : ι, ‖c i‖ ^ 2) (by positivity) := by
    apply NNReal.coe_injective
    have hd_norm : (∑ k : ι, ‖d k‖ ^ 2) = ∑ k : ι, ‖c k‖ ^ 2 := by
      have hid : ∀ x : ι → ℂ, (∑ k : ι, ‖x k‖ ^ 2) = (star x ⬝ᵥ x).re := fun x ↦ by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.sq_norm,
          Complex.normSq_apply, ← sq]
      rw [hid d, hid c]
      dsimp [d]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.conjTranspose_conjTranspose]
      have hU_right : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hC.eigenvectorUnitary
      rw [hU_right, Matrix.one_mulVec]
    have hsum_v : ((∑ s : ι ⊕ ι, v_coord s : ℝ≥0) : ℝ) =
        (∑ k : ι, hC.eigenvalues k ^ 2) + 2 * ∑ k : ι, ‖d k‖ ^ 2 := by
      push_cast
      simp only [Fintype.sum_sum_type, v_coord, NNReal.coe_mk, α, β,
        Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsqrt2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hnorm_dk : ‖d k‖ ^ 2 = (d k).re ^ 2 + (d k).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hnorm_dk]
      calc 2 * (hC.eigenvalues k / 2) ^ 2 + (√2 * (d k).re) ^ 2 +
            (2 * (hC.eigenvalues k / 2) ^ 2 + (√2 * (d k).im) ^ 2)
          = hC.eigenvalues k ^ 2 + √2 ^ 2 * ((d k).re ^ 2 + (d k).im ^ 2) := by ring
        _ = hC.eigenvalues k ^ 2 + 2 * ((d k).re ^ 2 + (d k).im ^ 2) := by rw [hsqrt2]
    dsimp only [NNReal.coe_mk]
    rw [hsum_v, hC.sum_norm_sq_eq_sum_eigenvalues_sq, hd_norm]
  have hc_le : (Finset.univ.sup c_coord) ≤
      NNReal.mk hC.maxEigenvaluePosPart hC.maxEigenvaluePosPart_nonneg := by
    refine Finset.sup_le fun s _ ↦ ?_
    change (c_coord s : ℝ) ≤ hC.maxEigenvaluePosPart
    dsimp only [c_coord, NNReal.coe_mk]
    cases s with
    | inl k | inr k =>
      simp only [α, Sum.elim_inl, Sum.elim_inr]
      rcases le_total (hC.eigenvalues k) 0 with hk | hk
      · rw [max_eq_right (by linarith), mul_zero]
        exact hC.maxEigenvaluePosPart_nonneg
      · rw [max_eq_left (by linarith)]
        linarith [hC.eigenvalues_le_maxEigenvaluePosPart k]
  have hfun_eq : (fun ω ↦ ∑ s : ι ⊕ ι, Y s ω) =
      fun ω ↦ (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re - C.trace.re := by
    ext ω
    rw [re_quadForm_add_two_re_dotProduct_eq_sum_eigenbasis hC c (X ω),
      ← RCLike.re_eq_complex_re, hC.re_trace_eq_sum_eigenvalues]
    simp only [Fintype.sum_sum_type, Y, α, β, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre : W ω (Sum.inl k) = √2 * (Z ω k).re := by simp [W]
    have him : W ω (Sum.inr k) = √2 * (Z ω k).im := by simp [W]
    have hsqrt2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [hre, him]
    calc hC.eigenvalues k / 2 * ((√2 * (Z ω k).re) ^ 2 - 1) + √2 * (d k).re * (√2 * (Z ω k).re) +
          (hC.eigenvalues k / 2 * ((√2 * (Z ω k).im) ^ 2 - 1) +
            √2 * (d k).im * (√2 * (Z ω k).im))
        = (hC.eigenvalues k / 2) * (√2 ^ 2 * ((Z ω k).re ^ 2 + (Z ω k).im ^ 2) - 2) +
            √2 ^ 2 * ((Z ω k).re * (d k).re + (Z ω k).im * (d k).im) := by ring
      _ = hC.eigenvalues k * ((Z ω k).re ^ 2 + (Z ω k).im ^ 2) +
            2 * ((Z ω k).re * (d k).re + (Z ω k).im * (d k).im) - hC.eigenvalues k := by
          rw [hsqrt2]; ring
  rw [← hfun_eq, ← hv_eq]
  exact hsum_sg.mono le_rfl hc_le

/-- **Bernstein-Type Inequality-I (Strict Tail Bound)**: for an isotropic proper complex Gaussian
random vector `X` with law `properComplexGaussianMeasure 0 1` on `ι → ℂ`, any Hermitian matrix
`C : Matrix ι ι ℂ`, any vector `c : ι → ℂ`, and any `ϱ ≥ 0`,
$$\mathbb{P}\!\left[\mathrm{Re}\bigl(X^* C X + 2 X^* c\bigr) >
  \mathrm{Re}\,\mathrm{tr}(C) + \sqrt{2\varrho}\,\sqrt{\|C\|_F^2 + 2\|c\|_2^2}
  + \varrho\,\lambda^+(C)\right] \le e^{-\varrho}.$$ -/
theorem HasLaw.measureReal_quadForm_add_two_re_dotProduct_gt_le
    (hX : HasLaw X (properComplexGaussianMeasure 0 1) P)
    (hC : C.IsHermitian) (c : ι → ℂ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    P.real {ω | C.trace.re +
        √(2 * ϱ) * √((∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) + 2 * ∑ i : ι, ‖c i‖ ^ 2) +
        ϱ * hC.maxEigenvaluePosPart <
      (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re} ≤ Real.exp (-ϱ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hsg := hX.hasSubGammaMGF_quadForm_add_two_re_dotProduct_sub_trace hC c
  have htail := hsg.measureReal_gt_quantile_le hϱ
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans htail
  change C.trace.re + √(2 * ϱ) * √((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) +
      ϱ * hC.maxEigenvaluePosPart <
    (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re at hω
  change √(2 * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) * ϱ) +
      hC.maxEigenvaluePosPart * ϱ <
    (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re - C.trace.re
  have hsqrt : √(2 * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) * ϱ) =
      √(2 * ϱ) * √((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) := by
    rw [show 2 * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) * ϱ =
      (2 * ϱ) * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) by ring,
      Real.sqrt_mul (by positivity)]
  linarith

/-- **Bernstein-Type Inequality-I (Weak Tail Bound)**: under the hypotheses of
`HasLaw.measureReal_quadForm_add_two_re_dotProduct_gt_le` together with `C ≠ 0 ∨ c ≠ 0 ∨ ϱ = 0`,
the weak-inequality tail bound holds. -/
theorem HasLaw.measureReal_quadForm_add_two_re_dotProduct_ge_le
    (hX : HasLaw X (properComplexGaussianMeasure 0 1) P)
    (hC : C.IsHermitian) (c : ι → ℂ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (hne : C ≠ 0 ∨ c ≠ 0 ∨ ϱ = 0) :
    P.real {ω | C.trace.re +
        √(2 * ϱ) * √((∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) + 2 * ∑ i : ι, ‖c i‖ ^ 2) +
        ϱ * hC.maxEigenvaluePosPart ≤
      (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re} ≤ Real.exp (-ϱ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le hϱ with rfl | hϱ_pos
  · simp only [neg_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hsg := hX.hasSubGammaMGF_quadForm_add_two_re_dotProduct_sub_trace hC c
    have hv_pos : (0 : ℝ≥0) <
        NNReal.mk ((∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) + 2 * ∑ i : ι, ‖c i‖ ^ 2) (by positivity) := by
      change (0 : ℝ) < (∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2) + 2 * ∑ i : ι, ‖c i‖ ^ 2
      rcases hne with hC0 | hc0 | rfl
      · have hex : ∃ i j, C i j ≠ 0 := by
          by_contra! hall
          exact hC0 (Matrix.ext fun i j ↦ hall i j)
        obtain ⟨i₀, j₀, hij⟩ := hex
        have hpos1 : 0 < ∑ i : ι, ∑ j : ι, ‖C i j‖ ^ 2 := by
          refine lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hij)) ?_
          exact (Finset.single_le_sum (f := fun j ↦ ‖C i₀ j‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)).trans
            (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖C i j‖ ^ 2)
              (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
        positivity
      · have hex : ∃ i, c i ≠ 0 := by
          by_contra! hall
          exact hc0 (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hpos2 : 0 < ∑ i : ι, ‖c i‖ ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
            (Finset.single_le_sum (f := fun i ↦ ‖c i‖ ^ 2)
              (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
        positivity
      · exact False.elim (lt_irrefl 0 hϱ_pos)
    have htail := hsg.measureReal_ge_quantile_le (Or.inl hv_pos) hϱ
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans htail
    change C.trace.re + √(2 * ϱ) * √((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) +
        ϱ * hC.maxEigenvaluePosPart ≤
      (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re at hω
    change √(2 * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) * ϱ) +
        hC.maxEigenvaluePosPart * ϱ ≤
      (star (X ω) ⬝ᵥ (C *ᵥ X ω) + 2 * (star (X ω) ⬝ᵥ c)).re - C.trace.re
    have hsqrt : √(2 * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) * ϱ) =
        √(2 * ϱ) * √((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) := by
      rw [show 2 * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) * ϱ =
        (2 * ϱ) * ((∑ i, ∑ j, ‖C i j‖ ^ 2) + 2 * ∑ i, ‖c i‖ ^ 2) by ring,
        Real.sqrt_mul (by positivity)]
    linarith

/-! ### 4. Non-Vacuity and Boundary Sharpness Witnesses -/

/-- **Nontrivial `Fin 2` Witness**: on `Fin 2 → ℂ` under `properComplexGaussianMeasure 0 1`,
the indefinite Hermitian matrix `C = diagonal ![1, -1]` and vector `c = ![1, 0]` satisfy both the
strict and weak Bernstein-Type Inequality-I bounds with nontrivial parameters. -/
theorem exists_complexGaussianQuadratic_witness_fin_two :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (hC : C.IsHermitian) (c : Fin 2 → ℂ),
      C ≠ 0 ∧ c ≠ 0 ∧
      0 < (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) + 2 * ∑ i : Fin 2, ‖c i‖ ^ 2 ∧
      ∀ ϱ : ℝ, 0 ≤ ϱ →
        (properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).real
          {z | C.trace.re +
              √(2 * ϱ) * √((∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) + 2 * ∑ i : Fin 2, ‖c i‖ ^ 2) +
              ϱ * hC.maxEigenvaluePosPart ≤
            (star z ⬝ᵥ (C *ᵥ z) + 2 * (star z ⬝ᵥ c)).re} ≤ Real.exp (-ϱ) := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)]
  have hC : C.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.conjTranspose_apply]
  let c : Fin 2 → ℂ := ![(1 : ℂ), 0]
  have hC0 : C ≠ 0 := fun h ↦ by
    have := congr_fun (congr_fun h 0) 0
    simp [C] at this
  have hc0 : c ≠ 0 := fun h ↦ by
    have := congr_fun h 0
    simp [c] at this
  have hpos : 0 < (∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) + 2 * ∑ i : Fin 2, ‖c i‖ ^ 2 := by
    simp only [C, c, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte, norm_one, one_pow,
      Fin.isValue, zero_ne_one, norm_neg, add_zero, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_one]
    norm_num
  exact ⟨C, hC, c, hC0, hc0, hpos, fun ϱ hϱ ↦
    (HasLaw.mk aemeasurable_id Measure.map_id).measureReal_quadForm_add_two_re_dotProduct_ge_le
      hC c hϱ (Or.inl hC0)⟩

/-- **Degenerate Boundary Sharpness**: for `C = 0`, `c = 0`, and `ϱ = 1`, the weak-inequality
event `{0 ≤ Re (z^* 0 z + 2 z^* 0)}` has probability `1 > exp (-1)`, showing that
`C ≠ 0 ∨ c ≠ 0 ∨ ϱ = 0` is sharp for weak inequalities whereas the strict-inequality bound holds
unconditionally. -/
theorem exists_complexGaussianQuadratic_degenerate_sharpness_fin_two :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (hC : C.IsHermitian) (c : Fin 2 → ℂ) (ϱ : ℝ),
      0 ≤ ϱ ∧
      (properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).real
        {z | C.trace.re +
            √(2 * ϱ) * √((∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) + 2 * ∑ i : Fin 2, ‖c i‖ ^ 2) +
            ϱ * hC.maxEigenvaluePosPart <
          (star z ⬝ᵥ (C *ᵥ z) + 2 * (star z ⬝ᵥ c)).re} ≤ Real.exp (-ϱ) ∧
      ¬ ((properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).real
        {z | C.trace.re +
            √(2 * ϱ) * √((∑ i : Fin 2, ∑ j : Fin 2, ‖C i j‖ ^ 2) + 2 * ∑ i : Fin 2, ‖c i‖ ^ 2) +
            ϱ * hC.maxEigenvaluePosPart ≤
          (star z ⬝ᵥ (C *ᵥ z) + 2 * (star z ⬝ᵥ c)).re} ≤ Real.exp (-ϱ)) := by
  let Z0 : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hZ0 : Z0.IsHermitian := Matrix.isHermitian_zero
  refine ⟨Z0, hZ0, 0, 1, zero_le_one,
    (HasLaw.mk aemeasurable_id Measure.map_id).measureReal_quadForm_add_two_re_dotProduct_gt_le
      hZ0 0 zero_le_one, ?_⟩
  have hset : {z : Fin 2 → ℂ | Z0.trace.re +
      √(2 * 1) * √((∑ i : Fin 2, ∑ j : Fin 2, ‖Z0 i j‖ ^ 2) +
        2 * ∑ i : Fin 2, ‖(0 : Fin 2 → ℂ) i‖ ^ 2) +
      1 * hZ0.maxEigenvaluePosPart ≤
    (star z ⬝ᵥ (Z0 *ᵥ z) + 2 * (star z ⬝ᵥ (0 : Fin 2 → ℂ))).re} = Set.univ := by
    ext z
    simp [Z0, Matrix.IsHermitian.maxEigenvaluePosPart_zero]
  rw [hset, probReal_univ]
  intro hle
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ComplexGaussianQuadratic

end ProbabilityTheory
