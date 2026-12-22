module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian Radial Kernels, Infinite-Dimensional Strict Positivity, and Minimum-Norm Interpolation

This module develops squared-distance exponential kernels and length-scale Gaussian (radial basis
function) kernels on real inner-product spaces without finite-dimensionality or completeness
restrictions, establishing positive semidefiniteness, strict positive definiteness via finite-span
Wendland $L^1$ reduction, nodal Gram matrix invertibility, unique scattered-data and minimum-norm
reproducing-kernel Hilbert-space interpolation, and singular-spectrum Fourier-character sharpness.

## Main declarations

* `RKHS.expSqDistKernel`, `RKHS.gaussianLengthScaleKernel`: squared-distance exponential kernel
  `(x, y) ↦ exp (-c * ‖x - y‖ ^ 2)` and length-scale Gaussian kernel
  `(x, y) ↦ exp (-‖x - y‖ ^ 2 / (2 * γ))`, with symmetry, diagonal, unit-bound,
  isometry-invariance, `WithLp 2` product-factorization, and joint $C^\infty$ smoothness APIs
  (`RKHS.expSqDistKernel_isometry`, `RKHS.gaussianLengthScaleKernel_isometry`,
  `RKHS.gaussianLengthScaleKernel_withLp_prod`, `RKHS.contDiff_expSqDistKernel_right`,
  `RKHS.contDiff_gaussianLengthScaleKernel_right`,
  `RKHS.contDiff_gaussianLengthScaleKernel_uncurry`).
* `RKHS.posSemidef_expSqDistKernel`, `RKHS.posSemidef_gaussianLengthScaleKernel`: positive
  semidefiniteness on arbitrary real inner-product spaces via Schoenberg's exponential theorem.
* `RKHS.isStrictlyPosDef_expSqDistKernel`, `RKHS.isStrictlyPosDef_gaussianLengthScaleKernel`,
  `RKHS.isStrictlyPosDef_ofReal_expSqDistKernel`: strict positive definiteness over `ℝ` and `ℂ` on
  arbitrary real inner-product spaces via finite-dimensional span reduction and Wendland's $L^1$
  strictness theorem.
* `RKHS.gaussianGramMatrix`, `RKHS.posDef_gaussianGramMatrix`, `RKHS.isUnit_gaussianGramMatrix`,
  `RKHS.det_gaussianGramMatrix_pos`, `RKHS.existsUnique_gaussianLengthScaleKernel_interpolant`,
  `RKHS.existsUnique_rkhs_minNorm_interpolant_of_isStrictlyPosDef`,
  `RKHS.existsUnique_gaussianLengthScaleKernel_rkhs_minNorm_interpolant`: nodal Gram positive
  definiteness, nonsingularity, unique scattered-data interpolation, and minimum-norm RKHS
  interpolation.
* `RKHS.not_isStrictlyPositiveDefiniteSub_fourierAtom_of_ne_zero`,
  `RKHS.fourierAtom_strictPosDef_sharpness_of_ne_zero`,
  `RKHS.not_isStrictlyPositiveDefiniteSub_fourierAtom_euclideanFinTwo`,
  `RKHS.fourierAtom_strictPosDef_sharpness_euclideanFinTwo`: nonzero plane-wave Fourier
  characters are smooth, unit-norm, non-constant, and difference-positive-definite yet fail strict
  difference-positive-definiteness.

## References

* Michael Herty, Chiara Segala, Giuseppe Visconti, *Controllability of continuous networks and a
  kernel-based learning approximation*, arXiv:2403.08690 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Matrix MeasureTheory
open ComplexConjugate
open scoped ComplexOrder InnerProductSpace Topology

/-! ### Squared-distance exponential and length-scale Gaussian kernels -/

namespace RKHS

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The squared-distance exponential kernel `(x, y) ↦ Real.exp (-c * ‖x - y‖ ^ 2)` with rate
parameter `c : ℝ`. -/
noncomputable def expSqDistKernel (c : ℝ) (x y : V) : ℝ :=
  Real.exp (-c * ‖x - y‖ ^ 2)

/-- The length-scale Gaussian (radial basis function) kernel
`(x, y) ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * γ))` with scale parameter `γ : ℝ`. -/
noncomputable def gaussianLengthScaleKernel (γ : ℝ) (x y : V) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * γ))

/-- Definitional formula for `RKHS.expSqDistKernel`. -/
theorem expSqDistKernel_def (c : ℝ) (x y : V) :
    expSqDistKernel c x y = Real.exp (-c * ‖x - y‖ ^ 2) := by
  rfl

/-- Evaluation formula for `RKHS.expSqDistKernel`. -/
@[grind =]
theorem expSqDistKernel_apply (c : ℝ) (x y : V) :
    expSqDistKernel c x y = Real.exp (-c * ‖x - y‖ ^ 2) := by
  rfl

/-- Definitional formula for `RKHS.gaussianLengthScaleKernel`. -/
theorem gaussianLengthScaleKernel_def (γ : ℝ) (x y : V) :
    gaussianLengthScaleKernel γ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * γ)) := by
  rfl

/-- Evaluation formula for `RKHS.gaussianLengthScaleKernel`. -/
@[grind =]
theorem gaussianLengthScaleKernel_apply (γ : ℝ) (x y : V) :
    gaussianLengthScaleKernel γ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * γ)) := by
  rfl

/-- Expressing `RKHS.gaussianLengthScaleKernel γ` as `RKHS.expSqDistKernel` at rate
`1 / (2 * γ)`. -/
theorem gaussianLengthScaleKernel_eq_expSqDistKernel (γ : ℝ) (x y : V) :
    gaussianLengthScaleKernel γ x y = expSqDistKernel (1 / (2 * γ)) x y := by
  rw [gaussianLengthScaleKernel_def, expSqDistKernel_def]
  congr 1
  ring

/-- Symmetry of `RKHS.expSqDistKernel` in its spatial arguments. -/
theorem expSqDistKernel_symm (c : ℝ) (x y : V) :
    expSqDistKernel c x y = expSqDistKernel c y x := by
  rw [expSqDistKernel_def, expSqDistKernel_def, norm_sub_rev]

/-- Symmetry of `RKHS.gaussianLengthScaleKernel` in its spatial arguments. -/
theorem gaussianLengthScaleKernel_symm (γ : ℝ) (x y : V) :
    gaussianLengthScaleKernel γ x y = gaussianLengthScaleKernel γ y x := by
  rw [gaussianLengthScaleKernel_eq_expSqDistKernel, gaussianLengthScaleKernel_eq_expSqDistKernel,
    expSqDistKernel_symm]

/-- `RKHS.expSqDistKernel c` is Hermitian (symmetric) as a real kernel matrix. -/
theorem isHermitian_expSqDistKernel (c : ℝ) :
    Matrix.IsHermitian (expSqDistKernel (V := V) c) :=
  Matrix.ext fun x y ↦ by
    change star (expSqDistKernel c y x) = expSqDistKernel c x y
    rw [star_trivial, expSqDistKernel_symm]

/-- `RKHS.gaussianLengthScaleKernel γ` is Hermitian (symmetric) as a real kernel matrix. -/
theorem isHermitian_gaussianLengthScaleKernel (γ : ℝ) :
    Matrix.IsHermitian (gaussianLengthScaleKernel (V := V) γ) :=
  Matrix.ext fun x y ↦ by
    change star (gaussianLengthScaleKernel γ y x) = gaussianLengthScaleKernel γ x y
    rw [star_trivial, gaussianLengthScaleKernel_symm]

/-- Unit diagonal value of `RKHS.expSqDistKernel`. -/
@[simp]
theorem expSqDistKernel_self (c : ℝ) (x : V) : expSqDistKernel c x x = 1 := by
  simp [expSqDistKernel_def]

/-- Unit diagonal value of `RKHS.gaussianLengthScaleKernel`. -/
@[simp]
theorem gaussianLengthScaleKernel_self (γ : ℝ) (x : V) : gaussianLengthScaleKernel γ x x = 1 := by
  simp [gaussianLengthScaleKernel_def]

/-- Strict pointwise positivity of `RKHS.expSqDistKernel`. -/
theorem expSqDistKernel_pos (c : ℝ) (x y : V) : 0 < expSqDistKernel c x y :=
  Real.exp_pos _

/-- Strict pointwise positivity of `RKHS.gaussianLengthScaleKernel`. -/
theorem gaussianLengthScaleKernel_pos (γ : ℝ) (x y : V) : 0 < gaussianLengthScaleKernel γ x y :=
  Real.exp_pos _

/-- For `0 ≤ c`, `RKHS.expSqDistKernel c` is bounded above by `1`. -/
theorem expSqDistKernel_le_one {c : ℝ} (hc : 0 ≤ c) (x y : V) :
    expSqDistKernel c x y ≤ 1 := by
  rw [expSqDistKernel_def, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)

/-- For `0 < γ`, `RKHS.gaussianLengthScaleKernel γ` is bounded above by `1`. -/
theorem gaussianLengthScaleKernel_le_one {γ : ℝ} (hγ : 0 < γ) (x y : V) :
    gaussianLengthScaleKernel γ x y ≤ 1 := by
  rw [gaussianLengthScaleKernel_eq_expSqDistKernel]
  exact expSqDistKernel_le_one (by positivity) x y

/-- Joint continuity of `RKHS.expSqDistKernel c` on `V × V`. -/
theorem continuous_expSqDistKernel_uncurry (c : ℝ) :
    Continuous (fun p : V × V ↦ expSqDistKernel c p.1 p.2) := by
  simp_rw [expSqDistKernel_def]
  fun_prop

/-- Joint continuity of `RKHS.gaussianLengthScaleKernel γ` on `V × V`. -/
theorem continuous_gaussianLengthScaleKernel_uncurry (γ : ℝ) :
    Continuous (fun p : V × V ↦ gaussianLengthScaleKernel γ p.1 p.2) := by
  simp_rw [gaussianLengthScaleKernel_eq_expSqDistKernel]
  exact continuous_expSqDistKernel_uncurry _

end Seminormed

section IsometryAndProd

/-- Isometry invariance of `RKHS.expSqDistKernel` under any distance-preserving map. -/
theorem expSqDistKernel_isometry {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] {f : V₁ → V₂} (hf : Isometry f) (c : ℝ) (x y : V₁) :
    expSqDistKernel c (f x) (f y) = expSqDistKernel c x y := by
  have hnorm : ‖f x - f y‖ = ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
  rw [expSqDistKernel_def, expSqDistKernel_def, hnorm]

/-- Isometry invariance of `RKHS.gaussianLengthScaleKernel` under any distance-preserving map. -/
theorem gaussianLengthScaleKernel_isometry {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] {f : V₁ → V₂} (hf : Isometry f) (γ : ℝ) (x y : V₁) :
    gaussianLengthScaleKernel γ (f x) (f y) = gaussianLengthScaleKernel γ x y := by
  rw [gaussianLengthScaleKernel_eq_expSqDistKernel, gaussianLengthScaleKernel_eq_expSqDistKernel,
    expSqDistKernel_isometry hf]

/-- Multiplicative tensor-product factorization of `RKHS.expSqDistKernel` on `WithLp 2 (V₁ × V₂)`.
-/
theorem expSqDistKernel_withLp_prod {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] (c : ℝ) (p q : WithLp 2 (V₁ × V₂)) :
    expSqDistKernel c p q =
      expSqDistKernel c p.ofLp.1 q.ofLp.1 * expSqDistKernel c p.ofLp.2 q.ofLp.2 := by
  simp only [expSqDistKernel_def, ← Real.exp_add, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : (p - q).fst = p.ofLp.1 - q.ofLp.1 := rfl
  have h2 : (p - q).snd = p.ofLp.2 - q.ofLp.2 := rfl
  rw [h1, h2]
  congr 1
  ring

/-- Multiplicative tensor-product factorization of `RKHS.gaussianLengthScaleKernel` on
`WithLp 2 (V₁ × V₂)`. -/
theorem gaussianLengthScaleKernel_withLp_prod {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] (γ : ℝ) (p q : WithLp 2 (V₁ × V₂)) :
    gaussianLengthScaleKernel γ p q =
      gaussianLengthScaleKernel γ p.ofLp.1 q.ofLp.1 *
        gaussianLengthScaleKernel γ p.ofLp.2 q.ofLp.2 := by
  simp only [gaussianLengthScaleKernel_eq_expSqDistKernel, expSqDistKernel_withLp_prod]

end IsometryAndProd

section ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Joint $C^\infty$ smoothness of `(x, y) ↦ expSqDistKernel c x y` on any real inner-product space
(without finite-dimensionality assumptions). -/
theorem contDiff_expSqDistKernel_uncurry (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ expSqDistKernel c p.1 p.2) := by
  have heq : (fun p : V × V ↦ expSqDistKernel c p.1 p.2) =
      fun p : V × V ↦ Real.exp (-c * ⟪p.1 - p.2, p.1 - p.2⟫_ℝ) := by
    ext p
    rw [expSqDistKernel_def, real_inner_self_eq_norm_sq]
  rw [heq]
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  exact Real.contDiff_exp.comp (contDiff_const.mul (hsub.inner ℝ hsub))

/-- Right-argument $C^\infty$ smoothness of `y ↦ expSqDistKernel c x y` on any real inner-product
space. -/
theorem contDiff_expSqDistKernel_right (c : ℝ) (x : V) :
    ContDiff ℝ (⊤ : ℕ∞) (expSqDistKernel c x) :=
  (contDiff_expSqDistKernel_uncurry c).comp (contDiff_const.prodMk contDiff_id)

/-- Left-argument $C^\infty$ smoothness of `x ↦ expSqDistKernel c x y` on any real inner-product
space. -/
theorem contDiff_expSqDistKernel_left (c : ℝ) (y : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : V ↦ expSqDistKernel c x y) :=
  (contDiff_expSqDistKernel_uncurry c).comp (contDiff_id.prodMk contDiff_const)

/-- Joint $C^\infty$ smoothness of `(x, y) ↦ gaussianLengthScaleKernel γ x y` on any real
inner-product space (without finite-dimensionality assumptions). -/
theorem contDiff_gaussianLengthScaleKernel_uncurry (γ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ gaussianLengthScaleKernel γ p.1 p.2) := by
  simp_rw [gaussianLengthScaleKernel_eq_expSqDistKernel]
  exact contDiff_expSqDistKernel_uncurry (1 / (2 * γ))

/-- Right-argument $C^\infty$ smoothness of `y ↦ gaussianLengthScaleKernel γ x y` on any real
inner-product space. -/
theorem contDiff_gaussianLengthScaleKernel_right (γ : ℝ) (x : V) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianLengthScaleKernel γ x) :=
  (contDiff_gaussianLengthScaleKernel_uncurry γ).comp (contDiff_const.prodMk contDiff_id)

/-- Left-argument $C^\infty$ smoothness of `x ↦ gaussianLengthScaleKernel γ x y` on any real
inner-product space. -/
theorem contDiff_gaussianLengthScaleKernel_left (γ : ℝ) (y : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : V ↦ gaussianLengthScaleKernel γ x y) :=
  (contDiff_gaussianLengthScaleKernel_uncurry γ).comp (contDiff_id.prodMk contDiff_const)

end ContDiff

/-! ### Positive semidefiniteness via Schoenberg's exponential theorem -/

section PosSemidef

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `0 ≤ c`, `RKHS.expSqDistKernel c` is positive semidefinite on any real pre-inner-product
space. -/
theorem posSemidef_expSqDistKernel {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (expSqDistKernel (V := V) c) := by
  have hpsd :=
    (TauCeti.isConditionallyNegDef_norm_sub_sq (V := V)).posSemidef_real_exp_of_nonneg hc
  have heq : (fun x y : V ↦ Real.exp (-(c * ‖x - y‖ ^ 2))) = expSqDistKernel (V := V) c := by
    ext x y
    rw [expSqDistKernel_def, neg_mul]
  exact heq ▸ hpsd

/-- For `0 < γ`, `RKHS.gaussianLengthScaleKernel γ` is positive semidefinite on any real
pre-inner-product space. -/
theorem posSemidef_gaussianLengthScaleKernel {γ : ℝ} (hγ : 0 < γ) :
    Matrix.PosSemidef (gaussianLengthScaleKernel (V := V) γ) := by
  have heq : gaussianLengthScaleKernel (V := V) γ = expSqDistKernel (V := V) (1 / (2 * γ)) := by
    ext x y
    exact gaussianLengthScaleKernel_eq_expSqDistKernel γ x y
  rw [heq]
  exact posSemidef_expSqDistKernel (by positivity)

end PosSemidef

/-! ### Infinite-dimensional strict positive definiteness via finite-span Wendland reduction -/

section StrictPosDef

private lemma integrable_exp_neg_mul_norm_sq_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : E ↦ Real.exp (-c * ‖u‖ ^ 2)) volume := by
  let d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  have hpi : Integrable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-c * (v i) ^ 2)) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hc
  have hpi_sum : Integrable (fun v : Fin d → ℝ ↦ Real.exp (-c * ∑ i : Fin d, (v i) ^ 2)) volume :=
    hpi.congr <| Filter.Eventually.of_forall fun v ↦ by
      dsimp only
      rw [← Real.exp_sum, Finset.mul_sum]
  let e₁ : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have heuc_mp : MeasurePreserving e₁ volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have heuc : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖y‖ ^ 2)) volume := by
    have hcomp := (heuc_mp.integrable_comp_emb e₁.measurableEmbedding).mpr hpi_sum
    refine hcomp.congr <| Filter.Eventually.of_forall fun y ↦ ?_
    simp only [Function.comp_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  have hb_mp : MeasurePreserving b.measurableEquiv volume volume :=
    b.measurePreserving_measurableEquiv
  have hE := (hb_mp.integrable_comp_emb b.measurableEquiv.measurableEmbedding).mpr heuc
  refine hE.congr <| Filter.Eventually.of_forall fun u ↦ ?_
  have hnorm : ‖b.measurableEquiv u‖ = ‖u‖ := b.repr.norm_map u
  simp only [Function.comp_def, hnorm]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Micchelli--Schoenberg Gaussian strict positive-definiteness theorem.** For every `c > 0`,
`RKHS.expSqDistKernel c` is strictly positive definite on any real inner-product space `V` (without
finite-dimensionality or completeness hypotheses). -/
theorem isStrictlyPosDef_expSqDistKernel {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDef (expSqDistKernel (V := V) c) := by
  refine Matrix.isStrictlyPosDef_iff.mpr ⟨isHermitian_expSqDistKernel c, fun n x hx ↦ ?_⟩
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let F : W → ℂ := fun u ↦ (Real.exp (-c * ‖u‖ ^ 2) : ℂ)
  have hF_sub : (fun u v : W ↦ F (u - v)) =
      fun u v : W ↦ (expSqDistKernel (V := W) c u v : ℂ) := by
    ext u v
    simp [F, expSqDistKernel_def]
  have hF_pd : TauCeti.IsPositiveDefiniteSub F := by
    refine TauCeti.IsPositiveDefiniteSub.of_posSemidef ?_
    rw [hF_sub]
    exact Matrix.posSemidef_ofReal_iff.mpr (posSemidef_expSqDistKernel hc.le)
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp <|
      Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hF_int : Integrable F volume :=
    (integrable_exp_neg_mul_norm_sq_of_finiteDimensional hc).ofReal
  have hF_ne : ∃ u : W, F u ≠ 0 := ⟨0, by simp [F]⟩
  have hstrict_C : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    hF_pd.isStrictlyPositiveDefiniteSub_of_integrable hF_cont hF_int hF_ne
  have hstrict_W : Matrix.IsStrictlyPosDef (expSqDistKernel (V := W) c) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
      (hF_sub ▸ TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hstrict_C)
  let xW : Fin n → W := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hxW : Function.Injective xW := fun i j hij ↦ hx (congrArg Subtype.val hij)
  have hpos_W := (Matrix.isStrictlyPosDef_iff.mp hstrict_W).2 n xW hxW
  have hmat_eq : (Matrix.of fun i j : Fin n ↦ expSqDistKernel c (xW i) (xW j)) =
      Matrix.of fun i j : Fin n ↦ expSqDistKernel c (x i) (x j) := by
    ext i j
    simp [xW, expSqDistKernel_def]
  exact hmat_eq ▸ hpos_W

/-- For every `γ > 0`, the length-scale Gaussian kernel `RKHS.gaussianLengthScaleKernel γ` is
strictly positive definite on any real inner-product space `V`. -/
theorem isStrictlyPosDef_gaussianLengthScaleKernel {γ : ℝ} (hγ : 0 < γ) :
    Matrix.IsStrictlyPosDef (gaussianLengthScaleKernel (V := V) γ) := by
  have heq : gaussianLengthScaleKernel (V := V) γ = expSqDistKernel (V := V) (1 / (2 * γ)) := by
    ext x y
    exact gaussianLengthScaleKernel_eq_expSqDistKernel γ x y
  rw [heq]
  exact isStrictlyPosDef_expSqDistKernel (by positivity)

/-- Complex-lifted strict positive definiteness of `(x, y) ↦ (expSqDistKernel c x y : ℂ)` for
`c > 0` on any real inner-product space `V`. -/
theorem isStrictlyPosDef_ofReal_expSqDistKernel {c : ℝ} (hc : 0 < c) :
    Matrix.IsStrictlyPosDef (fun x y : V ↦ (expSqDistKernel c x y : ℂ)) :=
  Matrix.isStrictlyPosDef_ofReal_iff.mpr (isStrictlyPosDef_expSqDistKernel hc)

/-- Complex-lifted strict positive definiteness of
`(x, y) ↦ (gaussianLengthScaleKernel γ x y : ℂ)` for `γ > 0` on any real inner-product space `V`.
-/
theorem isStrictlyPosDef_ofReal_gaussianLengthScaleKernel {γ : ℝ} (hγ : 0 < γ) :
    Matrix.IsStrictlyPosDef (fun x y : V ↦ (gaussianLengthScaleKernel γ x y : ℂ)) :=
  Matrix.isStrictlyPosDef_ofReal_iff.mpr (isStrictlyPosDef_gaussianLengthScaleKernel hγ)

end StrictPosDef

/-! ### Nodal Gram matrix invertibility and minimum-norm RKHS interpolation -/

section GramAndInterpolation

/-- Nodal Gaussian Gram matrix `(i, j) ↦ gaussianLengthScaleKernel γ (x i) (x j)` associated
with a point configuration `x : ι → V`. -/
noncomputable def gaussianGramMatrix {V ι : Type*} [SeminormedAddCommGroup V]
    (γ : ℝ) (x : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ gaussianLengthScaleKernel γ (x i) (x j)

/-- Definitional formula for `RKHS.gaussianGramMatrix`. -/
theorem gaussianGramMatrix_def {V ι : Type*} [SeminormedAddCommGroup V] (γ : ℝ) (x : ι → V) :
    gaussianGramMatrix γ x = Matrix.of fun i j ↦ gaussianLengthScaleKernel γ (x i) (x j) := by
  rfl

/-- Entrywise evaluation of `RKHS.gaussianGramMatrix`. -/
@[simp, grind =]
theorem gaussianGramMatrix_apply {V ι : Type*} [SeminormedAddCommGroup V]
    (γ : ℝ) (x : ι → V) (i j : ι) :
    gaussianGramMatrix γ x i j = gaussianLengthScaleKernel γ (x i) (x j) := by
  rfl

/-- Symmetry of `RKHS.gaussianGramMatrix`. -/
theorem isSymm_gaussianGramMatrix {V ι : Type*} [SeminormedAddCommGroup V] (γ : ℝ) (x : ι → V) :
    (gaussianGramMatrix γ x).IsSymm :=
  Matrix.ext fun i j ↦ gaussianLengthScaleKernel_symm γ (x j) (x i)

section StrictGram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `γ > 0` and any finite injective configuration `x : ι → V`, `RKHS.gaussianGramMatrix γ x`
is positive definite. -/
theorem posDef_gaussianGramMatrix {ι : Type*} [Finite ι] {γ : ℝ} (hγ : 0 < γ)
    {x : ι → V} (hx : Function.Injective x) :
    (gaussianGramMatrix γ x).PosDef :=
  (isStrictlyPosDef_gaussianLengthScaleKernel hγ).posDef_submatrix hx

/-- For `γ > 0` and any finite injective configuration `x : ι → V`, `RKHS.gaussianGramMatrix γ x`
is invertible (`IsUnit`). -/
theorem isUnit_gaussianGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ)
    {x : ι → V} (hx : Function.Injective x) :
    IsUnit (gaussianGramMatrix γ x) :=
  (isStrictlyPosDef_gaussianLengthScaleKernel hγ).isUnit_submatrix hx

/-- For `γ > 0` and any finite injective configuration `x : ι → V`, `RKHS.gaussianGramMatrix γ x`
has strictly positive determinant. -/
theorem det_gaussianGramMatrix_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ)
    {x : ι → V} (hx : Function.Injective x) :
    0 < (gaussianGramMatrix γ x).det :=
  (isStrictlyPosDef_gaussianLengthScaleKernel hγ).det_submatrix_pos hx

end StrictGram

/-- For any strictly positive-definite real kernel `K : X → X → ℝ` and finite injective point
configuration `x : ι → X`, every target vector `z : ι → ℝ` admits a unique coefficient vector
`α : ι → ℝ` solving `(Matrix.of fun i j ↦ K (x i) (x j)) *ᵥ α = z`. -/
theorem existsUnique_mulVec_of_isStrictlyPosDef {X ι : Type*} [Fintype ι] {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {x : ι → X} (hx : Function.Injective x) (z : ι → ℝ) :
    ∃! α : ι → ℝ, (Matrix.of fun i j : ι ↦ K (x i) (x j)) *ᵥ α = z := by
  classical
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ K (x i) (x j)
  let u : (Matrix ι ι ℝ)ˣ := (hK.isUnit_submatrix hx).unit
  have hu : (u : Matrix ι ι ℝ) = G := IsUnit.unit_spec _
  let B : Matrix ι ι ℝ := ↑u⁻¹
  have hGB : G * B = 1 := by rw [← hu]; exact u.mul_inv
  have hBG : B * G = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨B *ᵥ z, ?_, fun α' hα' ↦ ?_⟩
  · change G *ᵥ (B *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, hGB, Matrix.one_mulVec]
  · calc α' = 1 *ᵥ α' := (Matrix.one_mulVec α').symm
      _ = (B * G) *ᵥ α' := by rw [hBG]
      _ = B *ᵥ (G *ᵥ α') := (Matrix.mulVec_mulVec α' B G).symm
      _ = B *ᵥ z := by rw [hα']

/-- **Unique scattered-data Gaussian kernel interpolation.** On any real inner-product space `V`,
for `γ > 0`, finite injective nodes `x : ι → V`, and target values `z : ι → ℝ`, there exists a
unique weight vector `α : ι → ℝ` such that
`∑ j, α j * gaussianLengthScaleKernel γ (x i) (x j) = z i` for every `i : ι`. -/
theorem existsUnique_gaussianLengthScaleKernel_interpolant {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] {γ : ℝ} (hγ : 0 < γ) {x : ι → V}
    (hx : Function.Injective x) (z : ι → ℝ) :
    ∃! α : ι → ℝ,
      ∀ i : ι, (∑ j : ι, α j * gaussianLengthScaleKernel γ (x i) (x j)) = z i := by
  have heq : ∀ α : ι → ℝ,
      (∀ i : ι, (∑ j : ι, α j * gaussianLengthScaleKernel γ (x i) (x j)) = z i) ↔
        (Matrix.of fun i j : ι ↦ gaussianLengthScaleKernel γ (x i) (x j)) *ᵥ α = z :=
    fun α ↦ by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [show (∑ j : ι, α j * gaussianLengthScaleKernel γ (x i) (x j)) =
      ∑ j : ι, gaussianLengthScaleKernel γ (x i) (x j) * α j from
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  simpa only [heq] using
    existsUnique_mulVec_of_isStrictlyPosDef (isStrictlyPosDef_gaussianLengthScaleKernel hγ) hx z

/-- In any real scalar reproducing kernel Hilbert space `H` with reproducing kernel `K`
(`∀ x y, RKHS.kernel H x y 1 = K x y`), if `α : ι → ℝ` solves the nodal Gram system
`(Matrix.of fun i j ↦ K (x i) (x j)) *ᵥ α = z`, then `f_star = ∑ j, α j • RKHS.kerFun H (x j) 1`
interpolates `z` along `x`, has squared norm `∑ i, ∑ j, α i * α j * K (x i) (x j)`, and is the
unique minimum-norm interpolant in `H`. -/
theorem rkhs_minNorm_interpolant_of_mulVec_eq {X H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H] [Fintype ι] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) {x : ι → X} {z α : ι → ℝ}
    (hα : (Matrix.of fun i j : ι ↦ K (x i) (x j)) *ᵥ α = z) :
    let f_star : H := ∑ j : ι, α j • RKHS.kerFun H (x j) 1
    (∀ i : ι, f_star (x i) = z i) ∧
      ‖f_star‖ ^ 2 = (∑ i : ι, ∑ j : ι, α i * α j * K (x i) (x j)) ∧
      ∀ f : H, (∀ i : ι, f (x i) = z i) →
        ‖f_star‖ ≤ ‖f‖ ∧ (‖f_star‖ = ‖f‖ ↔ f = f_star) := by
  let f_star : H := ∑ j : ι, α j • RKHS.kerFun H (x j) 1
  have hinner_ker (u v : X) : ⟪RKHS.kerFun H u 1, RKHS.kerFun H v 1⟫_ℝ = K u v :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2 u v
  have hinterp (i : ι) : f_star (x i) = z i := by
    have hcoe : (f_star : X → ℝ) = ∑ j : ι, ⇑(α j • RKHS.kerFun H (x j) 1) := by
      simpa only [RKHS.coeCLM_apply] using map_sum (RKHS.coeCLM ℝ (H := H))
        (fun j : ι ↦ α j • RKHS.kerFun H (x j) 1) Finset.univ
    calc f_star (x i)
        = ∑ j : ι, α j * (RKHS.kerFun H (x j) 1 (x i)) := by
          rw [hcoe, Finset.sum_apply]
          simp [RKHS.coe_smul, Pi.smul_apply]
      _ = ∑ j : ι, K (x i) (x j) * α j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [RKHS.kerFun_apply, hker (x i) (x j), mul_comm]
      _ = ((Matrix.of fun i' j' : ι ↦ K (x i') (x j')) *ᵥ α) i := rfl
      _ = z i := congrFun hα i
  have hnorm_sq : ‖f_star‖ ^ 2 = ∑ i : ι, ∑ j : ι, α i * α j * K (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, hinner_ker, mul_assoc]
  refine ⟨hinterp, hnorm_sq, fun f hf ↦ ?_⟩
  have horth : ⟪f_star, f - f_star⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, RKHS.kerFun_inner]
    simp [hf j, hinterp j]
  have hpyth : ‖f‖ ^ 2 = ‖f_star‖ ^ 2 + ‖f - f_star‖ ^ 2 := by
    calc ‖f‖ ^ 2 = ‖f_star + (f - f_star)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖f_star‖ ^ 2 + ‖f - f_star‖ ^ 2 := by
        simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hle : ‖f_star‖ ≤ ‖f‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith [sq_nonneg ‖f - f_star‖]
  refine ⟨hle, ⟨fun h_eq ↦ ?_, fun h_eq ↦ h_eq ▸ rfl⟩⟩
  have hdiff_sq : ‖f - f_star‖ ^ 2 = 0 := by linarith [congrArg (· ^ 2) h_eq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- **RKHS minimum-norm interpolation under strict positive definiteness.** Let `H` be a real
scalar reproducing kernel Hilbert space whose kernel `K : X → X → ℝ`
(`∀ x y, RKHS.kernel H x y 1 = K x y`) is strictly positive definite, let `x : ι → X` be injective
on a finite index type `ι`, and let `z : ι → ℝ`. Then there exists a unique coefficient vector
`α : ι → ℝ` solving `(Matrix.of fun i j ↦ K (x i) (x j)) *ᵥ α = z`, and
`f_star = ∑ j, α j • RKHS.kerFun H (x j) 1` satisfies:
1. `∀ i, f_star (x i) = z i`;
2. `‖f_star‖ ^ 2 = ∑ i, ∑ j, α i * α j * K (x i) (x j)`;
3. for every `f : H` with `∀ i, f (x i) = z i`, `‖f_star‖ ≤ ‖f‖`, with equality iff `f = f_star`.
-/
theorem existsUnique_rkhs_minNorm_interpolant_of_isStrictlyPosDef {X H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] [CompleteSpace H] [Fintype ι]
    {K : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y)
    (hK : Matrix.IsStrictlyPosDef K) {x : ι → X} (hx : Function.Injective x) (z : ι → ℝ) :
    ∃! α : ι → ℝ,
      (Matrix.of fun i j : ι ↦ K (x i) (x j)) *ᵥ α = z ∧
        (∀ i : ι, (∑ j : ι, α j • RKHS.kerFun H (x j) 1) (x i) = z i) ∧
        ‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ ^ 2 =
          (∑ i : ι, ∑ j : ι, α i * α j * K (x i) (x j)) ∧
        ∀ f : H, (∀ i : ι, f (x i) = z i) →
          ‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ ≤ ‖f‖ ∧
            (‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ = ‖f‖ ↔
              f = ∑ j : ι, α j • RKHS.kerFun H (x j) 1) := by
  obtain ⟨α, hα, huniq⟩ := existsUnique_mulVec_of_isStrictlyPosDef hK hx z
  exact ⟨α, ⟨hα, rkhs_minNorm_interpolant_of_mulVec_eq hker hα⟩, fun α' hα' ↦ huniq α' hα'.1⟩

/-- Specialization of `existsUnique_rkhs_minNorm_interpolant_of_isStrictlyPosDef` to any real
scalar RKHS realizing `RKHS.gaussianLengthScaleKernel γ` (`γ > 0`) on a real inner-product space
`V`. -/
theorem existsUnique_gaussianLengthScaleKernel_rkhs_minNorm_interpolant {V H ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H V ℝ] [CompleteSpace H] [Fintype ι] {γ : ℝ} (hγ : 0 < γ)
    (hker : ∀ x y : V, RKHS.kernel H x y 1 = gaussianLengthScaleKernel γ x y) {x : ι → V}
    (hx : Function.Injective x) (z : ι → ℝ) :
    ∃! α : ι → ℝ,
      gaussianGramMatrix γ x *ᵥ α = z ∧
        (∀ i : ι, (∑ j : ι, α j • RKHS.kerFun H (x j) 1) (x i) = z i) ∧
        ‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ ^ 2 =
          (∑ i : ι, ∑ j : ι, α i * α j * gaussianLengthScaleKernel γ (x i) (x j)) ∧
        ∀ f : H, (∀ i : ι, f (x i) = z i) →
          ‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ ≤ ‖f‖ ∧
            (‖∑ j : ι, α j • RKHS.kerFun H (x j) 1‖ = ‖f‖ ↔
              f = ∑ j : ι, α j • RKHS.kerFun H (x j) 1) :=
  existsUnique_rkhs_minNorm_interpolant_of_isStrictlyPosDef hker
    (isStrictlyPosDef_gaussianLengthScaleKernel hγ) hx z

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: the unit-rate Gaussian kernel
`(x, y) ↦ exp (-‖x - y‖ ^ 2)` is strictly positive definite on $\mathbb{R}^2$. -/
theorem isStrictlyPosDef_expSqDistKernel_one_euclideanFinTwo :
    Matrix.IsStrictlyPosDef (expSqDistKernel (V := EuclideanSpace ℝ (Fin 2)) 1) :=
  isStrictlyPosDef_expSqDistKernel one_pos

end GramAndInterpolation

end RKHS

/-! ### Non-constant singular-spectrum Fourier-character sharpness -/

namespace RKHS

section FourierAtomSharpness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma fourierAtom_inv_norm_sq_smul_eq_one {ξ : V} (hξ : ξ ≠ 0) :
    TauCeti.fourierAtom ((‖ξ‖ ^ 2)⁻¹ • ξ) ξ = 1 := by
  have hnorm_sq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hinner : ⟪ξ, (‖ξ‖ ^ 2)⁻¹ • ξ⟫_ℝ = 1 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hnorm_sq]
  rw [TauCeti.fourierAtom_apply, hinner]
  have hexp : (-2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma fourierAtom_neg_inv_norm_sq_smul_eq_one {ξ : V} (hξ : ξ ≠ 0) :
    TauCeti.fourierAtom (-((‖ξ‖ ^ 2)⁻¹ • ξ)) ξ = 1 := by
  have hnorm_sq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hinner : ⟪ξ, -((‖ξ‖ ^ 2)⁻¹ • ξ)⟫_ℝ = -1 := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ hnorm_sq]
  rw [TauCeti.fourierAtom_apply, hinner]
  have hexp : (-2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_two_pi_mul_I]

private lemma fourierAtom_half_inv_norm_sq_smul_eq_neg_one {ξ : V} (hξ : ξ ≠ 0) :
    TauCeti.fourierAtom ((2⁻¹ * (‖ξ‖ ^ 2)⁻¹) • ξ) ξ = -1 := by
  have hnorm_sq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hinner : ⟪ξ, (2⁻¹ * (‖ξ‖ ^ 2)⁻¹) • ξ⟫_ℝ = 2⁻¹ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc, inv_mul_cancel₀ hnorm_sq,
      mul_one]
  rw [TauCeti.fourierAtom_apply, hinner]
  have hexp : (-2 * (Real.pi : ℂ) * Complex.I * ((2⁻¹ : ℝ) : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- **Singular-spectrum plane-wave sharpness.** On any real inner-product space `V`, for every
nonzero frequency `ξ ≠ 0`, the plane-wave character `v ↦ TauCeti.fourierAtom v ξ` is *not* strictly
difference-positive-definite: the two-point configuration `x 0 = 0`, `x 1 = (‖ξ‖ ^ 2)⁻¹ • ξ` has
singular Gram matrix annihilating `![1, -1]`. -/
theorem not_isStrictlyPositiveDefiniteSub_fourierAtom_of_ne_zero {ξ : V} (hξ : ξ ≠ 0) :
    ¬ TauCeti.IsStrictlyPositiveDefiniteSub (fun v : V ↦ TauCeti.fourierAtom v ξ) := by
  intro hstrict
  have hnorm_sq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hx₁_ne : (‖ξ‖ ^ 2)⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero hnorm_sq) hξ
  have hinj : Function.Injective ![0, (‖ξ‖ ^ 2)⁻¹ • ξ] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hx₁_ne.symm | exact absurd hij hx₁_ne
  have hc_ne : (![(1 : ℂ), -1] : Fin 2 → ℂ) ≠ 0 := fun hc ↦ one_ne_zero (congrFun hc 0)
  have hpos := (TauCeti.isStrictlyPositiveDefiniteSub_iff_sum_pos.mp hstrict).2 2
    ![0, (‖ξ‖ ^ 2)⁻¹ • ξ] hinj ![1, -1] hc_ne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_sub,
    sub_zero, TauCeti.fourierAtom_zero_left, fourierAtom_inv_norm_sq_smul_eq_one hξ,
    fourierAtom_neg_inv_norm_sq_smul_eq_one hξ, map_one, map_neg] at hpos
  have hzero : ((1 : ℂ) * 1 * 1 + 1 * 1 * (-1)) + ((-1) * 1 * 1 + (-1) * 1 * (-1)) = 0 := by ring
  exact lt_irrefl (0 : ℂ) (hzero ▸ hpos)

/-- Full sharpness package for nonzero plane-wave characters `v ↦ TauCeti.fourierAtom v ξ`
(`ξ ≠ 0`) on any real inner-product space `V`: the character is smooth (`ContDiff ℝ ⊤`), unit-norm
bounded (`‖TauCeti.fourierAtom v ξ‖ = 1`), non-constant, and difference-positive-definite, yet
fails strict difference-positive-definiteness. -/
theorem fourierAtom_strictPosDef_sharpness_of_ne_zero {ξ : V} (hξ : ξ ≠ 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : V ↦ TauCeti.fourierAtom v ξ) ∧
      (∀ v : V, ‖TauCeti.fourierAtom v ξ‖ = 1) ∧
      (∃ v : V, TauCeti.fourierAtom v ξ ≠ TauCeti.fourierAtom 0 ξ) ∧
      TauCeti.IsPositiveDefiniteSub (fun v : V ↦ TauCeti.fourierAtom v ξ) ∧
      ¬ TauCeti.IsStrictlyPositiveDefiniteSub (fun v : V ↦ TauCeti.fourierAtom v ξ) := by
  have hsymm_fun : (fun v : V ↦ TauCeti.fourierAtom v ξ) = TauCeti.fourierAtom ξ := by
    ext v
    rw [TauCeti.fourierAtom_apply, TauCeti.fourierAtom_apply, real_inner_comm]
  refine ⟨hsymm_fun ▸ TauCeti.contDiff_fourierAtom ξ, fun v ↦ TauCeti.norm_fourierAtom v ξ,
    ⟨(2⁻¹ * (‖ξ‖ ^ 2)⁻¹) • ξ, ?_⟩,
    (TauCeti.continuous_and_isPositiveDefiniteSub_fourierAtom ξ).2,
    not_isStrictlyPositiveDefiniteSub_fourierAtom_of_ne_zero hξ⟩
  rw [fourierAtom_half_inv_norm_sq_smul_eq_neg_one hξ, TauCeti.fourierAtom_zero_left]
  norm_num

/-- Plane-wave sharpness on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`): for every nonzero
frequency `ξ ≠ 0`, `v ↦ TauCeti.fourierAtom v ξ` is not strictly difference-positive-definite. -/
theorem not_isStrictlyPositiveDefiniteSub_fourierAtom_euclideanFinTwo
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ¬ TauCeti.IsStrictlyPositiveDefiniteSub
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.fourierAtom v ξ) :=
  not_isStrictlyPositiveDefiniteSub_fourierAtom_of_ne_zero hξ

/-- Complete singular-spectrum sharpness witness on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`):
for every `ξ ≠ 0`, `v ↦ TauCeti.fourierAtom v ξ` is smooth, unit-norm bounded, non-constant, and
difference-positive-definite, yet not strictly difference-positive-definite. -/
theorem fourierAtom_strictPosDef_sharpness_euclideanFinTwo
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.fourierAtom v ξ) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖TauCeti.fourierAtom v ξ‖ = 1) ∧
      (∃ v : EuclideanSpace ℝ (Fin 2), TauCeti.fourierAtom v ξ ≠ TauCeti.fourierAtom 0 ξ) ∧
      TauCeti.IsPositiveDefiniteSub (fun v : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.fourierAtom v ξ) ∧
      ¬ TauCeti.IsStrictlyPositiveDefiniteSub
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.fourierAtom v ξ) :=
  fourierAtom_strictPosDef_sharpness_of_ne_zero hξ

end FourierAtomSharpness

end RKHS
