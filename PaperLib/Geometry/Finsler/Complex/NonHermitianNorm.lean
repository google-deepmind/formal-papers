module

public import PaperLib.Geometry.Finsler.Complex.Metric
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Explicit Non-Hermitian Strongly Pseudoconvex Complex Minkowski Norms

Construction and verification of an explicit smooth strongly pseudoconvex complex Minkowski norm on
any complex normed space of complex dimension at least `2` equipped with a finite basis
`b : Module.Basis (Fin (n + 2)) ℂ E`, defined as the square root of the homogeneous rational
perturbation

`G_b(u) = (∑ k, |u^k|²) + (1 / 20) * |u^0|² |u^1|² / (∑ k, |u^k|²)`.

We prove that `nonHermitianRationalNorm b` satisfies `ComplexFinsler.IsComplexMinkowskiNorm` while
violating the parallelogram identity on `b 0` and `b 1` (hence arising from no real or complex
inner product), and construct the translation-invariant complex Finsler metric associated to any
complex Minkowski norm on a complex normed space. All results are proved under standard Lean axioms.

## Main declarations

- **Homogeneous rational squared norm**: `ComplexFinsler.nonHermitianRationalSq`,
  `ComplexFinsler.nonHermitianRationalSq_zero`, `ComplexFinsler.nonHermitianRationalSq_smul`,
  `ComplexFinsler.nonHermitianRationalSq_nonneg`,
  `ComplexFinsler.nonHermitianRationalSq_pos_of_ne_zero`,
  `ComplexFinsler.nonHermitianRationalSq_eq_zero_iff`,
  `ComplexFinsler.contDiffOn_nonHermitianRationalSq`,
  `ComplexFinsler.continuous_nonHermitianRationalSq`,
  `ComplexFinsler.isStrictlyPlurisubharmonicAt_nonHermitianRationalSq`.
- **Non-Hermitian complex Minkowski norm**: `ComplexFinsler.nonHermitianRationalNorm`,
  `ComplexFinsler.nonHermitianRationalNorm_zero`, `ComplexFinsler.nonHermitianRationalNorm_nonneg`,
  `ComplexFinsler.nonHermitianRationalNorm_eq_zero_iff`,
  `ComplexFinsler.nonHermitianRationalNorm_pos_of_ne_zero`,
  `ComplexFinsler.nonHermitianRationalNorm_smul`, `ComplexFinsler.nonHermitianRationalNorm_sq`,
  `ComplexFinsler.isComplexMinkowskiNorm_nonHermitianRationalNorm`.
- **Failure of the parallelogram law**: `ComplexFinsler.nonHermitianRationalNorm_parallelogram_ne`,
  `ComplexFinsler.not_forall_parallelogram_nonHermitianRationalNorm`,
  `ComplexFinsler.not_exists_norm_eq_of_inner`,
  `ComplexFinsler.not_exists_innerProductSpaceCore_norm_eq`.
- **Translation-invariant complex Finsler metrics**: `ComplexFinsler.constantComplexFinslerMetric`,
  `ComplexFinsler.isComplexFinslerMetric_constantComplexFinslerMetric`,
  `ComplexFinsler.isComplexFinslerMetric_constant_nonHermitianRationalNorm`.

## Source correspondence

- S. Kobayashi, *Negative vector bundles and complex Finsler structures*, Nagoya Math. J. 57
  (1975), 153–185.
- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Section 2.1).

## References

* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Complex ComplexConjugate Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace ComplexFinsler

/-! ### 1. Rational Perturbation of the Standard Coordinate Squared Norm -/

section NonHermitianMinkowskiAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}

/-- Homogeneous rational perturbation of the coordinate Hermitian squared norm with respect to a
basis `b : Module.Basis (Fin (n + 2)) ℂ E`, given by
`(∑ k, |u^k|²) + (1 / 20) * (|u^0|² * |u^1|²) / (∑ k, |u^k|²)`. -/
noncomputable def nonHermitianRationalSq (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) : ℝ :=
  (∑ k : Fin (n + 2), Complex.normSq (b.repr u k)) +
    (1 / 20 : ℝ) * (Complex.normSq (b.repr u 0) * Complex.normSq (b.repr u 1)) /
      (∑ k : Fin (n + 2), Complex.normSq (b.repr u k))

theorem nonHermitianRationalSq_def (b : Module.Basis (Fin (n + 2)) ℂ E) :
    nonHermitianRationalSq b = fun u ↦
      (∑ k : Fin (n + 2), Complex.normSq (b.repr u k)) +
        (1 / 20 : ℝ) * (Complex.normSq (b.repr u 0) * Complex.normSq (b.repr u 1)) /
          (∑ k : Fin (n + 2), Complex.normSq (b.repr u k)) := rfl

theorem nonHermitianRationalSq_apply (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    nonHermitianRationalSq b u =
      (∑ k : Fin (n + 2), Complex.normSq (b.repr u k)) +
        (1 / 20 : ℝ) * (Complex.normSq (b.repr u 0) * Complex.normSq (b.repr u 1)) /
          (∑ k : Fin (n + 2), Complex.normSq (b.repr u k)) := rfl

@[simp] theorem nonHermitianRationalSq_zero (b : Module.Basis (Fin (n + 2)) ℂ E) :
    nonHermitianRationalSq b 0 = 0 := by
  simp [nonHermitianRationalSq_apply]

/-- Complex quadratic homogeneity of `nonHermitianRationalSq`. -/
theorem nonHermitianRationalSq_smul (b : Module.Basis (Fin (n + 2)) ℂ E) (c : ℂ) (u : E) :
    nonHermitianRationalSq b (c • u) = ‖c‖ ^ 2 * nonHermitianRationalSq b u := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [nonHermitianRationalSq_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, map_mul, ← Finset.mul_sum, Complex.normSq_eq_norm_sq]
    have hpow : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
    set S := ∑ k : Fin (n + 2), ‖b.repr u k‖ ^ 2
    by_cases hS : S = 0
    · simp [hS]
    · field_simp [hpow, hS]

private noncomputable def basisEuclideanLinearEquiv (b : Module.Basis (Fin (n + 2)) ℂ E) :
    E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 2)) :=
  b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin (n + 2) → ℂ)).symm

private theorem basisEuclideanLinearEquiv_apply (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E)
    (k : Fin (n + 2)) : (basisEuclideanLinearEquiv b u).ofLp k = b.repr u k := rfl

private theorem sum_normSq_repr_eq_norm_sq (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    (∑ k : Fin (n + 2), Complex.normSq (b.repr u k)) = ‖basisEuclideanLinearEquiv b u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, basisEuclideanLinearEquiv_apply]

private noncomputable def euclPerturb (z : EuclideanSpace ℂ (Fin (n + 2))) : ℝ :=
  ‖z‖ ^ 2 + (1 / 20 : ℝ) * (‖z 0‖ ^ 2 * ‖z 1‖ ^ 2) / ‖z‖ ^ 2

private theorem nonHermitianRationalSq_eq_euclPerturb (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    nonHermitianRationalSq b u = euclPerturb (basisEuclideanLinearEquiv b u) := by
  rw [nonHermitianRationalSq_apply, sum_normSq_repr_eq_norm_sq, euclPerturb,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, basisEuclideanLinearEquiv_apply,
    basisEuclideanLinearEquiv_apply]

private theorem norm_sq_le_euclPerturb (z : EuclideanSpace ℂ (Fin (n + 2))) :
    ‖z‖ ^ 2 ≤ euclPerturb z := by
  unfold euclPerturb
  have hpos : 0 ≤ (1 / 20 : ℝ) * (‖z 0‖ ^ 2 * ‖z 1‖ ^ 2) / ‖z‖ ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
  linarith

private theorem euclPerturb_le_mul_norm_sq (z : EuclideanSpace ℂ (Fin (n + 2))) :
    euclPerturb z ≤ (21 / 20 : ℝ) * ‖z‖ ^ 2 := by
  unfold euclPerturb
  by_cases hz : z = 0
  · subst hz; simp
  · have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have h0 : ‖z 0‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z 0) 2
    have h1 : ‖z 1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z 1) 2
    have hprod : ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖z‖ ^ 2 :=
      mul_le_mul h0 h1 (sq_nonneg _) (sq_nonneg _)
    have hdiv : (‖z 0‖ ^ 2 * ‖z 1‖ ^ 2) / ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      (div_le_iff₀ hz2).mpr hprod
    rw [mul_div_assoc]
    linarith

/-- Nonnegativity of `nonHermitianRationalSq`. -/
theorem nonHermitianRationalSq_nonneg (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    0 ≤ nonHermitianRationalSq b u := by
  rw [nonHermitianRationalSq_eq_euclPerturb]
  exact (sq_nonneg _).trans (norm_sq_le_euclPerturb _)

/-- Strict positivity of `nonHermitianRationalSq` away from `0`. -/
theorem nonHermitianRationalSq_pos_of_ne_zero (b : Module.Basis (Fin (n + 2)) ℂ E) {u : E}
    (hu : u ≠ 0) : 0 < nonHermitianRationalSq b u := by
  rw [nonHermitianRationalSq_eq_euclPerturb]
  have heu : basisEuclideanLinearEquiv b u ≠ 0 :=
    (basisEuclideanLinearEquiv b).map_ne_zero_iff.mpr hu
  exact (sq_pos_of_pos (norm_pos_iff.mpr heu)).trans_le (norm_sq_le_euclPerturb _)

@[simp] theorem nonHermitianRationalSq_eq_zero_iff (b : Module.Basis (Fin (n + 2)) ℂ E) {u : E} :
    nonHermitianRationalSq b u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hu ↦ (nonHermitianRationalSq_pos_of_ne_zero b hu).ne' h,
    fun h ↦ h ▸ nonHermitianRationalSq_zero b⟩

end NonHermitianMinkowskiAlgebraic

section NonHermitianMinkowskiAnalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

private noncomputable def basisEuclideanEquiv (b : Module.Basis (Fin (n + 2)) ℂ E) :
    E ≃L[ℂ] EuclideanSpace ℂ (Fin (n + 2)) :=
  have : FiniteDimensional ℂ E := Module.Finite.of_basis b
  (basisEuclideanLinearEquiv b).toContinuousLinearEquiv

private noncomputable def coordNormSqEucl (k : Fin (n + 2)) (z : EuclideanSpace ℂ (Fin (n + 2))) :
    ℝ := ‖z k‖ ^ 2

private theorem contDiff_coordNormSqEucl (k : Fin (n + 2)) :
    ContDiff ℝ ∞ (coordNormSqEucl (n := n) k) := by
  have h : coordNormSqEucl (n := n) k =
      (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ (EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ := rfl
  rw [h]
  exact (contDiff_norm_sq ℝ).comp ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).contDiff

private theorem contDiffOn_euclPerturb :
    ContDiffOn ℝ ∞ (euclPerturb (n := n)) {z : EuclideanSpace ℂ (Fin (n + 2)) | z ≠ 0} := by
  have hnum : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin (n + 2)) ↦
      (1 / 20 : ℝ) * (coordNormSqEucl 0 z * coordNormSqEucl 1 z)) :=
    contDiff_const.mul ((contDiff_coordNormSqEucl 0).mul (contDiff_coordNormSqEucl 1))
  have hden : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin (n + 2)) ↦ ‖z‖ ^ 2) :=
    contDiff_norm_sq ℝ
  exact hden.contDiffOn.add
    (hnum.contDiffOn.div hden.contDiffOn fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))

/-- Smoothness (`C^∞` over `ℝ`) of `nonHermitianRationalSq` away from `0`. -/
theorem contDiffOn_nonHermitianRationalSq (b : Module.Basis (Fin (n + 2)) ℂ E) :
    ContDiffOn ℝ ∞ (nonHermitianRationalSq b) {u : E | u ≠ 0} := by
  let eR : E →L[ℝ] EuclideanSpace ℂ (Fin (n + 2)) :=
    (basisEuclideanEquiv b).toContinuousLinearMap.restrictScalars ℝ
  have heq : nonHermitianRationalSq b = euclPerturb ∘ eR :=
    funext (nonHermitianRationalSq_eq_euclPerturb b)
  rw [heq]
  exact contDiffOn_euclPerturb.comp eR.contDiff.contDiffOn
    fun u hu ↦ (basisEuclideanEquiv b).map_ne_zero_iff.mpr hu

/-- Continuity of `nonHermitianRationalSq` on all of `E`. -/
theorem continuous_nonHermitianRationalSq (b : Module.Basis (Fin (n + 2)) ℂ E) :
    Continuous (nonHermitianRationalSq b) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [ContinuousAt, nonHermitianRationalSq_zero]
    have hlow : ∀ w : E, 0 ≤ nonHermitianRationalSq b w := nonHermitianRationalSq_nonneg b
    have hhigh : ∀ w : E,
        nonHermitianRationalSq b w ≤ (21 / 20 : ℝ) * ‖basisEuclideanEquiv b w‖ ^ 2 := fun w ↦ by
      rw [nonHermitianRationalSq_eq_euclPerturb]
      exact euclPerturb_le_mul_norm_sq _
    have htend : Tendsto (fun w : E ↦ (21 / 20 : ℝ) * ‖basisEuclideanEquiv b w‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : E ↦ (21 / 20 : ℝ) * ‖basisEuclideanEquiv b w‖ ^ 2) :=
        continuous_const.mul (((basisEuclideanEquiv b).continuous.norm).pow 2)
      simpa using hcont.tendsto 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hlow hhigh
  · exact ((contDiffOn_nonHermitianRationalSq b).continuousOn.continuousAt
      (isOpen_ne.mem_nhds hu))

private theorem extendRCLike_fderiv_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (z v : H) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun w : H ↦ ‖w‖ ^ 2) z) v = 2 * ⟪z, v⟫_ℂ := by
  have heq : (fun w : H ↦ ‖w‖ ^ 2) = fun w ↦ Complex.reCLM ⟪w, w⟫_ℂ := by
    ext w; simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hfd : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2)
      (Complex.reCLM.comp ((fderivInnerCLM ℂ (z, z)).comp
        ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)))) z := by
    rw [heq]
    exact Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).inner (𝕜 := ℂ) (hasFDerivAt_id z))
  rw [StrongDual.extendRCLike_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Complex.reCLM_apply,
    RCLike.I_to_complex, inner_smul_left, inner_smul_right]
  have hsymm : ⟪v, z⟫_ℂ = conj ⟪z, v⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) v z).symm
  rw [hsymm]
  apply Complex.ext <;> simp [-inner_conj_symm, Complex.mul_re, Complex.mul_im] <;> ring

private theorem extendRCLike_fderiv_coordNormSqEucl (k : Fin (n + 2))
    (z v : EuclideanSpace ℂ (Fin (n + 2))) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (coordNormSqEucl k) z) v =
      2 * conj (z k) * v k := by
  let projK : EuclideanSpace ℂ (Fin (n + 2)) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ
  have hfd : fderiv ℝ (coordNormSqEucl k) z =
      (fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) (z k)).comp projK := by
    have hcomp : coordNormSqEucl k = (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ projK := rfl
    rw [hcomp, fderiv_comp z (hasStrictFDerivAt_norm_sq (projK z)).hasFDerivAt.differentiableAt
      projK.differentiableAt, projK.fderiv]
    rfl
  have hprojI : projK ((RCLike.I : ℂ) • v) = (RCLike.I : ℂ) • (v k) := by
    simp [projK, RCLike.I_to_complex]
  rw [StrongDual.extendRCLike_apply, hfd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hprojI]
  have hex := extendRCLike_fderiv_norm_sq (z k) (v k)
  rw [StrongDual.extendRCLike_apply] at hex
  change _ = _ at hex
  rw [show projK v = v k from rfl, hex]
  simp [mul_assoc]
  ring

private theorem leviForm_coordNormSqEucl_self (k : Fin (n + 2))
    (z v : EuclideanSpace ℂ (Fin (n + 2))) :
    TauCeti.leviForm (coordNormSqEucl k) z v v = (‖v k‖ ^ 2 : ℂ) := by
  let projK : EuclideanSpace ℂ (Fin (n + 2)) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) k
  have hcomp : coordNormSqEucl k = (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ projK := rfl
  rw [hcomp, TauCeti.leviForm_comp_apply (contDiff_norm_sq ℝ).contDiffAt
    projK.contDiff.contDiffAt, projK.fderiv, TauCeti.leviForm_norm_sq]
  simp [projK]

private theorem re_cross_term_ge_neg_half_norm_mul (A B : ℂ) :
    -((1 / 2 : ℝ) * (‖A‖ * ‖B‖)) ≤ ((4 : ℂ)⁻¹ * (conj A * B + conj B * A)).re := by
  have hre : ((4 : ℂ)⁻¹ * (conj A * B + conj B * A)).re = (1 / 2 : ℝ) * (conj A * B).re := by
    simp [Complex.mul_re]
    ring
  rw [hre]
  have habs : -|(conj A * B).re| ≤ (conj A * B).re := neg_abs_le _
  have hnorm : ‖conj A * B‖ = ‖A‖ * ‖B‖ := by rw [norm_mul, RCLike.norm_conj]
  linarith [Complex.abs_re_le_norm (conj A * B)]

private theorem iteratedDeriv_two_inv_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ iteratedDeriv 2 (Inv.inv : ℝ → ℝ) s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_inv']
  have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (2 * s / (s ^ 2) ^ 2) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s ^ 1) s := hasDerivAt_pow 2 s
    have h2 := (h1.inv (pow_ne_zero 2 hs.ne')).neg
    convert h2 using 1
    ring
  rw [hd.deriv]
  positivity

private theorem isStrictlyPlurisubharmonicAt_euclPerturb
    {z : EuclideanSpace ℂ (Fin (n + 2))} (hz : z ≠ 0) :
    TauCeti.IsStrictlyPlurisubharmonicAt euclPerturb z := by
  rw [TauCeti.isStrictlyPlurisubharmonicAt_iff]
  intro v hv
  let S : EuclideanSpace ℂ (Fin (n + 2)) → ℝ := fun w ↦ ‖w‖ ^ 2
  let P : EuclideanSpace ℂ (Fin (n + 2)) → ℝ := coordNormSqEucl 0 * coordNormSqEucl 1
  let invS : EuclideanSpace ℂ (Fin (n + 2)) → ℝ := Inv.inv ∘ S
  have hSz_pos : 0 < S z := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hS_cd : ContDiffAt ℝ 2 S z := (contDiff_norm_sq ℝ).contDiffAt
  have hq0_cd : ContDiffAt ℝ 2 (coordNormSqEucl 0) z :=
    (contDiff_coordNormSqEucl 0).contDiffAt.of_le (by simp)
  have hq1_cd : ContDiffAt ℝ 2 (coordNormSqEucl 1) z :=
    (contDiff_coordNormSqEucl 1).contDiffAt.of_le (by simp)
  have hP_cd : ContDiffAt ℝ 2 P z := hq0_cd.mul hq1_cd
  have hinv_cd : ContDiffAt ℝ 2 (Inv.inv : ℝ → ℝ) (S z) := contDiffAt_inv ℝ hSz_pos.ne'
  have hinvS_cd : ContDiffAt ℝ 2 invS z := hinv_cd.comp z hS_cd
  have hsmul_cd : ContDiffAt ℝ 2 ((1 / 20 : ℝ) • (P * invS)) z :=
    (hP_cd.mul hinvS_cd).const_smul (1 / 20 : ℝ)
  have heucl_eq : euclPerturb = S + (1 / 20 : ℝ) • (P * invS) := by
    ext w; simp [euclPerturb, S, P, invS, coordNormSqEucl, div_eq_mul_inv, mul_assoc]
  rw [heucl_eq, TauCeti.leviForm_add hS_cd hsmul_cd]
  simp only [LinearMap.add_apply, Complex.add_re, TauCeti.leviForm_smul, LinearMap.smul_apply,
    smul_eq_mul, Complex.re_ofReal_mul]
  have hLS : (TauCeti.leviForm S z v v).re = ‖v‖ ^ 2 := by
    rw [TauCeti.leviForm_norm_sq]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  -- 1. Nonnegativity of `(leviForm P z v v).re`
  have hLP_nonneg : 0 ≤ (TauCeti.leviForm P z v v).re := by
    have hmul := TauCeti.leviForm_mul_apply hq0_cd hq1_cd v v
    rw [hmul, leviForm_coordNormSqEucl_self, leviForm_coordNormSqEucl_self,
      extendRCLike_fderiv_coordNormSqEucl, extendRCLike_fderiv_coordNormSqEucl]
    have hcross := re_cross_term_ge_neg_half_norm_mul (2 * conj (z 0) * v 0) (2 * conj (z 1) * v 1)
    have hnA : ‖2 * conj (z 0) * v 0‖ = 2 * ‖z 0‖ * ‖v 0‖ := by simp [mul_assoc]
    have hnB : ‖2 * conj (z 1) * v 1‖ = 2 * ‖z 1‖ * ‖v 1‖ := by simp [mul_assoc]
    rw [hnA, hnB] at hcross
    simp only [coordNormSqEucl, Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    nlinarith [sq_nonneg (‖z 0‖ * ‖v 1‖ - ‖z 1‖ * ‖v 0‖)]
  -- 2. Lower bound on `(leviForm invS z v v).re`
  have hLinvS : -((S z ^ 2)⁻¹ * ‖v‖ ^ 2) ≤ (TauCeti.leviForm invS z v v).re := by
    have hle := TauCeti.le_re_leviForm_scalar_comp_apply_self hinv_cd hS_cd
      (iteratedDeriv_two_inv_nonneg hSz_pos) v
    rw [deriv_inv, hLS, neg_mul] at hle
    exact hle
  -- 3. Coordinate norm bounds
  have hz0 : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
  have hz1 : ‖z 1‖ ≤ ‖z‖ := PiLp.norm_apply_le z 1
  have hv0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  -- 4. Bound on `P z * (leviForm invS z v v).re`
  have hPz_le : P z ≤ S z ^ 2 := by
    have h0 : ‖z 0‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz0 2
    have h1 : ‖z 1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz1 2
    simpa [P, S, coordNormSqEucl, sq] using mul_le_mul h0 h1 (sq_nonneg _) (sq_nonneg _)
  have hPz_nonneg : 0 ≤ P z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hterm1 : -‖v‖ ^ 2 ≤ P z * (TauCeti.leviForm invS z v v).re := by
    have h1 : -(P z * ((S z ^ 2)⁻¹ * ‖v‖ ^ 2)) ≤ P z * (TauCeti.leviForm invS z v v).re := by
      linarith [mul_le_mul_of_nonneg_left hLinvS hPz_nonneg]
    have h2 : P z * ((S z ^ 2)⁻¹ * ‖v‖ ^ 2) ≤ S z ^ 2 * ((S z ^ 2)⁻¹ * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hPz_le (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
    have hcancel : S z ^ 2 * ((S z ^ 2)⁻¹ * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp [hSz_pos.ne']
    rw [hcancel] at h2
    linarith
  -- 5. Bound on the first-order cross-term between `P` and `invS`
  let AP : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ P z) v
  let Binv : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ invS z) v
  have hAP_eq : AP = (‖z 0‖ ^ 2 : ℝ) • (2 * conj (z 1) * v 1) +
      (‖z 1‖ ^ 2 : ℝ) • (2 * conj (z 0) * v 0) := by
    have hfd : fderiv ℝ P z =
        coordNormSqEucl 0 z • fderiv ℝ (coordNormSqEucl 1) z +
          coordNormSqEucl 1 z • fderiv ℝ (coordNormSqEucl 0) z :=
      fderiv_mul (hq0_cd.differentiableAt (by simp)) (hq1_cd.differentiableAt (by simp))
    have hex0 := extendRCLike_fderiv_coordNormSqEucl 0 z v
    have hex1 := extendRCLike_fderiv_coordNormSqEucl 1 z v
    simp only [AP, hfd, StrongDual.extendRCLike_apply, add_apply, smul_apply,
      coordNormSqEucl] at hex0 hex1 ⊢
    rw [← hex0, ← hex1]
    simp [Complex.real_smul]
    ring
  have hAP_norm : ‖AP‖ ≤ 4 * ‖z‖ ^ 3 * ‖v‖ := by
    rw [hAP_eq]
    calc
      ‖(‖z 0‖ ^ 2 : ℝ) • (2 * conj (z 1) * v 1) + (‖z 1‖ ^ 2 : ℝ) • (2 * conj (z 0) * v 0)‖
        ≤ ‖(‖z 0‖ ^ 2 : ℝ) • (2 * conj (z 1) * v 1)‖ +
            ‖(‖z 1‖ ^ 2 : ℝ) • (2 * conj (z 0) * v 0)‖ := norm_add_le _ _
      _ = 2 * (‖z 0‖ ^ 2 * (‖z 1‖ * ‖v 1‖)) + 2 * (‖z 1‖ ^ 2 * (‖z 0‖ * ‖v 0‖)) := by
          simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_mul, RCLike.norm_conj,
            Complex.norm_ofNat]
          ring
      _ ≤ 2 * (‖z‖ ^ 2 * (‖z‖ * ‖v‖)) + 2 * (‖z‖ ^ 2 * (‖z‖ * ‖v‖)) := by
          gcongr
      _ = 4 * ‖z‖ ^ 3 * ‖v‖ := by ring
  have hBinv_eq : Binv = (-((S z ^ 2)⁻¹) : ℝ) • (2 * ⟪z, v⟫_ℂ) := by
    have hfd : fderiv ℝ invS z = (-((S z ^ 2)⁻¹)) • fderiv ℝ S z :=
      ((hasDerivAt_inv hSz_pos.ne').comp_hasFDerivAt z
        (hS_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hexS := extendRCLike_fderiv_norm_sq z v
    simp only [Binv, hfd, S, StrongDual.extendRCLike_apply, smul_apply] at hexS ⊢
    rw [← hexS]
    simp [Complex.real_smul]
    ring
  have hBinv_norm : ‖Binv‖ ≤ 2 * ‖v‖ / ‖z‖ ^ 3 := by
    rw [hBinv_eq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hSz_pos)), norm_mul, Complex.norm_ofNat]
    have hcs : ‖⟪z, v⟫_ℂ‖ ≤ ‖z‖ * ‖v‖ := norm_inner_le_norm z v
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    calc
      (S z ^ 2)⁻¹ * (2 * ‖⟪z, v⟫_ℂ‖)
        ≤ (‖z‖ ^ 4)⁻¹ * (2 * (‖z‖ * ‖v‖)) := by
          have hS4 : S z ^ 2 = ‖z‖ ^ 4 := by simp [S]; ring
          rw [hS4]
          gcongr
      _ = 2 * ‖v‖ / ‖z‖ ^ 3 := by field_simp [hzn]
  have hterm3 : -4 * ‖v‖ ^ 2 ≤ ((4 : ℂ)⁻¹ * (conj AP * Binv + conj Binv * AP)).re := by
    have hcr := re_cross_term_ge_neg_half_norm_mul AP Binv
    have hprod : ‖AP‖ * ‖Binv‖ ≤ (4 * ‖z‖ ^ 3 * ‖v‖) * (2 * ‖v‖ / ‖z‖ ^ 3) :=
      mul_le_mul hAP_norm hBinv_norm (norm_nonneg _) (by positivity)
    have hzn3 : ‖z‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr hz)
    have hsimp : (4 * ‖z‖ ^ 3 * ‖v‖) * (2 * ‖v‖ / ‖z‖ ^ 3) = 8 * ‖v‖ ^ 2 := by
      field_simp [hzn3]; ring
    rw [hsimp] at hprod
    linarith
  -- 6. Combine all terms in `leviForm (P * invS)`
  have hLPinvS : -5 * ‖v‖ ^ 2 ≤ (TauCeti.leviForm (P * invS) z v v).re := by
    rw [TauCeti.leviForm_mul_apply hP_cd hinvS_cd]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    change -5 * ‖v‖ ^ 2 ≤
      P z * (TauCeti.leviForm invS z v v).re + invS z * (TauCeti.leviForm P z v v).re +
        ((4 : ℂ)⁻¹ * (conj AP * Binv + conj Binv * AP)).re
    have hterm2 : 0 ≤ invS z * (TauCeti.leviForm P z v v).re :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hLP_nonneg
    linarith
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [hLS]
  linarith

/-- Strict plurisubharmonicity of `nonHermitianRationalSq b` at every nonzero vector. -/
theorem isStrictlyPlurisubharmonicAt_nonHermitianRationalSq
    (b : Module.Basis (Fin (n + 2)) ℂ E) {u : E} (hu : u ≠ 0) :
    TauCeti.IsStrictlyPlurisubharmonicAt (nonHermitianRationalSq b) u := by
  let e := basisEuclideanEquiv b
  have heu : e u ≠ 0 := e.map_ne_zero_iff.mpr hu
  have heq : nonHermitianRationalSq b = euclPerturb ∘ e :=
    funext (nonHermitianRationalSq_eq_euclPerturb b)
  rw [heq]
  refine (isStrictlyPlurisubharmonicAt_euclPerturb heu).comp
    ((contDiffOn_euclPerturb.contDiffAt (isOpen_ne.mem_nhds heu)).of_le (by simp))
    e.contDiff.contDiffAt ?_
  rw [e.fderiv]
  exact e.injective

end NonHermitianMinkowskiAnalytic

/-! ### 2. The Non-Hermitian Complex Minkowski Norm -/

section NonHermitianNormAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}

/-- Explicit smooth strongly pseudoconvex non-Hermitian complex Minkowski norm on `E` associated to
a basis `b : Module.Basis (Fin (n + 2)) ℂ E`, defined as `√(nonHermitianRationalSq b u)`. -/
noncomputable def nonHermitianRationalNorm (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) : ℝ :=
  √(nonHermitianRationalSq b u)

theorem nonHermitianRationalNorm_def (b : Module.Basis (Fin (n + 2)) ℂ E) :
    nonHermitianRationalNorm b = fun u ↦ √(nonHermitianRationalSq b u) := rfl

theorem nonHermitianRationalNorm_apply (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    nonHermitianRationalNorm b u = √(nonHermitianRationalSq b u) := rfl

@[simp] theorem nonHermitianRationalNorm_zero (b : Module.Basis (Fin (n + 2)) ℂ E) :
    nonHermitianRationalNorm b 0 = 0 := by
  simp [nonHermitianRationalNorm_apply]

/-- Nonnegativity of `nonHermitianRationalNorm`. -/
theorem nonHermitianRationalNorm_nonneg (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    0 ≤ nonHermitianRationalNorm b u :=
  Real.sqrt_nonneg _

/-- Squared value of `nonHermitianRationalNorm`. -/
@[simp] theorem nonHermitianRationalNorm_sq (b : Module.Basis (Fin (n + 2)) ℂ E) (u : E) :
    nonHermitianRationalNorm b u ^ 2 = nonHermitianRationalSq b u :=
  Real.sq_sqrt (nonHermitianRationalSq_nonneg b u)

/-- Strict positivity of `nonHermitianRationalNorm` away from `0`. -/
theorem nonHermitianRationalNorm_pos_of_ne_zero (b : Module.Basis (Fin (n + 2)) ℂ E) {u : E}
    (hu : u ≠ 0) : 0 < nonHermitianRationalNorm b u :=
  Real.sqrt_pos.mpr (nonHermitianRationalSq_pos_of_ne_zero b hu)

@[simp] theorem nonHermitianRationalNorm_eq_zero_iff (b : Module.Basis (Fin (n + 2)) ℂ E)
    {u : E} : nonHermitianRationalNorm b u = 0 ↔ u = 0 := by
  rw [nonHermitianRationalNorm_apply, Real.sqrt_eq_zero (nonHermitianRationalSq_nonneg b u),
    nonHermitianRationalSq_eq_zero_iff]

/-- Absolute complex `1`-homogeneity of `nonHermitianRationalNorm`. -/
theorem nonHermitianRationalNorm_smul (b : Module.Basis (Fin (n + 2)) ℂ E) (c : ℂ) (u : E) :
    nonHermitianRationalNorm b (c • u) = ‖c‖ * nonHermitianRationalNorm b u := by
  rw [nonHermitianRationalNorm_apply, nonHermitianRationalSq_smul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c), ← nonHermitianRationalNorm_apply]

end NonHermitianNormAlgebraic

section NonHermitianNormMinkowski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

/-- `nonHermitianRationalNorm b` is a smooth strongly pseudoconvex complex Minkowski norm on `E`. -/
theorem isComplexMinkowskiNorm_nonHermitianRationalNorm (b : Module.Basis (Fin (n + 2)) ℂ E) :
    IsComplexMinkowskiNorm (nonHermitianRationalNorm b) := by
  rw [isComplexMinkowskiNorm_iff]
  refine ⟨nonHermitianRationalNorm_nonneg b,
    Real.continuous_sqrt.comp (continuous_nonHermitianRationalSq b), ?_,
    fun w hw ↦ nonHermitianRationalNorm_pos_of_ne_zero b hw,
    nonHermitianRationalNorm_smul b, ?_⟩
  · exact (contDiffOn_nonHermitianRationalSq b).sqrt fun w hw ↦
      (nonHermitianRationalSq_pos_of_ne_zero b hw).ne'
  · intro w hw
    simpa [nonHermitianRationalNorm_sq] using
      isStrictlyPlurisubharmonicAt_nonHermitianRationalSq b hw

end NonHermitianNormMinkowski

/-! ### 3. Failure of the Parallelogram Law and Non-Hermitian Character -/

section ParallelogramFailure

variable {E : Type*} [ag : AddCommGroup E] [Module ℂ E] {n : ℕ}

/-- Violation of the parallelogram identity on the basis vectors `b 0` and `b 1`. -/
theorem nonHermitianRationalNorm_parallelogram_ne (b : Module.Basis (Fin (n + 2)) ℂ E) :
    nonHermitianRationalNorm b (b 0 + b 1) ^ 2 + nonHermitianRationalNorm b (b 0 - b 1) ^ 2 ≠
      2 * nonHermitianRationalNorm b (b 0) ^ 2 + 2 * nonHermitianRationalNorm b (b 1) ^ 2 := by
  simp only [nonHermitianRationalNorm_sq, nonHermitianRationalSq_apply]
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hsum_add : (∑ k : Fin (n + 2), Complex.normSq (b.repr (b 0 + b 1) k)) = 2 := by
    rw [Fintype.sum_eq_add 0 1 h01]
    · simp [h01, Ne.symm h01]
      norm_num
    · rintro k ⟨hk0, hk1⟩
      simp [Finsupp.single_eq_of_ne hk0, Finsupp.single_eq_of_ne hk1]
  have hsum_sub : (∑ k : Fin (n + 2), Complex.normSq (b.repr (b 0 - b 1) k)) = 2 := by
    rw [Fintype.sum_eq_add 0 1 h01]
    · simp [h01, Ne.symm h01]
      norm_num
    · rintro k ⟨hk0, hk1⟩
      simp [Finsupp.single_eq_of_ne hk0, Finsupp.single_eq_of_ne hk1]
  have hsum_0 : (∑ k : Fin (n + 2), Complex.normSq (b.repr (b 0) k)) = 1 := by
    rw [Fintype.sum_eq_single 0]
    · simp
    · intro k hk0
      simp [Finsupp.single_eq_of_ne hk0]
  have hsum_1 : (∑ k : Fin (n + 2), Complex.normSq (b.repr (b 1) k)) = 1 := by
    rw [Fintype.sum_eq_single 1]
    · simp
    · intro k hk1
      simp [Finsupp.single_eq_of_ne hk1]
  rw [hsum_add, hsum_sub, hsum_0, hsum_1]
  simp only [map_add, map_sub, Module.Basis.repr_self, add_apply, sub_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne (Ne.symm h01)]
  norm_num

/-- `nonHermitianRationalNorm b` does not satisfy the parallelogram identity on `E`. -/
theorem not_forall_parallelogram_nonHermitianRationalNorm (b : Module.Basis (Fin (n + 2)) ℂ E) :
    ¬ ∀ u v : E, nonHermitianRationalNorm b (u + v) ^ 2 + nonHermitianRationalNorm b (u - v) ^ 2 =
      2 * nonHermitianRationalNorm b u ^ 2 + 2 * nonHermitianRationalNorm b v ^ 2 :=
  fun h ↦ nonHermitianRationalNorm_parallelogram_ne b (h (b 0) (b 1))

/-- No real or complex inner product space structure compatible with the additive group structure
on `E` induces a norm equal to `nonHermitianRationalNorm b`. -/
theorem not_exists_norm_eq_of_inner {𝕜 : Type*} [RCLike 𝕜]
    (b : Module.Basis (Fin (n + 2)) ℂ E) :
    ¬ ∃ (ng : NormedAddCommGroup E) (_ : ng.toAddCommGroup = ag)
        (_ : @InnerProductSpace 𝕜 E _ ng.toSeminormedAddCommGroup),
      ∀ u : E, nonHermitianRationalNorm b u = @Norm.norm E ng.toNorm u := by
  have hne := nonHermitianRationalNorm_parallelogram_ne b
  rintro ⟨ng, hng, hips, heq⟩
  have hpar := @parallelogram_law_with_norm 𝕜 E _ ng.toSeminormedAddCommGroup hips (b 0) (b 1)
  have hadd : @HAdd.hAdd E E E (@instHAdd E ng.toAdd) =
      @HAdd.hAdd E E E (@instHAdd E ag.toAdd) :=
    congrArg (fun g : AddCommGroup E ↦ @HAdd.hAdd E E E (@instHAdd E g.toAdd)) hng
  have hsub : @HSub.hSub E E E (@instHSub E ng.toSub) =
      @HSub.hSub E E E (@instHSub E ag.toSub) :=
    congrArg (fun g : AddCommGroup E ↦ @HSub.hSub E E E (@instHSub E g.toSub)) hng
  simp only [← heq, hadd, hsub] at hpar
  exact hne (by linarith)

/-- No `InnerProductSpace.Core` over `ℝ` or `ℂ` on `E` has `nonHermitianRationalNorm b` as its
induced inner-product norm. -/
theorem not_exists_innerProductSpaceCore_norm_eq {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E]
    (b : Module.Basis (Fin (n + 2)) ℂ E) :
    ¬ ∃ c : InnerProductSpace.Core 𝕜 E,
      ∀ u : E, nonHermitianRationalNorm b u = √(RCLike.re (c.inner u u)) := by
  rintro ⟨c, heq⟩
  exact not_exists_norm_eq_of_inner (𝕜 := 𝕜) b
    ⟨@InnerProductSpace.Core.toNormedAddCommGroup 𝕜 E _ ag _ c, rfl,
      InnerProductSpace.ofCore c.toCore, heq⟩

end ParallelogramFailure

/-! ### 4. Translation-Invariant Complex Finsler Metrics on Complex Normed Spaces -/

section ConstantFinslerMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Translation-invariant complex Finsler function on the holomorphic tangent bundle
`TangentBundle 𝓘(ℂ, V) V` of a complex normed space `V` induced by a model function `F₀ : V → ℝ`. -/
noncomputable def constantComplexFinslerMetric (F₀ : V → ℝ) (p : TangentBundle 𝓘(ℂ, V) V) : ℝ :=
  F₀ (tangentSpaceCastModel 𝓘(ℂ, V) p.proj p.snd)

theorem constantComplexFinslerMetric_def (F₀ : V → ℝ) :
    constantComplexFinslerMetric F₀ =
      fun p ↦ F₀ (tangentSpaceCastModel 𝓘(ℂ, V) p.proj p.snd) := rfl

@[simp, grind =] theorem constantComplexFinslerMetric_apply (F₀ : V → ℝ)
    (p : TangentBundle 𝓘(ℂ, V) V) :
    constantComplexFinslerMetric F₀ p = F₀ (tangentSpaceCastModel 𝓘(ℂ, V) p.proj p.snd) := rfl

private theorem contMDiff_tangentSpaceCastModel_snd :
    ContMDiff (𝓘(ℂ, V).tangent.restrictScalars ℝ) 𝓘(ℝ, V) ∞
      (fun p : TangentBundle 𝓘(ℂ, V) V ↦ tangentSpaceCastModel 𝓘(ℂ, V) p.proj p.snd) := by
  have heq : (fun p : TangentBundle 𝓘(ℂ, V) V ↦ tangentSpaceCastModel 𝓘(ℂ, V) p.proj p.snd) =
      fun p ↦ p.snd := rfl
  rw [heq]
  simpa using (contMDiff_snd_tangentBundle_modelSpace (n := ∞) V 𝓘(ℂ, V)).restrictScalars ℝ

/-- Every complex Minkowski norm `F₀` on a complex normed space `V` induces a smooth
translation-invariant complex Finsler metric on `V`. -/
theorem isComplexFinslerMetric_constantComplexFinslerMetric {F₀ : V → ℝ}
    (hF₀ : IsComplexMinkowskiNorm F₀) :
    IsComplexFinslerMetric (constantComplexFinslerMetric F₀) := by
  rw [isComplexFinslerMetric_iff]
  have hsnd := contMDiff_tangentSpaceCastModel_snd (V := V)
  refine ⟨fun p ↦ hF₀.nonneg _, hF₀.continuous.comp hsnd.continuous, ?_, ?_, ?_, ?_⟩
  · have hF₀_md : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ F₀ {w : V | w ≠ 0} :=
      contMDiffOn_iff_contDiffOn.mpr hF₀.contDiffOn
    exact hF₀_md.comp hsnd.contMDiffOn fun p hp ↦
      (tangentSpaceCastModel 𝓘(ℂ, V) p.proj).map_ne_zero_iff.mpr hp
  · intro p hp
    exact hF₀.pos ((tangentSpaceCastModel 𝓘(ℂ, V) p.proj).map_ne_zero_iff.mpr hp)
  · intro z w c
    simp [map_smul, hF₀.homog]
  · intro z w hw
    have hw' : tangentSpaceCastModel 𝓘(ℂ, V) z w ≠ 0 :=
      (tangentSpaceCastModel 𝓘(ℂ, V) z).map_ne_zero_iff.mpr hw
    simpa using hF₀.strictlyPlurisubharmonicAt hw'

/-- Explicit non-Hermitian translation-invariant complex Finsler metric on any complex normed space
`V` equipped with a basis `b : Module.Basis (Fin (n + 2)) ℂ V`. -/
theorem isComplexFinslerMetric_constant_nonHermitianRationalNorm {n : ℕ}
    (b : Module.Basis (Fin (n + 2)) ℂ V) :
    IsComplexFinslerMetric (constantComplexFinslerMetric (nonHermitianRationalNorm b)) :=
  isComplexFinslerMetric_constantComplexFinslerMetric
    (isComplexMinkowskiNorm_nonHermitianRationalNorm b)

end ConstantFinslerMetric

end ComplexFinsler
