module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hessian Integral Taylor Formula, Averaged Hessians, and Quadratic Self-Bounds

Integral second-order Taylor calculus for $C^2$ functions on real normed spaces and
`EuclideanSpace ℝ ι`:

1. **Vector-valued and dual integral Taylor identity**:
   `Optimization.fderiv_sub_fderiv_eq_integral` and segment/global corollaries expressing
   `fderiv ℝ f (x + p) v - fderiv ℝ f x v` as the interval integral
   `∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • p) p v`.
2. **Averaged Hessian matrix and gradient integral identity**:
   `Optimization.hessianMatrixAverage` together with its `_def`/`_apply` API, symmetry
   (`Optimization.hessianMatrixAverage_isSymm`), and the exact Euclidean gradient difference
   representation `(∇ f (x + p) - ∇ f x).ofLp = hessianMatrixAverage f x p *ᵥ p.ofLp`
   (`Optimization.gradient_sub_gradient_eq_integral_hessianMatrix`).
3. **Rayleigh bounds, positivity, and quadratic self-bounds**: preservation of uniform lower and
   upper quadratic-form bounds by `hessianMatrixAverage`
   (`Optimization.hessianMatrixAverage_bounds`, `Optimization.hessianMatrixAverage_posDef`), and
   the `CFC.sqrt` self-bounding inequality `(H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ M * (s ⬝ᵥ (H *ᵥ s))` for
   symmetric positive semidefinite matrices bounded above by `M • 1`
   (`Optimization.dotProduct_mulVec_self_sq_le_of_bounds`), yielding local Baillon–Haddad
   cocoercivity on a segment.
4. **Hessian-Lipschitz gradient Taylor remainder bounds**: operator-norm (`fderiv ℝ (fderiv ℝ f)`)
   and matrix (`hessianMatrix`) remainder bounds
   `Optimization.norm_fderiv_sub_fderiv_sub_le` and
   `Optimization.norm_gradient_sub_gradient_sub_hessianMatrix_le`.
5. **Non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` quadratic witness
   and counterexamples demonstrating necessity of $C^2$ regularity, symmetry, and positive
   semidefiniteness.

## Main declarations

- `Optimization.fderiv_sub_fderiv_eq_integral`, `Optimization.fderiv_sub_fderiv_eq_integral_sub`,
  `Optimization.fderiv_sub_fderiv_eq_integral_of_contDiff`.
- `Optimization.hessianMatrixAverage`, `Optimization.hessianMatrixAverage_def`,
  `Optimization.hessianMatrixAverage_apply`, `Optimization.hessianMatrixAverage_zero`,
  `Optimization.hessianMatrixAverage_isSymm`.
- `Optimization.gradient_sub_gradient_eq_integral_hessianMatrix`,
  `Optimization.gradient_sub_gradient_eq_integral_hessianMatrix_sub`,
  `Optimization.gradient_sub_gradient_eq_integral_hessianMatrix_of_contDiff`.
- `Optimization.dotProduct_mulVec_hessianMatrixAverage`,
  `Optimization.hessianMatrixAverage_lower_bound`,
  `Optimization.hessianMatrixAverage_upper_bound`, `Optimization.hessianMatrixAverage_bounds`,
  `Optimization.hessianMatrixAverage_posSemidef`, `Optimization.hessianMatrixAverage_posDef`.
- `Optimization.dotProduct_mulVec_self_sq_le_of_posSemidef`,
  `Optimization.dotProduct_mulVec_self_sq_le_of_bounds`,
  `Optimization.norm_gradient_sub_gradient_sq_le_of_bounds`.
- `Optimization.norm_fderiv_sub_fderiv_sub_le`,
  `Optimization.norm_gradient_sub_gradient_sub_hessianMatrix_le`,
  `Optimization.norm_gradient_sub_gradient_sub_hessianMatrix_le_of_contDiff`.
- `Optimization.exists_hessianMatrixAverage_quadratic_fin2`,
  `Optimization.exists_not_fderiv_sub_fderiv_eq_integral_of_abs`,
  `Optimization.exists_not_dotProduct_mulVec_self_sq_le_without_isSymm`,
  `Optimization.exists_not_dotProduct_mulVec_self_sq_le_without_nonneg`.

## References

* Yaguang Yang, *An arc-search BFGS algorithm for unconstrained nonlinear optimization
  problems*, arXiv:2606.01506 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Matrix
open scoped BigOperators Gradient InnerProductSpace MatrixOrder Topology

namespace Optimization

/-! ### 1. Integral Second-Order Taylor Identity for `fderiv` -/

section FDerivIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_smul_mem_segment_add {x p : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • p ∈ segment ℝ x (x + p) := by
  have hmem : x + t • ((x + p) - x) ∈ segment ℝ x (x + p) :=
    (segment_eq_image' ℝ x (x + p)).symm ▸ mem_image_of_mem _ ht
  simpa only [add_sub_cancel_left] using hmem

private lemma add_smul_mem_segment_of_uIcc {x p : E} {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    x + t • p ∈ segment ℝ x (x + p) :=
  add_smul_mem_segment_add (uIcc_of_le (zero_le_one' ℝ) ▸ ht)

private lemma hasDerivAt_fderiv_line_apply {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x p : E} (hseg : segment ℝ x (x + p) ⊆ Ω) (v : E)
    {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • p) v)
      (fderiv ℝ (fderiv ℝ f) (x + t • p) p v) t := by
  have hf_at : ContDiffAt ℝ 2 f (x + t • p) :=
    hf.contDiffAt (hΩ.mem_nhds (hseg (add_smul_mem_segment_of_uIcc ht)))
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (x + t • p)) (x + t • p) :=
    ((hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • p) p t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const p).const_add x
  exact (hdf.comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t v) |>.congr_deriv (by simp)

private lemma continuousOn_sndFDeriv_line_apply {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x p : E} (hseg : segment ℝ x (x + p) ⊆ Ω) (v w : E) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (x + t • p) v w) (uIcc 0 1) := by
  intro t ht
  have hf_at : ContDiffAt ℝ 2 f (x + t • p) :=
    hf.contDiffAt (hΩ.mem_nhds (hseg (add_smul_mem_segment_of_uIcc ht)))
  have hcont_at : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (x + t • p) :=
    (hf_at.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
  have hline_cont : ContinuousAt (fun s : ℝ ↦ x + s • p) t :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hcomp : ContinuousAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ f) (x + s • p)) t :=
    hcont_at.comp (f := fun s : ℝ ↦ x + s • p) hline_cont
  exact ((hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt

private lemma intervalIntegrable_sndFDeriv_line_apply {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x p : E} (hseg : segment ℝ x (x + p) ⊆ Ω) (v w : E) :
    IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (x + t • p) v w)
      MeasureTheory.volume 0 1 :=
  (continuousOn_sndFDeriv_line_apply hΩ hf hseg v w).intervalIntegrable

/-- Integral second-order Taylor formula for the Fréchet derivative along a segment in an open
$C^2$-domain:
`fderiv ℝ f (x + p) v - fderiv ℝ f x v =`
`∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • p) p v`. -/
theorem fderiv_sub_fderiv_eq_integral {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x p : E} (hseg : segment ℝ x (x + p) ⊆ Ω) (v : E) :
    fderiv ℝ f (x + p) v - fderiv ℝ f x v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • p) p v := by
  have hint := intervalIntegrable_sndFDeriv_line_apply hΩ hf hseg p v
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_fderiv_line_apply hΩ hf hseg v ht) hint
  simpa only [one_smul, zero_smul, add_zero] using hftc.symm

/-- Segment endpoint form of `Optimization.fderiv_sub_fderiv_eq_integral`. -/
theorem fderiv_sub_fderiv_eq_integral_sub {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x y : E} (hseg : segment ℝ x y ⊆ Ω) (v : E) :
    fderiv ℝ f y v - fderiv ℝ f x v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) v := by
  have h := fderiv_sub_fderiv_eq_integral hΩ hf (x := x) (p := y - x)
    (by simpa only [add_sub_cancel] using hseg) v
  simpa only [add_sub_cancel] using h

/-- Global $C^2$ corollary of `Optimization.fderiv_sub_fderiv_eq_integral`. -/
theorem fderiv_sub_fderiv_eq_integral_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x p v : E) :
    fderiv ℝ f (x + p) v - fderiv ℝ f x v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • p) p v :=
  fderiv_sub_fderiv_eq_integral isOpen_univ hf.contDiffOn (subset_univ _) v

end FDerivIntegral

/-! ### 2. Averaged Hessian Matrix and Euclidean Gradient Integral Formula -/

section HessianAverageBasic

variable {ι : Type*} [DecidableEq ι]

/-- **Averaged Hessian matrix** of `f : EuclideanSpace ℝ ι → ℝ` along the segment from `x` to
`x + p`: entry `(j, k)` is `∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • p) j k`. -/
def hessianMatrixAverage (f : EuclideanSpace ℝ ι → ℝ) (x p : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • p) j k

/-- Unapplied definitional equation for `Optimization.hessianMatrixAverage`. -/
theorem hessianMatrixAverage_def (f : EuclideanSpace ℝ ι → ℝ) (x p : EuclideanSpace ℝ ι) :
    hessianMatrixAverage f x p =
      Matrix.of fun j k ↦ ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • p) j k := by
  rw [hessianMatrixAverage]

/-- Entrywise evaluation of `Optimization.hessianMatrixAverage`. -/
@[simp, grind =]
theorem hessianMatrixAverage_apply (f : EuclideanSpace ℝ ι → ℝ) (x p : EuclideanSpace ℝ ι)
    (j k : ι) :
    hessianMatrixAverage f x p j k = ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • p) j k := by
  rw [hessianMatrixAverage, Matrix.of_apply]

/-- At `p = 0`, the averaged Hessian reduces to the pointwise Hessian at `x`. -/
@[simp]
theorem hessianMatrixAverage_zero (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMatrixAverage f x 0 = hessianMatrix f x := by
  ext j k
  simp [hessianMatrixAverage_apply]

end HessianAverageBasic

section HessianAverageFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma intervalIntegrable_hessianMatrix_entry {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) (j k : ι) :
    IntervalIntegrable (fun t : ℝ ↦ hessianMatrix f (x + t • p) j k)
      MeasureTheory.volume 0 1 := by
  simpa only [hessianMatrix_apply] using
    intervalIntegrable_sndFDeriv_line_apply hΩ hf hseg
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))

/-- Symmetry of `Optimization.hessianMatrixAverage` when `f` is $C^2$ on an open set containing
`segment ℝ x (x + p)`. -/
theorem hessianMatrixAverage_isSymm {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) :
    (hessianMatrixAverage f x p).IsSymm := by
  ext j k
  simp only [transpose_apply, hessianMatrixAverage_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hf_at : ContDiffAt ℝ 2 f (x + t • p) :=
    hf.contDiffAt (hΩ.mem_nhds (hseg (add_smul_mem_segment_of_uIcc ht)))
  exact congr_fun (congr_fun (hessianMatrix_isSymm hf_at) j) k

private lemma gradient_ofLp_eq_fderiv_single (f : EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι) (j : ι) :
    (∇ f z).ofLp j = fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
  have h1 : (∇ f z).ofLp j = ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    symm
    simpa using EuclideanSpace.inner_single_right j (1 : ℝ) (∇ f z)
  have h2 : ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ f z)
        (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))
    simp [gradient]
  exact h1.trans h2

/-- Euclidean gradient increment as the averaged Hessian matrix applied to the displacement:
`(∇ f (x + p) - ∇ f x).ofLp = hessianMatrixAverage f x p *ᵥ p.ofLp`. -/
theorem gradient_sub_gradient_eq_integral_hessianMatrix {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) :
    (∇ f (x + p) - ∇ f x).ofLp = hessianMatrixAverage f x p *ᵥ p.ofLp := by
  ext j
  have hcoord : ((∇ f (x + p) - ∇ f x).ofLp) j =
      fderiv ℝ f (x + p) (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
    change (∇ f (x + p)).ofLp j - (∇ f x).ofLp j = _
    rw [gradient_ofLp_eq_fderiv_single, gradient_ofLp_eq_fderiv_single]
  rw [hcoord, fderiv_sub_fderiv_eq_integral hΩ hf hseg (EuclideanSpace.single j (1 : ℝ))]
  have hintegrand :
      EqOn (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (x + t • p) p (EuclideanSpace.single j (1 : ℝ)))
        (fun t : ℝ ↦ ∑ k : ι, hessianMatrix f (x + t • p) j k * p.ofLp k) (uIcc 0 1) := by
    intro t ht
    dsimp only
    have hf_at : ContDiffAt ℝ 2 f (x + t • p) :=
      hf.contDiffAt (hΩ.mem_nhds (hseg (add_smul_mem_segment_of_uIcc ht)))
    rw [hf_at.isSymmSndFDerivAt (by norm_num) p (EuclideanSpace.single j (1 : ℝ))]
    rw [fderiv_fderiv_eq_dotProduct_mulVec, PiLp.ofLp_single]
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [intervalIntegral.integral_congr hintegrand]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (intervalIntegrable_hessianMatrix_entry hΩ hf hseg j k).mul_const (p.ofLp k)]
  simp only [mulVec, dotProduct, hessianMatrixAverage_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact intervalIntegral.integral_mul_const (p.ofLp k)
    (fun t ↦ hessianMatrix f (x + t • p) j k)

/-- Segment endpoint form of `Optimization.gradient_sub_gradient_eq_integral_hessianMatrix`. -/
theorem gradient_sub_gradient_eq_integral_hessianMatrix_sub {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x y : EuclideanSpace ℝ ι} (hseg : segment ℝ x y ⊆ Ω) :
    (∇ f y - ∇ f x).ofLp = hessianMatrixAverage f x (y - x) *ᵥ (y - x).ofLp := by
  have h := gradient_sub_gradient_eq_integral_hessianMatrix hΩ hf (x := x) (p := y - x)
    (by simpa only [add_sub_cancel] using hseg)
  simpa only [add_sub_cancel] using h

/-- Global $C^2$ corollary of `Optimization.gradient_sub_gradient_eq_integral_hessianMatrix`. -/
theorem gradient_sub_gradient_eq_integral_hessianMatrix_of_contDiff
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (x p : EuclideanSpace ℝ ι) :
    (∇ f (x + p) - ∇ f x).ofLp = hessianMatrixAverage f x p *ᵥ p.ofLp :=
  gradient_sub_gradient_eq_integral_hessianMatrix isOpen_univ hf.contDiffOn (subset_univ _)

/-! ### 3. Rayleigh Bounds, Positivity, and Quadratic Self-Bounds -/

/-- The quadratic form of `Optimization.hessianMatrixAverage` equals the interval integral of the
pointwise Hessian quadratic forms along the segment. -/
theorem dotProduct_mulVec_hessianMatrixAverage {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) (v : ι → ℝ) :
    v ⬝ᵥ (hessianMatrixAverage f x p *ᵥ v) =
      ∫ t in (0 : ℝ)..1, v ⬝ᵥ (hessianMatrix f (x + t • p) *ᵥ v) := by
  have h_in : ∀ j k : ι,
      IntervalIntegrable (fun t : ℝ ↦ v j * (hessianMatrix f (x + t • p) j k * v k))
        MeasureTheory.volume 0 1 := fun j k ↦
    ((intervalIntegrable_hessianMatrix_entry hΩ hf hseg j k).mul_const (v k)).const_mul (v j)
  have h_row : ∀ j : ι,
      IntervalIntegrable (fun t : ℝ ↦ v j * ∑ k : ι, hessianMatrix f (x + t • p) j k * v k)
        MeasureTheory.volume 0 1 := fun j ↦ by
    convert IntervalIntegrable.sum Finset.univ (fun k _ ↦ h_in j k) using 1
    ext t
    simp [Finset.mul_sum]
  simp only [dotProduct, mulVec, hessianMatrixAverage_apply]
  trans ∑ j : ι, v j * ∑ k : ι, ∫ t in (0 : ℝ)..1, hessianMatrix f (x + t • p) j k * v k
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact (intervalIntegral.integral_mul_const (v k)
      (fun t ↦ hessianMatrix f (x + t • p) j k)).symm
  trans ∑ j : ι, v j * ∫ t in (0 : ℝ)..1, ∑ k : ι, hessianMatrix f (x + t • p) j k * v k
  · refine Finset.sum_congr rfl fun j _ ↦ congrArg (v j * ·) ?_
    exact (intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_hessianMatrix_entry hΩ hf hseg j k).mul_const (v k)).symm
  trans ∑ j : ι, ∫ t in (0 : ℝ)..1, v j * ∑ k : ι, hessianMatrix f (x + t • p) j k * v k
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (intervalIntegral.integral_const_mul (v j)
      (fun t ↦ ∑ k : ι, hessianMatrix f (x + t • p) j k * v k)).symm
  exact (intervalIntegral.integral_finsetSum fun j _ ↦ h_row j).symm

private lemma intervalIntegrable_dotProduct_mulVec_hessianMatrix
    {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω)
    (v : ι → ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ v ⬝ᵥ (hessianMatrix f (x + t • p) *ᵥ v))
      MeasureTheory.volume 0 1 := by
  have h_in : ∀ j k : ι,
      IntervalIntegrable (fun t : ℝ ↦ v j * (hessianMatrix f (x + t • p) j k * v k))
        MeasureTheory.volume 0 1 := fun j k ↦
    ((intervalIntegrable_hessianMatrix_entry hΩ hf hseg j k).mul_const (v k)).const_mul (v j)
  have h_row : ∀ j : ι,
      IntervalIntegrable (fun t : ℝ ↦ v j * ∑ k : ι, hessianMatrix f (x + t • p) j k * v k)
        MeasureTheory.volume 0 1 := fun j ↦ by
    convert IntervalIntegrable.sum Finset.univ (fun k _ ↦ h_in j k) using 1
    ext t
    simp [Finset.mul_sum]
  convert IntervalIntegrable.sum Finset.univ fun j _ ↦ h_row j using 1
  ext t
  simp [dotProduct, mulVec]

/-- Uniform lower Rayleigh bound on `segment ℝ x (x + p)` passes to
`Optimization.hessianMatrixAverage`. -/
theorem hessianMatrixAverage_lower_bound {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) {m : ℝ}
    (hm : ∀ z ∈ segment ℝ x (x + p), ∀ v : ι → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v))
    (v : ι → ℝ) :
    m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrixAverage f x p *ᵥ v) := by
  rw [dotProduct_mulVec_hessianMatrixAverage hΩ hf hseg v]
  have hconst : m * (v ⬝ᵥ v) = ∫ _t in (0 : ℝ)..1, m * (v ⬝ᵥ v) := by
    simp [intervalIntegral.integral_const]
  rw [hconst]
  exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (intervalIntegrable_dotProduct_mulVec_hessianMatrix hΩ hf hseg v)
    fun t ht ↦ hm (x + t • p) (add_smul_mem_segment_add ht) v

/-- Uniform upper Rayleigh bound on `segment ℝ x (x + p)` passes to
`Optimization.hessianMatrixAverage`. -/
theorem hessianMatrixAverage_upper_bound {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) {M : ℝ}
    (hM : ∀ z ∈ segment ℝ x (x + p), ∀ v : ι → ℝ, v ⬝ᵥ (hessianMatrix f z *ᵥ v) ≤ M * (v ⬝ᵥ v))
    (v : ι → ℝ) :
    v ⬝ᵥ (hessianMatrixAverage f x p *ᵥ v) ≤ M * (v ⬝ᵥ v) := by
  rw [dotProduct_mulVec_hessianMatrixAverage hΩ hf hseg v]
  have hconst : M * (v ⬝ᵥ v) = ∫ _t in (0 : ℝ)..1, M * (v ⬝ᵥ v) := by
    simp [intervalIntegral.integral_const]
  rw [hconst]
  exact intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_dotProduct_mulVec_hessianMatrix hΩ hf hseg v) intervalIntegrable_const
    fun t ht ↦ hM (x + t • p) (add_smul_mem_segment_add ht) v

/-- Two-sided Rayleigh bounds on `segment ℝ x (x + p)` pass to
`Optimization.hessianMatrixAverage`. -/
theorem hessianMatrixAverage_bounds {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) {m M : ℝ}
    (hbd : ∀ z ∈ segment ℝ x (x + p), ∀ v : ι → ℝ,
      m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (hessianMatrix f z *ᵥ v) ≤ M * (v ⬝ᵥ v))
    (v : ι → ℝ) :
    m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrixAverage f x p *ᵥ v) ∧
      v ⬝ᵥ (hessianMatrixAverage f x p *ᵥ v) ≤ M * (v ⬝ᵥ v) :=
  ⟨hessianMatrixAverage_lower_bound hΩ hf hseg (fun z hz w ↦ (hbd z hz w).1) v,
   hessianMatrixAverage_upper_bound hΩ hf hseg (fun z hz w ↦ (hbd z hz w).2) v⟩

/-- Nonnegative lower curvature on `segment ℝ x (x + p)` implies positive semidefiniteness of
`Optimization.hessianMatrixAverage`. -/
theorem hessianMatrixAverage_posSemidef {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ z ∈ segment ℝ x (x + p), ∀ v : ι → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v)) :
    (hessianMatrixAverage f x p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.2 (hessianMatrixAverage_isSymm hΩ hf hseg)) fun v ↦ ?_
  have hlow := hessianMatrixAverage_lower_bound hΩ hf hseg hm v
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  simpa only [star_trivial] using (mul_nonneg hm0 hvv).trans hlow

/-- Strictly positive lower curvature (`0 < m`) on `segment ℝ x (x + p)` implies positive
definiteness of `Optimization.hessianMatrixAverage`. -/
theorem hessianMatrixAverage_posDef {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x p : EuclideanSpace ℝ ι} (hseg : segment ℝ x (x + p) ⊆ Ω) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ z ∈ segment ℝ x (x + p), ∀ v : ι → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v)) :
    (hessianMatrixAverage f x p).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨Matrix.isHermitian_iff_isSymm.2 (hessianMatrixAverage_isSymm hΩ hf hseg), fun {v} hv ↦ ?_⟩
  have hlow := hessianMatrixAverage_lower_bound hΩ hf hseg hm v
  have hvv : 0 < v ⬝ᵥ v := by
    have hne : ∃ i, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  simpa only [star_trivial] using (mul_pos hm0 hvv).trans_le hlow

end HessianAverageFintype

section MatrixSelfBound

variable {ι : Type*} [Fintype ι]

/-- Quadratic self-bound for a real positive semidefinite matrix `H` bounded above by `M • 1`:
`(H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ M * (s ⬝ᵥ (H *ᵥ s))`. -/
theorem dotProduct_mulVec_self_sq_le_of_posSemidef {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {M : ℝ} (hup : ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ M * (v ⬝ᵥ v)) (s : ι → ℝ) :
    (H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ M * (s ⬝ᵥ (H *ᵥ s)) := by
  classical
  let S : Matrix ι ι ℝ := CFC.sqrt H
  have hS_sq : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg H)).isHermitian.eq
  have hH_symm : Hᵀ = H := hH.isHermitian.isSymm.eq
  let u : ι → ℝ := S *ᵥ s
  have hu_self : u ⬝ᵥ u = s ⬝ᵥ (H *ᵥ s) := by
    dsimp [u]
    calc
      (S *ᵥ s) ⬝ᵥ (S *ᵥ s)
          = (s ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ s) := by rw [vecMul_transpose]
      _ = s ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ s)) := by rw [← dotProduct_mulVec]
      _ = s ⬝ᵥ (H *ᵥ s) := by rw [hS_symm, mulVec_mulVec, hS_sq]
  have hu_H_u : u ⬝ᵥ (H *ᵥ u) = (H *ᵥ s) ⬝ᵥ (H *ᵥ s) := by
    dsimp [u]
    calc
      (S *ᵥ s) ⬝ᵥ (H *ᵥ (S *ᵥ s))
          = (S *ᵥ s) ⬝ᵥ ((S * S) *ᵥ (S *ᵥ s)) := by rw [hS_sq]
      _ = (S *ᵥ s) ⬝ᵥ (S *ᵥ ((S * S) *ᵥ s)) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (s ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ (H *ᵥ s)) := by rw [hS_sq, vecMul_transpose]
      _ = s ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ (H *ᵥ s))) := by rw [← dotProduct_mulVec]
      _ = s ⬝ᵥ (H *ᵥ (H *ᵥ s)) := by rw [hS_symm, mulVec_mulVec, hS_sq]
      _ = (s ᵥ* H) ⬝ᵥ (H *ᵥ s) := by rw [dotProduct_mulVec]
      _ = (H *ᵥ s) ⬝ᵥ (H *ᵥ s) := by nth_rw 1 [← hH_symm]; rw [vecMul_transpose]
  simpa only [hu_H_u, hu_self] using hup u

/-- Quadratic self-bound for a symmetric matrix satisfying `0 ≤ v ⬝ᵥ (H *ᵥ v) ≤ M * (v ⬝ᵥ v)`:
`(H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ M * (s ⬝ᵥ (H *ᵥ s))`. -/
theorem dotProduct_mulVec_self_sq_le_of_bounds {H : Matrix ι ι ℝ} (hH : H.IsSymm) {M : ℝ}
    (hlow : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v))
    (hup : ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ M * (v ⬝ᵥ v)) (s : ι → ℝ) :
    (H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ M * (s ⬝ᵥ (H *ᵥ s)) :=
  dotProduct_mulVec_self_sq_le_of_posSemidef
    (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.2 hH)
      (by simpa only [star_trivial] using hlow))
    hup s

end MatrixSelfBound

section HessianCocoercivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local Baillon–Haddad cocoercivity on a segment: if
`0 ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v) ≤ M * (v ⬝ᵥ v)` for all `z ∈ segment ℝ x y`, then
`‖∇ f y - ∇ f x‖ ^ 2 ≤ M * ⟪∇ f y - ∇ f x, y - x⟫_ℝ`. -/
theorem norm_gradient_sub_gradient_sq_le_of_bounds {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x y : EuclideanSpace ℝ ι} (hseg : segment ℝ x y ⊆ Ω) {M : ℝ}
    (hlow : ∀ z ∈ segment ℝ x y, ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (hessianMatrix f z *ᵥ v))
    (hup : ∀ z ∈ segment ℝ x y, ∀ v : ι → ℝ, v ⬝ᵥ (hessianMatrix f z *ᵥ v) ≤ M * (v ⬝ᵥ v)) :
    ‖∇ f y - ∇ f x‖ ^ 2 ≤ M * ⟪∇ f y - ∇ f x, y - x⟫_ℝ := by
  have hseg' : segment ℝ x (x + (y - x)) ⊆ Ω := by simpa only [add_sub_cancel] using hseg
  have hgrad := gradient_sub_gradient_eq_integral_hessianMatrix_sub hΩ hf hseg
  have hpsd : (hessianMatrixAverage f x (y - x)).PosSemidef :=
    hessianMatrixAverage_posSemidef hΩ hf hseg' le_rfl fun z hz v ↦ by
      simpa only [zero_mul] using hlow z (by simpa only [add_sub_cancel] using hz) v
  have hM : ∀ v : ι → ℝ,
      v ⬝ᵥ (hessianMatrixAverage f x (y - x) *ᵥ v) ≤ M * (v ⬝ᵥ v) :=
    hessianMatrixAverage_upper_bound hΩ hf hseg' fun z hz v ↦
      hup z (by simpa only [add_sub_cancel] using hz) v
  have hself := dotProduct_mulVec_self_sq_le_of_posSemidef hpsd hM (y - x).ofLp
  have hnorm : ‖∇ f y - ∇ f x‖ ^ 2 =
      (hessianMatrixAverage f x (y - x) *ᵥ (y - x).ofLp) ⬝ᵥ
        (hessianMatrixAverage f x (y - x) *ᵥ (y - x).ofLp) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← hgrad]
    simp [dotProduct, sq]
  have hinner : ⟪∇ f y - ∇ f x, y - x⟫_ℝ =
      (y - x).ofLp ⬝ᵥ (hessianMatrixAverage f x (y - x) *ᵥ (y - x).ofLp) := by
    rw [real_inner_comm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← hgrad]
    simp [dotProduct, mul_comm]
  rw [hnorm, hinner]
  exact hself

end HessianCocoercivity

/-! ### 4. Hessian-Lipschitz Gradient Taylor Remainder Bounds -/

section HessianTaylorError

private lemma norm_add_smul_sub_le_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y xBar : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t • (y - x) - xBar‖ ≤ max ‖y - xBar‖ ‖x - xBar‖ := by
  have hdecomp : x + t • (y - x) - xBar = (1 - t) • (x - xBar) + t • (y - xBar) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [hdecomp]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  calc
    ‖(1 - t) • (x - xBar) + t • (y - xBar)‖
        ≤ ‖(1 - t) • (x - xBar)‖ + ‖t • (y - xBar)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x - xBar‖ + t * ‖y - xBar‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht1, abs_of_nonneg ht0]
    _ ≤ (1 - t) * max ‖y - xBar‖ ‖x - xBar‖ + t * max ‖y - xBar‖ ‖x - xBar‖ := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
    _ = max ‖y - xBar‖ ‖x - xBar‖ := by ring

/-- Operator-norm Hessian-Lipschitz remainder estimate on a general real normed space:
if `‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xBar‖ ≤ L * ‖z - xBar‖` along
`segment ℝ x y`, then
`‖fderiv ℝ f y - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) xBar (y - x)‖ ≤`
`L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖`. -/
theorem norm_fderiv_sub_fderiv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x y : E} (xBar : E) (hseg : segment ℝ x y ⊆ Ω) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) xBar‖ ≤
      L * ‖z - xBar‖) :
    ‖fderiv ℝ f y - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) xBar (y - x)‖ ≤
      L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖ := by
  have hseg' : segment ℝ x (x + (y - x)) ⊆ Ω := by simpa only [add_sub_cancel] using hseg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hdiff : (fderiv ℝ f y - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) xBar (y - x)) v =
      ∫ t in (0 : ℝ)..1,
        (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x) v := by
    have h1 := fderiv_sub_fderiv_eq_integral_sub hΩ hf hseg v
    have h2 : fderiv ℝ (fderiv ℝ f) xBar (y - x) v =
        ∫ _t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) xBar (y - x) v := by
      simp [intervalIntegral.integral_const]
    have hint1 := intervalIntegrable_sndFDeriv_line_apply hΩ hf hseg' (y - x) v
    have hint2 : IntervalIntegrable (fun _t : ℝ ↦ fderiv ℝ (fderiv ℝ f) xBar (y - x) v)
        MeasureTheory.volume 0 1 := intervalIntegrable_const
    calc
      (fderiv ℝ f y - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) xBar (y - x)) v
          = (fderiv ℝ f y v - fderiv ℝ f x v) - fderiv ℝ (fderiv ℝ f) xBar (y - x) v := by
            simp only [sub_apply]
      _ = (∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) v) -
            ∫ _t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) xBar (y - x) v := by
            rw [h1]; nth_rw 1 [h2]
      _ = ∫ t in (0 : ℝ)..1,
            (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x) v := by
            rw [← intervalIntegral.integral_sub hint1 hint2]
            simp only [sub_apply]
  rw [Real.norm_eq_abs] at *
  change |(fderiv ℝ f y - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) xBar (y - x)) v| ≤ _
  rw [hdiff, ← Real.norm_eq_abs]
  have hint_norm :
      IntervalIntegrable (fun t : ℝ ↦
        ‖(fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x) v‖)
        MeasureTheory.volume 0 1 :=
    ((intervalIntegrable_sndFDeriv_line_apply hΩ hf hseg' (y - x) v).sub
      intervalIntegrable_const).norm
  have hle_int := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume)
    (f := fun t : ℝ ↦
      (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x) v)
    zero_le_one
  have hbound_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x) v‖ ≤
        L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖ * ‖v‖ := fun t ht ↦ by
    have hz : x + t • (y - x) ∈ segment ℝ x y := by
      simpa only [add_sub_cancel] using add_smul_mem_segment_add (x := x) (p := y - x) ht
    have h1 := ((fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) -
      fderiv ℝ (fderiv ℝ f) xBar) (y - x)).le_opNorm v
    have h2 := (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) -
      fderiv ℝ (fderiv ℝ f) xBar).le_opNorm (y - x)
    have h3 := hLip (x + t • (y - x)) hz
    have h4 := norm_add_smul_sub_le_max x y xBar ht
    calc
      ‖(fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x) v‖
          ≤ ‖(fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar) (y - x)‖ *
              ‖v‖ := h1
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) - fderiv ℝ (fderiv ℝ f) xBar‖ *
              ‖y - x‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
      _ ≤ (L * ‖x + t • (y - x) - xBar‖ * ‖y - x‖) * ‖v‖ := by
          gcongr
      _ ≤ (L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖) * ‖v‖ := by
          gcongr
  have hconst_int : ∫ _t in (0 : ℝ)..1, L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖ * ‖v‖ =
      L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖ * ‖v‖ := by
    simp [intervalIntegral.integral_const]
  exact hle_int.trans ((intervalIntegral.integral_mono_on zero_le_one hint_norm
    intervalIntegrable_const hbound_pt).trans_eq hconst_int)

/-- Hessian-Lipschitz gradient Taylor remainder estimate on `EuclideanSpace ℝ ι`:
if
`‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f xBar) *ᵥ v)‖ ≤`
`L * ‖z - xBar‖ * ‖WithLp.toLp 2 v‖` along `segment ℝ x y`, then
`‖∇ f y - ∇ f x - WithLp.toLp 2 (hessianMatrix f xBar *ᵥ (y - x).ofLp)‖ ≤`
`L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖`. -/
theorem norm_gradient_sub_gradient_sub_hessianMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) {x y : EuclideanSpace ℝ ι} (xBar : EuclideanSpace ℝ ι)
    (hseg : segment ℝ x y ⊆ Ω) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z ∈ segment ℝ x y, ∀ v : ι → ℝ,
      ‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f xBar) *ᵥ v)‖ ≤
        L * ‖z - xBar‖ * ‖WithLp.toLp 2 v‖) :
    ‖∇ f y - ∇ f x - WithLp.toLp 2 (hessianMatrix f xBar *ᵥ (y - x).ofLp)‖ ≤
      L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖ := by
  have hseg' : segment ℝ x (x + (y - x)) ⊆ Ω := by simpa only [add_sub_cancel] using hseg
  let u : EuclideanSpace ℝ ι :=
    ∇ f y - ∇ f x - WithLp.toLp 2 (hessianMatrix f xBar *ᵥ (y - x).ofLp)
  have hu_ofLp : u.ofLp =
      (hessianMatrixAverage f x (y - x) - hessianMatrix f xBar) *ᵥ (y - x).ofLp := by
    have hgrad := gradient_sub_gradient_eq_integral_hessianMatrix_sub hΩ hf hseg
    change (∇ f y - ∇ f x).ofLp - hessianMatrix f xBar *ᵥ (y - x).ofLp = _
    rw [hgrad, sub_mulVec]
  have hcoord_int : ∀ j : ι,
      ((hessianMatrixAverage f x (y - x) - hessianMatrix f xBar) *ᵥ (y - x).ofLp) j =
        ∫ t in (0 : ℝ)..1,
          ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ (y - x).ofLp) j := by
    intro j
    have hint : ∀ k : ι,
        IntervalIntegrable (fun t : ℝ ↦
          (hessianMatrix f (x + t • (y - x)) j k - hessianMatrix f xBar j k) * (y - x).ofLp k)
          MeasureTheory.volume 0 1 := fun k ↦
      ((intervalIntegrable_hessianMatrix_entry hΩ hf hseg' j k).sub
        intervalIntegrable_const).mul_const ((y - x).ofLp k)
    simp only [mulVec, dotProduct, Matrix.sub_apply, hessianMatrixAverage_apply]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (intervalIntegrable_hessianMatrix_entry hΩ hf hseg' j k)
        intervalIntegrable_const]
    simp [intervalIntegral.integral_const]
  have hint_prod : ∀ j : ι,
      IntervalIntegrable (fun t : ℝ ↦
        u.ofLp j * ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ (y - x).ofLp) j)
        MeasureTheory.volume 0 1 := fun j ↦ by
    have hint_k : ∀ k : ι,
        IntervalIntegrable (fun t : ℝ ↦
          (hessianMatrix f (x + t • (y - x)) j k - hessianMatrix f xBar j k) * (y - x).ofLp k)
          MeasureTheory.volume 0 1 := fun k ↦
      ((intervalIntegrable_hessianMatrix_entry hΩ hf hseg' j k).sub
        intervalIntegrable_const).mul_const ((y - x).ofLp k)
    convert (IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_k k).const_mul (u.ofLp j) using 1
    ext t
    simp [mulVec, dotProduct]
  have hnorm_sq : ‖u‖ ^ 2 =
      ∫ t in (0 : ℝ)..1,
        ⟪u, WithLp.toLp 2 ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ
          (y - x).ofLp)⟫_ℝ := by
    have hu_sq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [dotProduct, sq]
    rw [hu_sq]
    nth_rw 2 [hu_ofLp]
    simp only [dotProduct]
    have hsum : (∑ j : ι, u.ofLp j *
        ((hessianMatrixAverage f x (y - x) - hessianMatrix f xBar) *ᵥ (y - x).ofLp) j) =
        ∑ j : ι, ∫ t in (0 : ℝ)..1, u.ofLp j *
          ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ (y - x).ofLp) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord_int j, intervalIntegral.integral_const_mul]
    rw [hsum, ← intervalIntegral.integral_finsetSum fun j _ ↦ hint_prod j]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hint_inner :
      IntervalIntegrable (fun t : ℝ ↦
        ⟪u, WithLp.toLp 2 ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ
          (y - x).ofLp)⟫_ℝ)
        MeasureTheory.volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_prod j using 1
    ext t
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hbound_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪u, WithLp.toLp 2 ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ
        (y - x).ofLp)⟫_ℝ ≤
        ‖u‖ * (L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖) := fun t ht ↦ by
    have hz : x + t • (y - x) ∈ segment ℝ x y := by
      simpa only [add_sub_cancel] using add_smul_mem_segment_add (x := x) (p := y - x) ht
    have hcs := real_inner_le_norm u
      (WithLp.toLp 2 ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ
        (y - x).ofLp))
    have hlip := hLip (x + t • (y - x)) hz (y - x).ofLp
    have hmax := norm_add_smul_sub_le_max x y xBar ht
    have hyx : WithLp.toLp 2 (y - x).ofLp = y - x := rfl
    rw [hyx] at hlip
    calc
      ⟪u, WithLp.toLp 2 ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ
          (y - x).ofLp)⟫_ℝ
          ≤ ‖u‖ * ‖WithLp.toLp 2 ((hessianMatrix f (x + t • (y - x)) - hessianMatrix f xBar) *ᵥ
              (y - x).ofLp)‖ := hcs
      _ ≤ ‖u‖ * (L * ‖x + t • (y - x) - xBar‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left hlip (norm_nonneg u)
      _ ≤ ‖u‖ * (L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖) := by
          gcongr
  have hsq_le : ‖u‖ ^ 2 ≤ ‖u‖ * (L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖) := by
    rw [hnorm_sq]
    have hconst : ‖u‖ * (L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖) =
        ∫ _t in (0 : ℝ)..1, ‖u‖ * (L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    exact intervalIntegral.integral_mono_on
      zero_le_one hint_inner intervalIntegrable_const hbound_pt
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    positivity
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    rw [sq] at hsq_le
    exact le_of_mul_le_mul_left hsq_le hupos

/-- Global $C^2$ corollary of `Optimization.norm_gradient_sub_gradient_sub_hessianMatrix_le`. -/
theorem norm_gradient_sub_gradient_sub_hessianMatrix_le_of_contDiff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x y xBar : EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z ∈ segment ℝ x y, ∀ v : ι → ℝ,
      ‖WithLp.toLp 2 ((hessianMatrix f z - hessianMatrix f xBar) *ᵥ v)‖ ≤
        L * ‖z - xBar‖ * ‖WithLp.toLp 2 v‖) :
    ‖∇ f y - ∇ f x - WithLp.toLp 2 (hessianMatrix f xBar *ᵥ (y - x).ofLp)‖ ≤
      L * max ‖y - xBar‖ ‖x - xBar‖ * ‖y - x‖ :=
  norm_gradient_sub_gradient_sub_hessianMatrix_le isOpen_univ hf.contDiffOn xBar
    (subset_univ _) hL hLip

end HessianTaylorError

/-! ### 5. Positive Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma hasFDerivAt_coord_sq2 (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

/-- **Positive quadratic witness on `EuclideanSpace ℝ (Fin 2)`**:
`f x = (1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)` is $C^2$, has constant symmetric positive-definite
averaged Hessian `diag(1, 2)` satisfying exact Rayleigh bounds `m = 1, M = 2`, satisfies
`(∇ f (x + p) - ∇ f x).ofLp = H *ᵥ p.ofLp`, and attains the sharpness of
`dotProduct_mulVec_self_sq_le_of_bounds` at `s = ![0, 1]`. -/
theorem exists_hessianMatrixAverage_quadratic_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ),
      ContDiff ℝ 2 f ∧
      H = Matrix.of ![![1, 0], ![0, 2]] ∧
      H.IsSymm ∧
      H.PosDef ∧
      (∀ x p : EuclideanSpace ℝ (Fin 2),
        hessianMatrixAverage f x p = H ∧
        (∇ f (x + p) - ∇ f x).ofLp = H *ᵥ p.ofLp) ∧
      (∀ v : Fin 2 → ℝ, 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ 2 * (v ⬝ᵥ v)) ∧
      ((H *ᵥ ![0, 1]) ⬝ᵥ (H *ᵥ ![0, 1]) = 2 * (![0, 1] ⬝ᵥ (H *ᵥ ![0, 1]))) := by
  let f : R2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2)
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  have hcd : ContDiff ℝ 2 f :=
    contDiff_const.mul
      (((proj2 0).contDiff.pow 2).add (contDiff_const.mul ((proj2 1).contDiff.pow 2)))
  have hfd : ∀ z : R2, fderiv ℝ f z = (z 0) • proj2 0 + (2 * z 1) • proj2 1 := fun z ↦ by
    have h1 := ((hasFDerivAt_coord_sq2 0 z).add
      ((hasFDerivAt_coord_sq2 1 z).const_mul (2 : ℝ))).const_mul (1 / 2 : ℝ)
    convert h1.fderiv using 1
    ext v
    simp [proj2]
    ring
  have hfderiv2 : ∀ z : R2,
      fderiv ℝ (fderiv ℝ f) z = (proj2 0).smulRight (proj2 0) +
        ((2 : ℝ) • proj2 1).smulRight (proj2 1) := fun z ↦ by
    have hEq : fderiv ℝ f = fun y : R2 ↦ (y 0) • proj2 0 + (2 * y 1) • proj2 1 := funext hfd
    rw [hEq]
    have d0 : HasFDerivAt (fun y : R2 ↦ (y 0) • proj2 0) ((proj2 0).smulRight (proj2 0)) z :=
      (proj2 0).hasFDerivAt.smul_const (proj2 0)
    have d1 : HasFDerivAt (fun y : R2 ↦ (2 * y 1) • proj2 1)
        (((2 : ℝ) • proj2 1).smulRight (proj2 1)) z :=
      (((proj2 1).hasFDerivAt (x := z)).const_mul (2 : ℝ)).smul_const (proj2 1)
    exact (d0.add d1).fderiv
  have hHess : ∀ z : R2, hessianMatrix f z = H := fun z ↦ by
    ext j k
    rw [hessianMatrix_apply, hfderiv2 z]
    fin_cases j <;> fin_cases k <;> norm_num [H, proj2]
  have havg : ∀ x p : R2, hessianMatrixAverage f x p = H := fun x p ↦ by
    ext j k
    rw [hessianMatrixAverage_apply]
    simp only [hHess, intervalIntegral.integral_const, sub_zero, one_smul]
  have hH_symm : H.IsSymm := by
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [H]
  have hbounds : ∀ v : Fin 2 → ℝ, 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ 2 * (v ⬝ᵥ v) :=
    fun v ↦ by
      have hv : v ⬝ᵥ (H *ᵥ v) = (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
        simp [H, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      have hvv : v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two]
        ring
      rw [hv, hvv]
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hposdef : H.PosDef := by
    have h := hessianMatrixAverage_posDef isOpen_univ hcd.contDiffOn (x := (0 : R2)) (p := 0)
      (subset_univ _) zero_lt_one fun z _ v ↦ by
        rw [hHess z]
        exact (hbounds v).1
    simpa only [havg 0 0] using h
  refine ⟨f, H, hcd, rfl, hH_symm, hposdef, fun x p ↦ ⟨havg x p, ?_⟩, hbounds, ?_⟩
  · simpa only [havg x p] using
      gradient_sub_gradient_eq_integral_hessianMatrix_of_contDiff hcd x p
  · simp [H, dotProduct, mulVec, Fin.sum_univ_two]

/-- **Sharpness witness for `fderiv_sub_fderiv_eq_integral`**:
for `abs : ℝ → ℝ` (which fails $C^2$ regularity at `0 ∈ segment ℝ (-1) 1`),
`fderiv ℝ abs 1 1 - fderiv ℝ abs (-1) 1 = 2 ≠ 0 = ∫ t in (0 : ℝ)..1, ...`. -/
theorem exists_not_fderiv_sub_fderiv_eq_integral_of_abs :
    ∃ (f : ℝ → ℝ) (x p v : ℝ),
      fderiv ℝ f (x + p) v - fderiv ℝ f x v ≠
        ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (x + t • p) p v := by
  refine ⟨(abs : ℝ → ℝ), (-1 : ℝ), (2 : ℝ), (1 : ℝ), ?_⟩
  have hplus : fderiv ℝ (abs : ℝ → ℝ) ((-1 : ℝ) + 2) 1 = 1 := by
    rw [show (-1 : ℝ) + 2 = (1 : ℝ) by norm_num]
    have hd : HasDerivAt (abs : ℝ → ℝ) 1 1 := (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (Ioi_mem_nhds (zero_lt_one' ℝ)) fun y hy ↦ abs_of_pos hy
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hd.hasFDerivAt.fderiv
  have hminus : fderiv ℝ (abs : ℝ → ℝ) (-1 : ℝ) 1 = -1 := by
    have hd : HasDerivAt (abs : ℝ → ℝ) (-1) (-1) :=
      (hasDerivAt_id (-1 : ℝ)).neg.congr_of_eventuallyEq <|
        Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun y hy ↦
          abs_of_neg hy
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hd.hasFDerivAt.fderiv
  have hae : ∀ t ∈ (Set.Ioc (0 : ℝ) 1), t ≠ (1 / 2 : ℝ) →
      fderiv ℝ (fderiv ℝ (abs : ℝ → ℝ)) (-1 + t • 2) 2 1 = 0 := by
    intro t _ ht
    have hne : (-1 : ℝ) + t • (2 : ℝ) ≠ 0 := by
      simp only [smul_eq_mul]
      intro h0
      exact ht (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : fderiv ℝ (abs : ℝ → ℝ) =ᶠ[𝓝 (-1 + t • 2)]
          fun _ ↦ -ContinuousLinearMap.id ℝ ℝ := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        have hd : HasDerivAt (abs : ℝ → ℝ) (-1) y :=
          (hasDerivAt_id y).neg.congr_of_eventuallyEq <|
            Filter.Eventually.mono (Iio_mem_nhds hy) fun z hz ↦ abs_of_neg hz
        refine ContinuousLinearMap.ext fun w ↦ ?_
        simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L w) hd.hasFDerivAt.fderiv
      rw [hev.fderiv_eq]
      simp
    · have hev : fderiv ℝ (abs : ℝ → ℝ) =ᶠ[𝓝 (-1 + t • 2)]
          fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        have hd : HasDerivAt (abs : ℝ → ℝ) 1 y := (hasDerivAt_id y).congr_of_eventuallyEq <|
          Filter.Eventually.mono (Ioi_mem_nhds hy) fun z hz ↦ abs_of_pos hz
        refine ContinuousLinearMap.ext fun w ↦ ?_
        simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L w) hd.hasFDerivAt.fderiv
      rw [hev.fderiv_eq]
      simp
  have hint0 : ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ (abs : ℝ → ℝ)) (-1 + t • 2) 2 1 = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hae_meas : (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ (abs : ℝ → ℝ)) (-1 + t • 2) 2 1) =ᵐ[
        MeasureTheory.volume.restrict (Ioc 0 1)] 0 := by
      have hsingle : ({(1 / 2 : ℝ)} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
        rw [MeasureTheory.mem_ae_iff, compl_compl]
        exact MeasureTheory.measure_singleton (1 / 2 : ℝ)
      have hsub := MeasureTheory.ae_restrict_of_ae (s := Ioc (0 : ℝ) 1) hsingle
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hsub] with t ht hne
      exact hae t ht hne
    rw [MeasureTheory.integral_congr_ae hae_meas]
    simp
  rw [hplus, hminus, hint0]
  norm_num

/-- **Symmetry sharpness witness for `dotProduct_mulVec_self_sq_le_of_bounds`**:
the non-symmetric matrix `Matrix.of ![![1, 2], ![-2, 1]]` satisfies
`0 ≤ v ⬝ᵥ (H *ᵥ v) ≤ 1 * (v ⬝ᵥ v)` for all `v`, yet fails
`(H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ 1 * (s ⬝ᵥ (H *ᵥ s))` at `s = ![1, 0]`. -/
theorem exists_not_dotProduct_mulVec_self_sq_le_without_isSymm :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ) (s : Fin 2 → ℝ),
      ¬ H.IsSymm ∧
      (∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ M * (v ⬝ᵥ v)) ∧
      M * (s ⬝ᵥ (H *ᵥ s)) < (H *ᵥ s) ⬝ᵥ (H *ᵥ s) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![-2, 1]]
  refine ⟨H, 1, ![1, 0], ?_, fun v ↦ ?_, ?_⟩
  · intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    norm_num [H] at h01
  · have hq : v ⬝ᵥ (H *ᵥ v) = (v 0) ^ 2 + (v 1) ^ 2 := by
      simp [H, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    have hvv : v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [hq, hvv]
    exact ⟨by positivity, by linarith⟩
  · simp [H, dotProduct, mulVec, Fin.sum_univ_two]

/-- **Positive-semidefiniteness sharpness witness for `dotProduct_mulVec_self_sq_le_of_bounds`**:
the negative definite symmetric matrix `Matrix.of ![![-1]]` satisfies
`v ⬝ᵥ (H *ᵥ v) ≤ 1 * (v ⬝ᵥ v)` for all `v`, yet fails
`(H *ᵥ s) ⬝ᵥ (H *ᵥ s) ≤ 1 * (s ⬝ᵥ (H *ᵥ s))` at `s = ![1]`. -/
theorem exists_not_dotProduct_mulVec_self_sq_le_without_nonneg :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (M : ℝ) (s : Fin 1 → ℝ),
      H.IsSymm ∧
      (∀ v : Fin 1 → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ M * (v ⬝ᵥ v)) ∧
      M * (s ⬝ᵥ (H *ᵥ s)) < (H *ᵥ s) ⬝ᵥ (H *ᵥ s) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1]]
  refine ⟨H, 1, ![1], ?_, fun v ↦ ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    rfl
  · simp only [H, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0)]
  · simp [H, dotProduct, mulVec]

end Witnesses

end Optimization
