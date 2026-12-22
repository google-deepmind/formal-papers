module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Normalized Complete Nevanlinna--Pick and de Branges--Rovnyak Kernels

Normalized complete Nevanlinna--Pick kernels and spaces, normalized de Branges--Rovnyak kernels and
spaces on the complex unit ball $\mathbb{B}_d$, diagonal monomial power-series criteria, the
Parseval/orthogonal-monomial characterization of scalar reproducing kernels on $\mathbb{B}_d$, the
scalar-kernel-matrix bridge to Mathlib's `RKHS.OfKernel`, and nontrivial positive and negative
witnesses (the Drury--Arveson kernel, constant non-normalized kernels, and the Bergman kernel).

## Main declarations

- Unit-ball geometry (`PaperLib.RKHS`): `mem_ball_zero_one_iff_sum_norm_sq_lt_one`,
  `sum_norm_mul_star_lt_one`, `norm_inner_lt_one_of_mem_ball`,
  `one_sub_inner_ne_zero_of_mem_ball`.
- Scalar kernel matrices (`PaperLib.RKHS`): `scalarKernelMatrix`,
  `posSemidef_scalarKernelMatrix_of_inner`, `posSemidef_scalarKernelMatrix_iff`.
- Complete Nevanlinna--Pick and de Branges--Rovnyak predicates (`PaperLib.RKHS`):
  `IsNormalizedCompleteNPKernel`, `IsNormalizedDeBrangesRovnyakKernel`,
  `IsNormalizedCompleteNPSpace`, `IsNormalizedDeBrangesRovnyakSpace`.
- Diagonal power-series criteria (`PaperLib.RKHS`): `summable_diagonalMonomialSeries`,
  `one_sub_tsum_diagonalMonomial_ne_zero`, `isNormalizedCompleteNPKernel_of_nonneg_renewal`,
  `isNormalizedCompleteNPKernel_of_eq_inv_one_sub_tsum`,
  `isNormalizedDeBrangesRovnyakKernel_of_nonneg_coeff`,
  `isNormalizedDeBrangesRovnyakKernel_of_eq_div_one_sub_inner`.
- Orthogonal-monomial RKHSs and diagonal kernels (`PaperLib.RKHS`):
  `diagonalMonomialKernel`, `posSemidef_diagonalMonomialKernel`,
  `hasSum_hilbertBasis_mul_star_kernel`, `monomial_ne_zero_of_eval_eq`,
  `hasSum_kernel_of_orthogonal_monomials`, `kernel_eq_tsum_of_orthogonal_monomials`,
  `kernel_eq_diagonalMonomialKernel_of_orthogonal_monomials`,
  `summable_diag_of_orthogonal_monomials`.
- Drury--Arveson kernel and nontrivial positive/negative witnesses (`PaperLib.RKHS`):
  `druryArvesonKernel`, `isNormalizedCompleteNPKernel_druryArvesonKernel`,
  `isNormalizedDeBrangesRovnyakKernel_druryArvesonKernel`,
  `posSemidef_scalarKernelMatrix_druryArvesonKernel`,
  `exists_nontrivial_isNormalizedCompleteNPSpace_and_deBrangesRovnyakSpace`,
  `not_isNormalizedCompleteNPKernel_const_two`,
  `not_isNormalizedDeBrangesRovnyakKernel_const_two`,
  `exists_nontrivial_not_isNormalizedCompleteNPSpace_and_deBrangesRovnyakSpace`,
  `not_isNormalizedCompleteNPKernel_bergman`,
  `not_isNormalizedDeBrangesRovnyakKernel_bergman`.

## References

* Stefan Richter, Jesse Sautel, *Multivariable versions of a lemma of Kaluza's*,
  arXiv:2208.07349 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped InnerProductSpace ComplexConjugate ComplexOrder lp ENNReal

universe u

namespace PaperLib.RKHS

/-! ### Unit-ball geometry and Cauchy--Schwarz bounds -/

section BallGeometry

/-- A vector `z` lies in the open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1`
if and only if `∑ j : Fin d, ‖z j‖ ^ 2 < 1`. -/
theorem mem_ball_zero_one_iff_sum_norm_sq_lt_one {d : ℕ}
    (z : EuclideanSpace ℂ (Fin d)) :
    z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↔ ∑ j : Fin d, ‖z j‖ ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← PiLp.norm_sq_eq_of_L2]
  exact ⟨fun hz ↦ by nlinarith [norm_nonneg z], fun hz ↦ by nlinarith [norm_nonneg z]⟩

/-- For `z, w` in the open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1`,
`∑ j : Fin d, ‖z j * star (w j)‖ < 1`. -/
theorem sum_norm_mul_star_lt_one {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ∑ j : Fin d, ‖z j * star (w j)‖ < 1 := by
  have hz' := (mem_ball_zero_one_iff_sum_norm_sq_lt_one z).mp hz
  have hw' := (mem_ball_zero_one_iff_sum_norm_sq_lt_one w).mp hw
  have hz_nn : 0 ≤ ∑ j : Fin d, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_nn : 0 ≤ ∑ j : Fin d, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z j‖) (fun j ↦ ‖w j‖)
  have hsum_nn : 0 ≤ ∑ j : Fin d, ‖z j‖ * ‖w j‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hlt : ∑ j : Fin d, ‖z j‖ * ‖w j‖ < 1 := by nlinarith
  simpa only [norm_mul, norm_star] using hlt

/-- For `z, w` in the open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1`,
`‖⟪w, z⟫_ℂ‖ < 1`. -/
theorem norm_inner_lt_one_of_mem_ball {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ‖⟪w, z⟫_ℂ‖ < 1 := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  exact (norm_inner_le_norm w z).trans_lt (by nlinarith [norm_nonneg z, norm_nonneg w])

/-- For `z, w` in the open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1`,
the denominator `1 - ⟪w, z⟫_ℂ` is nonzero. -/
theorem one_sub_inner_ne_zero_of_mem_ball {d : ℕ} {z w : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    1 - ⟪w, z⟫_ℂ ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hlt := norm_inner_lt_one_of_mem_ball hz hw
  rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

end BallGeometry

/-! ### Scalar kernel matrices and positive semidefiniteness -/

section ScalarKernelMatrixBase

/-- Operator-valued kernel matrix `X × X → (ℂ →L[ℂ] ℂ)` associated with a scalar complex kernel
`k : X → X → ℂ`, sending `(z, w)` to scalar multiplication by `k z w`. -/
def scalarKernelMatrix {X : Type*} (k : X → X → ℂ) : Matrix X X (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun z w ↦ (k z w) • ContinuousLinearMap.id ℂ ℂ

/-- Definitional equation for `PaperLib.RKHS.scalarKernelMatrix`. -/
theorem scalarKernelMatrix_def {X : Type*} (k : X → X → ℂ) :
    scalarKernelMatrix k = Matrix.of fun z w ↦ (k z w) • ContinuousLinearMap.id ℂ ℂ := by
  rfl

/-- Entry evaluation of `PaperLib.RKHS.scalarKernelMatrix`. -/
theorem scalarKernelMatrix_apply {X : Type*} (k : X → X → ℂ) (z w : X) :
    scalarKernelMatrix k z w = (k z w) • ContinuousLinearMap.id ℂ ℂ := by
  rfl

/-- Applying the `(z, w)` operator entry of `scalarKernelMatrix k` to `1` recovers `k z w`. -/
theorem scalarKernelMatrix_apply_one {X : Type*} (k : X → X → ℂ) (z w : X) :
    scalarKernelMatrix k z w 1 = k z w := by
  simp [scalarKernelMatrix_apply]

/-- `scalarKernelMatrix k` is Hermitian if and only if `k` is Hermitian (`star (k w z) = k z w`). -/
theorem isHermitian_scalarKernelMatrix_iff {X : Type*} (k : X → X → ℂ) :
    (scalarKernelMatrix k).IsHermitian ↔ ∀ z w : X, star (k w z) = k z w := by
  have hstar : ∀ c : ℂ,
      star (c • ContinuousLinearMap.id ℂ ℂ) = star c • ContinuousLinearMap.id ℂ ℂ := fun c ↦ by
    rw [star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
  constructor
  · intro h z w
    have hzw := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (h.apply z w)
    simpa only [scalarKernelMatrix_apply, hstar, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using hzw
  · intro h
    ext z w
    simp only [Matrix.conjTranspose_apply, scalarKernelMatrix_apply, hstar, h z w]

/-- Every scalar kernel of the inner-product form `k z w = ⟪v w, v z⟫_ℂ` induces a positive
semidefinite operator-valued kernel matrix `scalarKernelMatrix k`. -/
theorem posSemidef_scalarKernelMatrix_of_inner {X K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : X → K) :
    (scalarKernelMatrix (fun z w ↦ ⟪v w, v z⟫_ℂ)).PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨(isHermitian_scalarKernelMatrix_iff _).mpr fun z w ↦ ?_, fun vv ↦ ?_⟩
  · rw [RCLike.star_def, inner_conj_symm]
  · let u : K := vv.sum fun x w ↦ (star w) • v x
    have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪scalarKernelMatrix (fun z w ↦ ⟪v w, v z⟫_ℂ) x' x w, w'⟫_ℂ) = ⟪u, u⟫_ℂ := by
      have hu : ⟪u, u⟫_ℂ = vv.sum fun x w ↦ vv.sum fun x' w' ↦
          w * star w' * ⟪v x, v x'⟫_ℂ := by
        simp only [u, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.star_def, starRingEnd_self_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        ring
      rw [hu, Finsupp.sum_comm]
      refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ ?_
      simp only [scalarKernelMatrix_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, map_mul,
        inner_conj_symm, RCLike.star_def]
      ring
    rw [hsum, inner_self_re_eq_norm]
    exact norm_nonneg _

/-- If a scalar kernel `k` equals `fun z w ↦ ⟪v w, v z⟫_ℂ` pointwise, then
`scalarKernelMatrix k` is positive semidefinite. -/
theorem posSemidef_scalarKernelMatrix_of_eq_inner {X K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {k : X → X → ℂ} (v : X → K)
    (hk : ∀ z w, k z w = ⟪v w, v z⟫_ℂ) :
    (scalarKernelMatrix k).PosSemidef := by
  have heq : k = fun z w ↦ ⟪v w, v z⟫_ℂ := funext fun z ↦ funext fun w ↦ hk z w
  rw [heq]
  exact posSemidef_scalarKernelMatrix_of_inner v

/-- `scalarKernelMatrix k` is positive semidefinite as an operator-valued matrix if and only if
`Matrix.of k` is positive semidefinite as a scalar complex matrix. -/
theorem posSemidef_scalarKernelMatrix_iff {X : Type*} (k : X → X → ℂ) :
    (scalarKernelMatrix k).PosSemidef ↔ (Matrix.of k).PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel', Matrix.PosSemidef]
  have hherm : (scalarKernelMatrix k).IsHermitian ↔ (Matrix.of k).IsHermitian := by
    rw [isHermitian_scalarKernelMatrix_iff]
    constructor
    · intro h
      ext z w
      exact h z w
    · intro h z w
      exact h.apply z w
  have hterm : ∀ (hH : ∀ z w, star (k w z) = k z w) (vv : X →₀ ℂ),
      (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪scalarKernelMatrix k x' x w, w'⟫_ℂ) =
        vv.sum fun x w ↦ vv.sum fun x' w' ↦ star w * k x x' * w' := fun hH vv ↦ by
    refine Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ ?_
    simp only [scalarKernelMatrix_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, map_mul, ← RCLike.star_def,
      hH x x']
    ring
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨hherm.mp hH, fun vv ↦ ?_⟩,
    fun ⟨hH, hpos⟩ ↦ ⟨hherm.mpr hH, fun vv ↦ ?_⟩⟩
  · have hH' : ∀ z w, star (k w z) = k z w := (isHermitian_scalarKernelMatrix_iff k).mp hH
    let s : ℂ := vv.sum fun x w ↦ vv.sum fun x' w' ↦ star w * k x x' * w'
    have hself : star s = s := by
      simp only [s, Finsupp.sum, star_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      simp only [star_mul, star_star, hH' x x']
      ring
    change 0 ≤ s
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hp := hpos vv
      rw [RCLike.re_to_complex, hterm hH' vv] at hp
      exact hp
    · have him := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
  · have hH' : ∀ z w, star (k w z) = k z w := fun z w ↦ hH.apply z w
    rw [RCLike.re_to_complex, hterm hH' vv]
    simpa only [Matrix.of_apply] using (Complex.nonneg_iff.mp (hpos vv)).1

private lemma posSemidef_scalarKernelMatrix_zero {X : Type*} :
    (scalarKernelMatrix (fun _ _ : X ↦ (0 : ℂ))).PosSemidef :=
  posSemidef_scalarKernelMatrix_of_eq_inner (fun _ : X ↦ (0 : ℂ)) fun _ _ ↦ by simp

private lemma posSemidef_scalarKernelMatrix_add {X : Type*} {k₁ k₂ : X → X → ℂ}
    (hk₁ : (scalarKernelMatrix k₁).PosSemidef) (hk₂ : (scalarKernelMatrix k₂).PosSemidef) :
    (scalarKernelMatrix (fun z w ↦ k₁ z w + k₂ z w)).PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel'] at hk₁ hk₂ ⊢
  have hH₁ := (isHermitian_scalarKernelMatrix_iff k₁).mp hk₁.1
  have hH₂ := (isHermitian_scalarKernelMatrix_iff k₂).mp hk₂.1
  refine ⟨(isHermitian_scalarKernelMatrix_iff _).mpr fun z w ↦ by rw [star_add, hH₁ z w, hH₂ z w],
    fun vv ↦ ?_⟩
  have hterm : ∀ x w x' w', ⟪scalarKernelMatrix (fun z w ↦ k₁ z w + k₂ z w) x' x w, w'⟫_ℂ =
      ⟪scalarKernelMatrix k₁ x' x w, w'⟫_ℂ + ⟪scalarKernelMatrix k₂ x' x w, w'⟫_ℂ :=
    fun _ _ _ _ ↦ by
      simp only [scalarKernelMatrix_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, add_mul, RCLike.inner_apply, map_add]; ring
  have hsplit : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪scalarKernelMatrix (fun z w ↦ k₁ z w + k₂ z w) x' x w, w'⟫_ℂ) =
      (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪scalarKernelMatrix k₁ x' x w, w'⟫_ℂ) +
      (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪scalarKernelMatrix k₂ x' x w, w'⟫_ℂ) := by
    simp only [hterm, Finsupp.sum]; simp_rw [Finset.sum_add_distrib]
  rw [hsplit, map_add]; exact add_nonneg (hk₁.2 vv) (hk₂.2 vv)

private lemma posSemidef_scalarKernelMatrix_smul_nonneg {X : Type*} {r : ℝ} (hr : 0 ≤ r)
    {k : X → X → ℂ} (hk : (scalarKernelMatrix k).PosSemidef) :
    (scalarKernelMatrix (fun z w ↦ (r : ℂ) * k z w)).PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel'] at hk ⊢
  have hH := (isHermitian_scalarKernelMatrix_iff k).mp hk.1
  refine ⟨(isHermitian_scalarKernelMatrix_iff _).mpr fun z w ↦ by
    rw [star_mul, hH z w, Complex.star_def, Complex.conj_ofReal, mul_comm], fun vv ↦ ?_⟩
  have hterm : ∀ x w x' w', ⟪scalarKernelMatrix (fun z w ↦ (r : ℂ) * k z w) x' x w, w'⟫_ℂ =
      (r : ℂ) * ⟪scalarKernelMatrix k x' x w, w'⟫_ℂ := fun _ _ _ _ ↦ by
    simp only [scalarKernelMatrix_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪scalarKernelMatrix (fun z w ↦ (r : ℂ) * k z w) x' x w, w'⟫_ℂ) =
      (r : ℂ) * (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪scalarKernelMatrix k x' x w, w'⟫_ℂ) := by simp only [hterm, Finsupp.sum, Finset.mul_sum]
  rw [hsum, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg hr (hk.2 vv)

private lemma posSemidef_scalarKernelMatrix_mul_conj {X : Type*} {k : X → X → ℂ}
    (hk : (scalarKernelMatrix k).PosSemidef) (f : X → ℂ) :
    (scalarKernelMatrix (fun z w ↦ f z * star (f w) * k z w)).PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel'] at hk ⊢
  have hH := (isHermitian_scalarKernelMatrix_iff k).mp hk.1
  refine ⟨(isHermitian_scalarKernelMatrix_iff _).mpr fun z w ↦ by
    simp only [star_mul, star_star, hH z w]; ring, fun vv ↦ ?_⟩
  let ww : X →₀ ℂ := Finsupp.onFinset vv.support (fun x ↦ vv x * star (f x))
    fun _ hx ↦ Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx)
  have hww_sub : ww.support ⊆ vv.support := Finsupp.support_onFinset_subset
  have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
      ⟪scalarKernelMatrix (fun z w ↦ f z * star (f w) * k z w) x' x w, w'⟫_ℂ) =
      ww.sum fun x w ↦ ww.sum fun x' w' ↦ ⟪scalarKernelMatrix k x' x w, w'⟫_ℂ := by
    rw [Finsupp.sum_of_support_subset ww hww_sub _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.sum_of_support_subset ww hww_sub _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    simp only [ww, Finsupp.onFinset_apply, scalarKernelMatrix_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, map_mul,
      ← RCLike.star_def, star_star]
    ring
  rw [hsum]; exact hk.2 ww

private lemma posSemidef_scalarKernelMatrix_finset_sum {X ι : Type*}
    (s : Finset ι) {f : ι → X → X → ℂ}
    (hf : ∀ i ∈ s, (scalarKernelMatrix (f i)).PosSemidef) :
    (scalarKernelMatrix (fun z w ↦ ∑ i ∈ s, f i z w)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using posSemidef_scalarKernelMatrix_zero
  | @insert a s ha ih =>
    have heq : (fun z w ↦ ∑ i ∈ insert a s, f i z w) =
        fun z w ↦ f a z w + ∑ i ∈ s, f i z w := by ext z w; exact Finset.sum_insert ha
    rw [heq]
    exact posSemidef_scalarKernelMatrix_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι κ : Type*} {l : Filter ι}
    (s : Finset κ) {f : κ → ι → ℂ} {g : κ → ℂ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (g a))) :
    Filter.Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma posSemidef_scalarKernelMatrix_tsum' {X ι : Type*}
    {f : ι → X → X → ℂ} {k : X → X → ℂ}
    (hf : ∀ i, (scalarKernelMatrix (f i)).PosSemidef)
    (hsum : ∀ z w : X, HasSum (fun i ↦ f i z w) (k z w)) :
    (scalarKernelMatrix k).PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel']
  have hfin : ∀ s : Finset ι, (scalarKernelMatrix (fun z w ↦ ∑ i ∈ s, f i z w)).PosSemidef :=
    fun s ↦ posSemidef_scalarKernelMatrix_finset_sum s fun i _ ↦ hf i
  refine ⟨(isHermitian_scalarKernelMatrix_iff _).mpr fun z w ↦ ?_, fun vv ↦ ?_⟩
  · have heq : ∀ s : Finset ι, star (∑ i ∈ s, f i w z) = ∑ i ∈ s, f i z w := fun s ↦
      (isHermitian_scalarKernelMatrix_iff _).mp
        ((_root_.RKHS.posSemidef_iff_re_sum_kernel').mp (hfin s)).1 z w
    exact tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hsum w z))
      ((hsum z w).congr fun s ↦ (heq s).symm)
  · have hq_tend : Filter.Tendsto (fun s : Finset ι ↦ RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦
        ⟪scalarKernelMatrix (fun z w ↦ ∑ i ∈ s, f i z w) x' x w, w'⟫_ℂ)) Filter.atTop
        (nhds (RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦
          ⟪scalarKernelMatrix k x' x w, w'⟫_ℂ))) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_finset_sum' vv.support fun x _ ↦ tendsto_finset_sum' vv.support fun x' _ ↦ ?_)
      have hterm : ∀ F : X → X → ℂ,
          ⟪scalarKernelMatrix F x' x (vv x), vv x'⟫_ℂ =
            star (vv x) * vv x' * star (F x' x) := fun F ↦ by
        simp only [scalarKernelMatrix_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, map_mul,
          ← RCLike.star_def]; ring
      simp_rw [hterm]
      exact (continuous_star.continuousAt.tendsto.comp (hsum x' x)).const_mul _
    exact ge_of_tendsto hq_tend (Filter.Eventually.of_forall fun s ↦
      ((_root_.RKHS.posSemidef_iff_re_sum_kernel').mp (hfin s)).2 vv)

end ScalarKernelMatrixBase

/-! ### Normalized complete Nevanlinna--Pick and de Branges--Rovnyak kernels and spaces -/

section Definitions

/-- A complex kernel `k : X → X → ℂ` is a *normalized complete Nevanlinna--Pick kernel*
(normalized at `x₀ : X`) if there exist an auxiliary complex Hilbert space `K` and a map
`Q : X → K` with `Q x₀ = 0` and `‖Q z‖ < 1` for all `z : X` such that
`k z w = (1 - ⟪Q w, Q z⟫_ℂ)⁻¹` for all `z, w : X`. -/
def IsNormalizedCompleteNPKernel {X : Type u} (x₀ : X) (k : X → X → ℂ) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (Q : X → K), Q x₀ = 0 ∧ (∀ z : X, ‖Q z‖ < 1) ∧
      ∀ z w : X, k z w = (1 - ⟪Q w, Q z⟫_ℂ)⁻¹

/-- Characterization of `PaperLib.RKHS.IsNormalizedCompleteNPKernel`. -/
theorem isNormalizedCompleteNPKernel_iff {X : Type u} {x₀ : X} {k : X → X → ℂ} :
    IsNormalizedCompleteNPKernel x₀ k ↔
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (Q : X → K), Q x₀ = 0 ∧ (∀ z : X, ‖Q z‖ < 1) ∧
          ∀ z w : X, k z w = (1 - ⟪Q w, Q z⟫_ℂ)⁻¹ := by
  rfl

/-- Transfer `IsNormalizedCompleteNPKernel` across pointwise equal kernels. -/
theorem IsNormalizedCompleteNPKernel.congr {X : Type u} {x₀ : X} {k₁ k₂ : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k₁) (h : ∀ z w, k₁ z w = k₂ z w) :
    IsNormalizedCompleteNPKernel x₀ k₂ := by
  obtain ⟨K, instN, instI, instC, Q, hQ0, hQlt, heq⟩ := hk
  exact ⟨K, instN, instI, instC, Q, hQ0, hQlt, fun z w ↦ (h z w).symm.trans (heq z w)⟩

/-- Pointwise equal kernels have the same `IsNormalizedCompleteNPKernel` property. -/
theorem isNormalizedCompleteNPKernel_congr {X : Type u} {x₀ : X} {k₁ k₂ : X → X → ℂ}
    (h : ∀ z w, k₁ z w = k₂ z w) :
    IsNormalizedCompleteNPKernel x₀ k₁ ↔ IsNormalizedCompleteNPKernel x₀ k₂ :=
  ⟨fun hk ↦ hk.congr h, fun hk ↦ hk.congr fun z w ↦ (h z w).symm⟩

/-- A normalized complete Nevanlinna--Pick kernel satisfies `k x₀ w = 1` for every `w`. -/
theorem IsNormalizedCompleteNPKernel.apply_left_zero {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k) (w : X) :
    k x₀ w = 1 := by
  obtain ⟨K, _, _, _, Q, hQ0, _, heq⟩ := hk
  simp [heq, hQ0]

/-- A normalized complete Nevanlinna--Pick kernel satisfies `k z x₀ = 1` for every `z`. -/
theorem IsNormalizedCompleteNPKernel.apply_right_zero {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k) (z : X) :
    k z x₀ = 1 := by
  obtain ⟨K, _, _, _, Q, hQ0, _, heq⟩ := hk
  simp [heq, hQ0]

/-- A normalized complete Nevanlinna--Pick kernel satisfies `k x₀ x₀ = 1`. -/
theorem IsNormalizedCompleteNPKernel.apply_zero {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k) :
    k x₀ x₀ = 1 :=
  hk.apply_left_zero x₀

/-- A normalized complete Nevanlinna--Pick kernel is everywhere nonzero. -/
theorem IsNormalizedCompleteNPKernel.ne_zero {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k) (z w : X) :
    k z w ≠ 0 := by
  obtain ⟨K, _, _, _, Q, _, hQlt, heq⟩ := hk
  rw [heq]
  refine inv_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
  have hw := hQlt w
  have hz := hQlt z
  have hprod : ‖Q w‖ * ‖Q z‖ < 1 := by nlinarith [norm_nonneg (Q w), norm_nonneg (Q z)]
  have hlt : ‖⟪Q w, Q z⟫_ℂ‖ < 1 := (norm_inner_le_norm (Q w) (Q z)).trans_lt hprod
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- A normalized complete Nevanlinna--Pick kernel is Hermitian symmetric: `star (k z w) = k w z`. -/
theorem IsNormalizedCompleteNPKernel.conj_symm {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k) (z w : X) :
    star (k z w) = k w z := by
  obtain ⟨K, _, _, _, Q, _, _, heq⟩ := hk
  rw [heq z w, heq w z, star_inv₀, star_sub, star_one, RCLike.star_def, inner_conj_symm]

/-- A complex kernel `k` on the open unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1` is
a *normalized de Branges--Rovnyak kernel* if `scalarKernelMatrix k` is positive semidefinite and
there exist an auxiliary complex Hilbert space `K` and a map
`B : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → K` with `B 0 = 0` such that
`k z w = (1 - ⟪B w, B z⟫_ℂ) / (1 - ⟪w, z⟫_ℂ)` for all `z, w` in the open unit ball. -/
def IsNormalizedDeBrangesRovnyakKernel (d : ℕ)
    (k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ) : Prop :=
  (scalarKernelMatrix k).PosSemidef ∧
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (B : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → K),
      B ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 0 ∧
        ∀ z w, k z w = (1 - ⟪B w, B z⟫_ℂ) /
          (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)

/-- Characterization of `PaperLib.RKHS.IsNormalizedDeBrangesRovnyakKernel`. -/
theorem isNormalizedDeBrangesRovnyakKernel_iff {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ} :
    IsNormalizedDeBrangesRovnyakKernel d k ↔
      (scalarKernelMatrix k).PosSemidef ∧
        ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (B : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → K),
          B ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 0 ∧
            ∀ z w, k z w = (1 - ⟪B w, B z⟫_ℂ) /
              (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ) := by
  rfl

/-- Every normalized de Branges--Rovnyak kernel induces a positive semidefinite scalar kernel
matrix. -/
theorem IsNormalizedDeBrangesRovnyakKernel.posSemidef_scalarKernelMatrix {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hk : IsNormalizedDeBrangesRovnyakKernel d k) :
    (scalarKernelMatrix k).PosSemidef :=
  hk.1

/-- Transfer `IsNormalizedDeBrangesRovnyakKernel` across pointwise equal kernels. -/
theorem IsNormalizedDeBrangesRovnyakKernel.congr {d : ℕ}
    {k₁ k₂ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hk : IsNormalizedDeBrangesRovnyakKernel d k₁) (h : ∀ z w, k₁ z w = k₂ z w) :
    IsNormalizedDeBrangesRovnyakKernel d k₂ := by
  have heq : k₁ = k₂ := funext fun z ↦ funext fun w ↦ h z w
  subst heq
  exact hk

/-- Pointwise equal kernels on the unit ball have the same `IsNormalizedDeBrangesRovnyakKernel`
property. -/
theorem isNormalizedDeBrangesRovnyakKernel_congr {d : ℕ}
    {k₁ k₂ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (h : ∀ z w, k₁ z w = k₂ z w) :
    IsNormalizedDeBrangesRovnyakKernel d k₁ ↔ IsNormalizedDeBrangesRovnyakKernel d k₂ :=
  ⟨fun hk ↦ hk.congr h, fun hk ↦ hk.congr fun z w ↦ (h z w).symm⟩

/-- A normalized de Branges--Rovnyak kernel satisfies `k 0 w = 1` for every `w` in the ball. -/
theorem IsNormalizedDeBrangesRovnyakKernel.apply_left_zero {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hk : IsNormalizedDeBrangesRovnyakKernel d k)
    (w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    k ⟨0, Metric.mem_ball_self zero_lt_one⟩ w = 1 := by
  obtain ⟨_, K, _, _, _, B, hB0, heq⟩ := hk
  simp [heq, hB0]

/-- A normalized de Branges--Rovnyak kernel satisfies `k z 0 = 1` for every `z` in the ball. -/
theorem IsNormalizedDeBrangesRovnyakKernel.apply_right_zero {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hk : IsNormalizedDeBrangesRovnyakKernel d k)
    (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    k z ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 1 := by
  obtain ⟨_, K, _, _, _, B, hB0, heq⟩ := hk
  simp [heq, hB0]

/-- A normalized de Branges--Rovnyak kernel satisfies `k 0 0 = 1`. -/
theorem IsNormalizedDeBrangesRovnyakKernel.apply_zero {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hk : IsNormalizedDeBrangesRovnyakKernel d k) :
    k ⟨0, Metric.mem_ball_self zero_lt_one⟩ ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 1 :=
  hk.apply_left_zero ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- A normalized de Branges--Rovnyak kernel is Hermitian symmetric: `star (k z w) = k w z`. -/
theorem IsNormalizedDeBrangesRovnyakKernel.conj_symm {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hk : IsNormalizedDeBrangesRovnyakKernel d k)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    star (k z w) = k w z := by
  obtain ⟨_, K, _, _, _, B, _, heq⟩ := hk
  rw [heq z w, heq w z, star_div₀, star_sub, star_sub, star_one, RCLike.star_def,
    inner_conj_symm, inner_conj_symm]

/-- A scalar reproducing kernel Hilbert space `H` over `X` is a *normalized complete
Nevanlinna--Pick space* (normalized at `x₀ : X`) if its scalar reproducing kernel
`(z, w) ↦ _root_.RKHS.kernel H z w 1` is a normalized complete Nevanlinna--Pick kernel at `x₀`. -/
def IsNormalizedCompleteNPSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type u} (x₀ : X) [_root_.RKHS ℂ H X ℂ] : Prop :=
  IsNormalizedCompleteNPKernel x₀ (fun z w ↦ _root_.RKHS.kernel H z w 1)

/-- Characterization of `PaperLib.RKHS.IsNormalizedCompleteNPSpace`. -/
theorem isNormalizedCompleteNPSpace_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type u} (x₀ : X) [_root_.RKHS ℂ H X ℂ] :
    IsNormalizedCompleteNPSpace H x₀ ↔
      IsNormalizedCompleteNPKernel x₀ (fun z w ↦ _root_.RKHS.kernel H z w 1) := by
  rfl

/-- If the scalar reproducing kernel of `H` agrees pointwise with a normalized complete
Nevanlinna--Pick kernel `k`, then `H` is a normalized complete Nevanlinna--Pick space. -/
theorem isNormalizedCompleteNPSpace_of_kernel_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type u} {x₀ : X} [_root_.RKHS ℂ H X ℂ]
    {k : X → X → ℂ} (hker : ∀ z w, _root_.RKHS.kernel H z w 1 = k z w)
    (hk : IsNormalizedCompleteNPKernel x₀ k) :
    IsNormalizedCompleteNPSpace H x₀ :=
  hk.congr fun z w ↦ (hker z w).symm

/-- A scalar reproducing kernel Hilbert space `H` over the open unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1` is a *normalized de Branges--Rovnyak space* if its
scalar reproducing kernel `(z, w) ↦ _root_.RKHS.kernel H z w 1` is a normalized de Branges--Rovnyak
kernel. -/
def IsNormalizedDeBrangesRovnyakSpace (d : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ] : Prop :=
  IsNormalizedDeBrangesRovnyakKernel d (fun z w ↦ _root_.RKHS.kernel H z w 1)

/-- Characterization of `PaperLib.RKHS.IsNormalizedDeBrangesRovnyakSpace`. -/
theorem isNormalizedDeBrangesRovnyakSpace_iff (d : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ] :
    IsNormalizedDeBrangesRovnyakSpace d H ↔
      IsNormalizedDeBrangesRovnyakKernel d (fun z w ↦ _root_.RKHS.kernel H z w 1) := by
  rfl

/-- If the scalar reproducing kernel of `H` agrees pointwise with a normalized
de Branges--Rovnyak kernel `k`, then `H` is a normalized de Branges--Rovnyak space. -/
theorem isNormalizedDeBrangesRovnyakSpace_of_kernel_eq (d : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ]
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (hker : ∀ z w, _root_.RKHS.kernel H z w 1 = k z w)
    (hk : IsNormalizedDeBrangesRovnyakKernel d k) :
    IsNormalizedDeBrangesRovnyakSpace d H :=
  hk.congr fun z w ↦ (hker z w).symm

end Definitions

/-! ### The Drury--Arveson kernel -/

section DruryArveson

/-- The Drury--Arveson reproducing kernel on the open unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1` in the RKHS convention (linear in `z`,
conjugate-linear in `w`):
`druryArvesonKernel d z w = (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : _)⟫_ℂ)⁻¹`. -/
def druryArvesonKernel (d : ℕ)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) : ℂ :=
  (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)⁻¹

/-- Definitional equation for `PaperLib.RKHS.druryArvesonKernel`. -/
theorem druryArvesonKernel_def (d : ℕ)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    druryArvesonKernel d z w =
      (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)⁻¹ := by
  rfl

/-- Evaluation formula for `PaperLib.RKHS.druryArvesonKernel`. -/
theorem druryArvesonKernel_apply (d : ℕ)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    druryArvesonKernel d z w =
      (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)⁻¹ := by
  rfl

/-- Evaluating the Drury--Arveson kernel with first argument `0` gives `1`. -/
theorem druryArvesonKernel_zero_left (d : ℕ)
    (w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    druryArvesonKernel d ⟨0, Metric.mem_ball_self zero_lt_one⟩ w = 1 := by
  simp [druryArvesonKernel_apply]

/-- Evaluating the Drury--Arveson kernel with second argument `0` gives `1`. -/
theorem druryArvesonKernel_zero_right (d : ℕ)
    (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    druryArvesonKernel d z ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 1 := by
  simp [druryArvesonKernel_apply]

/-- The operator-valued kernel matrix `scalarKernelMatrix (druryArvesonKernel d)` is positive
semidefinite for every `d : ℕ` (via its full Fock space realization in
`ℓ²(Σ n : ℕ, Fin n → Fin d, ℂ)`). -/
theorem posSemidef_scalarKernelMatrix_druryArvesonKernel (d : ℕ) :
    (scalarKernelMatrix (druryArvesonKernel d)).PosSemidef := by
  let f : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → (Σ n : ℕ, Fin n → Fin d) → ℂ :=
    fun z p ↦ ∏ k : Fin p.1, z.val (p.2 k)
  have hf_mem : ∀ z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1, Memℓp (f z) 2 := by
    intro z
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    simp only [h2, Real.rpow_natCast]
    have hfiber : ∀ n : ℕ,
        ∑ σ : Fin n → Fin d, ‖f z ⟨n, σ⟩‖ ^ 2 = (‖z.val‖ ^ 2) ^ n := by
      intro n
      have hterm : ∀ σ : Fin n → Fin d,
          ‖f z ⟨n, σ⟩‖ ^ 2 = ∏ k : Fin n, ‖z.val (σ k)‖ ^ 2 := fun σ ↦ by
        simp [f, norm_prod, ← Finset.prod_pow]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin d) ↦ ‖z.val j‖ ^ 2)]
      simp [PiLp.norm_sq_eq_of_L2]
    have hgeom : Summable fun n : ℕ ↦ (‖z.val‖ ^ 2) ^ n := by
      refine summable_geometric_of_lt_one (sq_nonneg _) ?_
      have hz : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
      nlinarith [norm_nonneg z.val]
    refine (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun n ↦ hasSum_fintype _ |>.summable, ?_⟩
    simpa only [tsum_fintype, hfiber] using hgeom
  let v : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      lp (fun _ : Σ n : ℕ, Fin n → Fin d ↦ ℂ) 2 :=
    fun z ↦ ⟨f z, hf_mem z⟩
  refine posSemidef_scalarKernelMatrix_of_eq_inner v fun z w ↦ ?_
  rw [lp.inner_eq_tsum]
  have hsumm : Summable fun p : Σ n : ℕ, Fin n → Fin d ↦ ⟪v w p, v z p⟫_ℂ :=
    lp.summable_inner (𝕜 := ℂ) (v w) (v z)
  rw [hsumm.tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)]
  have hfiber : ∀ n : ℕ,
      (∑' σ : Fin n → Fin d, ⟪v w ⟨n, σ⟩, v z ⟨n, σ⟩⟫_ℂ) = ⟪w.val, z.val⟫_ℂ ^ n := by
    intro n
    rw [tsum_fintype]
    have hterm : ∀ σ : Fin n → Fin d,
        ⟪v w ⟨n, σ⟩, v z ⟨n, σ⟩⟫_ℂ = ∏ k : Fin n, (z.val (σ k) * star (w.val (σ k))) := fun σ ↦ by
      simp [v, f, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib, RCLike.star_def]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin d) ↦ z.val j * star (w.val j))]
    simp [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
  simp_rw [hfiber]
  rw [tsum_geometric_of_norm_lt_one (norm_inner_lt_one_of_mem_ball z.property w.property),
    druryArvesonKernel_def]

end DruryArveson

/-! ### Weighted monomial feature maps and diagonal power-series criteria -/

section DiagonalPowerSeries

private lemma norm_sq_weightedMonomialTerm {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    (z : EuclideanSpace ℂ (Fin d)) (α : Fin d → ℕ) :
    ‖(Real.sqrt (a α) : ℂ) * ∏ j : Fin d, z j ^ α j‖ ^ 2 =
      a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j) := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha α), norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_pow, ← pow_mul, mul_comm (α j) 2]

private lemma inner_weightedMonomialTerm {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    (w z : EuclideanSpace ℂ (Fin d)) (α : Fin d → ℕ) :
    ⟪(Real.sqrt (a α) : ℂ) * ∏ j : Fin d, w j ^ α j,
      (Real.sqrt (a α) : ℂ) * ∏ j : Fin d, z j ^ α j⟫_ℂ =
      (a α : ℂ) * ∏ j : Fin d, (z j * star (w j)) ^ α j := by
  rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, map_prod]
  have hsqrt : (Real.sqrt (a α) : ℂ) * (Real.sqrt (a α) : ℂ) = (a α : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (ha α)
  have hprod : (∏ j : Fin d, z j ^ α j) * (∏ j : Fin d, star (w j ^ α j)) =
      ∏ j : Fin d, (z j * star (w j)) ^ α j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [star_pow, mul_pow]
  calc
    ((Real.sqrt (a α) : ℂ) * ∏ j : Fin d, z j ^ α j) *
        ((Real.sqrt (a α) : ℂ) * ∏ j : Fin d, star (w j ^ α j))
      = ((Real.sqrt (a α) : ℂ) * (Real.sqrt (a α) : ℂ)) *
          ((∏ j : Fin d, z j ^ α j) * ∏ j : Fin d, star (w j ^ α j)) := by ring
    _ = (a α : ℂ) * ∏ j : Fin d, (z j * star (w j)) ^ α j := by rw [hsqrt, hprod]

private lemma memℓp_weightedMonomial {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    {z : EuclideanSpace ℂ (Fin d)}
    (hz : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j))) :
    Memℓp (fun α : Fin d → ℕ ↦ (Real.sqrt (a α) : ℂ) * ∏ j : Fin d, z j ^ α j) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simpa only [h2, Real.rpow_natCast, norm_sq_weightedMonomialTerm ha] using hz

private def weightedMonomialVec {d : ℕ} (a : (Fin d → ℕ) → ℝ) (ha : ∀ α, 0 ≤ a α)
    (z : EuclideanSpace ℂ (Fin d))
    (hz : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j))) :
    lp (fun _ : Fin d → ℕ ↦ ℂ) 2 :=
  ⟨fun α ↦ (Real.sqrt (a α) : ℂ) * ∏ j : Fin d, z j ^ α j, memℓp_weightedMonomial ha hz⟩

private lemma inner_weightedMonomialVec {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    {w z : EuclideanSpace ℂ (Fin d)}
    (hw : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖w j‖ ^ (2 * α j)))
    (hz : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j))) :
    ⟪weightedMonomialVec a ha w hw, weightedMonomialVec a ha z hz⟫_ℂ =
      ∑' α : Fin d → ℕ, (a α : ℂ) * ∏ j : Fin d, (z j * star (w j)) ^ α j := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  exact inner_weightedMonomialTerm ha w z α

private lemma norm_sq_weightedMonomialVec {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    {z : EuclideanSpace ℂ (Fin d)}
    (hz : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j))) :
    ‖weightedMonomialVec a ha z hz‖ ^ 2 =
      ∑' α : Fin d → ℕ, a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j) := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (weightedMonomialVec a ha z hz)
  simp only [h2, Real.rpow_natCast] at h
  rw [h]
  refine tsum_congr fun α ↦ ?_
  exact norm_sq_weightedMonomialTerm ha z α

private lemma weightedMonomialVec_zero {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    (ha0 : a 0 = 0)
    (h0 : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖(0 : EuclideanSpace ℂ (Fin d)) j‖ ^
      (2 * α j))) :
    weightedMonomialVec a ha 0 h0 = 0 := by
  ext α
  change (Real.sqrt (a α) : ℂ) * ∏ j : Fin d, (0 : ℂ) ^ α j = 0
  by_cases hα : α = 0
  · subst hα
    simp [ha0]
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    have hprod : ∏ i : Fin d, (0 : ℂ) ^ α i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    simp [hprod]

/-- Off-diagonal summability for a nonnegative diagonal monomial series: if `a α ≥ 0` and the
diagonal series `∑' α, a α * ∏ j, ‖· j‖ ^ (2 * α j)` converge at `z` and `w`, then
`fun α ↦ (a α : ℂ) * ∏ j, (z j * star (w j)) ^ α j` is summable. -/
theorem summable_diagonalMonomialSeries {d : ℕ} {a : (Fin d → ℕ) → ℝ} (ha : ∀ α, 0 ≤ a α)
    {z w : EuclideanSpace ℂ (Fin d)}
    (hz : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j)))
    (hw : Summable (fun α : Fin d → ℕ ↦ a α * ∏ j : Fin d, ‖w j‖ ^ (2 * α j))) :
    Summable (fun α : Fin d → ℕ ↦ (a α : ℂ) * ∏ j : Fin d, (z j * star (w j)) ^ α j) := by
  have h := lp.summable_inner (𝕜 := ℂ)
    (weightedMonomialVec a ha w hw) (weightedMonomialVec a ha z hz)
  refine h.congr fun α ↦ ?_
  exact inner_weightedMonomialTerm ha w z α

/-- If `q γ ≥ 0` and the diagonal sums `∑' γ, q γ * ∏ j, ‖· j‖ ^ (2 * γ j)` converge and are
strictly less than `1` at `z` and `w`, then
`1 - ∑' γ, (q γ : ℂ) * ∏ j, (z j * star (w j)) ^ γ j ≠ 0`. -/
theorem one_sub_tsum_diagonalMonomial_ne_zero {d : ℕ} {q : (Fin d → ℕ) → ℝ}
    (hq_nonneg : ∀ γ, 0 ≤ q γ) {z w : EuclideanSpace ℂ (Fin d)}
    (hz_sum : Summable (fun γ : Fin d → ℕ ↦ q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j)))
    (hw_sum : Summable (fun γ : Fin d → ℕ ↦ q γ * ∏ j : Fin d, ‖w j‖ ^ (2 * γ j)))
    (hz_lt : ∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j) < 1)
    (hw_lt : ∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖w j‖ ^ (2 * γ j) < 1) :
    1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * ∏ j : Fin d, (z j * star (w j)) ^ γ j ≠ 0 := by
  let vz := weightedMonomialVec q hq_nonneg z hz_sum
  let vw := weightedMonomialVec q hq_nonneg w hw_sum
  have hnorm_z : ‖vz‖ < 1 := by
    have hsq : ‖vz‖ ^ 2 < 1 := by rwa [norm_sq_weightedMonomialVec]
    nlinarith [norm_nonneg vz]
  have hnorm_w : ‖vw‖ < 1 := by
    have hsq : ‖vw‖ ^ 2 < 1 := by rwa [norm_sq_weightedMonomialVec]
    nlinarith [norm_nonneg vw]
  have hinner_lt : ‖⟪vw, vz⟫_ℂ‖ < 1 := by
    have hprod : ‖vw‖ * ‖vz‖ < 1 := by nlinarith [norm_nonneg vz, norm_nonneg vw]
    exact (norm_inner_le_norm vw vz).trans_lt hprod
  rw [← inner_weightedMonomialVec hq_nonneg hw_sum hz_sum]
  refine sub_ne_zero.mpr fun h ↦ ?_
  rw [← h, norm_one] at hinner_lt
  exact lt_irrefl 1 hinner_lt

/-- **Renewal criterion for normalized complete Nevanlinna--Pick kernels**: if `q : (Fin d → ℕ) → ℝ`
satisfies `q 0 = 0`, `q γ ≥ 0`, and on the open unit ball $\mathbb{B}_d$ the diagonal sum
`∑' γ, q γ * ∏ j, ‖z j‖ ^ (2 * γ j)` converges to a value `< 1`, then
`(z, w) ↦ (1 - ∑' γ, (q γ : ℂ) * ∏ j, (z j * star (w j)) ^ γ j)⁻¹` is a normalized complete
Nevanlinna--Pick kernel on $\mathbb{B}_d$. -/
theorem isNormalizedCompleteNPKernel_of_nonneg_renewal {d : ℕ} {q : (Fin d → ℕ) → ℝ}
    (hq0 : q 0 = 0) (hq_nonneg : ∀ γ, 0 ≤ q γ)
    (hq_sum : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      Summable (fun γ : Fin d → ℕ ↦ q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j)))
    (hq_lt_one : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      ∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j) < 1) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        (1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * ∏ j : Fin d,
          ((z : EuclideanSpace ℂ (Fin d)) j *
            star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ γ j)⁻¹) := by
  let Q : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → lp (fun _ : Fin d → ℕ ↦ ℂ) 2 :=
    fun z ↦ weightedMonomialVec q hq_nonneg z.val (hq_sum z.val z.property)
  refine ⟨lp (fun _ : Fin d → ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance, Q, ?_, ?_,
    ?_⟩
  · exact weightedMonomialVec_zero hq_nonneg hq0 (hq_sum 0 (Metric.mem_ball_self zero_lt_one))
  · intro z
    have hsq : ‖Q z‖ ^ 2 < 1 := by
      change ‖weightedMonomialVec q hq_nonneg z.val (hq_sum z.val z.property)‖ ^ 2 < 1
      rw [norm_sq_weightedMonomialVec]
      exact hq_lt_one z.val z.property
    nlinarith [norm_nonneg (Q z)]
  · intro z w
    change _ = (1 - ⟪weightedMonomialVec q hq_nonneg w.val (hq_sum w.val w.property),
      weightedMonomialVec q hq_nonneg z.val (hq_sum z.val z.property)⟫_ℂ)⁻¹
    rw [inner_weightedMonomialVec]

/-- Wrapper applying `isNormalizedCompleteNPKernel_of_nonneg_renewal` to any kernel `k` equal
pointwise to `(1 - ∑' γ, (q γ : ℂ) * ∏ j, (z j * star (w j)) ^ γ j)⁻¹`. -/
theorem isNormalizedCompleteNPKernel_of_eq_inv_one_sub_tsum {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    {q : (Fin d → ℕ) → ℝ}
    (hq0 : q 0 = 0) (hq_nonneg : ∀ γ, 0 ≤ q γ)
    (hq_sum : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      Summable (fun γ : Fin d → ℕ ↦ q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j)))
    (hq_lt_one : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      ∑' γ : Fin d → ℕ, q γ * ∏ j : Fin d, ‖z j‖ ^ (2 * γ j) < 1)
    (hk : ∀ z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      k z w = (1 - ∑' γ : Fin d → ℕ, (q γ : ℂ) * ∏ j : Fin d,
        ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ γ j)⁻¹) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ k :=
  (isNormalizedCompleteNPKernel_of_nonneg_renewal hq0 hq_nonneg hq_sum hq_lt_one).congr
    fun z w ↦ (hk z w).symm

private lemma posSemidef_one_sub_coord_mul_druryArveson (d : ℕ) (j : Fin d) :
    (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (1 - (z : EuclideanSpace ℂ (Fin d)) j * star ((w : EuclideanSpace ℂ (Fin d)) j)) *
        druryArvesonKernel d z w)).PosSemidef := by
  have h1 : (scalarKernelMatrix
      (fun _ _ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ (1 : ℂ))).PosSemidef :=
    posSemidef_scalarKernelMatrix_of_eq_inner (fun _ ↦ (1 : ℂ)) fun _ _ ↦ by simp
  have hsum_psd : (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ∑ k ∈ Finset.univ.erase j, ((z : EuclideanSpace ℂ (Fin d)) k *
        star ((w : EuclideanSpace ℂ (Fin d)) k)) * druryArvesonKernel d z w)).PosSemidef :=
    posSemidef_scalarKernelMatrix_finset_sum (Finset.univ.erase j) fun k _ ↦
      posSemidef_scalarKernelMatrix_mul_conj
        (posSemidef_scalarKernelMatrix_druryArvesonKernel d)
        (fun z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ z.val k)
  have hid : (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (1 - (z : EuclideanSpace ℂ (Fin d)) j * star ((w : EuclideanSpace ℂ (Fin d)) j)) *
        druryArvesonKernel d z w) =
      fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        1 + ∑ k ∈ Finset.univ.erase j, ((z : EuclideanSpace ℂ (Fin d)) k *
          star ((w : EuclideanSpace ℂ (Fin d)) k)) * druryArvesonKernel d z w := by
    ext z w
    have hinner : ⟪w.val, z.val⟫_ℂ = ∑ k : Fin d, z.val k * star (w.val k) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
    have h1sub : 1 - z.val j * star (w.val j) = (1 - ⟪w.val, z.val⟫_ℂ) +
        ∑ k ∈ Finset.univ.erase j, z.val k * star (w.val k) := by
      rw [hinner, (Finset.add_sum_erase Finset.univ (fun k ↦ z.val k * star (w.val k))
        (Finset.mem_univ j)).symm]
      ring
    rw [h1sub, add_mul, druryArvesonKernel_def,
      mul_inv_cancel₀ (one_sub_inner_ne_zero_of_mem_ball z.property w.property), Finset.sum_mul]
  rw [hid]
  exact posSemidef_scalarKernelMatrix_add h1 hsum_psd

private lemma posSemidef_one_sub_coordPow_mul_druryArveson (d : ℕ) (j : Fin d) (n : ℕ) :
    (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (1 - ((z : EuclideanSpace ℂ (Fin d)) j *
        star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ n) *
        druryArvesonKernel d z w)).PosSemidef := by
  have hsum_psd : (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ∑ r ∈ Finset.range n,
        ((z : EuclideanSpace ℂ (Fin d)) j ^ r * star ((w : EuclideanSpace ℂ (Fin d)) j ^ r)) *
        ((1 - (z : EuclideanSpace ℂ (Fin d)) j * star ((w : EuclideanSpace ℂ (Fin d)) j)) *
          druryArvesonKernel d z w))).PosSemidef :=
    posSemidef_scalarKernelMatrix_finset_sum (Finset.range n) fun r _ ↦
      posSemidef_scalarKernelMatrix_mul_conj
        (posSemidef_one_sub_coord_mul_druryArveson d j)
        (fun z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ z.val j ^ r)
  have hid : (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (1 - ((z : EuclideanSpace ℂ (Fin d)) j *
        star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ n) *
        druryArvesonKernel d z w) =
      fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ ∑ r ∈ Finset.range n,
        ((z : EuclideanSpace ℂ (Fin d)) j ^ r * star ((w : EuclideanSpace ℂ (Fin d)) j ^ r)) *
        ((1 - (z : EuclideanSpace ℂ (Fin d)) j * star ((w : EuclideanSpace ℂ (Fin d)) j)) *
          druryArvesonKernel d z w) := by
    ext z w
    have hgeom : 1 - (z.val j * star (w.val j)) ^ n =
        (∑ r ∈ Finset.range n, (z.val j * star (w.val j)) ^ r) * (1 -
          z.val j * star (w.val j)) := by
      have h := geom_sum_mul (z.val j * star (w.val j)) n
      linear_combination h
    rw [hgeom, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, star_pow, mul_assoc]
  rw [hid]
  exact hsum_psd

private lemma posSemidef_one_sub_finsetProd_mul_druryArveson (d : ℕ) (α : Fin d → ℕ)
    (s : Finset (Fin d)) :
    (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (1 - ∏ j ∈ s, ((z : EuclideanSpace ℂ (Fin d)) j *
        star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) *
        druryArvesonKernel d z w)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, sub_self, zero_mul] using posSemidef_scalarKernelMatrix_zero
  | @insert j s hj ih =>
    have heq : (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        (1 - ∏ k ∈ insert j s, ((z : EuclideanSpace ℂ (Fin d)) k *
          star ((w : EuclideanSpace ℂ (Fin d)) k)) ^ α k) *
          druryArvesonKernel d z w) =
        fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
          (1 - (z.val j * star (w.val j)) ^ α j) * druryArvesonKernel d z w +
          (z.val j ^ α j * star (w.val j ^ α j)) *
            ((1 - ∏ k ∈ s, (z.val k * star (w.val k)) ^ α k) * druryArvesonKernel d z w) := by
      ext z w; rw [Finset.prod_insert hj, mul_pow, star_pow]; ring
    rw [heq]
    exact posSemidef_scalarKernelMatrix_add (posSemidef_one_sub_coordPow_mul_druryArveson d j (α j))
      (posSemidef_scalarKernelMatrix_mul_conj ih
        (fun z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦ z.val j ^ α j))

private lemma summable_diagonal_of_summable {d : ℕ} {b : (Fin d → ℕ) → ℝ}
    (hb_nonneg : ∀ α, 0 ≤ b α) (hb_sum : Summable b)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Summable (fun α : Fin d → ℕ ↦ b α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j)) := by
  have hz_coord : ∀ j : Fin d, ‖z j‖ ≤ 1 := fun j ↦ by
    have hsq_sum : ∑ k : Fin d, ‖z k‖ ^ 2 < 1 := (mem_ball_zero_one_iff_sum_norm_sq_lt_one z).mp hz
    have hsq_le : ‖z j‖ ^ 2 ≤ ∑ k : Fin d, ‖z k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin d ↦ ‖z k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    have hsq_lt : ‖z j‖ ^ 2 < 1 := hsq_le.trans_lt hsq_sum
    nlinarith [norm_nonneg (z j)]
  refine Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (hb_nonneg α)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _)) (fun α ↦ ?_) hb_sum
  have hprod_le : ∀ s : Finset (Fin d), ∏ j ∈ s, ‖z j‖ ^ (2 * α j) ≤ 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have h1 : ‖z j‖ ^ (2 * α j) * ∏ k ∈ s, ‖z k‖ ^ (2 * α k) ≤
          1 * ∏ k ∈ s, ‖z k‖ ^ (2 * α k) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hz_coord j))
          (Finset.prod_nonneg fun k _ ↦ pow_nonneg (norm_nonneg _) _)
      rw [one_mul] at h1
      exact h1.trans ih
  exact mul_le_of_le_one_right (hb_nonneg α) (hprod_le Finset.univ)

/-- **Nonnegative coefficient criterion for normalized de Branges--Rovnyak kernels**: if
`b : (Fin d → ℕ) → ℝ` satisfies `b 0 = 0`, `b α ≥ 0`, `Summable b`, and `∑' α, b α ≤ 1`, then
`(z, w) ↦ (1 - ∑' α, (b α : ℂ) * ∏ j, (z j * star (w j)) ^ α j) / (1 - ⟪w, z⟫_ℂ)` is a
normalized de Branges--Rovnyak kernel on $\mathbb{B}_d$. -/
theorem isNormalizedDeBrangesRovnyakKernel_of_nonneg_coeff {d : ℕ} {b : (Fin d → ℕ) → ℝ}
    (hb0 : b 0 = 0) (hb_nonneg : ∀ α, 0 ≤ b α)
    (hb_sum : Summable b) (hb_le_one : ∑' α : Fin d → ℕ, b α ≤ 1) :
    IsNormalizedDeBrangesRovnyakKernel d
      (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        (1 - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
          ((z : EuclideanSpace ℂ (Fin d)) j *
            star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) /
        (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)) := by
  have hb_diag : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      Summable (fun α : Fin d → ℕ ↦ b α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j)) :=
    fun z hz ↦ summable_diagonal_of_summable hb_nonneg hb_sum hz
  have hpsd : (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      (1 - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
        ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) /
      (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ))).PosSemidef := by
    let S : ℝ := ∑' α : Fin d → ℕ, b α
    have hhead : (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ((1 - S : ℝ) : ℂ) * druryArvesonKernel d z w)).PosSemidef :=
      posSemidef_scalarKernelMatrix_smul_nonneg (sub_nonneg.mpr hb_le_one)
        (posSemidef_scalarKernelMatrix_druryArvesonKernel d)
    have htail_hasSum : ∀ z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
        HasSum (fun α : Fin d → ℕ ↦ (b α : ℂ) * ((1 - ∏ j : Fin d,
          ((z : EuclideanSpace ℂ (Fin d)) j *
            star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) * druryArvesonKernel d z w))
          (((S : ℂ) - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
            ((z : EuclideanSpace ℂ (Fin d)) j *
              star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) * druryArvesonKernel d z w) := by
      intro z w
      have hS_C : HasSum (fun α : Fin d → ℕ ↦ (b α : ℂ)) (S : ℂ) :=
        Complex.ofRealCLM.hasSum hb_sum.hasSum
      have hzw_sum : Summable (fun α : Fin d → ℕ ↦ (b α : ℂ) * ∏ j : Fin d,
          (z.val j * star (w.val j)) ^ α j) :=
        summable_diagonalMonomialSeries hb_nonneg (hb_diag z.val z.property)
          (hb_diag w.val w.property)
      refine ((hS_C.sub hzw_sum.hasSum).mul_right
        (druryArvesonKernel d z w)).congr_fun fun α ↦ by dsimp only; ring
    have htail : (scalarKernelMatrix (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ((S : ℂ) - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
          ((z : EuclideanSpace ℂ (Fin d)) j *
            star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) *
          druryArvesonKernel d z w)).PosSemidef :=
      posSemidef_scalarKernelMatrix_tsum'
        (fun α ↦ posSemidef_scalarKernelMatrix_smul_nonneg (hb_nonneg α)
          (posSemidef_one_sub_finsetProd_mul_druryArveson d α Finset.univ)) htail_hasSum
    have heq : (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        (1 - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
          ((z : EuclideanSpace ℂ (Fin d)) j *
            star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) /
        (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)) =
        fun z w ↦ ((1 - S : ℝ) : ℂ) * druryArvesonKernel d z w +
          ((S : ℂ) - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
            ((z : EuclideanSpace ℂ (Fin d)) j *
              star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) * druryArvesonKernel d z w := by
      ext z w; rw [druryArvesonKernel_def, div_eq_mul_inv]; push_cast; ring
    rw [heq]; exact posSemidef_scalarKernelMatrix_add hhead htail
  let B : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → lp (fun _ : Fin d → ℕ ↦ ℂ) 2 :=
    fun z ↦ weightedMonomialVec b hb_nonneg z.val (hb_diag z.val z.property)
  refine ⟨hpsd, lp (fun _ : Fin d → ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance, B,
    weightedMonomialVec_zero hb_nonneg hb0 (hb_diag 0 (Metric.mem_ball_self zero_lt_one)),
    fun z w ↦ ?_⟩
  change _ = (1 - ⟪weightedMonomialVec b hb_nonneg w.val (hb_diag w.val w.property),
    weightedMonomialVec b hb_nonneg z.val (hb_diag z.val z.property)⟫_ℂ) / _
  rw [inner_weightedMonomialVec]

/-- Wrapper certifying `IsNormalizedDeBrangesRovnyakKernel` for any positive semidefinite kernel
`k` equal pointwise to `(1 - ∑' α, (b α : ℂ) * ∏ j, (z j * star (w j)) ^ α j) / (1 - ⟪w, z⟫_ℂ)`
with `b 0 = 0`, `b α ≥ 0`, and diagonal convergence on $\mathbb{B}_d$. -/
theorem isNormalizedDeBrangesRovnyakKernel_of_eq_div_one_sub_inner {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    {b : (Fin d → ℕ) → ℝ}
    (hpsd : (scalarKernelMatrix k).PosSemidef)
    (hb0 : b 0 = 0) (hb_nonneg : ∀ α, 0 ≤ b α)
    (hb_sum : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      Summable (fun α : Fin d → ℕ ↦ b α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j)))
    (hk : ∀ z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      k z w = (1 - ∑' α : Fin d → ℕ, (b α : ℂ) * ∏ j : Fin d,
        ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j) /
        (1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ)) :
    IsNormalizedDeBrangesRovnyakKernel d k := by
  let B : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → lp (fun _ : Fin d → ℕ ↦ ℂ) 2 :=
    fun z ↦ weightedMonomialVec b hb_nonneg z.val (hb_sum z.val z.property)
  refine ⟨hpsd, lp (fun _ : Fin d → ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance, B, ?_,
    ?_⟩
  · exact weightedMonomialVec_zero hb_nonneg hb0 (hb_sum 0 (Metric.mem_ball_self zero_lt_one))
  · intro z w
    change k z w = (1 - ⟪weightedMonomialVec b hb_nonneg w.val (hb_sum w.val w.property),
      weightedMonomialVec b hb_nonneg z.val (hb_sum z.val z.property)⟫_ℂ) / _
    rw [inner_weightedMonomialVec, hk z w]

end DiagonalPowerSeries

/-! ### Scalar kernel matrices, orthogonal-monomial RKHSs, and diagonal kernels -/

section ScalarKernelMatrix

/-- If `k x₀ x₀ ≠ 0`, then the RKHS `_root_.RKHS.OfKernel (scalarKernelMatrix k)` is nontrivial. -/
theorem nontrivial_ofKernel_scalarKernelMatrix_of_ne_zero {X : Type*} {k : X → X → ℂ}
    [Fact (scalarKernelMatrix k).PosSemidef] {x₀ : X} (hk : k x₀ x₀ ≠ 0) :
    Nontrivial (_root_.RKHS.OfKernel (scalarKernelMatrix k)) := by
  refine ⟨⟨_root_.RKHS.kerFun (_root_.RKHS.OfKernel (scalarKernelMatrix k)) x₀ 1, 0, fun h ↦ hk ?_⟩⟩
  have heval := congrArg (fun f : _root_.RKHS.OfKernel (scalarKernelMatrix k) ↦ f x₀) h
  simpa [_root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply] using heval

/-- `_root_.RKHS.OfKernel (scalarKernelMatrix k)` is a normalized complete Nevanlinna--Pick space
at `x₀` if and only if `k` is a normalized complete Nevanlinna--Pick kernel at `x₀`. -/
theorem isNormalizedCompleteNPSpace_ofKernel_scalarKernelMatrix {X : Type u} {x₀ : X}
    {k : X → X → ℂ} [Fact (scalarKernelMatrix k).PosSemidef] :
    IsNormalizedCompleteNPSpace (_root_.RKHS.OfKernel (scalarKernelMatrix k)) x₀ ↔
      IsNormalizedCompleteNPKernel x₀ k := by
  rw [isNormalizedCompleteNPSpace_iff]
  exact isNormalizedCompleteNPKernel_congr fun z w ↦ by
    simp [_root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]

/-- `_root_.RKHS.OfKernel (scalarKernelMatrix k)` is a normalized de Branges--Rovnyak space if and
only if `k` is a normalized de Branges--Rovnyak kernel. -/
theorem isNormalizedDeBrangesRovnyakSpace_ofKernel_scalarKernelMatrix {d : ℕ}
    {k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    [Fact (scalarKernelMatrix k).PosSemidef] :
    IsNormalizedDeBrangesRovnyakSpace d (_root_.RKHS.OfKernel (scalarKernelMatrix k)) ↔
      IsNormalizedDeBrangesRovnyakKernel d k := by
  rw [isNormalizedDeBrangesRovnyakSpace_iff]
  exact isNormalizedDeBrangesRovnyakKernel_congr fun z w ↦ by
    simp [_root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]

/-- The diagonal monomial power-series kernel
`(z, w) ↦ ∑' α : Fin d → ℕ, (c α : ℂ) * ∏ j, (z j * star (w j)) ^ α j` on the open unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1`. -/
def diagonalMonomialKernel {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) : ℂ :=
  ∑' α : Fin d → ℕ, (c α : ℂ) *
    ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j *
      star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j

/-- Definitional equation for `PaperLib.RKHS.diagonalMonomialKernel`. -/
theorem diagonalMonomialKernel_def {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    diagonalMonomialKernel c z w =
      ∑' α : Fin d → ℕ, (c α : ℂ) *
        ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j := by
  rfl

/-- Evaluation formula for `PaperLib.RKHS.diagonalMonomialKernel`. -/
theorem diagonalMonomialKernel_apply {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    diagonalMonomialKernel c z w =
      ∑' α : Fin d → ℕ, (c α : ℂ) *
        ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j := by
  rfl

/-- Evaluating a diagonal monomial kernel with first argument `0` gives `(c 0 : ℂ)`. -/
theorem diagonalMonomialKernel_zero_left {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    diagonalMonomialKernel c ⟨0, Metric.mem_ball_self zero_lt_one⟩ w = (c 0 : ℂ) := by
  rw [diagonalMonomialKernel_def, tsum_eq_single (0 : Fin d → ℕ)]
  · simp
  · intro α hα
    obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (funext hall)
    have hprod : ∏ i : Fin d, ((0 : EuclideanSpace ℂ (Fin d)) i * star (w.val i)) ^ α i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
    simp only [hprod, mul_zero]

/-- Evaluating a diagonal monomial kernel with second argument `0` gives `(c 0 : ℂ)`. -/
theorem diagonalMonomialKernel_zero_right {d : ℕ} (c : (Fin d → ℕ) → ℝ)
    (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    diagonalMonomialKernel c z ⟨0, Metric.mem_ball_self zero_lt_one⟩ = (c 0 : ℂ) := by
  rw [diagonalMonomialKernel_def, tsum_eq_single (0 : Fin d → ℕ)]
  · simp
  · intro α hα
    obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (funext hall)
    have hprod : ∏ i : Fin d, (z.val i * star ((0 : EuclideanSpace ℂ (Fin d)) i)) ^ α i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])
    simp only [hprod, mul_zero]

/-- Every nonnegative diagonal monomial series convergent on the open unit ball $\mathbb{B}_d$
defines a positive semidefinite operator-valued kernel matrix `scalarKernelMatrix`, hence
induces a reproducing kernel Hilbert space via `_root_.RKHS.OfKernel`. -/
theorem posSemidef_diagonalMonomialKernel {d : ℕ} {c : (Fin d → ℕ) → ℝ}
    (hc : ∀ α, 0 ≤ c α)
    (hs : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      Summable (fun α : Fin d → ℕ ↦ c α * ∏ j : Fin d, ‖z j‖ ^ (2 * α j))) :
    (scalarKernelMatrix (diagonalMonomialKernel c)).PosSemidef := by
  refine posSemidef_scalarKernelMatrix_of_eq_inner
    (fun z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      weightedMonomialVec c hc z.val (hs z.val z.property))
    fun z w ↦ ?_
  rw [inner_weightedMonomialVec, diagonalMonomialKernel_def]

end ScalarKernelMatrix

section OrthogonalMonomials

/-- **Parseval expansion of a scalar reproducing kernel**: for any Hilbert basis `b` of a scalar
complex reproducing kernel Hilbert space `H` over `X`,
`HasSum (fun i ↦ b i z * star (b i w)) (_root_.RKHS.kernel H z w 1)`. -/
theorem hasSum_hilbertBasis_mul_star_kernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*} [_root_.RKHS ℂ H X ℂ]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (z w : X) :
    HasSum (fun i ↦ b i z * star (b i w)) (_root_.RKHS.kernel H z w 1) := by
  have hker : ⟪_root_.RKHS.kerFun H z 1, _root_.RKHS.kerFun H w 1⟫_ℂ =
      _root_.RKHS.kernel H z w 1 := by
    rw [_root_.RKHS.kerFun_inner, _root_.RKHS.kerFun_apply, RCLike.inner_apply,
      map_one (starRingEnd ℂ), mul_one]
  rw [← hker]
  refine (b.hasSum_inner_mul_inner (_root_.RKHS.kerFun H z 1)
    (_root_.RKHS.kerFun H w 1)).congr_fun fun i ↦ ?_
  rw [_root_.RKHS.kerFun_inner, _root_.RKHS.inner_kerFun, RCLike.inner_apply, RCLike.inner_apply,
    map_one (starRingEnd ℂ), mul_one, one_mul, RCLike.star_def]

/-- Any element `f` of a scalar RKHS over the open unit ball $\mathbb{B}_d$ whose pointwise values
equal a monomial `z ↦ ∏ j, z j ^ α j` is automatically nonzero. -/
theorem monomial_ne_zero_of_eval_eq {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ]
    {α : Fin d → ℕ} {f : H}
    (hf : ∀ z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      f z = ∏ j : Fin d, (z : EuclideanSpace ℂ (Fin d)) j ^ α j) :
    f ≠ 0 := by
  let r : ℝ := (2 * (d + 1 : ℝ))⁻¹
  have hr_pos : 0 < r := by positivity
  let z₀ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (r : ℂ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    rw [mem_ball_zero_one_iff_sum_norm_sq_lt_one]
    have hsum : ∑ j : Fin d, ‖z₀ j‖ ^ 2 = (d : ℝ) * r ^ 2 := by
      simp [z₀, Complex.norm_real, abs_of_pos hr_pos]
    rw [hsum, show r ^ 2 = ((2 * (d + 1 : ℝ)) ^ 2)⁻¹ by rw [inv_pow], ← div_eq_mul_inv,
      div_lt_one (by positivity)]
    nlinarith
  intro hf0
  have heval0 : f ⟨z₀, hz₀_mem⟩ = 0 := by rw [hf0, _root_.RKHS.coe_zero, Pi.zero_apply]
  rw [hf ⟨z₀, hz₀_mem⟩] at heval0
  exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero (α j)
    (Complex.ofReal_ne_zero.mpr hr_pos.ne')) heval0

/-- **Orthogonal-monomial RKHS kernel expansion**: if `H` is a scalar complex RKHS on the open
unit ball $\mathbb{B}_d$ containing mutually orthogonal elements `e : (Fin d → ℕ) → H` with dense
span representing the monomials `z ↦ ∏ j, z j ^ α j`, then for all `z, w ∈ \mathbb{B}_d`,
the series `∑_α ‖e α‖⁻² ∏ j, (z j * star (w j)) ^ α j` converges unconditionally to
`_root_.RKHS.kernel H z w 1`. -/
theorem hasSum_kernel_of_orthogonal_monomials {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ]
    (e : (Fin d → ℕ) → H)
    (he_eval : ∀ (α : Fin d → ℕ) (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1),
      e α z = ∏ j : Fin d, (z : EuclideanSpace ℂ (Fin d)) j ^ α j)
    (he_orth : Pairwise fun α β ↦ ⟪e α, e β⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    HasSum (fun α : Fin d → ℕ ↦
      (((‖e α‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j)
      (_root_.RKHS.kernel H z w 1) := by
  have he_ne : ∀ α, e α ≠ 0 := fun α ↦ monomial_ne_zero_of_eval_eq (he_eval α)
  have hnorm_ne : ∀ α, ‖e α‖ ≠ 0 := fun α ↦ norm_ne_zero_iff.mpr (he_ne α)
  let v : (Fin d → ℕ) → H := fun α ↦ ((‖e α‖ : ℂ)⁻¹) • e α
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨fun α ↦ ?_, fun α β hne ↦ ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (hnorm_ne α)]
    · dsimp only
      rw [inner_smul_left, inner_smul_right, he_orth hne, mul_zero, mul_zero]
  have hspan_eq : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range e) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      have hre : (‖e α‖ : ℂ) • v α = e α := by
        simp [v, smul_smul, Complex.ofReal_ne_zero.mpr (hnorm_ne α)]
      rw [← hre]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have hv_dense : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hspan_eq, he_dense]
  let b : HilbertBasis (Fin d → ℕ) ℂ H := HilbertBasis.mk hv_ortho hv_dense
  have hb_coe : ∀ α, b α = v α := fun α ↦ congrFun (HilbertBasis.coe_mk hv_ortho hv_dense) α
  refine (hasSum_hilbertBasis_mul_star_kernel b z w).congr_fun fun α ↦ ?_
  rw [hb_coe α]
  simp only [v, _root_.RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he_eval, star_mul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, map_prod]
  have hcoeff : ((‖e α‖ : ℂ)⁻¹) * ((‖e α‖ : ℂ)⁻¹) = (((‖e α‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [sq, mul_inv]
  have hprod : (∏ j : Fin d, z.val j ^ α j) * (∏ j : Fin d, star (w.val j ^ α j)) =
      ∏ j : Fin d, (z.val j * star (w.val j)) ^ α j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [star_pow, mul_pow]
  symm
  calc
    (‖e α‖ : ℂ)⁻¹ * (∏ j : Fin d, z.val j ^ α j) *
        ((∏ j : Fin d, star (w.val j ^ α j)) * (‖e α‖ : ℂ)⁻¹)
      = ((‖e α‖ : ℂ)⁻¹ * (‖e α‖ : ℂ)⁻¹) *
          ((∏ j : Fin d, z.val j ^ α j) * ∏ j : Fin d, star (w.val j ^ α j)) := by ring
    _ = (((‖e α‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∏ j : Fin d, (z.val j * star (w.val j)) ^ α j := by
      rw [hcoeff, hprod]

/-- Under the hypotheses of `hasSum_kernel_of_orthogonal_monomials`, the reproducing kernel equals
the diagonal monomial series `∑' α, ((‖e α‖ ^ 2)⁻¹ : ℂ) * ∏ j, (z j * star (w j)) ^ α j`. -/
theorem kernel_eq_tsum_of_orthogonal_monomials {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ]
    (e : (Fin d → ℕ) → H)
    (he_eval : ∀ (α : Fin d → ℕ) (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1),
      e α z = ∏ j : Fin d, (z : EuclideanSpace ℂ (Fin d)) j ^ α j)
    (he_orth : Pairwise fun α β ↦ ⟪e α, e β⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    _root_.RKHS.kernel H z w 1 =
      ∑' α : Fin d → ℕ, (((‖e α‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin d, ((z : EuclideanSpace ℂ (Fin d)) j *
          star ((w : EuclideanSpace ℂ (Fin d)) j)) ^ α j :=
  (hasSum_kernel_of_orthogonal_monomials e he_eval he_orth he_dense z w).tsum_eq.symm

/-- Under the hypotheses of `hasSum_kernel_of_orthogonal_monomials`, the reproducing kernel equals
`diagonalMonomialKernel (fun α ↦ (‖e α‖ ^ 2)⁻¹)`. -/
theorem kernel_eq_diagonalMonomialKernel_of_orthogonal_monomials {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ]
    (e : (Fin d → ℕ) → H)
    (he_eval : ∀ (α : Fin d → ℕ) (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1),
      e α z = ∏ j : Fin d, (z : EuclideanSpace ℂ (Fin d)) j ^ α j)
    (he_orth : Pairwise fun α β ↦ ⟪e α, e β⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    _root_.RKHS.kernel H z w 1 = diagonalMonomialKernel (fun α ↦ (‖e α‖ ^ 2)⁻¹) z w :=
  kernel_eq_tsum_of_orthogonal_monomials e he_eval he_orth he_dense z w

/-- Under the hypotheses of `hasSum_kernel_of_orthogonal_monomials`, the diagonal real series
`fun α ↦ (‖e α‖ ^ 2)⁻¹ * ∏ j, ‖z j‖ ^ (2 * α j)` is summable for every `z` in the open unit
ball $\mathbb{B}_d$. -/
theorem summable_diag_of_orthogonal_monomials {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    [_root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ]
    (e : (Fin d → ℕ) → H)
    (he_eval : ∀ (α : Fin d → ℕ) (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1),
      e α z = ∏ j : Fin d, (z : EuclideanSpace ℂ (Fin d)) j ^ α j)
    (he_orth : Pairwise fun α β ↦ ⟪e α, e β⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :
    Summable (fun α : Fin d → ℕ ↦
      (‖e α‖ ^ 2)⁻¹ * ∏ j : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) j‖ ^ (2 * α j)) := by
  have h := Complex.reCLM.hasSum
    (hasSum_kernel_of_orthogonal_monomials e he_eval he_orth he_dense z z)
  refine h.summable.congr fun α ↦ ?_
  have hprod : (∏ j : Fin d, (z.val j * star (z.val j)) ^ α j) =
      ((∏ j : Fin d, ‖z.val j‖ ^ (2 * α j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
      ← pow_mul, Complex.ofReal_pow]
  change ((((‖e α‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∏ j : Fin d, (z.val j * star (z.val j)) ^ α j).re = _
  rw [hprod, ← Complex.ofReal_mul, Complex.ofReal_re]

end OrthogonalMonomials

/-! ### Drury--Arveson kernel witnesses and negative witnesses -/

section Witnesses

/-- The Drury--Arveson kernel on $\mathbb{B}_d$ is a normalized complete Nevanlinna--Pick kernel
(witnessed by `K = EuclideanSpace ℂ (Fin d)` and `Q = Subtype.val`). -/
theorem isNormalizedCompleteNPKernel_druryArvesonKernel (d : ℕ) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ (druryArvesonKernel d) :=
  ⟨EuclideanSpace ℂ (Fin d), inferInstance, inferInstance, inferInstance, Subtype.val, rfl,
    fun z ↦ mem_ball_zero_iff.mp z.property, fun _ _ ↦ rfl⟩

/-- The Drury--Arveson kernel on $\mathbb{B}_d$ is a normalized de Branges--Rovnyak kernel
(witnessed by `B = 0`). -/
theorem isNormalizedDeBrangesRovnyakKernel_druryArvesonKernel (d : ℕ) :
    IsNormalizedDeBrangesRovnyakKernel d (druryArvesonKernel d) :=
  ⟨posSemidef_scalarKernelMatrix_druryArvesonKernel d,
    ℂ, inferInstance, inferInstance, inferInstance, fun _ ↦ 0, rfl,
    fun z w ↦ by simp [druryArvesonKernel_apply]⟩

/-- Positive-semidefiniteness instance for the Drury--Arveson scalar kernel matrix, enabling
direct construction of the Drury--Arveson space
`_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d))`. -/
scoped instance instFactPosSemidefDruryArveson (d : ℕ) :
    Fact (scalarKernelMatrix (druryArvesonKernel d)).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix_druryArvesonKernel d⟩

/-- **Positive `[Nontrivial]` space witness**: for every `d : ℕ`, there exists a nontrivial
scalar RKHS on the open unit ball $\mathbb{B}_d$ (namely the Drury--Arveson space) that is both
a normalized complete Nevanlinna--Pick space and a normalized de Branges--Rovnyak space. -/
theorem exists_nontrivial_isNormalizedCompleteNPSpace_and_deBrangesRovnyakSpace (d : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : _root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ),
      Nontrivial H ∧
        IsNormalizedCompleteNPSpace H ⟨0, Metric.mem_ball_self zero_lt_one⟩ ∧
        IsNormalizedDeBrangesRovnyakSpace d H := by
  refine ⟨_root_.RKHS.OfKernel (scalarKernelMatrix (druryArvesonKernel d)), inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact nontrivial_ofKernel_scalarKernelMatrix_of_ne_zero
      (x₀ := ⟨0, Metric.mem_ball_self zero_lt_one⟩) (by simp [druryArvesonKernel_zero_left])
  · exact isNormalizedCompleteNPSpace_ofKernel_scalarKernelMatrix.mpr
      (isNormalizedCompleteNPKernel_druryArvesonKernel d)
  · exact isNormalizedDeBrangesRovnyakSpace_ofKernel_scalarKernelMatrix.mpr
      (isNormalizedDeBrangesRovnyakKernel_druryArvesonKernel d)

/-- **Negative kernel witness**: the constant kernel `2` is not a normalized complete
Nevanlinna--Pick kernel on any domain `X`. -/
theorem not_isNormalizedCompleteNPKernel_const_two {X : Type u} (x₀ : X) :
    ¬ IsNormalizedCompleteNPKernel x₀ (fun _ _ ↦ (2 : ℂ)) := by
  intro h
  have h1 := h.apply_zero
  norm_num at h1

/-- **Negative kernel witness**: the constant kernel `2` on $\mathbb{B}_d$ is not a normalized
de Branges--Rovnyak kernel. -/
theorem not_isNormalizedDeBrangesRovnyakKernel_const_two (d : ℕ) :
    ¬ IsNormalizedDeBrangesRovnyakKernel d (fun _ _ ↦ (2 : ℂ)) := by
  intro h
  have h1 := h.apply_zero
  norm_num at h1

/-- **Negative `[Nontrivial]` space witness**: for every `d : ℕ`, there exists a nontrivial
scalar RKHS on the open unit ball $\mathbb{B}_d$ (with constant kernel `2`) that is neither a
normalized complete Nevanlinna--Pick space nor a normalized de Branges--Rovnyak space. -/
theorem exists_nontrivial_not_isNormalizedCompleteNPSpace_and_deBrangesRovnyakSpace (d : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : _root_.RKHS ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ℂ),
      Nontrivial H ∧
        ¬ IsNormalizedCompleteNPSpace H ⟨0, Metric.mem_ball_self zero_lt_one⟩ ∧
        ¬ IsNormalizedDeBrangesRovnyakSpace d H := by
  let k : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 →
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ := fun _ _ ↦ (2 : ℂ)
  have hpsd : (scalarKernelMatrix k).PosSemidef := by
    refine posSemidef_scalarKernelMatrix_of_eq_inner (fun _ ↦ (Real.sqrt 2 : ℂ)) fun _ _ ↦ ?_
    simp only [k, RCLike.inner_apply, Complex.conj_ofReal]
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  have : Fact (scalarKernelMatrix k).PosSemidef := ⟨hpsd⟩
  refine ⟨_root_.RKHS.OfKernel (scalarKernelMatrix k), inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_, ?_⟩
  · exact nontrivial_ofKernel_scalarKernelMatrix_of_ne_zero
      (x₀ := ⟨0, Metric.mem_ball_self zero_lt_one⟩) (by simp [k])
  · rw [isNormalizedCompleteNPSpace_ofKernel_scalarKernelMatrix]
    exact not_isNormalizedCompleteNPKernel_const_two _
  · rw [isNormalizedDeBrangesRovnyakSpace_ofKernel_scalarKernelMatrix]
    exact not_isNormalizedDeBrangesRovnyakKernel_const_two d

/-- **Normalized non-NP witness (Bergman kernel)**: for `d ≥ 1`, the Bergman-type kernel
`(z, w) ↦ ((1 - ⟪w, z⟫_ℂ) ^ 2)⁻¹` on $\mathbb{B}_d$ is normalized at `0` yet is not a normalized
complete Nevanlinna--Pick kernel. -/
theorem not_isNormalizedCompleteNPKernel_bergman {d : ℕ} (hd : 0 < d) :
    ¬ IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ((1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ) ^ 2)⁻¹) := by
  rintro ⟨K, _, _, _, Q, _, _, heq⟩
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hz₁_mem : ((2 : ℂ)⁻¹ • e₀) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, he₀_norm, mul_one]; norm_num
  have hz₂_mem : (-(2 : ℂ)⁻¹ • e₀) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_neg, he₀_norm, mul_one]; norm_num
  let z₁ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := ⟨(2 : ℂ)⁻¹ • e₀, hz₁_mem⟩
  let z₂ : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := ⟨-(2 : ℂ)⁻¹ • e₀, hz₂_mem⟩
  have hQ_inner : ∀ z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      ⟪Q w, Q z⟫_ℂ = 1 - (1 - ⟪w.val, z.val⟫_ℂ) ^ 2 := fun z w ↦ by
    have hinv := congrArg Inv.inv (heq z w); rw [inv_inv, inv_inv] at hinv; linear_combination hinv
  have he₀_self : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  have h11 : ⟪z₁.val, z₁.val⟫_ℂ = (4 : ℂ)⁻¹ := by
    simp only [z₁, inner_smul_left, inner_smul_right, he₀_self, map_inv₀, map_ofNat]; norm_num
  have h22 : ⟪z₂.val, z₂.val⟫_ℂ = (4 : ℂ)⁻¹ := by
    simp only [z₂, inner_smul_left, inner_smul_right, he₀_self, map_neg, map_inv₀, map_ofNat]
    norm_num
  have h12 : ⟪z₁.val, z₂.val⟫_ℂ = -(4 : ℂ)⁻¹ := by
    simp only [z₁, z₂, inner_smul_left, inner_smul_right, he₀_self, map_inv₀, map_ofNat]; norm_num
  have h21 : ⟪z₂.val, z₁.val⟫_ℂ = -(4 : ℂ)⁻¹ := by
    simp only [z₁, z₂, inner_smul_left, inner_smul_right, he₀_self, map_neg, map_inv₀, map_ofNat]
    norm_num
  have hsum : ⟪Q z₁ + Q z₂, Q z₁ + Q z₂⟫_ℂ = -(4 : ℂ)⁻¹ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hQ_inner z₁ z₁, hQ_inner z₂ z₁,
      hQ_inner z₁ z₂, hQ_inner z₂ z₂, h11, h22, h12, h21]; norm_num
  have hre : 0 ≤ RCLike.re ⟪Q z₁ + Q z₂, Q z₁ + Q z₂⟫_ℂ := by
    rw [inner_self_re_eq_norm]; exact norm_nonneg _
  rw [hsum] at hre
  simp only [RCLike.re_to_complex, Complex.neg_re, Complex.inv_re, Complex.re_ofNat,
    Complex.normSq_ofNat] at hre
  norm_num at hre

/-- **Normalized non-de Branges--Rovnyak witness (Bergman kernel)**: for `d ≥ 1`, the Bergman-type
kernel `(z, w) ↦ ((1 - ⟪w, z⟫_ℂ) ^ 2)⁻¹` on $\mathbb{B}_d$ is normalized at `0` yet is not a
normalized de Branges--Rovnyak kernel. -/
theorem not_isNormalizedDeBrangesRovnyakKernel_bergman {d : ℕ} (hd : 0 < d) :
    ¬ IsNormalizedDeBrangesRovnyakKernel d
      (fun z w : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ((1 - ⟪(w : EuclideanSpace ℂ (Fin d)), (z : EuclideanSpace ℂ (Fin d))⟫_ℂ) ^ 2)⁻¹) := by
  rintro ⟨_, K, _, _, _, B, _, heq⟩
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hz_mem : ((2 : ℂ)⁻¹ • e₀) ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, he₀_norm, mul_one]; norm_num
  let z : Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := ⟨(2 : ℂ)⁻¹ • e₀, hz_mem⟩
  have he₀_self : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  have hzz : ⟪z.val, z.val⟫_ℂ = (4 : ℂ)⁻¹ := by
    simp only [z, inner_smul_left, inner_smul_right, he₀_self, map_inv₀, map_ofNat]; norm_num
  have h := heq z z; dsimp only at h; rw [hzz] at h
  have hBz : ⟪B z, B z⟫_ℂ = -(3 : ℂ)⁻¹ := by
    have h1 := (eq_div_iff (by norm_num : (1 - (4 : ℂ)⁻¹) ≠ 0)).mp h
    have hval : ((1 - (4 : ℂ)⁻¹) ^ 2)⁻¹ * (1 - (4 : ℂ)⁻¹) = (4 : ℂ) / 3 := by norm_num
    rw [hval] at h1; linear_combination h1
  have hre : 0 ≤ RCLike.re ⟪B z, B z⟫_ℂ := by rw [inner_self_re_eq_norm]; exact norm_nonneg _
  rw [hBz] at hre
  simp only [RCLike.re_to_complex, Complex.neg_re, Complex.inv_re, Complex.re_ofNat,
    Complex.normSq_ofNat] at hre
  norm_num at hre

end Witnesses

end PaperLib.RKHS
