module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Curvilinear Metric Tensor, Dual Frames, and Christoffel Identities

General-dimension differential-geometric frame theory for curvilinear coordinate transformations
$\Phi : \mathbb{E}^D \to \mathbb{E}^D$ on `EuclideanSpace ℝ (Fin D)` (`TauCeti.CoordinateSpace D`),
extending `PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian` with covariant and
contravariant frame vectors, the Riemannian metric tensor and volume element, Christoffel symbols
of the second kind, the Voss--Weyl logarithmic divergence identity, the divergence-free frame
identity, and vanishing of coordinate-derivative integrals for compactly supported $C^1$ fields
on open sets.

## Main declarations

* `PaperLib.Curvilinear.covariantBasis`, `PaperLib.Curvilinear.contravariantBasis`: covariant
  tangent frame $u_a = \partial_a \Phi$ and dual contravariant frame $u^a = \sum_b g^{ab} u_b$.
* `PaperLib.Curvilinear.metricMatrix`, `PaperLib.Curvilinear.invMetricMatrix`,
  `PaperLib.Curvilinear.metricDet`, `PaperLib.Curvilinear.volumeFactor`: induced Euclidean metric
  $g_{ab} = \langle u_a, u_b \rangle$, inverse metric $g^{ab}$, metric determinant
  $g = (\det J_\Phi)^2$, and volume factor $\sqrt{g} = |\det J_\Phi|$.
* `PaperLib.Curvilinear.contravariantBasis_apply_eq_invJacobian`,
  `PaperLib.Curvilinear.contravariantBasis_apply_eq_inv`: identification of $u^a$ with rows of
  $J_\Phi^{-1}$ and gradients $\nabla_x \Psi^a \circ \Phi$ of any local left inverse $\Psi$.
* `PaperLib.Curvilinear.christoffelSecond`: Christoffel symbols of the second kind
  $\Gamma^k_{ij} = \langle u^k, \partial_i u_j \rangle$, with symmetry (`christoffelSecond_symm`)
  and Koszul metric-derivative formula (`christoffelSecond_eq_metricDeriv`).
* `PaperLib.Curvilinear.partialDeriv_covariantBasis`,
  `PaperLib.Curvilinear.partialDeriv_contravariantBasis`: frame derivative expansions
  $\partial_i u_j = \sum_k \Gamma^k_{ij} u_k$ and $\partial_i u^k = -\sum_j \Gamma^k_{ij} u^j$.
* `PaperLib.Curvilinear.voss_weyl_identity`: the Voss--Weyl identity
  $(\sqrt{g})^{-1} \partial_i \sqrt{g} = \sum_j \Gamma^j_{ij}$.
* `PaperLib.Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero`: the
  vanishing frame-divergence identity $\sum_i \partial_i (\sqrt{g}\, u^i) = 0$.
* `PaperLib.Curvilinear.setIntegral_coordinateDeriv_eq_zero`,
  `PaperLib.Curvilinear.setIntegral_partialDeriv_eq_zero`: vanishing of coordinate-derivative
  integrals for $C^1$ compactly supported maps on open domains.
* `PaperLib.Curvilinear.christoffelSecond_nonlinearShearMap_ne_zero`: concrete non-vacuity witness
  on `nonlinearShearMap` exhibiting a nonvanishing Christoffel symbol $\Gamma^0_{11} = 1 \ne 0$.

## References

* M. S. Shikakhwa, *The Vector and Canonical Components of the Momentum Operator in 3D Euclidean
  Space Spanned by General Curvilinear Coordinates*, arXiv:2606.24572 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace Topology

namespace PaperLib.Curvilinear

/-! ### Covariant basis, metric tensor, and contravariant frame -/

section MetricAndFrame

variable {D : ℕ}

private noncomputable abbrev coordProjV (m : Fin D) : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  EuclideanSpace.proj m

private theorem coordDeriv_euclidean_apply
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f q) (i m : Fin D) :
    TauCeti.coordinateDeriv [i] f q m = partialDeriv i (fun y ↦ f y m) q := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, partialDeriv_eq_fderiv]
  have hcomp := ((coordProjV m).hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  have hfun : ((coordProjV m : EuclideanSpace ℝ (Fin D) → ℝ) ∘ f) = fun y ↦ f y m := rfl
  rw [hfun] at hcomp
  rw [hcomp]
  rfl

private theorem fderiv_inner_euclidean
    {u v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q)
    (i : Fin D) :
    partialDeriv i (fun y ↦ ⟪u y, v y⟫_ℝ) q =
      ⟪TauCeti.coordinateDeriv [i] u q, v q⟫_ℝ +
        ⟪u q, TauCeti.coordinateDeriv [i] v q⟫_ℝ := by
  rw [partialDeriv_eq_fderiv, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have h := (hu.hasFDerivAt.inner ℝ hv.hasFDerivAt).fderiv
  have hev := congrArg
    (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h
  simpa [real_inner_comm, add_comm] using hev

/-- The `a`-th covariant coordinate basis vector `u_a(q) = ∂_a Φ(q)` in `EuclideanSpace ℝ (Fin D)`.
-/
noncomputable def covariantBasis (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  TauCeti.coordinateDeriv [a] Φ q

theorem covariantBasis_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (q : EuclideanSpace ℝ (Fin D)) :
    covariantBasis Φ a q = TauCeti.coordinateDeriv [a] Φ q := (rfl)

/-- The `m`-th Cartesian component of `covariantBasis Φ a q` is the `(m, a)`-entry of the
Jacobian matrix `J_Φ(q)`. -/
@[simp]
theorem covariantBasis_apply {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q) (a m : Fin D) :
    covariantBasis Φ a q m = jacobianMatrix Φ q m a := by
  rw [covariantBasis_def, coordDeriv_euclidean_apply hΦ a m, jacobianMatrix_apply]

/-- Local congruence for `covariantBasis`. -/
theorem covariantBasis_congr_eventuallyEq
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (h : Φ =ᶠ[nhds q] Ψ) (a : Fin D) :
    covariantBasis Φ a q = covariantBasis Ψ a q := by
  simp only [covariantBasis_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    h.fderiv_eq]

/-- For a `C²` map `Φ` at `q`, each covariant basis vector `covariantBasis Φ a` is differentiable
at `q`. -/
theorem differentiableAt_covariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (a : Fin D) :
    DifferentiableAt ℝ (covariantBasis Φ a) q := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ Φ) q :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfun : covariantBasis Φ a = fun y ↦ fderiv ℝ Φ y (EuclideanSpace.single a 1) := by
    funext y
    rw [covariantBasis_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hfun]
  exact hfd.clm_apply (differentiableAt_const _)

/-- Higher regularity: if `Φ` is `C^{m+1}` at `q`, then `covariantBasis Φ a` is `C^m` at `q`. -/
theorem contDiffAt_covariantBasis {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ q) (a : Fin D) :
    ContDiffAt ℝ m (covariantBasis Φ a) q := by
  have hfd : ContDiffAt ℝ m (fderiv ℝ Φ) q :=
    hΦ.fderiv_right (m := (m : WithTop ℕ∞)) le_rfl
  have hfun : covariantBasis Φ a = fun y ↦ fderiv ℝ Φ y (EuclideanSpace.single a 1) := by
    funext y
    rw [covariantBasis_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hfun]
  exact hfd.clm_apply contDiffAt_const

/-- The induced Riemannian metric tensor `(g_{ab}(q))` with entries `⟪u_a(q), u_b(q)⟫_ℝ`. -/
noncomputable def metricMatrix (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a b ↦ ⟪covariantBasis Φ a q, covariantBasis Φ b q⟫_ℝ

theorem metricMatrix_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    metricMatrix Φ q = Matrix.of fun a b ↦ ⟪covariantBasis Φ a q, covariantBasis Φ b q⟫_ℝ := (rfl)

@[simp]
theorem metricMatrix_apply (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) (a b : Fin D) :
    metricMatrix Φ q a b = ⟪covariantBasis Φ a q, covariantBasis Φ b q⟫_ℝ := (rfl)

/-- The induced metric matrix factors as `J_Φ(q)ᵀ * J_Φ(q)`. -/
theorem metricMatrix_eq_transpose_mul
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) :
    metricMatrix Φ q = (jacobianMatrix Φ q)ᵀ * jacobianMatrix Φ q := by
  ext a b
  rw [metricMatrix_apply, PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, Matrix.transpose_apply, covariantBasis_apply hΦ a m,
    covariantBasis_apply hΦ b m, mul_comm]

/-- The induced metric matrix is symmetric. -/
theorem metricMatrix_isSymm (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    (metricMatrix Φ q).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, metricMatrix_apply, real_inner_comm]

/-- The determinant `g(q) = det (g_{ab}(q))` of the induced metric matrix. -/
noncomputable def metricDet (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (metricMatrix Φ q).det

theorem metricDet_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    metricDet Φ q = (metricMatrix Φ q).det := (rfl)

/-- The metric determinant satisfies `g(q) = (det J_Φ(q))²`. -/
theorem metricDet_eq_sq {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q) :
    metricDet Φ q = (jacobianDet Φ q) ^ 2 := by
  rw [metricDet_def, metricMatrix_eq_transpose_mul hΦ, Matrix.det_mul, Matrix.det_transpose,
    jacobianDet_eq_det, sq]

/-- The metric determinant is nonnegative. -/
theorem metricDet_nonneg {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q) :
    0 ≤ metricDet Φ q := by
  rw [metricDet_eq_sq hΦ]
  exact sq_nonneg _

/-- The metric determinant is strictly positive when `jacobianDet Φ q ≠ 0`. -/
theorem metricDet_pos {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q)
    (hJ : jacobianDet Φ q ≠ 0) :
    0 < metricDet Φ q := by
  rw [metricDet_eq_sq hΦ]
  exact sq_pos_of_ne_zero hJ

/-- The curvilinear volume element `√g(q) = √(det g(q))`. -/
noncomputable def volumeFactor (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.sqrt (metricDet Φ q)

theorem volumeFactor_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    volumeFactor Φ q = Real.sqrt (metricDet Φ q) := (rfl)

/-- In Euclidean space, `√g(q) = |det J_Φ(q)|`. -/
theorem volumeFactor_eq_abs {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q) :
    volumeFactor Φ q = |jacobianDet Φ q| := by
  rw [volumeFactor_def, metricDet_eq_sq hΦ, Real.sqrt_sq_eq_abs]

theorem volumeFactor_nonneg (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    0 ≤ volumeFactor Φ q :=
  Real.sqrt_nonneg _

theorem volumeFactor_pos {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q)
    (hJ : jacobianDet Φ q ≠ 0) :
    0 < volumeFactor Φ q := by
  rw [volumeFactor_eq_abs hΦ]
  exact abs_pos.mpr hJ

theorem volumeFactor_ne_zero {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ q)
    (hJ : jacobianDet Φ q ≠ 0) :
    volumeFactor Φ q ≠ 0 :=
  (volumeFactor_pos hΦ hJ).ne'

/-- The inverse metric tensor `(g^{ab}(q)) = (g_{ab}(q))⁻¹`. -/
noncomputable def invMetricMatrix (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (metricMatrix Φ q)⁻¹

theorem invMetricMatrix_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    invMetricMatrix Φ q = (metricMatrix Φ q)⁻¹ := (rfl)

theorem metricMatrix_mul_invMetricMatrix
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) :
    metricMatrix Φ q * invMetricMatrix Φ q = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (metricDet_pos hΦ hJ).ne')

theorem invMetricMatrix_mul_metricMatrix
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) :
    invMetricMatrix Φ q * metricMatrix Φ q = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metricDet_pos hΦ hJ).ne')

theorem invMetricMatrix_isSymm (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (q : EuclideanSpace ℝ (Fin D)) :
    (invMetricMatrix Φ q).IsSymm := by
  rw [invMetricMatrix_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (metricMatrix_isSymm Φ q).eq]

/-- The `a`-th contravariant coordinate basis vector `u^a(q) = ∑_b g^{ab}(q) u_b(q)`. -/
noncomputable def contravariantBasis (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (q : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  ∑ b : Fin D, invMetricMatrix Φ q a b • covariantBasis Φ b q

theorem contravariantBasis_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : Fin D) (q : EuclideanSpace ℝ (Fin D)) :
    contravariantBasis Φ a q =
      ∑ b : Fin D, invMetricMatrix Φ q a b • covariantBasis Φ b q := (rfl)

/-- Biorthogonality `⟪u^a(q), u_b(q)⟫_ℝ = δ^a_b` when `det J_Φ(q) ≠ 0`. -/
theorem inner_contravariantBasis_covariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) (a b : Fin D) :
    ⟪contravariantBasis Φ a q, covariantBasis Φ b q⟫_ℝ = if a = b then 1 else 0 := by
  rw [contravariantBasis_def, sum_inner]
  simp_rw [real_inner_smul_left, ← metricMatrix_apply, ← Matrix.mul_apply]
  rw [invMetricMatrix_mul_metricMatrix hΦ hJ, Matrix.one_apply]

/-- Biorthogonality `⟪u_a(q), u^b(q)⟫_ℝ = δ_a^b` when `det J_Φ(q) ≠ 0`. -/
theorem inner_covariantBasis_contravariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) (a b : Fin D) :
    ⟪covariantBasis Φ a q, contravariantBasis Φ b q⟫_ℝ = if a = b then 1 else 0 := by
  rw [real_inner_comm, inner_contravariantBasis_covariantBasis hΦ hJ b a]
  simp only [eq_comm]

/-- Inner product of contravariant basis vectors: `⟪u^a(q), u^b(q)⟫_ℝ = g^{ab}(q)`. -/
theorem inner_contravariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) (a b : Fin D) :
    ⟪contravariantBasis Φ a q, contravariantBasis Φ b q⟫_ℝ = invMetricMatrix Φ q a b := by
  rw [contravariantBasis_def, sum_inner]
  have hterm : ∀ c : Fin D,
      ⟪invMetricMatrix Φ q a c • covariantBasis Φ c q, contravariantBasis Φ b q⟫_ℝ =
        invMetricMatrix Φ q a c * (if c = b then 1 else 0) := fun c ↦ by
    rw [real_inner_smul_left, inner_covariantBasis_contravariantBasis hΦ hJ c b]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The `m`-th Cartesian component of `contravariantBasis Φ a q` equals the `(a, m)`-entry of the
inverse Jacobian matrix `(J_Φ(q))⁻¹`. -/
theorem contravariantBasis_apply_eq_invJacobian
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) (a m : Fin D) :
    contravariantBasis Φ a q m = (jacobianMatrix Φ q)⁻¹ a m := by
  have hunitJ : IsUnit (jacobianMatrix Φ q).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← jacobianDet_eq_det])
  have hinv_g : invMetricMatrix Φ q =
      (jacobianMatrix Φ q)⁻¹ * ((jacobianMatrix Φ q)⁻¹)ᵀ := by
    rw [invMetricMatrix_def, metricMatrix_eq_transpose_mul hΦ,
      Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hmul : invMetricMatrix Φ q * (jacobianMatrix Φ q)ᵀ = (jacobianMatrix Φ q)⁻¹ := by
    rw [hinv_g, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hunitJ, Matrix.transpose_one, Matrix.mul_one]
  calc contravariantBasis Φ a q m
      = ∑ b : Fin D, invMetricMatrix Φ q a b * covariantBasis Φ b q m := by
        simp [contravariantBasis_def, smul_eq_mul]
    _ = ∑ b : Fin D, invMetricMatrix Φ q a b * (jacobianMatrix Φ q)ᵀ b m := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [covariantBasis_apply hΦ b m, Matrix.transpose_apply]
    _ = (invMetricMatrix Φ q * (jacobianMatrix Φ q)ᵀ) a m := (Matrix.mul_apply ..).symm
    _ = (jacobianMatrix Φ q)⁻¹ a m := by rw [hmul]

/-- For a local left inverse `Ψ` of `Φ` near `q`, the `m`-th component of `u^a(q)` is
`∂_m Ψ^a(Φ q) = (∇ Ψ^a)(Φ q)_m`. -/
theorem contravariantBasis_apply_eq_inv
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΨ : DifferentiableAt ℝ Ψ (Φ q)) (hΦ : DifferentiableAt ℝ Φ q)
    (hΨΦ : ∀ᶠ y in nhds q, Ψ (Φ y) = y) (a m : Fin D) :
    contravariantBasis Φ a q m = partialDeriv m (fun x ↦ Ψ x a) (Φ q) := by
  have hJ := jacobianDet_ne_zero_of_local_inv hΨ hΦ hΨΦ
  rw [contravariantBasis_apply_eq_invJacobian hΦ hJ a m, ← jacobianMatrix_inv_eq hΨ hΦ hΨΦ,
    jacobianMatrix_apply]

private lemma euclideanSpace_sum_apply (g : Fin D → EuclideanSpace ℝ (Fin D)) (m : Fin D) :
    (∑ a : Fin D, g a) m = ∑ a : Fin D, g a m := by
  simp [Finset.sum_apply]

/-- Frame expansion in the covariant basis: `v = ∑_a ⟪u^a(q), v⟫_ℝ • u_a(q)`. -/
theorem eq_sum_inner_contravariant_smul_covariant
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0)
    (v : EuclideanSpace ℝ (Fin D)) :
    v = ∑ a : Fin D, ⟪contravariantBasis Φ a q, v⟫_ℝ • covariantBasis Φ a q := by
  have hunitJ : IsUnit (jacobianMatrix Φ q).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← jacobianDet_eq_det])
  ext m
  rw [euclideanSpace_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc v m = ∑ k : Fin D, (1 : Matrix (Fin D) (Fin D) ℝ) m k * v k := by
        simp [Matrix.one_apply]
    _ = ∑ k : Fin D, (jacobianMatrix Φ q * (jacobianMatrix Φ q)⁻¹) m k * v k := by
        rw [Matrix.mul_nonsing_inv _ hunitJ]
    _ = ∑ a : Fin D, (∑ k : Fin D, (jacobianMatrix Φ q)⁻¹ a k * v k) *
          jacobianMatrix Φ q m a := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ a : Fin D, ⟪contravariantBasis Φ a q, v⟫_ℝ * covariantBasis Φ a q m := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [PiLp.inner_apply, covariantBasis_apply hΦ a m]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, contravariantBasis_apply_eq_invJacobian hΦ hJ a k,
          mul_comm]

/-- Frame expansion in the contravariant basis: `v = ∑_a ⟪v, u_a(q)⟫_ℝ • u^a(q)`. -/
theorem eq_sum_inner_covariant_smul_contravariant
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0)
    (v : EuclideanSpace ℝ (Fin D)) :
    v = ∑ a : Fin D, ⟪v, covariantBasis Φ a q⟫_ℝ • contravariantBasis Φ a q := by
  have hunitJ : IsUnit (jacobianMatrix Φ q).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← jacobianDet_eq_det])
  ext m
  rw [euclideanSpace_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc v m = ∑ k : Fin D, v k * (1 : Matrix (Fin D) (Fin D) ℝ) k m := by
        simp [Matrix.one_apply]
    _ = ∑ k : Fin D, v k * (jacobianMatrix Φ q * (jacobianMatrix Φ q)⁻¹) k m := by
        rw [Matrix.mul_nonsing_inv _ hunitJ]
    _ = ∑ a : Fin D, (∑ k : Fin D, covariantBasis Φ a q k * v k) *
          contravariantBasis Φ a q m := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, contravariantBasis_apply_eq_invJacobian hΦ hJ a m]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [covariantBasis_apply hΦ a k]
        ring
    _ = ∑ a : Fin D, ⟪v, covariantBasis Φ a q⟫_ℝ * contravariantBasis Φ a q m := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]

/-- Near a regular point of a `C²` map `Φ`, `jacobianDet Φ` is nonzero on a neighborhood and
`contravariantBasis Φ a` is differentiable at `q`. -/
theorem differentiableAt_contravariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) (a : Fin D) :
    DifferentiableAt ℝ (contravariantBasis Φ a) q := by
  have hΦ_diff : DifferentiableAt ℝ Φ q := hΦ.differentiableAt (by norm_num)
  have hΦ_ev : ∀ᶠ y in nhds q, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hg_ent : ∀ c d : Fin D, DifferentiableAt ℝ (fun y ↦ metricMatrix Φ y c d) q :=
    fun c d ↦ ((differentiableAt_covariantBasis hΦ c).hasFDerivAt.inner ℝ
      (differentiableAt_covariantBasis hΦ d).hasFDerivAt).differentiableAt
  have hdet_ev : metricDet Φ =ᶠ[nhds q] fun y ↦ jacobianDet Φ y * jacobianDet Φ y := by
    filter_upwards [hΦ_ev] with y hy
    rw [metricDet_eq_sq hy, sq]
  have hdet_diff : DifferentiableAt ℝ (metricDet Φ) q :=
    ((differentiableAt_jacobianDet hΦ).mul
      (differentiableAt_jacobianDet hΦ)).congr_of_eventuallyEq hdet_ev
  have hadj_diff : ∀ b : Fin D,
      DifferentiableAt ℝ (fun y ↦ (metricMatrix Φ y).adjugate a b) q :=
    fun b ↦ Matrix.differentiableAt_adjugate_apply (metricMatrix Φ) q hg_ent a b
  have hinv_ent : ∀ b : Fin D, DifferentiableAt ℝ (fun y ↦ invMetricMatrix Φ y a b) q := by
    intro b
    have hfun : (fun y ↦ invMetricMatrix Φ y a b) =
        fun y ↦ (metricDet Φ y)⁻¹ * (metricMatrix Φ y).adjugate a b := by
      funext y
      rw [invMetricMatrix_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, metricDet_def]
      simp
    rw [hfun]
    exact ((differentiableAt_inv (metricDet_pos hΦ_diff hJ).ne').comp q hdet_diff).mul
      (hadj_diff b)
  have hfun : contravariantBasis Φ a =
      fun y ↦ ∑ b : Fin D, invMetricMatrix Φ y a b • covariantBasis Φ b y := rfl
  rw [hfun]
  exact DifferentiableAt.fun_sum fun b _ ↦
    (hinv_ent b).smul (differentiableAt_covariantBasis hΦ b)

end MetricAndFrame

/-! ### Christoffel symbols, frame derivatives, and Voss--Weyl identity -/

section Christoffel

variable {D : ℕ}

/-- Christoffel symbol of the second kind `Γ^k_{ij}(q) = ⟪u^k(q), ∂_i u_j(q)⟫_ℝ`. -/
noncomputable def christoffelSecond (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (k i j : Fin D) (q : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ⟪contravariantBasis Φ k q, TauCeti.coordinateDeriv [i] (covariantBasis Φ j) q⟫_ℝ

theorem christoffelSecond_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (k i j : Fin D) (q : EuclideanSpace ℝ (Fin D)) :
    christoffelSecond Φ k i j q =
      ⟪contravariantBasis Φ k q, TauCeti.coordinateDeriv [i] (covariantBasis Φ j) q⟫_ℝ := (rfl)

/-- For a `C²` map `Φ` at `q`, the `m`-th component of `∂_i u_j(q)` equals `∂_i ∂_j Φ^m(q)`. -/
private theorem coordDeriv_covariantBasis_apply
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (i j m : Fin D) :
    TauCeti.coordinateDeriv [i] (covariantBasis Φ j) q m =
      partialDeriv i (partialDeriv j (fun y ↦ Φ y m)) q := by
  have hΦ_ev : ∀ᶠ y in nhds q, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hcongr : (fun y ↦ covariantBasis Φ j y m) =ᶠ[nhds q]
      partialDeriv j (fun y ↦ Φ y m) := by
    filter_upwards [hΦ_ev] with y hy
    rw [covariantBasis_apply hy j m, jacobianMatrix_apply]
  rw [coordDeriv_euclidean_apply (differentiableAt_covariantBasis hΦ j) i m]
  exact partialDeriv_congr_eventuallyEq hcongr i

/-- Symmetry of the Christoffel symbols in the lower indices: `Γ^k_{ij} = Γ^k_{ji}`. -/
theorem christoffelSecond_symm
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (k i j : Fin D) :
    christoffelSecond Φ k i j q = christoffelSecond Φ k j i q := by
  rw [christoffelSecond_def, christoffelSecond_def]
  congr 1
  ext m
  rw [coordDeriv_covariantBasis_apply hΦ i j m, coordDeriv_covariantBasis_apply hΦ j i m]
  exact partialDeriv_comm ((coordProjV m).contDiff.contDiffAt.comp q hΦ) i j

/-- Expansion of covariant basis derivatives: `∂_i u_j(q) = ∑_k Γ^k_{ij}(q) u_k(q)`. -/
theorem partialDeriv_covariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : jacobianDet Φ q ≠ 0) (i j : Fin D) :
    TauCeti.coordinateDeriv [i] (covariantBasis Φ j) q =
      ∑ k : Fin D, christoffelSecond Φ k i j q • covariantBasis Φ k q :=
  eq_sum_inner_contravariant_smul_covariant hΦ hJ _

/-- Expansion of contravariant basis derivatives: `∂_i u^k(q) = -∑_j Γ^k_{ij}(q) u^j(q)`. -/
theorem partialDeriv_contravariantBasis
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) (k i : Fin D) :
    TauCeti.coordinateDeriv [i] (contravariantBasis Φ k) q =
      -∑ j : Fin D, christoffelSecond Φ k i j q • contravariantBasis Φ j q := by
  have hΦ_diff : DifferentiableAt ℝ Φ q := hΦ.differentiableAt (by norm_num)
  have hΦ_ev : ∀ᶠ y in nhds q, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hJ_ev : ∀ᶠ y in nhds q, jacobianDet Φ y ≠ 0 :=
    (differentiableAt_jacobianDet hΦ).continuousAt.eventually_ne hJ
  have hinner : ∀ j : Fin D,
      ⟪TauCeti.coordinateDeriv [i] (contravariantBasis Φ k) q, covariantBasis Φ j q⟫_ℝ =
        -christoffelSecond Φ k i j q := by
    intro j
    have hconst : (fun y ↦ ⟪contravariantBasis Φ k y, covariantBasis Φ j y⟫_ℝ) =ᶠ[nhds q]
        fun _ ↦ if k = j then (1 : ℝ) else 0 := by
      filter_upwards [hΦ_ev, hJ_ev] with y hyΦ hyJ
      exact inner_contravariantBasis_covariantBasis hyΦ hyJ k j
    have hzero : partialDeriv i (fun y ↦ ⟪contravariantBasis Φ k y, covariantBasis Φ j y⟫_ℝ) q =
        0 := by
      rw [partialDeriv_congr_eventuallyEq hconst i, partialDeriv_const]
    rw [fderiv_inner_euclidean (differentiableAt_contravariantBasis hΦ hJ k)
      (differentiableAt_covariantBasis hΦ j) i] at hzero
    rw [christoffelSecond_def]
    linarith
  rw [eq_sum_inner_covariant_smul_contravariant hΦ_diff hJ
    (TauCeti.coordinateDeriv [i] (contravariantBasis Φ k) q), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hinner j, neg_smul]

/-- Koszul metric-derivative formula for Christoffel symbols:
`Γ^k_{ij} = (1 / 2) ∑_l g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
theorem christoffelSecond_eq_metricDeriv
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) (k i j : Fin D) :
    christoffelSecond Φ k i j q =
      (2⁻¹ : ℝ) * ∑ l : Fin D, invMetricMatrix Φ q k l *
        (partialDeriv i (fun y ↦ metricMatrix Φ y j l) q +
          partialDeriv j (fun y ↦ metricMatrix Φ y i l) q -
          partialDeriv l (fun y ↦ metricMatrix Φ y i j) q) := by
  have hΦ_diff : DifferentiableAt ℝ Φ q := hΦ.differentiableAt (by norm_num)
  have hdg : ∀ a b c : Fin D,
      partialDeriv a (fun y ↦ metricMatrix Φ y b c) q =
        ∑ m : Fin D, (christoffelSecond Φ m a b q * metricMatrix Φ q m c +
          christoffelSecond Φ m a c q * metricMatrix Φ q b m) := fun a b c ↦ by
    have heq : (fun y ↦ metricMatrix Φ y b c) =
        fun y ↦ ⟪covariantBasis Φ b y, covariantBasis Φ c y⟫_ℝ := rfl
    rw [heq, fderiv_inner_euclidean (differentiableAt_covariantBasis hΦ b)
      (differentiableAt_covariantBasis hΦ c) a,
      partialDeriv_covariantBasis hΦ_diff hJ a b, partialDeriv_covariantBasis hΦ_diff hJ a c,
      sum_inner, inner_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, metricMatrix_apply, metricMatrix_apply]
  have hcomb : ∀ l : Fin D,
      partialDeriv i (fun y ↦ metricMatrix Φ y j l) q +
          partialDeriv j (fun y ↦ metricMatrix Φ y i l) q -
          partialDeriv l (fun y ↦ metricMatrix Φ y i j) q =
        2 * ∑ m : Fin D, christoffelSecond Φ m i j q * metricMatrix Φ q m l := fun l ↦ by
    rw [hdg i j l, hdg j i l, hdg l i j]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h_ji : christoffelSecond Φ m j i q = christoffelSecond Φ m i j q :=
      christoffelSecond_symm hΦ m j i
    have h_li : christoffelSecond Φ m l i q = christoffelSecond Φ m i l q :=
      christoffelSecond_symm hΦ m l i
    have h_lj : christoffelSecond Φ m l j q = christoffelSecond Φ m j l q :=
      christoffelSecond_symm hΦ m l j
    have h_jm : metricMatrix Φ q j m = metricMatrix Φ q m j := by
      simp only [metricMatrix_apply, real_inner_comm]
    have h_im : metricMatrix Φ q i m = metricMatrix Φ q m i := by
      simp only [metricMatrix_apply, real_inner_comm]
    rw [h_ji, h_li, h_lj, h_jm, h_im]
    ring
  simp_rw [hcomb]
  calc christoffelSecond Φ k i j q
      = ∑ m : Fin D, christoffelSecond Φ m i j q * (if k = m then 1 else 0) := by
        simp
    _ = ∑ m : Fin D, christoffelSecond Φ m i j q *
          (invMetricMatrix Φ q * metricMatrix Φ q) k m := by
        rw [invMetricMatrix_mul_metricMatrix hΦ_diff hJ]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.one_apply]
    _ = (2⁻¹ : ℝ) * ∑ l : Fin D, invMetricMatrix Φ q k l *
          (2 * ∑ m : Fin D, christoffelSecond Φ m i j q * metricMatrix Φ q m l) := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have h_lm : metricMatrix Φ q l m = metricMatrix Φ q m l := by
          simp only [metricMatrix_apply, real_inner_comm]
        rw [h_lm]
        ring

/-- **Voss--Weyl identity**: `(√g)⁻¹ ∂_i (√g) = ∑_j Γ^j_{ij}` at every `C²` regular point `q`. -/
theorem voss_weyl_identity
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) (i : Fin D) :
    (volumeFactor Φ q)⁻¹ * partialDeriv i (volumeFactor Φ) q =
      ∑ j : Fin D, christoffelSecond Φ j i j q := by
  have hΦ_diff : DifferentiableAt ℝ Φ q := hΦ.differentiableAt (by norm_num)
  have hΦ_ev : ∀ᶠ y in nhds q, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hJ_cont : ContinuousAt (jacobianDet Φ) q := (differentiableAt_jacobianDet hΦ).continuousAt
  have hlog : (volumeFactor Φ q)⁻¹ * partialDeriv i (volumeFactor Φ) q =
      (jacobianDet Φ q)⁻¹ * partialDeriv i (jacobianDet Φ) q := by
    rcases lt_or_gt_of_ne hJ with hneg | hpos
    · have hcongr : volumeFactor Φ =ᶠ[nhds q] fun y ↦ -jacobianDet Φ y := by
        filter_upwards [hΦ_ev, hJ_cont.eventually (isOpen_Iio.mem_nhds hneg)] with y hyΦ hyneg
        rw [volumeFactor_eq_abs hyΦ, abs_of_neg hyneg]
      rw [partialDeriv_congr_eventuallyEq hcongr i, partialDeriv_neg,
        volumeFactor_eq_abs hΦ_diff, abs_of_neg hneg]
      ring
    · have hcongr : volumeFactor Φ =ᶠ[nhds q] jacobianDet Φ := by
        filter_upwards [hΦ_ev, hJ_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with y hyΦ hypos
        rw [volumeFactor_eq_abs hyΦ, abs_of_pos hypos]
      rw [partialDeriv_congr_eventuallyEq hcongr i, volumeFactor_eq_abs hΦ_diff, abs_of_pos hpos]
  have hadj : (jacobianMatrix Φ q).adjugate =
      jacobianDet Φ q • (jacobianMatrix Φ q)⁻¹ := by
    have hunit : IsUnit (jacobianMatrix Φ q).det :=
      isUnit_iff_ne_zero.mpr (by rwa [← jacobianDet_eq_det])
    rw [jacobianDet_eq_det]
    exact Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv _ hunit)
  rw [hlog, partialDeriv_jacobianDet_adjugate hΦ i, hadj, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, inv_mul_cancel_left₀ hJ, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [christoffelSecond_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcomm : partialDeriv i (partialDeriv j (fun y ↦ Φ y m)) q =
      partialDeriv j (partialDeriv i (fun y ↦ Φ y m)) q :=
    partialDeriv_comm ((coordProjV m).contDiff.contDiffAt.comp q hΦ) i j
  rw [RCLike.inner_apply, conj_trivial, contravariantBasis_apply_eq_invJacobian hΦ_diff hJ j m,
    coordDeriv_covariantBasis_apply hΦ i j m, hcomm, mul_comm]

/-- **Vanishing frame-divergence identity**: `∑_i ∂_i (√g · u^i)(q) = 0` for any `C²` regular
coordinate map `Φ` at `q`. -/
theorem sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : jacobianDet Φ q ≠ 0) :
    ∑ i : Fin D, TauCeti.coordinateDeriv [i]
      (fun y ↦ volumeFactor Φ y • contravariantBasis Φ i y) q = 0 := by
  have hΦ_diff : DifferentiableAt ℝ Φ q := hΦ.differentiableAt (by norm_num)
  have hΦ_ev : ∀ᶠ y in nhds q, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hJ_cont : ContinuousAt (jacobianDet Φ) q := (differentiableAt_jacobianDet hΦ).continuousAt
  have hV_diff : DifferentiableAt ℝ (volumeFactor Φ) q := by
    rcases lt_or_gt_of_ne hJ with hneg | hpos
    · have hcongr : volumeFactor Φ =ᶠ[nhds q] fun y ↦ -jacobianDet Φ y := by
        filter_upwards [hΦ_ev, hJ_cont.eventually (isOpen_Iio.mem_nhds hneg)] with y hyΦ hyneg
        rw [volumeFactor_eq_abs hyΦ, abs_of_neg hyneg]
      exact (differentiableAt_jacobianDet hΦ).neg.congr_of_eventuallyEq hcongr
    · have hcongr : volumeFactor Φ =ᶠ[nhds q] jacobianDet Φ := by
        filter_upwards [hΦ_ev, hJ_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with y hyΦ hypos
        rw [volumeFactor_eq_abs hyΦ, abs_of_pos hypos]
      exact (differentiableAt_jacobianDet hΦ).congr_of_eventuallyEq hcongr
  have hterm : ∀ i : Fin D,
      TauCeti.coordinateDeriv [i] (fun y ↦ volumeFactor Φ y • contravariantBasis Φ i y) q =
        volumeFactor Φ q •
          ((∑ j : Fin D, christoffelSecond Φ j i j q) • contravariantBasis Φ i q -
            ∑ j : Fin D, christoffelSecond Φ i i j q • contravariantBasis Φ j q) := by
    intro i
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hsmul := (hV_diff.hasFDerivAt.smul
      (differentiableAt_contravariantBasis hΦ hJ i).hasFDerivAt).fderiv
    have heval := congrArg
      (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) ↦
        L (EuclideanSpace.single i 1)) hsmul
    change (fderiv ℝ (fun y ↦ volumeFactor Φ y • contravariantBasis Φ i y) q)
      (EuclideanSpace.single i 1) =
        volumeFactor Φ q • (fderiv ℝ (contravariantBasis Φ i) q) (EuclideanSpace.single i 1) +
          (fderiv ℝ (volumeFactor Φ) q) (EuclideanSpace.single i 1) • contravariantBasis Φ i q
      at heval
    have hpd : partialDeriv i (volumeFactor Φ) q =
        volumeFactor Φ q * ∑ j : Fin D, christoffelSecond Φ j i j q := by
      have hv := voss_weyl_identity hΦ hJ i
      have hv0 := volumeFactor_ne_zero hΦ_diff hJ
      calc partialDeriv i (volumeFactor Φ) q
          = volumeFactor Φ q * ((volumeFactor Φ q)⁻¹ * partialDeriv i (volumeFactor Φ) q) := by
            field_simp [hv0]
        _ = volumeFactor Φ q * ∑ j : Fin D, christoffelSecond Φ j i j q := by rw [hv]
    calc fderiv ℝ (fun y ↦ volumeFactor Φ y • contravariantBasis Φ i y) q
          (EuclideanSpace.single i 1)
        = partialDeriv i (volumeFactor Φ) q • contravariantBasis Φ i q +
            volumeFactor Φ q • TauCeti.coordinateDeriv [i] (contravariantBasis Φ i) q := by
          rw [heval, add_comm, partialDeriv_eq_fderiv, TauCeti.coordinateDeriv_cons,
            TauCeti.coordinateDeriv_nil]
      _ = (volumeFactor Φ q * ∑ j : Fin D, christoffelSecond Φ j i j q) •
              contravariantBasis Φ i q +
            volumeFactor Φ q •
              (-∑ j : Fin D, christoffelSecond Φ i i j q • contravariantBasis Φ j q) := by
          rw [hpd, partialDeriv_contravariantBasis hΦ hJ i i]
      _ = volumeFactor Φ q •
            ((∑ j : Fin D, christoffelSecond Φ j i j q) • contravariantBasis Φ i q -
              ∑ j : Fin D, christoffelSecond Φ i i j q • contravariantBasis Φ j q) := by
          rw [mul_smul, smul_sub, smul_neg, sub_eq_add_neg]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun i j ↦ christoffelSecond Φ j i j q • contravariantBasis Φ i q)]
  have hcancel :
      (∑ j : Fin D, ∑ i : Fin D, christoffelSecond Φ j i j q • contravariantBasis Φ i q) -
        ∑ i : Fin D, ∑ j : Fin D, christoffelSecond Φ i i j q • contravariantBasis Φ j q = 0 := by
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [christoffelSecond_symm hΦ i j i]
  rw [hcancel, smul_zero]

end Christoffel

/-! ### Compact-support coordinate-derivative integral vanishing -/

section CompactIBP

open MeasureTheory

/-- On an open domain `U ⊆ EuclideanSpace ℝ (Fin D)`, the integral over `U` of any first-order
coordinate derivative of a `C¹` map `F : EuclideanSpace ℝ (Fin D) → V` with compact support
contained in `U` vanishes. -/
theorem setIntegral_coordinateDeriv_eq_zero {D : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin D) → V} (hF : ContDiffOn ℝ 1 F U)
    (hsupp : HasCompactSupport F) (hsuppU : tsupport F ⊆ U) (i : Fin D) :
    ∫ q in U, TauCeti.coordinateDeriv [i] F q = 0 := by
  have hF_global : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ U
    · exact hF.contDiffAt (hU.mem_nhds hx)
    · have h0 : F =ᶠ[nhds x] 0 := by
        refine Filter.eventually_of_mem ((isClosed_tsupport F).isOpen_compl.mem_nhds ?_) ?_
        · exact fun h ↦ hx (hsuppU h)
        · exact fun y hy ↦ Function.notMem_support.mp fun hs ↦ hy (subset_closure hs)
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    hF_global hsupp (EuclideanSpace.single i 1)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil] using h0
  · intro q hq
    have hnot : q ∉ tsupport F := fun hm ↦ hq (hsuppU hm)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      fderiv_of_notMem_tsupport ℝ hnot, zero_apply]

/-- Scalar version of `setIntegral_coordinateDeriv_eq_zero` for `partialDeriv`. -/
theorem setIntegral_partialDeriv_eq_zero {D : ℕ} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin D) → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hsupp : HasCompactSupport F) (hsuppU : tsupport F ⊆ U) (i : Fin D) :
    ∫ q in U, partialDeriv i F q = 0 := by
  simpa only [partialDeriv_def] using
    setIntegral_coordinateDeriv_eq_zero hU hF hsupp hsuppU i

end CompactIBP

/-! ### Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on the nonlinear `C²` diffeomorphism `nonlinearShearMap`:
at any point `ξ ∈ ℝ²`, the metric determinant is `36`, the volume factor is `6`, the Christoffel
symbol `Γ⁰₁₁ = 1 ≠ 0` is nontrivial, and the frame divergence vanishes identically. -/
theorem christoffelSecond_nonlinearShearMap_ne_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet nonlinearShearMap ξ = 6 ∧
    metricDet nonlinearShearMap ξ = 36 ∧
    volumeFactor nonlinearShearMap ξ = 6 ∧
    christoffelSecond nonlinearShearMap 0 1 1 ξ = 1 ∧
    ∑ i : Fin 2, TauCeti.coordinateDeriv [i]
      (fun y ↦ volumeFactor nonlinearShearMap y • contravariantBasis nonlinearShearMap i y)
      ξ = 0 := by
  have hd0 : ∀ y : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (fun z ↦ z 0) y := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hd1 : ∀ y : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (fun z ↦ z 1) y := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hJ_all : ∀ y : EuclideanSpace ℝ (Fin 2), jacobianDet nonlinearShearMap y = 6 := by
    intro y
    have h00 : jacobianMatrix nonlinearShearMap y 0 0 = 2 := by
      simp only [jacobianMatrix_apply, nonlinearShearMap_apply_zero]
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 + z 1 ^ 2) =
        fun z ↦ 2 * z 0 + z 1 * z 1 from by funext z; ring]
      rw [partialDeriv_add ((hd0 y).const_mul 2) ((hd1 y).fun_mul (hd1 y)) 0,
        partialDeriv_const_mul, partialDeriv_mul (hd1 y) (hd1 y) 0, partialDeriv_coord,
        partialDeriv_coord]
      norm_num
    have h01 : jacobianMatrix nonlinearShearMap y 0 1 = 2 * y 1 := by
      simp only [jacobianMatrix_apply, nonlinearShearMap_apply_zero]
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 + z 1 ^ 2) =
        fun z ↦ 2 * z 0 + z 1 * z 1 from by funext z; ring]
      rw [partialDeriv_add ((hd0 y).const_mul 2) ((hd1 y).fun_mul (hd1 y)) 1,
        partialDeriv_const_mul, partialDeriv_mul (hd1 y) (hd1 y) 1, partialDeriv_coord,
        partialDeriv_coord]
      simp [mul_comm, two_mul]
    have h10 : jacobianMatrix nonlinearShearMap y 1 0 = 0 := by
      simp only [jacobianMatrix_apply, nonlinearShearMap_apply_one]
      rw [partialDeriv_const_mul, partialDeriv_coord]
      norm_num
    have h11 : jacobianMatrix nonlinearShearMap y 1 1 = 3 := by
      simp only [jacobianMatrix_apply, nonlinearShearMap_apply_one]
      rw [partialDeriv_const_mul, partialDeriv_coord]
      norm_num
    rw [jacobianDet_eq_det, Matrix.det_fin_two, h00, h01, h10, h11]
    norm_num
  have hJ : jacobianDet nonlinearShearMap ξ = 6 := hJ_all ξ
  have hΦ2 : ContDiffAt ℝ 2 nonlinearShearMap ξ := contDiff_nonlinearShearMap.contDiffAt
  have hΦ1 : DifferentiableAt ℝ nonlinearShearMap ξ := hΦ2.differentiableAt (by norm_num)
  have hJne : jacobianDet nonlinearShearMap ξ ≠ 0 := by rw [hJ]; norm_num
  have hg : metricDet nonlinearShearMap ξ = 36 := by
    rw [metricDet_eq_sq hΦ1, hJ]; norm_num
  have hv : volumeFactor nonlinearShearMap ξ = 6 := by
    rw [volumeFactor_eq_abs hΦ1, hJ]; norm_num
  have hG : christoffelSecond nonlinearShearMap 0 1 1 ξ = 1 := by
    have hΨ1 : DifferentiableAt ℝ nonlinearShearInv (nonlinearShearMap ξ) :=
      contDiff_nonlinearShearInv.contDiffAt.differentiableAt (by norm_num)
    have hinv : ∀ m : Fin 2, contravariantBasis nonlinearShearMap 0 ξ m =
        partialDeriv m (fun x ↦ nonlinearShearInv x 0) (nonlinearShearMap ξ) :=
      contravariantBasis_apply_eq_inv hΨ1 hΦ1
        (Filter.Eventually.of_forall nonlinearShearInv_comp_map) 0
    have h0 : contravariantBasis nonlinearShearMap 0 ξ 0 = 1 / 2 := by
      rw [hinv 0]
      set w := nonlinearShearMap ξ
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ nonlinearShearInv x 0) =
          fun x ↦ (1 / 2 : ℝ) * x 0 - (1 / 18 : ℝ) * (x 1 * x 1) := by
        funext x; rw [nonlinearShearInv_apply_zero]; ring
      rw [hfun, partialDeriv_sub ((hd0 w).const_mul _) (((hd1 w).fun_mul (hd1 w)).const_mul _) 0,
        partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_mul (hd1 w) (hd1 w) 0,
        partialDeriv_coord, partialDeriv_coord]
      norm_num
    have h2 : TauCeti.coordinateDeriv [1] (covariantBasis nonlinearShearMap 1) ξ 0 = 2 := by
      rw [coordDeriv_covariantBasis_apply hΦ2 1 1 0]
      exact partialDeriv_second_nonlinearShearMap_ne_zero ξ
    have h2' : TauCeti.coordinateDeriv [1] (covariantBasis nonlinearShearMap 1) ξ 1 = 0 := by
      rw [coordDeriv_covariantBasis_apply hΦ2 1 1 1]
      have hconst : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ nonlinearShearMap y 1) =
          fun _ ↦ 3 := by
        funext y
        simp only [nonlinearShearMap_apply_one]
        rw [partialDeriv_const_mul, partialDeriv_coord]
        norm_num
      rw [hconst, partialDeriv_const]
    rw [christoffelSecond_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, h0, h2, h2']
    norm_num
  have hdiv := sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero hΦ2 hJne
  exact ⟨hJ, hg, hv, hG, hdiv⟩

end Witness

end PaperLib.Curvilinear

end
