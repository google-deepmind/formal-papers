module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian

import Mathlib.Algebra.Order.Star.Real

/-!
# Curvilinear Coordinate Pullbacks of Differential Operators

General-dimension pullback laws for first- and second-order differential operators (conservative
and non-conservative) under local curvilinear coordinate transformations on
`EuclideanSpace ℝ (Fin D)` (`TauCeti.CoordinateSpace D`), together with symmetry, positive
definiteness, and induced anisotropy properties of contravariant pullback tensors.

## Main declarations

* `PaperLib.Curvilinear.divergence`, `PaperLib.Curvilinear.divFormEllipticOp`,
  `PaperLib.Curvilinear.nonConservativeSecondOrderOp`: Euclidean divergence, divergence-form
  second-order elliptic operator, and non-conservative second-order differential operator.
* `PaperLib.Curvilinear.pullbackVectorField`, `PaperLib.Curvilinear.pullbackTensor`,
  `PaperLib.Curvilinear.scaledPullbackTensor`: contravariant vector field pullback, contravariant
  diffusion tensor `J_Ψ(Φ ξ) * a(Φ ξ) * J_Ψ(Φ ξ)ᵀ`, and Jacobian-weighted pullback tensor
  `J_Φ(ξ) • pullbackTensor Φ Ψ a ξ`.
* `PaperLib.Curvilinear.contDiffAt_partialDeriv`, `PaperLib.Curvilinear.contDiffAt_jacobianDet`,
  `PaperLib.Curvilinear.inv_jacobianDet_mul_partialDeriv_jacobianDet`: higher regularity of partial
  derivatives and Jacobian determinants, and the logarithmic derivative identity for `jacobianDet`.
* `PaperLib.Curvilinear.firstOrder_pullback`,
  `PaperLib.Curvilinear.secondOrder_nonConservative_pullback`,
  `PaperLib.Curvilinear.secondOrder_nonConservative_pullback_fwd`: pullback laws for first- and
  second-order non-conservative differential operators (in both inverse- and forward-derivative
  forms).
* `PaperLib.Curvilinear.divergence_pullback`, `PaperLib.Curvilinear.divergence_pullback_mul`,
  `PaperLib.Curvilinear.conservativeAdvection_pullback`,
  `PaperLib.Curvilinear.conservativeAdvection_pullback_mul`,
  `PaperLib.Curvilinear.divFormEllipticOp_pullback`,
  `PaperLib.Curvilinear.divFormEllipticOp_pullback_mul`: pullback laws for divergence, conservative
  advection, and divergence-form elliptic operators.
* `PaperLib.Curvilinear.divFormEllipticOp_div_jacobianDet`,
  `PaperLib.Curvilinear.divFormEllipticOp_div_jacobianDet_expanded`,
  `PaperLib.Curvilinear.divFormEllipticOp_pullback_density`: Jacobian-rescaled divergence-form
  splitting identities.
* `PaperLib.Curvilinear.pullbackTensor_isSymm`,
  `PaperLib.Curvilinear.scaledPullbackTensor_isSymm`, `PaperLib.Curvilinear.pullbackTensor_posDef`,
  `PaperLib.Curvilinear.scaledPullbackTensor_posDef`,
  `PaperLib.Curvilinear.pullbackTensor_scalar_mul_one`: symmetry, positive definiteness, and
  induced anisotropy for contravariant pullback tensors.
* `PaperLib.Curvilinear.pullbackTensor_shearScaleMap_one_posDef`,
  `PaperLib.Curvilinear.pullbackTensor_shearScaleMap_one_offDiag_ne_zero`: concrete witnesses on
  `EuclideanSpace ℝ (Fin 2)` demonstrating positive definiteness and nonzero off-diagonal entries.

## References

* Vladimir Fanaskov, Tianchi Yu, Alexander Rudikov, Ivan Oseledets, *General Covariance Data
  Augmentation for Neural PDE Solvers*, arXiv:2301.12730 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Curvilinear

/-! ### Differential operators and contravariant pullback tensors -/

section Operators

variable {D : ℕ}

/-- Helper: the `j`-th coordinate projection on `EuclideanSpace ℝ (Fin D)` as a `ℝ`-CLM. -/
private noncomputable abbrev coordProj (j : Fin D) : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private theorem coordProj_contDiffAt {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ m Φ x) (i : Fin D) :
    ContDiffAt ℝ m (fun y ↦ Φ y i) x :=
  (coordProj i).contDiff.contDiffAt.comp x hΦ

private theorem sum_sum_swap1 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  trans ∑ a, ∑ c, ∑ b, f a b c
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

private theorem sum_sum_swap2 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  trans ∑ c, ∑ a, ∑ b, ∑ d, f a b c d
  · exact sum_sum_swap1 fun a b c ↦ ∑ d, f a b c d
  · exact Finset.sum_congr rfl fun c _ ↦ sum_sum_swap1 fun a b d ↦ f a b c d

private theorem eventually_differentiableAt_comp_of_contDiffAt
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ)) :
    (∀ᶠ y in nhds ξ, DifferentiableAt ℝ Φ y) ∧
      (∀ᶠ y in nhds ξ, DifferentiableAt ℝ Ψ (Φ y)) :=
  ⟨(hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num),
    (hΦ.differentiableAt (by norm_num)).continuousAt.eventually
      ((hΨ.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))⟩

/-- The Euclidean divergence `∑_k ∂_k v_k(x)` of a vector field on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def divergence (v : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ k : Fin D, partialDeriv k (v k) x

theorem divergence_def (v : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    divergence v x = ∑ k : Fin D, partialDeriv k (v k) x := (rfl)

/-- Local congruence: the divergence at `x` depends only on the germ of each component at `x`. -/
theorem divergence_congr_eventuallyEq {v w : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (h : ∀ k : Fin D, v k =ᶠ[nhds x] w k) :
    divergence v x = divergence w x :=
  Finset.sum_congr rfl fun k _ ↦ partialDeriv_congr_eventuallyEq (h k) k

/-- Divergence-form second-order elliptic operator `∑_k ∂_k (∑_j a_{kj} ∂_j u)` at `x`. -/
noncomputable def divFormEllipticOp
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ k : Fin D, partialDeriv k (fun y ↦ ∑ j : Fin D, a y k j * partialDeriv j u y) x

theorem divFormEllipticOp_def
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    divFormEllipticOp a u x =
      ∑ k : Fin D, partialDeriv k (fun y ↦ ∑ j : Fin D, a y k j * partialDeriv j u y) x := (rfl)

/-- `divFormEllipticOp a u x` is the divergence of the flux field `k ↦ ∑_j a_{kj} ∂_j u`. -/
theorem divFormEllipticOp_eq_divergence
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    divFormEllipticOp a u x =
      divergence (fun k y ↦ ∑ j : Fin D, a y k j * partialDeriv j u y) x := (rfl)

/-- Non-conservative second-order differential operator `∑_k ∑_j a_{kj}(x) ∂_k ∂_j u(x)`. -/
noncomputable def nonConservativeSecondOrderOp
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ k : Fin D, ∑ j : Fin D, a x k j * partialDeriv k (partialDeriv j u) x

theorem nonConservativeSecondOrderOp_def
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (u : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    nonConservativeSecondOrderOp a u x =
      ∑ k : Fin D, ∑ j : Fin D, a x k j * partialDeriv k (partialDeriv j u) x := (rfl)

/-- Contravariant pullback of a vector field `c` along `(Φ, Ψ)`:
`c̃^i(ξ) = ∑_α c^α(Φ ξ) ∂_α Ψ^i(Φ ξ)`. -/
noncomputable def pullbackVectorField
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (i : Fin D)
    (ξ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ α : Fin D, c α (Φ ξ) * partialDeriv α (fun x ↦ Ψ x i) (Φ ξ)

theorem pullbackVectorField_def
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (i : Fin D)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    pullbackVectorField Φ Ψ c i ξ =
      ∑ α : Fin D, c α (Φ ξ) * partialDeriv α (fun x ↦ Ψ x i) (Φ ξ) := (rfl)

@[simp]
theorem pullbackVectorField_id (c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (i : Fin D)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    pullbackVectorField id id c i ξ = c i ξ := by
  rw [pullbackVectorField_def]
  have hterm : ∀ α : Fin D,
      c α (id ξ) * partialDeriv α (fun x ↦ id x i) (id ξ) = if i = α then c α ξ else 0 := by
    intro α
    simp only [id_eq]
    rw [partialDeriv_coord α i ξ]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- Multiplying a vector field by a scalar field commutes with `pullbackVectorField`. -/
theorem pullbackVectorField_mul
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (i : Fin D) (ξ : EuclideanSpace ℝ (Fin D)) :
    pullbackVectorField Φ Ψ (fun α x ↦ c α x * φ x) i ξ =
      pullbackVectorField Φ Ψ c i ξ * (φ ∘ Φ) ξ := by
  simp only [pullbackVectorField_def, Function.comp_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- Contravariant pullback of a matrix-valued tensor field `a` along `(Φ, Ψ)`:
`ã(ξ) = J_Ψ(Φ ξ) * a(Φ ξ) * J_Ψ(Φ ξ)ᵀ`. -/
noncomputable def pullbackTensor
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  jacobianMatrix Ψ (Φ ξ) * a (Φ ξ) * (jacobianMatrix Ψ (Φ ξ))ᵀ

theorem pullbackTensor_def
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    pullbackTensor Φ Ψ a ξ = jacobianMatrix Ψ (Φ ξ) * a (Φ ξ) * (jacobianMatrix Ψ (Φ ξ))ᵀ :=
  (rfl)

/-- Entrywise expansion of `pullbackTensor Φ Ψ a ξ`. -/
theorem pullbackTensor_apply
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) (k β : Fin D) :
    pullbackTensor Φ Ψ a ξ k β =
      ∑ α : Fin D, ∑ j : Fin D,
        a (Φ ξ) α j * partialDeriv α (fun x ↦ Ψ x k) (Φ ξ) *
          partialDeriv j (fun x ↦ Ψ x β) (Φ ξ) := by
  rw [pullbackTensor_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem pullbackTensor_id (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    pullbackTensor id id a ξ = a ξ := by
  simp [pullbackTensor_def]

/-- Jacobian-determinant-scaled contravariant pullback tensor
`J_Φ(ξ) • pullbackTensor Φ Ψ a ξ`. -/
noncomputable def scaledPullbackTensor
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  jacobianDet Φ ξ • pullbackTensor Φ Ψ a ξ

theorem scaledPullbackTensor_def
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    scaledPullbackTensor Φ Ψ a ξ = jacobianDet Φ ξ • pullbackTensor Φ Ψ a ξ := (rfl)

@[simp]
theorem scaledPullbackTensor_apply
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) (k β : Fin D) :
    scaledPullbackTensor Φ Ψ a ξ k β = jacobianDet Φ ξ * pullbackTensor Φ Ψ a ξ k β := (rfl)

@[simp]
theorem scaledPullbackTensor_id (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    scaledPullbackTensor id id a ξ = a ξ := by
  simp [scaledPullbackTensor_def]

end Operators

/-! ### Higher regularity and logarithmic Jacobian derivative -/

section HigherRegularity

variable {D : ℕ}

/-- A first-order partial derivative of a `C^{m+1}` scalar field at `x` is `C^m` at `x`. -/
theorem contDiffAt_partialDeriv {m : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (i : Fin D) :
    ContDiffAt ℝ m (partialDeriv i f) x := by
  have hfd : ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right (m := (m : WithTop ℕ∞)) le_rfl
  have hfun : partialDeriv i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ partialDeriv_eq_fderiv i f y
  rw [hfun]
  exact hfd.clm_apply contDiffAt_const

/-- The Jacobian determinant of a `C^{m+1}` map at `ξ` is `C^m` at `ξ`. -/
theorem contDiffAt_jacobianDet {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ ξ) :
    ContDiffAt ℝ m (jacobianDet Φ) ξ := by
  have hfun : jacobianDet Φ =
      fun y ↦ ∑ σ : Equiv.Perm (Fin D),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin D, partialDeriv i (fun z ↦ Φ z (σ i)) y := by
    funext y
    rw [jacobianDet_eq_det, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul, jacobianMatrix_apply]
  rw [hfun]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
    contDiffAt_partialDeriv (coordProj_contDiffAt hΦ (σ i)) i)

/-- Each entry of `pullbackTensor Φ Ψ a` is differentiable at `ξ` when `a` is entrywise
differentiable at `Φ ξ`, `Φ` is differentiable at `ξ`, and `Ψ` is `C²` at `Φ ξ`. -/
theorem differentiableAt_pullbackTensor_entry
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ α j : Fin D, DifferentiableAt ℝ (fun x ↦ a x α j) (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ)) (k β : Fin D) :
    DifferentiableAt ℝ (fun y ↦ pullbackTensor Φ Ψ a y k β) ξ := by
  have hfun : (fun y ↦ pullbackTensor Φ Ψ a y k β) =
      fun y ↦ ∑ α : Fin D, ∑ j : Fin D,
        a (Φ y) α j * partialDeriv α (fun x ↦ Ψ x k) (Φ y) *
          partialDeriv j (fun x ↦ Ψ x β) (Φ y) :=
    funext fun y ↦ pullbackTensor_apply Φ Ψ a y k β
  rw [hfun]
  refine DifferentiableAt.fun_sum fun α _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hΨk := (differentiableAt_partialDeriv (coordProj_contDiffAt hΨ k) α).comp ξ hΦ
  have hΨβ := (differentiableAt_partialDeriv (coordProj_contDiffAt hΨ β) j).comp ξ hΦ
  exact (((ha α j).comp ξ hΦ).fun_mul hΨk).fun_mul hΨβ

/-- Logarithmic derivative of the Jacobian determinant in inverse-Jacobian form:
`J(ξ)⁻¹ ∂_β J(ξ) = ∑_γ ∑_ρ ∂_ρ Ψ^γ(Φ ξ) ∂_β ∂_γ Φ^ρ(ξ)`. -/
theorem inv_jacobianDet_mul_partialDeriv_jacobianDet
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (β : Fin D) :
    (jacobianDet Φ ξ)⁻¹ * partialDeriv β (jacobianDet Φ) ξ =
      ∑ γ : Fin D, ∑ ρ : Fin D,
        partialDeriv ρ (fun x ↦ Ψ x γ) (Φ ξ) *
          partialDeriv β (partialDeriv γ (fun z ↦ Φ z ρ)) ξ := by
  have hJ := jacobianDet_ne_zero_of_local_inv hΨ (hΦ.differentiableAt (by norm_num)) hΨΦ
  rw [partialDeriv_jacobianDet hΦ hΨ hΨΦ β, inv_mul_cancel_left₀ hJ]

end HigherRegularity

/-! ### Four fundamental curvilinear operator pullback laws -/

section PullbackLaws

variable {D : ℕ}

/-- Inverse chain rule: expresses a physical partial derivative `∂_j φ(Φ ξ)` as a linear
combination of computational partial derivatives `∂_α (φ ∘ Φ)(ξ)` weighted by `∂_j Ψ^α(Φ ξ)`. -/
theorem partialDeriv_eq_sum_comp
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (hφ : DifferentiableAt ℝ φ (Φ ξ)) (hΦ : DifferentiableAt ℝ Φ ξ)
    (hΨ : DifferentiableAt ℝ Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (j : Fin D) :
    partialDeriv j φ (Φ ξ) =
      ∑ α : Fin D, partialDeriv j (fun x ↦ Ψ x α) (Φ ξ) * partialDeriv α (φ ∘ Φ) ξ := by
  symm
  calc ∑ α : Fin D, partialDeriv j (fun x ↦ Ψ x α) (Φ ξ) * partialDeriv α (φ ∘ Φ) ξ
      = ∑ α : Fin D, partialDeriv j (fun x ↦ Ψ x α) (Φ ξ) *
          ∑ k : Fin D, partialDeriv k φ (Φ ξ) * partialDeriv α (fun y ↦ Φ y k) ξ :=
        Finset.sum_congr rfl fun α _ ↦ by
          rw [show (φ ∘ Φ) = fun y ↦ φ (Φ y) from rfl, partialDeriv_comp hφ hΦ α]
    _ = ∑ k : Fin D, partialDeriv k φ (Φ ξ) *
          ∑ α : Fin D, partialDeriv α (fun y ↦ Φ y k) ξ *
            partialDeriv j (fun x ↦ Ψ x α) (Φ ξ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ k : Fin D, partialDeriv k φ (Φ ξ) * (if k = j then 1 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [sum_partialDeriv_fwd_mul_inv hΨ hΦ hΨΦ k j]
    _ = partialDeriv j φ (Φ ξ) := by simp

/-- **First-order non-conservative pullback law**:
`∑_j c_j(Φ ξ) ∂_j φ(Φ ξ) = ∑_α c̃_α(ξ) ∂_α (φ ∘ Φ)(ξ)`. -/
theorem firstOrder_pullback
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin D)} (hφ : DifferentiableAt ℝ φ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    ∑ j : Fin D, c j (Φ ξ) * partialDeriv j φ (Φ ξ) =
      ∑ α : Fin D, pullbackVectorField Φ Ψ c α ξ * partialDeriv α (φ ∘ Φ) ξ := by
  calc ∑ j : Fin D, c j (Φ ξ) * partialDeriv j φ (Φ ξ)
      = ∑ j : Fin D, c j (Φ ξ) *
          ∑ α : Fin D, partialDeriv j (fun x ↦ Ψ x α) (Φ ξ) * partialDeriv α (φ ∘ Φ) ξ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [partialDeriv_eq_sum_comp hφ hΦ hΨ hΨΦ j]
    _ = ∑ α : Fin D, pullbackVectorField Φ Ψ c α ξ * partialDeriv α (φ ∘ Φ) ξ := by
        simp_rw [Finset.mul_sum, pullbackVectorField_def, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second-order inverse chain rule for mixed partial derivatives `∂_k ∂_j φ(Φ ξ)` under a local
`C²` diffeomorphism `(Φ, Ψ)`. -/
theorem partialDeriv_second_eq_sum_comp
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (hφ : ContDiffAt ℝ 2 φ (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (k j : Fin D) :
    partialDeriv k (partialDeriv j φ) (Φ ξ) =
      ∑ β : Fin D, ∑ γ : Fin D,
        partialDeriv k (fun x ↦ Ψ x β) (Φ ξ) * partialDeriv j (fun x ↦ Ψ x γ) (Φ ξ) *
          partialDeriv β (partialDeriv γ (φ ∘ Φ)) ξ +
      ∑ γ : Fin D,
        partialDeriv k (partialDeriv j (fun x ↦ Ψ x γ)) (Φ ξ) * partialDeriv γ (φ ∘ Φ) ξ := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ ξ) := hΨ.differentiableAt (by norm_num)
  obtain ⟨hΦ_ev, hΨ_ev⟩ :=
    eventually_differentiableAt_comp_of_contDiffAt hΦ (hΨ.of_le (by norm_num))
  have hφ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ φ (Φ y) :=
    hΦ_diff.continuousAt.eventually
      ((hφ.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hcongr : (fun y ↦ partialDeriv j φ (Φ y)) =ᶠ[nhds ξ]
      fun y ↦ ∑ γ : Fin D,
        partialDeriv j (fun x ↦ Ψ x γ) (Φ y) * partialDeriv γ (φ ∘ Φ) y := by
    filter_upwards [hφ_ev, hΦ_ev, hΨ_ev, hΨΦ.eventually_nhds] with y hyφ hyΦ hyΨ hyΨΦ
    exact partialDeriv_eq_sum_comp hyφ hyΦ hyΨ hyΨΦ j
  have hΨ_comp_diff : ∀ γ : Fin D,
      DifferentiableAt ℝ (fun y ↦ partialDeriv j (fun x ↦ Ψ x γ) (Φ y)) ξ := fun γ ↦
    (differentiableAt_partialDeriv (coordProj_contDiffAt hΨ γ) j).comp ξ hΦ_diff
  have hcomp_diff : ∀ γ : Fin D, DifferentiableAt ℝ (partialDeriv γ (φ ∘ Φ)) ξ := fun γ ↦
    differentiableAt_partialDeriv (hφ.comp ξ hΦ) γ
  rw [partialDeriv_eq_sum_comp (differentiableAt_partialDeriv hφ j) hΦ_diff hΨ_diff hΨΦ k]
  have hstep : ∀ β : Fin D,
      partialDeriv β (partialDeriv j φ ∘ Φ) ξ =
        ∑ γ : Fin D,
          (partialDeriv β (fun y ↦ partialDeriv j (fun x ↦ Ψ x γ) (Φ y)) ξ *
              partialDeriv γ (φ ∘ Φ) ξ +
            partialDeriv j (fun x ↦ Ψ x γ) (Φ ξ) *
              partialDeriv β (partialDeriv γ (φ ∘ Φ)) ξ) := fun β ↦ by
    rw [show (partialDeriv j φ ∘ Φ) = fun y ↦ partialDeriv j φ (Φ y) from rfl,
      partialDeriv_congr_eventuallyEq hcongr β,
      partialDeriv_finset_sum Finset.univ
        (fun γ _ ↦ (hΨ_comp_diff γ).fun_mul (hcomp_diff γ)) β]
    exact Finset.sum_congr rfl fun γ _ ↦ partialDeriv_mul (hΨ_comp_diff γ) (hcomp_diff γ) β
  simp_rw [hstep, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hinner := partialDeriv_eq_sum_comp
      (differentiableAt_partialDeriv (coordProj_contDiffAt hΨ γ) j) hΦ_diff hΨ_diff hΨΦ k
    rw [hinner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Function.comp_def]
    ring

/-- **Second-order non-conservative pullback law**: splits `nonConservativeSecondOrderOp a φ (Φ ξ)`
into `nonConservativeSecondOrderOp (pullbackTensor Φ Ψ a) (φ ∘ Φ) ξ` plus a first-order drift
term involving second partial derivatives of `Ψ`. -/
theorem secondOrder_nonConservative_pullback
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (hφ : ContDiffAt ℝ 2 φ (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    nonConservativeSecondOrderOp a φ (Φ ξ) =
      nonConservativeSecondOrderOp (pullbackTensor Φ Ψ a) (φ ∘ Φ) ξ +
        ∑ γ : Fin D,
          (∑ k : Fin D, ∑ j : Fin D,
            a (Φ ξ) k j * partialDeriv k (partialDeriv j (fun x ↦ Ψ x γ)) (Φ ξ)) *
            partialDeriv γ (φ ∘ Φ) ξ := by
  simp only [nonConservativeSecondOrderOp_def]
  simp_rw [partialDeriv_second_eq_sum_comp hφ hΦ hΨ hΨΦ, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [sum_sum_swap2]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [pullbackTensor_apply]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp_rw [Finset.mul_sum]
    rw [sum_sum_swap1]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Forward-derivative second-order non-conservative pullback law**: rewrites the inverse second
derivatives in `secondOrder_nonConservative_pullback` purely in terms of first derivatives of `Ψ`
and second derivatives of `Φ` via `partialDeriv_second_inv`. -/
theorem secondOrder_nonConservative_pullback_fwd
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (hφ : ContDiffAt ℝ 2 φ (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    nonConservativeSecondOrderOp a φ (Φ ξ) =
      nonConservativeSecondOrderOp (pullbackTensor Φ Ψ a) (φ ∘ Φ) ξ -
        ∑ γ : Fin D,
          (∑ q : Fin D, ∑ p : Fin D, ∑ ρ : Fin D,
            pullbackTensor Φ Ψ a ξ q p * partialDeriv ρ (fun z ↦ Ψ z γ) (Φ ξ) *
              partialDeriv q (partialDeriv p (fun y ↦ Φ y ρ)) ξ) *
            partialDeriv γ (φ ∘ Φ) ξ := by
  rw [secondOrder_nonConservative_pullback hφ hΦ hΨ hΨΦ, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← neg_mul]
  congr 1
  simp_rw [partialDeriv_second_inv hΦ hΨ hΨΦ γ, mul_neg, Finset.sum_neg_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [sum_sum_swap2 (fun k j p q ↦ ∑ ρ : Fin D,
    a (Φ ξ) k j * (partialDeriv ρ (fun z ↦ Ψ z γ) (Φ ξ) *
      partialDeriv q (partialDeriv p (fun y ↦ Φ y ρ)) ξ *
      partialDeriv j (fun z ↦ Ψ z p) (Φ ξ) *
      partialDeriv k (fun z ↦ Ψ z q) (Φ ξ))), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_sum_swap1]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [pullbackTensor_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper: near `ξ`, `J_Φ(y) * ∂_α Ψ^j(Φ y)` agrees with the `(j, α)`-entry of the adjugate of
`jacobianMatrix Φ y`, and is therefore differentiable at `ξ` whenever `Φ` is `C²` and `Ψ` is `C¹`.
-/
private theorem differentiableAt_jacobianDet_mul_inv_partialDeriv
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (j α : Fin D) :
    DifferentiableAt ℝ
      (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) ξ := by
  obtain ⟨hΦ_ev, hΨ_ev⟩ := eventually_differentiableAt_comp_of_contDiffAt hΦ hΨ
  have hcongr :
      (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) =ᶠ[nhds ξ]
        fun y ↦ (jacobianMatrix Φ y).adjugate j α := by
    filter_upwards [hΨ_ev, hΦ_ev, hΨΦ.eventually_nhds] with y hyΨ hyΦ hyΨΦ
    have hadj := congrFun (congrFun (adjugate_jacobianMatrix_eq hyΨ hyΦ hyΨΦ) j) α
    simpa [Matrix.smul_apply, smul_eq_mul, jacobianMatrix_apply] using hadj.symm
  exact (Matrix.differentiableAt_adjugate_apply (jacobianMatrix Φ) ξ
    (differentiableAt_jacobianMatrix_entry hΦ) j α).congr_of_eventuallyEq hcongr

/-- **Divergence pullback law**: for a local diffeomorphism `(Φ, Ψ)` with `Φ` `C²` at `ξ` and `Ψ`
`C¹` at `Φ ξ`, `J_Φ(ξ) · div f(Φ ξ) = ∑_j ∂_j (J_Φ · f̃_j)(ξ)`. -/
theorem divergence_pullback
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {f : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (hf : ∀ α : Fin D, DifferentiableAt ℝ (f α) (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianDet Φ ξ * divergence f (Φ ξ) =
      ∑ j : Fin D, partialDeriv j
        (fun y ↦ jacobianDet Φ y * pullbackVectorField Φ Ψ f j y) ξ := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ ξ) := hΨ.differentiableAt (by norm_num)
  have hterm : ∀ j : Fin D,
      (fun y ↦ jacobianDet Φ y * pullbackVectorField Φ Ψ f j y) =
        fun y ↦ ∑ α : Fin D,
          f α (Φ y) * (jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) := fun j ↦ by
    funext y
    rw [pullbackVectorField_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hf_comp : ∀ α : Fin D, DifferentiableAt ℝ (fun y ↦ f α (Φ y)) ξ := fun α ↦
    (hf α).comp ξ hΦ_diff
  have hadj_diff : ∀ j α : Fin D,
      DifferentiableAt ℝ
        (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) ξ := fun j α ↦
    differentiableAt_jacobianDet_mul_inv_partialDeriv hΦ hΨ hΨΦ j α
  symm
  calc ∑ j : Fin D, partialDeriv j
          (fun y ↦ jacobianDet Φ y * pullbackVectorField Φ Ψ f j y) ξ
      = ∑ j : Fin D, ∑ α : Fin D,
          (partialDeriv j (fun y ↦ f α (Φ y)) ξ *
              (jacobianDet Φ ξ * partialDeriv α (fun x ↦ Ψ x j) (Φ ξ)) +
            f α (Φ ξ) *
              partialDeriv j
                (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) ξ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hterm j, partialDeriv_finset_sum Finset.univ
          (fun α _ ↦ (hf_comp α).fun_mul (hadj_diff j α)) j]
        exact Finset.sum_congr rfl fun α _ ↦ partialDeriv_mul (hf_comp α) (hadj_diff j α) j
    _ = (∑ α : Fin D, jacobianDet Φ ξ *
            ∑ j : Fin D, partialDeriv α (fun x ↦ Ψ x j) (Φ ξ) *
              partialDeriv j (f α ∘ Φ) ξ) +
          ∑ α : Fin D, f α (Φ ξ) *
            ∑ j : Fin D, partialDeriv j
              (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) ξ := by
        simp_rw [Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change partialDeriv j (f α ∘ Φ) ξ * _ = _
          ring
        · exact Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum ..).symm
    _ = jacobianDet Φ ξ * divergence f (Φ ξ) := by
        have hpiola : ∑ α : Fin D, f α (Φ ξ) *
            ∑ j : Fin D, partialDeriv j
              (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x j) (Φ y)) ξ = 0 :=
          Finset.sum_eq_zero fun α _ ↦ by rw [piola_identity hΦ hΨ hΨΦ α, mul_zero]
        rw [hpiola, add_zero, divergence_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by
          rw [← partialDeriv_eq_sum_comp (hf α) hΦ_diff hΨ_diff hΨΦ α]

/-- **Divergence pullback law (inverse-Jacobian form)**:
`div f(Φ ξ) = J_Φ(ξ)⁻¹ ∑_j ∂_j (J_Φ · f̃_j)(ξ)`. -/
theorem divergence_pullback_mul
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {f : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (hf : ∀ α : Fin D, DifferentiableAt ℝ (f α) (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    divergence f (Φ ξ) =
      (jacobianDet Φ ξ)⁻¹ *
        ∑ j : Fin D, partialDeriv j
          (fun y ↦ jacobianDet Φ y * pullbackVectorField Φ Ψ f j y) ξ := by
  have hJ := jacobianDet_ne_zero_of_local_inv (hΨ.differentiableAt (by norm_num))
    (hΦ.differentiableAt (by norm_num)) hΨΦ
  rw [← divergence_pullback hf hΦ hΨ hΨΦ, inv_mul_cancel_left₀ hJ]

/-- **First-order conservative advection pullback law**:
`J_Φ(ξ) ∑_α ∂_α (c_α φ)(Φ ξ) = ∑_k ∂_k (J_Φ · c̃_k · (φ ∘ Φ))(ξ)`. -/
theorem conservativeAdvection_pullback
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin D)}
    (hc : ∀ α : Fin D, DifferentiableAt ℝ (c α) (Φ ξ)) (hφ : DifferentiableAt ℝ φ (Φ ξ))
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianDet Φ ξ * ∑ α : Fin D, partialDeriv α (fun x ↦ c α x * φ x) (Φ ξ) =
      ∑ k : Fin D, partialDeriv k
        (fun y ↦ jacobianDet Φ y * pullbackVectorField Φ Ψ c k y * (φ ∘ Φ) y) ξ := by
  have hdiv := divergence_pullback (fun α ↦ (hc α).fun_mul hφ) hΦ hΨ hΨΦ
  rw [divergence_def] at hdiv
  refine hdiv.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 1
  funext y
  rw [pullbackVectorField_mul, mul_assoc]

/-- **First-order conservative advection pullback law (inverse-Jacobian form)**:
`∑_α ∂_α (c_α φ)(Φ ξ) = J_Φ(ξ)⁻¹ ∑_k ∂_k (J_Φ · c̃_k · (φ ∘ Φ))(ξ)`. -/
theorem conservativeAdvection_pullback_mul
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {c : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin D)}
    (hc : ∀ α : Fin D, DifferentiableAt ℝ (c α) (Φ ξ)) (hφ : DifferentiableAt ℝ φ (Φ ξ))
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    ∑ α : Fin D, partialDeriv α (fun x ↦ c α x * φ x) (Φ ξ) =
      (jacobianDet Φ ξ)⁻¹ *
        ∑ k : Fin D, partialDeriv k
          (fun y ↦ jacobianDet Φ y * pullbackVectorField Φ Ψ c k y * (φ ∘ Φ) y) ξ := by
  have hJ := jacobianDet_ne_zero_of_local_inv (hΨ.differentiableAt (by norm_num))
    (hΦ.differentiableAt (by norm_num)) hΨΦ
  rw [← conservativeAdvection_pullback hc hφ hΦ hΨ hΨΦ, inv_mul_cancel_left₀ hJ]

/-- **Second-order divergence-form elliptic pullback law**:
`J_Φ(ξ) · divFormEllipticOp a u (Φ ξ) = divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (u ∘ Φ) ξ`.
-/
theorem divFormEllipticOp_pullback
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {u : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ α j : Fin D, DifferentiableAt ℝ (fun x ↦ a x α j) (Φ ξ))
    (hu : ContDiffAt ℝ 2 u (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianDet Φ ξ * divFormEllipticOp a u (Φ ξ) =
      divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (u ∘ Φ) ξ := by
  let v : Fin D → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun α x ↦ ∑ j : Fin D, a x α j * partialDeriv j u x
  have hv : ∀ α : Fin D, DifferentiableAt ℝ (v α) (Φ ξ) := fun α ↦
    DifferentiableAt.fun_sum fun j _ ↦ (ha α j).fun_mul (differentiableAt_partialDeriv hu j)
  obtain ⟨hΦ_ev, hΨ_ev⟩ := eventually_differentiableAt_comp_of_contDiffAt hΦ hΨ
  have hu_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ u (Φ y) :=
    (hΦ.differentiableAt (by norm_num)).continuousAt.eventually
      ((hu.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  rw [divFormEllipticOp_eq_divergence, divergence_pullback hv hΦ hΨ hΨΦ, divFormEllipticOp_def]
  refine Finset.sum_congr rfl fun k _ ↦ partialDeriv_congr_eventuallyEq ?_ k
  filter_upwards [hu_ev, hΦ_ev, hΨ_ev, hΨΦ.eventually_nhds] with y hyu hyΦ hyΨ hyΨΦ
  rw [pullbackVectorField_def]
  have hexp :
      jacobianDet Φ y *
          ∑ α : Fin D, (∑ j : Fin D, a (Φ y) α j * partialDeriv j u (Φ y)) *
            partialDeriv α (fun x ↦ Ψ x k) (Φ y) =
        ∑ α : Fin D, ∑ j : Fin D, ∑ β : Fin D,
          jacobianDet Φ y *
            (a (Φ y) α j * partialDeriv α (fun x ↦ Ψ x k) (Φ y) *
              partialDeriv j (fun x ↦ Ψ x β) (Φ y)) *
            partialDeriv β (u ∘ Φ) y := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_eq_sum_comp hyu hyΦ hyΨ hyΨΦ j]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hexp, sum_sum_swap1]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [scaledPullbackTensor_apply, pullbackTensor_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]

/-- **Second-order divergence-form elliptic pullback law (inverse-Jacobian form)**:
`divFormEllipticOp a u (Φ ξ) = J_Φ(ξ)⁻¹ · divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (u ∘ Φ) ξ`.
-/
theorem divFormEllipticOp_pullback_mul
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {u : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ α j : Fin D, DifferentiableAt ℝ (fun x ↦ a x α j) (Φ ξ))
    (hu : ContDiffAt ℝ 2 u (Φ ξ)) (hΦ : ContDiffAt ℝ 2 Φ ξ)
    (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    divFormEllipticOp a u (Φ ξ) =
      (jacobianDet Φ ξ)⁻¹ * divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (u ∘ Φ) ξ := by
  have hJ := jacobianDet_ne_zero_of_local_inv (hΨ.differentiableAt (by norm_num))
    (hΦ.differentiableAt (by norm_num)) hΨΦ
  rw [← divFormEllipticOp_pullback ha hu hΦ hΨ hΨΦ, inv_mul_cancel_left₀ hJ]

/-- **Jacobian-rescaled divergence-form splitting identity**: for a `C²` scalar field `ψ` and a
`C³` coordinate map `Φ` with nonvanishing Jacobian determinant at `ξ`,
`divFormEllipticOp (J · ã) (ψ / J) = divFormEllipticOp ã ψ - ∑_k ∂_k ((∑_β ã_{kβ} J⁻¹ ∂_β J) ψ)`.
-/
theorem divFormEllipticOp_div_jacobianDet
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ α j : Fin D, DifferentiableAt ℝ (fun x ↦ a x α j) (Φ ξ))
    (hψ : ContDiffAt ℝ 2 ψ ξ) (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hJ : jacobianDet Φ ξ ≠ 0) :
    divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (fun y ↦ ψ y / jacobianDet Φ y) ξ =
      divFormEllipticOp (pullbackTensor Φ Ψ a) ψ ξ -
        ∑ k : Fin D, partialDeriv k
          (fun y ↦ (∑ β : Fin D, pullbackTensor Φ Ψ a y k β *
            ((jacobianDet Φ y)⁻¹ * partialDeriv β (jacobianDet Φ) y)) * ψ y) ξ := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hψ_diff : DifferentiableAt ℝ ψ ξ := hψ.differentiableAt (by norm_num)
  have hJ_c2 : ContDiffAt ℝ 2 (jacobianDet Φ) ξ := contDiffAt_jacobianDet (m := 2) hΦ
  have hJ_diff : DifferentiableAt ℝ (jacobianDet Φ) ξ := hJ_c2.differentiableAt (by norm_num)
  have hψ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ ψ y :=
    (hψ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hJ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ (jacobianDet Φ) y :=
    (hJ_c2.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hJ_ne_ev : ∀ᶠ y in nhds ξ, jacobianDet Φ y ≠ 0 :=
    hJ_diff.continuousAt.eventually_ne hJ
  have htensor_diff : ∀ k β : Fin D,
      DifferentiableAt ℝ (fun y ↦ pullbackTensor Φ Ψ a y k β) ξ := fun k β ↦
    differentiableAt_pullbackTensor_entry ha hΦ_diff hΨ k β
  have hflux1_diff : ∀ k : Fin D,
      DifferentiableAt ℝ (fun y ↦ ∑ β : Fin D, pullbackTensor Φ Ψ a y k β * partialDeriv β ψ y)
        ξ := fun k ↦
    DifferentiableAt.fun_sum fun β _ ↦
      (htensor_diff k β).fun_mul (differentiableAt_partialDeriv hψ β)
  have hflux2_diff : ∀ k : Fin D,
      DifferentiableAt ℝ
        (fun y ↦ (∑ β : Fin D, pullbackTensor Φ Ψ a y k β *
          ((jacobianDet Φ y)⁻¹ * partialDeriv β (jacobianDet Φ) y)) * ψ y) ξ := fun k ↦
    (DifferentiableAt.fun_sum fun β _ ↦
      (htensor_diff k β).fun_mul
        ((hJ_diff.fun_inv hJ).fun_mul (differentiableAt_partialDeriv hJ_c2 β))).fun_mul hψ_diff
  simp only [divFormEllipticOp_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr :
      (fun y ↦ ∑ β : Fin D, scaledPullbackTensor Φ Ψ a y k β *
        partialDeriv β (fun z ↦ ψ z / jacobianDet Φ z) y) =ᶠ[nhds ξ]
      fun y ↦ (∑ β : Fin D, pullbackTensor Φ Ψ a y k β * partialDeriv β ψ y) -
        (∑ β : Fin D, pullbackTensor Φ Ψ a y k β *
          ((jacobianDet Φ y)⁻¹ * partialDeriv β (jacobianDet Φ) y)) * ψ y := by
    filter_upwards [hψ_ev, hJ_ev, hJ_ne_ev] with y hyψ hyJ hyJne
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [scaledPullbackTensor_apply, partialDeriv_div hyψ hyJ hyJne β]
    field_simp [hyJne]
  rw [partialDeriv_congr_eventuallyEq hcongr k, partialDeriv_sub (hflux1_diff k) (hflux2_diff k) k]

/-- **Expanded Jacobian-rescaled divergence-form splitting identity**: substitutes Jacobi's formula
`inv_jacobianDet_mul_partialDeriv_jacobianDet` into the drift term of
`divFormEllipticOp_div_jacobianDet`. -/
theorem divFormEllipticOp_div_jacobianDet_expanded
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ α j : Fin D, DifferentiableAt ℝ (fun x ↦ a x α j) (Φ ξ))
    (hψ : ContDiffAt ℝ 2 ψ ξ) (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (fun y ↦ ψ y / jacobianDet Φ y) ξ =
      divFormEllipticOp (pullbackTensor Φ Ψ a) ψ ξ -
        ∑ k : Fin D, partialDeriv k
          (fun y ↦ (∑ β : Fin D, pullbackTensor Φ Ψ a y k β *
            (∑ γ : Fin D, ∑ ρ : Fin D,
              partialDeriv ρ (fun x ↦ Ψ x γ) (Φ y) *
                partialDeriv β (partialDeriv γ (fun z ↦ Φ z ρ)) y)) * ψ y) ξ := by
  have hJ := jacobianDet_ne_zero_of_local_inv (hΨ.differentiableAt (by norm_num))
    (hΦ.differentiableAt (by norm_num)) hΨΦ
  rw [divFormEllipticOp_div_jacobianDet ha hψ hΦ hΨ hJ]
  congr 1
  have hΦ_ev2 : ∀ᶠ y in nhds ξ, ContDiffAt ℝ 2 Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.of_le (by norm_num)
  have hΨ_ev1 : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ Ψ (Φ y) :=
    (eventually_differentiableAt_comp_of_contDiffAt (hΦ.of_le (by norm_num))
      (hΨ.of_le (by norm_num))).2
  refine Finset.sum_congr rfl fun k _ ↦ partialDeriv_congr_eventuallyEq ?_ k
  filter_upwards [hΦ_ev2, hΨ_ev1, hΨΦ.eventually_nhds] with y hyΦ hyΨ hyΨΦ
  congr 1
  exact Finset.sum_congr rfl fun β _ ↦ by
    rw [inv_jacobianDet_mul_partialDeriv_jacobianDet hyΦ hyΨ hyΨΦ β]

/-- **Density-weighted divergence-form elliptic pullback**: combines `divFormEllipticOp_pullback`
and `divFormEllipticOp_div_jacobianDet_expanded` for the density `ψ(y) = J_Φ(y) u(Φ y)`. -/
theorem divFormEllipticOp_pullback_density
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {u : EuclideanSpace ℝ (Fin D) → ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : ∀ α j : Fin D, DifferentiableAt ℝ (fun x ↦ a x α j) (Φ ξ))
    (hu : ContDiffAt ℝ 2 u (Φ ξ)) (hΦ : ContDiffAt ℝ 3 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianDet Φ ξ * divFormEllipticOp a u (Φ ξ) =
      divFormEllipticOp (pullbackTensor Φ Ψ a) (fun y ↦ jacobianDet Φ y * u (Φ y)) ξ -
        ∑ k : Fin D, partialDeriv k
          (fun y ↦ (∑ β : Fin D, pullbackTensor Φ Ψ a y k β *
            (∑ γ : Fin D, ∑ ρ : Fin D,
              partialDeriv ρ (fun x ↦ Ψ x γ) (Φ y) *
                partialDeriv β (partialDeriv γ (fun z ↦ Φ z ρ)) y)) *
            (jacobianDet Φ y * u (Φ y))) ξ := by
  have hΦ2 : ContDiffAt ℝ 2 Φ ξ := hΦ.of_le (by norm_num)
  have hJ_c2 : ContDiffAt ℝ 2 (jacobianDet Φ) ξ := contDiffAt_jacobianDet (m := 2) hΦ
  have hψ : ContDiffAt ℝ 2 (fun y ↦ jacobianDet Φ y * u (Φ y)) ξ :=
    hJ_c2.mul (hu.comp ξ hΦ2)
  have hJ := jacobianDet_ne_zero_of_local_inv (hΨ.differentiableAt (by norm_num))
    (hΦ.differentiableAt (by norm_num)) hΨΦ
  have hJ_ne_ev : ∀ᶠ y in nhds ξ, jacobianDet Φ y ≠ 0 :=
    (hJ_c2.differentiableAt (by norm_num)).continuousAt.eventually_ne hJ
  have hdiv_eq :
      divFormEllipticOp (scaledPullbackTensor Φ Ψ a) (u ∘ Φ) ξ =
        divFormEllipticOp (scaledPullbackTensor Φ Ψ a)
          (fun y ↦ jacobianDet Φ y * u (Φ y) / jacobianDet Φ y) ξ := by
    simp only [divFormEllipticOp_def]
    refine Finset.sum_congr rfl fun k _ ↦ partialDeriv_congr_eventuallyEq ?_ k
    filter_upwards [hJ_ne_ev.eventually_nhds] with y hyJ
    refine Finset.sum_congr rfl fun β _ ↦ congrArg _ (partialDeriv_congr_eventuallyEq ?_ β)
    filter_upwards [hyJ] with z hz
    exact (mul_div_cancel_left₀ (u (Φ z)) hz).symm
  rw [divFormEllipticOp_pullback ha hu hΦ2 (hΨ.of_le (by norm_num)) hΨΦ, hdiv_eq,
    divFormEllipticOp_div_jacobianDet_expanded ha hψ hΦ hΨ hΨΦ]

end PullbackLaws

/-! ### Symmetry, positive definiteness, and induced anisotropy -/

section TensorStructure

variable {D : ℕ}

/-- Contravariant pullback preserves symmetry of a diffusion tensor. -/
theorem pullbackTensor_isSymm
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) (ha : (a (Φ ξ)).IsSymm) :
    (pullbackTensor Φ Ψ a ξ).IsSymm := by
  rw [pullbackTensor_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ha.eq, Matrix.mul_assoc]

/-- Jacobian-weighted contravariant pullback preserves symmetry of a diffusion tensor. -/
theorem scaledPullbackTensor_isSymm
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) (ha : (a (Φ ξ)).IsSymm) :
    (scaledPullbackTensor Φ Ψ a ξ).IsSymm := by
  rw [scaledPullbackTensor_def, Matrix.IsSymm, Matrix.transpose_smul,
    (pullbackTensor_isSymm Φ Ψ a ξ ha).eq]

/-- Contravariant pullback preserves positive definiteness whenever `jacobianDet Ψ (Φ ξ) ≠ 0`. -/
theorem pullbackTensor_posDef_of_det_ne_zero
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : (a (Φ ξ)).PosDef) (hdet : jacobianDet Ψ (Φ ξ) ≠ 0) :
    (pullbackTensor Φ Ψ a ξ).PosDef := by
  rw [jacobianDet_eq_det] at hdet
  have hmul : jacobianMatrix Ψ (Φ ξ) * (jacobianMatrix Ψ (Φ ξ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective (jacobianMatrix Ψ (Φ ξ)).vecMul := by
    intro v w hvw
    have h := congrArg (fun u ↦ u ᵥ* (jacobianMatrix Ψ (Φ ξ))⁻¹) hvw
    simpa [Matrix.vecMul_vecMul, hmul] using h
  rw [pullbackTensor_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ha.mul_mul_conjTranspose_same hinj

/-- Contravariant pullback preserves positive definiteness under a differentiable local
diffeomorphism `(Φ, Ψ)`. -/
theorem pullbackTensor_posDef
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : (a (Φ ξ)).PosDef) (hΦ : DifferentiableAt ℝ Φ ξ)
    (hΨ : DifferentiableAt ℝ Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    (pullbackTensor Φ Ψ a ξ).PosDef := by
  have hdet : jacobianDet Ψ (Φ ξ) ≠ 0 := by
    rw [jacobianDet_inv_eq hΨ hΦ hΨΦ]
    exact inv_ne_zero (jacobianDet_ne_zero_of_local_inv hΨ hΦ hΨΦ)
  exact pullbackTensor_posDef_of_det_ne_zero ha hdet

/-- Jacobian-weighted contravariant pullback preserves positive definiteness under an
orientation-preserving (`jacobianDet Φ ξ > 0`) local diffeomorphism. -/
theorem scaledPullbackTensor_posDef
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {a : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ} {ξ : EuclideanSpace ℝ (Fin D)}
    (ha : (a (Φ ξ)).PosDef) (hΦ : DifferentiableAt ℝ Φ ξ)
    (hΨ : DifferentiableAt ℝ Ψ (Φ ξ)) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y)
    (hJ : 0 < jacobianDet Φ ξ) :
    (scaledPullbackTensor Φ Ψ a ξ).PosDef :=
  (pullbackTensor_posDef ha hΦ hΨ hΨΦ).smul hJ

/-- Pulling back an isotropic scalar diffusion tensor `s(x) • I` yields
`s(Φ ξ) • (J_Ψ(Φ ξ) * J_Ψ(Φ ξ)ᵀ)`. -/
theorem pullbackTensor_scalar_mul_one
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin D) → ℝ) (ξ : EuclideanSpace ℝ (Fin D)) :
    pullbackTensor Φ Ψ (fun x ↦ s x • (1 : Matrix (Fin D) (Fin D) ℝ)) ξ =
      s (Φ ξ) • (jacobianMatrix Ψ (Φ ξ) * (jacobianMatrix Ψ (Φ ξ))ᵀ) := by
  rw [pullbackTensor_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Entrywise formula for pulling back an isotropic scalar diffusion tensor `s(x) • I`:
the `(k, β)`-entry equals `s(Φ ξ)` times the inner product of rows `k` and `β` of `J_Ψ(Φ ξ)`. -/
theorem pullbackTensor_scalar_mul_one_apply
    (Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin D) → ℝ) (ξ : EuclideanSpace ℝ (Fin D)) (k β : Fin D) :
    pullbackTensor Φ Ψ (fun x ↦ s x • (1 : Matrix (Fin D) (Fin D) ℝ)) ξ k β =
      s (Φ ξ) *
        ∑ α : Fin D, partialDeriv α (fun x ↦ Ψ x k) (Φ ξ) *
          partialDeriv α (fun x ↦ Ψ x β) (Φ ξ) := by
  rw [pullbackTensor_scalar_mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [Matrix.transpose_apply, jacobianMatrix_apply, jacobianMatrix_apply]

end TensorStructure

/-! ### Concrete non-vacuity and induced anisotropy witnesses -/

section Witnesses

private theorem jacobianMatrix_shearScaleInv_entries (y : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix shearScaleInv y 0 0 = 1 / 2 ∧
    jacobianMatrix shearScaleInv y 0 1 = -3 / 10 ∧
    jacobianMatrix shearScaleInv y 1 0 = 0 ∧
    jacobianMatrix shearScaleInv y 1 1 = 1 / 5 := by
  have hd0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) y :=
    (coordProj (D := 2) 0).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) y :=
    (coordProj (D := 2) 1).differentiableAt
  have hfun0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ shearScaleInv z 0) =
      fun z ↦ (1 / 2 : ℝ) * z 0 - (3 / 10 : ℝ) * z 1 :=
    funext fun z ↦ by rw [shearScaleInv_apply_zero]; ring
  have hfun1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ shearScaleInv z 1) =
      fun z ↦ (1 / 5 : ℝ) * z 1 :=
    funext fun z ↦ by rw [shearScaleInv_apply_one]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jacobianMatrix_apply, hfun0,
      partialDeriv_sub (hd0.const_mul (1 / 2)) (hd1.const_mul (3 / 10)) 0,
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
    norm_num
  · rw [jacobianMatrix_apply, hfun0,
      partialDeriv_sub (hd0.const_mul (1 / 2)) (hd1.const_mul (3 / 10)) 1,
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
    norm_num
  · rw [jacobianMatrix_apply, hfun1, partialDeriv_const_mul, partialDeriv_coord]; norm_num
  · rw [jacobianMatrix_apply, hfun1, partialDeriv_const_mul, partialDeriv_coord]; norm_num

/-- Explicit entries of pulling back the isotropic identity diffusion tensor on `ℝ²` along
`shearScaleMap`: `ã = ((17/50, -3/50), (-3/50, 1/25))`. -/
theorem pullbackTensor_shearScaleMap_one_entries (ξ : EuclideanSpace ℝ (Fin 2)) :
    pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ 0 0 = 17 / 50 ∧
    pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ 0 1 = -3 / 50 ∧
    pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ 1 0 = -3 / 50 ∧
    pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ 1 1 = 1 / 25 := by
  have ⟨h00, h01, h10, h11⟩ := jacobianMatrix_shearScaleInv_entries (shearScaleMap ξ)
  have hentry : ∀ k β : Fin 2,
      pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ k β =
        jacobianMatrix shearScaleInv (shearScaleMap ξ) k 0 *
          jacobianMatrix shearScaleInv (shearScaleMap ξ) β 0 +
        jacobianMatrix shearScaleInv (shearScaleMap ξ) k 1 *
          jacobianMatrix shearScaleInv (shearScaleMap ξ) β 1 := fun k β ↦ by
    have h := pullbackTensor_scalar_mul_one_apply shearScaleMap shearScaleInv (fun _ ↦ 1) ξ k β
    simp only [one_smul, one_mul, Fin.sum_univ_two, ← jacobianMatrix_apply] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hentry, h00, h01, h10, h11] <;> norm_num

/-- Concrete anisotropy witness: pulling back the identity diffusion tensor along the
non-orthogonal `shearScaleMap` induces a nonzero off-diagonal diffusion entry `-3 / 50 ≠ 0`. -/
theorem pullbackTensor_shearScaleMap_one_offDiag_ne_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ 0 1 ≠ 0 := by
  rw [(pullbackTensor_shearScaleMap_one_entries ξ).2.1]
  norm_num

/-- Pulling back the identity diffusion tensor along `shearScaleMap` yields a symmetric matrix. -/
theorem pullbackTensor_shearScaleMap_one_isSymm (ξ : EuclideanSpace ℝ (Fin 2)) :
    (pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ).IsSymm :=
  pullbackTensor_isSymm shearScaleMap shearScaleInv (fun _ ↦ 1) ξ Matrix.isSymm_one

/-- Pulling back the identity diffusion tensor along `shearScaleMap` yields a positive definite
matrix. -/
theorem pullbackTensor_shearScaleMap_one_posDef (ξ : EuclideanSpace ℝ (Fin 2)) :
    (pullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ).PosDef :=
  pullbackTensor_posDef Matrix.PosDef.one
    (contDiff_shearScaleMap.contDiffAt.differentiableAt (by norm_num))
    (contDiff_shearScaleInv.contDiffAt.differentiableAt (by norm_num))
    (Filter.Eventually.of_forall shearScaleInv_comp_map)

/-- The Jacobian-weighted pullback of the identity diffusion tensor along `shearScaleMap` is
positive definite (with Jacobian determinant `10 > 0`). -/
theorem scaledPullbackTensor_shearScaleMap_one_posDef (ξ : EuclideanSpace ℝ (Fin 2)) :
    (scaledPullbackTensor shearScaleMap shearScaleInv (fun _ ↦ 1) ξ).PosDef :=
  scaledPullbackTensor_posDef Matrix.PosDef.one
    (contDiff_shearScaleMap.contDiffAt.differentiableAt (by norm_num))
    (contDiff_shearScaleInv.contDiffAt.differentiableAt (by norm_num))
    (Filter.Eventually.of_forall shearScaleInv_comp_map)
    (by rw [jacobianDet_shearScaleMap]; norm_num)

end Witnesses

end PaperLib.Curvilinear

end
