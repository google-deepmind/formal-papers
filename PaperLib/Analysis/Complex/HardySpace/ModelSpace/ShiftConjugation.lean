/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling

/-!
# Model Spaces on $H^2(\mathbb{T})$: Invariance, Decompositions, and Conjugation

Model spaces $K_\theta = H^2(\mathbb{T}) \ominus \theta H^2(\mathbb{T}) =
(\mathrm{ran}\,T_\theta)^\perp$ on `TauCeti.HardySpace` ($H^2(\mathbb{T})$ on `UnitAddCircle`),

## Main declarations

- `Hardy.modelSpace`, `Hardy.modelSpaceKernel`, `Hardy.modelShift`: model space $K_\theta$,
  reproducing kernel $k_w^\theta$, and compressed shift $S_\theta$.
- `Hardy.exists_isInnerMultiplier_eq_modelSpace_of_adjoint_hardyShift_invariant`:
  every proper closed $S^\dagger$-invariant subspace of $H^2(\mathbb{T})$ is a model space.
- `Hardy.modelSpace_mul_of_mem_hardyMultiplierAlgebra`, `Hardy.modelSpace_mul`:
  orthogonal decomposition
  $K_{\theta_1 \theta_2} = K_{\theta_1} \oplus T_{\theta_1}(K_{\theta_2})$.
- `Hardy.modelSpaceConjugation`: canonical antilinear isometric involution $C_\theta$ on
  $K_\theta$ intertwining $S_\theta$ and $S_\theta^\dagger$.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open TauCeti

namespace Hardy

/-! ### Private circle and Hardy helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma diskFunction_sub_apply (x y : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]

private lemma norm_fourier_one_eq_one (k : ℤ) (t : UnitAddCircle) :
    ‖AddCircle.fourier (T := 1) k t‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', hz]
  norm_num

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [mul_comm]
  exact mul_star_eq_one_of_norm_eq_one hz

private lemma fourier_one_mul_neg_one (t : UnitAddCircle) :
    AddCircle.fourier (T := 1) 1 t * AddCircle.fourier (T := 1) (-1) t = 1 := by
  rw [← AddCircle.fourier_add, add_neg_cancel, AddCircle.fourier_zero]

private lemma star_fourier_one (t : UnitAddCircle) :
    star (AddCircle.fourier (T := 1) 1 t) = AddCircle.fourier (T := 1) (-1) t := by
  rw [RCLike.star_def, AddCircle.fourier_neg]

private lemma fourier_one_sub_ne_zero (w : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    (AddCircle.fourier (T := 1) 1 t : ℂ) - (w : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖(AddCircle.fourier (T := 1) 1 t : ℂ)‖ = 1 := norm_fourier_one_eq_one 1 t
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  rw [sub_eq_zero] at h
  linarith [h ▸ h1]

private lemma inner_toeplitz_toeplitz_of_isInnerMultiplier
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (x y : HardySpace) :
    ⟪toeplitz θ x, toeplitz θ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace)
     norm_map' := norm_toeplitz_apply_eq_of_isInnerMultiplier hθ } :
    HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map x y

private lemma inner_hardyShift_hardyShift (x y : HardySpace) :
    ⟪hardyShift x, hardyShift y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
     norm_map' := norm_hardyShift_apply } :
    HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map x y

/-! ### Model spaces: definition and orthogonal characterization -/

section BasicModelSpace

/-- The *model space* $K_\theta = (\mathrm{ran}\,T_\theta)^\perp \subseteq H^2(\mathbb{T})$
associated to an essentially bounded symbol $\theta \in L^\infty(\mathbb{T})$. -/
def modelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Submodule ℂ HardySpace :=
  (LinearMap.range (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace))ᗮ

/-- Explicit definitional equation for `Hardy.modelSpace`. -/
theorem modelSpace_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSpace θ = (LinearMap.range (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace))ᗮ :=
  (rfl)

/-- Membership in `Hardy.modelSpace θ` means orthogonality to every image `toeplitz θ g`. -/
@[simp, grind =]
theorem mem_modelSpace_iff (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    f ∈ modelSpace θ ↔ ∀ g : HardySpace, ⟪toeplitz θ g, f⟫_ℂ = 0 := by
  rw [modelSpace_def, Submodule.mem_orthogonal]
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- A Hardy function belongs to `Hardy.modelSpace θ` if and only if it lies in the kernel of
`(toeplitz θ)†`. -/
theorem mem_modelSpace_iff_adjoint_toeplitz_eq_zero
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    f ∈ modelSpace θ ↔ ContinuousLinearMap.adjoint (toeplitz θ) f = 0 := by
  rw [mem_modelSpace_iff]
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  exact ⟨fun h ↦ ext_inner_left ℂ fun g ↦ (h g).trans (inner_zero_right g).symm,
    fun h g ↦ by rw [h, inner_zero_right]⟩

/-- A Hardy function belongs to `Hardy.modelSpace θ` if and only if `toeplitz (star θ) f = 0`. -/
theorem mem_modelSpace_iff_toeplitz_star_eq_zero
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    f ∈ modelSpace θ ↔ toeplitz (star θ) f = 0 := by
  rw [mem_modelSpace_iff_adjoint_toeplitz_eq_zero, adjoint_toeplitz]

/-- Every model space `Hardy.modelSpace θ` is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_modelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsClosed (modelSpace θ : Set HardySpace) :=
  Submodule.isClosed_orthogonal _

/-- Every model space `Hardy.modelSpace θ` is a complete Hilbert space. -/
instance instCompleteSpaceModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    CompleteSpace (modelSpace θ) :=
  (isClosed_modelSpace θ).completeSpace_coe

/-- For an inner multiplier $\theta$, the orthogonal projection onto $\mathrm{ran}\,T_\theta$ is
$T_\theta T_\theta^\dagger$. -/
theorem starProjection_range_toeplitz_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : HardySpace) :
    have : CompleteSpace (LinearMap.range (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace)) :=
      (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
    (LinearMap.range (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace)).starProjection f =
      toeplitz θ (ContinuousLinearMap.adjoint (toeplitz θ) f) := by
  have : CompleteSpace (LinearMap.range (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace)) :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ⟨ContinuousLinearMap.adjoint (toeplitz θ) f, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨g, rfl⟩
  rw [ContinuousLinearMap.coe_coe, inner_sub_right,
    inner_toeplitz_toeplitz_of_isInnerMultiplier hθ,
    ContinuousLinearMap.adjoint_inner_right, sub_self]

/-- For an inner multiplier $\theta$, the orthogonal projection onto `Hardy.modelSpace θ` is
$I - T_\theta T_\theta^\dagger$. -/
theorem starProjection_modelSpace_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : HardySpace) :
    (modelSpace θ).starProjection f =
      f - toeplitz θ (ContinuousLinearMap.adjoint (toeplitz θ) f) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [mem_modelSpace_iff]
    intro g
    rw [inner_sub_right, inner_toeplitz_toeplitz_of_isInnerMultiplier hθ,
      ContinuousLinearMap.adjoint_inner_right, sub_self]
  · rw [sub_sub_cancel, modelSpace_def]
    exact Submodule.le_orthogonal_orthogonal _ ⟨_, rfl⟩

end BasicModelSpace

/-! ### Backward shift and co-analytic Toeplitz invariance -/

section BackwardShiftAndInvariance

/-- The backward shift $S^\dagger$ is the Toeplitz operator with symbol $e_{-1}$. -/
theorem adjoint_hardyShift :
    ContinuousLinearMap.adjoint hardyShift = toeplitz (AddCircle.fourierLp (T := 1) ∞ (-1)) := by
  rw [hardyShift_def, ← toeplitz_fourierLp_neg 1]

/-- Applying the backward shift $S^\dagger$ equals applying $T_{e_{-1}}$. -/
theorem adjoint_hardyShift_apply (f : HardySpace) :
    ContinuousLinearMap.adjoint hardyShift f = toeplitz (AddCircle.fourierLp (T :=
        1) ∞ (-1)) f := by
  rw [adjoint_hardyShift]

/-- The $n$-th Hardy coordinate of $S^\dagger f$ is the $(n+1)$-th coordinate of $f$. -/
@[simp]
theorem hardyBasis_repr_adjoint_hardyShift (f : HardySpace) (n : ℕ) :
    hardyBasis.repr (ContinuousLinearMap.adjoint hardyShift f) n = hardyBasis.repr f (n + 1) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    hardyShift_hardyBasis, ← HilbertBasis.repr_apply_apply]

/-- The backward shift annihilates the constant basis vector $e_0$. -/
@[simp]
theorem adjoint_hardyShift_hardyBasis_zero :
    ContinuousLinearMap.adjoint hardyShift (hardyBasis 0) = 0 := by
  apply hardyBasis.repr.injective
  ext n
  rw [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_self, map_zero, FunLike.coe_zero,
    lp.single_apply, Pi.zero_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero n)]

/-- The backward shift lowers each Hardy basis index $n + 1$ to $n$. -/
@[simp]
theorem adjoint_hardyShift_hardyBasis_succ (n : ℕ) :
    ContinuousLinearMap.adjoint hardyShift (hardyBasis (n + 1)) = hardyBasis n := by
  apply hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_self, HilbertBasis.repr_self,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  simp

/-- Every $f \in H^2(\mathbb{T})$ decomposes orthogonally as $f(0) e_0 + S(S^\dagger f)$. -/
theorem eq_smul_add_hardyShift (f : HardySpace) :
    f = f.diskFunction 0 • hardyBasis 0 +
      hardyShift (ContinuousLinearMap.adjoint hardyShift f) := by
  apply hardyBasis.repr.injective
  ext n
  rw [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
  cases n with
  | zero =>
    rw [Pi.single_eq_same, mul_one, HilbertBasis.repr_apply_apply,
      HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_hardyShift_hardyBasis_zero, inner_zero_left, add_zero,
      HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      ← hardyBasis_repr, HilbertBasis.repr_apply_apply]
  | succ k =>
    rw [Pi.single_eq_of_ne (Nat.succ_ne_zero k), mul_zero, zero_add,
      HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k,
      inner_hardyShift_hardyShift, hardyShift_hardyBasis k,
      ContinuousLinearMap.adjoint_inner_right, hardyShift_hardyBasis k]

/-- On ambient $L^2(\mathbb{T})$, the backward shift acts by
$(S^\dagger f)(\zeta) = \zeta^{-1}(f(\zeta) - f(0))$. -/
theorem coe_adjoint_hardyShift_apply (f : HardySpace) :
    (ContinuousLinearMap.adjoint hardyShift f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      AddCircle.fourierLp (T := 1) ∞ (-1) •
        ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
          f.diskFunction 0 • (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  have hsub : (f : L2T) - f.diskFunction 0 • (hardyBasis 0 : L2T) =
      (hardyShift (ContinuousLinearMap.adjoint hardyShift f) : L2T) := by
    have h := congrArg (fun g : HardySpace ↦ (g : L2T)) (eq_smul_add_hardyShift f)
    rw [Submodule.coe_add, Submodule.coe_smul] at h
    exact sub_eq_of_eq_add' h
  rw [hsub, coe_hardyShift_apply, fourierLp_smul_fourierLp_smul, neg_add_cancel,
    fourierLp_zero_smul]

/-- For $z \in B(0, 1) \setminus \{0\}$, the disk function of $S^\dagger f$ is the difference
quotient $(F_f(z) - F_f(0)) / z$. -/
theorem diskFunction_adjoint_hardyShift (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    (ContinuousLinearMap.adjoint hardyShift f).diskFunction z =
      (f.diskFunction z - f.diskFunction 0) / z := by
  have h := congrArg (fun g : HardySpace ↦ g.diskFunction z) (eq_smul_add_hardyShift f)
  rw [HardySpace.diskFunction_add _ _ hz, HardySpace.diskFunction_smul,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, diskFunction_hardyShift _ hz] at h
  rw [h, add_sub_cancel_left, mul_div_cancel_left₀ _ hz0]

/-- At the origin, the disk function of $S^\dagger f$ equals the first Fourier coefficient
$\widehat{f}(1)$ of $f$. -/
theorem diskFunction_adjoint_hardyShift_zero (f : HardySpace) :
    (ContinuousLinearMap.adjoint hardyShift f).diskFunction 0 =
      AddCircle.fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) 1 := by
  rw [HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    ← hardyBasis_repr, hardyBasis_repr_adjoint_hardyShift, zero_add, hardyBasis_repr, Nat.cast_one]

/-- Every model space `Hardy.modelSpace θ` ($\theta \in H^\infty(\mathbb{T})$) is invariant under
the co-analytic Toeplitz operator $T_\varphi^\dagger$ for any $\varphi \in H^\infty(\mathbb{T})$. -/
theorem adjoint_toeplitz_mapsTo_modelSpace
    {φ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ hardyMultiplierAlgebra) (hθ : θ ∈ hardyMultiplierAlgebra) :
    Set.MapsTo (ContinuousLinearMap.adjoint (toeplitz φ)) (modelSpace θ) (modelSpace θ) := by
  intro f hf
  rw [SetLike.mem_coe, mem_modelSpace_iff] at hf ⊢
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic φ θ ((mem_hardyMultiplierAlgebra_iff θ).mp hθ), mul_comm,
    ← toeplitz_comp_of_analytic θ φ ((mem_hardyMultiplierAlgebra_iff φ).mp hφ),
    ContinuousLinearMap.comp_apply]
  exact hf (toeplitz φ g)

/-- Every model space `Hardy.modelSpace θ` ($\theta \in H^\infty(\mathbb{T})$) is invariant under
the backward shift $S^\dagger$. -/
theorem adjoint_hardyShift_mapsTo_modelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra) :
    Set.MapsTo (ContinuousLinearMap.adjoint hardyShift) (modelSpace θ) (modelSpace θ) := by
  rw [hardyShift_def]
  exact adjoint_toeplitz_mapsTo_modelSpace
    ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) hθ

/-- Every proper closed $S^\dagger$-invariant subspace of `TauCeti.HardySpace` is a model space
`Hardy.modelSpace θ` for an inner multiplier $\theta$. -/
theorem exists_isInnerMultiplier_eq_modelSpace_of_adjoint_hardyShift_invariant
    (K : Submodule ℂ HardySpace) (hK_ne : K ≠ ⊤) (hK_closed : IsClosed (K : Set HardySpace))
    (hK_inv : ∀ f ∈ K, ContinuousLinearMap.adjoint hardyShift f ∈ K) :
    ∃ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ ∧ modelSpace θ = K := by
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hM_ne : Kᗮ ≠ ⊥ := fun hbot ↦
    hK_ne (by rw [← K.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top])
  have hM_inv : ∀ g ∈ Kᗮ, hardyShift g ∈ Kᗮ := by
    intro g hg f hf
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hg _ (hK_inv f hf)
  obtain ⟨θ, hθ_in, hθ_eq⟩ :=
    exists_isInnerMultiplier_range_eq_of_hardyShift_invariant Kᗮ hM_ne K.isClosed_orthogonal hM_inv
  refine ⟨θ, hθ_in, ?_⟩
  rw [modelSpace_def]
  change (toeplitz θ).rangeᗮ = K
  rw [hθ_eq, K.orthogonal_orthogonal]

end BackwardShiftAndInvariance

/-! ### Orthogonal decomposition for products of inner multipliers -/

section OrthogonalDecomposition

/-- The subspaces `Hardy.modelSpace θ₁` and $T_{\theta_1}(K_{\theta_2})$ are orthogonal. -/
theorem orthogonal_modelSpace_map_toeplitz
    (θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSpace θ₁ ⟂ Submodule.map (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace) (modelSpace θ₂) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro u hu _ ⟨g, _, rfl⟩
  exact inner_eq_zero_symm.mp ((mem_modelSpace_iff θ₁ u).mp hu g)

/-- **de Branges–Rovnyak / GMR Lemma 5.10 decomposition** for an inner left factor and an analytic
right factor: $K_{\theta_1 \theta_2} = K_{\theta_1} \oplus T_{\theta_1}(K_{\theta_2})$. -/
theorem modelSpace_mul_of_mem_hardyMultiplierAlgebra
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : θ₂ ∈ hardyMultiplierAlgebra) :
    modelSpace (θ₁ * θ₂) =
      modelSpace θ₁ ⊔
        Submodule.map (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace) (modelSpace θ₂) := by
  have hcomp : toeplitz (θ₁ * θ₂) = toeplitz θ₁ ∘L toeplitz θ₂ :=
    (toeplitz_comp_of_analytic θ₁ θ₂ ((mem_hardyMultiplierAlgebra_iff θ₂).mp hθ₂)).symm
  have hiso := inner_toeplitz_toeplitz_of_isInnerMultiplier hθ₁
  have hle₁ : modelSpace θ₁ ≤ modelSpace (θ₁ * θ₂) := by
    intro f hf
    rw [mem_modelSpace_iff] at hf ⊢
    intro g
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact hf (toeplitz θ₂ g)
  have hle₂ :
      Submodule.map (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace) (modelSpace θ₂) ≤
        modelSpace (θ₁ * θ₂) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, mem_modelSpace_iff] at hh
    rw [mem_modelSpace_iff]
    intro g
    rw [ContinuousLinearMap.coe_coe, hcomp, ContinuousLinearMap.comp_apply, hiso]
    exact hh g
  refine le_antisymm ?_ (sup_le hle₁ hle₂)
  intro f hf
  let R := LinearMap.range (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace)
  have : CompleteSpace R := (isClosed_range_toeplitz_of_isInnerMultiplier hθ₁).completeSpace_coe
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := R) f
  obtain ⟨h, hh⟩ : ∃ h : HardySpace, toeplitz θ₁ h = R.starProjection f :=
    Submodule.starProjection_apply_mem R f
  have hR_perp : Rᗮ.starProjection f ∈ modelSpace θ₁ :=
    Submodule.starProjection_apply_mem Rᗮ f
  have hK₂ : h ∈ modelSpace θ₂ := by
    rw [mem_modelSpace_iff]
    intro g
    rw [← hiso (toeplitz θ₂ g) h, hh]
    have hdiff : R.starProjection f = f - Rᗮ.starProjection f := by
      rw [eq_sub_iff_add_eq]; exact hsplit
    rw [hdiff, inner_sub_right, ← ContinuousLinearMap.comp_apply, ← hcomp,
      (mem_modelSpace_iff (θ₁ * θ₂) f).mp hf g,
      (mem_modelSpace_iff (θ₁ * θ₂) _).mp (hle₁ hR_perp) g, sub_zero]
  rw [← hsplit, add_comm]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hR_perp)
    (Submodule.mem_sup_right ⟨h, hK₂, hh⟩)

/-- **Orthogonal decomposition of model spaces** for two inner multipliers:
$K_{\theta_1 \theta_2} = K_{\theta_1} \oplus T_{\theta_1}(K_{\theta_2})$. -/
theorem modelSpace_mul
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂) :
    modelSpace (θ₁ * θ₂) =
      modelSpace θ₁ ⊔
        Submodule.map (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace) (modelSpace θ₂) :=
  modelSpace_mul_of_mem_hardyMultiplierAlgebra hθ₁ hθ₂.mem_hardyMultiplierAlgebra

end OrthogonalDecomposition

/-! ### Reproducing kernels and canonical conjugation -/

section ReproducingKernelsAndConjugation

/-- The reproducing kernel $k_w^\theta = k_w - T_\theta(\overline{F_\theta(w)} k_w)$ of
`Hardy.modelSpace θ` at $w \in B(0, 1)$. -/
def modelSpaceKernel (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (w : Metric.ball (0 : ℂ) 1) : HardySpace :=
  HardySpace.reproducingKernel w -
    toeplitz θ (starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
      HardySpace.reproducingKernel w)

/-- Explicit definitional equation for `Hardy.modelSpaceKernel`. -/
theorem modelSpaceKernel_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (w : Metric.ball (0 : ℂ) 1) :
    modelSpaceKernel θ w =
      HardySpace.reproducingKernel w -
        toeplitz θ (starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
          HardySpace.reproducingKernel w) :=
  (rfl)

/-- For an inner multiplier $\theta$, `Hardy.modelSpaceKernel θ w` lies in
`Hardy.modelSpace θ`. -/
theorem modelSpaceKernel_mem_modelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    modelSpaceKernel θ w ∈ modelSpace θ := by
  have hadj : ContinuousLinearMap.adjoint (toeplitz θ)
      (toeplitz θ (starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
        HardySpace.reproducingKernel w)) =
      starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
        HardySpace.reproducingKernel w :=
    ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right,
        inner_toeplitz_toeplitz_of_isInnerMultiplier hθ]
  rw [mem_modelSpace_iff_adjoint_toeplitz_eq_zero, modelSpaceKernel_def, map_sub,
    adjoint_toeplitz_reproducingKernel hθ.mem_hardyMultiplierAlgebra w, hadj, sub_self]

/-- Reproducing property of `Hardy.modelSpaceKernel θ w`: pairing against $f \in K_\theta$
evaluates $F_f(w)$. -/
theorem inner_modelSpaceKernel
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (w : Metric.ball (0 : ℂ) 1)
    {f : HardySpace} (hf : f ∈ modelSpace θ) :
    ⟪modelSpaceKernel θ w, f⟫_ℂ = f.diskFunction w := by
  rw [modelSpaceKernel_def, inner_sub_left, HardySpace.inner_reproducingKernel,
    (mem_modelSpace_iff θ f).mp hf, sub_zero]

/-- For an inner multiplier $\theta$, `Hardy.modelSpaceKernel θ w` is the orthogonal projection of
the Szegő kernel $k_w$ onto `Hardy.modelSpace θ`. -/
theorem starProjection_reproducingKernel_modelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    (modelSpace θ).starProjection (HardySpace.reproducingKernel w) = modelSpaceKernel θ w := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (modelSpaceKernel_mem_modelSpace hθ w) ?_
  rw [modelSpaceKernel_def, sub_sub_cancel, modelSpace_def]
  exact Submodule.le_orthogonal_orthogonal _ ⟨_, rfl⟩

/-- Disk function formula for the model space reproducing kernel:
$F_{k_w^\theta}(z) = (1 - \overline{F_\theta(w)} F_\theta(z)) / (1 - \overline{w} z)$. -/
theorem diskFunction_modelSpaceKernel
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (w z : Metric.ball (0 : ℂ) 1) :
    (modelSpaceKernel θ w).diskFunction z =
      (1 - starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) *
        (toeplitz θ (hardyBasis 0)).diskFunction z) / (1 - starRingEnd ℂ (w : ℂ) * z) := by
  have hz1 : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.property
  have hne : (1 : ℂ) - starRingEnd ℂ (w : ℂ) * z ≠ 0 := by
    intro h0
    have hmul := congrArg (fun u : ℂ ↦ ‖u‖) (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, Complex.norm_conj] at hmul
    have hw1 : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
    have hlt : ‖(w : ℂ)‖ * ‖(z : ℂ)‖ < 1 := by
      nlinarith [norm_nonneg (w : ℂ), norm_nonneg (z : ℂ)]
    linarith
  rw [modelSpaceKernel_def, diskFunction_sub_apply _ _ hz1,
    diskFunction_toeplitz_apply hθ _ hz1, HardySpace.diskFunction_smul,
    HardySpace.diskFunction_reproducingKernel w hz1]
  field_simp [hne]

private lemma modelSpaceConjugation_mem
    {θ : LinfT} (hθ : IsInnerMultiplier θ) {f : HardySpace} (hf : f ∈ modelSpace θ) :
    ∃ h : HardySpace, h ∈ modelSpace θ ∧
      (h : L2T) = (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) • star (f : L2T) := by
  let F : L2T := f
  let G : L2T := (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) • star F
  have hG_ae : (G : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ θ t * AddCircle.fourier (T := 1) (-1) t * star (F t) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) (star F),
      Lp.coeFn_mul θ (AddCircle.fourierLp (T := 1) ∞ (-1)), AddCircle.coeFn_fourierLp (T :=
          1) ∞ (-1),
      Lp.coeFn_star F] with t h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, Pi.mul_apply, h3, h4, Pi.star_apply, smul_eq_mul]
  have hθf_orth : star θ • F ∈ hardySubmoduleᗮ :=
    (toeplitz_apply_eq_zero_iff (star θ) f).mp
      ((mem_modelSpace_iff_toeplitz_star_eq_zero θ f).mp hf)
  have hG_hardy : G ∈ hardySubmodule := by
    rw [mem_hardySubmodule_iff]
    intro n hn
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    have hnk : n = -((k : ℤ) + 1) := by omega
    rw [hnk, AddCircle.fourierCoeff_congr_ae hG_ae, AddCircle.fourierCoeff]
    have hconj : (∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-(-((k : ℤ) + 1))) t •
        (θ t * AddCircle.fourier (T := 1) (-1) t * star (F t)) ∂μT) =
        starRingEnd ℂ (AddCircle.fourierCoeff (star θ • F : L2T) (k : ℤ)) := by
      rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_lpSMul (r := 2) (star θ) F),
        AddCircle.fourierCoeff, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_star θ] with t ht
      simp only [Pi.smul_apply', ht, Pi.star_apply, smul_eq_mul, neg_neg, map_mul,
        RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hpow : AddCircle.fourier (T := 1) ((k : ℤ) + 1) t * AddCircle.fourier (T := 1) (-1) t =
          AddCircle.fourier (T := 1) (k : ℤ) t := by
        rw [← AddCircle.fourier_add]; ring_nf
      have hconj_four :
          starRingEnd ℂ (AddCircle.fourier (T := 1) (-k) t) =
            AddCircle.fourier (T := 1) (k : ℤ) t := by
        rw [AddCircle.fourier_neg, Complex.conj_conj]
      rw [hconj_four, ← hpow]
      ring
    rw [hconj, (mem_hardySubmodule_orthogonal_iff _).mp hθf_orth k, map_zero]
  refine ⟨⟨G, hG_hardy⟩, ?_, rfl⟩
  rw [mem_modelSpace_iff_toeplitz_star_eq_zero, toeplitz_apply_eq_zero_iff,
    mem_hardySubmodule_orthogonal_iff]
  intro k
  have hstar_ae : ⇑(star θ • G) =ᵐ[μT]
      fun t ↦ AddCircle.fourier (T := 1) (-1) t * star (F t) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (star θ) G, hG_ae, Lp.coeFn_star θ,
      hθ.ae_norm_eq_one] with t h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, Pi.star_apply, smul_eq_mul]
    calc star (θ t) * (θ t * AddCircle.fourier (T := 1) (-1) t * star (F t))
        = (star (θ t) * θ t) * (AddCircle.fourier (T := 1) (-1) t * star (F t)) := by ring
      _ = AddCircle.fourier (T := 1) (-1) t * star (F t) := by
          rw [star_mul_eq_one_of_norm_eq_one h4, one_mul]
  rw [AddCircle.fourierCoeff_congr_ae hstar_ae]
  have hshift : AddCircle.fourierCoeff (fun t ↦ AddCircle.fourier (T :=
      1) (-1) t * star (F t)) (k : ℤ) =
      AddCircle.fourierCoeff (star F : L2T) ((k : ℤ) + 1) := by
    rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_star F), AddCircle.fourierCoeff,
      AddCircle.fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.star_apply, smul_eq_mul, ← mul_assoc, ← AddCircle.fourier_add]
    rw [show -(k : ℤ) + -1 = -((k : ℤ) + 1) by ring]
  rw [hshift, Lp.fourierCoeff_star, HardySpace.fourierCoeff_eq_zero f (by omega), star_zero]

private lemma modelSpaceConjugation_involutive_aux
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (f : L2T) :
    (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) •
        star ((θ * AddCircle.fourierLp (T := 1) ∞ (-1)) • star f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1))
      (star ((θ * AddCircle.fourierLp (T := 1) ∞ (-1)) • star f)),
    Lp.coeFn_star ((θ * AddCircle.fourierLp (T := 1) ∞ (-1)) • star f),
    Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) (star f),
    Lp.coeFn_mul θ (AddCircle.fourierLp (T := 1) ∞ (-1)), AddCircle.coeFn_fourierLp (T := 1) ∞ (-1),
    Lp.coeFn_star f, hθ.ae_norm_eq_one] with t h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.smul_apply', h2, Pi.star_apply, h3, Pi.smul_apply', h4, Pi.mul_apply, h5, h6,
    Pi.star_apply, smul_eq_mul, smul_eq_mul, star_mul', star_mul', star_star]
  have hθ1 : θ t * star (θ t) = 1 := mul_star_eq_one_of_norm_eq_one h7
  have he1 : AddCircle.fourier (T := 1) (-1) t * star (AddCircle.fourier (T := 1) (-1) t) = 1 :=
    mul_star_eq_one_of_norm_eq_one (norm_fourier_one_eq_one (-1) t)
  calc (θ t * AddCircle.fourier (T := 1) (-1) t) * (star (θ t) * star (AddCircle.fourier (T :=
      1) (-1) t) * f t)
      = (θ t * star (θ t)) * (AddCircle.fourier (T := 1) (-1) t * star (AddCircle.fourier (T :=
          1) (-1) t)) * f t :=
        by ring
    _ = f t := by rw [hθ1, he1, one_mul, one_mul]

/-- The canonical antilinear isometric involution
$C_\theta f(\zeta) = \theta(\zeta) \overline{\zeta f(\zeta)}$ on `Hardy.modelSpace θ`
for an inner multiplier $\theta$. -/
def modelSpaceConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    modelSpace θ ≃ₗᵢ⋆[ℂ] modelSpace θ :=
  let J : modelSpace θ →ₗ⋆[ℂ] modelSpace θ :=
    { toFun := fun f ↦
        let h := Classical.choose (modelSpaceConjugation_mem hθ f.property)
        ⟨h, (Classical.choose_spec (modelSpaceConjugation_mem hθ f.property)).1⟩
      map_add' := fun f g ↦ Subtype.ext <| Subtype.ext <| by
        have hf := (Classical.choose_spec (modelSpaceConjugation_mem hθ f.property)).2
        have hg := (Classical.choose_spec (modelSpaceConjugation_mem hθ g.property)).2
        have hfg := (Classical.choose_spec
          (modelSpaceConjugation_mem hθ (f + g).property)).2
        change ((Classical.choose (modelSpaceConjugation_mem hθ (f + g).property) : HardySpace) :
            L2T) =
          ((Classical.choose (modelSpaceConjugation_mem hθ f.property) : HardySpace) : L2T) +
          ((Classical.choose (modelSpaceConjugation_mem hθ g.property) : HardySpace) : L2T)
        rw [hfg, hf, hg, Submodule.coe_add, Submodule.coe_add, star_add,
          ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
          ← Lp.multiplicationOperator_apply, map_add]
      map_smul' := fun c f ↦ Subtype.ext <| Subtype.ext <| by
        have hf := (Classical.choose_spec (modelSpaceConjugation_mem hθ f.property)).2
        have hcf := (Classical.choose_spec
          (modelSpaceConjugation_mem hθ (c • f).property)).2
        change ((Classical.choose (modelSpaceConjugation_mem hθ (c • f).property) : HardySpace) :
            L2T) =
          starRingEnd ℂ c •
            ((Classical.choose (modelSpaceConjugation_mem hθ f.property) : HardySpace) : L2T)
        rw [hcf, hf, Submodule.coe_smul, Submodule.coe_smul, star_smul,
          ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, map_smul]; rfl }
  have hJJ : Function.Involutive J := fun f ↦ Subtype.ext <| Subtype.ext <| by
    have hf := (Classical.choose_spec (modelSpaceConjugation_mem hθ f.property)).2
    have hJf := (Classical.choose_spec (modelSpaceConjugation_mem hθ (J f).property)).2
    change ((Classical.choose (modelSpaceConjugation_mem hθ (J f).property) : HardySpace) : L2T) =
      ((f : HardySpace) : L2T)
    rw [hJf]
    change (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) •
      star ((Classical.choose (modelSpaceConjugation_mem hθ f.property) : HardySpace) : L2T) =
      ((f : HardySpace) : L2T)
    rw [hf]
    exact modelSpaceConjugation_involutive_aux hθ ((f : HardySpace) : L2T)
  { LinearEquiv.ofInvolutive J hJJ with
    norm_map' := fun f ↦ by
      have hf := (Classical.choose_spec (modelSpaceConjugation_mem hθ f.property)).2
      have hnorm : ∀ᵐ t ∂μT, ‖(θ * AddCircle.fourierLp (T := 1) ∞ (-1)) t‖ = 1 := by
        filter_upwards [Lp.coeFn_mul θ (AddCircle.fourierLp (T := 1) ∞ (-1)),
          AddCircle.coeFn_fourierLp (T := 1) ∞ (-1), hθ.ae_norm_eq_one] with t h1 h2 h3
        rw [h1, Pi.mul_apply, h2, norm_mul, h3, one_mul, norm_fourier_one_eq_one]
      change ‖(Classical.choose (modelSpaceConjugation_mem hθ f.property) : HardySpace)‖ =
        ‖(f : HardySpace)‖
      rw [← Submodule.norm_coe, ← Submodule.norm_coe (f : HardySpace), hf,
        ← Lp.multiplicationOperator_apply,
        Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hnorm, norm_star] }

/-- On ambient $L^2(\mathbb{T})$, `Hardy.modelSpaceConjugation hθ` acts as multiplication of
`star f` by $\theta e_{-1}$. -/
theorem coe_modelSpaceConjugation_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : modelSpace θ) :
    (((modelSpaceConjugation hθ f : modelSpace θ) : HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (θ * AddCircle.fourierLp (T := 1) ∞ (-1)) •
        star ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  (Classical.choose_spec (modelSpaceConjugation_mem hθ f.property)).2

/-- Almost-everywhere boundary formula for `Hardy.modelSpaceConjugation hθ`:
$(C_\theta f)(t) = \theta(t) \overline{e_1(t) f(t)}$. -/
theorem coeFn_modelSpaceConjugation_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : modelSpace θ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (((modelSpaceConjugation hθ f : modelSpace θ) : HardySpace) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        θ t * starRingEnd ℂ ((AddCircle.toCircle t : ℂ) *
          ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  have h := coe_modelSpaceConjugation_apply hθ f
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1))
      (star ((f : HardySpace) : L2T)),
    Lp.coeFn_mul θ (AddCircle.fourierLp (T := 1) ∞ (-1)), AddCircle.coeFn_fourierLp (T := 1) ∞ (-1),
    Lp.coeFn_star ((f : HardySpace) : L2T)] with t h1 h2 h3 h4
  have hfc : (AddCircle.toCircle t : ℂ) = AddCircle.fourier (T := 1) 1 t := by
    rw [AddCircle.fourier_apply, one_zsmul]
  rw [h, h1, Pi.smul_apply', h2, Pi.mul_apply, h3, h4, Pi.star_apply, smul_eq_mul, hfc,
    map_mul, ← RCLike.star_def, star_fourier_one]
  ring

/-- The canonical model-space conjugation is an involution. -/
@[simp]
theorem modelSpaceConjugation_modelSpaceConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : modelSpace θ) :
    modelSpaceConjugation hθ (modelSpaceConjugation hθ f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_modelSpaceConjugation_apply hθ, coe_modelSpaceConjugation_apply hθ]
  exact modelSpaceConjugation_involutive_aux hθ ((f : HardySpace) : L2T)

/-- `Hardy.modelSpaceConjugation hθ` is an involutive map. -/
theorem modelSpaceConjugation_involutive
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    Function.Involutive (modelSpaceConjugation hθ) :=
  modelSpaceConjugation_modelSpaceConjugation hθ

/-- `Hardy.modelSpaceConjugation hθ` is its own inverse. -/
@[simp]
theorem modelSpaceConjugation_symm
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (modelSpaceConjugation hθ).symm = modelSpaceConjugation hθ :=
  LinearIsometryEquiv.ext fun f ↦
    (modelSpaceConjugation hθ).symm_apply_eq.mpr
      (modelSpaceConjugation_modelSpaceConjugation hθ f).symm

/-- `Hardy.modelSpaceConjugation hθ` reverses the complex inner product. -/
theorem inner_modelSpaceConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f g : modelSpace θ) :
    ⟪modelSpaceConjugation hθ f, modelSpaceConjugation hθ g⟫_ℂ = starRingEnd ℂ ⟪f, g⟫_ℂ := by
  change ⟪(((modelSpaceConjugation hθ f : modelSpace θ) : HardySpace) : L2T),
      (((modelSpaceConjugation hθ g : modelSpace θ) : HardySpace) : L2T)⟫_ℂ =
    starRingEnd ℂ ⟪((f : HardySpace) : L2T), ((g : HardySpace) : L2T)⟫_ℂ
  rw [L2.inner_def, L2.inner_def, ← integral_conj, coe_modelSpaceConjugation_apply hθ f,
    coe_modelSpaceConjugation_apply hθ g]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1))
      (star ((f : HardySpace) : L2T)),
    Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1))
      (star ((g : HardySpace) : L2T)),
    Lp.coeFn_mul θ (AddCircle.fourierLp (T := 1) ∞ (-1)), AddCircle.coeFn_fourierLp (T := 1) ∞ (-1),
    Lp.coeFn_star ((f : HardySpace) : L2T), Lp.coeFn_star ((g : HardySpace) : L2T),
    hθ.ae_norm_eq_one] with t hf1 hg1 hmul hfour hsf hsg hθ1
  rw [hf1, hg1, Pi.smul_apply', Pi.smul_apply', hmul, Pi.mul_apply, hfour, hsf, hsg,
    Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul, RCLike.inner_apply,
    RCLike.inner_apply]
  have hθsq : starRingEnd ℂ (θ t) * θ t = 1 := by
    simpa [RCLike.star_def] using star_mul_eq_one_of_norm_eq_one hθ1
  have hfsq : starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) * AddCircle.fourier (T :=
      1) (-1) t = 1 := by
    simpa [RCLike.star_def] using star_mul_eq_one_of_norm_eq_one (norm_fourier_one_eq_one (-1) t)
  simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  calc (θ t * AddCircle.fourier (T := 1) (-1) t * starRingEnd ℂ (((g : HardySpace) : L2T) t)) *
        (starRingEnd ℂ (θ t) * starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) *
          ((f : HardySpace) : L2T) t)
      = (starRingEnd ℂ (θ t) * θ t) *
          (starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) * AddCircle.fourier (T := 1) (-1) t) *
          (((f : HardySpace) : L2T) t * starRingEnd ℂ (((g : HardySpace) : L2T) t)) := by ring
    _ = starRingEnd ℂ (((g : HardySpace) : L2T) t) * ((f : HardySpace) : L2T) t := by
          rw [hθsq, hfsq, one_mul, one_mul]
          ring

private lemma reproducingKernel_sub_conj_smul_hardyShift (w : Metric.ball (0 : ℂ) 1) :
    HardySpace.reproducingKernel w -
        starRingEnd ℂ (w : ℂ) • hardyShift (HardySpace.reproducingKernel w) =
      hardyBasis 0 := by
  apply hardyBasis.repr.injective
  ext n
  rw [map_sub, map_smul]
  cases n with
  | zero =>
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      HardySpace.hardyBasis_repr_reproducingKernel, pow_zero, HilbertBasis.repr_self,
      lp.single_apply, Pi.single_eq_same]
    rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_hardyShift_hardyBasis_zero, inner_zero_left, mul_zero, sub_zero]
  | succ k =>
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self, lp.single_apply,
      Pi.single_eq_of_ne (Nat.succ_ne_zero k)]
    rw [HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis k, inner_hardyShift_hardyShift,
      ← HilbertBasis.repr_apply_apply, HardySpace.hardyBasis_repr_reproducingKernel, pow_succ']
    ring

/-- The conjugate reproducing kernel $\tilde{k}_w^\theta = C_\theta k_w^\theta$ satisfies the shift
identity $(S - w I)(C_\theta k_w^\theta) = T_\theta e_0 - F_\theta(w) e_0$. -/
theorem hardyShift_sub_smul_modelSpaceConjugation_reproducingKernel
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    (hardyShift - (w : ℂ) • ContinuousLinearMap.id ℂ HardySpace)
        ((modelSpaceConjugation hθ
          ⟨modelSpaceKernel θ w, modelSpaceKernel_mem_modelSpace hθ w⟩ : modelSpace θ) :
          HardySpace) =
      toeplitz θ (hardyBasis 0) - (toeplitz θ (hardyBasis 0)).diskFunction w • hardyBasis 0 := by
  set kθ : modelSpace θ := ⟨modelSpaceKernel θ w, modelSpaceKernel_mem_modelSpace hθ w⟩
  set c := modelSpaceConjugation hθ kθ
  set Fw : ℂ := (toeplitz θ (hardyBasis 0)).diskFunction w
  apply Subtype.ext
  apply Lp.ext
  have hk_id : ((HardySpace.reproducingKernel w : HardySpace) : L2T) -
      starRingEnd ℂ (w : ℂ) • (AddCircle.fourierLp (T := 1) ∞ 1 •
        ((HardySpace.reproducingKernel w : HardySpace) : L2T)) = (hardyBasis 0 : L2T) := by
    have h := congrArg (fun g : HardySpace ↦ (g : L2T))
      (reproducingKernel_sub_conj_smul_hardyShift w)
    rwa [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply] at h
  have hk_ae : ∀ᵐ t ∂μT,
      (1 - starRingEnd ℂ (w : ℂ) * AddCircle.fourier (T := 1) 1 t) *
        ((HardySpace.reproducingKernel w : HardySpace) : L2T) t = 1 := by
    have h1 := congrArg (fun g : L2T ↦ (g : UnitAddCircle → ℂ)) hk_id
    filter_upwards [Lp.coeFn_sub ((HardySpace.reproducingKernel w : HardySpace) : L2T)
        (starRingEnd ℂ (w : ℂ) • (AddCircle.fourierLp (T := 1) ∞ 1 •
          ((HardySpace.reproducingKernel w : HardySpace) : L2T))),
      Lp.coeFn_smul (starRingEnd ℂ (w : ℂ)) (AddCircle.fourierLp (T := 1) ∞ 1 •
        ((HardySpace.reproducingKernel w : HardySpace) : L2T)),
      coeFn_fourierLp_smul 1 ((HardySpace.reproducingKernel w : HardySpace) : L2T),
      AddCircle.coeFn_fourierLp (T := 1) 2 0] with t hs hm hsm h0
    have ht := congrFun h1 t
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul, hsm, coe_hardyBasis,
        AddCircle.coe_fourierBasis,
      Nat.cast_zero, h0, AddCircle.fourier_zero] at ht
    calc (1 - starRingEnd ℂ (w : ℂ) * AddCircle.fourier (T := 1) 1 t) *
          ((HardySpace.reproducingKernel w : HardySpace) : L2T) t
        = ((HardySpace.reproducingKernel w : HardySpace) : L2T) t -
            starRingEnd ℂ (w : ℂ) * (AddCircle.fourier (T := 1) 1 t *
              ((HardySpace.reproducingKernel w : HardySpace) : L2T) t) := by ring
      _ = 1 := ht
  have hkθ_ae : ((kθ : HardySpace) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (1 - starRingEnd ℂ Fw * θ t) *
        ((HardySpace.reproducingKernel w : HardySpace) : L2T) t := by
    change ((modelSpaceKernel θ w : HardySpace) : L2T) =ᵐ[μT] _
    rw [modelSpaceKernel_def, Submodule.coe_sub,
      coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
    filter_upwards [Lp.coeFn_sub ((HardySpace.reproducingKernel w : HardySpace) : L2T)
        (Lp.multiplicationOperator θ ((starRingEnd ℂ Fw • HardySpace.reproducingKernel w :
          HardySpace) : L2T)),
      Lp.multiplicationOperator_ae θ ((starRingEnd ℂ Fw • HardySpace.reproducingKernel w :
        HardySpace) : L2T),
      Lp.coeFn_smul (starRingEnd ℂ Fw) ((HardySpace.reproducingKernel w : HardySpace) : L2T)]
      with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, smul_eq_mul, Submodule.coe_smul, h3, Pi.smul_apply, smul_eq_mul]
    ring
  rw [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply,
    Submodule.coe_sub, Submodule.coe_smul,
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
  filter_upwards [Lp.coeFn_sub
      (AddCircle.fourierLp (T := 1) ∞ 1 • ((c : HardySpace) : L2T))
      ((w : ℂ) • ((c : HardySpace) : L2T)),
    coeFn_fourierLp_smul 1 ((c : HardySpace) : L2T),
    Lp.coeFn_smul (w : ℂ) ((c : HardySpace) : L2T),
    coeFn_modelSpaceConjugation_apply hθ kθ,
    hkθ_ae, hk_ae,
    Lp.coeFn_sub (Lp.multiplicationOperator θ ((hardyBasis 0 : HardySpace) : L2T))
      (Fw • ((hardyBasis 0 : HardySpace) : L2T)),
    Lp.multiplicationOperator_ae θ ((hardyBasis 0 : HardySpace) : L2T),
    Lp.coeFn_smul Fw ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0, hθ.ae_norm_eq_one]
    with t hL1 hL2 hL3 hc hkθt hkt hR1 hR2 hR3 h0 hθ1
  rw [hL1, Pi.sub_apply, hL2, hL3, Pi.smul_apply, smul_eq_mul, hc, hkθt, hR1, Pi.sub_apply,
    hR2, smul_eq_mul, hR3, Pi.smul_apply, smul_eq_mul, coe_hardyBasis, AddCircle.coe_fourierBasis,
    Nat.cast_zero, h0, AddCircle.fourier_zero, mul_one, mul_one]
  have hfc : (AddCircle.toCircle t : ℂ) = AddCircle.fourier (T := 1) 1 t := by
    rw [AddCircle.fourier_apply, one_zsmul]
  have hθc : θ t * starRingEnd ℂ (θ t) = 1 := by
    simpa [RCLike.star_def] using mul_star_eq_one_of_norm_eq_one hθ1
  have hcc : AddCircle.fourier (T := 1) 1 t * starRingEnd ℂ (AddCircle.fourier (T :=
      1) 1 t) = 1 := by
    simpa [RCLike.star_def] using mul_star_eq_one_of_norm_eq_one (norm_fourier_one_eq_one 1 t)
  calc AddCircle.fourier (T := 1) 1 t * (θ t * starRingEnd ℂ ((AddCircle.toCircle t : ℂ) *
          ((1 - starRingEnd ℂ Fw * θ t) *
            ((HardySpace.reproducingKernel w : HardySpace) : L2T) t))) -
        (w : ℂ) * (θ t * starRingEnd ℂ ((AddCircle.toCircle t : ℂ) *
          ((1 - starRingEnd ℂ Fw * θ t) *
            ((HardySpace.reproducingKernel w : HardySpace) : L2T) t)))
      = θ t * (1 - Fw * starRingEnd ℂ (θ t)) *
          ((AddCircle.fourier (T := 1) 1 t - (w : ℂ)) * starRingEnd ℂ (AddCircle.fourier (T :=
              1) 1 t) *
            starRingEnd ℂ (((HardySpace.reproducingKernel w : HardySpace) : L2T) t)) := by
          rw [hfc]
          simp only [map_mul, map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
    _ = θ t * (1 - Fw * starRingEnd ℂ (θ t)) *
          starRingEnd ℂ ((1 - starRingEnd ℂ (w : ℂ) * AddCircle.fourier (T := 1) 1 t) *
            ((HardySpace.reproducingKernel w : HardySpace) : L2T) t) := by
          have hid : (AddCircle.fourier (T :=
              1) 1 t - (w : ℂ)) * starRingEnd ℂ (AddCircle.fourier (T := 1) 1 t) =
              1 - (w : ℂ) * starRingEnd ℂ (AddCircle.fourier (T := 1) 1 t) := by
            calc (AddCircle.fourier (T :=
                1) 1 t - (w : ℂ)) * starRingEnd ℂ (AddCircle.fourier (T := 1) 1 t)
                = AddCircle.fourier (T := 1) 1 t * starRingEnd ℂ (AddCircle.fourier (T := 1) 1 t) -
                    (w : ℂ) * starRingEnd ℂ (AddCircle.fourier (T := 1) 1 t) := by ring
              _ = 1 - (w : ℂ) * starRingEnd ℂ (AddCircle.fourier (T := 1) 1 t) := by rw [hcc]
          rw [hid]
          simp only [map_mul, map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
    _ = θ t - Fw * (θ t * starRingEnd ℂ (θ t)) := by
          rw [hkt, map_one, mul_one]; ring
    _ = θ t - Fw := by rw [hθc, mul_one]

/-- Almost-everywhere boundary formula for $C_\theta k_w^\theta$:
$(C_\theta k_w^\theta)(t) = (\theta(t) - F_\theta(w)) / (e_1(t) - w)$. -/
theorem modelSpaceConjugation_reproducingKernel
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (((modelSpaceConjugation hθ
          ⟨modelSpaceKernel θ w, modelSpaceKernel_mem_modelSpace hθ w⟩ : modelSpace θ) :
          HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        (θ t - (toeplitz θ (hardyBasis 0)).diskFunction w) /
          ((AddCircle.toCircle t : ℂ) - w) := by
  set c := modelSpaceConjugation hθ ⟨modelSpaceKernel θ w, modelSpaceKernel_mem_modelSpace hθ w⟩
  have h := congrArg (fun g : HardySpace ↦ (g : L2T))
    (hardyShift_sub_smul_modelSpaceConjugation_reproducingKernel hθ w)
  rw [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply,
    Submodule.coe_sub, Submodule.coe_smul,
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra] at h
  filter_upwards [Lp.coeFn_sub (AddCircle.fourierLp (T := 1) ∞ 1 • ((c : HardySpace) : L2T))
      ((w : ℂ) • ((c : HardySpace) : L2T)),
    coeFn_fourierLp_smul 1 ((c : HardySpace) : L2T),
    Lp.coeFn_smul (w : ℂ) ((c : HardySpace) : L2T),
    Lp.coeFn_sub (Lp.multiplicationOperator θ ((hardyBasis 0 : HardySpace) : L2T))
      ((toeplitz θ (hardyBasis 0)).diskFunction w • ((hardyBasis 0 : HardySpace) : L2T)),
    Lp.multiplicationOperator_ae θ ((hardyBasis 0 : HardySpace) : L2T),
    Lp.coeFn_smul ((toeplitz θ (hardyBasis 0)).diskFunction w) ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t hL1 hL2 hL3 hR1 hR2 hR3 h0
  have ht := congrFun (congrArg (fun g : L2T ↦ (g : UnitAddCircle → ℂ)) h) t
  rw [hL1, Pi.sub_apply, hL2, hL3, Pi.smul_apply, smul_eq_mul, hR1, Pi.sub_apply, hR2,
    smul_eq_mul, hR3, Pi.smul_apply, smul_eq_mul, coe_hardyBasis, AddCircle.coe_fourierBasis,
    Nat.cast_zero, h0, AddCircle.fourier_zero, mul_one, mul_one] at ht
  have hfc : (AddCircle.toCircle t : ℂ) = AddCircle.fourier (T := 1) 1 t := by
    rw [AddCircle.fourier_apply, one_zsmul]
  rw [hfc, eq_div_iff (fourier_one_sub_ne_zero w t), ← ht]
  ring

/-- Disk function of the conjugate reproducing kernel $C_\theta k_w^\theta$:
for $z \in B(0, 1) \setminus \{w\}$,
$F_{C_\theta k_w^\theta}(z) = (F_\theta(z) - F_\theta(w)) / (z - w)$. -/
theorem diskFunction_modelSpaceConjugation_reproducingKernel
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzw : z ≠ w) :
    ((modelSpaceConjugation hθ
        ⟨modelSpaceKernel θ w, modelSpaceKernel_mem_modelSpace hθ w⟩ : modelSpace θ) :
        HardySpace).diskFunction z =
      ((toeplitz θ (hardyBasis 0)).diskFunction z -
          (toeplitz θ (hardyBasis 0)).diskFunction w) / (z - w) := by
  have h := diskFunction_eq_div_sub_of_hardyShift_sub_smul_eq hz hzw
    (hardyShift_sub_smul_modelSpaceConjugation_reproducingKernel hθ w)
  rw [h, diskFunction_sub_apply _ _ (mem_ball_zero_iff.mp hz), HardySpace.diskFunction_smul,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

end ReproducingKernelsAndConjugation

/-! ### Explicit model spaces and non-vacuity witnesses -/

section ExplicitModelSpacesAndWitnesses

/-- The model space associated to the constant inner multiplier `1` is trivial. -/
@[simp]
theorem modelSpace_one :
    modelSpace (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = ⊥ := by
  rw [modelSpace_def, show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
    toeplitz_algebraMap, one_smul]
  have htop : LinearMap.range
      ((ContinuousLinearMap.id ℂ HardySpace : HardySpace →L[ℂ] HardySpace) :
        HardySpace →ₗ[ℂ] HardySpace) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
  rw [htop, Submodule.top_orthogonal_eq_bot]

/-- The model space associated to a unimodular constant multiplier $u \cdot 1$ is trivial. -/
theorem modelSpace_const_circle (u : Circle) :
    modelSpace ((u : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) = ⊥ := by
  rw [modelSpace_def, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  rw [Submodule.mem_bot]
  have h1 : (u : ℂ) • (1 : LinfT) = algebraMap ℂ LinfT (u : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
  have hmem : f ∈ LinearMap.range
      (toeplitz ((u : ℂ) • (1 : LinfT)) : HardySpace →ₗ[ℂ] HardySpace) := by
    refine ⟨((u : ℂ)⁻¹) • f, ?_⟩
    rw [ContinuousLinearMap.coe_coe, h1, toeplitz_algebraMap, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]
  exact inner_self_eq_zero.mp (hf f hmem)

/-- The model space associated to the zero symbol is the entire Hardy space. -/
@[simp]
theorem modelSpace_zero :
    modelSpace (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = ⊤ := by
  rw [modelSpace_def, map_zero]
  change (LinearMap.range (0 : HardySpace →ₗ[ℂ] HardySpace))ᗮ = ⊤
  rw [LinearMap.range_zero, Submodule.bot_orthogonal_eq_top]

/-- The model space of the monomial inner multiplier $e_n$ ($n \in \mathbb{N}$) is the
$n$-dimensional span $\mathrm{span}\{e_0, \dots, e_{n-1}\}$. -/
theorem modelSpace_fourierLp_natCast (n : ℕ) :
    modelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) =
      Submodule.span ℂ (Set.range (fun k : Fin n ↦ hardyBasis (k : ℕ))) := by
  let S := Submodule.span ℂ (Set.range (fun k : Fin n ↦ hardyBasis (k : ℕ)))
  have hmem_iff (f : HardySpace) :
      f ∈ modelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) ↔
        ∀ j : ℕ, n ≤ j → hardyBasis.repr f j = 0 := by
    rw [mem_modelSpace_iff]
    constructor
    · intro h j hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [HilbertBasis.repr_apply_apply, ← toeplitz_fourierLp_natCast_hardyBasis]
      exact h (hardyBasis m)
    · intro h g
      refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
        (fun x hx ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) g
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨m, rfl⟩ := hy
        rw [toeplitz_fourierLp_natCast_hardyBasis, ← HilbertBasis.repr_apply_apply]
        exact h (n + m) (Nat.le_add_right n m)
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, inner_add_left, hx, hy, add_zero]
      | smul c _ _ hx => rw [map_smul, inner_smul_left, hx, mul_zero]
  refine le_antisymm ?_ ?_
  · intro f hf
    have hcoeff := (hmem_iff f).mp hf
    let g : HardySpace := ∑ k : Fin n, hardyBasis.repr f (k : ℕ) • hardyBasis (k : ℕ)
    have hg_mem : g ∈ S := Submodule.sum_mem S fun k _ ↦
      Submodule.smul_mem S _ (Submodule.subset_span ⟨k, rfl⟩)
    have hfg : f = g := hardyBasis.repr.injective <| by
      ext j
      rw [map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
      by_cases hj : j < n
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro k _ hkj
          have hk_ne : (k : ℕ) ≠ j := fun h ↦ hkj (Fin.ext h)
          simp [hk_ne]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      · rw [hcoeff j (Nat.le_of_not_lt hj), eq_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk_ne : (k : ℕ) ≠ j := fun h ↦ hj (h ▸ k.isLt)
        simp [hk_ne]
    exact hfg ▸ hg_mem
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, hmem_iff]
    intro j hj
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (by omega)]

/-- The model space of $e_n$ ($n \in \mathbb{N}$) has complex dimension $n$. -/
theorem finrank_modelSpace_fourierLp_natCast (n : ℕ) :
    Module.finrank ℂ (modelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ))) = n := by
  rw [modelSpace_fourierLp_natCast]
  have hli : LinearIndependent ℂ (fun k : Fin n ↦ hardyBasis (k : ℕ)) :=
    (hardyBasis.orthonormal.comp (fun k : Fin n ↦ (k : ℕ)) Fin.val_injective).linearIndependent
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- For every inner multiplier $\theta$, `Hardy.modelSpace θ` is a proper subspace of
`TauCeti.HardySpace`. -/
theorem modelSpace_ne_top
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    modelSpace θ ≠ ⊤ := by
  intro htop
  have hmem : toeplitz θ (hardyBasis 0) ∈ modelSpace θ := htop ▸ Submodule.mem_top
  have h0 : ⟪toeplitz θ (hardyBasis 0), toeplitz θ (hardyBasis 0)⟫_ℂ = 0 :=
    (mem_modelSpace_iff θ _).mp hmem (hardyBasis 0)
  have hnorm := inner_self_eq_zero.mp h0
  have h1 : ‖toeplitz θ (hardyBasis 0)‖ = 1 := by
    rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ, hardyBasis.orthonormal.1 0]
  rw [hnorm, norm_zero] at h1
  exact zero_ne_one h1

/-- Positive witness: `hardyBasis 0` is a nonzero element of
`Hardy.modelSpace (fourierLp ∞ 1)`. -/
theorem exists_ne_zero_mem_modelSpace_fourierLp_one :
    ∃ f : HardySpace, f ≠ 0 ∧ f ∈ modelSpace (AddCircle.fourierLp (T := 1) ∞ 1) := by
  refine ⟨hardyBasis 0, ?_, ?_⟩
  · intro h0
    have h1 := hardyBasis.orthonormal.1 0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, modelSpace_fourierLp_natCast 1]
    exact Submodule.subset_span ⟨⟨0, zero_lt_one⟩, rfl⟩

/-- Negative witness: `hardyBasis n` does not belong to `Hardy.modelSpace (fourierLp ∞ n)`. -/
theorem not_hardyBasis_mem_modelSpace_fourierLp_natCast (n : ℕ) :
    hardyBasis n ∉ modelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) := by
  intro hmem
  have h0 := (mem_modelSpace_iff (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) (hardyBasis n)).mp hmem
    (hardyBasis 0)
  rw [toeplitz_fourierLp_natCast_hardyBasis, add_zero,
    inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 n)] at h0
  exact one_ne_zero h0

end ExplicitModelSpacesAndWitnesses

/-! ### Compressed shift on a model space -/

section ModelShift

/-- The compressed shift $S_\theta = P_{K_\theta} S|_{K_\theta}$ on `Hardy.modelSpace θ`. -/
def modelShift (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSpace θ →L[ℂ] modelSpace θ :=
  (modelSpace θ).orthogonalProjectionOnto ∘L hardyShift ∘L (modelSpace θ).subtypeL

/-- Explicit definitional equation for `Hardy.modelShift`. -/
theorem modelShift_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelShift θ =
      (modelSpace θ).orthogonalProjectionOnto ∘L hardyShift ∘L (modelSpace θ).subtypeL :=
  (rfl)

/-- Coercing `Hardy.modelShift θ f` back into `TauCeti.HardySpace` applies the orthogonal
projection onto `Hardy.modelSpace θ` to $S f$. -/
theorem coe_modelShift_apply
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : modelSpace θ) :
    ((modelShift θ f : modelSpace θ) : HardySpace) =
      (modelSpace θ).starProjection (hardyShift (f : HardySpace)) := by
  simp only [modelShift_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- Pairing a model-space vector against `Hardy.modelShift θ g` is the ambient pairing against
$S g$. -/
theorem inner_modelShift
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f g : modelSpace θ) :
    ⟪f, modelShift θ g⟫_ℂ = ⟪(f : HardySpace), hardyShift (g : HardySpace)⟫_ℂ := by
  change ⟪(f : HardySpace), ((modelShift θ g : modelSpace θ) : HardySpace)⟫_ℂ = _
  rw [coe_modelShift_apply]
  have h0 : ⟪(f : HardySpace),
      hardyShift (g : HardySpace) - (modelSpace θ).starProjection (hardyShift (g : HardySpace))⟫_ℂ =
      0 :=
    inner_eq_zero_symm.mp
      (Submodule.starProjection_inner_eq_zero (hardyShift (g : HardySpace)) f f.property)
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

/-- For $\theta \in H^\infty(\mathbb{T})$, the adjoint of `Hardy.modelShift θ` is the restriction
of the backward shift $S^\dagger$ to `Hardy.modelSpace θ`. -/
theorem adjoint_modelShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra) :
    ContinuousLinearMap.adjoint (modelShift θ) =
      (ContinuousLinearMap.adjoint hardyShift).restrict
        (fun _ hf ↦ adjoint_hardyShift_mapsTo_modelSpace hθ hf) := by
  let hinv : ∀ x ∈ modelSpace θ, ContinuousLinearMap.adjoint hardyShift x ∈ modelSpace θ :=
    fun _ hf ↦ adjoint_hardyShift_mapsTo_modelSpace hθ hf
  refine ((ContinuousLinearMap.eq_adjoint_iff
      ((ContinuousLinearMap.adjoint hardyShift).restrict hinv) (modelShift θ)).mpr
        fun f g ↦ ?_).symm
  change ⟪(((ContinuousLinearMap.adjoint hardyShift).restrict hinv f : modelSpace θ) :
      HardySpace), (g : HardySpace)⟫_ℂ =
    ⟪f, modelShift θ g⟫_ℂ
  rw [ContinuousLinearMap.coe_restrict_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_modelShift]

/-- Applying the adjoint of `Hardy.modelShift θ` ($\theta \in H^\infty(\mathbb{T})$) applies
$S^\dagger$ directly inside `Hardy.modelSpace θ`. -/
theorem adjoint_modelShift_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (f : modelSpace θ) :
    ContinuousLinearMap.adjoint (modelShift θ) f =
      ⟨ContinuousLinearMap.adjoint hardyShift (f : HardySpace),
        adjoint_hardyShift_mapsTo_modelSpace hθ f.property⟩ := by
  rw [adjoint_modelShift hθ]
  exact Subtype.ext (ContinuousLinearMap.coe_restrict_apply _ _)

/-- In `TauCeti.HardySpace`, the adjoint of `Hardy.modelShift θ` agrees with $S^\dagger$. -/
theorem coe_adjoint_modelShift_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (f : modelSpace θ) :
    ((ContinuousLinearMap.adjoint (modelShift θ) f : modelSpace θ) : HardySpace) =
      ContinuousLinearMap.adjoint hardyShift (f : HardySpace) := by
  rw [adjoint_modelShift_apply hθ]

/-- The compressed shift `Hardy.modelShift θ` is a contraction. -/
theorem opNorm_modelShift_le (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖modelShift θ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← Submodule.norm_coe, coe_modelShift_apply]
  calc ‖(modelSpace θ).starProjection (hardyShift (f : HardySpace))‖
      ≤ ‖hardyShift (f : HardySpace)‖ := Submodule.norm_starProjection_apply_le _ _
    _ = ‖(f : HardySpace)‖ := norm_hardyShift_apply _
    _ = ‖f‖ := Submodule.norm_coe f

/-- Conjugation intertwines $S_\theta^\dagger$ and $S_\theta$:
$C_\theta (S_\theta^\dagger (C_\theta f)) = S_\theta f$. -/
theorem modelSpaceConjugation_adjoint_modelShift_modelSpaceConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : modelSpace θ) :
    modelSpaceConjugation hθ
        (ContinuousLinearMap.adjoint (modelShift θ) (modelSpaceConjugation hθ f)) =
      modelShift θ f := by
  refine ext_inner_left ℂ fun g ↦ ?_
  calc ⟪g, modelSpaceConjugation hθ
          (ContinuousLinearMap.adjoint (modelShift θ) (modelSpaceConjugation hθ f))⟫_ℂ
      = ⟪modelSpaceConjugation hθ (modelSpaceConjugation hθ g),
          modelSpaceConjugation hθ
            (ContinuousLinearMap.adjoint (modelShift θ) (modelSpaceConjugation hθ f))⟫_ℂ := by
          rw [modelSpaceConjugation_modelSpaceConjugation]
    _ = starRingEnd ℂ ⟪modelSpaceConjugation hθ g,
          ContinuousLinearMap.adjoint (modelShift θ) (modelSpaceConjugation hθ f)⟫_ℂ :=
          inner_modelSpaceConjugation hθ _ _
    _ = starRingEnd ℂ
          ⟪modelShift θ (modelSpaceConjugation hθ g), modelSpaceConjugation hθ f⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪modelSpaceConjugation hθ f, modelShift θ (modelSpaceConjugation hθ g)⟫_ℂ :=
          inner_conj_symm _ _
    _ = ⟪((modelSpaceConjugation hθ f : modelSpace θ) : HardySpace),
          hardyShift ((modelSpaceConjugation hθ g : modelSpace θ) : HardySpace)⟫_ℂ :=
          inner_modelShift θ (modelSpaceConjugation hθ f) (modelSpaceConjugation hθ g)
    _ = ⟪g, modelShift θ f⟫_ℂ := by
          rw [inner_modelShift θ g f]
          change ⟪(((modelSpaceConjugation hθ f : modelSpace θ) : HardySpace) : L2T),
              ((hardyShift ((modelSpaceConjugation hθ g : modelSpace θ) : HardySpace) :
                HardySpace) : L2T)⟫_ℂ =
            ⟪((g : HardySpace) : L2T), ((hardyShift (f : HardySpace) : HardySpace) : L2T)⟫_ℂ
          rw [L2.inner_def, L2.inner_def, coe_hardyShift_apply, coe_hardyShift_apply,
            coe_modelSpaceConjugation_apply hθ f, coe_modelSpaceConjugation_apply hθ g]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_fourierLp_smul 1
              ((θ * AddCircle.fourierLp (T := 1) ∞ (-1)) • star ((g : HardySpace) : L2T)),
            Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1))
              (star ((g : HardySpace) : L2T)),
            Lp.coeFn_lpSMul (r := 2) (θ * AddCircle.fourierLp (T := 1) ∞ (-1))
              (star ((f : HardySpace) : L2T)),
            coeFn_fourierLp_smul 1 ((f : HardySpace) : L2T),
            Lp.coeFn_mul θ (AddCircle.fourierLp (T :=
                1) ∞ (-1)), AddCircle.coeFn_fourierLp (T := 1) ∞ (-1),
            Lp.coeFn_star ((g : HardySpace) : L2T), Lp.coeFn_star ((f : HardySpace) : L2T),
            hθ.ae_norm_eq_one] with t hSg hCg hCf hSf hmul hfour hsg hsf hθ1
          rw [hSg, hCg, hCf, hSf, Pi.smul_apply', Pi.smul_apply', hmul, Pi.mul_apply, hfour,
            hsg, hsf, Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul,
            RCLike.inner_apply, RCLike.inner_apply]
          have hθsq : starRingEnd ℂ (θ t) * θ t = 1 := by
            simpa [RCLike.star_def] using star_mul_eq_one_of_norm_eq_one hθ1
          have hfmul : starRingEnd ℂ (AddCircle.fourier (T :=
              1) (-1) t) = AddCircle.fourier (T := 1) 1 t := by
            rw [AddCircle.fourier_neg, Complex.conj_conj]
          simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          calc (AddCircle.fourier (T := 1) 1 t *
                  (θ t * AddCircle.fourier (T :=
                      1) (-1) t * starRingEnd ℂ (((g : HardySpace) : L2T) t))) *
                (starRingEnd ℂ (θ t) * starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) *
                  ((f : HardySpace) : L2T) t)
              = (starRingEnd ℂ (θ t) * θ t) * starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) *
                  (AddCircle.fourier (T := 1) 1 t * AddCircle.fourier (T := 1) (-1) t) *
                  (((f : HardySpace) : L2T) t * starRingEnd ℂ (((g : HardySpace) : L2T) t)) := by
                  ring
            _ = AddCircle.fourier (T := 1) 1 t * ((f : HardySpace) : L2T) t *
                  starRingEnd ℂ (((g : HardySpace) : L2T) t) := by
                  rw [hθsq, hfmul, fourier_one_mul_neg_one, one_mul, mul_one]; ring

/-- Conjugation intertwines $S_\theta$ and $S_\theta^\dagger$:
$C_\theta (S_\theta (C_\theta f)) = S_\theta^\dagger f$. -/
theorem modelSpaceConjugation_modelShift_modelSpaceConjugation
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : modelSpace θ) :
    modelSpaceConjugation hθ (modelShift θ (modelSpaceConjugation hθ f)) =
      ContinuousLinearMap.adjoint (modelShift θ) f := by
  calc modelSpaceConjugation hθ (modelShift θ (modelSpaceConjugation hθ f))
      = modelSpaceConjugation hθ (modelSpaceConjugation hθ
          (ContinuousLinearMap.adjoint (modelShift θ)
            (modelSpaceConjugation hθ (modelSpaceConjugation hθ f)))) := by
          rw [modelSpaceConjugation_adjoint_modelShift_modelSpaceConjugation hθ]
    _ = ContinuousLinearMap.adjoint (modelShift θ) f := by
          rw [modelSpaceConjugation_modelSpaceConjugation,
            modelSpaceConjugation_modelSpaceConjugation]

end ModelShift

end Hardy
