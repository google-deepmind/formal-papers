module

public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Restricted Additive Schwarz Preconditioning and Weighted Operator Norms

Abstract Petrov–Galerkin sesquilinear theory, matrix expanded-transfer algebra, nodal coordinate
equivalence, and Hermitian positive-definite weighted operator norm theory for Restricted Additive
Schwarz (RAS) domain-decomposition preconditioners over `RCLike` scalar fields and commutative
rings.

## Main declarations

- **Variational sesquilinear RAS (Part 1)**: `LinearMap.ConjDual`, `LinearMap.sesqToConjDual`,
  `LinearMap.conjDualPullback`, `LinearMap.rasPrecondInv`, `LinearMap.IsSesqSchwarzOp`,
  `LinearMap.isSesqSchwarzOp_of_equiv`, `LinearMap.eq_of_isSesqSchwarzOp`,
  `LinearMap.existsUnique_isSesqSchwarzOp`, `LinearMap.rasPrecondInv_comp_sesqToConjDual`,
  `LinearMap.exists_rasPrecondInv_ne_sum_comp_schwarz`, `LinearMap.rasIterStep`,
  `LinearMap.rasIterStep_sub_eq`, `LinearMap.rasIterStep_eq_add_sum_local`,
  `LinearMap.rasIterStep_eq_add_sum_of_local_var`.
- **Matrix RAS, expanded transfer, and nodal basis bridge (Part 2)**:
  `Matrix.rasMatrixPrecondInv`, `Matrix.rasMatrixStep`, `Matrix.rasErrorMatrix`,
  `Matrix.rasRowProlong`, `Matrix.rasColRestrict`, `Matrix.rasColProj`,
  `Matrix.rasExpandedTransfer`, `Matrix.rasRowProlong_mul_rasColRestrict`,
  `Matrix.rasRowProlong_mul_rasColProj`, `Matrix.rasErrorMatrix_eq_sum_of_pou`,
  `Matrix.rasErrorMatrix_eq_rasRowProlong_mul_of_pou`,
  `Matrix.rasErrorMatrix_mul_rasRowProlong_of_pou`,
  `Matrix.rasExpandedTransfer_mul_rasColRestrict_mul_rasRowProlong_of_pou`,
  `Matrix.pow_rasErrorMatrix_mul_rasRowProlong_of_pou`,
  `Matrix.pow_rasErrorMatrix_eq_expanded_of_pou`,
  `Matrix.pow_rasErrorMatrix_eq_expanded_of_pou_of_one_le`,
  `Matrix.sesqStiffness`, `Matrix.sesqLoadVec`, `Matrix.sesqConjDualEquiv`,
  `Matrix.repr_rasIterStep_eq_rasMatrixStep`.
- **Weighted operator norm and eigenvalue characterization (Part 3)**:
  `Matrix.weightedOpNorm`, `Matrix.energyNorm_toEuclideanLin_le_weightedOpNorm`,
  `Matrix.weightedOpNorm_mul_le`, `Matrix.weightedOpNorm_pow_le`,
  `Matrix.weightedOpNorm_pow_rasErrorMatrix_le_of_pou`, `Matrix.exists_unit_energyNorm_attains`,
  `Matrix.isGreatest_energyNorm_unit_sphere`, `Matrix.weightedOpNorm_eq_sSup_div`,
  `Matrix.sqrt_conj_inv_mul_conjTranspose_mul_mul`, `Matrix.spectrum_inv_mul_conjTranspose_mul_mul`,
  `Matrix.mem_spectrum_inv_mul_conjTranspose_mul_mul_nonneg`,
  `Matrix.isGreatest_spectrum_weightedOpNorm_sq`,
  `Matrix.weightedOpNorm_eq_sqrt_sSup_spectrum`,
  `Matrix.weightedOpNorm_eq_sqrt_eigenvalues₀`,
  `Matrix.weightedOpNorm_pow_eq_sqrt_sSup_spectrum`,
  `Matrix.exists_weightedOpNorm_transient_growth_complex_fin_two`,
  `Matrix.exists_overlapping_ras_pou_complex_fin_three`.

## References

* Shihua Gong, Martin J. Gander, Ivan G. Graham, Euan A. Spence, *A variational interpretation
  of Restricted Additive Schwarz with impedance transmission condition for the Helmholtz
  problem*, arXiv:2103.11379 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Variational Restricted Additive Schwarz in Sesquilinear Form -/

namespace LinearMap

section ConjDualBasic
variable (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The `𝕜`-module of conjugate-linear functionals `V →ₗ⋆[𝕜] 𝕜` on a `𝕜`-module `V`. -/
abbrev ConjDual : Type _ := V →ₗ⋆[𝕜] 𝕜

end ConjDualBasic

section SesqPullback
variable {𝕜 V W : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- The **sesquilinear Galerkin / Riesz operator** `V →ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜)` sending `u` to `v ↦ a u v`
for a sesquilinear form `a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜` (linear in the first slot, conjugate-linear in the
second). -/
def sesqToConjDual (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) : V →ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜) := a

/-- Definitional expansion of `LinearMap.sesqToConjDual`. -/
theorem sesqToConjDual_def (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) : sesqToConjDual a = a := rfl

@[simp, grind =] theorem sesqToConjDual_apply (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (u v : V) :
    sesqToConjDual a u v = a u v := rfl

@[simp, grind =] theorem sesqToConjDual_zero :
    sesqToConjDual (0 : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) = 0 := rfl

/-- **Conjugate-dual restriction (pullback)** `(V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] (W →ₗ⋆[𝕜] 𝕜)` along a linear
prolongation `R_ext : W →ₗ[𝕜] V`, sending `F` to `w ↦ F (R_ext w)`. -/
def conjDualPullback (R_ext : W →ₗ[𝕜] V) : (V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] (W →ₗ⋆[𝕜] 𝕜) where
  toFun F := F.comp R_ext
  map_add' F₁ F₂ := by ext w; simp
  map_smul' c F := by ext w; simp

/-- Definitional expansion of `LinearMap.conjDualPullback`. -/
theorem conjDualPullback_def (R_ext : W →ₗ[𝕜] V) (F : V →ₗ⋆[𝕜] 𝕜) :
    conjDualPullback R_ext F = F.comp R_ext := rfl

@[simp, grind =] theorem conjDualPullback_apply (R_ext : W →ₗ[𝕜] V) (F : V →ₗ⋆[𝕜] 𝕜) (w : W) :
    conjDualPullback R_ext F w = F (R_ext w) := rfl

@[simp, grind =] theorem conjDualPullback_id :
    conjDualPullback (LinearMap.id : V →ₗ[𝕜] V) = LinearMap.id := by
  ext F v; rfl

@[simp, grind =] theorem conjDualPullback_zero :
    conjDualPullback (0 : W →ₗ[𝕜] V) = 0 := by
  ext F w; simp

/-- Contravariant functoriality of `LinearMap.conjDualPullback` under composition. -/
theorem conjDualPullback_comp {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (R₁ : W →ₗ[𝕜] V) (R₂ : U →ₗ[𝕜] W) :
    conjDualPullback (R₁.comp R₂) = (conjDualPullback R₂).comp (conjDualPullback R₁) := by
  ext F u; rfl

end SesqPullback

section VariationalRAS
variable {ι 𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module 𝕜 (W i)]

/-- Variational characterization of **local Petrov–Galerkin / Schwarz operators**
`Q : ∀ i, V →ₗ[𝕜] W i` for sesquilinear forms `a` and `b i`:
`b i (Q i u) w = a u (R_ext i w)` for all `i`, `u`, and `w`. -/
def IsSesqSchwarzOp (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (R_ext : ∀ i, W i →ₗ[𝕜] V)
    (b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜) (Q : ∀ i, V →ₗ[𝕜] W i) : Prop :=
  ∀ i u w, b i (Q i u) w = a u (R_ext i w)

/-- Definitional expansion of `LinearMap.IsSesqSchwarzOp`. -/
theorem isSesqSchwarzOp_def (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (R_ext : ∀ i, W i →ₗ[𝕜] V)
    (b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜) (Q : ∀ i, V →ₗ[𝕜] W i) :
    IsSesqSchwarzOp a R_ext b Q ↔ ∀ i u w, b i (Q i u) w = a u (R_ext i w) := Iff.rfl

@[simp, grind =] theorem isSesqSchwarzOp_iff (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (R_ext : ∀ i, W i →ₗ[𝕜] V)
    (b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜) (Q : ∀ i, V →ₗ[𝕜] W i) :
    IsSesqSchwarzOp a R_ext b Q ↔ ∀ i u w, b i (Q i u) w = a u (R_ext i w) := Iff.rfl

/-- Explicit formula for the local Schwarz operators when each `sesqToConjDual (b i)` is represented
by a linear isomorphism `e_loc i : W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜)`. -/
theorem isSesqSchwarzOp_of_equiv (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (R_ext : ∀ i, W i →ₗ[𝕜] V)
    (b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜) (e_loc : ∀ i, W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜))
    (he : ∀ i w₁ w₂, e_loc i w₁ w₂ = b i w₁ w₂) :
    IsSesqSchwarzOp a R_ext b
      (fun i ↦ (e_loc i).symm.toLinearMap ∘ₗ conjDualPullback (R_ext i) ∘ₗ sesqToConjDual a) := by
  intro i u w
  rw [← he i]
  simp only [coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.apply_symm_apply,
    conjDualPullback_apply, sesqToConjDual_apply]

/-- Uniqueness of the local Schwarz operator family when each `b i` is represented by a linear
isomorphism `e_loc i : W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜)`. -/
theorem eq_of_isSesqSchwarzOp {a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {R_ext : ∀ i, W i →ₗ[𝕜] V}
    {b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜} (e_loc : ∀ i, W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜))
    (he : ∀ i w₁ w₂, e_loc i w₁ w₂ = b i w₁ w₂) {Q : ∀ i, V →ₗ[𝕜] W i}
    (hQ : IsSesqSchwarzOp a R_ext b Q) :
    Q = fun i ↦ (e_loc i).symm.toLinearMap ∘ₗ conjDualPullback (R_ext i) ∘ₗ sesqToConjDual a := by
  funext i; ext u
  apply (e_loc i).injective
  ext w
  rw [he i, hQ i u w]
  simp only [coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.apply_symm_apply,
    conjDualPullback_apply, sesqToConjDual_apply]

/-- Existence and uniqueness of the variational local Schwarz operator family `Q` when each `b i`
is represented by `e_loc i : W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜)`. -/
theorem existsUnique_isSesqSchwarzOp (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (R_ext : ∀ i, W i →ₗ[𝕜] V)
    (b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜) (e_loc : ∀ i, W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜))
    (he : ∀ i w₁ w₂, e_loc i w₁ w₂ = b i w₁ w₂) :
    ∃! Q : ∀ i, V →ₗ[𝕜] W i, IsSesqSchwarzOp a R_ext b Q :=
  ⟨fun i ↦ (e_loc i).symm.toLinearMap ∘ₗ conjDualPullback (R_ext i) ∘ₗ sesqToConjDual a,
    isSesqSchwarzOp_of_equiv a R_ext b e_loc he, fun _ hQ ↦ eq_of_isSesqSchwarzOp e_loc he hQ⟩

section FintypeRAS
variable [Fintype ι]

/-- The **variational Restricted Additive Schwarz (RAS) preconditioner**
`B_RAS⁻¹ : (V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] V` built from unweighted restrictions `conjDualPullback (R_ext i)`,
local solvers `A_loc_inv i`, and partition-of-unity-weighted prolongations `R_wt i`. -/
def rasPrecondInv (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V)
    (A_loc_inv : ∀ i, (W i →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] W i) : (V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] V :=
  ∑ i, (R_wt i).comp ((A_loc_inv i).comp (conjDualPullback (R_ext i)))

/-- Definitional expansion of `LinearMap.rasPrecondInv`. -/
theorem rasPrecondInv_def (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V)
    (A_loc_inv : ∀ i, (W i →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] W i) :
    rasPrecondInv R_ext R_wt A_loc_inv =
      ∑ i, (R_wt i).comp ((A_loc_inv i).comp (conjDualPullback (R_ext i))) := rfl

@[simp, grind =] theorem rasPrecondInv_apply (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V)
    (A_loc_inv : ∀ i, (W i →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] W i) (F : V →ₗ⋆[𝕜] 𝕜) :
    rasPrecondInv R_ext R_wt A_loc_inv F =
      ∑ i, R_wt i (A_loc_inv i (conjDualPullback (R_ext i) F)) := by
  simp [rasPrecondInv_def]

@[simp, grind =] theorem rasPrecondInv_empty [IsEmpty ι] (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V)
    (A_loc_inv : ∀ i, (W i →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] W i) :
    rasPrecondInv R_ext R_wt A_loc_inv = 0 := by
  ext F; simp

/-- **Preconditioned operator factorization**: composing `rasPrecondInv` on the right with
`sesqToConjDual a` equals the weighted sum of local Schwarz operators `∑ i, R_wt i ∘ₗ Q i`. -/
theorem rasPrecondInv_comp_sesqToConjDual (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)
    (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V) (A_loc_inv : ∀ i, (W i →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] W i) :
    (rasPrecondInv R_ext R_wt A_loc_inv).comp (sesqToConjDual a) =
      ∑ i, (R_wt i).comp ((A_loc_inv i).comp ((conjDualPullback (R_ext i)).comp
        (sesqToConjDual a))) := by
  ext u; simp [rasPrecondInv_def]

/-- **Preconditioned stationary / RAS iteration step** `u ↦ u + B_inv (F - A u)` on `V`. -/
def rasIterStep (B_inv : (V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] V) (A : V →ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜))
    (F : V →ₗ⋆[𝕜] 𝕜) (u : V) : V :=
  u + B_inv (F - A u)

/-- Definitional expansion of `LinearMap.rasIterStep`. -/
theorem rasIterStep_def (B_inv : (V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] V) (A : V →ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜))
    (F : V →ₗ⋆[𝕜] 𝕜) (u : V) :
    rasIterStep B_inv A F u = u + B_inv (F - A u) := rfl

/-- **Error-propagation identity**: when `A u_star = F`, the error
`rasIterStep B_inv A F u - u_star` propagates by `LinearMap.id - B_inv ∘ₗ A`. -/
theorem rasIterStep_sub_eq (B_inv : (V →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] V) (A : V →ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜))
    {F : V →ₗ⋆[𝕜] 𝕜} {u_star : V} (hstar : A u_star = F) (u : V) :
    rasIterStep B_inv A F u - u_star =
      ((LinearMap.id : V →ₗ[𝕜] V) - B_inv.comp A) (u - u_star) := by
  have hneg : u_star - u = -(u - u_star) := by abel
  rw [rasIterStep_def, ← hstar, ← map_sub, hneg, map_neg, map_neg, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply]
  abel

/-- **Equivalence with local residual-correction solves**: summing weighted prolongations of
`δ i = A_loc_inv i (conjDualPullback (R_ext i) (F - A u))` reproduces `rasIterStep`. -/
theorem rasIterStep_eq_add_sum_local (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V)
    (A_loc_inv : ∀ i, (W i →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] W i) (A : V →ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜))
    (F : V →ₗ⋆[𝕜] 𝕜) (u : V) {δ : ∀ i, W i}
    (hδ : ∀ i, δ i = A_loc_inv i (conjDualPullback (R_ext i) (F - A u))) :
    u + ∑ i, R_wt i (δ i) = rasIterStep (rasPrecondInv R_ext R_wt A_loc_inv) A F u := by
  rw [rasIterStep_def, rasPrecondInv_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hδ i]

/-- **Variational local residual-correction equivalence**: when each `b i` is represented by
`e_loc i : W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜)` and `δ i` solves the local residual equation
`b i (δ i) w = F (R_ext i w) - a u (R_ext i w)` for all `w`, `u + ∑ i, R_wt i (δ i)` equals
`rasIterStep`. -/
theorem rasIterStep_eq_add_sum_of_local_var (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)
    (R_ext R_wt : ∀ i, W i →ₗ[𝕜] V) (b : ∀ i, W i →ₗ[𝕜] W i →ₗ⋆[𝕜] 𝕜)
    (e_loc : ∀ i, W i ≃ₗ[𝕜] (W i →ₗ⋆[𝕜] 𝕜)) (he : ∀ i w₁ w₂, e_loc i w₁ w₂ = b i w₁ w₂)
    (F : V →ₗ⋆[𝕜] 𝕜) (u : V) {δ : ∀ i, W i}
    (hδ : ∀ i w, b i (δ i) w = F (R_ext i w) - a u (R_ext i w)) :
    u + ∑ i, R_wt i (δ i) =
      rasIterStep (rasPrecondInv R_ext R_wt (fun i ↦ (e_loc i).symm.toLinearMap))
        (sesqToConjDual a) F u := by
  refine rasIterStep_eq_add_sum_local R_ext R_wt (fun i ↦ (e_loc i).symm.toLinearMap)
    (sesqToConjDual a) F u fun i ↦ ?_
  apply (e_loc i).injective
  ext w
  rw [he i, hδ i w]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, conjDualPullback_apply,
    LinearMap.sub_apply, sesqToConjDual_apply]

end FintypeRAS

/-- **Sharp distinction between `rasPrecondInv` and the preconditioned operator**:
when `V = 𝕜` is identified with `V →ₗ⋆[𝕜] 𝕜` via `u ↦ (v ↦ u * star v)` and
`a u v = 2 * u * star v`, `rasPrecondInv` and `∑ i, R_wt i ∘ Q i` disagree at `1`. -/
theorem exists_rasPrecondInv_ne_sum_comp_schwarz :
    ∃ (a : 𝕜 →ₗ[𝕜] 𝕜 →ₗ⋆[𝕜] 𝕜) (R_ext R_wt : Fin 1 → (𝕜 →ₗ[𝕜] 𝕜))
      (A_loc_inv : Fin 1 → (𝕜 →ₗ⋆[𝕜] 𝕜) →ₗ[𝕜] 𝕜) (ι_std : 𝕜 ≃ₗ[𝕜] (𝕜 →ₗ⋆[𝕜] 𝕜)),
      (∀ u v : 𝕜, ι_std u v = u * star v) ∧
      let Q : Fin 1 → (𝕜 →ₗ[𝕜] 𝕜) :=
        fun i ↦ (A_loc_inv i).comp ((conjDualPullback (R_ext i)).comp (sesqToConjDual a))
      (rasPrecondInv R_ext R_wt A_loc_inv).comp ι_std.toLinearMap ≠
        ∑ i, (R_wt i).comp (Q i) := by
  let std : 𝕜 ≃ₗ[𝕜] (𝕜 →ₗ⋆[𝕜] 𝕜) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ u * star v
          map_add' := fun x y ↦ by rw [star_add, mul_add]
          map_smul' := fun c x ↦ by simp [mul_left_comm] }
      map_add' := fun u₁ u₂ ↦ by apply LinearMap.ext; intro v; simp [add_mul]
      map_smul' := fun c u ↦ by apply LinearMap.ext; intro v; simp [mul_assoc]
      invFun := fun F ↦ F 1
      left_inv := fun u ↦ by simp
      right_inv := fun F ↦ by
        apply LinearMap.ext; intro v
        change F 1 * star v = F v
        have hv : F v = F (v • (1 : 𝕜)) := by rw [smul_eq_mul, mul_one]
        rw [hv, F.map_smulₛₗ, RCLike.star_def, smul_eq_mul, mul_comm] }
  let a : 𝕜 →ₗ[𝕜] 𝕜 →ₗ⋆[𝕜] 𝕜 := (2 : 𝕜) • std.toLinearMap
  refine ⟨a, fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id, fun _ ↦ std.symm.toLinearMap, std,
    fun _ _ ↦ rfl, ?_⟩
  intro Q h
  have h1 := LinearMap.congr_fun h 1
  have hlhs : ((rasPrecondInv (fun _ : Fin 1 ↦ LinearMap.id) (fun _ : Fin 1 ↦ LinearMap.id)
      (fun _ : Fin 1 ↦ std.symm.toLinearMap)).comp std.toLinearMap) 1 = (1 : 𝕜) := by
    simp [rasPrecondInv_apply]
  have hrhs : (∑ i : Fin 1, LinearMap.id.comp (Q i)) 1 = (2 : 𝕜) := by
    simp [Q, a, sesqToConjDual_def]
  rw [hlhs, hrhs] at h1
  exact (by norm_num : (1 : 𝕜) ≠ 2) h1

end VariationalRAS

end LinearMap

/-! ### 2. Matrix Restricted Additive Schwarz, Expanded Power Identity, and Nodal Basis Bridge -/

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section StackedBlockDefs
variable {I L R : Type*} {J : L → Type*}

/-- **Stacked row prolongation matrix** `R̃ᵀ : Matrix I (Σ ℓ, J ℓ) R` with `(i, ⟨ℓ, j⟩)`-entry
`R_wt_T ℓ i j`. -/
def rasRowProlong (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R) : Matrix I (Σ ℓ, J ℓ) R :=
  Matrix.of fun i p ↦ R_wt_T p.1 i p.2

/-- Definitional expansion of `Matrix.rasRowProlong`. -/
theorem rasRowProlong_def (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R) :
    rasRowProlong R_wt_T = Matrix.of fun i p ↦ R_wt_T p.1 i p.2 := rfl

@[simp, grind =] theorem rasRowProlong_apply (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (i : I) (p : Σ ℓ, J ℓ) :
    rasRowProlong R_wt_T i p = R_wt_T p.1 i p.2 := rfl

/-- **Stacked column restriction matrix** `R_col : Matrix (Σ ℓ, J ℓ) I R` with `(⟨ℓ, j⟩, i)`-entry
`R_restr ℓ j i`. -/
def rasColRestrict (R_restr : ∀ ℓ, Matrix (J ℓ) I R) : Matrix (Σ ℓ, J ℓ) I R :=
  Matrix.of fun p i ↦ R_restr p.1 p.2 i

/-- Definitional expansion of `Matrix.rasColRestrict`. -/
theorem rasColRestrict_def (R_restr : ∀ ℓ, Matrix (J ℓ) I R) :
    rasColRestrict R_restr = Matrix.of fun p i ↦ R_restr p.1 p.2 i := rfl

@[simp, grind =] theorem rasColRestrict_apply (R_restr : ∀ ℓ, Matrix (J ℓ) I R)
    (p : Σ ℓ, J ℓ) (i : I) :
    rasColRestrict R_restr p i = R_restr p.1 p.2 i := rfl

end StackedBlockDefs

section MatrixStepDefs
variable {I R : Type*} [CommRing R]

section FintypeI
variable [Fintype I]

/-- **Stationary preconditioned / RAS matrix iteration step** `u ↦ u + B_inv *ᵥ (f - A *ᵥ u)`. -/
def rasMatrixStep (B_inv A : Matrix I I R) (f u : I → R) : I → R :=
  u + B_inv *ᵥ (f - A *ᵥ u)

/-- Definitional expansion of `Matrix.rasMatrixStep`. -/
theorem rasMatrixStep_def (B_inv A : Matrix I I R) (f u : I → R) :
    rasMatrixStep B_inv A f u = u + B_inv *ᵥ (f - A *ᵥ u) := rfl

end FintypeI

section DecidableFintypeI
variable [Fintype I] [DecidableEq I]

/-- **Preconditioned error-propagation matrix** `E = 1 - B_inv * A`. -/
def rasErrorMatrix (B_inv A : Matrix I I R) : Matrix I I R :=
  1 - B_inv * A

/-- Definitional expansion of `Matrix.rasErrorMatrix`. -/
theorem rasErrorMatrix_def (B_inv A : Matrix I I R) :
    rasErrorMatrix B_inv A = 1 - B_inv * A := rfl

@[simp, grind =] theorem rasErrorMatrix_zero_left (A : Matrix I I R) :
    rasErrorMatrix (0 : Matrix I I R) A = 1 := by
  simp [rasErrorMatrix_def]

@[simp, grind =] theorem rasErrorMatrix_zero_right (B_inv : Matrix I I R) :
    rasErrorMatrix B_inv (0 : Matrix I I R) = 1 := by
  simp [rasErrorMatrix_def]

/-- Matrix error-propagation step: if `A *ᵥ u_star = f`, then
`rasMatrixStep B_inv A f u - u_star = rasErrorMatrix B_inv A *ᵥ (u - u_star)`. -/
theorem rasMatrixStep_sub_eq (B_inv A : Matrix I I R) {f u_star : I → R}
    (hstar : A *ᵥ u_star = f) (u : I → R) :
    rasMatrixStep B_inv A f u - u_star = rasErrorMatrix B_inv A *ᵥ (u - u_star) := by
  have hsub : u_star - u = -(u - u_star) := by abel
  rw [rasMatrixStep_def, rasErrorMatrix_def, ← hstar, ← mulVec_sub, hsub, mulVec_neg,
    mulVec_neg, mulVec_mulVec, sub_mulVec, one_mulVec]
  abel

end DecidableFintypeI

end MatrixStepDefs

section MatrixRASPrecond
variable {I L R : Type*} {J : L → Type*} [∀ ℓ, Fintype (J ℓ)] [CommRing R]

/-- **Block row-by-column product identity**:
`rasRowProlong R_wt_T * rasColRestrict R_restr = ∑ ℓ, R_wt_T ℓ * R_restr ℓ`. -/
theorem rasRowProlong_mul_rasColRestrict [Fintype L] (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (R_restr : ∀ ℓ, Matrix (J ℓ) I R) :
    rasRowProlong R_wt_T * rasColRestrict R_restr = ∑ ℓ, R_wt_T ℓ * R_restr ℓ := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [Matrix.mul_apply]

/-- Under the discrete partition-of-unity identity `∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1`,
`rasRowProlong R_wt_T * rasColRestrict R_restr = 1`. -/
theorem rasRowProlong_mul_rasColRestrict_eq_one_of_pou [DecidableEq I] [Fintype L]
    {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R} {R_restr : ∀ ℓ, Matrix (J ℓ) I R}
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) :
    rasRowProlong R_wt_T * rasColRestrict R_restr = 1 := by
  rw [rasRowProlong_mul_rasColRestrict, hpou]

section LocalInv
variable [∀ ℓ, DecidableEq (J ℓ)]

/-- The **matrix Restricted Additive Schwarz (RAS) preconditioner**
`B_RAS⁻¹ = ∑ ℓ, R_wt_T ℓ * (A_loc ℓ)⁻¹ * R_restr ℓ`. -/
noncomputable def rasMatrixPrecondInv [Fintype L] (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) (R_restr : ∀ ℓ, Matrix (J ℓ) I R) : Matrix I I R :=
  ∑ ℓ, R_wt_T ℓ * (A_loc ℓ)⁻¹ * R_restr ℓ

/-- Definitional expansion of `Matrix.rasMatrixPrecondInv`. -/
theorem rasMatrixPrecondInv_def [Fintype L] (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) (R_restr : ∀ ℓ, Matrix (J ℓ) I R) :
    rasMatrixPrecondInv R_wt_T A_loc R_restr =
      ∑ ℓ, R_wt_T ℓ * (A_loc ℓ)⁻¹ * R_restr ℓ := rfl

@[simp, grind =] theorem rasMatrixPrecondInv_empty [Fintype L] [IsEmpty L]
    (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R) (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    (R_restr : ∀ ℓ, Matrix (J ℓ) I R) :
    rasMatrixPrecondInv R_wt_T A_loc R_restr = 0 := by
  simp [rasMatrixPrecondInv_def]

/-- **Stacked column local-projection matrix** `Q_col : Matrix (Σ ℓ, J ℓ) I R` with
`(⟨ℓ, j⟩, i)`-entry `((A_loc ℓ)⁻¹ * R_restr ℓ * A) j i`. -/
noncomputable def rasColProj [Fintype I] (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    (R_restr : ∀ ℓ, Matrix (J ℓ) I R) (A : Matrix I I R) : Matrix (Σ ℓ, J ℓ) I R :=
  Matrix.of fun p i ↦ ((A_loc p.1)⁻¹ * R_restr p.1 * A) p.2 i

/-- Definitional expansion of `Matrix.rasColProj`. -/
theorem rasColProj_def [Fintype I] (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    (R_restr : ∀ ℓ, Matrix (J ℓ) I R) (A : Matrix I I R) :
    rasColProj A_loc R_restr A =
      Matrix.of fun p i ↦ ((A_loc p.1)⁻¹ * R_restr p.1 * A) p.2 i := rfl

@[simp, grind =] theorem rasColProj_apply [Fintype I] (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    (R_restr : ∀ ℓ, Matrix (J ℓ) I R) (A : Matrix I I R) (p : Σ ℓ, J ℓ) (i : I) :
    rasColProj A_loc R_restr A p i = ((A_loc p.1)⁻¹ * R_restr p.1 * A) p.2 i := rfl

/-- **Expanded subdomain transfer matrix**
`T = (rasColRestrict R_restr - rasColProj A_loc R_restr A) * rasRowProlong R_wt_T` on `Σ ℓ, J ℓ`. -/
noncomputable def rasExpandedTransfer [Fintype I] (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) (R_restr : ∀ ℓ, Matrix (J ℓ) I R) (A : Matrix I I R) :
    Matrix (Σ ℓ, J ℓ) (Σ ℓ, J ℓ) R :=
  (rasColRestrict R_restr - rasColProj A_loc R_restr A) * rasRowProlong R_wt_T

/-- Definitional expansion of `Matrix.rasExpandedTransfer`. -/
theorem rasExpandedTransfer_def [Fintype I] (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) (R_restr : ∀ ℓ, Matrix (J ℓ) I R) (A : Matrix I I R) :
    rasExpandedTransfer R_wt_T A_loc R_restr A =
      (rasColRestrict R_restr - rasColProj A_loc R_restr A) * rasRowProlong R_wt_T := rfl

/-- **Block factorization of `B_RAS⁻¹ * A`**: `rasRowProlong R_wt_T * rasColProj A_loc R_restr A`
equals `rasMatrixPrecondInv R_wt_T A_loc R_restr * A`. -/
theorem rasRowProlong_mul_rasColProj [Fintype I] [Fintype L] (R_wt_T : ∀ ℓ, Matrix I (J ℓ) R)
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) (R_restr : ∀ ℓ, Matrix (J ℓ) I R) (A : Matrix I I R) :
    rasRowProlong R_wt_T * rasColProj A_loc R_restr A =
      rasMatrixPrecondInv R_wt_T A_loc R_restr * A := by
  rw [rasMatrixPrecondInv_def, Finset.sum_mul]
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hassoc : R_wt_T ℓ * (A_loc ℓ)⁻¹ * R_restr ℓ * A =
      R_wt_T ℓ * ((A_loc ℓ)⁻¹ * R_restr ℓ * A) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  rfl

section ExpandedPower
variable [Fintype I] [DecidableEq I] [Fintype L]

/-- **Subdomain sum decomposition of the RAS error matrix** under a discrete partition of unity. -/
theorem rasErrorMatrix_eq_sum_of_pou {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R}
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) :
    rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A =
      ∑ ℓ, R_wt_T ℓ * (R_restr ℓ - (A_loc ℓ)⁻¹ * R_restr ℓ * A) := by
  rw [rasErrorMatrix_def, ← hpou, rasMatrixPrecondInv_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_sub, Matrix.mul_assoc (R_wt_T ℓ), Matrix.mul_assoc]

/-- **Stacked block factorization of the RAS error matrix** under a discrete partition of unity:
`E = rasRowProlong R_wt_T * (rasColRestrict R_restr - rasColProj A_loc R_restr A)`. -/
theorem rasErrorMatrix_eq_rasRowProlong_mul_of_pou {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R}
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) :
    rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A =
      rasRowProlong R_wt_T * (rasColRestrict R_restr - rasColProj A_loc R_restr A) := by
  rw [Matrix.mul_sub, rasRowProlong_mul_rasColRestrict_eq_one_of_pou hpou,
    rasRowProlong_mul_rasColProj, rasErrorMatrix_def]

/-- **Intertwining identity** `E * rasRowProlong R_wt_T = rasRowProlong R_wt_T * T` under a
discrete partition of unity. -/
theorem rasErrorMatrix_mul_rasRowProlong_of_pou {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R}
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R) {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) :
    rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A * rasRowProlong R_wt_T =
      rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A := by
  rw [rasErrorMatrix_eq_rasRowProlong_mul_of_pou A_loc A hpou, rasExpandedTransfer_def,
    Matrix.mul_assoc]

/-- **Idempotent right-absorption** `T * rasColRestrict R_restr * rasRowProlong R_wt_T = T` under a
discrete partition of unity. -/
theorem rasExpandedTransfer_mul_rasColRestrict_mul_rasRowProlong_of_pou
    {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R} (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) :
    rasExpandedTransfer R_wt_T A_loc R_restr A * rasColRestrict R_restr * rasRowProlong R_wt_T =
      rasExpandedTransfer R_wt_T A_loc R_restr A := by
  rw [rasExpandedTransfer_def, Matrix.mul_assoc _ (rasRowProlong R_wt_T) (rasColRestrict R_restr),
    rasRowProlong_mul_rasColRestrict_eq_one_of_pou hpou, Matrix.mul_one]

/-- **Power intertwining** `E ^ s * rasRowProlong R_wt_T = rasRowProlong R_wt_T * T ^ s` for all
`s : ℕ` under a discrete partition of unity. -/
theorem pow_rasErrorMatrix_mul_rasRowProlong_of_pou [DecidableEq L]
    {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R} (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) (s : ℕ) :
    rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ s * rasRowProlong R_wt_T =
      rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ s := by
  induction s with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      rasErrorMatrix_mul_rasRowProlong_of_pou A_loc A hpou, Matrix.mul_assoc, ← pow_succ']

/-- **Expanded subdomain power identity**
`E ^ s = rasRowProlong R_wt_T * T ^ s * rasColRestrict R_restr` for every `s : ℕ` under a discrete
partition of unity. -/
theorem pow_rasErrorMatrix_eq_expanded_of_pou [DecidableEq L]
    {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R} (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) (s : ℕ) :
    rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ s =
      rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ s *
        rasColRestrict R_restr := by
  cases s with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, rasRowProlong_mul_rasColRestrict_eq_one_of_pou hpou]
  | succ m =>
    have hE := rasErrorMatrix_eq_rasRowProlong_mul_of_pou A_loc A hpou
    calc
      rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ (m + 1)
          = rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ m *
              rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A := pow_succ _ m
      _ = (rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ m *
              rasRowProlong R_wt_T) * (rasColRestrict R_restr - rasColProj A_loc R_restr A) := by
            rw [hE, Matrix.mul_assoc]
      _ = rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ m *
              (rasColRestrict R_restr - rasColProj A_loc R_restr A) *
              (rasRowProlong R_wt_T * rasColRestrict R_restr) := by
            rw [pow_rasErrorMatrix_mul_rasRowProlong_of_pou A_loc A hpou m,
              rasRowProlong_mul_rasColRestrict_eq_one_of_pou hpou, Matrix.mul_one]
      _ = rasRowProlong R_wt_T *
              (rasExpandedTransfer R_wt_T A_loc R_restr A ^ m *
                rasExpandedTransfer R_wt_T A_loc R_restr A) *
              rasColRestrict R_restr := by
            rw [rasExpandedTransfer_def]
            simp only [Matrix.mul_assoc]
      _ = rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ (m + 1) *
              rasColRestrict R_restr := by
            rw [← pow_succ]

/-- Specialization of `Matrix.pow_rasErrorMatrix_eq_expanded_of_pou` to positive step counts
`1 ≤ s`. -/
theorem pow_rasErrorMatrix_eq_expanded_of_pou_of_one_le [DecidableEq L]
    {R_wt_T : ∀ ℓ, Matrix I (J ℓ) R} (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) R)
    {R_restr : ∀ ℓ, Matrix (J ℓ) I R} (A : Matrix I I R)
    (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) {s : ℕ} (_hs : 1 ≤ s) :
    rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ s =
      rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ s *
        rasColRestrict R_restr :=
  pow_rasErrorMatrix_eq_expanded_of_pou A_loc A hpou s

end ExpandedPower

end LocalInv

end MatrixRASPrecond

section NodalBasisBridge
variable {I L 𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The **sesquilinear stiffness matrix** `(A_{a, Φ})_{i, j} = a (Φ j) (Φ i)` associated with a
sesquilinear form `a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜` and an indexed family `Φ : I → V`. -/
def sesqStiffness (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (Φ : I → V) : Matrix I I 𝕜 :=
  Matrix.of fun i j ↦ a (Φ j) (Φ i)

/-- Definitional expansion of `Matrix.sesqStiffness`. -/
theorem sesqStiffness_def (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (Φ : I → V) :
    sesqStiffness a Φ = Matrix.of fun i j ↦ a (Φ j) (Φ i) := rfl

@[simp, grind =] theorem sesqStiffness_apply (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (Φ : I → V) (i j : I) :
    sesqStiffness a Φ i j = a (Φ j) (Φ i) := rfl

/-- The **sesquilinear load vector** `f_i = F (Φ i)` of a conjugate-linear functional
`F : V →ₗ⋆[𝕜] 𝕜` on `Φ : I → V`. -/
def sesqLoadVec (F : V →ₗ⋆[𝕜] 𝕜) (Φ : I → V) : I → 𝕜 :=
  fun i ↦ F (Φ i)

/-- Definitional expansion of `Matrix.sesqLoadVec`. -/
theorem sesqLoadVec_def (F : V →ₗ⋆[𝕜] 𝕜) (Φ : I → V) :
    sesqLoadVec F Φ = fun i ↦ F (Φ i) := rfl

@[simp, grind =] theorem sesqLoadVec_apply (F : V →ₗ⋆[𝕜] 𝕜) (Φ : I → V) (i : I) :
    sesqLoadVec F Φ i = F (Φ i) := rfl

/-- Matrix-vector evaluation of `Matrix.sesqStiffness` on a basis `Φ : Module.Basis I 𝕜 V`:
`(sesqStiffness a Φ *ᵥ Φ.equivFun u) i = a u (Φ i)`. -/
theorem sesqStiffness_mulVec_equivFun [Fintype I] (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)
    (Φ : Module.Basis I 𝕜 V) (u : V) (i : I) :
    (sesqStiffness a Φ *ᵥ Φ.equivFun u) i = a u (Φ i) := by
  conv_rhs => rw [← Φ.sum_equivFun u]
  simp only [mulVec, dotProduct, sesqStiffness_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- Nodal evaluation of `conjDualPullback R_ext F` equals multiplication by the conjugate transpose
`(LinearMap.toMatrix Φ_loc Φ R_ext)ᴴ`. -/
theorem sesqLoadVec_conjDualPullback [Fintype I] {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    {K : Type*} [Fintype K] [DecidableEq K] (Φ : Module.Basis I 𝕜 V) (Φ_loc : Module.Basis K 𝕜 U)
    (R_ext : U →ₗ[𝕜] V) (F : V →ₗ⋆[𝕜] 𝕜) :
    sesqLoadVec (LinearMap.conjDualPullback R_ext F) Φ_loc =
      (LinearMap.toMatrix Φ_loc Φ R_ext)ᴴ *ᵥ sesqLoadVec F Φ := by
  ext k
  simp only [sesqLoadVec_apply, LinearMap.conjDualPullback_apply, mulVec, dotProduct,
    conjTranspose_apply]
  have hRk : R_ext (Φ_loc k) = ∑ i, LinearMap.toMatrix Φ_loc Φ R_ext i k • Φ i := by
    conv_lhs => rw [← Φ.sum_repr (R_ext (Φ_loc k))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.toMatrix_apply]
  rw [hRk, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.map_smulₛₗ, RCLike.star_def, smul_eq_mul]

/-- Linear isomorphism `V ≃ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜)` representing a sesquilinear form `a` whose stiffness
matrix `sesqStiffness a Φ` in a finite basis `Φ` is a unit. -/
noncomputable def sesqConjDualEquiv [Fintype I] [DecidableEq I] {a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜}
    (Φ : Module.Basis I 𝕜 V) (hA : IsUnit (sesqStiffness a Φ)) : V ≃ₗ[𝕜] (V →ₗ⋆[𝕜] 𝕜) :=
  LinearEquiv.ofBijective (LinearMap.sesqToConjDual a) <| by
    have hdet : IsUnit (sesqStiffness a Φ).det := (sesqStiffness a Φ).isUnit_iff_isUnit_det.mp hA
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun F ↦ ?_⟩
    · apply Φ.equivFun.injective
      have hvec : sesqStiffness a Φ *ᵥ Φ.equivFun u₁ = sesqStiffness a Φ *ᵥ Φ.equivFun u₂ := by
        ext i; rw [sesqStiffness_mulVec_equivFun, sesqStiffness_mulVec_equivFun]
        exact DFunLike.congr_fun hu (Φ i)
      have hmul := congr_arg ((sesqStiffness a Φ)⁻¹ *ᵥ ·) hvec
      rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec,
        mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul
    · refine ⟨Φ.equivFun.symm ((sesqStiffness a Φ)⁻¹ *ᵥ sesqLoadVec F Φ), ?_⟩
      ext v
      have hv : v = ∑ i, Φ.equivFun v i • Φ i := (Φ.sum_equivFun v).symm
      rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(LinearMap.sesqToConjDual a _).map_smulₛₗ, F.map_smulₛₗ, LinearMap.sesqToConjDual_apply,
        ← sesqStiffness_mulVec_equivFun, LinearEquiv.apply_symm_apply, mulVec_mulVec,
        mul_nonsing_inv _ hdet, one_mulVec, sesqLoadVec_apply]

@[simp, grind =] theorem sesqConjDualEquiv_apply [Fintype I] [DecidableEq I]
    {a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} (Φ : Module.Basis I 𝕜 V) (hA : IsUnit (sesqStiffness a Φ)) (u v : V) :
    sesqConjDualEquiv Φ hA u v = a u v := rfl

/-- Coordinate representation of `(sesqConjDualEquiv Φ hA).symm F`:
`Φ.equivFun ((sesqConjDualEquiv Φ hA).symm F) = (sesqStiffness a Φ)⁻¹ *ᵥ sesqLoadVec F Φ`. -/
theorem equivFun_sesqConjDualEquiv_symm [Fintype I] [DecidableEq I] {a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜}
    (Φ : Module.Basis I 𝕜 V) (hA : IsUnit (sesqStiffness a Φ)) (F : V →ₗ⋆[𝕜] 𝕜) :
    Φ.equivFun ((sesqConjDualEquiv Φ hA).symm F) = (sesqStiffness a Φ)⁻¹ *ᵥ sesqLoadVec F Φ := by
  have hdet : IsUnit (sesqStiffness a Φ).det := (sesqStiffness a Φ).isUnit_iff_isUnit_det.mp hA
  have heq : sesqStiffness a Φ *ᵥ Φ.equivFun ((sesqConjDualEquiv Φ hA).symm F) =
      sesqLoadVec F Φ := by
    ext i
    rw [sesqStiffness_mulVec_equivFun, ← sesqConjDualEquiv_apply Φ hA,
      LinearEquiv.apply_symm_apply, sesqLoadVec_apply]
  rw [← heq, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- **Nodal basis coordinate equivalence**: the coordinate vector `Φ.equivFun` of the abstract
variational RAS step `LinearMap.rasIterStep` coincides with `Matrix.rasMatrixStep` for the stiffness
matrix `sesqStiffness a Φ`, load vector `sesqLoadVec F Φ`, weighted prolongation matrices
`LinearMap.toMatrix (Φ_loc ℓ) Φ (R_wt ℓ)`, and conjugate-transpose restrictions
`(LinearMap.toMatrix (Φ_loc ℓ) Φ (R_ext ℓ))ᴴ`. -/
theorem repr_rasIterStep_eq_rasMatrixStep [Fintype I] [Fintype L]
    {J : L → Type*} [∀ ℓ, Fintype (J ℓ)] [∀ ℓ, DecidableEq (J ℓ)]
    {W : L → Type*} [∀ ℓ, AddCommGroup (W ℓ)] [∀ ℓ, Module 𝕜 (W ℓ)]
    (a : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (R_ext R_wt : ∀ ℓ, W ℓ →ₗ[𝕜] V)
    (b : ∀ ℓ, W ℓ →ₗ[𝕜] W ℓ →ₗ⋆[𝕜] 𝕜)
    (Φ : Module.Basis I 𝕜 V) (Φ_loc : ∀ ℓ, Module.Basis (J ℓ) 𝕜 (W ℓ))
    (hB_loc : ∀ ℓ, IsUnit (sesqStiffness (b ℓ) (Φ_loc ℓ))) (F : V →ₗ⋆[𝕜] 𝕜) (u : V) :
    Φ.equivFun (LinearMap.rasIterStep
        (LinearMap.rasPrecondInv R_ext R_wt
          (fun ℓ ↦ (sesqConjDualEquiv (Φ_loc ℓ) (hB_loc ℓ)).symm.toLinearMap))
        (LinearMap.sesqToConjDual a) F u) =
      rasMatrixStep
        (rasMatrixPrecondInv (fun ℓ ↦ LinearMap.toMatrix (Φ_loc ℓ) Φ (R_wt ℓ))
          (fun ℓ ↦ sesqStiffness (b ℓ) (Φ_loc ℓ))
          (fun ℓ ↦ (LinearMap.toMatrix (Φ_loc ℓ) Φ (R_ext ℓ))ᴴ))
        (sesqStiffness a Φ) (sesqLoadVec F Φ) (Φ.equivFun u) := by
  classical
  rw [LinearMap.rasIterStep_def, rasMatrixStep_def, map_add, LinearMap.rasPrecondInv_apply,
    map_sum, rasMatrixPrecondInv_def, sum_mulVec]
  congr 1
  have hres : sesqLoadVec (F - LinearMap.sesqToConjDual a u) Φ =
      sesqLoadVec F Φ - sesqStiffness a Φ *ᵥ Φ.equivFun u := by
    ext i
    rw [sesqLoadVec_apply, LinearMap.sub_apply, Pi.sub_apply, sesqLoadVec_apply,
      sesqStiffness_mulVec_equivFun, LinearMap.sesqToConjDual_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hmul_wt : ∀ w : W ℓ, Φ.equivFun (R_wt ℓ w) =
      LinearMap.toMatrix (Φ_loc ℓ) Φ (R_wt ℓ) *ᵥ (Φ_loc ℓ).equivFun w := fun w ↦ by
    ext i
    simpa only [Module.Basis.equivFun_apply] using
      congr_fun (LinearMap.toMatrix_mulVec_repr (Φ_loc ℓ) Φ (R_wt ℓ) w).symm i
  rw [hmul_wt, LinearEquiv.coe_toLinearMap, equivFun_sesqConjDualEquiv_symm (Φ_loc ℓ) (hB_loc ℓ),
    sesqLoadVec_conjDualPullback Φ (Φ_loc ℓ) (R_ext ℓ), hres, mulVec_mulVec, mulVec_mulVec]

end NodalBasisBridge

/-! ### 3. Hermitian Positive-Definite Weighted Operator Norm and Generalized Eigenvalues -/

section WeightedOpNorm
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_cfcSqrt_of_posDef {D : Matrix I I 𝕜} (hD : D.PosDef) :
    IsUnit (CFC.sqrt D) :=
  hD.isStrictlyPositive.isUnit_cfcSqrt D

private lemma sqrt_re_inner_eq_norm_cfcSqrt {D : Matrix I I 𝕜} (hD : D.PosSemidef)
    (v : EuclideanSpace 𝕜 I) :
    Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) = ‖(CFC.sqrt D).toEuclideanLin v‖ := by
  have hS_herm : (CFC.sqrt D).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have hfac : D = (CFC.sqrt D)ᴴ * CFC.sqrt D := by
    rw [hS_herm.eq, CFC.sqrt_mul_sqrt_self D hD.nonneg]
  have hinner : ⟪v, D.toEuclideanLin v⟫_𝕜 =
      ⟪(CFC.sqrt D).toEuclideanLin v, (CFC.sqrt D).toEuclideanLin v⟫_𝕜 := by
    conv_lhs => rw [hfac]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
  rw [hinner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)]

private lemma cfcSqrt_toEuclideanLin_inv_apply {D : Matrix I I 𝕜} (hD : D.PosDef)
    (v : EuclideanSpace 𝕜 I) :
    (CFC.sqrt D)⁻¹.toEuclideanLin ((CFC.sqrt D).toEuclideanLin v) = v ∧
      (CFC.sqrt D).toEuclideanLin ((CFC.sqrt D)⁻¹.toEuclideanLin v) = v := by
  have hdet := (CFC.sqrt D).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hD)
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul _ hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv _ hdet, toLpLin_one, LinearMap.id_apply]⟩

/-- The **`D`-weighted matrix operator norm** `‖M‖_D = ‖D^{1/2} * M * (D^{1/2})⁻¹‖₂` with respect
to the Euclidean (`L²`) matrix operator norm. -/
noncomputable def weightedOpNorm (D M : Matrix I I 𝕜) : ℝ :=
  ‖CFC.sqrt D * M * (CFC.sqrt D)⁻¹‖

/-- Definitional expansion of `Matrix.weightedOpNorm`. -/
theorem weightedOpNorm_def (D M : Matrix I I 𝕜) :
    weightedOpNorm D M = ‖CFC.sqrt D * M * (CFC.sqrt D)⁻¹‖ := rfl

/-- Nonnegativity `0 ≤ weightedOpNorm D M`. -/
theorem weightedOpNorm_nonneg (D M : Matrix I I 𝕜) : 0 ≤ weightedOpNorm D M :=
  norm_nonneg _

@[simp, grind =] theorem weightedOpNorm_zero_right (D : Matrix I I 𝕜) :
    weightedOpNorm D (0 : Matrix I I 𝕜) = 0 := by
  simp [weightedOpNorm_def]

@[simp, grind =] theorem weightedOpNorm_one_left (M : Matrix I I 𝕜) :
    weightedOpNorm (1 : Matrix I I 𝕜) M = ‖M‖ := by
  simp [weightedOpNorm_def, CFC.sqrt_one]

@[simp, grind =] theorem weightedOpNorm_neg (D M : Matrix I I 𝕜) :
    weightedOpNorm D (-M) = weightedOpNorm D M := by
  simp [weightedOpNorm_def]

/-- Scalar homogeneity `weightedOpNorm D (c • M) = ‖c‖ * weightedOpNorm D M`. -/
theorem weightedOpNorm_smul (D : Matrix I I 𝕜) (c : 𝕜) (M : Matrix I I 𝕜) :
    weightedOpNorm D (c • M) = ‖c‖ * weightedOpNorm D M := by
  rw [weightedOpNorm_def, weightedOpNorm_def, Matrix.mul_smul, Matrix.smul_mul, norm_smul]

/-- Triangle inequality for `Matrix.weightedOpNorm`. -/
theorem weightedOpNorm_add_le (D M₁ M₂ : Matrix I I 𝕜) :
    weightedOpNorm D (M₁ + M₂) ≤ weightedOpNorm D M₁ + weightedOpNorm D M₂ := by
  rw [weightedOpNorm_def, Matrix.mul_add, Matrix.add_mul]
  exact norm_add_le _ _

/-- On a nonempty index type, `weightedOpNorm D 1 = 1` when `D.PosDef`. -/
theorem weightedOpNorm_one_right [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef) :
    weightedOpNorm D (1 : Matrix I I 𝕜) = 1 := by
  have hdet := (CFC.sqrt D).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hD)
  rw [weightedOpNorm_def, Matrix.mul_one, mul_nonsing_inv _ hdet, norm_one]

/-- **Fundamental `D`-energy operator bound**: for `D.PosDef`,
`√(Re ⟪M v, D (M v)⟫) ≤ weightedOpNorm D M * √(Re ⟪v, D v⟫)`. -/
theorem energyNorm_toEuclideanLin_le_weightedOpNorm {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    Real.sqrt (RCLike.re ⟪M.toEuclideanLin v, D.toEuclideanLin (M.toEuclideanLin v)⟫_𝕜) ≤
      weightedOpNorm D M * Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) := by
  have hdet := (CFC.sqrt D).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hD)
  rw [sqrt_re_inner_eq_norm_cfcSqrt hD.posSemidef, sqrt_re_inner_eq_norm_cfcSqrt hD.posSemidef,
    weightedOpNorm_def]
  have heq : (CFC.sqrt D).toEuclideanLin (M.toEuclideanLin v) =
      toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt D * M * (CFC.sqrt D)⁻¹)
        ((CFC.sqrt D).toEuclideanLin v) := by
    rw [toEuclideanCLM_apply]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc,
      nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [heq, ← l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **Submultiplicativity** of `Matrix.weightedOpNorm` for `D.PosDef`. -/
theorem weightedOpNorm_mul_le {D : Matrix I I 𝕜} (hD : D.PosDef) (M₁ M₂ : Matrix I I 𝕜) :
    weightedOpNorm D (M₁ * M₂) ≤ weightedOpNorm D M₁ * weightedOpNorm D M₂ := by
  have hdet := (CFC.sqrt D).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hD)
  have hconj : CFC.sqrt D * (M₁ * M₂) * (CFC.sqrt D)⁻¹ =
      (CFC.sqrt D * M₁ * (CFC.sqrt D)⁻¹) * (CFC.sqrt D * M₂ * (CFC.sqrt D)⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt D)⁻¹ (CFC.sqrt D), nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [weightedOpNorm_def, hconj]
  exact l2_opNorm_mul _ _

/-- **Power bound** `weightedOpNorm D (M ^ k) ≤ weightedOpNorm D M ^ k` on a nonempty index type
for `D.PosDef`. -/
theorem weightedOpNorm_pow_le [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) (k : ℕ) :
    weightedOpNorm D (M ^ k) ≤ weightedOpNorm D M ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, weightedOpNorm_one_right hD]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (weightedOpNorm_mul_le hD _ _).trans
      (mul_le_mul_of_nonneg_right ih (weightedOpNorm_nonneg D M))

/-- **Expanded-transfer `D`-weighted norm bound** for powers of the RAS error matrix under a
discrete partition of unity:
`weightedOpNorm D (E ^ s) ≤ ‖D^{1/2} * R̃ᵀ‖ * ‖T ^ s‖ * ‖R_col * (D^{1/2})⁻¹‖`. -/
theorem weightedOpNorm_pow_rasErrorMatrix_le_of_pou {L : Type*} [Fintype L] [DecidableEq L]
    {J : L → Type*} [∀ ℓ, Fintype (J ℓ)] [∀ ℓ, DecidableEq (J ℓ)]
    {D : Matrix I I 𝕜} {R_wt_T : ∀ ℓ, Matrix I (J ℓ) 𝕜}
    (A_loc : ∀ ℓ, Matrix (J ℓ) (J ℓ) 𝕜) {R_restr : ∀ ℓ, Matrix (J ℓ) I 𝕜}
    (A : Matrix I I 𝕜) (hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) (s : ℕ) :
    weightedOpNorm D (rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ s) ≤
      ‖CFC.sqrt D * rasRowProlong R_wt_T‖ *
        ‖rasExpandedTransfer R_wt_T A_loc R_restr A ^ s‖ *
        ‖rasColRestrict R_restr * (CFC.sqrt D)⁻¹‖ := by
  rw [weightedOpNorm_def, pow_rasErrorMatrix_eq_expanded_of_pou A_loc A hpou s]
  have hassoc :
      CFC.sqrt D * (rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ s *
          rasColRestrict R_restr) * (CFC.sqrt D)⁻¹ =
        (CFC.sqrt D * rasRowProlong R_wt_T) *
          rasExpandedTransfer R_wt_T A_loc R_restr A ^ s *
          (rasColRestrict R_restr * (CFC.sqrt D)⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))

/-- **Attainment on the `D`-energy unit sphere**: on `[Nonempty I]` for `D.PosDef`, there exists
`v : EuclideanSpace 𝕜 I` with `√(Re ⟪v, D v⟫) = 1` (hence `v ≠ 0`) and
`√(Re ⟪M v, D (M v)⟫) = weightedOpNorm D M`. -/
theorem exists_unit_energyNorm_attains [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    ∃ v : EuclideanSpace 𝕜 I, v ≠ 0 ∧ Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) = 1 ∧
      Real.sqrt (RCLike.re ⟪M.toEuclideanLin v, D.toEuclideanLin (M.toEuclideanLin v)⟫_𝕜) =
        weightedOpNorm D M := by
  obtain ⟨u, hu_norm, _, hu_att⟩ :=
    exists_unit_eigenvector_conjTranspose_mul_self
      (CFC.sqrt D * M * (CFC.sqrt D)⁻¹)
  let v : EuclideanSpace 𝕜 I := (CFC.sqrt D)⁻¹.toEuclideanLin u
  have hSv : (CFC.sqrt D).toEuclideanLin v = u := (cfcSqrt_toEuclideanLin_inv_apply hD u).2
  have hv_norm : Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) = 1 := by
    rw [sqrt_re_inner_eq_norm_cfcSqrt hD.posSemidef, hSv, hu_norm]
  have hv_ne : v ≠ 0 := by
    intro h0; simp [h0] at hv_norm
  refine ⟨v, hv_ne, hv_norm, ?_⟩
  rw [sqrt_re_inner_eq_norm_cfcSqrt hD.posSemidef, weightedOpNorm_def, ← hu_att]
  congr 1
  simp only [v, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]

/-- **`IsGreatest` attainment on the `D`-unit sphere**
`{√(Re ⟪M v, D (M v)⟫) | √(Re ⟪v, D v⟫) = 1}`. -/
theorem isGreatest_energyNorm_unit_sphere [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    IsGreatest {r : ℝ | ∃ v : EuclideanSpace 𝕜 I,
        Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) = 1 ∧
        r = Real.sqrt (RCLike.re ⟪M.toEuclideanLin v, D.toEuclideanLin (M.toEuclideanLin v)⟫_𝕜)}
      (weightedOpNorm D M) := by
  obtain ⟨v, _, hv1, hv_eq⟩ := exists_unit_energyNorm_attains hD M
  refine ⟨⟨v, hv1, hv_eq.symm⟩, ?_⟩
  rintro r ⟨w, hw1, rfl⟩
  simpa only [hw1, mul_one] using energyNorm_toEuclideanLin_le_weightedOpNorm hD M w

/-- **Rayleigh-quotient supremum characterization**: on `[Nonempty I]` for `D.PosDef`,
`weightedOpNorm D M = sSup {r : ℝ | ∃ v ≠ 0, r = √(Re ⟪M v, D (M v)⟫) / √(Re ⟪v, D v⟫)}`. -/
theorem weightedOpNorm_eq_sSup_div [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    weightedOpNorm D M =
      sSup {r : ℝ | ∃ v : EuclideanSpace 𝕜 I, v ≠ 0 ∧
        r = Real.sqrt (RCLike.re ⟪M.toEuclideanLin v, D.toEuclideanLin (M.toEuclideanLin v)⟫_𝕜) /
          Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜)} := by
  obtain ⟨v₀, hv₀_ne, hv₀_one, hv₀_eq⟩ := exists_unit_energyNorm_attains hD M
  have hub : ∀ v : EuclideanSpace 𝕜 I, v ≠ 0 →
      Real.sqrt (RCLike.re ⟪M.toEuclideanLin v, D.toEuclideanLin (M.toEuclideanLin v)⟫_𝕜) /
        Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) ≤ weightedOpNorm D M := fun v hv_ne ↦ by
    have hv_ne0 : Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) ≠ 0 := by
      rw [sqrt_re_inner_eq_norm_cfcSqrt hD.posSemidef, norm_ne_zero_iff]
      intro h0
      apply hv_ne
      have hinv := congrArg (CFC.sqrt D)⁻¹.toEuclideanLin h0
      rwa [(cfcSqrt_toEuclideanLin_inv_apply hD v).1, map_zero] at hinv
    have hv_pos : 0 < Real.sqrt (RCLike.re ⟪v, D.toEuclideanLin v⟫_𝕜) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) hv_ne0.symm
    exact (div_le_iff₀ hv_pos).mpr (energyNorm_toEuclideanLin_le_weightedOpNorm hD M v)
  apply le_antisymm
  · refine le_csSup ⟨weightedOpNorm D M, ?_⟩ ⟨v₀, hv₀_ne, by rw [hv₀_one, div_one, hv₀_eq]⟩
    rintro r ⟨v, hv_ne, rfl⟩
    exact hub v hv_ne
  · refine csSup_le ⟨weightedOpNorm D M, v₀, hv₀_ne, by rw [hv₀_one, div_one, hv₀_eq]⟩ ?_
    rintro r ⟨v, hv_ne, rfl⟩
    exact hub v hv_ne

/-- **Exact similarity between `D⁻¹ * Mᴴ * D * M` and the Hermitian Gram matrix `Kᴴ * K`** where
`K = D^{1/2} * M * (D^{1/2})⁻¹`. -/
theorem sqrt_conj_inv_mul_conjTranspose_mul_mul {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    CFC.sqrt D * (D⁻¹ * Mᴴ * D * M) * (CFC.sqrt D)⁻¹ =
      (CFC.sqrt D * M * (CFC.sqrt D)⁻¹)ᴴ * (CFC.sqrt D * M * (CFC.sqrt D)⁻¹) := by
  let S := CFC.sqrt D
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hD)
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian.eq
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by rw [conjTranspose_nonsing_inv, hS_herm]
  have hS_sq : S * S = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hD_inv : D⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hS_sq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hdet, Matrix.one_mul, mul_nonsing_inv S hdet]
  change S * (D⁻¹ * Mᴴ * D * M) * S⁻¹ = (S * M * S⁻¹)ᴴ * (S * M * S⁻¹)
  rw [conjTranspose_mul, conjTranspose_mul, hS_herm, hS_inv_herm, hD_inv, ← hS_sq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hdet, Matrix.one_mul]

/-- **Spectrum equality**: `spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)` equals the spectrum of the Hermitian
positive-semidefinite Gram matrix `(D^{1/2} * M * (D^{1/2})⁻¹)ᴴ * (D^{1/2} * M * (D^{1/2})⁻¹)`. -/
theorem spectrum_inv_mul_conjTranspose_mul_mul {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    spectrum 𝕜 (D⁻¹ * Mᴴ * D * M) =
      spectrum 𝕜 ((CFC.sqrt D * M * (CFC.sqrt D)⁻¹)ᴴ * (CFC.sqrt D * M * (CFC.sqrt D)⁻¹)) := by
  let S := CFC.sqrt D
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hD)
  let e : Matrix I I 𝕜 ≃ₐ[𝕜] Matrix I I 𝕜 :=
    { toFun := fun X ↦ S * X * S⁻¹
      invFun := fun X ↦ S⁻¹ * X * S
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [nonsing_inv_mul S hdet, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul S hdet,
          Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv S hdet, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv S hdet,
          Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hdet, Matrix.one_mul]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul] }
  simpa only [e, S, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
    sqrt_conj_inv_mul_conjTranspose_mul_mul hD M] using
    (AlgEquiv.spectrum_eq e (D⁻¹ * Mᴴ * D * M)).symm

/-- Every element `μ ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)` is a nonnegative real scalar:
`∃ r : ℝ, 0 ≤ r ∧ (r : 𝕜) = μ`. -/
theorem mem_spectrum_inv_mul_conjTranspose_mul_mul_nonneg {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)) :
    ∃ r : ℝ, 0 ≤ r ∧ (r : 𝕜) = μ := by
  rw [spectrum_inv_mul_conjTranspose_mul_mul hD M] at hμ
  let K := CFC.sqrt D * M * (CFC.sqrt D)⁻¹
  have hpsd : (Kᴴ * K).PosSemidef := posSemidef_conjTranspose_mul_self K
  rw [hpsd.isHermitian.spectrum_eq_image_range] at hμ
  rcases hμ with ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨hpsd.isHermitian.eigenvalues i, hpsd.eigenvalues_nonneg i, rfl⟩

/-- **`IsGreatest` spectral characterization of `weightedOpNorm D M ^ 2`**: on `[Nonempty I]` for
`D.PosDef`, `weightedOpNorm D M ^ 2` is the greatest real spectral value of `D⁻¹ * Mᴴ * D * M`. -/
theorem isGreatest_spectrum_weightedOpNorm_sq [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    IsGreatest {μ : ℝ | (μ : 𝕜) ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)} (weightedOpNorm D M ^ 2) := by
  let K := CFC.sqrt D * M * (CFC.sqrt D)⁻¹
  have hset : {μ : ℝ | (μ : 𝕜) ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)} = spectrum ℝ (Kᴴ * K) := by
    ext μ
    change (algebraMap ℝ 𝕜 μ) ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M) ↔ μ ∈ spectrum ℝ (Kᴴ * K)
    rw [spectrum_inv_mul_conjTranspose_mul_mul hD M]
    exact spectrum.algebraMap_mem_iff 𝕜
  rw [hset, weightedOpNorm_def]
  exact isGreatest_spectrum_conjTranspose_mul_self K

/-- **Generalized eigenvalue formula for `weightedOpNorm D M`**: on `[Nonempty I]` for `D.PosDef`,
`weightedOpNorm D M = Real.sqrt (sSup {μ : ℝ | (μ : 𝕜) ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)})`. -/
theorem weightedOpNorm_eq_sqrt_sSup_spectrum [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (M : Matrix I I 𝕜) :
    weightedOpNorm D M =
      Real.sqrt (sSup {μ : ℝ | (μ : 𝕜) ∈ spectrum 𝕜 (D⁻¹ * Mᴴ * D * M)}) := by
  rw [(isGreatest_spectrum_weightedOpNorm_sq hD M).csSup_eq,
    Real.sqrt_sq (weightedOpNorm_nonneg D M)]

/-- **Largest-eigenvalue (`eigenvalues₀`) formula for `weightedOpNorm D M`**: on `[Nonempty I]`,
`weightedOpNorm D M` equals the square root of the top decreasing eigenvalue of
`(D^{1/2} * M * (D^{1/2})⁻¹)ᴴ * (D^{1/2} * M * (D^{1/2})⁻¹)`. -/
theorem weightedOpNorm_eq_sqrt_eigenvalues₀ [Nonempty I] (D M : Matrix I I 𝕜) :
    weightedOpNorm D M =
      Real.sqrt ((isHermitian_conjTranspose_mul_self
        (CFC.sqrt D * M * (CFC.sqrt D)⁻¹)).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  rw [weightedOpNorm_def, ← l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Generalized eigenvalue formula for multi-step powers `E ^ s`**: on `[Nonempty I]` for
`D.PosDef`, `weightedOpNorm D (E ^ s)` is the square root of the largest eigenvalue of
`D⁻¹ * (Eᴴ) ^ s * D * E ^ s`. -/
theorem weightedOpNorm_pow_eq_sqrt_sSup_spectrum [Nonempty I] {D : Matrix I I 𝕜} (hD : D.PosDef)
    (E : Matrix I I 𝕜) (s : ℕ) :
    weightedOpNorm D (E ^ s) =
      Real.sqrt (sSup {μ : ℝ | (μ : 𝕜) ∈ spectrum 𝕜 (D⁻¹ * (Eᴴ) ^ s * D * E ^ s)}) := by
  rw [weightedOpNorm_eq_sqrt_sSup_spectrum hD (E ^ s), conjTranspose_pow]

end WeightedOpNorm

/-! ### 4. Concrete Complex Non-Vacuity and Transient-Growth Witnesses -/

section ComplexWitnesses

private def diagOneFour : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, 4]

private lemma posDef_diagOneFour : diagOneFour.PosDef := by
  rw [diagOneFour, posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

private lemma cfcSqrt_diagOneFour :
    CFC.sqrt diagOneFour = diagonal ![(1 : ℂ), 2] := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 2]
  have hS_pd : S.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hsq : S * S = diagOneFour := by
    ext i j
    simp only [S, diagOneFour, diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num
  exact (CFC.sqrt_eq_iff diagOneFour S posDef_diagOneFour.posSemidef.nonneg
    hS_pd.posSemidef.nonneg).mpr hsq

/-- **Complex `Fin 2` transient-growth witness**: for `D = diag(1, 4) > 0` over `ℂ`, there exists a
nonsingular, non-Hermitian complex matrix `E : Matrix (Fin 2) (Fin 2) ℂ` such that `1 < ‖E‖_D`
(single-step error growth) while `‖E ^ 4‖_D < 1` (multi-step power contraction), together with a
two-step nilpotent complex witness `E₀` satisfying `‖E₀‖_D = 4 > 1` and `‖E₀ ^ 2‖_D = 0 < 1`. -/
theorem exists_weightedOpNorm_transient_growth_complex_fin_two :
    ∃ (D E₀ E : Matrix (Fin 2) (Fin 2) ℂ),
      D.PosDef ∧
      ¬ E₀.IsHermitian ∧ weightedOpNorm D E₀ = 4 ∧ weightedOpNorm D (E₀ ^ 2) = 0 ∧
      IsUnit E ∧ ¬ E.IsHermitian ∧ 1 < weightedOpNorm D E ∧ weightedOpNorm D (E ^ 4) < 1 := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 2]
  let S_inv : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), (2 : ℂ)⁻¹]
  have hS_inv : S⁻¹ = S_inv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [S, S_inv, diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 2 * Complex.I else 0
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 / 4 : ℂ) else if i = 1 ∧ j = 0 then 2 * Complex.I else 0
  have hE₀_not_herm : ¬ E₀.IsHermitian := fun hh ↦ by
    have h10 := congr_fun (congr_fun hh.eq 0) 1
    simp [E₀] at h10
  have hE₀_sq : E₀ ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, Matrix.mul_apply]
  have hK₀ : CFC.sqrt diagOneFour * E₀ * (CFC.sqrt diagOneFour)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 4 * Complex.I else 0 := by
    rw [cfcSqrt_diagOneFour, hS_inv]
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [S_inv, E₀, diagonal, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hnorm_E₀ : weightedOpNorm diagOneFour E₀ = 4 := by
    rw [weightedOpNorm_def, hK₀]
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 4 * Complex.I else 0
    apply le_antisymm
    · rw [← l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hv : ‖toEuclideanCLM (𝕜 := ℂ) M₀ v‖ ^ 2 ≤ (4 * ‖v‖) ^ 2 := by
        rw [mul_pow, toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq (M₀.toEuclideanLin v),
          EuclideanSpace.norm_sq_eq v]
        have hr0 : ((toEuclideanLin M₀) v).ofLp 0 = 0 := by
          simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, M₀]
        have hr1 : ‖((toEuclideanLin M₀) v).ofLp 1‖ = 4 * ‖v.ofLp 0‖ := by
          simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, M₀, Complex.norm_I]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, hr0, hr1, norm_zero]
        nlinarith [sq_nonneg ‖v.ofLp 1‖]
      exact le_of_sq_le_sq hv (by positivity)
    · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = (1 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e₀, Fin.sum_univ_two, EuclideanSpace.single]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hle := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℂ) M₀) e₀
      rw [l2_opNorm_toEuclideanCLM, he₀_norm, mul_one] at hle
      have heval : ‖toEuclideanCLM (𝕜 := ℂ) M₀ e₀‖ = 4 := by
        have hsq : ‖toEuclideanCLM (𝕜 := ℂ) M₀ e₀‖ ^ 2 = (4 : ℝ) ^ 2 := by
          rw [toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq]
          simp [e₀, Fin.sum_univ_two, toEuclideanLin, toLpLin_apply, M₀,
            EuclideanSpace.single, Complex.norm_I, Function.swap]
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      linarith
  have hE_unit : IsUnit E := by
    rw [E.isUnit_iff_isUnit_det, det_fin_two]
    simp [E]
  have hE_not_herm : ¬ E.IsHermitian := fun hh ↦ by
    have h10 := congr_fun (congr_fun hh.eq 0) 1
    simp [E] at h10
  have hE_gt : 1 < weightedOpNorm diagOneFour E := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    have he0 : Real.sqrt (RCLike.re ⟪e₀, diagOneFour.toEuclideanLin e₀⟫_ℂ) = 1 := by
      rw [sqrt_re_inner_eq_norm_cfcSqrt posDef_diagOneFour.posSemidef, cfcSqrt_diagOneFour]
      have hsq : ‖(diagonal ![(1 : ℂ), 2]).toEuclideanLin e₀‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_two, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hEe0 : 4 ≤ Real.sqrt (RCLike.re ⟪E.toEuclideanLin e₀,
        diagOneFour.toEuclideanLin (E.toEuclideanLin e₀)⟫_ℂ) := by
      rw [sqrt_re_inner_eq_norm_cfcSqrt posDef_diagOneFour.posSemidef, cfcSqrt_diagOneFour]
      have hsq : (4 : ℝ) ^ 2 ≤
          ‖(diagonal ![(1 : ℂ), 2]).toEuclideanLin (E.toEuclideanLin e₀)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_two, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
          E, EuclideanSpace.single, Complex.norm_I]
        norm_num
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hle := energyNorm_toEuclideanLin_le_weightedOpNorm posDef_diagOneFour E e₀
    rw [he0, mul_one] at hle
    linarith
  have hE4 : CFC.sqrt diagOneFour * E ^ 4 * (CFC.sqrt diagOneFour)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 / 256 : ℂ) else if i = 1 ∧ j = 0 then (1 / 4 : ℂ) * Complex.I else 0 := by
    have hpow2 : E ^ 2 = Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 / 16 : ℂ) else if i = 1 ∧ j = 0 then Complex.I else 0 := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hpow4 : E ^ 4 = Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 / 256 : ℂ) else if i = 1 ∧ j = 0 then (1 / 8 : ℂ) * Complex.I else 0 := by
      have h4 : E ^ 4 = E ^ 2 * E ^ 2 := by rw [← pow_add]
      rw [h4, hpow2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hpow4, cfcSqrt_diagOneFour, hS_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_inv, diagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hE4_lt : weightedOpNorm diagOneFour (E ^ 4) < 1 := by
    rw [weightedOpNorm_def, hE4]
    let M₄ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 / 256 : ℂ) else if i = 1 ∧ j = 0 then (1 / 4 : ℂ) * Complex.I else 0
    have hle : ‖M₄‖ ≤ (1 / 2 : ℝ) := by
      rw [← l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hsq : ‖toEuclideanCLM (𝕜 := ℂ) M₄ v‖ ^ 2 ≤ (1 / 2 * ‖v‖) ^ 2 := by
        rw [mul_pow, toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq (M₄.toEuclideanLin v),
          EuclideanSpace.norm_sq_eq v]
        simp only [Fin.sum_univ_two, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec,
          dotProduct, M₄, Matrix.of_apply]
        have htri : ‖(1 / 4 : ℂ) * Complex.I * v.ofLp 0 + (1 / 256 : ℂ) * v.ofLp 1‖ ≤
            (1 / 4 : ℝ) * ‖v.ofLp 0‖ + (1 / 256 : ℝ) * ‖v.ofLp 1‖ := by
          refine (norm_add_le _ _).trans ?_
          simp [Complex.norm_I]
        have htri_sq : ‖(1 / 4 : ℂ) * Complex.I * v.ofLp 0 + (1 / 256 : ℂ) * v.ofLp 1‖ ^ 2 ≤
            ((1 / 4 : ℝ) * ‖v.ofLp 0‖ + (1 / 256 : ℝ) * ‖v.ofLp 1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h0_norm : ‖(1 / 256 : ℂ) * v.ofLp 0 + 0 * v.ofLp 1‖ = (1 / 256 : ℝ) * ‖v.ofLp 0‖ := by
          simp
        simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self]
        rw [h0_norm]
        nlinarith [htri_sq, sq_nonneg (‖v.ofLp 0‖ - ‖v.ofLp 1‖), sq_nonneg ‖v.ofLp 0‖,
          sq_nonneg ‖v.ofLp 1‖]
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  exact ⟨diagOneFour, E₀, E, posDef_diagOneFour, hE₀_not_herm, hnorm_E₀,
    by rw [hE₀_sq, weightedOpNorm_zero_right], hE_unit, hE_not_herm, hE_gt, hE4_lt⟩

/-- **Overlapping two-subdomain complex RAS witness on `Fin 3`**: on `{0, 1, 2}` with overlapping
subdomains `J 0 = Fin 2` (`{0, 1}`) and `J 1 = Fin 2` (`{1, 2}`), binary restrictions `R_restr`,
and partition-of-unity prolongations `R_wt_T` with overlap weight `1 / 2`, the RAS partition of
unity `∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1` holds while the unweighted additive Schwarz sum
`∑ ℓ, (R_restr ℓ)ᴴ * R_restr ℓ` does not equal `1`, the RAS preconditioner is non-Hermitian, and
the expanded power identity holds for all `s : ℕ`. -/
theorem exists_overlapping_ras_pou_complex_fin_three :
    ∃ (R_wt_T : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ)
      (R_restr : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ)
      (A_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (A : Matrix (Fin 3) (Fin 3) ℂ),
      (∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1) ∧
      (∑ ℓ, (R_restr ℓ)ᴴ * R_restr ℓ ≠ 1) ∧
      ¬ (rasMatrixPrecondInv R_wt_T A_loc R_restr).IsHermitian ∧
      ∀ s : ℕ, rasErrorMatrix (rasMatrixPrecondInv R_wt_T A_loc R_restr) A ^ s =
        rasRowProlong R_wt_T * rasExpandedTransfer R_wt_T A_loc R_restr A ^ s *
          rasColRestrict R_restr := by
  let R_restr : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ
    | 0 => Matrix.of fun j i ↦ if (j.val : ℕ) = i.val then 1 else 0
    | 1 => Matrix.of fun j i ↦ if j.val + 1 = i.val then 1 else 0
  let R_wt_T : Fin 2 → Matrix (Fin 3) (Fin 2) ℂ
    | 0 => Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then (1 / 2 : ℂ) else 0
    | 1 => Matrix.of fun i j ↦
        if i = 1 ∧ j = 0 then (1 / 2 : ℂ) else if i = 2 ∧ j = 1 then 1 else 0
  let A_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = j then 2 else -1
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if i = j then 2 - Complex.I else if (i.val : ℤ) - j.val ∈ ({-1, 1} : Set ℤ) then -1 else 0
  have hpou : ∑ ℓ, R_wt_T ℓ * R_restr ℓ = 1 := by
    rw [Fin.sum_univ_two]
    ext i k
    fin_cases i <;> fin_cases k
    all_goals simp [R_wt_T, R_restr, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hno_pou : ∑ ℓ, (R_restr ℓ)ᴴ * R_restr ℓ ≠ 1 := by
    intro h
    have h11 := congr_fun (congr_fun h 1) 1
    rw [Fin.sum_univ_two] at h11
    simp [R_restr, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have hinv_loc : (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else -1)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℂ) else (1 / 3 : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hnot_herm : ¬ (rasMatrixPrecondInv R_wt_T A_loc R_restr).IsHermitian := by
    intro hh
    have h01 := congr_fun (congr_fun hh.eq 0) 1
    rw [rasMatrixPrecondInv_def, Fin.sum_univ_two] at h01
    simp only [A_loc, hinv_loc] at h01
    simp [R_wt_T, R_restr, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at h01
  exact ⟨R_wt_T, R_restr, A_loc, A, hpou, hno_pou, hnot_herm,
    pow_rasErrorMatrix_eq_expanded_of_pou A_loc A hpou⟩

end ComplexWitnesses

end Matrix
