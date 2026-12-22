module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Cone Distance Convexity, Bauer's Maximum Principle, and Diagonally Dominant Cones

This module develops convex conic inner and outer approximations of the symmetric positive
semidefinite cone `ProperCone.psdCone`, principal reindexing linear isometries on
`Matrix.SymmFrobenius`, and Bauer's maximum principle on nonempty compact sets in Hausdorff locally
convex real topological vector spaces, proved under standard Lean axioms (with scaled diagonally
dominant cones developed in `PaperLib.Optimization.Conic.DiagDominantCone.Scaled` and the $k$-PSD
closure hierarchy developed in `PaperLib.Optimization.Conic.DiagDominantCone.Hierarchy`):

1. **Cone metric distance convexity, isometric equivariance, and Bauer's maximum principle**:
   convexity of `z ↦ ‖z - K.proj z‖` (`PaperLib.ProperCone.convexOn_norm_sub_proj`), equivariance
   of `ProperCone.proj` under surjective linear isometries
   (`PaperLib.ProperCone.proj_map_linearIsometryEquiv`), and Bauer's maximum principle
   (`PaperLib.IsCompact.exists_mem_extremePoints_isMaxOn_of_convexOn`).
2. **Principal reindexing linear isometries on `Matrix.SymmFrobenius`**:
   `PaperLib.Matrix.SymmFrobenius.submatrixEquiv` and spectral-projection equivariance with
   `ProperCone.psdCone`.
3. **Diagonally dominant cones and Barker–Carlson inner duality**:
   `PaperLib.ProperCone.ddCone`, `PaperLib.ProperCone.ddDualCone`, Barker–Carlson signed rank-one
   decomposition (`PaperLib.ProperCone.barker_carlson_eq`),
   `PaperLib.ProperCone.ddCone_le_psdCone`, and exact Frobenius inner dualities
   (`PaperLib.ProperCone.innerDual_ddCone`, `PaperLib.ProperCone.innerDual_ddDualCone`).

## Main definitions

- `PaperLib.Matrix.SymmFrobenius.submatrixEquiv`, `PaperLib.ProperCone.ddCone`,
  `PaperLib.ProperCone.ddDualCone`, `PaperLib.ProperCone.signedPairVec`.

## Main results

- `PaperLib.ProperCone.convexOn_norm_sub_proj`,
  `PaperLib.ProperCone.convexOn_norm_sub_proj_of_convex`,
  `PaperLib.ProperCone.proj_map_linearIsometryEquiv`,
  `PaperLib.ProperCone.norm_sub_proj_map_linearIsometryEquiv`,
  `PaperLib.IsCompact.exists_mem_extremePoints_isMaxOn_of_convexOn`.
- `PaperLib.Matrix.SymmFrobenius.submatrixEquiv_mem_psdCone_iff`,
  `PaperLib.Matrix.SymmFrobenius.psdCone_proj_submatrixEquiv`,
  `PaperLib.Matrix.SymmFrobenius.norm_sub_psdCone_proj_submatrixEquiv`.
- `PaperLib.ProperCone.mem_ddCone_iff_sum_abs_le`,
  `PaperLib.ProperCone.diag_nonneg_of_mem_ddDualCone`,
  `PaperLib.ProperCone.two_mul_abs_le_add_diag_of_mem_ddDualCone`,
  `PaperLib.ProperCone.mem_ddDualCone_iff_le`,
  `PaperLib.ProperCone.mem_ddDualCone_iff_diag_nonneg_and_lt`,
  `PaperLib.ProperCone.barker_carlson_eq`, `PaperLib.ProperCone.ddCone_le_psdCone`,
  `PaperLib.ProperCone.innerDual_ddCone`, `PaperLib.ProperCone.innerDual_ddDualCone`.

## References

- A. A. Ahmadi and A. Majumdar, *DSOS and SDSOS Optimization: More Tractable Alternatives to Sum
  of Squares and Semidefinite Optimization*, SIAM J. Appl. Algebra Geom. (2019),
  DOI `10.1137/18m118935x`.
- G. Blekherman, P. A. Parrilo, and R. R. Thomas (eds.), *Semidefinite Optimization and Convex
  Algebraic Geometry*, Society for Industrial and Applied Mathematics, 2012,
  DOI `10.1137/1.9781611972290`.
- E. G. Boman, D. Chen, O. Parekh, and S. Toledo, *On factor width and symmetric H-matrices*,
  Linear Algebra Appl. (2005), DOI `10.1016/j.laa.2005.03.029`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
* Yuzhu Wang, Akiko Yoshise, *Evaluating approximations of the semidefinite cone with trace
  normalized distance*, arXiv:2105.13579 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### Cone metric distance convexity, isometric equivariance, and Bauer's maximum principle -/

namespace PaperLib.ProperCone

section ProjConvexEquivariance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Metric distance `z ↦ ‖z - K.proj z‖` to a proper cone `K` in a complete real inner product
space is globally convex on `Set.univ`. -/
theorem convexOn_norm_sub_proj (K : _root_.ProperCone ℝ E) :
    ConvexOn ℝ Set.univ (fun z ↦ ‖z - K.proj z‖) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ ?_⟩
  let p : E := a • K.proj z₁ + b • K.proj z₂
  have hp : p ∈ K := K.add_mem (K.smul_mem (K.proj_mem z₁) ha) (K.smul_mem (K.proj_mem z₂) hb)
  have hmin : ‖(a • z₁ + b • z₂) - K.proj (a • z₁ + b • z₂)‖ ≤ ‖(a • z₁ + b • z₂) - p‖ := by
    rw [K.norm_sub_proj_eq_iInf]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨p, hp⟩ : ↥(K : Set E))
  have hsub : (a • z₁ + b • z₂) - p = a • (z₁ - K.proj z₁) + b • (z₂ - K.proj z₂) := by
    dsimp [p]; module
  calc ‖(a • z₁ + b • z₂) - K.proj (a • z₁ + b • z₂)‖
    _ ≤ ‖a • (z₁ - K.proj z₁) + b • (z₂ - K.proj z₂)‖ := hsub ▸ hmin
    _ ≤ ‖a • (z₁ - K.proj z₁)‖ + ‖b • (z₂ - K.proj z₂)‖ := norm_add_le _ _
    _ = a • ‖z₁ - K.proj z₁‖ + b • ‖z₂ - K.proj z₂‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]; rfl

/-- Metric distance `z ↦ ‖z - K.proj z‖` to a proper cone `K` is convex on every convex subset
`s ⊆ E`. -/
theorem convexOn_norm_sub_proj_of_convex (K : _root_.ProperCone ℝ E) {s : Set E}
    (hs : Convex ℝ s) : ConvexOn ℝ s (fun z ↦ ‖z - K.proj z‖) :=
  (convexOn_norm_sub_proj K).subset (Set.subset_univ s) hs

/-- Surjective linear isometries preserving cone membership commute with `ProperCone.proj`. -/
theorem proj_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (K₁ : _root_.ProperCone ℝ E)
    (K₂ : _root_.ProperCone ℝ F) (he : ∀ x, e x ∈ K₂ ↔ x ∈ K₁) (z : E) :
    K₂.proj (e z) = e (K₁.proj z) := by
  symm
  rw [_root_.ProperCone.eq_proj_iff]
  refine ⟨(he _).mpr (K₁.proj_mem z), ?_, ?_⟩
  · rw [← map_sub, e.inner_map_map]
    exact K₁.inner_sub_proj_self z
  · rw [_root_.ProperCone.mem_polar_iff]
    intro y hy
    have hxy : e.symm y ∈ K₁ := (he (e.symm y)).mp (by simpa using hy)
    rw [← e.apply_symm_apply y, ← map_sub, e.inner_map_map]
    exact _root_.ProperCone.mem_polar_iff.mp (K₁.sub_proj_mem_polar z) _ hxy

/-- Surjective linear isometries preserving cone membership preserve metric distance to the cone. -/
theorem norm_sub_proj_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (K₁ : _root_.ProperCone ℝ E)
    (K₂ : _root_.ProperCone ℝ F) (he : ∀ x, e x ∈ K₂ ↔ x ∈ K₁) (z : E) :
    ‖e z - K₂.proj (e z)‖ = ‖z - K₁.proj z‖ := by
  rw [proj_map_linearIsometryEquiv e K₁ K₂ he z, ← map_sub, e.norm_map]

end ProjConvexEquivariance

end PaperLib.ProperCone

namespace PaperLib

section BauerMaximumPrinciple
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Bauer's Maximum Principle**: every continuous convex real-valued function on a nonempty
compact set `s` in a Hausdorff locally convex real topological vector space attains its maximum on
`s` at an extreme point of `s`. -/
theorem IsCompact.exists_mem_extremePoints_isMaxOn_of_convexOn {s : Set E} {f : E → ℝ}
    (hs : IsCompact s) (hne : s.Nonempty) (hconv : ConvexOn ℝ s f) (hcont : ContinuousOn f s) :
    ∃ x ∈ s.extremePoints ℝ, IsMaxOn f s x := by
  obtain ⟨x₀, hx₀s, hx₀max⟩ := hs.exists_isMaxOn hne hcont
  let M : Set E := {x ∈ s | IsMaxOn f s x}
  have hM_eq : M = Subtype.val '' {x : s | f x₀ ≤ f x} := by
    ext x
    simp only [M, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨hxs, hxmax⟩ ↦ ⟨x, hxs, hxmax hx₀s, rfl⟩, ?_⟩
    rintro ⟨_, hxs, hxge, rfl⟩
    exact ⟨hxs, fun y hys ↦ (hx₀max hys).trans hxge⟩
  have hsub_closed : IsClosed {x : s | f x₀ ≤ f x} :=
    isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hcont)
  have hM_comp : IsCompact M := by
    rw [hM_eq]
    have : CompactSpace s := isCompact_iff_compactSpace.mp hs
    exact hsub_closed.isCompact.image continuous_subtypeVal
  have hM_ne : M.Nonempty := ⟨x₀, hx₀s, hx₀max⟩
  have hM_ext : IsExtreme ℝ s M := by
    refine ⟨fun _ hx ↦ hx.1, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ x ⟨hxs, hxmax⟩ ⟨a, b, ha, hb, hab, rfl⟩
    have hle := hconv.2 hx₁ hx₂ ha.le hb.le hab
    simp only [smul_eq_mul] at hle
    have h1 : f x₁ ≤ f (a • x₁ + b • x₂) := hxmax hx₁
    have h2 : f x₂ ≤ f (a • x₁ + b • x₂) := hxmax hx₂
    have h1' : a * f x₁ ≤ a * f (a • x₁ + b • x₂) := mul_le_mul_of_nonneg_left h1 ha.le
    have h2' : b * f x₂ ≤ b * f (a • x₁ + b • x₂) := mul_le_mul_of_nonneg_left h2 hb.le
    have hsum : a * f (a • x₁ + b • x₂) + b * f (a • x₁ + b • x₂) = f (a • x₁ + b • x₂) := by
      linear_combination hab * f (a • x₁ + b • x₂)
    have ha_eq : a * f x₁ = a * f (a • x₁ + b • x₂) := by linarith
    have hfx₁ : f x₁ = f (a • x₁ + b • x₂) := mul_left_cancel₀ ha.ne' ha_eq
    exact ⟨hx₁, fun y hy ↦ (hxmax hy).trans_eq hfx₁.symm⟩
  obtain ⟨x, hx⟩ := hM_comp.extremePoints_nonempty hM_ne
  exact ⟨x, hM_ext.extremePoints_subset_extremePoints hx, (extremePoints_subset hx).2⟩

end BauerMaximumPrinciple

end PaperLib

/-! ### Principal reindexing linear isometries on `Matrix.SymmFrobenius` -/

namespace PaperLib.Matrix.SymmFrobenius

section SubmatrixEquiv
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Principal reindexing linear isometry equivalence on `Matrix.SymmFrobenius` induced by a
bijection `σ : ι ≃ κ`, sending `X` to `ofIsSymm (X.toMatrix.submatrix σ σ) _`. -/
@[expose] noncomputable def submatrixEquiv (σ : ι ≃ κ) :
    _root_.Matrix.SymmFrobenius κ ≃ₗᵢ[ℝ] _root_.Matrix.SymmFrobenius ι where
  toFun X := _root_.Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix σ σ)
    (X.isSymm_toMatrix.submatrix σ)
  invFun Y := _root_.Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix σ.symm σ.symm)
    (Y.isSymm_toMatrix.submatrix σ.symm)
  left_inv X := by ext a b; simp
  right_inv Y := by ext i j; simp
  map_add' X Y := by ext i j; simp
  map_smul' r X := by ext i j; simp
  norm_map' X := by
    have hsq : ‖_root_.Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix σ σ)
        (X.isSymm_toMatrix.submatrix σ)‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [_root_.Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        _root_.Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      simp only [_root_.Matrix.SymmFrobenius.toMatrix_ofIsSymm, _root_.Matrix.submatrix_apply]
      calc ∑ i : ι, ∑ j : ι, X.toMatrix (σ i) (σ j) ^ 2
        _ = ∑ i : ι, ∑ b : κ, X.toMatrix (σ i) b ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ fun b ↦ X.toMatrix (σ i) b ^ 2
        _ = ∑ a : κ, ∑ b : κ, X.toMatrix a b ^ 2 :=
            Equiv.sum_comp σ fun a ↦ ∑ b : κ, X.toMatrix a b ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.submatrixEquiv` on
`X : Matrix.SymmFrobenius κ`. -/
lemma submatrixEquiv_def (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    submatrixEquiv σ X =
      _root_.Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix σ σ)
        (X.isSymm_toMatrix.submatrix σ) :=
  rfl

/-- Underlying matrix of `PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X`. -/
@[simp, grind =] lemma toMatrix_submatrixEquiv (σ : ι ≃ κ)
    (X : _root_.Matrix.SymmFrobenius κ) :
    (submatrixEquiv σ X).toMatrix = X.toMatrix.submatrix σ σ :=
  rfl

/-- Entrywise evaluation of `(PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X).toMatrix`. -/
@[simp, grind =] lemma toMatrix_submatrixEquiv_apply (σ : ι ≃ κ)
    (X : _root_.Matrix.SymmFrobenius κ) (i j : ι) :
    (submatrixEquiv σ X).toMatrix i j = X.toMatrix (σ i) (σ j) :=
  rfl

/-- Principal reindexing preserves matrix trace. -/
theorem trace_toMatrix_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    (submatrixEquiv σ X).toMatrix.trace = X.toMatrix.trace := by
  simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, toMatrix_submatrixEquiv_apply]
  exact Equiv.sum_comp σ fun a ↦ X.toMatrix a a

/-- Principal reindexing by the identity equivalence fixes `X`. -/
@[simp] lemma submatrixEquiv_refl (X : _root_.Matrix.SymmFrobenius ι) :
    submatrixEquiv (Equiv.refl ι) X = X := by
  ext i j; rfl

/-- The inverse of `submatrixEquiv σ` is `submatrixEquiv σ.symm`. -/
@[simp] lemma submatrixEquiv_symm (σ : ι ≃ κ) :
    (submatrixEquiv σ).symm = submatrixEquiv σ.symm :=
  rfl

/-- Principal reindexing preserves and reflects membership in `ProperCone.psdCone`. -/
@[grind =] theorem submatrixEquiv_mem_psdCone_iff (σ : ι ≃ κ)
    (X : _root_.Matrix.SymmFrobenius κ) :
    submatrixEquiv σ X ∈ _root_.ProperCone.psdCone ι ↔ X ∈ _root_.ProperCone.psdCone κ := by
  rw [_root_.ProperCone.mem_psdCone_iff, _root_.ProperCone.mem_psdCone_iff,
    toMatrix_submatrixEquiv, _root_.Matrix.posSemidef_submatrix_equiv]

/-- Metric projection onto `ProperCone.psdCone` commutes with `submatrixEquiv`. -/
theorem psdCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    (_root_.ProperCone.psdCone ι).proj (submatrixEquiv σ X) =
      submatrixEquiv σ ((_root_.ProperCone.psdCone κ).proj X) :=
  PaperLib.ProperCone.proj_map_linearIsometryEquiv (submatrixEquiv σ)
    (_root_.ProperCone.psdCone κ) (_root_.ProperCone.psdCone ι)
    (submatrixEquiv_mem_psdCone_iff σ) X

/-- Frobenius distance to `ProperCone.psdCone` is invariant under `submatrixEquiv`. -/
theorem norm_sub_psdCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    ‖submatrixEquiv σ X - (_root_.ProperCone.psdCone ι).proj (submatrixEquiv σ X)‖ =
      ‖X - (_root_.ProperCone.psdCone κ).proj X‖ :=
  PaperLib.ProperCone.norm_sub_proj_map_linearIsometryEquiv (submatrixEquiv σ)
    (_root_.ProperCone.psdCone κ) (_root_.ProperCone.psdCone ι)
    (submatrixEquiv_mem_psdCone_iff σ) X

end SubmatrixEquiv

end PaperLib.Matrix.SymmFrobenius

/-! ### Diagonally dominant cones and inner duality -/

namespace PaperLib.ProperCone

section DDCones

/-- The **diagonally dominant proper cone** `PaperLib.ProperCone.ddCone ι` in
`Matrix.SymmFrobenius ι`, consisting of symmetric matrices with nonnegative diagonal entries that
are weakly row diagonally dominant (`X.toMatrix.IsRowDiagDominant`). -/
@[expose] noncomputable def ddCone (ι : Type*) [Fintype ι] [DecidableEq ι] :
    _root_.ProperCone ℝ (_root_.Matrix.SymmFrobenius ι) where
  carrier := {X | (∀ i, 0 ≤ X.toMatrix i i) ∧ X.toMatrix.IsRowDiagDominant}
  add_mem' {X Y} hX hY := by
    refine ⟨fun i ↦ add_nonneg (hX.1 i) (hY.1 i), fun i ↦ ?_⟩
    rw [_root_.Matrix.offDiagRowSum_def, map_add, Real.norm_eq_abs, _root_.Matrix.add_apply,
      abs_of_nonneg (add_nonneg (hX.1 i) (hY.1 i))]
    have hiX := hX.2 i
    have hiY := hY.2 i
    rw [_root_.Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (hX.1 i)] at hiX
    rw [_root_.Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (hY.1 i)] at hiY
    calc ∑ j ∈ Finset.univ.erase i, ‖(X.toMatrix + Y.toMatrix) i j‖
      _ ≤ ∑ j ∈ Finset.univ.erase i, (‖X.toMatrix i j‖ + ‖Y.toMatrix i j‖) :=
          Finset.sum_le_sum fun j _ ↦ norm_add_le _ _
      _ = (∑ j ∈ Finset.univ.erase i, ‖X.toMatrix i j‖) +
            ∑ j ∈ Finset.univ.erase i, ‖Y.toMatrix i j‖ := Finset.sum_add_distrib
      _ ≤ X.toMatrix i i + Y.toMatrix i i := add_le_add hiX hiY
  zero_mem' := ⟨fun _ ↦ by simp, fun i ↦ by simp⟩
  smul_mem' c {X} hX := by
    change (∀ i, 0 ≤ ((c : ℝ) • X).toMatrix i i) ∧ ((c : ℝ) • X).toMatrix.IsRowDiagDominant
    refine ⟨fun i ↦ by
        rw [map_smul, _root_.Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg c.val_nonneg (hX.1 i),
      fun i ↦ ?_⟩
    have hiX := hX.2 i
    rw [_root_.Matrix.offDiagRowSum_def] at hiX ⊢
    rw [map_smul]
    calc ∑ j ∈ Finset.univ.erase i, ‖((c : ℝ) • X.toMatrix) i j‖
      _ = (c : ℝ) * ∑ j ∈ Finset.univ.erase i, ‖X.toMatrix i j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [_root_.Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg c.val_nonneg]
      _ ≤ (c : ℝ) * ‖X.toMatrix i i‖ := mul_le_mul_of_nonneg_left hiX c.val_nonneg
      _ = ‖((c : ℝ) • X.toMatrix) i i‖ := by
          rw [_root_.Matrix.smul_apply, norm_smul, Real.norm_of_nonneg c.val_nonneg]
  isClosed' := by
    have h1 : IsClosed {X : _root_.Matrix.SymmFrobenius ι | ∀ i, 0 ≤ X.toMatrix i i} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i i)
    have h2 : IsClosed {X : _root_.Matrix.SymmFrobenius ι | X.toMatrix.IsRowDiagDominant} := by
      have heq : {X : _root_.Matrix.SymmFrobenius ι | X.toMatrix.IsRowDiagDominant} =
          ⋂ i : ι, {X : _root_.Matrix.SymmFrobenius ι |
            ∑ j ∈ Finset.univ.erase i, ‖X.toMatrix i j‖ ≤ ‖X.toMatrix i i‖} := by
        ext X
        simp [_root_.Matrix.isRowDiagDominant_def, _root_.Matrix.offDiagRowSum_def]
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_le ?_ ?_
      · exact by fun_prop
      · exact (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i i).norm
    exact h1.inter h2

/-- Definitional carrier equality for `PaperLib.ProperCone.ddCone`. -/
lemma ddCone_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ddCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      {X | (∀ i, 0 ≤ X.toMatrix i i) ∧ X.toMatrix.IsRowDiagDominant} :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership characterization for `PaperLib.ProperCone.ddCone ι`. -/
@[grind =] lemma mem_ddCone_iff {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ ddCone ι ↔ (∀ i, 0 ≤ X.toMatrix i i) ∧ X.toMatrix.IsRowDiagDominant :=
  Iff.rfl

/-- Explicit absolute-value off-diagonal sum characterization of `PaperLib.ProperCone.ddCone ι`:
`X ∈ ddCone ι` iff `∑ j ∈ Finset.univ.erase i, |X.toMatrix i j| ≤ X.toMatrix i i` for every `i`. -/
theorem mem_ddCone_iff_sum_abs_le {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ ddCone ι ↔ ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |X.toMatrix i j| ≤ X.toMatrix i i := by
  rw [mem_ddCone_iff]
  refine ⟨fun ⟨hdiag, hdom⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi := hdom i
    rw [_root_.Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (hdiag i)] at hi
    simpa only [Real.norm_eq_abs] using hi
  · exact (Finset.sum_nonneg fun j _ ↦ abs_nonneg (X.toMatrix i j)).trans (h i)
  · have hnn : 0 ≤ X.toMatrix i i :=
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg (X.toMatrix i j)).trans (h i)
    rw [_root_.Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg hnn]
    simpa only [Real.norm_eq_abs] using h i

end DDCones

section DDDualCones

/-- The **dual diagonally dominant proper cone** `PaperLib.ProperCone.ddDualCone ι` in
`Matrix.SymmFrobenius ι`, defined by `0 ≤ Xᵢᵢ + Xⱼⱼ + 2 Xᵢⱼ` and `0 ≤ Xᵢᵢ + Xⱼⱼ - 2 Xᵢⱼ` for all
`i, j : ι`. -/
@[expose] noncomputable def ddDualCone (ι : Type*) [Fintype ι] :
    _root_.ProperCone ℝ (_root_.Matrix.SymmFrobenius ι) where
  carrier := {X | ∀ i j : ι,
    0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j ∧
      0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j}
  add_mem' {X Y} hX hY i j := by
    have hXij := hX i j
    have hYij := hY i j
    simp only [map_add, _root_.Matrix.add_apply]
    exact ⟨by linarith [hXij.1, hYij.1], by linarith [hXij.2, hYij.2]⟩
  zero_mem' _ _ := by simp
  smul_mem' c {X} hX := by
    change ∀ i j : ι,
      0 ≤ ((c : ℝ) • X).toMatrix i i + ((c : ℝ) • X).toMatrix j j +
          2 * ((c : ℝ) • X).toMatrix i j ∧
        0 ≤ ((c : ℝ) • X).toMatrix i i + ((c : ℝ) • X).toMatrix j j -
          2 * ((c : ℝ) • X).toMatrix i j
    intro i j
    have hXij := hX i j
    simp only [map_smul, _root_.Matrix.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [show (c : ℝ) * X.toMatrix i i + (c : ℝ) * X.toMatrix j j +
          2 * ((c : ℝ) * X.toMatrix i j) =
        (c : ℝ) * (X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j) by ring]
      exact mul_nonneg c.val_nonneg hXij.1
    · rw [show (c : ℝ) * X.toMatrix i i + (c : ℝ) * X.toMatrix j j -
          2 * ((c : ℝ) * X.toMatrix i j) =
        (c : ℝ) * (X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j) by ring]
      exact mul_nonneg c.val_nonneg hXij.2
  isClosed' := by
    have heq : {X : _root_.Matrix.SymmFrobenius ι | ∀ i j : ι,
        0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j ∧
          0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j} =
        ⋂ i : ι, ⋂ j : ι,
          {X : _root_.Matrix.SymmFrobenius ι |
            0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j} ∩
          {X : _root_.Matrix.SymmFrobenius ι |
            0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j} := by
      ext X; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const
        (((_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i i).add
          (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply j j)).add
          (continuous_const.mul (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i j)))
    · exact isClosed_le continuous_const
        (((_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i i).add
          (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply j j)).sub
          (continuous_const.mul (_root_.Matrix.SymmFrobenius.continuous_toMatrix_apply i j)))

/-- Definitional carrier equality for `PaperLib.ProperCone.ddDualCone`. -/
lemma ddDualCone_def (ι : Type*) [Fintype ι] :
    (ddDualCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      {X | ∀ i j : ι,
        0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j ∧
          0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j} :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `PaperLib.ProperCone.ddDualCone ι`. -/
@[grind =] lemma mem_ddDualCone_iff {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ ddDualCone ι ↔ ∀ i j : ι,
      0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j ∧
        0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j :=
  Iff.rfl

/-- Every matrix in `PaperLib.ProperCone.ddDualCone ι` has nonnegative diagonal entries. -/
theorem diag_nonneg_of_mem_ddDualCone {X : _root_.Matrix.SymmFrobenius ι}
    (hX : X ∈ ddDualCone ι) (i : ι) : 0 ≤ X.toMatrix i i := by
  linarith [(hX i i).1]

/-- Absolute-value off-diagonal bound `2 * |Xᵢⱼ| ≤ Xᵢᵢ + Xⱼⱼ` for `X ∈ ddDualCone ι`. -/
theorem two_mul_abs_le_add_diag_of_mem_ddDualCone {X : _root_.Matrix.SymmFrobenius ι}
    (hX : X ∈ ddDualCone ι) (i j : ι) :
    2 * |X.toMatrix i j| ≤ X.toMatrix i i + X.toMatrix j j := by
  obtain ⟨h1, h2⟩ := hX i j
  rcases le_or_gt 0 (X.toMatrix i j) with hnn | hneg
  · rw [abs_of_nonneg hnn]; linarith
  · rw [abs_of_neg hneg]; linarith

/-- Ordered-pair characterization of `PaperLib.ProperCone.ddDualCone ι` when `[LinearOrder ι]`. -/
theorem mem_ddDualCone_iff_le [LinearOrder ι] {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ ddDualCone ι ↔ ∀ i j : ι, i ≤ j →
      0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j ∧
        0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j := by
  rw [mem_ddDualCone_iff]
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  rcases le_total i j with hij | hji
  · exact h i j hij
  · obtain ⟨h1, h2⟩ := h j i hji
    have hsym : X.toMatrix i j = X.toMatrix j i := X.toMatrix_apply_comm i j
    exact ⟨by linarith, by linarith⟩

/-- Strict-order plus diagonal characterization of `PaperLib.ProperCone.ddDualCone ι` when
`[LinearOrder ι]`. -/
theorem mem_ddDualCone_iff_diag_nonneg_and_lt [LinearOrder ι]
    {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ ddDualCone ι ↔
      (∀ i : ι, 0 ≤ X.toMatrix i i) ∧
        ∀ i j : ι, i < j →
          0 ≤ X.toMatrix i i + X.toMatrix j j + 2 * X.toMatrix i j ∧
            0 ≤ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j := by
  rw [mem_ddDualCone_iff_le]
  refine ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i i le_rfl).1], fun i j hij ↦ h i j hij.le⟩,
    fun ⟨hdiag, hlt⟩ i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt_ij
  · exact ⟨by linarith [hdiag i], by linarith [hdiag i]⟩
  · exact hlt i j hlt_ij

end DDDualCones

section BarkerCarlsonAndDDDuality
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Signed two-coordinate Euclidean generator `eᵢ + ε eⱼ` in `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def signedPairVec (i j : ι) (ε : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ))

omit [Fintype ι] in
/-- Definitional equality for `PaperLib.ProperCone.signedPairVec`. -/
lemma signedPairVec_def (i j : ι) (ε : ℝ) :
    signedPairVec i j ε = WithLp.toLp 2 (Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ)) :=
  rfl

omit [Fintype ι] in
/-- Coordinate evaluation of `PaperLib.ProperCone.signedPairVec`. -/
@[simp, grind =] lemma signedPairVec_apply (i j k : ι) (ε : ℝ) :
    (signedPairVec i j ε).ofLp k =
      (if k = i then (1 : ℝ) else 0) + ε * (if k = j then (1 : ℝ) else 0) := by
  simp [signedPairVec]

private lemma inner_outerSelf_signedPairVec (i j : ι) (ε : ℝ)
    (Y : _root_.Matrix.SymmFrobenius ι) :
    inner ℝ (_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j ε)) Y =
      Y.toMatrix i i + ε ^ 2 * Y.toMatrix j j + 2 * ε * Y.toMatrix i j := by
  rw [_root_.Matrix.SymmFrobenius.inner_outerSelf_left, dotProduct]
  have hmul : ∀ k : ι, (Y.toMatrix.mulVec (signedPairVec i j ε).ofLp) k =
      Y.toMatrix k i + ε * Y.toMatrix k j := fun k ↦ by
    simp only [_root_.Matrix.mulVec, dotProduct, signedPairVec_apply, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hmul, signedPairVec_apply]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum2 : ∑ x : ι, (ε * if x = j then (1 : ℝ) else 0) *
      (Y.toMatrix x i + ε * Y.toMatrix x j) =
      ε * (Y.toMatrix j i + ε * Y.toMatrix j j) := by
    rw [show (fun x : ι ↦ (ε * if x = j then (1 : ℝ) else 0) *
        (Y.toMatrix x i + ε * Y.toMatrix x j)) =
      fun x : ι ↦ if x = j then ε * (Y.toMatrix x i + ε * Y.toMatrix x j) else 0 by
        ext x; split_ifs <;> ring]
    simp
  rw [hsum2, Y.toMatrix_apply_comm j i]
  ring

private lemma outerSelf_signedPairVec_mem_ddCone (i j : ι) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    _root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j ε) ∈ ddCone ι := by
  have habsε : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [mem_ddCone_iff_sum_abs_le]
  intro k
  by_cases hij : i = j
  · subst hij
    have hoff : ∀ l ∈ Finset.univ.erase k,
        |(_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i i ε)).toMatrix k l| = 0 := by
      intro l hl
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl
      rw [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
        signedPairVec_apply]
      by_cases hki : k = i
      · subst hki; simp [hlk]
      · simp [hki]
    rw [Finset.sum_eq_zero hoff, _root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    exact mul_self_nonneg _
  · by_cases hki : k = i
    · subst hki
      have heq : ∑ l ∈ Finset.univ.erase k,
          |(_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec k j ε)).toMatrix k l| =
          |(_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec k j ε)).toMatrix k j| := by
        refine Finset.sum_eq_single j (fun l hl hlj ↦ ?_) (fun hjk ↦ False.elim (hjk ?_))
        · have hlk : l ≠ k := Finset.ne_of_mem_erase hl
          simp [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
            hlk, hlj, hij]
        · exact Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [heq, _root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        _root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
        signedPairVec_apply]
      simp [hij, Ne.symm hij, habsε]
    · by_cases hkj : k = j
      · subst hkj
        have heq : ∑ l ∈ Finset.univ.erase k,
            |(_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i k ε)).toMatrix k l| =
            |(_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i k ε)).toMatrix k i| := by
          refine Finset.sum_eq_single i (fun l hl hli ↦ ?_) (fun hik ↦ False.elim (hik ?_))
          · have hlk : l ≠ k := Finset.ne_of_mem_erase hl
            simp [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
              hlk, hli, Ne.symm hij]
          · exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [heq, _root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
          _root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
          signedPairVec_apply]
        simp [hij, Ne.symm hij, habsε, hε2]
      · have hoff : ∀ l ∈ Finset.univ.erase k,
            |(_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j ε)).toMatrix k l| = 0 := by
          intro l _
          simp [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
            hki, hkj]
        rw [Finset.sum_eq_zero hoff]
        simp [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
          hki, hkj]

/-- **Barker–Carlson decomposition** of any symmetric matrix `X : Matrix.SymmFrobenius ι` into
diagonal rank-one units and off-diagonal signed two-coordinate rank-one outer products. -/
theorem barker_carlson_eq (X : _root_.Matrix.SymmFrobenius ι) :
    let sgn : ι → ι → ℝ := fun i j ↦ if 0 ≤ X.toMatrix i j then 1 else -1
    X = (∑ i : ι, (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, |X.toMatrix i j|) •
          _root_.Matrix.SymmFrobenius.symmSingle i i) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((1 / 2 : ℝ) * |X.toMatrix i j|) •
            _root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j)) := by
  intro sgn
  have hsgn_sq : ∀ i j : ι, sgn i j * sgn i j = 1 := fun i j ↦ by
    dsimp [sgn]; split_ifs <;> norm_num
  have habs_mul_sgn : ∀ i j : ι, |X.toMatrix i j| * sgn i j = X.toMatrix i j := fun i j ↦ by
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  ext k l
  simp only [map_add, map_sum, map_smul, _root_.Matrix.add_apply, _root_.Matrix.sum_apply,
    _root_.Matrix.smul_apply, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    have hdiag_part : ∑ i : ι,
        (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, |X.toMatrix i j|) *
          (_root_.Matrix.SymmFrobenius.symmSingle i i).toMatrix k k =
        X.toMatrix k k - ∑ j ∈ Finset.univ.erase k, |X.toMatrix k j| := by
      refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
      · have hne : ¬ (i = k ∧ i = k) := fun ⟨h, _⟩ ↦ hik h
        rw [_root_.Matrix.SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.single_apply]
        simp only [hne, ↓reduceIte, mul_zero]
      · simp
    have hoff_inner : ∀ i : ι, ∀ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * |X.toMatrix i j| *
          (_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j))).toMatrix k k =
        (if i = k then (1 / 2 : ℝ) * |X.toMatrix k j| else 0) +
          (if j = k then (1 / 2 : ℝ) * |X.toMatrix i k| else 0) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply]
      by_cases h1 : i = k
      · subst h1
        simp [hij, hij.symm]
      · by_cases h2 : j = k
        · subst h2
          simp [h1, Ne.symm h1, hsgn_sq]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    have hsum_eq : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * |X.toMatrix i j| *
          (_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j))).toMatrix k k =
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if i = k then (1 / 2 : ℝ) * |X.toMatrix k j| else 0) +
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if j = k then (1 / 2 : ℝ) * |X.toMatrix i k| else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (hoff_inner i)
    have hs1 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if i = k then (1 / 2 : ℝ) * |X.toMatrix k j| else 0) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase k, |X.toMatrix k j| := by
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp [← Finset.mul_sum]
    have hs2 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if j = k then (1 / 2 : ℝ) * |X.toMatrix i k| else 0) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase k, |X.toMatrix k j| := by
      have Dinner : ∀ i : ι, (∑ j ∈ Finset.univ.erase i,
          if j = k then (1 / 2 : ℝ) * |X.toMatrix i k| else 0) =
          if i ∈ Finset.univ.erase k then (1 / 2 : ℝ) * |X.toMatrix k i| else 0 := fun i ↦ by
        by_cases hik : i = k
        · subst hik
          simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        · have hk_mem : k ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
          have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
          simp only [hi_mem, ↓reduceIte]
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
            (fun hnk ↦ False.elim (hnk hk_mem))]
          simp [X.toMatrix_apply_comm i k]
      simp_rw [Dinner, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ Finset.univ.erase k) =
          Finset.univ.erase k := by ext i; simp
      rw [hfilt, ← Finset.mul_sum]
    rw [hdiag_part, hsum_eq, hs1, hs2]
    ring
  · have hdiag_zero : ∑ i : ι,
        (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, |X.toMatrix i j|) *
          (_root_.Matrix.SymmFrobenius.symmSingle i i).toMatrix k l = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ¬ (i = k ∧ i = l) := fun ⟨hik, hil⟩ ↦ hkl (hik.symm.trans hil)
      rw [_root_.Matrix.SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.single_apply]
      simp only [hne, ↓reduceIte, mul_zero]
    have hoff_inner : ∀ i : ι, ∀ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * |X.toMatrix i j| *
          (_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j))).toMatrix k l =
        (if i = k ∧ j = l then (1 / 2 : ℝ) * X.toMatrix k l else 0) +
          (if i = l ∧ j = k then (1 / 2 : ℝ) * X.toMatrix k l else 0) := by
      intro i j _
      rw [_root_.Matrix.SymmFrobenius.toMatrix_outerSelf_apply, signedPairVec_apply,
        signedPairVec_apply]
      by_cases h1 : i = k ∧ j = l
      · rcases h1 with ⟨rfl, rfl⟩
        have hji : j ≠ i := Ne.symm hkl
        simp only [and_self, hkl, hji, ↓reduceIte]
        calc (1 / 2 : ℝ) * |X.toMatrix i j| * ((1 + sgn i j * 0) * (0 + sgn i j * 1))
          _ = (1 / 2 : ℝ) * (|X.toMatrix i j| * sgn i j) := by ring
          _ = (1 / 2 : ℝ) * X.toMatrix i j := by rw [habs_mul_sgn]
          _ = (1 / 2 : ℝ) * X.toMatrix i j + 0 := (add_zero _).symm
      · by_cases h2 : i = l ∧ j = k
        · rcases h2 with ⟨rfl, rfl⟩
          have hij : i ≠ j := Ne.symm hkl
          simp only [and_self, hkl, hij, ↓reduceIte]
          calc (1 / 2 : ℝ) * |X.toMatrix i j| * ((0 + sgn i j * 1) * (1 + sgn i j * 0))
            _ = (1 / 2 : ℝ) * (|X.toMatrix i j| * sgn i j) := by ring
            _ = (1 / 2 : ℝ) * X.toMatrix i j := by rw [habs_mul_sgn]
            _ = 0 + (1 / 2 : ℝ) * X.toMatrix j i := by rw [zero_add, X.toMatrix_apply_comm i j]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          by_cases hik : k = i
          · subst hik
            have hlj : l ≠ j := fun hlj ↦ h1 ⟨rfl, hlj.symm⟩
            have hlk : l ≠ k := Ne.symm hkl
            simp [hlk, hlj]
          · by_cases hkj : k = j
            · subst hkj
              have hli : l ≠ i := fun hli ↦ h2 ⟨hli.symm, rfl⟩
              have hlk : l ≠ k := Ne.symm hkl
              simp [hik, hli, hlk]
            · simp [hik, hkj]
    have hsum_eq : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * |X.toMatrix i j| *
          (_root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j))).toMatrix k l =
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if i = k ∧ j = l then (1 / 2 : ℝ) * X.toMatrix k l else 0) +
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if i = l ∧ j = k then (1 / 2 : ℝ) * X.toMatrix k l else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (hoff_inner i)
    have ht1 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if i = k ∧ j = l then (1 / 2 : ℝ) * X.toMatrix k l else 0) =
        (1 / 2 : ℝ) * X.toMatrix k l := by
      rw [Finset.sum_eq_single k (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hik])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl])
        (fun hl ↦ False.elim (hl (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)))]
      simp
    have ht2 : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          if i = l ∧ j = k then (1 / 2 : ℝ) * X.toMatrix k l else 0) =
        (1 / 2 : ℝ) * X.toMatrix k l := by
      rw [Finset.sum_eq_single l (fun i _ hil ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hil])
        (fun hl ↦ False.elim (hl (Finset.mem_univ l)))]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun hk ↦ False.elim (hk (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩)))]
      simp
    rw [hdiag_zero, hsum_eq, ht1, ht2]
    ring

/-- Every symmetric diagonally dominant matrix with nonnegative diagonal is positive semidefinite:
`PaperLib.ProperCone.ddCone ι ≤ ProperCone.psdCone ι`. -/
theorem ddCone_le_psdCone : ddCone ι ≤ _root_.ProperCone.psdCone ι := by
  intro X hX
  rw [mem_ddCone_iff] at hX
  rw [_root_.ProperCone.mem_psdCone_iff]
  exact X.isHermitian_toMatrix.posSemidef_of_isRowDiagDominant hX.1 hX.2

/-- **Frobenius inner duality of the diagonally dominant cone**:
`ProperCone.innerDual (ddCone ι : Set (Matrix.SymmFrobenius ι)) = ddDualCone ι`. -/
@[simp] theorem innerDual_ddCone :
    _root_.ProperCone.innerDual (ddCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      ddDualCone ι := by
  ext Y
  rw [_root_.ProperCone.mem_innerDual, mem_ddDualCone_iff]
  refine ⟨fun hY i j ↦ ?_, fun hY X hX ↦ ?_⟩
  · have hpos := hY (outerSelf_signedPairVec_mem_ddCone i j (.inl rfl))
    have hneg := hY (outerSelf_signedPairVec_mem_ddCone i j (.inr rfl))
    rw [inner_outerSelf_signedPairVec] at hpos hneg
    exact ⟨by linarith, by linarith⟩
  · change X ∈ ddCone ι at hX
    rw [mem_ddCone_iff_sum_abs_le] at hX
    let sgn : ι → ι → ℝ := fun i j ↦ if 0 ≤ X.toMatrix i j then 1 else -1
    have hbc : X = (∑ i : ι, (X.toMatrix i i - ∑ j ∈ Finset.univ.erase i, |X.toMatrix i j|) •
          _root_.Matrix.SymmFrobenius.symmSingle i i) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((1 / 2 : ℝ) * |X.toMatrix i j|) •
            _root_.Matrix.SymmFrobenius.outerSelf (signedPairVec i j (sgn i j)) :=
      barker_carlson_eq X
    rw [hbc, inner_add_left, sum_inner]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) ?_
    · rw [inner_smul_left, RCLike.conj_to_real]
      refine mul_nonneg (sub_nonneg.mpr (hX i)) ?_
      have hdiagY : 0 ≤ Y.toMatrix i i := by linarith [(hY i i).1]
      have hunit : inner ℝ (_root_.Matrix.SymmFrobenius.symmSingle i i) Y = Y.toMatrix i i := by
        rw [_root_.Matrix.SymmFrobenius.inner_eq_sum]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ Finset.sum_eq_zero fun l _ ↦ by
            have hne : ¬ (i = k ∧ i = l) := fun ⟨hik, _⟩ ↦ hki hik.symm
            rw [_root_.Matrix.SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.single_apply]
            simp only [hne, ↓reduceIte, zero_mul])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        rw [Finset.sum_eq_single i (fun l _ hli ↦ by
            rw [_root_.Matrix.SymmFrobenius.toMatrix_symmSingle_self, _root_.Matrix.single_apply]
            simp [Ne.symm hli])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
        simp
      exact hunit ▸ hdiagY
    · rw [sum_inner]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [sum_inner]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_outerSelf_signedPairVec]
      refine mul_nonneg (by positivity) ?_
      dsimp [sgn]
      split_ifs
      · linarith [(hY i j).1]
      · linarith [(hY i j).2]

/-- **Bipolar identity for the dual diagonally dominant cone**:
`ProperCone.innerDual (ddDualCone ι : Set (Matrix.SymmFrobenius ι)) = ddCone ι`. -/
@[simp] theorem innerDual_ddDualCone :
    _root_.ProperCone.innerDual (ddDualCone ι : Set (_root_.Matrix.SymmFrobenius ι)) =
      ddCone ι := by
  rw [← innerDual_ddCone, _root_.ProperCone.innerDual_innerDual]

end BarkerCarlsonAndDDDuality

end PaperLib.ProperCone
