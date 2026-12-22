module

public import PaperLib.Analysis.RadonTransform.DPlane
public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# Dual $d$-Plane Transform, Grassmannian Measure, and Normal Operator on $\mathbb{R}^n$

This module develops the real Grassmannian $G(n, d)$ of $d$-dimensional linear subspaces of
$\mathbb{R}^n$ (`MeasureTheory.GrassmannSubspace`), the canonical $O(n)$-invariant Haar-pushforward
probability measure (`MeasureTheory.grassmannMeasure`), the dual $d$-plane Radon transform
$R_d^*$ (`MeasureTheory.dualDPlaneTransform`), and the $d$-plane normal operator
$R_d^* R_d$ (`MeasureTheory.dPlaneNormal`), establishing:
1. Canonical coordinate $d$-subspace $\sigma_0 \le \mathbb{R}^n$, linear-isometry and $O(n)$ actions
   on $G(n, d)$, transitivity of the $O(n)$ action, and the canonical projection-induced compact
   Hausdorff second-countable Borel structure on $G(n, d)$.
2. Construction of `MeasureTheory.grassmannMeasure n d` as the pushforward of normalized Haar
   measure on $O(n)$, its $O(n)$-invariance, and uniqueness among $O(n)$-invariant probability
   measures on $G(n, d)$.
3. Linearity, translation covariance, and local support vanishing of the dual $d$-plane transform
   $R_d^*$ and normal operator $R_d^* R_d$.
4. Helgason's Riesz-potential kernel representation for $0 < d < n$:
   $$R_d^* R_d f(x) = \frac{\omega_{d-1}}{\omega_{n-1}} \int_{\mathbb{R}^n}
     f(y) \|x - y\|^{-(n - d)}\,dy
     = \frac{\omega_{d-1}}{\omega_{n-1}} \int_{\mathbb{R}^n}
     f(x - y) \|y\|^{-(n - d)}\,dy,$$
   $C^\infty$-smoothness of $R_d^* R_d f$ for $f \in C_c^\infty(\mathbb{R}^n, \mathbb{R})$, and a
   non-vacuity witness for every $0 < d < n$.

## Main declarations

- `MeasureTheory.GrassmannSubspace`, `MeasureTheory.canonicalDSubspace`,
  `MeasureTheory.finrank_canonicalDSubspace`, `MeasureTheory.canonicalGrassmannSubspace`,
  `MeasureTheory.GrassmannSubspace.mapIsometry`,
  `MeasureTheory.orthogonalGroupLinearIsometryEquiv`,
  `MeasureTheory.exists_orthogonalGroup_map_canonicalGrassmannSubspace`:
  real Grassmannian $G(n, d)$ and transitive $O(n)$ action.
- `MeasureTheory.orthogonalGroupHaarMeasure`, `MeasureTheory.grassmannMeasure`,
  `MeasureTheory.isProbabilityMeasure_grassmannMeasure`,
  `MeasureTheory.grassmannMeasure_map_mapIsometry`,
  `MeasureTheory.grassmannMeasure_map_orthogonalGroup`,
  `MeasureTheory.eq_grassmannMeasure_of_isProbabilityMeasure_of_mapIsometry`,
  `MeasureTheory.eq_grassmannMeasure_of_isProbabilityMeasure_of_orthogonalGroup`:
  canonical $O(n)$-invariant probability measure on $G(n, d)$ and its uniqueness.
- `MeasureTheory.dualDPlaneTransform`, `MeasureTheory.dPlaneNormal`,
  `MeasureTheory.dPlaneNormal_eq_zero_of_forall_inter_nonempty`:
  dual $d$-plane transform, normal operator, linearity, symmetries, and local vanishing.
- `MeasureTheory.integrable_mul_norm_sub_rpow`, `MeasureTheory.dPlaneNormal_eq_integral_riesz`,
  `MeasureTheory.dPlaneNormal_eq_integral_sub`,
  `MeasureTheory.contDiff_dPlaneNormal_of_hasCompactSupport`,
  `MeasureTheory.exists_dPlaneNormal_ne_zero`:
  Helgason's Riesz-potential kernel representation, $C^\infty$ smoothing, and non-vacuity.

## References

* Divyansh Agrawal, Nisha Singhal, *d-plane transform: unique and non-unique continuation*,
  arXiv:2502.07249 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section GrassmannianAndOrthogonalAction

open InnerProductSpace Module Filter Topology TopologicalSpace
open scoped Matrix ENNReal

/-- The real Grassmannian $G(n, d)$ of $d$-dimensional linear subspaces of $\mathbb{R}^n$. -/
def GrassmannSubspace (n d : ℕ) : Type :=
  {σ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) // Module.finrank ℝ σ = d}

/-- Extensionality for `MeasureTheory.GrassmannSubspace`. -/
@[ext]
theorem GrassmannSubspace.ext {n d : ℕ} {σ₁ σ₂ : GrassmannSubspace n d} (h : σ₁.val = σ₂.val) :
    σ₁ = σ₂ :=
  Subtype.ext h

/-- The canonical $d$-dimensional coordinate subspace
$\sigma_0 = \{x \in \mathbb{R}^n \mid \forall i \ge d,\, x_i = 0\}$. -/
def canonicalDSubspace (n d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i : Fin n, d ≤ i.val → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' c a ha i hi := by simp [ha i hi]

/-- Membership in `MeasureTheory.canonicalDSubspace`. -/
@[simp, grind =]
theorem mem_canonicalDSubspace_iff {n d : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ canonicalDSubspace n d ↔ ∀ i : Fin n, d ≤ i.val → x i = 0 := Iff.rfl

private noncomputable def canonicalDSubspaceEmbedding {n d : ℕ} (hd : d ≤ n) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val < d then y ⟨i.val, h⟩ else 0)
  map_add' y z := by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c y := by
    ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp
  norm_map' y := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val < d then y ⟨i.val, h⟩ else 0)‖ ^ 2 =
        ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      let emb : Fin d ↪ Fin n := ⟨fun k ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩,
        fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      have hsum : ∑ k : Fin d, (if h : (emb k).val < d then y.ofLp ⟨(emb k).val, h⟩ else 0) ^ 2 =
          ∑ i ∈ Finset.univ.map emb, (if h : i.val < d then y.ofLp ⟨i.val, h⟩ else 0) ^ 2 :=
        (Finset.sum_map Finset.univ emb (fun i ↦
          (if h : i.val < d then y.ofLp ⟨i.val, h⟩ else 0) ^ 2)).symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun i _ hi ↦ by
        have hnot : ¬ i.val < d := fun hlt ↦
          hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]), ← hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [emb]; split_ifs with hlt <;> [rfl; exact absurd k.isLt hlt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For $d \le n$, the canonical coordinate subspace `canonicalDSubspace n d` has dimension $d$. -/
theorem finrank_canonicalDSubspace {n d : ℕ} (hd : d ≤ n) :
    Module.finrank ℝ (canonicalDSubspace n d) = d := by
  have hrange : LinearMap.range (canonicalDSubspaceEmbedding hd).toLinearMap =
      canonicalDSubspace n d := by
    ext x
    simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, mem_canonicalDSubspace_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩ i hi; simp [canonicalDSubspaceEmbedding, Nat.not_lt.mpr hi]
    · refine ⟨WithLp.toLp 2 (fun k : Fin d ↦ x ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩), ?_⟩
      ext i; dsimp only [canonicalDSubspaceEmbedding, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      split_ifs with hlt <;> [rfl; exact (hx i (Nat.not_lt.mp hlt)).symm]
  rw [← hrange, (canonicalDSubspaceEmbedding hd).equivRange.toLinearEquiv.symm.finrank_eq,
    finrank_euclideanSpace_fin]

/-- The canonical coordinate subspace in `GrassmannSubspace n d` for $d \le n$. -/
def canonicalGrassmannSubspace {n d : ℕ} (hd : d ≤ n) : GrassmannSubspace n d :=
  ⟨canonicalDSubspace n d, finrank_canonicalDSubspace hd⟩

/-- Action of a linear isometry $A : \mathbb{R}^n \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$ on
`GrassmannSubspace n d` via $\sigma \mapsto A(\sigma)$. -/
noncomputable def GrassmannSubspace.mapIsometry {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : GrassmannSubspace n d) : GrassmannSubspace n d :=
  ⟨σ.val.map A.toLinearEquiv.toLinearMap, by
    rw [(Submodule.equivMapOfInjective _ A.injective σ.val).symm.finrank_eq, σ.property]⟩

/-- Underlying submodule of `GrassmannSubspace.mapIsometry`. -/
@[simp, grind =]
theorem GrassmannSubspace.mapIsometry_coe {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : GrassmannSubspace n d) :
    (σ.mapIsometry A).val = σ.val.map A.toLinearEquiv.toLinearMap := rfl

/-- The identity linear isometry acts trivially on `GrassmannSubspace n d`. -/
@[simp]
theorem GrassmannSubspace.mapIsometry_refl {n d : ℕ} (σ : GrassmannSubspace n d) :
    σ.mapIsometry (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) = σ := by
  ext x; simp

/-- Composition of linear isometries acts functorially on `GrassmannSubspace n d`. -/
theorem GrassmannSubspace.mapIsometry_trans {n d : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : GrassmannSubspace n d) :
    (σ.mapIsometry A).mapIsometry B = σ.mapIsometry (A.trans B) := by
  ext x; simp

/-- View an orthogonal matrix $U \in O(n)$ as a linear isometry equivalence of $\mathbb{R}^n$. -/
noncomputable def orthogonalGroupLinearIsometryEquiv {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U.val
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star U.val)
      left_inv := fun x ↦ by
        change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star U.val) *
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U.val) x = x
        rw [← map_mul, Unitary.star_mul_self_of_mem U.property, map_one]; rfl
      right_inv := fun x ↦ by
        change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U.val *
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star U.val)) x = x
        rw [← map_mul, Unitary.mul_star_self_of_mem U.property, map_one]; rfl }
  norm_map' := fun x ↦ by
    let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U.val
    have hinner : ⟪T x, T x⟫_ℝ = ⟪x, x⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪x, (ContinuousLinearMap.adjoint T * T) x⟫_ℝ = ⟪x, x⟫_ℝ
      rw [← ContinuousLinearMap.star_eq_adjoint]
      dsimp only [T]; rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem U.property,
          map_one]; rfl
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖T x‖ ^ 2 = ‖x‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]

/-- Pointwise evaluation of `MeasureTheory.orthogonalGroupLinearIsometryEquiv`. -/
@[simp, grind =]
theorem orthogonalGroupLinearIsometryEquiv_apply {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalGroupLinearIsometryEquiv U x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) U.val x := rfl

/-- The identity orthogonal matrix corresponds to `LinearIsometryEquiv.refl`. -/
@[simp]
theorem orthogonalGroupLinearIsometryEquiv_one (n : ℕ) :
    orthogonalGroupLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin n) ℝ) =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x; simp

/-- Multiplication in `Matrix.orthogonalGroup (Fin n) ℝ` corresponds to composition of linear
isometries. -/
theorem orthogonalGroupLinearIsometryEquiv_mul {n : ℕ}
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalGroupLinearIsometryEquiv (U * V) =
      (orthogonalGroupLinearIsometryEquiv V).trans (orthogonalGroupLinearIsometryEquiv U) := by
  ext x; simp

/-- Every linear isometry equivalence of $\mathbb{R}^n$ is represented by an orthogonal matrix
$U \in O(n)$. -/
theorem exists_orthogonalGroupLinearIsometryEquiv_eq {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalGroupLinearIsometryEquiv U = A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let U : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨A.toLinearMap.toMatrix b.toBasis b.toBasis, A.toMatrix_mem_unitaryGroup b b⟩
  refine ⟨U, LinearIsometryEquiv.ext fun x ↦ ?_⟩
  have hlin : Matrix.toEuclideanLin U.val = A.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix b.toBasis b.toBasis A.toLinearMap
  exact DFunLike.congr_fun hlin x

/-- **Transitivity of $O(n)$ on $G(n, d)$**: for $d \le n$, every $d$-dimensional subspace
$\sigma \in G(n, d)$ is the image of the canonical coordinate subspace $\sigma_0$ under some
$U \in O(n)$. -/
theorem exists_orthogonalGroup_map_canonicalGrassmannSubspace {n d : ℕ} (hd : d ≤ n)
    (σ : GrassmannSubspace n d) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U) = σ := by
  let b₁ : OrthonormalBasis (Fin d) ℝ ↥σ.val :=
    (stdOrthonormalBasis ℝ ↥σ.val).reindex (finCongr σ.property)
  have hperp_dim : Module.finrank ℝ ↥σ.valᗮ = n - d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal σ.val
    rw [σ.property, finrank_euclideanSpace_fin] at hsum; omega
  let b₂ : OrthonormalBasis (Fin (n - d)) ℝ ↥σ.valᗮ :=
    (stdOrthonormalBasis ℝ ↥σ.valᗮ).reindex (finCongr hperp_dim)
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if h : i.val < d then (b₁ ⟨i.val, h⟩).val else (b₂ ⟨i.val - d, by omega⟩).val
  have hv_lt {i : Fin n} (hi : i.val < d) : v i = (b₁ ⟨i.val, hi⟩).val := by
    dsimp only [v]; split_ifs; rfl
  have hv_ge {i : Fin n} (hi : d ≤ i.val) : v i = (b₂ ⟨i.val - d, by omega⟩).val := by
    dsimp only [v]; split_ifs with hlt <;> [exact absurd hlt (Nat.not_lt.mpr hi); rfl]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · rw [hv_lt hi, hv_lt hj]
      have h1 := (orthonormal_iff_ite.mp b₁.orthonormal) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simp only [Submodule.coe_inner] at h1; rw [h1]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin d) ≠ ⟨j.val, hj⟩ := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [hv_lt hi, hv_ge (Nat.not_lt.mp hj), ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ ⟨i.val, hi⟩).property (b₂ ⟨j.val -
          d, by omega⟩).property
    · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      rw [hv_ge (Nat.not_lt.mp hi), hv_lt hj, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact Submodule.inner_left_of_mem_orthogonal (b₁ ⟨j.val, hj⟩).property (b₂ ⟨i.val -
          d, by omega⟩).property
    · rw [hv_ge (Nat.not_lt.mp hi), hv_ge (Nat.not_lt.mp hj)]
      have h2 := (orthonormal_iff_ite.mp b₂.orthonormal) ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩
      simp only [Submodule.coe_inner] at h2; rw [h2]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - d, by omega⟩ : Fin (n - d)) ≠ ⟨j.val - d, by omega⟩ := fun h ↦
          hij (Fin.ext (by have := Fin.mk.inj h; omega))
        simp [hij, hne]
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    have hx_orth : ∀ i : Fin n, ⟪v i, x⟫_ℝ = 0 := fun i ↦
      (Submodule.mem_orthogonal (Submodule.span ℝ (Set.range v)) x).mp hx (v i)
        (Submodule.subset_span ⟨i, rfl⟩)
    have hdecomp := DFunLike.congr_fun
      (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := σ.val)) x
    simp only [ContinuousLinearMap.id_apply, add_apply] at hdecomp
    have hx_σ : σ.val.starProjection x = 0 := by
      let p : ↥σ.val := ⟨σ.val.starProjection x, Submodule.starProjection_apply_mem σ.val x⟩
      have hp_zero : p = 0 := by
        rw [← b₁.sum_repr p]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := hx_orth ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩
        rw [hv_lt k.isLt] at hk
        have horth : ⟪(b₁ k).val, σ.valᗮ.starProjection x⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal σ.val _).mp (Submodule.starProjection_apply_mem σ.valᗮ x) _
              (b₁ k).property
        have hrepr : b₁.repr p k = 0 := by
          rw [b₁.repr_apply_apply]
          change ⟪(b₁ k).val, σ.val.starProjection x⟫_ℝ = 0
          have hsum_k : ⟪(b₁ k).val, x⟫_ℝ = ⟪(b₁ k).val, σ.val.starProjection x⟫_ℝ := by
            conv_lhs => rw [hdecomp]
            rw [inner_add_right, horth, add_zero]
          rw [← hsum_k]; exact hk
        rw [hrepr, zero_smul]
      exact congrArg Subtype.val hp_zero
    have hx_perp : σ.valᗮ.starProjection x = 0 := by
      let q : ↥σ.valᗮ := ⟨σ.valᗮ.starProjection x, Submodule.starProjection_apply_mem σ.valᗮ x⟩
      have hq_zero : q = 0 := by
        rw [← b₂.sum_repr q]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := hx_orth ⟨d + k.val, by omega⟩
        rw [hv_ge (by dsimp; omega)] at hk
        have heq : (⟨d + k.val - d, by omega⟩ : Fin (n - d)) = k := Fin.ext (by dsimp; omega)
        rw [heq] at hk
        have horth : ⟪(b₂ k).val, σ.val.starProjection x⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal σ.val _).mp (b₂ k).property _
            (Submodule.starProjection_apply_mem σ.val x)
        have hrepr : b₂.repr q k = 0 := by
          rw [b₂.repr_apply_apply]
          change ⟪(b₂ k).val, σ.valᗮ.starProjection x⟫_ℝ = 0
          have hsum_k : ⟪(b₂ k).val, x⟫_ℝ = ⟪(b₂ k).val, σ.valᗮ.starProjection x⟫_ℝ := by
            conv_lhs => rw [hdecomp]
            rw [inner_add_right, horth, zero_add]
          rw [← hsum_k]; exact hk
        rw [hrepr, zero_smul]
      exact congrArg Subtype.val hq_zero
    simpa only [hx_σ, hx_perp, add_zero] using hdecomp
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_orth hv_bot
  let bStd := EuclideanSpace.basisFun (Fin n) ℝ
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    bStd.equiv b (Equiv.refl (Fin n))
  obtain ⟨U, hU⟩ := exists_orthogonalGroupLinearIsometryEquiv_eq A
  refine ⟨U, GrassmannSubspace.ext ?_⟩
  have hU_apply (i : Fin n) : orthogonalGroupLinearIsometryEquiv U (bStd i) = b i := by
    rw [hU]; simp [A]
  have hb_lt (k : Fin d) : b ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩ = (b₁ k).val := by
    simp [b, hv_lt (i := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩) k.isLt]
  ext x
  simp only [GrassmannSubspace.mapIsometry_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz_sum : z = ∑ k : Fin d, z ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩ •
        bStd ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩ := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hlt : i.val < d
      · rw [Finset.sum_eq_single ⟨i.val, hlt⟩]
        · simp [bStd]
        · intro k _ hk
          have hne : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩ : Fin n) ≠ i := fun h ↦
            hk (Fin.ext (Fin.mk.inj h))
          simp [bStd, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [(mem_canonicalDSubspace_iff z).mp hz i (Nat.not_lt.mp hlt), Finset.sum_eq_zero]
        intro k _
        have hne : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩ : Fin n) ≠ i := fun h ↦
          hlt (by rw [← h]; exact k.isLt)
        simp [bStd, hne]
    rw [hz_sum, map_sum]
    refine Submodule.sum_mem σ.val fun k _ ↦ ?_
    rw [map_smul, hU_apply, hb_lt]
    exact σ.val.smul_mem _ (b₁ k).property
  · let y : ↥σ.val := ⟨x, hx⟩
    let z : EuclideanSpace ℝ (Fin n) :=
      ∑ k : Fin d, (b₁.repr y k) • bStd ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩
    refine ⟨z, ?_, ?_⟩
    · change z ∈ canonicalDSubspace n d
      rw [mem_canonicalDSubspace_iff]; intro i hi
      dsimp only [z]; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_zero]
      intro k _
      have hne : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩ : Fin n) ≠ i := fun h ↦
        (Nat.not_lt.mpr hi) (by rw [← h]; exact k.isLt)
      simp [bStd, hne]
    · rw [map_sum]
      have hsum : ∑ k : Fin d, orthogonalGroupLinearIsometryEquiv U
          ((b₁.repr y k) • bStd ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd⟩) =
          (∑ k : Fin d, (b₁.repr y k) • b₁ k).val := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, hU_apply, hb_lt]; rfl
      rw [hsum, b₁.sum_repr y]

section TopologyAndBorel

/-- Orthogonal projection map $\sigma \mapsto \mathrm{proj}_\sigma \in \mathcal{B}(\mathbb{R}^n)$
embedding `GrassmannSubspace n d` into bounded linear operators on $\mathbb{R}^n$. -/
noncomputable def GrassmannSubspace.toStarProjection {n d : ℕ} (σ : GrassmannSubspace n d) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  σ.val.starProjection

private lemma toStarProjection_injective {n d : ℕ} :
    Function.Injective (GrassmannSubspace.toStarProjection (n := n) (d := d)) := by
  intro σ₁ σ₂ h; apply GrassmannSubspace.ext; ext x
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff]
  exact iff_of_eq (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
    T x = x) h)

/-- Canonical topology on `GrassmannSubspace n d` induced by the orthogonal projection map
$\sigma \mapsto \mathrm{proj}_\sigma \in \mathcal{B}(\mathbb{R}^n)$. -/
noncomputable scoped instance instTopologicalSpaceGrassmannSubspace {n d : ℕ} :
    TopologicalSpace (GrassmannSubspace n d) :=
  TopologicalSpace.induced (GrassmannSubspace.toStarProjection (n := n) (d := d)) inferInstance

private lemma isInducing_toStarProjection {n d : ℕ} :
    Topology.IsInducing (GrassmannSubspace.toStarProjection (n := n) (d := d)) :=
  ⟨rfl⟩

private lemma isEmbedding_toStarProjection {n d : ℕ} :
    Topology.IsEmbedding (GrassmannSubspace.toStarProjection (n := n) (d := d)) :=
  ⟨isInducing_toStarProjection, toStarProjection_injective⟩

/-- `GrassmannSubspace n d` is Hausdorff under its projection-induced topology. -/
scoped instance instT2SpaceGrassmannSubspace {n d : ℕ} :
    T2Space (GrassmannSubspace n d) :=
  isEmbedding_toStarProjection.t2Space

/-- `GrassmannSubspace n d` is second-countable under its projection-induced topology. -/
scoped instance instSecondCountableTopologyGrassmannSubspace {n d : ℕ} :
    SecondCountableTopology (GrassmannSubspace n d) :=
  isInducing_toStarProjection.secondCountableTopology

private abbrev OrthogonalGroup (n : ℕ) := unitary (Matrix (Fin n) (Fin n) ℝ)

private instance instContinuousMulMatrix (n : ℕ) :
    ContinuousMul (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.mul_apply]; fun_prop⟩

private instance instContinuousStarMatrix (n : ℕ) :
    ContinuousStar (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))⟩

private lemma isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (OrthogonalGroup n : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset isClosed_unitary
    fun U hU i j ↦ ?_
  have hdiag : (star U * U) j j = 1 := by
    rw [Unitary.star_mul_self_of_mem hU, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hdiag
  have hsq : U i j * U i j ≤ 1 := by
    rw [← hdiag]; exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (U k j)) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

scoped instance instIsTopologicalGroupUnitaryMatrix (n : ℕ) :
    IsTopologicalGroup (unitary (Matrix (Fin n) (Fin n) ℝ)) :=
  { continuous_mul := continuous_induced_rng.mpr
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))
    continuous_inv := continuous_induced_rng.mpr
      (continuous_star.comp continuous_subtypeVal) }

scoped instance instCompactSpaceUnitaryMatrix (n : ℕ) :
    CompactSpace (unitary (Matrix (Fin n) (Fin n) ℝ)) :=
  isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup n)

private instance instSecondCountableOrthogonalGroup (n : ℕ) :
    SecondCountableTopology (OrthogonalGroup n) := by
  let e : Matrix (Fin n) (Fin n) ℝ ≃ₜ (Fin n → Fin n → ℝ) :=
    { toEquiv := Equiv.refl _
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_apply i) }
  have hsc : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    e.isInducing.secondCountableTopology
  exact @TopologicalSpace.Subtype.secondCountableTopology (Matrix (Fin n) (Fin n) ℝ) _
    (OrthogonalGroup n : Set (Matrix (Fin n) (Fin n) ℝ)) hsc

private lemma toStarProjection_mapIsometry_eq {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : GrassmannSubspace n d) :
    (σ.mapIsometry A).toStarProjection =
      A.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        σ.toStarProjection ∘L A.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  dsimp only [GrassmannSubspace.toStarProjection]
  simp only [ContinuousLinearMap.comp_apply]
  have hx := DFunLike.congr_fun
    (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := σ.val)) (A.symm x)
  simp only [ContinuousLinearMap.id_apply, add_apply] at hx
  have hdecomp : x =
      A (σ.val.starProjection (A.symm x)) + A (σ.valᗮ.starProjection (A.symm x)) := by
    calc
      x = A (A.symm x) := (A.apply_symm_apply x).symm
      _ = A (σ.val.starProjection (A.symm x) + σ.valᗮ.starProjection (A.symm x)) := by rw [← hx]
      _ = A (σ.val.starProjection (A.symm x)) + A (σ.valᗮ.starProjection (A.symm x)) :=
          map_add _ _ _
  have hmem1 : A (σ.val.starProjection (A.symm x)) ∈ (σ.mapIsometry A).val :=
    ⟨σ.val.starProjection (A.symm x), Submodule.starProjection_apply_mem σ.val _, rfl⟩
  have hmem2 : A (σ.valᗮ.starProjection (A.symm x)) ∈ (σ.mapIsometry A).valᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w ⟨y, hy, rfl⟩
    change ⟪A y, A (σ.valᗮ.starProjection (A.symm x))⟫_ℝ = 0
    rw [A.inner_map_map]
    exact (Submodule.mem_orthogonal σ.val _).mp (Submodule.starProjection_apply_mem σ.valᗮ _) y hy
  have horth_proj :
      (σ.mapIsometry A).val.starProjection (A (σ.valᗮ.starProjection (A.symm x))) = 0 := by
    have hp := Submodule.starProjection_orthogonal_val (K := (σ.mapIsometry A).val)
      (A (σ.valᗮ.starProjection (A.symm x)))
    rw [Submodule.starProjection_eq_self_iff.mpr hmem2] at hp
    exact sub_eq_self.mp hp.symm
  conv_lhs => rw [hdecomp]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem1, horth_proj, add_zero]
  rfl

private lemma continuous_toEuclideanCLM (n : ℕ) :
    Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap

private lemma continuous_orthogonalGroup_action_grassmann (n d : ℕ) :
    Continuous (fun p : OrthogonalGroup n × GrassmannSubspace n d ↦
      p.2.mapIsometry (orthogonalGroupLinearIsometryEquiv p.1)) := by
  rw [isInducing_toStarProjection.continuous_iff]
  let E := EuclideanSpace ℝ (Fin n)
  let compBilin : (E →L[ℝ] E) × (E →L[ℝ] E) → E →L[ℝ] E :=
    fun q ↦ ContinuousLinearMap.compL ℝ E E E q.1 q.2
  have hcomp_cont : Continuous compBilin :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂
  have h1 : Continuous (fun p : OrthogonalGroup n × GrassmannSubspace n d ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) p.1.val : E →L[ℝ] E)) :=
    (continuous_toEuclideanCLM n).comp (continuous_subtypeVal.comp continuous_fst)
  have h2 : Continuous (fun p : OrthogonalGroup n × GrassmannSubspace n d ↦
      p.2.toStarProjection) :=
    isInducing_toStarProjection.continuous.comp continuous_snd
  have h3 : Continuous (fun p : OrthogonalGroup n × GrassmannSubspace n d ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (star p.1.val) : E →L[ℝ] E)) :=
    (continuous_toEuclideanCLM n).comp
      (continuous_star.comp (continuous_subtypeVal.comp continuous_fst))
  exact (hcomp_cont.comp (h1.prodMk (hcomp_cont.comp (h2.prodMk h3)))).congr fun p ↦ by
    dsimp only [Function.comp_apply, compBilin]
    rw [toStarProjection_mapIsometry_eq]
    exact ContinuousLinearMap.ext fun _ ↦ rfl

private lemma continuous_mapIsometry_orthogonalGroup {n d : ℕ} (U : OrthogonalGroup n) :
    Continuous (GrassmannSubspace.mapIsometry (d := d) (orthogonalGroupLinearIsometryEquiv U)) :=
  ((continuous_orthogonalGroup_action_grassmann n d).comp
    ((continuous_const (y := U)).prodMk continuous_id)).congr fun _ ↦ by
    dsimp only [Function.comp_apply]; rfl

private lemma continuous_mapIsometry_grassmann {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (GrassmannSubspace.mapIsometry (d := d) A) := by
  obtain ⟨U, rfl⟩ := exists_orthogonalGroupLinearIsometryEquiv_eq A
  exact continuous_mapIsometry_orthogonalGroup U

private lemma continuous_orbit_canonicalGrassmann {n d : ℕ} (hd : d ≤ n) :
    Continuous (fun U : OrthogonalGroup n ↦
      (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U)) :=
  ((continuous_orthogonalGroup_action_grassmann n d).comp
    (continuous_id.prodMk (continuous_const (y := canonicalGrassmannSubspace hd)))).congr fun _ ↦ by
    dsimp only [Function.comp_apply]; rfl

/-- `GrassmannSubspace n d` is compact under its projection-induced topology. -/
scoped instance instCompactSpaceGrassmannSubspace {n d : ℕ} :
    CompactSpace (GrassmannSubspace n d) := by
  by_cases hd : d ≤ n
  · refine ⟨?_⟩
    have hsurj : Set.range (fun U : OrthogonalGroup n ↦
        (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U)) =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun σ ↦ exists_orthogonalGroup_map_canonicalGrassmannSubspace hd σ
    rw [← hsurj]; exact isCompact_range (continuous_orbit_canonicalGrassmann hd)
  · have : IsEmpty (GrassmannSubspace n d) := ⟨fun σ ↦ by
      have hle : Module.finrank ℝ σ.val ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.finrank_le σ.val
      rw [σ.property, finrank_euclideanSpace_fin] at hle; omega⟩
    infer_instance

/-- Canonical Borel measurable space on `GrassmannSubspace n d`. -/
noncomputable scoped instance instMeasurableSpaceGrassmannSubspace {n d : ℕ} :
    MeasurableSpace (GrassmannSubspace n d) :=
  borel (GrassmannSubspace n d)

/-- `GrassmannSubspace n d` is a Borel space with respect to its projection-induced topology. -/
scoped instance instBorelSpaceGrassmannSubspace {n d : ℕ} :
    BorelSpace (GrassmannSubspace n d) := ⟨rfl⟩

end TopologyAndBorel

end GrassmannianAndOrthogonalAction

section GrassmannianHaarMeasure

open InnerProductSpace Module Filter Topology TopologicalSpace MeasureTheory.Measure
open scoped Matrix ENNReal

/-- Normalized Haar probability measure on the compact orthogonal group $O(n)$. -/
noncomputable def orthogonalGroupHaarMeasure (n : ℕ) :
    Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  haarMeasure (⊤ : PositiveCompacts (unitary (Matrix (Fin n) (Fin n) ℝ)))

instance isHaarMeasure_orthogonalGroupHaarMeasure (n : ℕ) :
    IsHaarMeasure (orthogonalGroupHaarMeasure n) := isHaarMeasure_haarMeasure _

/-- `orthogonalGroupHaarMeasure n` is a probability measure on $O(n)$. -/
instance isProbabilityMeasure_orthogonalGroupHaarMeasure (n : ℕ) :
    IsProbabilityMeasure (orthogonalGroupHaarMeasure n) where
  measure_univ := by rw [orthogonalGroupHaarMeasure, ← PositiveCompacts.coe_top, haarMeasure_self]

private lemma isMulRightInvariant_orthogonalGroupHaarMeasure (n : ℕ) :
    IsMulRightInvariant (orthogonalGroupHaarMeasure n) := by
  refine ⟨fun g ↦ ?_⟩
  let g' : OrthogonalGroup n := g
  let νg : Measure (OrthogonalGroup n) := (orthogonalGroupHaarMeasure n).map (· * g')
  have hmulR : Measurable (fun x : OrthogonalGroup n ↦ x * g') :=
    (Homeomorph.mulRight g').measurable
  have hmulL (h : OrthogonalGroup n) : Measurable (fun x : OrthogonalGroup n ↦ h * x) :=
    (Homeomorph.mulLeft h).measurable
  have : IsMulLeftInvariant νg := ⟨fun h ↦ by
    dsimp only [νg]; rw [Measure.map_map (hmulL h) hmulR]
    have hcomp : ((fun x : OrthogonalGroup n ↦ h * x) ∘ (· * g')) =
        ((· * g') ∘ fun x ↦ h * x) := funext fun x ↦ by simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmulR (hmulL h),
      map_mul_left_eq_self (orthogonalGroupHaarMeasure n) h]⟩
  have : IsFiniteMeasure νg := Measure.isFiniteMeasure_map (orthogonalGroupHaarMeasure n) _
  have huniq := haarMeasure_unique νg (⊤ : PositiveCompacts (OrthogonalGroup n))
  have htop : νg (⊤ : PositiveCompacts (OrthogonalGroup n)) = 1 := by
    dsimp only [νg]
    rw [PositiveCompacts.coe_top, Measure.map_apply hmulR MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  exact huniq.trans (by rw [htop, one_smul]; rfl)

private theorem eq_of_isProbabilityMeasure_of_transitive_compact_action
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure G) [IsProbabilityMeasure ν] [IsMulRightInvariant ν]
    (act : G → X → X) (hcont : Continuous (fun p : G × X ↦ act p.1 p.2))
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (htrans : ∀ x y : X, ∃ g : G, act g x = y)
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hinv₁ : ∀ g : G, μ₁.map (act g) = μ₁) (hinv₂ : ∀ g : G, μ₂.map (act g) = μ₂) :
    μ₁ = μ₂ := by
  ext s hs
  let F : G × X → ℝ := fun p ↦ s.indicator (fun _ ↦ (1 : ℝ)) (act p.1 p.2)
  have hF_meas : Measurable F := (measurable_const.indicator hs).comp hcont.measurable
  have hF_int (μ : Measure X) [IsProbabilityMeasure μ] : Integrable F (ν.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have huniv_one (μ : Measure X) [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  have h_eval (μ : Measure X) [IsProbabilityMeasure μ] (hinv : ∀ g : G, μ.map (act g) = μ) :
      μ.real s = ∫ x : X, (∫ g : G, F (g, x) ∂ν) ∂μ := by
    have hact_g (g : G) : Measurable (act g) :=
      (hcont.comp (continuous_const.prodMk continuous_id)).measurable
    have hlhs : ∫ p : G × X, F p ∂(ν.prod μ) = μ.real s := by
      rw [integral_prod F (hF_int μ)]
      have hinner (g : G) : ∫ x : X, F (g, x) ∂μ = μ.real s := by
        dsimp only [F]
        rw [← integral_map (hact_g g).aemeasurable
          (measurable_const.indicator hs).aestronglyMeasurable, hinv g,
          integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
      simp_rw [hinner]; rw [integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul]
    rw [← hlhs, integral_prod_symm F (hF_int μ)]
  have h_const_g (x y : X) : ∫ g : G, F (g, x) ∂ν = ∫ g : G, F (g, y) ∂ν := by
    obtain ⟨h, rfl⟩ := htrans y x
    have hcomp : (fun g : G ↦ F (g, act h y)) = fun g : G ↦ F (g * h, y) := by
      ext g; dsimp only [F]; rw [hmul]
    rw [hcomp, integral_mul_right_eq_self (fun g : G ↦ F (g, y)) h]
  have h1 := h_eval μ₁ hinv₁; have h2 := h_eval μ₂ hinv₂
  rcases isEmpty_or_nonempty X with hemp | ⟨⟨x₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty s]
  · have hr (μ : Measure X) [IsProbabilityMeasure μ] :
        ∫ x : X, (∫ g : G, F (g, x) ∂ν) ∂μ = ∫ g : G, F (g, x₀) ∂ν := by
      simp_rw [fun x ↦ h_const_g x x₀]; rw [integral_const, smul_eq_mul, huniv_one μ, one_mul]
    rw [hr μ₁] at h1; rw [hr μ₂] at h2
    exact (MeasureTheory.measureReal_eq_measureReal_iff).mp (h1.trans h2.symm)

/-- Canonical $O(n)$-invariant probability measure on the real Grassmannian $G(n, d)$, defined
for $d \le n$ as the pushforward of normalized Haar measure on $O(n)$ acting on the canonical
$d$-dimensional coordinate subspace $\sigma_0$ (and $0$ when $d > n$). -/
noncomputable def grassmannMeasure (n d : ℕ) : Measure (GrassmannSubspace n d) :=
  if hd : d ≤ n then
    (orthogonalGroupHaarMeasure n).map (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U))
  else 0

/-- For $d \le n$, `grassmannMeasure n d` is the pushforward of `orthogonalGroupHaarMeasure n`
under the orbit map $U \mapsto U(\sigma_0)$. -/
theorem grassmannMeasure_eq_map {n d : ℕ} (hd : d ≤ n) :
    grassmannMeasure n d =
      (orthogonalGroupHaarMeasure n).map (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U)) := by
  simp [grassmannMeasure, hd]

/-- For $d \le n$, `grassmannMeasure n d` is a probability measure on $G(n, d)$. -/
theorem isProbabilityMeasure_grassmannMeasure {n d : ℕ} (hd : d ≤ n) :
    IsProbabilityMeasure (grassmannMeasure n d) := by
  rw [grassmannMeasure_eq_map hd]
  exact ⟨by rw [Measure.map_apply (continuous_orbit_canonicalGrassmann hd).measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **$O(n)$-invariance of `grassmannMeasure n d`** under arbitrary linear isometry equivalences
$A : \mathbb{R}^n \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$. -/
theorem grassmannMeasure_map_mapIsometry (n d : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (grassmannMeasure n d).map (GrassmannSubspace.mapIsometry A) = grassmannMeasure n d := by
  by_cases hd : d ≤ n
  · obtain ⟨V, rfl⟩ := exists_orthogonalGroupLinearIsometryEquiv_eq A
    let V' : OrthogonalGroup n := V
    rw [grassmannMeasure_eq_map hd]
    have horb := continuous_orbit_canonicalGrassmann (n := n) hd
    rw [Measure.map_map (continuous_mapIsometry_orthogonalGroup V').measurable horb.measurable]
    have hcomp : (GrassmannSubspace.mapIsometry (orthogonalGroupLinearIsometryEquiv V') ∘
        fun U : OrthogonalGroup n ↦
          (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U)) =
        (fun U : OrthogonalGroup n ↦
          (canonicalGrassmannSubspace hd).mapIsometry (orthogonalGroupLinearIsometryEquiv U)) ∘
          fun U ↦ V' * U :=
      funext fun U ↦ by
        simp [GrassmannSubspace.mapIsometry_trans, orthogonalGroupLinearIsometryEquiv_mul]
    rw [hcomp, show (fun U : OrthogonalGroup n ↦ V' * U) = ⇑(Homeomorph.mulLeft V') from rfl,
      ← Measure.map_map horb.measurable (Homeomorph.mulLeft V').measurable]
    congr 1; exact map_mul_left_eq_self (orthogonalGroupHaarMeasure n) V'
  · simp [grassmannMeasure, hd]

/-- **$O(n)$-invariance of `grassmannMeasure n d`** under `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem grassmannMeasure_map_orthogonalGroup (n d : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (grassmannMeasure n d).map
        (GrassmannSubspace.mapIsometry (orthogonalGroupLinearIsometryEquiv U)) =
      grassmannMeasure n d :=
  grassmannMeasure_map_mapIsometry n d (orthogonalGroupLinearIsometryEquiv U)

/-- **Uniqueness of the $O(n)$-invariant probability measure on $G(n, d)$** (under linear
isometry equivalences): for $d \le n$, `grassmannMeasure n d` is the unique Borel probability
measure on $G(n, d)$ invariant under all linear isometries of $\mathbb{R}^n$. -/
theorem eq_grassmannMeasure_of_isProbabilityMeasure_of_mapIsometry {n d : ℕ} (hd : d ≤ n)
    (μ : Measure (GrassmannSubspace n d)) [IsProbabilityMeasure μ]
    (hinv : ∀ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      μ.map (GrassmannSubspace.mapIsometry A) = μ) :
    μ = grassmannMeasure n d := by
  have : IsMulRightInvariant (orthogonalGroupHaarMeasure n) :=
    isMulRightInvariant_orthogonalGroupHaarMeasure n
  have : IsProbabilityMeasure (grassmannMeasure n d) := isProbabilityMeasure_grassmannMeasure hd
  exact eq_of_isProbabilityMeasure_of_transitive_compact_action (orthogonalGroupHaarMeasure n)
    (fun U σ ↦ σ.mapIsometry (orthogonalGroupLinearIsometryEquiv U))
    (continuous_orthogonalGroup_action_grassmann n d)
    (fun U V σ ↦ by
      simp [GrassmannSubspace.mapIsometry_trans, orthogonalGroupLinearIsometryEquiv_mul])
    (fun σ₁ σ₂ ↦ by
      obtain ⟨U₁, rfl⟩ := exists_orthogonalGroup_map_canonicalGrassmannSubspace hd σ₁
      obtain ⟨U₂, rfl⟩ := exists_orthogonalGroup_map_canonicalGrassmannSubspace hd σ₂
      exact ⟨U₂ * U₁⁻¹, by
        simp [GrassmannSubspace.mapIsometry_trans, ← orthogonalGroupLinearIsometryEquiv_mul]⟩)
    (fun U ↦ hinv (orthogonalGroupLinearIsometryEquiv U)) (grassmannMeasure_map_orthogonalGroup n d)

/-- **Uniqueness of the $O(n)$-invariant probability measure on $G(n, d)$** (under
`Matrix.orthogonalGroup (Fin n) ℝ`). -/
theorem eq_grassmannMeasure_of_isProbabilityMeasure_of_orthogonalGroup {n d : ℕ} (hd : d ≤ n)
    (μ : Measure (GrassmannSubspace n d)) [IsProbabilityMeasure μ]
    (hinv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      μ.map (GrassmannSubspace.mapIsometry (orthogonalGroupLinearIsometryEquiv U)) = μ) :
    μ = grassmannMeasure n d :=
  eq_grassmannMeasure_of_isProbabilityMeasure_of_mapIsometry hd μ fun A ↦ by
    obtain ⟨U, rfl⟩ := exists_orthogonalGroupLinearIsometryEquiv_eq A; exact hinv U

end GrassmannianHaarMeasure

section DualTransformAndNormalOperator

open InnerProductSpace Module

variable {n d : ℕ}

/-- The dual $d$-plane Radon transform (backprojection operator)
$(R_d^* \varphi)(x) = \int_{G(n, d)} \varphi(\sigma + \mathrm{proj}_{\sigma^\perp}(x))\,
d\gamma(\sigma)$, averaging $\varphi$ over all affine $d$-planes through $x \in \mathbb{R}^n$. -/
noncomputable def dualDPlaneTransform {n d : ℕ}
    (φ : AffineDPlane n d → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ σ : GrassmannSubspace n d, φ
      (AffineDPlane.ofSubmoduleOffset σ.val σ.property x) ∂grassmannMeasure n d

/-- Function-level unfolding of `MeasureTheory.dualDPlaneTransform`. -/
lemma dualDPlaneTransform_def (φ : AffineDPlane n d → ℝ) :
    dualDPlaneTransform φ = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ σ : GrassmannSubspace n d,
        φ (AffineDPlane.ofSubmoduleOffset σ.val σ.property x) ∂grassmannMeasure n d := rfl

/-- Pointwise evaluation of `MeasureTheory.dualDPlaneTransform`. -/
@[simp, grind =]
theorem dualDPlaneTransform_apply (φ : AffineDPlane n d → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dualDPlaneTransform φ x =
      ∫ σ : GrassmannSubspace n d,
        φ (AffineDPlane.ofSubmoduleOffset σ.val σ.property x) ∂grassmannMeasure n d := rfl

/-- The dual $d$-plane transform of the zero function vanishes everywhere. -/
theorem dualDPlaneTransform_zero (x : EuclideanSpace ℝ (Fin n)) :
    dualDPlaneTransform (0 : AffineDPlane n d → ℝ) x = 0 := by simp [dualDPlaneTransform_apply]

/-- Additivity of `MeasureTheory.dualDPlaneTransform`. -/
theorem dualDPlaneTransform_add {φ ψ : AffineDPlane n d → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hφ : Integrable (fun σ : GrassmannSubspace n d ↦
      φ (AffineDPlane.ofSubmoduleOffset σ.val σ.property x)) (grassmannMeasure n d))
    (hψ : Integrable (fun σ : GrassmannSubspace n d ↦
      ψ (AffineDPlane.ofSubmoduleOffset σ.val σ.property x)) (grassmannMeasure n d)) :
    dualDPlaneTransform (φ + ψ) x = dualDPlaneTransform φ x + dualDPlaneTransform ψ x := by
  simp only [dualDPlaneTransform_apply, Pi.add_apply]; exact integral_add hφ hψ

/-- Real homogeneity of `MeasureTheory.dualDPlaneTransform`. -/
theorem dualDPlaneTransform_smul (c : ℝ) (φ : AffineDPlane n d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dualDPlaneTransform (c • φ) x = c * dualDPlaneTransform φ x := by
  simp only [dualDPlaneTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- The $d$-plane normal operator $(R_d^* R_d f)(x) =
\mathrm{dualDPlaneTransform}\;(\mathrm{dPlaneTransform}\; f)\; x$. -/
noncomputable def dPlaneNormal {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dualDPlaneTransform (d := d) (dPlaneTransform (d := d) f) x

/-- Function-level unfolding of `MeasureTheory.dPlaneNormal`. -/
lemma dPlaneNormal_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    dPlaneNormal (d := d) f = fun x : EuclideanSpace ℝ (Fin n) ↦
      dualDPlaneTransform (d := d) (dPlaneTransform (d := d) f) x := rfl

/-- Pointwise evaluation of `MeasureTheory.dPlaneNormal`. -/
@[simp, grind =]
theorem dPlaneNormal_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) f x =
      ∫ σ : GrassmannSubspace n d,
        dPlaneTransform (d := d) f (AffineDPlane.ofSubmoduleOffset σ.val σ.property x)
          ∂grassmannMeasure n d := rfl

/-- The normal operator $R_d^* R_d$ maps the zero function to zero. -/
theorem dPlaneNormal_zero (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by simp [dPlaneNormal_apply]

/-- Real homogeneity of `MeasureTheory.dPlaneNormal`. -/
theorem dPlaneNormal_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) (c • f) x = c * dPlaneNormal (d := d) f x := by
  simp only [dPlaneNormal_apply, dPlaneTransform_smul, integral_const_mul]

/-- Translation covariance of the $d$-plane normal operator:
$(R_d^* R_d f)(x + v) = (R_d^* R_d (f(\cdot + v)))(x)$. -/
theorem dPlaneNormal_translate (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) f (x + v) = dPlaneNormal (d := d) (fun z ↦ f (z + v)) x := by
  simp only [dPlaneNormal_apply]; congr 1 with σ
  have hplane : AffineDPlane.ofSubmoduleOffset σ.val σ.property (x + v) =
      (AffineDPlane.ofSubmoduleOffset σ.val σ.property x).translate v := by
    refine AffineDPlane.ext rfl ?_
    simp only [AffineDPlane.ofSubmoduleOffset_offset, AffineDPlane.translate_offset,
      AffineDPlane.ofSubmoduleOffset_dir, map_add]
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem σ.valᗮ x)]
  rw [hplane, dPlaneTransform_translate]

/-- **Local vanishing of the normal operator**: if $R_d f(\xi) = 0$ for every affine $d$-plane
$\xi$ meeting a set $U \subseteq \mathbb{R}^n$, then $(R_d^* R_d f)(x) = 0$ for every $x \in U$. -/
theorem dPlaneNormal_eq_zero_of_forall_inter_nonempty
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : ∀ ξ : AffineDPlane n d, (ξ.carrier ∩ U).Nonempty → dPlaneTransform f ξ = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    dPlaneNormal (d := d) f x = 0 := by
  rw [dPlaneNormal_apply]
  simp_rw [fun σ : GrassmannSubspace n d ↦
    h0 _ ⟨x, AffineDPlane.mem_ofSubmoduleOffset_carrier σ.val σ.property x, hx⟩]
  exact integral_zero _ _
end DualTransformAndNormalOperator

section RieszPotentialAndSmoothness

open InnerProductSpace Module Filter Topology TauCeti TauCeti.Probability MeasureTheory.Measure
open scoped Matrix ENNReal ContDiff

private instance instCompactSpaceUnitSphere (n : ℕ) :
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

private lemma continuous_orthogonalGroup_unitSphere_action (n : ℕ) :
    Continuous (fun p : OrthogonalGroup n × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (orthogonalGroupLinearIsometryEquiv p.1).unitSphereEquiv p.2) := by
  rw [continuous_induced_rng]
  exact ((Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).congr fun p ↦
    (LinearIsometryEquiv.coe_unitSphereEquiv_apply
      (orthogonalGroupLinearIsometryEquiv p.1) p.2).symm

private lemma eq_uniformSphereMeasure_of_isProbabilityMeasure_of_orthogonalGroup {n : ℕ}
    (hn : 1 ≤ n) (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    [IsProbabilityMeasure μ]
    (hinv : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      μ.map ((orthogonalGroupLinearIsometryEquiv U).unitSphereEquiv) = μ) :
    μ = uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have : IsMulRightInvariant (orthogonalGroupHaarMeasure n) :=
    isMulRightInvariant_orthogonalGroupHaarMeasure n
  refine eq_of_isProbabilityMeasure_of_transitive_compact_action (orthogonalGroupHaarMeasure n)
    (fun (U : OrthogonalGroup n) u ↦ (orthogonalGroupLinearIsometryEquiv U).unitSphereEquiv u)
    (continuous_orthogonalGroup_unitSphere_action n)
    (fun U V u ↦ Subtype.ext <| by simp [orthogonalGroupLinearIsometryEquiv_mul])
    (fun u v ↦ ?_) hinv (fun U ↦ ?_)
  · let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ℝ ∙ ((u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))))ᗮ.reflection
    obtain ⟨U, hU⟩ := exists_orthogonalGroupLinearIsometryEquiv_eq A
    refine ⟨U, Subtype.ext ?_⟩
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, hU]
    simpa [A] using Submodule.reflection_sub
      ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm)
  · have hsub : (⇑(orthogonalGroupLinearIsometryEquiv U).unitSphereEquiv) =
        Subtype.map (orthogonalGroupLinearIsometryEquiv U) (fun x hx ↦ by
          rw [mem_sphere_zero_iff_norm, (orthogonalGroupLinearIsometryEquiv U).norm_map]
          exact mem_sphere_zero_iff_norm.mp hx) :=
      funext fun u ↦ Subtype.ext
        (LinearIsometryEquiv.coe_unitSphereEquiv_apply (orthogonalGroupLinearIsometryEquiv U) u)
    rw [hsub]; exact (orthogonalGroupLinearIsometryEquiv U).map_uniformSphereMeasure

private lemma rpow_nat_sub_one_mul {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) {r : ℝ} (hr : 0 < r) :
    r ^ (d - 1) = r ^ (n - 1) * r ^ (-((n : ℝ) - (d : ℝ))) := by
  rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_natCast r (n - 1),
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← Real.rpow_add hr]
  congr 1; ring

private lemma integrable_indicator_ball_rpow {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    (C R : ℝ) :
    Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun y : EuclideanSpace ℝ (Fin n) ↦ C * ‖y‖ ^ (-((n : ℝ) - (d : ℝ))))) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integrable_indicator_iff measurableSet_ball,
    show (fun y : EuclideanSpace ℝ (Fin n) ↦ C * ‖y‖ ^ (-((n : ℝ) - (d : ℝ)))) =
      fun y ↦ (fun r : ℝ ↦ C * r ^ (-((n : ℝ) - (d : ℝ)))) ‖y - 0‖ by ext y; simp,
    integrableOn_fun_norm_sub_addHaar (μ := volume)
      (f := fun r : ℝ ↦ C * r ^ (-((n : ℝ) - (d : ℝ)))) (c := 0) (r := R),
    finrank_euclideanSpace_fin]
  have hcont_pow : Continuous fun r : ℝ ↦ C * r ^ (d - 1) :=
    continuous_const.mul (continuous_id.pow (d - 1))
  refine (hcont_pow.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun r hr ↦ ?_) (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) R))
  dsimp only; rw [smul_eq_mul, rpow_nat_sub_one_mul hd0 hdn hr.1]; ring

private lemma exists_radius_bound_of_continuous_hasCompactSupport
    {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    ∃ (R M : ℝ), 0 < R ∧ 0 ≤ M ∧ (∀ y : EuclideanSpace ℝ (Fin n), R ≤ ‖y‖ → g y = 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M) := by
  obtain ⟨R₀, hR₀⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨M₀, hM₀⟩ := hg_cpt.exists_bound_of_continuous hg_cont
  refine ⟨max R₀ 0 + 1, max M₀ 0, by positivity, le_max_right _ _, fun y hy ↦ ?_,
    fun y ↦ (hM₀ y).trans (le_max_left _ _)⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have hb := Metric.mem_closedBall.mp (hR₀ hmem); rw [dist_zero_right] at hb
  linarith [le_max_left R₀ 0]

/-- Integrability of $y \mapsto f(y) \|x - y\|^{-(n - d)}$ on $\mathbb{R}^n$ for $0 < d < n$ and
continuous compactly supported $f$. -/
theorem integrable_mul_norm_sub_rpow {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      f y * ‖x - y‖ ^ (-((n : ℝ) - (d : ℝ)))) volume := by
  obtain ⟨R₀, M, _, _, hsupp, hbound⟩ :=
    exists_radius_bound_of_continuous_hasCompactSupport hf_cont hf_cpt
  let R : ℝ := R₀ + ‖x‖ + 1
  have hdom_shift : Integrable ((Metric.ball x R).indicator
      (fun y : EuclideanSpace ℝ (Fin n) ↦ M * ‖x - y‖ ^ (-((n : ℝ) - (d : ℝ))))) volume := by
    refine ((integrable_indicator_ball_rpow hd0 hdn M R).comp_sub_left
      x).congr (ae_of_all _ fun y ↦ ?_)
    have hmem : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ↔ y ∈ Metric.ball x R := by
      simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    dsimp only [Function.comp_apply]; by_cases hy : y ∈ Metric.ball x R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy)]
  refine hdom_shift.mono'
    (hf_cont.aestronglyMeasurable.mul
      ((continuous_const.sub continuous_id).norm.measurable.pow_const _).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Metric.ball x R
  · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hbound y)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [Set.indicator_of_notMem hy]
    have hdist : R ≤ ‖x - y‖ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy; exact hy
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    rw [hsupp y (by dsimp only [R] at hdist; linarith), zero_mul, norm_zero]

private lemma integrable_radBound {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) (M R : ℝ) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦
      (Set.Ioo (0 : ℝ) R).indicator (fun t : ℝ ↦ M * t ^ (-((n : ℝ) - (d : ℝ)))) r.val)
      (volumeIoiPow (n - 1)) := by
  let g : ℝ → ℝ := fun t ↦
    t ^ (n - 1) * (Set.Ioo (0 : ℝ) R).indicator (fun s : ℝ ↦ M * s ^ (-((n : ℝ) - (d : ℝ)))) t
  have hle : IntegrableOn g (Set.Ioi 0) volume := by
    have hind : g = (Set.Ioo (0 : ℝ) R).indicator
        (fun s : ℝ ↦ s ^ (n - 1) * (M * s ^ (-((n : ℝ) - (d : ℝ))))) := by
      ext t; dsimp only [g]; by_cases ht : t ∈ Set.Ioo (0 : ℝ) R <;> simp [ht]
    rw [hind, integrableOn_indicator_iff
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) R)).nullMeasurableSet,
      Set.inter_eq_left.mpr fun (x : ℝ) (hx : x ∈ Set.Ioo 0 R) ↦ hx.1]
    have hcont_pow : Continuous fun r : ℝ ↦ M * r ^ (d - 1) :=
      continuous_const.mul (continuous_id.pow (d - 1))
    refine ((hcont_pow.integrableOn_Icc (μ := volume)).mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun r hr ↦ ?_) (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) R))
    dsimp only; rw [rpow_nat_sub_one_mul hd0 hdn hr.1]; ring
  have hmeas0 : Measurable (fun t : ℝ ↦ M * t ^ (-((n : ℝ) - (d : ℝ)))) :=
    (continuous_const (y := M)).measurable.mul
      (continuous_id.measurable.pow_const (-((n : ℝ) - (d : ℝ))))
  have hsubval : Measurable (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    (continuous_subtypeVal : Continuous (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).measurable
  have hmeas : Measurable (fun r : Set.Ioi (0 : ℝ) ↦
      (Set.Ioo (0 : ℝ) R).indicator (fun t : ℝ ↦ M * t ^ (-((n : ℝ) - (d : ℝ)))) r.val) :=
    (hmeas0.indicator (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) R))).comp hsubval
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, volumeIoiPow,
    show ((Measure.comap Subtype.val volume).withDensity fun r : Set.Ioi (0 : ℝ) ↦
        ENNReal.ofReal ((r : ℝ) ^ (n - 1))) =
      (Measure.comap Subtype.val volume).withDensity
        (ENNReal.ofReal ∘ fun r : Set.Ioi (0 : ℝ) ↦ (r : ℝ) ^ (n - 1)) from rfl,
    lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
      (ENNReal.measurable_ofReal.comp (hsubval.pow_const (n - 1))) hmeas.eNorm]
  have hle_fin := hle.2
  rw [HasFiniteIntegral, ← lintegral_subtype_comap
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun t : ℝ ↦ ‖g t‖ₑ)] at hle_fin
  refine lt_of_eq_of_lt ?_ hle_fin
  congr 1; ext r
  dsimp only [Function.comp_apply, Pi.mul_apply, g]
  rw [eNorm_mul, Real.eNorm_eq_ofReal (pow_nonneg r.property.le _)]

private lemma dPlaneNormal_zero_eq_integral_orthogonalGroup {n d : ℕ} (hd : d ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    dPlaneNormal (d := d) g 0 =
      ∫ U : OrthogonalGroup n,
        (∫ y : ↥(canonicalDSubspace n d), g (orthogonalGroupLinearIsometryEquiv U y.val))
          ∂orthogonalGroupHaarMeasure n := by
  let σ₀ := canonicalGrassmannSubspace hd
  obtain ⟨R, M, _, hM, hsupp, hbound⟩ :=
    exists_radius_bound_of_continuous_hasCompactSupport hg_cont hg_cpt
  let orb : OrthogonalGroup n → GrassmannSubspace n d := fun U ↦
    σ₀.mapIsometry (orthogonalGroupLinearIsometryEquiv U)
  have horb_cont : Continuous orb := continuous_orbit_canonicalGrassmann hd
  have horb_quot : Topology.IsQuotientMap orb :=
    horb_cont.isClosedMap.isQuotientMap horb_cont
      (exists_orthogonalGroup_map_canonicalGrassmannSubspace hd)
  let sliceOrbit : OrthogonalGroup n → ℝ := fun U ↦
    ∫ y : ↥(canonicalDSubspace n d), g (orthogonalGroupLinearIsometryEquiv U y.val)
  have hslice_eq (U : OrthogonalGroup n) :
      dPlaneTransform (d := d) g (AffineDPlane.ofSubmoduleOffset (orb U).val (orb U).property 0) =
        sliceOrbit U := by
    have hplane : AffineDPlane.ofSubmoduleOffset (orb U).val (orb U).property 0 =
        (AffineDPlane.ofSubmoduleOffset σ₀.val σ₀.property 0).mapIsometry
          (orthogonalGroupLinearIsometryEquiv U) :=
      AffineDPlane.ext rfl (by simp)
    have hcomp_inv : g = (g ∘ (orthogonalGroupLinearIsometryEquiv U)) ∘
        (orthogonalGroupLinearIsometryEquiv U).symm := by ext z; simp
    rw [hplane]; conv_lhs => rw [hcomp_inv]
    rw [dPlaneTransform_mapIsometry, dPlaneTransform_apply]; simp [sliceOrbit]; rfl
  have hsliceOrbit_cont : Continuous sliceOrbit := by
    rw [continuous_iff_continuousAt]; intro U₀
    let bound₀ : ↥(canonicalDSubspace n d) → ℝ :=
      (Metric.closedBall (0 : ↥(canonicalDSubspace n d)) R).indicator (fun _ ↦ M)
    refine continuousAt_of_dominated (bound := bound₀)
      (Filter.Eventually.of_forall fun U ↦
        (hg_cont.comp ((orthogonalGroupLinearIsometryEquiv U).continuous.comp
          continuous_subtypeVal)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U ↦ ae_of_all _ fun y ↦ ?_)
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        (Metric.isClosed_closedBall (x := (0 : ↥(canonicalDSubspace n d))) (ε := R)).measurableSet)
      (ae_of_all _ fun y ↦ ?_)
    · dsimp only [bound₀]
      by_cases hy : y ∈ Metric.closedBall (0 : ↥(canonicalDSubspace n d)) R
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]; exact hbound _
      · rw [Set.indicator_of_notMem hy]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        have hnormU : ‖orthogonalGroupLinearIsometryEquiv U y.val‖ = ‖y‖ :=
          (orthogonalGroupLinearIsometryEquiv U).norm_map y.val
        rw [hsupp _ (by linarith), norm_zero]
    · exact (hg_cont.comp ((Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).comp
        (continuous_subtypeVal.prodMk continuous_const))).continuousAt
  have hslice_grassmann_cont : Continuous (fun σ : GrassmannSubspace n d ↦
      dPlaneTransform (d := d) g (AffineDPlane.ofSubmoduleOffset σ.val σ.property 0)) :=
    horb_quot.continuous_iff.mpr (hsliceOrbit_cont.congr fun U ↦ (hslice_eq U).symm)
  rw [dPlaneNormal_apply, grassmannMeasure_eq_map hd,
    integral_map horb_cont.aemeasurable hslice_grassmann_cont.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ hslice_eq)

private noncomputable def orbitSphereMap {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (p : OrthogonalGroup n × Metric.sphere (0 : S) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨orthogonalGroupLinearIsometryEquiv p.1 p.2.val.val, by
    rw [mem_sphere_zero_iff_norm, (orthogonalGroupLinearIsometryEquiv p.1).norm_map,
      Submodule.norm_coe, norm_eq_of_mem_sphere p.2]⟩

private lemma continuous_orbitSphereMap {n : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Continuous (orbitSphereMap S) :=
  continuous_induced_rng.mpr
    (((Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)))).congr
      fun _ ↦ rfl)

private lemma orbitSphereMap_eq_uniformSphereMeasure {n : ℕ} (hn1 : 1 ≤ n)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) [Nontrivial S] :
    ((orthogonalGroupHaarMeasure n).prod (uniformSphereMeasure S)).map
      (orbitSphereMap S) = uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hΨ_cont := continuous_orbitSphereMap S
  let ν : Measure (OrthogonalGroup n) := orthogonalGroupHaarMeasure n
  let μ₀ := uniformSphereMeasure S
  have hprob : IsProbabilityMeasure ((ν.prod μ₀).map (orbitSphereMap S)) := ⟨by
    rw [Measure.map_apply hΨ_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  generalize hμ_sph : (ν.prod μ₀).map (orbitSphereMap S) = μ_sph at hprob ⊢
  refine eq_uniformSphereMeasure_of_isProbabilityMeasure_of_orthogonalGroup hn1 μ_sph fun V ↦ ?_
  let V' : OrthogonalGroup n := V
  have hact_cont : Continuous ((orthogonalGroupLinearIsometryEquiv V').unitSphereEquiv) :=
    continuous_induced_rng.mpr
      (((orthogonalGroupLinearIsometryEquiv V').continuous.comp continuous_subtypeVal).congr
        fun u ↦ (LinearIsometryEquiv.coe_unitSphereEquiv_apply _ u).symm)
  rw [← hμ_sph, Measure.map_map hact_cont.measurable hΨ_cont.measurable]
  have hcomp : (((orthogonalGroupLinearIsometryEquiv V').unitSphereEquiv) ∘ orbitSphereMap S) =
      orbitSphereMap S ∘ Prod.map (⇑(Homeomorph.mulLeft V')) id := by
    ext p : 1; refine Subtype.ext ?_
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    change orthogonalGroupLinearIsometryEquiv V
        (orthogonalGroupLinearIsometryEquiv p.1 p.2.val.val) =
      orthogonalGroupLinearIsometryEquiv (V * p.1) p.2.val.val
    rw [orthogonalGroupLinearIsometryEquiv_mul]; rfl
  have hν_left : ν.map (⇑(Homeomorph.mulLeft V')) = ν := map_mul_left_eq_self ν V'
  have hprod_map := Measure.map_prod_map ν μ₀ (Homeomorph.mulLeft V').measurable measurable_id
  rw [hν_left, Measure.map_id] at hprod_map
  rw [hcomp, ← Measure.map_map hΨ_cont.measurable
    ((Homeomorph.mulLeft V').measurable.prodMap measurable_id), ← hprod_map]

private lemma dPlaneNormal_zero_eq_integral_riesz {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    dPlaneNormal (d := d) g 0 =
      (MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n) *
        ∫ z : EuclideanSpace ℝ (Fin n), g z * ‖z‖ ^ (-((n : ℝ) - (d : ℝ))) := by
  have hd : d ≤ n := Nat.le_of_lt hdn
  have hn1 : 1 ≤ n := by omega
  let ν : Measure (OrthogonalGroup n) := orthogonalGroupHaarMeasure n
  have hfin_σ₀ : Module.finrank ℝ ↥(canonicalDSubspace n d) = d := finrank_canonicalDSubspace hd
  have : Nontrivial ↥(canonicalDSubspace n d) :=
    Module.nontrivial_of_finrank_pos (by rw [hfin_σ₀]; omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let μ₀ := uniformSphereMeasure ↥(canonicalDSubspace n d)
  have huniv_μ₀ : μ₀.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
  obtain ⟨R, M, _, hM, hsupp, hbound⟩ :=
    exists_radius_bound_of_continuous_hasCompactSupport hg_cont hg_cpt
  let H : OrthogonalGroup n × Set.Ioi (0 : ℝ) → ℝ := fun p ↦
    ∫ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1,
      g ((p.2 : ℝ) • (orthogonalGroupLinearIsometryEquiv p.1 u₀.val.val)) *
        (p.2 : ℝ) ^ (-((n : ℝ) - (d : ℝ))) ∂μ₀
  have htoSphere_σ₀ : (volume : Measure ↥(canonicalDSubspace n d)).toSphere =
      ENNReal.ofReal (MvPolynomial.sphereSurfaceArea d) • μ₀ := by
    dsimp only [μ₀]
    rw [uniformSphereMeasure_def, TauCeti.toSphere_volume_apply_univ, hfin_σ₀,
      ← MvPolynomial.sphereSurfaceArea_def, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (MvPolynomial.sphereSurfaceArea_pos hd0)).ne'
        ENNReal.ofReal_ne_top, one_smul]
  have hslice_polar (U : OrthogonalGroup n) :
      (∫ y : ↥(canonicalDSubspace n d), g (orthogonalGroupLinearIsometryEquiv U y.val)) =
        MvPolynomial.sphereSurfaceArea d *
          ∫ r : Set.Ioi (0 : ℝ), H (U, r) ∂(volumeIoiPow (n - 1)) := by
    let gU : ↥(canonicalDSubspace n d) → ℝ := fun y ↦ g (orthogonalGroupLinearIsometryEquiv U y.val)
    have hgU_cont : Continuous gU :=
      hg_cont.comp ((orthogonalGroupLinearIsometryEquiv U).continuous.comp continuous_subtypeVal)
    have hgU_cpt : HasCompactSupport gU :=
      hg_cpt.comp_isClosedEmbedding
        ((orthogonalGroupLinearIsometryEquiv U).toHomeomorph.isClosedEmbedding.comp
          (canonicalDSubspace n d).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal)
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere gU
        (hgU_cont.integrable_of_hasCompactSupport hgU_cpt), hfin_σ₀,
      TauCeti.integral_volumeIoiPow (n - 1) (fun r ↦
        ∫ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1,
          g (r • (orthogonalGroupLinearIsometryEquiv U u₀.val.val)) *
            r ^ (-((n : ℝ) - (d : ℝ))) ∂μ₀), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [htoSphere_σ₀, integral_smul_measure,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos hd0).le, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have hinner_u : (∫ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1, gU (r • u₀.val) ∂μ₀) *
        r ^ (-((n : ℝ) - (d : ℝ))) =
        ∫ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1,
          g (r • (orthogonalGroupLinearIsometryEquiv U u₀.val.val)) *
            r ^ (-((n : ℝ) - (d : ℝ))) ∂μ₀ := by
      rw [← integral_mul_const]
      congr 1; ext u₀; dsimp only [gU]; rw [Submodule.coe_smul_of_tower, map_smul]
    rw [rpow_nat_sub_one_mul hd0 hdn hr]
    calc r ^ (n - 1) * r ^ (-((n : ℝ) - (d : ℝ))) *
            (MvPolynomial.sphereSurfaceArea d *
              ∫ x : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1, gU (r • x.val) ∂μ₀)
        = MvPolynomial.sphereSurfaceArea d * (r ^ (n - 1) *
            ((∫ x : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1, gU (r • x.val) ∂μ₀) *
              r ^ (-((n : ℝ) - (d : ℝ))))) := by ring
      _ = MvPolynomial.sphereSurfaceArea d * (r ^ (n - 1) *
            ∫ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1,
              g (r • (orthogonalGroupLinearIsometryEquiv U u₀.val.val)) *
                r ^ (-((n : ℝ) - (d : ℝ))) ∂μ₀) := by rw [hinner_u]
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]; intro p₀
    let ε : ℝ := p₀.2.val / 2
    have hε : 0 < ε := half_pos p₀.2.property
    let C₀ : ℝ := M * ε ^ (-((n : ℝ) - (d : ℝ)))
    have hnhd : (Set.univ ×ˢ (Subtype.val ⁻¹' Set.Ioi ε) :
        Set (OrthogonalGroup n × Set.Ioi (0 : ℝ))) ∈ 𝓝 p₀ :=
      (isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtypeVal)).mem_nhds
        ⟨trivial, half_lt_self p₀.2.property⟩
    refine continuousAt_of_dominated (bound := fun _ ↦ C₀)
      (Filter.Eventually.of_forall fun p ↦
        (by fun_prop : Continuous fun u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1 ↦
          g ((p.2 : ℝ) • (orthogonalGroupLinearIsometryEquiv p.1 u₀.val.val)) *
            (p.2 : ℝ) ^ (-((n : ℝ) - (d : ℝ)))).aestronglyMeasurable)
      (Filter.eventually_of_mem hnhd fun p hp ↦ ae_of_all _ fun u₀ ↦ ?_)
      (integrable_const C₀) (ae_of_all _ fun u₀ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg p.2.property.le _)]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hbound _)
        (Real.rpow_le_rpow_of_nonpos hε (le_of_lt hp.2)
          (by have : (d : ℝ) ≤ n := Nat.cast_le.mpr hd; linarith))
        (Real.rpow_nonneg p.2.property.le _) hM
    · have hact : Continuous (fun p : OrthogonalGroup n × Set.Ioi (0 : ℝ) ↦
          (p.2 : ℝ) • (orthogonalGroupLinearIsometryEquiv p.1 u₀.val.val)) :=
        ((continuous_subtypeVal.comp continuous_snd).smul
          ((Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).comp
            ((continuous_subtypeVal.comp continuous_fst).prodMk
              (continuous_const (y := u₀.val.val))))).congr fun _ ↦ rfl
      exact ((hg_cont.comp hact).mul
        ((continuous_subtypeVal.comp continuous_snd).rpow_const
          fun p ↦ Or.inl p.2.property.ne')).continuousAt
  have hH_int : Integrable H (ν.prod (volumeIoiPow (n - 1))) := by
    refine ((integrable_radBound hd0 hdn M R).comp_snd (μ := ν)).mono' hH_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [H, Function.comp_apply]
    by_cases hrR : p.2.val < R
    · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) R) ⟨p.2.property, hrR⟩]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all _ fun u₀ ↦ ?_)).trans
        (by rw [integral_const, smul_eq_mul, huniv_μ₀, one_mul]))
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg p.2.property.le _)]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hbound _)
        (Real.rpow_nonneg p.2.property.le _)
    · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) R) (fun h ↦ hrR h.2)]
      have hpt : ∀ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1,
          g ((p.2 : ℝ) • (orthogonalGroupLinearIsometryEquiv p.1 u₀.val.val)) *
            (p.2 : ℝ) ^ (-((n : ℝ) - (d : ℝ))) = 0 := fun u₀ ↦ by
        have hnorm : ‖(p.2 : ℝ) • (orthogonalGroupLinearIsometryEquiv p.1 u₀.val.val)‖ =
            p.2.val := by
          rw [norm_smul, (orthogonalGroupLinearIsometryEquiv p.1).norm_map,
            Submodule.norm_coe, norm_eq_of_mem_sphere u₀, mul_one, Real.norm_of_nonneg
                p.2.property.le]
        rw [hsupp _ (by linarith), zero_mul]
      simp_rw [hpt]; rw [integral_zero, norm_zero]
  have hinner_r (r : Set.Ioi (0 : ℝ)) : (∫ U : OrthogonalGroup n, H (U, r) ∂ν) =
      (MvPolynomial.sphereSurfaceArea n)⁻¹ *
        MeasureTheory.integral (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere fun u ↦
          g ((r : ℝ) • u.val) * (r : ℝ) ^ (-((n : ℝ) - (d : ℝ))) := by
    let φr : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦
      g ((r : ℝ) • u.val) * (r : ℝ) ^ (-((n : ℝ) - (d : ℝ)))
    have hφr_cont : Continuous φr :=
      (hg_cont.comp ((continuous_const (y := (r : ℝ))).smul continuous_subtypeVal)).mul
        (continuous_const (y := (r : ℝ) ^ (-((n : ℝ) - (d : ℝ)))))
    change (∫ U : OrthogonalGroup n,
        ∫ u₀ : Metric.sphere (0 : ↥(canonicalDSubspace n d)) 1,
          (φr ∘ orbitSphereMap (canonicalDSubspace n d)) (U, u₀) ∂μ₀ ∂ν) = _
    rw [← integral_prod (φr ∘ orbitSphereMap (canonicalDSubspace n d))
        ((hφr_cont.comp (continuous_orbitSphereMap _)).integrable_of_hasCompactSupport
          (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)))]
    dsimp only [Function.comp_apply]
    rw [← integral_map (continuous_orbitSphereMap _).aemeasurable hφr_cont.aestronglyMeasurable,
      orbitSphereMap_eq_uniformSphereMeasure hn1 (canonicalDSubspace n d),
      MvPolynomial.toSphere_eq_smul_uniformSphereMeasure hn1, integral_smul_measure,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos hn1).le, smul_eq_mul,
      inv_mul_cancel_left₀ (MvPolynomial.sphereSurfaceArea_pos hn1).ne']
  have hr_int_eq : (∫ r : Set.Ioi (0 : ℝ), (∫ U : OrthogonalGroup n, H (U, r) ∂ν)
        ∂(volumeIoiPow (n - 1))) = (MvPolynomial.sphereSurfaceArea n)⁻¹ *
      ∫ z : EuclideanSpace ℝ (Fin n), g z * ‖z‖ ^ (-((n : ℝ) - (d : ℝ))) := by
    simp_rw [hinner_r]
    rw [integral_const_mul, TauCeti.integral_volumeIoiPow (n - 1) (fun t : ℝ ↦
      MeasureTheory.integral (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere fun u ↦
        g (t • u.val) * t ^ (-((n : ℝ) - (d : ℝ))))]
    congr 1
    have hpolar := TauCeti.integral_eq_integral_Ioi_integral_toSphere
      (fun z : EuclideanSpace ℝ (Fin n) ↦ g z * ‖z‖ ^ (-((n : ℝ) - (d : ℝ))))
      (by simpa using integrable_mul_norm_sub_rpow hd0 hdn hg_cont hg_cpt 0)
    rw [finrank_euclideanSpace_fin] at hpolar; rw [hpolar]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [smul_eq_mul, smul_eq_mul]; congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  rw [dPlaneNormal_zero_eq_integral_orthogonalGroup hd hg_cont hg_cpt]
  simp_rw [hslice_polar, integral_const_mul]
  change MvPolynomial.sphereSurfaceArea d *
    ∫ a : OrthogonalGroup n, ∫ r : Set.Ioi (0 : ℝ), H (a, r) ∂(volumeIoiPow (n - 1)) ∂ν = _
  rw [← integral_prod H hH_int, integral_prod_symm H hH_int, hr_int_eq,
    div_eq_mul_inv, mul_assoc]

/-- **Helgason's Riesz-potential kernel representation** for the $d$-plane normal operator
($0 < d < n$): for continuous compactly supported $f \colon \mathbb{R}^n \to \mathbb{R}$ and
$x \in \mathbb{R}^n$,
$$(R_d^* R_d f)(x) = \frac{\omega_{d-1}}{\omega_{n-1}} \int_{\mathbb{R}^n}
  f(y) \|x - y\|^{-(n - d)}\,dy.$$ -/
theorem dPlaneNormal_eq_integral_riesz {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) f x =
      (MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n) *
        ∫ y : EuclideanSpace ℝ (Fin n), f y * ‖x - y‖ ^ (-((n : ℝ) - (d : ℝ))) := by
  rw [show x = 0 + x from (zero_add x).symm, dPlaneNormal_translate (d := d) x f 0]
  have hg_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ f (z + x)) :=
    hf_cont.comp (continuous_id.add continuous_const)
  have hg_cpt : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin n) ↦ f (z + x)) :=
    hf_cpt.comp_homeomorph (Homeomorph.addRight x)
  rw [dPlaneNormal_zero_eq_integral_riesz hd0 hdn hg_cont hg_cpt]
  congr 1
  rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin n) ↦ f z * ‖(0 + x) - z‖ ^ (-((n : ℝ) - (d : ℝ)))) x]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [show ‖(0 + x) - (z + x)‖ = ‖z‖ by simp])

/-- **Convolution representation** of the $d$-plane normal operator ($0 < d < n$):
$$(R_d^* R_d f)(x) = \frac{\omega_{d-1}}{\omega_{n-1}} \int_{\mathbb{R}^n}
  f(x - y) \|y\|^{-(n - d)}\,dy.$$ -/
theorem dPlaneNormal_eq_integral_sub {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    dPlaneNormal (d := d) f x =
      (MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n) *
        ∫ y : EuclideanSpace ℝ (Fin n), f (x - y) * ‖y‖ ^ (-((n : ℝ) - (d : ℝ))) := by
  rw [dPlaneNormal_eq_integral_riesz hd0 hdn hf_cont hf_cpt x]
  congr 1
  rw [← integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin n) ↦ f (x - y) * ‖y‖ ^ (-((n : ℝ) - (d : ℝ)))) volume x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel])

private noncomputable def rieszKernelConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n d : ℕ) (g : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) : E :=
  ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ (-((n : ℝ) - (d : ℝ))) • g (x - y)

private lemma rieszKernelConv_dom_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (bound : EuclideanSpace ℝ (Fin n) → ℝ), Integrable bound volume ∧
      ∀ x ∈ Metric.ball x₀ 1, ∀ y : EuclideanSpace ℝ (Fin n),
        ‖‖y‖ ^ (-((n : ℝ) - (d : ℝ))) • g (x - y)‖ ≤ bound y := by
  obtain ⟨R₀, M, _, _, hsupp, hbound⟩ :=
    exists_radius_bound_of_continuous_hasCompactSupport hg_cont hg_cpt
  let R : ℝ := R₀ + (‖x₀‖ + 1) + 1
  refine ⟨(Metric.ball 0 R).indicator
      (fun y : EuclideanSpace ℝ (Fin n) ↦ M * ‖y‖ ^ (-((n : ℝ) - (d : ℝ)))),
    integrable_indicator_ball_rpow hd0 hdn M R,
    fun x hx y ↦ ?_⟩
  by_cases hy : y ∈ Metric.ball 0 R
  · rw [Set.indicator_of_mem hy, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound (x - y)) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [Set.indicator_of_notMem hy]
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa using norm_sub_le x (x - y)
    rw [hsupp (x - y) (by dsimp only [R] at hy; linarith), smul_zero, norm_zero]

private lemma integrable_rieszKernelConv_integrand {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖ ^ (-((n : ℝ) - (d : ℝ))) • g (x - y)) volume := by
  obtain ⟨bound, hbound_int, hbound_le⟩ := rieszKernelConv_dom_bound hd0 hdn hg_cont hg_cpt x
  exact hbound_int.mono'
    ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.smul
      (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ hbound_le x (Metric.mem_ball_self zero_lt_one) y)

private lemma continuous_rieszKernelConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    Continuous (rieszKernelConv n d g) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨bound, hbound_int, hbound_le⟩ := rieszKernelConv_dom_bound hd0 hdn hg_cont hg_cpt x₀
  exact continuousAt_of_dominated (bound := bound)
    (Filter.Eventually.of_forall fun x ↦
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable.smul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
      ae_of_all _ fun y ↦ hbound_le x hx y) hbound_int (ae_of_all _ fun y ↦
      continuousAt_const.smul (hg_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)))

private lemma hasFDerivAt_rieszKernelConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_cd : ContDiff ℝ 1 g) (hg_cpt : HasCompactSupport g)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (rieszKernelConv n d g) (rieszKernelConv n d (fderiv ℝ g) x₀) x₀ := by
  have hg_cont : Continuous g := hg_cd.continuous
  have hg'_cont : Continuous (fderiv ℝ g) := hg_cd.continuous_fderiv one_ne_zero
  obtain ⟨bound, hbound_int, hbound_le⟩ :=
    rieszKernelConv_dom_bound hd0 hdn hg'_cont (hg_cpt.fderiv ℝ) x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ ‖y‖ ^ (-((n : ℝ) - (d : ℝ))) • g (x - y))
    (F' := fun x y ↦ (‖y‖ ^ (-((n : ℝ) - (d : ℝ)))) • fderiv ℝ g (x - y))
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable.smul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_rieszKernelConv_integrand hd0 hdn hg_cont hg_cpt x₀)
    ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.smul
      (hg'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y x hx ↦ hbound_le x hx y) hbound_int (ae_of_all _ fun y x _ ↦ ?_)
  have hcomp : HasFDerivAt (g ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
      (fderiv ℝ g (x - y)) x := by
    simpa using ((hg_cd.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)
  exact hcomp.const_smul (‖y‖ ^ (-((n : ℝ) - (d : ℝ))))

private lemma contDiff_nat_rieszKernelConv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin n) → E},
      ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ m (rieszKernelConv n d g)
  | 0, _, hg_smooth, hg_cpt =>
      contDiff_zero.mpr (continuous_rieszKernelConv hd0 hdn hg_smooth.continuous hg_cpt)
  | m + 1, g, hg_smooth, hg_cpt => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      have hg1 : ContDiff ℝ 1 g := hg_smooth.of_le (by exact_mod_cast le_top)
      refine ⟨fun x ↦ (hasFDerivAt_rieszKernelConv hd0 hdn hg1 hg_cpt x).differentiableAt,
        by simp, ?_⟩
      rw [funext fun x ↦ (hasFDerivAt_rieszKernelConv hd0 hdn hg1 hg_cpt x).fderiv]
      exact contDiff_nat_rieszKernelConv hd0 hdn m
        (hg_smooth.fderiv_right (m := ∞) (by simp)) (hg_cpt.fderiv ℝ)

/-- **Smoothness of the $d$-plane normal operator** ($0 < d < n$): if
$f \in C_c^\infty(\mathbb{R}^n, \mathbb{R})$ is smooth with compact support, then
$R_d^* R_d f \in C^\infty(\mathbb{R}^n, \mathbb{R})$. -/
theorem contDiff_dPlaneNormal_of_hasCompactSupport {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_cpt : HasCompactSupport f) :
    ContDiff ℝ ∞ (dPlaneNormal (d := d) f) := by
  have hfun : dPlaneNormal (d := d) f = fun x : EuclideanSpace ℝ (Fin n) ↦
      (MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n) •
        rieszKernelConv n d f x := by
    ext x; rw [dPlaneNormal_eq_integral_sub hd0 hdn hf_smooth.continuous hf_cpt x,
      rieszKernelConv, smul_eq_mul]; congr 2 with y; rw [smul_eq_mul, mul_comm]
  rw [hfun]
  exact (contDiff_infty.mpr fun m ↦
    contDiff_nat_rieszKernelConv hd0 hdn m hf_smooth hf_cpt).const_smul
    (MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n)

/-- **Non-vacuity witness**: for every $0 < d < n$, there exist a continuous compactly supported
function $f \colon \mathbb{R}^n \to \mathbb{R}$ and a point $x \in \mathbb{R}^n$ with
$(R_d^* R_d f)(x) \neq 0$. -/
theorem exists_dPlaneNormal_ne_zero {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      Continuous f ∧ HasCompactSupport f ∧ dPlaneNormal (d := d) f x ≠ 0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max (1 - ‖y‖) 0
  have hf_cont : Continuous f := (continuous_const.sub continuous_norm).max continuous_const
  have hf_cpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun y hy ↦ by
      rw [Function.mem_support] at hy; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; exact hy (max_eq_right (by linarith))
  refine ⟨f, 0, hf_cont, hf_cpt, ?_⟩
  rw [dPlaneNormal_eq_integral_riesz hd0 hdn hf_cont hf_cpt 0]
  have hc_pos : 0 < MvPolynomial.sphereSurfaceArea d / MvPolynomial.sphereSurfaceArea n :=
    div_pos (MvPolynomial.sphereSurfaceArea_pos hd0) (MvPolynomial.sphereSurfaceArea_pos (by omega))
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1 \ {0}
  have hU_ne : U.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 / 2 : ℝ)
    refine ⟨e0, by simp [e0, Metric.mem_ball, dist_zero_right]; norm_num, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h; simp [e0] at h0
  have hpos : 0 < ∫ y : EuclideanSpace ℝ (Fin n),
      f y * ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ (-((n : ℝ) - (d : ℝ))) := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      (integrable_mul_norm_sub_rpow hd0 hdn hf_cont hf_cpt 0)).mpr
      (lt_of_lt_of_le ((Metric.isOpen_ball.sdiff isClosed_singleton).measure_pos volume hU_ne)
        (measure_mono fun y hy ↦ ?_))
    rw [Function.mem_support]; have hy_ball : ‖y‖ < 1 := by simpa [Metric.mem_ball] using hy.1
    exact (mul_pos (lt_max_of_lt_left (by linarith))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (by simpa using hy.2)) _)).ne'
  exact (mul_pos hc_pos hpos).ne'

end RieszPotentialAndSmoothness

end MeasureTheory
