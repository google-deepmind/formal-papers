module

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Positivity

/-!
# Balanced $N$-Body Configurations and Orthogonal Diagonalization

Matrix-weighted Euclidean geometry and theory of $S$-balanced configurations in the Newtonian
$N$-body problem on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), generalizing central
configurations from `PaperLib.Dynamics.NBody.Basic`.

## Main declarations

- `Dynamics.orthogonalLinearIsometryEquiv`: real linear isometric equivalence on
  `EuclideanSpace ℝ (Fin d)` induced by an orthogonal matrix $O \in \mathrm{O}(d)$.
- `Dynamics.matInner`, `Dynamics.matNormSq`, `Dynamics.matInertiaOrigin`, `Dynamics.matInertia`:
  $S$-weighted inner product, quadratic form, origin $S$-inertia, and barycentric $S$-inertia,
  parallel-axis identity (`Dynamics.matInertiaOrigin_eq_matInertia_add`), and orthogonal
  conjugation invariance (`Dynamics.matInertia_comp_orthogonal`).
- `Dynamics.IsBalancedConfigWith`, `Dynamics.IsBalancedConfig`,
  `Dynamics.IsNormalizedBalancedConfig`: $S$-balanced and normalized $S$-balanced configurations.
- `Dynamics.IsBalancedConfigWith.unique_lam`, `Dynamics.isBalancedConfigWith_iff_mul_mass`,
  `Dynamics.isBalancedConfigWith_iff_pairwise`,
  `Dynamics.IsBalancedConfigWith.lam_eq_div_matInertia`, `Dynamics.IsBalancedConfigWith.lam_pos`,
  `Dynamics.isBalancedConfig_iff_exists`, `Dynamics.isNormalizedBalancedConfig_iff`,
  `Dynamics.isNormalizedBalancedConfig_recenter_normalize_iff`: multiplier uniqueness, force and
  pairwise characterizations, explicit positive multiplier formula, and normalization bridge.
- `Dynamics.isBalancedConfigWith_smul_one_iff`, `Dynamics.isBalancedConfig_smul_one_iff`,
  `Dynamics.isNormalizedBalancedConfig_smul_one_iff_isCentralConfiguration`,
  `Dynamics.isNormalizedBalancedConfig_one_iff_isCentralConfiguration`: bridges to classical central
  configurations when $S = \sigma I_d$.
- `Dynamics.isBalancedConfigWith_add_const_iff`, `Dynamics.isBalancedConfigWith_smul_ne_zero_iff`,
  `Dynamics.isBalancedConfigWith_comp_equiv_iff`, `Dynamics.isBalancedConfigWith_smul_mass_iff`,
  `Dynamics.isBalancedConfigWith_comp_orthogonal_iff`,
  `Dynamics.isCentralConfigWith_comp_orthogonal_iff`,
  `Dynamics.exists_orthogonal_diagonal_of_posDef`,
  `Dynamics.exists_orthogonal_diagonal_isBalancedConfig`: physical symmetries, orthogonal
  equivariance $(O S O^T, O q)$, $\mathrm{O}(d)$-invariance of central configurations, and
  orthogonal diagonalization.
- `Dynamics.isBalancedConfigWith_pair_neg_single`, `Dynamics.exists_isBalancedConfig_of_posDef`,
  `Dynamics.isBalancedConfigWith_rhombus_anisotropic`,
  `Dynamics.not_isCentralConfig_rhombus_anisotropic`,
  `Dynamics.not_isBalancedConfig_triple_zero_one_four`,
  `Dynamics.not_isBalancedConfig_triple_anisotropic_two_dim`: general $1 \le d$ and concrete
  anisotropic $d = 2$ ($\sigma_x = 1, \sigma_y = 3/10$) positive and negative witnesses.

## References

* Alexandru Doicu, Lei Zhao, Adrian Doicu, *A numerical analysis of planar central and balanced
  configurations in the (n+1)-body problem with a small mass*, arXiv:2207.04413 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace Matrix

/-! ### Orthogonal linear isometries on Euclidean space -/

section OrthogonalAction

variable {d : ℕ}

private lemma toEuclideanLin_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    A.toEuclideanLin x i = ∑ j, A i j * x j := rfl

private lemma inner_toEuclideanLin_right (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, toEuclideanLin_apply, Matrix.transpose_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma orthogonalGroup_transpose_mul_self (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    O.valᵀ * O.val = 1 := by
  have h := O.property
  rwa [Matrix.mem_orthogonalGroup_iff'] at h

private lemma orthogonalGroup_mul_transpose_self (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    O.val * O.valᵀ = 1 := by
  have h := O.property
  rwa [Matrix.mem_orthogonalGroup_iff] at h

private lemma orthogonalGroup_inv_coe (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    (O⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).val = O.valᵀ := by
  rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Canonical real linear isometric equivalence on `EuclideanSpace ℝ (Fin d)` induced by an
orthogonal matrix $O \in \mathrm{O}(d)$. -/
@[expose] noncomputable def orthogonalLinearIsometryEquiv
    (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := O.val.toEuclideanLin
  invFun := O.valᵀ.toEuclideanLin
  left_inv x := by
    change (O.valᵀ.toEuclideanLin ∘ₗ O.val.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same, orthogonalGroup_transpose_mul_self,
      Matrix.toLpLin_one, LinearMap.id_apply]
  right_inv x := by
    change (O.val.toEuclideanLin ∘ₗ O.valᵀ.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same, orthogonalGroup_mul_transpose_self,
      Matrix.toLpLin_one, LinearMap.id_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    change ⟪O.val.toEuclideanLin x, O.val.toEuclideanLin x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [inner_toEuclideanLin_right]
    change ⟪(O.valᵀ.toEuclideanLin ∘ₗ O.val.toEuclideanLin) x, x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [← Matrix.toLpLin_mul_same, orthogonalGroup_transpose_mul_self,
      Matrix.toLpLin_one, LinearMap.id_apply]

@[simp] lemma orthogonalLinearIsometryEquiv_apply (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalLinearIsometryEquiv O x = O.val.toEuclideanLin x := rfl

@[simp] lemma orthogonalLinearIsometryEquiv_symm_apply (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (orthogonalLinearIsometryEquiv O).symm x = O.valᵀ.toEuclideanLin x := rfl

@[simp] lemma orthogonalLinearIsometryEquiv_one :
    orthogonalLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin d) ℝ) =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by ext x i; simp

@[simp] lemma orthogonalLinearIsometryEquiv_mul (O₁ O₂ : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthogonalLinearIsometryEquiv (O₁ * O₂) =
      (orthogonalLinearIsometryEquiv O₂).trans (orthogonalLinearIsometryEquiv O₁) := by
  ext x i; simp [Matrix.toLpLin_mul_same]

lemma orthogonalLinearIsometryEquiv_inv (O : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthogonalLinearIsometryEquiv O⁻¹ = (orthogonalLinearIsometryEquiv O).symm := by
  ext x i
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

end OrthogonalAction

/-! ### Matrix-weighted inner product, quadratic form, and inertia tensors -/

section MatrixForms

variable {d N : ℕ}

/-- Matrix-weighted inner product $\langle x, y \rangle_S = \langle x, S y \rangle$ on
`EuclideanSpace ℝ (Fin d)` induced by $S \in \mathbb{R}^{d \times d}$. -/
noncomputable def matInner (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, S.toEuclideanLin y⟫_ℝ

lemma matInner_def (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matInner S x y = ⟪x, S.toEuclideanLin y⟫_ℝ := by rfl

@[simp, grind =] lemma matInner_zero_left (S : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : matInner S 0 y = 0 := by simp [matInner_def]

@[simp, grind =] lemma matInner_zero_right (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : matInner S x 0 = 0 := by simp [matInner_def]

@[simp, grind =] lemma matInner_zero_matrix (x y : EuclideanSpace ℝ (Fin d)) :
    matInner (0 : Matrix (Fin d) (Fin d) ℝ) x y = 0 := by simp [matInner_def]

@[simp, grind =] lemma matInner_add_left (S : Matrix (Fin d) (Fin d) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    matInner S (x₁ + x₂) y = matInner S x₁ y + matInner S x₂ y := by
  simp [matInner_def, inner_add_left]

@[simp, grind =] lemma matInner_add_right (S : Matrix (Fin d) (Fin d) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    matInner S x (y₁ + y₂) = matInner S x y₁ + matInner S x y₂ := by
  simp [matInner_def, inner_add_right]

@[simp, grind =] lemma matInner_neg_left (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : matInner S (-x) y = -matInner S x y := by
  simp [matInner_def]

@[simp, grind =] lemma matInner_neg_right (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : matInner S x (-y) = -matInner S x y := by
  simp [matInner_def]

@[simp, grind =] lemma matInner_sub_left (S : Matrix (Fin d) (Fin d) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    matInner S (x₁ - x₂) y = matInner S x₁ y - matInner S x₂ y := by
  simp [matInner_def, inner_sub_left]

@[simp, grind =] lemma matInner_sub_right (S : Matrix (Fin d) (Fin d) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    matInner S x (y₁ - y₂) = matInner S x y₁ - matInner S x y₂ := by
  simp [matInner_def, inner_sub_right]

@[simp, grind =] lemma matInner_smul_left (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    matInner S (c • x) y = c * matInner S x y := by simp [matInner_def, real_inner_smul_left]

@[simp, grind =] lemma matInner_smul_right (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    matInner S x (c • y) = c * matInner S x y := by simp [matInner_def, real_inner_smul_right]

lemma matInner_sum_left {ι : Type*} (s : Finset ι) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    matInner S (∑ i ∈ s, x i) y = ∑ i ∈ s, matInner S (x i) y := by
  simp only [matInner_def, sum_inner]

lemma matInner_sum_right {ι : Type*} (s : Finset ι) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ι → EuclideanSpace ℝ (Fin d)) :
    matInner S x (∑ i ∈ s, y i) = ∑ i ∈ s, matInner S x (y i) := by
  simp only [matInner_def, map_sum, inner_sum]

lemma matInner_smul_matrix (c : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    matInner (c • S) x y = c * matInner S x y := by
  simp [matInner_def, map_smul, real_inner_smul_right]

@[simp, grind =] lemma matInner_one (x y : EuclideanSpace ℝ (Fin d)) :
    matInner (1 : Matrix (Fin d) (Fin d) ℝ) x y = ⟪x, y⟫_ℝ := by simp [matInner_def]

@[simp, grind =] lemma matInner_smul_one (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matInner (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) x y = σ * ⟪x, y⟫_ℝ := by
  rw [matInner_smul_matrix, matInner_one]

@[simp, grind =] lemma matInner_diagonal (σ : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matInner (Matrix.diagonal σ) x y = ∑ i, σ i * x i * y i := by
  rw [matInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : ((Matrix.diagonal σ).toEuclideanLin y) i = σ i * y i := by
    change ((Matrix.diagonal σ) *ᵥ y.ofLp) i = σ i * y i
    exact Matrix.mulVec_diagonal σ y.ofLp i
  rw [hdiag, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

lemma matInner_transpose (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matInner Sᵀ x y = matInner S y x := by
  rw [matInner_def, inner_toEuclideanLin_right, Matrix.transpose_transpose, real_inner_comm,
    matInner_def]

/-- Symmetry of `Dynamics.matInner` when $S$ is symmetric ($S^T = S$). -/
lemma matInner_comm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) : matInner S x y = matInner S y x := by
  conv_lhs => rw [← hS.eq]
  exact matInner_transpose S x y

lemma matInner_eq_dotProduct (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matInner S x y = dotProduct (star x.ofLp) (S *ᵥ y.ofLp) := by
  rw [matInner_def, EuclideanSpace.inner_eq_star_dotProduct, _root_.dotProduct_comm]; rfl

lemma matInner_orthogonal_conj (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    matInner (O.val * S * O.valᵀ) (orthogonalLinearIsometryEquiv O x)
        (orthogonalLinearIsometryEquiv O y) = matInner S x y := by
  rw [matInner_def, orthogonalLinearIsometryEquiv_apply, orthogonalLinearIsometryEquiv_apply,
    real_inner_comm, inner_toEuclideanLin_right, real_inner_comm]
  have hS : O.valᵀ * (O.val * S * O.valᵀ) * O.val = S := by
    calc O.valᵀ * (O.val * S * O.valᵀ) * O.val
        = (O.valᵀ * O.val) * S * (O.valᵀ * O.val) := by simp only [Matrix.mul_assoc]
      _ = S := by simp [orthogonalGroup_transpose_mul_self]
  change ⟪x, (O.valᵀ.toEuclideanLin ∘ₗ ((O.val * S * O.valᵀ).toEuclideanLin ∘ₗ
    O.val.toEuclideanLin)) y⟫_ℝ = matInner S x y
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hS, matInner_def]

/-- $S$-weighted quadratic form $\|x\|_S^2 = \langle x, S x \rangle$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matNormSq (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  matInner S x x

lemma matNormSq_def (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matNormSq S x = matInner S x x := by rfl

@[simp, grind =] lemma matNormSq_zero (S : Matrix (Fin d) (Fin d) ℝ) :
    matNormSq S 0 = 0 := by simp [matNormSq_def]

@[simp, grind =] lemma matNormSq_neg (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : matNormSq S (-x) = matNormSq S x := by simp [matNormSq_def]

@[simp, grind =] lemma matNormSq_smul (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : matNormSq S (c • x) = c ^ 2 * matNormSq S x := by
  rw [matNormSq_def, matInner_smul_left, matInner_smul_right, ← matNormSq_def]; ring

@[simp, grind =] lemma matNormSq_one (x : EuclideanSpace ℝ (Fin d)) :
    matNormSq (1 : Matrix (Fin d) (Fin d) ℝ) x = ‖x‖ ^ 2 := by
  rw [matNormSq_def, matInner_one, real_inner_self_eq_norm_sq]

@[simp, grind =] lemma matNormSq_smul_one (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matNormSq (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) x = σ * ‖x‖ ^ 2 := by
  rw [matNormSq_def, matInner_smul_one, real_inner_self_eq_norm_sq]

@[simp, grind =] lemma matNormSq_diagonal (σ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matNormSq (Matrix.diagonal σ) x = ∑ i, σ i * x i ^ 2 := by
  rw [matNormSq_def, matInner_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma matNormSq_nonneg {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ matNormSq S x := by
  rw [matNormSq_def, matInner_eq_dotProduct]; exact hS.posSemidef.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of the $S$-quadratic form on nonzero vectors when $S \succ 0$. -/
theorem matNormSq_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : 0 < matNormSq S x := by
  rw [matNormSq_def, matInner_eq_dotProduct]
  exact hS.dotProduct_mulVec_pos (fun h ↦ hx (WithLp.ofLp_injective 2 h))

/-- Zero characterization of the $S$-quadratic form for positive definite $S$. -/
theorem matNormSq_eq_zero_iff {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} : matNormSq S x = 0 ↔ x = 0 :=
  ⟨fun hz ↦ by by_contra hx; exact (matNormSq_pos hS hx).ne' hz, fun hx ↦ by subst hx; simp⟩

lemma matNormSq_orthogonal_conj (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matNormSq (O.val * S * O.valᵀ) (orthogonalLinearIsometryEquiv O x) = matNormSq S x :=
  matInner_orthogonal_conj O S x x

/-- Origin $S$-inertia $I_S(m, q) = \sum_j m_j \|q_j\|_S^2$ of an $N$-body configuration. -/
noncomputable def matInertiaOrigin (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, m j * matNormSq S (q j)

lemma matInertiaOrigin_def (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin S m q = ∑ j, m j * matNormSq S (q j) := by rfl

@[simp, grind =] lemma matInertiaOrigin_zero (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) :
    matInertiaOrigin S m 0 = 0 := by simp [matInertiaOrigin_def]

@[simp, grind =] lemma matInertiaOrigin_neg (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin S m (-q) = matInertiaOrigin S m q := by simp [matInertiaOrigin_def]

@[simp, grind =] lemma matInertiaOrigin_smul (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (r : ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin S m (r • q) = r ^ 2 * matInertiaOrigin S m q := by
  simp only [matInertiaOrigin_def, Pi.smul_apply, matNormSq_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =] lemma matInertiaOrigin_smul_one (σ : ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) m q = σ * massNormSq m q := by
  simp only [matInertiaOrigin_def, matNormSq_smul_one, massNormSq_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =] lemma matInertiaOrigin_comp_equiv (S : Matrix (Fin d) (Fin d) ℝ)
    (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin S (m ∘ σ) (q ∘ σ) = matInertiaOrigin S m q := by
  simpa [matInertiaOrigin_def, Function.comp_apply] using
    Equiv.sum_comp σ (fun j ↦ m j * matNormSq S (q j))

lemma matInertiaOrigin_comp_orthogonal (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin (O.val * S * O.valᵀ) m (orthogonalLinearIsometryEquiv O ∘ q) =
      matInertiaOrigin S m q := by
  simp only [matInertiaOrigin_def, Function.comp_apply, matNormSq_orthogonal_conj]

/-- Strict positivity of origin $S$-inertia on nonzero configurations for positive masses and
$S \succ 0$. -/
theorem matInertiaOrigin_pos_iff {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) {q : Fin N → EuclideanSpace ℝ (Fin d)} :
    0 < matInertiaOrigin S m q ↔ q ≠ 0 := by
  refine ⟨fun hp h0 ↦ by subst h0; simp at hp, fun hne ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin N, q k ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hm j).le (matNormSq_nonneg hS (q j)))
    ⟨k, Finset.mem_univ k, mul_pos (hm k) (matNormSq_pos hS hk)⟩

/-- Barycentric $S$-inertia $\tilde{I}_S(m, q) = \sum_j m_j \|q_j - c(m, q)\|_S^2$ of an
$N$-body configuration. -/
noncomputable def matInertia (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, m j * matNormSq S (q j - barycenter m q)

lemma matInertia_def (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertia S m q = ∑ j, m j * matNormSq S (q j - barycenter m q) := by rfl

lemma matInertiaOrigin_eq_matInertia_of_barycenter_eq_zero (S : Matrix (Fin d) (Fin d) ℝ)
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)} (hb : barycenter m q = 0) :
    matInertiaOrigin S m q = matInertia S m q := by
  simp [matInertiaOrigin_def, matInertia_def, hb]

/-- **Parallel-axis identity** for the $S$-weighted inertia form: whenever $M(m) \ne 0$,
$I_S(m, q) = \tilde{I}_S(m, q) + M(m)\|c(m, q)\|_S^2$. -/
theorem matInertiaOrigin_eq_matInertia_add (S : Matrix (Fin d) (Fin d) ℝ) {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertiaOrigin S m q =
      matInertia S m q + totalMass m * matNormSq S (barycenter m q) := by
  set c := barycenter m q
  set q₀ : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ q j - c
  have hsum₀ : ∑ j, m j • q₀ j = 0 := sum_smul_sub_barycenter hm q
  have hcross₁ : (∑ j, m j * matInner S (q₀ j) c) = 0 := by
    have heq : (∑ j, m j * matInner S (q₀ j) c) = ∑ j, matInner S (m j • q₀ j) c :=
      Finset.sum_congr rfl fun j _ ↦ (matInner_smul_left S (m j) (q₀ j) c).symm
    rw [heq, ← matInner_sum_left Finset.univ S (fun j ↦ m j • q₀ j) c, hsum₀, matInner_zero_left]
  have hcross₂ : (∑ j, m j * matInner S c (q₀ j)) = 0 := by
    have heq : (∑ j, m j * matInner S c (q₀ j)) = ∑ j, matInner S c (m j • q₀ j) :=
      Finset.sum_congr rfl fun j _ ↦ (matInner_smul_right S (m j) c (q₀ j)).symm
    rw [heq, ← matInner_sum_right Finset.univ S c (fun j ↦ m j • q₀ j), hsum₀, matInner_zero_right]
  have hexp : ∀ j, matNormSq S (q j) =
      matNormSq S (q₀ j) + matInner S (q₀ j) c + matInner S c (q₀ j) + matNormSq S c := by
    intro j
    nth_rw 1 [(sub_add_cancel (q j) c).symm]
    rw [matNormSq_def, matInner_add_left, matInner_add_right, matInner_add_right]
    simp only [matNormSq_def]; ring
  simp_rw [matInertiaOrigin_def, hexp, mul_add, Finset.sum_add_distrib, hcross₁, hcross₂,
    add_zero]
  dsimp only [q₀, c]
  rw [← Finset.sum_mul, ← matInertia_def S m q, ← totalMass_def m]

@[simp, grind =] lemma matInertia_zero (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) :
    matInertia S m 0 = 0 := by simp [matInertia_def]

@[simp, grind =] lemma matInertia_neg (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : matInertia S m (-q) = matInertia S m q := by
  simp only [matInertia_def, Pi.neg_apply, barycenter_neg]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show -q j - -barycenter m q = -(q j - barycenter m q) by abel, matNormSq_neg]

@[simp, grind =] lemma matInertia_smul (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) (r : ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertia S m (r • q) = r ^ 2 * matInertia S m q := by
  simp only [matInertia_def, Pi.smul_apply, barycenter_smul, ← smul_sub, matNormSq_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma matInertia_add_const (S : Matrix (Fin d) (Fin d) ℝ) {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    matInertia S m (fun j ↦ q j + c) = matInertia S m q := by
  simp only [matInertia_def, barycenter_add_const hm, add_sub_add_right_eq_sub]

@[simp, grind =] lemma matInertia_comp_equiv (S : Matrix (Fin d) (Fin d) ℝ) (σ : Fin N ≃ Fin N)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertia S (m ∘ σ) (q ∘ σ) = matInertia S m q := by
  simp only [matInertia_def, barycenter_comp_equiv, Function.comp_apply]
  exact Equiv.sum_comp σ (fun j ↦ m j * matNormSq S (q j - barycenter m q))

lemma matInertia_comp_orthogonal (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    matInertia (O.val * S * O.valᵀ) m (orthogonalLinearIsometryEquiv O ∘ q) = matInertia S m q := by
  let e := (orthogonalLinearIsometryEquiv O).toLinearIsometry
  have hb : barycenter m (orthogonalLinearIsometryEquiv O ∘ q) =
      orthogonalLinearIsometryEquiv O (barycenter m q) :=
    barycenter_comp_linearIsometry e m q
  simp only [matInertia_def, Function.comp_apply, hb, ← map_sub, matNormSq_orthogonal_conj]

/-- Strict positivity of barycentric $S$-inertia for collision-free configurations with $N \ge 2$,
positive masses, and positive definite $S$. -/
theorem matInertia_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : IsCollisionFree q) :
    0 < matInertia S m q := by
  refine (matInertiaOrigin_pos_iff hS hm).mpr fun h0 ↦ ?_
  have h00 : q ⟨0, by omega⟩ - barycenter m q = 0 := congr_fun h0 ⟨0, by omega⟩
  have h01 : q ⟨1, by omega⟩ - barycenter m q = 0 := congr_fun h0 ⟨1, by omega⟩
  exact hq.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
    ((sub_eq_zero.mp h00).trans (sub_eq_zero.mp h01).symm)

lemma matInertia_ne_zero {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ j, 0 < m j) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : IsCollisionFree q) :
    matInertia S m q ≠ 0 := (matInertia_pos hS hm hN hq).ne'

end MatrixForms

/-! ### Balanced configurations and characterizations -/

section BalancedConfigs

variable {d N : ℕ}

/-- A configuration $q : \mathrm{Fin}\, N \to \mathbb{R}^d$ is an $S$-balanced configuration with
multiplier $\lambda \in \mathbb{R}$ for mass vector $m$ if it is collision-free and satisfies
$(\nabla_M U(q))_k + \lambda S(q_k - c(m, q)) = 0$ for every body $k$. -/
def IsBalancedConfigWith (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) : Prop :=
  IsCollisionFree q ∧
    ∀ k, newtonianGrad m q k + lam • S.toEuclideanLin (q k - barycenter m q) = 0

lemma isBalancedConfigWith_def (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith S m q lam = (IsCollisionFree q ∧
      ∀ k, newtonianGrad m q k + lam • S.toEuclideanLin (q k - barycenter m q) = 0) := by rfl

lemma isBalancedConfigWith_iff {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ} :
    IsBalancedConfigWith S m q lam ↔ IsCollisionFree q ∧
      ∀ k, newtonianGrad m q k + lam • S.toEuclideanLin (q k - barycenter m q) = 0 := by rfl

/-- A configuration $q : \mathrm{Fin}\, N \to \mathbb{R}^d$ is an $S$-balanced configuration for
mass vector $m$ if there exists a nonzero multiplier $\lambda \ne 0$ satisfying
`Dynamics.IsBalancedConfigWith S m q lam`. -/
def IsBalancedConfig (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ lam ≠ 0, IsBalancedConfigWith S m q lam

lemma isBalancedConfig_def (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig S m q = ∃ lam ≠ 0, IsBalancedConfigWith S m q lam := by rfl

lemma isBalancedConfig_iff {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsBalancedConfig S m q ↔ ∃ lam ≠ 0, IsBalancedConfigWith S m q lam := by rfl

/-- A configuration $q : \mathrm{Fin}\, N \to \mathbb{R}^d$ is a normalized $S$-balanced
configuration for mass vector $m$ if it is $S$-balanced, has barycenter $0$, and has origin
$S$-inertia $I_S(m, q) = 1$. -/
def IsNormalizedBalancedConfig (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsBalancedConfig S m q ∧ barycenter m q = 0 ∧ matInertiaOrigin S m q = 1

lemma isNormalizedBalancedConfig_def (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedBalancedConfig S m q =
      (IsBalancedConfig S m q ∧ barycenter m q = 0 ∧ matInertiaOrigin S m q = 1) := by rfl

lemma isNormalizedBalancedConfig_iff_unfold {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsNormalizedBalancedConfig S m q ↔
      IsBalancedConfig S m q ∧ barycenter m q = 0 ∧ matInertiaOrigin S m q = 1 := by rfl

lemma IsBalancedConfigWith.isCollisionFree {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hq : IsBalancedConfigWith S m q lam) : IsCollisionFree q := hq.1

lemma IsBalancedConfigWith.eq_zero {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hq : IsBalancedConfigWith S m q lam) (k : Fin N) :
    newtonianGrad m q k + lam • S.toEuclideanLin (q k - barycenter m q) = 0 := hq.2 k

lemma IsBalancedConfigWith.isBalancedConfig {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hq : IsBalancedConfigWith S m q lam) (hlam : lam ≠ 0) :
    IsBalancedConfig S m q := ⟨lam, hlam, hq⟩

lemma IsBalancedConfig.isCollisionFree {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : IsBalancedConfig S m q) :
    IsCollisionFree q := hq.choose_spec.2.isCollisionFree

lemma IsNormalizedBalancedConfig.isBalancedConfig {S : Matrix (Fin d) (Fin d) ℝ}
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)}
    (hq : IsNormalizedBalancedConfig S m q) : IsBalancedConfig S m q := hq.1

lemma IsNormalizedBalancedConfig.barycenter_eq_zero {S : Matrix (Fin d) (Fin d) ℝ}
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)}
    (hq : IsNormalizedBalancedConfig S m q) : barycenter m q = 0 := hq.2.1

lemma IsNormalizedBalancedConfig.matInertiaOrigin_eq_one {S : Matrix (Fin d) (Fin d) ℝ}
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)}
    (hq : IsNormalizedBalancedConfig S m q) : matInertiaOrigin S m q = 1 := hq.2.2

lemma IsNormalizedBalancedConfig.isCollisionFree {S : Matrix (Fin d) (Fin d) ℝ}
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)}
    (hq : IsNormalizedBalancedConfig S m q) : IsCollisionFree q :=
  hq.isBalancedConfig.isCollisionFree

private lemma toEuclideanLin_ne_zero_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : S.toEuclideanLin v ≠ 0 := fun h0 ↦
  hv ((matNormSq_eq_zero_iff hS).mp (by rw [matNormSq_def, matInner_def, h0, inner_zero_right]))

/-- **Uniqueness of the balanced-configuration multiplier**: for $N \ge 2$ and positive definite
$S$, any $S$-balanced configuration determines its multiplier $\lambda$ uniquely. -/
theorem IsBalancedConfigWith.unique_lam (hN : 2 ≤ N) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam₁ lam₂ : ℝ}
    (h₁ : IsBalancedConfigWith S m q lam₁) (h₂ : IsBalancedConfigWith S m q lam₂) :
    lam₁ = lam₂ := by
  have hne : ∃ k : Fin N, q k - barycenter m q ≠ 0 := by
    by_contra h; push Not at h
    exact h₁.isCollisionFree.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
      ((sub_eq_zero.mp (h ⟨0, by omega⟩)).trans (sub_eq_zero.mp (h ⟨1, by omega⟩)).symm)
  obtain ⟨k, hk⟩ := hne
  have hsub : (lam₁ - lam₂) • S.toEuclideanLin (q k - barycenter m q) = 0 := by
    rw [sub_smul]
    simpa [add_sub_add_left_eq_sub] using congr_arg₂ (· - ·) (h₁.eq_zero k) (h₂.eq_zero k)
  exact sub_eq_zero.mp
    ((smul_eq_zero.mp hsub).resolve_right (toEuclideanLin_ne_zero_of_posDef hS hk))

private lemma smul_newtonianGrad_apply_euclid (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N) :
    m k • newtonianGrad m q k =
      ∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ 3) • (q j - q k) := by
  rw [newtonianGrad_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]

/-- **Force-balance characterization** of $S$-balanced configurations when all masses are nonzero.
-/
theorem isBalancedConfigWith_iff_mul_mass {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ} :
    IsBalancedConfigWith S m q lam ↔ IsCollisionFree q ∧
      ∀ k, (∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ 3) • (q j - q k)) +
        (lam * m k) • S.toEuclideanLin (q k - barycenter m q) = 0 := by
  rw [isBalancedConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hmul : m k • (newtonianGrad m q k + lam • S.toEuclideanLin (q k - barycenter m q)) =
      (∑ j ∈ Finset.univ.erase k, (m k * m j / ‖q k - q j‖ ^ 3) • (q j - q k)) +
        (lam * m k) • S.toEuclideanLin (q k - barycenter m q) := by
    rw [smul_add, smul_newtonianGrad_apply_euclid, smul_smul, mul_comm (m k) lam]
  rw [← hmul, smul_eq_zero]
  exact (or_iff_right (hm k)).symm

/-- Pairwise rewriting of the $S$-balanced residual when total mass is nonzero. -/
theorem newtonianGrad_add_smul_toEuclideanLin_sub_barycenter (S : Matrix (Fin d) (Fin d) ℝ)
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (k : Fin N) :
    newtonianGrad m q k + lam • S.toEuclideanLin (q k - barycenter m q) =
      ∑ j ∈ Finset.univ.erase k,
        m j • (((1 / ‖q k - q j‖ ^ 3) • (1 : Matrix (Fin d) (Fin d) ℝ) -
          (lam / totalMass m) • S).toEuclideanLin (q j - q k)) := by
  have hbary : lam • S.toEuclideanLin (q k - barycenter m q) =
      ∑ j ∈ Finset.univ.erase k,
        (-((m j * (lam / totalMass m)) • S.toEuclideanLin (q j - q k))) := by
    calc lam • S.toEuclideanLin (q k - barycenter m q)
        = (lam / totalMass m) • S.toEuclideanLin (totalMass m • (q k - barycenter m q)) := by
            rw [map_smul, smul_smul, div_mul_cancel₀ _ hm]
      _ = (lam / totalMass m) • S.toEuclideanLin (∑ j, m j • (q k - q j)) := by
            rw [totalMass_smul_sub_barycenter hm]
      _ = (lam / totalMass m) •
            S.toEuclideanLin (∑ j ∈ Finset.univ.erase k, m j • (q k - q j)) := by
            congr 2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, smul_zero,
              zero_add]
      _ = (lam / totalMass m) • ∑ j ∈ Finset.univ.erase k, m j • S.toEuclideanLin (q k - q j) := by
            simp only [map_sum, map_smul]
      _ = ∑ j ∈ Finset.univ.erase k,
            (-((m j * (lam / totalMass m)) • S.toEuclideanLin (q j - q k))) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← neg_sub (q j) (q k), map_neg, smul_neg, smul_neg, smul_smul, mul_comm]
  rw [newtonianGrad_apply, hbary, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
    map_smul Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
  conv_rhs => rw [smul_sub, smul_smul, smul_smul, mul_one_div, sub_eq_add_neg]

/-- **Pairwise (Albouy–Chenciner) characterization** of $S$-balanced configurations when total
mass is nonzero. -/
theorem isBalancedConfigWith_iff_pairwise {S : Matrix (Fin d) (Fin d) ℝ} {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ} :
    IsBalancedConfigWith S m q lam ↔ IsCollisionFree q ∧ ∀ k, ∑ j ∈ Finset.univ.erase k,
      m j • (((1 / ‖q k - q j‖ ^ 3) • (1 : Matrix (Fin d) (Fin d) ℝ) -
        (lam / totalMass m) • S).toEuclideanLin (q j - q k)) = 0 := by
  simp only [isBalancedConfigWith_iff, newtonianGrad_add_smul_toEuclideanLin_sub_barycenter S hm]

lemma IsBalancedConfigWith.lam_mul_matInertia_eq {S : Matrix (Fin d) (Fin d) ℝ}
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hq : IsBalancedConfigWith S m q lam) :
    lam * matInertia S m q = newtonianPotential m q := by
  set q₀ : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ q k - barycenter m q
  have hconst : massInner m (newtonianGrad m q) (fun _ ↦ barycenter m q) = 0 := by
    rw [massInner_def]
    have hsum : (∑ k, m k * ⟪newtonianGrad m q k, barycenter m q⟫_ℝ) =
        ⟪∑ k, m k • newtonianGrad m q k, barycenter m q⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ (real_inner_smul_left _ _ _).symm
    rw [hsum, sum_smul_newtonianGrad, inner_zero_left]
  have hinner : massInner m (newtonianGrad m q) q₀ = -newtonianPotential m q := by
    change massInner m (newtonianGrad m q) (q - fun _ ↦ barycenter m q) = _
    rw [massInner_sub_right, massInner_newtonianGrad_self m hq.isCollisionFree, hconst, sub_zero]
  have hpair : ∑ k, m k * ⟪q₀ k, newtonianGrad m q k + lam • S.toEuclideanLin (q₀ k)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hq.eq_zero k, inner_zero_right, mul_zero]
  have hexp : (∑ k, m k * ⟪q₀ k, newtonianGrad m q k + lam • S.toEuclideanLin (q₀ k)⟫_ℝ) =
      massInner m (newtonianGrad m q) q₀ + lam * matInertia S m q := by
    simp only [inner_add_right, real_inner_smul_right, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [massInner_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
    · rw [matInertia_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [matNormSq_def, matInner_def]; ring
  rw [hexp, hinner] at hpair; linarith

/-- **Explicit multiplier formula**: for any $S$-balanced configuration of $N \ge 2$ positive
masses with positive definite $S$, $\lambda = U_m(q) / \tilde{I}_S(m, q)$. -/
theorem IsBalancedConfigWith.lam_eq_div_matInertia {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hq : IsBalancedConfigWith S m q lam) :
    lam = newtonianPotential m q / matInertia S m q :=
  eq_div_of_mul_eq (matInertia_ne_zero hS hm hN hq.isCollisionFree) hq.lam_mul_matInertia_eq

/-- **Strict positivity of the multiplier**: for $N \ge 2$, positive masses, and positive definite
$S$, any $S$-balanced configuration has $\lambda > 0$. -/
theorem IsBalancedConfigWith.lam_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hq : IsBalancedConfigWith S m q lam) :
    0 < lam := by
  rw [hq.lam_eq_div_matInertia hS hm hN]
  exact div_pos (newtonianPotential_pos hm hN hq.isCollisionFree)
    (matInertia_pos hS hm hN hq.isCollisionFree)

/-- For $N \ge 2$, positive masses, and positive definite $S$, `Dynamics.IsBalancedConfig` reduces
to $\exists \lambda, \mathrm{IsBalancedConfigWith}\, S\, m\, q\, \lambda$. -/
theorem isBalancedConfig_iff_exists {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsBalancedConfig S m q ↔ ∃ lam, IsBalancedConfigWith S m q lam :=
  ⟨fun ⟨lam, _, hq⟩ ↦ ⟨lam, hq⟩, fun ⟨lam, hq⟩ ↦ ⟨lam, (hq.lam_pos hS hm hN).ne', hq⟩⟩

/-- Every normalized $S$-balanced configuration satisfies the $S$-balanced system with
multiplier $\lambda = U_m(q)$. -/
theorem IsNormalizedBalancedConfig.isBalancedConfigWith {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : IsNormalizedBalancedConfig S m q) :
    IsBalancedConfigWith S m q (newtonianPotential m q) := by
  obtain ⟨lam, _, hlam⟩ := hq.isBalancedConfig
  have hI : matInertia S m q = 1 := by
    rw [← matInertiaOrigin_eq_matInertia_of_barycenter_eq_zero S hq.barycenter_eq_zero,
      hq.matInertiaOrigin_eq_one]
  exact (show lam = newtonianPotential m q by
    rw [hlam.lam_eq_div_matInertia hS hm hN, hI, div_one]) ▸ hlam

/-- Characterization of normalized $S$-balanced configurations for $N \ge 2$ positive masses and
positive definite $S$: the equation with multiplier $U_m(q)$ and unit origin $S$-inertia
automatically force $q_0(m, q) = 0$. -/
theorem isNormalizedBalancedConfig_iff {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsNormalizedBalancedConfig S m q ↔ IsCollisionFree q ∧ matInertiaOrigin S m q = 1 ∧
      ∀ k, newtonianGrad m q k + newtonianPotential m q • S.toEuclideanLin (q k) = 0 := by
  refine ⟨fun hq ↦ ⟨hq.isCollisionFree, hq.matInertiaOrigin_eq_one, fun k ↦ by
    simpa [hq.barycenter_eq_zero] using (hq.isBalancedConfigWith hS hm hN).eq_zero k⟩, ?_⟩
  rintro ⟨hqcf, hI, heq⟩
  have hsum : ∑ k, m k • (newtonianGrad m q k +
      newtonianPotential m q • S.toEuclideanLin (q k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [heq k, smul_zero]
  have hsum_lin : (∑ k, m k • S.toEuclideanLin (q k)) = S.toEuclideanLin (∑ k, m k • q k) := by
    simp only [map_sum, map_smul]
  simp only [smul_add, Finset.sum_add_distrib, sum_smul_newtonianGrad, zero_add,
    smul_comm (m _) (newtonianPotential m q), ← Finset.smul_sum, hsum_lin] at hsum
  have hUpos : 0 < newtonianPotential m q := newtonianPotential_pos hm hN hqcf
  have hSlin : S.toEuclideanLin (∑ k, m k • q k) = 0 :=
    (smul_eq_zero.mp hsum).resolve_left hUpos.ne'
  have hsum_q : ∑ k, m k • q k = 0 := by
    by_contra hnz; exact toEuclideanLin_ne_zero_of_posDef hS hnz hSlin
  have hbary : barycenter m q = 0 := by rw [barycenter_def, hsum_q, smul_zero]
  exact ⟨⟨newtonianPotential m q, hUpos.ne', hqcf, fun k ↦ by simpa [hbary] using heq k⟩,
    hbary, hI⟩

end BalancedConfigs

/-! ### Bridges to classical central configurations -/

section CentralBridge

variable {d N : ℕ}

private lemma posDef_smul_one {σ : ℝ} (hσ : 0 < σ) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact mul_pos hσ (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)

lemma isBalancedConfigWith_smul_one_iff (σ : ℝ) (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) m q lam ↔
      IsCentralConfigWith m q (σ * lam) := by
  simp only [isBalancedConfigWith_iff, isCentralConfigWith_iff, map_smul,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_comm lam σ]

lemma isBalancedConfigWith_one_iff (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    IsBalancedConfigWith (1 : Matrix (Fin d) (Fin d) ℝ) m q lam ↔ IsCentralConfigWith m q lam := by
  rw [← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ), isBalancedConfigWith_smul_one_iff, one_mul]

/-- For $\sigma \ne 0$, $N \ge 2$, and positive masses, $(\sigma I_d)$-balanced configurations
coincide with unnormalized central configurations. -/
theorem isBalancedConfig_smul_one_iff {σ : ℝ} (hσ : σ ≠ 0) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (hN : 2 ≤ N) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) m q ↔ IsCentralConfig m q := by
  simp only [isBalancedConfig_iff, isBalancedConfigWith_smul_one_iff, isCentralConfig_iff]
  refine ⟨fun ⟨lam, _, hlam⟩ ↦ ⟨σ * lam, hlam⟩, fun ⟨mu, hmu⟩ ↦ ?_⟩
  refine ⟨σ⁻¹ * mu, mul_ne_zero (inv_ne_zero hσ) (hmu.lam_pos hm hN).ne', ?_⟩
  simpa [mul_inv_cancel_left₀ hσ] using hmu

/-- $I_d$-balanced configurations coincide with unnormalized central configurations. -/
theorem isBalancedConfig_one_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig (1 : Matrix (Fin d) (Fin d) ℝ) m q ↔ IsCentralConfig m q := by
  simpa using isBalancedConfig_smul_one_iff one_ne_zero hm hN q

/-- Normalization bridge between $(\sigma I_d)$-balanced and normalized central configurations. -/
theorem isNormalizedBalancedConfig_smul_one_iff_isCentralConfiguration {σ : ℝ} (hσ : 0 < σ)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedBalancedConfig (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) m q ↔
      IsCentralConfiguration m (Real.sqrt σ • q) := by
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hsr : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  rw [isNormalizedBalancedConfig_iff (posDef_smul_one hσ) hm hN, isCentralConfiguration_iff,
    isCollisionFree_smul_iff hsr.ne', matInertiaOrigin_smul_one,
    massNorm_eq_one_iff, massNormSq_smul, hsq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [funext_iff]; simp only [Pi.zero_apply]
  refine forall_congr' fun k ↦ ?_
  have hgrad : sphericalNewtonianGrad m (Real.sqrt σ • q) k =
      σ⁻¹ • (newtonianGrad m q k +
        newtonianPotential m q • (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (q k)) := by
    rw [sphericalNewtonianGrad_apply, newtonianGrad_smul hsr, newtonianPotential_smul hsr,
      hsq, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      Pi.smul_apply, Pi.smul_apply, smul_add, smul_smul, smul_smul, smul_smul]
    congr 2; field_simp [hσ.ne', hsr.ne']
  rw [hgrad, smul_eq_zero]
  exact (or_iff_right (inv_ne_zero hσ.ne')).symm

/-- Normalized $I_d$-balanced configurations coincide with normalized central configurations. -/
theorem isNormalizedBalancedConfig_one_iff_isCentralConfiguration {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (hN : 2 ≤ N) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedBalancedConfig (1 : Matrix (Fin d) (Fin d) ℝ) m q ↔
      IsCentralConfiguration m q := by
  simpa using isNormalizedBalancedConfig_smul_one_iff_isCentralConfiguration zero_lt_one hm hN q

end CentralBridge

/-! ### Symmetry invariances and orthogonal equivariance -/

section Symmetries

variable {d N : ℕ}

/-- **Translation invariance** of `Dynamics.IsBalancedConfigWith` when total mass is nonzero. -/
theorem isBalancedConfigWith_add_const_iff (S : Matrix (Fin d) (Fin d) ℝ) {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith S m (fun j ↦ q j + c) lam ↔ IsBalancedConfigWith S m q lam := by
  simp only [isBalancedConfigWith_iff, isCollisionFree_add_const_iff, newtonianGrad_add_const,
    barycenter_add_const hm, add_sub_add_right_eq_sub]

/-- Translation invariance of `Dynamics.IsBalancedConfig` when total mass is nonzero. -/
theorem isBalancedConfig_add_const_iff (S : Matrix (Fin d) (Fin d) ℝ) {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig S m (fun j ↦ q j + c) ↔ IsBalancedConfig S m q := by
  simp only [isBalancedConfig_iff, isBalancedConfigWith_add_const_iff S hm]

/-- **Nonzero dilation equivariance** of `Dynamics.IsBalancedConfigWith`: $r q$ is $S$-balanced
with multiplier $\lambda$ if and only if $q$ is $S$-balanced with multiplier $|r|^3 \lambda$. -/
theorem isBalancedConfigWith_smul_ne_zero_iff (S : Matrix (Fin d) (Fin d) ℝ) {r : ℝ}
    (hr : r ≠ 0) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith S m (r • q) lam ↔ IsBalancedConfigWith S m q (|r| ^ 3 * lam) := by
  rw [isBalancedConfigWith_iff, isBalancedConfigWith_iff, isCollisionFree_smul_iff hr]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  have hrew : newtonianGrad m (r • q) k +
        lam • S.toEuclideanLin ((r • q) k - barycenter m (r • q)) =
      (r / |r| ^ 3) • (newtonianGrad m q k +
        (|r| ^ 3 * lam) • S.toEuclideanLin (q k - barycenter m q)) := by
    rw [newtonianGrad_smul_ne_zero hr, barycenter_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub,
      map_smul, smul_smul]
    conv_rhs => rw [smul_add, smul_smul]
    rw [show r / |r| ^ 3 * (|r| ^ 3 * lam) = lam * r by field_simp [habs]]
  rw [hrew, smul_eq_zero]
  exact or_iff_right (div_ne_zero hr (pow_ne_zero 3 habs))

/-- Positive dilation equivariance of `Dynamics.IsBalancedConfigWith`. -/
theorem isBalancedConfigWith_smul_iff (S : Matrix (Fin d) (Fin d) ℝ) {r : ℝ} (hr : 0 < r)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith S m (r • q) lam ↔ IsBalancedConfigWith S m q (r ^ 3 * lam) := by
  simpa [abs_of_pos hr] using isBalancedConfigWith_smul_ne_zero_iff S hr.ne' m q lam

/-- Nonzero dilation invariance of `Dynamics.IsBalancedConfig`. -/
theorem isBalancedConfig_smul_iff (S : Matrix (Fin d) (Fin d) ℝ) {r : ℝ} (hr : r ≠ 0)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig S m (r • q) ↔ IsBalancedConfig S m q := by
  have hpow : |r| ^ 3 ≠ 0 := pow_ne_zero 3 (abs_ne_zero.mpr hr)
  refine ⟨fun ⟨lam, hlam, h⟩ ↦ ⟨|r| ^ 3 * lam, mul_ne_zero hpow hlam,
    (isBalancedConfigWith_smul_ne_zero_iff S hr m q lam).mp h⟩, fun ⟨lam, hlam, h⟩ ↦ ?_⟩
  refine ⟨lam / |r| ^ 3, div_ne_zero hlam hpow,
    (isBalancedConfigWith_smul_ne_zero_iff S hr m q (lam / |r| ^ 3)).mpr ?_⟩
  rwa [mul_div_cancel₀ _ hpow]

/-- Permutation equivariance of `Dynamics.IsBalancedConfigWith`. -/
theorem isBalancedConfigWith_comp_equiv_iff (S : Matrix (Fin d) (Fin d) ℝ) (σ : Fin N ≃ Fin N)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith S (m ∘ σ) (q ∘ σ) lam ↔ IsBalancedConfigWith S m q lam := by
  rw [isBalancedConfigWith_iff, isBalancedConfigWith_iff, isCollisionFree_comp_equiv_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [newtonianGrad_comp_equiv, barycenter_comp_equiv, Function.comp_apply]
  exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩

/-- Permutation equivariance of `Dynamics.IsBalancedConfig`. -/
theorem isBalancedConfig_comp_equiv_iff (S : Matrix (Fin d) (Fin d) ℝ) (σ : Fin N ≃ Fin N)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig S (m ∘ σ) (q ∘ σ) ↔ IsBalancedConfig S m q := by
  simp only [isBalancedConfig_iff, isBalancedConfigWith_comp_equiv_iff]

/-- Permutation equivariance of `Dynamics.IsNormalizedBalancedConfig`. -/
theorem isNormalizedBalancedConfig_comp_equiv_iff (S : Matrix (Fin d) (Fin d) ℝ)
    (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedBalancedConfig S (m ∘ σ) (q ∘ σ) ↔ IsNormalizedBalancedConfig S m q := by
  simp only [isNormalizedBalancedConfig_iff_unfold, isBalancedConfig_comp_equiv_iff,
    barycenter_comp_equiv, matInertiaOrigin_comp_equiv]

/-- **Nonzero mass-scaling equivariance** of `Dynamics.IsBalancedConfigWith`. -/
theorem isBalancedConfigWith_smul_mass_iff (S : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : c ≠ 0)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsBalancedConfigWith S (c • m) q lam ↔ IsBalancedConfigWith S m q (c⁻¹ * lam) := by
  rw [isBalancedConfigWith_iff, isBalancedConfigWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hrew : newtonianGrad (c • m) q k + lam • S.toEuclideanLin (q k - barycenter (c • m) q) =
      c • (newtonianGrad m q k + (c⁻¹ * lam) • S.toEuclideanLin (q k - barycenter m q)) := by
    rw [newtonianGrad_smul_mass, barycenter_smul_mass hc, Pi.smul_apply, smul_add, smul_smul,
      mul_inv_cancel_left₀ hc]
  rw [hrew, smul_eq_zero]; exact or_iff_right hc

/-- Nonzero mass-scaling invariance of `Dynamics.IsBalancedConfig`. -/
theorem isBalancedConfig_smul_mass_iff (S : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : c ≠ 0)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig S (c • m) q ↔ IsBalancedConfig S m q := by
  refine ⟨fun ⟨lam, hlam, h⟩ ↦ ⟨c⁻¹ * lam, mul_ne_zero (inv_ne_zero hc) hlam,
    (isBalancedConfigWith_smul_mass_iff S hc m q lam).mp h⟩,
    fun ⟨lam, hlam, h⟩ ↦ ⟨c * lam, mul_ne_zero hc hlam,
      (isBalancedConfigWith_smul_mass_iff S hc m q (c * lam)).mpr ?_⟩⟩
  rwa [inv_mul_cancel_left₀ hc]

/-- **Orthogonal equivariance** of `Dynamics.IsBalancedConfigWith`: under $O \in \mathrm{O}(d)$,
$O q$ is $(O S O^T)$-balanced with the same multiplier $\lambda$ if and only if $q$ is
$S$-balanced with multiplier $\lambda$. -/
theorem isBalancedConfigWith_comp_orthogonal_iff (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    IsBalancedConfigWith (O.val * S * O.valᵀ) m (orthogonalLinearIsometryEquiv O ∘ q) lam ↔
      IsBalancedConfigWith S m q lam := by
  let e := (orthogonalLinearIsometryEquiv O).toLinearIsometry
  rw [isBalancedConfigWith_iff, isBalancedConfigWith_iff,
    show (⇑(orthogonalLinearIsometryEquiv O) ∘ q) = ⇑e ∘ q from rfl,
    isCollisionFree_comp_linearIsometry_iff e]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hlin : (O.val * S * O.valᵀ).toEuclideanLin (e (q k) - barycenter m (e ∘ q)) =
      e (S.toEuclideanLin (q k - barycenter m q)) := by
    rw [barycenter_comp_linearIsometry e m q, ← map_sub]
    change ((O.val * S * O.valᵀ).toEuclideanLin ∘ₗ O.val.toEuclideanLin) (q k - barycenter m q) =
      (O.val.toEuclideanLin ∘ₗ S.toEuclideanLin) (q k - barycenter m q)
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_assoc, Matrix.mul_assoc,
      orthogonalGroup_transpose_mul_self, Matrix.mul_one, Matrix.toLpLin_mul_same]
  have hgrad : newtonianGrad m (e ∘ q) k = e (newtonianGrad m q k) :=
    congr_fun (newtonianGrad_comp_linearIsometry e m q) k
  rw [Function.comp_apply, hgrad, hlin, ← map_smul, ← map_add]
  exact map_eq_zero_iff e e.injective

/-- Orthogonal conjugation equivariance of `Dynamics.IsBalancedConfig`. -/
theorem isBalancedConfig_comp_orthogonal_iff (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsBalancedConfig (O.val * S * O.valᵀ) m (orthogonalLinearIsometryEquiv O ∘ q) ↔
      IsBalancedConfig S m q := by
  simp only [isBalancedConfig_iff, isBalancedConfigWith_comp_orthogonal_iff]

/-- Orthogonal conjugation equivariance of `Dynamics.IsNormalizedBalancedConfig`. -/
theorem isNormalizedBalancedConfig_comp_orthogonal_iff (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsNormalizedBalancedConfig (O.val * S * O.valᵀ) m (orthogonalLinearIsometryEquiv O ∘ q) ↔
      IsNormalizedBalancedConfig S m q := by
  let e := (orthogonalLinearIsometryEquiv O).toLinearIsometry
  have hb : barycenter m (orthogonalLinearIsometryEquiv O ∘ q) = 0 ↔ barycenter m q = 0 := by
    rw [show (⇑(orthogonalLinearIsometryEquiv O) ∘ q) = ⇑e ∘ q from rfl,
      barycenter_comp_linearIsometry e m q]
    exact map_eq_zero_iff e e.injective
  simp only [isNormalizedBalancedConfig_iff_unfold, isBalancedConfig_comp_orthogonal_iff, hb,
    matInertiaOrigin_comp_orthogonal]

end Symmetries

/-! ### Recentering and normalization bridge -/

section NormalizationBridge

variable {d N : ℕ}

/-- Recentering and $S$-normalizing an `IsBalancedConfigWith` yields a normalized $S$-balanced
configuration. -/
theorem IsBalancedConfigWith.isNormalizedBalancedConfig_recenter_normalize
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hq : IsBalancedConfigWith S m q lam) :
    IsNormalizedBalancedConfig S m
      ((Real.sqrt (matInertia S m q))⁻¹ • (fun k ↦ q k - barycenter m q)) := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  set q₀ : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ q k - barycenter m q
  set r : ℝ := Real.sqrt (matInertia S m q)
  have hIpos : 0 < matInertia S m q := matInertia_pos hS hm hN hq.isCollisionFree
  have hrpos : 0 < r := Real.sqrt_pos.mpr hIpos
  have hq₀ : IsBalancedConfigWith S m q₀ lam := by
    simpa [q₀, sub_eq_add_neg] using
      (isBalancedConfigWith_add_const_iff S hM q (-barycenter m q) lam).mpr hq
  have hbal : IsBalancedConfig S m (r⁻¹ • q₀) := by
    refine ⟨r ^ 3 * lam, mul_ne_zero (pow_ne_zero 3 hrpos.ne') (hq.lam_pos hS hm hN).ne', ?_⟩
    refine (isBalancedConfigWith_smul_iff S (inv_pos.mpr hrpos) m q₀ (r ^ 3 * lam)).mpr ?_
    rwa [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hrpos.ne'), one_mul]
  refine ⟨hbal, ?_, ?_⟩
  · rw [barycenter_smul, barycenter_sub_barycenter hM q, smul_zero]
  · rw [matInertiaOrigin_smul, show matInertiaOrigin S m q₀ = matInertia S m q from rfl,
      inv_pow, Real.sq_sqrt hIpos.le, inv_mul_cancel₀ hIpos.ne']

/-- **Bidirectional recentering and normalization bridge**: for $N \ge 2$, positive masses, and
positive definite $S$, $\tilde{I}_S(m, q)^{-1/2}(q - c(m, q))$ is normalized $S$-balanced if and
only if $q$ is $S$-balanced. -/
theorem isNormalizedBalancedConfig_recenter_normalize_iff {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsNormalizedBalancedConfig S m
        ((Real.sqrt (matInertia S m q))⁻¹ • (fun k ↦ q k - barycenter m q)) ↔
      IsBalancedConfig S m q := by
  refine ⟨fun hs ↦ ?_, fun ⟨_, _, hq⟩ ↦ hq.isNormalizedBalancedConfig_recenter_normalize hS hm hN⟩
  set q₀ : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ q k - barycenter m q
  set r : ℝ := Real.sqrt (matInertia S m q)
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by omega) hm
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hzero : r⁻¹ • q₀ = fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
      rw [hr0, inv_zero, zero_smul]; rfl
    exact not_isCollisionFree_const hN (0 : EuclideanSpace ℝ (Fin d)) (hzero ▸ hs.isCollisionFree)
  have hq₀ : IsBalancedConfig S m q₀ := by
    rw [(smul_inv_smul₀ hr_ne q₀).symm]
    exact (isBalancedConfig_smul_iff S hr_ne m (r⁻¹ • q₀)).mpr hs.isBalancedConfig
  rw [← show (fun k ↦ q₀ k + barycenter m q) = q from funext fun k ↦ sub_add_cancel _ _]
  exact (isBalancedConfig_add_const_iff S hM q₀ (barycenter m q)).mpr hq₀

end NormalizationBridge

/-! ### Consequence 1 (O(d)-invariance of CC) and Consequence 2 (orthogonal diagonalization) -/

section Consequences

variable {d N : ℕ}

/-- **Orthogonal invariance of central configurations**: specializing $S = I_d$ in
`Dynamics.isBalancedConfigWith_comp_orthogonal_iff` recovers $\mathrm{O}(d)$-invariance of
`Dynamics.IsCentralConfigWith`. -/
theorem isCentralConfigWith_comp_orthogonal_iff (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    IsCentralConfigWith m (orthogonalLinearIsometryEquiv O ∘ q) lam ↔
      IsCentralConfigWith m q lam := by
  have h1 : O.val * (1 : Matrix (Fin d) (Fin d) ℝ) * O.valᵀ = 1 := by
    rw [Matrix.mul_one, orthogonalGroup_mul_transpose_self]
  rw [← isBalancedConfigWith_one_iff, ← isBalancedConfigWith_one_iff]
  nth_rw 1 [← h1]
  exact isBalancedConfigWith_comp_orthogonal_iff O 1 m q lam

/-- Orthogonal invariance of `Dynamics.IsCentralConfig`. -/
theorem isCentralConfig_comp_orthogonal_iff (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCentralConfig m (orthogonalLinearIsometryEquiv O ∘ q) ↔ IsCentralConfig m q := by
  simp only [isCentralConfig_iff, isCentralConfigWith_comp_orthogonal_iff]

/-- Orthogonal invariance of `Dynamics.IsCentralConfiguration`. -/
theorem isCentralConfiguration_comp_orthogonal_iff (O : Matrix.orthogonalGroup (Fin d) ℝ)
    (m : Fin N → ℝ) (s : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCentralConfiguration m (orthogonalLinearIsometryEquiv O ∘ s) ↔ IsCentralConfiguration m s :=
  isCentralConfiguration_comp_linearIsometry_iff (orthogonalLinearIsometryEquiv O).toLinearIsometry

private lemma isHermitian_eigenvectorUnitary_conj {S : Matrix (Fin d) (Fin d) ℝ}
    (hHerm : S.IsHermitian) :
    (hHerm.eigenvectorUnitary⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).val * S *
        (hHerm.eigenvectorUnitary⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).valᵀ =
      Matrix.diagonal hHerm.eigenvalues := by
  have hspec := hHerm.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hcoe : (hHerm.eigenvectorUnitary⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).val =
      hHerm.eigenvectorUnitary.valᵀ := orthogonalGroup_inv_coe hHerm.eigenvectorUnitary
  have hstar : ((star hHerm.eigenvectorUnitary : Matrix.unitaryGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) = hHerm.eigenvectorUnitary.valᵀ := by
    change star hHerm.eigenvectorUnitary.val = hHerm.eigenvectorUnitary.valᵀ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] at hspec
  simpa [hcoe] using hspec

/-- Orthogonal diagonalization of real symmetric matrices via `eigenvectorUnitary`. -/
theorem exists_orthogonal_diagonal_of_isSymm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    ∃ (O : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      O.val * S * O.valᵀ = Matrix.diagonal σ := by
  have hHerm := Matrix.isHermitian_iff_isSymm.mpr hS
  exact ⟨hHerm.eigenvectorUnitary⁻¹, hHerm.eigenvalues, isHermitian_eigenvectorUnitary_conj hHerm⟩

/-- **Orthogonal diagonalization of positive definite matrices**: using
`Matrix.IsHermitian.eigenvectorUnitary`, every $S \succ 0$ satisfies
$O S O^T = \mathrm{diag}(\sigma)$ with $O \in \mathrm{O}(d)$ and $\sigma_i > 0$. -/
theorem exists_orthogonal_diagonal_of_posDef {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ (O : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      (∀ i, 0 < σ i) ∧ O.val * S * O.valᵀ = Matrix.diagonal σ :=
  ⟨hS.isHermitian.eigenvectorUnitary⁻¹, hS.isHermitian.eigenvalues,
    hS.eigenvalues_pos, isHermitian_eigenvectorUnitary_conj hS.isHermitian⟩

/-- Bidirectional orthogonal diagonalization of balanced and normalized balanced configurations
for `S.PosDef`. -/
theorem exists_orthogonal_diagonal_isBalancedConfig_iff {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ (O : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      (∀ i, 0 < σ i) ∧
        (∀ lam, IsBalancedConfigWith S m q lam ↔
          IsBalancedConfigWith (Matrix.diagonal σ) m
            (orthogonalLinearIsometryEquiv O ∘ q) lam) ∧
        (IsBalancedConfig S m q ↔
          IsBalancedConfig (Matrix.diagonal σ) m (orthogonalLinearIsometryEquiv O ∘ q)) ∧
        (IsNormalizedBalancedConfig S m q ↔
          IsNormalizedBalancedConfig (Matrix.diagonal σ) m
            (orthogonalLinearIsometryEquiv O ∘ q)) := by
  obtain ⟨O, σ, hσ, hdiag⟩ := exists_orthogonal_diagonal_of_posDef hS
  refine ⟨O, σ, hσ, fun lam ↦ ?_, ?_, ?_⟩
  · simpa [hdiag] using (isBalancedConfigWith_comp_orthogonal_iff O S m q lam).symm
  · simpa [hdiag] using (isBalancedConfig_comp_orthogonal_iff O S m q).symm
  · simpa [hdiag] using (isNormalizedBalancedConfig_comp_orthogonal_iff O S m q).symm

/-- **Orthogonal diagonalization of balanced configurations**: up to an orthogonal transformation
$O \in \mathrm{O}(d)$, every $S$-balanced configuration for $S \succ 0$ becomes a balanced
configuration for a positive diagonal matrix $\mathrm{diag}(\sigma)$. -/
theorem exists_orthogonal_diagonal_isBalancedConfig {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {m : Fin N → ℝ} {q : Fin N → EuclideanSpace ℝ (Fin d)} (hq : IsBalancedConfig S m q) :
    ∃ (O : Matrix.orthogonalGroup (Fin d) ℝ) (σ : Fin d → ℝ),
      (∀ i, 0 < σ i) ∧
        IsBalancedConfig (Matrix.diagonal σ) m (orthogonalLinearIsometryEquiv O ∘ q) := by
  obtain ⟨O, σ, hσ, _, hbal, _⟩ := exists_orthogonal_diagonal_isBalancedConfig_iff hS m q
  exact ⟨O, σ, hσ, hbal.mp hq⟩

end Consequences

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma newtonianGrad_euclid_sum_univ {N d : ℕ} (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N) :
    newtonianGrad m q a = ∑ b : Fin N, (m b / ‖q a - q b‖ ^ 3) • (q b - q a) := by
  rw [newtonianGrad_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, smul_zero,
    zero_add]

private lemma isBalancedConfigWith_pair_neg_eig {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {μ : ℝ} (hμ : μ ≠ 0)
    (heig : S.toEuclideanLin v = μ • v) :
    IsBalancedConfigWith S (fun _ : Fin 2 ↦ (1 : ℝ)) ![-v, v] ((1 / 4) / μ) := by
  set m : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
  set q : Fin 2 → EuclideanSpace ℝ (Fin d) := ![-v, v]
  have hnorm01 : ‖q 0 - q 1‖ = 2 := by
    rw [show q 0 - q 1 = -((2 : ℝ) • v) by simp [q]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have hnorm10 : ‖q 1 - q 0‖ = 2 := by rw [norm_sub_rev, hnorm01]
  have hbary : barycenter m q = 0 := by rw [barycenter_def, Fin.sum_univ_two]; simp [m, q]
  refine ⟨isCollisionFree_iff.mpr (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ heq ↦ by
      have : ‖q 0 - q 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm01]⟩,
     Fin.forall_fin_two.mpr ⟨fun _ heq ↦ by
      have : ‖q 1 - q 0‖ = 0 := by rw [heq, sub_self, norm_zero]
      linarith [hnorm10], fun h ↦ absurd rfl h⟩⟩), Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_two, hnorm01, hbary, sub_self, smul_zero,
      zero_add, sub_zero]
    simp only [m, q, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, heig, smul_neg,
      smul_smul, div_mul_cancel₀ _ hμ]; module
  · rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_two, hnorm10, hbary, sub_self, smul_zero,
      add_zero, sub_zero]
    simp only [m, q, Matrix.cons_val_zero, Matrix.cons_val_one, heig, smul_smul,
      div_mul_cancel₀ _ hμ]; module

/-- General $1 \le d$ diagonal witness: for $\sigma_0 \ne 0$, the equal-mass pair
$![-e_0, e_0]$ is $\mathrm{diag}(\sigma)$-balanced with multiplier $\lambda = (4 \sigma_0)^{-1}$.
-/
theorem isBalancedConfigWith_pair_neg_single {d : ℕ} (hd : 1 ≤ d) {σ : Fin d → ℝ}
    (hσ : σ ⟨0, hd⟩ ≠ 0) :
    IsBalancedConfigWith (Matrix.diagonal σ) (fun _ : Fin 2 ↦ (1 : ℝ))
      ![-EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ),
        EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)]
      ((1 / 4) / σ ⟨0, hd⟩) := by
  set i₀ : Fin d := ⟨0, hd⟩
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hv : ‖e₀‖ = 1 := by simp [e₀]
  have heig : (Matrix.diagonal σ).toEuclideanLin e₀ = σ i₀ • e₀ := by
    ext j
    change ((Matrix.diagonal σ) *ᵥ e₀.ofLp) j = (σ i₀ • e₀) j
    rw [Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    change σ j * Pi.single (M := fun _ ↦ ℝ) i₀ 1 j = σ i₀ * Pi.single (M := fun _ ↦ ℝ) i₀ 1 j
    by_cases hj : j = i₀
    · subst hj; rfl
    · simp [hj]
  exact isBalancedConfigWith_pair_neg_eig hv hσ heig

/-- Unmultipliered diagonal two-body balanced witness `![-e_0, e_0]`. -/
theorem isBalancedConfig_pair_neg_single {d : ℕ} (hd : 1 ≤ d) {σ : Fin d → ℝ}
    (hσ : σ ⟨0, hd⟩ ≠ 0) :
    IsBalancedConfig (Matrix.diagonal σ) (fun _ : Fin 2 ↦ (1 : ℝ))
      ![-EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ),
        EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)] :=
  (isBalancedConfigWith_pair_neg_single hd hσ).isBalancedConfig (div_ne_zero (by norm_num) hσ)

/-- General $1 \le d$ non-vacuity witness: every positive definite matrix $S \succ 0$ in
dimension $d \ge 1$ admits a positive-mass $S$-balanced configuration. -/
theorem exists_isBalancedConfig_of_posDef {d : ℕ} (hd : 1 ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → EuclideanSpace ℝ (Fin d)),
      (∀ k, 0 < m k) ∧ IsBalancedConfig S m q := by
  set i₀ : Fin d := ⟨0, hd⟩
  set v : EuclideanSpace ℝ (Fin d) := hS.isHermitian.eigenvectorBasis i₀
  set μ : ℝ := hS.isHermitian.eigenvalues i₀
  have hv : ‖v‖ = 1 := hS.isHermitian.eigenvectorBasis.norm_eq_one i₀
  have hμ : 0 < μ := hS.eigenvalues_pos i₀
  have heig : S.toEuclideanLin v = μ • v := by
    ext j; change (S *ᵥ ⇑v) j = (μ • v) j
    simpa [v, μ] using congr_fun (hS.isHermitian.mulVec_eigenvectorBasis i₀) j
  exact ⟨fun _ ↦ 1, ![-v, v], fun _ ↦ zero_lt_one,
    (isBalancedConfigWith_pair_neg_eig hv hμ.ne' heig).isBalancedConfig
      (div_pos (by norm_num) hμ).ne'⟩

/-- Every positive definite matrix $S \succ 0$ in dimension $d \ge 1$ admits a positive-mass
normalized $S$-balanced configuration. -/
theorem exists_isNormalizedBalancedConfig_of_posDef {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → EuclideanSpace ℝ (Fin d)),
      (∀ k, 0 < m k) ∧ IsNormalizedBalancedConfig S m q := by
  obtain ⟨m, q, hm, hq⟩ := exists_isBalancedConfig_of_posDef hd hS
  exact ⟨m, (Real.sqrt (matInertia S m q))⁻¹ • (fun k ↦ q k - barycenter m q), hm,
    (isNormalizedBalancedConfig_recenter_normalize_iff hS hm (le_refl 2)).mpr hq⟩

private lemma norm_toLp_two (a b : ℝ) : ‖!₂[a, b]‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_toLp_two {a₁ b₁ a₂ b₂ r : ℝ} (hr : 0 ≤ r)
    (h : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = r ^ 2) :
    ‖!₂[a₁, b₁] - !₂[a₂, b₂]‖ = r := by
  have hsub : !₂[a₁, b₁] - !₂[a₂, b₂] = !₂[a₁ - a₂, b₁ - b₂] := by ext i; fin_cases i <;> rfl
  rw [hsub, norm_toLp_two, h, Real.sqrt_sq hr]

/-- The anisotropic diagonal matrix $\mathrm{diag}(1, 3/10)$ is positive definite. -/
theorem posDef_diagonal_one_three_tenths : (Matrix.diagonal ![1, (3 : ℝ) / 10]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.diagonal_transpose]
  · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h0 : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
    have h1 : 0 ≤ x 1 * ((3 / 10 : ℝ) * x 1) := by
      rw [mul_left_comm]; exact mul_nonneg (by norm_num) (mul_self_nonneg (x 1))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    fin_cases i <;> dsimp only at hi
    · have : 0 < x 0 * x 0 := mul_self_pos.mpr hi; linarith
    · have : 0 < x 1 * ((3 / 10 : ℝ) * x 1) := by
        rw [mul_left_comm]; exact mul_pos (by norm_num) (mul_self_pos.mpr hi)
      linarith

private lemma rhombus_barycenter_zero :
    barycenter ![(1287 : ℝ), 1287, 19040, 19040]
      (![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [barycenter_def, Fin.sum_univ_four]
  have hz : ((1287 : ℝ) • !₂[3, 0] + (1287 : ℝ) • !₂[-3, 0] + (19040 : ℝ) • !₂[0, 4] +
      (19040 : ℝ) • !₂[0, -4] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> simp
  change (totalMass ![1287, 1287, 19040, 19040])⁻¹ • ((1287 : ℝ) • !₂[3, 0] +
    (1287 : ℝ) • !₂[-3, 0] + (19040 : ℝ) • !₂[0, 4] + (19040 : ℝ) • !₂[0, -4]) = 0
  rw [hz, smul_zero]

/-- Concrete $d = 2$ diagonal anisotropic ($\sigma_x = 1, \sigma_y = 3/10$) positive witness:
the four-body rhombus $![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]]$ with positive masses
$![1287, 1287, 19040, 19040]$ is $\mathrm{diag}(1, 3/10)$-balanced with multiplier
$\lambda = 94967 / 300$. -/
theorem isBalancedConfigWith_rhombus_anisotropic :
    IsBalancedConfigWith (Matrix.diagonal ![1, (3 : ℝ) / 10])
      ![(1287 : ℝ), 1287, 19040, 19040]
      (![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2))
      ((94967 : ℝ) / 300) := by
  set S := Matrix.diagonal ![1, (3 : ℝ) / 10]
  set m : Fin 4 → ℝ := ![1287, 1287, 19040, 19040]
  set q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]]
  set lam : ℝ := 94967 / 300
  have hn01 : ‖q 0 - q 1‖ = 6 := norm_sub_toLp_two (by norm_num) (by norm_num)
  have hn23 : ‖q 2 - q 3‖ = 8 := norm_sub_toLp_two (by norm_num) (by norm_num)
  have hn02 : ‖q 0 - q 2‖ = 5 := norm_sub_toLp_two (by norm_num) (by norm_num)
  have hn03 : ‖q 0 - q 3‖ = 5 := norm_sub_toLp_two (by norm_num) (by norm_num)
  have hn12 : ‖q 1 - q 2‖ = 5 := norm_sub_toLp_two (by norm_num) (by norm_num)
  have hn13 : ‖q 1 - q 3‖ = 5 := norm_sub_toLp_two (by norm_num) (by norm_num)
  have hcf : IsCollisionFree q := by
    rw [isCollisionFree_iff]; intro a b hab h
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    all_goals
      have h0 := congr_arg (· (0 : Fin 2)) h
      have h1 := congr_arg (· (1 : Fin 2)) h
      first | (norm_num [q] at h0; done) | norm_num [q] at h1
  refine ⟨hcf, fun k ↦ ?_⟩
  fin_cases k
  · change newtonianGrad m q 0 + lam • S.toEuclideanLin (q 0 - barycenter m q) = 0
    rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_four, rhombus_barycenter_zero, sub_zero,
      sub_self, smul_zero, zero_add, hn01, hn02, hn03]
    ext i; fin_cases i <;> simp [S, m, q, lam, Matrix.mulVec_diagonal]; norm_num
  · change newtonianGrad m q 1 + lam • S.toEuclideanLin (q 1 - barycenter m q) = 0
    rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_four, rhombus_barycenter_zero, sub_zero,
      sub_self, smul_zero, norm_sub_rev (q 1) (q 0), hn01, hn12, hn13]
    ext i; fin_cases i <;> simp [S, m, q, lam, Matrix.mulVec_diagonal]; norm_num
  · change newtonianGrad m q 2 + lam • S.toEuclideanLin (q 2 - barycenter m q) = 0
    rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_four, rhombus_barycenter_zero, sub_zero,
      sub_self, smul_zero, norm_sub_rev (q 2) (q 0), hn02, norm_sub_rev (q 2) (q 1), hn12, hn23]
    ext i; fin_cases i <;> simp [S, m, q, lam, Matrix.mulVec_diagonal]; norm_num
  · change newtonianGrad m q 3 + lam • S.toEuclideanLin (q 3 - barycenter m q) = 0
    rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_four, rhombus_barycenter_zero, sub_zero,
      sub_self, smul_zero, add_zero, norm_sub_rev (q 3) (q 0), hn03,
      norm_sub_rev (q 3) (q 1), hn13, norm_sub_rev (q 3) (q 2), hn23]
    ext i; fin_cases i <;> simp [S, m, q, lam, Matrix.mulVec_diagonal]; norm_num

/-- Unmultipliered `diag(1, 3/10)`-balancedness of the four-body anisotropic rhombus witness. -/
theorem isBalancedConfig_rhombus_anisotropic :
    IsBalancedConfig (Matrix.diagonal ![1, (3 : ℝ) / 10])
      ![(1287 : ℝ), 1287, 19040, 19040]
      (![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
  isBalancedConfigWith_rhombus_anisotropic.isBalancedConfig (by norm_num)

/-- The anisotropic balanced rhombus is **not** a classical central configuration: bodies $0$ and
$2$ force distinct isotropic multipliers ($94967 / 300$ vs $94967 / 1000$). -/
theorem not_isCentralConfig_rhombus_anisotropic :
    ¬ IsCentralConfig ![(1287 : ℝ), 1287, 19040, 19040]
      (![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) := by
  rw [isCentralConfig_iff]; rintro ⟨mu, hmu⟩
  have hbal := (isBalancedConfigWith_one_iff _ _ _).mpr hmu
  have hdiff0 := congr_arg (· (0 : Fin 2))
    (congr_arg₂ (· - ·) (hbal.eq_zero 0) (isBalancedConfigWith_rhombus_anisotropic.eq_zero 0))
  have hdiff2 := congr_arg (· (1 : Fin 2))
    (congr_arg₂ (· - ·) (hbal.eq_zero 2) (isBalancedConfigWith_rhombus_anisotropic.eq_zero 2))
  simp only [sub_zero, add_sub_add_left_eq_sub, rhombus_barycenter_zero, Matrix.toLpLin_one,
    LinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply,
    Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)] at hdiff0 hdiff2
  norm_num at hdiff0 hdiff2; linarith

/-- Existence of a positive-mass planar `S`-balanced configuration that is not a central
configuration. -/
theorem exists_isBalancedConfig_anisotropic_two_dim :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      S.PosDef ∧ (∀ k, 0 < m k) ∧ IsBalancedConfig S m q ∧ ¬ IsCentralConfig m q :=
  ⟨Matrix.diagonal ![1, (3 : ℝ) / 10], ![(1287 : ℝ), 1287, 19040, 19040],
    ![!₂[3, 0], !₂[-3, 0], !₂[0, 4], !₂[0, -4]], posDef_diagonal_one_three_tenths,
    fun k ↦ by fin_cases k <;> norm_num, isBalancedConfig_rhombus_anisotropic,
    not_isCentralConfig_rhombus_anisotropic⟩

/-- Conversely, the rotated two-body pair $![-!₂[1, 1], !₂[1, 1]]$ is a classical central
configuration that is **not** balanced for $\mathrm{diag}(1, 3/10)$. -/
theorem isCentralConfig_and_not_isBalancedConfig_pair_diag :
    IsCentralConfig (fun _ : Fin 2 ↦ (1 : ℝ)) ![-!₂[(1 : ℝ), 1], !₂[1, 1]] ∧
      ¬ IsBalancedConfig (Matrix.diagonal ![1, (3 : ℝ) / 10])
        (fun _ : Fin 2 ↦ (1 : ℝ)) ![-!₂[(1 : ℝ), 1], !₂[1, 1]] := by
  set m : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
  set v : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  set q : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![-v, v]
  have hvnorm : ‖v‖ = √2 := by rw [norm_toLp_two]; norm_num
  have hvunit : ‖(√2)⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hvnorm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
  have hcc : IsCentralConfig m q := by
    have hsm : q = √2 • ![-((√2)⁻¹ • v), (√2)⁻¹ • v] := by
      ext k i; fin_cases k <;> simp [q, v, smul_neg, ← smul_assoc]
    rw [hsm]
    exact (isCentralConfig_smul_iff (Real.sqrt_ne_zero'.mpr two_pos)).mpr
      (isCentralConfigWith_pair_neg_self hvunit).isCentralConfig
  refine ⟨hcc, ?_⟩
  rintro ⟨lam, hlam_ne, hlam⟩
  have hbary : barycenter m q = 0 := by rw [barycenter_def, Fin.sum_univ_two]; simp [m, q]
  have hnorm10 : ‖q 1 - q 0‖ = 2 * √2 := by
    rw [show q 1 - q 0 = (2 : ℝ) • v by simp [q]; module, norm_smul,
      Real.norm_of_nonneg zero_le_two, hvnorm]
  have heq1 := hlam.eq_zero 1
  rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_two, hnorm10, hbary, sub_self, smul_zero,
    add_zero, sub_zero] at heq1
  have h0 := congr_arg (· (0 : Fin 2)) heq1
  have h1 := congr_arg (· (1 : Fin 2)) heq1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.sub_apply, smul_eq_mul,
    toEuclideanLin_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), m, q, v] at h0 h1
  norm_num at h0 h1
  rw [mul_comm lam (3 / 10 : ℝ)] at h1
  exact hlam_ne (by linarith)

/-- Non-balanced three-body witness in arbitrary dimension $d$: for every matrix
$S \in \mathbb{R}^{d \times d}$ and unit vector $v$, the collision-free equal-mass triple
$![0, v, 4v]$ is not $S$-balanced. -/
theorem not_isBalancedConfig_triple_zero_one_four {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ¬ IsBalancedConfig S (fun _ : Fin 3 ↦ (1 : ℝ)) ![0, v, (4 : ℝ) • v] := by
  rintro ⟨lam, _, hlam⟩
  set m : Fin 3 → ℝ := fun _ ↦ (1 : ℝ)
  set q : Fin 3 → EuclideanSpace ℝ (Fin d) := ![0, v, (4 : ℝ) • v]
  have hm0 : m 0 = 1 := rfl; have hm1 : m 1 = 1 := rfl
  have hq0 : q 0 = 0 := rfl; have hq1 : q 1 = v := rfl; have hq2 : q 2 = (4 : ℝ) • v := rfl
  have hv0 : v ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hv)
  have hbary : barycenter m q = (5 / 3 : ℝ) • v := by
    rw [barycenter_def, totalMass_def, Fin.sum_univ_three, Fin.sum_univ_three, hq0, hq1, hq2]
    module
  have hnorm01 : ‖q 0 - q 1‖ = 1 := by rw [hq0, hq1, zero_sub, norm_neg, hv]
  have hnorm02 : ‖q 0 - q 2‖ = 4 := by
    rw [hq0, hq2, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hv, mul_one]
  have hnorm10 : ‖q 1 - q 0‖ = 1 := by rw [norm_sub_rev, hnorm01]
  have hnorm12 : ‖q 1 - q 2‖ = 3 := by
    rw [show q 1 - q 2 = -((3 : ℝ) • v) by rw [hq1, hq2]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num), hv, mul_one]
  have heq0 := hlam.eq_zero 0
  rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_three, hnorm01, hnorm02, hbary, sub_self,
    smul_zero, zero_add, hq0, hq1, hq2, hm1, zero_sub, map_neg, map_smul, smul_neg] at heq0
  have heq1 := hlam.eq_zero 1
  rw [newtonianGrad_euclid_sum_univ, Fin.sum_univ_three, hnorm10, hnorm12, hbary, sub_self,
    smul_zero, add_zero, hq0, hq1, hq2, hm0,
    show v - (5 / 3 : ℝ) • v = (-2 / 3 : ℝ) • v by module, map_smul] at heq1
  have hsv0 : lam • S.toEuclideanLin v = (51 / 80 : ℝ) • v := by
    have h53 : (5 / 3 : ℝ) • (lam • S.toEuclideanLin v) = (17 / 16 : ℝ) • v := by
      have hs : (17 / 16 : ℝ) • v - (5 / 3 : ℝ) • (lam • S.toEuclideanLin v) = 0 := by
        rw [← heq0]; module
      exact (sub_eq_zero.mp hs).symm
    calc lam • S.toEuclideanLin v = (3 / 5 : ℝ) • ((5 / 3 : ℝ) • (lam • S.toEuclideanLin v)) := by
          module
      _ = (3 / 5 : ℝ) • ((17 / 16 : ℝ) • v) := by rw [h53]
      _ = (51 / 80 : ℝ) • v := by module
  have hsv1 : lam • S.toEuclideanLin v = (-4 / 3 : ℝ) • v := by
    have h23 : (2 / 3 : ℝ) • (lam • S.toEuclideanLin v) = (-8 / 9 : ℝ) • v := by
      have hs : (-8 / 9 : ℝ) • v - (2 / 3 : ℝ) • (lam • S.toEuclideanLin v) = 0 := by
        rw [← heq1]; module
      exact (sub_eq_zero.mp hs).symm
    calc lam • S.toEuclideanLin v = (3 / 2 : ℝ) • ((2 / 3 : ℝ) • (lam • S.toEuclideanLin v)) := by
          module
      _ = (3 / 2 : ℝ) • ((-8 / 9 : ℝ) • v) := by rw [h23]
      _ = (-4 / 3 : ℝ) • v := by module
  have hcontra : ((51 / 80 - (-4 / 3) : ℝ) • v) = 0 := by
    calc ((51 / 80 - (-4 / 3) : ℝ) • v) = (51 / 80 : ℝ) • v - (-4 / 3 : ℝ) • v := by module
      _ = lam • S.toEuclideanLin v - lam • S.toEuclideanLin v := by rw [← hsv0, ← hsv1]
      _ = 0 := sub_self _
  have hcoef : (51 / 80 - (-4 / 3) : ℝ) = 0 := (smul_eq_zero.mp hcontra).resolve_right hv0
  norm_num at hcoef

/-- Concrete $d = 2$ non-balanced three-body witness for $\mathrm{diag}(1, 3/10)$: the
collision-free triple $![!₂[0, 0], !₂[1, 0], !₂[4, 0]]$ with unit masses is not
$\mathrm{diag}(1, 3/10)$-balanced. -/
theorem not_isBalancedConfig_triple_anisotropic_two_dim :
    IsCollisionFree (![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[4, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ∧
      ¬ IsBalancedConfig (Matrix.diagonal ![1, (3 : ℝ) / 10])
        (fun _ : Fin 3 ↦ (1 : ℝ)) ![!₂[0, 0], !₂[1, 0], !₂[4, 0]] := by
  set v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hv : ‖v‖ = 1 := by rw [norm_toLp_two]; norm_num
  have hq : (![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[4, 0]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) =
      ![0, v, (4 : ℝ) • v] := by ext k i; fin_cases k <;> fin_cases i <;> simp [v]
  rw [hq]
  exact ⟨isCollisionFree_triple_zero_one_four hv, not_isBalancedConfig_triple_zero_one_four _ hv⟩

/-- Existence of a positive-mass collision-free non-balanced triple for every matrix `S` in
dimension `d ≥ 1`. -/
theorem exists_not_isBalancedConfig_fin_three {d : ℕ} (hd : 1 ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (m : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin d)),
      (∀ k, 0 < m k) ∧ IsCollisionFree q ∧ ¬ IsBalancedConfig S m q := by
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  exact ⟨fun _ ↦ 1, ![0, v, (4 : ℝ) • v], fun _ ↦ zero_lt_one,
    isCollisionFree_triple_zero_one_four hv, not_isBalancedConfig_triple_zero_one_four S hv⟩

end Witnesses

end Dynamics
