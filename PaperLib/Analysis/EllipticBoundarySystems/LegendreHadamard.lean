/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex

/-!
# Algebraic Ellipticity Hierarchy and the Isotropic Lamé System

This module formalizes the algebraic ellipticity hierarchy for constant-coefficient second-order
partial differential systems acting on vector-valued fields, together with the isotropic
Navier–Lamé elasticity tensors and their sharp ellipticity separation thresholds.

Spatial covectors `ξ : EuclideanSpace ℝ I` and field polarizations `η : EuclideanSpace ℝ J` carry
their Euclidean $L^2$ inner products and norms, while gradient matrices `Matrix I J ℝ` carry
`Matrix.frobInner` and the Frobenius norm `‖P‖`. Each constitutive linear map
`𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ` induces an acoustic principal symbol
`Matrix.acousticSymbol 𝒜 ξ : Matrix J J ℝ`.

## Main declarations

- `Matrix.euclideanOuterProd`, `Matrix.frobInner_euclideanOuterProd`,
  `Matrix.norm_euclideanOuterProd_sq`: outer product `ξ ⊗ η : Matrix I J ℝ` and norm identity.
- `Matrix.acousticSymbol`, `Matrix.inner_toEuclideanLin_acousticSymbol`: acoustic symbol matrix
  $L_{\mathcal{A}}(\xi)$ and its biquadratic pairing identity.
- `Matrix.IsStronglyEllipticWith`, `Matrix.IsStronglyElliptic`, `Matrix.IsLegendreHadamardWith`,
  `Matrix.IsLegendreHadamard`, `Matrix.IsPetrovskiiElliptic`: algebraic ellipticity hierarchy.
- `Matrix.IsStronglyEllipticWith.isLegendreHadamardWith`,
  `Matrix.IsLegendreHadamardWith.norm_le_toEuclideanLin`,
  `Matrix.IsLegendreHadamardWith.isPetrovskiiElliptic`,
  `Matrix.IsLegendreHadamardWith.norm_toEuclideanLin_inv_le`: hierarchy, cone closure, and inverse
  acoustic-symbol bounds.
- `Matrix.quadEnergyDensity`, `Matrix.isRankOneConvex_quadEnergyDensity_iff`: rank-one convexity
  characterization of quadratic stored-energy densities.
- `Matrix.lameStrainTensor`, `Matrix.lameGradDivTensor`, `Matrix.navierLameSymbol`,
  `Matrix.navierLameSymbolInv`: isotropic Lamé tensors, Navier–Lamé symbol, and Sherman–Morrison
  inverse.
- `Matrix.isLegendreHadamard_lameGradDivTensor_iff`,
  `Matrix.isLegendreHadamard_lameStrainTensor_iff`,
  `Matrix.isPetrovskiiElliptic_lameGradDivTensor_iff`,
  `Matrix.isPetrovskiiElliptic_lameStrainTensor_iff`,
  `Matrix.not_isStronglyElliptic_lameStrainTensor`,
  `Matrix.isStronglyElliptic_lameGradDivTensor_iff`: sharp thresholds and planar separations.

## References

* Ryeongkyung Yoon, Harish S. Bhat, Braxton Osting, *A non-autonomous equation discovery method
  for time signal classification*, arXiv:2011.11096 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Euclidean outer products and Frobenius inner product identities -/

section OuterProd

/-- The rank-one outer product $\xi \otimes \eta \in M_{I \times J}(\mathbb{R})$ of a spatial
covector `ξ : EuclideanSpace ℝ I` and polarization `η : EuclideanSpace ℝ J`. -/
@[expose]
def euclideanOuterProd {I J : Type*} (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J) :
    Matrix I J ℝ := Matrix.vecMulVec ξ.ofLp η.ofLp

/-- Definitional expansion of `Matrix.euclideanOuterProd`. -/
lemma euclideanOuterProd_def {I J : Type*} (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J) :
    euclideanOuterProd ξ η = Matrix.vecMulVec ξ.ofLp η.ofLp := rfl

/-- Entrywise evaluation of `Matrix.euclideanOuterProd`. -/
@[simp, grind =] lemma euclideanOuterProd_apply {I J : Type*} (ξ : EuclideanSpace ℝ I)
    (η : EuclideanSpace ℝ J) (i : I) (α : J) : euclideanOuterProd ξ η i α = ξ i * η α := rfl

/-- The Euclidean outer product with zero on the left vanishes. -/
@[simp, grind =] lemma euclideanOuterProd_zero_left {I J : Type*} (η : EuclideanSpace ℝ J) :
    euclideanOuterProd (0 : EuclideanSpace ℝ I) η = 0 := by ext; simp

/-- The Euclidean outer product with zero on the right vanishes. -/
@[simp, grind =] lemma euclideanOuterProd_zero_right {I J : Type*} (ξ : EuclideanSpace ℝ I) :
    euclideanOuterProd ξ (0 : EuclideanSpace ℝ J) = 0 := by ext; simp

/-- Left additivity of `Matrix.euclideanOuterProd`. -/
@[simp, grind =] lemma euclideanOuterProd_add_left {I J : Type*} (ξ₁ ξ₂ : EuclideanSpace ℝ I)
    (η : EuclideanSpace ℝ J) :
    euclideanOuterProd (ξ₁ + ξ₂) η = euclideanOuterProd ξ₁ η + euclideanOuterProd ξ₂ η := by
  ext; simp [add_mul]

/-- Right additivity of `Matrix.euclideanOuterProd`. -/
@[simp, grind =] lemma euclideanOuterProd_add_right {I J : Type*} (ξ : EuclideanSpace ℝ I)
    (η₁ η₂ : EuclideanSpace ℝ J) :
    euclideanOuterProd ξ (η₁ + η₂) = euclideanOuterProd ξ η₁ + euclideanOuterProd ξ η₂ := by
  ext; simp [mul_add]

/-- Left homogeneity of `Matrix.euclideanOuterProd` under real scalar multiplication. -/
@[simp, grind =] lemma euclideanOuterProd_smul_left {I J : Type*} (c : ℝ) (ξ : EuclideanSpace ℝ I)
    (η : EuclideanSpace ℝ J) :
    euclideanOuterProd (c • ξ) η = c • euclideanOuterProd ξ η := by ext; simp [mul_assoc]

/-- Right homogeneity of `Matrix.euclideanOuterProd` under real scalar multiplication. -/
@[simp, grind =] lemma euclideanOuterProd_smul_right {I J : Type*} (c : ℝ) (ξ : EuclideanSpace ℝ I)
    (η : EuclideanSpace ℝ J) :
    euclideanOuterProd ξ (c • η) = c • euclideanOuterProd ξ η := by ext; simp [mul_left_comm]

/-- Transposing `ξ ⊗ η` swaps the factors to `η ⊗ ξ`. -/
@[simp, grind =] lemma transpose_euclideanOuterProd {I J : Type*} (ξ : EuclideanSpace ℝ I)
    (η : EuclideanSpace ℝ J) : (euclideanOuterProd ξ η)ᵀ = euclideanOuterProd η ξ := by
  ext; simp [mul_comm]

/-- The matrix trace of `ξ ⊗ η` equals the Euclidean inner product `⟪ξ, η⟫_ℝ`. -/
@[simp, grind =] lemma trace_euclideanOuterProd {I : Type*} [Fintype I]
    (ξ η : EuclideanSpace ℝ I) : (euclideanOuterProd ξ η).trace = ⟪ξ, η⟫_ℝ := by
  rw [Matrix.trace, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Matrix product `(ξ₁ ⊗ η₁) * (ξ₂ ⊗ η₂) = ⟪η₁, ξ₂⟫_ℝ • (ξ₁ ⊗ η₂)`. -/
lemma euclideanOuterProd_mul_euclideanOuterProd {I J K : Type*} [Fintype J]
    (ξ₁ : EuclideanSpace ℝ I) (η₁ ξ₂ : EuclideanSpace ℝ J) (η₂ : EuclideanSpace ℝ K) :
    euclideanOuterProd ξ₁ η₁ * euclideanOuterProd ξ₂ η₂ =
      ⟪η₁, ξ₂⟫_ℝ • euclideanOuterProd ξ₁ η₂ := by
  ext i k; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    euclideanOuterProd_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [euclideanOuterProd_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Square of a self outer product: `(ξ ⊗ ξ) * (ξ ⊗ ξ) = ‖ξ‖ ^ 2 • (ξ ⊗ ξ)`. -/
lemma euclideanOuterProd_self_mul_self {I : Type*} [Fintype I] (ξ : EuclideanSpace ℝ I) :
    euclideanOuterProd ξ ξ * euclideanOuterProd ξ ξ = (‖ξ‖ ^ 2) • euclideanOuterProd ξ ξ := by
  rw [euclideanOuterProd_mul_euclideanOuterProd, real_inner_self_eq_norm_sq]

/-- Frobenius inner product of two Euclidean outer products factors as the product of the spatial
and polarization Euclidean inner products. -/
theorem frobInner_euclideanOuterProd {I J : Type*} [Fintype I] [Fintype J]
    (ξ₁ ξ₂ : EuclideanSpace ℝ I) (η₁ η₂ : EuclideanSpace ℝ J) :
    frobInner (euclideanOuterProd ξ₁ η₁) (euclideanOuterProd ξ₂ η₂) =
      ⟪ξ₁, ξ₂⟫_ℝ * ⟪η₁, η₂⟫_ℝ := by
  rw [frobInner_eq_sum, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [euclideanOuterProd_apply, RCLike.inner_apply, conj_trivial]; ring

/-- The Frobenius inner product of `ξ ⊗ η` with the identity matrix equals `⟪ξ, η⟫_ℝ`. -/
@[simp, grind =] lemma frobInner_euclideanOuterProd_one {I : Type*} [Fintype I] [DecidableEq I]
    (ξ η : EuclideanSpace ℝ I) : frobInner (euclideanOuterProd ξ η) 1 = ⟪ξ, η⟫_ℝ := by
  rw [frobInner_eq_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.one_apply, mul_comm]

/-- The squared Frobenius norm of `ξ ⊗ η` equals `‖ξ‖ ^ 2 * ‖η‖ ^ 2`. -/
theorem norm_euclideanOuterProd_sq {I J : Type*} [Fintype I] [Fintype J]
    (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J) :
    ‖euclideanOuterProd ξ η‖ ^ 2 = ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
  rw [← frobInner_self_eq_norm_sq, frobInner_euclideanOuterProd,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The Frobenius norm of `ξ ⊗ η` equals `‖ξ‖ * ‖η‖`. -/
@[simp, grind =] theorem norm_euclideanOuterProd {I J : Type*} [Fintype I] [Fintype J]
    (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J) :
    ‖euclideanOuterProd ξ η‖ = ‖ξ‖ * ‖η‖ := by
  have hsq : ‖euclideanOuterProd ξ η‖ ^ 2 = (‖ξ‖ * ‖η‖) ^ 2 := by
    rw [norm_euclideanOuterProd_sq, mul_pow]
  nlinarith [norm_nonneg (euclideanOuterProd ξ η), mul_nonneg (norm_nonneg ξ) (norm_nonneg η)]

private lemma euclideanOuterProd_basisFun_decomp {I J : Type*} [Fintype J]
    (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J) :
    euclideanOuterProd ξ η =
      ∑ β : J, η β • euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ β) := by
  have hη : η = ∑ β : J, η β • EuclideanSpace.basisFun J ℝ β := by
    simpa only [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun J ℝ).sum_repr η).symm
  conv_lhs => rw [hη]
  ext; simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

end OuterProd

/-! ### Acoustic principal symbols and the algebraic ellipticity hierarchy -/

section AcousticSymbol

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma frobInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Matrix I J ℝ) (B : Matrix I J ℝ) :
    frobInner (∑ k ∈ s, f k) B = ∑ k ∈ s, frobInner (f k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma frobInner_sum_right {ι : Type*} (A : Matrix I J ℝ)
    (s : Finset ι) (g : ι → Matrix I J ℝ) :
    frobInner A (∑ k ∈ s, g k) = ∑ k ∈ s, frobInner A (g k) := by
  rw [frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun k _ ↦ frobInner_comm (g k) A

/-- The acoustic principal-symbol matrix $L_{\mathcal{A}}(\xi) \in M_{J \times J}(\mathbb{R})$ of
`𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ` at spatial covector `ξ : EuclideanSpace ℝ I`. -/
@[expose]
noncomputable def acousticSymbol (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (ξ : EuclideanSpace ℝ I) : Matrix J J ℝ :=
  Matrix.of fun α β ↦
    frobInner (euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ α))
      (𝒜 (euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ β)))

/-- Definitional expansion of `Matrix.acousticSymbol`. -/
lemma acousticSymbol_def (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) (ξ : EuclideanSpace ℝ I) :
    acousticSymbol 𝒜 ξ = Matrix.of fun α β ↦
      frobInner (euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ α))
        (𝒜 (euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ β))) := rfl

/-- Entrywise evaluation of `Matrix.acousticSymbol`. -/
@[simp, grind =] lemma acousticSymbol_apply (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (ξ : EuclideanSpace ℝ I) (α β : J) :
    acousticSymbol 𝒜 ξ α β =
      frobInner (euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ α))
        (𝒜 (euclideanOuterProd ξ (EuclideanSpace.basisFun J ℝ β))) := rfl

/-- Entrywise evaluation of `Matrix.acousticSymbol` using `EuclideanSpace.single` basis vectors. -/
lemma acousticSymbol_apply_single [DecidableEq J] (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (ξ : EuclideanSpace ℝ I) (α β : J) :
    acousticSymbol 𝒜 ξ α β =
      frobInner (euclideanOuterProd ξ (EuclideanSpace.single α 1))
        (𝒜 (euclideanOuterProd ξ (EuclideanSpace.single β 1))) := by
  rw [acousticSymbol_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]

/-- Spatial-index sum formula for the `(α, β)`-entry of `Matrix.acousticSymbol 𝒜 ξ`. -/
lemma acousticSymbol_apply_eq_sum [DecidableEq J] (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (ξ : EuclideanSpace ℝ I) (α β : J) :
    acousticSymbol 𝒜 ξ α β =
      ∑ i : I, ξ i * 𝒜 (euclideanOuterProd ξ (EuclideanSpace.single β 1)) i α := by
  rw [acousticSymbol_apply_single, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp
  · intro γ _ hγα; simp [hγα]
  · intro hα; exact absurd (Finset.mem_univ α) hα

/-- Fundamental biquadratic pairing identity for `Matrix.acousticSymbol`:
`⟪ζ, toEuclideanLin (acousticSymbol 𝒜 ξ) η⟫_ℝ = frobInner (ξ ⊗ ζ) (𝒜 (ξ ⊗ η))`. -/
theorem inner_toEuclideanLin_acousticSymbol [DecidableEq J]
    (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) (ξ : EuclideanSpace ℝ I)
    (ζ η : EuclideanSpace ℝ J) :
    ⟪ζ, toEuclideanLin (acousticSymbol 𝒜 ξ) η⟫_ℝ =
      frobInner (euclideanOuterProd ξ ζ) (𝒜 (euclideanOuterProd ξ η)) := by
  have hL : ⟪ζ, toEuclideanLin (acousticSymbol 𝒜 ξ) η⟫_ℝ =
      ∑ α : J, ∑ β : J, ζ α * (η β * acousticSymbol 𝒜 ξ α β) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, ofLp_toLpLin, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  conv_rhs =>
    rw [euclideanOuterProd_basisFun_decomp ξ ζ, euclideanOuterProd_basisFun_decomp ξ η, map_sum]
  rw [hL, frobInner_sum_left]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [frobInner_smul_left, frobInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, frobInner_smul_right, ← acousticSymbol_apply]

/-- Quadratic homogeneity `acousticSymbol 𝒜 (s • ξ) = s ^ 2 • acousticSymbol 𝒜 ξ`. -/
@[simp, grind =] theorem acousticSymbol_smul_covector (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (s : ℝ) (ξ : EuclideanSpace ℝ I) :
    acousticSymbol 𝒜 (s • ξ) = s ^ 2 • acousticSymbol 𝒜 ξ := by
  ext α β
  simp only [acousticSymbol_apply, euclideanOuterProd_smul_left, map_smul, frobInner_smul_left,
    frobInner_smul_right, Matrix.smul_apply, smul_eq_mul]; ring

/-- Vanishing of `Matrix.acousticSymbol` at the zero covector. -/
@[simp, grind =] theorem acousticSymbol_zero (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) :
    acousticSymbol 𝒜 0 = 0 := by simpa using acousticSymbol_smul_covector 𝒜 0 0

/-- Additivity of `Matrix.acousticSymbol` in the constitutive linear map. -/
@[simp, grind =] theorem acousticSymbol_add (𝒜 ℬ : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (ξ : EuclideanSpace ℝ I) :
    acousticSymbol (𝒜 + ℬ) ξ = acousticSymbol 𝒜 ξ + acousticSymbol ℬ ξ := by ext; simp

/-- Scalar-multiplication linearity of `Matrix.acousticSymbol` in the constitutive linear map. -/
@[simp, grind =] theorem acousticSymbol_smul (c : ℝ) (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (ξ : EuclideanSpace ℝ I) : acousticSymbol (c • 𝒜) ξ = c • acousticSymbol 𝒜 ξ := by ext; simp

/-- Frobenius symmetry of `𝒜` implies matrix symmetry of `acousticSymbol 𝒜 ξ`. -/
theorem isSymm_acousticSymbol {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ}
    (h𝒜 : ∀ P Q : Matrix I J ℝ, frobInner P (𝒜 Q) = frobInner (𝒜 P) Q)
    (ξ : EuclideanSpace ℝ I) : (acousticSymbol 𝒜 ξ).IsSymm := by
  ext α β
  rw [Matrix.transpose_apply, acousticSymbol_apply, acousticSymbol_apply, h𝒜, frobInner_comm]

/-- Quantitative $\kappa$-strong ellipticity: `0 < κ` and `κ * ‖P‖ ^ 2 ≤ frobInner P (𝒜 P)` for
all `P : Matrix I J ℝ`. -/
@[expose]
def IsStronglyEllipticWith (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ P : Matrix I J ℝ, κ * ‖P‖ ^ 2 ≤ frobInner P (𝒜 P)

/-- Definitional expansion of `Matrix.IsStronglyEllipticWith`. -/
lemma isStronglyEllipticWith_def (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) (κ : ℝ) :
    IsStronglyEllipticWith 𝒜 κ = (0 < κ ∧ ∀ P, κ * ‖P‖ ^ 2 ≤ frobInner P (𝒜 P)) := rfl

/-- Equivalence characterization of `Matrix.IsStronglyEllipticWith`. -/
lemma isStronglyEllipticWith_iff {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ : ℝ} :
    IsStronglyEllipticWith 𝒜 κ ↔ 0 < κ ∧ ∀ P, κ * ‖P‖ ^ 2 ≤ frobInner P (𝒜 P) := Iff.rfl

/-- Strong ellipticity: existence of `κ > 0` with `IsStronglyEllipticWith 𝒜 κ`. -/
@[expose]
def IsStronglyElliptic (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) : Prop :=
  ∃ κ : ℝ, IsStronglyEllipticWith 𝒜 κ

/-- Definitional expansion of `Matrix.IsStronglyElliptic`. -/
lemma isStronglyElliptic_def (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) :
    IsStronglyElliptic 𝒜 = ∃ κ : ℝ, IsStronglyEllipticWith 𝒜 κ := rfl

/-- Equivalence characterization of `Matrix.IsStronglyElliptic`. -/
lemma isStronglyElliptic_iff {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} :
    IsStronglyElliptic 𝒜 ↔ ∃ κ : ℝ, IsStronglyEllipticWith 𝒜 κ := Iff.rfl

/-- Quantitative $\kappa$-Legendre–Hadamard ellipticity: `0 < κ` and
`κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 ≤ frobInner (ξ ⊗ η) (𝒜 (ξ ⊗ η))` for all `ξ` and `η`. -/
@[expose]
def IsLegendreHadamardWith (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J),
    κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 ≤ frobInner (euclideanOuterProd ξ η) (𝒜 (euclideanOuterProd ξ η))

/-- Definitional expansion of `Matrix.IsLegendreHadamardWith`. -/
lemma isLegendreHadamardWith_def (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) (κ : ℝ) :
    IsLegendreHadamardWith 𝒜 κ = (0 < κ ∧ ∀ ξ η,
      κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 ≤ frobInner (euclideanOuterProd ξ η) (𝒜 (euclideanOuterProd ξ η))) :=
  rfl

/-- Equivalence characterization of `Matrix.IsLegendreHadamardWith`. -/
lemma isLegendreHadamardWith_iff {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ : ℝ} :
    IsLegendreHadamardWith 𝒜 κ ↔ 0 < κ ∧ ∀ ξ η,
      κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 ≤ frobInner (euclideanOuterProd ξ η) (𝒜 (euclideanOuterProd ξ η)) :=
  Iff.rfl

/-- Legendre–Hadamard ellipticity: existence of `κ > 0` with `IsLegendreHadamardWith 𝒜 κ`. -/
@[expose]
def IsLegendreHadamard (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) : Prop :=
  ∃ κ : ℝ, IsLegendreHadamardWith 𝒜 κ

/-- Definitional expansion of `Matrix.IsLegendreHadamard`. -/
lemma isLegendreHadamard_def (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) :
    IsLegendreHadamard 𝒜 = ∃ κ : ℝ, IsLegendreHadamardWith 𝒜 κ := rfl

/-- Equivalence characterization of `Matrix.IsLegendreHadamard`. -/
lemma isLegendreHadamard_iff {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} :
    IsLegendreHadamard 𝒜 ↔ ∃ κ : ℝ, IsLegendreHadamardWith 𝒜 κ := Iff.rfl

/-- Petrovskii ellipticity: invertibility of `acousticSymbol 𝒜 ξ` at every nonzero `ξ ≠ 0`. -/
@[expose]
def IsPetrovskiiElliptic [DecidableEq J] (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) : Prop :=
  ∀ ξ : EuclideanSpace ℝ I, ξ ≠ 0 → IsUnit (acousticSymbol 𝒜 ξ)

/-- Definitional expansion of `Matrix.IsPetrovskiiElliptic`. -/
lemma isPetrovskiiElliptic_def [DecidableEq J] (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) :
    IsPetrovskiiElliptic 𝒜 = (∀ ξ : EuclideanSpace ℝ I, ξ ≠ 0 → IsUnit (acousticSymbol 𝒜 ξ)) := rfl

/-- Equivalence characterization of `Matrix.IsPetrovskiiElliptic`. -/
lemma isPetrovskiiElliptic_iff [DecidableEq J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} :
    IsPetrovskiiElliptic 𝒜 ↔ ∀ ξ : EuclideanSpace ℝ I, ξ ≠ 0 → IsUnit (acousticSymbol 𝒜 ξ) :=
  Iff.rfl

/-- Equivalence between `Matrix.IsPetrovskiiElliptic` and `(acousticSymbol 𝒜 ξ).det ≠ 0` for all
`ξ ≠ 0`. -/
theorem isPetrovskiiElliptic_iff_det_ne_zero [DecidableEq J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} :
    IsPetrovskiiElliptic 𝒜 ↔ ∀ ξ, ξ ≠ 0 → (acousticSymbol 𝒜 ξ).det ≠ 0 := by
  simp_rw [isPetrovskiiElliptic_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Every $\kappa$-strongly elliptic map is $\kappa$-Legendre–Hadamard elliptic. -/
theorem IsStronglyEllipticWith.isLegendreHadamardWith
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ : ℝ} (h𝒜 : IsStronglyEllipticWith 𝒜 κ) :
    IsLegendreHadamardWith 𝒜 κ := by
  refine ⟨h𝒜.1, fun ξ η ↦ ?_⟩
  have hP := h𝒜.2 (euclideanOuterProd ξ η)
  rwa [norm_euclideanOuterProd_sq, ← mul_assoc] at hP

/-- Every strongly elliptic map is Legendre–Hadamard elliptic. -/
theorem IsStronglyElliptic.isLegendreHadamard {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ}
    (h𝒜 : IsStronglyElliptic 𝒜) : IsLegendreHadamard 𝒜 :=
  let ⟨κ, hκ⟩ := h𝒜; ⟨κ, hκ.isLegendreHadamardWith⟩

/-- Additivity of quantitative strong ellipticity constants. -/
theorem IsStronglyEllipticWith.add {𝒜 ℬ : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ₁ κ₂ : ℝ}
    (h𝒜 : IsStronglyEllipticWith 𝒜 κ₁) (hℬ : IsStronglyEllipticWith ℬ κ₂) :
    IsStronglyEllipticWith (𝒜 + ℬ) (κ₁ + κ₂) := by
  refine ⟨add_pos h𝒜.1 hℬ.1, fun P ↦ ?_⟩
  rw [LinearMap.add_apply, frobInner_add_right, add_mul]
  exact add_le_add (h𝒜.2 P) (hℬ.2 P)

/-- Positive scalar scaling of quantitative strong ellipticity constants. -/
theorem IsStronglyEllipticWith.smul {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ c : ℝ}
    (hc : 0 < c) (h𝒜 : IsStronglyEllipticWith 𝒜 κ) :
    IsStronglyEllipticWith (c • 𝒜) (c * κ) := by
  refine ⟨mul_pos hc h𝒜.1, fun P ↦ ?_⟩
  rw [LinearMap.smul_apply, frobInner_smul_right, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h𝒜.2 P) hc.le

/-- Strong ellipticity is closed under operator addition. -/
theorem IsStronglyElliptic.add {𝒜 ℬ : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ}
    (h𝒜 : IsStronglyElliptic 𝒜) (hℬ : IsStronglyElliptic ℬ) : IsStronglyElliptic (𝒜 + ℬ) :=
  let ⟨κ₁, h₁⟩ := h𝒜; let ⟨κ₂, h₂⟩ := hℬ; ⟨κ₁ + κ₂, h₁.add h₂⟩

/-- Strong ellipticity is closed under positive scalar multiplication. -/
theorem IsStronglyElliptic.smul {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {c : ℝ}
    (hc : 0 < c) (h𝒜 : IsStronglyElliptic 𝒜) : IsStronglyElliptic (c • 𝒜) :=
  let ⟨κ, h⟩ := h𝒜; ⟨c * κ, h.smul hc⟩

/-- Additivity of quantitative Legendre–Hadamard constants. -/
theorem IsLegendreHadamardWith.add {𝒜 ℬ : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ₁ κ₂ : ℝ}
    (h𝒜 : IsLegendreHadamardWith 𝒜 κ₁) (hℬ : IsLegendreHadamardWith ℬ κ₂) :
    IsLegendreHadamardWith (𝒜 + ℬ) (κ₁ + κ₂) := by
  refine ⟨add_pos h𝒜.1 hℬ.1, fun ξ η ↦ ?_⟩
  rw [LinearMap.add_apply, frobInner_add_right, add_mul, add_mul]
  exact add_le_add (h𝒜.2 ξ η) (hℬ.2 ξ η)

/-- Positive scalar scaling of quantitative Legendre–Hadamard constants. -/
theorem IsLegendreHadamardWith.smul {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ c : ℝ}
    (hc : 0 < c) (h𝒜 : IsLegendreHadamardWith 𝒜 κ) :
    IsLegendreHadamardWith (c • 𝒜) (c * κ) := by
  refine ⟨mul_pos hc h𝒜.1, fun ξ η ↦ ?_⟩
  rw [LinearMap.smul_apply, frobInner_smul_right]
  calc
    c * κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 = c * (κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2) := by ring
    _ ≤ c * frobInner (euclideanOuterProd ξ η) (𝒜 (euclideanOuterProd ξ η)) :=
      mul_le_mul_of_nonneg_left (h𝒜.2 ξ η) hc.le

/-- Legendre–Hadamard ellipticity is closed under operator addition. -/
theorem IsLegendreHadamard.add {𝒜 ℬ : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ}
    (h𝒜 : IsLegendreHadamard 𝒜) (hℬ : IsLegendreHadamard ℬ) : IsLegendreHadamard (𝒜 + ℬ) :=
  let ⟨κ₁, h₁⟩ := h𝒜; let ⟨κ₂, h₂⟩ := hℬ; ⟨κ₁ + κ₂, h₁.add h₂⟩

/-- Legendre–Hadamard ellipticity is closed under positive scalar multiplication. -/
theorem IsLegendreHadamard.smul {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {c : ℝ}
    (hc : 0 < c) (h𝒜 : IsLegendreHadamard 𝒜) : IsLegendreHadamard (c • 𝒜) :=
  let ⟨κ, h⟩ := h𝒜; ⟨c * κ, h.smul hc⟩

/-- Acoustic-symbol lower bound under $\kappa$-Legendre–Hadamard ellipticity:
`κ * ‖ξ‖ ^ 2 * ‖η‖ ≤ ‖toEuclideanLin (acousticSymbol 𝒜 ξ) η‖`. -/
theorem IsLegendreHadamardWith.norm_le_toEuclideanLin [DecidableEq J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ : ℝ} (h𝒜 : IsLegendreHadamardWith 𝒜 κ)
    (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J) :
    κ * ‖ξ‖ ^ 2 * ‖η‖ ≤ ‖toEuclideanLin (acousticSymbol 𝒜 ξ) η‖ := by
  by_cases hη : η = 0
  · subst hη; simp
  · have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hcoer := h𝒜.2 ξ η
    rw [← inner_toEuclideanLin_acousticSymbol] at hcoer
    have hmul :
        (κ * ‖ξ‖ ^ 2 * ‖η‖) * ‖η‖ ≤ ‖toEuclideanLin (acousticSymbol 𝒜 ξ) η‖ * ‖η‖ := by
      calc
        (κ * ‖ξ‖ ^ 2 * ‖η‖) * ‖η‖ = κ * ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by ring
        _ ≤ ⟪η, toEuclideanLin (acousticSymbol 𝒜 ξ) η⟫_ℝ := hcoer
        _ ≤ ‖η‖ * ‖toEuclideanLin (acousticSymbol 𝒜 ξ) η‖ :=
          real_inner_le_norm η (toEuclideanLin (acousticSymbol 𝒜 ξ) η)
        _ = ‖toEuclideanLin (acousticSymbol 𝒜 ξ) η‖ * ‖η‖ := mul_comm _ _
    exact le_of_mul_le_mul_right hmul hη_pos

/-- Every $\kappa$-Legendre–Hadamard elliptic map is Petrovskii elliptic. -/
theorem IsLegendreHadamardWith.isPetrovskiiElliptic [DecidableEq J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ : ℝ} (h𝒜 : IsLegendreHadamardWith 𝒜 κ) :
    IsPetrovskiiElliptic 𝒜 := by
  intro ξ hξ
  have hκξ : 0 < κ * ‖ξ‖ ^ 2 := mul_pos h𝒜.1 (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hker : LinearMap.ker (toEuclideanLin (acousticSymbol 𝒜 ξ)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro η hη
    rw [LinearMap.mem_ker] at hη
    have hle := h𝒜.norm_le_toEuclideanLin ξ η
    rw [hη, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hκξ) (norm_nonneg η))
  have hunit_det : IsUnit (acousticSymbol 𝒜 ξ).det := by
    rw [← LinearMap.det_toLpLin 2]
    exact LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).mpr hker)
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hunit_det

/-- Every Legendre–Hadamard elliptic map is Petrovskii elliptic. -/
theorem IsLegendreHadamard.isPetrovskiiElliptic [DecidableEq J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} (h𝒜 : IsLegendreHadamard 𝒜) :
    IsPetrovskiiElliptic 𝒜 :=
  let ⟨_, hκ⟩ := h𝒜; hκ.isPetrovskiiElliptic

/-- Quantitative high-frequency inverse acoustic-symbol bound under $\kappa$-Legendre–Hadamard
ellipticity: `‖toEuclideanLin (acousticSymbol 𝒜 ξ)⁻¹ η‖ ≤ (κ * ‖ξ‖ ^ 2)⁻¹ * ‖η‖` for `ξ ≠ 0`. -/
theorem IsLegendreHadamardWith.norm_toEuclideanLin_inv_le [DecidableEq J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} {κ : ℝ} (h𝒜 : IsLegendreHadamardWith 𝒜 κ)
    {ξ : EuclideanSpace ℝ I} (hξ : ξ ≠ 0) (η : EuclideanSpace ℝ J) :
    ‖toEuclideanLin (acousticSymbol 𝒜 ξ)⁻¹ η‖ ≤ (κ * ‖ξ‖ ^ 2)⁻¹ * ‖η‖ := by
  have hκξ : 0 < κ * ‖ξ‖ ^ 2 := mul_pos h𝒜.1 (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hdet : IsUnit (acousticSymbol 𝒜 ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (h𝒜.isPetrovskiiElliptic ξ hξ)
  let η' : EuclideanSpace ℝ J := toEuclideanLin (acousticSymbol 𝒜 ξ)⁻¹ η
  have happly : toEuclideanLin (acousticSymbol 𝒜 ξ) η' = η := by
    change (toEuclideanLin (acousticSymbol 𝒜 ξ) ∘ₗ toEuclideanLin (acousticSymbol 𝒜 ξ)⁻¹) η = η
    rw [← toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet, toLpLin_one, LinearMap.id_apply]
  have hle := h𝒜.norm_le_toEuclideanLin ξ η'
  rw [happly] at hle
  exact (le_inv_mul_iff₀ hκξ).mpr hle

/-! ### Rank-one convexity equivalence for the quadratic energy density -/

/-- The quadratic stored-energy density
$W_{\mathcal{A}}(P) = \tfrac{1}{2}\langle P, \mathcal{A} P\rangle_{\mathrm{F}}$. -/
@[expose]
noncomputable def quadEnergyDensity (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (P : Matrix I J ℝ) : ℝ := (1 / 2 : ℝ) * frobInner P (𝒜 P)

/-- Pointwise evaluation of `Matrix.quadEnergyDensity`. -/
@[simp, grind =] lemma quadEnergyDensity_apply (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (P : Matrix I J ℝ) : quadEnergyDensity 𝒜 P = (1 / 2 : ℝ) * frobInner P (𝒜 P) := rfl

private lemma quadEnergyDensity_line_expand (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ)
    (P R : Matrix I J ℝ) (t : ℝ) :
    quadEnergyDensity 𝒜 (P + t • R) =
      quadEnergyDensity 𝒜 P +
        t * ((1 / 2 : ℝ) * (frobInner P (𝒜 R) + frobInner R (𝒜 P))) +
        (1 / 2 : ℝ) * frobInner R (𝒜 R) * t ^ 2 := by
  simp only [quadEnergyDensity_apply, map_add, map_smul, frobInner_add_left, frobInner_add_right,
    frobInner_smul_left, frobInner_smul_right]; ring

private lemma convexOn_quadratic_univ_iff (c₀ c₁ c₂ : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ c₀ + t * c₁ + (1 / 2 : ℝ) * c₂ * t ^ 2) ↔ 0 ≤ c₂ := by
  constructor
  · intro hconv
    have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid; linarith
  · intro hc₂
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hdiff :
        a * (c₀ + x * c₁ + (1 / 2 : ℝ) * c₂ * x ^ 2) +
          b * (c₀ + y * c₁ + (1 / 2 : ℝ) * c₂ * y ^ 2) -
          (c₀ + (a * x + b * y) * c₁ + (1 / 2 : ℝ) * c₂ * (a * x + b * y) ^ 2) =
        (1 / 2 : ℝ) * a * b * (x - y) ^ 2 * c₂ := by rw [hb_eq]; ring
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * a * b * (x - y) ^ 2 * c₂ := by positivity
    linarith

/-- **Rank-One Convexity Characterization of Quadratic Energy Densities**:
`quadEnergyDensity 𝒜` is rank-one convex on `Matrix I J ℝ` if and only if
`0 ≤ frobInner (ξ ⊗ η) (𝒜 (ξ ⊗ η))` for all `ξ` and `η`. -/
theorem isRankOneConvex_quadEnergyDensity_iff (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) :
    IsRankOneConvex (quadEnergyDensity 𝒜) ↔
      ∀ (ξ : EuclideanSpace ℝ I) (η : EuclideanSpace ℝ J),
        0 ≤ frobInner (euclideanOuterProd ξ η) (𝒜 (euclideanOuterProd ξ η)) := by
  rw [isRankOneConvex_iff_vecMulVec]
  constructor
  · intro hconv ξ η
    have hcongr := (hconv 0 ξ.ofLp η.ofLp).congr fun t _ ↦
      quadEnergyDensity_line_expand 𝒜 0 (euclideanOuterProd ξ η) t
    exact (convexOn_quadratic_univ_iff _ _ _).mp hcongr
  · intro hnonneg P a b
    let ξ : EuclideanSpace ℝ I := WithLp.toLp 2 a
    let η : EuclideanSpace ℝ J := WithLp.toLp 2 b
    have hq := (convexOn_quadratic_univ_iff (quadEnergyDensity 𝒜 P)
      ((1 / 2 : ℝ) * (frobInner P (𝒜 (euclideanOuterProd ξ η)) +
        frobInner (euclideanOuterProd ξ η) (𝒜 P)))
      (frobInner (euclideanOuterProd ξ η) (𝒜 (euclideanOuterProd ξ η)))).mpr (hnonneg ξ η)
    exact hq.congr fun t _ ↦ (quadEnergyDensity_line_expand 𝒜 P (euclideanOuterProd ξ η) t).symm

end AcousticSymbol

/-! ### Isotropic Navier–Lamé elasticity tensors and Sherman–Morrison symbol inverse -/

section NavierLame

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The symmetric Cauchy-strain isotropic Lamé tensor
$\mathcal{C}_{\lambda, \mu}(P) = \lambda\,\mathrm{tr}(P)\,I + \mu(P + P^{\mathsf{T}})$. -/
@[expose]
def lameStrainTensor (lam mu : ℝ) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun P := lam • P.trace • (1 : Matrix I I ℝ) + mu • (P + Pᵀ)
  map_add' P Q := by rw [Matrix.trace_add, Matrix.transpose_add, add_smul, smul_add]; module
  map_smul' c P := by
    rw [Matrix.trace_smul, Matrix.transpose_smul, smul_eq_mul, RingHom.id_apply]; module

/-- Pointwise evaluation of `Matrix.lameStrainTensor`. -/
@[simp, grind =] lemma lameStrainTensor_apply (lam mu : ℝ) (P : Matrix I I ℝ) :
    lameStrainTensor lam mu P = lam • P.trace • (1 : Matrix I I ℝ) + mu • (P + Pᵀ) := rfl

/-- The gradient-divergence isotropic Navier–Lamé tensor
$\mathcal{D}_{\lambda, \mu}(P) = \mu P + (\lambda + \mu)\,\mathrm{tr}(P)\,I$. -/
@[expose]
def lameGradDivTensor (lam mu : ℝ) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun P := mu • P + (lam + mu) • P.trace • (1 : Matrix I I ℝ)
  map_add' P Q := by rw [Matrix.trace_add, add_smul, smul_add]; module
  map_smul' c P := by rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; module

/-- Pointwise evaluation of `Matrix.lameGradDivTensor`. -/
@[simp, grind =] lemma lameGradDivTensor_apply (lam mu : ℝ) (P : Matrix I I ℝ) :
    lameGradDivTensor lam mu P = mu • P + (lam + mu) • P.trace • (1 : Matrix I I ℝ) := rfl

/-- The acoustic Navier–Lamé principal-symbol matrix
$L_{\lambda, \mu}^{\mathrm{NL}}(\xi) = \mu \|\xi\|^2 I + (\lambda + \mu)(\xi \otimes \xi)$. -/
@[expose]
noncomputable def navierLameSymbol (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) : Matrix I I ℝ :=
  (mu * ‖ξ‖ ^ 2) • (1 : Matrix I I ℝ) + (lam + mu) • euclideanOuterProd ξ ξ

/-- Definitional expansion of `Matrix.navierLameSymbol`. -/
lemma navierLameSymbol_def (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) :
    navierLameSymbol lam mu ξ =
      (mu * ‖ξ‖ ^ 2) • (1 : Matrix I I ℝ) + (lam + mu) • euclideanOuterProd ξ ξ := rfl

/-- Entrywise evaluation of `Matrix.navierLameSymbol`. -/
@[simp, grind =] lemma navierLameSymbol_apply (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) (i j : I) :
    navierLameSymbol lam mu ξ i j =
      (mu * ‖ξ‖ ^ 2) * (1 : Matrix I I ℝ) i j + (lam + mu) * (ξ i * ξ j) := by
  simp [navierLameSymbol]

/-- Explicit Sherman–Morrison inverse matrix of `Matrix.navierLameSymbol`:
$(\mu \|\xi\|^2)^{-1}(I - \frac{\lambda + \mu}{(\lambda + 2\mu)\|\xi\|^2}(\xi \otimes \xi))$. -/
@[expose]
noncomputable def navierLameSymbolInv (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) : Matrix I I ℝ :=
  (mu * ‖ξ‖ ^ 2)⁻¹ •
    ((1 : Matrix I I ℝ) - ((lam + mu) / ((lam + 2 * mu) * ‖ξ‖ ^ 2)) • euclideanOuterProd ξ ξ)

/-- Definitional expansion of `Matrix.navierLameSymbolInv`. -/
lemma navierLameSymbolInv_def (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) :
    navierLameSymbolInv lam mu ξ = (mu * ‖ξ‖ ^ 2)⁻¹ •
      ((1 : Matrix I I ℝ) - ((lam + mu) / ((lam + 2 * mu) * ‖ξ‖ ^ 2)) • euclideanOuterProd ξ ξ) :=
  rfl

/-- Entrywise evaluation of `Matrix.navierLameSymbolInv`. -/
@[simp, grind =] lemma navierLameSymbolInv_apply (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) (i j : I) :
    navierLameSymbolInv lam mu ξ i j =
      (mu * ‖ξ‖ ^ 2)⁻¹ *
        ((1 : Matrix I I ℝ) i j - ((lam + mu) / ((lam + 2 * mu) * ‖ξ‖ ^ 2)) * (ξ i * ξ j)) := by
  simp [navierLameSymbolInv]

/-- Bilinear pairing identity for `Matrix.navierLameSymbol` on `EuclideanSpace ℝ I`. -/
lemma inner_toEuclideanLin_navierLameSymbol (lam mu : ℝ) (ξ ζ η : EuclideanSpace ℝ I) :
    ⟪ζ, toEuclideanLin (navierLameSymbol lam mu ξ) η⟫_ℝ =
      mu * ‖ξ‖ ^ 2 * ⟪ζ, η⟫_ℝ + (lam + mu) * (⟪ξ, ζ⟫_ℝ * ⟪ξ, η⟫_ℝ) := by
  have houter : toEuclideanLin (euclideanOuterProd ξ ξ) η = ⟪ξ, η⟫_ℝ • ξ := by
    ext i
    rw [ofLp_toLpLin, Matrix.mulVec, dotProduct, PiLp.inner_apply]
    simp only [euclideanOuterProd_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [navierLameSymbol_def, map_add, map_smul, map_smul, toLpLin_one, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, houter, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm ζ ξ]; ring

/-- Frobenius pairing of rank-one tensors under `Matrix.lameStrainTensor`. -/
lemma frobInner_lameStrainTensor_euclideanOuterProd (lam mu : ℝ) (ξ ζ η : EuclideanSpace ℝ I) :
    frobInner (euclideanOuterProd ξ ζ) (lameStrainTensor lam mu (euclideanOuterProd ξ η)) =
      mu * ‖ξ‖ ^ 2 * ⟪ζ, η⟫_ℝ + (lam + mu) * (⟪ξ, ζ⟫_ℝ * ⟪ξ, η⟫_ℝ) := by
  rw [lameStrainTensor_apply, trace_euclideanOuterProd, transpose_euclideanOuterProd,
    frobInner_add_right, frobInner_smul_right, frobInner_smul_right, frobInner_smul_right,
    frobInner_add_right, frobInner_euclideanOuterProd_one, frobInner_euclideanOuterProd,
    frobInner_euclideanOuterProd, real_inner_self_eq_norm_sq, real_inner_comm η ξ,
    real_inner_comm ζ ξ]; ring

/-- Frobenius pairing of rank-one tensors under `Matrix.lameGradDivTensor`. -/
lemma frobInner_lameGradDivTensor_euclideanOuterProd (lam mu : ℝ) (ξ ζ η : EuclideanSpace ℝ I) :
    frobInner (euclideanOuterProd ξ ζ) (lameGradDivTensor lam mu (euclideanOuterProd ξ η)) =
      mu * ‖ξ‖ ^ 2 * ⟪ζ, η⟫_ℝ + (lam + mu) * (⟪ξ, ζ⟫_ℝ * ⟪ξ, η⟫_ℝ) := by
  rw [lameGradDivTensor_apply, trace_euclideanOuterProd, frobInner_add_right,
    frobInner_smul_right, frobInner_smul_right, frobInner_smul_right,
    frobInner_euclideanOuterProd, frobInner_euclideanOuterProd_one,
    real_inner_self_eq_norm_sq]; ring

private lemma inner_single_toEuclideanLin_single (M : Matrix I I ℝ) (α β : I) :
    ⟪EuclideanSpace.single α 1, toEuclideanLin M (EuclideanSpace.single β 1)⟫_ℝ = M α β := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  change (M *ᵥ Pi.single β 1) α = M α β; rw [Matrix.mulVec_single_one]; rfl

/-- **Acoustic Symbol Coincidence (Cauchy-Strain Splitting)**:
`acousticSymbol (lameStrainTensor lam mu) ξ = navierLameSymbol lam mu ξ`. -/
@[simp, grind =] theorem acousticSymbol_lameStrainTensor (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) :
    acousticSymbol (lameStrainTensor lam mu) ξ = navierLameSymbol lam mu ξ := by
  ext α β
  rw [← inner_single_toEuclideanLin_single (acousticSymbol _ ξ),
    ← inner_single_toEuclideanLin_single (navierLameSymbol lam mu ξ),
    inner_toEuclideanLin_acousticSymbol, frobInner_lameStrainTensor_euclideanOuterProd,
    inner_toEuclideanLin_navierLameSymbol]

/-- **Acoustic Symbol Coincidence (Gradient-Divergence Splitting)**:
`acousticSymbol (lameGradDivTensor lam mu) ξ = navierLameSymbol lam mu ξ`. -/
@[simp, grind =] theorem acousticSymbol_lameGradDivTensor (lam mu : ℝ) (ξ : EuclideanSpace ℝ I) :
    acousticSymbol (lameGradDivTensor lam mu) ξ = navierLameSymbol lam mu ξ := by
  ext α β
  rw [← inner_single_toEuclideanLin_single (acousticSymbol _ ξ),
    ← inner_single_toEuclideanLin_single (navierLameSymbol lam mu ξ),
    inner_toEuclideanLin_acousticSymbol, frobInner_lameGradDivTensor_euclideanOuterProd,
    inner_toEuclideanLin_navierLameSymbol]

/-- **Sherman–Morrison Right Inverse Identity**: for `mu ≠ 0`, `lam + 2 * mu ≠ 0`, and `ξ ≠ 0`,
`navierLameSymbol lam mu ξ * navierLameSymbolInv lam mu ξ = 1`. -/
theorem navierLameSymbol_mul_navierLameSymbolInv {lam mu : ℝ} (hmu : mu ≠ 0)
    (hlm : lam + 2 * mu ≠ 0) {ξ : EuclideanSpace ℝ I} (hξ : ξ ≠ 0) :
    navierLameSymbol lam mu ξ * navierLameSymbolInv lam mu ξ = 1 := by
  have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  have hmuξ : mu * ‖ξ‖ ^ 2 ≠ 0 := mul_ne_zero hmu hξ2
  let c : ℝ := (lam + mu) / ((lam + 2 * mu) * ‖ξ‖ ^ 2)
  have hprod :
      ((mu * ‖ξ‖ ^ 2) • (1 : Matrix I I ℝ) + (lam + mu) • euclideanOuterProd ξ ξ) *
          ((1 : Matrix I I ℝ) - c • euclideanOuterProd ξ ξ) =
        (mu * ‖ξ‖ ^ 2) • (1 : Matrix I I ℝ) +
          (lam + mu - c * (mu * ‖ξ‖ ^ 2) - (lam + mu) * c * ‖ξ‖ ^ 2) •
            euclideanOuterProd ξ ξ := by
    rw [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      euclideanOuterProd_self_mul_self, smul_smul]; module
  have hlmξ : (lam + 2 * mu) * ‖ξ‖ ^ 2 ≠ 0 := mul_ne_zero hlm hξ2
  have hc_mul : c * ((lam + 2 * mu) * ‖ξ‖ ^ 2) = lam + mu := div_mul_cancel₀ _ hlmξ
  have hzero : lam + mu - c * (mu * ‖ξ‖ ^ 2) - (lam + mu) * c * ‖ξ‖ ^ 2 = 0 := by
    calc
      lam + mu - c * (mu * ‖ξ‖ ^ 2) - (lam + mu) * c * ‖ξ‖ ^ 2 =
          lam + mu - c * ((lam + 2 * mu) * ‖ξ‖ ^ 2) := by ring
      _ = 0 := by rw [hc_mul]; ring
  rw [navierLameSymbol_def, navierLameSymbolInv_def, Matrix.mul_smul, hprod, hzero, zero_smul,
    add_zero, smul_smul, inv_mul_cancel₀ hmuξ, one_smul]

/-- **Sherman–Morrison Left Inverse Identity**: for `mu ≠ 0`, `lam + 2 * mu ≠ 0`, and `ξ ≠ 0`,
`navierLameSymbolInv lam mu ξ * navierLameSymbol lam mu ξ = 1`. -/
theorem navierLameSymbolInv_mul_navierLameSymbol {lam mu : ℝ} (hmu : mu ≠ 0)
    (hlm : lam + 2 * mu ≠ 0) {ξ : EuclideanSpace ℝ I} (hξ : ξ ≠ 0) :
    navierLameSymbolInv lam mu ξ * navierLameSymbol lam mu ξ = 1 :=
  mul_eq_one_comm.mp (navierLameSymbol_mul_navierLameSymbolInv hmu hlm hξ)

/-- Explicit nonsingular inverse formula for `Matrix.navierLameSymbol`. -/
theorem inv_navierLameSymbol {lam mu : ℝ} (hmu : mu ≠ 0) (hlm : lam + 2 * mu ≠ 0)
    {ξ : EuclideanSpace ℝ I} (hξ : ξ ≠ 0) :
    (navierLameSymbol lam mu ξ)⁻¹ = navierLameSymbolInv lam mu ξ :=
  Matrix.inv_eq_right_inv (navierLameSymbol_mul_navierLameSymbolInv hmu hlm hξ)

/-! ### Sharp Navier–Lamé thresholds and planar separation witnesses -/

/-- When `0 < mu` and `0 < lam + 2 * mu`, `lameGradDivTensor lam mu` is quantitatively
Legendre–Hadamard elliptic with constant `min mu (lam + 2 * mu)`. -/
theorem isLegendreHadamardWith_lameGradDivTensor {lam mu : ℝ} (hmu : 0 < mu)
    (hlm : 0 < lam + 2 * mu) :
    IsLegendreHadamardWith (lameGradDivTensor (I := I) lam mu) (min mu (lam + 2 * mu)) := by
  refine ⟨lt_min hmu hlm, fun ξ η ↦ ?_⟩
  rw [frobInner_lameGradDivTensor_euclideanOuterProd, real_inner_self_eq_norm_sq]
  have hcs : ⟪ξ, η⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
    have habs : |⟪ξ, η⟫_ℝ| ≤ |‖ξ‖ * ‖η‖| := by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg ξ) (norm_nonneg η))]
      exact abs_real_inner_le_norm ξ η
    simpa [mul_pow] using sq_le_sq.mpr habs
  have hnonneg : 0 ≤ ⟪ξ, η⟫_ℝ ^ 2 := sq_nonneg _
  have hprod_nonneg : 0 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by positivity
  rcases le_or_gt 0 (lam + mu) with hsign | hsign
  · have hmin : min mu (lam + 2 * mu) ≤ mu := min_le_left _ _
    nlinarith
  · have hmin : min mu (lam + 2 * mu) ≤ lam + 2 * mu := min_le_right _ _
    have hstep : (lam + mu) * ⟪ξ, η⟫_ℝ ^ 2 ≥ (lam + mu) * (‖ξ‖ ^ 2 * ‖η‖ ^ 2) :=
      mul_le_mul_of_nonpos_left hcs hsign.le
    nlinarith

/-- Quantitative Legendre–Hadamard bound for `Matrix.lameStrainTensor` with constant
`min mu (lam + 2 * mu)`. -/
theorem isLegendreHadamardWith_lameStrainTensor {lam mu : ℝ} (hmu : 0 < mu)
    (hlm : 0 < lam + 2 * mu) :
    IsLegendreHadamardWith (lameStrainTensor (I := I) lam mu) (min mu (lam + 2 * mu)) := by
  refine ⟨lt_min hmu hlm, fun ξ η ↦ ?_⟩
  rw [frobInner_lameStrainTensor_euclideanOuterProd]
  have h := (isLegendreHadamardWith_lameGradDivTensor (I := I) hmu hlm).2 ξ η
  rwa [frobInner_lameGradDivTensor_euclideanOuterProd] at h

/-- **Sharp Legendre–Hadamard Threshold for Gradient-Divergence Lamé Elasticity** (`|I| ≥ 2`):
`IsLegendreHadamard (lameGradDivTensor lam mu) ↔ 0 < mu ∧ 0 < lam + 2 * mu`. -/
theorem isLegendreHadamard_lameGradDivTensor_iff [Nontrivial I] (lam mu : ℝ) :
    IsLegendreHadamard (lameGradDivTensor (I := I) lam mu) ↔ 0 < mu ∧ 0 < lam + 2 * mu := by
  constructor
  · rintro ⟨κ, hκ, hcoer⟩
    obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
    let e₁ : EuclideanSpace ℝ I := EuclideanSpace.single i₁ 1
    let e₂ : EuclideanSpace ℝ I := EuclideanSpace.single i₂ 1
    have hn₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hn₂ : ‖e₂‖ = 1 := by simp [e₂]
    have horth : ⟪e₁, e₂⟫_ℝ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := I)).inner_eq_zero hne
    have hself₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
    have hself₂ : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
    have hc₁ := hcoer e₁ e₁
    rw [frobInner_lameGradDivTensor_euclideanOuterProd, hn₁, hself₁] at hc₁
    have hc₂ := hcoer e₁ e₂
    rw [frobInner_lameGradDivTensor_euclideanOuterProd, hn₁, hn₂, horth, hself₂] at hc₂
    constructor <;> linarith
  · rintro ⟨hmu, hlm⟩
    exact ⟨min mu (lam + 2 * mu), isLegendreHadamardWith_lameGradDivTensor hmu hlm⟩

/-- **Sharp Legendre–Hadamard Threshold for Cauchy-Strain Lamé Elasticity** (`|I| ≥ 2`):
`IsLegendreHadamard (lameStrainTensor lam mu) ↔ 0 < mu ∧ 0 < lam + 2 * mu`. -/
theorem isLegendreHadamard_lameStrainTensor_iff [Nontrivial I] (lam mu : ℝ) :
    IsLegendreHadamard (lameStrainTensor (I := I) lam mu) ↔ 0 < mu ∧ 0 < lam + 2 * mu := by
  have heq : IsLegendreHadamard (lameStrainTensor (I := I) lam mu) ↔
      IsLegendreHadamard (lameGradDivTensor (I := I) lam mu) := by
    simp_rw [isLegendreHadamard_iff, isLegendreHadamardWith_iff,
      frobInner_lameStrainTensor_euclideanOuterProd,
      frobInner_lameGradDivTensor_euclideanOuterProd]
  rw [heq, isLegendreHadamard_lameGradDivTensor_iff]

/-- **Sharp Petrovskii Ellipticity Threshold for Gradient-Divergence Lamé Elasticity** (`|I| ≥ 2`):
`IsPetrovskiiElliptic (lameGradDivTensor lam mu) ↔ mu ≠ 0 ∧ lam + 2 * mu ≠ 0`. -/
theorem isPetrovskiiElliptic_lameGradDivTensor_iff [Nontrivial I] (lam mu : ℝ) :
    IsPetrovskiiElliptic (lameGradDivTensor (I := I) lam mu) ↔ mu ≠ 0 ∧ lam + 2 * mu ≠ 0 := by
  constructor
  · intro hpet
    obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
    let e₁ : EuclideanSpace ℝ I := EuclideanSpace.single i₁ 1
    let e₂ : EuclideanSpace ℝ I := EuclideanSpace.single i₂ 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
    have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁_norm]; exact one_ne_zero)
    have he₂_ne : e₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₂_norm]; exact one_ne_zero)
    have hunit : IsUnit (navierLameSymbol lam mu e₁) := by
      simpa [acousticSymbol_lameGradDivTensor] using hpet e₁ he₁_ne
    have hinj {v : EuclideanSpace ℝ I} (hv : toEuclideanLin (navierLameSymbol lam mu e₁) v = 0) :
        v = 0 :=
      WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_isUnit hunit
        (by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv))
    have horth : ⟪e₁, e₂⟫_ℝ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := I)).inner_eq_zero hne
    have hself : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    refine ⟨fun hmu0 ↦ he₂_ne (hinj ?_), fun hlm0 ↦ he₁_ne (hinj ?_)⟩
    · ext j; have hj := inner_toEuclideanLin_navierLameSymbol lam mu e₁ (.single j 1) e₂
      rw [EuclideanSpace.inner_single_left, map_one, one_mul] at hj
      have hj0 : (toEuclideanLin (navierLameSymbol lam mu e₁) e₂) j = 0 := by
        rw [hj, hmu0, horth]; ring
      simpa using hj0
    · ext j; have hj := inner_toEuclideanLin_navierLameSymbol lam mu e₁ (.single j 1) e₁
      have hlam : lam + mu = -mu := by linarith
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, he₁_norm, hself, hlam,
        real_inner_comm e₁] at hj
      have hj0 : (toEuclideanLin (navierLameSymbol lam mu e₁) e₁) j = 0 := by linarith
      simpa using hj0
  · rintro ⟨hmu, hlm⟩ ξ hξ; rw [acousticSymbol_lameGradDivTensor]
    exact Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (Matrix.isUnit_det_of_left_inverse (navierLameSymbolInv_mul_navierLameSymbol hmu hlm hξ))

/-- **Sharp Petrovskii Ellipticity Threshold for Cauchy-Strain Lamé Elasticity** (`|I| ≥ 2`):
`IsPetrovskiiElliptic (lameStrainTensor lam mu) ↔ mu ≠ 0 ∧ lam + 2 * mu ≠ 0`. -/
theorem isPetrovskiiElliptic_lameStrainTensor_iff [Nontrivial I] (lam mu : ℝ) :
    IsPetrovskiiElliptic (lameStrainTensor (I := I) lam mu) ↔ mu ≠ 0 ∧ lam + 2 * mu ≠ 0 := by
  have heq : IsPetrovskiiElliptic (lameStrainTensor (I := I) lam mu) ↔
      IsPetrovskiiElliptic (lameGradDivTensor (I := I) lam mu) := by
    simp_rw [isPetrovskiiElliptic_iff, acousticSymbol_lameStrainTensor,
      acousticSymbol_lameGradDivTensor]
  rw [heq, isPetrovskiiElliptic_lameGradDivTensor_iff]

/-- **Universal Failure of Strong Ellipticity for the Symmetric Cauchy-Strain Lamé Tensor**
(`|I| ≥ 2`): `¬ IsStronglyElliptic (lameStrainTensor lam mu)`. -/
theorem not_isStronglyElliptic_lameStrainTensor [Nontrivial I] (lam mu : ℝ) :
    ¬ IsStronglyElliptic (lameStrainTensor (I := I) lam mu) := by
  rintro ⟨κ, hκ, hcoer⟩
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
  let e₁ : EuclideanSpace ℝ I := EuclideanSpace.single i₁ 1
  let e₂ : EuclideanSpace ℝ I := EuclideanSpace.single i₂ 1
  let A : Matrix I I ℝ := euclideanOuterProd e₁ e₂ - euclideanOuterProd e₂ e₁
  have hn₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hn₂ : ‖e₂‖ = 1 := by simp [e₂]
  have horth : ⟪e₁, e₂⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := I)).inner_eq_zero hne
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have htr : A.trace = 0 := by simp [A, trace_euclideanOuterProd, horth, horth']
  have hskew : A + Aᵀ = 0 := by ext; simp [A]
  have hCA : lameStrainTensor lam mu A = 0 := by rw [lameStrainTensor_apply, htr, hskew]; simp
  have hnormA : ‖A‖ ^ 2 = 2 := by
    rw [← frobInner_self_eq_norm_sq]
    simp only [A, frobInner_sub_left, frobInner_sub_right, frobInner_euclideanOuterProd,
      real_inner_self_eq_norm_sq, hn₁, hn₂, horth, horth']
    norm_num
  have hle := hcoer A
  rw [hCA, frobInner_zero_right, hnormA] at hle
  linarith

private lemma frobInner_one_right (P : Matrix I I ℝ) :
    frobInner P (1 : Matrix I I ℝ) = P.trace := by
  rw [frobInner_def, Matrix.transpose_one, Matrix.mul_one]

private lemma frobInner_one_self :
    frobInner (1 : Matrix I I ℝ) (1 : Matrix I I ℝ) = (Fintype.card I : ℝ) := by
  rw [frobInner_one_right, Matrix.trace_one, Fintype.card]

/-- **Sharp Strong Ellipticity Characterization for Gradient-Divergence Lamé Elasticity**
(`|I| ≥ 2`): `IsStronglyElliptic (lameGradDivTensor lam mu)` holds if and only if
`0 < mu ∧ 0 < mu + (Fintype.card I : ℝ) * (lam + mu)`. -/
theorem isStronglyElliptic_lameGradDivTensor_iff [Nontrivial I] (lam mu : ℝ) :
    IsStronglyElliptic (lameGradDivTensor (I := I) lam mu) ↔
      0 < mu ∧ 0 < mu + (Fintype.card I : ℝ) * (lam + mu) := by
  let n : ℝ := (Fintype.card I : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le Fintype.one_lt_card)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  constructor
  · rintro ⟨κ, hκ, hcoer⟩
    obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
    let P₁ : Matrix I I ℝ :=
      euclideanOuterProd (EuclideanSpace.single i₁ 1) (EuclideanSpace.single i₂ 1)
    have hP₁_norm : ‖P₁‖ ^ 2 = 1 := by simp [P₁]
    have hP₁_tr : P₁.trace = 0 := by
      rw [trace_euclideanOuterProd]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := I)).inner_eq_zero hne
    have h1 := hcoer P₁
    rw [lameGradDivTensor_apply, hP₁_tr, zero_smul, smul_zero, add_zero, frobInner_smul_right,
      frobInner_self_eq_norm_sq, hP₁_norm] at h1
    have hI := hcoer (1 : Matrix I I ℝ)
    have hI_norm : ‖(1 : Matrix I I ℝ)‖ ^ 2 = n := by
      rw [← frobInner_self_eq_norm_sq, frobInner_one_self]
    rw [lameGradDivTensor_apply, Matrix.trace_one, Fintype.card, frobInner_add_right,
      frobInner_smul_right, frobInner_smul_right, frobInner_smul_right, frobInner_one_self,
      hI_norm] at hI
    change κ * n ≤ mu * n + (lam + mu) * (n * n) at hI
    have hκn : 0 < κ * n := mul_pos hκ hn_pos
    have hsum_n : 0 < (mu + n * (lam + mu)) * n := by linarith
    exact ⟨by linarith, pos_of_mul_pos_left hsum_n hn_pos.le⟩
  · rintro ⟨hmu, hbulk⟩
    let κ : ℝ := min mu (mu + n * (lam + mu))
    refine ⟨κ, lt_min hmu hbulk, fun P ↦ ?_⟩
    let P₀ : Matrix I I ℝ := P - (P.trace / n) • (1 : Matrix I I ℝ)
    have hP₀_nonneg : 0 ≤ frobInner P₀ P₀ := frobInner_self_nonneg P₀
    have horth : frobInner P P = frobInner P₀ P₀ + P.trace ^ 2 / n := by
      simp only [P₀, frobInner_sub_left, frobInner_sub_right, frobInner_smul_left,
        frobInner_smul_right, frobInner_comm (1 : Matrix I I ℝ) P, frobInner_one_right,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card, smul_eq_mul]
      change frobInner P P =
        frobInner P P - P.trace / n * P.trace -
          P.trace / n * (P.trace - P.trace / n * n) + P.trace ^ 2 / n
      field_simp [hn_ne]; ring
    have hDP : frobInner P (lameGradDivTensor lam mu P) =
        mu * frobInner P₀ P₀ + (mu + n * (lam + mu)) * (P.trace ^ 2 / n) := by
      rw [lameGradDivTensor_apply, frobInner_add_right, frobInner_smul_right,
        frobInner_smul_right, frobInner_smul_right, frobInner_one_right, horth]
      field_simp [hn_ne]; ring
    have htr_nonneg : 0 ≤ P.trace ^ 2 / n := div_nonneg (sq_nonneg P.trace) hn_pos.le
    have hκ1 : κ ≤ mu := min_le_left _ _
    have hκ2 : κ ≤ mu + n * (lam + mu) := min_le_right _ _
    rw [← frobInner_self_eq_norm_sq, horth, hDP]
    nlinarith

/-- **Planar Separation Witness**: `lameGradDivTensor (-3 / 2) 1` on `Fin 2` is Legendre–Hadamard
and Petrovskii elliptic, yet not strongly elliptic. -/
theorem lameGradDivTensor_fin_two_legendreHadamard_not_stronglyElliptic :
    IsLegendreHadamard (lameGradDivTensor (I := Fin 2) (-3 / 2) 1) ∧
      IsPetrovskiiElliptic (lameGradDivTensor (I := Fin 2) (-3 / 2) 1) ∧
      ¬ IsStronglyElliptic (lameGradDivTensor (I := Fin 2) (-3 / 2) 1) := by
  have hLH : IsLegendreHadamard (lameGradDivTensor (I := Fin 2) (-3 / 2) 1) := by
    rw [isLegendreHadamard_lameGradDivTensor_iff]; norm_num
  refine ⟨hLH, hLH.isPetrovskiiElliptic, ?_⟩
  rw [isStronglyElliptic_lameGradDivTensor_iff, Fintype.card_fin]; norm_num

/-- **Planar Separation Witness**: `lameGradDivTensor 0 (-1)` on `Fin 2` is Petrovskii elliptic,
yet not Legendre–Hadamard elliptic. -/
theorem lameGradDivTensor_fin_two_petrovskii_not_legendreHadamard :
    IsPetrovskiiElliptic (lameGradDivTensor (I := Fin 2) 0 (-1)) ∧
      ¬ IsLegendreHadamard (lameGradDivTensor (I := Fin 2) 0 (-1)) := by
  rw [isPetrovskiiElliptic_lameGradDivTensor_iff, isLegendreHadamard_lameGradDivTensor_iff]
  norm_num

/-- There exists a strongly elliptic linear map on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isStronglyElliptic_fin_two :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ, IsStronglyElliptic 𝒜 := by
  refine ⟨lameGradDivTensor 0 1, ?_⟩
  rw [isStronglyElliptic_lameGradDivTensor_iff, Fintype.card_fin]; norm_num

/-- There exists a linear map on `Matrix (Fin 2) (Fin 2) ℝ` that is not strongly elliptic. -/
theorem exists_not_isStronglyElliptic_fin_two :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ, ¬ IsStronglyElliptic 𝒜 :=
  ⟨_, lameGradDivTensor_fin_two_legendreHadamard_not_stronglyElliptic.2.2⟩

/-- There exists a Legendre–Hadamard elliptic linear map on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isLegendreHadamard_fin_two :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ, IsLegendreHadamard 𝒜 :=
  ⟨_, lameGradDivTensor_fin_two_legendreHadamard_not_stronglyElliptic.1⟩

/-- There exists a linear map on `Matrix (Fin 2) (Fin 2) ℝ` that is not
Legendre–Hadamard elliptic. -/
theorem exists_not_isLegendreHadamard_fin_two :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ, ¬ IsLegendreHadamard 𝒜 :=
  ⟨_, lameGradDivTensor_fin_two_petrovskii_not_legendreHadamard.2⟩

/-- There exists a Petrovskii elliptic linear map on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isPetrovskiiElliptic_fin_two :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ, IsPetrovskiiElliptic 𝒜 :=
  ⟨_, lameGradDivTensor_fin_two_petrovskii_not_legendreHadamard.1⟩

/-- There exists a linear map on `Matrix (Fin 2) (Fin 2) ℝ` that is not Petrovskii elliptic. -/
theorem exists_not_isPetrovskiiElliptic_fin_two :
    ∃ 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ, ¬ IsPetrovskiiElliptic 𝒜 := by
  refine ⟨lameGradDivTensor 0 0, ?_⟩
  rw [isPetrovskiiElliptic_lameGradDivTensor_iff]; norm_num

end NavierLame

end Matrix
