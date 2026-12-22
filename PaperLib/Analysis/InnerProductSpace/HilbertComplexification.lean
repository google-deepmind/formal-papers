module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Hilbert Space Complexification Extensions

Extensions for the canonical `L²` Hilbert-space complexification
`WithLp 2 (TauCeti.Complexification E)` provided by
`TauCeti.Analysis.InnerProductSpace.Complexification`.

Specifically, this module adds:

- explicit square-root norm formula `WithLp.complexification_norm_eq_sqrt`, `ProperSpace` and
  `Nontrivial` instances on `WithLp 2 (TauCeti.Complexification E)`;
- the physics-convention sesquilinear pairing `WithLp.sesqInner u v = ⟪v, u⟫_ℂ` (linear in the
  first argument and conjugate-linear in the second);
- the isometric real embedding `WithLp.complexificationOfRealLI`, the isometric conjugate-linear
  involution `WithLp.complexificationConjCLE`, the pure-tensor constructor
  `WithLp.complexificationTmulRight`, and the algebraic tensor-product isomorphisms
  `WithLp.complexificationEquivTensorLeft` and `WithLp.complexificationEquivTensorComm`;
- complexifications of real linear isometries (`LinearIsometry.complexifyL2`) and linear isometric
  equivalences (`LinearIsometryEquiv.complexifyL2`);
- coordinate isometry `WithLp.complexificationEquivEuclideanSpace`, complexified orthonormal bases
  `OrthonormalBasis.complexifyL2`, `FiniteDimensional ℂ` instance, complex dimension equality
  `InnerProductSpace.finrank_complexification`, and planar `EuclideanSpace ℝ (Fin 2)` benchmarks.

All results hold strictly under standard Lean axioms.

## Main declarations

- `WithLp.complexification_norm_eq_sqrt`, `WithLp.instComplexificationProperSpace`,
  `WithLp.instComplexificationNontrivial`, `WithLp.instComplexificationFiniteDimensional`:
  square-root norm formula, properness, nontriviality, and complex finite dimensionality on
  `WithLp 2 (TauCeti.Complexification E)`.
- `WithLp.sesqInner`, `WithLp.sesqInner_eq_star_inner`:
  first-argument-linear physics-convention sesquilinear pairing.
- `WithLp.complexificationOfRealLI`, `WithLp.complexificationConjCLE`,
  `WithLp.complexificationTmulRight`, `WithLp.complexificationEquivTensorLeft`,
  `WithLp.complexificationEquivTensorComm`:
  isometric real embedding `x ↦ toLp 2 (ofReal x)`, isometric conjugation involution, and tensor
  isomorphisms with `ℂ ⊗[ℝ] E` and `E ⊗[ℝ] ℂ`.
- `LinearIsometry.complexifyL2`, `LinearIsometryEquiv.complexifyL2`:
  complexification of real linear isometries and isometric equivalences.
- `WithLp.complexificationEquivEuclideanSpace`, `OrthonormalBasis.complexifyL2`,
  `InnerProductSpace.finrank_complexification`, `WithLp.complexification_norm_single_fin2`,
  `WithLp.complexification_inner_isotropic_pair_fin2`,
  `WithLp.finrank_complexification_euclideanSpace_fin2`:
  Euclidean coordinate isometry, complexified orthonormal bases, finite-sum inner-product
  expansions, dimension equality, and planar `Fin 2` benchmarks.

## References

* Adrian P. C. Lim, *An unitary representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using
  surfaces in $\mathbb{R}^4$*, arXiv:2303.00156 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti
open scoped InnerProductSpace TensorProduct

universe u v w

namespace WithLp

/-! ### Square-Root Norm, Properness, Nontriviality, and Sesquilinear Pairing -/

section NormAndMetric

variable {E : Type u}

/-- The `L²` complexification is nontrivial whenever `E` is nontrivial. -/
scoped instance instComplexificationNontrivial [Nontrivial E] :
    Nontrivial (WithLp 2 (Complexification E)) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne E
  ⟨toLp 2 ⟨x, x⟩, toLp 2 ⟨y, x⟩, fun h ↦ hxy (congrArg (fun z ↦ z.ofLp.re) h)⟩

variable [NormedAddCommGroup E]

/-- Explicit square-root norm formula `‖z‖ = √(‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2)` on
`WithLp 2 (Complexification E)`. -/
theorem complexification_norm_eq_sqrt (z : WithLp 2 (Complexification E)) :
    ‖z‖ = √(‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg z), complexification_norm_sq_eq]

/-- Properness of `WithLp 2 (Complexification E)` inherited from `E`. -/
scoped instance instComplexificationProperSpace [ProperSpace E] :
    ProperSpace (WithLp 2 (Complexification E)) := by
  let e : WithLp 2 (Complexification E) ≃ᵢ WithLp 2 (E × E) :=
    { toFun z := toLp 2 (z.ofLp.re, z.ofLp.im)
      invFun p := toLp 2 ⟨p.ofLp.1, p.ofLp.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
        simp only [dist_eq_norm, complexification_norm_eq]
        rfl }
  let hLp : WithLp 2 (E × E) ≃ₜ E × E :=
    { toEquiv := WithLp.equiv 2 (E × E)
      continuous_toFun := (WithLp.prod_lipschitzWith_ofLp 2 E E).continuous
      continuous_invFun := (WithLp.prod_lipschitzWith_toLp 2 E E).continuous }
  let h : WithLp 2 (Complexification E) ≃ₜ E × E := e.toHomeomorph.trans hLp
  exact LipschitzWith.properSpace h.isClosedEmbedding.isProperMap
    ((WithLp.prod_lipschitzWith_ofLp 2 E E).comp e.isometry.lipschitzWith)

end NormAndMetric

section SesqInner

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The physics-convention sesquilinear pairing `sesqInner u v = ⟪v, u⟫_ℂ` on
`WithLp 2 (Complexification E)`, linear in `u` and conjugate-linear in `v`. -/
def sesqInner (u v : WithLp 2 (Complexification E)) : ℂ := ⟪v, u⟫_ℂ

/-- Defining identity `sesqInner u v = ⟪v, u⟫_ℂ`. -/
theorem sesqInner_def (u v : WithLp 2 (Complexification E)) :
    sesqInner u v = ⟪v, u⟫_ℂ := by rfl

/-- `sesqInner u v` equals the complex conjugate `star ⟪u, v⟫_ℂ`. -/
theorem sesqInner_eq_star_inner (u v : WithLp 2 (Complexification E)) :
    sesqInner u v = star ⟪u, v⟫_ℂ := by
  rw [sesqInner_def, RCLike.star_def, inner_conj_symm]

@[simp]
theorem sesqInner_zero_left (v : WithLp 2 (Complexification E)) :
    sesqInner 0 v = 0 := by
  simp [sesqInner_def]

@[simp]
theorem sesqInner_zero_right (u : WithLp 2 (Complexification E)) :
    sesqInner u 0 = 0 := by
  simp [sesqInner_def]

/-- First-argument additivity of `sesqInner`. -/
@[simp]
theorem sesqInner_add_left (u₁ u₂ v : WithLp 2 (Complexification E)) :
    sesqInner (u₁ + u₂) v = sesqInner u₁ v + sesqInner u₂ v := by
  simp [sesqInner_def, inner_add_right]

/-- Second-argument additivity of `sesqInner`. -/
@[simp]
theorem sesqInner_add_right (u v₁ v₂ : WithLp 2 (Complexification E)) :
    sesqInner u (v₁ + v₂) = sesqInner u v₁ + sesqInner u v₂ := by
  simp [sesqInner_def, inner_add_left]

@[simp]
theorem sesqInner_neg_left (u v : WithLp 2 (Complexification E)) :
    sesqInner (-u) v = -sesqInner u v := by
  simp [sesqInner_def]

@[simp]
theorem sesqInner_neg_right (u v : WithLp 2 (Complexification E)) :
    sesqInner u (-v) = -sesqInner u v := by
  simp [sesqInner_def]

@[simp]
theorem sesqInner_sub_left (u₁ u₂ v : WithLp 2 (Complexification E)) :
    sesqInner (u₁ - u₂) v = sesqInner u₁ v - sesqInner u₂ v := by
  simp [sesqInner_def, inner_sub_right]

@[simp]
theorem sesqInner_sub_right (u v₁ v₂ : WithLp 2 (Complexification E)) :
    sesqInner u (v₁ - v₂) = sesqInner u v₁ - sesqInner u v₂ := by
  simp [sesqInner_def, inner_sub_left]

/-- First-argument `ℂ`-linearity of `sesqInner`. -/
@[simp]
theorem sesqInner_smul_left (c : ℂ) (u v : WithLp 2 (Complexification E)) :
    sesqInner (c • u) v = c * sesqInner u v := by
  simp [sesqInner_def, inner_smul_right]

/-- Second-argument conjugate-linearity of `sesqInner`. -/
@[simp]
theorem sesqInner_smul_right (c : ℂ) (u v : WithLp 2 (Complexification E)) :
    sesqInner u (c • v) = star c * sesqInner u v := by
  simp [sesqInner_def, inner_smul_left, RCLike.star_def]

end SesqInner

/-! ### Real Embedding, Conjugation, and Tensor Product Isomorphisms -/

section Embeddings

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical `ℝ`-linear isometric embedding `x ↦ toLp 2 (Complexification.ofReal x)` of `E`
into `WithLp 2 (Complexification E)`. -/
def complexificationOfRealLI : E →ₗᵢ[ℝ] WithLp 2 (Complexification E) where
  toFun x := toLp 2 (Complexification.ofReal x)
  map_add' _ _ := by apply ofLp_injective 2; ext <;> simp
  map_smul' _ _ := by apply ofLp_injective 2; ext <;> simp
  norm_map' := complexification_norm_toLp_ofReal

theorem complexificationOfRealLI_def :
    ⇑(complexificationOfRealLI (E := E)) = fun x ↦ toLp 2 (Complexification.ofReal x) := by rfl

theorem complexificationOfRealLI_apply (x : E) :
    complexificationOfRealLI x = toLp 2 (Complexification.ofReal x) := by rfl

@[simp]
theorem ofLp_complexificationOfRealLI (x : E) :
    (complexificationOfRealLI x).ofLp = Complexification.ofReal x := by rfl

theorem complexificationOfRealLI_re (x : E) :
    (complexificationOfRealLI x).ofLp.re = x := by simp

theorem complexificationOfRealLI_im (x : E) :
    (complexificationOfRealLI x).ofLp.im = 0 := by simp

/-- Multiplying `complexificationOfRealLI y` by `Complex.I` gives zero real component. -/
theorem I_smul_complexificationOfRealLI_re (y : E) :
    (Complex.I • complexificationOfRealLI y).ofLp.re = 0 := by simp

/-- Multiplying `complexificationOfRealLI y` by `Complex.I` places `y` in the imaginary
component. -/
theorem I_smul_complexificationOfRealLI_im (y : E) :
    (Complex.I • complexificationOfRealLI y).ofLp.im = y := by simp

/-- Canonical rectangular decomposition
`z = complexificationOfRealLI z.ofLp.re + Complex.I • complexificationOfRealLI z.ofLp.im`. -/
theorem complexification_eq_ofReal_add_I_smul (z : WithLp 2 (Complexification E)) :
    z = complexificationOfRealLI z.ofLp.re + Complex.I • complexificationOfRealLI z.ofLp.im := by
  apply ofLp_injective 2
  simp [Complexification.re_add_I_smul_im]

/-- Isometric conjugate-linear involution `z ↦ toLp 2 (Complexification.conj E z.ofLp)` on
`WithLp 2 (Complexification E)`. -/
def complexificationConjCLE :
    WithLp 2 (Complexification E) ≃ₗᵢ⋆[ℂ] WithLp 2 (Complexification E) where
  toFun z := toLp 2 (Complexification.conj E z.ofLp)
  invFun z := toLp 2 (Complexification.conj E z.ofLp)
  map_add' _ _ := by apply ofLp_injective 2; simp
  map_smul' _ _ := by apply ofLp_injective 2; simp
  left_inv z := by apply ofLp_injective 2; simp
  right_inv z := by apply ofLp_injective 2; simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq,
      complexification_norm_sq_eq]
    simp

theorem complexificationConjCLE_def :
    ⇑(complexificationConjCLE (E := E)) =
      fun z ↦ toLp 2 (Complexification.conj E z.ofLp) := by rfl

theorem complexificationConjCLE_apply (z : WithLp 2 (Complexification E)) :
    complexificationConjCLE z = toLp 2 (Complexification.conj E z.ofLp) := by rfl

@[simp]
theorem ofLp_complexificationConjCLE (z : WithLp 2 (Complexification E)) :
    (complexificationConjCLE z).ofLp = Complexification.conj E z.ofLp := by rfl

theorem complexificationConjCLE_re (z : WithLp 2 (Complexification E)) :
    (complexificationConjCLE z).ofLp.re = z.ofLp.re := by simp

theorem complexificationConjCLE_im (z : WithLp 2 (Complexification E)) :
    (complexificationConjCLE z).ofLp.im = -z.ofLp.im := by simp

@[simp]
theorem complexificationConjCLE_symm :
    (complexificationConjCLE (E := E)).symm = complexificationConjCLE := by
  ext z
  rfl

@[simp]
theorem complexificationConjCLE_conjCLE (z : WithLp 2 (Complexification E)) :
    complexificationConjCLE (complexificationConjCLE z) = z := by
  apply ofLp_injective 2
  simp

/-- Complex conjugation `complexificationConjCLE` on `WithLp 2 (Complexification E)` is
involutive. -/
theorem complexificationConjCLE_involutive :
    Function.Involutive (complexificationConjCLE (E := E)) :=
  complexificationConjCLE_conjCLE

/-- Complex conjugation fixes the real subspace image `complexificationOfRealLI x`. -/
@[simp]
theorem complexificationConjCLE_ofRealLI (x : E) :
    complexificationConjCLE (complexificationOfRealLI x) = complexificationOfRealLI x := by
  apply ofLp_injective 2
  simp

/-- Right-tensor pure-element constructor `complexificationTmulRight x c =
c • complexificationOfRealLI x`. -/
def complexificationTmulRight (x : E) (c : ℂ) : WithLp 2 (Complexification E) :=
  c • complexificationOfRealLI x

theorem complexificationTmulRight_def (x : E) (c : ℂ) :
    complexificationTmulRight x c = c • complexificationOfRealLI x := by rfl

@[simp]
theorem complexificationTmulRight_re (x : E) (c : ℂ) :
    (complexificationTmulRight x c).ofLp.re = c.re • x := by
  simp [complexificationTmulRight_def]

@[simp]
theorem complexificationTmulRight_im (x : E) (c : ℂ) :
    (complexificationTmulRight x c).ofLp.im = c.im • x := by
  simp [complexificationTmulRight_def]

@[simp]
theorem complexificationTmulRight_zero_left (c : ℂ) :
    complexificationTmulRight (0 : E) c = 0 := by
  simp [complexificationTmulRight_def]

@[simp]
theorem complexificationTmulRight_zero_right (x : E) :
    complexificationTmulRight x 0 = 0 := by
  simp [complexificationTmulRight_def]

@[simp]
theorem complexificationTmulRight_one_right (x : E) :
    complexificationTmulRight x 1 = complexificationOfRealLI x := by
  simp [complexificationTmulRight_def]

theorem complexificationTmulRight_mul_right (x : E) (c₁ c₂ : ℂ) :
    complexificationTmulRight x (c₁ * c₂) = c₁ • complexificationTmulRight x c₂ := by
  rw [complexificationTmulRight_def, complexificationTmulRight_def, mul_smul]

end Embeddings

section Tensors

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Canonical `ℂ`-linear isomorphism `(ℂ ⊗[ℝ] E) ≃ₗ[ℂ] WithLp 2 (Complexification E)`
sending `c ⊗ₜ[ℝ] x ↦ c • toLp 2 (Complexification.ofReal x)`. -/
def complexificationEquivTensorLeft :
    (ℂ ⊗[ℝ] E) ≃ₗ[ℂ] WithLp 2 (Complexification E) :=
  (TauCeti.tensorEquivComplexification E).trans
    (WithLp.linearEquiv 2 ℂ (Complexification E)).symm

theorem complexificationEquivTensorLeft_def :
    complexificationEquivTensorLeft (E := E) =
      (TauCeti.tensorEquivComplexification E).trans
        (WithLp.linearEquiv 2 ℂ (Complexification E)).symm := by rfl

@[simp]
theorem complexificationEquivTensorLeft_tmul (c : ℂ) (x : E) :
    complexificationEquivTensorLeft (c ⊗ₜ[ℝ] x) = c • toLp 2 (Complexification.ofReal x) := by
  apply ofLp_injective 2
  simp [complexificationEquivTensorLeft_def]

@[simp]
theorem complexificationEquivTensorLeft_symm_apply (z : WithLp 2 (Complexification E)) :
    complexificationEquivTensorLeft.symm z =
      (1 : ℂ) ⊗ₜ[ℝ] z.ofLp.re + Complex.I ⊗ₜ[ℝ] z.ofLp.im := by
  simp [complexificationEquivTensorLeft_def]

/-- Canonical `ℝ`-linear isomorphism `(E ⊗[ℝ] ℂ) ≃ₗ[ℝ] WithLp 2 (Complexification E)`
sending `x ⊗ₜ[ℝ] c ↦ c • toLp 2 (Complexification.ofReal x)`. -/
def complexificationEquivTensorComm :
    (E ⊗[ℝ] ℂ) ≃ₗ[ℝ] WithLp 2 (Complexification E) :=
  (TensorProduct.comm ℝ E ℂ).trans (complexificationEquivTensorLeft.restrictScalars ℝ)

theorem complexificationEquivTensorComm_def :
    complexificationEquivTensorComm (E := E) =
      (TensorProduct.comm ℝ E ℂ).trans (complexificationEquivTensorLeft.restrictScalars ℝ) := by
  rfl

@[simp]
theorem complexificationEquivTensorComm_tmul (x : E) (c : ℂ) :
    complexificationEquivTensorComm (x ⊗ₜ[ℝ] c) = c • toLp 2 (Complexification.ofReal x) := by
  simp [complexificationEquivTensorComm_def]

@[simp]
theorem complexificationEquivTensorComm_symm_apply (z : WithLp 2 (Complexification E)) :
    complexificationEquivTensorComm.symm z =
      z.ofLp.re ⊗ₜ[ℝ] (1 : ℂ) + z.ofLp.im ⊗ₜ[ℝ] Complex.I := by
  simp [complexificationEquivTensorComm_def]

/-- Right `ℂ`-multiplicative equivariance of `complexificationEquivTensorComm` on pure tensors. -/
theorem complexificationEquivTensorComm_tmul_mul (x : E) (c₁ c₂ : ℂ) :
    complexificationEquivTensorComm (x ⊗ₜ[ℝ] (c₁ * c₂)) =
      c₁ • complexificationEquivTensorComm (x ⊗ₜ[ℝ] c₂) := by
  simp [mul_smul]

end Tensors

section TensorEmbeddings

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem complexificationEquivTensorLeft_tmul_ofRealLI (c : ℂ) (x : E) :
    complexificationEquivTensorLeft (c ⊗ₜ[ℝ] x) = c • complexificationOfRealLI x := by
  simp [complexificationOfRealLI_apply]

end TensorEmbeddings

section InnerEmbeddings

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `complexificationOfRealLI` intertwines the real and complex inner products. -/
@[simp]
theorem inner_complexificationOfRealLI (x y : E) :
    ⟪complexificationOfRealLI x, complexificationOfRealLI y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  apply Complex.ext <;> simp

/-- `complexificationOfRealLI` intertwines the real inner product with `sesqInner`. -/
@[simp]
theorem sesqInner_complexificationOfRealLI (x y : E) :
    sesqInner (complexificationOfRealLI x) (complexificationOfRealLI y) = (⟪x, y⟫_ℝ : ℂ) := by
  rw [sesqInner_def, inner_complexificationOfRealLI, real_inner_comm]

/-- Complex inner product of complex-scaled real vectors `c₁ • complexificationOfRealLI x` and
`c₂ • complexificationOfRealLI y`. -/
theorem inner_smul_complexificationOfRealLI (c₁ c₂ : ℂ) (x y : E) :
    ⟪c₁ • complexificationOfRealLI x, c₂ • complexificationOfRealLI y⟫_ℂ =
      star c₁ * c₂ * (⟪x, y⟫_ℝ : ℂ) := by
  rw [inner_smul_left, inner_smul_right, inner_complexificationOfRealLI, RCLike.star_def,
    mul_assoc]

/-- Physics-convention sesquilinear pairing of `c₁ • complexificationOfRealLI x` and
`c₂ • complexificationOfRealLI y`. -/
theorem sesqInner_smul_complexificationOfRealLI (c₁ c₂ : ℂ) (x y : E) :
    sesqInner (c₁ • complexificationOfRealLI x) (c₂ • complexificationOfRealLI y) =
      c₁ * star c₂ * (⟪x, y⟫_ℝ : ℂ) := by
  rw [sesqInner_smul_left, sesqInner_smul_right, sesqInner_complexificationOfRealLI, mul_assoc]

/-- Complex conjugation conjugates the complex inner product:
`⟪complexificationConjCLE u, complexificationConjCLE v⟫_ℂ = star ⟪u, v⟫_ℂ`. -/
@[simp]
theorem inner_complexificationConjCLE (u v : WithLp 2 (Complexification E)) :
    ⟪complexificationConjCLE u, complexificationConjCLE v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  apply Complex.ext <;> simp [real_inner_comm v.ofLp.re, real_inner_comm v.ofLp.im]
  ring

/-- Complex conjugation conjugates `sesqInner`:
`sesqInner (complexificationConjCLE u) (complexificationConjCLE v) = star (sesqInner u v)`. -/
@[simp]
theorem sesqInner_complexificationConjCLE (u v : WithLp 2 (Complexification E)) :
    sesqInner (complexificationConjCLE u) (complexificationConjCLE v) = star (sesqInner u v) := by
  rw [sesqInner_def, sesqInner_def, inner_complexificationConjCLE]

/-- General finite-sum expansion of `⟪·, ·⟫_ℂ` on complex linear combinations of real vectors. -/
@[simp]
theorem inner_sum_smul_complexificationOfRealLI {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℂ) (g : κ → ℂ) (v : ι → E) (w : κ → E) :
    ⟪∑ i ∈ s, f i • complexificationOfRealLI (v i),
        ∑ j ∈ t, g j • complexificationOfRealLI (w j)⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ t, star (f i) * g j * (⟪v i, w j⟫_ℝ : ℂ) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact inner_smul_complexificationOfRealLI (f i) (g j) (v i) (w j)

/-- General finite-sum expansion of `sesqInner` on complex linear combinations of real vectors. -/
@[simp]
theorem sesqInner_sum_smul_complexificationOfRealLI {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℂ) (g : κ → ℂ) (v : ι → E) (w : κ → E) :
    sesqInner (∑ i ∈ s, f i • complexificationOfRealLI (v i))
        (∑ j ∈ t, g j • complexificationOfRealLI (w j)) =
      ∑ i ∈ s, ∑ j ∈ t, f i * star (g j) * (⟪v i, w j⟫_ℝ : ℂ) := by
  rw [sesqInner_def, inner_sum_smul_complexificationOfRealLI, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (w j) (v i), mul_comm (star (g j)) (f i)]

end InnerEmbeddings

end WithLp

/-! ### Complexification of Real Linear Isometries and Isometric Equivalences -/

namespace LinearIsometry

open TauCeti

variable {E : Type u} {F : Type v} {G : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Lift a real linear isometry `f : E →ₗᵢ[ℝ] F` to a complex linear isometry
`WithLp 2 (Complexification E) →ₗᵢ[ℂ] WithLp 2 (Complexification F)` acting componentwise. -/
def complexifyL2 (f : E →ₗᵢ[ℝ] F) :
    WithLp 2 (Complexification E) →ₗᵢ[ℂ] WithLp 2 (Complexification F) where
  toFun z := WithLp.toLp 2 ⟨f z.ofLp.re, f z.ofLp.im⟩
  map_add' z w := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c z := by apply WithLp.ofLp_injective 2; ext <;> simp [map_sub, map_add]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    simp [f.norm_map]

theorem complexifyL2_def (f : E →ₗᵢ[ℝ] F) :
    ⇑f.complexifyL2 = fun z ↦ WithLp.toLp 2 ⟨f z.ofLp.re, f z.ofLp.im⟩ := by rfl

theorem complexifyL2_apply (f : E →ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    f.complexifyL2 z = WithLp.toLp 2 ⟨f z.ofLp.re, f z.ofLp.im⟩ := by rfl

@[simp]
theorem ofLp_complexifyL2 (f : E →ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (f.complexifyL2 z).ofLp = ⟨f z.ofLp.re, f z.ofLp.im⟩ := by rfl

theorem complexifyL2_re (f : E →ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (f.complexifyL2 z).ofLp.re = f z.ofLp.re := by rfl

theorem complexifyL2_im (f : E →ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (f.complexifyL2 z).ofLp.im = f z.ofLp.im := by rfl

@[simp]
theorem complexifyL2_ofRealLI (f : E →ₗᵢ[ℝ] F) (x : E) :
    f.complexifyL2 (WithLp.complexificationOfRealLI x) =
      WithLp.complexificationOfRealLI (f x) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

@[simp]
theorem complexifyL2_id :
    (LinearIsometry.id : E →ₗᵢ[ℝ] E).complexifyL2 = LinearIsometry.id := by
  ext z
  rfl

@[simp]
theorem complexifyL2_comp (g : F →ₗᵢ[ℝ] G) (f : E →ₗᵢ[ℝ] F) :
    (g.comp f).complexifyL2 = g.complexifyL2.comp f.complexifyL2 := by
  ext z
  rfl

@[simp]
theorem toContinuousLinearMap_complexifyL2 (f : E →ₗᵢ[ℝ] F) :
    f.complexifyL2.toContinuousLinearMap = f.toContinuousLinearMap.complexifyL2 := by
  ext1 z
  apply WithLp.ofLp_injective 2
  ext <;> simp

end LinearIsometry

namespace LinearIsometryEquiv

open TauCeti

variable {E : Type u} {F : Type v} {G : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Lift a real linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` to a complex linear isometric
equivalence `WithLp 2 (Complexification E) ≃ₗᵢ[ℂ] WithLp 2 (Complexification F)`. -/
def complexifyL2 (e : E ≃ₗᵢ[ℝ] F) :
    WithLp 2 (Complexification E) ≃ₗᵢ[ℂ] WithLp 2 (Complexification F) where
  toFun z := WithLp.toLp 2 ⟨e z.ofLp.re, e z.ofLp.im⟩
  invFun w := WithLp.toLp 2 ⟨e.symm w.ofLp.re, e.symm w.ofLp.im⟩
  map_add' z w := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c z := by apply WithLp.ofLp_injective 2; ext <;> simp [map_sub, map_add]
  left_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp
  right_inv w := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    simp [e.norm_map]

theorem complexifyL2_def (e : E ≃ₗᵢ[ℝ] F) :
    ⇑e.complexifyL2 = fun z ↦ WithLp.toLp 2 ⟨e z.ofLp.re, e z.ofLp.im⟩ := by rfl

theorem complexifyL2_apply (e : E ≃ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    e.complexifyL2 z = WithLp.toLp 2 ⟨e z.ofLp.re, e z.ofLp.im⟩ := by rfl

@[simp]
theorem ofLp_complexifyL2 (e : E ≃ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (e.complexifyL2 z).ofLp = ⟨e z.ofLp.re, e z.ofLp.im⟩ := by rfl

theorem complexifyL2_re (e : E ≃ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (e.complexifyL2 z).ofLp.re = e z.ofLp.re := by rfl

theorem complexifyL2_im (e : E ≃ₗᵢ[ℝ] F) (z : WithLp 2 (Complexification E)) :
    (e.complexifyL2 z).ofLp.im = e z.ofLp.im := by rfl

@[simp]
theorem complexifyL2_ofRealLI (e : E ≃ₗᵢ[ℝ] F) (x : E) :
    e.complexifyL2 (WithLp.complexificationOfRealLI x) =
      WithLp.complexificationOfRealLI (e x) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

@[simp]
theorem complexifyL2_symm (e : E ≃ₗᵢ[ℝ] F) :
    e.complexifyL2.symm = e.symm.complexifyL2 := by
  ext z
  rfl

@[simp]
theorem toLinearIsometry_complexifyL2 (e : E ≃ₗᵢ[ℝ] F) :
    e.complexifyL2.toLinearIsometry = e.toLinearIsometry.complexifyL2 := by
  ext z
  rfl

@[simp]
theorem complexifyL2_refl :
    (LinearIsometryEquiv.refl ℝ E).complexifyL2 = LinearIsometryEquiv.refl ℂ _ := by
  ext z
  rfl

@[simp]
theorem complexifyL2_trans (e : E ≃ₗᵢ[ℝ] F) (e' : F ≃ₗᵢ[ℝ] G) :
    (e.trans e').complexifyL2 = e.complexifyL2.trans e'.complexifyL2 := by
  ext z
  rfl

end LinearIsometryEquiv

/-! ### Coordinate Isometry, Orthonormal Bases, Finite Dimensionality, and Planar Benchmarks -/

namespace WithLp

/-- Canonical `ℂ`-linear isometric equivalence between `WithLp 2 (Complexification
(EuclideanSpace ℝ ι))` and `EuclideanSpace ℂ ι`. -/
def complexificationEquivEuclideanSpace {ι : Type*} [Fintype ι] :
    WithLp 2 (Complexification (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun z := toLp 2 fun i ↦ ((z.ofLp.re i : ℂ) + (z.ofLp.im i : ℂ) * Complex.I)
  invFun w := toLp 2 ⟨toLp 2 fun i ↦ (w i).re, toLp 2 fun i ↦ (w i).im⟩
  map_add' z w := by
    apply ofLp_injective 2
    ext i : 1
    simp only [ofLp_add, Complexification.add_re, Complexification.add_im, PiLp.add_apply,
      Complex.ofReal_add]
    ring
  map_smul' c z := by
    apply ofLp_injective 2
    ext i : 1
    apply Complex.ext <;> [simp; (simp; ring)]
  left_inv z := by
    apply ofLp_injective 2
    ext i <;> simp
  right_inv w := by
    apply ofLp_injective 2
    ext i
    simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      complexification_norm_sq_eq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ofLp_toLp,
      Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs]
    have hre : (((z.ofLp.re i : ℂ) + (z.ofLp.im i : ℂ) * Complex.I)).re = z.ofLp.re i := by simp
    have him : (((z.ofLp.re i : ℂ) + (z.ofLp.im i : ℂ) * Complex.I)).im = z.ofLp.im i := by simp
    rw [hre, him, sq_abs, sq_abs]
    ring

theorem complexificationEquivEuclideanSpace_def {ι : Type*} [Fintype ι] :
    ⇑(complexificationEquivEuclideanSpace (ι := ι)) =
      fun z ↦ toLp 2 fun i ↦ ((z.ofLp.re i : ℂ) + (z.ofLp.im i : ℂ) * Complex.I) := by rfl

@[simp]
theorem complexificationEquivEuclideanSpace_apply {ι : Type*} [Fintype ι]
    (z : WithLp 2 (Complexification (EuclideanSpace ℝ ι))) (i : ι) :
    complexificationEquivEuclideanSpace z i =
      (z.ofLp.re i : ℂ) + (z.ofLp.im i : ℂ) * Complex.I := by rfl

@[simp]
theorem complexificationEquivEuclideanSpace_symm_re {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℂ ι) (i : ι) :
    (complexificationEquivEuclideanSpace.symm w).ofLp.re i = (w i).re := by rfl

@[simp]
theorem complexificationEquivEuclideanSpace_symm_im {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℂ ι) (i : ι) :
    (complexificationEquivEuclideanSpace.symm w).ofLp.im i = (w i).im := by rfl

private def complexificationEquivProdR {E : Type u} [AddCommGroup E] [Module ℝ E] :
    (E × E) ≃ₗ[ℝ] WithLp 2 (Complexification E) where
  toFun p := toLp 2 ⟨p.1, p.2⟩
  invFun z := (z.ofLp.re, z.ofLp.im)
  map_add' _ _ := rfl
  map_smul' r p := by apply ofLp_injective 2; ext <;> simp
  left_inv _ := rfl
  right_inv z := by apply ofLp_injective 2; ext <;> rfl

/-- `WithLp 2 (Complexification E)` is finite-dimensional over `ℂ` whenever `E` is
finite-dimensional over `ℝ`. -/
scoped instance instComplexificationFiniteDimensional {E : Type u} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : FiniteDimensional ℂ (WithLp 2 (Complexification E)) := by
  have hfin : Module.Finite ℝ (WithLp 2 (Complexification E)) :=
    Module.Finite.equiv complexificationEquivProdR
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, top_unique fun z _ ↦ ?_⟩⟩
  have hz : z ∈ Submodule.span ℝ (s : Set (WithLp 2 (Complexification E))) :=
    hs ▸ Submodule.mem_top
  exact (Submodule.span_le (p :=
    (Submodule.span ℂ (s : Set (WithLp 2 (Complexification E)))).restrictScalars ℝ)).mpr
      Submodule.subset_span hz

end WithLp

namespace OrthonormalBasis

open TauCeti

variable {ι : Type*} [Fintype ι] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lift an orthonormal basis `b : OrthonormalBasis ι ℝ E` of a real inner product space to an
orthonormal basis of `WithLp 2 (Complexification E)` over `ℂ` sending
`i ↦ WithLp.complexificationOfRealLI (b i)`. -/
def complexifyL2 (b : OrthonormalBasis ι ℝ E) :
    OrthonormalBasis ι ℂ (WithLp 2 (Complexification E)) :=
  OrthonormalBasis.ofRepr
    (b.repr.complexifyL2.trans WithLp.complexificationEquivEuclideanSpace)

theorem complexifyL2_def (b : OrthonormalBasis ι ℝ E) :
    b.complexifyL2 =
      OrthonormalBasis.ofRepr
        (b.repr.complexifyL2.trans WithLp.complexificationEquivEuclideanSpace) := by rfl

/-- `b.complexifyL2` sends each index `i` to `WithLp.complexificationOfRealLI (b i)`. -/
theorem complexifyL2_apply (b : OrthonormalBasis ι ℝ E) (i : ι) :
    b.complexifyL2 i = WithLp.complexificationOfRealLI (b i) := by
  classical
  simp only [complexifyL2, coe_ofRepr]
  change b.repr.complexifyL2.symm
    (WithLp.complexificationEquivEuclideanSpace.symm (EuclideanSpace.single i (1 : ℂ))) =
      WithLp.complexificationOfRealLI (b i)
  rw [LinearIsometryEquiv.complexifyL2_symm]
  apply WithLp.ofLp_injective 2
  ext
  · simp only [LinearIsometryEquiv.ofLp_complexifyL2, WithLp.ofLp_complexificationOfRealLI,
      Complexification.ofReal_re]
    rw [← b.repr_symm_single i]
    congr 1
    apply WithLp.ofLp_injective 2
    ext j
    by_cases h : j = i <;> simp [PiLp.single_apply, h]
  · simp only [LinearIsometryEquiv.ofLp_complexifyL2, WithLp.ofLp_complexificationOfRealLI,
      Complexification.ofReal_im]
    convert map_zero b.repr.symm
    apply WithLp.ofLp_injective 2
    ext j
    by_cases h : j = i <;> simp [PiLp.single_apply, h]

@[simp]
theorem repr_complexifyL2_apply (b : OrthonormalBasis ι ℝ E)
    (z : WithLp 2 (Complexification E)) (i : ι) :
    b.complexifyL2.repr z i = (b.repr z.ofLp.re i : ℂ) + (b.repr z.ofLp.im i : ℂ) * Complex.I := by
  simp [complexifyL2]

/-- Coordinate inner-product expansion for `⟪·, ·⟫_ℂ` along `b.complexifyL2`. -/
@[simp]
theorem inner_sum_complexifyL2 (b : OrthonormalBasis ι ℝ E) (f g : ι → ℂ) :
    ⟪∑ i, f i • b.complexifyL2 i, ∑ j, g j • b.complexifyL2 j⟫_ℂ =
      ∑ i, star (f i) * g i := by
  classical
  simp_rw [complexifyL2_apply, WithLp.inner_sum_smul_complexificationOfRealLI,
    orthonormal_iff_ite.mp b.orthonormal]
  simp [apply_ite Complex.ofReal]

/-- Coordinate pairing expansion for `WithLp.sesqInner` along `b.complexifyL2`. -/
@[simp]
theorem sesqInner_sum_complexifyL2 (b : OrthonormalBasis ι ℝ E) (f g : ι → ℂ) :
    WithLp.sesqInner (∑ i, f i • b.complexifyL2 i) (∑ j, g j • b.complexifyL2 j) =
      ∑ i, f i * star (g i) := by
  rw [WithLp.sesqInner_def, inner_sum_complexifyL2]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (star (g i)) (f i)

end OrthonormalBasis

namespace InnerProductSpace

/-- The complex dimension of `WithLp 2 (TauCeti.Complexification E)` equals the real dimension of
`E`. -/
theorem finrank_complexification {E : Type u} [AddCommGroup E] [Module ℝ E] :
    Module.finrank ℂ (WithLp 2 (TauCeti.Complexification E)) = Module.finrank ℝ E := by
  have hdim := Module.finrank_tensorProduct (R := ℂ) (S := ℝ) (M := ℂ) (M' := E)
  rw [Module.finrank_self, one_mul] at hdim
  exact (WithLp.complexificationEquivTensorLeft (E := E)).symm.finrank_eq.trans hdim

end InnerProductSpace

namespace WithLp

/-- Planar benchmark: the complex combination `e₀ + i e₁` in `WithLp 2 (Complexification
(EuclideanSpace ℝ (Fin 2)))` has norm `√2`. -/
theorem complexification_norm_single_fin2 :
    ‖complexificationOfRealLI (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        Complex.I • complexificationOfRealLI (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ =
      √2 := by
  rw [complexification_norm_eq_sqrt]
  simp only [ofLp_add, ofLp_smul, ofLp_complexificationOfRealLI, Complexification.add_re,
    Complexification.ofReal_re, Complexification.smul_re, Complex.I_re, zero_smul,
    Complex.I_im, Complexification.ofReal_im, smul_zero, sub_zero, add_zero,
    Complexification.add_im, Complexification.smul_im, one_smul, zero_add, PiLp.norm_single]
  norm_num

/-- Planar benchmark: in `WithLp 2 (Complexification (EuclideanSpace ℝ (Fin 2)))`, the conjugate
isotropic vectors `e₀ + i e₁` and `e₀ - i e₁` are orthogonal over `ℂ` while each has squared
norm `2`. -/
theorem complexification_inner_isotropic_pair_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ⟪complexificationOfRealLI e₀ + Complex.I • complexificationOfRealLI e₁,
        complexificationOfRealLI e₀ - Complex.I • complexificationOfRealLI e₁⟫_ℂ = 0 ∧
      ‖complexificationOfRealLI e₀ + Complex.I • complexificationOfRealLI e₁‖ ^ 2 = 2 := by
  dsimp only
  constructor
  · apply Complex.ext <;>
      simp [EuclideanSpace.inner_single_left]
  · rw [complexification_norm_sq_eq]
    simp only [ofLp_add, ofLp_smul, ofLp_complexificationOfRealLI, Complexification.add_re,
      Complexification.ofReal_re, Complexification.smul_re, Complex.I_re, zero_smul,
      Complex.I_im, Complexification.ofReal_im, smul_zero, sub_zero, add_zero,
      Complexification.add_im, Complexification.smul_im, one_smul, zero_add, PiLp.norm_single]
    norm_num

/-- Planar benchmark: the complex dimension of
`WithLp 2 (Complexification (EuclideanSpace ℝ (Fin 2)))` is `2`. -/
theorem finrank_complexification_euclideanSpace_fin2 :
    Module.finrank ℂ (WithLp 2 (Complexification (EuclideanSpace ℝ (Fin 2)))) = 2 := by
  rw [InnerProductSpace.finrank_complexification, finrank_euclideanSpace_fin]

end WithLp
