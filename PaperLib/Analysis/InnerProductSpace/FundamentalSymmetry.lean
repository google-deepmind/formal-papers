module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.HilbertDimension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Kreĭn Spaces, Fundamental Symmetries, Indices, and Adjoints

This module develops the foundational theory of Kreĭn spaces over `ℂ` on top of Hilbert spaces,
fundamental symmetries (signature operators), and Hilbert dimensions:

- **Signature operators (`ContinuousLinearMap.IsFundamentalSymmetry`)**: self-adjoint involutions
  `J : H →L[𝕜] H` (`J† = J`, `J ∘L J = 1`), positive/negative eigenspaces
  `J.fundamentalPosEigenspace := ker (J - 1)` and `J.fundamentalNegEigenspace := ker (J + 1)`,
  orthogonality `J.fundamentalPosEigenspace ⟂ J.fundamentalNegEigenspace`, orthogonal-complement
  duality `J.fundamentalPosEigenspaceᗮ = J.fundamentalNegEigenspace`, and block-diagonal signature
  operators `blockOp 1 0 0 (-1)` on `L²` sums.
- **Associated Hilbert spaces and Kreĭn spaces (`FundamentalSymmetry.AssociatedHilbertSpace`,
  `FundamentalSymmetry.KreinSpace`)**:
  topological complex vector spaces equipped with a conjugate-symmetric sesquilinear inner
  product represented by `⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ` on an associated
  Hilbert space `A`, canonical constructors (`ofFundamentalSymmetry`, `ofHilbertSpace`,
  `induceOfLinearEquiv`), Hausdorff separation (`t2Space`), nondegeneracy, and invariance of
  closed-subspace Hilbert dimension (`subspaceDim`).
- **Kreĭn indices (`FundamentalSymmetry.KreinSpace.posIndex`,
  `FundamentalSymmetry.KreinSpace.negIndex`)**: positive and negative
  inertia indices defined via `InnerProductSpace.hilbertDim`, proved invariant across all
  associated Hilbert spaces of a Kreĭn space, and evaluated on block direct sums.
- **Kreĭn adjoints and self-adjoint operators (`FundamentalSymmetry.KreinSpace.adjoint`,
  `FundamentalSymmetry.KreinSpace.IsSelfAdjoint`)**:
  characterization `K₂.inner (T x) y = K₁.inner x (K₁.adjoint K₂ T y)`, uniqueness, involution,
  anti-multiplicativity, compatibility with Hilbert adjoints, and congruence invariance
  `K₁.adjoint K₂ X ∘L D ∘L X`.
- **Concrete witness**: an explicit indefinite Kreĭn space of signature `(2, 1)` on
  `WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1))` carrying a non-diagonal
  Kreĭn-self-adjoint operator with both positive and negative quadratic-form values.
-/

@[expose] public noncomputable section

open Cardinal Submodule
open scoped InnerProduct InnerProductSpace

/-! ### Signature operators and fundamental eigenspace decomposition -/

namespace ContinuousLinearMap

section SignatureOperator

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Positive eigenspace `ker (J - 1)` of a continuous linear operator `J`. -/
def fundamentalPosEigenspace (J : H →L[𝕜] H) : Submodule 𝕜 H := LinearMap.ker (J - 1).toLinearMap

/-- Negative eigenspace `ker (J + 1)` of a continuous linear operator `J`. -/
def fundamentalNegEigenspace (J : H →L[𝕜] H) : Submodule 𝕜 H := LinearMap.ker (J + 1).toLinearMap

/-- Definitional characterization of `ContinuousLinearMap.fundamentalPosEigenspace`. -/
theorem fundamentalPosEigenspace_def (J : H →L[𝕜] H) :
    J.fundamentalPosEigenspace = LinearMap.ker (J - 1).toLinearMap := rfl

/-- Definitional characterization of `ContinuousLinearMap.fundamentalNegEigenspace`. -/
theorem fundamentalNegEigenspace_def (J : H →L[𝕜] H) :
    J.fundamentalNegEigenspace = LinearMap.ker (J + 1).toLinearMap := rfl

@[simp, grind =]
theorem mem_fundamentalPosEigenspace {J : H →L[𝕜] H} {x : H} :
    x ∈ J.fundamentalPosEigenspace ↔ J x = x := by
  simp [fundamentalPosEigenspace, sub_eq_zero]

@[simp, grind =]
theorem mem_fundamentalNegEigenspace {J : H →L[𝕜] H} {x : H} :
    x ∈ J.fundamentalNegEigenspace ↔ J x = -x := by
  simp [fundamentalNegEigenspace, add_eq_zero_iff_eq_neg]

/-- The positive eigenspace `ker (J - 1)` is closed. -/
theorem isClosed_fundamentalPosEigenspace (J :
    H →L[𝕜] H) : IsClosed (J.fundamentalPosEigenspace : Set H) :=
  (J - 1).isClosed_ker

/-- The negative eigenspace `ker (J + 1)` is closed. -/
theorem isClosed_fundamentalNegEigenspace (J :
    H →L[𝕜] H) : IsClosed (J.fundamentalNegEigenspace : Set H) :=
  (J + 1).isClosed_ker

/-- Negating an operator swaps its positive and negative eigenspaces. -/
theorem fundamentalPosEigenspace_neg {J : H →L[𝕜] H} :
    (-J).fundamentalPosEigenspace = J.fundamentalNegEigenspace := by
  ext x; simp [neg_eq_iff_eq_neg, eq_comm]

/-- Negating an operator swaps its negative and positive eigenspaces. -/
theorem fundamentalNegEigenspace_neg {J : H →L[𝕜] H} :
    (-J).fundamentalNegEigenspace = J.fundamentalPosEigenspace := by
  ext x; simp [neg_inj]

variable [CompleteSpace H]

/-- A bounded operator `J : H →L[𝕜] H` on a Hilbert space is a signature operator (fundamental
symmetry) if it is self-adjoint (`J† = J`) and involutive (`J ∘L J = 1`). -/
def IsFundamentalSymmetry (J : H →L[𝕜] H) : Prop := IsSelfAdjoint J ∧ J ∘L J = 1

@[grind =]
theorem isFundamentalSymmetry_iff (J : H →L[𝕜] H) :
    J.IsFundamentalSymmetry ↔ IsSelfAdjoint J ∧ J ∘L J = 1 := Iff.rfl

/-- A signature operator equals its Hilbert-space adjoint. -/
theorem IsFundamentalSymmetry.adjoint_eq {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) : J† = J :=
  hJ.1.adjoint_eq

/-- A signature operator squares to the identity operator. -/
@[simp, grind =]
theorem IsFundamentalSymmetry.comp_self {J :
    H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) : J ∘L J = 1 :=
  hJ.2

/-- Applying a signature operator twice recovers the input vector. -/
@[simp, grind =]
theorem IsFundamentalSymmetry.apply_apply {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) (x : H) :
    J (J x) = x := DFunLike.congr_fun hJ.2 x

/-- Every signature operator is unitary: it preserves the Hilbert inner product. -/
@[simp, grind =]
theorem IsFundamentalSymmetry.inner_map_map {J :
    H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) (x y : H) :
    ⟪J x, J y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [← adjoint_inner_right, hJ.adjoint_eq, hJ.apply_apply]

/-- Every signature operator is isometric. -/
@[simp, grind =]
theorem IsFundamentalSymmetry.norm_map {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) (x : H) :
    ‖J x‖ = ‖x‖ := by
  have hsq : ((‖J x‖ ^ 2 : ℝ) : 𝕜) = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast; rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, hJ.inner_map_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_inj.mp hsq)

/-- Every signature operator has unit modulus `|J| = 1`. -/
@[simp, grind =]
theorem IsFundamentalSymmetry.modulus_eq_one {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) :
    J.modulus = 1 := by
  refine (eq_modulus_iff.mpr ⟨isPositive_one, ?_⟩).symm
  rw [hJ.adjoint_eq, hJ.comp_self]; ext; simp

/-- Negating a signature operator yields a signature operator. -/
theorem IsFundamentalSymmetry.neg {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) :
    (-J).IsFundamentalSymmetry := ⟨hJ.1.neg, by simp [hJ.2]⟩

/-- The identity operator on a Hilbert space is a signature operator. -/
theorem isFundamentalSymmetry_one : (1 : H →L[𝕜] H).IsFundamentalSymmetry := by
  refine ⟨isSelfAdjoint_iff'.mpr (ContinuousLinearMap.ext fun y ↦ ?_), by ext; simp⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_left, adjoint_inner_left]; simp

/-- Conjugating a signature operator by a linear isometric equivalence yields a signature
operator. -/
theorem IsFundamentalSymmetry.conjLinearIsometryEquiv {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry)
    (U : H ≃ₗᵢ[𝕜] K) :
    ((U : H →L[𝕜] K) ∘L J ∘L (U.symm : K →L[𝕜] H)).IsFundamentalSymmetry := by
  refine ⟨isSelfAdjoint_iff'.mpr ?_, by ext x; simp [hJ.apply_apply]⟩
  rw [adjoint_comp, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm, hJ.adjoint_eq, comp_assoc]

/-- The diagonal block operator `[[1, 0], [0, -1]]` on `WithLp 2 (E₁ × E₂)` is a signature
operator. -/
theorem isFundamentalSymmetry_blockOp_one_neg_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] :
    (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).IsFundamentalSymmetry := by
  refine ⟨isSelfAdjoint_blockOp_iff.mpr
    ⟨isFundamentalSymmetry_one.1, isFundamentalSymmetry_one.1.neg, by simp⟩, ?_⟩
  simp only [blockOp_comp_blockOp, zero_comp, comp_zero, add_zero, zero_add, neg_comp]
  rw [← blockOp_one]; congr 1; ext; simp

/-- The positive and negative eigenspaces of a signature operator are orthogonal. -/
theorem IsFundamentalSymmetry.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace
    {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) :
        J.fundamentalPosEigenspace ⟂ J.fundamentalNegEigenspace := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  rw [mem_fundamentalPosEigenspace] at hu; rw [mem_fundamentalNegEigenspace] at hv
  have h1 : ⟪u, v⟫_𝕜 = -⟪u, v⟫_𝕜 := by
    calc ⟪u, v⟫_𝕜 = ⟪J u, v⟫_𝕜 := by rw [hu]
      _ = ⟪u, adjoint J v⟫_𝕜 := (adjoint_inner_right J u v).symm
      _ = ⟪u, J v⟫_𝕜 := by rw [hJ.adjoint_eq]
      _ = ⟪u, -v⟫_𝕜 := by rw [hv]
      _ = -⟪u, v⟫_𝕜 := inner_neg_right u v
  exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp h1))).resolve_left two_ne_zero

/-- The positive and negative eigenspaces of a signature operator span the whole Hilbert
space via `x = (1/2) • (x + J x) + (1/2) • (x - J x)`. -/
theorem IsFundamentalSymmetry.sup_fundamentalPosEigenspace_fundamentalNegEigenspace
    {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) :
        J.fundamentalPosEigenspace ⊔ J.fundamentalNegEigenspace = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hpos : ((2 : 𝕜)⁻¹) • (x + J x) ∈ J.fundamentalPosEigenspace := by
    rw [mem_fundamentalPosEigenspace]; simp [map_add, hJ.apply_apply, add_comm]
  have hneg : ((2 : 𝕜)⁻¹) • (x - J x) ∈ J.fundamentalNegEigenspace := by
    rw [mem_fundamentalNegEigenspace]; simp [hJ.apply_apply, sub_eq_add_neg, add_comm]
  have hsum : ((2 : 𝕜)⁻¹) • (x + J x) + ((2 : 𝕜)⁻¹) • (x - J x) = x := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul 𝕜 x, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← hsum]; exact Submodule.add_mem_sup hpos hneg

/-- The orthogonal complement of `J.fundamentalPosEigenspace` is `J.fundamentalNegEigenspace`. -/
theorem IsFundamentalSymmetry.orthogonal_fundamentalPosEigenspace_eq
    {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) :
        J.fundamentalPosEigenspaceᗮ = J.fundamentalNegEigenspace := by
  have hle : J.fundamentalNegEigenspace ≤ J.fundamentalPosEigenspaceᗮ := fun v hv ↦
    (Submodule.mem_orthogonal _ v).mpr fun u hu ↦
      Submodule.isOrtho_iff_inner_eq.mp
          hJ.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace u hu v hv
  refine le_antisymm ?_ hle
  intro y hy
  have htop : y ∈ J.fundamentalPosEigenspace ⊔ J.fundamentalNegEigenspace := by
    rw [hJ.sup_fundamentalPosEigenspace_fundamentalNegEigenspace]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, rfl⟩
  have huperp : u ∈ J.fundamentalPosEigenspaceᗮ := by
    simpa only [add_sub_cancel_right] using J.fundamentalPosEigenspaceᗮ.sub_mem hy (hle hv)
  have hu0 : u = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ u).mp huperp u hu)
  simpa [hu0] using hv

/-- The orthogonal complement of `J.fundamentalNegEigenspace` is `J.fundamentalPosEigenspace`. -/
theorem IsFundamentalSymmetry.orthogonal_fundamentalNegEigenspace_eq
    {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) :
        J.fundamentalNegEigenspaceᗮ = J.fundamentalPosEigenspace := by
  rw [← fundamentalPosEigenspace_neg, hJ.neg.orthogonal_fundamentalPosEigenspace_eq,
    fundamentalNegEigenspace_neg]

/-- The positive and negative eigenspaces of a signature operator are complementary. -/
theorem IsFundamentalSymmetry.isCompl_fundamentalPosEigenspace_fundamentalNegEigenspace
    {J : H →L[𝕜] H} (hJ : J.IsFundamentalSymmetry) : IsCompl J.fundamentalPosEigenspace
      J.fundamentalNegEigenspace :=
  ⟨hJ.orthogonal_fundamentalPosEigenspace_fundamentalNegEigenspace.disjoint,
    codisjoint_iff.mpr hJ.sup_fundamentalPosEigenspace_fundamentalNegEigenspace⟩

/-- In a vector space over a field of characteristic `≠ 2`, `-z = z` implies `z = 0`. -/
lemma eq_zero_of_neg_eq_self {E : Type*} [AddCommGroup E] [Module 𝕜 E] {z : E}
    (hz : -z = z) : z = 0 := by
  have h2 : (2 : 𝕜) • z = 0 := by
    calc (2 : 𝕜) • z = z + z := two_smul 𝕜 z
      _ = -z + z := by nth_rw 1 [← hz]
      _ = 0 := neg_add_cancel z
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The positive eigenspace of `blockOp 1 0 0 (-1)` on `WithLp 2 (E₁ × E₂)` is linearly
isometrically equivalent to `E₁`. -/
def fundamentalPosEigenspaceBlockEquiv (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] :
    E₁ ≃ₗᵢ[𝕜] (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalPosEigenspace where
  toLinearEquiv :=
    { toFun := fun x₁ ↦ ⟨WithLp.toLp 2 (x₁, 0), by simp⟩
      invFun := fun y ↦ y.val.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        have hsnd : -y.val.snd = y.val.snd := by
          simpa using congrArg WithLp.snd (mem_fundamentalPosEigenspace.mp y.property)
        exact Subtype.ext (WithLp.ofLp_injective 2
          (Prod.ext rfl (eq_zero_of_neg_eq_self (𝕜 := 𝕜) hsnd).symm))
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero 0).symm))
      map_smul' := fun c _ ↦
        Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm)) }
  norm_map' := fun x₁ ↦ WithLp.norm_toLp_fst 2 E₁ E₂ x₁

/-- The negative eigenspace of `blockOp 1 0 0 (-1)` on `WithLp 2 (E₁ × E₂)` is linearly
isometrically equivalent to `E₂`. -/
def fundamentalNegEigenspaceBlockEquiv (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] :
    E₂ ≃ₗᵢ[𝕜] (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalNegEigenspace where
  toLinearEquiv :=
    { toFun := fun x₂ ↦ ⟨WithLp.toLp 2 (0, x₂),
        mem_fundamentalNegEigenspace.mpr (WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp)))⟩
      invFun := fun y ↦ y.val.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        have hfst : -y.val.fst = y.val.fst := by
          simpa using congrArg WithLp.fst (mem_fundamentalNegEigenspace.mp y.property).symm
        exact Subtype.ext (WithLp.ofLp_injective 2
          (Prod.ext (eq_zero_of_neg_eq_self (𝕜 := 𝕜) hfst).symm rfl))
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl))
      map_smul' := fun c _ ↦
        Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (smul_zero c).symm rfl)) }
  norm_map' := fun x₂ ↦ WithLp.norm_toLp_snd 2 E₁ E₂ x₂

/-- The Hilbert dimension of the positive eigenspace of `blockOp 1 0 0 (-1)` equals the
Hilbert dimension of the first summand `E₁`. -/
theorem hilbertDim_fundamentalPosEigenspace_blockOp (E₁ E₂ : Type u)
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] :
    let _inst : CompleteSpace
        (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalPosEigenspace :=
      (isClosed_fundamentalPosEigenspace _).completeSpace_coe
    InnerProductSpace.hilbertDim 𝕜
        (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalPosEigenspace =
      InnerProductSpace.hilbertDim 𝕜 E₁ := by
  let _inst : CompleteSpace
      (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalPosEigenspace :=
    (isClosed_fundamentalPosEigenspace _).completeSpace_coe
  exact (fundamentalPosEigenspaceBlockEquiv (𝕜 := 𝕜) E₁ E₂).symm.hilbertDim_eq'

/-- The Hilbert dimension of the negative eigenspace of `blockOp 1 0 0 (-1)` equals the
Hilbert dimension of the second summand `E₂`. -/
theorem hilbertDim_fundamentalNegEigenspace_blockOp (E₁ E₂ : Type u)
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] :
    let _inst : CompleteSpace
        (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalNegEigenspace :=
      (isClosed_fundamentalNegEigenspace _).completeSpace_coe
    InnerProductSpace.hilbertDim 𝕜
        (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalNegEigenspace =
      InnerProductSpace.hilbertDim 𝕜 E₂ := by
  let _inst : CompleteSpace
      (blockOp (1 : E₁ →L[𝕜] E₁) 0 0 (-1 : E₂ →L[𝕜] E₂)).fundamentalNegEigenspace :=
    (isClosed_fundamentalNegEigenspace _).completeSpace_coe
  exact (fundamentalNegEigenspaceBlockEquiv (𝕜 := 𝕜) E₁ E₂).symm.hilbertDim_eq'

end SignatureOperator

end ContinuousLinearMap

/-! ### Associated Hilbert spaces and Kreĭn space structures -/

namespace FundamentalSymmetry

section KreinStructure

universe u v

/-- An associated Hilbert space for a topological complex vector space `H`, bundling a Hilbert
space `Carrier`, a topological linear isomorphism `toCarrier : H ≃L[ℂ] Carrier`, and a
fundamental symmetry `symmetry : Carrier →L[ℂ] Carrier`. -/
structure AssociatedHilbertSpace (H : Type u) [AddCommGroup H] [Module ℂ H]
    [TopologicalSpace H] where
  /-- The underlying Hilbert-space carrier. -/
  Carrier : Type u
  /-- The normed additive commutative group structure on `Carrier`. -/
  [instNormed : NormedAddCommGroup Carrier]
  /-- The complex inner product space structure on `Carrier`. -/
  [instInner : InnerProductSpace ℂ Carrier]
  /-- Completeness of `Carrier`. -/
  [instComplete : CompleteSpace Carrier]
  /-- Topological linear isomorphism identifying `H` with `Carrier`. -/
  toCarrier : H ≃L[ℂ] Carrier
  /-- The fundamental symmetry operator on `Carrier`. -/
  symmetry : Carrier →L[ℂ] Carrier
  /-- Proof that `symmetry` is a signature operator on `Carrier`. -/
  isSignature : symmetry.IsFundamentalSymmetry

attribute [instance] AssociatedHilbertSpace.instNormed AssociatedHilbertSpace.instInner
  AssociatedHilbertSpace.instComplete

/-- A Kreĭn space structure on a topological complex vector space `H`: a conjugate-symmetric
sesquilinear inner product `inner` represented by `⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ`
on at least one associated Hilbert space `A`. -/
structure KreinSpace (H : Type u) [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] where
  /-- The indefinite sesquilinear inner product on `H`, conjugate-linear in the first argument and
  linear in the second argument. -/
  inner : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ
  /-- Conjugate symmetry of the Kreĭn inner product. -/
  conj_symm : ∀ x y : H, starRingEnd ℂ (inner x y) = inner y x
  /-- Existence of an associated Hilbert space and fundamental symmetry representing `inner`. -/
  exists_associatedHilbertSpace :
    ∃ A : AssociatedHilbertSpace H, ∀ x y : H,
      inner x y = ⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ

namespace AssociatedHilbertSpace

variable {H : Type u}

/-- Construct an `AssociatedHilbertSpace H` directly from a Hilbert space `H` and a signature
operator `J : H →L[ℂ] H`. -/
def ofFundamentalSymmetry [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : H →L[ℂ] H) (hJ : J.IsFundamentalSymmetry) : AssociatedHilbertSpace H where
  Carrier := H; toCarrier := ContinuousLinearEquiv.refl ℂ H; symmetry := J; isSignature := hJ

/-- Negating the fundamental symmetry of an associated Hilbert space produces an associated
Hilbert space for the negated Kreĭn form. -/
def neg [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (A : AssociatedHilbertSpace H) : AssociatedHilbertSpace H where
  Carrier := A.Carrier; toCarrier := A.toCarrier; symmetry := -A.symmetry
  isSignature := A.isSignature.neg

@[simp, grind =]
theorem neg_inner_toCarrier [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (A : AssociatedHilbertSpace H) (x y : H) :
    ⟪A.neg.symmetry (A.neg.toCarrier x), A.neg.toCarrier y⟫_ℂ =
      -⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ := inner_neg_left _ _

/-- The Kreĭn space induced on `H` by an associated Hilbert space `A` via
`⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ`. -/
def toKreinSpace [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (A : AssociatedHilbertSpace H) : KreinSpace H where
  inner :=
    { toFun := fun x ↦ (innerSL ℂ (A.symmetry (A.toCarrier x))).toLinearMap ∘ₗ
        A.toCarrier.toLinearMap
      map_add' := fun _ _ ↦ by ext y; simp [map_add]
      map_smul' := fun _ _ ↦ by ext y; simp [map_smul] }
  conj_symm := fun x y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    refine (inner_conj_symm _ _).trans ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, A.isSignature.adjoint_eq]; rfl
  exists_associatedHilbertSpace := ⟨A, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem toKreinSpace_inner_apply [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (A : AssociatedHilbertSpace H) (x y : H) :
    A.toKreinSpace.inner x y = ⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ := rfl

end AssociatedHilbertSpace

namespace KreinSpace

section Constructors

variable {H : Type u}

/-- Construct a `KreinSpace H` from a Hilbert space `H` and a signature operator `J : H →L[ℂ] H`,
with indefinite inner product `⟪J x, y⟫_ℂ`. -/
def ofFundamentalSymmetry [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : H →L[ℂ] H) (hJ : J.IsFundamentalSymmetry) : KreinSpace H :=
  (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ).toKreinSpace

@[simp, grind =]
theorem ofFundamentalSymmetry_inner_apply [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H →L[ℂ] H) (hJ : J.IsFundamentalSymmetry) (x y : H) :
    (ofFundamentalSymmetry J hJ).inner x y = ⟪J x, y⟫_ℂ := rfl

/-- Every complex Hilbert space `H` is canonically a Kreĭn space with fundamental symmetry `1`. -/
def ofHilbertSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : KreinSpace H :=
  ofFundamentalSymmetry 1 ContinuousLinearMap.isFundamentalSymmetry_one

@[simp, grind =]
theorem ofHilbertSpace_inner_apply (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x y : H) : (ofHilbertSpace H).inner x y = ⟪x, y⟫_ℂ := rfl

/-- Negating the inner product of a Kreĭn space yields a Kreĭn space. -/
def neg [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] (K : KreinSpace H) : KreinSpace H where
  inner := -K.inner
  conj_symm := fun x y ↦ by simp [K.conj_symm]
  exists_associatedHilbertSpace := by
    obtain ⟨A, hA⟩ := K.exists_associatedHilbertSpace
    refine ⟨A.neg, fun x y ↦ ?_⟩
    change -(K.inner x y) = _; rw [A.neg_inner_toCarrier, hA]

@[simp, grind =]
theorem neg_inner_apply [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (K : KreinSpace H) (x y : H) : K.neg.inner x y = -K.inner x y := rfl

/-- Transport a Kreĭn space structure along a linear equivalence `e : E ≃ₗ[ℂ] M` by equipping
`M` with the topology induced by `e.symm`. -/
def induceOfLinearEquiv {E M : Type u} [AddCommGroup E] [Module ℂ E] [tE : TopologicalSpace E]
    (K : KreinSpace E) [AddCommGroup M] [Module ℂ M] (e : E ≃ₗ[ℂ] M) :
    let _tM : TopologicalSpace M := TopologicalSpace.induced e.symm tE
    KreinSpace M :=
  let _tM : TopologicalSpace M := TopologicalSpace.induced e.symm tE
  let φ : M ≃L[ℂ] E :=
    { toLinearEquiv := e.symm
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        rw [continuous_induced_rng]
        have hcomp : (⇑e.symm ∘ e.symm.invFun : E → E) = id := funext e.symm_apply_apply
        rw [hcomp]; exact @continuous_id E tE }
  { inner :=
      { toFun := fun x ↦ (K.inner (e.symm x)).comp e.symm.toLinearMap
        map_add' := fun _ _ ↦ by ext y; simp [map_add]
        map_smul' := fun _ _ ↦ by ext y; simp [map_smul] }
    conj_symm := fun x y ↦ K.conj_symm (e.symm x) (e.symm y)
    exists_associatedHilbertSpace := by
      obtain ⟨A, hA⟩ := K.exists_associatedHilbertSpace
      exact ⟨{ Carrier := A.Carrier, toCarrier := φ.trans A.toCarrier,
               symmetry := A.symmetry, isSignature := A.isSignature },
        fun x y ↦ hA (e.symm x) (e.symm y)⟩ }

theorem induceOfLinearEquiv_inner_apply {E M : Type u} [AddCommGroup E] [Module ℂ E]
    [tE : TopologicalSpace E] (K : KreinSpace E) [AddCommGroup M] [Module ℂ M]
    (e : E ≃ₗ[ℂ] M) (x y : M) :
    (let _tM : TopologicalSpace M := TopologicalSpace.induced e.symm tE
     (K.induceOfLinearEquiv e).inner x y) = K.inner (e.symm x) (e.symm y) := rfl

end Constructors

section Properties

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- A chosen associated Hilbert space for a Kreĭn space `K`. -/
def associatedHilbertSpace (K : KreinSpace H) : AssociatedHilbertSpace H :=
  K.exists_associatedHilbertSpace.choose

/-- Definitional equation for `KreinSpace.associatedHilbertSpace`. -/
theorem associatedHilbertSpace_def (K : KreinSpace H) :
    K.associatedHilbertSpace = K.exists_associatedHilbertSpace.choose := rfl

/-- Representation of the Kreĭn inner product via the chosen associated Hilbert space. -/
theorem inner_eq_associatedHilbertSpace (K : KreinSpace H) (x y : H) :
    K.inner x y =
      ⟪K.associatedHilbertSpace.symmetry (K.associatedHilbertSpace.toCarrier x),
        K.associatedHilbertSpace.toCarrier y⟫_ℂ :=
  K.exists_associatedHilbertSpace.choose_spec x y

/-- Every Kreĭn space is Hausdorff (`T2Space`), since it is homeomorphic to a Hilbert space. -/
theorem t2Space (K : KreinSpace H) : T2Space H :=
  T2Space.of_injective_continuous K.associatedHilbertSpace.toCarrier.injective
    K.associatedHilbertSpace.toCarrier.continuous

/-- Left nondegeneracy of a Kreĭn inner product: if `K.inner x y = 0` for all `x`, then `y = 0`. -/
theorem eq_zero_of_forall_inner_eq_zero (K : KreinSpace H) {y : H}
    (h : ∀ x : H, K.inner x y = 0) : y = 0 := by
  let A := K.associatedHilbertSpace
  have hinner : ∀ z : A.Carrier, ⟪z, A.toCarrier y⟫_ℂ = 0 := fun z ↦ by
    have hz := h (A.toCarrier.symm (A.symmetry z))
    rw [K.inner_eq_associatedHilbertSpace] at hz
    simpa [A, A.isSignature.apply_apply] using hz
  exact A.toCarrier.map_eq_zero_iff.mp (inner_self_eq_zero.mp (hinner (A.toCarrier y)))

/-- Right nondegeneracy of a Kreĭn inner product: if `K.inner x y = 0` for all `y`, then `x = 0`. -/
theorem eq_zero_of_forall_inner_right_eq_zero (K : KreinSpace H) {x : H}
    (h : ∀ y : H, K.inner x y = 0) : x = 0 :=
  K.eq_zero_of_forall_inner_eq_zero fun y ↦ by rw [← K.conj_symm, h y, map_zero]

/-- Vector extensionality via the Kreĭn inner product. -/
theorem ext_inner_right (K : KreinSpace H) {y₁ y₂ : H}
    (h : ∀ x : H, K.inner x y₁ = K.inner x y₂) : y₁ = y₂ :=
  sub_eq_zero.mp (K.eq_zero_of_forall_inner_eq_zero fun x ↦ by rw [map_sub, h x, sub_self])

/-- Operator extensionality via the Kreĭn inner product. -/
theorem ext_inner {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (K : KreinSpace H) {A B : E →L[ℂ] H}
    (h : ∀ (x : H) (y : E), K.inner x (A y) = K.inner x (B y)) : A = B := by
  ext y; exact K.ext_inner_right fun x ↦ h x y

private def submoduleMapEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃L[ℂ] E₂) (M : Submodule ℂ E₁) : M ≃L[ℂ] M.map e.toLinearMap where
  toLinearEquiv := e.toLinearEquiv.submoduleMap M
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtypeVal) _

private def submoduleOfEq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M N : Submodule ℂ E) (h : M = N) : M ≃L[ℂ] N where
  toLinearEquiv := LinearEquiv.ofEq M N h
  continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _
  continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _

private def topEquivL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (⊤ : Submodule ℂ E) ≃L[ℂ] E where
  toLinearEquiv := Submodule.topEquiv
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk continuous_id _

/-- The Hilbert dimension of a closed subspace `M` of a Kreĭn space `H`, measured in an
associated Hilbert space. -/
def subspaceDim (K : KreinSpace H) (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    Cardinal.{u} :=
  let _inst : CompleteSpace (M.map K.associatedHilbertSpace.toCarrier.toLinearMap) :=
    (K.associatedHilbertSpace.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  InnerProductSpace.hilbertDim ℂ (M.map K.associatedHilbertSpace.toCarrier.toLinearMap)

/-- `KreinSpace.subspaceDim` is independent of the choice of associated Hilbert space `A`. -/
theorem subspaceDim_eq_hilbertDim_map (K : KreinSpace H) (A : AssociatedHilbertSpace H)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    K.subspaceDim M hM =
      let _inst : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
        (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
      InnerProductSpace.hilbertDim ℂ (M.map A.toCarrier.toLinearMap) := by
  let _inst₁ : CompleteSpace (M.map K.associatedHilbertSpace.toCarrier.toLinearMap) :=
    (K.associatedHilbertSpace.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  let _inst₂ : CompleteSpace (M.map A.toCarrier.toLinearMap) :=
    (A.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  let e : K.associatedHilbertSpace.Carrier ≃L[ℂ] A.Carrier :=
    K.associatedHilbertSpace.toCarrier.symm.trans A.toCarrier
  have hmap : (M.map K.associatedHilbertSpace.toCarrier.toLinearMap).map e.toLinearMap =
      M.map A.toCarrier.toLinearMap := by
    ext z; simp only [Submodule.mem_map]; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by simp [e]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨K.associatedHilbertSpace.toCarrier a, ⟨a, ha, rfl⟩, by simp [e]⟩
  exact ((submoduleMapEquiv e _).trans (submoduleOfEq _ _ hmap)).hilbertDim_eq

/-- Topological linear equivalences preserve `KreinSpace.subspaceDim` across universes. -/
theorem subspaceDim_map_equiv {K' : Type v} [AddCommGroup K'] [Module ℂ K'] [TopologicalSpace K']
    (K₁ : KreinSpace H) (K₂ : KreinSpace K') (X : H ≃L[ℂ] K')
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    Cardinal.lift.{v} (K₁.subspaceDim M hM) =
      Cardinal.lift.{u}
        (K₂.subspaceDim (M.map X.toLinearMap) (X.toHomeomorph.isClosed_image.mpr hM)) := by
  have hM' : IsClosed ((M.map X.toLinearMap : Submodule ℂ K') : Set K') :=
    X.toHomeomorph.isClosed_image.mpr hM
  let _inst₁ : CompleteSpace (M.map K₁.associatedHilbertSpace.toCarrier.toLinearMap) :=
    (K₁.associatedHilbertSpace.toCarrier.toHomeomorph.isClosed_image.mpr hM).completeSpace_coe
  let _inst₂ : CompleteSpace
      ((M.map X.toLinearMap).map K₂.associatedHilbertSpace.toCarrier.toLinearMap) :=
    (K₂.associatedHilbertSpace.toCarrier.toHomeomorph.isClosed_image.mpr hM').completeSpace_coe
  let e : K₁.associatedHilbertSpace.Carrier ≃L[ℂ] K₂.associatedHilbertSpace.Carrier :=
    K₁.associatedHilbertSpace.toCarrier.symm.trans (X.trans K₂.associatedHilbertSpace.toCarrier)
  have hmap : (M.map K₁.associatedHilbertSpace.toCarrier.toLinearMap).map e.toLinearMap =
      (M.map X.toLinearMap).map K₂.associatedHilbertSpace.toCarrier.toLinearMap := by
    ext z; simp only [Submodule.mem_map]; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨X a, ⟨a, ha, rfl⟩, by simp [e]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨K₁.associatedHilbertSpace.toCarrier a, ⟨a, ha, rfl⟩, by simp [e]⟩
  exact ((submoduleMapEquiv e _).trans (submoduleOfEq _ _ hmap)).lift_hilbertDim_eq

/-- Same-universe specialization of `KreinSpace.subspaceDim_map_equiv`. -/
theorem subspaceDim_map_equiv' {K' : Type u} [AddCommGroup K'] [Module ℂ K'] [TopologicalSpace K']
    (K₁ : KreinSpace H) (K₂ : KreinSpace K') (X : H ≃L[ℂ] K')
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    K₁.subspaceDim M hM =
      K₂.subspaceDim (M.map X.toLinearMap) (X.toHomeomorph.isClosed_image.mpr hM) :=
  Cardinal.lift_inj.mp (K₁.subspaceDim_map_equiv K₂ X M hM)

end Properties

/-! ### Kreĭn inertia indices and invariance across associated Hilbert spaces -/

section Indices

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

/-- Positive inertia index `dim₊(H)` of a Kreĭn space `K`, defined as the Hilbert dimension of
the positive eigenspace of the fundamental symmetry in an associated Hilbert space. -/
def posIndex (K : KreinSpace H) : Cardinal.{u} :=
  let _inst : CompleteSpace K.associatedHilbertSpace.symmetry.fundamentalPosEigenspace :=
    K.associatedHilbertSpace.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
  InnerProductSpace.hilbertDim ℂ K.associatedHilbertSpace.symmetry.fundamentalPosEigenspace

/-- Negative inertia index `dim₋(H)` of a Kreĭn space `K`, defined as the Hilbert dimension of
the negative eigenspace of the fundamental symmetry in an associated Hilbert space. -/
def negIndex (K : KreinSpace H) : Cardinal.{u} :=
  let _inst : CompleteSpace K.associatedHilbertSpace.symmetry.fundamentalNegEigenspace :=
    K.associatedHilbertSpace.symmetry.isClosed_fundamentalNegEigenspace.completeSpace_coe
  InnerProductSpace.hilbertDim ℂ K.associatedHilbertSpace.symmetry.fundamentalNegEigenspace

private lemma hilbertDim_fundamentalPosEigenspace_le_of_eq_inner (A₁ A₂ : AssociatedHilbertSpace H)
    (h : ∀ x y : H,
      ⟪A₁.symmetry (A₁.toCarrier x), A₁.toCarrier y⟫_ℂ =
        ⟪A₂.symmetry (A₂.toCarrier x), A₂.toCarrier y⟫_ℂ) :
    let _inst₁ : CompleteSpace A₁.symmetry.fundamentalPosEigenspace :=
      A₁.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
    let _inst₂ : CompleteSpace A₂.symmetry.fundamentalPosEigenspace :=
      A₂.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
    InnerProductSpace.hilbertDim ℂ A₁.symmetry.fundamentalPosEigenspace ≤
      InnerProductSpace.hilbertDim ℂ A₂.symmetry.fundamentalPosEigenspace := by
  let _inst₁ : CompleteSpace A₁.symmetry.fundamentalPosEigenspace :=
    A₁.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
  let _inst₂ : CompleteSpace A₂.symmetry.fundamentalPosEigenspace :=
    A₂.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
  let T : A₁.Carrier ≃L[ℂ] A₂.Carrier := A₁.toCarrier.symm.trans A₂.toCarrier
  let P₂ : A₂.Carrier →L[ℂ] A₂.Carrier :=
    ((2 : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ A₂.Carrier + A₂.symmetry)
  have hP₂_mem : ∀ w : A₂.Carrier, P₂ w ∈ A₂.symmetry.fundamentalPosEigenspace := fun w ↦ by
    rw [ContinuousLinearMap.mem_fundamentalPosEigenspace]
    simp [P₂, map_add, A₂.isSignature.apply_apply, add_comm]
  have hQ₂_mem : ∀ w : A₂.Carrier, w - P₂ w ∈ A₂.symmetry.fundamentalNegEigenspace := fun w ↦ by
    rw [ContinuousLinearMap.mem_fundamentalNegEigenspace]
    have hsub : w - P₂ w = ((2 : ℂ)⁻¹) • (w - A₂.symmetry w) := by
      have h2 : (2 : ℂ) • (w - P₂ w) = w - A₂.symmetry w := by
        simp only [P₂, smul_apply, add_apply, ContinuousLinearMap.id_apply, smul_sub]
        rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul ℂ w]; abel
      rw [← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hsub]; simp [A₂.isSignature.apply_apply, sub_eq_add_neg, add_comm]
  let Φ : A₁.symmetry.fundamentalPosEigenspace →L[ℂ] A₂.symmetry.fundamentalPosEigenspace :=
    { toLinearMap :=
        { toFun := fun u ↦ ⟨P₂ (T u.val), hP₂_mem (T u.val)⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      cont := Continuous.subtype_mk
        (P₂.continuous.comp (T.continuous.comp continuous_subtypeVal)) _ }
  refine Φ.hilbertDim_le_of_injective' fun u₁ u₂ hu ↦ ?_
  suffices hzero : u₁ - u₂ = 0 from sub_eq_zero.mp hzero
  set u := u₁ - u₂
  have hΦu : P₂ (T u.val) = 0 := congrArg Subtype.val (by rw [map_sub, hu, sub_self] : Φ u = 0)
  have hTu_symm : A₂.symmetry (T u.val) = -T u.val :=
    ContinuousLinearMap.mem_fundamentalNegEigenspace.mp (by simpa [hΦu] using hQ₂_mem (T u.val))
  have hinner_eq : ⟪u.val, u.val⟫_ℂ = ⟪A₂.symmetry (T u.val), T u.val⟫_ℂ := by
    have h0 := h (A₁.toCarrier.symm u.val) (A₁.toCarrier.symm u.val)
    rw [A₁.toCarrier.apply_symm_apply, ContinuousLinearMap.mem_fundamentalPosEigenspace.mp
        u.property] at h0
    exact h0
  rw [hTu_symm, inner_neg_left] at hinner_eq
  have hsq : RCLike.ofReal (‖u.val‖ ^ 2 + ‖T u.val‖ ^ 2) = (0 : ℂ) := by
    rw [RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow,
      ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    exact eq_neg_iff_add_eq_zero.mp hinner_eq
  have hsum : ‖u.val‖ ^ 2 + ‖T u.val‖ ^ 2 = 0 := RCLike.ofReal_eq_zero.mp hsq
  exact Subtype.ext (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u.val‖, sq_nonneg ‖T u.val‖])))

/-- Invariance of `KreinSpace.posIndex` across all associated Hilbert spaces of `K`. -/
theorem posIndex_eq_hilbertDim_fundamentalPosEigenspace (K :
    KreinSpace H) (A : AssociatedHilbertSpace H)
    (hA : ∀ x y : H, K.inner x y = ⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ) :
    K.posIndex =
      let _inst : CompleteSpace A.symmetry.fundamentalPosEigenspace :=
        A.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
      InnerProductSpace.hilbertDim ℂ A.symmetry.fundamentalPosEigenspace := by
  have heq : ∀ x y : H,
      ⟪K.associatedHilbertSpace.symmetry (K.associatedHilbertSpace.toCarrier x),
        K.associatedHilbertSpace.toCarrier y⟫_ℂ =
        ⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ := fun x y ↦
    (K.inner_eq_associatedHilbertSpace x y).symm.trans (hA x y)
  exact le_antisymm
    (hilbertDim_fundamentalPosEigenspace_le_of_eq_inner K.associatedHilbertSpace A heq)
    (hilbertDim_fundamentalPosEigenspace_le_of_eq_inner A K.associatedHilbertSpace fun x y ↦
        (heq x y).symm)

/-- Invariance of `KreinSpace.negIndex` across all associated Hilbert spaces of `K`. -/
theorem negIndex_eq_hilbertDim_fundamentalNegEigenspace (K :
    KreinSpace H) (A : AssociatedHilbertSpace H)
    (hA : ∀ x y : H, K.inner x y = ⟪A.symmetry (A.toCarrier x), A.toCarrier y⟫_ℂ) :
    K.negIndex =
      let _inst : CompleteSpace A.symmetry.fundamentalNegEigenspace :=
        A.symmetry.isClosed_fundamentalNegEigenspace.completeSpace_coe
      InnerProductSpace.hilbertDim ℂ A.symmetry.fundamentalNegEigenspace := by
  let _instNegK : CompleteSpace K.associatedHilbertSpace.symmetry.fundamentalNegEigenspace :=
    K.associatedHilbertSpace.symmetry.isClosed_fundamentalNegEigenspace.completeSpace_coe
  let _instNegA : CompleteSpace A.symmetry.fundamentalNegEigenspace :=
    A.symmetry.isClosed_fundamentalNegEigenspace.completeSpace_coe
  let _instPosK : CompleteSpace (-K.associatedHilbertSpace.symmetry).fundamentalPosEigenspace :=
    (-K.associatedHilbertSpace.symmetry).isClosed_fundamentalPosEigenspace.completeSpace_coe
  let _instPosA : CompleteSpace (-A.symmetry).fundamentalPosEigenspace :=
    (-A.symmetry).isClosed_fundamentalPosEigenspace.completeSpace_coe
  have heq : ∀ x y : H,
      ⟪K.associatedHilbertSpace.neg.symmetry (K.associatedHilbertSpace.neg.toCarrier x),
        K.associatedHilbertSpace.neg.toCarrier y⟫_ℂ =
        ⟪A.neg.symmetry (A.neg.toCarrier x), A.neg.toCarrier y⟫_ℂ := fun x y ↦ by
    rw [K.associatedHilbertSpace.neg_inner_toCarrier, A.neg_inner_toCarrier, neg_inj,
      ← K.inner_eq_associatedHilbertSpace, ← hA]
  have hpos := le_antisymm
    (hilbertDim_fundamentalPosEigenspace_le_of_eq_inner K.associatedHilbertSpace.neg A.neg heq)
    (hilbertDim_fundamentalPosEigenspace_le_of_eq_inner A.neg K.associatedHilbertSpace.neg
      fun x y ↦ (heq x y).symm)
  let e₁ := submoduleOfEq K.associatedHilbertSpace.symmetry.fundamentalNegEigenspace
    (-K.associatedHilbertSpace.symmetry).fundamentalPosEigenspace
      ContinuousLinearMap.fundamentalPosEigenspace_neg.symm
  let e₂ := submoduleOfEq (-A.symmetry).fundamentalPosEigenspace A.symmetry.fundamentalNegEigenspace
    ContinuousLinearMap.fundamentalPosEigenspace_neg
  exact e₁.hilbertDim_eq.trans (hpos.trans e₂.hilbertDim_eq)

/-- Positive index of `KreinSpace.ofFundamentalSymmetry J hJ`. -/
theorem posIndex_ofFundamentalSymmetry {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (J : E →L[ℂ] E) (hJ : J.IsFundamentalSymmetry) :
    (ofFundamentalSymmetry J hJ).posIndex =
      let _inst : CompleteSpace J.fundamentalPosEigenspace :=
          J.isClosed_fundamentalPosEigenspace.completeSpace_coe
      InnerProductSpace.hilbertDim ℂ J.fundamentalPosEigenspace :=
  (ofFundamentalSymmetry J hJ).posIndex_eq_hilbertDim_fundamentalPosEigenspace
    (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ) (fun _ _ ↦ rfl)

/-- Negative index of `KreinSpace.ofFundamentalSymmetry J hJ`. -/
theorem negIndex_ofFundamentalSymmetry {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (J : E →L[ℂ] E) (hJ : J.IsFundamentalSymmetry) :
    (ofFundamentalSymmetry J hJ).negIndex =
      let _inst : CompleteSpace J.fundamentalNegEigenspace :=
          J.isClosed_fundamentalNegEigenspace.completeSpace_coe
      InnerProductSpace.hilbertDim ℂ J.fundamentalNegEigenspace :=
  (ofFundamentalSymmetry J hJ).negIndex_eq_hilbertDim_fundamentalNegEigenspace
    (AssociatedHilbertSpace.ofFundamentalSymmetry J hJ) (fun _ _ ↦ rfl)

/-- Positive index of a Hilbert space viewed as a Kreĭn space equals its Hilbert dimension. -/
theorem posIndex_ofHilbertSpace (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    (ofHilbertSpace E).posIndex = InnerProductSpace.hilbertDim ℂ E := by
  rw [ofHilbertSpace, posIndex_ofFundamentalSymmetry]
  let _inst : CompleteSpace (1 : E →L[ℂ] E).fundamentalPosEigenspace :=
    (1 : E →L[ℂ] E).isClosed_fundamentalPosEigenspace.completeSpace_coe
  have htop : (1 : E →L[ℂ] E).fundamentalPosEigenspace = ⊤ := by ext x; simp
  exact ((submoduleOfEq _ _ htop).trans (topEquivL E)).hilbertDim_eq

/-- Negative index of a Hilbert space viewed as a Kreĭn space is `0`. -/
theorem negIndex_ofHilbertSpace (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : (ofHilbertSpace E).negIndex = 0 := by
  rw [ofHilbertSpace, negIndex_ofFundamentalSymmetry]
  let _inst : CompleteSpace (1 : E →L[ℂ] E).fundamentalNegEigenspace :=
    (1 : E →L[ℂ] E).isClosed_fundamentalNegEigenspace.completeSpace_coe
  have hbot : (1 : E →L[ℂ] E).fundamentalNegEigenspace = ⊥ := by
    ext x; simp only [ContinuousLinearMap.mem_fundamentalNegEigenspace, one_apply_eq_self,
      Submodule.mem_bot]
    exact ⟨fun hx ↦ ContinuousLinearMap.eq_zero_of_neg_eq_self (𝕜 := ℂ) hx.symm,
      fun hx ↦ by simp [hx]⟩
  let b := (exists_hilbertBasis ℂ (1 : E →L[ℂ] E).fundamentalNegEigenspace).choose_spec.choose
  have hemp : IsEmpty (exists_hilbertBasis ℂ (1 : E →L[ℂ] E).fundamentalNegEigenspace).choose :=
      ⟨fun i ↦ by
    have hmem : (b i).val ∈ (⊥ : Submodule ℂ E) := hbot ▸ (b i).property
    rw [Submodule.mem_bot] at hmem
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    simp [hmem] at hnorm⟩
  rw [InnerProductSpace.hilbertDim_def, Cardinal.mk_eq_zero]

/-- On `WithLp 2 (E₁ × E₂)` with `J = blockOp 1 0 0 (-1)`, the positive inertia index equals
`hilbertDim ℂ E₁`. -/
theorem posIndex_blockOp_one_neg_one (E₁ E₂ : Type u)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] :
    (ofFundamentalSymmetry
      (ContinuousLinearMap.blockOp (1 : E₁ →L[ℂ] E₁) 0 0 (-1 : E₂ →L[ℂ] E₂))
      ContinuousLinearMap.isFundamentalSymmetry_blockOp_one_neg_one).posIndex =
        InnerProductSpace.hilbertDim ℂ E₁ :=
  (posIndex_ofFundamentalSymmetry _ _).trans
    (ContinuousLinearMap.hilbertDim_fundamentalPosEigenspace_blockOp (𝕜 := ℂ) E₁ E₂)

/-- On `WithLp 2 (E₁ × E₂)` with `J = blockOp 1 0 0 (-1)`, the negative inertia index equals
`hilbertDim ℂ E₂`. -/
theorem negIndex_blockOp_one_neg_one (E₁ E₂ : Type u)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] :
    (ofFundamentalSymmetry
      (ContinuousLinearMap.blockOp (1 : E₁ →L[ℂ] E₁) 0 0 (-1 : E₂ →L[ℂ] E₂))
      ContinuousLinearMap.isFundamentalSymmetry_blockOp_one_neg_one).negIndex =
        InnerProductSpace.hilbertDim ℂ E₂ :=
  (negIndex_ofFundamentalSymmetry _ _).trans
    (ContinuousLinearMap.hilbertDim_fundamentalNegEigenspace_blockOp (𝕜 := ℂ) E₁ E₂)

/-- The positive and negative inertia indices of a Kreĭn space sum to the total closed-subspace
dimension `K.subspaceDim ⊤ isClosed_univ`. -/
theorem posIndex_add_negIndex (K : KreinSpace H) :
    K.posIndex + K.negIndex = K.subspaceDim ⊤ isClosed_univ := by
  let A := K.associatedHilbertSpace
  let _instPos : CompleteSpace A.symmetry.fundamentalPosEigenspace :=
    A.symmetry.isClosed_fundamentalPosEigenspace.completeSpace_coe
  let _instNeg : CompleteSpace A.symmetry.fundamentalNegEigenspace :=
    A.symmetry.isClosed_fundamentalNegEigenspace.completeSpace_coe
  let _instTop : CompleteSpace ((⊤ : Submodule ℂ H).map A.toCarrier.toLinearMap) :=
    (A.toCarrier.toHomeomorph.isClosed_image.mpr isClosed_univ).completeSpace_coe
  let eOrth := submoduleOfEq A.symmetry.fundamentalPosEigenspaceᗮ
    A.symmetry.fundamentalNegEigenspace
    A.isSignature.orthogonal_fundamentalPosEigenspace_eq
  have hsum : InnerProductSpace.hilbertDim ℂ A.symmetry.fundamentalPosEigenspace +
      InnerProductSpace.hilbertDim ℂ A.symmetry.fundamentalNegEigenspace =
        InnerProductSpace.hilbertDim ℂ A.Carrier :=
    (congrArg (InnerProductSpace.hilbertDim ℂ A.symmetry.fundamentalPosEigenspace + ·)
      eOrth.hilbertDim_eq.symm).trans A.symmetry.fundamentalPosEigenspace.hilbertDim_add_orthogonal
  have htop : (⊤ : Submodule ℂ H).map A.toCarrier.toLinearMap = ⊤ :=
    Submodule.map_top _ |>.trans (LinearEquiv.range A.toCarrier.toLinearEquiv)
  exact hsum.trans ((submoduleOfEq _ _ htop).trans (topEquivL A.Carrier)).hilbertDim_eq.symm

end Indices

/-! ### Kreĭn adjoints and Kreĭn self-adjoint operators -/

section Adjoint

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
variable {K : Type v} [AddCommGroup K] [Module ℂ K] [TopologicalSpace K]

/-- The Kreĭn adjoint `T^{[*]} : K →L[ℂ] H` of a continuous linear operator `T : H →L[ℂ] K`
between Kreĭn spaces `(H, K₁)` and `(K, K₂)`, uniquely characterized by
`K₂.inner (T x) y = K₁.inner x (K₁.adjoint K₂ T y)`. -/
def adjoint (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T : H →L[ℂ] K) : K →L[ℂ] H :=
  let A₁ := K₁.associatedHilbertSpace; let A₂ := K₂.associatedHilbertSpace
  let S : A₁.Carrier →L[ℂ] A₂.Carrier :=
    (A₂.toCarrier : K →L[ℂ] A₂.Carrier) ∘L T ∘L (A₁.toCarrier.symm : A₁.Carrier →L[ℂ] H)
  (A₁.toCarrier.symm : A₁.Carrier →L[ℂ] H) ∘L A₁.symmetry ∘L S† ∘L A₂.symmetry ∘L
    (A₂.toCarrier : K →L[ℂ] A₂.Carrier)

/-- Fundamental defining identity of the Kreĭn adjoint:
`K₂.inner (T x) y = K₁.inner x (K₁.adjoint K₂ T y)`. -/
theorem inner_apply_left (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T : H →L[ℂ] K)
    (x : H) (y : K) : K₂.inner (T x) y = K₁.inner x (K₁.adjoint K₂ T y) := by
  let A₁ := K₁.associatedHilbertSpace; let A₂ := K₂.associatedHilbertSpace
  let S : A₁.Carrier →L[ℂ] A₂.Carrier :=
    (A₂.toCarrier : K →L[ℂ] A₂.Carrier) ∘L T ∘L (A₁.toCarrier.symm : A₁.Carrier →L[ℂ] H)
  rw [K₁.inner_eq_associatedHilbertSpace, K₂.inner_eq_associatedHilbertSpace]
  dsimp only [adjoint, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [A₁.toCarrier.apply_symm_apply, A₁.isSignature.inner_map_map,
    ContinuousLinearMap.adjoint_inner_right]
  have hS : S (A₁.toCarrier x) = A₂.toCarrier (T x) := by simp [S]
  rw [hS, ← ContinuousLinearMap.adjoint_inner_right, A₂.isSignature.adjoint_eq]

/-- Symmetric form of `KreinSpace.inner_apply_left`. -/
theorem inner_apply_right (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T : H →L[ℂ] K)
    (x : H) (y : K) : K₁.inner x (K₁.adjoint K₂ T y) = K₂.inner (T x) y :=
  (K₁.inner_apply_left K₂ T x y).symm

/-- Left-hand pairing identity for the Kreĭn adjoint:
`K₂.inner (K₂.adjoint K₁ S x) y = K₁.inner x (S y)`. -/
theorem adjoint_inner_left (K₁ : KreinSpace H) (K₂ : KreinSpace K) (S : K →L[ℂ] H)
    (x : H) (y : K) : K₂.inner (K₂.adjoint K₁ S x) y = K₁.inner x (S y) := by
  rw [← K₂.conj_symm, ← K₂.inner_apply_left, K₁.conj_symm]

/-- Right-hand pairing identity for the Kreĭn adjoint:
`K₁.inner x (S y) = K₂.inner (K₂.adjoint K₁ S x) y`. -/
theorem adjoint_inner_right (K₁ : KreinSpace H) (K₂ : KreinSpace K) (S : K →L[ℂ] H)
    (x : H) (y : K) : K₁.inner x (S y) = K₂.inner (K₂.adjoint K₁ S x) y :=
  (K₁.adjoint_inner_left K₂ S x y).symm

/-- Uniqueness of the Kreĭn adjoint. -/
theorem eq_adjoint_of_inner_eq (K₁ : KreinSpace H) (K₂ : KreinSpace K)
    (T : H →L[ℂ] K) (U : K →L[ℂ] H)
    (h : ∀ (x : H) (y : K), K₂.inner (T x) y = K₁.inner x (U y)) : K₁.adjoint K₂ T = U :=
  K₁.ext_inner fun x y ↦ (K₁.inner_apply_left K₂ T x y).symm.trans (h x y)

/-- Characterization of equality with the Kreĭn adjoint. -/
theorem eq_adjoint_iff (K₁ : KreinSpace H) (K₂ : KreinSpace K)
    (T : H →L[ℂ] K) (U : K →L[ℂ] H) :
    K₁.adjoint K₂ T = U ↔ ∀ (x : H) (y : K), K₂.inner (T x) y = K₁.inner x (U y) :=
  ⟨by rintro rfl; exact K₁.inner_apply_left K₂ T, K₁.eq_adjoint_of_inner_eq K₂ T U⟩

/-- Taking the Kreĭn adjoint twice recovers the original operator. -/
@[simp, grind =]
theorem adjoint_adjoint (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T : H →L[ℂ] K) :
    K₂.adjoint K₁ (K₁.adjoint K₂ T) = T :=
  K₂.eq_adjoint_of_inner_eq K₁ _ T fun y x ↦ K₂.adjoint_inner_left K₁ T y x

/-- The Kreĭn adjoint reverses operator composition. -/
theorem adjoint_comp {L : Type*} [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
    (K₁ : KreinSpace H) (K₂ : KreinSpace K) (K₃ : KreinSpace L)
    (T : H →L[ℂ] K) (U : K →L[ℂ] L) :
    K₁.adjoint K₃ (U ∘L T) = K₁.adjoint K₂ T ∘L K₂.adjoint K₃ U :=
  K₁.eq_adjoint_of_inner_eq K₃ _ _ fun _ _ ↦ by simp [K₂.inner_apply_left, K₁.inner_apply_left]

/-- The Kreĭn adjoint of the identity operator is the identity operator. -/
@[simp, grind =]
theorem adjoint_id (K₁ : KreinSpace H) :
    K₁.adjoint K₁ (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ H :=
  K₁.eq_adjoint_of_inner_eq K₁ _ _ fun _ _ ↦ rfl

@[simp, grind =]
theorem adjoint_one (K₁ : KreinSpace H) : K₁.adjoint K₁ 1 = 1 := K₁.adjoint_id

@[simp, grind =]
theorem adjoint_zero (K₁ : KreinSpace H) (K₂ : KreinSpace K) :
    K₁.adjoint K₂ (0 : H →L[ℂ] K) = 0 :=
  K₁.eq_adjoint_of_inner_eq K₂ _ _ fun _ _ ↦ by simp

@[simp, grind =]
theorem adjoint_add [IsTopologicalAddGroup H] [IsTopologicalAddGroup K]
    (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T₁ T₂ : H →L[ℂ] K) :
    K₁.adjoint K₂ (T₁ + T₂) = K₁.adjoint K₂ T₁ + K₁.adjoint K₂ T₂ :=
  K₁.eq_adjoint_of_inner_eq K₂ _ _ fun _ _ ↦ by simp [K₁.inner_apply_left, map_add]

@[simp, grind =]
theorem adjoint_neg [IsTopologicalAddGroup H] [IsTopologicalAddGroup K]
    (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T : H →L[ℂ] K) :
    K₁.adjoint K₂ (-T) = -(K₁.adjoint K₂ T) :=
  K₁.eq_adjoint_of_inner_eq K₂ _ _ fun _ _ ↦ by simp [K₁.inner_apply_left]

@[simp, grind =]
theorem adjoint_sub [IsTopologicalAddGroup H] [IsTopologicalAddGroup K]
    (K₁ : KreinSpace H) (K₂ : KreinSpace K) (T₁ T₂ : H →L[ℂ] K) :
    K₁.adjoint K₂ (T₁ - T₂) = K₁.adjoint K₂ T₁ - K₁.adjoint K₂ T₂ :=
  K₁.eq_adjoint_of_inner_eq K₂ _ _ fun _ _ ↦ by simp [K₁.inner_apply_left, map_sub]

@[simp, grind =]
theorem adjoint_smul [ContinuousSMul ℂ H] [ContinuousSMul ℂ K]
    (K₁ : KreinSpace H) (K₂ : KreinSpace K) (c : ℂ) (T : H →L[ℂ] K) :
    K₁.adjoint K₂ (c • T) = starRingEnd ℂ c • K₁.adjoint K₂ T :=
  K₁.eq_adjoint_of_inner_eq K₂ _ _ fun _ _ ↦ by simp [K₁.inner_apply_left]

/-- Left-inverse law for the Kreĭn adjoint of a topological linear equivalence `X : H ≃L[ℂ] K`. -/
@[simp, grind =]
theorem adjoint_comp_adjoint_symm (K₁ : KreinSpace H) (K₂ : KreinSpace K) (X : H ≃L[ℂ] K) :
    K₁.adjoint K₂ (X : H →L[ℂ] K) ∘L K₂.adjoint K₁ (X.symm : K →L[ℂ] H) = 1 := by
  rw [← K₁.adjoint_comp K₂ K₁, ContinuousLinearEquiv.comp_coe,
    ContinuousLinearEquiv.self_trans_symm, ContinuousLinearEquiv.coe_refl, K₁.adjoint_id]; rfl

/-- Right-inverse law for the Kreĭn adjoint of a topological linear equivalence `X : H ≃L[ℂ] K`. -/
@[simp, grind =]
theorem adjoint_symm_comp_adjoint (K₁ : KreinSpace H) (K₂ : KreinSpace K) (X : H ≃L[ℂ] K) :
    K₂.adjoint K₁ (X.symm : K →L[ℂ] H) ∘L K₁.adjoint K₂ (X : H →L[ℂ] K) = 1 := by
  rw [← K₂.adjoint_comp K₁ K₂, ContinuousLinearEquiv.comp_coe,
    ContinuousLinearEquiv.symm_trans_self, ContinuousLinearEquiv.coe_refl, K₂.adjoint_id]; rfl

/-- The Kreĭn adjoint of a topological linear equivalence `X : H ≃L[ℂ] K` bundled as a
topological linear equivalence `K ≃L[ℂ] H`. -/
def adjointEquiv (K₁ : KreinSpace H) (K₂ : KreinSpace K) (X : H ≃L[ℂ] K) : K ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (K₁.adjoint K₂ (X : H →L[ℂ] K)) (K₂.adjoint K₁ (X.symm : K →L[ℂ] H))
    (K₁.adjoint_comp_adjoint_symm K₂ X)
    (K₁.adjoint_symm_comp_adjoint K₂ X)

@[simp, grind =]
theorem coe_adjointEquiv (K₁ : KreinSpace H) (K₂ : KreinSpace K) (X : H ≃L[ℂ] K) :
    (K₁.adjointEquiv K₂ X : K →L[ℂ] H) = K₁.adjoint K₂ (X : H →L[ℂ] K) := rfl

@[simp, grind =]
theorem symm_adjointEquiv (K₁ : KreinSpace H) (K₂ : KreinSpace K) (X : H ≃L[ℂ] K) :
    (K₁.adjointEquiv K₂ X).symm = K₂.adjointEquiv K₁ X.symm := rfl

/-- Explicit formula `J₁ ∘L T† ∘L J₂` for the Kreĭn adjoint between signature-operator Kreĭn
spaces. -/
theorem adjoint_ofFundamentalSymmetry {E₁ : Type u} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] {E₂ : Type v} [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (J₁ : E₁ →L[ℂ] E₁) (hJ₁ : J₁.IsFundamentalSymmetry)
    (J₂ : E₂ →L[ℂ] E₂) (hJ₂ : J₂.IsFundamentalSymmetry) (T : E₁ →L[ℂ] E₂) :
    (ofFundamentalSymmetry J₁ hJ₁).adjoint (ofFundamentalSymmetry J₂ hJ₂) T = J₁ ∘L T† ∘L J₂ := by
  refine (ofFundamentalSymmetry J₁ hJ₁).eq_adjoint_of_inner_eq
    (ofFundamentalSymmetry J₂ hJ₂) T _ fun x y ↦ ?_
  simp only [ofFundamentalSymmetry_inner_apply, ContinuousLinearMap.comp_apply]
  have h1 : ⟪J₂ (T x), y⟫_ℂ = ⟪T x, J₂ y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hJ₂.adjoint_eq]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_right]; exact (hJ₁.inner_map_map _ _).symm

/-- For Hilbert spaces viewed as Kreĭn spaces, the Kreĭn adjoint coincides with the standard
Hilbert-space adjoint `T†`. -/
@[simp, grind =]
theorem adjoint_ofHilbertSpace {E₁ : Type u} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] {E₂ : Type v} [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [CompleteSpace E₂] (T : E₁ →L[ℂ] E₂) :
    (ofHilbertSpace E₁).adjoint (ofHilbertSpace E₂) T = T† :=
  (ofHilbertSpace E₁).eq_adjoint_of_inner_eq (ofHilbertSpace E₂) T (ContinuousLinearMap.adjoint T)
    fun x y ↦ (ContinuousLinearMap.adjoint_inner_right T x y).symm

/-- A continuous linear endomorphism `C : H →L[ℂ] H` is Kreĭn self-adjoint with respect to `K₁`
if `K₁.adjoint K₁ C = C`. -/
def IsSelfAdjoint (K₁ : KreinSpace H) (C : H →L[ℂ] H) : Prop := K₁.adjoint K₁ C = C

@[simp, grind =]
theorem isSelfAdjoint_iff (K₁ : KreinSpace H) (C : H →L[ℂ] H) :
    K₁.IsSelfAdjoint C ↔ K₁.adjoint K₁ C = C := Iff.rfl

/-- Characterization of Kreĭn self-adjointness via symmetry of the Kreĭn inner product. -/
theorem isSelfAdjoint_iff_inner (K₁ : KreinSpace H) (C : H →L[ℂ] H) :
    K₁.IsSelfAdjoint C ↔ ∀ x y : H, K₁.inner (C x) y = K₁.inner x (C y) :=
  K₁.eq_adjoint_iff K₁ C C

/-- On a signature-operator Kreĭn space `(E, J)`, an operator `C` is Kreĭn self-adjoint if and
only if `J ∘L C` is self-adjoint in the Hilbert sense. -/
theorem isSelfAdjoint_ofFundamentalSymmetry_iff {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : E →L[ℂ] E) (hJ : J.IsFundamentalSymmetry) (C : E →L[ℂ] E) :
    (ofFundamentalSymmetry J hJ).IsSelfAdjoint C ↔ _root_.IsSelfAdjoint (J ∘L C) := by
  rw [isSelfAdjoint_iff, adjoint_ofFundamentalSymmetry, ContinuousLinearMap.isSelfAdjoint_iff',
    ContinuousLinearMap.adjoint_comp, hJ.adjoint_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc C† ∘L J = (1 : E →L[ℂ] E) ∘L (C† ∘L J) := by ext; simp
      _ = (J ∘L J) ∘L (C† ∘L J) := by rw [hJ.comp_self]
      _ = J ∘L C := by change J ∘L (J ∘L C† ∘L J) = J ∘L C; rw [h]
  · calc J ∘L C† ∘L J = J ∘L (J ∘L C) := by rw [h]
      _ = (J ∘L J) ∘L C := rfl
      _ = C := by rw [hJ.comp_self]; ext; simp

theorem IsSelfAdjoint.eq {K₁ : KreinSpace H} {C : H →L[ℂ] H} (hC : K₁.IsSelfAdjoint C) :
    K₁.adjoint K₁ C = C := hC

theorem IsSelfAdjoint.inner_eq {K₁ : KreinSpace H} {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) (x y : H) : K₁.inner (C x) y = K₁.inner x (C y) :=
  (K₁.isSelfAdjoint_iff_inner C).mp hC x y

/-- The quadratic form `x ↦ K₁.inner (C x) x` of a Kreĭn self-adjoint operator is invariant
under complex conjugation. -/
theorem IsSelfAdjoint.star_inner_self {K₁ : KreinSpace H} {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) (x : H) :
    starRingEnd ℂ (K₁.inner (C x) x) = K₁.inner (C x) x :=
  (K₁.conj_symm _ _).trans (hC.inner_eq x x).symm

/-- The quadratic form `x ↦ K₁.inner (C x) x` of a Kreĭn self-adjoint operator is real-valued. -/
theorem IsSelfAdjoint.im_inner_self {K₁ : KreinSpace H} {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) (x : H) : (K₁.inner (C x) x).im = 0 :=
  Complex.conj_eq_iff_im.mp (hC.star_inner_self x)

theorem IsSelfAdjoint.neg [IsTopologicalAddGroup H] {K₁ : KreinSpace H} {C : H →L[ℂ] H}
    (hC : K₁.IsSelfAdjoint C) : K₁.IsSelfAdjoint (-C) := by
  rw [isSelfAdjoint_iff, adjoint_neg, hC.eq]

theorem IsSelfAdjoint.add [IsTopologicalAddGroup H] {K₁ : KreinSpace H} {C₁ C₂ : H →L[ℂ] H}
    (h₁ : K₁.IsSelfAdjoint C₁) (h₂ : K₁.IsSelfAdjoint C₂) : K₁.IsSelfAdjoint (C₁ + C₂) := by
  rw [isSelfAdjoint_iff, adjoint_add, h₁.eq, h₂.eq]

theorem IsSelfAdjoint.sub [IsTopologicalAddGroup H] {K₁ : KreinSpace H} {C₁ C₂ : H →L[ℂ] H}
    (h₁ : K₁.IsSelfAdjoint C₁) (h₂ : K₁.IsSelfAdjoint C₂) : K₁.IsSelfAdjoint (C₁ - C₂) := by
  rw [isSelfAdjoint_iff, adjoint_sub, h₁.eq, h₂.eq]

theorem isSelfAdjoint_one (K₁ : KreinSpace H) : K₁.IsSelfAdjoint 1 := K₁.adjoint_one

theorem isSelfAdjoint_zero (K₁ : KreinSpace H) : K₁.IsSelfAdjoint 0 := K₁.adjoint_zero K₁

/-- Congruence invariance of Kreĭn self-adjointness: if `D : K →L[ℂ] K` is Kreĭn self-adjoint,
then `K₁.adjoint K₂ X ∘L D ∘L X` is Kreĭn self-adjoint for every `X : H →L[ℂ] K`. -/
theorem IsSelfAdjoint.adjoint_comp_self_comp {K₁ : KreinSpace H} {K₂ : KreinSpace K}
    (X : H →L[ℂ] K) {D : K →L[ℂ] K} (hD : K₂.IsSelfAdjoint D) :
    K₁.IsSelfAdjoint (K₁.adjoint K₂ X ∘L D ∘L X) := by
  rw [isSelfAdjoint_iff, K₁.adjoint_comp K₂ K₁, K₁.adjoint_adjoint,
    K₁.adjoint_comp K₂ K₂, hD.eq, ContinuousLinearMap.comp_assoc]

end Adjoint

/-! ### Concrete non-vacuity witness of indefinite signature `(2, 1)` -/

section Witness

/-- Fundamental symmetry `blockOp 1 0 0 (-1)` on `WithLp 2 (ℂ² × ℂ¹)`. -/
def indefiniteWitnessSymmetry :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)) →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)) :=
  ContinuousLinearMap.blockOp 1 0 0 (-1)

/-- Concrete indefinite Kreĭn space on `WithLp 2 (ℂ² × ℂ¹)` with fundamental symmetry
`blockOp 1 0 0 (-1)`. -/
def indefiniteWitnessKreinSpace :
    KreinSpace (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1))) :=
  ofFundamentalSymmetry (ContinuousLinearMap.blockOp 1 0 0 (-1))
    ContinuousLinearMap.isFundamentalSymmetry_blockOp_one_neg_one

/-- The positive inertia index of `KreinSpace.indefiniteWitnessKreinSpace` is `2`. -/
theorem posIndex_indefiniteWitnessKreinSpace : indefiniteWitnessKreinSpace.posIndex = 2 := by
  dsimp only [indefiniteWitnessKreinSpace]
  rw [posIndex_blockOp_one_neg_one, InnerProductSpace.hilbertDim_euclideanSpace_fin_two]

/-- The negative inertia index of `KreinSpace.indefiniteWitnessKreinSpace` is `1`. -/
theorem negIndex_indefiniteWitnessKreinSpace : indefiniteWitnessKreinSpace.negIndex = 1 := by
  dsimp only [indefiniteWitnessKreinSpace]
  rw [negIndex_blockOp_one_neg_one, InnerProductSpace.hilbertDim_eq_finrank,
    finrank_euclideanSpace_fin]; norm_num

/-- Off-diagonal coupling operator `ℂ¹ →L[ℂ] ℂ²` sending `z ↦ (z, 0)`. -/
def indefiniteWitnessCoupling : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))

/-- Concrete non-diagonal Kreĭn self-adjoint operator `[[1, B], [-B†, 1]]` on
`KreinSpace.indefiniteWitnessKreinSpace`. -/
def indefiniteWitnessOperator :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)) →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)) :=
  ContinuousLinearMap.blockOp 1 indefiniteWitnessCoupling (-indefiniteWitnessCoupling†) 1

/-- `KreinSpace.indefiniteWitnessOperator` is Kreĭn self-adjoint on
`KreinSpace.indefiniteWitnessKreinSpace`. -/
theorem isSelfAdjoint_indefiniteWitnessOperator :
    indefiniteWitnessKreinSpace.IsSelfAdjoint indefiniteWitnessOperator := by
  dsimp only [indefiniteWitnessKreinSpace]; rw [isSelfAdjoint_ofFundamentalSymmetry_iff]
  have hprod :
      ContinuousLinearMap.blockOp (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        0 0 (-1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) ∘L
        indefiniteWitnessOperator =
      ContinuousLinearMap.blockOp 1 indefiniteWitnessCoupling
        (ContinuousLinearMap.adjoint indefiniteWitnessCoupling) (-1) := by
    ext x; simp [indefiniteWitnessOperator]
  rw [hprod, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  exact ⟨ContinuousLinearMap.isFundamentalSymmetry_one.1,
    ContinuousLinearMap.isFundamentalSymmetry_one.1.neg,
    (ContinuousLinearMap.adjoint_adjoint _).symm⟩

/-- `KreinSpace.indefiniteWitnessOperator` exhibits both strictly positive and strictly negative
quadratic-form values on `KreinSpace.indefiniteWitnessKreinSpace`. -/
theorem indefiniteWitnessOperator_inner_pos_and_neg :
    ∃ xpos xneg : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 1)),
      0 < (indefiniteWitnessKreinSpace.inner (indefiniteWitnessOperator xpos) xpos).re ∧
      (indefiniteWitnessKreinSpace.inner (indefiniteWitnessOperator xneg) xneg).re < 0 := by
  refine ⟨WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ), 0),
    WithLp.toLp 2 (0, EuclideanSpace.single (0 : Fin 1) (1 : ℂ)), ?_, ?_⟩ <;>
  · dsimp only [indefiniteWitnessKreinSpace]; rw [ofFundamentalSymmetry_inner_apply]
    simp [indefiniteWitnessOperator, WithLp.prod_inner_apply]

end Witness

end KreinSpace

end KreinStructure

end FundamentalSymmetry
