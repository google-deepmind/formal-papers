module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Krein Spaces, Reproducing Kernel Krein Spaces, and Alpay Difference Spaces

Functional-analytic foundations of Krein spaces via fundamental symmetries, vector-valued and
scalar reproducing kernel Krein spaces on `Mathlib`'s `RKHS` interface, and Alpay's difference
space `Hp ⊖ Hm` realizing `RKHS.kernel Hp - RKHS.kernel Hm` for disjoint RKHS pairs.

## Main declarations

- `InnerProductSpace.KreinSpace`, `InnerProductSpace.KreinSpace.fundamentalSymmetryEquiv`:
  Krein space typeclass specified by a fundamental symmetry `J : K →L[𝕜] K` and its linear
  isometric involution `K ≃ₗᵢ[𝕜] K`.
- `InnerProductSpace.KreinSpace.kreinInner`, `InnerProductSpace.KreinSpace.kreinInnerLeft`:
  conjugate-first (`⟪J x, y⟫_𝕜`) and linear-first (`⟪J y, x⟫_𝕜`) indefinite inner products,
  Hermitian symmetry, real diagonal, Cauchy–Schwarz bounds, and complex polarization.
- `InnerProductSpace.KreinSpace.posProj`, `InnerProductSpace.KreinSpace.negProj`,
  `InnerProductSpace.KreinSpace.posSubmodule`, `InnerProductSpace.KreinSpace.negSubmodule`:
  canonical projections `P_± = (1 / 2)(I ± J)` and closed complementary eigenspaces `K = K_+ ⊕ K_-`.
- `RKHS.kreinKerFun`, `RKHS.kreinKernel`, `RKHS.kreinScalarKer`: Krein reproducing kernel operators,
  operator-valued Krein kernel matrices, scalar Krein kernel vectors, reproducing identities, and
  uniqueness (`RKHS.eq_kreinScalarKer_iff`).
- `RKHS.diffGenerator`, `RKHS.DiffSpace`, `RKHS.diffMk`, `RKHS.diffIso`, `RKHS.BoolDiffSpace`,
  `RKHS.exists_indefinite_vectors_boolDiffSpace`: Alpay difference space realizing
  `RKHS.kernel Hp - RKHS.kernel Hm` and concrete indefinite witnesses over `Bool`.

## References

* Kenta Kojin, Shuhei Kuwahara, Michio Seto, *Indefinite structure of the Bergman kernel on the
  open unit disk*, arXiv:2508.17698 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace InnerProductSpace

/-! ### Krein spaces via fundamental symmetries -/

/-- A Krein space structure on an inner product space `K` over `𝕜`, specified by a bounded
symmetric involutive fundamental symmetry `fundamentalSymmetry : K →L[𝕜] K`. -/
class KreinSpace (𝕜 : outParam Type*) (K : Type*) [RCLike 𝕜]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] where
  /-- The fundamental symmetry operator `J : K →L[𝕜] K` inducing the indefinite inner product. -/
  fundamentalSymmetry : K →L[𝕜] K
  /-- Symmetry of `fundamentalSymmetry` with respect to the Hilbert inner product on `K`. -/
  inner_fundamentalSymmetry_left :
    ∀ x y : K, ⟪fundamentalSymmetry x, y⟫_𝕜 = ⟪x, fundamentalSymmetry y⟫_𝕜
  /-- Involutivity `J ∘L J = id` of `fundamentalSymmetry`. -/
  fundamentalSymmetry_comp_self :
    fundamentalSymmetry.comp fundamentalSymmetry = ContinuousLinearMap.id 𝕜 K

namespace KreinSpace

attribute [simp, grind =] fundamentalSymmetry_comp_self

section Basic

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [KreinSpace 𝕜 K]

/-- Pointwise involutivity `J (J x) = x` of the fundamental symmetry. -/
@[simp, grind =] theorem fundamentalSymmetry_apply_fundamentalSymmetry (x : K) :
    fundamentalSymmetry (fundamentalSymmetry x) = x :=
  DFunLike.congr_fun (fundamentalSymmetry_comp_self (K := K)) x

/-- Right-to-left symmetry of `fundamentalSymmetry` in the Hilbert inner product. -/
theorem inner_fundamentalSymmetry_right (x y : K) :
    ⟪x, fundamentalSymmetry y⟫_𝕜 = ⟪fundamentalSymmetry x, y⟫_𝕜 :=
  (inner_fundamentalSymmetry_left x y).symm

/-- Unitarity of `fundamentalSymmetry` with respect to the Hilbert inner product. -/
@[simp, grind =] theorem inner_fundamentalSymmetry_fundamentalSymmetry (x y : K) :
    ⟪fundamentalSymmetry x, fundamentalSymmetry y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [inner_fundamentalSymmetry_left, fundamentalSymmetry_apply_fundamentalSymmetry]

/-- Isometric norm preservation `‖J x‖ = ‖x‖` of the fundamental symmetry. -/
@[simp, grind =] theorem norm_fundamentalSymmetry (x : K) : ‖fundamentalSymmetry x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← @inner_self_eq_norm_sq 𝕜,
    ← @inner_self_eq_norm_sq 𝕜, inner_fundamentalSymmetry_fundamentalSymmetry]

variable (K) in
/-- The fundamental symmetry of a Krein space `K` bundled as a linear isometric involution. -/
def fundamentalSymmetryEquiv : K ≃ₗᵢ[𝕜] K where
  toLinearEquiv := LinearEquiv.ofInvolutive (fundamentalSymmetry : K →L[𝕜] K).toLinearMap
    fundamentalSymmetry_apply_fundamentalSymmetry
  norm_map' := norm_fundamentalSymmetry

@[simp, grind =] theorem fundamentalSymmetryEquiv_apply (x : K) :
    fundamentalSymmetryEquiv K x = fundamentalSymmetry x := by rfl

@[simp, grind =] theorem fundamentalSymmetryEquiv_symm_apply (x : K) :
    (fundamentalSymmetryEquiv K).symm x = fundamentalSymmetry x := by rfl

/-- Self-inversion `(fundamentalSymmetryEquiv K).symm = fundamentalSymmetryEquiv K`. -/
theorem fundamentalSymmetryEquiv_symm :
    (fundamentalSymmetryEquiv K).symm = fundamentalSymmetryEquiv K := by rfl

/-! ### Indefinite inner products in both sesquilinear conventions -/

variable (K) in
/-- Conjugate-first indefinite Krein inner product `kreinInner K x y = ⟪J x, y⟫_𝕜`. -/
def kreinInner : K →ₗ⋆[𝕜] K →ₗ[𝕜] 𝕜 :=
  (innerₛₗ 𝕜).comp (fundamentalSymmetry : K →L[𝕜] K).toLinearMap

/-- Definitional equation for `InnerProductSpace.KreinSpace.kreinInner`. -/
theorem kreinInner_def :
    kreinInner K = (innerₛₗ 𝕜).comp (fundamentalSymmetry : K →L[𝕜] K).toLinearMap := by rfl

@[grind =] theorem kreinInner_apply (x y : K) :
    kreinInner K x y = ⟪fundamentalSymmetry x, y⟫_𝕜 := by rfl

variable (K) in
/-- Linear-first indefinite Krein inner product `kreinInnerLeft K x y = ⟪J y, x⟫_𝕜`. -/
def kreinInnerLeft : K →ₗ[𝕜] K →ₗ⋆[𝕜] 𝕜 := (kreinInner K).flip

/-- Definitional equation for `InnerProductSpace.KreinSpace.kreinInnerLeft`. -/
theorem kreinInnerLeft_def : kreinInnerLeft K = (kreinInner K).flip := by rfl

@[grind =] theorem kreinInnerLeft_apply (x y : K) :
    kreinInnerLeft K x y = ⟪fundamentalSymmetry y, x⟫_𝕜 := by rfl

/-- Argument-swapped agreement `kreinInnerLeft K x y = kreinInner K y x`. -/
theorem kreinInnerLeft_eq_kreinInner_flip (x y : K) :
    kreinInnerLeft K x y = kreinInner K y x := by rfl

/-- Conjugate relation `kreinInnerLeft K x y = conj (kreinInner K x y)`. -/
theorem kreinInnerLeft_eq_conj_kreinInner (x y : K) :
    kreinInnerLeft K x y = conj (kreinInner K x y) := by
  rw [kreinInnerLeft_apply, kreinInner_apply, inner_conj_symm, inner_fundamentalSymmetry_left]

/-- Coincidence of `kreinInner` and `kreinInnerLeft` on the diagonal `x = y`. -/
theorem kreinInner_self_eq_kreinInnerLeft_self (x : K) :
    kreinInner K x x = kreinInnerLeft K x x := by rfl

/-- Hermitian conjugate symmetry of `kreinInner`. -/
theorem conj_kreinInner (x y : K) : conj (kreinInner K x y) = kreinInner K y x := by
  rw [← kreinInnerLeft_eq_conj_kreinInner, kreinInnerLeft_eq_kreinInner_flip]

/-- Hermitian conjugate symmetry of `kreinInnerLeft`. -/
theorem conj_kreinInnerLeft (x y : K) : conj (kreinInnerLeft K x y) = kreinInnerLeft K y x := by
  rw [kreinInnerLeft_apply, kreinInnerLeft_apply, inner_conj_symm, inner_fundamentalSymmetry_left]

/-- Every diagonal Krein inner product `kreinInner K x x` has zero imaginary part. -/
@[simp, grind =] theorem im_kreinInner_self (x : K) : RCLike.im (kreinInner K x x) = 0 :=
  RCLike.conj_eq_iff_im.mp (conj_kreinInner x x)

/-- Every diagonal Krein inner product `kreinInnerLeft K x x` has zero imaginary part. -/
@[simp, grind =] theorem im_kreinInnerLeft_self (x : K) : RCLike.im (kreinInnerLeft K x x) = 0 :=
  im_kreinInner_self x

/-- Cauchy–Schwarz bound `‖kreinInner K x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_kreinInner_le (x y : K) : ‖kreinInner K x y‖ ≤ ‖x‖ * ‖y‖ := by
  calc ‖kreinInner K x y‖ = ‖⟪fundamentalSymmetry x, y⟫_𝕜‖ := by rfl
    _ ≤ ‖fundamentalSymmetry x‖ * ‖y‖ := norm_inner_le_norm _ _
    _ = ‖x‖ * ‖y‖ := by rw [norm_fundamentalSymmetry]

/-- Cauchy–Schwarz bound `‖kreinInnerLeft K x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_kreinInnerLeft_le (x y : K) : ‖kreinInnerLeft K x y‖ ≤ ‖x‖ * ‖y‖ := by
  calc ‖kreinInnerLeft K x y‖ = ‖⟪fundamentalSymmetry y, x⟫_𝕜‖ := by rfl
    _ ≤ ‖fundamentalSymmetry y‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ * ‖y‖ := by rw [norm_fundamentalSymmetry, mul_comm]

/-! ### Fundamental decomposition `K = K_+ ⊕ K_-` -/

variable (K) in
/-- Canonical positive fundamental projection `P_+ := (1 / 2)(I + J)` on `K`. -/
def posProj : K →L[𝕜] K := (2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 K + fundamentalSymmetry)

/-- Definitional equation for `InnerProductSpace.KreinSpace.posProj`. -/
theorem posProj_def :
    posProj K = (2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 K + fundamentalSymmetry) := by rfl

@[grind =] theorem posProj_apply (x : K) :
    posProj K x = (2 : 𝕜)⁻¹ • (x + fundamentalSymmetry x) := by rfl

variable (K) in
/-- Canonical negative fundamental projection `P_- := (1 / 2)(I - J)` on `K`. -/
def negProj : K →L[𝕜] K := (2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 K - fundamentalSymmetry)

/-- Definitional equation for `InnerProductSpace.KreinSpace.negProj`. -/
theorem negProj_def :
    negProj K = (2 : 𝕜)⁻¹ • (ContinuousLinearMap.id 𝕜 K - fundamentalSymmetry) := by rfl

@[grind =] theorem negProj_apply (x : K) :
    negProj K x = (2 : 𝕜)⁻¹ • (x - fundamentalSymmetry x) := by rfl

/-- Resolution of the identity `posProj K + negProj K = id`. -/
@[simp, grind =]
theorem posProj_add_negProj : posProj K + negProj K = ContinuousLinearMap.id 𝕜 K := by
  ext x
  rw [add_apply, posProj_apply, negProj_apply, ← smul_add, add_add_sub_cancel, ← two_smul 𝕜 x,
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]
  rfl

/-- Pointwise decomposition `posProj K x + negProj K x = x`. -/
theorem posProj_apply_add_negProj_apply (x : K) : posProj K x + negProj K x = x :=
  DFunLike.congr_fun (posProj_add_negProj (K := K)) x

/-- Spectral decomposition `posProj K - negProj K = fundamentalSymmetry`. -/
@[simp, grind =] theorem posProj_sub_negProj :
    posProj K - negProj K = (fundamentalSymmetry : K →L[𝕜] K) := by
  ext x
  rw [sub_apply, posProj_apply, negProj_apply, ← smul_sub, add_sub_sub_cancel,
    ← two_smul 𝕜 (fundamentalSymmetry x), inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]

/-- Pointwise spectral difference `posProj K x - negProj K x = fundamentalSymmetry x`. -/
theorem posProj_apply_sub_negProj_apply (x : K) :
    posProj K x - negProj K x = fundamentalSymmetry x :=
  DFunLike.congr_fun (posProj_sub_negProj (K := K)) x

@[simp, grind =] theorem fundamentalSymmetry_posProj (x : K) :
    fundamentalSymmetry (posProj K x) = posProj K x := by
  rw [posProj_apply, map_smul, map_add, fundamentalSymmetry_apply_fundamentalSymmetry, add_comm]

@[simp, grind =] theorem fundamentalSymmetry_negProj (x : K) :
    fundamentalSymmetry (negProj K x) = -negProj K x := by
  rw [negProj_apply, map_smul, map_sub, fundamentalSymmetry_apply_fundamentalSymmetry,
    ← smul_neg, neg_sub]

/-- Idempotence `posProj K ∘L posProj K = posProj K`. -/
@[simp, grind =] theorem posProj_comp_self : (posProj K).comp (posProj K) = posProj K := by
  ext x; rw [ContinuousLinearMap.comp_apply, posProj_apply (posProj K x),
    fundamentalSymmetry_posProj, ← two_smul 𝕜 (posProj K x),
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]

@[simp, grind =] theorem posProj_posProj (x : K) : posProj K (posProj K x) = posProj K x :=
  DFunLike.congr_fun (posProj_comp_self (K := K)) x

/-- Idempotence `negProj K ∘L negProj K = negProj K`. -/
@[simp, grind =] theorem negProj_comp_self : (negProj K).comp (negProj K) = negProj K := by
  ext x; rw [ContinuousLinearMap.comp_apply, negProj_apply (negProj K x),
    fundamentalSymmetry_negProj, sub_neg_eq_add, ← two_smul 𝕜 (negProj K x),
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]

@[simp, grind =] theorem negProj_negProj (x : K) : negProj K (negProj K x) = negProj K x :=
  DFunLike.congr_fun (negProj_comp_self (K := K)) x

/-- Mutual annihilation `posProj K ∘L negProj K = 0`. -/
@[simp, grind =] theorem posProj_comp_negProj : (posProj K).comp (negProj K) = 0 := by
  ext x; rw [ContinuousLinearMap.comp_apply, posProj_apply, fundamentalSymmetry_negProj,
    add_neg_cancel, smul_zero, zero_apply]

@[simp, grind =] theorem posProj_negProj (x : K) : posProj K (negProj K x) = 0 :=
  DFunLike.congr_fun (posProj_comp_negProj (K := K)) x

/-- Mutual annihilation `negProj K ∘L posProj K = 0`. -/
@[simp, grind =] theorem negProj_comp_posProj : (negProj K).comp (posProj K) = 0 := by
  ext x; rw [ContinuousLinearMap.comp_apply, negProj_apply, fundamentalSymmetry_posProj, sub_self,
    smul_zero, zero_apply]

@[simp, grind =] theorem negProj_posProj (x : K) : negProj K (posProj K x) = 0 :=
  DFunLike.congr_fun (negProj_comp_posProj (K := K)) x

/-- Symmetry of `posProj K` with respect to the Hilbert inner product. -/
theorem inner_posProj_left (x y : K) : ⟪posProj K x, y⟫_𝕜 = ⟪x, posProj K y⟫_𝕜 := by
  rw [posProj_apply, posProj_apply, inner_smul_left, inner_smul_right, RCLike.conj_inv,
    map_ofNat, inner_add_left, inner_add_right, inner_fundamentalSymmetry_left]

/-- Symmetry of `negProj K` with respect to the Hilbert inner product. -/
theorem inner_negProj_left (x y : K) : ⟪negProj K x, y⟫_𝕜 = ⟪x, negProj K y⟫_𝕜 := by
  rw [negProj_apply, negProj_apply, inner_smul_left, inner_smul_right, RCLike.conj_inv,
    map_ofNat, inner_sub_left, inner_sub_right, inner_fundamentalSymmetry_left]

/-- Hilbert orthogonality of `posProj K x` and `negProj K y`. -/
theorem inner_posProj_negProj (x y : K) : ⟪posProj K x, negProj K y⟫_𝕜 = 0 := by
  rw [inner_posProj_left, posProj_negProj, inner_zero_right]

variable (K) in
/-- Canonical positive subspace `K_+ := ker (I - J)` of a Krein space `K`. -/
def posSubmodule : Submodule 𝕜 K :=
  LinearMap.ker (ContinuousLinearMap.id 𝕜 K - (fundamentalSymmetry : K →L[𝕜] K)).toLinearMap

/-- Definitional equation for `InnerProductSpace.KreinSpace.posSubmodule`. -/
theorem posSubmodule_def : posSubmodule K = LinearMap.ker
    (ContinuousLinearMap.id 𝕜 K - (fundamentalSymmetry : K →L[𝕜] K)).toLinearMap := by rfl

variable (K) in
/-- Canonical negative subspace `K_- := ker (I + J)` of a Krein space `K`. -/
def negSubmodule : Submodule 𝕜 K :=
  LinearMap.ker (ContinuousLinearMap.id 𝕜 K + (fundamentalSymmetry : K →L[𝕜] K)).toLinearMap

/-- Definitional equation for `InnerProductSpace.KreinSpace.negSubmodule`. -/
theorem negSubmodule_def : negSubmodule K = LinearMap.ker
    (ContinuousLinearMap.id 𝕜 K + (fundamentalSymmetry : K →L[𝕜] K)).toLinearMap := by rfl

@[grind =] theorem mem_posSubmodule_iff {x : K} :
    x ∈ posSubmodule K ↔ fundamentalSymmetry x = x := by
  change x - fundamentalSymmetry x = 0 ↔ fundamentalSymmetry x = x; rw [sub_eq_zero, eq_comm]

@[grind =] theorem mem_negSubmodule_iff {x : K} :
    x ∈ negSubmodule K ↔ fundamentalSymmetry x = -x := by
  change x + fundamentalSymmetry x = 0 ↔ fundamentalSymmetry x = -x
  rw [add_comm, add_eq_zero_iff_eq_neg]

/-- Topological closedness of the canonical positive subspace `posSubmodule K`. -/
theorem isClosed_posSubmodule : IsClosed (posSubmodule K : Set K) :=
  (ContinuousLinearMap.id 𝕜 K - (fundamentalSymmetry : K →L[𝕜] K)).isClosed_ker

/-- `IsClosed` typeclass instance for `posSubmodule K`. -/
instance instIsClosedPosSubmodule : IsClosed (posSubmodule K : Set K) :=
  isClosed_posSubmodule

/-- Topological closedness of the canonical negative subspace `negSubmodule K`. -/
theorem isClosed_negSubmodule : IsClosed (negSubmodule K : Set K) :=
  (ContinuousLinearMap.id 𝕜 K + (fundamentalSymmetry : K →L[𝕜] K)).isClosed_ker

/-- `IsClosed` typeclass instance for `negSubmodule K`. -/
instance instIsClosedNegSubmodule : IsClosed (negSubmodule K : Set K) :=
  isClosed_negSubmodule

/-- Every `posProj K x` belongs to `posSubmodule K`. -/
theorem posProj_mem_posSubmodule (x : K) : posProj K x ∈ posSubmodule K :=
  mem_posSubmodule_iff.mpr (fundamentalSymmetry_posProj x)

/-- Every `negProj K x` belongs to `negSubmodule K`. -/
theorem negProj_mem_negSubmodule (x : K) : negProj K x ∈ negSubmodule K :=
  mem_negSubmodule_iff.mpr (fundamentalSymmetry_negProj x)

/-- `posProj K` acts as the identity on `posSubmodule K`. -/
theorem posProj_eq_self_of_mem_posSubmodule {x : K} (hx : x ∈ posSubmodule K) :
    posProj K x = x := by
  rw [posProj_apply, mem_posSubmodule_iff.mp hx, ← two_smul 𝕜 x,
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]

/-- `negProj K` vanishes on `posSubmodule K`. -/
theorem negProj_eq_zero_of_mem_posSubmodule {x : K} (hx : x ∈ posSubmodule K) :
    negProj K x = 0 := by rw [negProj_apply, mem_posSubmodule_iff.mp hx, sub_self, smul_zero]

/-- `negProj K` acts as the identity on `negSubmodule K`. -/
theorem negProj_eq_self_of_mem_negSubmodule {x : K} (hx : x ∈ negSubmodule K) :
    negProj K x = x := by
  rw [negProj_apply, mem_negSubmodule_iff.mp hx, sub_neg_eq_add, ← two_smul 𝕜 x,
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]

/-- `posProj K` vanishes on `negSubmodule K`. -/
theorem posProj_eq_zero_of_mem_negSubmodule {x : K} (hx : x ∈ negSubmodule K) :
    posProj K x = 0 := by rw [posProj_apply, mem_negSubmodule_iff.mp hx, add_neg_cancel, smul_zero]

/-- The linear range of `posProj K` equals `posSubmodule K`. -/
theorem range_posProj : LinearMap.range (posProj K).toLinearMap = posSubmodule K := by
  ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ posProj_mem_posSubmodule y,
    fun hx ↦ ⟨x, posProj_eq_self_of_mem_posSubmodule hx⟩⟩

/-- The linear range of `negProj K` equals `negSubmodule K`. -/
theorem range_negProj : LinearMap.range (negProj K).toLinearMap = negSubmodule K := by
  ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ negProj_mem_negSubmodule y,
    fun hx ↦ ⟨x, negProj_eq_self_of_mem_negSubmodule hx⟩⟩

/-- Direct-sum complementarity `IsCompl (posSubmodule K) (negSubmodule K)`. -/
theorem isCompl_posSubmodule_negSubmodule : IsCompl (posSubmodule K) (negSubmodule K) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]; rintro x ⟨hx_pos, hx_neg⟩
    have hsum : x + x = 0 := by
      calc x + x = x + fundamentalSymmetry x := by rw [mem_posSubmodule_iff.mp hx_pos]
        _ = x + -x := by rw [mem_negSubmodule_iff.mp hx_neg]
        _ = 0 := add_neg_cancel x
    rw [← two_smul 𝕜 x, smul_eq_zero] at hsum
    exact hsum.resolve_left (two_ne_zero : (2 : 𝕜) ≠ 0)
  · rw [Submodule.eq_top_iff']; intro x; rw [← posProj_apply_add_negProj_apply x]
    exact Submodule.add_mem_sup (posProj_mem_posSubmodule x) (negProj_mem_negSubmodule x)

/-- Hilbert orthogonality between `posSubmodule K` and `negSubmodule K`. -/
theorem inner_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule {x y : K}
    (hx : x ∈ posSubmodule K) (hy : y ∈ negSubmodule K) : ⟪x, y⟫_𝕜 = 0 := by
  rw [← posProj_eq_self_of_mem_posSubmodule hx, ← negProj_eq_self_of_mem_negSubmodule hy,
    inner_posProj_negProj]

/-- Krein orthogonality (`kreinInner`) between `posSubmodule K` and `negSubmodule K`. -/
theorem kreinInner_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule {x y : K}
    (hx : x ∈ posSubmodule K) (hy : y ∈ negSubmodule K) : kreinInner K x y = 0 := by
  rw [kreinInner_apply, mem_posSubmodule_iff.mp hx,
    inner_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule hx hy]

/-- Krein orthogonality (`kreinInnerLeft`) between `posSubmodule K` and `negSubmodule K`. -/
theorem kreinInnerLeft_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule {x y : K}
    (hx : x ∈ posSubmodule K) (hy : y ∈ negSubmodule K) : kreinInnerLeft K x y = 0 := by
  rw [kreinInnerLeft_apply, mem_negSubmodule_iff.mp hy, inner_neg_left, neg_eq_zero,
    ← inner_conj_symm, inner_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule hx hy, map_zero]

/-- The Hilbert orthogonal complement of `posSubmodule K` is `negSubmodule K`. -/
theorem orthogonal_posSubmodule : (posSubmodule K)ᗮ = negSubmodule K := by
  ext y; rw [Submodule.mem_orthogonal]
  refine ⟨fun hy ↦ ?_, fun hy _ hx ↦ inner_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule hx hy⟩
  have h0 : ⟪posProj K y, y⟫_𝕜 = 0 := hy (posProj K y) (posProj_mem_posSubmodule y)
  nth_rw 2 [← posProj_apply_add_negProj_apply y] at h0
  rw [inner_add_right, inner_posProj_negProj, add_zero, inner_self_eq_zero] at h0
  have hy_eq : y = negProj K y := by
    nth_rw 1 [← posProj_apply_add_negProj_apply y]; rw [h0, zero_add]
  exact hy_eq ▸ negProj_mem_negSubmodule y

/-- The Hilbert orthogonal complement of `negSubmodule K` is `posSubmodule K`. -/
theorem orthogonal_negSubmodule : (negSubmodule K)ᗮ = posSubmodule K := by
  ext y; rw [Submodule.mem_orthogonal]
  refine ⟨fun hy ↦ ?_, fun hy _ hx ↦ ?_⟩
  · have h0 : ⟪negProj K y, y⟫_𝕜 = 0 := hy (negProj K y) (negProj_mem_negSubmodule y)
    nth_rw 2 [← posProj_apply_add_negProj_apply y] at h0
    rw [inner_add_right, ← inner_conj_symm (negProj K y) (posProj K y), inner_posProj_negProj,
      map_zero, zero_add, inner_self_eq_zero] at h0
    have hy_eq : y = posProj K y := by
      nth_rw 1 [← posProj_apply_add_negProj_apply y]; rw [h0, add_zero]
    exact hy_eq ▸ posProj_mem_posSubmodule y
  · rw [← inner_conj_symm, inner_eq_zero_of_mem_posSubmodule_of_mem_negSubmodule hy hx, map_zero]

/-- Positive definiteness `kreinInner K x x = (‖x‖ : 𝕜) ^ 2` on `posSubmodule K`. -/
theorem kreinInner_self_of_mem_posSubmodule {x : K} (hx : x ∈ posSubmodule K) :
    kreinInner K x x = (‖x‖ : 𝕜) ^ 2 := by
  rw [kreinInner_apply, mem_posSubmodule_iff.mp hx, inner_self_eq_norm_sq_to_K]

/-- Negative definiteness `kreinInner K x x = -((‖x‖ : 𝕜) ^ 2)` on `negSubmodule K`. -/
theorem kreinInner_self_of_mem_negSubmodule {x : K} (hx : x ∈ negSubmodule K) :
    kreinInner K x x = -((‖x‖ : 𝕜) ^ 2) := by
  rw [kreinInner_apply, mem_negSubmodule_iff.mp hx, inner_neg_left, inner_self_eq_norm_sq_to_K]

/-- Quadratic-form decomposition `kreinInner K x x = ‖posProj K x‖² - ‖negProj K x‖²`. -/
theorem kreinInner_self_eq_posProj_sub_negProj (x : K) :
    kreinInner K x x = (‖posProj K x‖ : 𝕜) ^ 2 - (‖negProj K x‖ : 𝕜) ^ 2 := by
  rw [kreinInner_apply, ← posProj_apply_sub_negProj_apply x]
  nth_rw 3 [← posProj_apply_add_negProj_apply x]
  rw [inner_sub_left, inner_add_right, inner_add_right, inner_posProj_negProj,
    ← inner_conj_symm (negProj K x) (posProj K x), inner_posProj_negProj, map_zero, add_zero,
    zero_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]

end Basic

section CompleteSpace

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [KreinSpace 𝕜 K]

/-- Hilbert self-adjointness `(fundamentalSymmetry : K →L[𝕜] K).adjoint = fundamentalSymmetry` on a
complete Krein space. -/
@[simp, grind =] theorem adjoint_fundamentalSymmetry :
    (fundamentalSymmetry : K →L[𝕜] K).adjoint = fundamentalSymmetry := by
  ext x; refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fundamentalSymmetry_left]

/-- Star self-adjointness `IsSelfAdjoint (fundamentalSymmetry : K →L[𝕜] K)` on a complete Krein
space. -/
theorem isSelfAdjoint_fundamentalSymmetry : IsSelfAdjoint (fundamentalSymmetry : K →L[𝕜] K) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_fundamentalSymmetry]

end CompleteSpace

section ComplexPolarization

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [KreinSpace ℂ K]

/-- Complex polarization identity for the conjugate-first Krein inner product `kreinInner`. -/
theorem kreinInner_polarization (x y : K) :
    kreinInner K x y = (kreinInner K (x + y) (x + y) - kreinInner K (x - y) (x - y) -
      Complex.I * kreinInner K (x + Complex.I • y) (x + Complex.I • y) +
      Complex.I * kreinInner K (x - Complex.I • y) (x - Complex.I • y)) / 4 :=
  inner_map_polarization' (fundamentalSymmetry : K →L[ℂ] K).toLinearMap x y

/-- Complex polarization identity for the linear-first Krein inner product `kreinInnerLeft`. -/
theorem kreinInnerLeft_polarization (x y : K) :
    kreinInnerLeft K x y = (kreinInnerLeft K (x + y) (x + y) - kreinInnerLeft K (x - y) (x - y) +
      Complex.I * kreinInnerLeft K (x + Complex.I • y) (x + Complex.I • y) -
      Complex.I * kreinInnerLeft K (x - Complex.I • y) (x - Complex.I • y)) / 4 :=
  inner_map_polarization (fundamentalSymmetry : K →L[ℂ] K).toLinearMap x y

end ComplexPolarization

end KreinSpace

end InnerProductSpace

/-! ### Reproducing kernel Krein spaces -/

namespace RKHS

section VectorKreinRKHS

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [InnerProductSpace.KreinSpace 𝕜 K] [RKHS 𝕜 K X V]

/-- Krein kernel operator `k_x^{[K]} := J ∘L kerFun K x : V →L[𝕜] K`. -/
def kreinKerFun (x : X) : V →L[𝕜] K :=
  InnerProductSpace.KreinSpace.fundamentalSymmetry ∘L RKHS.kerFun K x

/-- Definitional equation for `RKHS.kreinKerFun`. -/
theorem kreinKerFun_def (x : X) :
    kreinKerFun K x = InnerProductSpace.KreinSpace.fundamentalSymmetry ∘L RKHS.kerFun K x := by rfl

@[simp, grind =] theorem fundamentalSymmetry_kreinKerFun (x : X) (v : V) :
    InnerProductSpace.KreinSpace.fundamentalSymmetry (kreinKerFun K x v) = RKHS.kerFun K x v := by
  rw [kreinKerFun_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.KreinSpace.fundamentalSymmetry_apply_fundamentalSymmetry]

/-- Operator-valued Krein reproducing kernel matrix
`kreinKernel K x y := (kerFun K x).adjoint ∘L (J ∘L kerFun K y)`. -/
def kreinKernel : Matrix X X (V →L[𝕜] V) :=
  Matrix.of fun x y ↦ (RKHS.kerFun K x).adjoint ∘L
    (InnerProductSpace.KreinSpace.fundamentalSymmetry ∘L RKHS.kerFun K y)

/-- Definitional equation for `RKHS.kreinKernel`. -/
theorem kreinKernel_def : kreinKernel K = Matrix.of fun x y ↦ (RKHS.kerFun K x).adjoint ∘L
    (InnerProductSpace.KreinSpace.fundamentalSymmetry ∘L RKHS.kerFun K y) := by rfl

/-- Matrix-entry unfolding of `RKHS.kreinKernel`. -/
theorem kreinKernel_apply (x y : X) : kreinKernel K x y = (RKHS.kerFun K x).adjoint ∘L
    (InnerProductSpace.KreinSpace.fundamentalSymmetry ∘L RKHS.kerFun K y) := by rfl

/-- Pointwise evaluation `kreinKerFun K y v x = kreinKernel K x y v`. -/
@[simp, grind =] theorem kreinKerFun_apply (y : X) (v : V) (x : X) :
    kreinKerFun K y v x = kreinKernel K x y v := by
  rw [← RKHS.adjoint_kerFun, kreinKernel_apply, kreinKerFun_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- Hermitian symmetry `(kreinKernel K).IsHermitian` of the operator-valued Krein kernel. -/
theorem isHermitian_kreinKernel : (kreinKernel K).IsHermitian := by
  ext x y v; refine ext_inner_right 𝕜 fun w ↦ ?_
  simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint, kreinKernel_apply,
    ContinuousLinearMap.adjoint_comp, InnerProductSpace.KreinSpace.adjoint_fundamentalSymmetry]

variable {K}

/-- Vector-valued Krein reproducing property (`kreinInner`, left slot). -/
@[simp, grind =] theorem kreinInner_kreinKerFun (x : X) (v : V) (f : K) :
    InnerProductSpace.KreinSpace.kreinInner K (kreinKerFun K x v) f = ⟪v, f x⟫_𝕜 := by
  rw [InnerProductSpace.KreinSpace.kreinInner_apply, fundamentalSymmetry_kreinKerFun,
    RKHS.kerFun_inner]

/-- Vector-valued Krein reproducing property (`kreinInner`, right slot). -/
@[simp, grind =] theorem kreinInner_kreinKerFun_right (x : X) (v : V) (f : K) :
    InnerProductSpace.KreinSpace.kreinInner K f (kreinKerFun K x v) = ⟪f x, v⟫_𝕜 := by
  rw [← InnerProductSpace.KreinSpace.conj_kreinInner, kreinInner_kreinKerFun, inner_conj_symm]

/-- Vector-valued Krein reproducing property (`kreinInnerLeft`, right slot):
`kreinInnerLeft K f (kreinKerFun K x v) = ⟪v, f x⟫_𝕜` (linear in `f`, conjugate-linear in `v` under
`Mathlib`'s conjugate-first inner product on `V`). -/
@[simp, grind =] theorem kreinInnerLeft_kreinKerFun (x : X) (v : V) (f : K) :
    InnerProductSpace.KreinSpace.kreinInnerLeft K f (kreinKerFun K x v) = ⟪v, f x⟫_𝕜 := by
  rw [InnerProductSpace.KreinSpace.kreinInnerLeft_apply, fundamentalSymmetry_kreinKerFun,
    RKHS.kerFun_inner]

/-- Vector-valued Krein reproducing property (`kreinInnerLeft`, left slot). -/
@[simp, grind =] theorem kreinInnerLeft_kreinKerFun_left (x : X) (v : V) (f : K) :
    InnerProductSpace.KreinSpace.kreinInnerLeft K (kreinKerFun K x v) f = ⟪f x, v⟫_𝕜 := by
  rw [InnerProductSpace.KreinSpace.kreinInnerLeft_eq_kreinInner_flip, kreinInner_kreinKerFun_right]

end VectorKreinRKHS

section ScalarKreinRKHS

variable {𝕜 X : Type*} [RCLike 𝕜]
variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [InnerProductSpace.KreinSpace 𝕜 K] [RKHS 𝕜 K X 𝕜]

/-- Scalar Krein reproducing kernel vector `kreinScalarKer K x := kreinKerFun K x 1` (`V = 𝕜`). -/
def kreinScalarKer (x : X) : K := kreinKerFun K x 1

/-- Definitional equation for `RKHS.kreinScalarKer`. -/
theorem kreinScalarKer_def (x : X) : kreinScalarKer K x = kreinKerFun K x 1 := by rfl

/-- Pointwise evaluation `kreinScalarKer K y x = kreinKernel K x y 1`. -/
@[simp, grind =] theorem kreinScalarKer_apply (y x : X) :
    kreinScalarKer K y x = kreinKernel K x y 1 := by rw [kreinScalarKer_def, kreinKerFun_apply]

variable {K}

/-- Scalar Krein reproducing property (`kreinInnerLeft`). -/
@[simp, grind =] theorem kreinInnerLeft_kreinScalarKer (x : X) (f : K) :
    InnerProductSpace.KreinSpace.kreinInnerLeft K f (kreinScalarKer K x) = f x := by
  rw [kreinScalarKer_def, kreinInnerLeft_kreinKerFun, RCLike.inner_apply, map_one, mul_one]

/-- Scalar Krein reproducing property (`kreinInner`). -/
@[simp, grind =] theorem kreinInner_kreinScalarKer (x : X) (f : K) :
    InnerProductSpace.KreinSpace.kreinInner K (kreinScalarKer K x) f = f x := by
  rw [kreinScalarKer_def, kreinInner_kreinKerFun, RCLike.inner_apply, map_one, mul_one]

/-- Uniqueness characterization of `kreinScalarKer K x` by `∀ f, kreinInnerLeft K f g = f x`. -/
theorem eq_kreinScalarKer_iff (x : X) (g : K) :
    g = kreinScalarKer K x ↔
      ∀ f : K, InnerProductSpace.KreinSpace.kreinInnerLeft K f g = f x := by
  refine ⟨fun h f ↦ h ▸ kreinInnerLeft_kreinScalarKer x f, fun hg ↦ ?_⟩
  have hJ : InnerProductSpace.KreinSpace.fundamentalSymmetry g =
      InnerProductSpace.KreinSpace.fundamentalSymmetry (kreinScalarKer K x) := by
    refine ext_inner_right 𝕜 fun f ↦ ?_
    calc ⟪InnerProductSpace.KreinSpace.fundamentalSymmetry g, f⟫_𝕜
        = InnerProductSpace.KreinSpace.kreinInnerLeft K f g := by rfl
      _ = f x := hg f
      _ = ⟪InnerProductSpace.KreinSpace.fundamentalSymmetry (kreinScalarKer K x), f⟫_𝕜 :=
          (kreinInnerLeft_kreinScalarKer x f).symm
  simpa using congrArg InnerProductSpace.KreinSpace.fundamentalSymmetry hJ

end ScalarKreinRKHS

/-! ### Alpay disjoint-intersection RKHS difference space `DiffSpace Hp Hm` -/

section DiffGenerator

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace 𝕜 Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace 𝕜 Hm] [RKHS 𝕜 Hp X V] [RKHS 𝕜 Hm X V]

/-- Continuous linear difference operator `p ↦ ⇑p.ofLp.1 - ⇑p.ofLp.2` into `X → V`. -/
@[expose] def diffGenerator : WithLp 2 (Hp × Hm) →L[𝕜] (X → V) :=
  (RKHS.coeCLM (H := Hp) 𝕜).comp (WithLp.fstL 2 𝕜 Hp Hm) -
    (RKHS.coeCLM (H := Hm) 𝕜).comp (WithLp.sndL 2 𝕜 Hp Hm)

/-- Definitional equation for `RKHS.diffGenerator`. -/
theorem diffGenerator_def : diffGenerator Hp Hm =
    (RKHS.coeCLM (H := Hp) 𝕜).comp (WithLp.fstL 2 𝕜 Hp Hm) -
      (RKHS.coeCLM (H := Hm) 𝕜).comp (WithLp.sndL 2 𝕜 Hp Hm) := by rfl

variable {Hp Hm} in
@[simp, grind =] theorem diffGenerator_apply (fp : Hp) (fm : Hm) (x : X) :
    diffGenerator Hp Hm (WithLp.toLp 2 (fp, fm)) x = fp x - fm x := by rfl

/-- `diffGenerator Hp Hm` is injective iff `Hp` and `Hm` intersect trivially in `X → V`. -/
theorem injective_diffGenerator_iff :
    Function.Injective (diffGenerator Hp Hm) ↔
      ∀ (fp : Hp) (fm : Hm), (⇑fp : X → V) = ⇑fm → fp = 0 ∧ fm = 0 := by
  change Function.Injective (diffGenerator Hp Hm).toLinearMap ↔ _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun h fp fm hfg ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp : WithLp.toLp 2 (fp, fm) ∈ LinearMap.ker (diffGenerator Hp Hm).toLinearMap := by
      rw [LinearMap.mem_ker]; ext x; exact sub_eq_zero.mpr (congrFun hfg x)
    have h0 := congrArg WithLp.ofLp (h _ hp)
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  · rw [LinearMap.mem_ker] at hp
    have hfg : (⇑p.ofLp.1 : X → V) = ⇑p.ofLp.2 := by ext x; exact sub_eq_zero.mp (congrFun hp x)
    obtain ⟨h1, h2⟩ := h p.ofLp.1 p.ofLp.2 hfg
    exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Alpay difference space `Hp ⊖ Hm`, defined as `LinearMap.range (diffGenerator Hp Hm)` inside
`X → V` (`def`, not `abbrev`, so instances never pollute arbitrary submodule subtypes). -/
@[expose] def DiffSpace : Type _ := ↥(LinearMap.range (diffGenerator Hp Hm).toLinearMap)

/-- Additive commutative group structure on `DiffSpace Hp Hm` inherited from `X → V`. -/
instance instAddCommGroupDiffSpace : AddCommGroup (DiffSpace Hp Hm) := Submodule.addCommGroup _

/-- `𝕜`-module structure on `DiffSpace Hp Hm` inherited from `X → V`. -/
instance instModuleDiffSpace : Module 𝕜 (DiffSpace Hp Hm) := Submodule.module _

variable {Hp Hm}

/-- Construct the difference element `fp - fm` in `DiffSpace Hp Hm` from `fp : Hp` and `fm : Hm`. -/
@[expose] def diffMk (fp : Hp) (fm : Hm) : DiffSpace Hp Hm :=
  ⟨diffGenerator Hp Hm (WithLp.toLp 2 (fp, fm)), ⟨WithLp.toLp 2 (fp, fm), rfl⟩⟩

@[simp, grind =] theorem diffMk_zero : diffMk (0 : Hp) (0 : Hm) = 0 :=
  Subtype.ext (map_zero (diffGenerator Hp Hm))

@[simp, grind =] theorem diffMk_add (fp gp : Hp) (fm gm : Hm) :
    diffMk (fp + gp) (fm + gm) = diffMk fp fm + diffMk gp gm :=
  Subtype.ext (map_add (diffGenerator Hp Hm) (WithLp.toLp 2 (fp, fm)) (WithLp.toLp 2 (gp, gm)))

@[simp, grind =] theorem diffMk_sub (fp gp : Hp) (fm gm : Hm) :
    diffMk (fp - gp) (fm - gm) = diffMk fp fm - diffMk gp gm :=
  Subtype.ext (map_sub (diffGenerator Hp Hm) (WithLp.toLp 2 (fp, fm)) (WithLp.toLp 2 (gp, gm)))

@[simp, grind =] theorem diffMk_neg (fp : Hp) (fm : Hm) : diffMk (-fp) (-fm) = -diffMk fp fm :=
  Subtype.ext (map_neg (diffGenerator Hp Hm) (WithLp.toLp 2 (fp, fm)))

@[simp, grind =] theorem diffMk_smul (c : 𝕜) (fp : Hp) (fm : Hm) :
    diffMk (c • fp) (c • fm) = c • diffMk fp fm :=
  Subtype.ext (map_smul (diffGenerator Hp Hm) c (WithLp.toLp 2 (fp, fm)))

end DiffGenerator

section DisjointDiffSpace

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace 𝕜 Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace 𝕜 Hm] [RKHS 𝕜 Hp X V] [RKHS 𝕜 Hm X V]
  [Fact (Function.Injective (diffGenerator Hp Hm))]

/-- Normed additive commutative group structure on `DiffSpace Hp Hm` transported from
`WithLp 2 (Hp × Hm)` along the inverse of `diffGenerator Hp Hm`. -/
instance instNormedAddCommGroupDiffSpace : NormedAddCommGroup (DiffSpace Hp Hm) :=
  NormedAddCommGroup.induced (DiffSpace Hp Hm) (WithLp 2 (Hp × Hm))
    (LinearEquiv.ofInjective (diffGenerator Hp Hm).toLinearMap Fact.out).symm
    (LinearEquiv.ofInjective (diffGenerator Hp Hm).toLinearMap Fact.out).symm.injective

/-- Associated Hilbert inner product space structure on `DiffSpace Hp Hm` transported from
`WithLp 2 (Hp × Hm)` along the inverse of `diffGenerator Hp Hm`. -/
instance instInnerProductSpaceDiffSpace : InnerProductSpace 𝕜 (DiffSpace Hp Hm) :=
  InnerProductSpace.induced
    (LinearEquiv.ofInjective (diffGenerator Hp Hm).toLinearMap Fact.out).symm

/-- Canonical linear isometric equivalence `WithLp 2 (Hp × Hm) ≃ₗᵢ[𝕜] DiffSpace Hp Hm` sending
`(fp, fm)` to `diffMk fp fm`. -/
@[expose] def diffIso : WithLp 2 (Hp × Hm) ≃ₗᵢ[𝕜] DiffSpace Hp Hm where
  toLinearEquiv := LinearEquiv.ofInjective (diffGenerator Hp Hm).toLinearMap Fact.out
  norm_map' p := by
    change ‖(LinearEquiv.ofInjective (diffGenerator Hp Hm).toLinearMap Fact.out).symm
      (LinearEquiv.ofInjective (diffGenerator Hp Hm).toLinearMap Fact.out p)‖ = ‖p‖
    rw [LinearEquiv.symm_apply_apply]

/-- Reproducing kernel Hilbert space instance on `DiffSpace Hp Hm` whose coercion to `X → V` agrees
pointwise with subtype inclusion. -/
instance instRKHSDiffSpace : RKHS 𝕜 (DiffSpace Hp Hm) X V where
  coeCLM :=
    (diffGenerator Hp Hm).comp (diffIso Hp Hm).symm.toContinuousLinearEquiv.toContinuousLinearMap
  coeCLM_injective :=
    (Fact.out : Function.Injective (diffGenerator Hp Hm)).comp (diffIso Hp Hm).symm.injective

/-- Sign-flip linear isometry `(fp, fm) ↦ (fp, -fm)` on `WithLp 2 (Hp × Hm)`. -/
@[expose] def prodSignSymmetry : WithLp 2 (Hp × Hm) ≃ₗᵢ[𝕜] WithLp 2 (Hp × Hm) where
  toFun p := WithLp.toLp 2 (p.ofLp.1, -p.ofLp.2)
  invFun p := WithLp.toLp 2 (p.ofLp.1, -p.ofLp.2)
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg p.ofLp.2))
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg p.ofLp.2))
  map_add' p q := WithLp.ofLp_injective 2 (Prod.ext rfl (neg_add p.ofLp.2 q.ofLp.2))
  map_smul' c p := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_neg c p.ofLp.2).symm)
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]; simp

variable {Hp Hm}

@[simp, grind =] theorem diffIso_apply (fp : Hp) (fm : Hm) :
    diffIso Hp Hm (WithLp.toLp 2 (fp, fm)) = diffMk fp fm := by rfl

@[simp, grind =] theorem diffIso_symm_diffMk (fp : Hp) (fm : Hm) :
    (diffIso Hp Hm).symm (diffMk fp fm) = WithLp.toLp 2 (fp, fm) :=
  (diffIso Hp Hm).symm_apply_apply (WithLp.toLp 2 (fp, fm))

/-- Every element of `DiffSpace Hp Hm` is of the form `diffMk fp fm`. -/
theorem exists_eq_diffMk (F : DiffSpace Hp Hm) : ∃ (fp : Hp) (fm : Hm), F = diffMk fp fm :=
  ⟨((diffIso Hp Hm).symm F).ofLp.1, ((diffIso Hp Hm).symm F).ofLp.2,
    ((diffIso Hp Hm).apply_symm_apply F).symm⟩

@[simp, grind =] theorem diffMk_eq_diffMk_iff {fp gp : Hp} {fm gm : Hm} :
    diffMk fp fm = diffMk gp gm ↔ fp = gp ∧ fm = gm := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  have hlp := congrArg (diffIso Hp Hm).symm h
  rw [diffIso_symm_diffMk, diffIso_symm_diffMk] at hlp
  exact ⟨congrArg (fun p ↦ p.ofLp.1) hlp, congrArg (fun p ↦ p.ofLp.2) hlp⟩

/-- Uniqueness of the decomposition `diffMk fp fm` when `diffGenerator Hp Hm` is injective. -/
theorem diffMk_injective :
    Function.Injective (Function.uncurry (diffMk (Hp := Hp) (Hm := Hm))) := by
  rintro ⟨fp, fm⟩ ⟨gp, gm⟩ h; obtain ⟨rfl, rfl⟩ := diffMk_eq_diffMk_iff.mp h; rfl

/-- Coercion of `F : DiffSpace Hp Hm` to `X → V` agrees with its ambient subtype value `F.1`. -/
theorem coe_diffSpace_eq_val (F : DiffSpace Hp Hm) : (⇑F : X → V) = F.val := by
  obtain ⟨fp, fm, rfl⟩ := exists_eq_diffMk F
  change diffGenerator Hp Hm ((diffIso Hp Hm).symm (diffMk fp fm)) = _
  rw [diffIso_symm_diffMk]; rfl

@[simp, grind =] theorem diffMk_apply (fp : Hp) (fm : Hm) (x : X) :
    diffMk fp fm x = fp x - fm x := by rw [coe_diffSpace_eq_val]; rfl

/-- Associated Hilbert inner product of `diffMk fp fm` and `diffMk gp gm` in `DiffSpace Hp Hm`. -/
@[simp, grind =] theorem inner_diffMk (fp gp : Hp) (fm gm : Hm) :
    ⟪diffMk fp fm, diffMk gp gm⟫_𝕜 = ⟪fp, gp⟫_𝕜 + ⟪fm, gm⟫_𝕜 := by
  change ⟪(diffIso Hp Hm).symm (diffMk fp fm), (diffIso Hp Hm).symm (diffMk gp gm)⟫_𝕜 = _
  rw [diffIso_symm_diffMk, diffIso_symm_diffMk, WithLp.prod_inner_apply]

/-- Squared Hilbert norm of `diffMk fp fm` in `DiffSpace Hp Hm`. -/
theorem norm_diffMk_sq (fp : Hp) (fm : Hm) : ‖diffMk fp fm‖ ^ 2 = ‖fp‖ ^ 2 + ‖fm‖ ^ 2 := by
  rw [← (diffIso Hp Hm).symm.norm_map, diffIso_symm_diffMk, WithLp.prod_norm_sq_eq_of_L2]; rfl

private theorem prodSignSymmetry_conj_diffMk (fp : Hp) (fm : Hm) :
    ((diffIso Hp Hm).symm.trans ((prodSignSymmetry (𝕜 := 𝕜) Hp Hm).trans
      (diffIso Hp Hm))).toContinuousLinearEquiv.toContinuousLinearMap (diffMk fp fm) =
      diffMk fp (-fm) := by simp [prodSignSymmetry]

variable (Hp Hm) in
/-- Canonical Krein space structure on `DiffSpace Hp Hm` with fundamental symmetry sending
`diffMk fp fm` to `diffMk fp (-fm)`. -/
instance instKreinSpaceDiffSpace : InnerProductSpace.KreinSpace 𝕜 (DiffSpace Hp Hm) where
  fundamentalSymmetry :=
    ((diffIso Hp Hm).symm.trans ((prodSignSymmetry (𝕜 := 𝕜) Hp Hm).trans
      (diffIso Hp Hm))).toContinuousLinearEquiv.toContinuousLinearMap
  inner_fundamentalSymmetry_left F G := by
    obtain ⟨fp, fm, rfl⟩ := exists_eq_diffMk F
    obtain ⟨gp, gm, rfl⟩ := exists_eq_diffMk G
    rw [prodSignSymmetry_conj_diffMk, prodSignSymmetry_conj_diffMk, inner_diffMk, inner_diffMk,
      inner_neg_left, inner_neg_right]
  fundamentalSymmetry_comp_self := by
    ext F; obtain ⟨fp, fm, rfl⟩ := exists_eq_diffMk F; simp [prodSignSymmetry]

@[simp, grind =] theorem fundamentalSymmetry_diffMk (fp : Hp) (fm : Hm) :
    InnerProductSpace.KreinSpace.fundamentalSymmetry (diffMk fp fm) = diffMk fp (-fm) :=
  prodSignSymmetry_conj_diffMk fp fm

/-- Linear-first Krein inner product on `DiffSpace Hp Hm`. -/
@[simp, grind =] theorem kreinInnerLeft_diffMk (fp gp : Hp) (fm gm : Hm) :
    InnerProductSpace.KreinSpace.kreinInnerLeft (DiffSpace Hp Hm) (diffMk fp fm) (diffMk gp gm) =
      ⟪gp, fp⟫_𝕜 - ⟪gm, fm⟫_𝕜 := by
  rw [InnerProductSpace.KreinSpace.kreinInnerLeft_apply, fundamentalSymmetry_diffMk,
    inner_diffMk, inner_neg_left, sub_eq_add_neg]

/-- Conjugate-first Krein inner product on `DiffSpace Hp Hm`. -/
@[simp, grind =] theorem kreinInner_diffMk (fp gp : Hp) (fm gm : Hm) :
    InnerProductSpace.KreinSpace.kreinInner (DiffSpace Hp Hm) (diffMk fp fm) (diffMk gp gm) =
      ⟪fp, gp⟫_𝕜 - ⟪fm, gm⟫_𝕜 := by
  rw [InnerProductSpace.KreinSpace.kreinInner_apply, fundamentalSymmetry_diffMk,
    inner_diffMk, inner_neg_left, sub_eq_add_neg]

/-- Action of `posProj` on `diffMk fp fm`, projecting onto the `Hp` component. -/
@[simp, grind =] theorem posProj_diffMk (fp : Hp) (fm : Hm) :
    InnerProductSpace.KreinSpace.posProj (DiffSpace Hp Hm) (diffMk fp fm) = diffMk fp 0 := by
  rw [InnerProductSpace.KreinSpace.posProj_apply, fundamentalSymmetry_diffMk, ← diffMk_add,
    add_neg_cancel, ← diffMk_smul, ← two_smul 𝕜 fp,
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0), smul_zero]

/-- Action of `negProj` on `diffMk fp fm`, projecting onto the `Hm` component. -/
@[simp, grind =] theorem negProj_diffMk (fp : Hp) (fm : Hm) :
    InnerProductSpace.KreinSpace.negProj (DiffSpace Hp Hm) (diffMk fp fm) = diffMk 0 fm := by
  rw [InnerProductSpace.KreinSpace.negProj_apply, fundamentalSymmetry_diffMk, ← diffMk_sub,
    sub_self, sub_neg_eq_add, ← diffMk_smul, ← two_smul 𝕜 fm,
    inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0), smul_zero]

/-- Characterization of the positive eigenspace `posSubmodule (DiffSpace Hp Hm)`. -/
@[simp, grind =] theorem mem_posSubmodule_diffMk_iff {fp : Hp} {fm : Hm} :
    diffMk fp fm ∈ InnerProductSpace.KreinSpace.posSubmodule (DiffSpace Hp Hm) ↔ fm = 0 := by
  rw [InnerProductSpace.KreinSpace.mem_posSubmodule_iff, fundamentalSymmetry_diffMk,
    diffMk_eq_diffMk_iff]
  simp only [true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero]⟩
  have hsum : fm + fm = 0 := by nth_rw 1 [← h]; exact neg_add_cancel fm
  rw [← two_smul 𝕜 fm, smul_eq_zero] at hsum
  exact hsum.resolve_left (two_ne_zero : (2 : 𝕜) ≠ 0)

/-- Characterization of the negative eigenspace `negSubmodule (DiffSpace Hp Hm)`. -/
@[simp, grind =] theorem mem_negSubmodule_diffMk_iff {fp : Hp} {fm : Hm} :
    diffMk fp fm ∈ InnerProductSpace.KreinSpace.negSubmodule (DiffSpace Hp Hm) ↔ fp = 0 := by
  rw [InnerProductSpace.KreinSpace.mem_negSubmodule_iff, fundamentalSymmetry_diffMk, ← diffMk_neg,
    diffMk_eq_diffMk_iff]
  simp only [and_true]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero]⟩
  have hsum : fp + fp = 0 := by nth_rw 2 [h]; exact add_neg_cancel fp
  rw [← two_smul 𝕜 fp, smul_eq_zero] at hsum
  exact hsum.resolve_left (two_ne_zero : (2 : 𝕜) ≠ 0)

end DisjointDiffSpace

section CompleteDiffSpace

variable {𝕜 X V Hp Hm : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup Hp] [InnerProductSpace 𝕜 Hp] [CompleteSpace Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace 𝕜 Hm] [CompleteSpace Hm]
  [RKHS 𝕜 Hp X V] [RKHS 𝕜 Hm X V] [Fact (Function.Injective (diffGenerator Hp Hm))]

variable (Hp Hm) in
/-- Completeness of `DiffSpace Hp Hm` inherited via `diffIso` when `Hp` and `Hm` are complete. -/
instance instCompleteSpaceDiffSpace : CompleteSpace (DiffSpace Hp Hm) :=
  (diffIso Hp Hm).toIsometryEquiv.completeSpace_iff.mp inferInstance

section CompleteV

variable [CompleteSpace V]

/-- Associated Hilbert reproducing kernel operator on `DiffSpace Hp Hm`. -/
theorem kerFun_diffSpace (x : X) (v : V) :
    RKHS.kerFun (DiffSpace Hp Hm) x v = diffMk (RKHS.kerFun Hp x v) (-RKHS.kerFun Hm x v) := by
  refine ext_inner_right 𝕜 fun F ↦ ?_
  obtain ⟨fp, fm, rfl⟩ := exists_eq_diffMk F
  rw [RKHS.kerFun_inner, diffMk_apply, inner_diffMk, inner_neg_left, RKHS.kerFun_inner,
    RKHS.kerFun_inner, inner_sub_right, sub_eq_add_neg]

/-- Associated positive semidefinite Hilbert reproducing kernel of `DiffSpace Hp Hm`. -/
theorem kernel_diffSpace : RKHS.kernel (DiffSpace Hp Hm) = RKHS.kernel Hp + RKHS.kernel Hm := by
  ext x y v
  rw [← RKHS.kerFun_apply, kerFun_diffSpace, diffMk_apply, RKHS.coe_neg, Pi.neg_apply,
    sub_neg_eq_add, RKHS.kerFun_apply, RKHS.kerFun_apply, Matrix.add_apply, add_apply]

/-- Krein reproducing kernel operator on `DiffSpace Hp Hm`. -/
theorem kreinKerFun_diffSpace (x : X) (v : V) :
    kreinKerFun (DiffSpace Hp Hm) x v = diffMk (RKHS.kerFun Hp x v) (RKHS.kerFun Hm x v) := by
  rw [kreinKerFun_def, ContinuousLinearMap.comp_apply, kerFun_diffSpace,
    fundamentalSymmetry_diffMk, neg_neg]

/-- Alpay difference kernel formula `kreinKernel (DiffSpace Hp Hm) = kernel Hp - kernel Hm`. -/
@[simp] theorem kreinKernel_diffSpace :
    kreinKernel (DiffSpace Hp Hm) = RKHS.kernel Hp - RKHS.kernel Hm := by
  ext x y v
  rw [← kreinKerFun_apply, kreinKerFun_diffSpace, diffMk_apply, RKHS.kerFun_apply,
    RKHS.kerFun_apply, Matrix.sub_apply, sub_apply]

end CompleteV

end CompleteDiffSpace

section ScalarDiffSpace

variable {𝕜 X Hp Hm : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Hp] [InnerProductSpace 𝕜 Hp] [CompleteSpace Hp]
  [NormedAddCommGroup Hm] [InnerProductSpace 𝕜 Hm] [CompleteSpace Hm]
  [RKHS 𝕜 Hp X 𝕜] [RKHS 𝕜 Hm X 𝕜] [Fact (Function.Injective (diffGenerator Hp Hm))]

/-- Scalar Krein reproducing kernel vector in `DiffSpace Hp Hm` (`V = 𝕜`). -/
theorem kreinScalarKer_diffSpace (x : X) :
    kreinScalarKer (DiffSpace Hp Hm) x = diffMk (RKHS.kerFun Hp x 1) (RKHS.kerFun Hm x 1) := by
  rw [kreinScalarKer_def, kreinKerFun_diffSpace]

end ScalarDiffSpace

/-! ### Concrete non-degenerate indefinite witness on `Bool` -/

section NonVacuityWitness

variable (𝕜 : Type*) [RCLike 𝕜]

private def boolIndTrue : Bool → 𝕜 := fun b ↦ if b then 1 else 0

private def boolIndFalse : Bool → 𝕜 := fun b ↦ if b then 0 else 1

/-- Rank-one positive semidefinite kernel supported on `true : Bool`. -/
def boolPosKernel : Matrix Bool Bool (𝕜 →L[𝕜] 𝕜) := RKHS.outerKernel 𝕜 (boolIndTrue 𝕜)

/-- Rank-one positive semidefinite kernel supported on `false : Bool`. -/
def boolNegKernel : Matrix Bool Bool (𝕜 →L[𝕜] 𝕜) := RKHS.outerKernel 𝕜 (boolIndFalse 𝕜)

/-- Positive semidefiniteness instance for `boolPosKernel 𝕜`. -/
instance instFactPosSemidefBoolPosKernel : Fact (boolPosKernel 𝕜).PosSemidef :=
  ⟨RKHS.posSemidef_outerKernel 𝕜 (boolIndTrue 𝕜)⟩

/-- Positive semidefiniteness instance for `boolNegKernel 𝕜`. -/
instance instFactPosSemidefBoolNegKernel : Fact (boolNegKernel 𝕜).PosSemidef :=
  ⟨RKHS.posSemidef_outerKernel 𝕜 (boolIndFalse 𝕜)⟩

private theorem apply_false_eq_zero_of_mem_ofKernel_boolPosKernel
    (fp : RKHS.OfKernel (boolPosKernel 𝕜)) : fp false = 0 := by
  have hdiag : RKHS.kernel (RKHS.OfKernel (boolPosKernel 𝕜)) false false = 0 := by
    rw [RKHS.OfKernel.kernel_ofKernel, boolPosKernel, RKHS.outerKernel_apply, boolIndTrue]; simp
  have hle := RKHS.norm_apply_le fp false
  rw [hdiag, norm_zero, Real.sqrt_zero, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private theorem apply_true_eq_zero_of_mem_ofKernel_boolNegKernel
    (fm : RKHS.OfKernel (boolNegKernel 𝕜)) : fm true = 0 := by
  have hdiag : RKHS.kernel (RKHS.OfKernel (boolNegKernel 𝕜)) true true = 0 := by
    rw [RKHS.OfKernel.kernel_ofKernel, boolNegKernel, RKHS.outerKernel_apply, boolIndFalse]; simp
  have hle := RKHS.norm_apply_le fm true
  rw [hdiag, norm_zero, Real.sqrt_zero, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- Injectivity of `diffGenerator` for the disjoint rank-one spaces on `Bool`. -/
theorem injective_diffGenerator_boolKernel : Function.Injective
    (diffGenerator (RKHS.OfKernel (boolPosKernel 𝕜)) (RKHS.OfKernel (boolNegKernel 𝕜))) := by
  rw [injective_diffGenerator_iff]; intro fp fm hfg
  have hfalse := apply_false_eq_zero_of_mem_ofKernel_boolPosKernel 𝕜 fp
  have htrue := apply_true_eq_zero_of_mem_ofKernel_boolNegKernel 𝕜 fm
  refine ⟨RKHS.ext fun b ↦ ?_, RKHS.ext fun b ↦ ?_⟩
  · cases b <;> [simpa using hfalse; simpa [congrFun hfg true] using htrue]
  · cases b <;> [simpa [← congrFun hfg false] using hfalse; simpa using htrue]

/-- `Fact` wrapper for `injective_diffGenerator_boolKernel 𝕜`. -/
instance instFactInjectiveDiffGeneratorBoolKernel : Fact (Function.Injective
    (diffGenerator (RKHS.OfKernel (boolPosKernel 𝕜)) (RKHS.OfKernel (boolNegKernel 𝕜)))) :=
  ⟨injective_diffGenerator_boolKernel 𝕜⟩

/-- Concrete two-point Alpay difference space over `Bool`, realizing a genuinely indefinite
complete scalar reproducing kernel Krein space over any `RCLike` scalar field `𝕜`. -/
abbrev BoolDiffSpace : Type _ :=
  DiffSpace (RKHS.OfKernel (boolPosKernel 𝕜)) (RKHS.OfKernel (boolNegKernel 𝕜))

/-- Non-vacuity and genuine indefiniteness witness: `BoolDiffSpace 𝕜` simultaneously contains a
strictly positive vector in `posSubmodule`, a strictly negative vector in `negSubmodule`, and a
nonzero neutral (isotropic) vector whose Krein self-inner product vanishes. -/
theorem exists_indefinite_vectors_boolDiffSpace :
    ∃ (up um u0 : BoolDiffSpace 𝕜),
      up ∈ InnerProductSpace.KreinSpace.posSubmodule (BoolDiffSpace 𝕜) ∧
      0 < RCLike.re (InnerProductSpace.KreinSpace.kreinInner (BoolDiffSpace 𝕜) up up) ∧
      um ∈ InnerProductSpace.KreinSpace.negSubmodule (BoolDiffSpace 𝕜) ∧
      RCLike.re (InnerProductSpace.KreinSpace.kreinInner (BoolDiffSpace 𝕜) um um) < 0 ∧
      u0 ≠ 0 ∧ InnerProductSpace.KreinSpace.kreinInner (BoolDiffSpace 𝕜) u0 u0 = 0 := by
  let ep := RKHS.kerFun (RKHS.OfKernel (boolPosKernel 𝕜)) true 1
  let em := RKHS.kerFun (RKHS.OfKernel (boolNegKernel 𝕜)) false 1
  have hep_true : ep true = 1 := by
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, boolPosKernel, RKHS.outerKernel_apply]
    simp [boolIndTrue]
  have hem_false : em false = 1 := by
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, boolNegKernel, RKHS.outerKernel_apply]
    simp [boolIndFalse]
  have hep_inner : ⟪ep, ep⟫_𝕜 = 1 := by
    rw [RKHS.kerFun_inner, hep_true, RCLike.inner_apply, map_one, mul_one]
  have hem_inner : ⟪em, em⟫_𝕜 = 1 := by
    rw [RKHS.kerFun_inner, hem_false, RCLike.inner_apply, map_one, mul_one]
  refine ⟨diffMk ep 0, diffMk 0 em, diffMk ep em, mem_posSubmodule_diffMk_iff.mpr rfl, ?_,
    mem_negSubmodule_diffMk_iff.mpr rfl, ?_, ?_, ?_⟩
  · rw [kreinInner_diffMk, hep_inner, inner_zero_left, sub_zero, RCLike.one_re]; exact zero_lt_one
  · rw [kreinInner_diffMk, inner_zero_left, hem_inner, zero_sub, map_neg, RCLike.one_re]
    exact neg_one_lt_zero
  · intro h0
    have hval := congrArg (fun F : BoolDiffSpace 𝕜 ↦ F true) h0
    rw [diffMk_apply, hep_true, apply_true_eq_zero_of_mem_ofKernel_boolNegKernel 𝕜 em,
      sub_zero] at hval
    simp only [RKHS.coe_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  · rw [kreinInner_diffMk, hep_inner, hem_inner, sub_self]

end NonVacuityWitness

end RKHS
