module

public import PaperLib.Analysis.InnerProductSpace.PowerOrder
public import PaperLib.Analysis.NestAlgebra.Basic
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.InnerProductSpace.ParrottCompletion
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Finite Subspace Chains and the Power--Arveson Nilpotent Distance Formula

This module develops Hilbert-space projection order bridges, matrix-to-Euclidean-operator bridges
for positive semidefiniteness and the modulus `|X| = CFC.sqrt (Xᴴ * X)`, finite closed subspace
and projection chains, and Power's finite-step version of Arveson's distance formula for the
operator-norm distance `powNilpotentDist n A` from `A : H →L[𝕜] H` to `{N : H →L[𝕜] H | N ^ n = 0}`.

Given a bounded operator `A` on a complete Hilbert space `H` over `RCLike 𝕜` and `n > 0`,
downward induction using Parrott's contraction completion
(`ContinuousLinearMap.exists_parrottCompletion`) shows that for any finite chain
`0 = K₀ ≤ K₁ ≤ ... ≤ Kₙ = H` of closed subspaces and any bound `c` satisfying
`‖Kⱼᗮ.proj * A * Kⱼ₊₁.proj‖ ≤ c` for every `j < n`, there exists `R : H →L[𝕜] H`
with `‖R‖ ≤ c` and `(A - R) ^ n = 0`. Combining this with the image-closure chain of any `N`
satisfying `N ^ n = 0` yields the Power--Arveson distance formula:
$$\inf \{\|A - N\| : N^n = 0\} = \inf_{0 = P_0 \le \dots \le P_n = I}
  \max_{0 \le j < n} \|P_j^\perp A P_{j+1}\|.$$

## Main declarations

* `ContinuousLinearMap.norm_modulus_comp_adjoint_modulus_eq`,
  `ContinuousLinearMap.norm_modulus_mul_adjoint_modulus`: modulus product norm identity
  `‖|X| ∘L |Y†|‖ = ‖X ∘L Y‖`.
* `ClosedSubmodule.proj_le_proj_iff`, `StarProjection.nonneg_of_isStarProjection`,
  `StarProjection.loewner_le_one`, `StarProjection.loewner_le_iff_mul_eq_left`,
  `StarProjection.loewner_le_iff_mul_eq_right`, `StarProjection.isStarProjection_sub_of_loewner_le`,
  `StarProjection.loewner_le_iff_isStarProjection_sub`: Loewner-order projection bridges on
  `H →L[𝕜] H`.
* `Matrix.PosSemidef.nonneg_toEuclideanCLM`, `Matrix.toEuclideanCLM_isStarProjection_iff`,
  `Matrix.toEuclideanCLM_cfcSqrt_nonneg`,
  `Matrix.PosSemidef.toEuclideanCLM_cfcSqrt_mul_self`,
  `Matrix.PosSemidef.toEuclideanCLM_cfcSqrt_eq`, `Matrix.toEuclideanCLM_modulus`,
  `Matrix.l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt`: `Matrix.toEuclideanCLM` bridges
  for projections, `CFC.sqrt`, and the matrix modulus norm identity
  `‖CFC.sqrt (Xᴴ * X) * CFC.sqrt (Y * Yᴴ)‖ = ‖X * Y‖` (complementing
  `Matrix.toEuclideanCLM_nonneg_iff` and `Matrix.toEuclideanCLM_le_iff` from `PowerOrder`).
* `ClosedSubmodule.IsFiniteChain`, `ClosedSubmodule.IsFiniteChain.orthogonal`,
  `ClosedSubmodule.IsFiniteChain.toNestPartition`, `StarProjection.IsFiniteProjChain`,
  `StarProjection.IsFiniteProjChain.toFiniteChain`, `ClosedSubmodule.isFiniteProjChain_proj_iff`:
  finite chains of closed subspaces and orthogonal projections.
* `ContinuousLinearMap.powNilpotentDist`, `ContinuousLinearMap.powNilpotentDist_nonneg`,
  `ContinuousLinearMap.powNilpotentDist_le_norm_sub`,
  `ContinuousLinearMap.powNilpotentDist_le_norm`,
  `ContinuousLinearMap.abs_powNilpotentDist_sub_le`, `ContinuousLinearMap.powNilpotentDist_smul`,
  `ContinuousLinearMap.powNilpotentDist_conj_linearIsometryEquiv`,
  `ContinuousLinearMap.powNilpotentDist_one_nat`, `ContinuousLinearMap.powNilpotentDist_one`,
  `ContinuousLinearMap.exists_pow_eq_zero_norm_sub_le_of_isFiniteChain`,
  `ContinuousLinearMap.powNilpotentDist_eq_sInf_isFiniteChain`,
  `ContinuousLinearMap.powNilpotentDist_eq_sInf_isFiniteProjChain`: operator distance to index-`n`
  nilpotents and the Power--Arveson distance formula.
* `ClosedSubmodule.isFiniteChain_fin2Chain`, `ClosedSubmodule.not_isFiniteChain_const_top`,
  `ContinuousLinearMap.powNilpotentDist_rankOne_shift_fin_two`,
  `ContinuousLinearMap.powNilpotentDist_one_fin_two`: concrete positive and negative witnesses on
  `EuclideanSpace 𝕜 (Fin 2)`.

## References

* Michiya Mori, *On the distance from a matrix to nilpotents*, arXiv:2307.04463 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace SubspaceLattice NestAlgebra
open scoped ComplexOrder InnerProduct InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-! ### Modulus Product Norm Identity -/

namespace ContinuousLinearMap

section ModulusProduct

variable {𝕜 E₁ E₂ E₃ H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃] [CompleteSpace E₃]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Modulus product norm identity for bounded Hilbert-space operators:
`‖X.modulus ∘L (Y†).modulus‖ = ‖X ∘L Y‖`. -/
theorem norm_modulus_comp_adjoint_modulus_eq (X : E₂ →L[𝕜] E₃) (Y : E₁ →L[𝕜] E₂) :
    ‖X.modulus ∘L (Y†).modulus‖ = ‖X ∘L Y‖ := by
  rw [norm_modulus_comp, norm_comp_modulus, adjoint_adjoint]

/-- Endomorphism form of the modulus product norm identity:
`‖X.modulus * (Y†).modulus‖ = ‖X * Y‖`. -/
theorem norm_modulus_mul_adjoint_modulus (X Y : H →L[𝕜] H) :
    ‖X.modulus * (Y†).modulus‖ = ‖X * Y‖ :=
  norm_modulus_comp_adjoint_modulus_eq X Y

end ModulusProduct

end ContinuousLinearMap

/-! ### Loewner Order Bridges for Projections -/

section ProjectionOrderBridges

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

namespace ClosedSubmodule

/-- Orthogonal projections preserve and reflect inclusion in the Loewner order. -/
theorem proj_le_proj_iff {K₁ K₂ : ClosedSubmodule 𝕜 H} :
    K₁.proj ≤ K₂.proj ↔ K₁ ≤ K₂ := by
  rw [proj_def, proj_def, Submodule.starProjection_le_starProjection_iff,
    toSubmodule_le_toSubmodule]

end ClosedSubmodule

namespace StarProjection

variable {P Q : H →L[𝕜] H}

/-- Every orthogonal projection is positive in the Loewner order. -/
theorem nonneg_of_isStarProjection (hP : IsStarProjection P) : 0 ≤ P := by
  have hK : (ClosedSubmodule.ofStarProjection ⟨P, hP⟩).proj = P :=
    ClosedSubmodule.proj_ofStarProjection ⟨P, hP⟩
  rw [← hK, ← ClosedSubmodule.proj_bot, ClosedSubmodule.proj_le_proj_iff]
  exact bot_le

/-- Every orthogonal projection is at most `1` in the Loewner order. -/
theorem loewner_le_one (hP : IsStarProjection P) : P ≤ 1 := by
  have hK : (ClosedSubmodule.ofStarProjection ⟨P, hP⟩).proj = P :=
    ClosedSubmodule.proj_ofStarProjection ⟨P, hP⟩
  rw [← hK, ← ClosedSubmodule.proj_top, ClosedSubmodule.proj_le_proj_iff]
  exact le_top

/-- Loewner order on orthogonal projections is equivalent to left absorption `P * Q = P`. -/
theorem loewner_le_iff_mul_eq_left (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ P * Q = P := by
  have hK₁ : (ClosedSubmodule.ofStarProjection ⟨P, hP⟩).proj = P :=
    ClosedSubmodule.proj_ofStarProjection ⟨P, hP⟩
  have hK₂ : (ClosedSubmodule.ofStarProjection ⟨Q, hQ⟩).proj = Q :=
    ClosedSubmodule.proj_ofStarProjection ⟨Q, hQ⟩
  rw [← hK₁, ← hK₂, ClosedSubmodule.proj_le_proj_iff, ClosedSubmodule.proj_le_iff_mul_eq_left]

/-- Loewner order on orthogonal projections is equivalent to right absorption `Q * P = P`. -/
theorem loewner_le_iff_mul_eq_right (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ Q * P = P := by
  have hK₁ : (ClosedSubmodule.ofStarProjection ⟨P, hP⟩).proj = P :=
    ClosedSubmodule.proj_ofStarProjection ⟨P, hP⟩
  have hK₂ : (ClosedSubmodule.ofStarProjection ⟨Q, hQ⟩).proj = Q :=
    ClosedSubmodule.proj_ofStarProjection ⟨Q, hQ⟩
  rw [← hK₁, ← hK₂, ClosedSubmodule.proj_le_proj_iff, ClosedSubmodule.proj_le_iff_mul_eq_right]

/-- If `P ≤ Q` are orthogonal projections, then `Q - P` is an orthogonal projection. -/
theorem isStarProjection_sub_of_loewner_le (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P ≤ Q) : IsStarProjection (Q - P) := by
  have hK₁ : (ClosedSubmodule.ofStarProjection ⟨P, hP⟩).proj = P :=
    ClosedSubmodule.proj_ofStarProjection ⟨P, hP⟩
  have hK₂ : (ClosedSubmodule.ofStarProjection ⟨Q, hQ⟩).proj = Q :=
    ClosedSubmodule.proj_ofStarProjection ⟨Q, hQ⟩
  rw [← hK₁, ← hK₂] at hPQ ⊢
  exact ClosedSubmodule.proj_sub_proj_isStarProjection_of_le
    (ClosedSubmodule.proj_le_proj_iff.mp hPQ)

/-- Between orthogonal projections `P, Q`, `P ≤ Q` holds iff `Q - P` is a $*$-projection. -/
theorem loewner_le_iff_isStarProjection_sub (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ IsStarProjection (Q - P) :=
  ⟨isStarProjection_sub_of_loewner_le hP hQ, fun hsub ↦
    ContinuousLinearMap.le_def.mpr
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_of_isStarProjection hsub))⟩

end StarProjection

end ProjectionOrderBridges

/-! ### Matrix to Euclidean Operator Bridges -/

namespace Matrix

section MatrixBridges

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- `Matrix.toEuclideanCLM` maps positive semidefinite matrices to Loewner-nonnegative
operators. -/
theorem PosSemidef.nonneg_toEuclideanCLM {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    (0 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) ≤ toEuclideanCLM (𝕜 := 𝕜) A :=
  (toEuclideanCLM_nonneg_iff A).mpr hA.nonneg

/-- `toEuclideanCLM P` is a $*$-projection if and only if `P` is a $*$-projection matrix. -/
theorem toEuclideanCLM_isStarProjection_iff {P : Matrix ι ι 𝕜} :
    IsStarProjection (toEuclideanCLM (𝕜 := 𝕜) P) ↔ IsStarProjection P := by
  have hinj : Function.Injective (toEuclideanCLM (n := ι) (𝕜 := 𝕜)) :=
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).injective
  simp only [isStarProjection_iff', ← map_mul, ← map_star]
  exact ⟨fun ⟨hid, hsa⟩ ↦ ⟨hinj hid, hinj hsa⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg _ hid, congrArg _ hsa⟩⟩

/-- `toEuclideanCLM (CFC.sqrt A)` is Loewner-nonnegative for every matrix `A` over `RCLike 𝕜`. -/
theorem toEuclideanCLM_cfcSqrt_nonneg (A : Matrix ι ι 𝕜) :
    (0 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) ≤
      toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) :=
  (toEuclideanCLM_nonneg_iff (CFC.sqrt A)).mpr (CFC.sqrt_nonneg A)

/-- Squaring `toEuclideanCLM (CFC.sqrt A)` recovers `toEuclideanCLM A` for positive
semidefinite `A`. -/
theorem PosSemidef.toEuclideanCLM_cfcSqrt_mul_self {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) * toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A) =
      toEuclideanCLM (𝕜 := 𝕜) A := by
  rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- For complex matrices, `toEuclideanCLM` commutes with `CFC.sqrt` on positive semidefinite
matrices. -/
theorem PosSemidef.toEuclideanCLM_cfcSqrt_eq {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt A) = CFC.sqrt (toEuclideanCLM (𝕜 := ℂ) A) :=
  (CFC.sqrt_unique (PosSemidef.toEuclideanCLM_cfcSqrt_mul_self hA)
    (toEuclideanCLM_cfcSqrt_nonneg A)).symm

/-- `toEuclideanCLM` identifies `CFC.sqrt (Aᴴ * A)` with the operator modulus
`(toEuclideanCLM A).modulus` over any `RCLike 𝕜`. -/
theorem toEuclideanCLM_modulus (A : Matrix ι ι 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt (Aᴴ * A)) = (toEuclideanCLM (𝕜 := 𝕜) A).modulus := by
  refine ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩
  · rw [← ContinuousLinearMap.nonneg_iff_isPositive, toEuclideanCLM_nonneg_iff]
    exact CFC.sqrt_nonneg (Aᴴ * A)
  · rw [← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self (Aᴴ * A) (posSemidef_conjTranspose_mul_self A).nonneg,
      map_mul, ← adjoint_toEuclideanCLM, ContinuousLinearMap.mul_def]

/-- Matrix modulus product norm identity in the Euclidean operator norm:
`‖CFC.sqrt (Xᴴ * X) * CFC.sqrt (Y * Yᴴ)‖ = ‖X * Y‖`. -/
theorem l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt (X Y : Matrix ι ι 𝕜) :
    ‖CFC.sqrt (Xᴴ * X) * CFC.sqrt (Y * Yᴴ)‖ = ‖X * Y‖ := by
  have hY : Y * Yᴴ = Yᴴᴴ * Yᴴ := by rw [conjTranspose_conjTranspose]
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := 𝕜), map_mul, toEuclideanCLM_modulus, hY,
    toEuclideanCLM_modulus, ← adjoint_toEuclideanCLM,
    ContinuousLinearMap.norm_modulus_mul_adjoint_modulus, ← map_mul, l2_opNorm_toEuclideanCLM]

end MatrixBridges

end Matrix

/-! ### Finite Subspace Chains and Finite Projection Chains -/

section FiniteChains

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace ClosedSubmodule

/-- A finite subspace chain `K : Fin (n + 1) → ClosedSubmodule 𝕜 H` satisfies
`K 0 = ⊥`, `Monotone K`, and `K (Fin.last n) = ⊤`. -/
@[expose]
def IsFiniteChain {n : ℕ} (K : Fin (n + 1) → ClosedSubmodule 𝕜 H) : Prop :=
  K 0 = ⊥ ∧ Monotone K ∧ K (Fin.last n) = ⊤

lemma isFiniteChain_def {n : ℕ} (K : Fin (n + 1) → ClosedSubmodule 𝕜 H) :
    IsFiniteChain K = (K 0 = ⊥ ∧ Monotone K ∧ K (Fin.last n) = ⊤) := rfl

@[grind =] lemma isFiniteChain_iff {n : ℕ} {K : Fin (n + 1) → ClosedSubmodule 𝕜 H} :
    IsFiniteChain K ↔ K 0 = ⊥ ∧ Monotone K ∧ K (Fin.last n) = ⊤ := Iff.rfl

lemma IsFiniteChain.apply_zero {n : ℕ} {K : Fin (n + 1) → ClosedSubmodule 𝕜 H}
    (hK : IsFiniteChain K) : K 0 = ⊥ := hK.1

lemma IsFiniteChain.monotone {n : ℕ} {K : Fin (n + 1) → ClosedSubmodule 𝕜 H}
    (hK : IsFiniteChain K) : Monotone K := hK.2.1

lemma IsFiniteChain.apply_last {n : ℕ} {K : Fin (n + 1) → ClosedSubmodule 𝕜 H}
    (hK : IsFiniteChain K) : K (Fin.last n) = ⊤ := hK.2.2

/-- The reversed orthogonal-complement chain `k ↦ (K k.rev)ᗮ` of a finite subspace chain. -/
theorem IsFiniteChain.orthogonal {n : ℕ} {K : Fin (n + 1) → ClosedSubmodule 𝕜 H}
    (hK : IsFiniteChain K) : IsFiniteChain (fun k ↦ (K k.rev)ᗮ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hK.apply_last]
  · intro i j hij
    exact ClosedSubmodule.orthogonal_le (hK.monotone (Fin.rev_le_rev.mpr hij))
  · simp [hK.apply_zero]

/-- Bundle a finite subspace chain as a `NestPartition` of `Set.univ`. -/
@[expose]
def IsFiniteChain.toNestPartition {n : ℕ}
    {K : Fin (n + 1) → ClosedSubmodule 𝕜 H} (hK : IsFiniteChain K) :
    NestPartition (Set.univ : Set (ClosedSubmodule 𝕜 H)) where
  len := n
  proj := K
  mem _ := Set.mem_univ _
  mono := hK.monotone
  proj_zero := hK.apply_zero
  proj_last := hK.apply_last

end ClosedSubmodule

namespace StarProjection

variable [CompleteSpace H]

/-- A finite projection chain `P : Fin (n + 1) → (H →L[𝕜] H)` consists of $*$-projections
satisfying `P 0 = 0`, `Monotone P` (Loewner order), and `P (Fin.last n) = 1`. -/
@[expose]
def IsFiniteProjChain {n : ℕ} (P : Fin (n + 1) → (H →L[𝕜] H)) : Prop :=
  (∀ k, IsStarProjection (P k)) ∧ P 0 = 0 ∧ Monotone P ∧ P (Fin.last n) = 1

lemma isFiniteProjChain_def {n : ℕ} (P : Fin (n + 1) → (H →L[𝕜] H)) :
    IsFiniteProjChain P =
      ((∀ k, IsStarProjection (P k)) ∧ P 0 = 0 ∧ Monotone P ∧ P (Fin.last n) = 1) := rfl

@[grind =] lemma isFiniteProjChain_iff {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)} :
    IsFiniteProjChain P ↔
      (∀ k, IsStarProjection (P k)) ∧ P 0 = 0 ∧ Monotone P ∧ P (Fin.last n) = 1 := Iff.rfl

lemma IsFiniteProjChain.isStarProjection {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) (k : Fin (n + 1)) : IsStarProjection (P k) := hP.1 k

lemma IsFiniteProjChain.apply_zero {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) : P 0 = 0 := hP.2.1

lemma IsFiniteProjChain.monotone {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) : Monotone P := hP.2.2.1

lemma IsFiniteProjChain.apply_last {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) : P (Fin.last n) = 1 := hP.2.2.2

/-- Closed-subspace finite chain extracted from a finite projection chain via
`ClosedSubmodule.ofStarProjection`. -/
@[expose]
def IsFiniteProjChain.toFiniteChain {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) : Fin (n + 1) → ClosedSubmodule 𝕜 H :=
  fun k ↦ ClosedSubmodule.ofStarProjection ⟨P k, hP.isStarProjection k⟩

@[simp] lemma IsFiniteProjChain.proj_toFiniteChain {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) (k : Fin (n + 1)) : (hP.toFiniteChain k).proj = P k :=
  ClosedSubmodule.proj_ofStarProjection ⟨P k, hP.isStarProjection k⟩

/-- A finite projection chain's induced subspaces form a `ClosedSubmodule.IsFiniteChain`. -/
theorem IsFiniteProjChain.isFiniteChain_toFiniteChain {n : ℕ} {P : Fin (n + 1) → (H →L[𝕜] H)}
    (hP : IsFiniteProjChain P) : ClosedSubmodule.IsFiniteChain hP.toFiniteChain := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ClosedSubmodule.proj_eq_iff, hP.proj_toFiniteChain, ClosedSubmodule.proj_bot,
      hP.apply_zero]
  · intro i j hij
    rw [← ClosedSubmodule.proj_le_proj_iff, hP.proj_toFiniteChain, hP.proj_toFiniteChain]
    exact hP.monotone hij
  · rw [← ClosedSubmodule.proj_eq_iff, hP.proj_toFiniteChain, ClosedSubmodule.proj_top,
      hP.apply_last]

end StarProjection

namespace ClosedSubmodule

/-- The orthogonal projections of `K : Fin (n + 1) → ClosedSubmodule 𝕜 H` form a finite
projection chain iff `K` is a finite subspace chain. -/
theorem isFiniteProjChain_proj_iff [CompleteSpace H] {n : ℕ}
    {K : Fin (n + 1) → ClosedSubmodule 𝕜 H} :
    StarProjection.IsFiniteProjChain (fun k ↦ (K k).proj) ↔ IsFiniteChain K := by
  refine ⟨fun hK ↦ ⟨?_, fun i j hij ↦ ?_, ?_⟩, fun hK ↦ ⟨fun k ↦ isStarProjection_proj (K k),
    ?_, fun i j hij ↦ ?_, ?_⟩⟩
  · rw [← proj_eq_iff, proj_bot]; exact hK.apply_zero
  · rw [← proj_le_proj_iff]; exact hK.monotone hij
  · rw [← proj_eq_iff, proj_top]; exact hK.apply_last
  · dsimp only; rw [hK.apply_zero, proj_bot]
  · rw [proj_le_proj_iff]; exact hK.monotone hij
  · dsimp only; rw [hK.apply_last, proj_top]

end ClosedSubmodule

end FiniteChains

/-! ### Operator Distance to Index-`n` Nilpotents and Power--Arveson Formula -/

namespace ContinuousLinearMap

section PowNilpotentDistBasic

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator-norm distance `powNilpotentDist n A` from `A : E →L[𝕜] E` to the set of
operators `N : E →L[𝕜] E` satisfying `N ^ n = 0`. -/
@[expose]
noncomputable def powNilpotentDist (n : ℕ) (A : E →L[𝕜] E) : ℝ :=
  sInf ((fun N : E →L[𝕜] E ↦ ‖A - N‖) '' {N : E →L[𝕜] E | N ^ n = 0})

lemma powNilpotentDist_def (n : ℕ) (A : E →L[𝕜] E) :
    powNilpotentDist n A =
      sInf ((fun N : E →L[𝕜] E ↦ ‖A - N‖) '' {N : E →L[𝕜] E | N ^ n = 0}) := rfl

private lemma bddBelow_powNilpotentDist (n : ℕ) (A : E →L[𝕜] E) :
    BddBelow ((fun N : E →L[𝕜] E ↦ ‖A - N‖) '' {N : E →L[𝕜] E | N ^ n = 0}) :=
  ⟨0, by rintro _ ⟨N, _, rfl⟩; exact norm_nonneg _⟩

private lemma nonempty_powNilpotentDist {n : ℕ} (hn : 0 < n) (A : E →L[𝕜] E) :
    ((fun N : E →L[𝕜] E ↦ ‖A - N‖) '' {N : E →L[𝕜] E | N ^ n = 0}).Nonempty :=
  ⟨‖A - 0‖, 0, zero_pow hn.ne', rfl⟩

/-- `powNilpotentDist 1 A` equals `‖A‖` since `N ^ 1 = 0` holds iff `N = 0`. -/
@[simp] theorem powNilpotentDist_one_nat (A : E →L[𝕜] E) :
    powNilpotentDist 1 A = ‖A‖ := by
  have hset : {N : E →L[𝕜] E | N ^ 1 = 0} = {0} := by
    ext N; simp [pow_one]
  rw [powNilpotentDist_def, hset, Set.image_singleton, sub_zero, csInf_singleton]

/-- Nonnegativity of `powNilpotentDist n A`. -/
theorem powNilpotentDist_nonneg (n : ℕ) (A : E →L[𝕜] E) : 0 ≤ powNilpotentDist n A := by
  by_cases hne : ((fun N : E →L[𝕜] E ↦ ‖A - N‖) '' {N : E →L[𝕜] E | N ^ n = 0}).Nonempty
  · exact le_csInf hne (by rintro _ ⟨N, _, rfl⟩; exact norm_nonneg _)
  · rw [powNilpotentDist_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Upper bound `powNilpotentDist n A ≤ ‖A - N‖` for any `N` with `N ^ n = 0`. -/
theorem powNilpotentDist_le_norm_sub {n : ℕ} {A N : E →L[𝕜] E} (hN : N ^ n = 0) :
    powNilpotentDist n A ≤ ‖A - N‖ :=
  csInf_le (bddBelow_powNilpotentDist n A) ⟨N, hN, rfl⟩

/-- Upper bound `powNilpotentDist n A ≤ ‖A‖` whenever `0 < n`. -/
theorem powNilpotentDist_le_norm {n : ℕ} (hn : 0 < n) (A : E →L[𝕜] E) :
    powNilpotentDist n A ≤ ‖A‖ := by
  simpa only [sub_zero] using powNilpotentDist_le_norm_sub (A := A) (zero_pow hn.ne')

/-- `powNilpotentDist n` is 1-Lipschitz in operator norm for `0 < n`. -/
theorem abs_powNilpotentDist_sub_le {n : ℕ} (hn : 0 < n) (A B : E →L[𝕜] E) :
    |powNilpotentDist n A - powNilpotentDist n B| ≤ ‖A - B‖ := by
  have hle : ∀ X Y : E →L[𝕜] E, powNilpotentDist n X - powNilpotentDist n Y ≤ ‖X - Y‖ := by
    intro X Y
    rw [sub_le_comm]
    refine le_csInf (nonempty_powNilpotentDist hn Y) ?_
    rintro _ ⟨N, hN, rfl⟩
    rw [sub_le_comm]
    calc powNilpotentDist n X - ‖Y - N‖
        ≤ ‖X - N‖ - ‖Y - N‖ := sub_le_sub_right (powNilpotentDist_le_norm_sub hN) _
      _ ≤ ‖(X - N) - (Y - N)‖ := norm_sub_norm_le _ _
      _ = ‖X - Y‖ := by rw [sub_sub_sub_cancel_right]
  exact abs_sub_le_iff.mpr ⟨hle A B, by simpa only [norm_sub_rev] using hle B A⟩

/-- Positive homogeneity of `powNilpotentDist n`: `powNilpotentDist n (c • A) = ‖c‖ * ...`. -/
theorem powNilpotentDist_smul {n : ℕ} (hn : 0 < n) (c : 𝕜) (A : E →L[𝕜] E) :
    powNilpotentDist n (c • A) = ‖c‖ * powNilpotentDist n A := by
  have hle_smul : ∀ (a : 𝕜) (B : E →L[𝕜] E),
      a ≠ 0 → powNilpotentDist n (a • B) ≤ ‖a‖ * powNilpotentDist n B := by
    intro a B ha
    rw [← mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr ha)), ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]
    refine le_csInf (nonempty_powNilpotentDist hn B) ?_
    rintro _ ⟨N, hN, rfl⟩
    have hsmul : (a • N) ^ n = 0 := by rw [smul_pow, hN, smul_zero]
    calc (‖a‖)⁻¹ * powNilpotentDist n (a • B)
        ≤ (‖a‖)⁻¹ * ‖a • B - a • N‖ :=
          mul_le_mul_of_nonneg_left (powNilpotentDist_le_norm_sub hsmul)
            (inv_nonneg.mpr (norm_nonneg a))
      _ = (‖a‖)⁻¹ * (‖a‖ * ‖B - N‖) := by rw [← smul_sub, norm_smul]
      _ = ‖B - N‖ := by rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, norm_zero, zero_mul]
    exact le_antisymm ((powNilpotentDist_le_norm hn 0).trans_eq norm_zero)
      (powNilpotentDist_nonneg n 0)
  · refine le_antisymm (hle_smul c A hc) ?_
    have hback := hle_smul c⁻¹ (c • A) (inv_ne_zero hc)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at hback
    calc ‖c‖ * powNilpotentDist n A
        ≤ ‖c‖ * ((‖c‖)⁻¹ * powNilpotentDist n (c • A)) :=
          mul_le_mul_of_nonneg_left hback (norm_nonneg c)
      _ = powNilpotentDist n (c • A) := by
          rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Conjugation by a linear isometric equivalence preserves `powNilpotentDist n`. -/
theorem powNilpotentDist_conj_linearIsometryEquiv {n : ℕ} (hn : 0 < n) (e : E ≃ₗᵢ[𝕜] F)
    (A : E →L[𝕜] E) :
    powNilpotentDist n
      (e.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap) = powNilpotentDist n A := by
  have hpow : ∀ (M : E →L[𝕜] E) (k : ℕ) (x : E),
      ((e.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap) ^ k) (e x) = e ((M ^ k) x) := by
    intro M k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      conv_lhs => rw [pow_succ', mul_apply_eq_comp, ih x]
      conv_rhs => rw [pow_succ', mul_apply_eq_comp]
      simp [LinearIsometryEquiv.symm_apply_apply]
  have hpow' : ∀ (M : F →L[𝕜] F) (k : ℕ) (y : F),
      ((e.symm.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
        e.toLinearIsometry.toContinuousLinearMap) ^ k) (e.symm y) = e.symm ((M ^ k) y) := by
    intro M k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      conv_lhs => rw [pow_succ', mul_apply_eq_comp, ih y]
      conv_rhs => rw [pow_succ', mul_apply_eq_comp]
      simp [LinearIsometryEquiv.apply_symm_apply]
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_powNilpotentDist hn A) ?_
    rintro _ ⟨N, hN, rfl⟩
    have hN' : (e.toLinearIsometry.toContinuousLinearMap ∘L N ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap) ^ n = 0 := by
      ext y
      have hy := hpow N n (e.symm y)
      rw [e.apply_symm_apply, hN, zero_apply, map_zero] at hy
      exact hy
    refine (powNilpotentDist_le_norm_sub hN').trans_eq ?_
    have hsub :
        e.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
            e.symm.toLinearIsometry.toContinuousLinearMap -
          e.toLinearIsometry.toContinuousLinearMap ∘L N ∘L
            e.symm.toLinearIsometry.toContinuousLinearMap =
        (e.toLinearIsometry.toContinuousLinearMap ∘L (A - N)) ∘L
          (e.symm : F →L[𝕜] E) := by
      ext y; simp
    rw [hsub, opNorm_comp_linearIsometryEquiv, LinearIsometry.norm_toContinuousLinearMap_comp]
  · refine le_csInf (nonempty_powNilpotentDist hn
        (e.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          e.symm.toLinearIsometry.toContinuousLinearMap)) ?_
    rintro _ ⟨N, hN, rfl⟩
    have hN' : (e.symm.toLinearIsometry.toContinuousLinearMap ∘L N ∘L
        e.toLinearIsometry.toContinuousLinearMap) ^ n = 0 := by
      ext x
      have hx := hpow' N n (e x)
      rw [e.symm_apply_apply, hN, zero_apply, map_zero] at hx
      exact hx
    refine (powNilpotentDist_le_norm_sub hN').trans_eq ?_
    have hsub :
        A - e.symm.toLinearIsometry.toContinuousLinearMap ∘L N ∘L
            e.toLinearIsometry.toContinuousLinearMap =
        (e.symm.toLinearIsometry.toContinuousLinearMap ∘L
          (e.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
            e.symm.toLinearIsometry.toContinuousLinearMap - N)) ∘L
          (e : E →L[𝕜] F) := by
      ext x; simp [e.symm_apply_apply]
    rw [hsub, opNorm_comp_linearIsometryEquiv, LinearIsometry.norm_toContinuousLinearMap_comp]

/-- On any nontrivial normed space, the distance from the identity `1` to `{N | N ^ n = 0}`
equals `1` for every `0 < n`. -/
theorem powNilpotentDist_one [Nontrivial E] {n : ℕ} (hn : 0 < n) :
    powNilpotentDist n (1 : E →L[𝕜] E) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [norm_one] using powNilpotentDist_le_norm hn (1 : E →L[𝕜] E)
  · refine le_csInf (nonempty_powNilpotentDist hn 1) ?_
    rintro _ ⟨N, hN, rfl⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hstep : ∀ y : E, (1 - ‖(1 : E →L[𝕜] E) - N‖) * ‖y‖ ≤ ‖N y‖ := fun y ↦ by
      have htri : ‖y‖ ≤ ‖(1 - N) y‖ + ‖N y‖ := by
        simpa only [sub_apply, one_apply_eq_self, sub_add_cancel] using
          norm_add_le ((1 - N) y) (N y)
      have hle : ‖(1 - N) y‖ ≤ ‖(1 : E →L[𝕜] E) - N‖ * ‖y‖ := (1 - N).le_opNorm y
      linarith
    have hpow_le : ∀ k : ℕ, (1 - ‖(1 : E →L[𝕜] E) - N‖) ^ k * ‖x‖ ≤ ‖(N ^ k) x‖ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        calc (1 - ‖(1 : E →L[𝕜] E) - N‖) ^ (k + 1) * ‖x‖
            = (1 - ‖(1 : E →L[𝕜] E) - N‖) * ((1 - ‖(1 : E →L[𝕜] E) - N‖) ^ k * ‖x‖) := by ring
          _ ≤ (1 - ‖(1 : E →L[𝕜] E) - N‖) * ‖(N ^ k) x‖ :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hlt.le)
          _ ≤ ‖N ((N ^ k) x)‖ := hstep ((N ^ k) x)
          _ = ‖(N ^ (k + 1)) x‖ := by rw [pow_succ', mul_apply_eq_comp]
    have hcontr := hpow_le n
    rw [hN, zero_apply, norm_zero] at hcontr
    have hpos : 0 < (1 - ‖(1 : E →L[𝕜] E) - N‖) ^ n * ‖x‖ :=
      mul_pos (pow_pos (sub_pos.mpr hlt) n) (norm_pos_iff.mpr hx)
    exact not_le_of_gt hpos hcontr

end PowNilpotentDistBasic

/-! ### Power--Arveson Distance Formula -/

section PowerArveson

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private noncomputable def orthogonalCodomainEquiv_aux {U V : ClosedSubmodule 𝕜 H} (hUV : U ≤ V) :
    WithLp 2 (↥(V ⊓ Uᗮ) × ↥Vᗮ) ≃ₗᵢ[𝕜] ↥Uᗮ := by
  let M : ClosedSubmodule 𝕜 H := V ⊓ Uᗮ
  have hVU : Vᗮ ≤ Uᗮ := ClosedSubmodule.orthogonal_le hUV
  have h_proj_mem : ∀ u : ↥Uᗮ, V.proj (u : H) ∈ M := fun u ↦ by
    refine ⟨V.proj_apply_mem (u : H), fun x hxU ↦ ?_⟩
    have hxV : x ∈ V := hUV hxU
    have hinner := V.inner_proj_left_eq_right x (u : H)
    rw [(ClosedSubmodule.proj_apply_eq_self_iff V).mpr hxV] at hinner
    rw [← hinner]
    exact u.property x hxU
  refine
    { toFun := fun p ↦ ⟨(p.fst : H) + (p.snd : H), Uᗮ.add_mem p.fst.property.2 (hVU p.snd.property)⟩
      map_add' := fun p q ↦ Subtype.ext (by simp; abel)
      map_smul' := fun c p ↦ Subtype.ext (by simp [smul_add])
      invFun := fun u ↦ WithLp.toLp 2 (⟨V.proj (u : H), h_proj_mem u⟩, ⟨Vᗮ.proj (u : H),
        Vᗮ.proj_apply_mem (u : H)⟩)
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext
        · change V.proj ((p.fst : H) + (p.snd : H)) = (p.fst : H)
          rw [map_add, (ClosedSubmodule.proj_apply_eq_self_iff V).mpr p.fst.property.1,
            (ClosedSubmodule.proj_apply_eq_zero_iff V).mpr p.snd.property, add_zero]
        · change Vᗮ.proj ((p.fst : H) + (p.snd : H)) = (p.snd : H)
          have hm_perp : (p.fst : H) ∈ Vᗮᗮ := by
            rw [ClosedSubmodule.orthogonal_orthogonal_eq]
            exact p.fst.property.1
          rw [map_add, (ClosedSubmodule.proj_apply_eq_zero_iff Vᗮ).mpr hm_perp,
            (ClosedSubmodule.proj_apply_eq_self_iff Vᗮ).mpr p.snd.property, zero_add]
      right_inv := fun u ↦ Subtype.ext (by
        change V.proj (u : H) + Vᗮ.proj (u : H) = (u : H)
        rw [ClosedSubmodule.proj_orthogonal_apply, add_sub_cancel])
      norm_map' := fun p ↦ by
        have horth : ⟪(p.fst : H), (p.snd : H)⟫_𝕜 = 0 := p.snd.property (p.fst : H) p.fst.property.1
        have hsq :
            ‖(p.fst : H) + (p.snd : H)‖ ^ 2 = ‖(p.fst : H)‖ ^ 2 + ‖(p.snd : H)‖ ^ 2 := by
          rw [sq, sq, sq]
          exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        have hsq' : ‖(⟨(p.fst : H) + (p.snd : H),
            Uᗮ.add_mem p.fst.property.2 (hVU p.snd.property)⟩ : ↥Uᗮ)‖ ^ 2 = ‖p‖ ^ 2 := by
          change ‖(p.fst : H) + (p.snd : H)‖ ^ 2 = ‖p‖ ^ 2
          rw [hsq, WithLp.prod_norm_sq_eq_of_L2]
          rfl
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq' }

private lemma opNorm_blockOp_swap_codomain {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    ‖blockOp A B C D‖ = ‖blockOp C D A B‖ := by
  let Q : WithLp 2 (F₁ × F₂) ≃ₗᵢ[𝕜] WithLp 2 (F₂ × F₁) :=
    LinearIsometryEquiv.withLpProdComm 2 𝕜 F₁ F₂
  have heq : Q.toLinearIsometry.toContinuousLinearMap ∘L blockOp A B C D =
      blockOp C D A B := by
    ext x
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [Q]) (by simp [Q])
  rw [← heq, Q.toLinearIsometry.norm_toContinuousLinearMap_comp]

private lemma exists_blockOp12_norm_le_one {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]
    {A : E₁ →L[𝕜] F₁} {C : E₁ →L[𝕜] F₂} {D : E₂ →L[𝕜] F₂}
    (hcol : ‖blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂)‖ ≤ 1)
    (hrow : ‖blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) C D‖ ≤ 1) :
    ∃ B : E₂ →L[𝕜] F₁, ‖blockOp A B C D‖ ≤ 1 := by
  have hrow' : ‖blockOp C D (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁)‖ ≤ 1 := by
    rwa [← opNorm_blockOp_swap_codomain]
  have hcol' : ‖blockOp C (0 : E₂ →L[𝕜] F₂) A (0 : E₂ →L[𝕜] F₁)‖ ≤ 1 := by
    rwa [← opNorm_blockOp_swap_codomain]
  obtain ⟨B, hB⟩ := exists_parrottCompletion C D A hrow' hcol'
  exact ⟨B, by rwa [opNorm_blockOp_swap_codomain]⟩

private lemma exists_blockOp12_norm_le {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]
    {A : E₁ →L[𝕜] F₁} {C : E₁ →L[𝕜] F₂} {D : E₂ →L[𝕜] F₂} {c : ℝ}
    (hcol : ‖blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂)‖ ≤ c)
    (hrow : ‖blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) C D‖ ≤ c) :
    ∃ B : E₂ →L[𝕜] F₁, ‖blockOp A B C D‖ ≤ c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hcol
  rcases eq_or_lt_of_le hc0 with rfl | hc
  · have hcol0 : blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂) = 0 := norm_le_zero_iff.mp hcol
    have hrow0 : blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) C D = 0 := norm_le_zero_iff.mp hrow
    have hA : A = 0 := by ext x; simpa using congrArg (fun M ↦ M.blockEntry11 x) hcol0
    have hC : C = 0 := by ext x; simpa using congrArg (fun M ↦ M.blockEntry21 x) hcol0
    have hD : D = 0 := by ext x; simpa using congrArg (fun M ↦ M.blockEntry22 x) hrow0
    exact ⟨0, by simp [hA, hC, hD]⟩
  · let a : 𝕜 := ((c⁻¹ : ℝ) : 𝕜)
    have ha_norm : ‖a‖ = c⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc)]
    have hc_norm : ‖(c : 𝕜)‖ = c := by
      rw [RCLike.norm_ofReal, abs_of_pos hc]
    let A' : E₁ →L[𝕜] F₁ := a • A
    let C' : E₁ →L[𝕜] F₂ := a • C
    let D' : E₂ →L[𝕜] F₂ := a • D
    have hcol' : ‖blockOp A' (0 : E₂ →L[𝕜] F₁) C' (0 : E₂ →L[𝕜] F₂)‖ ≤ 1 := by
      have hsmul : blockOp A' (0 : E₂ →L[𝕜] F₁) C' (0 : E₂ →L[𝕜] F₂) =
          a • blockOp A (0 : E₂ →L[𝕜] F₁) C (0 : E₂ →L[𝕜] F₂) := by
        rw [← blockOp_smul]
        simp [A', C']
      rw [hsmul, norm_smul, ha_norm]
      exact (mul_le_mul_of_nonneg_left hcol (inv_pos.mpr hc).le).trans_eq (inv_mul_cancel₀ hc.ne')
    have hrow' : ‖blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) C' D'‖ ≤ 1 := by
      have hsmul : blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) C' D' =
          a • blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) C D := by
        rw [← blockOp_smul]
        simp [C', D']
      rw [hsmul, norm_smul, ha_norm]
      exact (mul_le_mul_of_nonneg_left hrow (inv_pos.mpr hc).le).trans_eq (inv_mul_cancel₀ hc.ne')
    obtain ⟨B', hB'⟩ := exists_blockOp12_norm_le_one hcol' hrow'
    refine ⟨(c : 𝕜) • B', ?_⟩
    have hca : (c : 𝕜) * a = 1 := by
      dsimp only [a]
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hc.ne', RCLike.ofReal_one]
    have hblk : blockOp A ((c : 𝕜) • B') C D = (c : 𝕜) • blockOp A' B' C' D' := by
      rw [← blockOp_smul]
      simp [A', C', D', smul_smul, hca]
    rw [hblk, norm_smul, hc_norm]
    exact (mul_le_mul_of_nonneg_left hB' hc.le).trans_eq (mul_one c)

private lemma exists_parrott_remainder_step {n : ℕ} (hn : 0 < n)
    {K : Fin (n + 1) → ClosedSubmodule 𝕜 H} (hK : ClosedSubmodule.IsFiniteChain K)
    (A : H →L[𝕜] H) {c : ℝ}
    (hc : ∀ j : Fin n, ‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖ ≤ c) :
    ∀ d ≤ n, ∃ R : H →L[𝕜] H,
      ‖R‖ ≤ c ∧ (K ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩).proj * R = 0 ∧
        ∀ j : Fin n, n - d ≤ j.val →
          (K j.castSucc)ᗮ.proj * R * (K j.succ).proj =
            (K j.castSucc)ᗮ.proj * A * (K j.succ).proj := by
  intro d hd
  induction d with
  | zero =>
    refine ⟨0, ?_, mul_zero _, fun j hj ↦ ?_⟩
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hc ⟨0, hn⟩)
    · exfalso; have hj' := j.isLt; simp only [Nat.sub_zero] at hj; omega
  | succ d ih =>
    obtain ⟨R', hR'_norm, hR'_proj, hR'_corner⟩ := ih (Nat.le_of_succ_le hd)
    let j₀ : Fin n := ⟨n - (d + 1), by omega⟩
    let U : ClosedSubmodule 𝕜 H := K j₀.castSucc
    let V : ClosedSubmodule 𝕜 H := K j₀.succ
    have hj₀_cast : j₀.castSucc = ⟨n - (d + 1), Nat.lt_succ_of_le (Nat.sub_le n (d + 1))⟩ :=
      rfl
    have hj₀_succ : j₀.succ = ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ := by
      ext; simp [j₀]; omega
    have hUV : U ≤ V := hK.monotone j₀.castSucc_le_succ
    have hVR' : V.proj * R' = 0 := by rw [← hj₀_succ] at hR'_proj; exact hR'_proj
    let eDom : H ≃ₗᵢ[𝕜] WithLp 2 (↥V × ↥Vᗮ) := V.toSubmodule.orthogonalDecomposition
    let eCod : WithLp 2 (↥(V ⊓ Uᗮ) × ↥Vᗮ) ≃ₗᵢ[𝕜] ↥Uᗮ := orthogonalCodomainEquiv_aux hUV
    let projUperp : H →L[𝕜] ↥Uᗮ := ContinuousLinearMap.codRestrict Uᗮ.proj Uᗮ.toSubmodule
      fun x ↦ Uᗮ.proj_apply_mem x
    let projVperp : H →L[𝕜] ↥Vᗮ := ContinuousLinearMap.codRestrict Vᗮ.proj Vᗮ.toSubmodule
      fun x ↦ Vᗮ.proj_apply_mem x
    let A_blk : ↥V →L[𝕜] ↥(V ⊓ Uᗮ) :=
      WithLp.fstL 2 𝕜 ↥(V ⊓ Uᗮ) ↥(Vᗮ : ClosedSubmodule 𝕜 H) ∘L
        eCod.symm.toLinearIsometry.toContinuousLinearMap ∘L
        projUperp ∘L A ∘L V.toSubmodule.subtypeL
    let C_blk : ↥V →L[𝕜] ↥Vᗮ := projVperp ∘L R' ∘L V.toSubmodule.subtypeL
    let D_blk : ↥Vᗮ →L[𝕜] ↥Vᗮ :=
      projVperp ∘L R' ∘L (Vᗮ : ClosedSubmodule 𝕜 H).toSubmodule.subtypeL
    have heCod_symm_fst : ∀ u : ↥Uᗮ, ((eCod.symm u).fst : H) = V.proj (u : H) := fun _ ↦ rfl
    have hR'_range : ∀ x : H, Vᗮ.proj (R' x) = R' x := fun x ↦ by
      rw [ClosedSubmodule.proj_orthogonal_apply, ← mul_apply_eq_comp, hVR', zero_apply, sub_zero]
    have hC_eq_proj : ∀ v : ↥V, (C_blk v : H) = Vᗮ.proj (Uᗮ.proj (A (v : H))) := by
      intro v
      have hVUperp : Vᗮ.proj * Uᗮ.proj = Vᗮ.proj :=
        ClosedSubmodule.proj_mul_proj_eq_left_of_le (ClosedSubmodule.orthogonal_le hUV)
      have hC_val : (C_blk v : H) = (Vᗮ.proj * R') (v : H) := rfl
      have hVU_rhs : Vᗮ.proj (Uᗮ.proj (A (v : H))) = Vᗮ.proj (A (v : H)) := by
        rw [← mul_apply_eq_comp, hVUperp]
      rw [hC_val, hVU_rhs, mul_apply_eq_comp]
      rcases eq_or_ne d 0 with rfl | hd_pos
      · have hlast :
            (⟨n - 0, Nat.lt_succ_of_le (Nat.sub_le n 0)⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp
        have hVtop : V = ⊤ := by
          dsimp only [V]
          rw [hj₀_succ, hlast, hK.apply_last]
        have hVperp : Vᗮ = ⊥ := by rw [hVtop, ClosedSubmodule.top_orthogonal_eq_bot]
        simp [hVperp]
      · have hj₁ : ∃ j₁ : Fin n, j₁.val = n - d := ⟨⟨n - d, by omega⟩, rfl⟩
        obtain ⟨j₁, hj₁_val⟩ := hj₁
        have hj₁_cast_eq : j₁.castSucc = j₀.succ := by
          ext; rw [Fin.val_castSucc, hj₁_val, Fin.val_succ]; simp [j₀]; omega
        have hj₁_cast : K j₁.castSucc = V := congrArg K hj₁_cast_eq
        have hV_le_succ : V ≤ K j₁.succ := by
          rw [← hj₁_cast]; exact hK.monotone j₁.castSucc_le_succ
        have hproj_v : (K j₁.succ).proj (v : H) = (v : H) :=
          (ClosedSubmodule.proj_apply_eq_self_iff _).mpr (hV_le_succ v.property)
        have hcorner1 := DFunLike.congr_fun (hR'_corner j₁ (by omega)) (v : H)
        rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
          hj₁_cast, hproj_v] at hcorner1
        exact hcorner1
    have hcol_apply : ∀ v : ↥V,
        (eCod (WithLp.toLp 2 (A_blk v, C_blk v)) : H) = Uᗮ.proj (A (v : H)) := by
      intro v
      have h1 : (A_blk v : H) = V.proj (Uᗮ.proj (A (v : H))) := heCod_symm_fst _
      have h2 : (C_blk v : H) = Vᗮ.proj (Uᗮ.proj (A (v : H))) := hC_eq_proj v
      have hsum : (eCod (WithLp.toLp 2 (A_blk v, C_blk v)) : H) =
          (A_blk v : H) + (C_blk v : H) := rfl
      rw [hsum, h1, h2, ClosedSubmodule.proj_orthogonal_apply V, add_sub_cancel]
    have hcol_norm : ‖blockOp A_blk (0 : ↥Vᗮ →L[𝕜] ↥(V ⊓ Uᗮ)) C_blk (0 : ↥Vᗮ →L[𝕜] ↥Vᗮ)‖ ≤ c := by
      refine opNorm_le_bound _ ((norm_nonneg _).trans (hc j₀)) fun p ↦ ?_
      have heq : blockOp A_blk (0 : ↥Vᗮ →L[𝕜] ↥(V ⊓ Uᗮ)) C_blk (0 : ↥Vᗮ →L[𝕜] ↥Vᗮ) p =
          WithLp.toLp 2 (A_blk p.fst, C_blk p.fst) :=
        WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
      have hiso : ‖WithLp.toLp 2 (A_blk p.fst, C_blk p.fst)‖ =
          ‖Uᗮ.proj (A (p.fst : H))‖ := by
        rw [← eCod.norm_map, ← Submodule.norm_coe, hcol_apply p.fst]
      rw [heq, hiso]
      have hVv : V.proj (p.fst : H) = (p.fst : H) :=
        (ClosedSubmodule.proj_apply_eq_self_iff V).mpr p.fst.property
      have hnorm : ‖(Uᗮ.proj * A * V.proj) (p.fst : H)‖ ≤
          ‖Uᗮ.proj * A * V.proj‖ * ‖(p.fst : H)‖ :=
        (Uᗮ.proj * A * V.proj).le_opNorm (p.fst : H)
      simp only [mul_apply_eq_comp, hVv] at hnorm
      exact hnorm.trans <| (mul_le_mul_of_nonneg_right (hc j₀) (norm_nonneg p.fst)).trans <|
        mul_le_mul_of_nonneg_left (WithLp.norm_fst_le ↥V p) ((norm_nonneg _).trans (hc j₀))
    have hrow_apply : ∀ x : H, (C_blk (eDom x).fst + D_blk (eDom x).snd : H) = R' x := by
      intro x
      have hdecomp : V.proj x + Vᗮ.proj x = x := by
        rw [ClosedSubmodule.proj_orthogonal_apply V x, add_sub_cancel]
      have h1 : ((eDom x).fst : H) = V.proj x := by
        change ((V.toSubmodule.orthogonalDecomposition x).fst : H) = V.proj x
        simp only [Submodule.fst_orthogonalDecomposition_apply,
          Submodule.coe_orthogonalProjectionOnto_apply, ← ClosedSubmodule.proj_def]
      have h2 : ((eDom x).snd : H) = Vᗮ.proj x := by
        change ((V.toSubmodule.orthogonalDecomposition x).snd : H) =
          (Vᗮ : ClosedSubmodule 𝕜 H).proj x
        rw [Submodule.snd_orthogonalDecomposition_apply,
          Submodule.coe_orthogonalProjectionOnto_apply, ClosedSubmodule.proj_def]
        rfl
      have hsum : (C_blk (eDom x).fst + D_blk (eDom x).snd : H) =
          Vᗮ.proj (R' (V.proj x)) + Vᗮ.proj (R' (Vᗮ.proj x)) := by
        have hC_val : (C_blk (eDom x).fst : H) = Vᗮ.proj (R' ((eDom x).fst : H)) := rfl
        have hD_val : (D_blk (eDom x).snd : H) = Vᗮ.proj (R' ((eDom x).snd : H)) := rfl
        rw [hC_val, hD_val, h1, h2]
      rw [hsum, ← map_add, ← map_add, hdecomp, hR'_range]
    have hrow_norm :
        ‖blockOp (0 : ↥V →L[𝕜] ↥(V ⊓ Uᗮ)) (0 : ↥Vᗮ →L[𝕜] ↥(V ⊓ Uᗮ)) C_blk D_blk‖ ≤ c := by
      refine opNorm_le_bound _ ((norm_nonneg _).trans hR'_norm) fun p ↦ ?_
      have heq : blockOp (0 : ↥V →L[𝕜] ↥(V ⊓ Uᗮ)) (0 : ↥Vᗮ →L[𝕜] ↥(V ⊓ Uᗮ)) C_blk D_blk p =
          WithLp.toLp 2 ((0 : ↥(V ⊓ Uᗮ)), C_blk p.fst + D_blk p.snd) :=
        WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
      have hnorm_p : ‖WithLp.toLp 2 ((0 : ↥(V ⊓ Uᗮ)), C_blk p.fst + D_blk p.snd)‖ =
          ‖R' (eDom.symm p)‖ := by
        have h1 : (C_blk p.fst + D_blk p.snd : H) = R' (eDom.symm p) := by
          simpa only [LinearIsometryEquiv.apply_symm_apply] using hrow_apply (eDom.symm p)
        rw [WithLp.norm_toLp_snd, ← Submodule.norm_coe, Submodule.coe_add, h1]
      rw [heq, hnorm_p]
      calc ‖R' (eDom.symm p)‖
          ≤ ‖R'‖ * ‖eDom.symm p‖ := R'.le_opNorm _
        _ = ‖R'‖ * ‖p‖ := by rw [eDom.symm.norm_map]
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hR'_norm (norm_nonneg p)
    obtain ⟨B_blk, hblk⟩ := exists_blockOp12_norm_le hcol_norm hrow_norm
    let R : H →L[𝕜] H :=
      Uᗮ.toSubmodule.subtypeL ∘L eCod.toLinearIsometry.toContinuousLinearMap ∘L
        blockOp A_blk B_blk C_blk D_blk ∘L eDom.toLinearIsometry.toContinuousLinearMap
    refine ⟨R, ?_, ?_, fun j hj ↦ ?_⟩
    · have hR_norm : ‖R‖ ≤ ‖blockOp A_blk B_blk C_blk D_blk‖ := by
        refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        have hstep : ‖R x‖ = ‖blockOp A_blk B_blk C_blk D_blk (eDom x)‖ := by
          change ‖(eCod (blockOp A_blk B_blk C_blk D_blk (eDom x)) : H)‖ = _
          rw [Submodule.norm_coe, eCod.norm_map]
        rw [hstep]
        calc ‖blockOp A_blk B_blk C_blk D_blk (eDom x)‖
            ≤ ‖blockOp A_blk B_blk C_blk D_blk‖ * ‖eDom x‖ :=
              (blockOp A_blk B_blk C_blk D_blk).le_opNorm _
          _ = ‖blockOp A_blk B_blk C_blk D_blk‖ * ‖x‖ := by rw [eDom.norm_map]
      exact hR_norm.trans hblk
    · rw [← hj₀_cast]
      exact ContinuousLinearMap.ext fun x ↦ (ClosedSubmodule.proj_apply_eq_zero_iff U).mpr
        (eCod (blockOp A_blk B_blk C_blk D_blk (eDom x))).property
    · rcases eq_or_lt_of_le hj with hj_eq | hj_lt
      · have hj_is : j = j₀ := Fin.ext hj_eq.symm
        subst hj_is
        ext x
        have heDom_Vx :
            eDom (V.proj x) = WithLp.toLp 2 (⟨V.proj x, V.proj_apply_mem x⟩, (0 : ↥Vᗮ)) := by
          apply eDom.symm.injective
          rw [eDom.symm_apply_apply]
          change V.proj x = V.proj x + (0 : H)
          rw [add_zero]
        have hRVx : R (V.proj x) = Uᗮ.proj (A (V.proj x)) := by
          change (eCod (blockOp A_blk B_blk C_blk D_blk (eDom (V.proj x))) : H) = _
          have hblk_Vx : blockOp A_blk B_blk C_blk D_blk (eDom (V.proj x)) =
              WithLp.toLp 2 (A_blk ⟨V.proj x, V.proj_apply_mem x⟩,
                C_blk ⟨V.proj x, V.proj_apply_mem x⟩) := by
            rw [heDom_Vx]
            exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
          rw [hblk_Vx]
          exact hcol_apply ⟨V.proj x, V.proj_apply_mem x⟩
        have hUperp_idem : Uᗮ.proj (Uᗮ.proj (A (V.proj x))) = Uᗮ.proj (A (V.proj x)) :=
          Uᗮ.proj_apply_idem _
        rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
        change Uᗮ.proj (R (V.proj x)) = Uᗮ.proj (A (V.proj x))
        rw [hRVx, hUperp_idem]
      · have hVperpR : Vᗮ.proj * R = R' := by
          ext x
          let q := blockOp A_blk B_blk C_blk D_blk (eDom x)
          have hRx : R x = (q.fst : H) + (q.snd : H) := rfl
          have hq1_mem : (q.fst : H) ∈ (Vᗮ : ClosedSubmodule 𝕜 H)ᗮ := by
            rw [ClosedSubmodule.orthogonal_orthogonal_eq]
            exact q.fst.property.1
          have hVperp_q1 : Vᗮ.proj (q.fst : H) = 0 :=
            (ClosedSubmodule.proj_apply_eq_zero_iff Vᗮ).mpr hq1_mem
          have hVperp_q2 : Vᗮ.proj (q.snd : H) = (q.snd : H) :=
            (ClosedSubmodule.proj_apply_eq_self_iff Vᗮ).mpr q.snd.property
          have hq2 : (q.snd : H) = (C_blk (eDom x).fst + D_blk (eDom x).snd : H) := rfl
          rw [mul_apply_eq_comp, hRx, map_add, hVperp_q1, hVperp_q2, zero_add, hq2, hrow_apply]
        have hle_j : V ≤ K j.castSucc := by
          rw [show V = K ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ from congrArg K hj₀_succ]
          exact hK.monotone (by change n - d ≤ j.val; omega)
        have hproj_abs : (K j.castSucc)ᗮ.proj * Vᗮ.proj = (K j.castSucc)ᗮ.proj :=
          ClosedSubmodule.proj_mul_proj_eq_left_of_le (ClosedSubmodule.orthogonal_le hle_j)
        calc (K j.castSucc)ᗮ.proj * R * (K j.succ).proj
            = ((K j.castSucc)ᗮ.proj * Vᗮ.proj) * R * (K j.succ).proj := by rw [hproj_abs]
          _ = (K j.castSucc)ᗮ.proj * (Vᗮ.proj * R) * (K j.succ).proj := by simp only [mul_assoc]
          _ = (K j.castSucc)ᗮ.proj * R' * (K j.succ).proj := by rw [hVperpR]
          _ = (K j.castSucc)ᗮ.proj * A * (K j.succ).proj := hR'_corner j (by omega)

/-- **Downward Parrott construction**: given a finite subspace chain
`K : Fin (n + 1) → ClosedSubmodule 𝕜 H` (`0 < n`) and `c` bounding every step compression
`‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖ ≤ c`, there exists `N : H →L[𝕜] H` with `N ^ n = 0`
and `‖A - N‖ ≤ c`. -/
theorem exists_pow_eq_zero_norm_sub_le_of_isFiniteChain {n : ℕ} (hn : 0 < n)
    {K : Fin (n + 1) → ClosedSubmodule 𝕜 H} (hK : ClosedSubmodule.IsFiniteChain K)
    {A : H →L[𝕜] H} {c : ℝ}
    (hc : ∀ j : Fin n, ‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖ ≤ c) :
    ∃ N : H →L[𝕜] H, N ^ n = 0 ∧ ‖A - N‖ ≤ c := by
  obtain ⟨R, hR_norm, _, hR_corner⟩ := exists_parrott_remainder_step hn hK A hc n le_rfl
  refine ⟨A - R, ?_, by simpa only [sub_sub_cancel] using hR_norm⟩
  have hsub_zero : ∀ j : Fin n, (K j.castSucc)ᗮ.proj * (A - R) * (K j.succ).proj = 0 := by
    intro j
    rw [mul_sub, sub_mul, hR_corner j (by simp), sub_self]
  have hpow_mem : ∀ m ≤ n, ∀ x : H,
      ((A - R) ^ m) x ∈ K ⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ := by
    intro m hm
    induction m with
    | zero =>
      intro x
      have hlast : (⟨n - 0, Nat.lt_succ_of_le (Nat.sub_le n 0)⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp
      rw [pow_zero, one_apply_eq_self, hlast, hK.apply_last]
      exact ClosedSubmodule.mem_top
    | succ m ih =>
      intro x
      have hx := ih (Nat.le_of_succ_le hm) x
      let j : Fin n := ⟨n - (m + 1), by omega⟩
      have hj_succ : j.succ = ⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ := by
        ext; simp [j]; omega
      have hj_cast :
          j.castSucc = ⟨n - (m + 1), Nat.lt_succ_of_le (Nat.sub_le n (m + 1))⟩ :=
        rfl
      have hx' : (K j.succ).proj (((A - R) ^ m) x) = ((A - R) ^ m) x :=
        (ClosedSubmodule.proj_apply_eq_self_iff _).mpr (hj_succ ▸ hx)
      have h0 := DFunLike.congr_fun (hsub_zero j) (((A - R) ^ m) x)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hx', zero_apply] at h0
      have hmem := (ClosedSubmodule.proj_apply_eq_zero_iff (K j.castSucc)ᗮ).mp h0
      rw [ClosedSubmodule.orthogonal_orthogonal_eq, hj_cast] at hmem
      rwa [pow_succ', mul_apply_eq_comp]
  ext x
  have hx := hpow_mem n le_rfl x
  have h0 : (⟨n - n, Nat.lt_succ_of_le (Nat.sub_le n n)⟩ : Fin (n + 1)) = 0 := by
    ext; simp
  rw [h0, hK.apply_zero, ClosedSubmodule.mem_bot] at hx
  exact hx

/-- **Power--Arveson distance formula (subspace-chain form)**: for `0 < n` and `A : H →L[𝕜] H`,
`powNilpotentDist n A` equals the infimum over all finite subspace chains `K` of
`max_{j < n} ‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖`. -/
theorem powNilpotentDist_eq_sInf_isFiniteChain {n : ℕ} (hn : 0 < n) (A : H →L[𝕜] H) :
    powNilpotentDist n A =
      sInf ((fun K : Fin (n + 1) → ClosedSubmodule 𝕜 H ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j : Fin n ↦
          ‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖) ''
        {K : Fin (n + 1) → ClosedSubmodule 𝕜 H | ClosedSubmodule.IsFiniteChain K}) := by
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let f : (Fin (n + 1) → ClosedSubmodule 𝕜 H) → ℝ := fun K ↦
    Finset.univ.sup' hne_fin fun j : Fin n ↦ ‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖
  have hf_bdd : BddBelow (f '' {K | ClosedSubmodule.IsFiniteChain K}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K, _, rfl⟩
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j : Fin n ↦ ‖(K j.castSucc)ᗮ.proj * A * (K j.succ).proj‖)
        (Finset.mem_univ ⟨0, hn⟩))
  have hf_ne : (f '' {K | ClosedSubmodule.IsFiniteChain K}).Nonempty := by
    let K₀ : Fin (n + 1) → ClosedSubmodule 𝕜 H := fun i ↦ if i = 0 then ⊥ else ⊤
    have hlast : (Fin.last n : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine ⟨f K₀, K₀, ⟨by simp [K₀], fun i j hij ↦ ?_, by simp [K₀, hlast]⟩, rfl⟩
    change (if i = 0 then (⊥ : ClosedSubmodule 𝕜 H) else ⊤) ≤ if j = 0 then ⊥ else ⊤
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · exfalso; exact hi (le_antisymm (hij.trans (hj ▸ le_rfl)) (Fin.zero_le _))
    · simp [hi, hj]
  refine le_antisymm ?_ ?_
  · refine le_csInf hf_ne ?_
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨N, hN, hnorm⟩ := exists_pow_eq_zero_norm_sub_le_of_isFiniteChain hn hK (A := A)
      (c := f K) fun j ↦ Finset.le_sup'
        (fun i : Fin n ↦ ‖(K i.castSucc)ᗮ.proj * A * (K i.succ).proj‖) (Finset.mem_univ j)
    exact (powNilpotentDist_le_norm_sub hN).trans hnorm
  · refine le_csInf (nonempty_powNilpotentDist hn A) ?_
    rintro _ ⟨N, hN, rfl⟩
    let K : Fin (n + 1) → ClosedSubmodule 𝕜 H := fun k ↦
      ⟨(LinearMap.range ((N ^ (n - k.val) : H →L[𝕜] H) : H →ₗ[𝕜] H)).topologicalClosure,
        Submodule.isClosed_topologicalClosure _⟩
    have hK : ClosedSubmodule.IsFiniteChain K := by
      refine ⟨?_, fun k₁ k₂ hle ↦ ?_, ?_⟩
      · apply ClosedSubmodule.toSubmodule_injective
        change (LinearMap.range ((N ^ (n - (0 : Fin (n + 1)).val) : H →L[𝕜] H) :
            H →ₗ[𝕜] H)).topologicalClosure = ⊥
        rw [Fin.val_zero, tsub_zero, hN, ContinuousLinearMap.toLinearMap_zero,
          LinearMap.range_zero]
        exact (⊥ : ClosedSubmodule 𝕜 H).isClosed.submodule_topologicalClosure_eq
      · refine Submodule.topologicalClosure_mono ?_
        rintro _ ⟨x, rfl⟩
        have hexp : n - k₁.val = (n - k₂.val) + (k₂.val - k₁.val) := by
          have := k₁.isLt; have := k₂.isLt; have : k₁.val ≤ k₂.val := hle; omega
        refine ⟨(N ^ (k₂.val - k₁.val)) x, ?_⟩
        change ((N ^ (n - k₂.val)) * (N ^ (k₂.val - k₁.val))) x = (N ^ (n - k₁.val)) x
        rw [← pow_add, hexp]
      · apply ClosedSubmodule.toSubmodule_injective
        change (LinearMap.range ((N ^ (n - (Fin.last n).val) : H →L[𝕜] H) :
            H →ₗ[𝕜] H)).topologicalClosure = ⊤
        rw [Fin.val_last, tsub_self, pow_zero, ContinuousLinearMap.toLinearMap_one]
        change (LinearMap.range (LinearMap.id : H →ₗ[𝕜] H)).topologicalClosure = ⊤
        rw [LinearMap.range_id]
        exact (⊤ : ClosedSubmodule 𝕜 H).isClosed.submodule_topologicalClosure_eq
    have hle_f : f K ≤ ‖A - N‖ := by
      refine Finset.sup'_le hne_fin _ fun j _ ↦ ?_
      have hNzero : (K j.castSucc)ᗮ.proj * N * (K j.succ).proj = 0 := by
        ext x
        have hstep : ((K j.succ).proj x) ∈ (K j.succ).toSubmodule :=
          (K j.succ).proj_apply_mem x
        have hmap : N ((K j.succ).proj x) ∈ (K j.castSucc).toSubmodule := by
          have hsub_map : Submodule.map (N : H →ₗ[𝕜] H)
              (LinearMap.range ((N ^ (n - j.succ.val) : H →L[𝕜] H) : H →ₗ[𝕜] H)) ≤
              LinearMap.range ((N ^ (n - j.castSucc.val) : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
            rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
            have hexp : n - j.succ.val + 1 = n - j.castSucc.val := by
              have := j.isLt; simp only [Fin.val_succ, Fin.val_castSucc]; omega
            have hpow_eq : N ^ (n - j.castSucc.val) = N * N ^ (n - j.succ.val) := by
              rw [← pow_succ', hexp]
            refine ⟨y, ?_⟩
            change (N ^ (n - j.castSucc.val)) y = N ((N ^ (n - j.succ.val)) y)
            rw [hpow_eq, mul_apply_eq_comp]
          have hclos : (LinearMap.range
              ((N ^ (n - j.succ.val) : H →L[𝕜] H) : H →ₗ[𝕜] H)).topologicalClosure.map
                (N : H →ₗ[𝕜] H) ≤
              (LinearMap.range
                ((N ^ (n - j.castSucc.val) : H →L[𝕜] H) : H →ₗ[𝕜] H)).topologicalClosure :=
            (Submodule.topologicalClosure_map N _).trans
              (Submodule.topologicalClosure_mono hsub_map)
          exact hclos ⟨(K j.succ).proj x, hstep, rfl⟩
        have hmem_perp : N ((K j.succ).proj x) ∈ ((K j.castSucc)ᗮ)ᗮ := by
          rwa [ClosedSubmodule.orthogonal_orthogonal_eq]
        simpa only [mul_apply_eq_comp, zero_apply] using
          (ClosedSubmodule.proj_apply_eq_zero_iff (K j.castSucc)ᗮ).mpr hmem_perp
      have hsub : (K j.castSucc)ᗮ.proj * A * (K j.succ).proj =
          (K j.castSucc)ᗮ.proj * (A - N) * (K j.succ).proj := by
        rw [mul_sub, sub_mul, hNzero, sub_zero]
      rw [hsub]
      calc ‖(K j.castSucc)ᗮ.proj * (A - N) * (K j.succ).proj‖
          ≤ ‖(K j.castSucc)ᗮ.proj * (A - N)‖ * ‖(K j.succ).proj‖ :=
            opNorm_comp_le _ _
        _ ≤ (‖(K j.castSucc)ᗮ.proj‖ * ‖A - N‖) * 1 :=
            mul_le_mul (opNorm_comp_le _ _) (ClosedSubmodule.norm_proj_le _)
              (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖A - N‖) * 1 := by
            gcongr; exact ClosedSubmodule.norm_proj_le _
        _ = ‖A - N‖ := by ring
    exact (csInf_le hf_bdd ⟨K, hK, rfl⟩).trans hle_f

/-- **Power--Arveson distance formula (projection-chain form)**: for `0 < n` and `A : H →L[𝕜] H`,
`powNilpotentDist n A` equals the infimum over all finite $*$-projection chains `P` of
`max_{j < n} ‖(1 - P j.castSucc) * A * P j.succ‖`. -/
theorem powNilpotentDist_eq_sInf_isFiniteProjChain {n : ℕ} (hn : 0 < n) (A : H →L[𝕜] H) :
    powNilpotentDist n A =
      sInf ((fun P : Fin (n + 1) → (H →L[𝕜] H) ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j : Fin n ↦
          ‖(1 - P j.castSucc) * A * P j.succ‖) ''
        {P : Fin (n + 1) → (H →L[𝕜] H) | StarProjection.IsFiniteProjChain P}) := by
  rw [powNilpotentDist_eq_sInf_isFiniteChain hn A]
  congr 1; ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    refine ⟨fun k ↦ (K k).proj, ClosedSubmodule.isFiniteProjChain_proj_iff.mpr hK, ?_⟩
    simp only [ClosedSubmodule.proj_orthogonal]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨hP.toFiniteChain, hP.isFiniteChain_toFiniteChain, ?_⟩
    simp only [ClosedSubmodule.proj_orthogonal, hP.proj_toFiniteChain]

end PowerArveson

end ContinuousLinearMap

/-! ### Concrete Witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section Witnesses

namespace ClosedSubmodule

/-- Positive witness: `⊥ ≤ fin2Axis0 𝕜 ≤ ⊤` is a finite subspace chain on
`EuclideanSpace 𝕜 (Fin 2)`. -/
theorem isFiniteChain_fin2Chain (𝕜 : Type*) [RCLike 𝕜] :
    IsFiniteChain (n := 2)
      (Fin.cases (⊥ : ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
        (Fin.cases (SubspaceLattice.fin2Axis0 𝕜) fun _ ↦ ⊤)) := by
  let K : Fin 3 → ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
    Fin.cases ⊥ (Fin.cases (SubspaceLattice.fin2Axis0 𝕜) fun _ : Fin 1 ↦ ⊤)
  have h0 : K 0 = ⊥ := rfl
  have h1 : K 1 = SubspaceLattice.fin2Axis0 𝕜 := by
    dsimp only [K]
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, Fin.cases_succ]
    rfl
  have h2 : K (Fin.last 2) = ⊤ := by
    dsimp only [K]
    rw [show (Fin.last 2 : Fin 3) = Fin.succ (Fin.succ 0) from rfl,
      Fin.cases_succ, Fin.cases_succ]
  refine ⟨h0, fun i j hij ↦ ?_, h2⟩
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · change K 0 ≤ K 1; rw [h0]; exact bot_le
  · change K 0 ≤ K (Fin.last 2); rw [h0]; exact bot_le
  · exact absurd hij (by decide)
  · exact le_rfl
  · change K 1 ≤ K (Fin.last 2); rw [h2]; exact le_top
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact le_rfl

/-- Negative witness: the constant `⊤` chain fails `K 0 = ⊥` on `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem not_isFiniteChain_const_top (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsFiniteChain (fun _ : Fin 2 ↦ (⊤ : ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) := by
  intro hK
  have hbot : (⊤ : ClosedSubmodule 𝕜 (EuclideanSpace 𝕜 (Fin 2))) = ⊥ := hK.apply_zero
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have hzero : e₀ = 0 := ClosedSubmodule.mem_bot.mp (hbot ▸ ClosedSubmodule.mem_top)
  have hval := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) hzero
  simp [e₀] at hval

end ClosedSubmodule

namespace ContinuousLinearMap

/-- Active witness separating `n = 2` from `n = 1` on `EuclideanSpace 𝕜 (Fin 2)`: the rank-one
shift `S = rankOne 𝕜 e₀ e₁` satisfies `S ^ 2 = 0`, `powNilpotentDist 2 S = 0`, and
`powNilpotentDist 1 S = 1`. -/
theorem powNilpotentDist_rankOne_shift_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
    let S : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
      InnerProductSpace.rankOne 𝕜 e₀ e₁
    S ^ 2 = 0 ∧ powNilpotentDist 2 S = 0 ∧ powNilpotentDist 1 S = 1 := by
  intro e₀ e₁ S
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hS2 : S ^ 2 = 0 := by
    rw [sq, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne, h10, zero_smul]
  refine ⟨hS2, ?_, ?_⟩
  · refine le_antisymm ?_ (powNilpotentDist_nonneg 2 S)
    simpa only [sub_self, norm_zero] using powNilpotentDist_le_norm_sub (A := S) hS2
  · simp [S, norm_rankOne, he₀, he₁]

/-- Active witness on `EuclideanSpace 𝕜 (Fin 2)`: `powNilpotentDist 2 (1 : _ →L[𝕜] _) = 1`. -/
theorem powNilpotentDist_one_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    powNilpotentDist 2 (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) = 1 :=
  powNilpotentDist_one (𝕜 := 𝕜) (by norm_num)

end ContinuousLinearMap

end Witnesses
