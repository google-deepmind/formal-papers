module

public import TauCeti.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Two-by-Two Hilbert Block Operators, Schur Complements, and Strict Positivity

Algebraic, norm, adjoint, Schur-complement, and Loewner-order calculus of `2 × 2` bounded block
operators between `L²` direct sums `WithLp 2 (E₁ × E₂)` and `WithLp 2 (F₁ × F₂)`.

## Main declarations

* `WithLp.inlL`, `WithLp.inrL`, `WithLp.inlLi`, `WithLp.inrLi`: coordinate inclusions into `WithLp`.
* `ContinuousLinearMap.blockOp`, `ContinuousLinearMap.blockEntry11`--`blockEntry22`: `2 × 2` block
  operators and block entry projections.
* `ContinuousLinearMap.upperBlockShear`, `ContinuousLinearMap.lowerBlockShear`,
  `ContinuousLinearMap.opSchurComplement11`, `ContinuousLinearMap.opSchurInv11`,
  `ContinuousLinearMap.opSchurComplement22`, `ContinuousLinearMap.opSchurInv22`: unipotent shears,
  operator Schur complements, and block inverse candidates.
* `ContinuousLinearMap.blockOp_eq_aitken_ldu`, `ContinuousLinearMap.blockOp_eq_aitken_udl`,
  `ContinuousLinearMap.isUnit_blockOp_iff_of_inverse11`,
  `ContinuousLinearMap.isUnit_blockOp_iff_of_inverse22`: Aitken factorizations and unit criteria.
* `ContinuousLinearMap.isStrictlyPositive_tfae`, `Units.isStrictlyPositive_inv`,
  `ContinuousLinearMap.IsStrictlyPositive.ringInverse`,
  `ContinuousLinearMap.isStrictlyPositive_blockOp_iff_11`,
  `ContinuousLinearMap.isStrictlyPositive_blockOp_iff_22`,
  `ContinuousLinearMap.contraction_blockOp_tfae`: strict positivity, Schur positivity, and
  contraction dilations.

## References

* Shifang Zhang, Huaijie Zhong, Junde Wu, *Fredholm Perturbation of Spectra of $2\times 2$ Upper
  Triangular Matrix*, arXiv:0906.5056 (2009) (source licensed under CC BY 3.0).
-/

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace

namespace WithLp

section Topological
variable (p : ℝ≥0∞) (𝕜 E₁ E₂ : Type*) [TopologicalSpace E₁] [TopologicalSpace E₂]
  [Semiring 𝕜] [AddCommGroup E₁] [AddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- Continuous linear inclusion `x₁ ↦ (x₁, 0)` of the first factor into `WithLp p (E₁ × E₂)`. -/
def inlL : E₁ →L[𝕜] WithLp p (E₁ × E₂) where
  toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E₁ E₂
  cont := (prod_continuous_toLp p E₁ E₂).comp (continuous_id.prodMk continuous_const)

/-- Continuous linear inclusion `x₂ ↦ (0, x₂)` of the second factor into `WithLp p (E₁ × E₂)`. -/
def inrL : E₂ →L[𝕜] WithLp p (E₁ × E₂) where
  toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E₁ E₂
  cont := (prod_continuous_toLp p E₁ E₂).comp (continuous_const.prodMk continuous_id)

theorem inlL_def : inlL p 𝕜 E₁ E₂ =
    { toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E₁ E₂
      cont := (prod_continuous_toLp p E₁ E₂).comp (continuous_id.prodMk continuous_const) } := rfl

theorem inrL_def : inrL p 𝕜 E₁ E₂ =
    { toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E₁ E₂
      cont := (prod_continuous_toLp p E₁ E₂).comp (continuous_const.prodMk continuous_id) } := rfl

@[simp, grind =] theorem inlL_apply (x₁ : E₁) : inlL p 𝕜 E₁ E₂ x₁ = toLp p (x₁, 0) := rfl

@[simp, grind =] theorem inrL_apply (x₂ : E₂) : inrL p 𝕜 E₁ E₂ x₂ = toLp p (0, x₂) := rfl

/-- Composing `fstL` with `inlL` gives the identity. -/
@[simp, grind =] theorem fstL_comp_inlL : fstL p 𝕜 E₁ E₂ ∘L inlL p 𝕜 E₁ E₂ = .id 𝕜 E₁ := by ext; rfl

@[simp, grind =] theorem sndL_comp_inrL : sndL p 𝕜 E₁ E₂ ∘L inrL p 𝕜 E₁ E₂ = .id 𝕜 E₂ := by ext; rfl

@[simp, grind =] theorem fstL_comp_inrL : fstL p 𝕜 E₁ E₂ ∘L inrL p 𝕜 E₁ E₂ = 0 := by ext; rfl

@[simp, grind =] theorem sndL_comp_inlL : sndL p 𝕜 E₁ E₂ ∘L inlL p 𝕜 E₁ E₂ = 0 := by ext; rfl
end Topological

section Seminormed
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E₁ E₂ : Type*) [Semiring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- Linear isometric inclusion `x₁ ↦ (x₁, 0)` of the first factor into `WithLp p (E₁ × E₂)`. -/
def inlLi : E₁ →ₗᵢ[𝕜] WithLp p (E₁ × E₂) where
  toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E₁ E₂
  norm_map' := norm_toLp_fst p E₁ E₂

/-- Linear isometric inclusion `x₂ ↦ (0, x₂)` of the second factor into `WithLp p (E₁ × E₂)`. -/
def inrLi : E₂ →ₗᵢ[𝕜] WithLp p (E₁ × E₂) where
  toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E₁ E₂
  norm_map' := norm_toLp_snd p E₁ E₂

theorem inlLi_def : inlLi p 𝕜 E₁ E₂ =
    { toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E₁ E₂
      norm_map' := norm_toLp_fst p E₁ E₂ } := rfl

theorem inrLi_def : inrLi p 𝕜 E₁ E₂ =
    { toLinearMap := (WithLp.linearEquiv p 𝕜 (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E₁ E₂
      norm_map' := norm_toLp_snd p E₁ E₂ } := rfl

@[simp, grind =] theorem inlLi_apply (x₁ : E₁) : inlLi p 𝕜 E₁ E₂ x₁ = toLp p (x₁, 0) := rfl

@[simp, grind =] theorem inrLi_apply (x₂ : E₂) : inrLi p 𝕜 E₁ E₂ x₂ = toLp p (0, x₂) := rfl

/-- First coordinate of the isometric inclusion `inlLi p 𝕜 E₁ E₂ x₁`. -/
theorem fst_inlLi (x₁ : E₁) : (inlLi p 𝕜 E₁ E₂ x₁).fst = x₁ := rfl

/-- Second coordinate of the isometric inclusion `inlLi p 𝕜 E₁ E₂ x₁`. -/
theorem snd_inlLi (x₁ : E₁) : (inlLi p 𝕜 E₁ E₂ x₁).snd = 0 := rfl

/-- First coordinate of the isometric inclusion `inrLi p 𝕜 E₁ E₂ x₂`. -/
theorem fst_inrLi (x₂ : E₂) : (inrLi p 𝕜 E₁ E₂ x₂).fst = 0 := rfl

/-- Second coordinate of the isometric inclusion `inrLi p 𝕜 E₁ E₂ x₂`. -/
theorem snd_inrLi (x₂ : E₂) : (inrLi p 𝕜 E₁ E₂ x₂).snd = x₂ := rfl

/-- Underlying function coercion of `inlLi p 𝕜 E₁ E₂`. -/
theorem coe_inlLi : ⇑(inlLi p 𝕜 E₁ E₂) = fun x₁ ↦ toLp p (x₁, 0) := rfl

/-- Underlying function coercion of `inrLi p 𝕜 E₁ E₂`. -/
theorem coe_inrLi : ⇑(inrLi p 𝕜 E₁ E₂) = fun x₂ ↦ toLp p (0, x₂) := rfl

@[simp, grind =] theorem toContinuousLinearMap_inlLi :
    (inlLi p 𝕜 E₁ E₂).toContinuousLinearMap = inlL p 𝕜 E₁ E₂ := rfl

@[simp, grind =] theorem toContinuousLinearMap_inrLi :
    (inrLi p 𝕜 E₁ E₂).toContinuousLinearMap = inrL p 𝕜 E₁ E₂ := rfl

/-- The coordinate idempotents `inlL ∘L fstL` and `inrL ∘L sndL` sum to the identity. -/
@[simp, grind =] theorem inlL_comp_fstL_add_inrL_comp_sndL :
    inlL p 𝕜 E₁ E₂ ∘L fstL p 𝕜 E₁ E₂ + inrL p 𝕜 E₁ E₂ ∘L sndL p 𝕜 E₁ E₂ =
      .id 𝕜 (WithLp p (E₁ × E₂)) := by
  ext x; exact ofLp_injective p <| Prod.ext (add_zero x.fst) (zero_add x.snd)
end Seminormed

section NormedField
variable (𝕜 E₁ E₂ : Type*) [NormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]

/-- At `p = 2` on normed spaces over a normed field, `WithLp.inlL 2` equals `WithLp.inlL2`. -/
theorem inlL_two_eq_inlL2 : inlL 2 𝕜 E₁ E₂ = inlL2 𝕜 E₁ E₂ := by
  ext x; simp

/-- At `p = 2` on normed spaces over a normed field, `WithLp.inrL 2` equals `WithLp.inrL2`. -/
theorem inrL_two_eq_inrL2 : inrL 2 𝕜 E₁ E₂ = inrL2 𝕜 E₁ E₂ := by
  ext x; simp
end NormedField

section Adjoint
variable (𝕜 E₁ E₂ : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- On complete inner product spaces, the adjoint of `inlL 2` is `fstL 2`. -/
@[simp, grind =] theorem adjoint_inlL : (inlL 2 𝕜 E₁ E₂).adjoint = fstL 2 𝕜 E₁ E₂ := by
  rw [inlL_two_eq_inlL2, adjoint_inlL2]

/-- On complete inner product spaces, the adjoint of `inrL 2` is `sndL 2`. -/
@[simp, grind =] theorem adjoint_inrL : (inrL 2 𝕜 E₁ E₂).adjoint = sndL 2 𝕜 E₁ E₂ := by
  rw [inrL_two_eq_inrL2, adjoint_inrL2]
end Adjoint

end WithLp

namespace ContinuousLinearMap

section BlockSemiring
variable {𝕜 E₁ E₂ F₁ F₂ G₁ G₂ : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [SeminormedAddCommGroup G₁] [SeminormedAddCommGroup G₂]
  [Module 𝕜 E₁] [Module 𝕜 E₂] [Module 𝕜 F₁] [Module 𝕜 F₂] [Module 𝕜 G₁] [Module 𝕜 G₂]

/-- The `2 × 2` block operator `[[A, B], [C, D]] : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)`. -/
def blockOp (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂).prod
      (C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂))

/-- Upper-left `(1, 1)` block entry `π₁ M ι₁`. -/
def blockEntry11 (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) : E₁ →L[𝕜] F₁ :=
  WithLp.fstL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inlL 2 𝕜 E₁ E₂

/-- Upper-right `(1, 2)` block entry `π₁ M ι₂`. -/
def blockEntry12 (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) : E₂ →L[𝕜] F₁ :=
  WithLp.fstL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inrL 2 𝕜 E₁ E₂

/-- Lower-left `(2, 1)` block entry `π₂ M ι₁`. -/
def blockEntry21 (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) : E₁ →L[𝕜] F₂ :=
  WithLp.sndL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inlL 2 𝕜 E₁ E₂

/-- Lower-right `(2, 2)` block entry `π₂ M ι₂`. -/
def blockEntry22 (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) : E₂ →L[𝕜] F₂ :=
  WithLp.sndL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inrL 2 𝕜 E₁ E₂

section EntriesAPI
variable (A A₁ A₂ : E₁ →L[𝕜] F₁) (B B₁ B₂ : E₂ →L[𝕜] F₁)
  (C C₁ C₂ : E₁ →L[𝕜] F₂) (D D₁ D₂ : E₂ →L[𝕜] F₂)
  (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) (x : WithLp 2 (E₁ × E₂))

theorem blockOp_def : blockOp A B C D =
    WithLp.inlL 2 𝕜 F₁ F₂ ∘L (A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂) +
      WithLp.inrL 2 𝕜 F₁ F₂ ∘L (C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂) := by
  ext y; exact WithLp.ofLp_injective 2 <| Prod.ext (add_zero _).symm (zero_add _).symm

@[simp, grind =] theorem blockOp_apply :
    blockOp A B C D x = WithLp.toLp 2 (A x.fst + B x.snd, C x.fst + D x.snd) := rfl

theorem fst_blockOp_apply : (blockOp A B C D x).fst = A x.fst + B x.snd := rfl

theorem snd_blockOp_apply : (blockOp A B C D x).snd = C x.fst + D x.snd := rfl

theorem blockEntry11_def : M.blockEntry11 = WithLp.fstL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inlL 2 𝕜 E₁ E₂ :=
  rfl

theorem blockEntry12_def : M.blockEntry12 = WithLp.fstL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inrL 2 𝕜 E₁ E₂ :=
  rfl

theorem blockEntry21_def : M.blockEntry21 = WithLp.sndL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inlL 2 𝕜 E₁ E₂ :=
  rfl

theorem blockEntry22_def : M.blockEntry22 = WithLp.sndL 2 𝕜 F₁ F₂ ∘L M ∘L WithLp.inrL 2 𝕜 E₁ E₂ :=
  rfl

@[simp, grind =] theorem blockEntry11_apply (x₁ : E₁) :
    M.blockEntry11 x₁ = (M (WithLp.toLp 2 (x₁, 0))).fst := rfl

@[simp, grind =] theorem blockEntry12_apply (x₂ : E₂) :
    M.blockEntry12 x₂ = (M (WithLp.toLp 2 (0, x₂))).fst := rfl

@[simp, grind =] theorem blockEntry21_apply (x₁ : E₁) :
    M.blockEntry21 x₁ = (M (WithLp.toLp 2 (x₁, 0))).snd := rfl

@[simp, grind =] theorem blockEntry22_apply (x₂ : E₂) :
    M.blockEntry22 x₂ = (M (WithLp.toLp 2 (0, x₂))).snd := rfl

@[simp, grind =] theorem blockEntry11_blockOp : (blockOp A B C D).blockEntry11 = A := by ext; simp

@[simp, grind =] theorem blockEntry12_blockOp : (blockOp A B C D).blockEntry12 = B := by ext; simp

@[simp, grind =] theorem blockEntry21_blockOp : (blockOp A B C D).blockEntry21 = C := by ext; simp

@[simp, grind =] theorem blockEntry22_blockOp : (blockOp A B C D).blockEntry22 = D := by ext; simp

/-- Every continuous linear operator between `L²` products is reconstructed from its four blocks. -/
@[simp, grind =] theorem blockOp_blockEntries :
    blockOp M.blockEntry11 M.blockEntry12 M.blockEntry21 M.blockEntry22 = M := by
  ext y
  have hy : WithLp.toLp 2 (y.fst, (0 : E₂)) + WithLp.toLp 2 ((0 : E₁), y.snd) = y :=
    WithLp.ofLp_injective 2 <| Prod.ext (add_zero y.fst) (zero_add y.snd)
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, blockOp_apply, blockEntry11_apply, blockEntry12_apply,
      ← WithLp.add_fst, ← map_add, hy]
  · simp only [WithLp.ofLp_snd, blockOp_apply, blockEntry21_apply, blockEntry22_apply,
      ← WithLp.add_snd, ← map_add, hy]

/-- Block construction preserves entrywise addition. -/
theorem blockOp_add : blockOp (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) =
    blockOp A₁ B₁ C₁ D₁ + blockOp A₂ B₂ C₂ D₂ := by
  ext y; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, blockOp_apply, add_apply, WithLp.add_fst, WithLp.toLp_fst]; abel
  · simp only [WithLp.ofLp_snd, blockOp_apply, add_apply, WithLp.add_snd, WithLp.toLp_snd]; abel
end EntriesAPI

/-- Two `2 × 2` block operators are equal if and only if all four corresponding blocks agree. -/
@[grind =] theorem blockOp_eq_iff {A₁ A₂ : E₁ →L[𝕜] F₁} {B₁ B₂ : E₂ →L[𝕜] F₁}
    {C₁ C₂ : E₁ →L[𝕜] F₂} {D₁ D₂ : E₂ →L[𝕜] F₂} :
    blockOp A₁ B₁ C₁ D₁ = blockOp A₂ B₂ C₂ D₂ ↔ A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg blockEntry11 h, by simpa using congrArg blockEntry12 h,
    by simpa using congrArg blockEntry21 h, by simpa using congrArg blockEntry22 h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

@[simp, grind =] theorem blockOp_zero :
    blockOp (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) = 0 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp, grind =] theorem blockOp_id :
    blockOp (.id 𝕜 E₁) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (.id 𝕜 E₂) =
      .id 𝕜 (WithLp 2 (E₁ × E₂)) := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp, grind =] theorem blockOp_one :
    blockOp (1 : E₁ →L[𝕜] E₁) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (1 : E₂ →L[𝕜] E₂) = 1 :=
  blockOp_id

/-- Composition of composable `2 × 2` block operators follows `2 × 2` matrix multiplication. -/
@[simp, grind =] theorem blockOp_comp_blockOp (A₁₁ : F₁ →L[𝕜] G₁) (A₁₂ : F₂ →L[𝕜] G₁)
    (A₂₁ : F₁ →L[𝕜] G₂) (A₂₂ : F₂ →L[𝕜] G₂) (B₁₁ : E₁ →L[𝕜] F₁) (B₁₂ : E₂ →L[𝕜] F₁)
    (B₂₁ : E₁ →L[𝕜] F₂) (B₂₂ : E₂ →L[𝕜] F₂) :
    blockOp A₁₁ A₁₂ A₂₁ A₂₂ ∘L blockOp B₁₁ B₁₂ B₂₁ B₂₂ =
      blockOp (A₁₁ ∘L B₁₁ + A₁₂ ∘L B₂₁) (A₁₁ ∘L B₁₂ + A₁₂ ∘L B₂₂)
        (A₂₁ ∘L B₁₁ + A₂₂ ∘L B₂₁) (A₂₁ ∘L B₁₂ + A₂₂ ∘L B₂₂) := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    (simp only [comp_apply, blockOp_apply, map_add, add_apply, WithLp.toLp_fst, WithLp.toLp_snd];
      abel)

@[simp, grind =] theorem blockOp_mul_blockOp (A₁₁ : E₁ →L[𝕜] E₁) (A₁₂ : E₂ →L[𝕜] E₁)
    (A₂₁ : E₁ →L[𝕜] E₂) (A₂₂ : E₂ →L[𝕜] E₂) (B₁₁ : E₁ →L[𝕜] E₁) (B₁₂ : E₂ →L[𝕜] E₁)
    (B₂₁ : E₁ →L[𝕜] E₂) (B₂₂ : E₂ →L[𝕜] E₂) :
    blockOp A₁₁ A₁₂ A₂₁ A₂₂ * blockOp B₁₁ B₁₂ B₂₁ B₂₂ =
      blockOp (A₁₁ ∘L B₁₁ + A₁₂ ∘L B₂₁) (A₁₁ ∘L B₁₂ + A₁₂ ∘L B₂₂)
        (A₂₁ ∘L B₁₁ + A₂₂ ∘L B₂₁) (A₂₁ ∘L B₁₂ + A₂₂ ∘L B₂₂) :=
  blockOp_comp_blockOp A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂
end BlockSemiring

section BlockRing
variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [Ring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [Module 𝕜 E₁] [Module 𝕜 E₂] [Module 𝕜 F₁] [Module 𝕜 F₂]
  (A A₁ A₂ : E₁ →L[𝕜] F₁) (B B₁ B₂ : E₂ →L[𝕜] F₁) (C C₁ C₂ : E₁ →L[𝕜] F₂) (D D₁ D₂ : E₂ →L[𝕜] F₂)

/-- Block construction commutes with entrywise negation. -/
theorem blockOp_neg : blockOp (-A) (-B) (-C) (-D) = -blockOp A B C D := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, blockOp_apply, neg_apply, WithLp.neg_fst, WithLp.toLp_fst,
      neg_add_rev]; abel
  · simp only [WithLp.ofLp_snd, blockOp_apply, neg_apply, WithLp.neg_snd, WithLp.toLp_snd,
      neg_add_rev]; abel

/-- Block construction preserves entrywise subtraction. -/
theorem blockOp_sub : blockOp (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) =
    blockOp A₁ B₁ C₁ D₁ - blockOp A₂ B₂ C₂ D₂ := by
  simp only [sub_eq_add_neg, ← blockOp_neg, ← blockOp_add]
end BlockRing

section BlockSMulAndNorm
variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂]
  (c : 𝕜) (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂)
  (M : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂))

/-- Block construction commutes with scalar multiplication. -/
theorem blockOp_smul : blockOp (c • A) (c • B) (c • C) (c • D) = c • blockOp A B C D := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [smul_add]) (by simp [smul_add])

private lemma opNorm_comp_proj_incl_le {X Y Z W : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup W]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [NormedSpace 𝕜 W]
    (π : Z →L[𝕜] W) (N : Y →L[𝕜] Z) (ι : X →L[𝕜] Y) (hπ : ‖π‖ ≤ 1) (hι : ‖ι‖ ≤ 1) :
    ‖π ∘L N ∘L ι‖ ≤ ‖N‖ :=
  (opNorm_comp_le π (N ∘L ι)).trans <| (mul_le_mul hπ (opNorm_comp_le N ι) (norm_nonneg _)
    zero_le_one).trans <| by nlinarith [norm_nonneg N]

/-- The `(1, 1)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_blockEntry11_le : ‖M.blockEntry11‖ ≤ ‖M‖ :=
  opNorm_comp_proj_incl_le _ M _ (WithLp.norm_fstL_le_one 2 𝕜 F₁ F₂)
    (WithLp.inlLi 2 𝕜 E₁ E₂).norm_toContinuousLinearMap_le

/-- The `(1, 2)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_blockEntry12_le : ‖M.blockEntry12‖ ≤ ‖M‖ :=
  opNorm_comp_proj_incl_le _ M _ (WithLp.norm_fstL_le_one 2 𝕜 F₁ F₂)
    (WithLp.inrLi 2 𝕜 E₁ E₂).norm_toContinuousLinearMap_le

/-- The `(2, 1)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_blockEntry21_le : ‖M.blockEntry21‖ ≤ ‖M‖ :=
  opNorm_comp_proj_incl_le _ M _ (WithLp.norm_sndL_le_one 2 𝕜 F₁ F₂)
    (WithLp.inlLi 2 𝕜 E₁ E₂).norm_toContinuousLinearMap_le

/-- The `(2, 2)` block entry has operator norm at most `‖M‖`. -/
theorem opNorm_blockEntry22_le : ‖M.blockEntry22‖ ≤ ‖M‖ :=
  opNorm_comp_proj_incl_le _ M _ (WithLp.norm_sndL_le_one 2 𝕜 F₁ F₂)
    (WithLp.inrLi 2 𝕜 E₁ E₂).norm_toContinuousLinearMap_le

private lemma norm_apply_add_apply_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
    (P : E₁ →L[𝕜] V) (Q : E₂ →L[𝕜] V) (x : WithLp 2 (E₁ × E₂)) :
    ‖P x.fst + Q x.snd‖ ≤ (‖P‖ + ‖Q‖) * ‖x‖ :=
  ((norm_add_le _ _).trans (add_le_add (le_opNorm P x.fst) (le_opNorm Q x.snd))).trans <|
    (add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le E₁ x) (norm_nonneg P))
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le E₁ x) (norm_nonneg Q))).trans_eq (by ring)

/-- The operator norm of `blockOp A B C D` is bounded by `‖A‖ + ‖B‖ + ‖C‖ + ‖D‖`. -/
theorem opNorm_blockOp_le : ‖blockOp A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc ‖blockOp A B C D x‖
      ≤ ‖(blockOp A B C D x).fst‖ + ‖(blockOp A B C D x).snd‖ :=
        WithLp.prod_norm_le_norm_fst_add_norm_snd _
    _ ≤ (‖A‖ + ‖B‖) * ‖x‖ + (‖C‖ + ‖D‖) * ‖x‖ :=
        add_le_add (norm_apply_add_apply_le A B x) (norm_apply_add_apply_le C D x)
    _ = (‖A‖ + ‖B‖ + ‖C‖ + ‖D‖) * ‖x‖ := by ring

/-- Operator norm bound in terms of the four block entries. -/
theorem opNorm_le_sum_blockEntries :
    ‖M‖ ≤ ‖M.blockEntry11‖ + ‖M.blockEntry12‖ + ‖M.blockEntry21‖ + ‖M.blockEntry22‖ := by
  conv_lhs => rw [← blockOp_blockEntries M]
  exact opNorm_blockOp_le M.blockEntry11 M.blockEntry12 M.blockEntry21 M.blockEntry22
end BlockSMulAndNorm

section BlockAdjoint
variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

/-- Four-term `L²` inner-product expansion of `⟪y, blockOp A B C D x⟫_𝕜`. -/
theorem inner_blockOp_apply (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁)
    (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂)
    (y : WithLp 2 (F₁ × F₂)) (x : WithLp 2 (E₁ × E₂)) :
    ⟪y, blockOp A B C D x⟫_𝕜 =
      ⟪y.fst, A x.fst⟫_𝕜 + ⟪y.fst, B x.snd⟫_𝕜 + ⟪y.snd, C x.fst⟫_𝕜 + ⟪y.snd, D x.snd⟫_𝕜 := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_apply,
    inner_add_right]; ring

/-- On complete Hilbert spaces, the adjoint of `[[A, B], [C, D]]` is `[[A†, C†], [B†, D†]]`. -/
@[simp, grind =]
theorem adjoint_blockOp [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₁] [CompleteSpace F₂]
    (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    (blockOp A B C D).adjoint = blockOp A.adjoint C.adjoint B.adjoint D.adjoint := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, blockOp_apply,
    inner_add_left, inner_add_right, adjoint_inner_left]; ring

/-- Self-adjointness characterization of `blockOp A B C D` on `WithLp 2 (E₁ × E₂)`. -/
theorem isSelfAdjoint_blockOp_iff [CompleteSpace E₁] [CompleteSpace E₂]
    {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₁} {C : E₁ →L[𝕜] E₂} {D : E₂ →L[𝕜] E₂} :
    IsSelfAdjoint (blockOp A B C D) ↔ IsSelfAdjoint A ∧ IsSelfAdjoint D ∧ B = C.adjoint := by
  rw [isSelfAdjoint_iff', adjoint_blockOp, blockOp_eq_iff, isSelfAdjoint_iff', isSelfAdjoint_iff']
  refine ⟨fun ⟨hA, hCB, _, hD⟩ ↦ ⟨hA, hD, hCB.symm⟩, fun ⟨hA, hD, hBC⟩ ↦ ⟨hA, hBC.symm, ?_, hD⟩⟩
  rw [hBC, adjoint_adjoint]
end BlockAdjoint

section SchurAndAitken
variable {𝕜 E₁ E₂ : Type*} [Ring 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- Upper unipotent `2 × 2` block shear `[[1, X], [0, 1]]` on `WithLp 2 (E₁ × E₂)`. -/
def upperBlockShear (X : E₂ →L[𝕜] E₁) : WithLp 2 (E₁ × E₂) ≃L[𝕜] WithLp 2 (E₁ × E₂) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (blockOp (.id 𝕜 E₁) X 0 (.id 𝕜 E₂))
    (blockOp (.id 𝕜 E₁) (-X) 0 (.id 𝕜 E₂))
    (by simp) (by simp)

/-- Lower unipotent `2 × 2` block shear `[[1, 0], [Y, 1]]` on `WithLp 2 (E₁ × E₂)`. -/
def lowerBlockShear (Y : E₁ →L[𝕜] E₂) : WithLp 2 (E₁ × E₂) ≃L[𝕜] WithLp 2 (E₁ × E₂) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (blockOp (.id 𝕜 E₁) 0 Y (.id 𝕜 E₂))
    (blockOp (.id 𝕜 E₁) 0 (-Y) (.id 𝕜 E₂))
    (by simp) (by simp)

theorem upperBlockShear_def (X : E₂ →L[𝕜] E₁) : upperBlockShear X =
    ContinuousLinearEquiv.ofContinuousLinearMap (blockOp (.id 𝕜 E₁) X 0 (.id 𝕜 E₂))
      (blockOp (.id 𝕜 E₁) (-X) 0 (.id 𝕜 E₂))
      (by simp) (by simp) := rfl

theorem lowerBlockShear_def (Y : E₁ →L[𝕜] E₂) : lowerBlockShear Y =
    ContinuousLinearEquiv.ofContinuousLinearMap (blockOp (.id 𝕜 E₁) 0 Y (.id 𝕜 E₂))
      (blockOp (.id 𝕜 E₁) 0 (-Y) (.id 𝕜 E₂))
      (by simp) (by simp) := rfl

@[simp, grind =] theorem upperBlockShear_apply (X : E₂ →L[𝕜] E₁) (x : WithLp 2 (E₁ × E₂)) :
    upperBlockShear X x = WithLp.toLp 2 (x.fst + X x.snd, x.snd) := by simp [upperBlockShear]

@[simp, grind =] theorem lowerBlockShear_apply (Y : E₁ →L[𝕜] E₂) (x : WithLp 2 (E₁ × E₂)) :
    lowerBlockShear Y x = WithLp.toLp 2 (x.fst, Y x.fst + x.snd) := by simp [lowerBlockShear]

@[simp, grind =] theorem upperBlockShear_symm (X : E₂ →L[𝕜] E₁) :
    (upperBlockShear X).symm = upperBlockShear (-X) := by
  ext x; exact WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [upperBlockShear]) (by simp [upperBlockShear])

@[simp, grind =] theorem lowerBlockShear_symm (Y : E₁ →L[𝕜] E₂) :
    (lowerBlockShear Y).symm = lowerBlockShear (-Y) := by
  ext x; exact WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [lowerBlockShear]) (by simp [lowerBlockShear])

/-- Underlying continuous linear map of the upper block shear `upperBlockShear X`. -/
theorem toContinuousLinearMap_upperBlockShear (X : E₂ →L[𝕜] E₁) :
    (upperBlockShear X).toContinuousLinearMap = blockOp (.id 𝕜 E₁) X 0 (.id 𝕜 E₂) := rfl

/-- Underlying continuous linear map of the lower block shear `lowerBlockShear Y`. -/
theorem toContinuousLinearMap_lowerBlockShear (Y : E₁ →L[𝕜] E₂) :
    (lowerBlockShear Y).toContinuousLinearMap = blockOp (.id 𝕜 E₁) 0 Y (.id 𝕜 E₂) := rfl

@[simp, grind =] theorem upperBlockShear_zero :
    upperBlockShear (0 : E₂ →L[𝕜] E₁) = .refl 𝕜 (WithLp 2 (E₁ × E₂)) := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp, grind =] theorem lowerBlockShear_zero :
    lowerBlockShear (0 : E₁ →L[𝕜] E₂) = .refl 𝕜 (WithLp 2 (E₁ × E₂)) := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp, grind =] theorem upperBlockShear_trans (X₁ X₂ : E₂ →L[𝕜] E₁) :
    (upperBlockShear X₁).trans (upperBlockShear X₂) = upperBlockShear (X₁ + X₂) := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [add_assoc]) (by simp)

@[simp, grind =] theorem lowerBlockShear_trans (Y₁ Y₂ : E₁ →L[𝕜] E₂) :
    (lowerBlockShear Y₁).trans (lowerBlockShear Y₂) = lowerBlockShear (Y₁ + Y₂) := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext (by simp) ?_
  simp only [ContinuousLinearEquiv.trans_apply, lowerBlockShear_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, add_apply]; abel

/-- Lower-right operator Schur complement `D - C ∘L A_inv ∘L B`. -/
def opSchurComplement11 (A_inv : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂) : E₂ →L[𝕜] E₂ := D - C ∘L A_inv ∘L B

/-- Lower-right Schur block inverse candidate
`[[A_inv + A_inv B S_inv C A_inv, -A_inv B S_inv], [-S_inv C A_inv, S_inv]]`. -/
def opSchurInv11 (A_inv : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (S_inv : E₂ →L[𝕜] E₂) :
    WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) :=
  blockOp (A_inv + A_inv ∘L B ∘L S_inv ∘L C ∘L A_inv)
    (-(A_inv ∘L B ∘L S_inv)) (-(S_inv ∘L C ∘L A_inv)) S_inv

/-- Upper-left operator Schur complement `A - B ∘L D_inv ∘L C`. -/
def opSchurComplement22 (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (D_inv : E₂ →L[𝕜] E₂) : E₁ →L[𝕜] E₁ := A - B ∘L D_inv ∘L C

/-- Upper-left Schur block inverse candidate
`[[Δ_inv, -Δ_inv B D_inv], [-D_inv C Δ_inv, D_inv + D_inv C Δ_inv B D_inv]]`. -/
def opSchurInv22 (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D_inv : E₂ →L[𝕜] E₂) (Δ_inv : E₁ →L[𝕜] E₁) :
    WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) :=
  blockOp Δ_inv (-(Δ_inv ∘L B ∘L D_inv)) (-(D_inv ∘L C ∘L Δ_inv))
    (D_inv + D_inv ∘L C ∘L Δ_inv ∘L B ∘L D_inv)

section SchurAPI
variable (A A_inv Δ_inv : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
  (D D_inv S_inv : E₂ →L[𝕜] E₂)

theorem opSchurComplement11_def : opSchurComplement11 A_inv B C D = D - C ∘L A_inv ∘L B := rfl

theorem opSchurComplement22_def : opSchurComplement22 A B C D_inv = A - B ∘L D_inv ∘L C := rfl

theorem opSchurInv11_def : opSchurInv11 A_inv B C S_inv =
    blockOp (A_inv + A_inv ∘L B ∘L S_inv ∘L C ∘L A_inv)
      (-(A_inv ∘L B ∘L S_inv)) (-(S_inv ∘L C ∘L A_inv)) S_inv := rfl

theorem opSchurInv22_def : opSchurInv22 B C D_inv Δ_inv =
    blockOp Δ_inv (-(Δ_inv ∘L B ∘L D_inv)) (-(D_inv ∘L C ∘L Δ_inv))
      (D_inv + D_inv ∘L C ∘L Δ_inv ∘L B ∘L D_inv) := rfl

@[simp, grind =] theorem opSchurComplement11_apply (x₂ : E₂) :
    opSchurComplement11 A_inv B C D x₂ = D x₂ - C (A_inv (B x₂)) := rfl

@[simp, grind =] theorem opSchurComplement22_apply (x₁ : E₁) :
    opSchurComplement22 A B C D_inv x₁ = A x₁ - B (D_inv (C x₁)) := rfl

@[simp, grind =] theorem opSchurComplement11_zero_inv : opSchurComplement11 0 B C D = D := by
  ext; simp

@[simp, grind =] theorem opSchurComplement22_zero_inv : opSchurComplement22 A B C 0 = A := by
  ext; simp

@[simp, grind =] theorem opSchurInv11_zero : opSchurInv11 A_inv 0 0 S_inv =
    blockOp A_inv 0 0 S_inv := by simp [opSchurInv11_def]

@[simp, grind =] theorem opSchurInv22_zero : opSchurInv22 0 0 D_inv Δ_inv =
    blockOp Δ_inv 0 0 D_inv := by simp [opSchurInv22_def]
end SchurAPI

section Aitken
variable {A A_inv Δ_inv : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₁} {C : E₁ →L[𝕜] E₂}
  {D D_inv S_inv : E₂ →L[𝕜] E₂}

/-- Sharp Aitken LDU factorization under `A ∘L A_inv ∘L B = B` and `C ∘L A_inv ∘L A = C`. -/
theorem blockOp_eq_aitken_ldu_of_comp_eq (D : E₂ →L[𝕜] E₂)
    (hAB : A ∘L A_inv ∘L B = B) (hCA : C ∘L A_inv ∘L A = C) :
    blockOp A B C D = (lowerBlockShear (C ∘L A_inv)).toContinuousLinearMap ∘L
      blockOp A 0 0 (opSchurComplement11 A_inv B C D) ∘L
      (upperBlockShear (A_inv ∘L B)).toContinuousLinearMap := by
  rw [toContinuousLinearMap_lowerBlockShear, toContinuousLinearMap_upperBlockShear,
    blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
  have h21 : (C ∘L A_inv) ∘L A = C := by rwa [comp_assoc]
  exact ⟨by ext x; simp, by ext x; simp [hAB], by ext x; simp [h21],
    by ext x₂; simp [hAB, opSchurComplement11_apply]⟩

/-- Aitken block LDU factorization when `A_inv` is a two-sided inverse of `A`. -/
theorem blockOp_eq_aitken_ldu (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂)
    (hA₁ : A ∘L A_inv = 1) (hA₂ : A_inv ∘L A = 1) :
    blockOp A B C D = (lowerBlockShear (C ∘L A_inv)).toContinuousLinearMap ∘L
      blockOp A 0 0 (opSchurComplement11 A_inv B C D) ∘L
      (upperBlockShear (A_inv ∘L B)).toContinuousLinearMap :=
  blockOp_eq_aitken_ldu_of_comp_eq D
    (by rw [← comp_assoc, hA₁, one_def, id_comp]) (by rw [hA₂, one_def, comp_id])

/-- Sharp Aitken UDL factorization under `B ∘L D_inv ∘L D = B` and `D ∘L D_inv ∘L C = C`. -/
theorem blockOp_eq_aitken_udl_of_comp_eq (A : E₁ →L[𝕜] E₁)
    (hBD : B ∘L D_inv ∘L D = B) (hDC : D ∘L D_inv ∘L C = C) :
    blockOp A B C D = (upperBlockShear (B ∘L D_inv)).toContinuousLinearMap ∘L
      blockOp (opSchurComplement22 A B C D_inv) 0 0 D ∘L
      (lowerBlockShear (D_inv ∘L C)).toContinuousLinearMap := by
  rw [toContinuousLinearMap_upperBlockShear, toContinuousLinearMap_lowerBlockShear,
    blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
  have h12 : (B ∘L D_inv) ∘L D = B := by rwa [comp_assoc]
  exact ⟨by ext x₁; simp [hDC, opSchurComplement22_apply, add_comm], by ext x; simp [h12],
    by ext x; simp [hDC], by ext x; simp⟩

/-- Aitken block UDL factorization when `D_inv` is a two-sided inverse of `D`. -/
theorem blockOp_eq_aitken_udl (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (hD₁ : D ∘L D_inv = 1) (hD₂ : D_inv ∘L D = 1) :
    blockOp A B C D = (upperBlockShear (B ∘L D_inv)).toContinuousLinearMap ∘L
      blockOp (opSchurComplement22 A B C D_inv) 0 0 D ∘L
      (lowerBlockShear (D_inv ∘L C)).toContinuousLinearMap :=
  blockOp_eq_aitken_udl_of_comp_eq A
    (by rw [hD₂, one_def, comp_id]) (by rw [← comp_assoc, hD₁, one_def, id_comp])

@[simp, grind =] theorem isUnit_blockOp_diag_iff :
    IsUnit (blockOp A 0 0 D) ↔ IsUnit A ∧ IsUnit D := by
  constructor
  · rintro ⟨u, hu⟩
    set N : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) := ↑u⁻¹
    have hmul : blockOp A 0 0 D * N = 1 := hu ▸ u.mul_inv
    have hinv : N * blockOp A 0 0 D = 1 := hu ▸ u.inv_mul
    rw [← blockOp_blockEntries N, blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff] at hmul hinv
    exact ⟨isUnit_iff_exists.mpr ⟨N.blockEntry11, by simpa [mul_def] using hmul.1,
        by simpa [mul_def] using hinv.1⟩,
      isUnit_iff_exists.mpr ⟨N.blockEntry22, by simpa [mul_def] using hmul.2.2.2,
        by simpa [mul_def] using hinv.2.2.2⟩⟩
  · rintro ⟨⟨uA, rfl⟩, ⟨uD, rfl⟩⟩
    exact isUnit_iff_exists.mpr ⟨blockOp ↑uA⁻¹ 0 0 ↑uD⁻¹,
      by simp [blockOp_mul_blockOp, ← mul_def], by simp [blockOp_mul_blockOp, ← mul_def]⟩

/-- Lower-right Schur inversion criterion when `A_inv` is a two-sided inverse of `A`. -/
theorem isUnit_blockOp_iff_of_inverse11 (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂)
    (hA₁ : A ∘L A_inv = 1) (hA₂ : A_inv ∘L A = 1) :
    IsUnit (blockOp A B C D) ↔ IsUnit (opSchurComplement11 A_inv B C D) := by
  have huA : IsUnit A := isUnit_iff_exists.mpr ⟨A_inv, hA₁, hA₂⟩
  rw [blockOp_eq_aitken_ldu B C D hA₁ hA₂, ← mul_def, ← mul_def,
    IsUnit.mul_left_iff (a := (lowerBlockShear (C ∘L A_inv)).toContinuousLinearMap)
      ⟨(lowerBlockShear (C ∘L A_inv)).toUnit, rfl⟩,
    IsUnit.mul_right_iff (b := (upperBlockShear (A_inv ∘L B)).toContinuousLinearMap)
      ⟨(upperBlockShear (A_inv ∘L B)).toUnit, rfl⟩,
    isUnit_blockOp_diag_iff, and_iff_right huA]

/-- Right inverse identity `blockOp A B C D ∘L opSchurInv11 A_inv B C S_inv = 1`. -/
theorem blockOp_comp_opSchurInv11 (hA : A ∘L A_inv = 1)
    (hS : opSchurComplement11 A_inv B C D ∘L S_inv = 1) :
    blockOp A B C D ∘L opSchurInv11 A_inv B C S_inv = 1 := by
  have hAx (x : E₁) : A (A_inv x) = x := DFunLike.congr_fun hA x
  have hSy (y : E₂) : D (S_inv y) = C (A_inv (B (S_inv y))) + y :=
    sub_eq_iff_eq_add'.mp (DFunLike.congr_fun hS y)
  rw [opSchurInv11_def, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by ext z; simp [hAx], by ext z; simp [hAx], ?_, by ext z; simp [hSy]⟩
  ext z; simp only [comp_apply, add_apply, neg_apply, zero_apply, map_add, map_neg, hSy]; abel

/-- Left inverse identity `opSchurInv11 A_inv B C S_inv ∘L blockOp A B C D = 1`. -/
theorem opSchurInv11_comp_blockOp (hA : A_inv ∘L A = 1)
    (hS : S_inv ∘L opSchurComplement11 A_inv B C D = 1) :
    opSchurInv11 A_inv B C S_inv ∘L blockOp A B C D = 1 := by
  have hAx (x : E₁) : A_inv (A x) = x := DFunLike.congr_fun hA x
  have hSy (y : E₂) : S_inv (D y) = S_inv (C (A_inv (B y))) + y := by
    have h := DFunLike.congr_fun hS y
    simp only [comp_apply, opSchurComplement11_apply, map_sub, one_apply_eq_self] at h
    exact sub_eq_iff_eq_add'.mp h
  rw [opSchurInv11_def, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by ext z; simp [hAx], ?_, by ext z; simp [hAx], by ext z; simp [hSy]⟩
  ext z; simp only [comp_apply, add_apply, neg_apply, zero_apply, map_add, hSy]; abel

/-- Upper-left Schur inversion criterion when `D_inv` is a two-sided inverse of `D`. -/
theorem isUnit_blockOp_iff_of_inverse22 (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂)
    (hD₁ : D ∘L D_inv = 1) (hD₂ : D_inv ∘L D = 1) :
    IsUnit (blockOp A B C D) ↔ IsUnit (opSchurComplement22 A B C D_inv) := by
  have huD : IsUnit D := isUnit_iff_exists.mpr ⟨D_inv, hD₁, hD₂⟩
  rw [blockOp_eq_aitken_udl A B C hD₁ hD₂, ← mul_def, ← mul_def,
    IsUnit.mul_left_iff (a := (upperBlockShear (B ∘L D_inv)).toContinuousLinearMap)
      ⟨(upperBlockShear (B ∘L D_inv)).toUnit, rfl⟩,
    IsUnit.mul_right_iff (b := (lowerBlockShear (D_inv ∘L C)).toContinuousLinearMap)
      ⟨(lowerBlockShear (D_inv ∘L C)).toUnit, rfl⟩,
    isUnit_blockOp_diag_iff, and_iff_left huD]

/-- Right inverse identity `blockOp A B C D ∘L opSchurInv22 B C D_inv Δ_inv = 1`. -/
theorem blockOp_comp_opSchurInv22 (hD : D ∘L D_inv = 1)
    (hΔ : opSchurComplement22 A B C D_inv ∘L Δ_inv = 1) :
    blockOp A B C D ∘L opSchurInv22 B C D_inv Δ_inv = 1 := by
  have hDy (y : E₂) : D (D_inv y) = y := DFunLike.congr_fun hD y
  have hΔx (x : E₁) : A (Δ_inv x) = B (D_inv (C (Δ_inv x))) + x :=
    sub_eq_iff_eq_add'.mp (DFunLike.congr_fun hΔ x)
  rw [opSchurInv22_def, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by ext z; simp [hΔx], ?_, by ext z; simp [hDy], by ext z; simp [hDy]⟩
  ext z; simp only [comp_apply, add_apply, neg_apply, zero_apply, map_add, map_neg, hΔx]; abel

/-- Left inverse identity `opSchurInv22 B C D_inv Δ_inv ∘L blockOp A B C D = 1`. -/
theorem opSchurInv22_comp_blockOp (hD : D_inv ∘L D = 1)
    (hΔ : Δ_inv ∘L opSchurComplement22 A B C D_inv = 1) :
    opSchurInv22 B C D_inv Δ_inv ∘L blockOp A B C D = 1 := by
  have hDy (y : E₂) : D_inv (D y) = y := DFunLike.congr_fun hD y
  have hΔx (x : E₁) : Δ_inv (A x) = Δ_inv (B (D_inv (C x))) + x := by
    have h := DFunLike.congr_fun hΔ x
    simp only [comp_apply, opSchurComplement22_apply, map_sub, one_apply_eq_self] at h
    exact sub_eq_iff_eq_add'.mp h
  rw [opSchurInv22_def, blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by ext z; simp [hΔx], by ext z; simp [hDy], ?_, by ext z; simp [hDy]⟩
  ext z; simp only [comp_apply, add_apply, neg_apply, zero_apply, map_add, hΔx]; abel
end Aitken
end SchurAndAitken

section AitkenFiniteDimensionalAndCounterexample
variable {𝕜 E₁ E₂ : Type*} [DivisionRing 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [Module 𝕜 E₁] [Module 𝕜 E₂]

/-- In finite dimension, the two-sided Aitken LDU factorization holds from `A ∘L A_inv = 1`. -/
theorem blockOp_eq_aitken_ldu_of_finiteDimensional [FiniteDimensional 𝕜 E₁]
    {A A_inv : E₁ →L[𝕜] E₁} (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂)
    (hA : A ∘L A_inv = 1) :
    blockOp A B C D = (lowerBlockShear (C ∘L A_inv)).toContinuousLinearMap ∘L
      blockOp A 0 0 (opSchurComplement11 A_inv B C D) ∘L
      (upperBlockShear (A_inv ∘L B)).toContinuousLinearMap :=
  blockOp_eq_aitken_ldu B C D hA <|
    coe_inj.mp ((LinearMap.comp_eq_id_comm 𝕜 E₁).mp (congrArg toLinearMap hA))

/-- In finite dimension, the two-sided Aitken UDL factorization holds from `D ∘L D_inv = 1`. -/
theorem blockOp_eq_aitken_udl_of_finiteDimensional [FiniteDimensional 𝕜 E₂]
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) {D D_inv : E₂ →L[𝕜] E₂}
    (hD : D ∘L D_inv = 1) :
    blockOp A B C D = (upperBlockShear (B ∘L D_inv)).toContinuousLinearMap ∘L
      blockOp (opSchurComplement22 A B C D_inv) 0 0 D ∘L
      (lowerBlockShear (D_inv ∘L C)).toContinuousLinearMap :=
  blockOp_eq_aitken_udl A B C hD <|
    coe_inj.mp ((LinearMap.comp_eq_id_comm 𝕜 E₂).mp (congrArg toLinearMap hD))

/-- Infinite-dimensional Hilbert-space counterexample showing that a one-sided right inverse
`A ∘L A_inv = 1` does not suffice for two-sided Aitken LDU factorization. -/
theorem exists_not_aitken_ldu_of_comp_eq_one :
    ∃ (E₁ E₂ : Type) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℝ E₁)
      (_ : CompleteSpace E₁) (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℝ E₂)
      (_ : CompleteSpace E₂) (A A_inv : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₁)
      (C : E₁ →L[ℝ] E₂) (D : E₂ →L[ℝ] E₂),
      A ∘L A_inv = 1 ∧ blockOp A B C D ≠
        (lowerBlockShear (C ∘L A_inv)).toContinuousLinearMap ∘L
          blockOp A 0 0 (opSchurComplement11 A_inv B C D) ∘L
          (upperBlockShear (A_inv ∘L B)).toContinuousLinearMap := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hv : Orthonormal ℝ (b ∘ Nat.succ) := b.orthonormal.comp Nat.succ Nat.succ_injective
  let S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    hv.orthogonalFamily.linearIsometry.toContinuousLinearMap
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := b 0
  have hSS : S.adjoint ∘L S = 1 := by
    ext x : 1; refine ext_inner_right ℝ fun y ↦ ?_
    rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
    exact hv.orthogonalFamily.linearIsometry.inner_map_map x y
  have hSe₀ : S.adjoint e₀ = 0 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_zero_left, adjoint_inner_left]
    refine ((hv.orthogonalFamily.hasSum_linearIsometry y).map (innerSL ℝ e₀)
      (innerSL ℝ e₀).continuous).unique ?_
    convert hasSum_zero (α := ℝ) (β := ℕ) using 1
    ext i
    change ⟪e₀, LinearIsometry.toSpanSingleton ℝ _ (hv.1 i) (y i)⟫_ℝ = 0
    rw [LinearIsometry.toSpanSingleton_apply, inner_smul_right]
    dsimp only [e₀, Function.comp_apply]
    rw [b.orthonormal.2 (Nat.zero_ne_add_one i), mul_zero]
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  refine ⟨_, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S.adjoint, S, 0, innerSL ℝ e₀, 0, hSS, fun hEq ↦ ?_⟩
  have h21 := DFunLike.congr_fun (congrArg blockEntry21 hEq) e₀
  simp only [toContinuousLinearMap_lowerBlockShear, toContinuousLinearMap_upperBlockShear,
    comp_zero, blockOp_comp_blockOp, blockEntry21_blockOp, zero_comp, comp_id, id_comp,
    add_zero, comp_apply, hSe₀, map_zero, innerSL_apply_apply, he₀] at h21
  norm_num at h21
end AitkenFiniteDimensionalAndCounterexample

section StrictPositivity
variable {𝕜 E E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

@[simp, grind =] theorem adjoint_opSchurComplement11 (A_inv : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂) : (opSchurComplement11 A_inv B C D).adjoint =
      opSchurComplement11 A_inv.adjoint C.adjoint B.adjoint D.adjoint := by
  rw [opSchurComplement11_def, map_sub, adjoint_comp, adjoint_comp, comp_assoc]; rfl

@[simp, grind =] theorem adjoint_opSchurComplement22 (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁)
    (C : E₁ →L[𝕜] E₂) (D_inv : E₂ →L[𝕜] E₂) : (opSchurComplement22 A B C D_inv).adjoint =
      opSchurComplement22 A.adjoint C.adjoint B.adjoint D_inv.adjoint := by
  rw [opSchurComplement22_def, map_sub, adjoint_comp, adjoint_comp, comp_assoc]; rfl

/-- On a complete Hilbert space over `RCLike 𝕜`, `A` is strictly positive (`0 ≤ A` and `IsUnit A`)
iff `A` is self-adjoint and uniformly coercive. -/
theorem isStrictlyPositive_iff_exists_coercive {A : E →L[𝕜] E} :
    IsStrictlyPositive A ↔
      IsSelfAdjoint A ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_𝕜 := by
  constructor
  · intro hA
    obtain ⟨hA0, ⟨u, rfl⟩⟩ := IsStrictlyPositive.iff_of_unital.mp hA
    have hpos : (u : E →L[𝕜] E).IsPositive := nonneg_iff_isPositive.mp hA0
    set M : ℝ := ‖(u : E →L[𝕜] E)‖ + 1
    set K : ℝ := ‖(↑u⁻¹ : E →L[𝕜] E)‖ + 1
    have hM : 0 < M := by positivity
    have hK : 0 < K := by positivity
    refine ⟨hpos.isSelfAdjoint, (M * K ^ 2)⁻¹, by positivity, fun x ↦ ?_⟩
    set y : E := (u : E →L[𝕜] E) x
    have hxy : (↑u⁻¹ : E →L[𝕜] E) y = x := by
      simpa only [y, mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.inv_mul x
    have hz := hpos.re_inner_nonneg_right (x - ((M⁻¹ : ℝ) : 𝕜) • y)
    have hsym : ⟪x, (u : E →L[𝕜] E) y⟫_𝕜 = ⟪y, y⟫_𝕜 := (hpos.inner_left_eq_inner_right x y).symm
    have hexp : RCLike.re ⟪x - ((M⁻¹ : ℝ) : 𝕜) • y, (u : E →L[𝕜] E) (x - ((M⁻¹ : ℝ) : 𝕜) • y)⟫_𝕜 =
        RCLike.re ⟪x, y⟫_𝕜 - 2 * M⁻¹ * ‖y‖ ^ 2 + M⁻¹ ^ 2 * RCLike.re ⟪y, (u : E →L[𝕜] E) y⟫_𝕜 := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, hsym, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      rw [show (u : E →L[𝕜] E) x = y from rfl, inner_self_eq_norm_sq]; ring
    have hyu : RCLike.re ⟪y, (u : E →L[𝕜] E) y⟫_𝕜 ≤ M * ‖y‖ ^ 2 :=
      (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (le_opNorm _ y) (norm_nonneg y)).trans (by nlinarith)
    have hM2 : M⁻¹ ^ 2 * RCLike.re ⟪y, (u : E →L[𝕜] E) y⟫_𝕜 ≤ M⁻¹ * ‖y‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hyu (by positivity)).trans_eq (by field_simp)
    have hxB2 : ‖x‖ ^ 2 ≤ K ^ 2 * ‖y‖ ^ 2 := by
      have hxB : ‖x‖ ≤ K * ‖y‖ := hxy ▸ (le_opNorm _ y).trans (by nlinarith [norm_nonneg y])
      nlinarith [norm_nonneg x, norm_nonneg y]
    exact (mul_le_mul_of_nonneg_left hxB2 (by positivity)).trans <|
      (by field_simp : (M * K ^ 2)⁻¹ * (K ^ 2 * ‖y‖ ^ 2) = M⁻¹ * ‖y‖ ^ 2).le.trans (by linarith)
  · rintro ⟨hAsa, c, hc, hcoer⟩
    refine IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr ?_,
      isUnit_of_coercive A hc fun z ↦ by rw [inner_re_symm]; exact hcoer z⟩
    exact isPositive_def'.mpr ⟨hAsa, fun x ↦ by
      rw [reApplyInnerSelf, inner_re_symm]
      exact (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hcoer x)⟩

/-- Three-way characterization of strict positivity for `A : E →L[𝕜] E`: `IsStrictlyPositive A`,
scalar Loewner lower bound `c • 1 ≤ A`, and uniform coercivity `c * ‖x‖ ^ 2 ≤ re ⟪x, A x⟫`. -/
theorem isStrictlyPositive_tfae [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (A : E →L[𝕜] E) :
    [IsStrictlyPositive A,
      IsSelfAdjoint A ∧ ∃ c : ℝ, 0 < c ∧ c • (1 : E →L[𝕜] E) ≤ A,
      IsSelfAdjoint A ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_𝕜].TFAE := by
  tfae_have 1 ↔ 3 := isStrictlyPositive_iff_exists_coercive
  tfae_have 2 ↔ 3 := by
    refine and_congr_right fun hAsa ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    have hc1 : c • (1 : E →L[𝕜] E) = (c : 𝕜) • (1 : E →L[𝕜] E) := by ext x; simp
    have hsa_sub : IsSelfAdjoint (A - c • (1 : E →L[𝕜] E)) := by
      rw [hc1, IsSelfAdjoint, star_sub, hAsa.star_eq, star_smul, RCLike.star_def,
        RCLike.conj_ofReal, star_one]
    rw [le_def, isPositive_def', and_iff_right hsa_sub]
    refine forall_congr' fun x ↦ ?_
    rw [reApplyInnerSelf, hc1, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      inner_re_symm, sub_nonneg]
  tfae_finish

/-- Loewner scalar lower-bound characterization of strict positivity on a Hilbert space. -/
theorem isStrictlyPositive_iff_exists_smul_one_le [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {A : E →L[𝕜] E} :
    IsStrictlyPositive A ↔ IsSelfAdjoint A ∧ ∃ c : ℝ, 0 < c ∧ c • (1 : E →L[𝕜] E) ≤ A :=
  (isStrictlyPositive_tfae A).out 1 2

/-- The inverse of a strictly positive unit in `E →L[𝕜] E` is strictly positive. -/
theorem _root_.Units.isStrictlyPositive_inv {u : (E →L[𝕜] E)ˣ}
    (hu : IsStrictlyPositive (u : E →L[𝕜] E)) :
    IsStrictlyPositive (↑u⁻¹ : E →L[𝕜] E) := by
  obtain ⟨husa, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hu
  have hinv_sa : IsSelfAdjoint (↑u⁻¹ : E →L[𝕜] E) := by
    calc star (↑u⁻¹ : E →L[𝕜] E)
        = (↑u⁻¹ : E →L[𝕜] E) * star ((↑u⁻¹ : E →L[𝕜] E) * (u : E →L[𝕜] E)) := by
          rw [star_mul, husa.star_eq, ← mul_assoc, u.inv_mul, one_mul]
      _ = ↑u⁻¹ := by rw [u.inv_mul, star_one, mul_one]
  set M : ℝ := ‖(u : E →L[𝕜] E)‖ + 1
  have hM : 0 < M := by positivity
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hinv_sa, c / M ^ 2, by positivity, fun y ↦ ?_⟩
  set x : E := (↑u⁻¹ : E →L[𝕜] E) y
  have hxy : (u : E →L[𝕜] E) x = y := by
    simpa only [x, mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.mul_inv y
  have hyx : ‖y‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
    have h1 : ‖y‖ ≤ M * ‖x‖ := hxy ▸ (le_opNorm _ x).trans (by nlinarith [norm_nonneg x])
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hinner : RCLike.re ⟪y, (↑u⁻¹ : E →L[𝕜] E) y⟫_𝕜 = RCLike.re ⟪x, (u : E →L[𝕜] E) x⟫_𝕜 := by
    change RCLike.re ⟪y, x⟫_𝕜 = RCLike.re ⟪x, (u : E →L[𝕜] E) x⟫_𝕜; rw [← hxy, inner_re_symm]
  rw [hinner]
  exact (mul_le_mul_of_nonneg_left hyx (by positivity)).trans <|
    (by field_simp : c / M ^ 2 * (M ^ 2 * ‖x‖ ^ 2) = c * ‖x‖ ^ 2).le.trans (hcoer x)

/-- `Ring.inverse` preserves strict positivity on `E →L[𝕜] E`. -/
theorem IsStrictlyPositive.ringInverse {A : E →L[𝕜] E} (hA : IsStrictlyPositive A) :
    IsStrictlyPositive (Ring.inverse A) := by
  obtain ⟨u, rfl⟩ := hA.isUnit
  rw [Ring.inverse_unit u]; exact _root_.Units.isStrictlyPositive_inv hA

/-- Quadratic-form completion of the square for `[[A, B], [B†, D]]` when `A` is self-adjoint and
`A ∘L A_inv = 1`. -/
theorem re_inner_blockOp_self_eq_add_opSchurComplement11
    {A A_inv : E₁ →L[𝕜] E₁} (B : E₂ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂)
    (hAsa : IsSelfAdjoint A) (hA : A ∘L A_inv = 1) (x : WithLp 2 (E₁ × E₂)) :
    RCLike.re ⟪x, blockOp A B B.adjoint D x⟫_𝕜 =
      RCLike.re ⟪x.fst + A_inv (B x.snd), A (x.fst + A_inv (B x.snd))⟫_𝕜 +
        RCLike.re ⟪x.snd, opSchurComplement11 A_inv B B.adjoint D x.snd⟫_𝕜 := by
  set u : E₁ := A_inv (B x.snd)
  have hAu : A u = B x.snd := by
    simpa only [u, comp_apply, one_apply_eq_self] using DFunLike.congr_fun hA (B x.snd)
  have huAx : ⟪u, A x.fst⟫_𝕜 = ⟪x.snd, B.adjoint x.fst⟫_𝕜 := by
    rw [← hAsa.adjoint_eq, adjoint_inner_right, hAu, adjoint_inner_right]
  have huB : RCLike.re ⟪u, B x.snd⟫_𝕜 = RCLike.re ⟪x.snd, B.adjoint (A_inv (B x.snd))⟫_𝕜 := by
    rw [inner_re_symm, adjoint_inner_right]
  rw [inner_blockOp_apply, A.map_add, inner_add_left, inner_add_right, inner_add_right,
    opSchurComplement11_apply, inner_sub_right]
  simp only [map_add, map_sub, hAu, huAx, huB]; ring

/-- Lower-right Schur-complement strict positivity theorem: `[[A, B], [B†, D]]` is strictly
positive on `WithLp 2 (E₁ × E₂)` if and only if `A` and `D - B† A⁻¹ B` are strictly positive. -/
theorem isStrictlyPositive_blockOp_iff_11
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    IsStrictlyPositive (blockOp A B B.adjoint D) ↔
      IsStrictlyPositive A ∧
        IsStrictlyPositive (opSchurComplement11 (Ring.inverse A) B B.adjoint D) := by
  set S : E₂ →L[𝕜] E₂ := opSchurComplement11 (Ring.inverse A) B B.adjoint D
  have hPA (hM : IsStrictlyPositive (blockOp A B B.adjoint D)) : IsStrictlyPositive A := by
    obtain ⟨hMsa, c, hc, hMcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hM
    exact isStrictlyPositive_iff_exists_coercive.mpr ⟨(isSelfAdjoint_blockOp_iff.mp hMsa).1, c, hc,
      fun x₁ ↦ by simpa using hMcoer (WithLp.toLp 2 (x₁, 0))⟩
  by_cases hA : IsStrictlyPositive A; swap
  · exact ⟨fun hM ↦ (hA (hPA hM)).elim, fun ⟨hA', _⟩ ↦ (hA hA').elim⟩
  obtain ⟨hAsa, c₁, hc₁, hAcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hA
  have hAAinv : A ∘L Ring.inverse A = 1 := Ring.mul_inverse_cancel A hA.isUnit
  have hAinVsa : IsSelfAdjoint (Ring.inverse A) :=
    (nonneg_iff_isPositive.mp (IsStrictlyPositive.ringInverse hA).nonneg).isSelfAdjoint
  refine ⟨fun hM ↦ ⟨hA, ?_⟩, fun ⟨_, hS⟩ ↦ ?_⟩
  · obtain ⟨hMsa, c, hc, hMcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hM
    have hDsa := (isSelfAdjoint_blockOp_iff.mp hMsa).2.1
    refine isStrictlyPositive_iff_exists_coercive.mpr
      ⟨by rw [isSelfAdjoint_iff', adjoint_opSchurComplement11, adjoint_adjoint, hAinVsa.adjoint_eq,
        hDsa.adjoint_eq], c, hc, fun x₂ ↦ ?_⟩
    set x : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (-Ring.inverse A (B x₂), x₂)
    have hsq := re_inner_blockOp_self_eq_add_opSchurComplement11 B D hAsa hAAinv x
    simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, neg_add_cancel, map_zero, inner_zero_right,
      zero_add] at hsq
    have hnorm : c * ‖x₂‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [x, WithLp.toLp_fst, WithLp.toLp_snd]
      nlinarith [sq_nonneg ‖-Ring.inverse A (B x₂)‖]
    exact hnorm.trans ((hMcoer x).trans_eq hsq)
  · obtain ⟨hSsa, c₂, hc₂, hScoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hS
    have hD_eq : D = S + B.adjoint ∘L Ring.inverse A ∘L B := by
      ext x₂; simp [S, opSchurComplement11_apply]
    have hDsa : IsSelfAdjoint D := by
      rw [hD_eq, isSelfAdjoint_iff', map_add, hSsa.adjoint_eq, adjoint_comp, adjoint_comp,
        adjoint_adjoint, hAinVsa.adjoint_eq, comp_assoc]
    set K : ℝ := ‖Ring.inverse A ∘L B‖
    have hden : 0 < 1 + 2 * K ^ 2 := by positivity
    set α : ℝ := min (c₁ / 2) (c₂ / (1 + 2 * K ^ 2))
    refine isStrictlyPositive_iff_exists_coercive.mpr
      ⟨isSelfAdjoint_blockOp_iff.mpr ⟨hAsa, hDsa, (adjoint_adjoint B).symm⟩,
        α, lt_min (by positivity) (by positivity), fun x ↦ ?_⟩
    set w : E₁ := x.fst + (Ring.inverse A ∘L B) x.snd
    have hsq := re_inner_blockOp_self_eq_add_opSchurComplement11 B D hAsa hAAinv x
    have hw_tri : ‖x.fst‖ ≤ ‖w‖ + K * ‖x.snd‖ :=
      (congrArg norm (eq_sub_of_add_eq (a := x.fst) rfl)).le.trans <|
        (norm_sub_le _ _).trans <| by gcongr; exact le_opNorm _ _
    have hw_sq : ‖x.fst‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * K ^ 2 * ‖x.snd‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w‖ - K * ‖x.snd‖), pow_le_pow_left₀ (norm_nonneg _) hw_tri 2]
    have hα₁ : 2 * α ≤ c₁ := by linarith [min_le_left (c₁ / 2) (c₂ / (1 + 2 * K ^ 2))]
    have hα₂ : (1 + 2 * K ^ 2) * α ≤ c₂ :=
      (le_div_iff₀' hden).mp (min_le_right (c₁ / 2) (c₂ / (1 + 2 * K ^ 2)))
    have hα0 : 0 ≤ α := (lt_min (by positivity) (by positivity)).le
    calc α * ‖x‖ ^ 2 = α * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) := by rw [WithLp.prod_norm_sq_eq_of_L2]
      _ ≤ α * (2 * ‖w‖ ^ 2 + 2 * K ^ 2 * ‖x.snd‖ ^ 2 + ‖x.snd‖ ^ 2) := by gcongr
      _ = (2 * α) * ‖w‖ ^ 2 + ((1 + 2 * K ^ 2) * α) * ‖x.snd‖ ^ 2 := by ring
      _ ≤ c₁ * ‖w‖ ^ 2 + c₂ * ‖x.snd‖ ^ 2 := by gcongr
      _ ≤ RCLike.re ⟪w, A w⟫_𝕜 + RCLike.re ⟪x.snd, S x.snd⟫_𝕜 :=
        add_le_add (hAcoer w) (hScoer x.snd)
      _ = RCLike.re ⟪x, blockOp A B B.adjoint D x⟫_𝕜 := hsq.symm

/-- Upper-left Schur-complement strict positivity theorem: `[[A, B], [B†, D]]` is strictly
positive on `WithLp 2 (E₁ × E₂)` if and only if `D` and `A - B D⁻¹ B†` are strictly positive. -/
theorem isStrictlyPositive_blockOp_iff_22
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    IsStrictlyPositive (blockOp A B B.adjoint D) ↔
      IsStrictlyPositive D ∧
        IsStrictlyPositive (opSchurComplement22 A B B.adjoint (Ring.inverse D)) := by
  let U : WithLp 2 (E₂ × E₁) ≃ₗᵢ[𝕜] WithLp 2 (E₁ × E₂) :=
    LinearIsometryEquiv.withLpProdComm 2 𝕜 E₂ E₁
  have hswap : U.symm.conjStarAlgEquiv (blockOp A B B.adjoint D) =
      blockOp D B.adjoint B.adjoint.adjoint A := by
    ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [U, add_comm]
  have hconj : IsStrictlyPositive (U.symm.conjStarAlgEquiv (blockOp A B B.adjoint D)) ↔
      IsStrictlyPositive (blockOp A B B.adjoint D) := by
    simp only [IsStrictlyPositive.iff_of_unital, nonneg_iff_isPositive]
    exact and_congr (LinearMap.isPositive_linearIsometryEquiv_conj_iff U.symm)
      (MulEquiv.isUnit_map (f := U.symm.conjStarAlgEquiv.toMulEquiv))
  rw [← hconj, hswap, isStrictlyPositive_blockOp_iff_11 D B.adjoint A, adjoint_adjoint]
  rfl

/-- Four-way `2 × 2` block positivity characterization of contractions `T : E₂ →L[𝕜] E₁`:
`‖T‖ ≤ 1`, `T† ∘L T ≤ 1`, `T ∘L T† ≤ 1`, and `(blockOp 1 T T.adjoint 1).IsPositive`. -/
theorem contraction_blockOp_tfae (T : E₂ →L[𝕜] E₁) :
    [‖T‖ ≤ 1, T.adjoint ∘L T ≤ 1, T ∘L T.adjoint ≤ 1,
      (blockOp 1 T T.adjoint 1).IsPositive].TFAE := by
  tfae_have 3 ↔ 1 := T.self_comp_adjoint_le_one_iff
  tfae_have 2 ↔ 1 := by
    have hadj := T.adjoint.self_comp_adjoint_le_one_iff
    rwa [adjoint_adjoint, LinearIsometryEquiv.norm_map] at hadj
  tfae_have 2 ↔ 4 := by
    have hsa_def : IsSelfAdjoint (1 - T.adjoint ∘L T) :=
      (IsSelfAdjoint.one _).sub (isPositive_adjoint_comp_self T).isSelfAdjoint
    have hsa_blk : IsSelfAdjoint (blockOp 1 T T.adjoint 1) :=
      isSelfAdjoint_blockOp_iff.mpr
        ⟨IsSelfAdjoint.one _, IsSelfAdjoint.one _, (adjoint_adjoint T).symm⟩
    have hcomp (x : WithLp 2 (E₁ × E₂)) :
        RCLike.re ⟪x, blockOp 1 T T.adjoint 1 x⟫_𝕜 =
          ‖x.fst + T x.snd‖ ^ 2 + RCLike.re ⟪x.snd, (1 - T.adjoint ∘L T) x.snd⟫_𝕜 := by
      have hsq := re_inner_blockOp_self_eq_add_opSchurComplement11 (A := 1) (A_inv := 1) T 1
        (IsSelfAdjoint.one _) (by ext y; simp) x
      have hschur : opSchurComplement11 1 T T.adjoint 1 = 1 - T.adjoint ∘L T := by
        ext y; simp [opSchurComplement11_apply]
      rw [hsq, hschur]; simp
    rw [le_def, isPositive_def', and_iff_right hsa_def, isPositive_def', and_iff_right hsa_blk]
    refine ⟨fun h x ↦ ?_, fun h x₂ ↦ ?_⟩
    · rw [reApplyInnerSelf, inner_re_symm, hcomp]
      have hx2 : 0 ≤ RCLike.re ⟪x.snd, (1 - T.adjoint ∘L T) x.snd⟫_𝕜 := by
        rw [← inner_re_symm]; exact h x.snd
      positivity
    · set x : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (-T x₂, x₂)
      have hx : 0 ≤ RCLike.re ⟪x, blockOp 1 T T.adjoint 1 x⟫_𝕜 := by
        rw [← inner_re_symm]; exact h x
      rw [hcomp] at hx
      simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, neg_add_cancel, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hx
      rwa [reApplyInnerSelf, inner_re_symm]
  tfae_finish

/-- The self-adjoint dilation block `[[1, T], [T†, 1]]` is positive if and only if `‖T‖ ≤ 1`. -/
theorem isPositive_blockOp_one_iff_opNorm_le_one (T : E₂ →L[𝕜] E₁) :
    (blockOp 1 T T.adjoint 1).IsPositive ↔ ‖T‖ ≤ 1 :=
  (contraction_blockOp_tfae T).out 4 1
end StrictPositivity

section Witnesses

/-- Active positive witness on `WithLp 2 (ℝ × ℝ)`: `[[2, 1], [1, 2]]` is strictly positive with
nonzero off-diagonal block. -/
theorem exists_isStrictlyPositive_blockOp_real :
    ∃ (A B D : ℝ →L[ℝ] ℝ), B ≠ 0 ∧ IsStrictlyPositive (blockOp A B B.adjoint D) := by
  let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • 1
  refine ⟨A, 1, A, fun hB ↦ by have h1 := DFunLike.congr_fun hB 1; norm_num at h1, ?_⟩
  let uA : (ℝ →L[ℝ] ℝ)ˣ := ⟨A, (2⁻¹ : ℝ) • 1, by ext; simp [A], by ext; simp [A]⟩
  have hinv : Ring.inverse A = (2⁻¹ : ℝ) • (1 : ℝ →L[ℝ] ℝ) := Ring.inverse_unit uA
  have hS : opSchurComplement11 (Ring.inverse A) (1 : ℝ →L[ℝ] ℝ)
      (1 : ℝ →L[ℝ] ℝ).adjoint A = (3 / 2 : ℝ) • 1 := by
    ext; simp only [A, hinv, adjoint_one, opSchurComplement11_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul]; ring
  have h1 : IsStrictlyPositive (1 : ℝ →L[ℝ] ℝ) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr isPositive_one, isUnit_one⟩
  rw [isStrictlyPositive_blockOp_iff_11, hS]
  exact ⟨h1.smul (by norm_num), h1.smul (by norm_num)⟩

/-- Negative witness on `WithLp 2 (ℝ × ℝ)`: `[[1, 1], [1, 1]]` is positive (`IsPositive`) with
nonzero off-diagonal block, yet is not strictly positive. -/
theorem exists_isPositive_not_isStrictlyPositive_blockOp_real :
    ∃ (T : ℝ →L[ℝ] ℝ), T ≠ 0 ∧ (blockOp 1 T T.adjoint 1).IsPositive ∧
      ¬ IsStrictlyPositive (blockOp 1 T T.adjoint 1) := by
  refine ⟨1, fun h0 ↦ by have h1 := DFunLike.congr_fun h0 1; norm_num at h1,
    (isPositive_blockOp_one_iff_opNorm_le_one 1).mpr <|
      opNorm_le_bound _ zero_le_one fun _ ↦ by simp, fun hsp ↦ ?_⟩
  obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
  let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, -1)
  have hv0 : blockOp 1 (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ).adjoint 1 v = 0 :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp [v, adjoint_one]) (by simp [v, adjoint_one])
  have hcv := hcoer v
  have hvnorm : ‖v‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, norm_one, norm_neg]; norm_num
  rw [hv0, inner_zero_right, RCLike.zero_re, hvnorm] at hcv; linarith
end Witnesses

end ContinuousLinearMap
