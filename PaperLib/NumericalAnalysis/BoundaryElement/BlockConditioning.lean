module

public import PaperLib.Analysis.Matrix.Perturbation

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# Block-Triangular Algebra, Anti-Diagonal Inversion, and Limit Conditioning

Reusable matrix-analytic infrastructure on `3 × 3` block decompositions `α₁ ⊕ α₂ ⊕ α₃` and
low-frequency Euclidean condition-number convergence:

1. **`3 × 3` block-triangular and anti-triangular predicates**: `IsBlockLowerTri3` (`(1,2)`,
   `(1,3)`, and `(2,3)` blocks vanish), `IsBlockAntiUpperTri3` (`(2,3)`, `(3,2)`, and `(3,3)`
   blocks vanish), and `IsBlockAntiLowerTri3` (`(1,1)`, `(1,2)`, and `(2,1)` blocks vanish), with
   closure of `IsBlockLowerTri3` under addition, rectangular multiplication, and square inversion
   over any commutative ring.
2. **Canonical block-reversal witness and anti-triangular inversion duality**: the explicit
   block-reversal equivalence `blockRevEquiv3` and anti-diagonal swap matrix `antiDiagSwap` satisfy
   `antiDiagSwap * antiDiagSwapᵀ = 1`, `antiDiagSwapᵀ * antiDiagSwap = 1`,
   `IsBlockAntiUpperTri3 antiDiagSwap`, and `IsBlockAntiLowerTri3 antiDiagSwapᵀ`, providing a
   constructive invertible witness for arbitrary finite block index types `α₁, α₂, α₃` and yielding
   the inversion duality `IsBlockAntiUpperTri3 M ↔ IsBlockAntiLowerTri3 N` whenever `M * N = 1`.
3. **Swapped-block dimension obstruction**: over a field `K`, any matrix
   `M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K` with injective `M.vecMul` (or a right inverse
   `M * N = 1`) whose `(1,2)` and `(1,3)` blocks vanish satisfies
   `Fintype.card α₁ ≤ Fintype.card β₁`, ruling out block lower-triangularity when
   `Fintype.card β₁ < Fintype.card α₁`.
4. **Euclidean condition-number continuity and filter convergence**: `Matrix.l2CondNumber` is
   continuous at every invertible matrix `S₀` over `[RCLike 𝕜]`, so convergence `S a → S₀` along
   any filter (in particular as `ω → 0⁺`) implies eventual invertibility and convergence of
   `Matrix.l2CondNumber (S a)` to `Matrix.l2CondNumber S₀`.

## Main declarations

- `BoundaryElement.IsBlockLowerTri3`, `BoundaryElement.IsBlockAntiUpperTri3`,
  `BoundaryElement.IsBlockAntiLowerTri3`, `BoundaryElement.IsBlockLowerTri3.add`,
  `BoundaryElement.IsBlockLowerTri3.mul`, `BoundaryElement.isBlockLowerTri3_inv_iff`.
- `BoundaryElement.blockRevEquiv3`, `BoundaryElement.antiDiagSwap`,
  `BoundaryElement.isBlockAntiUpperTri3_antiDiagSwap`,
  `BoundaryElement.isBlockAntiLowerTri3_transpose_antiDiagSwap`,
  `BoundaryElement.antiDiagSwap_mul_transpose`, `BoundaryElement.transpose_antiDiagSwap_mul`,
  `BoundaryElement.isUnit_antiDiagSwap`, `BoundaryElement.exists_isUnit_and_isBlockAntiUpperTri3`,
  `BoundaryElement.exists_mul_eq_one_and_isBlockAntiUpperTri3`,
  `BoundaryElement.isBlockAntiUpperTri3_iff_isBlockAntiLowerTri3_of_mul_eq_one`,
  `BoundaryElement.isBlockAntiLowerTri3_inv_of_isBlockAntiUpperTri3`.
- `BoundaryElement.card_le_of_isUnit_blockRowZero`,
  `BoundaryElement.not_isBlockLowerTri3_of_card_lt`,
  `BoundaryElement.card_le_of_mul_eq_one_blockRowZero`,
  `BoundaryElement.not_isBlockLowerTri3_of_mul_eq_one_of_card_lt`.
- `BoundaryElement.continuousAt_l2CondNumber_of_isUnit`,
  `BoundaryElement.eventually_isUnit_and_tendsto_l2CondNumber`,
  `BoundaryElement.tendsto_l2CondNumber_of_tendsto_isUnit`.

## References

* Chien V. Le, Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
  Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*, arXiv:2608.08314
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BoundaryElement

open scoped Matrix

/-! ### `3 × 3` block-triangular and anti-triangular matrices -/

section BlockMatrices3

section BlockDefs

variable {α₁ α₂ α₃ β₁ β₂ β₃ R : Type*} [Zero R]

/-- A `3 × 3` block matrix `M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R` is *block
lower-triangular* if its `(1,2)`, `(1,3)`, and `(2,3)` blocks vanish. -/
def IsBlockLowerTri3 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) : Prop :=
  (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inr j)) = 0) ∧
    (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0)

/-- Definitional expansion of `BoundaryElement.IsBlockLowerTri3`. -/
theorem isBlockLowerTri3_def (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) :
    IsBlockLowerTri3 M ↔
      (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0) ∧
        (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inr j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) := by rfl

/-- Characterization of `BoundaryElement.IsBlockLowerTri3`. -/
@[grind =] theorem isBlockLowerTri3_iff {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R} :
    IsBlockLowerTri3 M ↔
      (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0) ∧
        (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inr j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) := by rfl

/-- Entrywise vanishing of the `(1,2)` block of a block lower-triangular `3 × 3` matrix. -/
theorem IsBlockLowerTri3.apply₁₂ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockLowerTri3 M) (i : α₁) (j : β₂) :
    M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0 := h.1 i j

/-- Entrywise vanishing of the `(1,3)` block of a block lower-triangular `3 × 3` matrix. -/
theorem IsBlockLowerTri3.apply₁₃ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockLowerTri3 M) (i : α₁) (j : β₃) :
    M (Sum.inl i) (Sum.inr (Sum.inr j)) = 0 := h.2.1 i j

/-- Entrywise vanishing of the `(2,3)` block of a block lower-triangular `3 × 3` matrix. -/
theorem IsBlockLowerTri3.apply₂₃ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockLowerTri3 M) (i : α₂) (j : β₃) :
    M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0 := h.2.2 i j

/-- The zero `3 × 3` block matrix is block lower-triangular. -/
@[simp] theorem isBlockLowerTri3_zero :
    IsBlockLowerTri3 (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A `3 × 3` block matrix `M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R` is *block
anti-upper-triangular* if its `(2,3)`, `(3,2)`, and `(3,3)` blocks vanish. -/
def IsBlockAntiUpperTri3 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) : Prop :=
  (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) ∧
    (∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0)

/-- Definitional expansion of `BoundaryElement.IsBlockAntiUpperTri3`. -/
theorem isBlockAntiUpperTri3_def (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) :
    IsBlockAntiUpperTri3 M ↔
      (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0) := by rfl

/-- Characterization of `BoundaryElement.IsBlockAntiUpperTri3`. -/
@[grind =] theorem isBlockAntiUpperTri3_iff {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R} :
    IsBlockAntiUpperTri3 M ↔
      (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0) := by rfl

/-- Entrywise vanishing of the `(2,3)` block of a block anti-upper-triangular `3 × 3` matrix. -/
theorem IsBlockAntiUpperTri3.apply₂₃ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockAntiUpperTri3 M) (i : α₂) (j : β₃) :
    M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0 := h.1 i j

/-- Entrywise vanishing of the `(3,2)` block of a block anti-upper-triangular `3 × 3` matrix. -/
theorem IsBlockAntiUpperTri3.apply₃₂ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockAntiUpperTri3 M) (i : α₃) (j : β₂) :
    M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0 := h.2.1 i j

/-- Entrywise vanishing of the `(3,3)` block of a block anti-upper-triangular `3 × 3` matrix. -/
theorem IsBlockAntiUpperTri3.apply₃₃ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockAntiUpperTri3 M) (i : α₃) (j : β₃) :
    M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0 := h.2.2 i j

/-- The zero `3 × 3` block matrix is block anti-upper-triangular. -/
@[simp] theorem isBlockAntiUpperTri3_zero :
    IsBlockAntiUpperTri3 (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A `3 × 3` block matrix `M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R` is *block
anti-lower-triangular* if its `(1,1)`, `(1,2)`, and `(2,1)` blocks vanish. -/
def IsBlockAntiLowerTri3 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) : Prop :=
  (∀ i j, M (Sum.inl i) (Sum.inl j) = 0) ∧
    (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inl j) = 0)

/-- Definitional expansion of `BoundaryElement.IsBlockAntiLowerTri3`. -/
theorem isBlockAntiLowerTri3_def (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) :
    IsBlockAntiLowerTri3 M ↔
      (∀ i j, M (Sum.inl i) (Sum.inl j) = 0) ∧
        (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inl j) = 0) := by rfl

/-- Characterization of `BoundaryElement.IsBlockAntiLowerTri3`. -/
@[grind =] theorem isBlockAntiLowerTri3_iff {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R} :
    IsBlockAntiLowerTri3 M ↔
      (∀ i j, M (Sum.inl i) (Sum.inl j) = 0) ∧
        (∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0) ∧
        (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inl j) = 0) := by rfl

/-- Entrywise vanishing of the `(1,1)` block of a block anti-lower-triangular `3 × 3` matrix. -/
theorem IsBlockAntiLowerTri3.apply₁₁ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockAntiLowerTri3 M) (i : α₁) (j : β₁) :
    M (Sum.inl i) (Sum.inl j) = 0 := h.1 i j

/-- Entrywise vanishing of the `(1,2)` block of a block anti-lower-triangular `3 × 3` matrix. -/
theorem IsBlockAntiLowerTri3.apply₁₂ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockAntiLowerTri3 M) (i : α₁) (j : β₂) :
    M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0 := h.2.1 i j

/-- Entrywise vanishing of the `(2,1)` block of a block anti-lower-triangular `3 × 3` matrix. -/
theorem IsBlockAntiLowerTri3.apply₂₁ {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (h : IsBlockAntiLowerTri3 M) (i : α₂) (j : β₁) :
    M (Sum.inr (Sum.inl i)) (Sum.inl j) = 0 := h.2.2 i j

/-- The zero `3 × 3` block matrix is block anti-lower-triangular. -/
@[simp] theorem isBlockAntiLowerTri3_zero :
    IsBlockAntiLowerTri3 (0 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end BlockDefs

section BlockAlgebra

/-- The identity `3 × 3` block matrix is block lower-triangular. -/
@[simp] theorem isBlockLowerTri3_one {α₁ α₂ α₃ R : Type*} [Zero R] [One R]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    IsBlockLowerTri3 (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

/-- Closure of `IsBlockLowerTri3` under matrix addition. -/
theorem IsBlockLowerTri3.add {α₁ α₂ α₃ β₁ β₂ β₃ R : Type*} [AddZeroClass R]
    {M N : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    (hM : IsBlockLowerTri3 M) (hN : IsBlockLowerTri3 N) :
    IsBlockLowerTri3 (M + N) :=
  ⟨fun i j ↦ by simp [hM.apply₁₂ i j, hN.apply₁₂ i j],
    fun i j ↦ by simp [hM.apply₁₃ i j, hN.apply₁₃ i j],
    fun i j ↦ by simp [hM.apply₂₃ i j, hN.apply₂₃ i j]⟩

/-- Closure of `IsBlockLowerTri3` under matrix multiplication (including rectangular block
dimensions). -/
theorem IsBlockLowerTri3.mul {α₁ α₂ α₃ β₁ β₂ β₃ γ₁ γ₂ γ₃ R : Type*} [Semiring R]
    [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) R}
    {N : Matrix (β₁ ⊕ β₂ ⊕ β₃) (γ₁ ⊕ γ₂ ⊕ γ₃) R}
    (hM : IsBlockLowerTri3 M) (hN : IsBlockLowerTri3 N) :
    IsBlockLowerTri3 (M * N) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, hM.apply₁₂, hM.apply₁₃, hN.apply₁₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, hM.apply₁₂, hM.apply₁₃, hN.apply₁₃,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, hM.apply₂₃, hN.apply₁₃, hN.apply₂₃,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

end BlockAlgebra

section BlockInversion

private def blockOrder3 {α₁ α₂ α₃ : Type*} : α₁ ⊕ α₂ ⊕ α₃ → Fin 3 :=
  Sum.elim (fun _ ↦ 2) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))

private lemma isBlockLowerTri3_iff_blockTriangular {α₁ α₂ α₃ R : Type*} [Zero R]
    (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R) :
    IsBlockLowerTri3 M ↔ M.BlockTriangular blockOrder3 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases i with i₁ | (i₂ | i₃) <;> rcases j with j₁ | (j₂ | j₃) <;>
      simp only [blockOrder3, Sum.elim_inl, Sum.elim_inr] at hij
    · exact False.elim (lt_irrefl _ hij)
    · exact h.apply₁₂ i₁ j₂
    · exact h.apply₁₃ i₁ j₃
    · exact False.elim (by omega)
    · exact False.elim (lt_irrefl _ hij)
    · exact h.apply₂₃ i₂ j₃
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (lt_irrefl _ hij)
  · exact fun i j ↦ h (by simp [blockOrder3])
  · exact fun i j ↦ h (by simp [blockOrder3])
  · exact fun i j ↦ h (by simp [blockOrder3])

/-- **Block lower-triangular inversion theorem**: for an invertible `3 × 3` square-block matrix
`M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R` over a commutative ring `R`, `M` is block
lower-triangular if and only if `M⁻¹` is block lower-triangular. -/
theorem isBlockLowerTri3_inv_iff {α₁ α₂ α₃ R : Type*} [CommRing R]
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R} (hM : IsUnit M) :
    IsBlockLowerTri3 M ↔ IsBlockLowerTri3 M⁻¹ := by
  have hfwd : ∀ {A : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R}, IsUnit A →
      IsBlockLowerTri3 A → IsBlockLowerTri3 A⁻¹ := fun {A} hA htri ↦ by
    obtain ⟨hinv⟩ := hA.nonempty_invertible
    exact (isBlockLowerTri3_iff_blockTriangular A⁻¹).mpr
      (Matrix.blockTriangular_inv_of_blockTriangular
        ((isBlockLowerTri3_iff_blockTriangular A).mp htri))
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinv : IsUnit M⁻¹ :=
    ⟨⟨M⁻¹, M, M.nonsing_inv_mul hdet, M.mul_nonsing_inv hdet⟩, rfl⟩
  have hinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_eq_right_inv (M.nonsing_inv_mul hdet)
  exact ⟨hfwd hM, fun h ↦ hinv_inv ▸ hfwd hMinv h⟩

/-- Canonical `3`-block reversal equivalence exchanging the first and third summands of
`α₃ ⊕ α₂ ⊕ α₁` and `α₁ ⊕ α₂ ⊕ α₃` while fixing the middle summand `α₂`. -/
def blockRevEquiv3 (α₁ α₂ α₃ : Type*) : (α₃ ⊕ α₂ ⊕ α₁) ≃ (α₁ ⊕ α₂ ⊕ α₃) where
  toFun
    | Sum.inl x₃ => Sum.inr (Sum.inr x₃)
    | Sum.inr (Sum.inl x₂) => Sum.inr (Sum.inl x₂)
    | Sum.inr (Sum.inr x₁) => Sum.inl x₁
  invFun
    | Sum.inl x₁ => Sum.inr (Sum.inr x₁)
    | Sum.inr (Sum.inl x₂) => Sum.inr (Sum.inl x₂)
    | Sum.inr (Sum.inr x₃) => Sum.inl x₃
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

@[simp, grind =] theorem blockRevEquiv3_inl (α₁ α₂ α₃ : Type*) (x₃ : α₃) :
    blockRevEquiv3 α₁ α₂ α₃ (Sum.inl x₃) = Sum.inr (Sum.inr x₃) := by rfl

@[simp, grind =] theorem blockRevEquiv3_inr_inl (α₁ α₂ α₃ : Type*) (x₂ : α₂) :
    blockRevEquiv3 α₁ α₂ α₃ (Sum.inr (Sum.inl x₂)) = Sum.inr (Sum.inl x₂) := by rfl

@[simp, grind =] theorem blockRevEquiv3_inr_inr (α₁ α₂ α₃ : Type*) (x₁ : α₁) :
    blockRevEquiv3 α₁ α₂ α₃ (Sum.inr (Sum.inr x₁)) = Sum.inl x₁ := by rfl

@[simp, grind =] theorem blockRevEquiv3_symm_inl (α₁ α₂ α₃ : Type*) (x₁ : α₁) :
    (blockRevEquiv3 α₁ α₂ α₃).symm (Sum.inl x₁) = Sum.inr (Sum.inr x₁) := by rfl

@[simp, grind =] theorem blockRevEquiv3_symm_inr_inl (α₁ α₂ α₃ : Type*) (x₂ : α₂) :
    (blockRevEquiv3 α₁ α₂ α₃).symm (Sum.inr (Sum.inl x₂)) = Sum.inr (Sum.inl x₂) := by rfl

@[simp, grind =] theorem blockRevEquiv3_symm_inr_inr (α₁ α₂ α₃ : Type*) (x₃ : α₃) :
    (blockRevEquiv3 α₁ α₂ α₃).symm (Sum.inr (Sum.inr x₃)) = Sum.inl x₃ := by rfl

/-- Canonical `3 × 3` anti-diagonal block-reversal matrix
`J : Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R` with identity blocks in positions `(1,3)`, `(2,2)`,
and `(3,1)` and zero blocks elsewhere. -/
def antiDiagSwap (α₁ α₂ α₃ R : Type*) [Zero R] [One R]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R :=
  (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R).submatrix (blockRevEquiv3 α₁ α₂ α₃) id

theorem antiDiagSwap_def (α₁ α₂ α₃ R : Type*) [Zero R] [One R]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    antiDiagSwap α₁ α₂ α₃ R =
      (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R).submatrix (blockRevEquiv3 α₁ α₂ α₃) id := by
  rfl

@[simp, grind =] theorem antiDiagSwap_apply (α₁ α₂ α₃ R : Type*) [Zero R] [One R]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    (i : α₃ ⊕ α₂ ⊕ α₁) (j : α₁ ⊕ α₂ ⊕ α₃) :
    antiDiagSwap α₁ α₂ α₃ R i j =
      (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R) (blockRevEquiv3 α₁ α₂ α₃ i) j := by
  rfl

/-- The canonical block-reversal matrix `antiDiagSwap` is block anti-upper-triangular. -/
@[simp] theorem isBlockAntiUpperTri3_antiDiagSwap (α₁ α₂ α₃ R : Type*) [Zero R] [One R]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    IsBlockAntiUpperTri3 (antiDiagSwap α₁ α₂ α₃ R) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

/-- The transpose `(antiDiagSwap α₁ α₂ α₃ R)ᵀ` of the canonical block-reversal matrix is block
anti-lower-triangular. -/
@[simp] theorem isBlockAntiLowerTri3_transpose_antiDiagSwap (α₁ α₂ α₃ R : Type*)
    [Zero R] [One R] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    IsBlockAntiLowerTri3 (antiDiagSwap α₁ α₂ α₃ R)ᵀ := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

/-- Right-orthogonality of `antiDiagSwap`: `J * Jᵀ = 1`. -/
@[simp] theorem antiDiagSwap_mul_transpose (α₁ α₂ α₃ R : Type*) [Semiring R]
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    antiDiagSwap α₁ α₂ α₃ R * (antiDiagSwap α₁ α₂ α₃ R)ᵀ = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, eq_comm,
    (blockRevEquiv3 α₁ α₂ α₃).injective.eq_iff]

/-- Left-orthogonality of `antiDiagSwap`: `Jᵀ * J = 1`. -/
@[simp] theorem transpose_antiDiagSwap_mul (α₁ α₂ α₃ R : Type*) [Semiring R]
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    (antiDiagSwap α₁ α₂ α₃ R)ᵀ * antiDiagSwap α₁ α₂ α₃ R = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, antiDiagSwap_apply]
  have hsum := (blockRevEquiv3 α₁ α₂ α₃).sum_comp fun m ↦
    (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R) m i *
      (1 : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R) m j
  rw [hsum]
  simp [Matrix.one_apply, eq_comm]

/-- When the outer block types agree, `antiDiagSwap α₁ α₂ α₁ R` is an invertible square matrix. -/
theorem isUnit_antiDiagSwap (α₁ α₂ R : Type*) [Semiring R]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂] :
    IsUnit (antiDiagSwap α₁ α₂ α₁ R) :=
  ⟨⟨antiDiagSwap α₁ α₂ α₁ R, (antiDiagSwap α₁ α₂ α₁ R)ᵀ,
    antiDiagSwap_mul_transpose α₁ α₂ α₁ R, transpose_antiDiagSwap_mul α₁ α₂ α₁ R⟩, rfl⟩

/-- Constructive existence of a two-sided invertible block anti-upper-triangular matrix and its
block anti-lower-triangular inverse for arbitrary finite block index types `α₁, α₂, α₃`. -/
theorem exists_mul_eq_one_and_isBlockAntiUpperTri3 (α₁ α₂ α₃ R : Type*) [Semiring R]
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃] :
    ∃ (J : Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R)
      (K : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₃ ⊕ α₂ ⊕ α₁) R),
      J * K = 1 ∧ K * J = 1 ∧ IsBlockAntiUpperTri3 J ∧ IsBlockAntiLowerTri3 K :=
  ⟨antiDiagSwap α₁ α₂ α₃ R, (antiDiagSwap α₁ α₂ α₃ R)ᵀ,
    antiDiagSwap_mul_transpose α₁ α₂ α₃ R, transpose_antiDiagSwap_mul α₁ α₂ α₃ R,
    isBlockAntiUpperTri3_antiDiagSwap α₁ α₂ α₃ R,
    isBlockAntiLowerTri3_transpose_antiDiagSwap α₁ α₂ α₃ R⟩

/-- Constructive existence of an invertible square block anti-upper-triangular matrix whose
transpose inverse is block anti-lower-triangular. -/
theorem exists_isUnit_and_isBlockAntiUpperTri3 (α₁ α₂ R : Type*) [Semiring R]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂] :
    ∃ J : Matrix (α₁ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₁) R,
      IsUnit J ∧ IsBlockAntiUpperTri3 J ∧ IsBlockAntiLowerTri3 Jᵀ :=
  ⟨antiDiagSwap α₁ α₂ α₁ R, isUnit_antiDiagSwap α₁ α₂ R,
    isBlockAntiUpperTri3_antiDiagSwap α₁ α₂ α₁ R,
    isBlockAntiLowerTri3_transpose_antiDiagSwap α₁ α₂ α₁ R⟩

/-- **Block anti-triangular inversion duality (equivalence form)**: over a commutative ring `R`,
if `M : Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R` and
`N : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₃ ⊕ α₂ ⊕ α₁) R` satisfy `M * N = 1`, then `M` is block
anti-upper-triangular if and only if `N` is block anti-lower-triangular. -/
theorem isBlockAntiUpperTri3_iff_isBlockAntiLowerTri3_of_mul_eq_one {α₁ α₂ α₃ R : Type*}
    [CommRing R] [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {M : Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R}
    {N : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₃ ⊕ α₂ ⊕ α₁) R} (hMN : M * N = 1) :
    IsBlockAntiUpperTri3 M ↔ IsBlockAntiLowerTri3 N := by
  let e := blockRevEquiv3 α₁ α₂ α₃
  let M' : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R := M.submatrix e.symm id
  let N' : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₁ ⊕ α₂ ⊕ α₃) R := N.submatrix id e.symm
  have hM'N' : M' * N' = 1 := by
    ext i j
    change (∑ k, M (e.symm i) k * N k (e.symm j)) = (1 : Matrix _ _ R) i j
    have h := congrFun (congrFun hMN (e.symm i)) (e.symm j)
    simpa only [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
  have hN'M' : N' * M' = 1 := mul_eq_one_comm.mp hM'N'
  have hM'_unit : IsUnit M' := ⟨⟨M', N', hM'N', hN'M'⟩, rfl⟩
  have hM'_inv : M'⁻¹ = N' := Matrix.inv_eq_right_inv hM'N'
  have hM_equiv : IsBlockAntiUpperTri3 M ↔ IsBlockLowerTri3 M' :=
    ⟨fun h ↦ ⟨h.apply₃₂, h.apply₃₃, h.apply₂₃⟩, fun h ↦ ⟨h.apply₂₃, h.apply₁₂, h.apply₁₃⟩⟩
  have hN_equiv : IsBlockAntiLowerTri3 N ↔ IsBlockLowerTri3 N' :=
    ⟨fun h ↦ ⟨h.apply₁₂, h.apply₁₁, h.apply₂₁⟩, fun h ↦ ⟨h.apply₁₃, h.apply₁₂, h.apply₂₃⟩⟩
  rw [hM_equiv, hN_equiv, ← hM'_inv]
  exact isBlockLowerTri3_inv_iff hM'_unit

/-- **Block anti-triangular inversion duality**: over a commutative ring `R`, if
`M : Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R` and `N : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₃ ⊕ α₂ ⊕ α₁) R`
satisfy `M * N = 1` and `M` is block anti-upper-triangular, then `N` is block
anti-lower-triangular. -/
theorem isBlockAntiLowerTri3_inv_of_isBlockAntiUpperTri3 {α₁ α₂ α₃ R : Type*}
    [CommRing R] [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {M : Matrix (α₃ ⊕ α₂ ⊕ α₁) (α₁ ⊕ α₂ ⊕ α₃) R}
    {N : Matrix (α₁ ⊕ α₂ ⊕ α₃) (α₃ ⊕ α₂ ⊕ α₁) R}
    (hMN : M * N = 1) (hM : IsBlockAntiUpperTri3 M) :
    IsBlockAntiLowerTri3 N :=
  (isBlockAntiUpperTri3_iff_isBlockAntiLowerTri3_of_mul_eq_one hMN).mp hM

end BlockInversion

section SwappedBlockObstruction

/-- **Swapped-block dimension obstruction**: over a field `K`, if
`M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K` has injective left multiplication `M.vecMul` and its
`(1,2)` and `(1,3)` blocks vanish, then `Fintype.card α₁ ≤ Fintype.card β₁`. -/
theorem card_le_of_isUnit_blockRowZero {α₁ α₂ α₃ β₁ β₂ β₃ K : Type*} [Field K]
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁]
    {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K}
    (hM : Function.Injective M.vecMul)
    (h12 : ∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0)
    (h13 : ∀ i j, M (Sum.inl i) (Sum.inr (Sum.inr j)) = 0) :
    Fintype.card α₁ ≤ Fintype.card β₁ := by
  let M₁₁ : Matrix α₁ β₁ K := M.submatrix Sum.inl Sum.inl
  have hinj : Function.Injective M₁₁.vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let vExt : (α₁ ⊕ α₂ ⊕ α₃) → K := Sum.elim v 0
    have hvExt : M.vecMul vExt = M.vecMul 0 := by
      ext j
      rw [Matrix.zero_vecMul, Pi.zero_apply]
      rcases j with j₁ | (j₂ | j₃)
      · have h := congrFun hv j₁
        simpa only [vExt, M₁₁, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.submatrix_apply] using h
      · simp only [vExt, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, zero_mul, h12, mul_zero, Finset.sum_const_zero, add_zero]
      · simp only [vExt, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, zero_mul, h13, mul_zero, Finset.sum_const_zero, add_zero]
    have hv0 : vExt = 0 := hM hvExt
    ext i; exact congrFun hv0 (Sum.inl i)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card] using hle

/-- Over a field `K`, if `Fintype.card β₁ < Fintype.card α₁`, no matrix
`M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K` with injective `M.vecMul` can be block
lower-triangular. -/
theorem not_isBlockLowerTri3_of_card_lt {α₁ α₂ α₃ β₁ β₂ β₃ K : Type*} [Field K]
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁]
    {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K}
    (hcard : Fintype.card β₁ < Fintype.card α₁) (hM : Function.Injective M.vecMul) :
    ¬ IsBlockLowerTri3 M := fun htri ↦
  hcard.not_ge (card_le_of_isUnit_blockRowZero hM htri.apply₁₂ htri.apply₁₃)

/-- Over a field `K`, if `M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K` admits a right inverse
`M * N = 1` and its `(1,2)` and `(1,3)` blocks vanish, then `Fintype.card α₁ ≤ Fintype.card β₁`. -/
theorem card_le_of_mul_eq_one_blockRowZero {α₁ α₂ α₃ β₁ β₂ β₃ K : Type*} [Field K]
    [Fintype α₁] [Finite α₂] [Finite α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K}
    {N : Matrix (β₁ ⊕ β₂ ⊕ β₃) (α₁ ⊕ α₂ ⊕ α₃) K} (hMN : M * N = 1)
    (h12 : ∀ i j, M (Sum.inl i) (Sum.inr (Sum.inl j)) = 0)
    (h13 : ∀ i j, M (Sum.inl i) (Sum.inr (Sum.inr j)) = 0) :
    Fintype.card α₁ ≤ Fintype.card β₁ := by
  have := Fintype.ofFinite α₂
  have := Fintype.ofFinite α₃
  refine card_le_of_isUnit_blockRowZero ?_ h12 h13
  intro v w hvw
  have hvw' : v ᵥ* M = w ᵥ* M := hvw
  calc v = v ᵥ* (1 : Matrix _ _ K) := (Matrix.vecMul_one v).symm
    _ = v ᵥ* (M * N) := by rw [← hMN]
    _ = (v ᵥ* M) ᵥ* N := (Matrix.vecMul_vecMul v M N).symm
    _ = (w ᵥ* M) ᵥ* N := by rw [hvw']
    _ = w := by rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]

/-- Over a field `K`, if `Fintype.card β₁ < Fintype.card α₁` and `M * N = 1`, then `M` cannot be
block lower-triangular. -/
theorem not_isBlockLowerTri3_of_mul_eq_one_of_card_lt {α₁ α₂ α₃ β₁ β₂ β₃ K : Type*} [Field K]
    [Fintype α₁] [Finite α₂] [Finite α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq α₃]
    {M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) K}
    {N : Matrix (β₁ ⊕ β₂ ⊕ β₃) (α₁ ⊕ α₂ ⊕ α₃) K}
    (hcard : Fintype.card β₁ < Fintype.card α₁) (hMN : M * N = 1) :
    ¬ IsBlockLowerTri3 M := fun htri ↦
  hcard.not_ge (card_le_of_mul_eq_one_blockRowZero hMN htri.apply₁₂ htri.apply₁₃)

end SwappedBlockObstruction

end BlockMatrices3

/-! ### Low-frequency conditioning convergence -/

section ConditioningConvergence

open scoped Matrix.Norms.L2Operator

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Continuity of the Euclidean condition number at invertible matrices**: over `[RCLike 𝕜]`,
`Matrix.l2CondNumber` is continuous at every invertible matrix `S₀ : Matrix n n 𝕜`. -/
theorem continuousAt_l2CondNumber_of_isUnit {S₀ : Matrix n n 𝕜} (hS₀ : IsUnit S₀) :
    ContinuousAt Matrix.l2CondNumber S₀ := by
  have hdet0 : S₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀)
  have hinv : ContinuousAt (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) S₀ :=
    continuousAt_matrix_inv S₀ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet0)
  have hnorm_id : ContinuousAt (fun A : Matrix n n 𝕜 ↦ ‖A‖) S₀ := continuous_norm.continuousAt
  have hnorm_inv : ContinuousAt (fun A : Matrix n n 𝕜 ↦ ‖A⁻¹‖) S₀ :=
    continuous_norm.continuousAt.comp hinv
  have hfun : (Matrix.l2CondNumber : Matrix n n 𝕜 → ℝ) = fun A ↦ ‖A‖ * ‖A⁻¹‖ :=
    funext Matrix.l2CondNumber_def
  rw [hfun]
  exact hnorm_id.mul hnorm_inv

/-- **Filter-general conditioning convergence**: if `S : α → Matrix n n 𝕜` converges along a filter
`l` to an invertible matrix `S₀`, then `S a` is eventually invertible along `l` and
`(S a).l2CondNumber` converges to `S₀.l2CondNumber`. -/
theorem eventually_isUnit_and_tendsto_l2CondNumber {α : Type*} {l : Filter α}
    {S : α → Matrix n n 𝕜} {S₀ : Matrix n n 𝕜}
    (hS : Filter.Tendsto S l (nhds S₀)) (hS₀ : IsUnit S₀) :
    (∀ᶠ a in l, IsUnit (S a)) ∧
      Filter.Tendsto (fun a ↦ (S a).l2CondNumber) l (nhds S₀.l2CondNumber) := by
  have hdet0 : S₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀)
  have hdet_tendsto : Filter.Tendsto (fun a ↦ (S a).det) l (nhds S₀.det) :=
    (continuous_id.matrix_det.continuousAt.tendsto).comp hS
  have hev_ne : ∀ᶠ a in l, (S a).det ≠ 0 :=
    hdet_tendsto.eventually (isOpen_ne.mem_nhds hdet0)
  have hev_unit : ∀ᶠ a in l, IsUnit (S a) :=
    hev_ne.mono fun a ha ↦ (Matrix.isUnit_iff_isUnit_det (S a)).mpr (isUnit_iff_ne_zero.mpr ha)
  exact ⟨hev_unit, (continuousAt_l2CondNumber_of_isUnit hS₀).tendsto.comp hS⟩

/-- **Low-frequency conditioning convergence**: if `S : ℝ → Matrix n n 𝕜` converges to an
invertible matrix `S₀` as `ω → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`), then `S ω` is eventually
invertible and `Matrix.l2CondNumber (S ω)` converges to `Matrix.l2CondNumber S₀`. -/
theorem tendsto_l2CondNumber_of_tendsto_isUnit {S : ℝ → Matrix n n 𝕜} {S₀ : Matrix n n 𝕜}
    (hS : Filter.Tendsto S (nhdsWithin 0 (Set.Ioi 0)) (nhds S₀)) (hS₀ : IsUnit S₀) :
    (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (S ω)) ∧
      Filter.Tendsto (fun ω ↦ (S ω).l2CondNumber)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds S₀.l2CondNumber) :=
  eventually_isUnit_and_tendsto_l2CondNumber hS hS₀

end ConditioningConvergence

end BoundaryElement
