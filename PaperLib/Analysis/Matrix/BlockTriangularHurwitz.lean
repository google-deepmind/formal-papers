module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank

/-!
# Characteristic Polynomial and Hurwitz Stability of Block-Triangular Matrices

This module proves that the characteristic polynomial of a finite lower or upper
block-triangular matrix factors into the product of the characteristic polynomials of its
diagonal blocks, and deduces that a real lower or upper block-triangular matrix is Hurwitz stable
(`Matrix.IsHurwitzStable`) if and only if every diagonal block is Hurwitz stable.

## Main declarations

- `Matrix.charpoly_ofSigmaBlocks_of_lower`, `Matrix.charpoly_ofSigmaBlocks_of_upper`:
  characteristic polynomial factorization for heterogeneous `Matrix.ofSigmaBlocks` block-triangular
  matrices over arbitrary commutative rings.
- `Matrix.isHurwitzStable_ofSigmaBlocks_iff_of_lower`,
  `Matrix.isHurwitzStable_ofSigmaBlocks_iff_of_upper`: Hurwitz stability equivalence for real
  lower and upper block-triangular `Matrix.ofSigmaBlocks` matrices.
- `Matrix.IsLowerBlockTriangularBy.charpoly_eq_prod`,
  `Matrix.IsUpperBlockTriangularBy.charpoly_eq_prod`,
  `Matrix.IsLowerBlockTriangularBy.isHurwitzStable_iff`,
  `Matrix.IsUpperBlockTriangularBy.isHurwitzStable_iff`: fibered block-triangular counterparts
  with respect to a grouping map `b : R → α` into a finite linearly ordered poset.

## References

* Yangzhou Chen, Lanhao Zhao, *Decentralized design of consensus protocols with minimal
  communication links based on directed spanning tree*, arXiv:2603.16182 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Polynomial

section Charpoly

variable {α R₀ : Type*} [Fintype α] [LinearOrder α] [CommRing R₀]
variable {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]

private noncomputable def charmatrixSigmaBlocks (B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀)
    (a b : α) : Matrix (ρ a) (ρ b) R₀[X] :=
  if h : a = b then h ▸ (B a a).charmatrix else -(B a b).map Polynomial.C

private theorem charmatrix_ofSigmaBlocks_eq (B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀) :
    (ofSigmaBlocks B).charmatrix = ofSigmaBlocks (charmatrixSigmaBlocks B) := by
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    simp [charmatrix, charmatrixSigmaBlocks, scalar_apply, diagonal_apply]
  · have hne : (⟨a, i⟩ : Σ x, ρ x) ≠ ⟨b, j⟩ := fun h ↦ hab (congrArg Sigma.fst h)
    simp [charmatrix, charmatrixSigmaBlocks, hab, hne, scalar_apply]

/-- The characteristic polynomial of a lower block-triangular `ofSigmaBlocks` matrix over a
commutative ring equals the product of the characteristic polynomials of its diagonal blocks. -/
theorem charpoly_ofSigmaBlocks_of_lower {B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀}
    (hB : ∀ a b : α, a < b → B a b = 0) :
    (ofSigmaBlocks B).charpoly = ∏ a : α, (B a a).charpoly := by
  rw [charpoly, charmatrix_ofSigmaBlocks_eq, det_ofSigmaBlocks_of_lower]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [charmatrixSigmaBlocks, charpoly]
  · intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    simp [charmatrixSigmaBlocks, hne, hB a b hab]

/-- The characteristic polynomial of an upper block-triangular `ofSigmaBlocks` matrix over a
commutative ring equals the product of the characteristic polynomials of its diagonal blocks. -/
theorem charpoly_ofSigmaBlocks_of_upper {B : ∀ a b : α, Matrix (ρ a) (ρ b) R₀}
    (hB : ∀ a b : α, b < a → B a b = 0) :
    (ofSigmaBlocks B).charpoly = ∏ a : α, (B a a).charpoly := by
  rw [charpoly, charmatrix_ofSigmaBlocks_eq, det_ofSigmaBlocks_of_upper]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [charmatrixSigmaBlocks, charpoly]
  · intro a b hab
    have hne : a ≠ b := ne_of_gt hab
    simp [charmatrixSigmaBlocks, hne, hB a b hab]

end Charpoly

section FiberedCharpoly

variable {α R R₀ : Type*} [LinearOrder α] [CommRing R₀] [Fintype R] [DecidableEq R]

private theorem charmatrix_isLowerBlockTriangularBy {b : R → α} {M : Matrix R R R₀}
    (hM : M.IsLowerBlockTriangularBy b b) :
    M.charmatrix.IsLowerBlockTriangularBy b b := by
  rw [isLowerBlockTriangularBy_iff] at hM ⊢
  intro i j hij
  have hne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hij)
  simp [charmatrix, scalar_apply, hne, hM i j hij]

private theorem charmatrix_isUpperBlockTriangularBy {b : R → α} {M : Matrix R R R₀}
    (hM : M.IsUpperBlockTriangularBy b b) :
    M.charmatrix.IsUpperBlockTriangularBy b b := by
  rw [isUpperBlockTriangularBy_iff] at hM ⊢
  intro i j hij
  have hne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hij)
  simp [charmatrix, scalar_apply, hne, hM i j hij]

private theorem diagFiberBlock_charmatrix (b : R → α) (M : Matrix R R R₀) (a : α) :
    M.charmatrix.diagFiberBlock b b a = (M.diagFiberBlock b b a).charmatrix := by
  apply Matrix.ext
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  simp [charmatrix, diagFiberBlock_apply, scalar_apply, diagonal_apply]

/-- The characteristic polynomial of a fibered lower block-triangular matrix equals the product of
the characteristic polynomials of its diagonal fiber blocks. -/
theorem IsLowerBlockTriangularBy.charpoly_eq_prod [Fintype α] {b : R → α} {M : Matrix R R R₀}
    (hM : M.IsLowerBlockTriangularBy b b) :
    M.charpoly = ∏ a : α, (M.diagFiberBlock b b a).charpoly := by
  rw [charpoly, (charmatrix_isLowerBlockTriangularBy hM).det_eq_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [diagFiberBlock_charmatrix, charpoly]

/-- The characteristic polynomial of a fibered upper block-triangular matrix equals the product of
the characteristic polynomials of its diagonal fiber blocks. -/
theorem IsUpperBlockTriangularBy.charpoly_eq_prod [Fintype α] {b : R → α} {M : Matrix R R R₀}
    (hM : M.IsUpperBlockTriangularBy b b) :
    M.charpoly = ∏ a : α, (M.diagFiberBlock b b a).charpoly := by
  rw [charpoly, (charmatrix_isUpperBlockTriangularBy hM).det_eq_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [diagFiberBlock_charmatrix, charpoly]

end FiberedCharpoly

section Hurwitz

variable {α : Type*} [LinearOrder α]

/-- A real lower block-triangular `ofSigmaBlocks` matrix is Hurwitz stable if and only if every
diagonal block is Hurwitz stable. -/
theorem isHurwitzStable_ofSigmaBlocks_iff_of_lower [Fintype α]
    {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (ρ b) ℝ} (hB : ∀ a b : α, a < b → B a b = 0) :
    (ofSigmaBlocks B).IsHurwitzStable ↔ ∀ a : α, (B a a).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_def, charpoly_ofSigmaBlocks_of_lower hB, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact ⟨fun h a z hz ↦ h z ⟨a, hz⟩, fun h z ⟨a, hz⟩ ↦ h a z hz⟩

/-- A real upper block-triangular `ofSigmaBlocks` matrix is Hurwitz stable if and only if every
diagonal block is Hurwitz stable. -/
theorem isHurwitzStable_ofSigmaBlocks_iff_of_upper [Fintype α]
    {ρ : α → Type*} [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)]
    {B : ∀ a b : α, Matrix (ρ a) (ρ b) ℝ} (hB : ∀ a b : α, b < a → B a b = 0) :
    (ofSigmaBlocks B).IsHurwitzStable ↔ ∀ a : α, (B a a).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_def, charpoly_ofSigmaBlocks_of_upper hB, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact ⟨fun h a z hz ↦ h z ⟨a, hz⟩, fun h z ⟨a, hz⟩ ↦ h a z hz⟩

/-- A real fibered lower block-triangular matrix is Hurwitz stable if and only if every diagonal
fiber block is Hurwitz stable. -/
theorem IsLowerBlockTriangularBy.isHurwitzStable_iff [Finite α]
    {R : Type*} [Fintype R] [DecidableEq R] {b : R → α} {M : Matrix R R ℝ}
    (hM : M.IsLowerBlockTriangularBy b b) :
    M.IsHurwitzStable ↔ ∀ a : α, (M.diagFiberBlock b b a).IsHurwitzStable := by
  let _ := Fintype.ofFinite α
  simp only [Matrix.isHurwitzStable_def, hM.charpoly_eq_prod, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact ⟨fun h a z hz ↦ h z ⟨a, hz⟩, fun h z ⟨a, hz⟩ ↦ h a z hz⟩

/-- A real fibered upper block-triangular matrix is Hurwitz stable if and only if every diagonal
fiber block is Hurwitz stable. -/
theorem IsUpperBlockTriangularBy.isHurwitzStable_iff [Finite α]
    {R : Type*} [Fintype R] [DecidableEq R] {b : R → α} {M : Matrix R R ℝ}
    (hM : M.IsUpperBlockTriangularBy b b) :
    M.IsHurwitzStable ↔ ∀ a : α, (M.diagFiberBlock b b a).IsHurwitzStable := by
  let _ := Fintype.ofFinite α
  simp only [Matrix.isHurwitzStable_def, hM.charpoly_eq_prod, map_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  exact ⟨fun h a z hz ↦ h z ⟨a, hz⟩, fun h z ⟨a, hz⟩ ↦ h a z hz⟩

end Hurwitz

end Matrix
