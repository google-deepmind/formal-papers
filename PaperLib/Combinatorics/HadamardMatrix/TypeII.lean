module

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import PaperLib.Combinatorics.HadamardMatrix.Equivalence
public import PaperLib.Combinatorics.SpectralGraph.UniformMixing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Type-II Matrix Equivalence, Generalized Tensor Products, and Association-Scheme Constructions

This module develops Type-II and complex Hadamard matrix constructions under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Type-II transpose and monomial equivalence**: `Matrix.IsTypeII.schurInv_transpose_mul`,
   `Matrix.IsTypeII.transpose`, and `Matrix.IsTypeIIEquiv` (equivalence relation, comparison with
   `Matrix.IsHadamardEquiv`, and invariance of `IsTypeII` and transpose).
2. **Generalized tensor products**: `Matrix.genTensorProd` and `Matrix.genTensorProdLeft` on
   `I × Λ`, Kronecker specialization, transpose duality, and closure of `Matrix.IsTypeII` and
   `Matrix.IsHadamard`.
3. **Pairwise-ratio polynomials and reconstruction**: `Matrix.pairRatioSum`,
   `Matrix.triRatioPoly`, `Matrix.quadRatioPoly` (`Matrix.quadRatioPoly_eq_det`), vanishing laws,
   rational reconstruction (`Matrix.pairRatioSum_iff_ratioFormula` and
   `Matrix.pairRatioSum_iff_ratioFormula_of_lt`), and `Matrix.norm_eq_of_pairRatioSum`.
4. **Bose–Mesner criteria and witnesses**: `typeII_sum_adj_iff`,
   `isHadamard_of_typeII_sum_adj_of_norm_eq_one`, and `exists_smul_isHadamard_of_typeII_sum_adj`
   in `IsSymmAssociationScheme.IsPrimitiveIdempotentBasis`, plus concrete witnesses.

## References

* Takuya Ikuta, Akihiro Munemasa, *Complex Hadamard matrices attached to even orthogonal schemes
  of class 4*, arXiv:1612.00926 (2016) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators Kronecker

namespace Matrix

/-! ### 1. Type-II Transpose Orthogonality and Monomial Equivalence -/

section TypeIITransposeAndEquiv

/-- Over a field `K` with `(Fintype.card n : K) ≠ 0`, `W.schurInvᵀ * W = (Fintype.card n : K) • 1`
for any Type-II matrix `W`. -/
theorem IsTypeII.schurInv_transpose_mul_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {W : Matrix n n K} (hW : W.IsTypeII) (hcard : (Fintype.card n : K) ≠ 0) :
    W.schurInvᵀ * W = (Fintype.card n : K) • (1 : Matrix n n K) := by
  have hR : W * ((Fintype.card n : K)⁻¹ • W.schurInvᵀ) = 1 := by
    rw [Matrix.mul_smul, hW.mul_schurInv_transpose, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  simpa [Matrix.smul_mul, smul_smul, hcard] using congrArg ((Fintype.card n : K) • ·)
    ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl n)).mp hR)

/-- Over a characteristic-zero field `K`, `W.schurInvᵀ * W = (Fintype.card n : K) • 1` for any
Type-II matrix `W`. -/
theorem IsTypeII.schurInv_transpose_mul {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [CharZero K] {W : Matrix n n K} (hW : W.IsTypeII) :
    W.schurInvᵀ * W = (Fintype.card n : K) • (1 : Matrix n n K) := by
  rcases isEmpty_or_nonempty n with _ | _; · exact Subsingleton.elim _ _
  exact hW.schurInv_transpose_mul_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Over a field `K` with `(Fintype.card n : K) ≠ 0`, `Wᵀ` is Type-II whenever `W` is. -/
theorem IsTypeII.transpose_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {W : Matrix n n K} (hW : W.IsTypeII) (hcard : (Fintype.card n : K) ≠ 0) : Wᵀ.IsTypeII := by
  refine isTypeII_iff.mpr ⟨fun i j ↦ hW.apply_ne_zero j i, ?_⟩
  rw [← transpose_schurInv, transpose_transpose,
    show Wᵀ * W.schurInv = (W.schurInvᵀ * W)ᵀ by rw [Matrix.transpose_mul, transpose_transpose],
    hW.schurInv_transpose_mul_of_ne_zero hcard]; simp

/-- Over a characteristic-zero field `K`, the transpose of a Type-II matrix is Type-II. -/
theorem IsTypeII.transpose {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    {W : Matrix n n K} (hW : W.IsTypeII) : Wᵀ.IsTypeII := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact isTypeII_iff.mpr ⟨fun i ↦ isEmptyElim i, Subsingleton.elim _ _⟩
  exact hW.transpose_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Over a field `K` with `(Fintype.card n : K) ≠ 0`, `Wᵀ` is Type-II iff `W` is Type-II. -/
theorem isTypeII_transpose_iff_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {W : Matrix n n K} (hcard : (Fintype.card n : K) ≠ 0) : Wᵀ.IsTypeII ↔ W.IsTypeII :=
  ⟨fun h ↦ by simpa using h.transpose_of_ne_zero hcard, fun h ↦ h.transpose_of_ne_zero hcard⟩

/-- Over a characteristic-zero field `K`, `Wᵀ` is Type-II iff `W` is Type-II. -/
theorem isTypeII_transpose_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    {W : Matrix n n K} : Wᵀ.IsTypeII ↔ W.IsTypeII :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Two matrices `A : Matrix m₁ n₁ R` and `B : Matrix m₂ n₂ R` are **Type-II equivalent** if
there exist bijections `e₁ : m₁ ≃ m₂`, `e₂ : n₁ ≃ n₂` and nowhere-zero vectors `u : m₁ → R`,
`w : n₁ → R` with `A i j = u i * B (e₁ i) (e₂ j) * w j`. -/
def IsTypeIIEquiv {m₁ n₁ m₂ n₂ R : Type*} [Mul R] [Zero R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) : Prop :=
  ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
    (∀ i, u i ≠ 0) ∧ (∀ j, w j ≠ 0) ∧ ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j

/-- Definitional unfolding of `Matrix.IsTypeIIEquiv`. -/
theorem isTypeIIEquiv_def {m₁ n₁ m₂ n₂ R : Type*} [Mul R] [Zero R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) : A.IsTypeIIEquiv B =
      (∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
        (∀ i, u i ≠ 0) ∧ (∀ j, w j ≠ 0) ∧ ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j) := by rfl

/-- Characterization of `Matrix.IsTypeIIEquiv`. -/
@[simp, grind =] theorem isTypeIIEquiv_iff {m₁ n₁ m₂ n₂ R : Type*} [Mul R] [Zero R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} : A.IsTypeIIEquiv B ↔
      ∃ (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (u : m₁ → R) (w : n₁ → R),
        (∀ i, u i ≠ 0) ∧ (∀ j, w j ≠ 0) ∧ ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j := Iff.rfl

/-- Type-II equivalence is reflexive over any nontrivial monoid with zero. -/
@[refl] theorem IsTypeIIEquiv.refl {m n R : Type*} [MonoidWithZero R] [Nontrivial R]
    (A : Matrix m n R) : A.IsTypeIIEquiv A :=
  isTypeIIEquiv_iff.mpr ⟨Equiv.refl m, Equiv.refl n, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero, fun _ _ ↦ by simp⟩

/-- Type-II equivalence is symmetric over any group with zero. -/
@[symm] theorem IsTypeIIEquiv.symm {m₁ n₁ m₂ n₂ R : Type*} [GroupWithZero R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : A.IsTypeIIEquiv B) : B.IsTypeIIEquiv A := by
  rcases isTypeIIEquiv_iff.mp h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine isTypeIIEquiv_iff.mpr ⟨e₁.symm, e₂.symm, fun i ↦ (u (e₁.symm i))⁻¹,
    fun j ↦ (w (e₂.symm j))⁻¹, fun i ↦ inv_ne_zero (hu _), fun j ↦ inv_ne_zero (hw _),
    fun i j ↦ ?_⟩
  have hpt := hA (e₁.symm i) (e₂.symm j); simp only [Equiv.apply_symm_apply] at hpt
  rw [hpt, ← mul_assoc, inv_mul_cancel_left₀ (hu _), mul_assoc, mul_inv_cancel₀ (hw _), mul_one]

/-- Type-II equivalence is transitive over any semigroup with zero and no zero divisors. -/
@[trans]
theorem IsTypeIIEquiv.trans {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*} [SemigroupWithZero R] [NoZeroDivisors R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} {C : Matrix m₃ n₃ R}
    (hAB : A.IsTypeIIEquiv B) (hBC : B.IsTypeIIEquiv C) : A.IsTypeIIEquiv C := by
  rcases isTypeIIEquiv_iff.mp hAB with ⟨e₁, e₂, u₁, w₁, hu₁, hw₁, hA⟩
  rcases isTypeIIEquiv_iff.mp hBC with ⟨f₁, f₂, u₂, w₂, hu₂, hw₂, hB⟩
  refine isTypeIIEquiv_iff.mpr ⟨e₁.trans f₁, e₂.trans f₂, fun i ↦ u₁ i * u₂ (e₁ i),
    fun j ↦ w₂ (e₂ j) * w₁ j, fun i ↦ mul_ne_zero (hu₁ i) (hu₂ _),
    fun j ↦ mul_ne_zero (hw₂ _) (hw₁ j), fun i j ↦ by simp [hA, hB, mul_assoc]⟩

/-- Heterogeneous `Trans` instance for `Matrix.IsTypeIIEquiv`. -/
instance instTransIsTypeIIEquiv {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*} [SemigroupWithZero R]
    [NoZeroDivisors R] :
    Trans (IsTypeIIEquiv (m₁ := m₁) (n₁ := n₁) (m₂ := m₂) (n₂ := n₂) (R := R))
      (IsTypeIIEquiv (m₁ := m₂) (n₁ := n₂) (m₂ := m₃) (n₂ := n₃) (R := R))
      (IsTypeIIEquiv (m₁ := m₁) (n₁ := n₁) (m₂ := m₃) (n₂ := n₃) (R := R)) :=
  ⟨IsTypeIIEquiv.trans⟩

/-- `Matrix.IsTypeIIEquiv` is an equivalence relation on `Matrix m n R` over any group with
zero. -/
theorem equivalence_isTypeIIEquiv (m n R : Type*) [GroupWithZero R] :
    Equivalence (IsTypeIIEquiv (m₁ := m) (n₁ := n) (m₂ := m) (n₂ := n) (R := R)) :=
  ⟨IsTypeIIEquiv.refl, IsTypeIIEquiv.symm, IsTypeIIEquiv.trans⟩

/-- Every Hadamard-equivalent pair over a division semiring with star is Type-II equivalent. -/
theorem IsHadamardEquiv.isTypeIIEquiv {m₁ n₁ m₂ n₂ R : Type*} [DivisionSemiring R] [StarRing R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : A.IsHadamardEquiv B) : A.IsTypeIIEquiv B := by
  rcases isHadamardEquiv_iff.mp h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine isTypeIIEquiv_iff.mpr ⟨e₁, e₂, u, fun j ↦ star (w j), fun i h0 ↦ ?_, fun j h0 ↦ ?_, hA⟩
  · have hm := Unitary.star_mul_self_of_mem (hu i); rw [h0, mul_zero] at hm; exact zero_ne_one hm
  · have hm := Unitary.star_mul_self_of_mem (hw j); simp [h0] at hm

/-- Type-II equivalence preserves `Matrix.IsTypeII` over any division semiring. -/
theorem IsTypeIIEquiv.isTypeII {n₁ n₂ R : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [DivisionSemiring R] {A : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R}
    (h : A.IsTypeIIEquiv B) (hB : B.IsTypeII) : A.IsTypeII := by
  rcases isTypeIIEquiv_iff.mp h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  refine isTypeII_iff.mpr ⟨fun i j ↦ hA i j ▸
    mul_ne_zero (mul_ne_zero (hu i) (hB.apply_ne_zero _ _)) (hw j), ?_⟩
  ext i k; simp only [Matrix.mul_apply, transpose_apply, schurInv_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hmul : ∀ j : n₁, A i j * (A k j)⁻¹ =
      u i * (B (e₁ i) (e₂ j) * (B (e₁ k) (e₂ j))⁻¹) * (u k)⁻¹ := fun j ↦ by
    rw [hA i j, hA k j, _root_.mul_inv_rev, _root_.mul_inv_rev]; simp only [mul_assoc]
    rw [← mul_assoc (w j), mul_inv_cancel₀ (hw j), one_mul]
  simp_rw [hmul, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [show (∑ j : n₁, B (e₁ i) (e₂ j) * (B (e₁ k) (e₂ j))⁻¹) = (B * B.schurInvᵀ) (e₁ i) (e₁ k) by
    rw [Matrix.mul_apply]; exact Fintype.sum_equiv e₂ _ _ fun _ ↦ by simp,
    hB.mul_schurInv_transpose, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte, mul_one, Fintype.card_congr e₁]
    rw [← Nat.cast_comm, mul_assoc, mul_inv_cancel₀ (hu i), mul_one]
  · simp [hik, e₁.injective.ne hik]

/-- Type-II-equivalent square matrices satisfy `Matrix.IsTypeII` simultaneously over any division
semiring. -/
theorem IsTypeIIEquiv.isTypeII_iff {n₁ n₂ R : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [DivisionSemiring R] {A : Matrix n₁ n₁ R} {B : Matrix n₂ n₂ R}
    (h : A.IsTypeIIEquiv B) : A.IsTypeII ↔ B.IsTypeII :=
  ⟨fun hA ↦ h.symm.isTypeII hA, fun hB ↦ h.isTypeII hB⟩

/-- Over a commutative monoid with zero, Type-II equivalence is preserved by matrix transpose. -/
theorem IsTypeIIEquiv.transpose {m₁ n₁ m₂ n₂ R : Type*} [CommMonoidWithZero R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} (h : A.IsTypeIIEquiv B) : Aᵀ.IsTypeIIEquiv Bᵀ := by
  rcases isTypeIIEquiv_iff.mp h with ⟨e₁, e₂, u, w, hu, hw, hA⟩
  exact isTypeIIEquiv_iff.mpr ⟨e₂, e₁, w, u, hw, hu, fun i j ↦ by simp [hA j i]; ac_rfl⟩

/-- Over a commutative monoid with zero, `Aᵀ` and `Bᵀ` are Type-II equivalent iff `A` and `B`
are. -/
theorem isTypeIIEquiv_transpose_iff {m₁ n₁ m₂ n₂ R : Type*} [CommMonoidWithZero R]
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} : Aᵀ.IsTypeIIEquiv Bᵀ ↔ A.IsTypeIIEquiv B :=
  ⟨fun h ↦ by simpa using h.transpose, IsTypeIIEquiv.transpose⟩

end TypeIITransposeAndEquiv

/-! ### 2. Generalized Tensor Products -/

section GeneralizedTensorProducts

/-- Generalized tensor product of `A : Λ → Matrix I I R` and `B : I → Matrix Λ Λ R`, with
`((i, α), (j, β))`-entry `A α i j * B j α β`. -/
def genTensorProd {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R) (B : I → Matrix Λ Λ R) :
    Matrix (I × Λ) (I × Λ) R := Matrix.of fun p q ↦ A p.2 p.1 q.1 * B q.1 p.2 q.2

/-- Definitional unfolding of `Matrix.genTensorProd`. -/
theorem genTensorProd_def {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R) (B : I → Matrix Λ Λ R) :
    genTensorProd A B = Matrix.of fun p q ↦ A p.2 p.1 q.1 * B q.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `Matrix.genTensorProd`. -/
@[simp, grind =] theorem genTensorProd_apply {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R)
    (B : I → Matrix Λ Λ R) (p q : I × Λ) :
    genTensorProd A B p q = A p.2 p.1 q.1 * B q.1 p.2 q.2 := by rfl

/-- On constant families `fun _ ↦ A₀` and `fun _ ↦ B₀`, `genTensorProd` reduces to `A₀ ⊗ₖ B₀`. -/
@[simp] theorem genTensorProd_const {I Λ R : Type*} [Mul R] (A₀ : Matrix I I R)
    (B₀ : Matrix Λ Λ R) : genTensorProd (fun _ ↦ A₀) (fun _ ↦ B₀) = A₀ ⊗ₖ B₀ := by rfl

/-- Left-indexed generalized tensor product of `A : Λ → Matrix I I R` and `B : I → Matrix Λ Λ R`,
with `((i, α), (j, β))`-entry `A β i j * B i α β`. -/
def genTensorProdLeft {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R) (B : I → Matrix Λ Λ R) :
    Matrix (I × Λ) (I × Λ) R := Matrix.of fun p q ↦ A q.2 p.1 q.1 * B p.1 p.2 q.2

/-- Definitional unfolding of `Matrix.genTensorProdLeft`. -/
theorem genTensorProdLeft_def {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R)
    (B : I → Matrix Λ Λ R) :
    genTensorProdLeft A B = Matrix.of fun p q ↦ A q.2 p.1 q.1 * B p.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `Matrix.genTensorProdLeft`. -/
@[simp, grind =] theorem genTensorProdLeft_apply {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R)
    (B : I → Matrix Λ Λ R) (p q : I × Λ) :
    genTensorProdLeft A B p q = A q.2 p.1 q.1 * B p.1 p.2 q.2 := by rfl

/-- On constant families `fun _ ↦ A₀` and `fun _ ↦ B₀`, `genTensorProdLeft` reduces to
`A₀ ⊗ₖ B₀`. -/
@[simp] theorem genTensorProdLeft_const {I Λ R : Type*} [Mul R] (A₀ : Matrix I I R)
    (B₀ : Matrix Λ Λ R) : genTensorProdLeft (fun _ ↦ A₀) (fun _ ↦ B₀) = A₀ ⊗ₖ B₀ := by rfl

/-- The transpose of `genTensorProd A B` is `genTensorProdLeft` of the transposed families. -/
theorem genTensorProdLeft_transpose {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R)
    (B : I → Matrix Λ Λ R) :
    (genTensorProd A B)ᵀ = genTensorProdLeft (fun α ↦ (A α)ᵀ) (fun j ↦ (B j)ᵀ) := by rfl

/-- The transpose of `genTensorProdLeft A B` is `genTensorProd` of the transposed families. -/
theorem genTensorProd_transpose {I Λ R : Type*} [Mul R] (A : Λ → Matrix I I R)
    (B : I → Matrix Λ Λ R) :
    (genTensorProdLeft A B)ᵀ = genTensorProd (fun α ↦ (A α)ᵀ) (fun j ↦ (B j)ᵀ) := by rfl

/-- If every `A α` and every `B j` is Type-II over a field `K`, then `genTensorProd A B` is
Type-II. -/
theorem IsTypeII.genTensorProd {I Λ K : Type*} [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] [Field K] {A : Λ → Matrix I I K} {B : I → Matrix Λ Λ K}
    (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII) :
    (Matrix.genTensorProd A B).IsTypeII := by
  refine isTypeII_iff.mpr ⟨fun p q ↦ mul_ne_zero ((hA p.2).apply_ne_zero p.1 q.1)
    ((hB q.1).apply_ne_zero p.2 q.2), ?_⟩
  ext ⟨i, α⟩ ⟨k, γ⟩; simp only [Matrix.mul_apply, transpose_apply, schurInv_apply,
    genTensorProd_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  simp_rw [fun j : I ↦ show (∑ β : Λ, A α i j * B j α β * (A γ k j * B j γ β)⁻¹) =
      (A α i j * (A γ k j)⁻¹) * ((B j * (B j).schurInvᵀ) α γ) by
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [transpose_apply, schurInv_apply, _root_.mul_inv_rev]; ring,
    fun j ↦ (hB j).mul_schurInv_transpose]
  by_cases hαγ : α = γ
  · subst hαγ; simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, and_true,
      ← Finset.sum_mul, show (∑ j : I, A α i j * (A α k j)⁻¹) = (A α * (A α).schurInvᵀ) i k by
        simp [Matrix.mul_apply], (hA α).mul_schurInv_transpose]
    by_cases hik : i = k <;> simp [hik, Fintype.card_prod, mul_comm]
  · simp [hαγ]

/-- If every `A α` and every `B j` is Type-II over a field `K`, then `genTensorProdLeft A B` is
Type-II. -/
theorem IsTypeII.genTensorProdLeft {I Λ K : Type*} [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] [Field K] {A : Λ → Matrix I I K} {B : I → Matrix Λ Λ K}
    (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII) :
    (Matrix.genTensorProdLeft A B).IsTypeII := by
  refine isTypeII_iff.mpr ⟨fun p q ↦ mul_ne_zero ((hA q.2).apply_ne_zero p.1 q.1)
    ((hB p.1).apply_ne_zero p.2 q.2), ?_⟩
  ext ⟨i, α⟩ ⟨k, γ⟩; simp only [Matrix.mul_apply, transpose_apply, schurInv_apply,
    genTensorProdLeft_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]; rw [Finset.sum_comm]
  simp_rw [fun β : Λ ↦ show (∑ j : I, A β i j * B i α β * (A β k j * B k γ β)⁻¹) =
      (B i α β * (B k γ β)⁻¹) * ((A β * (A β).schurInvᵀ) i k) by
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [transpose_apply, schurInv_apply, _root_.mul_inv_rev]; ring,
    fun β ↦ (hA β).mul_schurInv_transpose]
  by_cases hik : i = k
  · subst hik; simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, true_and,
      ← Finset.sum_mul, show (∑ β : Λ, B i α β * (B i γ β)⁻¹) = (B i * (B i).schurInvᵀ) α γ by
        simp [Matrix.mul_apply], (hB i).mul_schurInv_transpose]
    by_cases hαγ : α = γ <;> simp [hαγ, Fintype.card_prod, mul_comm]
  · simp [hik]

/-- If every `A α` and every `B j` is Hadamard over a commutative `*`-ring `R`, then
`genTensorProd A B` is Hadamard. -/
theorem IsHadamard.genTensorProd {I Λ R : Type*} [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] [CommRing R] [StarRing R] {A : Λ → Matrix I I R} {B : I → Matrix Λ Λ R}
    (hA : ∀ α, (A α).IsHadamard) (hB : ∀ j, (B j).IsHadamard) :
    (Matrix.genTensorProd A B).IsHadamard := by
  refine ⟨fun p q ↦ mul_mem ((hA p.2).apply_mem p.1 q.1) ((hB q.1).apply_mem p.2 q.2), ?_, ?_⟩
  · ext ⟨i, α⟩ ⟨k, γ⟩; simp only [Matrix.mul_apply, conjTranspose_apply, genTensorProd_apply,
      Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    simp_rw [fun j : I ↦ show (∑ β : Λ, A α i j * B j α β * star (A γ k j * B j γ β)) =
        (A α i j * star (A γ k j)) * ((B j * (B j)ᴴ) α γ) by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [conjTranspose_apply, star_mul]; ring, fun j ↦ (hB j).mul_conjTranspose]
    by_cases hαγ : α = γ
    · subst hαγ; simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        and_true, ← Finset.sum_mul, show (∑ j : I, A α i j * star (A α k j)) =
          (A α * (A α)ᴴ) i k by simp [Matrix.mul_apply], (hA α).mul_conjTranspose]
      by_cases hik : i = k <;> simp [hik, Fintype.card_prod, mul_comm]
    · simp [hαγ]
  · ext ⟨j, β⟩ ⟨l, δ⟩; simp only [Matrix.mul_apply, conjTranspose_apply, genTensorProd_apply,
      Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [fun α : Λ ↦ show (∑ i : I, star (A α i j * B j α β) * (A α i l * B l α δ)) =
        (star (B j α β) * B l α δ) * (((A α)ᴴ * A α) j l) by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [conjTranspose_apply, star_mul]; ring, fun α ↦ (hA α).conjTranspose_mul]
    by_cases hjl : j = l
    · subst hjl; simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        true_and, ← Finset.sum_mul, show (∑ α : Λ, star (B j α β) * B j α δ) =
          ((B j)ᴴ * B j) β δ by simp [Matrix.mul_apply], (hB j).conjTranspose_mul]
      by_cases hβδ : β = δ <;> simp [hβδ, Fintype.card_prod, mul_comm]
    · simp [hjl]

/-- If every `A α` and every `B j` is Hadamard over a commutative `*`-ring `R`, then
`genTensorProdLeft A B` is Hadamard. -/
theorem IsHadamard.genTensorProdLeft {I Λ R : Type*} [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] [CommRing R] [StarRing R] {A : Λ → Matrix I I R} {B : I → Matrix Λ Λ R}
    (hA : ∀ α, (A α).IsHadamard) (hB : ∀ j, (B j).IsHadamard) :
    (Matrix.genTensorProdLeft A B).IsHadamard := by
  rw [← transpose_transpose (Matrix.genTensorProdLeft A B), genTensorProd_transpose]
  exact (Matrix.IsHadamard.genTensorProd (fun α ↦ (hA α).transpose)
    (fun j ↦ (hB j).transpose)).transpose

end GeneralizedTensorProducts

/-! ### 3. Pairwise-Ratio Polynomials and Rational Reconstruction -/

section PairRatioPolynomials

/-- The symmetric pairwise-ratio sum `w i / w j + w j / w i`. -/
def pairRatioSum {K : Type*} [Field K] {α : Type*} (w : α → K) (i j : α) : K :=
  w i / w j + w j / w i

/-- Definitional unfolding of `Matrix.pairRatioSum`. -/
theorem pairRatioSum_def {K : Type*} [Field K] {α : Type*} (w : α → K) :
    pairRatioSum w = fun i j ↦ w i / w j + w j / w i := by rfl

/-- Evaluation of `Matrix.pairRatioSum`. -/
@[simp, grind =]
theorem pairRatioSum_apply {K : Type*} [Field K] {α : Type*} (w : α → K) (i j : α) :
    pairRatioSum w i j = w i / w j + w j / w i := by rfl

/-- `Matrix.pairRatioSum` is symmetric in its two indices. -/
theorem pairRatioSum_comm {K : Type*} [Field K] {α : Type*} (w : α → K) (i j : α) :
    pairRatioSum w i j = pairRatioSum w j i := add_comm _ _

/-- Diagonal evaluation `pairRatioSum w i i = 2` when `w i ≠ 0`. -/
theorem pairRatioSum_self {K : Type*} [Field K] {α : Type*} {w : α → K} {i : α}
    (hw : w i ≠ 0) : pairRatioSum w i i = 2 := by
  rw [pairRatioSum_apply, div_self hw, one_add_one_eq_two]

/-- Scaling `w` by a nonzero constant preserves `Matrix.pairRatioSum`. -/
theorem pairRatioSum_smul {K : Type*} [Field K] {α : Type*} {c : K} (hc : c ≠ 0)
    (w : α → K) (i j : α) : pairRatioSum (fun x ↦ c * w x) i j = pairRatioSum w i j := by
  simp [pairRatioSum_apply, mul_div_mul_left _ _ hc]

/-- The symmetric three-variable ratio polynomial `X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 4`. -/
def triRatioPoly {K : Type*} [CommRing K] (X Y Z : K) : K := X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 4

/-- Definitional unfolding of `Matrix.triRatioPoly`. -/
theorem triRatioPoly_def {K : Type*} [CommRing K] :
    (triRatioPoly : K → K → K → K) = fun X Y Z ↦ X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 4 := by rfl

/-- Evaluation of `Matrix.triRatioPoly`. -/
@[simp, grind =]
theorem triRatioPoly_apply {K : Type*} [CommRing K] (X Y Z : K) :
    triRatioPoly X Y Z = X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 4 := by rfl

/-- The six-variable four-point ratio polynomial matching the `3 × 3` determinant of pairwise
ratios. -/
def quadRatioPoly {K : Type*} [CommRing K] (X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K) : K :=
  2 * (2 * X₂₃ - X₁₂ * X₁₃) - X₀₁ * (X₀₁ * X₂₃ - X₁₂ * X₀₃) + X₀₂ * (X₀₁ * X₁₃ - 2 * X₀₃)

/-- Definitional unfolding of `Matrix.quadRatioPoly`. -/
theorem quadRatioPoly_def {K : Type*} [CommRing K] :
    (quadRatioPoly : K → K → K → K → K → K → K) = fun X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ ↦
      2 * (2 * X₂₃ - X₁₂ * X₁₃) - X₀₁ * (X₀₁ * X₂₃ - X₁₂ * X₀₃) +
        X₀₂ * (X₀₁ * X₁₃ - 2 * X₀₃) := by rfl

/-- Evaluation of `Matrix.quadRatioPoly`. -/
@[simp, grind =]
theorem quadRatioPoly_apply {K : Type*} [CommRing K] (X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K) :
    quadRatioPoly X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ = 2 * (2 * X₂₃ - X₁₂ * X₁₃) -
      X₀₁ * (X₀₁ * X₂₃ - X₁₂ * X₀₃) + X₀₂ * (X₀₁ * X₁₃ - 2 * X₀₃) := by rfl

/-- `Matrix.quadRatioPoly` equals the determinant of the `3 × 3` matrix with rows `{0, 1, 3}`
and columns `{0, 1, 2}` of pairwise-ratio variables. -/
theorem quadRatioPoly_eq_det {K : Type*} [CommRing K] (X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K) :
    quadRatioPoly X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ =
      (Matrix.of fun r s : Fin 3 ↦ match r, s with
        | 0, 0 => 2 | 0, 1 => X₀₁ | 0, 2 => X₀₂ | 1, 0 => X₀₁ | 1, 1 => 2 | 1, 2 => X₁₂
        | 2, 0 => X₀₃ | 2, 1 => X₁₃ | 2, 2 => X₂₃).det := by
  rw [quadRatioPoly_apply, Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring

/-- Vanishing of `triRatioPoly` on pairwise-ratio sums of three nonzero field elements. -/
theorem pairRatioSum_triRatioPoly_eq_zero {K : Type*} [Field K] {α : Type*} {w : α → K}
    {i j k : α} (hi : w i ≠ 0) (hj : w j ≠ 0) (hk : w k ≠ 0) :
    triRatioPoly (pairRatioSum w i j) (pairRatioSum w j k) (pairRatioSum w i k) = 0 := by
  rw [triRatioPoly_apply, pairRatioSum_apply, pairRatioSum_apply, pairRatioSum_apply]
  field_simp [hi, hj, hk]; ring

/-- Vanishing of `quadRatioPoly` on pairwise-ratio sums of four nonzero field elements. -/
theorem pairRatioSum_quadRatioPoly_eq_zero {K : Type*} [Field K] {α : Type*} {w : α → K}
    {i j k l : α} (hi : w i ≠ 0) (hj : w j ≠ 0) (hk : w k ≠ 0) (hl : w l ≠ 0) :
    quadRatioPoly (pairRatioSum w i j) (pairRatioSum w i k) (pairRatioSum w i l)
      (pairRatioSum w j k) (pairRatioSum w j l) (pairRatioSum w k l) = 0 := by
  rw [quadRatioPoly_apply]; simp only [pairRatioSum_apply]; field_simp [hi, hj, hk, hl]; ring

private lemma triRatioPoly_comm23 {K : Type*} [CommRing K] (X Y Z : K) :
    triRatioPoly X Z Y = triRatioPoly X Y Z := by simp only [triRatioPoly_apply]; ring

private lemma quadRatioPoly_swap01 {K : Type*} [CommRing K] (X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K) :
    quadRatioPoly X₀₁ X₁₂ X₁₃ X₀₂ X₀₃ X₂₃ = quadRatioPoly X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ := by
  simp only [quadRatioPoly_apply]; ring

private lemma quadRatioPoly_swap23 {K : Type*} [CommRing K] (X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K) :
    quadRatioPoly X₀₁ X₀₃ X₀₂ X₁₃ X₁₂ X₂₃ = quadRatioPoly X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ := by
  simp only [quadRatioPoly_apply]; ring

private lemma triRatioPoly_eq_two_cases {K : Type*} [Field K] {X Y Z : K}
    (h : X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 4 = 0) : (X = 2 → Z = Y) ∧ (X = -2 → Z = -Y) :=
  ⟨fun hx ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      (by rw [hx] at h; linear_combination h : (Z - Y) ^ 2 = 0)),
   fun hx ↦ eq_neg_of_add_eq_zero_left
      (eq_zero_of_pow_eq_zero (by rw [hx] at h; linear_combination h : (Z + Y) ^ 2 = 0))⟩

private lemma quadRatioPoly_0213_eq_zero {K : Type*} [Field K] {X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K}
    (hh : quadRatioPoly X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ = 0)
    (hg012 : triRatioPoly X₀₁ X₀₂ X₁₂ = 0) (hg013 : triRatioPoly X₀₁ X₀₃ X₁₃ = 0) :
    quadRatioPoly X₀₂ X₀₁ X₀₃ X₁₂ X₂₃ X₁₃ = 0 := by
  rw [quadRatioPoly_apply] at hh ⊢; rw [triRatioPoly_apply] at hg012 hg013
  by_cases hne : X₀₁ ^ 2 - 4 = 0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hne : X₀₁ ^ 2 = (2 : K) ^ 2)
      with rfl | rfl
    · rw [(triRatioPoly_eq_two_cases hg012).1 rfl, (triRatioPoly_eq_two_cases hg013).1 rfl]; ring
    · rw [(triRatioPoly_eq_two_cases hg012).2 rfl, (triRatioPoly_eq_two_cases hg013).2 rfl]; ring
  · apply mul_left_cancel₀ hne; rw [mul_zero]
    linear_combination (-X₀₁ * X₀₂ + 2 * X₁₂) * hh + (-2 * X₀₁ * X₀₃ + 4 * X₁₃) * hg012

private lemma quadRatioPoly_2301_eq_zero {K : Type*} [Field K] {X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : K}
    (hh : quadRatioPoly X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ = 0) (hg012 : triRatioPoly X₀₁ X₀₂ X₁₂ = 0)
    (hg013 : triRatioPoly X₀₁ X₀₃ X₁₃ = 0) (hg023 : triRatioPoly X₀₂ X₀₃ X₂₃ = 0) :
    quadRatioPoly X₂₃ X₀₂ X₁₂ X₀₃ X₁₃ X₀₁ = 0 := by
  rw [quadRatioPoly_apply] at hh ⊢; rw [triRatioPoly_apply] at hg012 hg013 hg023
  by_cases hne : X₀₁ ^ 2 - 4 = 0
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hne : X₀₁ ^ 2 = (2 : K) ^ 2)
      with rfl | rfl
    · rw [(triRatioPoly_eq_two_cases hg012).1 rfl, (triRatioPoly_eq_two_cases hg013).1 rfl]
      linear_combination -2 * hg023
    · rw [(triRatioPoly_eq_two_cases hg012).2 rfl, (triRatioPoly_eq_two_cases hg013).2 rfl]
      linear_combination 2 * hg023
  · apply mul_left_cancel₀ hne; rw [mul_zero]
    linear_combination (X₀₁ * X₀₂ * X₀₃ - X₀₂ * X₁₃ - X₀₃ * X₁₂) * hh +
      (X₀₁ * X₀₃ ^ 2 - 2 * X₀₃ * X₁₃) * hg012 + (X₀₁ * X₀₂ ^ 2 - 2 * X₀₂ * X₁₂) * hg013 +
      (-X₀₁ ^ 3 + 4 * X₀₁) * hg023

/-- Rational reconstruction of a nonzero vector `w : α → K` from its pairwise ratio sums `a i j`:
whenever `a i₀ i₁ ≠ ±2` and `w i₀ / w i₁ + w i₁ / w i₀ = a i₀ i₁`, the full system
`w j / w i + w i / w j = a i j` holds iff every remaining coordinate `w i` (`i ≠ i₀, i₁`) equals
`(w i₁ ^ 2 - w i₀ ^ 2) / (a i₁ i * w i₁ - a i₀ i * w i₀)`. -/
theorem pairRatioSum_iff_ratioFormula {α K : Type*} [Field K]
    {a : α → α → K} (ha_symm : ∀ i j, i ≠ j → a i j = a j i)
    (hg : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triRatioPoly (a i j) (a j k) (a i k) = 0)
    (hh : ∀ i j k l, [i, j, k, l].Pairwise (· ≠ ·) →
      quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0)
    {i₀ i₁ : α} (hi₀₁ : i₀ ≠ i₁) (ha_ne : a i₀ i₁ ≠ 2 ∧ a i₀ i₁ ≠ -2)
    {w : α → K} (hw₀ : w i₀ ≠ 0) (hw₁ : w i₁ ≠ 0) (ha₀₁ : w i₀ / w i₁ + w i₁ / w i₀ = a i₀ i₁) :
    (∀ i j, i ≠ j → w i ≠ 0 ∧ w j / w i + w i / w j = a i j) ↔
      ∀ i, i ≠ i₀ → i ≠ i₁ → a i₁ i * w i₁ - a i₀ i * w i₀ ≠ 0 ∧
        w i = (w i₁ ^ 2 - w i₀ ^ 2) / (a i₁ i * w i₁ - a i₀ i * w i₀) := by
  have hsq_ne : w i₁ ^ 2 - w i₀ ^ 2 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h <;> rw [h] at ha₀₁
    · rw [div_self hw₀, one_add_one_eq_two] at ha₀₁; exact ha_ne.1 ha₀₁.symm
    · have hneg : w i₀ / -w i₀ + -w i₀ / w i₀ = -2 := by field_simp [hw₀]; ring
      rw [hneg] at ha₀₁; exact ha_ne.2 ha₀₁.symm
  constructor
  · intro hw i hi₀ hi₁; have h0 := hw i i₀ hi₀; have h1 := hw i i₁ hi₁
    have hmul : (a i₁ i * w i₁ - a i₀ i * w i₀) * w i = w i₁ ^ 2 - w i₀ ^ 2 := by
      rw [← ha_symm i i₁ hi₁, ← h1.2, ← ha_symm i i₀ hi₀, ← h0.2]
      field_simp [hw₀, hw₁, h0.1]; ring
    have hden : a i₁ i * w i₁ - a i₀ i * w i₀ ≠ 0 :=
      fun h0' ↦ hsq_ne (by linear_combination -hmul + w i * h0')
    exact ⟨hden, eq_div_of_mul_eq hden (by rw [mul_comm, hmul])⟩
  · intro hrat
    have hw_all : ∀ x, w x ≠ 0 := fun x ↦ by
      by_cases hx₀ : x = i₀; · exact hx₀ ▸ hw₀
      by_cases hx₁ : x = i₁; · exact hx₁ ▸ hw₁
      exact (hrat x hx₀ hx₁).2 ▸ div_ne_zero hsq_ne (hrat x hx₀ hx₁).1
    have ha01_sq : w i₀ ^ 2 + w i₁ ^ 2 - a i₀ i₁ * w i₀ * w i₁ = 0 := by
      have h := congr_arg (· * (w i₀ * w i₁)) ha₀₁; field_simp [hw₀, hw₁] at h
      linear_combination h
    have hmem01 : ∀ {k}, k ≠ i₀ → k ≠ i₁ →
        w k / w i₀ + w i₀ / w k = a i₀ k ∧ w k / w i₁ + w i₁ / w k = a i₁ k := by
      intro k hk₀ hk₁; obtain ⟨hden, hwk⟩ := hrat k hk₀ hk₁; let D := a i₁ k * w i₁ - a i₀ k * w i₀
      have hmul_k : w k * D = w i₁ ^ 2 - w i₀ ^ 2 := by rw [hwk, div_mul_cancel₀ _ hden]
      have hg01k := hg i₀ i₁ k hi₀₁ (Ne.symm hk₁) (Ne.symm hk₀)
      rw [triRatioPoly_apply, ← ha₀₁] at hg01k; field_simp [hw₀, hw₁] at hg01k
      have of_q : ∀ {r : α}, w r ≠ 0 → (w i₁ ^ 2 - w i₀ ^ 2) ^ 2 + w r ^ 2 * D ^ 2 -
          a r k * w r * (w i₁ ^ 2 - w i₀ ^ 2) * D = 0 → w k / w r + w r / w k = a r k :=
        fun {r} hwr hnum ↦ by
          suffices hq : w k ^ 2 + w r ^ 2 - a r k * w r * w k = 0 by
            rw [← sub_eq_zero]; field_simp [hw_all k, hwr]; linear_combination hq
          apply mul_right_cancel₀ (pow_ne_zero 2 hden)
          linear_combination (w k * D + (w i₁ ^ 2 - w i₀ ^ 2) - a r k * w r * D) * hmul_k + hnum
      exact ⟨of_q hw₀ (by linear_combination hg01k), of_q hw₁ (by linear_combination hg01k)⟩
    intro i j hij; refine ⟨hw_all i, ?_⟩
    by_cases hi₀ : i = i₀
    · rw [hi₀]; by_cases hj₁ : j = i₁; · rw [hj₁, add_comm, ha₀₁]
      exact (hmem01 (hi₀ ▸ hij.symm) hj₁).1
    by_cases hi₁ : i = i₁
    · rw [hi₁]; by_cases hj₀ : j = i₀; · rw [hj₀, ha₀₁, ha_symm i₀ i₁ hi₀₁]
      exact (hmem01 hj₀ (hi₁ ▸ hij.symm)).2
    by_cases hj₀ : j = i₀; · rw [hj₀, add_comm, (hmem01 hi₀ hi₁).1, ha_symm i₀ i (Ne.symm hi₀)]
    by_cases hj₁ : j = i₁; · rw [hj₁, add_comm, (hmem01 hi₀ hi₁).2, ha_symm i₁ i (Ne.symm hi₁)]
    obtain ⟨hdi, hwi⟩ := hrat i hi₀ hi₁; obtain ⟨hdj, hwj⟩ := hrat j hj₀ hj₁
    have hq := hh i₀ i₁ i j (by
      simp [hi₀₁, Ne.symm hi₀, Ne.symm hj₀, Ne.symm hi₁, Ne.symm hj₁, hij])
    have hg01i := hg i₀ i₁ i hi₀₁ (Ne.symm hi₁) (Ne.symm hi₀)
    have hg01j := hg i₀ i₁ j hi₀₁ (Ne.symm hj₁) (Ne.symm hj₀)
    have hg0ij := hg i₀ i j (Ne.symm hi₀) hij (Ne.symm hj₀)
    have hg1ij := hg i₁ i j (Ne.symm hi₁) hij (Ne.symm hj₁)
    rw [quadRatioPoly_apply] at hq; rw [triRatioPoly_apply] at hg01i hg01j hg0ij hg1ij
    have ha_sq_ne : a i₀ i₁ ^ 2 - 4 ≠ 0 := by
      rw [show a i₀ i₁ ^ 2 - 4 = (a i₀ i₁ - 2) * (a i₀ i₁ + 2) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr ha_ne.1) (fun h ↦ ha_ne.2 (eq_neg_of_add_eq_zero_left h))
    have hC0 : a i₀ i₁ * (4 - a i j ^ 2) - 2 * (a i₁ i * a i₀ i + a i₁ j * a i₀ j) +
        a i j * (a i₁ i * a i₀ j + a i₀ i * a i₁ j) = 0 := by
      apply mul_left_cancel₀ ha_sq_ne; rw [mul_zero]
      linear_combination (a i₀ i₁ * a i₀ i * a i₀ j - a i₀ i * a i₁ j - a i₀ j * a i₁ i) * hq +
        (a i₀ i₁ * a i₀ j ^ 2 - 2 * a i₀ j * a i₁ j) * hg01i +
        (a i₀ i₁ * a i₀ i ^ 2 - 2 * a i₀ i * a i₁ i) * hg01j +
        (-a i₀ i₁ ^ 3 + 4 * a i₀ i₁) * hg0ij
    let Di := a i₁ i * w i₁ - a i₀ i * w i₀; let Dj := a i₁ j * w i₁ - a i₀ j * w i₀
    have hD0 : Di ^ 2 + Dj ^ 2 - a i j * Di * Dj = 0 := by
      linear_combination (w i₀ * w i₁) * hC0 + (4 - a i j ^ 2) * ha01_sq +
        w i₁ ^ 2 * hg1ij + w i₀ ^ 2 * hg0ij
    suffices hquad : w j ^ 2 + w i ^ 2 - a i j * w i * w j = 0 by
      rw [← sub_eq_zero]; field_simp [hw_all i, hw_all j]; linear_combination hquad
    have hmuli : w i * Di = w i₁ ^ 2 - w i₀ ^ 2 := by rw [hwi, div_mul_cancel₀ _ hdi]
    have hmulj : w j * Dj = w i₁ ^ 2 - w i₀ ^ 2 := by rw [hwj, div_mul_cancel₀ _ hdj]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hdi) (pow_ne_zero 2 hdj)); rw [zero_mul]
    linear_combination (Di ^ 2 * (w j * Dj + (w i₁ ^ 2 - w i₀ ^ 2)) -
      a i j * Di * Dj * (w i * Di)) * hmulj + (Dj ^ 2 * (w i * Di + (w i₁ ^ 2 - w i₀ ^ 2)) -
      a i j * Di * Dj * (w i₁ ^ 2 - w i₀ ^ 2)) * hmuli + (w i₁ ^ 2 - w i₀ ^ 2) ^ 2 * hD0

private lemma triRatioPoly_eq_zero_of_lt {α K : Type*} [LinearOrder α] [CommRing K]
    {a : α → α → K} (ha_symm : ∀ i j, i ≠ j → a i j = a j i)
    (hg : ∀ {i j k}, i < j → j < k → triRatioPoly (a i j) (a j k) (a i k) = 0)
    {i j k : α} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    triRatioPoly (a i j) (a j k) (a i k) = 0 := by
  have fin : ∀ {X Y Z : K}, triRatioPoly X Y Z = 0 → ∀ {X' Y' Z'},
      triRatioPoly X' Y' Z' = triRatioPoly X Y Z → triRatioPoly X' Y' Z' = 0 :=
    fun h _ _ _ e ↦ e.trans h
  rcases lt_or_gt_of_ne hij with hij' | hji' <;> rcases lt_or_gt_of_ne hjk with hjk' | hkj'
  · exact hg hij' hjk'
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · exact fin (hg hik' hkj') (by rw [ha_symm k j hjk.symm]; simp; ring)
    · exact fin (hg hki' hij') (by rw [ha_symm k i hik.symm, ha_symm k j hjk.symm]; simp; ring)
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · exact fin (hg hji' hik') (by rw [ha_symm j i hij.symm]; simp; ring)
    · exact fin (hg hjk' hki') (by rw [ha_symm k i hik.symm, ha_symm j i hij.symm]; simp; ring)
  · exact fin (hg hkj' hji')
      (by rw [ha_symm k j hjk.symm, ha_symm j i hij.symm, ha_symm k i hik.symm]; simp; ring)

private lemma quadRatioPoly_eq_zero_of_lt {α K : Type*} [LinearOrder α] [Field K]
    {a : α → α → K} (ha_symm : ∀ i j, i ≠ j → a i j = a j i)
    (hg : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triRatioPoly (a i j) (a j k) (a i k) = 0)
    (hh : ∀ {i j k l}, i < j → j < k → k < l →
      quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0)
    {i j k l : α} (hij : i < j) (hkl : k < l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0 := by
  have hg1 := (triRatioPoly_comm23 _ _ _).trans (hg i k j hik hjk.symm hij.ne)
  have hg2 := (triRatioPoly_comm23 _ _ _).trans (hg i k l hik hkl.ne hil)
  rw [ha_symm k j hjk.symm] at hg1
  rcases lt_or_gt_of_ne hjk with hjk' | hkj'
  · exact hh hij hjk' hkl
  · rcases lt_or_gt_of_ne hil with hil' | hli'
    · refine quadRatioPoly_0213_eq_zero ?_ hg1 hg2
      rcases lt_or_gt_of_ne hik with hik' | hki' <;> rcases lt_or_gt_of_ne hjl with hjl' | hlj'
      · simpa only [ha_symm k j hjk.symm] using hh hik' hkj' hjl'
      · simpa only [quadRatioPoly_swap23, ha_symm k j hjk.symm, ha_symm l j hjl.symm] using
          hh hik' hkl hlj'
      · simpa only [quadRatioPoly_swap01, ha_symm k i hik.symm, ha_symm k j hjk.symm] using
          hh hki' hij hjl'
      · simpa only [quadRatioPoly_swap01, quadRatioPoly_swap23, ha_symm k i hik.symm,
          ha_symm k j hjk.symm, ha_symm l j hjl.symm] using hh hki' hil' hlj'
    · have h23 := quadRatioPoly_2301_eq_zero (hh hkl hli' hij)
        (by rw [triRatioPoly_comm23]; exact hg k l i hkl.ne hil.symm hik.symm)
        (by rw [triRatioPoly_comm23]; exact hg k l j hkl.ne hjl.symm hjk.symm)
        (by rw [triRatioPoly_comm23]; exact hg k i j hik.symm hij.ne hjk.symm)
      simpa only [ha_symm k i hik.symm, ha_symm l i hil.symm, ha_symm k j hjk.symm,
        ha_symm l j hjl.symm] using h23

/-- Ordered-index variant of `Matrix.pairRatioSum_iff_ratioFormula` under `[LinearOrder α]`,
requiring `triRatioPoly` only for `i < j < k`, `quadRatioPoly` only for `i < j < k < l`, and
`i₀ < i₁`. -/
theorem pairRatioSum_iff_ratioFormula_of_lt {α K : Type*} [LinearOrder α] [Field K]
    {a : α → α → K} (ha_symm : ∀ i j, i ≠ j → a i j = a j i)
    (hg : ∀ {i j k}, i < j → j < k → triRatioPoly (a i j) (a j k) (a i k) = 0)
    (hh : ∀ {i j k l}, i < j → j < k → k < l →
      quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0)
    {i₀ i₁ : α} (hi₀₁ : i₀ < i₁) (ha_ne : a i₀ i₁ ≠ 2 ∧ a i₀ i₁ ≠ -2)
    {w : α → K} (hw₀ : w i₀ ≠ 0) (hw₁ : w i₁ ≠ 0) (ha₀₁ : w i₀ / w i₁ + w i₁ / w i₀ = a i₀ i₁) :
    (∀ i j, i ≠ j → w i ≠ 0 ∧ w j / w i + w i / w j = a i j) ↔
      ∀ i, i ≠ i₀ → i ≠ i₁ → a i₁ i * w i₁ - a i₀ i * w i₀ ≠ 0 ∧
        w i = (w i₁ ^ 2 - w i₀ ^ 2) / (a i₁ i * w i₁ - a i₀ i * w i₀) := by
  have hg_all : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triRatioPoly (a i j) (a j k) (a i k) = 0 :=
    fun _ _ _ hij hjk hik ↦ triRatioPoly_eq_zero_of_lt ha_symm hg hij hjk hik
  have hh_lt2 : ∀ {i j k l : α}, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0 :=
    fun hij hkl hik hil hjk hjl ↦
      quadRatioPoly_eq_zero_of_lt ha_symm hg_all hh hij hkl hik hil hjk hjl
  have hh_all : ∀ i j k l, [i, j, k, l].Pairwise (· ≠ ·) →
      quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0 := fun i j k l hpw ↦ by
    have ⟨hij, hik, hil, hjk, hjl, hkl⟩ : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw; tauto
    rcases lt_or_gt_of_ne hij with hij' | hji' <;> rcases lt_or_gt_of_ne hkl with hkl' | hlk'
    · exact hh_lt2 hij' hkl' hik hil hjk hjl
    · rw [← quadRatioPoly_swap23, ha_symm k l hkl]; exact hh_lt2 hij' hlk' hil hik hjl hjk
    · rw [← quadRatioPoly_swap01, ha_symm i j hij]; exact hh_lt2 hji' hkl' hjk hjl hik hil
    · rw [← quadRatioPoly_swap01, ← quadRatioPoly_swap23, ha_symm i j hij, ha_symm k l hkl]
      exact hh_lt2 hji' hlk' hjl hjk hil hik
  exact pairRatioSum_iff_ratioFormula ha_symm hg_all hh_all hi₀₁.ne ha_ne hw₀ hw₁ ha₀₁

private lemma norm_eq_one_of_add_inv_real_range {z : ℂ} (hz : z ≠ 0)
    (him : (z + z⁻¹).im = 0) (hre : -2 < (z + z⁻¹).re ∧ (z + z⁻¹).re < 2) : ‖z‖ = 1 := by
  have him' : z.im * (1 - (Complex.normSq z)⁻¹) = 0 := by
    have h1 : (z + z⁻¹).im = z.im * (1 - (Complex.normSq z)⁻¹) := by
      rw [Complex.inv_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rwa [← h1]
  rcases mul_eq_zero.mp him' with hzim | hrad
  · exfalso; have hx_ne : z.re ≠ 0 := fun hx ↦ hz (Complex.ext hx hzim)
    have hre' : (z + z⁻¹).re = z.re + (z.re)⁻¹ := by
      rw [show z = (z.re : ℂ) from Complex.ext rfl hzim]; simp [Complex.add_re]
    rw [hre'] at hre
    have hdiff : (z.re + (z.re)⁻¹) ^ 2 - 4 = (z.re - (z.re)⁻¹) ^ 2 := by field_simp [hx_ne]; ring
    nlinarith [sq_nonneg (z.re - (z.re)⁻¹)]
  · have hnsq : Complex.normSq z = 1 := by
      simpa using congr_arg Inv.inv (sub_eq_zero.mp hrad).symm
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg z]

/-- Complex modulus rigidity: if `w : α → ℂ` is nowhere zero with real pairwise-ratio sums
`a i j = w j / w i + w i / w j` and at least one pair `i₀ ≠ i₁` satisfies
`-2 < (a i₀ i₁).re < 2`, then all entries of `w` have equal modulus. -/
theorem norm_eq_of_pairRatioSum {α : Type*} {a : α → α → ℂ} {w : α → ℂ}
    {i₀ i₁ : α} (hi₀₁ : i₀ ≠ i₁) (hw : ∀ i j, i ≠ j → w i ≠ 0 ∧ w j / w i + w i / w j = a i j)
    (him : ∀ i j, i ≠ j → (a i j).im = 0) (hre : -2 < (a i₀ i₁).re ∧ (a i₀ i₁).re < 2) :
    ∀ i j, ‖w i‖ = ‖w j‖ := by
  have hw₀ : w i₀ ≠ 0 := (hw i₀ i₁ hi₀₁).1; have hw₁ : w i₁ ≠ 0 := (hw i₁ i₀ hi₀₁.symm).1
  have ha₀₁ : w i₀ / w i₁ + w i₁ / w i₀ = a i₀ i₁ := by rw [add_comm, (hw i₀ i₁ hi₀₁).2]
  have h01_norm : ‖w i₀‖ = ‖w i₁‖ := by
    have hzn := norm_eq_one_of_add_inv_real_range (div_ne_zero hw₀ hw₁)
      (by rw [inv_div, ha₀₁]; exact him i₀ i₁ hi₀₁) (by rw [inv_div, ha₀₁]; exact hre)
    rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw₁)] at hzn
  have hsq_ne : w i₁ ^ 2 - w i₀ ^ 2 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h <;> rw [h] at ha₀₁
    · rw [div_self hw₀, one_add_one_eq_two] at ha₀₁; rw [← ha₀₁] at hre; norm_num at hre
    · have hneg : w i₀ / -w i₀ + -w i₀ / w i₀ = -2 := by field_simp [hw₀]; ring
      rw [← ha₀₁, hneg] at hre; norm_num at hre
  let R : ℝ := Complex.normSq (w i₀)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw₀).ne'
  have hstar0 : star (w i₀) = (R : ℂ) / w i₀ :=
    eq_div_of_mul_eq hw₀ (by rw [mul_comm, Complex.star_def, Complex.mul_conj])
  have hstar1 : star (w i₁) = (R : ℂ) / w i₁ := eq_div_of_mul_eq hw₁ (by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← h01_norm,
      ← Complex.normSq_eq_norm_sq])
  have hnorm_eq : ∀ k : α, ‖w k‖ = ‖w i₀‖ := fun k ↦ by
    by_cases hk₀ : k = i₀; · rw [hk₀]
    by_cases hk₁ : k = i₁; · rw [hk₁, h01_norm]
    have hwk_ne : w k ≠ 0 := (hw k i₀ hk₀).1
    have ha0k := (hw i₀ k (Ne.symm hk₀)).2; have ha1k := (hw i₁ k (Ne.symm hk₁)).2
    have hlin : w k * (a i₁ k * w i₁ - a i₀ k * w i₀) = w i₁ ^ 2 - w i₀ ^ 2 := by
      rw [← ha1k, ← ha0k]; field_simp [hw₀, hw₁, hwk_ne]; ring
    have hdiff : star (w k) * (a i₁ k * star (w i₁) - a i₀ k * star (w i₀)) =
        star (w i₁) ^ 2 - star (w i₀) ^ 2 := by
      have ha0 := Complex.conj_eq_iff_im.mpr (him i₀ k (Ne.symm hk₀))
      have ha1 := Complex.conj_eq_iff_im.mpr (him i₁ k (Ne.symm hk₁))
      simpa [star_mul, star_sub, star_pow, ha0, ha1, mul_comm] using congr_arg star hlin
    rw [hstar0, hstar1, ← ha1k, ← ha0k] at hdiff; field_simp [hw₀, hw₁, hwk_ne] at hdiff
    have hmul_eq : star (w k) * w k = (R : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero hsq_ne hwk_ne); linear_combination -hdiff
    have hnsq_k : Complex.normSq (w k) = R := Complex.ofReal_injective (by
      rw [← Complex.mul_conj, ← Complex.star_def, mul_comm, hmul_eq])
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, hnsq_k]
  intro i j; rw [hnorm_eq i, hnorm_eq j]

end PairRatioPolynomials

end Matrix

/-! ### 4. Bose–Mesner Type-II and Hadamard Criteria -/

section BoseMesnerTypeII

open AssociationScheme Matrix

namespace IsSymmAssociationScheme.IsPrimitiveIdempotentBasis

private lemma sum_smul_apply_of_unique {X I : Type*} [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}
    [Fintype X] [DecidableEq X] (hA : IsAssociationScheme i₀ A) (w : I → ℂ) (x y : X) :
    ∃ i : I, A i x y = 1 ∧ (∑ m : I, w m • A m) x y = w i := by
  classical
  obtain ⟨i, hi, _⟩ := hA.existsUnique_apply_eq_one x y; refine ⟨i, hi, ?_⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single i (fun m _ hm ↦ by
    simp [AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
      hA.sum_eq_allOnes hi hm]) (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  simp [hi]

private lemma sum_smul_schurInv_transpose {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} (hsym : IsSymmAssociationScheme i₀ A) {w : I → ℂ} :
    (∑ i : I, w i • A i).schurInvᵀ = ∑ i : I, (w i)⁻¹ • A i := by
  ext x y; obtain ⟨i, hi, _⟩ := sum_smul_apply_of_unique hsym.isAssociationScheme w x y
  have hi_sym : A i y x = 1 := by rw [← Matrix.transpose_apply (A i) x y, (hsym.isSymm i).eq, hi]
  obtain ⟨j, hj, hinv⟩ := sum_smul_apply_of_unique hsym.isAssociationScheme (fun m ↦ (w m)⁻¹) x y
  obtain ⟨i', hi', hyx⟩ := sum_smul_apply_of_unique hsym.isAssociationScheme w y x
  simp only [transpose_apply, schurInv_apply, hyx, hinv,
    (hsym.isAssociationScheme.existsUnique_apply_eq_one x y).unique hj hi,
    (hsym.isAssociationScheme.existsUnique_apply_eq_one y x).unique hi' hi_sym]

private lemma sum_smul_adj_eq_sum_idempotent {X I J : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
    {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (c : I → ℂ) :
    (∑ i : I, c i • A i) = ∑ k : J, (∑ i : I, c i * firstEigenmatrix A E k i) • E k := by
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hE.adj_eq_sum_firstEigenmatrix i]]
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm

private lemma sum_mul_sum_ratio_eq {I : Type*} [Fintype I] [LinearOrder I]
    {w : I → ℂ} (hw : ∀ i, w i ≠ 0) (f : I → ℂ) :
    (∑ i : I, w i * f i) * (∑ j : I, (w j)⁻¹ * f j) =
      (∑ i : I, ∑ j : I with i < j, f i * f j * pairRatioSum w i j) + ∑ i : I, f i ^ 2 := by
  have hexp : (∑ i : I, w i * f i) * (∑ j : I, (w j)⁻¹ * f j) =
      ∑ i : I, ∑ j : I, f i * f j * (w i / w j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv]; ring
  have hsplit : (∑ i : I, ∑ j : I, f i * f j * (w i / w j)) = (∑ i : I, f i ^ 2) +
      (∑ i : I, ∑ j : I with i < j, f i * f j * (w i / w j)) +
      (∑ i : I, ∑ j : I with j < i, f i * f j * (w i / w j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ j : I, f i * f j * (w i / w j) = (if j = i then f i ^ 2 else 0) +
        (if i < j then f i * f j * (w i / w j) else 0) +
        (if j < i then f i * f j * (w i / w j) else 0) := fun j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij.ne', hij, hij.asymm, ↓reduceIte, zero_add, add_zero]
      · simp only [lt_irrefl, ↓reduceIte, div_self (hw i), mul_one, sq, add_zero]
      · simp only [hji.ne, hji.asymm, hji, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i _]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter]
  have hswap : (∑ i : I, ∑ j : I with j < i, f i * f j * (w i / w j)) =
      ∑ i : I, ∑ j : I with i < j, f i * f j * (w j / w i) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij, mul_comm, mul_left_comm]
  rw [hexp, hsplit, hswap, add_assoc, ← Finset.sum_add_distrib, add_comm (∑ i : I, f i ^ 2)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pairRatioSum_apply]; ring

/-- Nomura's Bose–Mesner Type-II criterion: in a symmetric association scheme `(Aᵢ)_{i ∈ I}`
with primitive idempotent basis `(Eⱼ)_{j ∈ J}` and linear order on `I`, a nowhere-zero
combination `∑ i, w i • A i` is Type-II iff for every nontrivial eigenspace `k ≠ j₀`,
`(∑ i, ∑ j with i < j, P k i * P k j * pairRatioSum w i j) + ∑ i, P k i ^ 2 - |X| = 0`. -/
theorem typeII_sum_adj_iff {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    [LinearOrder I] [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {w : I → ℂ} (hw : ∀ i, w i ≠ 0) :
    (∑ i : I, w i • A i).IsTypeII ↔
      ∀ k ≠ j₀,
        (∑ i : I, ∑ j : I with i < j,
          firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
          (∑ i : I, firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) = 0 := by
  let W : Matrix X X ℂ := ∑ i : I, w i • A i
  have hW_ne : ∀ x y : X, W x y ≠ 0 := fun x y ↦ by
    obtain ⟨i, _, hval⟩ := sum_smul_apply_of_unique hsym.isAssociationScheme w x y
    rw [show W x y = w i from hval]; exact hw i
  let α : J → ℂ := fun k ↦ ∑ i : I, w i * firstEigenmatrix A E k i
  let β : J → ℂ := fun k ↦ ∑ j : I, (w j)⁻¹ * firstEigenmatrix A E k j
  have hprod_E : W * W.schurInvᵀ = ∑ k : J, (α k * β k) • E k := by
    calc W * W.schurInvᵀ = (∑ k : J, α k • E k) * (∑ k : J, β k • E k) :=
        congr_arg₂ (· * ·) (sum_smul_adj_eq_sum_idempotent hE w)
          ((sum_smul_schurInv_transpose hsym).trans (sum_smul_adj_eq_sum_idempotent hE _))
      _ = ∑ k : J, (α k * β k) • E k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hE.mul_eq]
        rw [Finset.sum_eq_single k (fun _ _ hlk ↦ by simp [Ne.symm hlk]) (by simp)]
        simp [smul_smul]
  have hαβ_eq : ∀ k : J, α k * β k - (Fintype.card X : ℂ) =
      (∑ i : I, ∑ j : I with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
        (∑ i : I, firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) := fun k ↦ by
    rw [sum_mul_sum_ratio_eq hw (fun i ↦ firstEigenmatrix A E k i)]
  constructor
  · intro hT k _
    have hE_eq : ∑ l : J, (α l * β l - (Fintype.card X : ℂ)) • E l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hE.sum_eq_one]
      rw [← hprod_E, hT.mul_schurInv_transpose, sub_self]
    rw [← hαβ_eq k, Fintype.linearIndependent_iff.mp hE.linearIndependent _ hE_eq k]
  · intro hsum; refine isTypeII_iff.mpr ⟨hW_ne, ?_⟩
    have hk_ne : ∀ k ≠ j₀, α k * β k = (Fintype.card X : ℂ) := fun k hk ↦
      sub_eq_zero.mp ((hαβ_eq k).trans (hsum k hk))
    have htr_diag : (W * W.schurInvᵀ).trace = (Fintype.card X : ℂ) * (Fintype.card X : ℂ) := by
      have hdiag : ∀ x : X, (W * W.schurInvᵀ) x x = (Fintype.card X : ℂ) := fun x ↦ by
        simp [Matrix.mul_apply, mul_inv_cancel₀ (hW_ne x _)]
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hj0_tr : (E j₀).trace = 1 := by
      rw [hE.trace_eq_multiplicity j₀, hE.multiplicity_j₀, Nat.cast_one]
    have hrest_sum : (∑ k ∈ Finset.univ.erase j₀, (E k).trace) = (Fintype.card X : ℂ) - 1 := by
      have htot : (∑ k : J, (E k).trace) = (Fintype.card X : ℂ) := by
        rw [← Matrix.trace_sum, hE.sum_eq_one, Matrix.trace_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj0_tr] at htot
      linear_combination htot
    have htr_E : (W * W.schurInvᵀ).trace =
        α j₀ * β j₀ + (Fintype.card X : ℂ) * ((Fintype.card X : ℂ) - 1) := by
      rw [hprod_E, Matrix.trace_sum]; simp_rw [Matrix.trace_smul, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj0_tr, mul_one,
        show (∑ k ∈ Finset.univ.erase j₀, α k * β k * (E k).trace) =
            (Fintype.card X : ℂ) * ∑ k ∈ Finset.univ.erase j₀, (E k).trace by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
            rw [hk_ne k (Finset.mem_erase.mp hk).1], hrest_sum]
    have hj0_eq : α j₀ * β j₀ = (Fintype.card X : ℂ) := by
      linear_combination -(htr_diag.symm.trans htr_E)
    rw [hprod_E, Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k = j₀; · exact congrArg (· • E k) (hk ▸ hj0_eq)
      · exact congrArg (· • E k) (hk_ne k hk), ← Finset.smul_sum, hE.sum_eq_one]

/-- If `w : I → ℂ` has unit-modulus entries and satisfies the Bose–Mesner Type-II sum equations,
then `∑ i, w i • A i` is a complex Hadamard matrix. -/
theorem isHadamard_of_typeII_sum_adj_of_norm_eq_one {X I J : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {w : I → ℂ} (hnorm : ∀ i, ‖w i‖ = 1)
    (hsum : ∀ k ≠ j₀,
      (∑ i : I, ∑ j : I with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
        (∑ i : I, firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) = 0) :
    (∑ i : I, w i • A i).IsHadamard := by
  have hw : ∀ i, w i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hnorm i]; exact one_ne_zero)
  rw [Matrix.isHadamard_iff_isTypeII_and_norm_eq_one]
  refine ⟨(typeII_sum_adj_iff hsym hE hw).mpr hsum, fun x y ↦ ?_⟩
  obtain ⟨i, _, hval⟩ := sum_smul_apply_of_unique hsym.isAssociationScheme w x y
  rw [hval, hnorm i]

/-- If `w : I → ℂ` satisfies the Bose–Mesner Type-II sum equations, has real pairwise-ratio sums,
and satisfies `-2 < (pairRatioSum w a b).re < 2` for some `a ≠ b`, then a nonzero scalar multiple
`c • ∑ i, w i • A i` is a complex Hadamard matrix. -/
theorem exists_smul_isHadamard_of_typeII_sum_adj {X I J : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {w : I → ℂ} (hw : ∀ i, w i ≠ 0)
    (hsum : ∀ k ≠ j₀,
      (∑ i : I, ∑ j : I with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
        (∑ i : I, firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) = 0)
    (him : ∀ i j, i ≠ j → (pairRatioSum w i j).im = 0)
    (hre : ∃ a b : I, a ≠ b ∧ -2 < (pairRatioSum w a b).re ∧ (pairRatioSum w a b).re < 2) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • ∑ i : I, w i • A i).IsHadamard := by
  obtain ⟨a, b, hab, hre_ab⟩ := hre
  have hnorm_eq := norm_eq_of_pairRatioSum hab (fun i j _ ↦ ⟨hw i, add_comm _ _⟩) him hre_ab
  refine ⟨(w i₀)⁻¹, inv_ne_zero (hw i₀), ?_⟩
  rw [Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ smul_smul (w i₀)⁻¹ (w i) (A i)]
  refine isHadamard_of_typeII_sum_adj_of_norm_eq_one hsym hE (fun i ↦ ?_) (fun k hk ↦ ?_)
  · rw [norm_mul, norm_inv, hnorm_eq i i₀, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw i₀))]
  · simp_rw [pairRatioSum_smul (inv_ne_zero (hw i₀))]; exact hsum k hk

end IsSymmAssociationScheme.IsPrimitiveIdempotentBasis

end BoseMesnerTypeII

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

namespace Matrix

section Witnesses

open AssociationScheme

private lemma sum_lt_fin_two (f : Fin 2 → Fin 2 → ℂ) :
    (∑ i : Fin 2, ∑ j : Fin 2 with i < j, f i j) = f 0 1 := by
  simp [Fin.sum_univ_two, Finset.sum_filter]

/-- Non-Kronecker generalized tensor product witness: taking `A _ = H₂` and two distinct
`2 × 2` complex Hadamard matrices `B 0 = H₂` and `B 1 = [[1, i], [1, -i]]` yields an order-`4`
complex Hadamard matrix. -/
theorem isHadamard_genTensorProd_finTwo_witness :
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then Complex.I else -Complex.I
    (genTensorProd (fun _ : Fin 2 ↦ H₂)
      (fun j : Fin 2 ↦ if j = 0 then H₂ else B₁)).IsHadamard := by
  intro H₂ B₁
  have hH2 : H₂.IsHadamard := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [H₂, Unitary.mem_iff], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB1 : B₁.IsHadamard := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₁, Unitary.mem_iff], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [B₁, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;> norm_num
  exact IsHadamard.genTensorProd (fun _ ↦ hH2) fun j ↦ by fin_cases j <;> simp [hH2, hB1]

/-- Positive Bose–Mesner Hadamard witness on `completeSchemeAdj (Fin 4)`:
`completeSchemeAdj (Fin 4) 0 - completeSchemeAdj (Fin 4) 1` is a Hadamard matrix via
`isHadamard_of_typeII_sum_adj_of_norm_eq_one`. -/
theorem isHadamard_completeSchemeAdj_finFour_witness :
    (∑ i : Fin 2, (![1, -1] : Fin 2 → ℂ) i • completeSchemeAdj (Fin 4) i).IsHadamard := by
  obtain ⟨_, _, h10, h11⟩ := firstEigenmatrix_completeScheme (Fin 4)
  refine
    IsSymmAssociationScheme.IsPrimitiveIdempotentBasis.isHadamard_of_typeII_sum_adj_of_norm_eq_one
      (isSymmAssociationScheme_completeSchemeAdj (Fin 4))
      (isPrimitiveIdempotentBasis_completeSchemeIdempotent (Fin 4))
      (fun i ↦ by fin_cases i <;> simp) fun k hk ↦ ?_
  have hk1 : k = 1 := by fin_cases k <;> simp_all
  rw [hk1, sum_lt_fin_two, Fin.sum_univ_two, h10, h11, pairRatioSum_apply]; norm_num

/-- Non-unimodular Bose–Mesner witness on `completeSchemeAdj (Fin 2)`: `w = ![2, 2 * I]`
satisfies the Type-II sum equations and `(pairRatioSum w 0 1) = 0 ∈ (-2, 2)`, producing a
nonzero scalar multiple that is a complex Hadamard matrix. -/
theorem exists_smul_isHadamard_completeSchemeAdj_finTwo_witness :
    ∃ c : ℂ, c ≠ 0 ∧
      (c • ∑ i : Fin 2, (![2, 2 * Complex.I] : Fin 2 → ℂ) i •
        completeSchemeAdj (Fin 2) i).IsHadamard := by
  obtain ⟨_, _, h10, h11⟩ := firstEigenmatrix_completeScheme (Fin 2)
  let w : Fin 2 → ℂ := ![2, 2 * Complex.I]
  have hpr01 : pairRatioSum w 0 1 = 0 := by
    rw [pairRatioSum_apply]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
  refine
    IsSymmAssociationScheme.IsPrimitiveIdempotentBasis.exists_smul_isHadamard_of_typeII_sum_adj
      (isSymmAssociationScheme_completeSchemeAdj (Fin 2))
      (isPrimitiveIdempotentBasis_completeSchemeIdempotent (Fin 2))
      (fun i ↦ by fin_cases i <;> simp [Complex.I_ne_zero]) ?_ ?_ ⟨0, 1, by decide, ?_⟩
  · intro k hk; have hk1 : k = 1 := by fin_cases k <;> simp_all
    rw [hk1, sum_lt_fin_two, Fin.sum_univ_two, h10, h11]
    rw [show pairRatioSum (![2, 2 * Complex.I] : Fin 2 → ℂ) 0 1 = 0 from hpr01]; norm_num
  · intro i j hij
    rcases (by fin_cases i <;> fin_cases j <;> simp_all :
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (pairRatioSum w 0 1).im = 0; rw [hpr01]; simp
    · change (pairRatioSum w 1 0).im = 0; rw [pairRatioSum_comm, hpr01]; simp
  · change -2 < (pairRatioSum w 0 1).re ∧ (pairRatioSum w 0 1).re < 2; rw [hpr01]; norm_num

/-- Sharpness witness: on `completeSchemeAdj (Fin 3)`, `w = ![1, -1]` fails the Type-II sum
condition at `k = 1`, so `completeSchemeAdj (Fin 3) 0 - completeSchemeAdj (Fin 3) 1` is not
Type-II. -/
theorem not_isTypeII_completeSchemeAdj_finThree_witness :
    ¬ (∑ i : Fin 2, (![1, -1] : Fin 2 → ℂ) i • completeSchemeAdj (Fin 3) i).IsTypeII := by
  obtain ⟨_, _, h10, h11⟩ := firstEigenmatrix_completeScheme (Fin 3)
  rw [IsSymmAssociationScheme.IsPrimitiveIdempotentBasis.typeII_sum_adj_iff
    (isSymmAssociationScheme_completeSchemeAdj (Fin 3))
    (isPrimitiveIdempotentBasis_completeSchemeIdempotent (Fin 3))
    (fun i ↦ by fin_cases i <;> norm_num)]
  intro h; have h1 := h 1 (by decide)
  rw [sum_lt_fin_two, Fin.sum_univ_two, h10, h11, pairRatioSum_apply] at h1; norm_num at h1

end Witnesses

end Matrix
