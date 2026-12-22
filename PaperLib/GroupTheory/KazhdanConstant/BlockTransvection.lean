module

public import PaperLib.GroupTheory.KazhdanConstant.MatrixRingGeneration
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/-!
# Steinberg Block-Transvections and Bounded Word Length in Products of `SL(3r, 𝔽₂)`

Bounded block-transvection generation and uniform elementary word-length (`≤ 33`) for finite
products of special linear groups `SL(Fin 3 × Fin r, ZMod 2)` (`M. Kassabov`, *Inventiones
Mathematicae* 170 (2007), 297–354):

1. Off-diagonal `r × r` block-transvections `Matrix.singleBlockTransvection` and
   `Matrix.blockTransvection` satisfy additivity and the Steinberg commutator identity
   `⁅blockTransvection α γ hαγ X, blockTransvection γ β hγβ Y⁆ = blockTransvection α β hαβ (X * Y)`.
2. Combining the Steinberg relation with `MatrixRingGeneration` shows that
   `Matrix.elementaryBlockTransvectionSet C` (`≤ 24` elements) generates all
   block-transvections.
3. Three-involution factorization (`Matrix.exists_three_involutions_mul_eq`), `4`-factor diagonal
   involution commutators, and `3 × 3` kernel-shrinking block Gaussian elimination express every
   element of `ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)` as a product of `≤ 33`
   elements of `Matrix.blockTransvectionSet ι r`.

## Main declarations

* `Matrix.singleBlockTransvectionMatrix`, `Matrix.det_singleBlockTransvectionMatrix`,
  `Matrix.singleBlockTransvection`, `Matrix.blockTransvection`: off-diagonal block-transvections.
* `Matrix.blockTransvection_add`, `Matrix.commutatorElement_blockTransvection`: additivity and
  Steinberg block-commutator identity.
* `Matrix.elementaryBlockTransvectionSet`, `Matrix.blockTransvectionSet`,
  `Matrix.subgroup_closure_elementaryBlockTransvectionSet_eq`: `≤ 24`-element root generation.
* `Matrix.exists_list_blockTransvection_prod_eq`, `Matrix.blockTransvectionSet_pow_thirty_three`,
  `Matrix.exists_bounded_blockTransvection_word_length`,
  `Matrix.subgroup_closure_elementaryBlockTransvectionSet_eq_top`: uniform word length `≤ 33` and
  full group generation.

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement

universe u

namespace Matrix

/-! ### 1. Three-by-three block representation and off-diagonal block-transvections -/

private lemma fin3_cases (α : Fin 3) : α = 0 ∨ α = 1 ∨ α = 2 :=
  (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) α

private abbrev toMat {r : ℕ} (M : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2) :=
  (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2))

private lemma sl_ext {n : Type*} [DecidableEq n] [Fintype n]
    {A B : Matrix.SpecialLinearGroup n (ZMod 2)}
    (h : (A : Matrix n n (ZMod 2)) = (B : Matrix n n (ZMod 2))) :
    A = B :=
  Matrix.SpecialLinearGroup.ext A B fun i j ↦ congrFun (congrFun h i) j

private lemma zmod2_add_self {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x : A) :
    x + x = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h11, zero_smul]

private lemma zmod2_neg_eq_self {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x : A) :
    -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact zmod2_add_self x

private lemma zmod2_two_zsmul {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x : A) :
    (2 : ℤ) • x = 0 := by
  have h2 : (2 : ℤ) = 1 + 1 := rfl
  rw [h2, add_zsmul, one_zsmul, zmod2_add_self]

private lemma zmod2_three_zsmul {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (x : A) :
    (3 : ℤ) • x = x := by
  have h3 : (3 : ℤ) = 2 + 1 := rfl
  rw [h3, add_zsmul, zmod2_two_zsmul, zero_add, one_zsmul]

private def getBlock {r : ℕ} (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2))
    (α β : Fin 3) : Matrix (Fin r) (Fin r) (ZMod 2) :=
  Matrix.of fun u v ↦ M (α, u) (β, v)

private lemma getBlock_ext {r : ℕ}
    {M N : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)}
    (h : ∀ α β : Fin 3, getBlock M α β = getBlock N α β) :
    M = N := by
  ext ⟨α, u⟩ ⟨β, v⟩
  exact congrFun (congrFun (h α β) u) v

private lemma getBlock_add {r : ℕ}
    (M N : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (α β : Fin 3) :
    getBlock (M + N) α β = getBlock M α β + getBlock N α β := by
  ext u v
  rfl

private lemma getBlock_one {r : ℕ} (α β : Fin 3) :
    getBlock (1 : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) α β =
      if α = β then 1 else 0 := by
  ext u v
  simp only [getBlock, of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [true_and, ↓reduceIte, Matrix.one_apply]
  · simp only [hαβ, false_and, ↓reduceIte, Matrix.zero_apply]

private lemma getBlock_mul {r : ℕ}
    (M N : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (α γ : Fin 3) :
    getBlock (M * N) α γ =
      ∑ β : Fin 3, getBlock M α β * getBlock N β γ := by
  ext u w
  simp only [getBlock, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private def rawOffDiag {r : ℕ} (α β : Fin 3) (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2) :=
  Matrix.of fun p q ↦ if p.1 = α ∧ q.1 = β then A p.2 q.2 else 0

private lemma getBlock_rawOffDiag {r : ℕ} (α β γ δ : Fin 3)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    getBlock (rawOffDiag α β A) γ δ = if γ = α ∧ δ = β then A else 0 := by
  ext u v
  simp only [getBlock, rawOffDiag, of_apply]
  by_cases h : γ = α ∧ δ = β
  · simp only [h, and_self, ↓reduceIte]
  · simp only [h, ↓reduceIte, Matrix.zero_apply]

private lemma rawOffDiag_zero {r : ℕ} (α β : Fin 3) :
    rawOffDiag α β (0 : Matrix (Fin r) (Fin r) (ZMod 2)) = 0 := by
  ext p q
  simp only [rawOffDiag, of_apply, Matrix.zero_apply, ite_self]

private lemma rawOffDiag_add {r : ℕ} (α β : Fin 3)
    (A B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    rawOffDiag α β (A + B) = rawOffDiag α β A + rawOffDiag α β B := by
  ext p q
  simp only [rawOffDiag, of_apply, Matrix.add_apply]
  by_cases h : p.1 = α ∧ q.1 = β
  · simp only [h, and_self, ↓reduceIte]
  · simp only [h, ↓reduceIte, add_zero]

private lemma rawOffDiag_mul_rawOffDiag {r : ℕ} (α β γ δ : Fin 3)
    (A B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    rawOffDiag α β A * rawOffDiag γ δ B =
      if β = γ then rawOffDiag α δ (A * B) else 0 := by
  apply getBlock_ext
  intro μ ν
  rw [getBlock_mul, Finset.sum_eq_single β]
  · rw [getBlock_rawOffDiag, getBlock_rawOffDiag]
    by_cases hβγ : β = γ
    · subst hβγ
      simp only [↓reduceIte, and_true, getBlock_rawOffDiag]
      by_cases hμ : μ = α
      · subst hμ
        by_cases hν : ν = δ
        · subst hν
          simp only [and_self, ↓reduceIte]
        · simp only [hν, and_false, ↓reduceIte, mul_zero]
      · simp only [hμ, false_and, ↓reduceIte, zero_mul]
    · simp only [hβγ, ↓reduceIte, and_true, false_and, mul_zero]
      rfl
  · intro κ _ hκβ
    rw [getBlock_rawOffDiag]
    have hβκ : κ ≠ β := hκβ
    simp only [hβκ, and_false, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ β))

private lemma one_add_rawOffDiag_mul_same {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    (1 + rawOffDiag α β A) * (1 + rawOffDiag α β B) = 1 + rawOffDiag α β (A + B) := by
  rw [rawOffDiag_add, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
    rawOffDiag_mul_rawOffDiag]
  have hβα : β ≠ α := Ne.symm hαβ
  simp only [hβα, ↓reduceIte, add_zero, add_assoc]

/-- Underlying `3 × 3` block matrix of a single-factor off-diagonal block-transvection. -/
def singleBlockTransvectionMatrix {r : ℕ} (α β : Fin 3)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2) :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) p.2 q.2 else 0) +
      (if p.1 = α ∧ q.1 = β then A p.2 q.2 else 0)

@[simp]
theorem singleBlockTransvectionMatrix_apply {r : ℕ} (α β : Fin 3)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) (p q : Fin 3 × Fin r) :
    singleBlockTransvectionMatrix α β A p q =
      (if p.1 = q.1 then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) p.2 q.2 else 0) +
        (if p.1 = α ∧ q.1 = β then A p.2 q.2 else 0) :=
  rfl

private lemma singleBlockTransvectionMatrix_eq_one_add {r : ℕ} (α β : Fin 3)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    singleBlockTransvectionMatrix α β A = 1 + rawOffDiag α β A := by
  ext ⟨γ, u⟩ ⟨δ, v⟩
  simp only [singleBlockTransvectionMatrix, rawOffDiag, of_apply, Matrix.add_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hγδ : γ = δ
  · subst hγδ
    simp only [true_and, ↓reduceIte]
  · simp only [hγδ, false_and, ↓reduceIte]

/-- Determinant identity `det (singleBlockTransvectionMatrix α β A) = 1` when `α ≠ β`. -/
theorem det_singleBlockTransvectionMatrix {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    (singleBlockTransvectionMatrix α β A).det = 1 := by
  have hupper : ∀ (γ δ : Fin 3), γ < δ →
      ∀ B : Matrix (Fin r) (Fin r) (ZMod 2), (singleBlockTransvectionMatrix γ δ B).det = 1 := by
    intro γ δ hlt B
    have hbt : (singleBlockTransvectionMatrix γ δ B).BlockTriangular Prod.fst := by
      intro p q hpq
      simp only [singleBlockTransvectionMatrix, of_apply]
      have hne : p.1 ≠ q.1 := ne_of_gt hpq
      have hn : ¬ (p.1 = γ ∧ q.1 = δ) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ (hlt.trans hpq)
      simp only [hne, hn, ↓reduceIte, add_zero]
    rw [hbt.det]
    apply Finset.prod_eq_one
    intro c _
    have hsq : (singleBlockTransvectionMatrix γ δ B).toSquareBlock Prod.fst c = 1 := by
      ext x y
      change singleBlockTransvectionMatrix γ δ B x.val y.val =
        (1 : Matrix {p : Fin 3 × Fin r // p.1 = c} {p : Fin 3 × Fin r // p.1 = c} (ZMod 2)) x y
      have hxy1 : x.val.1 = y.val.1 := x.property.trans y.property.symm
      have hcd : ¬ (y.val.1 = γ ∧ y.val.1 = δ) := by
        rintro ⟨h1, h2⟩
        exact (ne_of_lt hlt) (h1.symm.trans h2)
      simp only [singleBlockTransvectionMatrix_apply, hxy1, ↓reduceIte, hcd, add_zero,
        Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
      · have hne2 : x.val.2 ≠ y.val.2 := fun h2 ↦ hxy (Subtype.ext (Prod.ext hxy1 h2))
        simp only [hxy, hne2, ↓reduceIte]
    rw [hsq, Matrix.det_one]
  rcases lt_or_gt_of_ne hαβ with hlt | hgt
  · exact hupper α β hlt A
  · rw [← Matrix.det_transpose]
    have htr : (singleBlockTransvectionMatrix α β A)ᵀ = singleBlockTransvectionMatrix β α Aᵀ := by
      ext ⟨γ, u⟩ ⟨δ, v⟩
      simp only [transpose_apply, singleBlockTransvectionMatrix_apply]
      have h1 :
          (if δ = γ then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) v u else 0) =
            (if γ = δ then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) u v else 0) := by
        by_cases hγδ : γ = δ
        · subst hγδ
          simp only [↓reduceIte, Matrix.one_apply]
          by_cases huv : u = v
          · subst huv
            simp only [↓reduceIte]
          · have hvu : v ≠ u := Ne.symm huv
            simp only [huv, hvu, ↓reduceIte]
        · have hδγ : δ ≠ γ := Ne.symm hγδ
          simp only [hγδ, hδγ, ↓reduceIte]
      have h2 :
          (if δ = α ∧ γ = β then A v u else 0) =
            (if γ = β ∧ δ = α then A v u else 0) := by
        by_cases h : γ = β ∧ δ = α
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
        · have h' : ¬ (δ = α ∧ γ = β) := fun ⟨ha, hb⟩ ↦ h ⟨hb, ha⟩
          simp only [h, h', ↓reduceIte]
      rw [h1, h2]
    rw [htr]
    exact hupper β α hgt Aᵀ

/-- Off-diagonal `r × r` block-transvection in
`Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)` placing `A` in block `(α, β)` (`α ≠ β`) and
`1` on all three diagonal blocks. -/
def singleBlockTransvection {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2) :=
  ⟨singleBlockTransvectionMatrix α β A, det_singleBlockTransvectionMatrix α β hαβ A⟩

private lemma coe_singleBlockTransvection {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    (singleBlockTransvection α β hαβ A :
      Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) =
      1 + rawOffDiag α β A :=
  singleBlockTransvectionMatrix_eq_one_add α β A

@[simp]
theorem coe_singleBlockTransvection_apply {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) (p q : Fin 3 × Fin r) :
    (singleBlockTransvection α β hαβ A :
      Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) p q =
      (if p.1 = q.1 then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) p.2 q.2 else 0) +
        (if p.1 = α ∧ q.1 = β then A p.2 q.2 else 0) :=
  rfl

/-- Coordinatewise `r × r` block-transvection in
`ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)` associated to `α ≠ β` in `Fin 3` and
`X : ι → Matrix (Fin r) (Fin r) (ZMod 2)`. -/
def blockTransvection {ι : Type*} {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2) :=
  fun i ↦ singleBlockTransvection α β hαβ (X i)

/-- Definitional unfolding of `Matrix.blockTransvection`. -/
theorem blockTransvection_def {ι : Type*} {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    blockTransvection α β hαβ X = fun i ↦ singleBlockTransvection α β hαβ (X i) :=
  rfl

@[simp]
theorem blockTransvection_apply {ι : Type*} {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)) (i : ι) :
    blockTransvection α β hαβ X i = singleBlockTransvection α β hαβ (X i) :=
  rfl

@[simp]
theorem singleBlockTransvection_zero {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β) :
    singleBlockTransvection α β hαβ (0 : Matrix (Fin r) (Fin r) (ZMod 2)) = 1 := by
  apply sl_ext
  rw [coe_singleBlockTransvection, Matrix.SpecialLinearGroup.coe_one, rawOffDiag_zero, add_zero]

@[simp]
theorem blockTransvection_zero {ι : Type*} {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β) :
    blockTransvection α β hαβ (0 : ι → Matrix (Fin r) (Fin r) (ZMod 2)) = 1 := by
  ext i : 1
  rw [blockTransvection_apply, Pi.zero_apply, singleBlockTransvection_zero, Pi.one_apply]

theorem singleBlockTransvection_add {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    singleBlockTransvection α β hαβ (A + B) =
      singleBlockTransvection α β hαβ A * singleBlockTransvection α β hαβ B := by
  apply sl_ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_singleBlockTransvection,
    coe_singleBlockTransvection, coe_singleBlockTransvection,
    one_add_rawOffDiag_mul_same α β hαβ A B]

/-- **Additivity of block-transvections.** -/
theorem blockTransvection_add {ι : Type*} {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X Y : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    blockTransvection α β hαβ (X + Y) =
      blockTransvection α β hαβ X * blockTransvection α β hαβ Y := by
  ext i : 1
  exact singleBlockTransvection_add α β hαβ (X i) (Y i)

@[simp]
theorem singleBlockTransvection_inv {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (A : Matrix (Fin r) (Fin r) (ZMod 2)) :
    (singleBlockTransvection α β hαβ A)⁻¹ = singleBlockTransvection α β hαβ A := by
  apply mul_left_cancel (a := singleBlockTransvection α β hαβ A)
  rw [mul_inv_cancel, ← singleBlockTransvection_add, zmod2_add_self, singleBlockTransvection_zero]

@[simp]
theorem blockTransvection_inv {ι : Type*} {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    (blockTransvection α β hαβ X)⁻¹ = blockTransvection α β hαβ X := by
  ext i : 1
  exact singleBlockTransvection_inv α β hαβ (X i)

/-- **Steinberg block-commutator identity (single factor).** For pairwise distinct indices
`α, γ, β : Fin 3`, the group commutator of `singleBlockTransvection α γ hαγ A` and
`singleBlockTransvection γ β hγβ B` equals `singleBlockTransvection α β hαβ (A * B)`. -/
theorem commutatorElement_singleBlockTransvection {r : ℕ} (α γ β : Fin 3)
    (hαγ : α ≠ γ) (hγβ : γ ≠ β) (hαβ : α ≠ β)
    (A B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    ⁅singleBlockTransvection α γ hαγ A, singleBlockTransvection γ β hγβ B⁆ =
      singleBlockTransvection α β hαβ (A * B) := by
  rw [commutatorElement_def, singleBlockTransvection_inv, singleBlockTransvection_inv]
  apply sl_ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_singleBlockTransvection]
  rw [mul_assoc ((1 + rawOffDiag α γ A) * (1 + rawOffDiag γ β B))]
  have hhalf :
      (1 + rawOffDiag α γ A) * (1 + rawOffDiag γ β B) =
        1 + rawOffDiag α γ A + rawOffDiag γ β B + rawOffDiag α β (A * B) := by
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, rawOffDiag_mul_rawOffDiag]
    simp only [↓reduceIte, add_assoc]
  rw [hhalf]
  have hγα : γ ≠ α := Ne.symm hαγ
  have hβα : β ≠ α := Ne.symm hαβ
  have hβγ : β ≠ γ := Ne.symm hγβ
  simp only [mul_add, add_mul, one_mul, mul_one, rawOffDiag_mul_rawOffDiag, hγα, hβα, hβγ,
    ↓reduceIte, add_zero]
  abel_nf
  rw [zmod2_two_zsmul, zmod2_two_zsmul, zmod2_three_zsmul, zero_add, zero_add]

/-- **Steinberg block-commutator identity.** For pairwise distinct `α, γ, β : Fin 3` and any
`X, Y : ι → Matrix (Fin r) (Fin r) (ZMod 2)`, the group commutator of `blockTransvection α γ hαγ X`
and `blockTransvection γ β hγβ Y` equals `blockTransvection α β hαβ (X * Y)`. -/
theorem commutatorElement_blockTransvection {ι : Type*} {r : ℕ} (α γ β : Fin 3)
    (hαγ : α ≠ γ) (hγβ : γ ≠ β) (hαβ : α ≠ β)
    (X Y : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    ⁅blockTransvection α γ hαγ X, blockTransvection γ β hγβ Y⁆ =
      blockTransvection α β hαβ (X * Y) := by
  ext i : 1
  exact commutatorElement_singleBlockTransvection α γ β hαγ hγβ hαβ (X i) (Y i)

/-! ### 2. Generation of all block-transvections from the `≤ 24` elementary ones -/

/-- The `≤ 24` elementary block-transvections `{blockTransvection α β hαβ g}` where `α ≠ β` in
`Fin 3` and `g ∈ {1, shiftMat ι r, unitZeroMat ι r, sepMat C}`. -/
def elementaryBlockTransvectionSet {ι : Type*} {r : ℕ}
    (C : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    Set (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :=
  {x | ∃ (α β : Fin 3) (hαβ : α ≠ β) (g : ι → Matrix (Fin r) (Fin r) (ZMod 2)),
    g ∈ ({1, shiftMat ι r, unitZeroMat ι r, sepMat C} : Set _) ∧
      x = blockTransvection α β hαβ g}

@[simp]
theorem mem_elementaryBlockTransvectionSet {ι : Type*} {r : ℕ}
    (C : ι → Matrix (Fin r) (Fin r) (ZMod 2))
    (x : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    x ∈ elementaryBlockTransvectionSet C ↔
      ∃ (α β : Fin 3) (hαβ : α ≠ β) (g : ι → Matrix (Fin r) (Fin r) (ZMod 2)),
        g ∈ ({1, shiftMat ι r, unitZeroMat ι r, sepMat C} : Set _) ∧
          x = blockTransvection α β hαβ g :=
  Iff.rfl

/-- The union of all `6` off-diagonal `r × r` block-transvection subgroups inside
`ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)`. -/
def blockTransvectionSet (ι : Type*) (r : ℕ) :
    Set (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :=
  {x | ∃ (α β : Fin 3) (hαβ : α ≠ β) (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)),
    x = blockTransvection α β hαβ X}

@[simp]
theorem mem_blockTransvectionSet {ι : Type*} {r : ℕ}
    (x : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    x ∈ blockTransvectionSet ι r ↔
      ∃ (α β : Fin 3) (hαβ : α ≠ β) (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)),
        x = blockTransvection α β hαβ X :=
  Iff.rfl

/-- Cardinality bound: `Matrix.elementaryBlockTransvectionSet C` has at most `24` elements. -/
theorem ncard_elementaryBlockTransvectionSet_le {ι : Type*} {r : ℕ}
    (C : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    (elementaryBlockTransvectionSet C).ncard ≤ 24 := by
  classical
  let offPairs : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2} := Finset.univ
  let gens : Finset (ι → Matrix (Fin r) (Fin r) (ZMod 2)) :=
    {1, shiftMat ι r, unitZeroMat ι r, sepMat C}
  let img : Finset (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :=
    (offPairs ×ˢ gens).image fun q ↦ blockTransvection q.1.val.1 q.1.val.2 q.1.property q.2
  have hsub : elementaryBlockTransvectionSet C ⊆ (img : Set _) := by
    rintro x ⟨α, β, hαβ, g, hg, rfl⟩
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨(⟨(α, β), hαβ⟩, g), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [gens, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hg
  have hcard_pairs : offPairs.card = 6 := by decide
  have hcard_gens : gens.card ≤ 4 := by
    calc
      gens.card ≤ ({shiftMat ι r, unitZeroMat ι r, sepMat C} : Finset _).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({unitZeroMat ι r, sepMat C} : Finset _).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({sepMat C} : Finset _).card + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp only [Finset.card_singleton]
  have hmul_le : offPairs.card * gens.card ≤ 24 := by
    rw [hcard_pairs]
    omega
  calc
    (elementaryBlockTransvectionSet C).ncard ≤ (img : Set _).ncard :=
      Set.ncard_le_ncard hsub img.finite_toSet
    _ = img.card := Set.ncard_coe_finset img
    _ ≤ (offPairs ×ˢ gens).card := Finset.card_image_le
    _ = offPairs.card * gens.card := Finset.card_product offPairs gens
    _ ≤ 24 := hmul_le

private lemma exists_third_fin3 (α β : Fin 3) (hαβ : α ≠ β) :
    ∃ γ : Fin 3, α ≠ γ ∧ γ ≠ β :=
  (by decide : ∀ μ ν : Fin 3, μ ≠ ν → ∃ γ : Fin 3, μ ≠ γ ∧ γ ≠ ν) α β hαβ

/-- **Twenty-four-generator closure for arbitrary block-transvections.** Whenever `C` is injective
on a finite index type `ι`, every block-transvection `blockTransvection α β hαβ X` lies in the
subgroup generated by `Matrix.elementaryBlockTransvectionSet C`. -/
theorem blockTransvection_mem_closure_elementary {ι : Type*} [Finite ι] {r : ℕ}
    {C : ι → Matrix (Fin r) (Fin r) (ZMod 2)} (hC : Function.Injective C)
    (α β : Fin 3) (hαβ : α ≠ β) (X : ι → Matrix (Fin r) (Fin r) (ZMod 2)) :
    blockTransvection α β hαβ X ∈ Subgroup.closure (elementaryBlockTransvectionSet C) := by
  let H := Subgroup.closure (elementaryBlockTransvectionSet C)
  let K : Subring (ι → Matrix (Fin r) (Fin r) (ZMod 2)) :=
    { carrier := {Y | ∀ (μ ν : Fin 3) (hμν : μ ≠ ν), blockTransvection μ ν hμν Y ∈ H}
      mul_mem' := fun {Y Z} hY hZ μ ν hμν ↦ by
        obtain ⟨γ, hμγ, hγν⟩ := exists_third_fin3 μ ν hμν
        rw [← commutatorElement_blockTransvection μ γ ν hμγ hγν hμν Y Z, commutatorElement_def]
        exact H.mul_mem (H.mul_mem (H.mul_mem (hY μ γ hμγ) (hZ γ ν hγν))
          (H.inv_mem (hY μ γ hμγ))) (H.inv_mem (hZ γ ν hγν))
      one_mem' := fun μ ν hμν ↦
        Subgroup.subset_closure ⟨μ, ν, hμν, 1, by simp only [Set.mem_insert_iff, true_or], rfl⟩
      add_mem' := fun {Y Z} hY hZ μ ν hμν ↦ by
        rw [blockTransvection_add]
        exact H.mul_mem (hY μ ν hμν) (hZ μ ν hμν)
      zero_mem' := fun μ ν hμν ↦ by
        rw [blockTransvection_zero]
        exact H.one_mem
      neg_mem' := fun {Y} hY μ ν hμν ↦ by
        rw [zmod2_neg_eq_self]
        exact hY μ ν hμν }
  have hle : Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} ≤ K := by
    rw [Subring.closure_le]
    intro g hg μ ν hμν
    exact Subgroup.subset_closure ⟨μ, ν, hμν, g, hg, rfl⟩
  have hX_top : X ∈ Subring.closure {1, shiftMat ι r, unitZeroMat ι r, sepMat C} := by
    rw [subring_closure_shiftMat_unitZeroMat_sepMat hC]
    trivial
  exact hle hX_top α β hαβ

/-- The subgroup generated by `Matrix.elementaryBlockTransvectionSet C` coincides with the subgroup
generated by all block-transvections `Matrix.blockTransvectionSet ι r`. -/
theorem subgroup_closure_elementaryBlockTransvectionSet_eq {ι : Type*} [Finite ι] {r : ℕ}
    {C : ι → Matrix (Fin r) (Fin r) (ZMod 2)} (hC : Function.Injective C) :
    Subgroup.closure (elementaryBlockTransvectionSet C) =
      Subgroup.closure (blockTransvectionSet ι r) := by
  apply le_antisymm
  · apply Subgroup.closure_mono
    rintro x ⟨α, β, hαβ, g, _, rfl⟩
    exact ⟨α, β, hαβ, g, rfl⟩
  · rw [Subgroup.closure_le]
    rintro x ⟨α, β, hαβ, X, rfl⟩
    exact blockTransvection_mem_closure_elementary hC α β hαβ X

/-! ### 3. Diagonal block operations and four-factor involution commutator -/

private def diagBlockMat {r : ℕ} (A₀ A₁ A₂ : Matrix (Fin r) (Fin r) (ZMod 2)) :
    Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2) :=
  Matrix.of fun p q ↦
    if p.1 = 0 ∧ q.1 = 0 then A₀ p.2 q.2
    else if p.1 = 1 ∧ q.1 = 1 then A₁ p.2 q.2
    else if p.1 = 2 ∧ q.1 = 2 then A₂ p.2 q.2
    else 0

private lemma getBlock_diagBlockMat {r : ℕ}
    (A₀ A₁ A₂ : Matrix (Fin r) (Fin r) (ZMod 2)) (α β : Fin 3) :
    getBlock (diagBlockMat A₀ A₁ A₂) α β =
      if α = 0 ∧ β = 0 then A₀
      else if α = 1 ∧ β = 1 then A₁
      else if α = 2 ∧ β = 2 then A₂
      else 0 := by
  split_ifs with h0 h1 h2
  · ext u v
    simp only [getBlock, diagBlockMat, of_apply, h0.1, h0.2, and_self, ↓reduceIte]
  · ext u v
    simp only [getBlock, diagBlockMat, of_apply, h1.1, h1.2, Fin.isValue, Fin.reduceEq, and_self,
      ↓reduceIte]
  · ext u v
    simp only [getBlock, diagBlockMat, of_apply, h2.1, h2.2, Fin.isValue, Fin.reduceEq, and_self,
      ↓reduceIte]
  · ext u v
    simp only [getBlock, diagBlockMat, of_apply, h0, h1, h2, ↓reduceIte, Matrix.zero_apply]

private lemma getBlock_diagBlockMat_mul {r : ℕ}
    (A₀ A₁ A₂ : Matrix (Fin r) (Fin r) (ZMod 2))
    (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (α γ : Fin 3) :
    getBlock (diagBlockMat A₀ A₁ A₂ * M) α γ =
      if α = 0 then A₀ * getBlock M 0 γ
      else if α = 1 then A₁ * getBlock M 1 γ
      else A₂ * getBlock M 2 γ := by
  rw [getBlock_mul, Fin.sum_univ_three]
  simp only [getBlock_diagBlockMat, Fin.isValue]
  rcases fin3_cases α with rfl | rfl | rfl
  · simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, and_self, ↓reduceIte, zero_mul,
      add_zero]
  · simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, and_self, ↓reduceIte, zero_mul,
      zero_add, add_zero]
  · simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, and_self, ↓reduceIte, zero_mul,
      zero_add]

private lemma diagBlockMat_mul {r : ℕ}
    (A₀ A₁ A₂ B₀ B₁ B₂ : Matrix (Fin r) (Fin r) (ZMod 2)) :
    diagBlockMat A₀ A₁ A₂ * diagBlockMat B₀ B₁ B₂ =
      diagBlockMat (A₀ * B₀) (A₁ * B₁) (A₂ * B₂) := by
  apply getBlock_ext
  intro α γ
  rw [getBlock_diagBlockMat_mul, getBlock_diagBlockMat, getBlock_diagBlockMat,
    getBlock_diagBlockMat, getBlock_diagBlockMat]
  by_cases hαγ : α = γ
  · subst hαγ
    rcases fin3_cases α with rfl | rfl | rfl
    · simp only [Fin.isValue, and_self, ↓reduceIte]
    · simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
    · simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
  · have hγα : γ ≠ α := Ne.symm hαγ
    rcases fin3_cases α with rfl | rfl | rfl
    · simp only [Fin.isValue, Fin.reduceEq, hγα, and_false, false_and, ↓reduceIte, mul_zero]
    · simp only [Fin.isValue, Fin.reduceEq, hγα, false_and, and_false, ↓reduceIte, mul_zero]
    · simp only [Fin.isValue, Fin.reduceEq, hγα, false_and, and_false, ↓reduceIte, mul_zero]

private lemma getBlock_rawOffDiag_mul {r : ℕ} (α β : Fin 3)
    (X : Matrix (Fin r) (Fin r) (ZMod 2))
    (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (μ ν : Fin 3) :
    getBlock (rawOffDiag α β X * M) μ ν = if μ = α then X * getBlock M β ν else 0 := by
  rw [getBlock_mul, Finset.sum_eq_single β]
  · rw [getBlock_rawOffDiag]
    by_cases hμ : μ = α
    · subst hμ
      simp only [and_self, ↓reduceIte]
    · simp only [hμ, false_and, ↓reduceIte, zero_mul]
  · intro κ _ hκβ
    rw [getBlock_rawOffDiag]
    simp only [hκβ, and_false, ↓reduceIte, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ β))

private lemma getBlock_left_transvection {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X : Matrix (Fin r) (Fin r) (ZMod 2))
    (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (μ ν : Fin 3) :
    getBlock ((singleBlockTransvection α β hαβ X : Matrix _ _ (ZMod 2)) * M) μ ν =
      getBlock M μ ν + if μ = α then X * getBlock M β ν else 0 := by
  rw [coe_singleBlockTransvection, add_mul, one_mul, getBlock_add, getBlock_rawOffDiag_mul]

private lemma getBlock_right_transvection {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (X : Matrix (Fin r) (Fin r) (ZMod 2))
    (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (μ ν : Fin 3) :
    getBlock (M * (singleBlockTransvection α β hαβ X : Matrix _ _ (ZMod 2))) μ ν =
      getBlock M μ ν + if ν = β then getBlock M μ α * X else 0 := by
  rw [coe_singleBlockTransvection, mul_add, mul_one, getBlock_add, getBlock_mul,
    Finset.sum_eq_single α]
  · rw [getBlock_rawOffDiag]
    by_cases hν : ν = β
    · subst hν
      simp only [and_self, ↓reduceIte]
    · simp only [hν, and_false, ↓reduceIte, mul_zero]
  · intro κ _ hκα
    rw [getBlock_rawOffDiag]
    simp only [hκα, false_and, ↓reduceIte, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ α))

private lemma orthogonal_rank_commutator {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) (ZMod 2)} (hBA : B * A = 0) :
    ((⁅singleBlockTransvection 2 1 (by decide) A,
      singleBlockTransvection 1 2 (by decide) B⁆ :
        Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
          Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) =
      diagBlockMat 1 1 (1 + A * B) := by
  rw [commutatorElement_def, singleBlockTransvection_inv, singleBlockTransvection_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_singleBlockTransvection]
  have h12 :
      (1 + rawOffDiag 2 1 A) * (1 + rawOffDiag 1 2 B) =
        1 + rawOffDiag 2 1 A + rawOffDiag 1 2 B + rawOffDiag 2 2 (A * B) := by
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, rawOffDiag_mul_rawOffDiag]
    simp only [↓reduceIte, add_assoc]
  rw [mul_assoc ((1 + rawOffDiag 2 1 A) * (1 + rawOffDiag 1 2 B)), h12]
  have hBA0 : rawOffDiag 1 1 (B * A) = 0 := by
    rw [hBA, rawOffDiag_zero]
  have hBAB0 : rawOffDiag 1 2 (B * (A * B)) = 0 := by
    rw [← mul_assoc, hBA, zero_mul, rawOffDiag_zero]
  have h12_ne : (1 : Fin 3) ≠ 2 := by decide
  have h21_ne : (2 : Fin 3) ≠ 1 := by decide
  simp only [mul_add, add_mul, one_mul, mul_one, rawOffDiag_mul_rawOffDiag, ↓reduceIte, h12_ne,
    h21_ne, hBA0, hBAB0, add_zero]
  have hABA : A * B * A = 0 := by
    rw [mul_assoc, hBA, mul_zero]
  have hABAB : A * B * (A * B) = 0 := by
    rw [← mul_assoc (A * B) A B, hABA, zero_mul]
  rw [hABAB, hABA, rawOffDiag_zero, rawOffDiag_zero, add_zero, add_zero]
  have hcancel :
      1 + rawOffDiag 2 1 A + rawOffDiag 1 2 B + rawOffDiag 2 2 (A * B) +
          rawOffDiag 2 1 A + (rawOffDiag 1 2 B + rawOffDiag 2 2 (A * B)) +
          rawOffDiag 2 2 (A * B) =
        1 + rawOffDiag 2 2 (A * B) := by
    abel_nf
    rw [zmod2_two_zsmul, zmod2_two_zsmul, zmod2_three_zsmul, zero_add, zero_add]
  rw [hcancel]
  apply getBlock_ext
  intro α γ
  rw [getBlock_add, getBlock_one, getBlock_rawOffDiag, getBlock_diagBlockMat]
  by_cases hαγ : α = γ
  · subst hαγ
    rcases fin3_cases α with rfl | rfl | rfl
    · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero, and_self]
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, and_self]
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self]
  · have hn2 : ¬ (α = 2 ∧ γ = 2) := fun ⟨h1, h2⟩ ↦ hαγ (h1.trans h2.symm)
    have hn1 : ¬ (α = 1 ∧ γ = 1) := fun ⟨h1, h2⟩ ↦ hαγ (h1.trans h2.symm)
    have hn0 : ¬ (α = 0 ∧ γ = 0) := fun ⟨h1, h2⟩ ↦ hαγ (h1.trans h2.symm)
    simp only [hαγ, hn2, hn1, hn0, ↓reduceIte, add_zero]

/-- Every `r × r` involution `J` (`J * J = 1`) over `ZMod 2` embeds into the `(2, 2)` block of
`SL(Fin 3 × Fin r, ZMod 2)` as a product of `4` off-diagonal block-transvections. -/
theorem exists_four_blockTransvections_diag_of_sq_eq_one {r : ℕ}
    {J : Matrix (Fin r) (Fin r) (ZMod 2)} (hJ : J * J = 1) :
    ∃ A B : Matrix (Fin r) (Fin r) (ZMod 2),
      ((singleBlockTransvection 2 1 (by decide) A *
        singleBlockTransvection 1 2 (by decide) B *
        singleBlockTransvection 2 1 (by decide) A *
        singleBlockTransvection 1 2 (by decide) B :
          Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
            Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) =
      Matrix.of fun p q ↦
        if p.1 = 0 ∧ q.1 = 0 then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) p.2 q.2
        else if p.1 = 1 ∧ q.1 = 1 then (1 : Matrix (Fin r) (Fin r) (ZMod 2)) p.2 q.2
        else if p.1 = 2 ∧ q.1 = 2 then J p.2 q.2
        else 0 := by
  have hM_sq : (J + 1) * (J + 1) = 0 := by
    rw [mul_add, add_mul, add_mul, hJ, mul_one, one_mul, one_mul, ← add_assoc,
      add_assoc 1 J J, zmod2_add_self, add_zero, zmod2_add_self]
  obtain ⟨A, B, hAB, hBA⟩ := exists_mul_eq_and_mul_eq_zero_of_mul_self_eq_zero hM_sq
  refine ⟨A, B, ?_⟩
  have hcomm := orthogonal_rank_commutator hBA
  rw [commutatorElement_def, singleBlockTransvection_inv, singleBlockTransvection_inv] at hcomm
  have hJ_eq : 1 + A * B = J := by
    rw [hAB, add_comm 1 (J + 1), add_assoc, zmod2_add_self, add_zero]
  rw [hJ_eq] at hcomm
  exact hcomm

/-! ### 4. Kernel-shrinking lemma, Whitehead shifts, and `33`-step block reduction -/

private lemma exists_ker_add_mul_eq_inf {r : ℕ} (A B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    ∃ X : Matrix (Fin r) (Fin r) (ZMod 2),
      ∀ v : Fin r → ZMod 2,
        (A + X * B).mulVec v = 0 ↔ A.mulVec v = 0 ∧ B.mulVec v = 0 := by
  let f := A.mulVecLin
  let g := B.mulVecLin
  let Rf := LinearMap.range f
  let Kf := LinearMap.ker f
  let GW := Kf.map g
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl Rf
  obtain ⟨GWc, hGW⟩ := Submodule.exists_isCompl GW
  have hdim_Kf_U : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) Kf := by
    have h1 : Module.finrank (ZMod 2) Rf + Module.finrank (ZMod 2) Kf =
        Module.finrank (ZMod 2) (Fin r → ZMod 2) :=
      LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank (ZMod 2) Rf + Module.finrank (ZMod 2) U =
        Module.finrank (ZMod 2) (Fin r → ZMod 2) :=
      Submodule.finrank_add_eq_of_isCompl hU
    omega
  have hdim_le : Module.finrank (ZMod 2) GW ≤ Module.finrank (ZMod 2) U := by
    rw [hdim_Kf_U]
    exact Submodule.finrank_map_le g Kf
  let bGW := Module.finBasis (ZMod 2) GW
  let bU := Module.finBasis (ZMod 2) U
  let L0 : GW →ₗ[ZMod 2] U := bGW.constr (ZMod 2) fun k ↦ bU (Fin.castLE hdim_le k)
  have hL0_inj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hrepr : ∑ k, bGW.repr x k • bU (Fin.castLE hdim_le k) = 0 := by
      rw [← bGW.sum_repr x] at hx
      simp only [map_sum, map_smul, L0, Module.Basis.constr_basis] at hx
      exact hx
    have hzero_coeff : ∀ k, bGW.repr x k = 0 := by
      intro k
      have hlin := bU.linearIndependent.comp (Fin.castLE hdim_le) (Fin.castLE_injective hdim_le)
      exact Fintype.linearIndependent_iff.mp hlin (bGW.repr x) hrepr k
    rw [← bGW.sum_repr x]
    simp only [hzero_coeff, zero_smul, Finset.sum_const_zero]
  let splitEquiv := Submodule.prodEquivOfIsCompl GW GWc hGW
  let L : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    U.subtype ∘ₗ L0 ∘ₗ LinearMap.fst (ZMod 2) GW GWc ∘ₗ splitEquiv.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' L, fun v ↦ ?_⟩
  constructor
  · intro hv
    have hsum : f v + L (g v) = 0 := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec] at hv
      exact hv
    have hfv_eq : f v = -L (g v) := eq_neg_of_add_eq_zero_left hsum
    have hfv_mem : f v ∈ Rf ⊓ U := by
      refine ⟨LinearMap.mem_range_self f v, ?_⟩
      rw [hfv_eq]
      exact neg_mem (L0 _).property
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hfv_mem
    have hLgv : L (g v) = 0 := by
      rw [hfv_mem, zero_add] at hsum
      exact hsum
    have hgv_GW : g v ∈ GW := ⟨v, hfv_mem, rfl⟩
    have hsplit : splitEquiv.symm (g v) = (⟨g v, hgv_GW⟩, 0) := by
      apply splitEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      change (g v : Fin r → ZMod 2) = g v + 0
      rw [add_zero]
    have hL0_zero : L0 ⟨g v, hgv_GW⟩ = 0 := by
      apply Subtype.ext
      change U.subtype (L0 ⟨g v, hgv_GW⟩) = 0
      have hL_eq : L (g v) = U.subtype (L0 ⟨g v, hgv_GW⟩) := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsplit,
          LinearMap.fst_apply]
      rw [← hL_eq]
      exact hLgv
    have hgv_zero : (⟨g v, hgv_GW⟩ : GW) = 0 := hL0_inj (hL0_zero.trans (map_zero L0).symm)
    exact ⟨hfv_mem, congrArg Subtype.val hgv_zero⟩
  · rintro ⟨hA, hB⟩
    rw [Matrix.add_mulVec, hA, zero_add, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]

private lemma isUnit_of_mulVec_eq_zero_imp {r : ℕ} {A : Matrix (Fin r) (Fin r) (ZMod 2)}
    (hinj : ∀ v : Fin r → ZMod 2, A.mulVec v = 0 → v = 0) :
    IsUnit A := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact hinj v hv
  have lin_inj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have lin_surj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp lin_inj
  let e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearEquiv.ofBijective A.mulVecLin ⟨lin_inj, lin_surj⟩
  let Ainv := LinearMap.toMatrix' e.symm.toLinearMap
  have hA_lin : A = LinearMap.toMatrix' A.mulVecLin := (Matrix.toMatrix'_mulVecLin A).symm
  have h1 : A * Ainv = 1 := by
    calc
      A * Ainv = LinearMap.toMatrix' A.mulVecLin * Ainv := congrArg (· * Ainv) hA_lin
      _ = LinearMap.toMatrix' (A.mulVecLin * e.symm.toLinearMap) :=
        (LinearMap.toMatrix'_mul A.mulVecLin e.symm.toLinearMap).symm
      _ = LinearMap.toMatrix' LinearMap.id :=
        congrArg LinearMap.toMatrix' (LinearMap.ext e.apply_symm_apply)
      _ = 1 := LinearMap.toMatrix'_id
  have h2 : Ainv * A = 1 := by
    calc
      Ainv * A = Ainv * LinearMap.toMatrix' A.mulVecLin := congrArg (Ainv * ·) hA_lin
      _ = LinearMap.toMatrix' (e.symm.toLinearMap * A.mulVecLin) :=
        (LinearMap.toMatrix'_mul e.symm.toLinearMap A.mulVecLin).symm
      _ = LinearMap.toMatrix' LinearMap.id :=
        congrArg LinearMap.toMatrix' (LinearMap.ext e.symm_apply_apply)
      _ = 1 := LinearMap.toMatrix'_id
  exact ⟨⟨A, Ainv, h1, h2⟩, rfl⟩

private lemma weyl_swap_mul {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    {P Pinv : Matrix (Fin r) (Fin r) (ZMod 2)} (h1 : P * Pinv = 1) (h2 : Pinv * P = 1) :
    ((singleBlockTransvection α β hαβ P *
      singleBlockTransvection β α hαβ.symm Pinv *
      singleBlockTransvection α β hαβ P :
        Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
          Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) =
      1 + rawOffDiag α α 1 + rawOffDiag β β 1 + rawOffDiag α β P + rawOffDiag β α Pinv := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_singleBlockTransvection]
  have hβα : β ≠ α := hαβ.symm
  have hstep1 :
      (1 + rawOffDiag α β P) * (1 + rawOffDiag β α Pinv) =
        1 + rawOffDiag α β P + rawOffDiag β α Pinv + rawOffDiag α α 1 := by
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, rawOffDiag_mul_rawOffDiag]
    simp only [↓reduceIte, h1, add_assoc]
  rw [hstep1]
  simp only [mul_add, add_mul, one_mul, mul_one, rawOffDiag_mul_rawOffDiag, hβα, ↓reduceIte,
    h2, add_zero]
  abel_nf
  rw [zmod2_three_zsmul]

private def whiteheadSwap {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (P Pinv : Matrix (Fin r) (Fin r) (ZMod 2)) :
    Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2) :=
  singleBlockTransvection α β hαβ P *
    singleBlockTransvection β α hαβ.symm Pinv *
    singleBlockTransvection α β hαβ P *
    singleBlockTransvection α β hαβ 1 *
    singleBlockTransvection β α hαβ.symm 1 *
    singleBlockTransvection α β hαβ 1

private lemma triple_mul_self {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (Q Qinv : Matrix (Fin r) (Fin r) (ZMod 2)) :
    (singleBlockTransvection α β hαβ Q *
      singleBlockTransvection β α hαβ.symm Qinv *
      singleBlockTransvection α β hαβ Q) *
    (singleBlockTransvection α β hαβ Q *
      singleBlockTransvection β α hαβ.symm Qinv *
      singleBlockTransvection α β hαβ Q) = 1 := by
  have hself : ∀ (μ ν : Fin 3) (hμν : μ ≠ ν) (X : Matrix (Fin r) (Fin r) (ZMod 2)),
      singleBlockTransvection μ ν hμν X * singleBlockTransvection μ ν hμν X = 1 := by
    intro μ ν hμν X
    rw [← singleBlockTransvection_add, zmod2_add_self, singleBlockTransvection_zero]
  calc
    _ = singleBlockTransvection α β hαβ Q * singleBlockTransvection β α hαβ.symm Qinv *
          (singleBlockTransvection α β hαβ Q * singleBlockTransvection α β hαβ Q) *
          singleBlockTransvection β α hαβ.symm Qinv * singleBlockTransvection α β hαβ Q := by
      simp only [mul_assoc]
    _ = singleBlockTransvection α β hαβ Q *
          (singleBlockTransvection β α hαβ.symm Qinv *
            singleBlockTransvection β α hαβ.symm Qinv) *
          singleBlockTransvection α β hαβ Q := by
      rw [hself, mul_one, mul_assoc (singleBlockTransvection α β hαβ Q)]
    _ = 1 := by
      rw [hself, mul_one, hself]

private lemma whiteheadSwap_inv {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    (P Pinv : Matrix (Fin r) (Fin r) (ZMod 2)) :
    (whiteheadSwap α β hαβ P Pinv)⁻¹ =
      singleBlockTransvection α β hαβ 1 *
        singleBlockTransvection β α hαβ.symm 1 *
        singleBlockTransvection α β hαβ 1 *
        singleBlockTransvection α β hαβ P *
        singleBlockTransvection β α hαβ.symm Pinv *
        singleBlockTransvection α β hαβ P := by
  apply mul_left_cancel (a := whiteheadSwap α β hαβ P Pinv)
  rw [mul_inv_cancel]
  let W₁ : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2) :=
    singleBlockTransvection α β hαβ 1 * singleBlockTransvection β α hαβ.symm 1 *
      singleBlockTransvection α β hαβ 1
  let W₂ :=
    singleBlockTransvection α β hαβ P * singleBlockTransvection β α hαβ.symm Pinv *
      singleBlockTransvection α β hαβ P
  have hprod :
      whiteheadSwap α β hαβ P Pinv *
        (singleBlockTransvection α β hαβ 1 * singleBlockTransvection β α hαβ.symm 1 *
          singleBlockTransvection α β hαβ 1 * singleBlockTransvection α β hαβ P *
          singleBlockTransvection β α hαβ.symm Pinv * singleBlockTransvection α β hαβ P) =
      W₂ * (W₁ * W₁) * W₂ := by
    dsimp only [whiteheadSwap, W₁, W₂]
    simp only [mul_assoc]
  rw [hprod, triple_mul_self α β hαβ 1 1, mul_one, triple_mul_self α β hαβ P Pinv]

private lemma coe_whiteheadSwap {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    {P Pinv : Matrix (Fin r) (Fin r) (ZMod 2)} (h1 : P * Pinv = 1) (h2 : Pinv * P = 1) :
    (whiteheadSwap α β hαβ P Pinv : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) =
      1 + rawOffDiag α α (1 + P) + rawOffDiag β β (1 + Pinv) := by
  have hgrp :
      whiteheadSwap α β hαβ P Pinv =
        (singleBlockTransvection α β hαβ P * singleBlockTransvection β α hαβ.symm Pinv *
          singleBlockTransvection α β hαβ P) *
        (singleBlockTransvection α β hαβ 1 * singleBlockTransvection β α hαβ.symm 1 *
          singleBlockTransvection α β hαβ 1) := by
    dsimp only [whiteheadSwap]
    simp only [mul_assoc]
  rw [hgrp, Matrix.SpecialLinearGroup.coe_mul,
    weyl_swap_mul α β hαβ h1 h2,
    weyl_swap_mul α β hαβ (mul_one 1) (mul_one 1)]
  have hβα : β ≠ α := hαβ.symm
  simp only [mul_add, add_mul, one_mul, mul_one, rawOffDiag_mul_rawOffDiag, hαβ, hβα, ↓reduceIte,
    add_zero, rawOffDiag_add]
  abel_nf
  rw [zmod2_three_zsmul, zmod2_three_zsmul, zmod2_two_zsmul, zmod2_two_zsmul, zmod2_two_zsmul,
    zmod2_two_zsmul]
  abel

private lemma getBlock_whiteheadSwap_mul {r : ℕ} (α β : Fin 3) (hαβ : α ≠ β)
    {P Pinv : Matrix (Fin r) (Fin r) (ZMod 2)} (h1 : P * Pinv = 1) (h2 : Pinv * P = 1)
    (M : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) (μ ν : Fin 3) :
    getBlock ((whiteheadSwap α β hαβ P Pinv : Matrix _ _ _) * M) μ ν =
      if μ = α then P * getBlock M α ν
      else if μ = β then Pinv * getBlock M β ν
      else getBlock M μ ν := by
  rw [coe_whiteheadSwap α β hαβ h1 h2, add_mul, add_mul, one_mul, getBlock_add, getBlock_add,
    getBlock_rawOffDiag_mul, getBlock_rawOffDiag_mul]
  by_cases hμα : μ = α
  · subst hμα
    simp only [hαβ, ↓reduceIte, add_zero, add_mul, one_mul, ← add_assoc, zmod2_add_self, zero_add]
  · by_cases hμβ : μ = β
    · subst hμβ
      simp only [hμα, ↓reduceIte, add_zero, add_mul, one_mul, ← add_assoc, zmod2_add_self,
        zero_add]
    · simp only [hμα, hμβ, ↓reduceIte, add_zero]

/-- Canonical `33`-step schedule of off-diagonal pairs and parameter matrices used by the uniform
block-transvection factorization of `SL(Fin 3 × Fin r, ZMod 2)`. -/
private def blockWordPairs {R : Type*} [One R] (F : ℕ → R) :
    List ({p : Fin 3 × Fin 3 // p.1 ≠ p.2} × R) :=
  [ (⟨(0, 1), by decide⟩, F 0), (⟨(0, 2), by decide⟩, F 1),
    (⟨(1, 0), by decide⟩, F 2), (⟨(2, 0), by decide⟩, F 3),
    (⟨(0, 2), by decide⟩, 1), (⟨(2, 0), by decide⟩, 1), (⟨(0, 2), by decide⟩, 1),
    (⟨(0, 2), by decide⟩, F 4), (⟨(2, 0), by decide⟩, F 5), (⟨(0, 2), by decide⟩, F 4),
    (⟨(1, 2), by decide⟩, F 6), (⟨(2, 1), by decide⟩, F 7),
    (⟨(1, 2), by decide⟩, 1), (⟨(2, 1), by decide⟩, 1), (⟨(1, 2), by decide⟩, 1),
    (⟨(1, 2), by decide⟩, F 8), (⟨(2, 1), by decide⟩, F 9), (⟨(1, 2), by decide⟩, F 8),
    (⟨(2, 1), by decide⟩, F 10), (⟨(1, 2), by decide⟩, F 11),
    (⟨(2, 1), by decide⟩, F 10), (⟨(1, 2), by decide⟩, F 11),
    (⟨(2, 1), by decide⟩, F 12), (⟨(1, 2), by decide⟩, F 13),
    (⟨(2, 1), by decide⟩, F 12), (⟨(1, 2), by decide⟩, F 13),
    (⟨(2, 1), by decide⟩, F 14), (⟨(1, 2), by decide⟩, F 15),
    (⟨(2, 1), by decide⟩, F 14), (⟨(1, 2), by decide⟩, F 15),
    (⟨(1, 2), by decide⟩, F 16), (⟨(0, 2), by decide⟩, F 17), (⟨(0, 1), by decide⟩, F 18) ]

private lemma sl_mulVec_injective {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix.SpecialLinearGroup n (ZMod 2)) (w : n → ZMod 2)
    (hw : (M : Matrix n n (ZMod 2)).mulVec w = 0) :
    w = 0 := by
  have hmul : ((M⁻¹ : Matrix.SpecialLinearGroup n (ZMod 2)) : Matrix n n (ZMod 2)).mulVec
      ((M : Matrix n n (ZMod 2)).mulVec w) =
    ((M⁻¹ : Matrix.SpecialLinearGroup n (ZMod 2)) : Matrix n n (ZMod 2)).mulVec 0 :=
    congrArg _ hw
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hmul
  exact hmul

private lemma single_factor_thirty_three_decomposition {r : ℕ}
    (M : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    ∃ F : ℕ → Matrix (Fin r) (Fin r) (ZMod 2),
      ((blockWordPairs F).map fun q ↦
        singleBlockTransvection q.1.val.1 q.1.val.2 q.1.property q.2).prod = M := by
  obtain ⟨X₁, hX₁⟩ := exists_ker_add_mul_eq_inf (getBlock (toMat M) 0 0)
    (getBlock (toMat M) 1 0)
  let M₁ := singleBlockTransvection 0 1 (by decide) X₁ * M
  obtain ⟨X₂, hX₂⟩ := exists_ker_add_mul_eq_inf (getBlock (toMat M₁) 0 0)
    (getBlock (toMat M₁) 2 0)
  let M₂ := singleBlockTransvection 0 2 (by decide) X₂ * M₁
  have hM₁_00 : getBlock (toMat M₁) 0 0 =
      getBlock (toMat M) 0 0 + X₁ * getBlock (toMat M) 1 0 := by
    simp only [M₁, toMat, Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, ↓reduceIte]
  have hM₁_20 : getBlock (toMat M₁) 2 0 = getBlock (toMat M) 2 0 := by
    simp only [M₁, toMat, Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  have hM₂_00 : getBlock (toMat M₂) 0 0 =
      getBlock (toMat M₁) 0 0 + X₂ * getBlock (toMat M₁) 2 0 := by
    simp only [M₂, toMat, Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, ↓reduceIte]
  have hU₀_unit : IsUnit (getBlock (toMat M₂) 0 0) := by
    apply isUnit_of_mulVec_eq_zero_imp
    intro v hv
    rw [hM₂_00, hX₂, hM₁_00, hX₁, hM₁_20] at hv
    rcases hv with ⟨⟨hv0, hv1⟩, hv2⟩
    let w : Fin 3 × Fin r → ZMod 2 := fun p ↦ if p.1 = 0 then v p.2 else 0
    have hw0 : (toMat M).mulVec w = 0 := by
      ext ⟨α, u⟩
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [w, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, Finset.sum_const_zero,
        add_zero]
      have hblk :
          ∑ x : Fin r, toMat M (α, u) (0, x) * v x =
            (getBlock (toMat M) α 0).mulVec v u := rfl
      rw [hblk]
      rcases fin3_cases α with rfl | rfl | rfl
      · exact (congrFun hv0 u).trans rfl
      · exact (congrFun hv1 u).trans rfl
      · exact (congrFun hv2 u).trans rfl
    have hw_eq := sl_mulVec_injective M w hw0
    ext u
    exact congrFun hw_eq (0, u)
  obtain ⟨u₀, hu₀⟩ := hU₀_unit
  let U₀ : Matrix (Fin r) (Fin r) (ZMod 2) := ↑u₀
  let U₀inv : Matrix (Fin r) (Fin r) (ZMod 2) := ↑u₀⁻¹
  have hU₀_mul : U₀ * U₀inv = 1 := Units.mul_inv u₀
  have hU₀_inv_mul : U₀inv * U₀ = 1 := Units.inv_mul u₀
  let Y₁₀ := getBlock (toMat M₂) 1 0 * U₀inv
  let Y₂₀ := getBlock (toMat M₂) 2 0 * U₀inv
  let Z₀₁ := U₀inv * getBlock (toMat M₂) 0 1
  let Z₀₂ := U₀inv * getBlock (toMat M₂) 0 2
  let M₂' :=
    whiteheadSwap 0 2 (by decide) U₀inv U₀ *
      (singleBlockTransvection 2 0 (by decide) Y₂₀ *
        (singleBlockTransvection 1 0 (by decide) Y₁₀ * M₂))
  let M₃ :=
    M₂' * singleBlockTransvection 0 1 (by decide) Z₀₁ *
      singleBlockTransvection 0 2 (by decide) Z₀₂
  have h00_eq : getBlock (toMat M₂) 0 0 = U₀ := hu₀.symm
  have hM₃_rowcol0 :
      getBlock (toMat M₃) 0 0 = 1 ∧
      getBlock (toMat M₃) 0 1 = 0 ∧
      getBlock (toMat M₃) 0 2 = 0 ∧
      getBlock (toMat M₃) 1 0 = 0 ∧
      getBlock (toMat M₃) 2 0 = 0 := by
    have hcore : ∀ μ ν : Fin 3,
        getBlock (toMat M₂') μ ν =
          if μ = 0 then U₀inv * getBlock (toMat M₂) 0 ν
          else if μ = 1 then
            getBlock (toMat M₂) 1 ν + Y₁₀ * getBlock (toMat M₂) 0 ν
          else U₀ *
            (getBlock (toMat M₂) 2 ν + Y₂₀ * getBlock (toMat M₂) 0 ν) := by
      intro μ ν
      dsimp only [M₂', toMat]
      rw [Matrix.SpecialLinearGroup.coe_mul,
        getBlock_whiteheadSwap_mul 0 2 (by decide) hU₀_inv_mul hU₀_mul]
      rcases fin3_cases μ with rfl | rfl | rfl
      · simp only [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, add_zero]
      · simp only [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, add_zero]
      · simp only [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, add_zero]
    have hstep3 : ∀ μ ν : Fin 3,
        getBlock (toMat M₃) μ ν =
          getBlock (toMat M₂') μ ν +
          (if ν = 1 then getBlock (toMat M₂') μ 0 * Z₀₁ else 0) +
          if ν = 2 then getBlock (toMat M₂') μ 0 * Z₀₂ else 0 := by
      intro μ ν
      have he1 : ∀ κ : Fin 3,
          getBlock (toMat (M₂' * singleBlockTransvection 0 1 (by decide) Z₀₁)) μ κ =
            getBlock (toMat M₂') μ κ + if κ = 1 then getBlock (toMat M₂') μ 0 * Z₀₁ else 0 :=
        fun κ ↦ getBlock_right_transvection 0 1 (by decide) Z₀₁ (toMat M₂') μ κ
      have he2 :
          getBlock (toMat M₃) μ ν =
            getBlock (toMat (M₂' * singleBlockTransvection 0 1 (by decide) Z₀₁)) μ ν +
            if ν = 2 then
              getBlock (toMat (M₂' * singleBlockTransvection 0 1 (by decide) Z₀₁)) μ 0 * Z₀₂
            else 0 :=
        getBlock_right_transvection 0 2 (by decide) Z₀₂
          (toMat (M₂' * singleBlockTransvection 0 1 (by decide) Z₀₁)) μ ν
      rw [he2, he1 ν, he1 0]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hstep3, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, h00_eq,
        hU₀_inv_mul]
    · simp only [hstep3, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, h00_eq, hU₀_inv_mul,
        one_mul, Z₀₁, zmod2_add_self]
    · simp only [hstep3, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, h00_eq,
        hU₀_inv_mul, one_mul, Z₀₂, zmod2_add_self]
    · simp only [hstep3, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, h00_eq, Y₁₀, mul_assoc,
        hU₀_inv_mul, mul_one, zmod2_add_self]
    · simp only [hstep3, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, h00_eq, Y₂₀, mul_assoc,
        hU₀_inv_mul, mul_one, zmod2_add_self, mul_zero]
  obtain ⟨W₁₂, hW₁₂⟩ := exists_ker_add_mul_eq_inf (getBlock (toMat M₃) 1 1)
    (getBlock (toMat M₃) 2 1)
  let M₄ := singleBlockTransvection 1 2 (by decide) W₁₂ * M₃
  have hM₄_blocks :
      getBlock (toMat M₄) 0 0 = 1 ∧
      getBlock (toMat M₄) 0 1 = 0 ∧
      getBlock (toMat M₄) 0 2 = 0 ∧
      getBlock (toMat M₄) 1 0 = 0 ∧
      getBlock (toMat M₄) 2 0 = 0 ∧
      getBlock (toMat M₄) 1 1 =
        getBlock (toMat M₃) 1 1 + W₁₂ * getBlock (toMat M₃) 2 1 := by
    have hstep4 : ∀ μ ν : Fin 3,
        getBlock (toMat M₄) μ ν =
          getBlock (toMat M₃) μ ν + if μ = 1 then W₁₂ * getBlock (toMat M₃) 2 ν else 0 := by
      intro μ ν
      dsimp only [M₄, toMat]
      rw [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hstep4, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, hM₃_rowcol0.1]
    · simp only [hstep4, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, hM₃_rowcol0.2.1]
    · simp only [hstep4, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, hM₃_rowcol0.2.2.1]
    · simp only [hstep4, Fin.isValue, ↓reduceIte, hM₃_rowcol0.2.2.2.1, hM₃_rowcol0.2.2.2.2,
        mul_zero, add_zero]
    · simp only [hstep4, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, hM₃_rowcol0.2.2.2.2]
    · simp only [hstep4, Fin.isValue, ↓reduceIte]
  have hU₁_unit : IsUnit (getBlock (toMat M₄) 1 1) := by
    apply isUnit_of_mulVec_eq_zero_imp
    intro v hv
    rw [hM₄_blocks.2.2.2.2.2, hW₁₂] at hv
    rcases hv with ⟨hv1, hv2⟩
    let w : Fin 3 × Fin r → ZMod 2 := fun p ↦ if p.1 = 1 then v p.2 else 0
    have hw0 : (toMat M₃).mulVec w = 0 := by
      ext ⟨α, u⟩
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [w, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add]
      have hblk :
          ∑ x : Fin r, toMat M₃ (α, u) (1, x) * v x =
            (getBlock (toMat M₃) α 1).mulVec v u := rfl
      rw [hblk]
      rcases fin3_cases α with rfl | rfl | rfl
      · rw [hM₃_rowcol0.2.1, Matrix.zero_mulVec, Pi.zero_apply]
      · exact (congrFun hv1 u).trans rfl
      · exact (congrFun hv2 u).trans rfl
    have hw_eq := sl_mulVec_injective M₃ w hw0
    ext u
    exact congrFun hw_eq (1, u)
  obtain ⟨u₁, hu₁⟩ := hU₁_unit
  let U₁ : Matrix (Fin r) (Fin r) (ZMod 2) := ↑u₁
  let U₁inv : Matrix (Fin r) (Fin r) (ZMod 2) := ↑u₁⁻¹
  have hU₁_mul : U₁ * U₁inv = 1 := Units.mul_inv u₁
  have hU₁_inv_mul : U₁inv * U₁ = 1 := Units.inv_mul u₁
  let Y₂₁ := getBlock (toMat M₄) 2 1 * U₁inv
  let Z₁₂ := U₁inv * getBlock (toMat M₄) 1 2
  let M₄' :=
    whiteheadSwap 1 2 (by decide) U₁inv U₁ *
      (singleBlockTransvection 2 1 (by decide) Y₂₁ * M₄)
  let M₅ := M₄' * singleBlockTransvection 1 2 (by decide) Z₁₂
  let Z := getBlock (toMat M₅) 2 2
  have h11_eq : getBlock (toMat M₄) 1 1 = U₁ := hu₁.symm
  have hM₅_diag : toMat M₅ = diagBlockMat 1 1 Z := by
    apply getBlock_ext
    intro α γ
    have hcore : ∀ μ ν : Fin 3,
        getBlock (toMat M₄') μ ν =
          if μ = 0 then getBlock (toMat M₄) 0 ν
          else if μ = 1 then U₁inv * getBlock (toMat M₄) 1 ν
          else U₁ *
            (getBlock (toMat M₄) 2 ν + Y₂₁ * getBlock (toMat M₄) 1 ν) := by
      intro μ ν
      dsimp only [M₄', toMat]
      rw [Matrix.SpecialLinearGroup.coe_mul,
        getBlock_whiteheadSwap_mul 1 2 (by decide) hU₁_inv_mul hU₁_mul]
      rcases fin3_cases μ with rfl | rfl | rfl
      · simp only [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, add_zero]
      · simp only [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, add_zero]
      · simp only [Matrix.SpecialLinearGroup.coe_mul, getBlock_left_transvection, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
    have hstep5 : ∀ μ ν : Fin 3,
        getBlock (toMat M₅) μ ν =
          getBlock (toMat M₄') μ ν + if ν = 2 then getBlock (toMat M₄') μ 1 * Z₁₂ else 0 := by
      intro μ ν
      dsimp only [M₅, toMat]
      rw [Matrix.SpecialLinearGroup.coe_mul, getBlock_right_transvection]
    rw [getBlock_diagBlockMat]
    rcases fin3_cases α with rfl | rfl | rfl
    · rcases fin3_cases γ with rfl | rfl | rfl
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, hM₄_blocks.1,
          and_self]
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, hM₄_blocks.2.1,
          and_false, false_and]
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, hM₄_blocks.2.1,
          hM₄_blocks.2.2.1, zero_mul, add_zero, and_false, false_and]
    · rcases fin3_cases γ with rfl | rfl | rfl
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
          hM₄_blocks.2.2.2.1, mul_zero, false_and, and_false]
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, h11_eq,
          hU₁_inv_mul, and_self]
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, h11_eq, hU₁_inv_mul,
          one_mul, Z₁₂, zmod2_add_self, false_and, and_false]
    · rcases fin3_cases γ with rfl | rfl | rfl
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero,
          hM₄_blocks.2.2.2.1, hM₄_blocks.2.2.2.2.1, mul_zero, false_and, and_false]
      · simp only [hstep5, hcore, Fin.isValue, Fin.reduceEq, ↓reduceIte, h11_eq, Y₂₁,
          mul_assoc, hU₁_inv_mul, mul_one, zmod2_add_self, mul_zero, false_and, and_false]
      · simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, Z]
  have hZ_unit : IsUnit Z := by
    apply isUnit_of_mulVec_eq_zero_imp
    intro v hv
    let w : Fin 3 × Fin r → ZMod 2 := fun p ↦ if p.1 = 2 then v p.2 else 0
    have hw0 : (toMat M₅).mulVec w = 0 := by
      ext ⟨α, u⟩
      rw [Pi.zero_apply, hM₅_diag, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_three]
      simp only [w, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, Finset.sum_const_zero,
        zero_add, diagBlockMat, of_apply]
      rcases fin3_cases α with rfl | rfl | rfl
      · simp only [Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte, zero_mul,
          Finset.sum_const_zero]
      · simp only [Fin.isValue, Fin.reduceEq, false_and, and_false, ↓reduceIte, zero_mul,
          Finset.sum_const_zero]
      · simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
        exact (congrFun hv u).trans rfl
    have hw_eq := sl_mulVec_injective M₅ w hw0
    ext u
    exact congrFun hw_eq (2, u)
  obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hZ_prod⟩ := exists_three_involutions_mul_eq hZ_unit
  obtain ⟨A₁, B₁, hD₁⟩ := exists_four_blockTransvections_diag_of_sq_eq_one hJ₁
  obtain ⟨A₂, B₂, hD₂⟩ := exists_four_blockTransvections_diag_of_sq_eq_one hJ₂
  obtain ⟨A₃, B₃, hD₃⟩ := exists_four_blockTransvections_diag_of_sq_eq_one hJ₃
  let D₁ :=
    singleBlockTransvection 2 1 (by decide) A₁ * singleBlockTransvection 1 2 (by decide) B₁ *
      singleBlockTransvection 2 1 (by decide) A₁ * singleBlockTransvection 1 2 (by decide) B₁
  let D₂ :=
    singleBlockTransvection 2 1 (by decide) A₂ * singleBlockTransvection 1 2 (by decide) B₂ *
      singleBlockTransvection 2 1 (by decide) A₂ * singleBlockTransvection 1 2 (by decide) B₂
  let D₃ :=
    singleBlockTransvection 2 1 (by decide) A₃ * singleBlockTransvection 1 2 (by decide) B₃ *
      singleBlockTransvection 2 1 (by decide) A₃ * singleBlockTransvection 1 2 (by decide) B₃
  have hM₅_eq_D : M₅ = D₁ * D₂ * D₃ := by
    apply sl_ext
    rw [show (M₅ : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) = diagBlockMat 1 1 Z from
      hM₅_diag,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      show (D₁ : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) = diagBlockMat 1 1 J₁ from hD₁,
      show (D₂ : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) = diagBlockMat 1 1 J₂ from hD₂,
      show (D₃ : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) = diagBlockMat 1 1 J₃ from hD₃,
      diagBlockMat_mul, diagBlockMat_mul, mul_one, mul_one, ← hZ_prod]
  have hst_self : ∀ (α β : Fin 3) (hαβ : α ≠ β) (X : Matrix (Fin r) (Fin r) (ZMod 2)),
      singleBlockTransvection α β hαβ X * singleBlockTransvection α β hαβ X = 1 := by
    intro α β hαβ X
    rw [← singleBlockTransvection_add, zmod2_add_self, singleBlockTransvection_zero]
  have hw02_inv := whiteheadSwap_inv 0 2 (by decide) U₀inv U₀
  have hw12_inv := whiteheadSwap_inv 1 2 (by decide) U₁inv U₁
  have hM₄_solve :
      M₄ = singleBlockTransvection 2 1 (by decide) Y₂₁ *
        ((whiteheadSwap 1 2 (by decide) U₁inv U₁)⁻¹ * M₅ *
          singleBlockTransvection 1 2 (by decide) Z₁₂) := by
    dsimp only [M₅, M₄']
    simp only [mul_assoc]
    rw [hst_self, mul_one, ← mul_assoc (whiteheadSwap 1 2 _ U₁inv U₁)⁻¹, inv_mul_cancel, one_mul,
      ← mul_assoc, hst_self, one_mul]
  have hM₃_solve : M₃ = singleBlockTransvection 1 2 (by decide) W₁₂ * M₄ := by
    dsimp only [M₄]
    rw [← mul_assoc, hst_self, one_mul]
  have hM₂_solve :
      M₂ = singleBlockTransvection 1 0 (by decide) Y₁₀ *
        (singleBlockTransvection 2 0 (by decide) Y₂₀ *
          ((whiteheadSwap 0 2 (by decide) U₀inv U₀)⁻¹ * M₃ *
            singleBlockTransvection 0 2 (by decide) Z₀₂ *
            singleBlockTransvection 0 1 (by decide) Z₀₁)) := by
    dsimp only [M₃, M₂']
    simp only [mul_assoc]
    rw [← mul_assoc (singleBlockTransvection 0 2 _ Z₀₂), hst_self, one_mul, hst_self, mul_one,
      ← mul_assoc (whiteheadSwap 0 2 _ U₀inv U₀)⁻¹, inv_mul_cancel, one_mul,
      ← mul_assoc (singleBlockTransvection 2 0 _ Y₂₀), hst_self, one_mul,
      ← mul_assoc, hst_self, one_mul]
  have hM₁_solve : M₁ = singleBlockTransvection 0 2 (by decide) X₂ * M₂ := by
    dsimp only [M₂]
    rw [← mul_assoc, hst_self, one_mul]
  have hM_solve : M = singleBlockTransvection 0 1 (by decide) X₁ * M₁ := by
    dsimp only [M₁]
    rw [← mul_assoc, hst_self, one_mul]
  let F : ℕ → Matrix (Fin r) (Fin r) (ZMod 2) := fun
    | 0 => X₁ | 1 => X₂ | 2 => Y₁₀ | 3 => Y₂₀ | 4 => U₀inv | 5 => U₀ | 6 => W₁₂ | 7 => Y₂₁
    | 8 => U₁inv | 9 => U₁ | 10 => A₁ | 11 => B₁ | 12 => A₂ | 13 => B₂ | 14 => A₃ | 15 => B₃
    | 16 => Z₁₂ | 17 => Z₀₂ | _ => Z₀₁
  refine ⟨F, ?_⟩
  dsimp only [blockWordPairs, List.map, List.prod_cons, List.prod_nil, F]
  rw [hM_solve, hM₁_solve, hM₂_solve, hM₃_solve, hM₄_solve, hM₅_eq_D, hw02_inv, hw12_inv]
  dsimp only [D₁, D₂, D₃]
  simp only [mul_one, mul_assoc]

private lemma exists_list_blockTransvection_length_eq {ι : Type*} {r : ℕ}
    (g : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    ∃ L : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)),
      L.length = 33 ∧
      (∀ x ∈ L, x ∈ blockTransvectionSet ι r) ∧
      L.prod = g := by
  choose F hF using fun i ↦ single_factor_thirty_three_decomposition (g i)
  let L : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :=
    (blockWordPairs fun k i ↦ F i k).map fun q ↦
      blockTransvection q.1.val.1 q.1.val.2 q.1.property q.2
  refine ⟨L, rfl, ?_, ?_⟩
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨q, _, rfl⟩ := hx
    exact ⟨q.1.val.1, q.1.val.2, q.1.property, q.2, rfl⟩
  · ext i : 1
    have hpi_prod : ∀ K : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)),
        K.prod i = (K.map fun f ↦ f i).prod := by
      intro K
      induction K with
      | nil => rfl
      | cons h T ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, Pi.mul_apply, ih]
    rw [hpi_prod L]
    exact hF i

/-- **Uniform `33`-factor block-transvection decomposition.** Every element `g` of
`ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)` is the product of a list of at most `33`
elements of `Matrix.blockTransvectionSet ι r`. -/
theorem exists_list_blockTransvection_prod_eq {ι : Type*} {r : ℕ}
    (g : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) :
    ∃ L : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)),
      L.length ≤ 33 ∧
      (∀ x ∈ L, x ∈ blockTransvectionSet ι r) ∧
      L.prod = g := by
  obtain ⟨L, hlen, hmem, hprod⟩ := exists_list_blockTransvection_length_eq g
  exact ⟨L, le_of_eq hlen, hmem, hprod⟩

/-- **Uniform pointwise set-power generation (`(blockTransvectionSet ι r) ^ 33 = Set.univ`).** -/
theorem blockTransvectionSet_pow_thirty_three (ι : Type*) (r : ℕ) :
    (blockTransvectionSet ι r) ^ 33 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨L, hlen, hmem, rfl⟩ := exists_list_blockTransvection_length_eq g
  have hpow_mem : ∀ (K : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2))),
      (∀ x ∈ K, x ∈ blockTransvectionSet ι r) →
      K.prod ∈ (blockTransvectionSet ι r) ^ K.length := by
    intro K
    induction K with
    | nil =>
      intro _
      simp only [List.prod_nil, List.length_nil, pow_zero, Set.mem_one]
    | cons h T ih =>
      intro hall
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Set.mul_mem_mul (hall h List.mem_cons_self)
        (ih fun x hx ↦ hall x (List.mem_cons_of_mem h hx))
  rw [← hlen]
  exact hpow_mem L hmem

/-- **Universal bounded block-transvection word length across `r ≥ 3` and finite products.** There
exists an explicit universal constant `B_block : ℕ` (`B_block = 33`) such that for every `r ≥ 3`,
every finite index type `ι`, and every `g : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)`,
`g` is a product of at most `B_block` elements of `Matrix.blockTransvectionSet ι r`. -/
theorem exists_bounded_blockTransvection_word_length :
    ∃ B_block : ℕ, ∀ (r : ℕ), 3 ≤ r →
      ∀ (ι : Type u) [Fintype ι]
        (g : ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)),
        ∃ L : List (ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)),
          L.length ≤ B_block ∧
          (∀ x ∈ L, x ∈ blockTransvectionSet ι r) ∧
          L.prod = g :=
  ⟨33, fun _ _ _ _ g ↦ exists_list_blockTransvection_prod_eq g⟩

/-- **Twenty-four-element generation of `∏ᵢ SL(Fin 3 × Fin r, ZMod 2)`.** Whenever `C` is injective
on a finite index type `ι`, the `≤ 24` elementary block-transvections
`Matrix.elementaryBlockTransvectionSet C` generate the entire product group
`ι → Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)`. -/
theorem subgroup_closure_elementaryBlockTransvectionSet_eq_top {ι : Type*} [Finite ι] {r : ℕ}
    {C : ι → Matrix (Fin r) (Fin r) (ZMod 2)} (hC : Function.Injective C) :
    Subgroup.closure (elementaryBlockTransvectionSet C) = ⊤ := by
  rw [subgroup_closure_elementaryBlockTransvectionSet_eq hC, eq_top_iff]
  intro g _
  obtain ⟨L, _, hmem, rfl⟩ := exists_list_blockTransvection_prod_eq g
  exact Subgroup.list_prod_mem _ fun x hx ↦ Subgroup.subset_closure (hmem x hx)

end Matrix

end
