module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# The Modulo-`2` Quadratic Enhancement, Gauss Sum, and Seifert Arf Invariant

Reducing an integer square matrix `V : Matrix ι ι ℤ` modulo `2` turns the integer bilinear form
`(x, y) ↦ xᵀ V y` into a quadratic enhancement `seifertModTwoQuad V` of the modulo-`2`
skew-symmetric intersection pairing `seifertModTwoBilin V` on `ι → ZMod 2`. When `(V - Vᵀ).det` is
odd, this modulo-`2` alternating space is nondegenerate and admits a symplectic basis, in which the
Arf Gauss sum `seifertArfGaussSum V` evaluates to `(-1) ^ (∑ r, q_V(e_r) * q_V(f_r)) * 2 ^ g` and
its strict negativity extracts the classical basis-independent Arf invariant
`seifertArfInvariant V : ZMod 2`.

This module develops, building on `TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis` and
`TauCeti.KnotTheory.SeifertMatrix.SEquivalence`:

1. **Modulo-`2` Seifert quadratic form and polar alternating form**: `seifertModTwoQuad` and
   `seifertModTwoBilin`, reduction of integer quadratic values modulo `2`, polar additivity
   `q(x + y) = q(x) + q(y) + B(x, y)`, alternatingness `B(x, x) = 0`, and orthogonal splitting on
   block matrices with symmetric off-diagonal blocks.
2. **Arf Gauss sum and symplectic basis evaluation**: `seifertArfGaussSum` and
   `seifertArfInvariant`, the four-element hyperbolic-plane Gauss sum `sum_plane_arf_gauss`,
   explicit Gauss sum `(-1) ^ (∑ r, q(e_r) * q(f_r)) * 2 ^ g` in any symplectic basis of
   `seifertModTwoBilin`, and nondegeneracy, even cardinality, and basis-independence of the
   symplectic Arf sum whenever `((V - Vᵀ).det : ZMod 2) ≠ 0`.
3. **Structural closure and S-equivalence invariance**: multiplicativity of `seifertArfGaussSum`
   across symmetric-off-diagonal block matrices, invariance under bijective reindexing, unimodular
   congruence, transposition, and negation, unconditional doubling `G(enlarge V) = 2 * G(V)` under
   elementary row and column enlargements, orthogonal block-sum additivity of `seifertArfInvariant`,
   and unconditional invariance of `seifertArfInvariant` under S-equivalence.

## Main declarations

* `TauCeti.KnotTheory.seifertModTwoQuad`, `TauCeti.KnotTheory.seifertModTwoBilin`,
  `TauCeti.KnotTheory.seifertModTwoQuad_intCast`, `TauCeti.KnotTheory.seifertModTwoQuad_add`,
  `TauCeti.KnotTheory.isAlt_seifertModTwoBilin`: the modulo-`2` Seifert quadratic form and its
  alternating polar bilinear form.
* `TauCeti.KnotTheory.seifertArfGaussSum`, `TauCeti.KnotTheory.seifertArfInvariant`,
  `TauCeti.KnotTheory.sum_plane_arf_gauss`,
  `TauCeti.KnotTheory.seifertArfGaussSum_eq_of_toMatrix_eq_J`,
  `TauCeti.KnotTheory.seifertArfInvariant_eq_sum_symplecticBasis`,
  `TauCeti.KnotTheory.nondegenerate_seifertModTwoBilin_iff`,
  `TauCeti.KnotTheory.exists_symplecticBasis_seifertModTwoBilin`,
  `TauCeti.KnotTheory.seifertArfGaussSum_eq`: the Arf Gauss sum, Arf invariant, and symplectic
  basis evaluation.
* `TauCeti.KnotTheory.seifertArfGaussSum_fromBlocks_symm`,
  `TauCeti.KnotTheory.seifertArfInvariant_fromBlocks_symm`,
  `TauCeti.KnotTheory.seifertArfInvariant_fromBlocks_zero`,
  `TauCeti.KnotTheory.seifertArfGaussSum_enlargeColumn`,
  `TauCeti.KnotTheory.seifertArfInvariant_enlargeColumn`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.seifertArfInvariant_eq`: block-sum
  identities, unconditional enlargement formulas, and S-equivalence invariance.

## References

* Roger Casals, *A binary invariant of matrix mutation*, arXiv:2311.03601 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti.KnotTheory

/-! ### Modulo-`2` Seifert quadratic form and polar alternating form -/

section ModTwoQuadraticForm

/-- The modulo-`2` Seifert quadratic form `q_V(x) = ∑ i, ∑ j, x i * V i j * x j` in `ZMod 2`
associated to an integer square matrix `V` on a finite index type `ι`. -/
def seifertModTwoQuad {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (x : ι → ZMod 2) : ZMod 2 :=
  ∑ i : ι, ∑ j : ι, x i * (V i j : ZMod 2) * x j

/-- Defining formula for `seifertModTwoQuad`. -/
theorem seifertModTwoQuad_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    seifertModTwoQuad V x = ∑ i : ι, ∑ j : ι, x i * (V i j : ZMod 2) * x j := rfl

/-- Evaluating `seifertModTwoQuad V` on the modulo-`2` reduction of an integer vector `x : ι → ℤ`
reduces the integer quadratic form `∑ i, ∑ j, x i * V i j * x j` modulo `2`. -/
theorem seifertModTwoQuad_intCast {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (x : ι → ℤ) :
    seifertModTwoQuad V (fun i ↦ (x i : ZMod 2)) =
      ((∑ i : ι, ∑ j : ι, x i * V i j * x j : ℤ) : ZMod 2) := by
  simp [seifertModTwoQuad]

/-- Vector-matrix dot-product expression `x ⬝ᵥ V_{mod 2} *ᵥ x` for `seifertModTwoQuad`. -/
theorem seifertModTwoQuad_eq_dotProduct {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    (x : ι → ZMod 2) :
    seifertModTwoQuad V x = x ⬝ᵥ V.map (Int.castRingHom (ZMod 2)) *ᵥ x := by
  simp [seifertModTwoQuad, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The modulo-`2` Seifert quadratic form vanishes on the zero vector. -/
@[simp, grind =]
theorem seifertModTwoQuad_zero {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertModTwoQuad V 0 = 0 := by simp [seifertModTwoQuad]

/-- On an empty index type, the modulo-`2` Seifert quadratic form vanishes identically. -/
@[simp, grind =]
theorem seifertModTwoQuad_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (V : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    seifertModTwoQuad V x = 0 := by simp [seifertModTwoQuad]

/-- Homogeneous degree-`2` scaling `q_V(c • x) = c ^ 2 * q_V(x)` over `ZMod 2`. -/
theorem seifertModTwoQuad_smul {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (c : ZMod 2)
    (x : ι → ZMod 2) : seifertModTwoQuad V (c • x) = c ^ 2 * seifertModTwoQuad V x := by
  simp only [seifertModTwoQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The polar bilinear form `B_V : BilinForm (ZMod 2) (ι → ZMod 2)` of `seifertModTwoQuad V`,
represented by the modulo-`2` skew-symmetric intersection matrix `(V - Vᵀ).map (Int.castRingHom _)`.
-/
def seifertModTwoBilin {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) :=
  Matrix.toBilin'Aux ((V - Vᵀ).map (Int.castRingHom (ZMod 2)))

/-- Defining formula for `seifertModTwoBilin`. -/
theorem seifertModTwoBilin_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertModTwoBilin V = Matrix.toBilin'Aux ((V - Vᵀ).map (Int.castRingHom (ZMod 2))) := rfl

/-- Identification of `seifertModTwoBilin` with `Matrix.toBilin'` under `[DecidableEq ι]`. -/
theorem seifertModTwoBilin_eq_toBilin' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) :
    seifertModTwoBilin V = Matrix.toBilin' ((V - Vᵀ).map (Int.castRingHom (ZMod 2))) := rfl

/-- Explicit coordinate expansion of `seifertModTwoBilin V x y`. -/
@[simp, grind =]
theorem seifertModTwoBilin_apply {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    (x y : ι → ZMod 2) : seifertModTwoBilin V x y =
      ∑ i : ι, ∑ j : ι, x i * ((V i j : ZMod 2) - (V j i : ZMod 2)) * y j := by
  simp only [seifertModTwoBilin, Matrix.toBilin'Aux, Matrix.toLinearMap₂'Aux,
    LinearMap.mk₂'ₛₗ_apply, RingHom.id_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Int.coe_castRingHom, Int.cast_sub]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Polar identity `q_V(x + y) = q_V(x) + q_V(y) + B_V(x, y)` in `ZMod 2`. -/
theorem seifertModTwoQuad_add {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (x y : ι → ZMod 2) :
    seifertModTwoQuad V (x + y) =
      seifertModTwoQuad V x + seifertModTwoQuad V y + seifertModTwoBilin V x y := by
  have hsub : ∀ u v : ZMod 2, u - v = u + v := by decide
  simp only [seifertModTwoQuad, seifertModTwoBilin_apply, Pi.add_apply, hsub]
  have hexp : ∀ i j : ι, (x i + y i) * (V i j : ZMod 2) * (x j + y j) =
      x i * (V i j : ZMod 2) * x j + y i * (V i j : ZMod 2) * y j +
        (x i * (V i j : ZMod 2) * y j + y i * (V i j : ZMod 2) * x j) := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (f := fun i j ↦ y i * (V i j : ZMod 2) * x j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The polar bilinear form `seifertModTwoBilin V` is alternating (`B_V(x, x) = 0`). -/
theorem isAlt_seifertModTwoBilin {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    (seifertModTwoBilin V).IsAlt := fun x ↦ by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have h := seifertModTwoQuad_add V x x
  have hx0 : x + x = 0 := by ext i; exact h2 (x i)
  rw [hx0, seifertModTwoQuad_zero, h2, zero_add] at h
  exact h.symm

/-- Simultaneous bijective reindexing along `e : κ ≃ ι` pulls back `seifertModTwoQuad V` along
`e.symm`. -/
@[simp, grind =]
theorem seifertModTwoQuad_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (V : Matrix ι ι ℤ) (x : κ → ZMod 2) :
    seifertModTwoQuad (V.submatrix e e) x = seifertModTwoQuad V (x ∘ e.symm) := by
  simp only [seifertModTwoQuad, submatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [e.symm_apply_apply]
  exact Fintype.sum_equiv e _ _ fun l ↦ by rw [e.symm_apply_apply]

/-- Behavior of `seifertModTwoQuad` under matrix congruence `P * V * Pᵀ`. -/
theorem seifertModTwoQuad_congr {ι : Type*} [Fintype ι] (P V : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    seifertModTwoQuad (P * V * Pᵀ) x =
      seifertModTwoQuad V ((Pᵀ.map (Int.castRingHom (ZMod 2))).mulVec x) := by
  rw [seifertModTwoQuad_eq_dotProduct, seifertModTwoQuad_eq_dotProduct,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, ← Matrix.transpose_map]

/-- Transposing `V` leaves `seifertModTwoQuad V` unchanged. -/
@[simp, grind =]
theorem seifertModTwoQuad_transpose {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    seifertModTwoQuad Vᵀ x = seifertModTwoQuad V x := by
  simp only [seifertModTwoQuad, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Negating `V` leaves `seifertModTwoQuad V` unchanged. -/
@[simp, grind =]
theorem seifertModTwoQuad_neg {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    seifertModTwoQuad (-V) x = seifertModTwoQuad V x := by
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  simp only [seifertModTwoQuad, Matrix.neg_apply, Int.cast_neg, hneg]

/-- On a `2 × 2` block matrix with symmetric off-diagonal blocks `W₁₂ = B` and `W₂₁ = Bᵀ`, the
modulo-`2` quadratic form splits orthogonally across the two blocks. -/
theorem seifertModTwoQuad_fromBlocks_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (U : Matrix κ κ ℤ)
    (u : ι → ZMod 2) (v : κ → ZMod 2) :
    seifertModTwoQuad (Matrix.fromBlocks A B Bᵀ U) (Sum.elim u v) =
      seifertModTwoQuad A u + seifertModTwoQuad U v := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  simp only [seifertModTwoQuad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    transpose_apply, Finset.sum_add_distrib]
  have hcross : (∑ i : ι, ∑ j : κ, u i * (B i j : ZMod 2) * v j) +
      (∑ j : κ, ∑ i : ι, v j * (B i j : ZMod 2) * u i) = 0 := by
    rw [Finset.sum_comm (f := fun j i ↦ v j * (B i j : ZMod 2) * u i), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm : v j * (B i j : ZMod 2) * u i = u i * (B i j : ZMod 2) * v j := by ring
    rw [hm, h2]
  calc (∑ a₁, ∑ a₁_1, u a₁ * (A a₁ a₁_1 : ZMod 2) * u a₁_1 +
        ∑ a₂, ∑ a₁, v a₂ * (B a₁ a₂ : ZMod 2) * u a₁) +
      (∑ a₁, ∑ a₂, u a₁ * (B a₁ a₂ : ZMod 2) * v a₂ +
        ∑ a₂, ∑ a₂_1, v a₂ * (U a₂ a₂_1 : ZMod 2) * v a₂_1)
      = (∑ a₁, ∑ a₁_1, u a₁ * (A a₁ a₁_1 : ZMod 2) * u a₁_1 +
          ∑ a₂, ∑ a₂_1, v a₂ * (U a₂ a₂_1 : ZMod 2) * v a₂_1) +
        ((∑ i, ∑ j, u i * (B i j : ZMod 2) * v j) +
          ∑ j, ∑ i, v j * (B i j : ZMod 2) * u i) := by ring
    _ = _ := by rw [hcross, add_zero]

/-- Orthogonal block sum decomposes `seifertModTwoQuad` additively across the two blocks. -/
@[simp, grind =]
theorem seifertModTwoQuad_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) (u : ι → ZMod 2) (v : κ → ZMod 2) :
    seifertModTwoQuad (Matrix.fromBlocks V 0 0 W) (Sum.elim u v) =
      seifertModTwoQuad V u + seifertModTwoQuad W v := by
  simpa using seifertModTwoQuad_fromBlocks_symm V 0 W u v

end ModTwoQuadraticForm

/-! ### Arf Gauss sum, Arf invariant, and symplectic basis evaluation -/

section ArfGaussSum

/-- The Arf Gauss sum `G(V) = ∑ x : ι → ZMod 2, (-1) ^ (q_V(x)).val` of an integer square matrix
`V` on a finite index type `ι`. -/
noncomputable def seifertArfGaussSum {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : ℤ := by
  classical exact ∑ x : ι → ZMod 2, (-1 : ℤ) ^ (seifertModTwoQuad V x).val

/-- Defining formula for `seifertArfGaussSum`. -/
theorem seifertArfGaussSum_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    seifertArfGaussSum V = ∑ x : ι → ZMod 2, (-1 : ℤ) ^ (seifertModTwoQuad V x).val := by
  classical dsimp only [seifertArfGaussSum]; congr!

/-- The `ZMod 2`-valued Arf invariant of an integer square matrix `V`, defined via the sign of the
Arf Gauss sum (`1` when `seifertArfGaussSum V < 0` and `0` otherwise). -/
noncomputable def seifertArfInvariant {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : ZMod 2 :=
  if seifertArfGaussSum V < 0 then 1 else 0

/-- Defining formula for `seifertArfInvariant`. -/
theorem seifertArfInvariant_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertArfInvariant V = if seifertArfGaussSum V < 0 then 1 else 0 := rfl

/-- On an empty index type, the Arf Gauss sum equals `1`. -/
@[simp, grind =]
theorem seifertArfGaussSum_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (V : Matrix ι ι ℤ) :
    seifertArfGaussSum V = 1 := by classical rw [seifertArfGaussSum_def]; simp

/-- On an empty index type, the Seifert Arf invariant vanishes. -/
@[simp, grind =]
theorem seifertArfInvariant_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (V : Matrix ι ι ℤ) :
    seifertArfInvariant V = 0 := by simp [seifertArfInvariant]

private lemma neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  revert x y; decide

private lemma neg_one_pow_val_sum {α : Type*} (s : Finset α) (h : α → ZMod 2) :
    (-1 : ℤ) ^ (∑ r ∈ s, h r).val = ∏ r ∈ s, (-1 : ℤ) ^ (h r).val := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, neg_one_pow_val_add, ih]

/-- Four-element Gauss sum on a single hyperbolic plane over `ZMod 2`. -/
theorem sum_plane_arf_gauss (a b : ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * a + p.2 * b + p.1 * p.2).val =
      2 * (-1 : ℤ) ^ (a * b).val := by
  revert a b; decide

private lemma seifertModTwoQuad_sum_symplecticBasis {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    {g : ℕ} (b : Module.Basis (Fin g ⊕ Fin g) (ZMod 2) (ι → ZMod 2))
    (hb : LinearMap.BilinForm.toMatrix b (seifertModTwoBilin V) = Matrix.J (Fin g) (ZMod 2))
    (u v : Fin g → ZMod 2) :
    seifertModTwoQuad V (∑ r : Fin g, (u r • b (Sum.inl r) + v r • b (Sum.inr r))) =
      ∑ r : Fin g, (u r * seifertModTwoQuad V (b (Sum.inl r)) +
        v r * seifertModTwoQuad V (b (Sum.inr r)) + u r * v r) := by
  have hc2 : ∀ c : ZMod 2, c ^ 2 = c := by decide
  have hB : ∀ p q : Fin g ⊕ Fin g,
      seifertModTwoBilin V (b p) (b q) = Matrix.J (Fin g) (ZMod 2) p q :=
    fun p q ↦ by rw [← hb, LinearMap.BilinForm.toMatrix_apply]
  suffices hfin : ∀ s : Finset (Fin g),
      seifertModTwoQuad V (∑ r ∈ s, (u r • b (Sum.inl r) + v r • b (Sum.inr r))) =
        ∑ r ∈ s, (u r * seifertModTwoQuad V (b (Sum.inl r)) +
          v r * seifertModTwoQuad V (b (Sum.inr r)) + u r * v r) from hfin Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, seifertModTwoQuad_add, ih]
      have horth : seifertModTwoBilin V (u a • b (Sum.inl a) + v a • b (Sum.inr a))
          (∑ r ∈ s, (u r • b (Sum.inl r) + v r • b (Sum.inr r))) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have har : a ≠ r := fun h ↦ ha (h ▸ hr)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB]
        simp [Matrix.J, har]
      have hpair : seifertModTwoQuad V (u a • b (Sum.inl a) + v a • b (Sum.inr a)) =
          u a * seifertModTwoQuad V (b (Sum.inl a)) +
            v a * seifertModTwoQuad V (b (Sum.inr a)) + u a * v a := by
        rw [seifertModTwoQuad_add, seifertModTwoQuad_smul, seifertModTwoQuad_smul, hc2, hc2]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hB]
        have hJ : Matrix.J (Fin g) (ZMod 2) (Sum.inl a) (Sum.inr a) = 1 := by simp [Matrix.J]
        rw [hJ, mul_one, mul_comm (v a) (u a)]
      rw [horth, add_zero, hpair]

/-- **Symplectic-basis evaluation of the Arf Gauss sum**: in any symplectic basis
`b : Basis (Fin g ⊕ Fin g) (ZMod 2) (ι → ZMod 2)` of `seifertModTwoBilin V`
(`toMatrix b (seifertModTwoBilin V) = Matrix.J (Fin g) (ZMod 2)`), the Gauss sum equals
`(-1) ^ (∑ r, q_V(b (inl r)) * q_V(b (inr r))).val * 2 ^ g`. -/
theorem seifertArfGaussSum_eq_of_toMatrix_eq_J {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    {g : ℕ} (b : Module.Basis (Fin g ⊕ Fin g) (ZMod 2) (ι → ZMod 2))
    (hb : LinearMap.BilinForm.toMatrix b (seifertModTwoBilin V) = Matrix.J (Fin g) (ZMod 2)) :
    seifertArfGaussSum V = (-1 : ℤ) ^ (∑ r : Fin g,
      seifertModTwoQuad V (b (Sum.inl r)) * seifertModTwoQuad V (b (Sum.inr r))).val *
      (2 : ℤ) ^ g := by
  classical
  rw [seifertArfGaussSum_def]
  let ePair : (Fin g → ZMod 2 × ZMod 2) ≃ (Fin g ⊕ Fin g → ZMod 2) :=
    { toFun := fun f ↦ Sum.elim (fun r ↦ (f r).1) (fun r ↦ (f r).2)
      invFun := fun w r ↦ (w (Sum.inl r), w (Sum.inr r))
      left_inv := fun f ↦ by ext r <;> rfl
      right_inv := fun w ↦ by ext (r | r) <;> rfl }
  let e : (Fin g → ZMod 2 × ZMod 2) ≃ (ι → ZMod 2) := ePair.trans b.equivFun.symm.toEquiv
  rw [← e.sum_comp]
  have he : ∀ f : Fin g → ZMod 2 × ZMod 2,
      e f = ∑ r : Fin g, ((f r).1 • b (Sum.inl r) + (f r).2 • b (Sum.inr r)) := fun f ↦ by
    change b.equivFun.symm (Sum.elim (fun r ↦ (f r).1) (fun r ↦ (f r).2)) = _
    rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
  let φ : Fin g → ZMod 2 × ZMod 2 → ℤ := fun r p ↦
    (-1 : ℤ) ^ (p.1 * seifertModTwoQuad V (b (Sum.inl r)) +
      p.2 * seifertModTwoQuad V (b (Sum.inr r)) + p.1 * p.2).val
  have hterm : ∀ f : Fin g → ZMod 2 × ZMod 2,
      (-1 : ℤ) ^ (seifertModTwoQuad V (e f)).val = ∏ r : Fin g, φ r (f r) := fun f ↦ by
    rw [he f, seifertModTwoQuad_sum_symplecticBasis V b hb, neg_one_pow_val_sum]
  simp_rw [hterm, ← Fintype.prod_sum, φ, sum_plane_arf_gauss]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← neg_one_pow_val_sum, mul_comm]

private lemma arf_ite_eq_of_pow {s : ZMod 2} {m : ℤ} (hm : 0 < m) :
    (if (-1 : ℤ) ^ s.val * m < 0 then (1 : ZMod 2) else 0) = s := by
  rcases (by revert s; decide : s = 0 ∨ s = 1) with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_mul, ite_eq_right_iff, one_ne_zero]
    intro h; linarith
  · simp only [ZMod.val_one, pow_one, neg_one_mul, ite_eq_left_iff, zero_ne_one]
    intro h; linarith

/-- Whenever `seifertArfGaussSum V = (-1) ^ s.val * m` with `0 < m`, the Arf invariant
`seifertArfInvariant V` equals `s`. -/
theorem seifertArfInvariant_eq_of_gaussSum_eq {ι : Type*} [Fintype ι] {V : Matrix ι ι ℤ}
    {s : ZMod 2} {m : ℤ} (hm : 0 < m) (hG : seifertArfGaussSum V = (-1 : ℤ) ^ s.val * m) :
    seifertArfInvariant V = s := by
  rw [seifertArfInvariant_def, hG]
  exact arf_ite_eq_of_pow hm

/-- In any symplectic basis `b` of `seifertModTwoBilin V`, the Arf invariant equals the classical
Arf sum `∑ r, q_V(b (inl r)) * q_V(b (inr r))` in `ZMod 2`. -/
theorem seifertArfInvariant_eq_sum_symplecticBasis {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    {g : ℕ} (b : Module.Basis (Fin g ⊕ Fin g) (ZMod 2) (ι → ZMod 2))
    (hb : LinearMap.BilinForm.toMatrix b (seifertModTwoBilin V) = Matrix.J (Fin g) (ZMod 2)) :
    seifertArfInvariant V =
      ∑ r : Fin g, seifertModTwoQuad V (b (Sum.inl r)) * seifertModTwoQuad V (b (Sum.inr r)) :=
  seifertArfInvariant_eq_of_gaussSum_eq (by positivity)
    (seifertArfGaussSum_eq_of_toMatrix_eq_J V b hb)

/-- Nondegeneracy characterization: `seifertModTwoBilin V` is nondegenerate over `ZMod 2` if and
only if `(V - Vᵀ).det` is odd (`((V - Vᵀ).det : ZMod 2) ≠ 0`). -/
theorem nondegenerate_seifertModTwoBilin_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) :
    (seifertModTwoBilin V).Nondegenerate ↔ ((V - Vᵀ).det : ZMod 2) ≠ 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [seifertModTwoBilin_eq_toBilin',
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun (ZMod 2) ι)]
  change (LinearMap.BilinForm.toMatrix' (Matrix.toBilin'
    ((V - Vᵀ).map (Int.castRingHom (ZMod 2))))).det ≠ 0 ↔ _
  rw [LinearMap.BilinForm.toMatrix'_toBilin', ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Int.coe_castRingHom]

/-- Whenever `(V - Vᵀ).det` is odd, `(ι → ZMod 2)` admits a symplectic basis for
`seifertModTwoBilin V` and `ι` has even cardinality `2 * g`. -/
theorem exists_symplecticBasis_seifertModTwoBilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hodd : ((V - Vᵀ).det : ZMod 2) ≠ 0) :
    ∃ (g : ℕ) (b : Module.Basis (Fin g ⊕ Fin g) (ZMod 2) (ι → ZMod 2)),
      Fintype.card ι = 2 * g ∧
        LinearMap.BilinForm.toMatrix b (seifertModTwoBilin V) = Matrix.J (Fin g) (ZMod 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, b, hb⟩ := (isAlt_seifertModTwoBilin V).exists_basis_toMatrix_eq_J
    ((nondegenerate_seifertModTwoBilin_iff V).mpr hodd)
  have hfr := Module.finrank_eq_card_basis b
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hfr
  exact ⟨g, b, by omega, hb⟩

/-- Whenever `((V - Vᵀ).det : ZMod 2) ≠ 0`, the index set `ι` has even cardinality. -/
theorem even_card_of_det_sub_transpose_mod_two_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hodd : ((V - Vᵀ).det : ZMod 2) ≠ 0) :
    Even (Fintype.card ι) := by
  obtain ⟨g, -, hcard, -⟩ := exists_symplecticBasis_seifertModTwoBilin hodd
  exact ⟨g, by omega⟩

/-- **Gauss sum formula**: when `((V - Vᵀ).det : ZMod 2) ≠ 0`,
`seifertArfGaussSum V = (-1) ^ (seifertArfInvariant V).val * 2 ^ (Fintype.card ι / 2)`. -/
theorem seifertArfGaussSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hodd : ((V - Vᵀ).det : ZMod 2) ≠ 0) :
    seifertArfGaussSum V =
      (-1 : ℤ) ^ (seifertArfInvariant V).val * (2 : ℤ) ^ (Fintype.card ι / 2) := by
  obtain ⟨g, b, hcard, hb⟩ := exists_symplecticBasis_seifertModTwoBilin hodd
  have hdiv : Fintype.card ι / 2 = g := by omega
  rw [hdiv, seifertArfInvariant_eq_sum_symplecticBasis V b hb,
    seifertArfGaussSum_eq_of_toMatrix_eq_J V b hb]

/-- When `((V - Vᵀ).det : ZMod 2) ≠ 0`, the Arf Gauss sum `seifertArfGaussSum V` is nonzero. -/
theorem seifertArfGaussSum_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hodd : ((V - Vᵀ).det : ZMod 2) ≠ 0) :
    seifertArfGaussSum V ≠ 0 := by
  rw [seifertArfGaussSum_eq hodd]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))

end ArfGaussSum

/-! ### Structural closure and S-equivalence invariance -/

section ClosureAndSEquivalence

/-- Simultaneous bijective reindexing preserves `seifertArfGaussSum`. -/
@[simp, grind =]
theorem seifertArfGaussSum_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (V : Matrix ι ι ℤ) :
    seifertArfGaussSum (V.submatrix e e) = seifertArfGaussSum V := by
  classical
  rw [seifertArfGaussSum_def, seifertArfGaussSum_def]
  simp_rw [seifertModTwoQuad_submatrix_equiv]
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod 2))) _ _ fun _ ↦ rfl

/-- Simultaneous bijective reindexing preserves `seifertArfInvariant`. -/
@[simp, grind =]
theorem seifertArfInvariant_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (V : Matrix ι ι ℤ) :
    seifertArfInvariant (V.submatrix e e) = seifertArfInvariant V := by
  simp [seifertArfInvariant]

/-- Unimodular integer congruence `P * V * Pᵀ` (`IsUnit P.det`) preserves the Arf Gauss sum. -/
theorem seifertArfGaussSum_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    seifertArfGaussSum (P * V * Pᵀ) = seifertArfGaussSum V := by
  rw [seifertArfGaussSum_def, seifertArfGaussSum_def]
  let A : Matrix ι ι (ZMod 2) := Pᵀ.map (Int.castRingHom (ZMod 2))
  let B : Matrix ι ι (ZMod 2) := (P⁻¹)ᵀ.map (Int.castRingHom (ZMod 2))
  have hBA : B * A = 1 := by
    rw [← Matrix.map_mul, ← transpose_mul, Matrix.mul_nonsing_inv P hP, transpose_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hAB : A * B = 1 := by
    rw [← Matrix.map_mul, ← transpose_mul, Matrix.nonsing_inv_mul P hP, transpose_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  let e : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
    { toFun := A.mulVec, invFun := B.mulVec
      left_inv := fun x ↦ by rw [mulVec_mulVec, hBA, one_mulVec]
      right_inv := fun x ↦ by rw [mulVec_mulVec, hAB, one_mulVec] }
  simp_rw [seifertModTwoQuad_congr]
  exact e.sum_comp (fun x ↦ (-1 : ℤ) ^ (seifertModTwoQuad V x).val)

/-- Unimodular integer congruence `P * V * Pᵀ` (`IsUnit P.det`) preserves `seifertArfInvariant`. -/
theorem seifertArfInvariant_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℤ} (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    seifertArfInvariant (P * V * Pᵀ) = seifertArfInvariant V := by
  rw [seifertArfInvariant_def, seifertArfInvariant_def, seifertArfGaussSum_congr hP]

/-- Transposing `V` preserves `seifertArfGaussSum`. -/
@[simp, grind =]
theorem seifertArfGaussSum_transpose {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertArfGaussSum Vᵀ = seifertArfGaussSum V := by classical simp [seifertArfGaussSum_def]

/-- Transposing `V` preserves `seifertArfInvariant`. -/
@[simp, grind =]
theorem seifertArfInvariant_transpose {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertArfInvariant Vᵀ = seifertArfInvariant V := by simp [seifertArfInvariant]

/-- Negating `V` preserves `seifertArfGaussSum`. -/
@[simp, grind =]
theorem seifertArfGaussSum_neg {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertArfGaussSum (-V) = seifertArfGaussSum V := by classical simp [seifertArfGaussSum_def]

/-- Negating `V` preserves `seifertArfInvariant`. -/
@[simp, grind =]
theorem seifertArfInvariant_neg {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    seifertArfInvariant (-V) = seifertArfInvariant V := by simp [seifertArfInvariant]

/-- Multiplicativity of the Arf Gauss sum across block matrices with symmetric off-diagonal blocks
`W₁₂ = B` and `W₂₁ = Bᵀ`. -/
theorem seifertArfGaussSum_fromBlocks_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (U : Matrix κ κ ℤ) :
    seifertArfGaussSum (Matrix.fromBlocks A B Bᵀ U) =
      seifertArfGaussSum A * seifertArfGaussSum U := by
  classical
  rw [seifertArfGaussSum_def, seifertArfGaussSum_def, seifertArfGaussSum_def]
  let e : ((ι → ZMod 2) × (κ → ZMod 2)) ≃ (ι ⊕ κ → ZMod 2) :=
    (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)).symm
  have hreindex : (∑ z : ι ⊕ κ → ZMod 2,
      (-1 : ℤ) ^ (seifertModTwoQuad (Matrix.fromBlocks A B Bᵀ U) z).val) =
      ∑ p : (ι → ZMod 2) × (κ → ZMod 2),
        (-1 : ℤ) ^ (seifertModTwoQuad (Matrix.fromBlocks A B Bᵀ U) (e p)).val :=
    Fintype.sum_equiv e.symm _ _ fun z ↦ by rw [e.apply_symm_apply]
  rw [hreindex, Fintype.sum_prod_type]
  have hterm : ∀ (u : ι → ZMod 2) (v : κ → ZMod 2),
      (-1 : ℤ) ^ (seifertModTwoQuad (Matrix.fromBlocks A B Bᵀ U) (e (u, v))).val =
        (-1 : ℤ) ^ (seifertModTwoQuad A u).val * (-1 : ℤ) ^ (seifertModTwoQuad U v).val :=
    fun u v ↦ by
      change (-1 : ℤ) ^ (seifertModTwoQuad (Matrix.fromBlocks A B Bᵀ U) (Sum.elim u v)).val = _
      rw [seifertModTwoQuad_fromBlocks_symm, neg_one_pow_val_add]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Orthogonal block sum multiplies `seifertArfGaussSum`. -/
@[simp, grind =]
theorem seifertArfGaussSum_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    seifertArfGaussSum (Matrix.fromBlocks V 0 0 W) =
      seifertArfGaussSum V * seifertArfGaussSum W := by
  simpa using seifertArfGaussSum_fromBlocks_symm V 0 W

/-- Additivity of `seifertArfInvariant` under block sum with symmetric off-diagonal blocks whenever
both diagonal blocks have nondegenerate modulo-`2` intersection forms. -/
theorem seifertArfInvariant_fromBlocks_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ} {U : Matrix κ κ ℤ} (B : Matrix ι κ ℤ)
    (hA : ((A - Aᵀ).det : ZMod 2) ≠ 0) (hU : ((U - Uᵀ).det : ZMod 2) ≠ 0) :
    seifertArfInvariant (Matrix.fromBlocks A B Bᵀ U) =
      seifertArfInvariant A + seifertArfInvariant U := by
  obtain ⟨gA, -, hcA, -⟩ := exists_symplecticBasis_seifertModTwoBilin hA
  obtain ⟨gU, -, hcU, -⟩ := exists_symplecticBasis_seifertModTwoBilin hU
  have hGA := seifertArfGaussSum_eq hA
  have hGU := seifertArfGaussSum_eq hU
  rw [(by omega : Fintype.card ι / 2 = gA)] at hGA
  rw [(by omega : Fintype.card κ / 2 = gU)] at hGU
  have hprod : seifertArfGaussSum (Matrix.fromBlocks A B Bᵀ U) =
      (-1 : ℤ) ^ (seifertArfInvariant A + seifertArfInvariant U).val * (2 : ℤ) ^ (gA + gU) := by
    rw [seifertArfGaussSum_fromBlocks_symm, hGA, hGU, neg_one_pow_val_add, pow_add]; ring
  exact seifertArfInvariant_eq_of_gaussSum_eq (by positivity) hprod

/-- **Orthogonal-sum additivity of `seifertArfInvariant`**: when both `V` and `W` have odd
intersection-form determinants, `Arf(V ⊕ W) = Arf(V) + Arf(W)`. -/
theorem seifertArfInvariant_fromBlocks_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ}
    (hV : ((V - Vᵀ).det : ZMod 2) ≠ 0) (hW : ((W - Wᵀ).det : ZMod 2) ≠ 0) :
    seifertArfInvariant (Matrix.fromBlocks V 0 0 W) =
      seifertArfInvariant V + seifertArfInvariant W := by
  simpa using seifertArfInvariant_fromBlocks_symm (B := 0) hV hW

private lemma enlarge_plane_sum (u : ZMod 2) :
    ∑ y : Fin 2 → ZMod 2, (-1 : ℤ) ^ (u * y 0 + y 0 * y 1).val = 2 := by
  revert u; decide

/-- **Unconditional column-enlargement Gauss sum**: for every integer square matrix `V` and column
vector `ξ`, `seifertArfGaussSum (enlargeColumn V ξ) = 2 * seifertArfGaussSum V`. -/
@[simp, grind =]
theorem seifertArfGaussSum_enlargeColumn {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertArfGaussSum (enlargeColumn V ξ) = 2 * seifertArfGaussSum V := by
  classical
  rw [seifertArfGaussSum_def, seifertArfGaussSum_def]
  let e : ((ι → ZMod 2) × (Fin 2 → ZMod 2)) ≃ (ι ⊕ Fin 2 → ZMod 2) :=
    (Equiv.sumArrowEquivProdArrow ι (Fin 2) (ZMod 2)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hquad : ∀ y : Fin 2 → ZMod 2, seifertModTwoQuad (enlargeColumn V ξ) (e (x, y)) =
      seifertModTwoQuad V x + ((∑ i : ι, x i * (ξ i : ZMod 2)) * y 0 + y 0 * y 1) := fun y ↦ by
    change seifertModTwoQuad (enlargeColumn V ξ) (Sum.elim x y) = _
    simp only [seifertModTwoQuad, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      Sum.elim_inl, Sum.elim_inr, enlargeColumn_apply_inl_inl, enlargeColumn_apply_inl_inr_zero,
      enlargeColumn_apply_inl_inr_one, enlargeColumn_apply_inr_inl,
      enlargeColumn_apply_inr_zero_inr_zero, enlargeColumn_apply_inr_zero_inr_one,
      enlargeColumn_apply_inr_one_inr_zero, enlargeColumn_apply_inr_one_inr_one,
      Int.cast_zero, Int.cast_one, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_mul]
  have hinner :
      ∑ y : Fin 2 → ZMod 2, (-1 : ℤ) ^ (seifertModTwoQuad (enlargeColumn V ξ) (e (x, y))).val =
        (-1 : ℤ) ^ (seifertModTwoQuad V x).val *
          ∑ y : Fin 2 → ZMod 2,
            (-1 : ℤ) ^ ((∑ i : ι, x i * (ξ i : ZMod 2)) * y 0 + y 0 * y 1).val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hquad, neg_one_pow_val_add]
  rw [hinner, enlarge_plane_sum, mul_comm]

/-- **Unconditional row-enlargement Gauss sum**: for every integer square matrix `V` and row
vector `η`, `seifertArfGaussSum (enlargeRow V η) = 2 * seifertArfGaussSum V`. -/
@[simp, grind =]
theorem seifertArfGaussSum_enlargeRow {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    seifertArfGaussSum (enlargeRow V η) = 2 * seifertArfGaussSum V := by
  rw [enlargeRow_def, seifertArfGaussSum_transpose, seifertArfGaussSum_enlargeColumn,
    seifertArfGaussSum_transpose]

/-- **Unconditional column-enlargement invariance of `seifertArfInvariant`**. -/
@[simp, grind =]
theorem seifertArfInvariant_enlargeColumn {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertArfInvariant (enlargeColumn V ξ) = seifertArfInvariant V := by
  rw [seifertArfInvariant_def, seifertArfInvariant_def, seifertArfGaussSum_enlargeColumn]
  have hlt : (2 * seifertArfGaussSum V < 0) ↔ (seifertArfGaussSum V < 0) := by omega
  simp [hlt]

/-- **Unconditional row-enlargement invariance of `seifertArfInvariant`**. -/
@[simp, grind =]
theorem seifertArfInvariant_enlargeRow {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    seifertArfInvariant (enlargeRow V η) = seifertArfInvariant V := by
  rw [enlargeRow_def, seifertArfInvariant_transpose, seifertArfInvariant_enlargeColumn,
    seifertArfInvariant_transpose]

/-- Canonically reindexed column enlargement doubles `seifertArfGaussSum`. -/
@[simp, grind =]
theorem seifertArfGaussSum_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    seifertArfGaussSum (enlargeColumnFin V ξ) = 2 * seifertArfGaussSum V := by
  rw [enlargeColumnFin_def, seifertArfGaussSum_submatrix_equiv, seifertArfGaussSum_enlargeColumn]

/-- Canonically reindexed row enlargement doubles `seifertArfGaussSum`. -/
@[simp, grind =]
theorem seifertArfGaussSum_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) :
    seifertArfGaussSum (enlargeRowFin V η) = 2 * seifertArfGaussSum V := by
  rw [enlargeRowFin_def, seifertArfGaussSum_submatrix_equiv, seifertArfGaussSum_enlargeRow]

/-- Canonically reindexed column enlargement preserves `seifertArfInvariant`. -/
@[simp, grind =]
theorem seifertArfInvariant_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (ξ : Fin n → ℤ) : seifertArfInvariant (enlargeColumnFin V ξ) = seifertArfInvariant V := by
  rw [enlargeColumnFin_def, seifertArfInvariant_submatrix_equiv, seifertArfInvariant_enlargeColumn]

/-- Canonically reindexed row enlargement preserves `seifertArfInvariant`. -/
@[simp, grind =]
theorem seifertArfInvariant_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) :
    seifertArfInvariant (enlargeRowFin V η) = seifertArfInvariant V := by
  rw [enlargeRowFin_def, seifertArfInvariant_submatrix_equiv, seifertArfInvariant_enlargeRow]

/-- Every elementary S-equivalence move preserves `seifertArfInvariant` unconditionally. -/
theorem IntegralSquareMatrix.IsMove.seifertArfInvariant_eq {X Y : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.IsMove X Y) : seifertArfInvariant X.2 = seifertArfInvariant Y.2 := by
  cases h with
  | congr V P hP => exact (seifertArfInvariant_congr hP V).symm
  | enlargeColumn V ξ => exact (seifertArfInvariant_enlargeColumnFin V ξ).symm
  | enlargeRow V η => exact (seifertArfInvariant_enlargeRowFin V η).symm

/-- **S-equivalence invariance of `seifertArfInvariant`**: any two S-equivalent integral square
matrices have equal Arf invariants, with no determinant hypothesis. -/
theorem IntegralSquareMatrix.SEquivalent.seifertArfInvariant_eq {X Y : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.SEquivalent X Y) :
    seifertArfInvariant X.2 = seifertArfInvariant Y.2 :=
  Relation.eqvGen_le
    (r' := Setoid.ker fun Z : IntegralSquareMatrix ↦ seifertArfInvariant Z.2)
    (fun _ _ hmove ↦ hmove.seifertArfInvariant_eq) X Y h

end ClosureAndSEquivalence

end TauCeti.KnotTheory
