module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Redheffer Star Product of Block Matrices

This module defines the Redheffer star product of two conformable $2 \times 2$ block matrices
over a commutative ring and establishes its block projections, internal-variable elimination
identities, wave-scattering cascade characterization, and unilateral (zero-feedback)
specialization.

## Main declarations

- `Matrix.redhefferStar`: the Redheffer star product of block matrices
  $P \in M_{(m \oplus n) \times (m \oplus n)}(R)$ and
  $Q \in M_{(n \oplus p) \times (n \oplus p)}(R)$.
- `Matrix.isUnit_one_sub_mul_iff`: loop-invertibility equivalence
  $\mathrm{IsUnit}(I - Q_{11} P_{22}) \iff \mathrm{IsUnit}(I - P_{22} Q_{11})$ over a
  commutative ring.
- `Matrix.mul_one_sub_inv_eq`: Searle push-through identity
  $A (I - B A)^{-1} = (I - A B)^{-1} A$ for invertible feedback loops.
- `Matrix.redhefferStar_internal_waves`: closed-form elimination of the internal junction
  vectors $a_2, b_2$ in a coupled two-block linear system.
- `Matrix.redhefferStar_mulVec`: exterior port relation
  $\begin{bmatrix} b_1 \\ a_3 \end{bmatrix} = (P \star Q) \begin{bmatrix} a_1 \\ b_3 \end{bmatrix}$
  for the cascade of two multiport block matrices.
- `Matrix.redhefferStar_of_unilateral`: unconditional simplification when the first block
  matrix is strictly unilateral ($P_{11} = 0$, $P_{12} = 0$, $P_{22} = 0$).

## References

* Matteo Nerini, Bruno Clerckx, *Physically Consistent Modeling of Stacked Intelligent
  Metasurfaces Implemented with Beyond Diagonal RIS*, arXiv:2402.12602 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

section LoopIdentities

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {R : Type*} [CommRing R]

private lemma one_sub_mul_right_inv_aux {A : Matrix m n R} {B : Matrix n m R}
    {U : Matrix n n R} (hU : (1 - B * A) * U = 1) :
    (1 - A * B) * (1 + A * U * B) = 1 := by
  calc
    (1 - A * B) * (1 + A * U * B) =
        1 + (A * U * B - (A * B + A * B * (A * U * B))) := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    _ = 1 + (A * ((1 - B * A) * U) * B - A * B) := by
      have hterm : A * B * (A * U * B) = A * (B * A * U) * B := by
        simp only [Matrix.mul_assoc]
      rw [hterm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    _ = 1 := by rw [hU, Matrix.mul_one, sub_self, add_zero]

private lemma one_sub_mul_left_inv_aux {A : Matrix m n R} {B : Matrix n m R}
    {U : Matrix n n R} (hU : U * (1 - B * A) = 1) :
    (1 + A * U * B) * (1 - A * B) = 1 := by
  calc
    (1 + A * U * B) * (1 - A * B) =
        1 + (A * U * B - (A * B + A * U * B * (A * B))) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      abel
    _ = 1 + (A * (U * (1 - B * A)) * B - A * B) := by
      have hterm : A * U * B * (A * B) = A * (U * (B * A)) * B := by
        simp only [Matrix.mul_assoc]
      rw [hterm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
      abel
    _ = 1 := by rw [hU, Matrix.mul_one, sub_self, add_zero]

/-- Loop-invertibility equivalence for rectangular matrix products: `1 - B * A` is a unit if
and only if `1 - A * B` is a unit. -/
theorem isUnit_one_sub_mul_iff (A : Matrix m n R) (B : Matrix n m R) :
    IsUnit (1 - B * A) ↔ IsUnit (1 - A * B) := by
  constructor
  · rintro ⟨u, hu⟩
    have hL : (↑u⁻¹ : Matrix n n R) * (1 - B * A) = 1 := by rw [← hu]; exact u.inv_mul
    have hR : (1 - B * A) * (↑u⁻¹ : Matrix n n R) = 1 := by rw [← hu]; exact u.mul_inv
    exact ⟨⟨1 - A * B, 1 + A * (↑u⁻¹ : Matrix n n R) * B,
      one_sub_mul_right_inv_aux hR, one_sub_mul_left_inv_aux hL⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hL : (↑u⁻¹ : Matrix m m R) * (1 - A * B) = 1 := by rw [← hu]; exact u.inv_mul
    have hR : (1 - A * B) * (↑u⁻¹ : Matrix m m R) = 1 := by rw [← hu]; exact u.mul_inv
    exact ⟨⟨1 - B * A, 1 + B * (↑u⁻¹ : Matrix m m R) * A,
      one_sub_mul_right_inv_aux hR, one_sub_mul_left_inv_aux hL⟩, rfl⟩

/-- Searle push-through identity: if `1 - B * A` is invertible, then
`A * (1 - B * A)⁻¹ = (1 - A * B)⁻¹ * A`. -/
theorem mul_one_sub_inv_eq {A : Matrix m n R} {B : Matrix n m R}
    (h : IsUnit (1 - B * A)) :
    A * (1 - B * A)⁻¹ = (1 - A * B)⁻¹ * A := by
  have hdet : IsUnit (1 - B * A).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hdet' : IsUnit (1 - A * B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_one_sub_mul_iff A B).mp h)
  have hL : (1 - A * B) * (A * (1 - B * A)⁻¹) = (A * (1 - B * A)) * (1 - B * A)⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at hL
  calc
    A * (1 - B * A)⁻¹ = (1 : Matrix m m R) * (A * (1 - B * A)⁻¹) := by rw [Matrix.one_mul]
    _ = ((1 - A * B)⁻¹ * (1 - A * B)) * (A * (1 - B * A)⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ hdet']
    _ = (1 - A * B)⁻¹ * ((1 - A * B) * (A * (1 - B * A)⁻¹)) := by rw [Matrix.mul_assoc]
    _ = (1 - A * B)⁻¹ * A := by rw [hL]

end LoopIdentities

section RedhefferDef

variable {m n p : Type*} [Fintype n] [DecidableEq n]
variable {R : Type*} [CommRing R]

/-- The Redheffer star product of two $2 \times 2$ block matrices
`P : Matrix (m ⊕ n) (m ⊕ n) R` and `Q : Matrix (n ⊕ p) (n ⊕ p) R`.
When `1 - Q.toBlocks₁₁ * P.toBlocks₂₂` and `1 - P.toBlocks₂₂ * Q.toBlocks₁₁` are invertible,
`redhefferStar P Q` represents the exterior scattering matrix of the cascade obtained by
coupling the second port group of `P` to the first port group of `Q`. -/
@[expose] noncomputable def redhefferStar
    (P : Matrix (m ⊕ n) (m ⊕ n) R) (Q : Matrix (n ⊕ p) (n ⊕ p) R) :
    Matrix (m ⊕ p) (m ⊕ p) R :=
  fromBlocks
    (P.toBlocks₁₁ + P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ *
      Q.toBlocks₁₁ * P.toBlocks₂₁)
    (P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂)
    (Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁)
    (Q.toBlocks₂₂ + Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ *
      P.toBlocks₂₂ * Q.toBlocks₁₂)

/-- Definitional unfolding lemma for `Matrix.redhefferStar`. -/
theorem redhefferStar_def (P : Matrix (m ⊕ n) (m ⊕ n) R) (Q : Matrix (n ⊕ p) (n ⊕ p) R) :
    redhefferStar P Q = fromBlocks
      (P.toBlocks₁₁ + P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ *
        Q.toBlocks₁₁ * P.toBlocks₂₁)
      (P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂)
      (Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁)
      (Q.toBlocks₂₂ + Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ *
        P.toBlocks₂₂ * Q.toBlocks₁₂) :=
  rfl

@[simp]
theorem redhefferStar_toBlocks₁₁ (P : Matrix (m ⊕ n) (m ⊕ n) R)
    (Q : Matrix (n ⊕ p) (n ⊕ p) R) :
    (redhefferStar P Q).toBlocks₁₁ =
      P.toBlocks₁₁ + P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ *
        Q.toBlocks₁₁ * P.toBlocks₂₁ :=
  rfl

@[simp]
theorem redhefferStar_toBlocks₁₂ (P : Matrix (m ⊕ n) (m ⊕ n) R)
    (Q : Matrix (n ⊕ p) (n ⊕ p) R) :
    (redhefferStar P Q).toBlocks₁₂ =
      P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂ :=
  rfl

@[simp]
theorem redhefferStar_toBlocks₂₁ (P : Matrix (m ⊕ n) (m ⊕ n) R)
    (Q : Matrix (n ⊕ p) (n ⊕ p) R) :
    (redhefferStar P Q).toBlocks₂₁ =
      Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁ :=
  rfl

@[simp]
theorem redhefferStar_toBlocks₂₂ (P : Matrix (m ⊕ n) (m ⊕ n) R)
    (Q : Matrix (n ⊕ p) (n ⊕ p) R) :
    (redhefferStar P Q).toBlocks₂₂ =
      Q.toBlocks₂₂ + Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ *
        P.toBlocks₂₂ * Q.toBlocks₁₂ :=
  rfl

omit [DecidableEq n] in
private lemma block_mulVec_unpack {r c : Type*} [Fintype c]
    (M : Matrix (r ⊕ n) (c ⊕ n) R) (x₁ : c → R) (x₂ : n → R)
    (y₁ : r → R) (y₂ : n → R) (h : M *ᵥ Sum.elim x₁ x₂ = Sum.elim y₁ y₂) :
    M.toBlocks₁₁ *ᵥ x₁ + M.toBlocks₁₂ *ᵥ x₂ = y₁ ∧
      M.toBlocks₂₁ *ᵥ x₁ + M.toBlocks₂₂ *ᵥ x₂ = y₂ := by
  have hM : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *ᵥ
      Sum.elim x₁ x₂ = Sum.elim y₁ y₂ := by
    rwa [fromBlocks_toBlocks]
  rw [fromBlocks_mulVec] at hM
  refine ⟨?_, ?_⟩
  · ext i
    have h1 := congr_fun hM (Sum.inl i)
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at h1
    exact h1
  · ext j
    have h2 := congr_fun hM (Sum.inr j)
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at h2
    exact h2

/-- Elimination of internal junction vectors in a coupled two-block linear system:
if `P *ᵥ Sum.elim a₁ a₂ = Sum.elim b₁ b₂` and `Q *ᵥ Sum.elim b₂ b₃ = Sum.elim a₂ a₃` with
`IsUnit (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)`, then `a₂` and `b₂` are uniquely determined as
linear combinations of `a₁` and `b₃`. -/
theorem redhefferStar_internal_waves [Fintype m] [Fintype p]
    {P : Matrix (m ⊕ n) (m ⊕ n) R} {Q : Matrix (n ⊕ p) (n ⊕ p) R}
    (hLoop : IsUnit (1 - Q.toBlocks₁₁ * P.toBlocks₂₂))
    {a₁ b₁ : m → R} {a₂ b₂ : n → R} {a₃ b₃ : p → R}
    (hP : P *ᵥ Sum.elim a₁ a₂ = Sum.elim b₁ b₂)
    (hQ : Q *ᵥ Sum.elim b₂ b₃ = Sum.elim a₂ a₃) :
    a₂ = ((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₁ * P.toBlocks₂₁) *ᵥ a₁ +
        ((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂) *ᵥ b₃ ∧
      b₂ = ((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁) *ᵥ a₁ +
        ((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₂ * Q.toBlocks₁₂) *ᵥ b₃ := by
  classical
  obtain ⟨_, hP₂⟩ := block_mulVec_unpack P a₁ a₂ b₁ b₂ hP
  obtain ⟨hQ₁, _⟩ := block_mulVec_unpack Q b₂ b₃ a₂ a₃ hQ
  have hLoop' : IsUnit (1 - P.toBlocks₂₂ * Q.toBlocks₁₁) :=
    (isUnit_one_sub_mul_iff P.toBlocks₂₂ Q.toBlocks₁₁).mp hLoop
  have hdet : IsUnit (1 - Q.toBlocks₁₁ * P.toBlocks₂₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hLoop
  have hdet' : IsUnit (1 - P.toBlocks₂₂ * Q.toBlocks₁₁).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hLoop'
  have ha₂_eq : (1 - Q.toBlocks₁₁ * P.toBlocks₂₂) *ᵥ a₂ =
      (Q.toBlocks₁₁ * P.toBlocks₂₁) *ᵥ a₁ + Q.toBlocks₁₂ *ᵥ b₃ := by
    calc
      (1 - Q.toBlocks₁₁ * P.toBlocks₂₂) *ᵥ a₂ =
          a₂ - Q.toBlocks₁₁ *ᵥ (P.toBlocks₂₂ *ᵥ a₂) := by
        rw [sub_mulVec, one_mulVec, mulVec_mulVec]
      _ = (Q.toBlocks₁₁ *ᵥ b₂ + Q.toBlocks₁₂ *ᵥ b₃) -
          Q.toBlocks₁₁ *ᵥ (P.toBlocks₂₂ *ᵥ a₂) := by rw [← hQ₁]
      _ = (Q.toBlocks₁₁ *ᵥ (P.toBlocks₂₁ *ᵥ a₁ + P.toBlocks₂₂ *ᵥ a₂) +
          Q.toBlocks₁₂ *ᵥ b₃) - Q.toBlocks₁₁ *ᵥ (P.toBlocks₂₂ *ᵥ a₂) := by rw [← hP₂]
      _ = (Q.toBlocks₁₁ * P.toBlocks₂₁) *ᵥ a₁ + Q.toBlocks₁₂ *ᵥ b₃ := by
        rw [mulVec_add, mulVec_mulVec]
        abel
  have ha₂ : a₂ = ((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₁ * P.toBlocks₂₁) *ᵥ a₁ +
      ((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂) *ᵥ b₃ := by
    have hmul := congr_arg ((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ *ᵥ ·) ha₂_eq
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_add,
      mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc] at hmul
    exact hmul
  have hb₂_eq : (1 - P.toBlocks₂₂ * Q.toBlocks₁₁) *ᵥ b₂ =
      P.toBlocks₂₁ *ᵥ a₁ + (P.toBlocks₂₂ * Q.toBlocks₁₂) *ᵥ b₃ := by
    calc
      (1 - P.toBlocks₂₂ * Q.toBlocks₁₁) *ᵥ b₂ =
          b₂ - P.toBlocks₂₂ *ᵥ (Q.toBlocks₁₁ *ᵥ b₂) := by
        rw [sub_mulVec, one_mulVec, mulVec_mulVec]
      _ = (P.toBlocks₂₁ *ᵥ a₁ + P.toBlocks₂₂ *ᵥ a₂) -
          P.toBlocks₂₂ *ᵥ (Q.toBlocks₁₁ *ᵥ b₂) := by rw [← hP₂]
      _ = (P.toBlocks₂₁ *ᵥ a₁ + P.toBlocks₂₂ *ᵥ (Q.toBlocks₁₁ *ᵥ b₂ + Q.toBlocks₁₂ *ᵥ b₃)) -
          P.toBlocks₂₂ *ᵥ (Q.toBlocks₁₁ *ᵥ b₂) := by rw [← hQ₁]
      _ = P.toBlocks₂₁ *ᵥ a₁ + (P.toBlocks₂₂ * Q.toBlocks₁₂) *ᵥ b₃ := by
        rw [mulVec_add, ← mulVec_mulVec]
        abel
  have hb₂ : b₂ = ((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁) *ᵥ a₁ +
      ((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₂ * Q.toBlocks₁₂) *ᵥ b₃ := by
    have hmul := congr_arg ((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ *ᵥ ·) hb₂_eq
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', one_mulVec, mulVec_add,
      mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc] at hmul
    exact hmul
  exact ⟨ha₂, hb₂⟩

/-- Fundamental cascade theorem for `Matrix.redhefferStar`: coupling two multiport networks
with scattering matrices `P` and `Q` via `P *ᵥ Sum.elim a₁ a₂ = Sum.elim b₁ b₂` and
`Q *ᵥ Sum.elim b₂ b₃ = Sum.elim a₂ a₃` yields the exterior relation
`(redhefferStar P Q) *ᵥ Sum.elim a₁ b₃ = Sum.elim b₁ a₃`. -/
theorem redhefferStar_mulVec [Fintype m] [Fintype p]
    {P : Matrix (m ⊕ n) (m ⊕ n) R} {Q : Matrix (n ⊕ p) (n ⊕ p) R}
    (hLoop : IsUnit (1 - Q.toBlocks₁₁ * P.toBlocks₂₂))
    {a₁ b₁ : m → R} {a₂ b₂ : n → R} {a₃ b₃ : p → R}
    (hP : P *ᵥ Sum.elim a₁ a₂ = Sum.elim b₁ b₂)
    (hQ : Q *ᵥ Sum.elim b₂ b₃ = Sum.elim a₂ a₃) :
    redhefferStar P Q *ᵥ Sum.elim a₁ b₃ = Sum.elim b₁ a₃ := by
  classical
  obtain ⟨hP₁, _⟩ := block_mulVec_unpack P a₁ a₂ b₁ b₂ hP
  obtain ⟨_, hQ₂⟩ := block_mulVec_unpack Q b₂ b₃ a₂ a₃ hQ
  obtain ⟨ha₂, hb₂⟩ := redhefferStar_internal_waves hLoop hP hQ
  rw [redhefferStar_def, fromBlocks_mulVec]
  ext i
  rcases i with i | j
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    have hb₁ : (P.toBlocks₁₁ + P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ *
        Q.toBlocks₁₁ * P.toBlocks₂₁) *ᵥ a₁ +
        (P.toBlocks₁₂ * (1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂) *ᵥ b₃ = b₁ := by
      calc
        _ = P.toBlocks₁₁ *ᵥ a₁ + P.toBlocks₁₂ *ᵥ
            (((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₁ * P.toBlocks₂₁) *ᵥ a₁ +
              ((1 - Q.toBlocks₁₁ * P.toBlocks₂₂)⁻¹ * Q.toBlocks₁₂) *ᵥ b₃) := by
          rw [add_mulVec, mulVec_add, Matrix.mul_assoc P.toBlocks₁₂,
            Matrix.mul_assoc P.toBlocks₁₂, Matrix.mul_assoc P.toBlocks₁₂,
            mulVec_mulVec, mulVec_mulVec, add_assoc]
        _ = P.toBlocks₁₁ *ᵥ a₁ + P.toBlocks₁₂ *ᵥ a₂ := by rw [← ha₂]
        _ = b₁ := hP₁
    exact congr_fun hb₁ i
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    have ha₃ : (Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁) *ᵥ a₁ +
        (Q.toBlocks₂₂ + Q.toBlocks₂₁ * (1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ *
          P.toBlocks₂₂ * Q.toBlocks₁₂) *ᵥ b₃ = a₃ := by
      calc
        _ = Q.toBlocks₂₁ *ᵥ
            (((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₁) *ᵥ a₁ +
              ((1 - P.toBlocks₂₂ * Q.toBlocks₁₁)⁻¹ * P.toBlocks₂₂ * Q.toBlocks₁₂) *ᵥ b₃) +
            Q.toBlocks₂₂ *ᵥ b₃ := by
          rw [add_mulVec, mulVec_add, Matrix.mul_assoc Q.toBlocks₂₁,
            Matrix.mul_assoc Q.toBlocks₂₁, Matrix.mul_assoc Q.toBlocks₂₁,
            mulVec_mulVec, mulVec_mulVec]
          abel
        _ = Q.toBlocks₂₁ *ᵥ b₂ + Q.toBlocks₂₂ *ᵥ b₃ := by rw [← hb₂]
        _ = a₃ := hQ₂
    exact congr_fun ha₃ j

/-- Unilateral simplification of `Matrix.redhefferStar`: when `P` has vanishing reflection and
reverse-transmission blocks (`P.toBlocks₁₁ = 0`, `P.toBlocks₁₂ = 0`, `P.toBlocks₂₂ = 0`),
the feedback loop vanishes identically and `redhefferStar P Q` collapses to a lower-triangular
block matrix. -/
theorem redhefferStar_of_unilateral
    {P : Matrix (m ⊕ n) (m ⊕ n) R} (Q : Matrix (n ⊕ p) (n ⊕ p) R)
    (h₁₁ : P.toBlocks₁₁ = 0) (h₁₂ : P.toBlocks₁₂ = 0) (h₂₂ : P.toBlocks₂₂ = 0) :
    redhefferStar P Q = fromBlocks 0 0 (Q.toBlocks₂₁ * P.toBlocks₂₁) Q.toBlocks₂₂ := by
  rw [redhefferStar_def, h₁₁, h₁₂, h₂₂]
  simp

end RedhefferDef

end Matrix
