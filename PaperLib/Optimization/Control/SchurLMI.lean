/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.QuadraticBounds

import PaperLib.Combinatorics.SpectralGraph.TikhonovFilter
import PaperLib.Optimization.Conic.Dualization

/-!
# 2×2 Block Schur Complements, Linearizing LMI Bounds, and Quadratic Lyapunov Decay

Under standard Lean axioms, this module develops reusable real-matrix inequalities for polytopic
linear parameter-varying (LPV) stability and gain-scheduled linear matrix inequality (LMI)
synthesis:

1. **2×2 block quadratic forms and Schur-complement bounds**: quadratic-form expansion
   `Matrix.dotProduct_mulVec_fromBlocks` and Schur-complement quadratic bounds
   `Matrix.dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₂₂`,
   `Matrix.dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₂₂`,
   `Matrix.dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₁₁`, and
   `Matrix.dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₁₁` (reusing
   `Matrix.fromBlocks_posDef_iff_of_posDef₂₂` and `Matrix.fromBlocks_posDef_iff_of_posDef₁₁` from
   `PaperLib.Optimization.Conic.Dualization`).
2. **LMI linearizing congruence inequalities**: the de Oliveira–Bernussou–Geromel congruence
   positive-semidefiniteness bound `Matrix.posSemidef_transpose_mul_inv_mul_sub`, quadratic lower
   bound `Matrix.dotProduct_mulVec_add_transpose_sub_le`, symmetric-sum positivity
   `Matrix.posDef_add_transpose_of_posDef_sub`, and invertibility certificates
   `Matrix.mulVec_injective_of_posDef_add_transpose_sub` and
   `Matrix.isUnit_of_posDef_add_transpose_sub`.
3. **Convexity of positive definiteness and quadratic forms**: convex combinations
   `Matrix.posDef_sum_smul` and `Matrix.posDef_affine_Icc` (reusing `Matrix.posSemidef_sum_smul`
   from `PaperLib.Combinatorics.SpectralGraph.TikhonovFilter`), together with Jensen's quadratic
   inequality `Matrix.dotProduct_mulVec_sum_smul_le`.
4. **Quadratic Lyapunov contraction and exponential decay**: uniform contraction rate extraction
   `Matrix.exists_contraction_rate_of_forall_stein_posDef` from a finite family of strict Stein
   inequalities and Euclidean norm-squared exponential decay
   `Matrix.exists_norm_sq_exp_decay_of_quadratic_lyapunov`.

## Main results

- `Matrix.dotProduct_mulVec_fromBlocks`,
  `Matrix.dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₂₂`,
  `Matrix.dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₂₂`,
  `Matrix.dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₁₁`,
  `Matrix.dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₁₁`.
- `Matrix.posSemidef_transpose_mul_inv_mul_sub`, `Matrix.dotProduct_mulVec_add_transpose_sub_le`,
  `Matrix.posDef_add_transpose_of_posDef_sub`,
  `Matrix.mulVec_injective_of_posDef_add_transpose_sub`,
  `Matrix.isUnit_of_posDef_add_transpose_sub`.
- `Matrix.posDef_sum_smul`, `Matrix.posDef_affine_Icc`, `Matrix.dotProduct_mulVec_sum_smul_le`.
- `Matrix.exists_contraction_rate_of_forall_stein_posDef`,
  `Matrix.exists_norm_sq_exp_decay_of_quadratic_lyapunov`.

## References

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM Studies in Applied Mathematics **15**, SIAM, 1994,
  ISBN `978-0-89871-334-3`, DOI `10.1137/1.9781611970777`.
- M. C. de Oliveira, J. Bernussou, and J. C. Geromel, *A new discrete-time stability condition*,
  Systems & Control Letters **37** (1999), no. 4, 261–265,
  DOI `10.1016/S0167-6911(99)00035-3`.
* Gerald Gebhardt, Hamideh Saadabadi, Herbert Werner, *Event-Triggered l2-Optimal Formation
  Control with State-Estimation for Agents Modeled as LPV Systems*, arXiv:2209.01888 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 2×2 block quadratic forms and Schur-complement bounds -/

section BlockSchur

/-- Quadratic-form expansion of a 2×2 block real matrix evaluated on a concatenated vector
`Sum.elim x y`. -/
theorem dotProduct_mulVec_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    (Sum.elim x y) ⬝ᵥ (fromBlocks A B C D *ᵥ Sum.elim x y) =
      x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ y) + y ⬝ᵥ (C *ᵥ x) + y ⬝ᵥ (D *ᵥ y) := by
  rw [dotProduct_block, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add]
  ring

private lemma dotProduct_mulVec_schur₂₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x) - (Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
  have hquad : x ⬝ᵥ ((B * D⁻¹ * Bᵀ) *ᵥ x) = (Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [sub_mulVec, dotProduct_sub, hquad]

private lemma dotProduct_mulVec_schur₁₁ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) (y : n → ℝ) :
    y ⬝ᵥ ((D - Bᵀ * A⁻¹ * B) *ᵥ y) =
      y ⬝ᵥ (D *ᵥ y) - (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) := by
  have hquad : y ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ y) = (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose]
  rw [sub_mulVec, dotProduct_sub, hquad]

/-- Quadratic Schur-complement upper bound: if `fromBlocks A B Bᵀ D` and `D` are positive definite,
then `(Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x)` for every `x`. -/
theorem dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₂₂ {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) (hD : D.PosDef) (x : m → ℝ) :
    (Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hS :=
    ((fromBlocks_posDef_iff_of_posDef₂₂ A B hD).mp hM).posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial, dotProduct_mulVec_schur₂₂] at hS
  exact sub_nonneg.mp hS

/-- Strict quadratic Schur-complement bound: if `fromBlocks A B Bᵀ D` and `D` are positive
definite, then `(Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) < x ⬝ᵥ (A *ᵥ x)` for every nonzero `x`. -/
theorem dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₂₂ {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) (hD : D.PosDef) {x : m → ℝ} (hx : x ≠ 0) :
    (Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) < x ⬝ᵥ (A *ᵥ x) := by
  have hS := ((fromBlocks_posDef_iff_of_posDef₂₂ A B hD).mp hM).dotProduct_mulVec_pos hx
  rw [star_trivial, dotProduct_mulVec_schur₂₂] at hS
  exact sub_pos.mp hS

/-- Quadratic Schur-complement upper bound around the top-left block: if `fromBlocks A B Bᵀ D` and
`A` are positive definite, then `(B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) ≤ y ⬝ᵥ (D *ᵥ y)` for every `y`. -/
theorem dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₁₁ {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) (hA : A.PosDef) (y : n → ℝ) :
    (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) ≤ y ⬝ᵥ (D *ᵥ y) := by
  have hS :=
    ((fromBlocks_posDef_iff_of_posDef₁₁ hA B D).mp hM).posSemidef.dotProduct_mulVec_nonneg y
  rw [star_trivial, dotProduct_mulVec_schur₁₁] at hS
  exact sub_nonneg.mp hS

/-- Strict quadratic Schur-complement bound around the top-left block: if `fromBlocks A B Bᵀ D`
and `A` are positive definite, then `(B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) < y ⬝ᵥ (D *ᵥ y)` for every
nonzero `y`. -/
theorem dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₁₁ {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ D).PosDef) (hA : A.PosDef) {y : n → ℝ} (hy : y ≠ 0) :
    (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) < y ⬝ᵥ (D *ᵥ y) := by
  have hS := ((fromBlocks_posDef_iff_of_posDef₁₁ hA B D).mp hM).dotProduct_mulVec_pos hy
  rw [star_trivial, dotProduct_mulVec_schur₁₁] at hS
  exact sub_pos.mp hS

end BlockSchur

/-! ### LMI linearizing congruence inequalities -/

section LinearizingLMI

/-- **Linearizing LMI congruence inequality**: for any positive-definite matrix `S` and arbitrary
square matrix `G`, `Gᵀ * S⁻¹ * G - (Gᵀ + G - S) = (G - S)ᵀ * S⁻¹ * (G - S)` is positive
semidefinite. -/
theorem posSemidef_transpose_mul_inv_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (G : Matrix n n ℝ) :
    (Gᵀ * S⁻¹ * G - (Gᵀ + G - S)).PosSemidef := by
  have hS_symm : Sᵀ = S := isHermitian_iff_isSymm.mp hS.isHermitian
  let instS := hS.isUnit.invertible
  have hid : Gᵀ * S⁻¹ * G - (Gᵀ + G - S) = (G - S)ᵀ * S⁻¹ * (G - S) := by
    rw [transpose_sub, hS_symm, ← invOf_eq_nonsing_inv]
    calc Gᵀ * ⅟S * G - (Gᵀ + G - S)
        = Gᵀ * ⅟S * G - Gᵀ * (⅟S * S) - (S * ⅟S) * G + (S * ⅟S) * S := by
          simp only [invOf_mul_self, mul_invOf_self, Matrix.mul_one, Matrix.one_mul]
          abel
      _ = (Gᵀ - S) * ⅟S * (G - S) := by noncomm_ring
  rw [hid]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hS.inv.posSemidef.conjTranspose_mul_mul_same (G - S)

/-- Quadratic lower bound for the linearizing LMI congruence: if `S` is positive definite, then
`x ⬝ᵥ ((Gᵀ + G - S) *ᵥ x) ≤ (G *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ x))` for all `x`. -/
theorem dotProduct_mulVec_add_transpose_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (G : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Gᵀ + G - S) *ᵥ x) ≤ (G *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ x)) := by
  have hnonneg := (posSemidef_transpose_mul_inv_mul_sub hS G).dotProduct_mulVec_nonneg x
  have hquad : x ⬝ᵥ ((Gᵀ * S⁻¹ * G) *ᵥ x) = (G *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose]
  rw [star_trivial, sub_mulVec, dotProduct_sub, hquad] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- If `S` and `Gᵀ + G - S` are positive definite, then `Gᵀ + G` is positive definite. -/
theorem posDef_add_transpose_of_posDef_sub {n : Type*}
    {S G : Matrix n n ℝ} (hS : S.PosDef) (hSub : (Gᵀ + G - S).PosDef) :
    (Gᵀ + G).PosDef :=
  sub_add_cancel (Gᵀ + G) S ▸ hSub.add hS

/-- If `S` and `Gᵀ + G - S` are positive definite, then `G.mulVec` is injective. -/
theorem mulVec_injective_of_posDef_add_transpose_sub {n : Type*} [Fintype n]
    {S G : Matrix n n ℝ} (hS : S.PosDef) (hSub : (Gᵀ + G - S).PosDef) :
    Function.Injective G.mulVec := by
  have hAdd : (Gᵀ + G).PosDef := posDef_add_transpose_of_posDef_sub hS hSub
  intro x y hxy
  have hdiff : G *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  by_contra hne
  have hpos := hAdd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have htr : (x - y) ⬝ᵥ (Gᵀ *ᵥ (x - y)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hdiff, zero_dotProduct]
  rw [star_trivial, add_mulVec, dotProduct_add, htr, hdiff, dotProduct_zero, add_zero] at hpos
  exact lt_irrefl 0 hpos

/-- If `S` and `Gᵀ + G - S` are positive definite, then `G` is invertible (`IsUnit G`). -/
theorem isUnit_of_posDef_add_transpose_sub {n : Type*} [Fintype n] [DecidableEq n]
    {S G : Matrix n n ℝ} (hS : S.PosDef) (hSub : (Gᵀ + G - S).PosDef) :
    IsUnit G :=
  mulVec_injective_iff_isUnit.mp (mulVec_injective_of_posDef_add_transpose_sub hS hSub)

end LinearizingLMI

/-! ### Convexity of positive definiteness and quadratic forms -/

section Convexity

/-- A convex combination of positive-definite matrices is positive definite. -/
theorem posDef_sum_smul {ι n : Type*} [Fintype ι]
    {M : ι → Matrix n n ℝ} {α : ι → ℝ}
    (hα₀ : ∀ i, 0 ≤ α i) (hα₁ : ∑ i, α i = 1) (hM : ∀ i, (M i).PosDef) :
    (∑ i, α i • M i).PosDef := by
  classical
  have hne : ∑ i : ι, α i ≠ 0 := by rw [hα₁]; exact one_ne_zero
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi₀_pos : 0 < α i₀ := lt_of_le_of_ne (hα₀ i₀) (Ne.symm hi₀)
  have hrest : (∑ i : ι, (if i = i₀ then (0 : ℝ) else α i) • M i).PosSemidef :=
    posSemidef_sum_smul (fun i ↦ by split_ifs <;> [exact le_rfl; exact hα₀ i])
      (fun i ↦ (hM i).posSemidef)
  have hsplit : ∑ i : ι, α i • M i =
      α i₀ • M i₀ + ∑ i : ι, (if i = i₀ then (0 : ℝ) else α i) • M i := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ α i • M i) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ (if i = i₀ then (0 : ℝ) else α i) • M i)
        (Finset.mem_univ i₀)]
    simp only [↓reduceIte, zero_smul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [hsplit]
  exact ((hM i₀).smul hi₀_pos).add_posSemidef hrest

/-- Affine interpolation of positive-definite matrices over a closed interval `Set.Icc a b`: if `M₀`
and `M₁` are positive definite and `x ∈ Set.Icc a b`, then `M₀ + ((x - a) / (b - a)) • (M₁ - M₀)`
is positive definite. -/
theorem posDef_affine_Icc {n : Type*} {M₀ M₁ : Matrix n n ℝ}
    (h₀ : M₀.PosDef) (h₁ : M₁.PosDef) {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    (M₀ + ((x - a) / (b - a)) • (M₁ - M₀)).PosDef := by
  rcases hx with ⟨hax, hxb⟩
  have hab : 0 ≤ b - a := sub_nonneg.mpr (hax.trans hxb)
  have ht₀ : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hab
  have ht₁ : (x - a) / (b - a) ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hxb a) hab
  have heq : M₀ + ((x - a) / (b - a)) • (M₁ - M₀) =
      (1 - (x - a) / (b - a)) • M₀ + ((x - a) / (b - a)) • M₁ := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  exact h₀.one_sub_smul_add_smul h₁ ⟨ht₀, ht₁⟩

/-- **Jensen's inequality for positive-semidefinite quadratic forms**: if `P` is positive
semidefinite and `(α i)` forms a convex combination (`0 ≤ α i` and `∑ i, α i = 1`), then
`(∑ i, α i • v i) ⬝ᵥ (P *ᵥ ∑ i, α i • v i) ≤ ∑ i, α i * (v i ⬝ᵥ (P *ᵥ v i))`. -/
theorem dotProduct_mulVec_sum_smul_le {ι n : Type*} [Fintype ι] [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (v : ι → n → ℝ) {α : ι → ℝ}
    (hα₀ : ∀ i, 0 ≤ α i) (hα₁ : ∑ i, α i = 1) :
    (∑ i, α i • v i) ⬝ᵥ (P *ᵥ ∑ i, α i • v i) ≤ ∑ i, α i * (v i ⬝ᵥ (P *ᵥ v i)) := by
  let w : n → ℝ := ∑ j, α j • v j
  have hP_symm : Pᵀ = P := isHermitian_iff_isSymm.mp hP.isHermitian
  have hsymm : ∀ u z : n → ℝ, u ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ u) := fun u z ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm, dotProduct_comm]
  have hterm : ∀ i : ι, (v i - w) ⬝ᵥ (P *ᵥ (v i - w)) =
      v i ⬝ᵥ (P *ᵥ v i) - 2 * (w ⬝ᵥ (P *ᵥ v i)) + w ⬝ᵥ (P *ᵥ w) := fun i ↦ by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm (v i) w]
    ring
  have hnonneg : 0 ≤ ∑ i : ι, α i * ((v i - w) ⬝ᵥ (P *ᵥ (v i - w))) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα₀ i) (by
      simpa using hP.dotProduct_mulVec_nonneg (v i - w))
  have hmid : (∑ i : ι, α i * (w ⬝ᵥ (P *ᵥ v i))) = w ⬝ᵥ (P *ᵥ w) := by
    calc (∑ i : ι, α i * (w ⬝ᵥ (P *ᵥ v i)))
        = ∑ i : ι, w ⬝ᵥ (α i • (P *ᵥ v i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul]
      _ = w ⬝ᵥ (∑ i : ι, α i • (P *ᵥ v i)) := (dotProduct_sum w _ _).symm
      _ = w ⬝ᵥ (P *ᵥ w) := by simp only [w, mulVec_sum, mulVec_smul]
  have hexp : (∑ i : ι, α i * ((v i - w) ⬝ᵥ (P *ᵥ (v i - w)))) =
      (∑ i : ι, α i * (v i ⬝ᵥ (P *ᵥ v i))) - w ⬝ᵥ (P *ᵥ w) := by
    calc (∑ i : ι, α i * ((v i - w) ⬝ᵥ (P *ᵥ (v i - w))))
        = ∑ i : ι, (α i * (v i ⬝ᵥ (P *ᵥ v i)) - 2 * (α i * (w ⬝ᵥ (P *ᵥ v i))) +
            α i * (w ⬝ᵥ (P *ᵥ w))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hterm i]
          ring
      _ = (∑ i : ι, α i * (v i ⬝ᵥ (P *ᵥ v i))) -
            2 * (∑ i : ι, α i * (w ⬝ᵥ (P *ᵥ v i))) +
            (∑ i : ι, α i) * (w ⬝ᵥ (P *ᵥ w)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = (∑ i : ι, α i * (v i ⬝ᵥ (P *ᵥ v i))) - w ⬝ᵥ (P *ᵥ w) := by
          rw [hmid, hα₁, one_mul]
          ring
  exact sub_nonneg.mp (hexp ▸ hnonneg)

end Convexity

/-! ### Quadratic Lyapunov contraction and exponential decay -/

section LyapunovDecay

private lemma real_norm_sq_toLp_eq_dotProduct {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = v ⬝ᵥ v := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

private lemma dotProduct_self_eq_sum_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = ∑ i : n, v i ^ 2 := by
  simp only [dotProduct, sq]

private lemma exists_quadratic_bounds_of_posDef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ v : n → ℝ, α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v)) ∧
      (∀ v : n → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ β * (v ⬝ᵥ v)) := by
  classical
  obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨α, β, hα_pos, hβ_pos, fun v ↦ ?_, fun v ↦ ?_⟩
  · simpa [real_norm_sq_toLp_eq_dotProduct, Matrix.toQuadraticForm'_apply] using
      (hP_bds () (WithLp.toLp 2 v)).1
  · simpa [real_norm_sq_toLp_eq_dotProduct, Matrix.toQuadraticForm'_apply] using
      (hP_bds () (WithLp.toLp 2 v)).2

/-- Uniform quadratic contraction rate: if `P` is positive definite and `P - (A l)ᵀ * P * (A l)`
is positive definite for every vertex `l` of a nonempty finite index type `ι`, then there exists a
common contraction rate `0 ≤ ρ < 1` such that
`(A l *ᵥ x) ⬝ᵥ (P *ᵥ (A l *ᵥ x)) ≤ ρ * (x ⬝ᵥ (P *ᵥ x))` for all `l` and `x`. -/
theorem exists_contraction_rate_of_forall_stein_posDef {ι n : Type*}
    [Finite ι] [Nonempty ι] [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : ι → Matrix n n ℝ)
    (hStein : ∀ l, (P - (A l)ᵀ * P * A l).PosDef) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ l (x : n → ℝ), (A l *ᵥ x) ⬝ᵥ (P *ᵥ (A l *ᵥ x)) ≤ ρ * (x ⬝ᵥ (P *ᵥ x)) := by
  classical
  have := Fintype.ofFinite ι
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    obtain ⟨l₀⟩ := ‹Nonempty ι›
    -- Step 1: Extract uniform upper bound for `P` and lower bound for `P - (A l)ᵀ * P * A l`.
    let instTop : TopologicalSpace ι := ⊥
    have instDisc : DiscreteTopology ι := ⟨rfl⟩
    obtain ⟨_, β, _, hβ_pos, _, hβ⟩ := exists_quadratic_bounds_of_posDef hP
    obtain ⟨μ, _, hμ_pos, _, hQ_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds
        (X := ι) (fun l ↦ P - (A l)ᵀ * P * A l) continuous_of_discreteTopology hStein
    have hμ : ∀ l (x : n → ℝ), μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((P - (A l)ᵀ * P * A l) *ᵥ x) :=
      fun l x ↦ by
        simpa [real_norm_sq_toLp_eq_dotProduct, Matrix.toQuadraticForm'_apply] using
          (hQ_bds l (WithLp.toLp 2 x)).1
    -- Step 2: Set `ρ := 1 - μ / β` and verify the Stein contraction inequality.
    let ρ : ℝ := 1 - μ / β
    have hstep : ∀ l (x : n → ℝ),
        (A l *ᵥ x) ⬝ᵥ (P *ᵥ (A l *ᵥ x)) ≤ ρ * (x ⬝ᵥ (P *ᵥ x)) := by
      intro l x
      have hdiff : x ⬝ᵥ (P *ᵥ x) - (A l *ᵥ x) ⬝ᵥ (P *ᵥ (A l *ᵥ x)) =
          x ⬝ᵥ ((P - (A l)ᵀ * P * A l) *ᵥ x) := by
        simpa [steinLinearMap_apply] using dotProduct_steinLinearMap_mulVec (A l) P x
      have hxQ := hμ l x
      have hmul := mul_le_mul_of_nonneg_left (hβ x) (div_nonneg hμ_pos.le hβ_pos.le)
      have hcancel : (μ / β) * (β * (x ⬝ᵥ x)) = μ * (x ⬝ᵥ x) := by
        field_simp [hβ_pos.ne']
      rw [hcancel] at hmul
      dsimp only [ρ]
      linarith
    -- Step 3: Verify `0 ≤ ρ < 1` via a standard basis vector.
    have hρ₀ : 0 ≤ ρ := by
      let e : n → ℝ := Pi.single i₀ 1
      have h0 : 0 ≤ (A l₀ *ᵥ e) ⬝ᵥ (P *ᵥ (A l₀ *ᵥ e)) := by
        simpa using hP.posSemidef.dotProduct_mulVec_nonneg (A l₀ *ᵥ e)
      have he_pos : 0 < e ⬝ᵥ (P *ᵥ e) := by
        simpa using hP.dotProduct_mulVec_pos
          (fun hz ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congr_fun hz i₀))
      exact nonneg_of_mul_nonneg_left (h0.trans (hstep l₀ e)) he_pos
    have hρ₁ : ρ < 1 := by
      dsimp only [ρ]
      linarith [div_pos hμ_pos hβ_pos]
    exact ⟨ρ, hρ₀, hρ₁, hstep⟩
  · have hempty : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨0, le_rfl, zero_lt_one, fun l x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]

/-- Euclidean norm-squared geometric bound from a quadratic Lyapunov inequality: if `P` is positive
definite and `x (k + 1) ⬝ᵥ (P *ᵥ x (k + 1)) ≤ ρ * (x k ⬝ᵥ (P *ᵥ x k))` with `0 ≤ ρ`, then there
exists `C > 0` such that `∑ i, x k i ^ 2 ≤ C * ρ ^ k * ∑ i, x 0 i ^ 2` for all `k`. -/
theorem exists_norm_sq_exp_decay_of_quadratic_lyapunov {n : Type*}
    [Fintype n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (x : ℕ → n → ℝ)
    (hdec : ∀ k, x (k + 1) ⬝ᵥ (P *ᵥ x (k + 1)) ≤ ρ * (x k ⬝ᵥ (P *ᵥ x k))) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∑ i : n, x k i ^ 2 ≤ C * ρ ^ k * ∑ i : n, x 0 i ^ 2 := by
  classical
  -- Step 1: Bound the quadratic form `v ⬝ᵥ (P *ᵥ v)` by multiples of `∑ i, v i ^ 2`.
  obtain ⟨α, β, hα_pos, hβ_pos, hα_dot, hβ_dot⟩ := exists_quadratic_bounds_of_posDef hP
  have hα : ∀ v : n → ℝ, α * ∑ i : n, v i ^ 2 ≤ v ⬝ᵥ (P *ᵥ v) := fun v ↦ by
    simpa [dotProduct_self_eq_sum_sq] using hα_dot v
  have hβ : ∀ v : n → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ β * ∑ i : n, v i ^ 2 := fun v ↦ by
    simpa [dotProduct_self_eq_sum_sq] using hβ_dot v
  -- Step 2: Iterate the one-step Lyapunov decay inequality by induction on `k`.
  have hquad : ∀ k : ℕ, x k ⬝ᵥ (P *ᵥ x k) ≤ ρ ^ k * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x (k + 1) ⬝ᵥ (P *ᵥ x (k + 1))
          ≤ ρ * (x k ⬝ᵥ (P *ᵥ x k)) := hdec k
        _ ≤ ρ * (ρ ^ k * (x 0 ⬝ᵥ (P *ᵥ x 0))) := mul_le_mul_of_nonneg_left ih hρ₀
        _ = ρ ^ (k + 1) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by rw [pow_succ', mul_assoc]
  -- Step 3: Combine the quadratic equivalence bounds with `C := β / α`.
  refine ⟨β / α, div_pos hβ_pos hα_pos, fun k ↦ ?_⟩
  have hcomb : α * ∑ i : n, x k i ^ 2 ≤ ρ ^ k * (β * ∑ i : n, x 0 i ^ 2) :=
    (hα (x k)).trans ((hquad k).trans (mul_le_mul_of_nonneg_left (hβ (x 0)) (pow_nonneg hρ₀ k)))
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hα_pos.le)
  have hleft : α⁻¹ * (α * ∑ i : n, x k i ^ 2) = ∑ i : n, x k i ^ 2 := by
    field_simp [hα_pos.ne']
  have hright : α⁻¹ * (ρ ^ k * (β * ∑ i : n, x 0 i ^ 2)) =
      (β / α) * ρ ^ k * ∑ i : n, x 0 i ^ 2 := by
    ring
  rwa [hleft, hright] at hdiv

end LyapunovDecay

end Matrix
