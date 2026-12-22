module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Conjugate Direction Methods and Hestenes–Stiefel Conjugate Gradients

This module develops the algebraic and variational theory of $A$-conjugate search direction
families, the Nocedal–Wright Conjugate Direction Method, expanding subspace residual orthogonality,
and the Hestenes–Stiefel Conjugate Gradient (CG) algorithm for symmetric positive-definite linear
systems $A x = b$ and strictly convex quadratic objectives
$q(x) = \frac{1}{2}\langle x, A x \rangle - \langle b, x \rangle$ on finite-dimensional coordinate
spaces `ι → ℝ`:

1. **`A`-conjugate direction families (`PaperLib.Matrix.IsConjugateDirections`)**: nonzero
   directions with pairwise $A$-orthogonality `p i ⬝ᵥ (A *ᵥ p j) = 0` (`i ≠ j`), strict positive
   $A$-energy `0 < p k ⬝ᵥ (A *ᵥ p k)`, linear independence over `ℝ`, and full-space spanning when
   `Fintype.card κ = Fintype.card ι` under `A.PosDef`.
2. **Conjugate Direction Method (`PaperLib.Optimization.cdStepSize`, `PaperLib.Optimization.cdStep`,
   `PaperLib.Optimization.cdIterate`)**: exact one-dimensional quadratic line-search optimality
   along any nonzero direction, affine subspace containment, coordinate decoupling
   `cdStepSize A b (cdIterate A b p x₀ k) (p ⟨k, hk⟩) = cdStepSize A b x₀ (p ⟨k, hk⟩)`,
   expanding subspace residual orthogonality `(A *ᵥ cdIterate A b p x₀ k - b) ⬝ᵥ p j = 0`
   (`j.1 < k`), stationary-point absorption, and exact finite termination at `A⁻¹ *ᵥ b` in at most
   `Fintype.card ι` steps (with `Fin n` specializations).
3. **Hestenes–Stiefel Conjugate Gradients (`PaperLib.Optimization.CgState`,
   `PaperLib.Optimization.cgInit`, `PaperLib.Optimization.cgAlpha`, `PaperLib.Optimization.cgBeta`,
   `PaperLib.Optimization.cgStep`, `PaperLib.Optimization.cgIter`)**: absorbing state recurrence
   `(x_k, r_k, p_k)`, exact residual identity `r_k = A *ᵥ x_k - b`, simultaneous strong-induction
   proof of descent alignment `r_k ⬝ᵥ p_k = -(r_k ⬝ᵥ r_k)`, non-breakdown
   `0 < p_k ⬝ᵥ (A *ᵥ p_k)` (`r_k ≠ 0`), mutual residual orthogonality `r_i ⬝ᵥ r_j = 0` (`i ≠ j`),
   mutual direction $A$-conjugacy `p_i ⬝ᵥ (A *ᵥ p_j) = 0` (`i ≠ j`), and exact finite termination
   `(cgIter A b x₀ (Fintype.card ι)).r = 0` and `(cgIter A b x₀ (Fintype.card ι)).x = A⁻¹ *ᵥ b`.

## Main declarations

- `PaperLib.Matrix.IsConjugateDirections`, `PaperLib.Matrix.isConjugateDirections_def`,
  `PaperLib.Matrix.isConjugateDirections_iff`, `PaperLib.Matrix.IsConjugateDirections.ne_zero`,
  `PaperLib.Matrix.IsConjugateDirections.dotProduct_mulVec_eq_zero`,
  `PaperLib.Matrix.IsConjugateDirections.dotProduct_mulVec_self_pos`,
  `PaperLib.Matrix.IsConjugateDirections.linearIndependent`,
  `PaperLib.Matrix.IsConjugateDirections.span_eq_top`.
- `PaperLib.Optimization.cdStepSize`, `PaperLib.Optimization.cdStep`,
  `PaperLib.Optimization.cdStep_residual_orthog`, `PaperLib.Optimization.cdStep_quadratic_le`,
  `PaperLib.Optimization.cdIterate`, `PaperLib.Optimization.cdIterate_sub_mem_span`,
  `PaperLib.Optimization.cdStepSize_cdIterate_eq`,
  `PaperLib.Optimization.cdIterate_residual_orthog`,
  `PaperLib.Optimization.cdIterate_eq_of_mulVec_eq`,
  `PaperLib.Optimization.mulVec_cdIterate_eq_of_card`,
  `PaperLib.Optimization.cdIterate_eq_inv_mulVec_of_card`,
  `PaperLib.Optimization.mulVec_cdIterate_fin`,
  `PaperLib.Optimization.cdIterate_fin_eq_inv_mulVec`,
  `PaperLib.Optimization.exists_le_cdIterate_fin_eq_inv_mulVec`.
- `PaperLib.Optimization.CgState`, `PaperLib.Optimization.cgInit`,
  `PaperLib.Optimization.cgAlpha`, `PaperLib.Optimization.cgBeta`,
  `PaperLib.Optimization.cgStep`, `PaperLib.Optimization.cgIter`,
  `PaperLib.Optimization.cgIter_r_eq_residual`,
  `PaperLib.Optimization.cgIter_p_eq_zero_of_r_eq_zero`,
  `PaperLib.Optimization.cgIter_eq_of_r_eq_zero`,
  `PaperLib.Optimization.cgIter_r_dotProduct_p`,
  `PaperLib.Optimization.cgIter_p_ne_zero_of_r_ne_zero`,
  `PaperLib.Optimization.cgIter_p_dotProduct_mulVec_pos`,
  `PaperLib.Optimization.cgAlpha_cgIter_pos`,
  `PaperLib.Optimization.cgIter_r_dotProduct_p_eq_zero`,
  `PaperLib.Optimization.cgIter_r_dotProduct_r_eq_zero`,
  `PaperLib.Optimization.cgIter_r_dotProduct_r_eq_zero_of_ne`,
  `PaperLib.Optimization.cgIter_p_dotProduct_mulVec_p_eq_zero`,
  `PaperLib.Optimization.cgIter_p_dotProduct_mulVec_p_eq_zero_of_ne`,
  `PaperLib.Optimization.isConjugateDirections_cgIter_p`,
  `PaperLib.Optimization.cgIter_card_r_eq_zero`,
  `PaperLib.Optimization.mulVec_cgIter_card_x`,
  `PaperLib.Optimization.cgIter_card_x_eq_inv_mulVec`,
  `PaperLib.Optimization.cgIter_fin_r_eq_zero`,
  `PaperLib.Optimization.mulVec_cgIter_fin_x`,
  `PaperLib.Optimization.cgIter_fin_x_eq_inv_mulVec`.

## References

* Avinash Kumar, *Choosing Augmentation Parameters in OSQP- A New Approach based on Conjugate
  Directions*, arXiv:2503.05941 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix

/-! ### 1. `A`-Conjugate Direction Families (`namespace PaperLib.Matrix`) -/

namespace PaperLib.Matrix

/-- A family of vectors `p : κ → ι → ℝ` is `A`-conjugate (or a family of conjugate directions
with respect to `A : Matrix ι ι ℝ`) if every direction is nonzero and distinct indices satisfy
`p i ⬝ᵥ (A *ᵥ p j) = 0`. -/
@[expose] def IsConjugateDirections {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (p : κ → ι → ℝ) : Prop :=
  (∀ k, p k ≠ 0) ∧ Pairwise fun i j ↦ p i ⬝ᵥ (A *ᵥ p j) = 0

/-- Definitional expansion of `PaperLib.Matrix.IsConjugateDirections`. -/
lemma isConjugateDirections_def {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (p : κ → ι → ℝ) :
    IsConjugateDirections A p = ((∀ k, p k ≠ 0) ∧ Pairwise fun i j ↦ p i ⬝ᵥ (A *ᵥ p j) = 0) := rfl

lemma isConjugateDirections_iff {ι κ : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {p : κ → ι → ℝ} :
    IsConjugateDirections A p ↔ (∀ k, p k ≠ 0) ∧ Pairwise fun i j ↦ p i ⬝ᵥ (A *ᵥ p j) = 0 :=
  Iff.rfl

/-- Every vector in an `A`-conjugate family is nonzero. -/
lemma IsConjugateDirections.ne_zero {ι κ : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {p : κ → ι → ℝ}
    (hp : IsConjugateDirections A p) (k : κ) : p k ≠ 0 := hp.1 k

/-- Distinct directions in an `A`-conjugate family satisfy `p i ⬝ᵥ (A *ᵥ p j) = 0`. -/
lemma IsConjugateDirections.dotProduct_mulVec_eq_zero {ι κ : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {p : κ → ι → ℝ} (hp : IsConjugateDirections A p) {i j : κ} (hij : i ≠ j) :
    p i ⬝ᵥ (A *ᵥ p j) = 0 := hp.2 hij

/-- Under `A.PosDef`, every vector in an `A`-conjugate family has strictly positive `A`-energy
`0 < p k ⬝ᵥ (A *ᵥ p k)`. -/
lemma IsConjugateDirections.dotProduct_mulVec_self_pos {ι κ : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {p : κ → ι → ℝ} (hp : IsConjugateDirections A p) (hA : A.PosDef) (k : κ) :
    0 < p k ⬝ᵥ (A *ᵥ p k) := by
  simpa using hA.dotProduct_mulVec_pos (hp.ne_zero k)

/-- Any `A`-conjugate family with respect to a positive-definite matrix `A` is linearly
independent over `ℝ`. -/
theorem IsConjugateDirections.linearIndependent {ι κ : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {p : κ → ι → ℝ} (hp : IsConjugateDirections A p) (hA : A.PosDef) :
    LinearIndependent ℝ p := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hsum : p i ⬝ᵥ (A *ᵥ ∑ j ∈ s, g j • p j) = 0 := by
    rw [hg, mulVec_zero, dotProduct_zero]
  rw [mulVec_sum, dotProduct_sum] at hsum
  have hcollapse :
      (∑ j ∈ s, p i ⬝ᵥ (A *ᵥ (g j • p j))) = g i * (p i ⬝ᵥ (A *ᵥ p i)) := by
    rw [Finset.sum_eq_single i]
    · rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    · intro j _ hji
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul,
        hp.dotProduct_mulVec_eq_zero hji.symm, mul_zero]
    · intro hi_not
      exact absurd hi hi_not
  rw [hcollapse] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (hp.dotProduct_mulVec_self_pos hA i).ne'

/-- Any finite `A`-conjugate family of cardinality `Fintype.card ι` with respect to a
positive-definite matrix `A : Matrix ι ι ℝ` spans `ι → ℝ`. -/
theorem IsConjugateDirections.span_eq_top {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {p : κ → ι → ℝ} (hp : IsConjugateDirections A p)
    (hcard : Fintype.card κ = Fintype.card ι) (hA : A.PosDef) :
    Submodule.span ℝ (Set.range p) = ⊤ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hι : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    rw [eq_top_iff]
    intro v _
    convert Submodule.zero_mem _
  · refine (hp.linearIndependent hA).span_eq_top_of_card_eq_finrank ?_
    rw [Module.finrank_pi, hcard]

end PaperLib.Matrix

/-! ### 2. Conjugate Direction Method and Expanding Subspace Minimization -/

namespace PaperLib.Optimization

open PaperLib.Matrix

section Helpers

private lemma real_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  simpa using hA.isHermitian.star_dotProduct_mulVec_comm u v

private lemma real_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma real_dotProduct_self_pos {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (real_dotProduct_self_nonneg u)
    (fun h ↦ hu (dotProduct_self_eq_zero.mp h.symm))

private lemma eq_inv_mulVec_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {x b : ι → ℝ} (hx : A *ᵥ x = b) :
    x = A⁻¹ *ᵥ b := by
  apply hA.mulVec_injective
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [hx, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

end Helpers

section CdStep

variable {ι : Type*} [Fintype ι]

/-- Exact one-dimensional quadratic line-search step size
`α = -((A *ᵥ x - b) ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))` along direction `d` for minimizing
`q(x) = (1 / 2) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x`. -/
@[expose] noncomputable def cdStepSize (A : Matrix ι ι ℝ) (b x d : ι → ℝ) : ℝ :=
  -((A *ᵥ x - b) ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))

/-- Definitional expansion of `PaperLib.Optimization.cdStepSize`. -/
lemma cdStepSize_def (A : Matrix ι ι ℝ) (b x d : ι → ℝ) :
    cdStepSize A b x d = -((A *ᵥ x - b) ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d)) := rfl

@[simp, grind =]
lemma cdStepSize_zero_dir (A : Matrix ι ι ℝ) (b x : ι → ℝ) : cdStepSize A b x 0 = 0 := by
  simp [cdStepSize_def]

@[simp]
lemma cdStepSize_of_mulVec_eq {A : Matrix ι ι ℝ} {b x : ι → ℝ} (h : A *ᵥ x = b) (d : ι → ℝ) :
    cdStepSize A b x d = 0 := by simp [cdStepSize_def, h]

/-- Single Conjugate Direction update `x + cdStepSize A b x d • d`. -/
@[expose] noncomputable def cdStep (A : Matrix ι ι ℝ) (b x d : ι → ℝ) : ι → ℝ :=
  x + cdStepSize A b x d • d

/-- Definitional expansion of `PaperLib.Optimization.cdStep`. -/
lemma cdStep_def (A : Matrix ι ι ℝ) (b x d : ι → ℝ) :
    cdStep A b x d = x + cdStepSize A b x d • d := rfl

@[simp, grind =]
lemma cdStep_zero_dir (A : Matrix ι ι ℝ) (b x : ι → ℝ) : cdStep A b x 0 = x := by
  simp [cdStep_def]

@[simp]
lemma cdStep_of_mulVec_eq {A : Matrix ι ι ℝ} {b x : ι → ℝ} (h : A *ᵥ x = b) (d : ι → ℝ) :
    cdStep A b x d = x := by simp [cdStep_def, h]

/-- Under `A.PosDef` and `d ≠ 0`, the updated residual `A *ᵥ cdStep A b x d - b` is orthogonal to
the search direction `d`. -/
theorem cdStep_residual_orthog {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x : ι → ℝ)
    {d : ι → ℝ} (hd : d ≠ 0) :
    (A *ᵥ cdStep A b x d - b) ⬝ᵥ d = 0 := by
  have hdAd : 0 < d ⬝ᵥ (A *ᵥ d) := by simpa using hA.dotProduct_mulVec_pos hd
  have hne : d ⬝ᵥ (A *ᵥ d) ≠ 0 := hdAd.ne'
  rw [cdStep_def, cdStepSize_def, mulVec_add, mulVec_smul,
    show A *ᵥ x + (-((A *ᵥ x - b) ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • (A *ᵥ d) - b =
      (A *ᵥ x - b) + (-((A *ᵥ x - b) ⬝ᵥ d) / (d ⬝ᵥ (A *ᵥ d))) • (A *ᵥ d) by abel,
    add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ d) d,
    div_mul_cancel₀ _ hne]
  ring

/-- Under `A.PosDef` and `d ≠ 0`, `cdStep A b x d` globally minimizes the one-dimensional
quadratic slice `t ↦ (1 / 2) * ((x + t • d) ⬝ᵥ (A *ᵥ (x + t • d))) - b ⬝ᵥ (x + t • d)`. -/
theorem cdStep_quadratic_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x : ι → ℝ)
    {d : ι → ℝ} (hd : d ≠ 0) (t : ℝ) :
    (1 / 2 : ℝ) * (cdStep A b x d ⬝ᵥ (A *ᵥ cdStep A b x d)) - b ⬝ᵥ cdStep A b x d ≤
      (1 / 2 : ℝ) * ((x + t • d) ⬝ᵥ (A *ᵥ (x + t • d))) - b ⬝ᵥ (x + t • d) := by
  set y := cdStep A b x d
  set s := t - cdStepSize A b x d
  have hxt : x + t • d = y + s • d := by
    simp only [y, s, cdStep_def, sub_smul]
    abel
  have horth : (A *ᵥ y - b) ⬝ᵥ d = 0 := cdStep_residual_orthog hA b x hd
  have hdAd : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
    exact le_of_lt (by simpa using hA.dotProduct_mulVec_pos hd)
  have hsym2 : d ⬝ᵥ (A *ᵥ y) = (A *ᵥ y) ⬝ᵥ d := dotProduct_comm d (A *ᵥ y)
  have hsym1 : y ⬝ᵥ (A *ᵥ d) = (A *ᵥ y) ⬝ᵥ d :=
    (real_dotProduct_mulVec_comm hA y d).trans hsym2
  have hdiff :
      ((1 / 2 : ℝ) * ((y + s • d) ⬝ᵥ (A *ᵥ (y + s • d))) - b ⬝ᵥ (y + s • d)) -
        ((1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y)) - b ⬝ᵥ y) =
      s * ((A *ᵥ y - b) ⬝ᵥ d) + (1 / 2 : ℝ) * s ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, sub_dotProduct, smul_eq_mul, hsym1, hsym2, dotProduct_comm b d]
    ring
  rw [hxt]
  have hnonneg : 0 ≤ s * ((A *ᵥ y - b) ⬝ᵥ d) + (1 / 2 : ℝ) * s ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
    rw [horth, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hdAd
  linarith

end CdStep

section CdIterate

variable {ι : Type*} [Fintype ι]

/-- Iterate sequence of the Nocedal–Wright Conjugate Direction Method along `p : Fin m → ι → ℝ`
starting from `x₀ : ι → ℝ`, absorbing after `m` steps. -/
@[expose] noncomputable def cdIterate (A : Matrix ι ι ℝ) (b : ι → ℝ) {m : ℕ}
    (p : Fin m → ι → ℝ) (x₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x₀
  | k + 1 =>
    if hk : k < m then cdStep A b (cdIterate A b p x₀ k) (p ⟨k, hk⟩)
    else cdIterate A b p x₀ k

@[simp, grind =]
lemma cdIterate_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) {m : ℕ} (p : Fin m → ι → ℝ) (x₀ : ι → ℝ) :
    cdIterate A b p x₀ 0 = x₀ := rfl

/-- Active-step unfolding of `cdIterate` for `k < m`. -/
lemma cdIterate_succ_of_lt (A : Matrix ι ι ℝ) (b : ι → ℝ) {m : ℕ}
    (p : Fin m → ι → ℝ) (x₀ : ι → ℝ) {k : ℕ} (hk : k < m) :
    cdIterate A b p x₀ (k + 1) = cdStep A b (cdIterate A b p x₀ k) (p ⟨k, hk⟩) := by
  simp [cdIterate, hk]

/-- Absorbing-step unfolding of `cdIterate` for `m ≤ k`. -/
lemma cdIterate_succ_of_ge (A : Matrix ι ι ℝ) (b : ι → ℝ) {m : ℕ}
    (p : Fin m → ι → ℝ) (x₀ : ι → ℝ) {k : ℕ} (hk : m ≤ k) :
    cdIterate A b p x₀ (k + 1) = cdIterate A b p x₀ k := by
  simp [cdIterate, not_lt_of_ge hk]

/-- Once `m ≤ k`, `cdIterate` remains fixed at `cdIterate A b p x₀ m`. -/
lemma cdIterate_eq_of_le (A : Matrix ι ι ℝ) (b : ι → ℝ) {m : ℕ}
    (p : Fin m → ι → ℝ) (x₀ : ι → ℝ) {k : ℕ} (hk : m ≤ k) :
    cdIterate A b p x₀ k = cdIterate A b p x₀ m := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ k ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · rfl
    · rw [cdIterate_succ_of_ge A b p x₀ (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]

/-- Every displacement `cdIterate A b p x₀ k - x₀` lies in the span of the first `k` search
directions `{p j | j.1 < k}`. -/
theorem cdIterate_sub_mem_span (A : Matrix ι ι ℝ) (b : ι → ℝ) {m : ℕ}
    (p : Fin m → ι → ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    cdIterate A b p x₀ k - x₀ ∈ Submodule.span ℝ ((fun j : Fin m ↦ p j) '' {j | j.val < k}) := by
  induction k with
  | zero =>
    rw [cdIterate_zero, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hmono :
        Submodule.span ℝ ((fun j : Fin m ↦ p j) '' {j | j.val < k}) ≤
          Submodule.span ℝ ((fun j : Fin m ↦ p j) '' {j | j.val < k + 1}) :=
      Submodule.span_mono (Set.image_mono fun j hj ↦ Nat.lt_succ_of_lt hj)
    by_cases hk : k < m
    · rw [cdIterate_succ_of_lt A b p x₀ hk, cdStep_def,
        show cdIterate A b p x₀ k + cdStepSize A b (cdIterate A b p x₀ k) (p ⟨k, hk⟩) • p ⟨k, hk⟩ -
            x₀ =
          (cdIterate A b p x₀ k - x₀) +
            cdStepSize A b (cdIterate A b p x₀ k) (p ⟨k, hk⟩) • p ⟨k, hk⟩ by abel]
      refine Submodule.add_mem _ (hmono ih) (Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · rw [cdIterate_succ_of_ge A b p x₀ (le_of_not_gt hk)]
      exact hmono ih

/-- Coordinate decoupling of step sizes: along an `A`-conjugate family `p`, the step size at step
`k < m` equals the step size evaluated directly at the initial iterate `x₀`. -/
theorem cdStepSize_cdIterate_eq {A : Matrix ι ι ℝ} (b : ι → ℝ) {m : ℕ}
    {p : Fin m → ι → ℝ} (hp : IsConjugateDirections A p) (x₀ : ι → ℝ) {k : ℕ} (hk : k < m) :
    cdStepSize A b (cdIterate A b p x₀ k) (p ⟨k, hk⟩) = cdStepSize A b x₀ (p ⟨k, hk⟩) := by
  have hmem := cdIterate_sub_mem_span A b p x₀ k
  have horth_sub :
      ∀ v ∈ Submodule.span ℝ ((fun j : Fin m ↦ p j) '' {j | j.val < k}),
        (A *ᵥ v) ⬝ᵥ p ⟨k, hk⟩ = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩
      have hkj : (⟨k, hk⟩ : Fin m) ≠ j := fun h ↦ (ne_of_lt hj) (congrArg Fin.val h).symm
      rw [dotProduct_comm, hp.dotProduct_mulVec_eq_zero hkj]
    · simp
    · intro u w _ _ hu hw
      rw [mulVec_add, add_dotProduct, hu, hw, add_zero]
    · intro c u _ hu
      rw [mulVec_smul, smul_dotProduct, smul_eq_mul, hu, mul_zero]
  have hvanish : (A *ᵥ (cdIterate A b p x₀ k - x₀)) ⬝ᵥ p ⟨k, hk⟩ = 0 :=
    horth_sub _ hmem
  have hres : (A *ᵥ cdIterate A b p x₀ k - b) ⬝ᵥ p ⟨k, hk⟩ = (A *ᵥ x₀ - b) ⬝ᵥ p ⟨k, hk⟩ := by
    have hlin :
        (A *ᵥ cdIterate A b p x₀ k - b) - (A *ᵥ x₀ - b) =
          A *ᵥ (cdIterate A b p x₀ k - x₀) := by
      rw [mulVec_sub]
      abel
    linarith [sub_dotProduct (A *ᵥ cdIterate A b p x₀ k - b) (A *ᵥ x₀ - b) (p ⟨k, hk⟩),
      congrArg (fun w ↦ w ⬝ᵥ p ⟨k, hk⟩) hlin]
  simp only [cdStepSize_def, hres]

/-- Expanding subspace residual orthogonality: under `A.PosDef` and `IsConjugateDirections A p`,
for every `k ≤ m` and `j : Fin m` with `j.1 < k`, `(A *ᵥ cdIterate A b p x₀ k - b) ⬝ᵥ p j = 0`. -/
theorem cdIterate_residual_orthog {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {m : ℕ} {p : Fin m → ι → ℝ} (hp : IsConjugateDirections A p) (x₀ : ι → ℝ)
    {k : ℕ} (hk : k ≤ m) (j : Fin m) (hj : j.val < k) :
    (A *ᵥ cdIterate A b p x₀ k - b) ⬝ᵥ p j = 0 := by
  induction k with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    rw [cdIterate_succ_of_lt A b p x₀ hkm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
    · have ihj : (A *ᵥ cdIterate A b p x₀ k - b) ⬝ᵥ p j = 0 := ih (le_of_lt hkm) hjk
      have hne : j ≠ ⟨k, hkm⟩ := fun h ↦ (ne_of_lt hjk) (congrArg Fin.val h)
      rw [cdStep_def, mulVec_add, mulVec_smul,
        show A *ᵥ cdIterate A b p x₀ k +
            cdStepSize A b (cdIterate A b p x₀ k) (p ⟨k, hkm⟩) • (A *ᵥ p ⟨k, hkm⟩) - b =
          (A *ᵥ cdIterate A b p x₀ k - b) +
            cdStepSize A b (cdIterate A b p x₀ k) (p ⟨k, hkm⟩) • (A *ᵥ p ⟨k, hkm⟩) by abel,
        add_dotProduct, smul_dotProduct, smul_eq_mul, ihj, zero_add,
        dotProduct_comm (A *ᵥ p ⟨k, hkm⟩) (p j), hp.dotProduct_mulVec_eq_zero hne, mul_zero]
    · have hj_eq : j = ⟨k, hkm⟩ := Fin.ext hjeq
      rw [hj_eq]
      exact cdStep_residual_orthog hA b (cdIterate A b p x₀ k) (hp.ne_zero ⟨k, hkm⟩)

/-- Stationary-point absorption: if `A *ᵥ cdIterate A b p x₀ k₀ = b` at step `k₀`, then all
subsequent iterates `k ≥ k₀` equal `cdIterate A b p x₀ k₀`. -/
theorem cdIterate_eq_of_mulVec_eq {A : Matrix ι ι ℝ} {b : ι → ℝ} {m : ℕ}
    {p : Fin m → ι → ℝ} {x₀ : ι → ℝ} {k₀ k : ℕ}
    (hsol : A *ᵥ cdIterate A b p x₀ k₀ = b) (hk : k₀ ≤ k) :
    cdIterate A b p x₀ k = cdIterate A b p x₀ k₀ := by
  induction k with
  | zero =>
    obtain rfl : k₀ = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | succ k ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · rfl
    · have ihk := ih (Nat.le_of_lt_succ hlt)
      have hsolk : A *ᵥ cdIterate A b p x₀ k = b := by rwa [ihk]
      by_cases hkm : k < m
      · rw [cdIterate_succ_of_lt A b p x₀ hkm, cdStep_of_mulVec_eq hsolk, ihk]
      · rw [cdIterate_succ_of_ge A b p x₀ (le_of_not_gt hkm), ihk]

/-- Exact finite termination of the residual: when `A.PosDef`, `IsConjugateDirections A p`, and
`m = Fintype.card ι`, the `m`-th iterate solves `A *ᵥ cdIterate A b p x₀ m = b`. -/
theorem mulVec_cdIterate_eq_of_card {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ)
    {m : ℕ} {p : Fin m → ι → ℝ} (hp : IsConjugateDirections A p) (x₀ : ι → ℝ)
    (hm : m = Fintype.card ι) :
    A *ᵥ cdIterate A b p x₀ m = b := by
  set r := A *ᵥ cdIterate A b p x₀ m - b
  have hspan : Submodule.span ℝ (Set.range p) = ⊤ :=
    hp.span_eq_top (by simp [hm]) hA
  have horth : ∀ v ∈ Submodule.span ℝ (Set.range p), r ⬝ᵥ v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      exact cdIterate_residual_orthog hA b hp x₀ le_rfl j j.isLt
    · simp
    · intro u w _ _ hu hw
      rw [dotProduct_add, hu, hw, add_zero]
    · intro c u _ hu
      rw [dotProduct_smul, smul_eq_mul, hu, mul_zero]
  have hrr : r ⬝ᵥ r = 0 := horth r (hspan ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hrr)

/-- Exact finite termination at `A⁻¹ *ᵥ b` in `m = Fintype.card ι` steps along an `A`-conjugate
family. -/
theorem cdIterate_eq_inv_mulVec_of_card [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b : ι → ℝ) {m : ℕ} {p : Fin m → ι → ℝ} (hp : IsConjugateDirections A p)
    (x₀ : ι → ℝ) (hm : m = Fintype.card ι) :
    cdIterate A b p x₀ m = A⁻¹ *ᵥ b :=
  eq_inv_mulVec_of_posDef hA (mulVec_cdIterate_eq_of_card hA b hp x₀ hm)

/-- `Fin n` specialization: `A *ᵥ cdIterate A b p x₀ n = b` along any `A`-conjugate family
`p : Fin n → Fin n → ℝ`. -/
theorem mulVec_cdIterate_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {p : Fin n → Fin n → ℝ} (hp : IsConjugateDirections A p) (x₀ : Fin n → ℝ) :
    A *ᵥ cdIterate A b p x₀ n = b :=
  mulVec_cdIterate_eq_of_card hA b hp x₀ (Fintype.card_fin n).symm

/-- `Fin n` specialization: `cdIterate A b p x₀ n = A⁻¹ *ᵥ b` along any `A`-conjugate family
`p : Fin n → Fin n → ℝ`. -/
theorem cdIterate_fin_eq_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {p : Fin n → Fin n → ℝ} (hp : IsConjugateDirections A p) (x₀ : Fin n → ℝ) :
    cdIterate A b p x₀ n = A⁻¹ *ᵥ b :=
  cdIterate_eq_inv_mulVec_of_card hA b hp x₀ (Fintype.card_fin n).symm

/-- Finite termination in at most `n` steps on `Fin n → ℝ` along any `A`-conjugate family
`p : Fin n → Fin n → ℝ`. -/
theorem exists_le_cdIterate_fin_eq_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b : Fin n → ℝ) {p : Fin n → Fin n → ℝ}
    (hp : IsConjugateDirections A p) (x₀ : Fin n → ℝ) :
    ∃ k ≤ n, cdIterate A b p x₀ k = A⁻¹ *ᵥ b :=
  ⟨n, le_rfl, cdIterate_fin_eq_inv_mulVec hA b hp x₀⟩

end CdIterate

/-! ### 3. Hestenes–Stiefel Conjugate Gradient Algorithm -/

/-- State `(x, r, p)` of the Hestenes–Stiefel Conjugate Gradient recurrence on `ι → ℝ`. -/
@[ext]
structure CgState (ι : Type*) where
  /-- Current primal iterate `x_k : ι → ℝ`. -/
  x : ι → ℝ
  /-- Current linear residual vector `r_k : ι → ℝ` (`A *ᵥ x_k - b`). -/
  r : ι → ℝ
  /-- Current conjugate search direction `p_k : ι → ℝ`. -/
  p : ι → ℝ

section HestenesStiefel

variable {ι : Type*} [Fintype ι]

/-- Initial Hestenes–Stiefel Conjugate Gradient state `(x₀, A *ᵥ x₀ - b, -(A *ᵥ x₀ - b))`. -/
@[expose] noncomputable def cgInit (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : CgState ι where
  x := x₀
  r := A *ᵥ x₀ - b
  p := -(A *ᵥ x₀ - b)

/-- Definitional expansion of `PaperLib.Optimization.cgInit`. -/
lemma cgInit_def (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) :
    cgInit A b x₀ = ⟨x₀, A *ᵥ x₀ - b, -(A *ᵥ x₀ - b)⟩ := rfl

@[simp, grind =] lemma cgInit_x (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : (cgInit A b x₀).x = x₀ := rfl

@[simp, grind =]
lemma cgInit_r (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : (cgInit A b x₀).r = A *ᵥ x₀ - b := rfl

@[simp, grind =]
lemma cgInit_p (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : (cgInit A b x₀).p = -(A *ᵥ x₀ - b) := rfl

/-- Hestenes–Stiefel primal step ratio `α = (s.r ⬝ᵥ s.r) / (s.p ⬝ᵥ (A *ᵥ s.p))`. -/
@[expose] noncomputable def cgAlpha (A : Matrix ι ι ℝ) (s : CgState ι) : ℝ :=
  (s.r ⬝ᵥ s.r) / (s.p ⬝ᵥ (A *ᵥ s.p))

/-- Definitional expansion of `PaperLib.Optimization.cgAlpha`. -/
lemma cgAlpha_def (A : Matrix ι ι ℝ) (s : CgState ι) :
    cgAlpha A s = (s.r ⬝ᵥ s.r) / (s.p ⬝ᵥ (A *ᵥ s.p)) := rfl

@[simp]
lemma cgAlpha_of_r_eq_zero (A : Matrix ι ι ℝ) {s : CgState ι} (hr : s.r = 0) :
    cgAlpha A s = 0 := by simp [cgAlpha_def, hr]

/-- Hestenes–Stiefel / Fletcher–Reeves direction update ratio `β = (r' ⬝ᵥ r') / (r ⬝ᵥ r)`. -/
@[expose] noncomputable def cgBeta (r r' : ι → ℝ) : ℝ := (r' ⬝ᵥ r') / (r ⬝ᵥ r)

/-- Definitional expansion of `PaperLib.Optimization.cgBeta`. -/
lemma cgBeta_def (r r' : ι → ℝ) : cgBeta r r' = (r' ⬝ᵥ r') / (r ⬝ᵥ r) := rfl

@[simp, grind =] lemma cgBeta_zero_right (r : ι → ℝ) : cgBeta r 0 = 0 := by simp [cgBeta_def]

@[simp, grind =] lemma cgBeta_zero_left (r' : ι → ℝ) : cgBeta 0 r' = 0 := by simp [cgBeta_def]

/-- Absorbing single-step Hestenes–Stiefel Conjugate Gradient transition: fixes `s` when
`s.r = 0`, and otherwise updates `x' = x + α • p`, `r' = r + α • (A *ᵥ p)`,
`p' = -r' + β • p`. -/
@[expose] noncomputable def cgStep (A : Matrix ι ι ℝ) (s : CgState ι) : CgState ι :=
  if s.r = 0 then s else
    let α := cgAlpha A s
    let r' := s.r + α • (A *ᵥ s.p)
    let β := cgBeta s.r r'
    { x := s.x + α • s.p, r := r', p := -r' + β • s.p }

/-- Definitional expansion of `PaperLib.Optimization.cgStep`. -/
lemma cgStep_def (A : Matrix ι ι ℝ) (s : CgState ι) :
    cgStep A s =
      if s.r = 0 then s else
        let α := cgAlpha A s
        let r' := s.r + α • (A *ᵥ s.p)
        let β := cgBeta s.r r'
        { x := s.x + α • s.p, r := r', p := -r' + β • s.p } := rfl

@[simp]
lemma cgStep_of_r_eq_zero (A : Matrix ι ι ℝ) {s : CgState ι} (hr : s.r = 0) :
    cgStep A s = s := by simp [cgStep_def, hr]

/-- Non-stationary unfolding of `PaperLib.Optimization.cgStep` when `s.r ≠ 0`. -/
lemma cgStep_of_r_ne_zero (A : Matrix ι ι ℝ) {s : CgState ι} (hr : s.r ≠ 0) :
    cgStep A s =
      let α := cgAlpha A s
      let r' := s.r + α • (A *ᵥ s.p)
      let β := cgBeta s.r r'
      { x := s.x + α • s.p, r := r', p := -r' + β • s.p } := by simp [cgStep_def, hr]

/-- Hestenes–Stiefel Conjugate Gradient trajectory `k ↦ (x_k, r_k, p_k)` from initial guess `x₀`. -/
@[expose] noncomputable def cgIter (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : ℕ → CgState ι
  | 0 => cgInit A b x₀
  | k + 1 => cgStep A (cgIter A b x₀ k)

@[simp, grind =]
lemma cgIter_zero (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) : cgIter A b x₀ 0 = cgInit A b x₀ := rfl

/-- Single-step recurrence for `PaperLib.Optimization.cgIter`. -/
lemma cgIter_succ (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (k : ℕ) :
    cgIter A b x₀ (k + 1) = cgStep A (cgIter A b x₀ k) := rfl

/-- Exact residual identity: at every iteration `k`, `(cgIter A b x₀ k).r = A *ᵥ x_k - b`. -/
theorem cgIter_r_eq_residual (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) (k : ℕ) :
    (cgIter A b x₀ k).r = A *ᵥ (cgIter A b x₀ k).x - b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cgIter_succ]
    by_cases hr : (cgIter A b x₀ k).r = 0
    · rw [cgStep_of_r_eq_zero A hr, ih]
    · rw [cgStep_of_r_ne_zero A hr]
      dsimp only
      rw [ih, mulVec_add, mulVec_smul]
      abel

/-- Whenever the residual vanishes at step `k`, the conjugate search direction at step `k` also
vanishes. -/
theorem cgIter_p_eq_zero_of_r_eq_zero {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {k : ℕ}
    (hr : (cgIter A b x₀ k).r = 0) :
    (cgIter A b x₀ k).p = 0 := by
  induction k with
  | zero =>
    simp only [cgIter_zero, cgInit_r] at hr
    simp [hr]
  | succ k ih =>
    rw [cgIter_succ] at hr ⊢
    by_cases hrk : (cgIter A b x₀ k).r = 0
    · rw [cgStep_of_r_eq_zero A hrk]
      exact ih hrk
    · rw [cgStep_of_r_ne_zero A hrk] at hr ⊢
      dsimp only at hr ⊢
      simp [hr]

/-- Absorbing property of `cgIter`: once `(cgIter A b x₀ k₀).r = 0`, the full state remains fixed
for all `k ≥ k₀`. -/
theorem cgIter_eq_of_r_eq_zero {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {k₀ k : ℕ}
    (hr : (cgIter A b x₀ k₀).r = 0) (hk : k₀ ≤ k) :
    cgIter A b x₀ k = cgIter A b x₀ k₀ := by
  induction k with
  | zero =>
    obtain rfl : k₀ = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | succ k ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · rfl
    · have ihk := ih (Nat.le_of_lt_succ hlt)
      have hrk : (cgIter A b x₀ k).r = 0 := by rw [ihk, hr]
      rw [cgIter_succ, cgStep_of_r_eq_zero A hrk, ihk]

private lemma cgIter_r_ne_zero_of_le {A : Matrix ι ι ℝ} {b x₀ : ι → ℝ} {j k : ℕ}
    (hjk : j ≤ k) (hrk : (cgIter A b x₀ k).r ≠ 0) :
    (cgIter A b x₀ j).r ≠ 0 := by
  intro hrj
  apply hrk
  rw [cgIter_eq_of_r_eq_zero hrj hjk, hrj]

/-- Coupled invariant of Hestenes–Stiefel CG proved by simultaneous strong induction on `k`:
(1) descent alignment `r_k ⬝ᵥ p_k = -(r_k ⬝ᵥ r_k)`,
(2) mutual residual orthogonality `r_i ⬝ᵥ r_k = 0` (`i < k`),
(3) mutual direction `A`-conjugacy `p_i ⬝ᵥ (A *ᵥ p_k) = 0` (`i < k`), and
(4) residual-direction orthogonality `r_k ⬝ᵥ p_i = 0` (`i < k`). -/
private theorem cgIter_invariants {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ) :
    ∀ k : ℕ,
      ((cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).p =
        -((cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).r)) ∧
      (∀ i < k, (cgIter A b x₀ i).r ⬝ᵥ (cgIter A b x₀ k).r = 0) ∧
      (∀ i < k, (cgIter A b x₀ i).p ⬝ᵥ (A *ᵥ (cgIter A b x₀ k).p) = 0) ∧
      (∀ i < k, (cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ i).p = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · intro i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro i hi; exact absurd hi (Nat.not_lt_zero _)
      · intro i hi; exact absurd hi (Nat.not_lt_zero _)
    · by_cases hrk : (cgIter A b x₀ k).r = 0
      · have hs : cgIter A b x₀ (k + 1) = cgIter A b x₀ k := by
          rw [cgIter_succ, cgStep_of_r_eq_zero A hrk]
        have hr1 : (cgIter A b x₀ (k + 1)).r = 0 := by rw [hs, hrk]
        have hp1 : (cgIter A b x₀ (k + 1)).p = 0 := cgIter_p_eq_zero_of_r_eq_zero hr1
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hr1, hp1]
        · intro i _; simp [hr1]
        · intro i _; simp [hp1]
        · intro i _; simp [hr1]
      · set sk := cgIter A b x₀ k
        have ihk := ih k (Nat.lt_succ_self k)
        have hstep : cgIter A b x₀ (k + 1) = cgStep A sk := rfl
        have hrk_pos : 0 < sk.r ⬝ᵥ sk.r := real_dotProduct_self_pos hrk
        have hpk_ne : sk.p ≠ 0 := fun hp0 ↦ by
          have h0 : sk.r ⬝ᵥ sk.p = 0 := by simp [hp0]
          linarith [ihk.1]
        have hpAp_pos : 0 < sk.p ⬝ᵥ (A *ᵥ sk.p) := by simpa using hA.dotProduct_mulVec_pos hpk_ne
        have hr1_eq : (cgIter A b x₀ (k + 1)).r = sk.r + cgAlpha A sk • (A *ᵥ sk.p) := by
          rw [hstep, cgStep_of_r_ne_zero A hrk]
        have hp1_eq :
            (cgIter A b x₀ (k + 1)).p =
              -(cgIter A b x₀ (k + 1)).r + cgBeta sk.r (cgIter A b x₀ (k + 1)).r • sk.p := by
          rw [hr1_eq, hstep, cgStep_of_r_ne_zero A hrk]
        have hI4 : ∀ i < k + 1, (cgIter A b x₀ (k + 1)).r ⬝ᵥ (cgIter A b x₀ i).p = 0 := by
          intro i hi
          rw [hr1_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
          · rw [ihk.2.2.2 i hik, zero_add, dotProduct_comm (A *ᵥ sk.p) _, ihk.2.2.1 i hik, mul_zero]
          · change sk.r ⬝ᵥ sk.p + cgAlpha A sk * ((A *ᵥ sk.p) ⬝ᵥ sk.p) = 0
            rw [ihk.1, cgAlpha_def, dotProduct_comm (A *ᵥ sk.p) sk.p,
              div_mul_cancel₀ _ hpAp_pos.ne']
            ring
        have hI1 :
            (cgIter A b x₀ (k + 1)).r ⬝ᵥ (cgIter A b x₀ (k + 1)).p =
              -((cgIter A b x₀ (k + 1)).r ⬝ᵥ (cgIter A b x₀ (k + 1)).r) := by
          rw [hp1_eq, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
            show (cgIter A b x₀ (k + 1)).r ⬝ᵥ sk.p = 0 from hI4 k (Nat.lt_succ_self k),
            mul_zero, add_zero]
        have hI2 : ∀ i < k + 1, (cgIter A b x₀ i).r ⬝ᵥ (cgIter A b x₀ (k + 1)).r = 0 := by
          intro i hi
          rcases i with _ | j
          · rw [show (cgIter A b x₀ 0).r = -(cgIter A b x₀ 0).p by simp,
              neg_dotProduct, dotProduct_comm, hI4 0 hi, neg_zero]
          · have hjk : j < k := Nat.succ_lt_succ_iff.mp hi
            have hrj : (cgIter A b x₀ j).r ≠ 0 := cgIter_r_ne_zero_of_le (le_of_lt hjk) hrk
            have hpj1 :
                (cgIter A b x₀ (j + 1)).p = -(cgIter A b x₀ (j + 1)).r +
                  cgBeta (cgIter A b x₀ j).r (cgIter A b x₀ (j + 1)).r • (cgIter A b x₀ j).p := by
              rw [cgIter_succ, cgStep_of_r_ne_zero A hrj]
            have hrj1 :
                (cgIter A b x₀ (j + 1)).r = -(cgIter A b x₀ (j + 1)).p +
                  cgBeta (cgIter A b x₀ j).r (cgIter A b x₀ (j + 1)).r • (cgIter A b x₀ j).p := by
              ext idx; have hidx := congrFun hpj1 idx
              simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢
              linarith
            rw [hrj1, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
              dotProduct_comm (cgIter A b x₀ (j + 1)).p _, hI4 (j + 1) hi,
              dotProduct_comm (cgIter A b x₀ j).p _, hI4 j (Nat.lt_succ_of_lt hjk)]
            ring
        have hI3 : ∀ i < k + 1, (cgIter A b x₀ i).p ⬝ᵥ (A *ᵥ (cgIter A b x₀ (k + 1)).p) = 0 := by
          intro i hi
          have hik_le : i ≤ k := Nat.lt_succ_iff.mp hi
          have hri : (cgIter A b x₀ i).r ≠ 0 := cgIter_r_ne_zero_of_le hik_le hrk
          have ihi := ih i hi
          have hpi_ne : (cgIter A b x₀ i).p ≠ 0 := fun hp0 ↦ by
            have h0 : (cgIter A b x₀ i).r ⬝ᵥ (cgIter A b x₀ i).p = 0 := by simp [hp0]
            linarith [ihi.1, real_dotProduct_self_pos hri]
          have hαi_pos : 0 < cgAlpha A (cgIter A b x₀ i) :=
            div_pos (real_dotProduct_self_pos hri) (by simpa using hA.dotProduct_mulVec_pos hpi_ne)
          have hri1_eq : (cgIter A b x₀ (i + 1)).r =
              (cgIter A b x₀ i).r + cgAlpha A (cgIter A b x₀ i) • (A *ᵥ (cgIter A b x₀ i).p) := by
            rw [cgIter_succ, cgStep_of_r_ne_zero A hri]
          have hApi : A *ᵥ (cgIter A b x₀ i).p =
              (cgAlpha A (cgIter A b x₀ i))⁻¹ •
                ((cgIter A b x₀ (i + 1)).r - (cgIter A b x₀ i).r) := by
            rw [hri1_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hαi_pos.ne', one_smul]
          rw [real_dotProduct_mulVec_comm hA, hp1_eq, add_dotProduct, neg_dotProduct,
            smul_dotProduct, smul_eq_mul]
          rcases hik_le.lt_or_eq with hik | hik_eq
          · have hp_orth : sk.p ⬝ᵥ (A *ᵥ (cgIter A b x₀ i).p) = 0 := by
              rw [real_dotProduct_mulVec_comm hA]
              exact ihk.2.2.1 i hik
            rw [hp_orth, mul_zero, add_zero, hApi, dotProduct_smul, dotProduct_sub, smul_eq_mul,
              dotProduct_comm _ (cgIter A b x₀ (i + 1)).r, hI2 (i + 1) (Nat.succ_lt_succ hik),
              dotProduct_comm _ (cgIter A b x₀ i).r, hI2 i hi]
            ring
          · obtain rfl := hik_eq.symm
            have hterm1 :
                (cgIter A b x₀ (k + 1)).r ⬝ᵥ (A *ᵥ sk.p) =
                  ((sk.p ⬝ᵥ (A *ᵥ sk.p)) / (sk.r ⬝ᵥ sk.r)) *
                    ((cgIter A b x₀ (k + 1)).r ⬝ᵥ (cgIter A b x₀ (k + 1)).r) :=
              calc (cgIter A b x₀ (k + 1)).r ⬝ᵥ (A *ᵥ (cgIter A b x₀ k).p)
                _ = (cgIter A b x₀ (k + 1)).r ⬝ᵥ
                      ((cgAlpha A (cgIter A b x₀ k))⁻¹ •
                        ((cgIter A b x₀ (k + 1)).r - (cgIter A b x₀ k).r)) := by rw [hApi]
                _ = ((sk.p ⬝ᵥ (A *ᵥ sk.p)) / (sk.r ⬝ᵥ sk.r)) *
                      ((cgIter A b x₀ (k + 1)).r ⬝ᵥ (cgIter A b x₀ (k + 1)).r) := by
                  rw [dotProduct_smul, dotProduct_sub, smul_eq_mul,
                    dotProduct_comm (cgIter A b x₀ (k + 1)).r (cgIter A b x₀ k).r,
                    hI2 k (Nat.lt_succ_self k), sub_zero, cgAlpha_def, inv_div]
            change -((cgIter A b x₀ (k + 1)).r ⬝ᵥ (A *ᵥ sk.p)) +
                cgBeta sk.r (cgIter A b x₀ (k + 1)).r * (sk.p ⬝ᵥ (A *ᵥ sk.p)) = 0
            rw [hterm1, cgBeta_def]
            ring
        exact ⟨hI1, hI2, hI3, hI4⟩

/-- Descent alignment identity: under `A.PosDef`,
`(cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).p = -((cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).r)`. -/
theorem cgIter_r_dotProduct_p {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ) (k : ℕ) :
    (cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).p =
      -((cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).r) :=
  (cgIter_invariants hA b x₀ k).1

/-- Non-breakdown of search directions: under `A.PosDef`, `(cgIter A b x₀ k).r ≠ 0` implies
`(cgIter A b x₀ k).p ≠ 0`. -/
theorem cgIter_p_ne_zero_of_r_ne_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) {b x₀ : ι → ℝ} {k : ℕ}
    (hr : (cgIter A b x₀ k).r ≠ 0) :
    (cgIter A b x₀ k).p ≠ 0 := by
  intro hp
  have h0 : (cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ k).p = 0 := by simp [hp]
  linarith [cgIter_r_dotProduct_p hA b x₀ k, real_dotProduct_self_pos hr]

/-- Strict positivity of the `A`-energy denominator `p_k ⬝ᵥ (A *ᵥ p_k)` whenever `r_k ≠ 0`. -/
theorem cgIter_p_dotProduct_mulVec_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {b x₀ : ι → ℝ} {k : ℕ}
    (hr : (cgIter A b x₀ k).r ≠ 0) :
    0 < (cgIter A b x₀ k).p ⬝ᵥ (A *ᵥ (cgIter A b x₀ k).p) := by
  simpa using hA.dotProduct_mulVec_pos (cgIter_p_ne_zero_of_r_ne_zero hA hr)

/-- Strict positivity of `cgAlpha A (cgIter A b x₀ k)` whenever `r_k ≠ 0`. -/
theorem cgAlpha_cgIter_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {b x₀ : ι → ℝ} {k : ℕ}
    (hr : (cgIter A b x₀ k).r ≠ 0) : 0 < cgAlpha A (cgIter A b x₀ k) :=
  div_pos (real_dotProduct_self_pos hr) (cgIter_p_dotProduct_mulVec_pos hA hr)

/-- Orthogonality of residual `r_k` against all preceding search directions `p_i` (`i < k`). -/
theorem cgIter_r_dotProduct_p_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ)
    {i k : ℕ} (hik : i < k) : (cgIter A b x₀ k).r ⬝ᵥ (cgIter A b x₀ i).p = 0 :=
  (cgIter_invariants hA b x₀ k).2.2.2 i hik

/-- Mutual orthogonality of Hestenes–Stiefel CG residuals for `i < k`. -/
theorem cgIter_r_dotProduct_r_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ)
    {i k : ℕ} (hik : i < k) : (cgIter A b x₀ i).r ⬝ᵥ (cgIter A b x₀ k).r = 0 :=
  (cgIter_invariants hA b x₀ k).2.1 i hik

/-- Mutual Euclidean orthogonality of all distinct Hestenes–Stiefel CG residuals (`i ≠ j`). -/
theorem cgIter_r_dotProduct_r_eq_zero_of_ne {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ)
    {i j : ℕ} (hij : i ≠ j) : (cgIter A b x₀ i).r ⬝ᵥ (cgIter A b x₀ j).r = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact cgIter_r_dotProduct_r_eq_zero hA b x₀ hlt
  · rw [dotProduct_comm]; exact cgIter_r_dotProduct_r_eq_zero hA b x₀ hgt

/-- Mutual `A`-conjugacy of Hestenes–Stiefel CG search directions for `i < k`. -/
theorem cgIter_p_dotProduct_mulVec_p_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ)
    {i k : ℕ} (hik : i < k) : (cgIter A b x₀ i).p ⬝ᵥ (A *ᵥ (cgIter A b x₀ k).p) = 0 :=
  (cgIter_invariants hA b x₀ k).2.2.1 i hik

/-- Mutual `A`-conjugacy of all distinct Hestenes–Stiefel CG search directions (`i ≠ j`). -/
theorem cgIter_p_dotProduct_mulVec_p_eq_zero_of_ne {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x₀ : ι → ℝ) {i j : ℕ} (hij : i ≠ j) :
    (cgIter A b x₀ i).p ⬝ᵥ (A *ᵥ (cgIter A b x₀ j).p) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact cgIter_p_dotProduct_mulVec_p_eq_zero hA b x₀ hlt
  · rw [real_dotProduct_mulVec_comm hA]; exact cgIter_p_dotProduct_mulVec_p_eq_zero hA b x₀ hgt

/-- As long as `(cgIter A b x₀ k).r ≠ 0` for all `k < m`, the generated search directions
`fun k : Fin m ↦ (cgIter A b x₀ k.1).p` form an `A`-conjugate family. -/
theorem isConjugateDirections_cgIter_p {A : Matrix ι ι ℝ} (hA : A.PosDef) {b x₀ : ι → ℝ}
    {m : ℕ} (hr : ∀ k < m, (cgIter A b x₀ k).r ≠ 0) :
    IsConjugateDirections A (fun k : Fin m ↦ (cgIter A b x₀ k.val).p) :=
  ⟨fun k ↦ cgIter_p_ne_zero_of_r_ne_zero hA (hr k.val k.isLt), fun _ _ hij ↦
    cgIter_p_dotProduct_mulVec_p_eq_zero_of_ne hA b x₀ (Fin.val_ne_of_ne hij)⟩

/-- Exact finite termination of Hestenes–Stiefel CG residuals in at most `Fintype.card ι` steps:
`(cgIter A b x₀ (Fintype.card ι)).r = 0`. -/
theorem cgIter_card_r_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ) :
    (cgIter A b x₀ (Fintype.card ι)).r = 0 := by
  by_contra hr_ne
  have hall : ∀ k < Fintype.card ι + 1, (cgIter A b x₀ k).r ≠ 0 := fun k hk ↦
    cgIter_r_ne_zero_of_le (Nat.lt_succ_iff.mp hk) hr_ne
  have hli :=
    ((isConjugateDirections_cgIter_p hA hall).linearIndependent hA).fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi] at hli; omega

/-- Exact finite termination: `A *ᵥ (cgIter A b x₀ (Fintype.card ι)).x = b`. -/
theorem mulVec_cgIter_card_x {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x₀ : ι → ℝ) :
    A *ᵥ (cgIter A b x₀ (Fintype.card ι)).x = b := by
  have hr0 := cgIter_card_r_eq_zero hA b x₀
  rw [cgIter_r_eq_residual] at hr0; exact sub_eq_zero.mp hr0

/-- Exact finite termination of Hestenes–Stiefel CG primal iterate at `A⁻¹ *ᵥ b`. -/
theorem cgIter_card_x_eq_inv_mulVec [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x₀ : ι → ℝ) : (cgIter A b x₀ (Fintype.card ι)).x = A⁻¹ *ᵥ b :=
  eq_inv_mulVec_of_posDef hA (mulVec_cgIter_card_x hA b x₀)

/-- `Fin n` specialization: `(cgIter A b x₀ n).r = 0` under `A.PosDef`. -/
theorem cgIter_fin_r_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : Fin n → ℝ) : (cgIter A b x₀ n).r = 0 := by
  simpa [Fintype.card_fin] using cgIter_card_r_eq_zero hA b x₀

/-- `Fin n` specialization: `A *ᵥ (cgIter A b x₀ n).x = b` under `A.PosDef`. -/
theorem mulVec_cgIter_fin_x {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : Fin n → ℝ) : A *ᵥ (cgIter A b x₀ n).x = b := by
  simpa [Fintype.card_fin] using mulVec_cgIter_card_x hA b x₀

/-- `Fin n` specialization: `(cgIter A b x₀ n).x = A⁻¹ *ᵥ b` under `A.PosDef`. -/
theorem cgIter_fin_x_eq_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : Fin n → ℝ) : (cgIter A b x₀ n).x = A⁻¹ *ᵥ b := by
  simpa [Fintype.card_fin] using cgIter_card_x_eq_inv_mulVec hA b x₀

end HestenesStiefel

end PaperLib.Optimization
