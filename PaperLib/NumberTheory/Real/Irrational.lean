module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.CharZero.RatCast
import TauCeti.Algebra.Squarefree

/-!
# Irrationality and Rational Linear Combinations in ℝ

This module characterizes the prime subfield `(⊥ : Subfield ℝ)` as the image of `ℚ` in `ℝ`, relates
irrationality of real numbers and square roots of squarefree natural numbers to non-membership in
`(⊥ : Subfield ℝ)`, and establishes uniqueness of rational coefficients and `ℚ`-linear independence
of `![1, α]` for irrational `α : ℝ`.

## Main declarations

* `Subfield.mem_bot_iff_ratCast`: an element of `ℝ` lies in `(⊥ : Subfield ℝ)` iff it is a rational
  cast.
* `irrational_iff_notMem_bot_subfield`: `x : ℝ` is irrational iff `x ∉ (⊥ : Subfield ℝ)`.
* `Irrational.notMem_bot_subfield`: an irrational real number does not belong to `(⊥ : Subfield ℝ)`.
* `Squarefree.irrational_sqrt_natCast_iff`: for squarefree `n : ℕ`, `√n` is irrational iff `n ≠ 1`.
* `Squarefree.eq_one_of_sqrt_mem_bot`: if `n : ℕ` is squarefree and `√n ∈ (⊥ : Subfield ℝ)`, then
  `n = 1`.
* `Real.irrational_sqrt_three`: `√3` is irrational.
* `Real.sqrt_three_notMem_bot`: `√3 ∉ (⊥ : Subfield ℝ)`.
* `Real.irrational_sqrt_six`: `√6` is irrational.
* `Irrational.ratCast_add_ratCast_mul_eq_iff`: for irrational `α`, rational linear combinations
  `a₁ + b₁ * α` and `a₂ + b₂ * α` agree iff `a₁ = a₂ ∧ b₁ = b₂`.
* `Irrational.ratCast_add_ratCast_mul_eq_zero_iff`: for irrational `α`, `a + b * α = 0` with
  `a b : ℚ` iff `a = 0 ∧ b = 0`.
* `Irrational.irrational_ratCast_add_ratCast_mul_iff`: for irrational `α` and `a b : ℚ`,
  `a + b * α` is irrational iff `b ≠ 0`.
* `Irrational.linearIndependent_rat_one_pair`: for irrational `α`, `![1, α]` is `ℚ`-linearly
  independent.
* `Real.linearIndependent_rat_one_pair_iff`: `![1, α]` is `ℚ`-linearly independent iff `α` is
  irrational.
* `Real.exists_linearIndependent_rat_one_pair`: there exists `α : ℝ` with `![1, α]` `ℚ`-linearly
  independent.
* `Real.exists_not_linearIndependent_rat_one_pair`: there exists `α : ℝ` with `![1, α]` not
  `ℚ`-linearly independent.

## References

* Émilie Charlier, Célia Cisternino, *Expansions in Cantor real bases*, arXiv:2102.07722 (2021)
  (source licensed under CC0 1.0).
-/

public section

namespace Subfield

/-- A real number belongs to the bottom subfield `(⊥ : Subfield ℝ)` if and only if it is the cast
of a rational number. -/
theorem mem_bot_iff_ratCast {x : ℝ} : x ∈ (⊥ : Subfield ℝ) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ SubfieldClass.ratCast_mem _ q⟩
  have hle : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
  exact RingHom.mem_fieldRange.mp (hle hx)

end Subfield

/-- A real number is irrational if and only if it does not belong to the prime subfield
`(⊥ : Subfield ℝ)`. -/
theorem irrational_iff_notMem_bot_subfield {x : ℝ} :
    Irrational x ↔ x ∉ (⊥ : Subfield ℝ) := by
  rw [Irrational, Set.mem_range, Subfield.mem_bot_iff_ratCast]

/-- An irrational real number does not belong to the prime subfield `(⊥ : Subfield ℝ)`. -/
theorem Irrational.notMem_bot_subfield {x : ℝ} (hx : Irrational x) :
    x ∉ (⊥ : Subfield ℝ) :=
  irrational_iff_notMem_bot_subfield.mp hx

/-- For a squarefree natural number `n`, the real square root `√(n : ℝ)` is irrational if and only
if `n ≠ 1`. -/
theorem Squarefree.irrational_sqrt_natCast_iff {n : ℕ} (hn : Squarefree n) :
    Irrational √(n : ℝ) ↔ n ≠ 1 := by
  rw [_root_.irrational_sqrt_natCast_iff]
  refine ⟨fun hnsq h1 ↦ hnsq (h1 ▸ IsSquare.one), fun hne ↦ hn.not_isSquare ?_⟩
  rwa [Nat.isUnit_iff]

/-- If `n` is a squarefree natural number whose real square root lies in `(⊥ : Subfield ℝ)`, then
`n = 1`. -/
theorem Squarefree.eq_one_of_sqrt_mem_bot {n : ℕ} (hn : Squarefree n)
    (h : √(n : ℝ) ∈ (⊥ : Subfield ℝ)) : n = 1 := by
  by_contra hne
  exact (hn.irrational_sqrt_natCast_iff.mpr hne).notMem_bot_subfield h

/-- The real number `√3` is irrational. -/
theorem Real.irrational_sqrt_three : Irrational √3 := by
  simpa using Nat.prime_three.irrational_sqrt

/-- The real number `√3` does not belong to `(⊥ : Subfield ℝ)`. -/
theorem Real.sqrt_three_notMem_bot : √3 ∉ (⊥ : Subfield ℝ) :=
  Real.irrational_sqrt_three.notMem_bot_subfield

/-- The real number `√6` is irrational. -/
theorem Real.irrational_sqrt_six : Irrational √6 := by
  rw [irrational_sqrt_ofNat_iff]
  rintro ⟨k, hk⟩
  rcases le_or_gt k 2 with hk2 | hk2
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega
  · have h9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk2 hk2
    omega

/-- For an irrational real number `α`, two `ℚ`-linear combinations `(a₁ : ℝ) + (b₁ : ℝ) * α` and
`(a₂ : ℝ) + (b₂ : ℝ) * α` are equal if and only if their coefficients agree. -/
theorem Irrational.ratCast_add_ratCast_mul_eq_iff {α : ℝ} (hα : Irrational α)
    {a₁ b₁ a₂ b₂ : ℚ} :
    (a₁ : ℝ) + (b₁ : ℝ) * α = (a₂ : ℝ) + (b₂ : ℝ) * α ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ Prod.ext_iff.mp <|
    TauCeti.ratCast_add_ratCast_mul_injective (fun q ↦ (hα.ne_rat q).symm) (a₁ := (a₁, b₁))
      (a₂ := (a₂, b₂)) h, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩

/-- For an irrational real number `α` and rationals `a, b`, the combination `(a : ℝ) + (b : ℝ) * α`
vanishes if and only if `a = 0` and `b = 0`. -/
theorem Irrational.ratCast_add_ratCast_mul_eq_zero_iff {α : ℝ} (hα : Irrational α) {a b : ℚ} :
    (a : ℝ) + (b : ℝ) * α = 0 ↔ a = 0 ∧ b = 0 := by
  simpa using hα.ratCast_add_ratCast_mul_eq_iff (a₁ := a) (b₁ := b) (a₂ := 0) (b₂ := 0)

/-- For an irrational real number `α` and rationals `a, b`, the real number `(a : ℝ) + (b : ℝ) * α`
is irrational if and only if `b ≠ 0`. -/
theorem Irrational.irrational_ratCast_add_ratCast_mul_iff {α : ℝ} (hα : Irrational α) {a b : ℚ} :
    Irrational ((a : ℝ) + (b : ℝ) * α) ↔ b ≠ 0 := by
  rw [irrational_ratCast_add_iff, irrational_ratCast_mul_iff, and_iff_left hα]

/-- If `α : ℝ` is irrational, then the pair `![1, α]` is linearly independent over `ℚ`. -/
theorem Irrational.linearIndependent_rat_one_pair {α : ℝ} (hα : Irrational α) :
    LinearIndependent ℚ ![(1 : ℝ), α] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Rat.smul_def,
    mul_one] at hg
  obtain ⟨h0, h1⟩ := hα.ratCast_add_ratCast_mul_eq_zero_iff.mp hg
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

/-- For `α : ℝ`, the pair `![1, α]` is linearly independent over `ℚ` if and only if `α` is
irrational. -/
theorem Real.linearIndependent_rat_one_pair_iff {α : ℝ} :
    LinearIndependent ℚ ![(1 : ℝ), α] ↔ Irrational α := by
  refine ⟨fun hli ↦ ?_, Irrational.linearIndependent_rat_one_pair⟩
  by_contra hrat
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hrat
  have hrel : ∑ i : Fin 2, (![-q, (1 : ℚ)] i) • ![(1 : ℝ), (q : ℝ)] i = 0 := by
    rw [Fin.sum_univ_two]
    simp [Rat.smul_def]
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-q, 1] hrel 1)

/-- There exists a real number `α` such that `![1, α]` is linearly independent over `ℚ`. -/
theorem Real.exists_linearIndependent_rat_one_pair :
    ∃ α : ℝ, LinearIndependent ℚ ![(1 : ℝ), α] :=
  ⟨√3, Real.irrational_sqrt_three.linearIndependent_rat_one_pair⟩

/-- There exists a real number `α` such that `![1, α]` is not linearly independent over `ℚ`. -/
theorem Real.exists_not_linearIndependent_rat_one_pair :
    ∃ α : ℝ, ¬ LinearIndependent ℚ ![(1 : ℝ), α] :=
  ⟨0, fun h ↦ not_irrational_zero (Real.linearIndependent_rat_one_pair_iff.mp h)⟩

end
