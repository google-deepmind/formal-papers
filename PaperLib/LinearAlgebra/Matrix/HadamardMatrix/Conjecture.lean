module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds

/-!
# Real Hadamard Matrices and the Hadamard Conjecture

This module develops a reusable real–integer API for `Matrix.IsHadamard`, the existence predicate
`Matrix.ExistsHadamard`, unconditional constructions and divisibility obstructions, and the
canonical open-conjecture predicate `Matrix.HadamardConjecture`.

A real Hadamard matrix of order $N$ is a square $\{\pm 1\}$-matrix $H$ satisfying
$H H^{\top} = N I_N$ and $H^{\top} H = N I_N$. Hadamard (1893) proved that every such matrix
attains the maximal determinant bound $|\det H| = N^{N/2}$, showed that $N > 2$ forces $4 \mid N$,
and conjectured that a real Hadamard matrix exists for every order $N = 4k$ ($k \ge 1$). While
large infinite families have been constructed — notably Sylvester's $2^j$-order matrices and the
Paley quadratic-residue constructions (1933) — the general existence claim for every multiple of $4$
remains open (the smallest unresolved order being $668$).

Following Mathlib's `RiemannHypothesis` pattern, `Matrix.HadamardConjecture` is formalized strictly
as a `Prop` predicate (never as a `megatheorem` or `axiom`). All results in this module are proved
under standard Lean axioms, including unconditional constructions and obstructions as well as
conditional consequences under `(hHC : HadamardConjecture)`.

## References

* J. Hadamard, *Résolution d'une question relative aux déterminants*, Bull. Sci. Math. **17**
  (1893), 240–246.
* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311–320.
* W. de Launey and D. L. Flannery, *Algebraic Design Theory*, Mathematical Surveys and Monographs
  **175**, American Mathematical Society, 2011.
* Anna Kazakova, *On exact discretization of the $L_2$-norm in the space spanned by the first
  $N$ Rademacher functions*, arXiv:2608.25058 (2026) (source licensed under CC BY 4.0).

## Main declarations

- `PaperLib.Matrix.IsHadamard.entry_eq_one_or_neg_one`, `PaperLib.Matrix.IsHadamard.entry_sq`,
  `PaperLib.Matrix.IsHadamard.mul_transpose_of_real`,
  `PaperLib.Matrix.IsHadamard.transpose_mul_of_real`,
  `PaperLib.Matrix.IsHadamard.dotProduct_col_eq_zero`, `PaperLib.Matrix.IsHadamard.col_ne_of_ne`:
  real Hadamard entry, orthogonality, and distinct-column separation identities.
- `PaperLib.Matrix.IsHadamard.intCast`, `PaperLib.Matrix.IsHadamard.exists_int_of_real`,
  `PaperLib.Matrix.IsHadamard.four_dvd_card_of_real`:
  bijective correspondence between real and integral Hadamard matrices and the real divisibility
  obstruction $4 \mid |n|$ for $|n| > 2$.
- `PaperLib.Matrix.ExistsHadamard`, `PaperLib.Matrix.existsHadamard_def`,
  `PaperLib.Matrix.existsHadamard_iff`, `PaperLib.Matrix.existsHadamard_iff_int`,
  `PaperLib.Matrix.existsHadamard_iff_fintype`:
  order-$N$ existence predicate and equivalences with integral matrices and arbitrary finite index
  types of cardinality $N$.
- `PaperLib.Matrix.existsHadamard_zero`, `PaperLib.Matrix.existsHadamard_one`,
  `PaperLib.Matrix.existsHadamard_two`, `PaperLib.Matrix.existsHadamard_four`,
  `PaperLib.Matrix.existsHadamard_eight`, `PaperLib.Matrix.existsHadamard_sixteen`,
  `PaperLib.Matrix.existsHadamard_two_pow`, `PaperLib.Matrix.existsHadamard_mul`:
  unconditional existence at order $0$, all orders $2^j$ via `Matrix.sylvesterMatrix`, and
  closure under multiplication via Kronecker products.
- `PaperLib.Matrix.four_dvd_of_existsHadamard`,
  `PaperLib.Matrix.not_existsHadamard_of_gt_two_of_not_four_dvd`,
  `PaperLib.Matrix.not_existsHadamard_of_mod_four_eq_one`,
  `PaperLib.Matrix.not_existsHadamard_of_mod_four_eq_two`,
  `PaperLib.Matrix.not_existsHadamard_of_mod_four_eq_three`,
  `PaperLib.Matrix.not_existsHadamard_three`, `PaperLib.Matrix.not_existsHadamard_five`,
  `PaperLib.Matrix.not_existsHadamard_six`, `PaperLib.Matrix.not_existsHadamard_seven`:
  unconditional divisibility obstructions and explicit non-existence witnesses.
- `PaperLib.Matrix.HadamardConjecture`, `PaperLib.Matrix.hadamardConjecture_def`,
  `PaperLib.Matrix.hadamardConjecture_iff`,
  `PaperLib.Matrix.hadamardConjecture_iff_forall_four_dvd`,
  `PaperLib.Matrix.hadamardConjecture_iff_forall_pos_four_dvd`,
  `PaperLib.Matrix.ExistsHadamard.of_hadamardConjecture`,
  `PaperLib.Matrix.existsHadamard_iff_of_hadamardConjecture`,
  `PaperLib.Matrix.existsHadamard_next_multiple_four_of_hadamardConjecture`:
  canonical open-conjecture predicate, equivalent reformulations, full positive-order
  characterization, and bounded-gap existence under the conjecture.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker

/-! ### 1. Real–Integer Hadamard API -/

section RealInteger

variable {n : Type*} [Fintype n] [DecidableEq n]

section RealMatrix

variable {H : Matrix n n ℝ}

/-- Every entry of a real Hadamard matrix is $1$ or $-1$. -/
theorem IsHadamard.entry_eq_one_or_neg_one (hH : H.IsHadamard) (i j : n) :
    H i j = 1 ∨ H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

/-- Every entry of a real Hadamard matrix squares to $1$. -/
theorem IsHadamard.entry_sq (hH : H.IsHadamard) (i j : n) : H i j ^ 2 = 1 := by
  rcases IsHadamard.entry_eq_one_or_neg_one hH i j with h | h <;> simp [h]

/-- Row orthogonality of a real Hadamard matrix: $H H^{\top} = |n| I_n$. -/
theorem IsHadamard.mul_transpose_of_real (hH : H.IsHadamard) :
    H * Hᵀ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose

/-- Column orthogonality of a real Hadamard matrix: $H^{\top} H = |n| I_n$. -/
theorem IsHadamard.transpose_mul_of_real (hH : H.IsHadamard) :
    Hᵀ * H = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul

/-- Distinct columns of a real Hadamard matrix have zero dot product. -/
theorem IsHadamard.dotProduct_col_eq_zero (hH : H.IsHadamard) {j₁ j₂ : n} (hj : j₁ ≠ j₂) :
    dotProduct (fun i ↦ H i j₁) (fun i ↦ H i j₂) = 0 := by
  have h := Matrix.ext_iff.mpr (IsHadamard.transpose_mul_of_real hH) j₁ j₂
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply, hj] using h

/-- Distinct column indices of a real Hadamard matrix over a nonempty index type correspond to
distinct column vectors. -/
theorem IsHadamard.col_ne_of_ne [Nonempty n] (hH : H.IsHadamard) {j₁ j₂ : n}
    (hj : j₁ ≠ j₂) : (fun i ↦ H i j₁) ≠ (fun i ↦ H i j₂) := by
  intro heq
  have hzero : dotProduct (fun i ↦ H i j₁) (fun i ↦ H i j₂) = 0 :=
    IsHadamard.dotProduct_col_eq_zero hH hj
  have hcard : dotProduct (fun i ↦ H i j₁) (fun i ↦ H i j₂) = (Fintype.card n : ℝ) := by
    rw [← heq]
    simp only [dotProduct, ← sq, IsHadamard.entry_sq hH, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

end RealMatrix

/-- Casting an integral Hadamard matrix entrywise from `ℤ` to `ℝ` yields a real Hadamard
matrix. -/
theorem IsHadamard.intCast {B : Matrix n n ℤ} (hB : B.IsHadamard) :
    (B.map (Int.cast : ℤ → ℝ)).IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · refine Unitary.mem_iff_eq_one_or_eq_neg_one.mpr ?_
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hB.apply_mem i j) with h | h <;> simp [h]
  · ext i j
    have hmul := congrArg (Int.cast : ℤ → ℝ) (Matrix.ext_iff.mpr hB.mul_conjTranspose i j)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.one_apply,
      apply_ite] using hmul
  · ext i j
    have hmul := congrArg (Int.cast : ℤ → ℝ) (Matrix.ext_iff.mpr hB.conjTranspose_mul i j)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.one_apply,
      apply_ite] using hmul

/-- Every real Hadamard matrix lifts to an integral Hadamard matrix whose cast to `ℝ` recovers
the original matrix. -/
theorem IsHadamard.exists_int_of_real {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    ∃ B : Matrix n n ℤ, B.IsHadamard ∧ B.map (Int.cast : ℤ → ℝ) = H := by
  classical
  let B : Matrix n n ℤ := Matrix.of fun i j ↦ if H i j = 1 then 1 else -1
  have hmap : B.map (Int.cast : ℤ → ℝ) = H := by
    ext i j
    simp only [Matrix.map_apply, B, Matrix.of_apply]
    rcases IsHadamard.entry_eq_one_or_neg_one hH i j with h | h
    · simp [h]
    · norm_num [h]
  refine ⟨B, ⟨fun i j ↦ ?_, ?_, ?_⟩, hmap⟩
  · refine Unitary.mem_iff_eq_one_or_eq_neg_one.mpr ?_
    dsimp [B]
    split_ifs <;> simp
  · ext i j
    apply Int.cast_injective (α := ℝ)
    have hmul := Matrix.ext_iff.mpr hH.mul_conjTranspose i j
    have hEntry : ∀ a b : n, (B a b : ℝ) = H a b := fun a b ↦ by
      have := Matrix.ext_iff.mpr hmap a b
      simpa [Matrix.map_apply] using this
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.one_apply,
      apply_ite, hEntry] using hmul
  · ext i j
    apply Int.cast_injective (α := ℝ)
    have hmul := Matrix.ext_iff.mpr hH.conjTranspose_mul i j
    have hEntry : ∀ a b : n, (B a b : ℝ) = H a b := fun a b ↦ by
      have := Matrix.ext_iff.mpr hmap a b
      simpa [Matrix.map_apply] using this
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.one_apply,
      apply_ite, hEntry] using hmul

/-- Every real Hadamard matrix of order strictly greater than $2$ has order divisible by $4$. -/
theorem IsHadamard.four_dvd_card_of_real {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (hcard : 2 < Fintype.card n) : 4 ∣ Fintype.card n := by
  obtain ⟨B, hB, _⟩ := IsHadamard.exists_int_of_real hH
  exact hB.four_dvd_card hcard

end RealInteger

/-! ### 2. Existence Predicate, Constructions, and Unconditional Obstructions -/

section Existence

/-- `PaperLib.Matrix.ExistsHadamard N` asserts that there exists a real Hadamard matrix of order
`N`. -/
@[expose] def ExistsHadamard (N : ℕ) : Prop :=
  ∃ H : Matrix (Fin N) (Fin N) ℝ, H.IsHadamard

/-- Definitional equality for `PaperLib.Matrix.ExistsHadamard`. -/
lemma existsHadamard_def (N : ℕ) :
    ExistsHadamard N = (∃ H : Matrix (Fin N) (Fin N) ℝ, H.IsHadamard) :=
  rfl

/-- Unfolding characterization of `PaperLib.Matrix.ExistsHadamard`. -/
@[grind =]
theorem existsHadamard_iff (N : ℕ) :
    ExistsHadamard N ↔ ∃ H : Matrix (Fin N) (Fin N) ℝ, H.IsHadamard :=
  Iff.rfl

/-- A real Hadamard matrix of order `N` exists if and only if an integral Hadamard matrix of
order `N` exists. -/
theorem existsHadamard_iff_int (N : ℕ) :
    ExistsHadamard N ↔ ∃ H : Matrix (Fin N) (Fin N) ℤ, H.IsHadamard := by
  rw [existsHadamard_iff]
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨B, hB, _⟩ := IsHadamard.exists_int_of_real hH
    exact ⟨B, hB⟩
  · rintro ⟨B, hB⟩
    exact ⟨B.map (Int.cast : ℤ → ℝ), IsHadamard.intCast hB⟩

/-- Invariance of `PaperLib.Matrix.ExistsHadamard` across arbitrary finite index types of
cardinality `N`. -/
theorem existsHadamard_iff_fintype {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (hcard : Fintype.card n = N) :
    ExistsHadamard N ↔ ∃ H : Matrix n n ℝ, H.IsHadamard := by
  rw [existsHadamard_iff]
  let e : n ≃ Fin N := Fintype.equivFinOfCardEq hcard
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨Matrix.reindex e.symm e.symm H, hH.reindex e.symm e.symm⟩
  · rintro ⟨H, hH⟩
    exact ⟨Matrix.reindex e e H, hH.reindex e e⟩

/-- The empty `0 × 0` matrix is vacuously Hadamard, so `ExistsHadamard 0` holds. -/
theorem existsHadamard_zero : ExistsHadamard 0 := by
  rw [existsHadamard_iff]
  refine ⟨1, ⟨fun i _ ↦ i.elim0, ?_, ?_⟩⟩ <;> ext i _ <;> exact i.elim0

/-- Unconditional existence of real Hadamard matrices at every power of $2$, witnessed by
`Matrix.sylvesterMatrix`. -/
theorem existsHadamard_two_pow (j : ℕ) : ExistsHadamard (2 ^ j) :=
  (existsHadamard_iff (2 ^ j)).mpr ⟨sylvesterMatrix j, isHadamard_sylvesterMatrix j⟩

/-- Unconditional witness: a real Hadamard matrix of order $1$ exists. -/
theorem existsHadamard_one : ExistsHadamard 1 := by
  simpa using existsHadamard_two_pow 0

/-- Unconditional witness: a real Hadamard matrix of order $2$ exists. -/
theorem existsHadamard_two : ExistsHadamard 2 := by
  simpa using existsHadamard_two_pow 1

/-- Unconditional witness: a real Hadamard matrix of order $4$ exists. -/
theorem existsHadamard_four : ExistsHadamard 4 := by
  simpa using existsHadamard_two_pow 2

/-- Unconditional witness: a real Hadamard matrix of order $8$ exists. -/
theorem existsHadamard_eight : ExistsHadamard 8 := by
  simpa using existsHadamard_two_pow 3

/-- Unconditional witness: a real Hadamard matrix of order $16$ exists. -/
theorem existsHadamard_sixteen : ExistsHadamard 16 := by
  simpa using existsHadamard_two_pow 4

/-- Multiplicative closure of Hadamard orders via Kronecker products and `finProdFinEquiv`. -/
theorem existsHadamard_mul {M N : ℕ} (hM : ExistsHadamard M) (hN : ExistsHadamard N) :
    ExistsHadamard (M * N) := by
  rw [existsHadamard_iff] at hM hN ⊢
  obtain ⟨A, hA⟩ := hM
  obtain ⟨B, hB⟩ := hN
  exact ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B),
    (hA.kronecker hB).reindex finProdFinEquiv finProdFinEquiv⟩

/-- Every order $N > 2$ admitting a real Hadamard matrix is divisible by $4$. -/
theorem four_dvd_of_existsHadamard {N : ℕ} (hN : 2 < N) (h : ExistsHadamard N) : 4 ∣ N := by
  rw [existsHadamard_iff] at h
  obtain ⟨H, hH⟩ := h
  simpa only [Fintype.card_fin] using
    IsHadamard.four_dvd_card_of_real hH (by simpa only [Fintype.card_fin] using hN)

/-- No real Hadamard matrix exists at any order $N > 2$ not divisible by $4$. -/
theorem not_existsHadamard_of_gt_two_of_not_four_dvd {N : ℕ} (hN : 2 < N) (hdvd : ¬ 4 ∣ N) :
    ¬ ExistsHadamard N :=
  fun h ↦ hdvd (four_dvd_of_existsHadamard hN h)

/-- No real Hadamard matrix exists of order $N \ge 5$ with $N \equiv 1 \pmod 4$. -/
theorem not_existsHadamard_of_mod_four_eq_one {N : ℕ} (hmod : N % 4 = 1) (hge : 5 ≤ N) :
    ¬ ExistsHadamard N :=
  not_existsHadamard_of_gt_two_of_not_four_dvd (by omega) (by omega)

/-- No real Hadamard matrix exists of order $N \ge 6$ with $N \equiv 2 \pmod 4$. -/
theorem not_existsHadamard_of_mod_four_eq_two {N : ℕ} (hmod : N % 4 = 2) (hge : 6 ≤ N) :
    ¬ ExistsHadamard N :=
  not_existsHadamard_of_gt_two_of_not_four_dvd (by omega) (by omega)

/-- No real Hadamard matrix exists of order $N \equiv 3 \pmod 4$. -/
theorem not_existsHadamard_of_mod_four_eq_three {N : ℕ} (hmod : N % 4 = 3) :
    ¬ ExistsHadamard N :=
  not_existsHadamard_of_gt_two_of_not_four_dvd (by omega) (by omega)

/-- Unconditional negative witness: no real Hadamard matrix of order $3$ exists. -/
theorem not_existsHadamard_three : ¬ ExistsHadamard 3 :=
  not_existsHadamard_of_mod_four_eq_three rfl

/-- Unconditional negative witness: no real Hadamard matrix of order $5$ exists. -/
theorem not_existsHadamard_five : ¬ ExistsHadamard 5 :=
  not_existsHadamard_of_mod_four_eq_one rfl (by omega)

/-- Unconditional negative witness: no real Hadamard matrix of order $6$ exists. -/
theorem not_existsHadamard_six : ¬ ExistsHadamard 6 :=
  not_existsHadamard_of_mod_four_eq_two rfl (by omega)

/-- Unconditional negative witness: no real Hadamard matrix of order $7$ exists. -/
theorem not_existsHadamard_seven : ¬ ExistsHadamard 7 :=
  not_existsHadamard_of_mod_four_eq_three rfl

end Existence

/-! ### 3. The Hadamard Conjecture -/

section Conjecture

/-- **The Hadamard Conjecture** (open problem, 1893; formalized strictly as a `Prop` predicate,
never as a `megatheorem` or `axiom`): for every positive integer $k \ge 1$, there exists a real
Hadamard matrix of order $4k$.

References:
* J. Hadamard, *Résolution d'une question relative aux déterminants*, Bull. Sci. Math. **17**
  (1893), 240–246.
* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311–320.
* W. de Launey and D. L. Flannery, *Algebraic Design Theory*, Mathematical Surveys and Monographs
  **175**, American Mathematical Society, 2011. -/
@[expose] def HadamardConjecture : Prop :=
  ∀ k : ℕ, 0 < k → ExistsHadamard (4 * k)

/-- Definitional equality for `PaperLib.Matrix.HadamardConjecture`. -/
lemma hadamardConjecture_def :
    HadamardConjecture = (∀ k : ℕ, 0 < k → ExistsHadamard (4 * k)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Matrix.HadamardConjecture`. -/
@[grind =]
theorem hadamardConjecture_iff :
    HadamardConjecture ↔ ∀ k : ℕ, 0 < k → ExistsHadamard (4 * k) :=
  Iff.rfl

/-- Equivalence between `PaperLib.Matrix.HadamardConjecture` and existence of a real Hadamard matrix
for every natural number divisible by $4$ (including $0$). -/
theorem hadamardConjecture_iff_forall_four_dvd :
    HadamardConjecture ↔ ∀ N : ℕ, 4 ∣ N → ExistsHadamard N := by
  rw [hadamardConjecture_iff]
  constructor
  · intro h N hN
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exact existsHadamard_zero
    · obtain ⟨k, rfl⟩ := hN
      have hk : 0 < k := by omega
      exact h k hk
  · intro h k _
    exact h (4 * k) (dvd_mul_right 4 k)

/-- Equivalence between `PaperLib.Matrix.HadamardConjecture` and existence of a real Hadamard matrix
for every positive natural number divisible by $4$. -/
theorem hadamardConjecture_iff_forall_pos_four_dvd :
    HadamardConjecture ↔ ∀ N : ℕ, 0 < N → 4 ∣ N → ExistsHadamard N := by
  rw [hadamardConjecture_iff_forall_four_dvd]
  constructor
  · intro h N _ hN
    exact h N hN
  · intro h N hN
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exact existsHadamard_zero
    · exact h N hpos hN

/-- Conditional existence: under `PaperLib.Matrix.HadamardConjecture`, every multiple of $4$
admits a real Hadamard matrix. -/
theorem ExistsHadamard.of_hadamardConjecture (hHC : HadamardConjecture) {N : ℕ} (hN : 4 ∣ N) :
    ExistsHadamard N :=
  hadamardConjecture_iff_forall_four_dvd.mp hHC N hN

/-- Conditional classification of all positive Hadamard orders: under
`PaperLib.Matrix.HadamardConjecture`, a positive integer $N$ admits a real Hadamard matrix if and
only if $N = 1$, $N = 2$, or $4 \mid N$. -/
theorem existsHadamard_iff_of_hadamardConjecture (hHC : HadamardConjecture) {N : ℕ}
    (hN : 0 < N) :
    ExistsHadamard N ↔ N = 1 ∨ N = 2 ∨ 4 ∣ N := by
  constructor
  · intro h
    have hcases : N = 1 ∨ N = 2 ∨ 2 < N := by omega
    rcases hcases with rfl | rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (four_dvd_of_existsHadamard hgt h))
  · rintro (rfl | rfl | h4)
    · exact existsHadamard_one
    · exact existsHadamard_two
    · exact ExistsHadamard.of_hadamardConjecture hHC h4

/-- Conditional bounded-gap existence: under `PaperLib.Matrix.HadamardConjecture`, every natural
number `N` is followed within gap at most $3$ by a multiple `M` of $4$ admitting a real Hadamard
matrix. -/
theorem existsHadamard_next_multiple_four_of_hadamardConjecture (hHC : HadamardConjecture)
    (N : ℕ) :
    ∃ M : ℕ, N ≤ M ∧ M ≤ N + 3 ∧ 4 ∣ M ∧ ExistsHadamard M := by
  refine ⟨4 * ((N + 3) / 4), by omega, by omega, dvd_mul_right 4 _, ?_⟩
  exact ExistsHadamard.of_hadamardConjecture hHC (dvd_mul_right 4 _)

end Conjecture

end PaperLib.Matrix

end
