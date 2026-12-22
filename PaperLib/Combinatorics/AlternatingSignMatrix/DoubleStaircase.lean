module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Eisenstein Rings and Double-Staircase Schur Polynomials

This module develops the cyclotomic ring infrastructure and symmetric-function foundations for the
**double-staircase Young diagram** $\delta_n = (n-1, n-1, \dots, 1, 1, 0, 0)$ of order $n$
(`AlternatingSignMatrix.doubleStaircase`) and its evaluated $2n$-variable Schur polynomial
`AlternatingSignMatrix.doubleStaircaseEval`:

1. **Eisenstein integers $\mathbb{Z}[\omega]$ and Eisenstein rationals $\mathbb{Q}(\omega)$**:
   `AlternatingSignMatrix.EisensteinInt` (`QuadraticAlgebra ℤ (-1) (-1)`) with integral-domain
   structure and universal ring homomorphism `AlternatingSignMatrix.eisensteinLift` to any
   commutative ring containing a root of $X^2 + X + 1 = 0$, together with the field
   `AlternatingSignMatrix.EisensteinRat` (`QuadraticAlgebra ℚ (-1) (-1)`), primitive cube root
   `AlternatingSignMatrix.eisensteinOmega`, and cyclotomic/nonvanishing identities.
2. **Double-staircase Young diagram $\delta_n$**: `AlternatingSignMatrix.doubleStaircase`, row
   lengths, column-zero bound, cell count $n(n - 1)$, explicit parity formulas for its $2n$
   beta-numbers (`betaNumber_doubleStaircase_even`, `betaNumber_doubleStaircase_odd`), and inductive
   beta-number shift relations (`betaNumber_doubleStaircase_succ_lt`,
   `betaNumber_doubleStaircase_succ_add_two`).
3. **Evaluated double-staircase Schur polynomial**: `AlternatingSignMatrix.doubleStaircaseVars`,
   `AlternatingSignMatrix.doubleStaircaseEval`, bounded semistandard tableau expansion
   (`doubleStaircaseEval_eq_sum_boundedSSYT`), Vandermonde/bialternant determinant formulation
   (`vandermondeDet`, `eval_diagramSchurPoly_mul_vandermondeDet`,
   `doubleStaircaseEval_mul_vandermondeDet`), base cases $n = 0, 1$, functoriality
   (`map_doubleStaircaseEval`), separate permutation symmetry (`doubleStaircaseEval_perm`,
   `doubleStaircaseEval_perm_left`, `doubleStaircaseEval_perm_right`), and univariate polynomial
   degree bounds (`exists_poly_doubleStaircaseEval_succ`,
   `exists_poly_doubleStaircaseEval_update_right`).

## Main declarations

* `AlternatingSignMatrix.EisensteinInt`, `AlternatingSignMatrix.eisensteinOmegaInt`,
  `AlternatingSignMatrix.eisensteinOmegaInt_sq_add_add_one`, `AlternatingSignMatrix.eisensteinLift`,
  `AlternatingSignMatrix.EisensteinRat`, `AlternatingSignMatrix.eisensteinOmega`,
  `AlternatingSignMatrix.eisensteinOmega_sq_add_add_one`,
  `AlternatingSignMatrix.eisensteinOmega_cube`, `AlternatingSignMatrix.eisensteinOmega_ne_zero`,
  `AlternatingSignMatrix.eisensteinOmega_ne_one`,
  `AlternatingSignMatrix.eisensteinOmega_sub_sq_ne_zero`,
  `AlternatingSignMatrix.neg_eisensteinOmega_sq_ne_zero`,
  `AlternatingSignMatrix.eisensteinLift_eisensteinOmega_injective`.
* `AlternatingSignMatrix.doubleStaircase`, `AlternatingSignMatrix.doubleStaircase_def`,
  `AlternatingSignMatrix.doubleStaircase_zero`, `AlternatingSignMatrix.doubleStaircase_one`,
  `AlternatingSignMatrix.rowLen_doubleStaircase_lt`,
  `AlternatingSignMatrix.rowLen_doubleStaircase_ge`,
  `AlternatingSignMatrix.colLen_zero_doubleStaircase_le`,
  `AlternatingSignMatrix.card_doubleStaircase`,
  `AlternatingSignMatrix.betaNumber_doubleStaircase_even`,
  `AlternatingSignMatrix.betaNumber_doubleStaircase_odd`,
  `AlternatingSignMatrix.betaNumber_doubleStaircase_succ_lt`,
  `AlternatingSignMatrix.betaNumber_doubleStaircase_succ_add_two`.
* `AlternatingSignMatrix.doubleStaircaseVars`, `AlternatingSignMatrix.doubleStaircaseEval`,
  `AlternatingSignMatrix.doubleStaircaseEval_eq_sum_boundedSSYT`,
  `AlternatingSignMatrix.vandermondeDet`,
  `AlternatingSignMatrix.eval_diagramSchurPoly_mul_vandermondeDet`,
  `AlternatingSignMatrix.doubleStaircaseEval_mul_vandermondeDet`,
  `AlternatingSignMatrix.doubleStaircaseEval_zero`, `AlternatingSignMatrix.doubleStaircaseEval_one`,
  `AlternatingSignMatrix.map_doubleStaircaseEval`, `AlternatingSignMatrix.doubleStaircaseEval_perm`,
  `AlternatingSignMatrix.doubleStaircaseEval_perm_left`,
  `AlternatingSignMatrix.doubleStaircaseEval_perm_right`,
  `AlternatingSignMatrix.exists_poly_doubleStaircaseEval_succ`,
  `AlternatingSignMatrix.exists_poly_doubleStaircaseEval_update_right`.
-/

@[expose] public section

namespace AlternatingSignMatrix

/-! ### 1. Eisenstein Integers `ℤ[ω]` and Eisenstein Rationals `ℚ(ω)` -/

section Eisenstein

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega]$, modeled as
`QuadraticAlgebra ℤ (-1) (-1)` where $\omega^2 = -1 - \omega$. -/
abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) (-1)

/-- The canonical cube root of unity $\omega$ in `EisensteinInt`. -/
abbrev eisensteinOmegaInt : EisensteinInt := QuadraticAlgebra.omega

@[simp, grind =]
theorem re_eisensteinOmegaInt : eisensteinOmegaInt.re = 0 := rfl

@[simp, grind =]
theorem im_eisensteinOmegaInt : eisensteinOmegaInt.im = 1 := rfl

/-- Minimal polynomial relation `eisensteinOmegaInt ^ 2 + eisensteinOmegaInt + 1 = 0` in
`EisensteinInt`. -/
theorem eisensteinOmegaInt_sq_add_add_one :
    eisensteinOmegaInt ^ 2 + eisensteinOmegaInt + 1 = 0 := by
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- `EisensteinInt` has no zero divisors since the norm $a^2 - ab + b^2$ is positive definite. -/
instance instNoZeroDivisorsEisensteinInt : NoZeroDivisors EisensteinInt := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  have hnorm : a.norm * b.norm = 0 := by
    have hmul : a.norm * b.norm = (a * b).norm := by
      simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      ring
    rw [hmul, hab, QuadraticAlgebra.norm_zero]
  have h0 : ∀ z : EisensteinInt, z.norm = 0 → z = 0 := fun z hz ↦ by
    rw [QuadraticAlgebra.norm_def] at hz
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
    exact QuadraticAlgebra.ext hre him
  rcases mul_eq_zero.mp hnorm with ha | hb
  · exact Or.inl (h0 a ha)
  · exact Or.inr (h0 b hb)

/-- `EisensteinInt` is an integral domain. -/
instance instIsDomainEisensteinInt : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain _

/-- Universal ring homomorphism $\mathbb{Z}[\omega] \to R$ sending `eisensteinOmegaInt` to any root
`ω : R` of `ω ^ 2 + ω + 1 = 0`. -/
def eisensteinLift {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    EisensteinInt →+* R where
  toFun z := (z.re : R) + (z.im : R) * ω
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
    ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add,
      Int.cast_mul, Int.cast_neg, Int.cast_one]
    linear_combination -(z.im * w.im : R) * hω

theorem eisensteinLift_def {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0)
    (z : EisensteinInt) :
    eisensteinLift ω hω z = (z.re : R) + (z.im : R) * ω :=
  rfl

@[simp, grind =]
theorem eisensteinLift_apply {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0)
    (z : EisensteinInt) :
    eisensteinLift ω hω z = (z.re : R) + (z.im : R) * ω :=
  rfl

/-- Lifting `eisensteinOmegaInt` along `eisensteinLift ω hω` recovers `ω`. -/
@[grind =]
theorem eisensteinLift_eisensteinOmegaInt {R : Type*} [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    eisensteinLift ω hω eisensteinOmegaInt = ω := by
  simp

/-- The Eisenstein rationals $\mathbb{Q}(\omega)$, modeled as `QuadraticAlgebra ℚ (-1) (-1)`
where $\omega^2 = -1 - \omega$. -/
abbrev EisensteinRat : Type := QuadraticAlgebra ℚ (-1) (-1)

/-- The canonical primitive cube root of unity $\omega$ in `EisensteinRat`. -/
abbrev eisensteinOmega : EisensteinRat := QuadraticAlgebra.omega

/-- Irreducibility witness $r^2 \ne -1 - r$ over $\mathbb{Q}$, endowing `EisensteinRat` with its
canonical `Field` structure. -/
instance instFactIrreducibleEisensteinRat :
    Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (-1 : ℚ) * r) :=
  ⟨fun r hr ↦ by nlinarith [sq_nonneg (2 * r + 1)]⟩

/-- `EisensteinRat` is infinite via the injective natural-number cast $\mathbb{N} \hookrightarrow
\mathbb{Q}(\omega)$. -/
instance instInfiniteEisensteinRat : Infinite EisensteinRat :=
  Infinite.of_injective (fun k : ℕ ↦ (k : EisensteinRat)) Nat.cast_injective

@[simp, grind =]
theorem re_eisensteinOmega : eisensteinOmega.re = 0 := rfl

@[simp, grind =]
theorem im_eisensteinOmega : eisensteinOmega.im = 1 := rfl

/-- Minimal polynomial relation `eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0`. -/
theorem eisensteinOmega_sq_add_add_one : eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := by
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Cube relation `eisensteinOmega ^ 3 = 1`. -/
@[simp]
theorem eisensteinOmega_cube : eisensteinOmega ^ 3 = 1 := by
  linear_combination (eisensteinOmega - 1) * eisensteinOmega_sq_add_add_one

/-- `eisensteinOmega` is nonzero. -/
theorem eisensteinOmega_ne_zero : eisensteinOmega ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp at him

/-- `eisensteinOmega` is not equal to `1`. -/
theorem eisensteinOmega_ne_one : eisensteinOmega ≠ 1 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp [QuadraticAlgebra.im_one] at him

/-- The difference `eisensteinOmega - eisensteinOmega ^ 2` is nonzero. -/
theorem eisensteinOmega_sub_sq_ne_zero : eisensteinOmega - eisensteinOmega ^ 2 ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp [sq] at him

/-- `-eisensteinOmega ^ 2` is nonzero. -/
theorem neg_eisensteinOmega_sq_ne_zero : -eisensteinOmega ^ 2 ≠ 0 :=
  neg_ne_zero.mpr (pow_ne_zero 2 eisensteinOmega_ne_zero)

/-- The canonical embedding $\mathbb{Z}[\omega] \to \mathbb{Q}(\omega)$ is injective. -/
theorem eisensteinLift_eisensteinOmega_injective :
    Function.Injective (eisensteinLift eisensteinOmega eisensteinOmega_sq_add_add_one) := by
  intro z w hzw
  have hre : (z.re : ℚ) = (w.re : ℚ) := by
    simpa [eisensteinLift_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul] using
      congrArg QuadraticAlgebra.re hzw
  have him : (z.im : ℚ) = (w.im : ℚ) := by
    simpa [eisensteinLift_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul] using
      congrArg QuadraticAlgebra.im hzw
  exact QuadraticAlgebra.ext (Int.cast_injective hre) (Int.cast_injective him)

end Eisenstein

/-! ### 2. Double-Staircase Young Diagram `δ_n` -/

section DoubleStaircaseDiagram

/-- Weakly decreasing property of the row lengths of `doubleStaircase n`. -/
theorem doubleStaircase_antitone (n : ℕ) :
    Antitone (fun i : Fin (2 * n) ↦ n - 1 - (i : ℕ) / 2) := by
  intro i j hij
  dsimp only
  have hle : (i : ℕ) / 2 ≤ (j : ℕ) / 2 := Nat.div_le_div_right (Fin.le_def.mp hij)
  omega

/-- The double-staircase Young diagram $\delta_n = (n-1, n-1, \dots, 1, 1, 0, 0)$ with `2 * n`
prescribed rows where row `i` has length `n - 1 - i / 2`. -/
def doubleStaircase (n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (2 * n) ↦ n - 1 - (i : ℕ) / 2)
    (doubleStaircase_antitone n)

theorem doubleStaircase_def (n : ℕ) :
    doubleStaircase n =
      YoungDiagram.ofRowLensFin (fun i : Fin (2 * n) ↦ n - 1 - (i : ℕ) / 2)
        (doubleStaircase_antitone n) :=
  rfl

/-- Row `i < 2 * n` of `doubleStaircase n` has length `n - 1 - i / 2`. -/
@[simp, grind =]
theorem rowLen_doubleStaircase_lt {n i : ℕ} (hi : i < 2 * n) :
    (doubleStaircase n).rowLen i = n - 1 - i / 2 := by
  simpa [doubleStaircase_def] using
    YoungDiagram.rowLen_ofRowLensFin (fun j : Fin (2 * n) ↦ n - 1 - (j : ℕ) / 2)
      (doubleStaircase_antitone n) ⟨i, hi⟩

/-- Rows `i ≥ 2 * n` of `doubleStaircase n` are empty. -/
@[simp, grind =]
theorem rowLen_doubleStaircase_ge {n i : ℕ} (hi : 2 * n ≤ i) :
    (doubleStaircase n).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (doubleStaircase_antitone n) hi

/-- `doubleStaircase n` has at most `2 * n` rows. -/
theorem colLen_zero_doubleStaircase_le (n : ℕ) : (doubleStaircase n).colLen 0 ≤ 2 * n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ (doubleStaircase_antitone n)

/-- `doubleStaircase n` has `n * (n - 1)` cells. -/
@[simp]
theorem card_doubleStaircase (n : ℕ) : (doubleStaircase n).card = n * (n - 1) := by
  rw [doubleStaircase_def, YoungDiagram.card_ofRowLensFin,
    Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i / 2) (2 * n)]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ']
    simp only [Nat.zero_div, Nat.sub_zero, Nat.add_sub_cancel]
    have hsum1 : ∑ i ∈ Finset.range (2 * m + 1), (m - (i + 1) / 2) =
        ∑ i ∈ Finset.range (2 * m), (m - (i + 2) / 2) + (m - 1 / 2) :=
      Finset.sum_range_succ' _ _
    have hdiv1 : 1 / 2 = 0 := by decide
    have hshift : ∑ i ∈ Finset.range (2 * m), (m - (i + 2) / 2) =
        ∑ i ∈ Finset.range (2 * m), (m - 1 - i / 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
      omega
    rw [hsum1, hdiv1, Nat.sub_zero, hshift, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- At `n = 0`, `doubleStaircase 0` is the empty diagram `⊥`. -/
@[simp]
theorem doubleStaircase_zero : doubleStaircase 0 = ⊥ :=
  YoungDiagram.ext ((Finset.card_eq_zero.mp (card_doubleStaircase 0)).trans
    YoungDiagram.cells_bot.symm)

/-- At `n = 1`, `doubleStaircase 1` is the empty diagram `⊥` (two rows of length `0`). -/
@[simp]
theorem doubleStaircase_one : doubleStaircase 1 = ⊥ :=
  YoungDiagram.ext ((Finset.card_eq_zero.mp (card_doubleStaircase 1)).trans
    YoungDiagram.cells_bot.symm)

/-- Even-index beta-numbers of `doubleStaircase n` relative to `2 * n`. -/
theorem betaNumber_doubleStaircase_even {n k : ℕ} (hk : k < n) :
    (doubleStaircase n).betaNumber (2 * n) (2 * k) = 3 * (n - 1 - k) + 1 := by
  rw [YoungDiagram.betaNumber_def, rowLen_doubleStaircase_lt (by omega)]
  have hdiv : (2 * k) / 2 = k := by omega
  omega

/-- Odd-index beta-numbers of `doubleStaircase n` relative to `2 * n`. -/
theorem betaNumber_doubleStaircase_odd {n k : ℕ} (hk : k < n) :
    (doubleStaircase n).betaNumber (2 * n) (2 * k + 1) = 3 * (n - 1 - k) := by
  rw [YoungDiagram.betaNumber_def, rowLen_doubleStaircase_lt (by omega)]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  omega

/-- On the first `2 * n` indices, passing from `n` to `n + 1` adds `3` to each beta-number. -/
theorem betaNumber_doubleStaircase_succ_lt {n c : ℕ} (hc : c < 2 * n) :
    (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) c =
      (doubleStaircase n).betaNumber (2 * n) c + 3 := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def,
    rowLen_doubleStaircase_lt (by omega), rowLen_doubleStaircase_lt hc]
  have hcdiv : c / 2 < n := by omega
  omega

/-- Shifting the row index by `2` in `doubleStaircase (n + 1)` recovers the beta-numbers of
`doubleStaircase n`. -/
theorem betaNumber_doubleStaircase_succ_add_two {n c : ℕ} (hc : c < 2 * n) :
    (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) (c + 2) =
      (doubleStaircase n).betaNumber (2 * n) c := by
  rw [YoungDiagram.betaNumber_def, YoungDiagram.betaNumber_def,
    rowLen_doubleStaircase_lt (by omega), rowLen_doubleStaircase_lt hc]
  have hdiv : (c + 2) / 2 = c / 2 + 1 := by omega
  have hcdiv : c / 2 < n := by omega
  omega

@[simp]
theorem betaNumber_doubleStaircase_two_mul (n : ℕ) :
    (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) (2 * n) = 1 := by
  simpa using betaNumber_doubleStaircase_even (n := n + 1) (k := n) (Nat.lt_succ_self n)

@[simp]
theorem betaNumber_doubleStaircase_two_mul_add_one (n : ℕ) :
    (doubleStaircase (n + 1)).betaNumber (2 * (n + 1)) (2 * n + 1) = 0 := by
  simpa using betaNumber_doubleStaircase_odd (n := n + 1) (k := n) (Nat.lt_succ_self n)

end DoubleStaircaseDiagram

/-! ### 3. Evaluated Double-Staircase Schur Polynomial, Determinants, Symmetry, and Degree Bounds -/

section DoubleStaircaseEval

/-- Concatenation of two `n`-tuples `u, v : Fin n → R` into a `2 * n`-tuple. -/
def doubleStaircaseVars {R : Type*} {n : ℕ} (u v : Fin n → R) : Fin (2 * n) → R :=
  fun i : Fin (2 * n) ↦ if h : (i : ℕ) < n then u ⟨i, h⟩ else v ⟨(i : ℕ) - n, by omega⟩

theorem doubleStaircaseVars_def {R : Type*} {n : ℕ} (u v : Fin n → R) :
    doubleStaircaseVars u v =
      fun i : Fin (2 * n) ↦ if h : (i : ℕ) < n then u ⟨i, h⟩ else v ⟨(i : ℕ) - n, by omega⟩ :=
  rfl

@[simp, grind =]
theorem doubleStaircaseVars_lt {R : Type*} {n : ℕ} (u v : Fin n → R) {i : Fin (2 * n)}
    (hi : (i : ℕ) < n) : doubleStaircaseVars u v i = u ⟨i, hi⟩ := by
  rw [doubleStaircaseVars_def]
  exact dite_eq_left_of_eq_true (eq_true hi)

@[simp, grind =]
theorem doubleStaircaseVars_ge {R : Type*} {n : ℕ} (u v : Fin n → R) {i : Fin (2 * n)}
    (hi : n ≤ (i : ℕ)) : doubleStaircaseVars u v i = v ⟨(i : ℕ) - n, by omega⟩ := by
  rw [doubleStaircaseVars_def]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr hi))

/-- Mapping a function across `doubleStaircaseVars u v`. -/
theorem comp_doubleStaircaseVars {R S : Type*} (f : R → S) {n : ℕ} (u v : Fin n → R) :
    f ∘ doubleStaircaseVars u v = doubleStaircaseVars (f ∘ u) (f ∘ v) := by
  funext i
  by_cases hi : (i : ℕ) < n
  · simp [hi]
  · simp [not_lt.mp hi]

/-- The double-staircase Schur polynomial $s_{\delta_n}(u_0, \dots, u_{n-1}, v_0, \dots, v_{n-1})$
evaluated at `u, v : Fin n → R`. -/
noncomputable def doubleStaircaseEval {R : Type*} [CommSemiring R] (n : ℕ)
    (u v : Fin n → R) : R :=
  MvPolynomial.eval (doubleStaircaseVars u v)
    (TauCeti.diagramSchurPoly (2 * n) R (doubleStaircase n))

theorem doubleStaircaseEval_def {R : Type*} [CommSemiring R] (n : ℕ) (u v : Fin n → R) :
    doubleStaircaseEval n u v =
      MvPolynomial.eval (doubleStaircaseVars u v)
        (TauCeti.diagramSchurPoly (2 * n) R (doubleStaircase n)) :=
  rfl

/-- Explicit combinatorial expansion of `doubleStaircaseEval n u v` over bounded semistandard Young
tableaux of shape `doubleStaircase n` with entries in `Fin (2 * n)`. -/
theorem doubleStaircaseEval_eq_sum_boundedSSYT {R : Type*} [CommSemiring R] (n : ℕ)
    (u v : Fin n → R) :
    doubleStaircaseEval n u v =
      ∑ T : TauCeti.BoundedSSYT (2 * n) (doubleStaircase n),
        (∏ i : Fin n, u i ^ TauCeti.BoundedSSYT.weight T ⟨i, by omega⟩) *
          ∏ j : Fin n, v j ^ TauCeti.BoundedSSYT.weight T ⟨n + j, by omega⟩ := by
  rw [doubleStaircaseEval_def, TauCeti.eval_diagramSchurPoly]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by ring))
  rw [← e.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hval : ((e (Sum.inl i) : Fin (2 * n)) : ℕ) = i := by
      dsimp only [e]
      rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd]
    have hlt : ((e (Sum.inl i) : Fin (2 * n)) : ℕ) < n := by rw [hval]; exact i.isLt
    have hi_eq : (⟨((e (Sum.inl i) : Fin (2 * n)) : ℕ), hlt⟩ : Fin n) = i := Fin.ext hval
    have he_eq : e (Sum.inl i) = ⟨i, by omega⟩ := Fin.ext hval
    rw [doubleStaircaseVars_lt _ _ hlt, hi_eq, he_eq]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hval : ((e (Sum.inr j) : Fin (2 * n)) : ℕ) = n + j := by
      dsimp only [e]
      rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
        Fin.val_natAdd]
    have hge : n ≤ ((e (Sum.inr j) : Fin (2 * n)) : ℕ) := by rw [hval]; omega
    have hj_eq : (⟨((e (Sum.inr j) : Fin (2 * n)) : ℕ) - n, by omega⟩ : Fin n) = j :=
      Fin.ext (by simp [hval])
    have he_eq : e (Sum.inr j) = ⟨n + j, by omega⟩ := Fin.ext hval
    rw [doubleStaircaseVars_ge _ _ hge, hj_eq, he_eq]

/-- At `n = 0`, `doubleStaircaseEval 0 u v = 1`. -/
@[simp]
theorem doubleStaircaseEval_zero {R : Type*} [CommSemiring R] (u v : Fin 0 → R) :
    doubleStaircaseEval 0 u v = 1 := by
  rw [doubleStaircaseEval_def, doubleStaircase_zero, TauCeti.diagramSchurPoly_bot, map_one]

/-- At `n = 1`, `doubleStaircaseEval 1 u v = 1` because $\delta_1 = (0, 0)$ is empty. -/
@[simp]
theorem doubleStaircaseEval_one {R : Type*} [CommSemiring R] (u v : Fin 1 → R) :
    doubleStaircaseEval 1 u v = 1 := by
  rw [doubleStaircaseEval_def, doubleStaircase_one, TauCeti.diagramSchurPoly_bot, map_one]

/-- Ring homomorphisms commute with `doubleStaircaseEval`. -/
theorem map_doubleStaircaseEval {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (n : ℕ) (u v : Fin n → R) :
    f (doubleStaircaseEval n u v) = doubleStaircaseEval n (f ∘ u) (f ∘ v) := by
  rw [doubleStaircaseEval_def, doubleStaircaseEval_def, TauCeti.eval_diagramSchurPoly,
    TauCeti.eval_diagramSchurPoly, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, ← Function.comp_apply (f := f) (g := doubleStaircaseVars u v),
    comp_doubleStaircaseVars]

/-- Descending-exponent Vandermonde alternant determinant $\det(w_i^{N - 1 - j})_{0 \le i, j < N}$.
-/
noncomputable def vandermondeDet {S : Type*} [CommRing S] (N : ℕ) (w : Fin N → S) : S :=
  (Matrix.of fun i j : Fin N ↦ w i ^ (N - 1 - (j : ℕ))).det

theorem vandermondeDet_def {S : Type*} [CommRing S] (N : ℕ) (w : Fin N → S) :
    vandermondeDet N w = (Matrix.of fun i j : Fin N ↦ w i ^ (N - 1 - (j : ℕ))).det :=
  rfl

@[simp]
theorem vandermondeDet_zero {S : Type*} [CommRing S] (w : Fin 0 → S) :
    vandermondeDet 0 w = 1 := by
  simp [vandermondeDet_def]

/-- Appending `y` at the end of `w : Fin N → S` multiplies `vandermondeDet` by
`∏ i, (w i - y)`. -/
theorem vandermondeDet_snoc {S : Type*} [CommRing S] (N : ℕ) (w : Fin N → S) (y : S) :
    vandermondeDet (N + 1) (Fin.snoc (α := fun _ ↦ S) w y) =
      (∏ i : Fin N, (w i - y)) * vandermondeDet N w := by
  let w' : Fin (N + 1) → S := Fin.snoc (α := fun _ ↦ S) w y
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
    Matrix.of fun i j ↦ w' i ^ (N - (j : ℕ))
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
    Matrix.of fun k j ↦ (if k = j then 1 else 0) - if (k : ℕ) = (j : ℕ) + 1 then y else 0
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun k j hkj ↦ ?_]
    · simp [U]
    · have hkj' : k < j := OrderDual.toDual_lt_toDual.mp hkj
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [U, hkj'.ne, hne]
  have hAU_last : ∀ i, (A * U) i (Fin.last N) = 1 := fun i ↦ by
    rw [Matrix.mul_apply]
    simp only [U, A, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by simp only [Fin.val_last]; omega)]
    simp
  have hAU_cs : ∀ i (j : Fin N), (A * U) i j.castSucc =
      (w' i - y) * w' i ^ (N - 1 - (j : ℕ)) := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [U, A, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single j.succ (fun k _ hk ↦ ite_eq_right fun h ↦ hk (Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega)))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceIte]
    have hexp : N - (j : ℕ) = (N - 1 - (j : ℕ)) + 1 := by omega
    have hexp' : N - ((j : ℕ) + 1) = N - 1 - (j : ℕ) := by omega
    rw [hexp, hexp', pow_succ]
    ring
  have hrow : ∀ j : Fin N, (A * U) (Fin.last N) j.castSucc = 0 := fun j ↦ by
    rw [hAU_cs]
    have hwlast : w' (Fin.last N) = y := Fin.snoc_last (α := fun _ ↦ S) y w
    rw [hwlast, sub_self, zero_mul]
  have hV : vandermondeDet (N + 1) w' = (A * U).det := by
    rw [Matrix.det_mul, hdetU, mul_one]
    rfl
  rw [show vandermondeDet (N + 1) (Fin.snoc (α := fun _ ↦ S) w y) = vandermondeDet (N + 1) w'
    from rfl, hV, Matrix.det_succ_row _ (Fin.last N), Fin.sum_univ_castSucc]
  simp only [hrow, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last,
    hAU_last, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_one]
  have hsub : (A * U).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j : Fin N ↦
        (w i - y) * (Matrix.of fun r c : Fin N ↦ w r ^ (N - 1 - (c : ℕ))) i j := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.submatrix_apply, hAU_cs]
    simp only [Matrix.of_apply]
    have hw : w' i.castSucc = w i := Fin.snoc_castSucc (α := fun _ ↦ S) y w i
    rw [hw]
  rw [hsub, Matrix.det_mul_column, vandermondeDet_def]

/-- Over an integral domain, `vandermondeDet N w` is nonzero whenever `w` is injective. -/
theorem vandermondeDet_ne_zero_of_injective {S : Type*} [CommRing S] [IsDomain S] {N : ℕ}
    {w : Fin N → S} (hw : Function.Injective w) : vandermondeDet N w ≠ 0 := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsnoc : w = Fin.snoc (α := fun _ ↦ S) (Fin.init w) (w (Fin.last m)) :=
      (Fin.snoc_init_self w).symm
    rw [hsnoc, vandermondeDet_snoc]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) (ih ?_)
    · exact sub_ne_zero.mpr fun h ↦ Fin.castSucc_lt_last i |>.ne (hw h)
    · intro i j hij
      exact Fin.castSucc_injective m (hw hij)

/-- Evaluated Jacobi bialternant identity for `doubleStaircase n` at any `2 * n`-tuple `w`. -/
theorem eval_diagramSchurPoly_mul_vandermondeDet {R : Type*} [CommRing R] (n : ℕ)
    (w : Fin (2 * n) → R) :
    MvPolynomial.eval w (TauCeti.diagramSchurPoly (2 * n) R (doubleStaircase n)) *
        vandermondeDet (2 * n) w =
      (Matrix.of fun i j : Fin (2 * n) ↦
        w i ^ (doubleStaircase n).betaNumber (2 * n) j).det := by
  have hb := congrArg (MvPolynomial.eval w)
    (TauCeti.diagramSchurPoly_mul_alternant (R := R) (2 * n) (doubleStaircase n)
      (colLen_zero_doubleStaircase_le n))
  rw [map_mul, TauCeti.alternant_def, TauCeti.alternant_def, RingHom.map_det, RingHom.map_det] at hb
  refine (Eq.trans ?_ hb).trans ?_
  · congr 1
    rw [vandermondeDet_def]
    congr 1
    ext i j
    simp
  · congr 1
    ext i j
    simp

/-- Evaluated Jacobi bialternant identity for `doubleStaircaseEval n u v`. -/
theorem doubleStaircaseEval_mul_vandermondeDet {R : Type*} [CommRing R] (n : ℕ)
    (u v : Fin n → R) :
    doubleStaircaseEval n u v * vandermondeDet (2 * n) (doubleStaircaseVars u v) =
      (Matrix.of fun i j : Fin (2 * n) ↦
        doubleStaircaseVars u v i ^ (doubleStaircase n).betaNumber (2 * n) j).det := by
  rw [doubleStaircaseEval_def]
  exact eval_diagramSchurPoly_mul_vandermondeDet n (doubleStaircaseVars u v)

private theorem eval_diagramSchurPoly_comp_perm {R : Type*} [CommSemiring R] {N : ℕ}
    (μ : YoungDiagram) (y : Fin N → R) (e : Equiv.Perm (Fin N)) :
    MvPolynomial.eval (y ∘ e) (TauCeti.diagramSchurPoly N R μ) =
      MvPolynomial.eval y (TauCeti.diagramSchurPoly N R μ) := by
  rw [← MvPolynomial.eval_rename, TauCeti.isSymmetric_diagramSchurPoly N R μ e]

private def blockPerm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun i :=
    if hi : (i : ℕ) < n then ⟨(σ ⟨i, hi⟩ : ℕ), by omega⟩
    else ⟨n + (τ ⟨(i : ℕ) - n, by omega⟩ : ℕ), by omega⟩
  invFun j :=
    if hj : (j : ℕ) < n then ⟨(σ.symm ⟨j, hj⟩ : ℕ), by omega⟩
    else ⟨n + (τ.symm ⟨(j : ℕ) - n, by omega⟩ : ℕ), by omega⟩
  left_inv i := by
    by_cases hi : (i : ℕ) < n
    · have hlt : (σ ⟨i, hi⟩ : ℕ) < n := (σ ⟨i, hi⟩).isLt
      simp [hi, hlt]
    · have hge : ¬ n + (τ ⟨(i : ℕ) - n, by omega⟩ : ℕ) < n := by omega
      simp only [hi, ↓reduceDIte, hge, add_tsub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      ext
      dsimp only
      omega
  right_inv j := by
    by_cases hj : (j : ℕ) < n
    · have hlt : (σ.symm ⟨j, hj⟩ : ℕ) < n := (σ.symm ⟨j, hj⟩).isLt
      simp [hj, hlt]
    · have hge : ¬ n + (τ.symm ⟨(j : ℕ) - n, by omega⟩ : ℕ) < n := by omega
      simp only [hj, ↓reduceDIte, hge, add_tsub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      ext
      dsimp only
      omega

/-- `doubleStaircaseEval` is symmetric separately in `u` and `v`. -/
theorem doubleStaircaseEval_perm {R : Type*} [CommSemiring R] (n : ℕ) (u v : Fin n → R)
    (σ τ : Equiv.Perm (Fin n)) :
    doubleStaircaseEval n (u ∘ σ) (v ∘ τ) = doubleStaircaseEval n u v := by
  have hvars : doubleStaircaseVars (u ∘ σ) (v ∘ τ) =
      doubleStaircaseVars u v ∘ blockPerm σ τ := by
    funext i
    by_cases hi : (i : ℕ) < n
    · have hlt : ((blockPerm σ τ i : Fin (2 * n)) : ℕ) < n := by
        simp [blockPerm, hi]
      simp [hi, blockPerm]
    · have hge : n ≤ ((blockPerm σ τ i : Fin (2 * n)) : ℕ) := by
        simp [blockPerm, hi]
      simp only [not_lt.mp hi, doubleStaircaseVars_ge, Function.comp_apply, hge]
      congr 1
      ext
      simp [blockPerm, hi]
  rw [doubleStaircaseEval_def, hvars, eval_diagramSchurPoly_comp_perm, doubleStaircaseEval_def]

/-- `doubleStaircaseEval` is symmetric in its first $n$-tuple `u`. -/
theorem doubleStaircaseEval_perm_left {R : Type*} [CommSemiring R] (n : ℕ) (u v : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    doubleStaircaseEval n (u ∘ σ) v = doubleStaircaseEval n u v :=
  doubleStaircaseEval_perm n u v σ 1

/-- `doubleStaircaseEval` is symmetric in its second $n$-tuple `v`. -/
theorem doubleStaircaseEval_perm_right {R : Type*} [CommSemiring R] (n : ℕ) (u v : Fin n → R)
    (τ : Equiv.Perm (Fin n)) :
    doubleStaircaseEval n u (v ∘ τ) = doubleStaircaseEval n u v :=
  doubleStaircaseEval_perm n u v 1 τ

private theorem weight_zero_le_rowLen_zero {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT (2 * (n + 1)) μ) :
    TauCeti.BoundedSSYT.weight T 0 ≤ μ.rowLen 0 := by
  rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  have hsub : μ.cells.filter (fun c ↦ T.val c.1 c.2 = 0) ⊆
      (Finset.range (μ.rowLen 0)).image (fun j ↦ (0, j)) := by
    intro c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    have hc1 : c.1 = 0 := Nat.le_zero.mp <| hc.2 ▸ SemistandardYoungTableau.le_entry T.val hc.1
    have hc0 : (0, c.2) ∈ μ := by
      rw [← hc1]
      exact hc.1
    have hc2 : c.2 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hc0
    exact Finset.mem_image.mpr ⟨c.2, Finset.mem_range.mpr hc2, Prod.ext hc1.symm rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

private theorem exists_poly_eval_diagramSchurPoly_update {R : Type*} [CommSemiring R]
    (n : ℕ) (k : Fin (2 * (n + 1))) (y : Fin (2 * (n + 1)) → R) :
    ∃ P : Polynomial R, P.natDegree ≤ n ∧
      ∀ x : R, P.eval x = MvPolynomial.eval (Function.update y k x)
        (TauCeti.diagramSchurPoly (2 * (n + 1)) R (doubleStaircase (n + 1))) := by
  let y' : Fin (2 * (n + 1)) → R := y ∘ Equiv.swap 0 k
  refine ⟨∑ T : TauCeti.BoundedSSYT (2 * (n + 1)) (doubleStaircase (n + 1)),
      Polynomial.C (∏ i ∈ Finset.univ.erase 0, y' i ^ TauCeti.BoundedSSYT.weight T i) *
        Polynomial.X ^ TauCeti.BoundedSSYT.weight T 0, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T _ ↦ ?_
    have hw : TauCeti.BoundedSSYT.weight T 0 ≤ n := by
      have h0 := weight_zero_le_rowLen_zero T
      rwa [rowLen_doubleStaircase_lt (by omega), Nat.add_sub_cancel, Nat.zero_div,
        Nat.sub_zero] at h0
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hw
  · intro x
    have hupd : Function.update y k x ∘ Equiv.swap 0 k = Function.update y' 0 x := by
      funext i
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · have hik : Equiv.swap 0 k i ≠ k :=
          fun h ↦ hi0 ((Equiv.swap 0 k).injective (h.trans (Equiv.swap_apply_left 0 k).symm))
        rw [Function.comp_apply, Function.update_of_ne hik, Function.update_of_ne hi0]
        rfl
    rw [← eval_diagramSchurPoly_comp_perm (doubleStaircase (n + 1)) (Function.update y k x)
      (Equiv.swap 0 k), hupd, TauCeti.eval_diagramSchurPoly, ← Polynomial.coe_evalRingHom,
      map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Function.update y' 0 x i ^ TauCeti.BoundedSSYT.weight T i) (Finset.mem_univ 0),
      Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Viewing `doubleStaircaseEval (n + 1) (Fin.cons x u_tail) v` as a polynomial in `x` of
degree at most `n`. -/
theorem exists_poly_doubleStaircaseEval_succ {R : Type*} [CommSemiring R] (n : ℕ)
    (u_tail : Fin n → R) (v : Fin (n + 1) → R) :
    ∃ P : Polynomial R, P.natDegree ≤ n ∧
      ∀ x : R, P.eval x = doubleStaircaseEval (n + 1) (Fin.cons x u_tail) v := by
  let y₀ := doubleStaircaseVars (Fin.cons (0 : R) u_tail) v
  obtain ⟨P, hdeg, heval⟩ := exists_poly_eval_diagramSchurPoly_update n 0 y₀
  refine ⟨P, hdeg, fun x ↦ ?_⟩
  rw [heval x, doubleStaircaseEval_def]
  refine congrArg (fun w ↦ MvPolynomial.eval w _) (funext fun i ↦ ?_)
  by_cases hi0 : i = 0
  · subst hi0
    rw [Function.update_self, doubleStaircaseVars_lt _ _ (Nat.succ_pos n)]
    rfl
  · have hiv : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    by_cases hin : (i : ℕ) < n + 1
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hiv
      simp only [Function.update_of_ne hi0, y₀, doubleStaircaseVars_lt _ _ hin]
      have hj' : (⟨(i : ℕ), hin⟩ : Fin (n + 1)) = Fin.succ ⟨j, by omega⟩ := Fin.ext hj
      rw [hj', Fin.cons_succ, Fin.cons_succ]
    · simp [y₀, hi0, not_lt.mp hin]

/-- Viewing `doubleStaircaseEval (n + 1) u (Function.update v j x)` as a polynomial in `x` of
degree at most `n`. -/
theorem exists_poly_doubleStaircaseEval_update_right {R : Type*} [CommSemiring R] (n : ℕ)
    (u v : Fin (n + 1) → R) (j : Fin (n + 1)) :
    ∃ P : Polynomial R, P.natDegree ≤ n ∧
      ∀ x : R, P.eval x = doubleStaircaseEval (n + 1) u (Function.update v j x) := by
  let k : Fin (2 * (n + 1)) := ⟨n + 1 + (j : ℕ), by omega⟩
  obtain ⟨P, hdeg, heval⟩ :=
    exists_poly_eval_diagramSchurPoly_update n k (doubleStaircaseVars u v)
  refine ⟨P, hdeg, fun x ↦ ?_⟩
  rw [heval x, doubleStaircaseEval_def]
  refine congrArg (fun w ↦ MvPolynomial.eval w _) (funext fun i ↦ ?_)
  by_cases hi : (i : ℕ) < n + 1
  · have hik : i ≠ k := fun h ↦ by
      have := congrArg Fin.val h
      simp only [k] at this
      omega
    simp [hi, hik]
  · rcases eq_or_ne i k with rfl | hik
    · have hkge : n + 1 ≤ (k : ℕ) := by simp [k]
      rw [Function.update_self, doubleStaircaseVars_ge _ _ hkge]
      have hidx : (⟨(k : ℕ) - (n + 1), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp [k])
      rw [hidx, Function.update_self]
    · have hge : n + 1 ≤ (i : ℕ) := not_lt.mp hi
      have hval : (i : ℕ) ≠ n + 1 + (j : ℕ) := fun h ↦ hik (Fin.ext h)
      rw [Function.update_of_ne hik, doubleStaircaseVars_ge _ _ hge, doubleStaircaseVars_ge _ _ hge]
      have hne : (⟨(i : ℕ) - (n + 1), by omega⟩ : Fin (n + 1)) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      rw [Function.update_of_ne hne]

end DoubleStaircaseEval

end AlternatingSignMatrix
