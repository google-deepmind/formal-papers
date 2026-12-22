module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.NumberTheory.QSeries.BorweinPoly

/-!
# Borwein Sign-Pattern Conjectures and Threshold Predicates

This module formalizes single sign-change threshold predicates
`PaperLib.QSeries.HasSingleNonnegNonposThreshold` with reciprocal duality, unified Borwein
signed-multisection and `0 mod k`-multisection positivity predicates
(`PaperLib.QSeries.BorweinSignedMultisectPositivity` and
`PaperLib.QSeries.BorweinZeroMultisectPositivity`), the canonical open Borwein conjectures
(`PaperLib.QSeries.SecondBorweinConjecture`, `PaperLib.QSeries.ThirdBorweinConjecture`,
`PaperLib.QSeries.CubicBorweinConjecture`, `PaperLib.QSeries.ModSevenSignPatternAt`,
`PaperLib.QSeries.ModSevenBorweinConjecture`, and the refuted unrestricted form
`PaperLib.QSeries.ModSevenBorweinConjectureUnrestricted`), unconditional small-`n` proofs under
standard Lean axioms, and the explicit polynomial-coefficient refutation of the unrestricted
modulo-`7` conjecture at `n = 2`.

## Main declarations

* `PaperLib.QSeries.HasSingleNonnegNonposThreshold`: single sign-change threshold predicate for
  sequences `ℕ → ℤ` over a real threshold, with `hasSingleNonnegNonposThreshold_iff`,
  `HasSingleNonnegNonposThreshold.nonneg_of_le`, `HasSingleNonnegNonposThreshold.nonpos_of_gt`,
  and `HasSingleNonnegNonposThreshold.dual_reversed`.
* `PaperLib.QSeries.BorweinSignedMultisectPositivity`,
  `PaperLib.QSeries.BorweinZeroMultisectPositivity`: unified `(k δ : ℕ)` positivity predicates
  for the signed `k`-multisections and `0`-th `k`-multisection of `(borweinPoly ℤ n k) ^ δ`,
  with `borweinSignedMultisectPositivity_iff`, `borweinZeroMultisectPositivity_iff`,
  `borweinZeroMultisectPositivity_iff_coeff`,
  `BorweinSignedMultisectPositivity.zeroMultisectPositivity`,
  `borweinSignedMultisectPositivity_three_iff_exists`, and
  `borweinSignedMultisectPositivity_five_iff_exists`.
* `PaperLib.QSeries.SecondBorweinConjecture`, `PaperLib.QSeries.ThirdBorweinConjecture`,
  `PaperLib.QSeries.CubicBorweinConjecture`: canonical open Borwein conjectures, with `_iff`,
  `_iff_exists`, and `CubicBorweinConjecture.zeroMultisectPositivity`.
* `PaperLib.QSeries.ModSevenSignPatternAt`, `PaperLib.QSeries.ModSevenBorweinConjecture`,
  `PaperLib.QSeries.ModSevenBorweinConjectureUnrestricted`: modulo-`7` Borwein sign-pattern
  predicates (`4 ≤ n` form and unrestricted `1 ≤ n` form), with `_iff`,
  `modSevenBorweinConjecture_of_unrestricted`, and `ModSevenSignPatternAt.dual_residue_two`.
* Unconditional small-`n` proofs under standard Lean axioms (`n ≤ 2` for Second, Third, and Cubic
  Borwein; `modSevenSignPatternAt_zero`, `modSevenSignPatternAt_one`) and the counterexample
  disproving the unrestricted modulo-`7` conjecture (`coeff_borweinPoly_two_seven_43`,
  `coeff_borweinPoly_two_seven_41`, `not_modSevenSignPatternAt_two`,
  `not_modSevenBorweinConjectureUnrestricted`).

## References

* Alexander Berkovich, Aritram Dhar, *New Borwein-type conjectures*, arXiv:2407.13788 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open QSeries
open scoped Polynomial

namespace PaperLib.QSeries

section Threshold

/-- Predicate asserting that an integer sequence `c : ℕ → ℤ` is nonnegative up to `threshold : ℝ`
and nonpositive strictly above `threshold`. -/
def HasSingleNonnegNonposThreshold (c : ℕ → ℤ) (threshold : ℝ) : Prop :=
  (∀ m : ℕ, (m : ℝ) ≤ threshold → 0 ≤ c m) ∧
    (∀ m : ℕ, threshold < (m : ℝ) → c m ≤ 0)

/-- Characterization of `PaperLib.QSeries.HasSingleNonnegNonposThreshold`. -/
theorem hasSingleNonnegNonposThreshold_iff {c : ℕ → ℤ} {threshold : ℝ} :
    HasSingleNonnegNonposThreshold c threshold ↔
      (∀ m : ℕ, (m : ℝ) ≤ threshold → 0 ≤ c m) ∧
        (∀ m : ℕ, threshold < (m : ℝ) → c m ≤ 0) :=
  Iff.rfl

/-- The identically zero integer sequence satisfies any nonnegative-then-nonpositive threshold. -/
@[simp]
theorem hasSingleNonnegNonposThreshold_zero (T : ℝ) : HasSingleNonnegNonposThreshold 0 T :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Projection extracting `0 ≤ c m` for `(m : ℝ) ≤ threshold`. -/
theorem HasSingleNonnegNonposThreshold.nonneg_of_le {c : ℕ → ℤ} {threshold : ℝ}
    (h : HasSingleNonnegNonposThreshold c threshold) {m : ℕ} (hm : (m : ℝ) ≤ threshold) :
    0 ≤ c m :=
  h.1 m hm

/-- Projection extracting `c m ≤ 0` for `threshold < (m : ℝ)`. -/
theorem HasSingleNonnegNonposThreshold.nonpos_of_gt {c : ℕ → ℤ} {threshold : ℝ}
    (h : HasSingleNonnegNonposThreshold c threshold) {m : ℕ} (hm : threshold < (m : ℝ)) :
    c m ≤ 0 :=
  h.2 m hm

/-- Reversing a sequence supported on `[0, D]` reverses a nonnegative-then-nonpositive threshold
`T` into a nonpositive-then-nonnegative threshold `(D : ℝ) - T`. -/
theorem HasSingleNonnegNonposThreshold.dual_reversed {c d : ℕ → ℤ} {T : ℝ} {D : ℕ}
    (h : HasSingleNonnegNonposThreshold c T)
    (hd_le : ∀ m ≤ D, d m = c (D - m)) (hd_gt : ∀ m > D, d m = 0) :
    (∀ m : ℕ, (m : ℝ) < (D : ℝ) - T → d m ≤ 0) ∧
      (∀ m : ℕ, (D : ℝ) - T ≤ (m : ℝ) → 0 ≤ d m) := by
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · by_cases hmD : m ≤ D
    · rw [hd_le m hmD]
      apply h.nonpos_of_gt
      rw [Nat.cast_sub hmD]
      linarith
    · rw [hd_gt m (lt_of_not_ge hmD)]
  · by_cases hmD : m ≤ D
    · rw [hd_le m hmD]
      apply h.nonneg_of_le
      rw [Nat.cast_sub hmD]
      linarith
    · rw [hd_gt m (lt_of_not_ge hmD)]

end Threshold

section SignPatternPredicates

private lemma forall_lt_three_hasNonnegCoeffs_iff_exists (p : ℤ[X]) :
    (∀ r < 3, (p.signedMultisect 3 r).HasNonnegCoeffs) ↔
      ∃ A B C : ℤ[X],
        p = A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
          Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs := by
  constructor
  · intro h
    refine ⟨p.signedMultisect 3 0, p.signedMultisect 3 1, p.signedMultisect 3 2, ?_,
      h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩
    have hrecon := Polynomial.comp_X_pow_sub_sum_signedMultisect (by decide : 0 < 3) p
    have hico : (Finset.Ico 1 3 : Finset ℕ) = {1, 2} := by decide
    conv_lhs => rw [← hrecon]
    rw [hico, Finset.sum_pair (by decide)]
    simp only [pow_one, sub_add_eq_sub_sub]
  · rintro ⟨A, B, C, hp, hA, hB, hC⟩ r hr
    obtain ⟨rfl, rfl, rfl⟩ := Polynomial.eq_signedMultisect_three_of_eq hp
    interval_cases r
    · exact hA
    · exact hB
    · exact hC

private lemma forall_lt_five_hasNonnegCoeffs_iff_exists (p : ℤ[X]) :
    (∀ r < 5, (p.signedMultisect 5 r).HasNonnegCoeffs) ↔
      ∃ A B C D E : ℤ[X],
        p =
          A.comp (Polynomial.X ^ 5) - Polynomial.X * B.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 3 * D.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 4 * E.comp (Polynomial.X ^ 5) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs ∧
          D.HasNonnegCoeffs ∧ E.HasNonnegCoeffs := by
  constructor
  · intro h
    refine ⟨p.signedMultisect 5 0, p.signedMultisect 5 1, p.signedMultisect 5 2,
      p.signedMultisect 5 3, p.signedMultisect 5 4, ?_,
      h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
    have hrecon := Polynomial.comp_X_pow_sub_sum_signedMultisect (by decide : 0 < 5) p
    have hico : (Finset.Ico 1 5 : Finset ℕ) = insert 4 (insert 3 (insert 2 {1})) := by decide
    conv_lhs => rw [← hrecon]
    rw [hico, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [pow_one]
    abel
  · rintro ⟨A, B, C, D, E, hp, hA, hB, hC, hD, hE⟩ r hr
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Polynomial.eq_signedMultisect_five_of_eq hp
    interval_cases r
    · exact hA
    · exact hB
    · exact hC
    · exact hD
    · exact hE

/-- Signed `k`-multisection positivity for the `δ`-th power `(borweinPoly ℤ n k) ^ δ`: for
every `n : ℕ` and residue `r < k`, the `r`-th signed `k`-multisection has nonnegative
coefficients. -/
def BorweinSignedMultisectPositivity (k δ : ℕ) : Prop :=
  ∀ n : ℕ, ∀ r < k, (((borweinPoly ℤ n k) ^ δ).signedMultisect k r).HasNonnegCoeffs

/-- Characterization of `PaperLib.QSeries.BorweinSignedMultisectPositivity`. -/
theorem borweinSignedMultisectPositivity_iff (k δ : ℕ) :
    BorweinSignedMultisectPositivity k δ ↔
      ∀ n : ℕ, ∀ r < k, (((borweinPoly ℤ n k) ^ δ).signedMultisect k r).HasNonnegCoeffs :=
  Iff.rfl

/-- `0 mod k`-multisection positivity for the `δ`-th power `(borweinPoly ℤ n k) ^ δ`: for every
`n : ℕ`, the `0`-th `k`-multisection `(((borweinPoly ℤ n k) ^ δ).multisect k 0)` has nonnegative
coefficients. -/
def BorweinZeroMultisectPositivity (k δ : ℕ) : Prop :=
  ∀ n : ℕ, (((borweinPoly ℤ n k) ^ δ).multisect k 0).HasNonnegCoeffs

/-- Characterization of `PaperLib.QSeries.BorweinZeroMultisectPositivity`. -/
theorem borweinZeroMultisectPositivity_iff (k δ : ℕ) :
    BorweinZeroMultisectPositivity k δ ↔
      ∀ n : ℕ, (((borweinPoly ℤ n k) ^ δ).multisect k 0).HasNonnegCoeffs :=
  Iff.rfl

/-- Coefficientwise characterization of `BorweinZeroMultisectPositivity k δ` for `0 < k`:
every `(k * m)`-th coefficient of `(borweinPoly ℤ n k) ^ δ` is nonnegative. -/
theorem borweinZeroMultisectPositivity_iff_coeff {k δ : ℕ} (hk : 0 < k) :
    BorweinZeroMultisectPositivity k δ ↔
      ∀ n m : ℕ, 0 ≤ ((borweinPoly ℤ n k) ^ δ).coeff (k * m) := by
  simp only [borweinZeroMultisectPositivity_iff, Polynomial.hasNonnegCoeffs_iff,
    Polynomial.coeff_multisect, hk, and_self, ↓reduceIte, add_zero]

/-- Signed `k`-multisection positivity implies `0 mod k`-multisection positivity whenever
`0 < k`. -/
theorem BorweinSignedMultisectPositivity.zeroMultisectPositivity {k δ : ℕ} (hk : 0 < k)
    (h : BorweinSignedMultisectPositivity k δ) : BorweinZeroMultisectPositivity k δ :=
  fun n ↦ by simpa only [← Polynomial.signedMultisect_zero] using h n 0 hk

/-- Signed `0`-multisection positivity holds vacuously for every `δ : ℕ`. -/
@[simp]
theorem borweinSignedMultisectPositivity_zero_left (δ : ℕ) :
    BorweinSignedMultisectPositivity 0 δ :=
  fun _ _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- Signed `1`-multisection positivity holds unconditionally for every `δ : ℕ`. -/
@[simp]
theorem borweinSignedMultisectPositivity_one_left (δ : ℕ) :
    BorweinSignedMultisectPositivity 1 δ := by
  intro n r hr
  have hr0 : r = 0 := by omega
  subst hr0
  rw [borweinPoly_one_right, one_pow, Polynomial.signedMultisect_zero, ← Polynomial.C_1,
    Polynomial.multisect_C]
  simp only [pos_iff_ne_zero, ne_eq, one_ne_zero, not_false_eq_true, and_self,
    ↓reduceIte, map_one]
  exact Polynomial.hasNonnegCoeffs_one

/-- Signed `k`-multisection positivity holds unconditionally at `δ = 0` for every `k : ℕ`. -/
@[simp]
theorem borweinSignedMultisectPositivity_zero_right (k : ℕ) :
    BorweinSignedMultisectPositivity k 0 := by
  intro n r hr
  rw [pow_zero]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Polynomial.signedMultisect_zero, ← Polynomial.C_1, Polynomial.multisect_C]
    simp only [Nat.pos_of_ne_zero (by omega : k ≠ 0), and_self, ↓reduceIte, map_one]
    exact Polynomial.hasNonnegCoeffs_one
  · rw [Polynomial.signedMultisect_of_pos k (Nat.pos_of_ne_zero hr0), ← Polynomial.C_1,
      Polynomial.multisect_C, ite_eq_right (by omega), neg_zero]
    exact Polynomial.hasNonnegCoeffs_zero

/-- `0 mod 0`-multisection positivity holds unconditionally for every `δ : ℕ`. -/
@[simp]
theorem borweinZeroMultisectPositivity_zero_left (δ : ℕ) :
    BorweinZeroMultisectPositivity 0 δ := by
  intro n
  rw [Polynomial.multisect_zero_left]
  exact Polynomial.hasNonnegCoeffs_zero

/-- `0 mod 1`-multisection positivity holds unconditionally for every `δ : ℕ`. -/
@[simp]
theorem borweinZeroMultisectPositivity_one_left (δ : ℕ) :
    BorweinZeroMultisectPositivity 1 δ :=
  (borweinSignedMultisectPositivity_one_left δ).zeroMultisectPositivity (by decide)

/-- `0 mod k`-multisection positivity holds unconditionally at `δ = 0` for every `k : ℕ`. -/
@[simp]
theorem borweinZeroMultisectPositivity_zero_right (k : ℕ) :
    BorweinZeroMultisectPositivity k 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact borweinZeroMultisectPositivity_zero_left 0
  · exact (borweinSignedMultisectPositivity_zero_right k).zeroMultisectPositivity
      (Nat.pos_of_ne_zero hk0)

/-- Equivalence of `BorweinSignedMultisectPositivity 3 δ` with the existence of
nonnegative-coefficient polynomials `A, B, C : ℤ[X]` decomposing `(borweinPoly ℤ n 3) ^ δ`. -/
theorem borweinSignedMultisectPositivity_three_iff_exists (δ : ℕ) :
    BorweinSignedMultisectPositivity 3 δ ↔
      ∀ n : ℕ, ∃ A B C : ℤ[X],
        (borweinPoly ℤ n 3) ^ δ =
          A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs :=
  forall_congr' fun n ↦ forall_lt_three_hasNonnegCoeffs_iff_exists ((borweinPoly ℤ n 3) ^ δ)

/-- Equivalence of `BorweinSignedMultisectPositivity 5 δ` with the existence of
nonnegative-coefficient polynomials `A, B, C, D, E : ℤ[X]` decomposing
`(borweinPoly ℤ n 5) ^ δ`. -/
theorem borweinSignedMultisectPositivity_five_iff_exists (δ : ℕ) :
    BorweinSignedMultisectPositivity 5 δ ↔
      ∀ n : ℕ, ∃ A B C D E : ℤ[X],
        (borweinPoly ℤ n 5) ^ δ =
          A.comp (Polynomial.X ^ 5) - Polynomial.X * B.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 3 * D.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 4 * E.comp (Polynomial.X ^ 5) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs ∧
          D.HasNonnegCoeffs ∧ E.HasNonnegCoeffs :=
  forall_congr' fun n ↦ forall_lt_five_hasNonnegCoeffs_iff_exists ((borweinPoly ℤ n 5) ^ δ)

/-- The Second Borwein Conjecture (Borwein 1990; Andrews, *J. Symbolic Comput.* **20** (1995),
487--501; Warnaar, *Discrete Math.* **272** (2003), 215--258): for every `n : ℕ` and `r < 3`,
the `r`-th signed trisection of `(borweinPoly ℤ n 3) ^ 2` has nonnegative coefficients. -/
def SecondBorweinConjecture : Prop :=
  BorweinSignedMultisectPositivity 3 2

/-- Characterization of `PaperLib.QSeries.SecondBorweinConjecture`. -/
theorem secondBorweinConjecture_iff :
    SecondBorweinConjecture ↔
      ∀ n : ℕ, ∀ r < 3, (((borweinPoly ℤ n 3) ^ 2).signedMultisect 3 r).HasNonnegCoeffs :=
  Iff.rfl

/-- Equivalence of `SecondBorweinConjecture` with the existence of nonnegative-coefficient
polynomials `A, B, C : ℤ[X]` decomposing `(borweinPoly ℤ n 3) ^ 2`. -/
theorem secondBorweinConjecture_iff_exists :
    SecondBorweinConjecture ↔
      ∀ n : ℕ, ∃ A B C : ℤ[X],
        (borweinPoly ℤ n 3) ^ 2 =
          A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs :=
  borweinSignedMultisectPositivity_three_iff_exists 2

/-- The Third Borwein Conjecture (Borwein 1990; Andrews, *J. Symbolic Comput.* **20** (1995),
487--501): for every `n : ℕ` and `r < 5`, the `r`-th signed `5`-multisection of
`borweinPoly ℤ n 5` has nonnegative coefficients. -/
def ThirdBorweinConjecture : Prop :=
  BorweinSignedMultisectPositivity 5 1

/-- Characterization of `PaperLib.QSeries.ThirdBorweinConjecture`. -/
theorem thirdBorweinConjecture_iff :
    ThirdBorweinConjecture ↔
      ∀ n : ℕ, ∀ r < 5, ((borweinPoly ℤ n 5).signedMultisect 5 r).HasNonnegCoeffs := by
  simp only [ThirdBorweinConjecture, BorweinSignedMultisectPositivity, pow_one]

/-- Equivalence of `ThirdBorweinConjecture` with the existence of nonnegative-coefficient
polynomials `A, B, C, D, E : ℤ[X]` decomposing `borweinPoly ℤ n 5`. -/
theorem thirdBorweinConjecture_iff_exists :
    ThirdBorweinConjecture ↔
      ∀ n : ℕ, ∃ A B C D E : ℤ[X],
        borweinPoly ℤ n 5 =
          A.comp (Polynomial.X ^ 5) - Polynomial.X * B.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 3 * D.comp (Polynomial.X ^ 5) -
            Polynomial.X ^ 4 * E.comp (Polynomial.X ^ 5) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs ∧
          D.HasNonnegCoeffs ∧ E.HasNonnegCoeffs := by
  simpa only [ThirdBorweinConjecture, pow_one] using
    borweinSignedMultisectPositivity_five_iff_exists 1

/-- The Cubic Borwein Conjecture: for every `n : ℕ` and `r < 3`, the `r`-th signed trisection of
`(borweinPoly ℤ n 3) ^ 3` has nonnegative coefficients. -/
def CubicBorweinConjecture : Prop :=
  BorweinSignedMultisectPositivity 3 3

/-- Characterization of `PaperLib.QSeries.CubicBorweinConjecture`. -/
theorem cubicBorweinConjecture_iff :
    CubicBorweinConjecture ↔
      ∀ n : ℕ, ∀ r < 3, (((borweinPoly ℤ n 3) ^ 3).signedMultisect 3 r).HasNonnegCoeffs :=
  Iff.rfl

/-- Equivalence of `CubicBorweinConjecture` with the existence of nonnegative-coefficient
polynomials `A, B, C : ℤ[X]` decomposing `(borweinPoly ℤ n 3) ^ 3`. -/
theorem cubicBorweinConjecture_iff_exists :
    CubicBorweinConjecture ↔
      ∀ n : ℕ, ∃ A B C : ℤ[X],
        (borweinPoly ℤ n 3) ^ 3 =
          A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
            Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
        A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs :=
  borweinSignedMultisectPositivity_three_iff_exists 3

/-- `CubicBorweinConjecture` implies `BorweinZeroMultisectPositivity 3 3`. -/
theorem CubicBorweinConjecture.zeroMultisectPositivity (h : CubicBorweinConjecture) :
    BorweinZeroMultisectPositivity 3 3 :=
  BorweinSignedMultisectPositivity.zeroMultisectPositivity (by decide) h

/-- The modulo-`7` Borwein sign-pattern predicate at parameter `n : ℕ` and threshold `T : ℝ`:
coefficients in degrees `0 mod 7` are nonnegative, coefficients in degrees `1, 3, 4, 6 mod 7`
are nonpositive, and coefficients in degrees `5 mod 7` satisfy a single
nonnegative-then-nonpositive threshold at `T`. -/
def ModSevenSignPatternAt (n : ℕ) (T : ℝ) : Prop :=
  (∀ m : ℕ, 0 ≤ (borweinPoly ℤ n 7).coeff (7 * m)) ∧
    (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 1) ≤ 0) ∧
    (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 3) ≤ 0) ∧
    (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 4) ≤ 0) ∧
    (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 6) ≤ 0) ∧
    HasSingleNonnegNonposThreshold (fun m ↦ (borweinPoly ℤ n 7).coeff (7 * m + 5)) T

/-- Characterization of `PaperLib.QSeries.ModSevenSignPatternAt`. -/
theorem modSevenSignPatternAt_iff (n : ℕ) (T : ℝ) :
    ModSevenSignPatternAt n T ↔
      (∀ m : ℕ, 0 ≤ (borweinPoly ℤ n 7).coeff (7 * m)) ∧
        (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 1) ≤ 0) ∧
        (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 3) ≤ 0) ∧
        (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 4) ≤ 0) ∧
        (∀ m : ℕ, (borweinPoly ℤ n 7).coeff (7 * m + 6) ≤ 0) ∧
        HasSingleNonnegNonposThreshold (fun m ↦ (borweinPoly ℤ n 7).coeff (7 * m + 5)) T :=
  Iff.rfl

/-- By palindromicity of `borweinPoly ℤ n 7` at degree `21 * n ^ 2`, if `ModSevenSignPatternAt
n T` holds (`1 ≤ n`), then the `2 mod 7` coefficients satisfy a dual nonpositive-then-nonnegative
threshold at `((3 * n ^ 2 - 1 : ℕ) : ℝ) - T`. -/
theorem ModSevenSignPatternAt.dual_residue_two {n : ℕ} {T : ℝ} (hn : 1 ≤ n)
    (h : ModSevenSignPatternAt n T) :
    (∀ m : ℕ, (m : ℝ) < ((3 * n ^ 2 - 1 : ℕ) : ℝ) - T →
      (borweinPoly ℤ n 7).coeff (7 * m + 2) ≤ 0) ∧
    (∀ m : ℕ, ((3 * n ^ 2 - 1 : ℕ) : ℝ) - T ≤ (m : ℝ) →
      0 ≤ (borweinPoly ℤ n 7).coeff (7 * m + 2)) := by
  obtain ⟨-, -, -, -, -, hT⟩ := h
  have hrec : (borweinPoly ℤ n 7).IsReciprocalAt (21 * n ^ 2) := by
    simpa using isReciprocalAt_borweinPoly_of_odd ℤ n ⟨3, rfl⟩
  have hn2 : 1 ≤ 3 * n ^ 2 := by nlinarith
  refine hT.dual_reversed (D := 3 * n ^ 2 - 1) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm' : 7 * m + 2 ≤ 21 * n ^ 2 := by omega
    rw [hrec.coeff_sub hm']
    congr 1
    omega
  · have hdeg : (borweinPoly ℤ n 7).natDegree < 7 * m + 2 := by
      rw [natDegree_borweinPoly_seven]
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg

/-- The modulo-`7` Borwein sign-pattern conjecture for `n ≥ 4`: for every `n ≥ 4`, there exists
a threshold `T : ℝ` such that `ModSevenSignPatternAt n T` holds. -/
def ModSevenBorweinConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ T : ℝ, ModSevenSignPatternAt n T

/-- Characterization of `PaperLib.QSeries.ModSevenBorweinConjecture`. -/
theorem modSevenBorweinConjecture_iff :
    ModSevenBorweinConjecture ↔ ∀ n : ℕ, 4 ≤ n → ∃ T : ℝ, ModSevenSignPatternAt n T :=
  Iff.rfl

/-- The unrestricted modulo-`7` Borwein sign-pattern conjecture: for every `n ≥ 1`, there exists
a threshold `T : ℝ` such that `ModSevenSignPatternAt n T` holds. This form fails at `n = 2`. -/
def ModSevenBorweinConjectureUnrestricted : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, ModSevenSignPatternAt n T

/-- Characterization of `PaperLib.QSeries.ModSevenBorweinConjectureUnrestricted`. -/
theorem modSevenBorweinConjectureUnrestricted_iff :
    ModSevenBorweinConjectureUnrestricted ↔
      ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, ModSevenSignPatternAt n T :=
  Iff.rfl

/-- The unrestricted modulo-`7` conjecture implies the `n ≥ 4` form. -/
theorem modSevenBorweinConjecture_of_unrestricted
    (h : ModSevenBorweinConjectureUnrestricted) : ModSevenBorweinConjecture :=
  fun n hn ↦ h n (by omega)

end SignPatternPredicates

section TruncatedEvaluator

private def truncMulOneSub (d lim : ℕ) (xs : List ℤ) : List ℤ :=
  let ys := (xs ++ List.replicate lim 0).take lim
  List.zipWith (· - ·) ys (List.replicate d 0 ++ ys)

private def truncProdOneSub (lim : ℕ) : List ℕ → List ℤ
  | [] => [1].take lim
  | d :: ds => truncMulOneSub d lim (truncProdOneSub lim ds)

private noncomputable def prodOneSub : List ℕ → ℤ[X]
  | [] => 1
  | d :: ds => (1 - Polynomial.X ^ d) * prodOneSub ds

private def borweinExps (n k : ℕ) : List ℕ :=
  (List.range n).flatMap fun r ↦ (List.range' 1 (k - 1)).map (k * r + ·)

private lemma getD_eq_zero_of_le (xs : List ℤ) {i : ℕ} (hi : xs.length ≤ i) :
    xs.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private lemma length_truncMulOneSub_le (d lim : ℕ) (xs : List ℤ) :
    (truncMulOneSub d lim xs).length ≤ lim := by
  simp only [truncMulOneSub, List.length_zipWith, List.length_take, List.length_append,
    List.length_replicate]
  omega

private lemma length_truncProdOneSub_le (lim : ℕ) (ds : List ℕ) :
    (truncProdOneSub lim ds).length ≤ lim := by
  induction ds with
  | nil => simp [truncProdOneSub]
  | cons d ds _ => exact length_truncMulOneSub_le d lim _

private lemma getElem?_take_append_replicate (xs : List ℤ) (lim i : ℕ) (hi : i < lim) :
    ((xs ++ List.replicate lim 0).take lim)[i]? = some (xs.getD i 0) := by
  rw [List.getElem?_take, ite_eq_left hi, List.getElem?_append]
  split_ifs with hlen
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    rfl
  · rw [List.getElem?_replicate, ite_eq_left (by omega), getD_eq_zero_of_le xs (not_lt.mp hlen)]

private lemma getD_truncMulOneSub (d lim : ℕ) (xs : List ℤ) {i : ℕ} (hi : i < lim) :
    (truncMulOneSub d lim xs).getD i 0 =
      xs.getD i 0 - if d ≤ i then xs.getD (i - d) 0 else 0 := by
  rw [truncMulOneSub, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    getElem?_take_append_replicate xs lim i hi]
  by_cases hdi : d ≤ i
  · rw [ite_eq_left hdi, List.getElem?_append_right (by simp [hdi]), List.length_replicate,
      getElem?_take_append_replicate xs lim (i - d) (by omega)]
    rfl
  · rw [ite_eq_right hdi, List.getElem?_append_left (by simp [not_le.mp hdi]),
      List.getElem?_replicate, ite_eq_left (not_le.mp hdi)]
    rfl

private lemma coeff_prodOneSub_eq_truncProdOneSub (lim : ℕ) (ds : List ℕ) :
    ∀ i < lim, (prodOneSub ds).coeff i = (truncProdOneSub lim ds).getD i 0 := by
  induction ds with
  | nil =>
    intro i hi
    rcases lim with _ | lim
    · omega
    · rcases i with _ | i <;> simp [prodOneSub, truncProdOneSub, Polynomial.coeff_one]
  | cons d ds ih =>
    intro i hi
    rw [prodOneSub, truncProdOneSub, getD_truncMulOneSub d lim _ hi, sub_mul, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    rw [ih i hi]
    split_ifs with hdi
    · rw [ih (i - d) (by omega)]
    · rfl

private lemma prodOneSub_append (l₁ l₂ : List ℕ) :
    prodOneSub (l₁ ++ l₂) = prodOneSub l₁ * prodOneSub l₂ := by
  induction l₁ with
  | nil => simp [prodOneSub]
  | cons d ds ih => simp [prodOneSub, ih, mul_assoc]

private lemma prodOneSub_pow (ds : List ℕ) (e : ℕ) :
    (prodOneSub ds) ^ e = prodOneSub (List.flatten (List.replicate e ds)) := by
  induction e with
  | zero => simp [prodOneSub]
  | succ e ih =>
    rw [pow_succ', List.replicate_succ, List.flatten_cons, prodOneSub_append, ih]

private lemma prod_Ico_one_eq_prodOneSub (m k : ℕ) :
    (∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (m + j) : ℤ[X])) =
      prodOneSub ((List.range' 1 (k - 1)).map (m + ·)) := by
  induction k with
  | zero => simp [prodOneSub]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [prodOneSub]
    · rw [Finset.prod_Ico_succ_top hk, ih, show k + 1 - 1 = (k - 1) + 1 by omega,
        List.range'_concat, List.map_append, prodOneSub_append, List.map_singleton,
        show 1 + 1 * (k - 1) = k by omega]
      simp [prodOneSub]

private lemma borweinPoly_eq_prodOneSub (n k : ℕ) :
    borweinPoly ℤ n k = prodOneSub (borweinExps n k) := by
  induction n with
  | zero => simp [borweinExps, prodOneSub]
  | succ n ih =>
    rw [borweinPoly_succ_left, ih]
    conv_rhs => rw [borweinExps, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [prodOneSub_append, prod_Ico_one_eq_prodOneSub]
    rfl

private lemma coeff_borweinPoly_pow_eq_lt {n k e lim i : ℕ} (hi : i < lim) :
    ((borweinPoly ℤ n k) ^ e).coeff i =
      (truncProdOneSub lim (List.flatten (List.replicate e (borweinExps n k)))).getD i 0 := by
  rw [borweinPoly_eq_prodOneSub, prodOneSub_pow]
  exact coeff_prodOneSub_eq_truncProdOneSub lim _ i hi

private lemma coeff_borweinPoly_pow_eq {n k e lim : ℕ}
    (hlim : e * (k * (k - 1) / 2 * n ^ 2) < lim) (i : ℕ) :
    ((borweinPoly ℤ n k) ^ e).coeff i =
      (truncProdOneSub lim (List.flatten (List.replicate e (borweinExps n k)))).getD i 0 := by
  by_cases hi : i < lim
  · exact coeff_borweinPoly_pow_eq_lt hi
  · have hdeg : ((borweinPoly ℤ n k) ^ e).natDegree < i := by
      rw [natDegree_borweinPoly_pow]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,
      getD_eq_zero_of_le _ ((length_truncProdOneSub_le lim _).trans (not_lt.mp hi))]

private lemma hasNonnegCoeffs_signedMultisect_of_trunc {p : ℤ[X]} {m lim : ℕ}
    (hm : 0 < m) {xs : List ℤ} (hlen : xs.length ≤ lim)
    (hcoeff : ∀ i : ℕ, p.coeff i = xs.getD i 0)
    (hchk : ∀ r ∈ Finset.range m, ∀ j ∈ Finset.range (lim / m + 1),
      0 ≤ if r = 0 then xs.getD (m * j) 0 else -xs.getD (m * j + r) 0) :
    ∀ r < m, (p.signedMultisect m r).HasNonnegCoeffs := by
  intro r hr j
  rw [Polynomial.coeff_signedMultisect, ite_eq_left ⟨hm, hr⟩]
  by_cases hj : j < lim / m + 1
  · have hc := hchk r (Finset.mem_range.mpr hr) j (Finset.mem_range.mpr hj)
    simpa only [hcoeff] using hc
  · have hge : lim ≤ m * j := by
      have hj' : lim / m + 1 ≤ j := not_lt.mp hj
      have hdiv := Nat.div_add_mod lim m
      have hmod := Nat.mod_lt lim hm
      nlinarith
    split_ifs
    · rw [hcoeff, getD_eq_zero_of_le _ (hlen.trans hge)]
    · rw [hcoeff, getD_eq_zero_of_le _ (hlen.trans (hge.trans (Nat.le_add_right _ _))), neg_zero]

end TruncatedEvaluator

section BaseCasesAndRefutation

/-- Unconditional verification of the Second Borwein Conjecture at `n = 0`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_sq_zero :
    ∀ r < 3, (((borweinPoly ℤ 0 3) ^ 2).signedMultisect 3 r).HasNonnegCoeffs := by
  intro r hr
  rw [borweinPoly_zero_left, one_pow]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Polynomial.signedMultisect_zero, ← Polynomial.C_1, Polynomial.multisect_C]
    simp only [Nat.ofNat_pos, and_self, ↓reduceIte, map_one]
    exact Polynomial.hasNonnegCoeffs_one
  · rw [Polynomial.signedMultisect_of_pos 3 (Nat.pos_of_ne_zero hr0), ← Polynomial.C_1,
      Polynomial.multisect_C, ite_eq_right (by omega), neg_zero]
    exact Polynomial.hasNonnegCoeffs_zero

/-- Unconditional verification of the Second Borwein Conjecture at `n = 1`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_sq_one :
    ∀ r < 3, (((borweinPoly ℤ 1 3) ^ 2).signedMultisect 3 r).HasNonnegCoeffs := by
  have hxs :
      truncProdOneSub 7 (List.flatten (List.replicate 2 (borweinExps 1 3))) =
        [1, -2, -1, 4, -1, -2, 1] := rfl
  refine hasNonnegCoeffs_signedMultisect_of_trunc (by decide : 0 < 3)
    (length_truncProdOneSub_le 7 _)
    (fun i ↦ coeff_borweinPoly_pow_eq (n := 1) (k := 3) (e := 2) (lim := 7) (by decide) i) ?_
  rw [hxs]
  decide

/-- Unconditional verification of the Second Borwein Conjecture at `n = 2`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_sq_two :
    ∀ r < 3, (((borweinPoly ℤ 2 3) ^ 2).signedMultisect 3 r).HasNonnegCoeffs := by
  have hxs :
      truncProdOneSub 25 (List.flatten (List.replicate 2 (borweinExps 2 3))) =
        [1, -2, -1, 4, -3, 0, 7, -6, -5, 8, -6, -4, 14, -4, -6, 8, -5, -6, 7, 0, -3,
          4, -1, -2, 1] := rfl
  refine hasNonnegCoeffs_signedMultisect_of_trunc (by decide : 0 < 3)
    (length_truncProdOneSub_le 25 _)
    (fun i ↦ coeff_borweinPoly_pow_eq (n := 2) (k := 3) (e := 2) (lim := 25) (by decide) i) ?_
  rw [hxs]
  decide

/-- Unconditional verification of the Third Borwein Conjecture at `n = 0`. -/
theorem hasNonnegCoeffs_signedMultisect_five_borweinPoly_zero :
    ∀ r < 5, ((borweinPoly ℤ 0 5).signedMultisect 5 r).HasNonnegCoeffs := by
  intro r hr
  rw [borweinPoly_zero_left]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Polynomial.signedMultisect_zero, ← Polynomial.C_1, Polynomial.multisect_C]
    simp only [Nat.ofNat_pos, and_self, ↓reduceIte, map_one]
    exact Polynomial.hasNonnegCoeffs_one
  · rw [Polynomial.signedMultisect_of_pos 5 (Nat.pos_of_ne_zero hr0), ← Polynomial.C_1,
      Polynomial.multisect_C, ite_eq_right (by omega), neg_zero]
    exact Polynomial.hasNonnegCoeffs_zero

/-- Unconditional verification of the Third Borwein Conjecture at `n = 1`. -/
theorem hasNonnegCoeffs_signedMultisect_five_borweinPoly_one :
    ∀ r < 5, ((borweinPoly ℤ 1 5).signedMultisect 5 r).HasNonnegCoeffs := by
  have hxs :
      truncProdOneSub 11 (List.flatten (List.replicate 1 (borweinExps 1 5))) =
        [1, -1, -1, 0, 0, 2, 0, 0, -1, -1, 1] := rfl
  refine hasNonnegCoeffs_signedMultisect_of_trunc (by decide : 0 < 5)
    (length_truncProdOneSub_le 11 _)
    (fun i ↦ by
      simpa only [pow_one] using
        coeff_borweinPoly_pow_eq (n := 1) (k := 5) (e := 1) (lim := 11) (by decide) i) ?_
  rw [hxs]
  decide

/-- Unconditional verification of the Third Borwein Conjecture at `n = 2`. -/
theorem hasNonnegCoeffs_signedMultisect_five_borweinPoly_two :
    ∀ r < 5, ((borweinPoly ℤ 2 5).signedMultisect 5 r).HasNonnegCoeffs := by
  have hxs :
      truncProdOneSub 41 (List.flatten (List.replicate 1 (borweinExps 2 5))) =
        [1, -1, -1, 0, 0, 2, -1, 0, 0, 0, 3, -1, -2, -1, -1, 2, -1, -1, 0, 0, 4, 0, 0,
          -1, -1, 2, -1, -1, -2, -1, 3, 0, 0, 0, -1, 2, 0, 0, -1, -1, 1] := rfl
  refine hasNonnegCoeffs_signedMultisect_of_trunc (by decide : 0 < 5)
    (length_truncProdOneSub_le 41 _)
    (fun i ↦ by
      simpa only [pow_one] using
        coeff_borweinPoly_pow_eq (n := 2) (k := 5) (e := 1) (lim := 41) (by decide) i) ?_
  rw [hxs]
  decide

/-- Unconditional verification of the Cubic Borwein Conjecture at `n = 0`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_cube_zero :
    ∀ r < 3, (((borweinPoly ℤ 0 3) ^ 3).signedMultisect 3 r).HasNonnegCoeffs := by
  simpa using hasNonnegCoeffs_signedMultisect_three_borweinPoly_sq_zero

/-- Unconditional verification of the Cubic Borwein Conjecture at `n = 1`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_cube_one :
    ∀ r < 3, (((borweinPoly ℤ 1 3) ^ 3).signedMultisect 3 r).HasNonnegCoeffs := by
  have hxs :
      truncProdOneSub 10 (List.flatten (List.replicate 3 (borweinExps 1 3))) =
        [1, -3, 0, 8, -6, -6, 8, 0, -3, 1] := rfl
  refine hasNonnegCoeffs_signedMultisect_of_trunc (by decide : 0 < 3)
    (length_truncProdOneSub_le 10 _)
    (fun i ↦ coeff_borweinPoly_pow_eq (n := 1) (k := 3) (e := 3) (lim := 10) (by decide) i) ?_
  rw [hxs]
  decide

/-- Unconditional verification of the Cubic Borwein Conjecture at `n = 2`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_cube_two :
    ∀ r < 3, (((borweinPoly ℤ 2 3) ^ 3).signedMultisect 3 r).HasNonnegCoeffs := by
  have hxs :
      truncProdOneSub 37 (List.flatten (List.replicate 3 (borweinExps 2 3))) =
        [1, -3, 0, 8, -9, 0, 17, -24, -6, 37, -30, -9, 62, -48, -33, 72, -48, -33, 92,
          -33, -48, 72, -33, -48, 62, -9, -30, 37, -6, -24, 17, 0, -9, 8, 0, -3, 1] := rfl
  refine hasNonnegCoeffs_signedMultisect_of_trunc (by decide : 0 < 3)
    (length_truncProdOneSub_le 37 _)
    (fun i ↦ coeff_borweinPoly_pow_eq (n := 2) (k := 3) (e := 3) (lim := 37) (by decide) i) ?_
  rw [hxs]
  decide

/-- Unconditional verification of `PaperLib.QSeries.ModSevenSignPatternAt 0 0`. -/
theorem modSevenSignPatternAt_zero : ModSevenSignPatternAt 0 0 := by
  rw [modSevenSignPatternAt_iff, borweinPoly_zero_left]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> decide
  · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  · refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
    · dsimp only; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · dsimp only; rw [Polynomial.coeff_one, ite_eq_right (by omega)]

private lemma modSeven_nonneg_of_trunc {p : ℤ[X]} {lim : ℕ} (N : ℕ)
    {xs : List ℤ} (hlen : xs.length ≤ lim) (hlim : lim ≤ 7 * N)
    (hcoeff : ∀ i : ℕ, p.coeff i = xs.getD i 0)
    (hchk : ∀ m ∈ Finset.range N, 0 ≤ xs.getD (7 * m) 0) :
    ∀ m : ℕ, 0 ≤ p.coeff (7 * m) := by
  intro m
  by_cases hm : m < N
  · rw [hcoeff]
    exact hchk m (Finset.mem_range.mpr hm)
  · rw [hcoeff, getD_eq_zero_of_le _
      (hlen.trans (hlim.trans (Nat.mul_le_mul_left 7 (not_lt.mp hm))))]

private lemma modSeven_nonpos_of_trunc {p : ℤ[X]} {lim r : ℕ} (N : ℕ)
    {xs : List ℤ} (hlen : xs.length ≤ lim) (hlim : lim ≤ 7 * N)
    (hcoeff : ∀ i : ℕ, p.coeff i = xs.getD i 0)
    (hchk : ∀ m ∈ Finset.range N, xs.getD (7 * m + r) 0 ≤ 0) :
    ∀ m : ℕ, p.coeff (7 * m + r) ≤ 0 := by
  intro m
  by_cases hm : m < N
  · rw [hcoeff]
    exact hchk m (Finset.mem_range.mpr hm)
  · have hge : lim ≤ 7 * m + r :=
      hlim.trans ((Nat.mul_le_mul_left 7 (not_lt.mp hm)).trans (Nat.le_add_right _ _))
    rw [hcoeff, getD_eq_zero_of_le _ (hlen.trans hge)]

/-- Unconditional verification of `PaperLib.QSeries.ModSevenSignPatternAt 1 0`
(exact degree `21` polynomial `borweinPoly ℤ 1 7`). -/
theorem modSevenSignPatternAt_one : ModSevenSignPatternAt 1 0 := by
  have hxs :
      truncProdOneSub 22 (List.flatten (List.replicate 1 (borweinExps 1 7))) =
        [1, -1, -1, 0, 0, 1, 0, 2, 0, -1, -1, -1, -1, 0, 2, 0, 1, 0, 0, -1, -1, 1] := rfl
  have hcoeff : ∀ i : ℕ, (borweinPoly ℤ 1 7).coeff i =
      ([1, -1, -1, 0, 0, 1, 0, 2, 0, -1, -1, -1, -1, 0, 2, 0, 1, 0, 0, -1, -1, 1] :
        List ℤ).getD i 0 := by
    intro i
    simpa only [← hxs, pow_one] using
      coeff_borweinPoly_pow_eq (n := 1) (k := 7) (e := 1) (lim := 22) (by decide) i
  have hlen :
      ([1, -1, -1, 0, 0, 1, 0, 2, 0, -1, -1, -1, -1, 0, 2, 0, 1, 0, 0, -1, -1, 1] :
        List ℤ).length ≤ 22 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact modSeven_nonneg_of_trunc 4 hlen (by decide) hcoeff (by decide)
  · exact modSeven_nonpos_of_trunc 4 hlen (by decide) hcoeff (by decide)
  · exact modSeven_nonpos_of_trunc 4 hlen (by decide) hcoeff (by decide)
  · exact modSeven_nonpos_of_trunc 4 hlen (by decide) hcoeff (by decide)
  · exact modSeven_nonpos_of_trunc 4 hlen (by decide) hcoeff (by decide)
  · refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · rcases m with _ | m
      · dsimp only
        rw [hcoeff]
        decide
      · exfalso
        linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity]
    · rcases m with _ | m
      · simp at hm
      · dsimp only
        by_cases hm3 : m < 3
        · interval_cases m <;> rw [hcoeff] <;> decide
        · rw [hcoeff, getD_eq_zero_of_le _ (hlen.trans (by omega))]

/-- Exact counterexample coefficient `[X^43] borweinPoly ℤ 2 7 = 1` (`43 ≡ 1 mod 7`). -/
theorem coeff_borweinPoly_two_seven_43 : (borweinPoly ℤ 2 7).coeff 43 = 1 := by
  have hpow : (borweinPoly ℤ 2 7).coeff 43 = ((borweinPoly ℤ 2 7) ^ 1).coeff 43 := by simp
  rw [hpow, coeff_borweinPoly_pow_eq_lt (n := 2) (k := 7) (e := 1) (lim := 44) (by decide)]
  rfl

/-- Exact counterexample coefficient `[X^41] borweinPoly ℤ 2 7 = 1` (`41 ≡ 6 mod 7`). -/
theorem coeff_borweinPoly_two_seven_41 : (borweinPoly ℤ 2 7).coeff 41 = 1 := by
  have hrec : (borweinPoly ℤ 2 7).IsReciprocalAt 84 := by
    simpa using isReciprocalAt_borweinPoly_of_odd ℤ 2 ⟨3, rfl⟩
  rw [hrec.coeff_sub (k := 41) (by decide), show 84 - 41 = 43 by decide]
  exact coeff_borweinPoly_two_seven_43

/-- Failure of `PaperLib.QSeries.ModSevenSignPatternAt` at `n = 2` for every threshold `T : ℝ`
(since `43 = 7 * 6 + 1` has coefficient `1 > 0`). -/
theorem not_modSevenSignPatternAt_two (T : ℝ) : ¬ ModSevenSignPatternAt 2 T := by
  intro h
  have h1 := h.2.1 6
  rw [show 7 * 6 + 1 = 43 by decide, coeff_borweinPoly_two_seven_43] at h1
  omega

/-- Unconditional refutation of `PaperLib.QSeries.ModSevenBorweinConjectureUnrestricted`. -/
theorem not_modSevenBorweinConjectureUnrestricted : ¬ ModSevenBorweinConjectureUnrestricted :=
  fun h ↦ let ⟨T, hT⟩ := h 2 (by decide); not_modSevenSignPatternAt_two T hT

end BaseCasesAndRefutation

end PaperLib.QSeries
