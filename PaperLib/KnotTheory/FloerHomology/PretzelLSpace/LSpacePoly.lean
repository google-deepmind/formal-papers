module

public import Mathlib.Algebra.Polynomial.Laurent

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent Extremal Degrees and Symmetrized L-Space Alexander Polynomials

This module formalizes extremal exponents and Laurent span on `R[T;T⁻¹]` together with the
combinatorics and degree theory of symmetrized L-space Alexander Laurent polynomials:

1. **Laurent extremal degrees**: `PaperLib.LaurentPolynomial.maxExp`,
   `PaperLib.LaurentPolynomial.minExp`, and `PaperLib.LaurentPolynomial.expSpan` with support
   characterizations, `invert` and `T s` shift rules, and degree/span additivity over rings
   without zero divisors.
2. **L-space exponent sequences and Alexander polynomials**:
   `PaperLib.KnotTheory.IsLSpaceExponentSeq` and `PaperLib.KnotTheory.lspaceAlexanderPoly` with
   reciprocal symmetry, evaluation at `1`, `{-1, 0, 1}`-coefficients, extremal degrees `±g`,
   span `2 * g`, and maximal-length rigidity.

## Main definitions

- `PaperLib.LaurentPolynomial.maxExp`: maximum exponent in the support of `P : R[T;T⁻¹]`,
  defaulting to `0` when `P = 0`.
- `PaperLib.LaurentPolynomial.minExp`: minimum exponent in the support of `P : R[T;T⁻¹]`.
- `PaperLib.LaurentPolynomial.expSpan`: Laurent exponent span `(maxExp P - minExp P).toNat`.
- `PaperLib.KnotTheory.IsLSpaceExponentSeq`: strictly decreasing exponent sequences from `g` to `0`.
- `PaperLib.KnotTheory.lspaceAlexanderPoly`: symmetrized L-space Alexander Laurent polynomial.

## Main results

- `PaperLib.LaurentPolynomial.maxExp_mul`, `PaperLib.LaurentPolynomial.minExp_mul`,
  `PaperLib.LaurentPolynomial.expSpan_mul`: additivity of extremal degrees and Laurent span on
  nonzero products over rings without zero divisors.
- `PaperLib.KnotTheory.invert_lspaceAlexanderPoly`,
  `PaperLib.KnotTheory.eval₂_one_lspaceAlexanderPoly`: reciprocal symmetry and evaluation at `1`.
- `PaperLib.KnotTheory.coeff_lspaceAlexanderPoly_mem`,
  `PaperLib.KnotTheory.coeff_lspaceAlexanderPoly_genus`: `{-1, 0, 1}`-coefficients and leading
  coefficient `1` at `g`.
- `PaperLib.KnotTheory.maxExp_lspaceAlexanderPoly`,
  `PaperLib.KnotTheory.minExp_lspaceAlexanderPoly`,
  `PaperLib.KnotTheory.expSpan_lspaceAlexanderPoly`: extremal degrees `±g` and span `2 * g`.
- `PaperLib.KnotTheory.IsLSpaceExponentSeq.length_le`,
  `PaperLib.KnotTheory.IsLSpaceExponentSeq.length_eq_iff`: length bound `≤ g + 1` and
  maximal-length rigidity.

## References

* P. Ozsváth and Z. Szabó, *On knot Floer homology and lens space surgeries*, Topology 44 (2005),
  1281–1300, doi:10.1016/j.top.2005.05.001.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, 1997, doi:10.1007/978-1-4612-0691-0, ISBN 0-387-98254-X.

## Tags

Laurent polynomial, Alexander polynomial, L-space knot, knot Floer homology, exponent span
-/

public section

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Maximum exponent in the support of `P : R[T;T⁻¹]`, defaulting to `0` when `P = 0`. -/
noncomputable def maxExp (P : R[T;T⁻¹]) : ℤ :=
  if h : P.coeff.support.Nonempty then P.coeff.support.max' h else 0

/-- Unfolded definition of `PaperLib.LaurentPolynomial.maxExp`. -/
theorem maxExp_def (P : R[T;T⁻¹]) :
    maxExp P = if h : P.coeff.support.Nonempty then P.coeff.support.max' h else 0 := by
  rw [maxExp]

private lemma coeff_support_nonempty_iff {P : R[T;T⁻¹]} : P.coeff.support.Nonempty ↔ P ≠ 0 := by
  rw [Finsupp.support_nonempty_iff]
  exact ⟨fun h h0 ↦ h (by simp [h0]),
    fun h hc ↦ h (_root_.LaurentPolynomial.ext fun a ↦ by simp [hc])⟩

/-- The zero Laurent polynomial has `maxExp` equal to `0`. -/
@[simp, grind =] theorem maxExp_zero : maxExp (0 : R[T;T⁻¹]) = 0 := by simp [maxExp]

/-- Support characterization of `maxExp P` for nonzero `P : R[T;T⁻¹]`. -/
theorem maxExp_eq_iff {P : R[T;T⁻¹]} (hP : P ≠ 0) (d : ℤ) :
    maxExp P = d ↔ P.coeff d ≠ 0 ∧ ∀ m : ℤ, d < m → P.coeff m = 0 := by
  have hne : P.coeff.support.Nonempty := coeff_support_nonempty_iff.mpr hP
  simp only [maxExp, hne, ↓reduceDIte]
  refine ⟨?_, fun ⟨hd, hgt⟩ ↦ le_antisymm ?_ (Finset.le_max' _ d (Finsupp.mem_support_iff.mpr hd))⟩
  · rintro rfl
    exact ⟨Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne), fun m hm ↦ by_contra fun hmc ↦
      not_le_of_gt hm (Finset.le_max' _ m (Finsupp.mem_support_iff.mpr hmc))⟩
  · exact Finset.max'_le _ hne d fun m hm ↦
      not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hm (hgt m hlt)

/-- The leading coefficient `P.coeff (maxExp P)` of a nonzero Laurent polynomial `P` is nonzero. -/
theorem coeff_maxExp_ne_zero {P : R[T;T⁻¹]} (hP : P ≠ 0) : P.coeff (maxExp P) ≠ 0 :=
  ((maxExp_eq_iff hP (maxExp P)).mp rfl).1

/-- Every coefficient strictly above `maxExp P` vanishes. -/
theorem coeff_eq_zero_of_maxExp_lt (P : R[T;T⁻¹]) {m : ℤ} (hm : maxExp P < m) : P.coeff m = 0 := by
  rcases eq_or_ne P 0 with rfl | hP; · simp
  exact ((maxExp_eq_iff hP (maxExp P)).mp rfl).2 m hm

/-- The constant Laurent polynomial `1` has `maxExp` equal to `0`. -/
@[simp, grind =] theorem maxExp_one : maxExp (1 : R[T;T⁻¹]) = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (1 : R[T;T⁻¹]) 0, maxExp_zero]
  · exact (maxExp_eq_iff one_ne_zero 0).mpr ⟨by simp, fun m hm ↦ by simp [ne_of_gt hm]⟩

/-- Multiplying a nonzero Laurent polynomial by `T s` shifts `maxExp` by `s`. -/
theorem maxExp_mul_T {P : R[T;T⁻¹]} (hP : P ≠ 0) (s : ℤ) : maxExp (P * T s) = maxExp P + s := by
  have hPT : P * T s ≠ 0 := fun h ↦ hP (by simpa [mul_T_assoc] using congrArg (· * T (-s)) h)
  obtain ⟨hd, hgt⟩ := (maxExp_eq_iff hP (maxExp P)).mp rfl
  refine (maxExp_eq_iff hPT _).mpr ⟨by rwa [coeff_mul_T, add_sub_cancel_right], ?_⟩
  intro m hm; rw [coeff_mul_T]; exact hgt (m - s) (by omega)

/-- Over a nontrivial semiring, `maxExp (T s) = s`. -/
@[simp, grind =] theorem maxExp_T [Nontrivial R] (s : ℤ) : maxExp (T s : R[T;T⁻¹]) = s := by
  simpa using maxExp_mul_T (one_ne_zero (α := R[T;T⁻¹])) s

end Semiring

section NoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R]

/-- Over a semiring without zero divisors, `maxExp` is additive on nonzero products. -/
theorem maxExp_mul {f h : R[T;T⁻¹]} (hf : f ≠ 0) (hh : h ≠ 0) :
    maxExp (f * h) = maxExp f + maxExp h := by
  obtain ⟨hf_c, hf_gt⟩ := (maxExp_eq_iff hf (maxExp f)).mp rfl
  obtain ⟨hh_c, hh_gt⟩ := (maxExp_eq_iff hh (maxExp h)).mp rfl
  have hlead : (f * h).coeff (maxExp f + maxExp h) = f.coeff (maxExp f) * h.coeff (maxExp h) := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single (maxExp f)]
    · rw [Finsupp.sum_eq_single (maxExp h)]
      · simp
      · intro b _ hb; by_cases hlt : maxExp h < b; · simp [hh_gt b hlt]
        simp [show maxExp f + b ≠ maxExp f + maxExp h by omega]
      · simp
    · intro a _ ha; by_cases hlt : maxExp f < a; · simp [hf_gt a hlt]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hblt : maxExp h < b; · simp [hh_gt b hblt]
      simp [show a + b ≠ maxExp f + maxExp h by omega]
    · simp
  have hprod_c : (f * h).coeff (maxExp f + maxExp h) ≠ 0 := hlead ▸ mul_ne_zero hf_c hh_c
  refine (maxExp_eq_iff (fun h0 ↦ hprod_c (by simp [h0])) _).mpr ⟨hprod_c, fun m hm ↦ ?_⟩
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases heq : a + b = m
  · rcases (show maxExp f < a ∨ maxExp h < b by omega) with ha | hb <;>
      [simp [hf_gt a ha]; simp [hh_gt b hb]]
  · simp [heq]

end NoZeroDivisors

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Minimum exponent in the support of `P : R[T;T⁻¹]`, defined as `-maxExp (invert P)`. -/
noncomputable def minExp (P : R[T;T⁻¹]) : ℤ := -maxExp (invert P)

/-- Unfolded definition of `PaperLib.LaurentPolynomial.minExp`. -/
theorem minExp_def (P : R[T;T⁻¹]) : minExp P = -maxExp (invert P) := by rw [minExp]

/-- Laurent exponent span `(maxExp P - minExp P).toNat` of `P : R[T;T⁻¹]`. -/
noncomputable def expSpan (P : R[T;T⁻¹]) : ℕ := (maxExp P - minExp P).toNat

/-- Unfolded definition of `PaperLib.LaurentPolynomial.expSpan`. -/
theorem expSpan_def (P : R[T;T⁻¹]) : expSpan P = (maxExp P - minExp P).toNat := by rw [expSpan]

/-- The zero Laurent polynomial has `minExp` equal to `0`. -/
@[simp, grind =] theorem minExp_zero : minExp (0 : R[T;T⁻¹]) = 0 := by simp [minExp]

/-- The constant Laurent polynomial `1` has `minExp` equal to `0`. -/
@[simp, grind =] theorem minExp_one : minExp (1 : R[T;T⁻¹]) = 0 := by simp [minExp]

/-- The zero Laurent polynomial has `expSpan` equal to `0`. -/
@[simp, grind =] theorem expSpan_zero : expSpan (0 : R[T;T⁻¹]) = 0 := by simp [expSpan]

/-- The constant Laurent polynomial `1` has `expSpan` equal to `0`. -/
@[simp, grind =] theorem expSpan_one : expSpan (1 : R[T;T⁻¹]) = 0 := by simp [expSpan]

/-- Support characterization of `minExp P` for nonzero `P : R[T;T⁻¹]`. -/
theorem minExp_eq_iff {P : R[T;T⁻¹]} (hP : P ≠ 0) (d : ℤ) :
    minExp P = d ↔ P.coeff d ≠ 0 ∧ ∀ m : ℤ, m < d → P.coeff m = 0 := by
  have hinv : invert P ≠ 0 := fun h ↦ hP (invert.injective (by simpa using h))
  rw [minExp, neg_eq_iff_eq_neg, maxExp_eq_iff hinv (-d), invert_apply, neg_neg]
  exact ⟨fun ⟨hd, hgt⟩ ↦ ⟨hd, fun m hm ↦ by simpa using hgt (-m) (by omega)⟩,
    fun ⟨hd, hlt⟩ ↦ ⟨hd, fun m hm ↦ by simpa using hlt (-m) (by omega)⟩⟩

/-- For every Laurent polynomial `P`, `minExp P ≤ maxExp P`. -/
theorem minExp_le_maxExp (P : R[T;T⁻¹]) : minExp P ≤ maxExp P := by
  rcases eq_or_ne P 0 with rfl | hP; · simp
  by_contra hlt
  exact coeff_maxExp_ne_zero hP (((minExp_eq_iff hP (minExp P)).mp rfl).2 _ (not_le.mp hlt))

/-- Coercing `expSpan P` to `ℤ` recovers `maxExp P - minExp P` without truncation loss. -/
theorem coe_expSpan (P : R[T;T⁻¹]) : (expSpan P : ℤ) = maxExp P - minExp P := by
  have := minExp_le_maxExp P; rw [expSpan, Int.toNat_of_nonneg (by omega)]

/-- Reciprocal inversion sends `maxExp` to `-minExp`. -/
@[simp, grind =] theorem maxExp_invert (P : R[T;T⁻¹]) : maxExp (invert P) = -minExp P := by
  simp [minExp]

/-- Reciprocal inversion sends `minExp` to `-maxExp`. -/
@[simp, grind =] theorem minExp_invert (P : R[T;T⁻¹]) : minExp (invert P) = -maxExp P := by
  rw [minExp, involutive_invert P]

/-- Reciprocal inversion preserves `expSpan`. -/
@[simp, grind =] theorem expSpan_invert (P : R[T;T⁻¹]) : expSpan (invert P) = expSpan P := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_expSpan, coe_expSpan, maxExp_invert, minExp_invert]; omega

/-- Multiplying a nonzero Laurent polynomial by `T s` shifts `minExp` by `s`. -/
theorem minExp_mul_T {P : R[T;T⁻¹]} (hP : P ≠ 0) (s : ℤ) : minExp (P * T s) = minExp P + s := by
  have hinv : invert P ≠ 0 := fun h ↦ hP (invert.injective (by simpa using h))
  rw [minExp, map_mul, invert_T, maxExp_mul_T hinv (-s), minExp]; omega

/-- Over a nontrivial commutative semiring, `minExp (T s) = s`. -/
@[simp, grind =] theorem minExp_T [Nontrivial R] (s : ℤ) : minExp (T s : R[T;T⁻¹]) = s := by
  simpa using minExp_mul_T (one_ne_zero (α := R[T;T⁻¹])) s

/-- Right-multiplying by `T s` preserves `expSpan`. -/
@[simp, grind =] theorem expSpan_mul_T (P : R[T;T⁻¹]) (s : ℤ) : expSpan (P * T s) = expSpan P := by
  rcases eq_or_ne P 0 with rfl | hP; · simp
  apply Nat.cast_injective (R := ℤ)
  rw [coe_expSpan, coe_expSpan, maxExp_mul_T hP, minExp_mul_T hP]; omega

/-- Left-multiplying by `T s` preserves `expSpan`. -/
@[grind =] theorem expSpan_T_mul (s : ℤ) (P : R[T;T⁻¹]) : expSpan (T s * P) = expSpan P := by
  rw [T_mul, expSpan_mul_T]

/-- Every Laurent monomial `T s` has `expSpan` equal to `0`. -/
@[simp, grind =] theorem expSpan_T (s : ℤ) : expSpan (T s : R[T;T⁻¹]) = 0 := by
  simpa using expSpan_mul_T (1 : R[T;T⁻¹]) s

/-- Over a commutative semiring without zero divisors, `minExp` is additive on nonzero products. -/
theorem minExp_mul [NoZeroDivisors R] {f h : R[T;T⁻¹]} (hf : f ≠ 0) (hh : h ≠ 0) :
    minExp (f * h) = minExp f + minExp h := by
  have hfi : invert f ≠ 0 := fun h0 ↦ hf (invert.injective (by simpa using h0))
  have hhi : invert h ≠ 0 := fun h0 ↦ hh (invert.injective (by simpa using h0))
  rw [minExp, map_mul, maxExp_mul hfi hhi, minExp, minExp]; omega

/-- Over a commutative semiring without zero divisors, `expSpan` is additive on nonzero
products. -/
theorem expSpan_mul [NoZeroDivisors R] {f h : R[T;T⁻¹]} (hf : f ≠ 0) (hh : h ≠ 0) :
    expSpan (f * h) = expSpan f + expSpan h := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [coe_expSpan, coe_expSpan, coe_expSpan, maxExp_mul hf hh, minExp_mul hf hh]; omega

end CommSemiring

end PaperLib.LaurentPolynomial

namespace PaperLib.KnotTheory

open _root_.LaurentPolynomial PaperLib.LaurentPolynomial

/-! ### L-Space Exponent Sequences and Symmetrized Alexander Polynomials -/

/-- A list `E : List ℕ` is an L-space Alexander exponent sequence of genus `g : ℕ` if `E` is
nonempty, starts at `g`, ends at `0`, and is strictly decreasing (`E.Pairwise (· > ·)`). -/
@[expose] def IsLSpaceExponentSeq (g : ℕ) (E : List ℕ) : Prop :=
  E ≠ [] ∧ E.head? = some g ∧ E.getLast? = some 0 ∧ E.Pairwise (· > ·)

/-- Unfolded definition of `PaperLib.KnotTheory.IsLSpaceExponentSeq`. -/
theorem isLSpaceExponentSeq_def (g : ℕ) (E : List ℕ) :
    IsLSpaceExponentSeq g E =
      (E ≠ [] ∧ E.head? = some g ∧ E.getLast? = some 0 ∧ E.Pairwise (· > ·)) := rfl

/-- Equivalence unfolding `PaperLib.KnotTheory.IsLSpaceExponentSeq`. -/
@[grind =] theorem isLSpaceExponentSeq_iff (g : ℕ) (E : List ℕ) :
    IsLSpaceExponentSeq g E ↔
      E ≠ [] ∧ E.head? = some g ∧ E.getLast? = some 0 ∧ E.Pairwise (· > ·) := Iff.rfl

/-- Decidability of `PaperLib.KnotTheory.IsLSpaceExponentSeq`. -/
instance instDecidableIsLSpaceExponentSeq (g : ℕ) (E : List ℕ) :
    Decidable (IsLSpaceExponentSeq g E) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Positive trefoil witness: `[1, 0]` is an L-space exponent sequence of genus `1`. -/
theorem isLSpaceExponentSeq_trefoil : IsLSpaceExponentSeq 1 [1, 0] := by decide

/-- Positive gapped witness: `[3, 2, 0]` is an L-space exponent sequence of genus `3`. -/
theorem isLSpaceExponentSeq_three_two_zero : IsLSpaceExponentSeq 3 [3, 2, 0] := by decide

/-- Negative witness: `[5]` does not end at `0` and fails `IsLSpaceExponentSeq 5`. -/
theorem not_isLSpaceExponentSeq_singleton_five : ¬ IsLSpaceExponentSeq 5 [5] := by decide

/-- Negative non-decreasing witness: `[0, 1]` fails `IsLSpaceExponentSeq 0`. -/
theorem not_isLSpaceExponentSeq_zero_one : ¬ IsLSpaceExponentSeq 0 [0, 1] := by decide

private noncomputable def bipowerAlt : List ℕ → ℤ[T;T⁻¹]
  | [] => 0
  | n :: ns => T (n : ℤ) + T (-(n : ℤ)) - bipowerAlt ns

/-- Symmetrized L-space Alexander Laurent polynomial `Δ_E(T)` associated to `E : List ℕ`. -/
noncomputable def lspaceAlexanderPoly (E : List ℕ) : ℤ[T;T⁻¹] :=
  (∑ i ∈ Finset.range E.dropLast.length,
    (-1 : ℤ[T;T⁻¹]) ^ i * (T (E.dropLast.getD i 0 : ℤ) + T (-(E.dropLast.getD i 0 : ℤ)))) +
    (-1 : ℤ[T;T⁻¹]) ^ (E.length - 1)

/-- Unfolded definition of `PaperLib.KnotTheory.lspaceAlexanderPoly`. -/
theorem lspaceAlexanderPoly_def (E : List ℕ) :
    lspaceAlexanderPoly E = (∑ i ∈ Finset.range E.dropLast.length,
      (-1 : ℤ[T;T⁻¹]) ^ i * (T (E.dropLast.getD i 0 : ℤ) + T (-(E.dropLast.getD i 0 : ℤ)))) +
      (-1 : ℤ[T;T⁻¹]) ^ (E.length - 1) := by
  rw [lspaceAlexanderPoly]

private lemma bipowerAlt_eq_sum :
    ∀ L : List ℕ, bipowerAlt L = ∑ i ∈ Finset.range L.length,
      (-1 : ℤ[T;T⁻¹]) ^ i * (T (L.getD i 0 : ℤ) + T (-(L.getD i 0 : ℤ)))
  | [] => by simp [bipowerAlt]
  | n :: ns => by
    rw [bipowerAlt, bipowerAlt_eq_sum ns, List.length_cons, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, List.getD_cons_zero, List.getD_cons_succ, pow_add, pow_one,
      mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]; abel

private lemma lspaceAlexanderPoly_eq_bipowerAlt (E : List ℕ) :
    lspaceAlexanderPoly E = bipowerAlt E.dropLast + (-1 : ℤ[T;T⁻¹]) ^ (E.length - 1) := by
  rw [lspaceAlexanderPoly, bipowerAlt_eq_sum]

/-- Base case `lspaceAlexanderPoly [] = 1`. -/
@[simp, grind =] theorem lspaceAlexanderPoly_nil : lspaceAlexanderPoly [] = 1 := by
  simp [lspaceAlexanderPoly]

/-- Singleton evaluation `lspaceAlexanderPoly [n] = 1`. -/
@[simp, grind =] theorem lspaceAlexanderPoly_singleton (n : ℕ) : lspaceAlexanderPoly [n] = 1 := by
  simp [lspaceAlexanderPoly]

/-- Alternating recurrence for `lspaceAlexanderPoly` on `a :: E` when `E` is nonempty. -/
theorem lspaceAlexanderPoly_cons_of_ne_nil (a : ℕ) {E : List ℕ} (hE : E ≠ []) :
    lspaceAlexanderPoly (a :: E) = T (a : ℤ) + T (-(a : ℤ)) - lspaceAlexanderPoly E := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hE
  rw [lspaceAlexanderPoly_eq_bipowerAlt, lspaceAlexanderPoly_eq_bipowerAlt]
  simp only [List.dropLast_cons_cons, bipowerAlt, List.length_cons, Nat.add_sub_cancel]
  rw [pow_succ]; ring

private lemma invert_bipowerAlt : ∀ L : List ℕ, invert (bipowerAlt L) = bipowerAlt L
  | [] => by simp [bipowerAlt]
  | n :: ns => by
    rw [bipowerAlt, map_sub, map_add, invert_T, invert_T, neg_neg, invert_bipowerAlt ns]; abel

/-- Every `lspaceAlexanderPoly E` is invariant under the reciprocal involution `T ↦ T⁻¹`. -/
@[simp, grind =] theorem invert_lspaceAlexanderPoly (E : List ℕ) :
    invert (lspaceAlexanderPoly E) = lspaceAlexanderPoly E := by
  rw [lspaceAlexanderPoly_eq_bipowerAlt, map_add, map_pow, map_neg, map_one, invert_bipowerAlt]

/-- Evaluating `lspaceAlexanderPoly E` at `T = 1` yields `1`. -/
@[simp, grind =] theorem eval₂_one_lspaceAlexanderPoly (E : List ℕ) :
    eval₂ (RingHom.id ℤ) (1 : ℤˣ) (lspaceAlexanderPoly E) = 1 := by
  induction E with
  | nil => simp
  | cons a E ih =>
    rcases eq_or_ne E [] with rfl | hE; · simp
    rw [lspaceAlexanderPoly_cons_of_ne_nil a hE, map_sub, map_add, eval₂_T, eval₂_T, ih]; norm_num

/-- For every list `E : List ℕ`, `lspaceAlexanderPoly E` is nonzero in `ℤ[T;T⁻¹]`. -/
theorem lspaceAlexanderPoly_ne_zero (E : List ℕ) : lspaceAlexanderPoly E ≠ 0 := fun h0 ↦ by
  have h := eval₂_one_lspaceAlexanderPoly E; rw [h0, map_zero] at h; omega

private lemma coeff_lspace_aux :
    ∀ {E : List ℕ}, E ≠ [] → E.getLast? = some 0 → E.Pairwise (· > ·) →
      (∀ m : ℤ, (lspaceAlexanderPoly E).coeff m ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ B : ℕ, (∀ x ∈ E, x < B) → ∀ m : ℤ, B ≤ m.natAbs → (lspaceAlexanderPoly E).coeff m = 0)
  | [], hne, _, _ => absurd rfl hne
  | [a], _, hlast, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
    refine ⟨fun m ↦ by rw [lspaceAlexanderPoly_singleton, coeff_one]; split_ifs <;> simp,
      fun B hB m hm ↦ ?_⟩
    have h0B : 0 < B := hB 0 List.mem_cons_self
    rw [lspaceAlexanderPoly_singleton, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  | a :: b :: bs, _, hlast, hpw => by
    have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
    have hlast' : (b :: bs).getLast? = some 0 := by simpa using hlast
    obtain ⟨ha_gt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨ih_tri, ih_van⟩ := coeff_lspace_aux hne' hlast' hpw'
    have ha_pos : 0 < a := ha_gt 0 (List.mem_of_getLast? hlast')
    refine ⟨fun m ↦ ?_, fun B hB m hm ↦ ?_⟩
    · rw [lspaceAlexanderPoly_cons_of_ne_nil a hne', AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_add, sub_apply, add_apply, T_apply, T_apply]
      by_cases hm_eq : m.natAbs = a
      · rw [ih_van a ha_gt m (by omega), sub_zero]
        rcases Int.natAbs_eq m with hm_pos | hm_neg
        · rw [hm_eq] at hm_pos; rw [hm_pos]; simp [ha_pos.ne']
        · rw [hm_eq] at hm_neg; rw [hm_neg]; simp [ha_pos.ne']
      · simp only [show m ≠ (a : ℤ) by omega, show m ≠ -(a : ℤ) by omega, ↓reduceIte,
          add_zero, zero_sub]
        have hmem := ih_tri m
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        rcases hmem with h | h | h <;> omega
    · rw [lspaceAlexanderPoly_cons_of_ne_nil a hne', AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_add, sub_apply, add_apply, T_apply, T_apply,
        ih_van B (fun x hx ↦ hB x (List.mem_cons_of_mem a hx)) m hm]
      have haB : a < B := hB a List.mem_cons_self
      simp [show m ≠ (a : ℤ) by omega, show m ≠ -(a : ℤ) by omega]

/-- Every coefficient of `lspaceAlexanderPoly E` for an L-space exponent sequence `E` lies in
`{-1, 0, 1}`. -/
theorem coeff_lspaceAlexanderPoly_mem {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E)
    (m : ℤ) : (lspaceAlexanderPoly E).coeff m ∈ ({-1, 0, 1} : Set ℤ) :=
  (coeff_lspace_aux hE.1 hE.2.2.1 hE.2.2.2).1 m

/-- Every entry of an L-space exponent sequence of genus `g` is bounded above by `g`. -/
theorem IsLSpaceExponentSeq.le_genus {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E)
    {x : ℕ} (hx : x ∈ E) : x ≤ g := by
  obtain ⟨hne, hhead, _, hpw⟩ := hE; obtain ⟨a, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
  rcases List.mem_cons.mp hx with rfl | hmem; · exact le_rfl
  exact Nat.le_of_lt ((List.pairwise_cons.mp hpw).1 x hmem)

/-- Every coefficient of `lspaceAlexanderPoly E` with `|m| > g` vanishes. -/
theorem coeff_lspaceAlexanderPoly_eq_zero_of_lt_natAbs {g : ℕ} {E : List ℕ}
    (hE : IsLSpaceExponentSeq g E) {m : ℤ} (hm : g < m.natAbs) :
    (lspaceAlexanderPoly E).coeff m = 0 :=
  (coeff_lspace_aux hE.1 hE.2.2.1 hE.2.2.2).2 (g + 1)
    (fun _ hx ↦ Nat.lt_succ_of_le (hE.le_genus hx)) m hm

/-- For an L-space exponent sequence `E` of genus `g`, `(lspaceAlexanderPoly E).coeff g = 1`. -/
theorem coeff_lspaceAlexanderPoly_genus {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    (lspaceAlexanderPoly E).coeff (g : ℤ) = 1 := by
  obtain ⟨hne, hhead, hlast, hpw⟩ := hE; obtain ⟨a, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha_eq : a = g := by simpa using hhead
  subst ha_eq
  rcases eq_or_ne bs [] with rfl | hbs
  · have ha0 : a = 0 := by simpa using hlast
    subst ha0; simp
  · obtain ⟨ha_gt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hlast' : bs.getLast? = some 0 := by rwa [List.getLast?_cons_of_ne_nil hbs] at hlast
    have ha_pos : 0 < a := ha_gt 0 (List.mem_of_getLast? hlast')
    rw [lspaceAlexanderPoly_cons_of_ne_nil a hbs, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_add, sub_apply, add_apply, T_apply, T_apply,
      (coeff_lspace_aux hbs hlast' hpw').2 a ha_gt (a : ℤ) (by omega)]
    simp [ha_pos.ne']

/-- For an L-space exponent sequence `E` of genus `g`, `maxExp (lspaceAlexanderPoly E) = g`. -/
theorem maxExp_lspaceAlexanderPoly {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    maxExp (lspaceAlexanderPoly E) = (g : ℤ) :=
  (maxExp_eq_iff (lspaceAlexanderPoly_ne_zero E) _).mpr
    ⟨by rw [coeff_lspaceAlexanderPoly_genus hE]; decide,
      fun m hm ↦ coeff_lspaceAlexanderPoly_eq_zero_of_lt_natAbs hE (by omega)⟩

/-- For an L-space exponent sequence `E` of genus `g`, `minExp (lspaceAlexanderPoly E) = -g`. -/
theorem minExp_lspaceAlexanderPoly {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    minExp (lspaceAlexanderPoly E) = -(g : ℤ) := by
  rw [minExp, invert_lspaceAlexanderPoly, maxExp_lspaceAlexanderPoly hE]

/-- For an L-space exponent sequence `E` of genus `g`, `expSpan (lspaceAlexanderPoly E) = 2 * g`. -/
theorem expSpan_lspaceAlexanderPoly {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    expSpan (lspaceAlexanderPoly E) = 2 * g := by
  rw [expSpan, maxExp_lspaceAlexanderPoly hE, minExp_lspaceAlexanderPoly hE]; omega

private lemma pairwise_gt_length_le_and_eq_reverse_range :
    ∀ (b : ℕ) {L : List ℕ}, L.Pairwise (· > ·) → (∀ x ∈ L, x ≤ b) →
      L.length ≤ b + 1 ∧ (L.length = b + 1 ↔ L = (List.range (b + 1)).reverse)
  | 0, [], _, _ => by simp
  | 0, [a], _, hle => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hle a List.mem_cons_self); subst ha0; simp
  | 0, a :: c :: _, hpw, hle => by
    have := hle a List.mem_cons_self
    have := (List.pairwise_cons.mp hpw).1 c List.mem_cons_self; omega
  | b + 1, [], _, _ => by simp [List.range_succ]
  | b + 1, a :: L', hpw, hle => by
    obtain ⟨ha_gt, hpw'⟩ := List.pairwise_cons.mp hpw
    have ha_le : a ≤ b + 1 := hle a List.mem_cons_self
    obtain ⟨ih_len, ih_eq⟩ := pairwise_gt_length_le_and_eq_reverse_range b hpw' fun x hx ↦ by
      have := ha_gt x hx; omega
    refine ⟨by simp; omega, ?_⟩
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.length_cons, Nat.add_right_cancel_iff, ih_eq]
    refine ⟨fun hL' ↦ ?_, fun hcons ↦ (List.cons.inj hcons).2⟩
    have hb_lt_a : b < a := ha_gt b (hL' ▸ List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
    rw [show a = b + 1 by omega, hL']

/-- The gapless sequence `(List.range (g + 1)).reverse = [g, g - 1, ..., 0]` is an L-space
exponent sequence of genus `g`. -/
theorem isLSpaceExponentSeq_reverse_range (g : ℕ) :
    IsLSpaceExponentSeq g (List.range (g + 1)).reverse := by
  refine ⟨by simp [List.range_eq_nil], by rw [List.range_succ, List.reverse_append]; simp, ?_,
    List.pairwise_reverse.mpr List.pairwise_lt_range⟩
  rw [List.getLast?_reverse]; cases g <;> simp [List.range_succ_eq_map]

/-- Length rigidity bound: every L-space exponent sequence `E` of genus `g` satisfies
`E.length ≤ g + 1`. -/
theorem IsLSpaceExponentSeq.length_le {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    E.length ≤ g + 1 :=
  (pairwise_gt_length_le_and_eq_reverse_range g hE.2.2.2 fun _ hx ↦ hE.le_genus hx).1

/-- Maximal-length rigidity: an L-space exponent sequence `E` of genus `g` has `E.length = g + 1`
if and only if `E = (List.range (g + 1)).reverse`. -/
theorem IsLSpaceExponentSeq.length_eq_iff {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    E.length = g + 1 ↔ E = (List.range (g + 1)).reverse :=
  (pairwise_gt_length_le_and_eq_reverse_range g hE.2.2.2 fun _ hx ↦ hE.le_genus hx).2

end PaperLib.KnotTheory
